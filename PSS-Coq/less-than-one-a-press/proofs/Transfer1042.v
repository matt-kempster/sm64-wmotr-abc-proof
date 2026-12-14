(** Are there any intervening static walls between the measured 1042
    exit and the later "near" state? Integer mesh certificate with
    continuous query centres. No inference about reaching the start,
    the actual camera mode or the complete game loop. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step us_math_util jp_math_util
  us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSpeed
  FrontData InsideRail Transport1042 T11Facing.
Import ListNotations PSSMesh.
Module Transfer1042.
Local Open Scope Z_scope.

(** In act_decelerating, the first-person bit guards the block of
    action changes. Immediately after that block comes the speed call. *)
Definition guarded m input update body :=
  match body with
  | Ssequence _ (Ssequence
      (Ssequence (Sset a (Efield (Ederef (Etempvar p _) _) f _))
        (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar b _)
          (Econst_int k _) _) _) _ Sskip))
      (Ssequence (Ssequence (Scall (Some _) (Evar fn _) [Etempvar q _]) _) _)) =>
      Pos.eqb p m && Pos.eqb f input && Pos.eqb a b && Int.eq k (Int.repr 16) &&
      Pos.eqb fn update && Pos.eqb q m
  | _ => false
  end.

Definition reverse_call m fwd setv s :=
  match s with
  | Ssequence (Sset a (Efield (Ederef (Etempvar p _) _) f _))
      (Scall None (Evar fn _) [Etempvar q _; Eunop Oneg (Etempvar b _) _]) =>
      Pos.eqb p m && Pos.eqb q m && Pos.eqb a b && Pos.eqb f fwd && Pos.eqb fn setv
  | _ => false
  end.

Module US.
Import us_mario_actions_moving.
Definition decel := guarded _m _input _update_decelerating_speed (fn_body f_act_decelerating).
Import us_mario_step.
Definition reverse := occurs (reverse_call _m _forwardVel _mario_set_forward_vel)
  (fn_body f_mario_bonk_reflection).
End US.
Module JP.
Import jp_mario_actions_moving.
Definition decel := guarded _m _input _update_decelerating_speed (fn_body f_act_decelerating).
Import jp_mario_step.
Definition reverse := occurs (reverse_call _m _forwardVel _mario_set_forward_vel)
  (fn_body f_mario_bonk_reflection).
End JP.

Definition code := US.decel && JP.decel && US.reverse && JP.reverse && Transport1042.code.
Lemma code_checked : code = true.
Proof. vm_compute. reflexivity. Qed.

(** The query has Y in [-3000,-1500]. Give five units of height
    padding and round the horizontal projection bounds out by at
    least two units. Retain both projections near the .707 split. *)
Definition relevant (t : triangle) :=
  let '((a,b,c),(d,e,f),(g,h,i)) := t in
  let '(u,v,w) := normal t in
  let len2 := u*u+v*v+w*w in
  (Z.min b (Z.min e h) <=? -1495) && (-3005 <=? Z.max b (Z.max e h)) &&
  (((1000000*u*u <=? 501264*len2) &&
    (Z.min a (Z.min d g) <=? 2029) && (1255 <=? Z.max a (Z.max d g))) ||
   ((498436*len2 <=? 1000000*u*u) &&
    (Z.min c (Z.min f i) <=? -5373) && (-6148 <=? Z.max c (Z.max f i)))).

(** X0 = 10304667/8192 and Z0 = -44041208/8192. Write the query
    as (X0+dx, y, Z0-dz). Orient each raw normal toward the origin
    of this sector at Y=0. The intercept is scaled by 8192. *)
Record plane := Plane { ax : Z; ay : Z; az : Z; intercept : Z; scale : Z }.
Definition line (t : triangle) :=
  let '((a,b,c),_,_) := t in
  let '(u,v,w) := normal t in
  let j := u*(10304667-8192*a) - v*8192*b + w*(-44041208-8192*c) in
  let n := Z.sqrt (u*u+v*v+w*w) + 1 in
  if j <? 0 then Plane (-u) (-v) w (-j) n else Plane u v (-w) j n.

(** Either out of reach in every direction, or the orientation
    guarantees increasing separation in the specified quadrant. *)
Definition clear (r : plane) :=
  let u := ax r in let v := ay r in let w := az r in let n := scale r in
  let base := 10*intercept r - 8192*30000*Z.abs v in
  (0 <? n) && (u*u+v*v+w*w <=? n*n) &&
  ((8192*8181*n <? base) ||
   ((n <=? 2*u) && (n <=? 2*w) && (8192*496*n <? base))).

Definition walls d := filter InsideRail.wall (Transport1042.faces d).
Definition local_planes d := map line (filter relevant (walls d)).
Definition survey d :=
  headers d && Nat.eqb (length (Transport1042.faces d)) 1126 &&
  Nat.eqb (length (walls d)) 606 && forallb clear (local_planes d).
Local Open Scope R_scope.
Definition sector dx y dz :=
  0 <= dx /\ 0 <= dz /\ 1 <= dx*dx + dz*dz <= 768*768 /\ -3000 <= y <= -1500.

Definition clearance (r : plane) dx y dz :=
  let u := IZR (ax r) in let v := IZR (ay r) in let w := IZR (az r) in
  let n := IZR (scale r) in
  0 < n /\ u*u+v*v+w*w <= n*n /\
  501/10*n < IZR (intercept r)/8192 + u*dx + v*y + w*dz.

Lemma cauchy u w n dx dz :
  0 < n -> u*u+w*w <= n*n -> dx*dx+dz*dz <= 768*768 ->
  -(768*n) <= u*dx+w*dz.
Proof.
  intros N A B.
  assert (P : (u*u+w*w)*(dx*dx+dz*dz) <= n*n*(768*768))
    by (apply Rmult_le_compat; nra).
  assert (S : (u*dx+w*dz)*(u*dx+w*dz) <= n*n*(768*768))
    by (pose proof (Rle_0_sqr (u*dz-w*dx)) as H; unfold Rsqr in H; nra).
  nra.
Qed.

Lemma separated r dx y dz : clear r = true -> sector dx y dz ->
  clearance r dx y dz.
Proof.
  destruct r as [u v w j n]. unfold clear, clearance; cbn [ax ay az intercept scale].
  rewrite !andb_true_iff, orb_true_iff, ?andb_true_iff.
  rewrite !Z.ltb_lt, !Z.leb_le.
  intros [[N L] C] [X [Zs [[D U] Y]]].
  apply IZR_lt in N. apply IZR_le in L.
  rewrite !plus_IZR, !mult_IZR in L.
  split; [exact N|]. split; [exact L|].
  assert (V : -3000*IZR (Z.abs v) <= IZR v*y).
  { destruct (Z_le_gt_dec 0 v) as [P|P].
    - rewrite Z.abs_eq by assumption. apply IZR_le in P. nra.
    - rewrite Z.abs_neq by lia. rewrite opp_IZR.
      assert (IZR v <= 0) by (apply IZR_le; lia). nra. }
  destruct C as [C|[[A B] C]].
  - apply IZR_lt in C. rewrite minus_IZR, !mult_IZR in C.
    pose proof (cauchy (IZR u) (IZR w) (IZR n) dx dz N ltac:(nra) U). lra.
  - apply IZR_le in A, B. apply IZR_lt in C.
    rewrite mult_IZR in A, B. rewrite minus_IZR, !mult_IZR in C.
    assert (H : 1 <= dx+dz) by nra.
    assert (T : IZR n <= IZR n*(dx+dz)) by nra.
    nra.
Qed.

Definition no_wall d := survey d = true /\
  forall r, In r (local_planes d) -> forall dx y dz, sector dx y dz -> clearance r dx y dz.
Lemma no_wall_checked d : survey d = true -> no_wall d.
Proof.
  intro H. split; [exact H|].
  unfold survey in H. apply andb_true_iff in H as [_ C].
  rewrite forallb_forall in C. intros r I dx y dz. exact (separated _ _ _ _ (C _ I)).
Qed.

(** The two incoming updates may each end in a sign reversal.
    Read the add, subtract and clamp cases directly from approach_f32.
    The unit constants and zero target are checked in Transport1042.code.
    This does not certify the dispatch, collision sequence or side effects. *)
Definition approach_shape cur target inc dec body :=
  match body with
  | Ssequence (Sifthenelse (Ebinop Olt (Etempvar a _) (Etempvar b _) _)
      (Ssequence (Sset c (Ebinop Oadd (Etempvar d _) (Etempvar e _) _))
        (Sifthenelse (Ebinop Ogt (Etempvar f _) (Etempvar g _) _)
          (Sset h (Etempvar i _)) Sskip))
      (Ssequence (Sset j (Ebinop Osub (Etempvar k _) (Etempvar l _) _))
        (Sifthenelse (Ebinop Olt (Etempvar m _) (Etempvar n _) _)
          (Sset o (Etempvar p _)) Sskip)))
      (Sreturn (Some (Etempvar q _))) =>
      forallb (Pos.eqb cur) [a;c;d;f;h;j;k;m;o;q] &&
      forallb (Pos.eqb target) [b;g;i;n;p] && Pos.eqb e inc && Pos.eqb l dec
  | _ => false
  end.
Module SpeedUS.
Import us_math_util.
Definition ok := approach_shape _current _target _inc _dec (fn_body f_approach_f32).
End SpeedUS.
Module SpeedJP.
Import jp_math_util.
Definition ok := approach_shape _current _target _inc _dec (fn_body f_approach_f32).
End SpeedJP.
Definition update (reverse : bool) v :=
  let z := single_int 0 in let one := single_int 1 in
  let s := if Float32.cmp Clt v z then
             let p := Float32.add v one in if Float32.cmp Cgt p z then z else p
           else
             let p := Float32.sub v one in if Float32.cmp Clt p z then z else p in
  if reverse then Float32.neg s else s.

Definition two_losses : Prop :=
  SpeedUS.ok = true /\ SpeedJP.ok = true /\
  real32 (word 3281203761) = -9646641/32768 /\
  real32 (word 3281845482) = -10288362/32768 /\
  forall a b, let m := Rabs (real32 (update b (update a (word 3281203761)))) in
    m = 9581105/32768 /\ m + 21583/1000 < Rabs (real32 (word 3281845482)).

Lemma losses_checked : two_losses.
Proof.
  unfold two_losses. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  assert (T : real32 (word 3281845482) = -10288362/32768) by reflexivity.
  intros a b. set (m := Rabs (real32 (update b (update a (word 3281203761))))).
  assert (H : m = 9581105/32768).
  { unfold m. destruct a,b;
      first [change (Rabs (9581105/32768) = 9581105/32768); rewrite Rabs_right by lra; reflexivity
            |change (Rabs (-9581105/32768) = 9581105/32768); rewrite Rabs_left by lra; lra]. }
  split; [exact H|]. rewrite T, Rabs_left by lra. lra.
Qed.

(** The target yaw is -7586, negative signed speed, so measure
    displacement in positive X and negative Z. Even an arbitrary
    first heading cannot fit the second leg under this travel cap.
    Permit .005 absolute error in each final coordinate. *)
Definition direction d :=
  nth_error (T11Facing.dirs d) (Z.to_nat ((65536-7586)/16)) =
    Some (Init_float32 (word 3207230862), Init_float32 (word 1061093147)).
Definition no_early_turn :=
  let u := -real32 (word 3207230862) in let w := real32 (word 1061093147) in
  forall x z l,
    x*x+z*z <= (30964/100)*(30964/100) -> 0 <= l <= 30964/100 ->
    (14517703-10304667)/8192 - 5/1000 <= x + l*u ->
    (46186232-44041208)/8192 - 5/1000 <= z + l*w -> False.

Lemma early_checked : no_early_turn.
Proof.
  assert (U : real32 (word 3207230862) = -11171214/16777216) by reflexivity.
  assert (W : real32 (word 1061093147) = 12517147/16777216) by reflexivity.
  unfold no_early_turn. rewrite U, W.
  intros x z l D L A B.
  assert (P : 995033*x+99545*z <= 1000000*(30964/100)).
  { clear - D.
    pose proof (Rle_0_sqr (995033*z-99545*x)) as Q. unfold Rsqr in Q.
    assert (H : (995033*x+99545*z)*(995033*x+99545*z) <=
                1000000*1000000*((30964/100)*(30964/100))) by nra.
    nra. }
  lra.
Qed.

Lemma us_checked : survey InsideRail.us = true.
Proof. vm_compute. reflexivity. Qed.
Lemma jp_checked : survey InsideRail.jp = true.
Proof. vm_compute. reflexivity. Qed.

Definition boundary :=
  code = true /\ two_losses /\ direction T11Facing.us /\ direction T11Facing.jp /\
  no_early_turn /\ no_wall InsideRail.us /\ no_wall InsideRail.jp.
Theorem checked : boundary.
Proof.
  split; [exact code_checked|]. split; [exact losses_checked|].
  split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  exact (conj early_checked (conj (no_wall_checked _ us_checked) (no_wall_checked _ jp_checked))).
Qed.
End Transfer1042.
