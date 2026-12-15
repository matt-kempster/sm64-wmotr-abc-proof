(** The fixed post-1042 position of controller prefix 30480.
    The movement bounds below concern the last leg at yaw -7505.
    The separate replay of the horizontal additions checks a concrete
    candidate path, including the ground-drop guard that interrupts it.
    Neither assertion states that this is the only way to get there. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step
  us_surface_collision jp_surface_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData InsideRail FloorWindow T11Ground T11Facing
  ChargeLimit Transport1042 Direct1042 Transfer1042.
Import ListNotations.
Module Before1190.
Local Open Scope Z_scope.

Definition walls d :=
  FrontData.coefficients d 1041 (word 1064921609) (word 3194406483) (word 3306697524) &&
  FrontData.coefficients d 1045 (word 1064921608) (word 3194406482) (word 3306697523) &&
  FrontData.coefficients d 1037 (word 1061427576) (word 3206844450) (word 3314060221) &&
  Direct1042.geometry d.

Definition sn := word 3207134529.
Definition cs := word 1061178460.
Definition heading d :=
  nth_error (T11Facing.dirs d) (Z.to_nat ((65536-7505)/16)) =
    Some (Init_float32 sn, Init_float32 cs).

Definition drop_guard next floorH s :=
  match s with
  | Ssequence
      (Sset t (Ederef (Ebinop Oadd (Etempvar p _) (Econst_int j _) _) _))
      (Sifthenelse (Ebinop Ogt (Etempvar a _)
         (Ebinop Oadd (Etempvar h _) (Econst_single k _) _) _) _ Sskip) =>
      Pos.eqb p next && Int.eq j Int.one && Pos.eqb a t && Pos.eqb h floorH &&
      FrontData.same k (single_int 100)
  | _ => false
  end.

Definition floor_expr height nx ny nz x z oo s :=
  match s with
  | Sset dst (Ebinop Odiv (Eunop Oneg (Ebinop Oadd
       (Ebinop Oadd (Ebinop Omul (Etempvar a _) (Etempvar b _) _)
                    (Ebinop Omul (Etempvar c _) (Etempvar d _) _) _)
       (Etempvar e _) _) _) (Etempvar f _) _) =>
     Pos.eqb dst height && Pos.eqb a x && Pos.eqb b nx &&
     Pos.eqb c nz && Pos.eqb d z && Pos.eqb e oo && Pos.eqb f ny
  | _ => false
  end.

Module US.
Import us_mario_step.
Definition drop := occurs (drop_guard _nextPos _floorHeight) (fn_body f_perform_ground_quarter_step).
Import us_surface_collision.
Definition height := occurs (floor_expr _height _nx _ny _nz _x _z _oo) (fn_body f_find_floor_from_list).
End US.
Module JP.
Import jp_mario_step.
Definition drop := occurs (drop_guard _nextPos _floorHeight) (fn_body f_perform_ground_quarter_step).
Import jp_surface_collision.
Definition height := occurs (floor_expr _height _nx _ny _nz _x _z _oo) (fn_body f_find_floor_from_list).
End JP.

(** Dot product using the generated vertices and the binary32 normalization
    order used by FrontData. Integer X and Z are the floor queries. *)
Definition height_at t x z :=
  let '(a,b,c) := fst (fst t) in
  let '(u,v,w) := PSSMesh.normal t in
  let scale := FrontData.fac t in
  let i := FrontData.mul_i scale u in let j := FrontData.mul_i scale v in
  let k := FrontData.mul_i scale w in
  let o := Float32.neg (Float32.add (Float32.add (FrontData.mul_i i a)
             (FrontData.mul_i j b)) (FrontData.mul_i k c)) in
  Float32.div (Float32.neg (Float32.add (Float32.add (FrontData.mul_i i x)
    (FrontData.mul_i k z)) o)) j.

Definition in_floor t x z :=
  let '(a,b,c) := t in
  (0 <=? PSSWindow.det x z a b) && (0 <=? PSSWindow.det x z b c) &&
  (0 <=? PSSWindow.det x z c a).

Definition raised d :=
  match PSSMesh.face d 1040, PSSMesh.face d 1516 with
  | Some a, Some b =>
      let h := height_at a 1317 (-5103) in
      let k := height_at b 1369 (-5162) in
      let k' := height_at b 1369 (-5161) in
      in_floor a 1317 (-5103) && in_floor b 1369 (-5162) && in_floor b 1369 (-5161) &&
      FrontData.same k' (word 3305974173) && Float32.cmp Cgt h (Float32.add k' (single_int 100)) &&
      FrontData.same h (word 3305530470) && FrontData.same k (word 3305974775) &&
      Float32.cmp Cgt h (Float32.add k (single_int 100))
  | _,_ => false
  end.

Definition quarter d (q : Z * float32) (p : float32 * float32) :=
  let '(i,v) := q in
  match PSSMesh.face d i with
  | None => (single_int 0, single_int 0)
  | Some t =>
      let g := FrontData.mul_i (FrontData.fac t) (snd (fst (PSSMesh.normal t))) in
      let step x h := Float32.add x
        (Float32.mul g (Float32.div (Float32.mul v h) (single_int 4))) in
      (step (fst p) sn, step (snd p) cs)
  end.

Definition targetX := word 1155443205.
Definition targetZ := word 3316642979.
Definition targetV := word 3281869084.
Definition startV := word 3281934620.

(** Compute the horizontal endpoints if ground stepping were continued
    despite the guard. This check supplies support IDs, it does not
    simulate selecting a surface or running the collision code. *)
Definition trace d :=
  let v := Transfer1042.update false startV in
  let s := Transfer1042.update false v in
  let p := quarter d (1040,startV) (word 1151647676,word 3315563215) in
  let qs := [(1516,v);(1514,v);(1512,v);(1512,v);
             (1509,s);(1509,s);(1508,s);(1508,s)] in
  let r := fold_left (fun a q => quarter d q a) qs p in
  FrontData.same (fst p) (word 1152070756) && FrontData.same (snd p) (word 3315683574) &&
  FrontData.same s targetV &&
  FrontData.same (fst r) targetX && FrontData.same (snd r) targetZ.

Local Open Scope R_scope.
Definition data :=
  walls InsideRail.us = true /\ walls InsideRail.jp = true /\
  heading T11Facing.us /\ heading T11Facing.jp /\
  US.drop = true /\ JP.drop = true /\ US.height = true /\ JP.height = true /\
  raised InsideRail.us = true /\ raised InsideRail.jp = true /\
  trace InsideRail.us = true /\ trace InsideRail.jp = true /\
  real32 targetV = -10311964/32768 /\ real32 startV = -10377500/32768 /\
  real32 (word 3305530470) = -8807526/4096 /\ real32 (word 3305974775) = -9251831/4096 /\
  real32 (word 3305974173) = -9251229/4096.

Lemma data_checked : data.
Proof.
  unfold data.
  do 12 (split; [vm_compute;reflexivity|]).
  repeat split; reflexivity.
Qed.

(** q is the number of ground quarters since the last correction.
    Over the first eight possible reverse quarters the speed is at
    most 317. For longer runs use only the lower bound. *)
Definition leg (q : Z) l :=
  exists cap, ((q<=8)%Z -> cap<=317) /\ Direct1042.travel 314 cap q l.
Definition x l := real32 targetX + l * real32 sn.
Definition z l := real32 targetZ + l * real32 cs.
Definition d41 x z := real32 (word 1064921609)*x +
  real32 (word 3194406483)*z + real32 (word 3306697524).
Definition d45 x z := real32 (word 1064921608)*x +
  real32 (word 3194406482)*z + real32 (word 3306697523).

(** The band includes both 24 and 50, allowing four units of net
    normal error. Multiple pushes need not end within this band. *)
Definition outside d := d < 20 \/ 54 < d.
Definition no_last_wall := forall q l, leg q l ->
  outside (d41 (x l) (z l)) /\ outside (d45 (x l) (z l)) /\
  outside (Direct1042.wall42 (x l) (z l)) /\ outside (Direct1042.gap (x l) (z l)).

Lemma no_last_checked : no_last_wall.
Proof.
  intros q l [cap [C T]].
  destruct (Direct1042.lengths 314 cap q l ltac:(lra) T) as [N [L U]].
  assert (B : (q<=8)%Z -> l <= IZR q * (317/4)).
  { intro H. specialize (C H). nra. }
  assert (D : (l<=7*(317/4) \/ 8*(97/100*314/4)<=l) /\
              (l<=8*(317/4) \/ 9*(97/100*314/4)<=l)).
  { split.
    - destruct (Z_le_gt_dec q 7).
      + specialize (B ltac:(lia)). assert (IZR q <= 7) by (apply IZR_le;lia). left. lra.
      + assert (8 <= IZR q) by (apply IZR_le;lia). right. lra.
    - destruct (Z_le_gt_dec q 8).
      + specialize (B ltac:(lia)). assert (IZR q <= 8) by (apply IZR_le;lia). left. lra.
      + assert (9 <= IZR q) by (apply IZR_le;lia). right. lra. }
  assert (H : 0 <= l) by lra. clear - D H.
  assert (X : real32 targetX = 14592517/8192) by reflexivity.
  assert (Zs : real32 targetZ = -11531427/2048) by reflexivity.
  assert (A : real32 sn = -11074881/16777216) by reflexivity.
  assert (W : real32 cs = 12602460/16777216) by reflexivity.
  assert (I : real32 (word 1064921609) = 16345609/16777216) by reflexivity.
  assert (J : real32 (word 3194406483) = -15124051/67108864) by reflexivity.
  assert (K : real32 (word 3306697524) = -9974580/4096) by reflexivity.
  assert (P : real32 (word 1064921608) = 16345608/16777216) by reflexivity.
  assert (Q : real32 (word 3194406482) = -15124050/67108864) by reflexivity.
  assert (R : real32 (word 3306697523) = -9974579/4096) by reflexivity.
  unfold outside, d41, d45, Direct1042.wall42, Direct1042.gap, Direct1042.normal, x, z.
  rewrite X,Zs,A,W,I,J,K,P,Q,R.
  destruct D as [D E].
  repeat split.
  - destruct E; [right|left]; lra.
  - destruct E; [right|left]; lra.
  - destruct D; [right|left]; lra.
  - right. lra.
Qed.

(** Sufficient conditions on the measured loss schedule. Allow a loss of
    only .849 per backward air update and 1.099 per flat walking update,
    three cost-free holds, and unit deceleration thereafter. These are
    assumptions on net loss, not a proof of the air or walking dispatch. *)
Definition retained m (n : Z) s :=
  s <= m - 19*(849/1000) - 20*(1099/1000) - IZR n.

Definition charge_schedule :=
  forall rx rz a b si co loss,
    ChargeLimit.reset rx rz -> ChargeLimit.regular rx rz a b si co loss ->
    let m := real32 (ChargeLimit.release ChargeLimit.East rx rz a b si co loss) in
    (Rabs (real32 rx) <= 2827/100 ->
      forall s, retained m 69 s -> s < 296) /\
    (Rabs (real32 rx) <= 1 ->
      (forall s, retained m 69 s -> s < 29402/100) /\
      forall n s, retained m n s -> -real32 targetV <= s -> (n <= 48)%Z).

Lemma schedule_checked : charge_schedule.
Proof.
  intros rx rz a b si co loss R G m.
  pose proof (proj1 (Transport1042.sideways _ _ _ _ _ _ _ R G)) as W.
  fold m in W. unfold retained. split.
  - intros X s S. specialize (W X). simpl in S. lra.
  - intro X.
    pose proof (proj2 (ChargeLimit.release_checked ChargeLimit.East _ _ _ _ _ _ _
      R ltac:(lra) G) X) as B.
    fold m in B. unfold ChargeLimit.narrow in B. split.
    + intros s S. simpl in S. lra.
    + intros n s S H.
      assert (V : real32 targetV = -10311964/32768) by reflexivity.
      destruct (Z_le_gt_dec n 48); [assumption|].
      assert (49 <= IZR n) by (apply IZR_le; lia). exfalso. lra.
Qed.

Definition boundary := data /\ no_last_wall /\ charge_schedule.
Theorem checked : boundary.
Proof. exact (conj data_checked (conj no_last_checked schedule_checked)). Qed.
End Before1190.
