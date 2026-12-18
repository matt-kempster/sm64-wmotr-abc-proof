(** Entrance sign. Local syntax, static geometry and a necessary
    direction condition. No assumed controller reachability. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_interaction us_interaction
  jp_mario_actions_cutscene us_mario_actions_cutscene.
From LessThanOneAPress.Generated Require jp_surface_load us_surface_load
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Aim1001.
From PSS.Proofs Require Import Source Mesh RailGate GroundSpeed EarlyGround
  Brake868 Rail1177 T11Facing SecondTurn Shortcut1194.
Import ListNotations PSSMesh SecondTurn Shortcut1194.
Module SignAccess.
Module J := jp_interaction.
Module U := us_interaction.
Module B := Brake868.
Local Open Scope Z_scope.

(** Check every expression, including call arguments, for a direct
    forwardVel field selection. This does not follow pointers or callees. *)
Fixpoint clean v e :=
  match e with
  | Efield x f _ => negb (Pos.eqb f v) && clean v x
  | Ederef x _ | Eaddrof x _ | Eunop _ x _ | Ecast x _ => clean v x
  | Ebinop _ x y _ => clean v x && clean v y
  | Econst_int _ _ | Econst_long _ _ | Econst_float _ _ | Econst_single _ _
  | Etempvar _ _ | Evar _ _ | Esizeof _ _ | Ealignof _ _ => true
  end.
Fixpoint body v s :=
  match s with
  | Sassign a b => clean v a && clean v b
  | Sset _ e | Sreturn (Some e) => clean v e
  | Scall _ e args => clean v e && forallb (clean v) args
  | Sbuiltin _ _ _ args => forallb (clean v) args
  | Ssequence a b | Sloop a b => body v a && body v b
  | Sifthenelse e a b => clean v e && body v a && body v b
  | Sswitch e ls => clean v e && cases v ls
  | Slabel _ a => body v a
  | Sskip | Sbreak | Scontinue | Sreturn None | Sgoto _ => true
  end
with cases v ls :=
  match ls with
  | LSnil => true
  | LScons _ s rest => body v s && cases v rest
  end.

Definition b_test (jp : bool) talk s :=
  match s with
  | Sifthenelse (Ebinop Oand _ mask _)
      (Ssequence (Scall _ (Evar f _) [_;Econst_int a _]) _) _ =>
      Pos.eqb f talk && Int.eq a Int.zero &&
      match mask with
      | Econst_int k _ => jp && Int.eq k (Int.repr 8192)
      | Ebinop Oor (Econst_int k _) (Econst_int l _) _ =>
          negb jp && Int.eq k (Int.repr 8192) && Int.eq l (Int.repr 2)
      | _ => false end
  | _ => false end.
Definition call3 f n arg s :=
  match s with
  | Scall _ (Evar g _) [_;x;y] =>
    Pos.eqb f g &&
    match (if (arg : bool) then x else y) with
    | Econst_int k _ => Int.eq k (Int.repr n)
    | _ => false end
  | _ => false end.
Definition facing n s :=
  match s with
  | Sifthenelse (Ebinop Oge (Etempvar a _) (Eunop Oneg (Econst_int x _) _) _)
    (Sset _ (Ecast (Ebinop Ole (Etempvar b _) (Econst_int y _) _) _)) _ =>
    Pos.eqb a b && Int.eq x (Int.repr n) && Int.eq y (Int.repr n)
  | _ => false end.
Definition eq_test n s :=
  match s with
  | Sifthenelse (Ebinop Oeq (Etempvar _ _) (Econst_int k _) _) _ _
  | Sset _ (Ecast (Ebinop Oeq (Etempvar _ _) (Econst_int k _) _) _) =>
    Int.eq k (Int.repr n)
  | _ => false end.
Definition check jp v talk obj change n t r :=
  body v t && body v r &&
  forallb (fun k => occurs (eq_test k) t) [67109952;128;127;108] &&
  occurs (b_test jp talk) r && occurs (call3 obj n false) r &&
  occurs (facing n) r && occurs (call3 change 4872 true) r.
Definition distance a b s :=
  match s with
  | Sset _ (Ecast (Ebinop Olt (Etempvar x _) (Etempvar y _) _) _) =>
    Pos.eqb x a && Pos.eqb y b
  | _ => false end.
Definition six k := Int.eq (Float32.to_bits k) (Int.repr 1086324736).
Definition pushing m v setter s :=
  match s with
  | Ssequence (Sset a e)
    (Sifthenelse (Ebinop Ogt (Etempvar b _) (Econst_single k _) _)
      (Scall None (Evar f _) [Etempvar u _;Econst_single l _]) Sskip) =>
    Aim1001.member m v e && Pos.eqb a b && Pos.eqb f setter &&
    Pos.eqb m u && six k && six l
  | _ => false end.
Module JM := jp_mario_actions_moving.
Module UM := us_mario_actions_moving.
Module JL := jp_surface_load.
Module UL := us_surface_load.
Definition code :=
  occurs (distance JL._marioDist JL._tangibleDist) (fn_body JL.f_load_object_collision_model) &&
  occurs (distance UL._marioDist UL._tangibleDist) (fn_body UL.f_load_object_collision_model) &&
  occurs (pushing JM._m JM._forwardVel JM._mario_set_forward_vel) (fn_body JM.f_push_or_sidle_wall) &&
  occurs (pushing UM._m UM._forwardVel UM._mario_set_forward_vel) (fn_body UM.f_push_or_sidle_wall) &&
  check true J._forwardVel J._mario_can_talk J._object_facing_mario J._set_mario_action
    14563 (fn_body J.f_mario_can_talk) (fn_body J.f_check_read_sign) &&
  check false U._forwardVel U._mario_can_talk U._object_facing_mario U._set_mario_action
    16384 (fn_body U.f_mario_can_talk) (fn_body U.f_check_read_sign) &&
  body jp_mario_actions_cutscene._forwardVel (fn_body jp_mario_actions_cutscene.f_act_reading_sign) &&
  body us_mario_actions_cutscene._forwardVel (fn_body us_mario_actions_cutscene.f_act_reading_sign).
Lemma code_ok : code = true.
Proof. vm_compute. reflexivity. Qed.

(** Sign center (3580,-5180), with 250 units of horizontal margin.
    Only static faces are decoded here. The sign has its own collision. *)
Definition near t :=
  (3330 <=? B.high B.px t) && (B.low B.px t <=? 3830) &&
  (-5430 <=? B.high B.z t) && (B.low B.z t <=? -4930) &&
  (5900 <=? B.high B.y t) && (B.low B.y t <=? 6500).
Definition row data j :=
  match B.decode data (Z.of_nat j) with
  | Some t => negb (near t) || ((B.low B.y t =? 6144) && (B.high B.y t =? 6144))
  | None => false end.
Definition room data := headers data && pair_at data (B.first 1126) 65 67 &&
  forallb (row data) (seq 0 1126).
Lemma flat data : room data = true ->
  forall i t, 0 <= i < 1126 -> B.decode data i = Some t -> near t = true ->
    B.low B.y t = 6144 /\ B.high B.y t = 6144.
Proof.
  unfold room. rewrite andb_true_iff. intros [_ D] i t I F N.
  rewrite forallb_forall in D. specialize (D (Z.to_nat i) ltac:(apply in_seq;lia)).
  unfold row in D. rewrite Z2Nat.id in D by lia. rewrite F,N in D.
  cbn [negb orb] in D. now rewrite andb_true_iff,!Z.eqb_eq in D.
Qed.

(** The panel looks along +X, so Mario's target is -16384.
    Project signed speed along facing before any other pushes. *)
Definition accepts n h := -32768 <= h <= 32767 /\
  -n <= short (-16384-h) <= n.
Lemma window n h : 0 <= n <= 16384 -> accepts n h ->
  -16384-n <= h <= -16384+n.
Proof.
  intros N [H A]. destruct (short_spec (-16384-h)) as [_ [q Q]]. lia.
Qed.
Definition east := forall h a b, accepts 14563 h -> lookup T11Facing.jp h a b ->
  forall v : R, (v <= -300 -> 375/8 <= v * real32 a)%R.
Lemma jp_east : east.
Proof.
  assert (D : sector T11Facing.jp (upper (word (-1105199104))) 2161 1822)
    by (vm_compute; reflexivity).
  intros h a b H [A _] v V. pose proof (window 14563 h ltac:(lia) H) as W.
  assert (I : 2161 <= index h <= 3982)
    by (unfold index; split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (high _ _ (use_sector _ _ _ _ _ _ D A ltac:(lia))
    ltac:(vm_compute; reflexivity)) as L.
  assert (R0 : real32 (word (-1105199104)) = (-10485760 / 67108864)%R)
    by (apply (Rail1177.scaled_exact _ (-10485760)); vm_compute; reflexivity).
  rewrite R0 in L. nra.
Qed.
(** XZ offsets from the panel. At a first contact in quarter four,
    a radius at most 50 sees the X walls only over the 89-unit span,
    or the Z walls over the 32-unit span. Earlier shifts, including
    differences between object and Mario positions, go in (p,q). *)
Local Open Scope R_scope.
Definition panel (x z : R) :=
  (-62 <= x <= 70 /\ -45 <= z <= 44) \/
  (-12 <= x <= 20 /\ -95 <= z <= 94).
Lemma reach x z u w :
  x*x + z*z < 150*150 -> panel u w ->
  (u-x)*(u-x) + (w-z)*(w-z) < 248*248.
Proof.
  intros H K. assert (L : u*u + w*w < 98*98) by (destruct K as [[A B0]|[A B0]]; nra).
  pose proof (Rle_0_sqr (98*x+150*u)) as A.
  pose proof (Rle_0_sqr (98*z+150*w)) as C. unfold Rsqr in A,C. nra.
Qed.
Definition approach (d slack : R) :=
  forall x z vx vz p q : R,
    x*x + z*z < 150*150 -> panel (x+vx+p) (z+vz+q) ->
    d*d <= vx*vx + vz*vz -> slack*slack < p*p + q*q.
Lemma approach_bound d k : 0 < k -> d = 248+k -> approach d k.
Proof.
  intros K -> x z vx vz p q H P V.
  pose proof (reach _ _ _ _ H P) as E.
  replace (x+vx+p-x) with (vx+p) in E by ring.
  replace (z+vz+q-z) with (vz+q) in E by ring.
  apply Rnot_le_lt. intro F.
  pose proof (Rmult_lt_compat_l _ _ _ K E).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ K) V).
  pose proof (Rmult_lt_compat_l _ _ _ (Rmult_lt_0_compat _ _ K K) E).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ K) F).
  pose proof (Rle_0_sqr (k*(vx+p)+248*p)) as A.
  pose proof (Rle_0_sqr (k*(vz+q)+248*q)) as C. unfold Rsqr in A,C. nra.
Qed.
Local Open Scope Z_scope.
Definition boundary := code = true /\ room EarlyGround.jp = true /\ room EarlyGround.us = true /\
  (forall n h, 0 <= n <= 16384 -> accepts n h -> -16384-n <= h <= -16384+n) /\
  east /\ approach 300 52 /\ approach 350 102.
Theorem checked : boundary.
Proof.
  split; [exact code_ok|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [exact window|].
  split; [exact jp_east|]. split; apply approach_bound; lra.
Qed.
End SignAccess.
Theorem sign_access_checked : SignAccess.boundary.
Proof. exact SignAccess.checked. Qed.
