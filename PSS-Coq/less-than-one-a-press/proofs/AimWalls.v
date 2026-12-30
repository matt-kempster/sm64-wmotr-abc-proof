(** Ordinary last wall before the 1220/1541 launch cells. This
    excludes a whole sector of trajectories even if the direction
    varies after the turn. The supported wall exit, the radius-50
    offset and the bound on additional displacement are premises.
    The conclusion is independent of whether a slide is available. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate Brake868 InsideRail
 WallOrders T11Facing RoryCosine RorySteering SkipPinData PinLastWall.
Import PSSMesh ListNotations.
Module AimWalls.
Module B := Brake868.
Module L := PinLastWall.
Module W := WallOrders.
Module F := T11Facing.
Module D := SkipPinData.
Local Open Scope Z_scope.

(** Check each generated pair in the sector. The unsigned direction
    indices are 2508 through 3025, each covering sixteen yaw values. *)
Definition sector yaw := -25408<=yaw<= -17121.
Definition check k (p:init_data*init_data) :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i,Some j =>
      (k<?2508) || (3025<?k) || ((20*i<=?17*j) && (14*j<=?i))
   | _,_ => false end
 | _ => false end.
Fixpoint scan k (d:list (init_data*init_data)) :=
 match d with [] => true | p::r => check k p && scan (k+1) r end.
Lemma checked_at d k i p : scan k d=true -> nth_error d i=Some p ->
 check (k+Z.of_nat i) p=true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T; try discriminate.
 - simpl in T. inversion T; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1+Z.of_nat i) by lia. exact (IH _ _ H T).
Qed.

(** A radius-50 wall exit can only start the approach if it is
    east and uphill of the target and within the two extreme rays.
    The lower bound on Z also places it in the region where the
    existing upper-road support proof puts X below 2276. *)
Definition outside (p:Z*triangle) :=
 let t:=snd p in
 let '(a,b):=L.xspan t in let '(l,h):=L.zspan t in
 (B.high B.y t <? -1965) || (-1600 <? B.low B.y t) ||
 (b <? 1460) || (h <? -2805) || (2276 <? a) ||
 (-1780 <? l) || (40784 <? a-14*h).
Definition clear d := forallb outside (W.walls d)=true.
Lemma surveys : clear InsideRail.jp /\ clear InsideRail.us /\
 scan 0 (F.dirs F.jp)=true /\ scan 0 (F.dirs F.us)=true.
Proof.
 split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|].
 split;vm_compute;reflexivity.
Qed.

Local Open Scope R_scope.
Definition cone dx dz := 20*dx<=17*dz /\ 14*dz<=dx.
Lemma direction table y a c : scan 0 (F.dirs table)=true ->
 RorySteering.lookup table y a c -> sector y -> cone (real32 a) (real32 c).
Proof.
 intros H L0 Y. unfold RorySteering.lookup in L0.
 pose proof (checked_at _ _ _ _ H L0) as M. rewrite Z.add_0_l in M.
 unfold check in M. destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !orb_true_iff,andb_true_iff,!Z.leb_le,!Z.ltb_lt in M.
 unfold RoryCosine.bin in M. unfold sector in Y.
 pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
 pose proof (Z.div_mod y 65536 ltac:(lia)).
 pose proof (Z.div_mod (y mod 65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (y mod 65536) 16 ltac:(lia)).
 rewrite Z2Nat.id in M by (apply Z.div_pos;lia).
 destruct M as [M|[U V]];[lia|].
 rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
 apply IZR_le in U,V.
 rewrite !mult_IZR in U. rewrite mult_IZR in V.
 unfold cone. split;lra.
Qed.

(** Count any number of full or partial movements. Each term uses a
    nonnegative distance in the current travel direction. Negative
    forward speeds require the direction of motion, not facing. *)
Inductive path (table:list init_data) : R -> R -> Prop :=
 | origin : path table 0 0
 | leg dx dz yaw a c s :
    path table dx dz -> RorySteering.lookup table yaw a c ->
    sector yaw -> 0<=s ->
    path table (dx+s*real32 a) (dz+s*real32 c).
Lemma combine table dx dz : scan 0 (F.dirs table)=true ->
 path table dx dz -> cone dx dz.
Proof.
 intros S P. induction P as [|dx dz y a c s P I K Y D0].
 - unfold cone. split;lra.
 - destruct (direction _ _ _ _ S K Y) as [U V].
   pose proof (Rmult_le_compat_l s _ _ D0 U) as P0.
   pose proof (Rmult_le_compat_l s _ _ D0 V) as P1.
   destruct I as [A B0]. unfold cone. split;nra.
Qed.

Definition rectangle u v := 1464<=u<=1510 /\ -2801<=v<= -2770.
Definition excluded d table := forall i t x z dx dz u v,
 In (i,t) (W.walls d) -> L.offset t x z -> L.supported d x z ->
 path table dx dz -> rectangle u v ->
 4<Rabs (u-(x+dx)) \/ 4<Rabs (v-(z+dz)).
Lemma obstruction d table : L.floors d -> clear d ->
 scan 0 (F.dirs table)=true -> excluded d table.
Proof.
 intros F0 C S i t x z dx dz u v I O T P [U V].
 destruct (combine _ _ _ S P) as [A H].
 destruct (Rlt_dec 4 (Rabs (u-(x+dx)))) as [J|J];[left;exact J|right].
 destruct (Rlt_dec 4 (Rabs (v-(z+dz)))) as [K|K];[exact K|exfalso].
 pose proof (Rle_abs (u-(x+dx))) as Xp. pose proof (Rle_abs (-(u-(x+dx)))) as H1.
 rewrite Rabs_Ropp in H1.
 pose proof (Rle_abs (v-(z+dz))) as Zp. pose proof (Rle_abs (-(v-(z+dz)))) as H2.
 rewrite Rabs_Ropp in H2.
 pose proof (L.east _ _ _ F0 T ltac:(lra)) as E.
 destruct (L.envelope _ _ _ O) as [[Y Y0] [X Z0]].
 unfold clear in C. apply (proj1 (forallb_forall _ _) C) in I.
 unfold outside in I. cbn [snd] in I.
 destruct (L.xspan t) as [a b]. destruct (L.zspan t) as [l h].
 cbn [fst snd] in X,Z0.
 rewrite !orb_true_iff,!Z.ltb_lt in I.
 destruct I as [[[[[[I|I]|I]|I]|I]|I]|I]; try lia;
   apply IZR_lt in I;rewrite ?minus_IZR,?mult_IZR in I;lra.
Qed.

Definition boundary := W.both /\ excluded InsideRail.jp F.jp /\ excluded InsideRail.us F.us.
Theorem checked : boundary.
Proof.
 destruct surveys as [J [U [P Q]]].
 exact (conj W.both_checked (conj (obstruction _ _ L.jp_floors J P)
                                 (obstruction _ _ L.us_floors U Q))).
Qed.
End AimWalls.
Theorem aim_walls_checked : AimWalls.boundary.
Proof. exact AimWalls.checked. Qed.
