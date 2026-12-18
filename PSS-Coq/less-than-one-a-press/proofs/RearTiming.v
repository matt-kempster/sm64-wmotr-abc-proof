(** Walk from the floor 982 rear landing. Bound progress down the
    corridor even granting the final 14-step turn. No restriction on
    the individual stick or camera inputs beyond these motion bounds. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate T11Facing SecondTurn Shortcut1194 RearWalk InsideRail.
Module RearTiming.
Import Shortcut1194.
Local Open Scope Z_scope.
Definition caps d :=
  sector d (upper (word 0)) 3072 1025 /\
  sector d (upper (word 1045430272)) 4096 129 /\
  sector d (upper (word 1053294592)) 4224 129 /\
  sector d (upper (word 1058013184)) 4352 129 /\
  sector d (upper (word 1060634624)) 4480 129 /\
  sector d (upper (word 1062731776)) 4608 129 /\
  sector d (upper (word 1064304640)) 4736 129.
Definition turns (p:Z -> Z) :=
  p 0 = 0 /\ (forall i, 1 <= i <= 14 -> -2048 <= p i - p (i-1) <= 2048) /\
  -5824 <= SecondTurn.short (-32768+p 14) <= -5504.

Lemma range p : turns p ->
  forall i, 1 <= i <= 14 -> 2048*i-1728 <= p i <= 2048*i.
Proof.
  intros [I [D H]].
  destruct (SecondTurn.short_spec (-32768+p 14)) as [_ [j E]].
  pose proof (D 1 ltac:(lia)) as D1.
  pose proof (D 2 ltac:(lia)) as D2.
  pose proof (D 3 ltac:(lia)) as D3.
  pose proof (D 4 ltac:(lia)) as D4.
  pose proof (D 5 ltac:(lia)) as D5.
  pose proof (D 6 ltac:(lia)) as D6.
  pose proof (D 7 ltac:(lia)) as D7.
  pose proof (D 8 ltac:(lia)) as D8.
  pose proof (D 9 ltac:(lia)) as D9.
  pose proof (D 10 ltac:(lia)) as D10.
  pose proof (D 11 ltac:(lia)) as D11.
  pose proof (D 12 ltac:(lia)) as D12.
  pose proof (D 13 ltac:(lia)) as D13.
  pose proof (D 14 ltac:(lia)) as D14.
  change (-2048 <= p 1 - p 0 <= 2048) in D1.
  change (-2048 <= p 2 - p 1 <= 2048) in D2.
  change (-2048 <= p 3 - p 2 <= 2048) in D3.
  change (-2048 <= p 4 - p 3 <= 2048) in D4.
  change (-2048 <= p 5 - p 4 <= 2048) in D5.
  change (-2048 <= p 6 - p 5 <= 2048) in D6.
  change (-2048 <= p 7 - p 6 <= 2048) in D7.
  change (-2048 <= p 8 - p 7 <= 2048) in D8.
  change (-2048 <= p 9 - p 8 <= 2048) in D9.
  change (-2048 <= p 10 - p 9 <= 2048) in D10.
  change (-2048 <= p 11 - p 10 <= 2048) in D11.
  change (-2048 <= p 12 - p 11 <= 2048) in D12.
  change (-2048 <= p 13 - p 12 <= 2048) in D13.
  change (-2048 <= p 14 - p 13 <= 2048) in D14.
  intros i L. assert (K : i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/ i=10 \/ i=11 \/ i=12 \/ i=13 \/ i=14) by lia.
  repeat destruct K as [K|K]; subst; lia.
Qed.

Local Open Scope R_scope.
(** z is the observed Z after adding back any net progress from pushes,
    rounding or independent velocity. t is the backward travel along
    the table direction including the ground scale. *)
Definition walk (d:list init_data) (p:Z -> Z) (z:Z -> R) :=
  forall i, (1 <= i <= 14)%Z ->
  exists b t, nth_error d (Z.to_nat (3072 + p i / 16)) = Some (Init_float32 b) /\
    0 <= t <= 385 /\ z (i-1)%Z - z i <= t * real32 b.

Ltac cost p z B W i S w k :=
  let j := eval compute in (i-1)%Z in
  let H := fresh in
  assert (H : z j - z i <= 385 * (k/64)) by
    (clear - B W S;
     destruct (W i ltac:(lia)) as [b [t [F [T M]]]];
     specialize (B i ltac:(lia));
     pose proof (Z.div_mod (p i) 16 ltac:(lia)) as C;
     pose proof (Z.mod_pos_bound (p i) 16 ltac:(lia)) as D;
     pose proof (high _ _ (use_sector _ _ _ _ _ _ S F ltac:(lia))
       ltac:(vm_compute; reflexivity)) as R;
     assert (U : real32 (word w) = k/64) by (change (real32 (word w) = k/64); unfold real32, word; vm_compute; try reflexivity; lra);
     rewrite U in R;
     pose proof (Rmult_le_compat_l t _ _ (proj1 T) R);
     change (z j - z i <= t*real32 b) in M; lra).

Definition maximum d := forall p z, turns p -> walk d p z ->
  z 0%Z - z 14%Z <= 45045/32 /\
  forall actual, z 0%Z = 6475 -> actual <= 3000 -> 2067 < z 14%Z - actual.
Lemma limit d : caps d -> maximum d.
Proof.
  intros [S0 [S1 [S2 [S3 [S4 [S5 S6]]]]]] p z A W.
  pose proof (range _ A) as B.
  cost p z B W 1%Z S0 0%Z 0.
  cost p z B W 2%Z S0 0%Z 0.
  cost p z B W 3%Z S0 0%Z 0.
  cost p z B W 4%Z S0 0%Z 0.
  cost p z B W 5%Z S0 0%Z 0.
  cost p z B W 6%Z S0 0%Z 0.
  cost p z B W 7%Z S0 0%Z 0.
  cost p z B W 8%Z S0 0%Z 0.
  cost p z B W 9%Z S1 1045430272%Z 13.
  cost p z B W 10%Z S2 1053294592%Z 25.
  cost p z B W 11%Z S3 1058013184%Z 36.
  cost p z B W 12%Z S4 1060634624%Z 46.
  cost p z B W 13%Z S5 1062731776%Z 54.
  cost p z B W 14%Z S6 1064304640%Z 60.
  split; [lra|intros; lra].
Qed.

Definition boundary :=
  (RearWalk.room InsideRail.jp && RearWalk.room InsideRail.us) = true /\
  (forall p, turns p -> forall i, (1 <= i <= 14)%Z ->
      (2048*i-1728 <= p i <= 2048*i)%Z) /\
  maximum T11Facing.jp /\ maximum T11Facing.us.
Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [exact range|].
  split; apply limit; unfold caps; repeat split; vm_compute; reflexivity.
Qed.
End RearTiming.
