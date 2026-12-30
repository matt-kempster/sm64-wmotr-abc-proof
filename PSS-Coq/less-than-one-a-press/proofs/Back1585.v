(** Can the airborne timer switch to freefall after bouncing on 1585?
    Clip downhill progress at 4060, just before the finish entrance.
    Beyond it even the lowest non-void support is bounded independently
    of wall pushes. The motion envelopes remain explicit hypotheses. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import RailGate Rail1177 T11Facing Mesh EarlyGround Brake868 RoryApproach
  RoryThird BoxStar NearFinish BounceClock.
Import PSSMesh ListNotations.
Module Back1585.
Module E := EarlyGround.
Module A := RoryApproach.
Local Open Scope R_scope.

(** Positions are projections onto the unrounded faces. The external
    allowance of two units in gap covers errors on the checked flights. *)
Definition slope d := forall x y z X Y Z0,
 E.projected A.floor1585 x y z -> RoryThird.live d X Y Z0 ->
 -4587<=Y /\ y-Y <= 456/4825*(Rmin 4060 Z0-z)+3/2.
Lemma slope_ok d : A.roads d=true -> NearFinish.room d=true ->
 face d 1585=Some A.floor1585 -> slope d.
Proof.
 intros R0 M F x y z X Y Z0 P L.
 pose proof (proj1 (NearFinish.room_geometry d M _ _ _ L)) as U.
 destruct L as (i&t&I&T&B&Q&Live).
 pose proof (A.road_drop_ok d R0 1585%Z _ x y z i t X Y Z0
   ltac:(simpl;auto) F P I T B Q Live) as D.
 pose proof (A.plane1585 _ _ _ P) as H.
 split;[exact U|]. unfold Rmin. destruct (Rle_dec 4060 Z0);lra.
Qed.

(** k counts completed movements since the bounce. Test a second
    allowance for faster flights losing 42 units of Z to facing. *)
Definition gate d := forall x y z X Y Z0 (k:Z) g,
 E.projected A.floor1585 x y z -> RoryThird.live d X Y Z0 ->
 (0<=k<=29)%Z ->
 Rmin 4060 Z0-z <= A.travel_at 251 (IZR k)+2 ->
 500<g -> g<=A.rise (IZR k)+y-Y+2 ->
 (15<=k<=17)%Z /\ -8463/2<y /\
 A.travel_at (495/2) (IZR k)+2 < Rmin 4060 Z0-z /\
 A.travel_at (2001/8) (IZR k)+2-42 < Rmin 4060 Z0-z.
Lemma gate_ok d : slope d -> gate d.
Proof.
 intros S x y z X Y Z0 k g P L K U G Gap.
 destruct (S _ _ _ _ _ _ P L) as [Floor Drop].
 unfold A.travel_at,A.rise in *.
 assert (J:(15<=k<=17)%Z).
 { destruct (Z_lt_ge_dec k 15) as [B|B].
   - assert (A0:(k<=14)%Z) by lia. apply IZR_le in A0. exfalso. nra.
   - destruct (Z_le_gt_dec k 17) as [C|C];[lia|].
     assert (A0:(18<=k)%Z) by lia. apply IZR_le in A0. exfalso. nra. }
 split;[exact J|].
 assert (k=15%Z \/ k=16%Z \/ k=17%Z) as Q by lia.
 destruct Q as [Q|[Q|Q]];subst k;repeat split;lra.
Qed.

(** +37.5 and -4 gravity. Through movement 29 the terminal cap
    has not shortened the sum. Grant half a unit of height error. *)
Definition windows := forall x y z X Y Z0 (k n:Z),
 E.projected A.floor1585 x y z -> -8463/2<y ->
 (15<=k<n)%Z -> (n<=29)%Z -> -1/2 <= Y-(y+A.rise (IZR n)) <= 1/2 ->
 BoxStar.ready X Y Z0 ->
 (23<=n<=26)%Z /\
 -4424-1/2-A.rise (IZR n)<=y< -4370+1/2-A.rise (IZR n) /\
 5653<Z0<5887 /\ 4825*(y+4490)=456*(3047-z).
Lemma windows_ok : windows.
Proof.
 intros x y z X Y Z0 k n P H T T0 V R.
 destruct (A.plane1585 _ _ _ P) as [L F].
 apply BoxStar.exact_target in R. destruct R as [D B].
 apply BoxStar.outer_ok in D. unfold BoxStar.low in B.
 split.
 - unfold A.rise in V.
   destruct (Z_lt_ge_dec n 23) as [A0|A0].
   + assert (C:(16<=n<=22)%Z) by lia. destruct C as [C E0].
     apply IZR_le in C,E0. exfalso. nra.
   + destruct (Z_le_gt_dec n 26) as [C|C];[lia|].
     assert (U:(27<=n)%Z) by lia. apply IZR_le in U. exfalso. nra.
 - split;[lra|exact (conj (proj2 D) F)].
Qed.
(** Specialize the generated-table method of RoryCosine to these
    departures. Allow 513 even for the truncation toward zero. *)
Module Turn.
Module F := T11Facing.
Local Open Scope Z_scope.

(** Cumulative lost Z relative to the forward speed caps, in tenths.
    Charge only for the first eight movements, then allow any direction. *)
Definition debt n :=
  if n <? 8 then
    match n with
    | 1 => 150 | 2 => 260 | 3 => 336 | 4 => 384
    | 5 => 410 | 6 => 420 | 7 => 420 | _ => 0 end
  else 420.
Definition loss i := debt i - debt (i-1).

Lemma small i : 1 <= i -> 0 <= loss i <= 415.
Proof.
  intros H. destruct (Z_lt_ge_dec 8 i).
  - unfold loss, debt. rewrite (proj2 (Z.ltb_ge i 8) ltac:(lia)), (proj2 (Z.ltb_ge (i-1) 8) ltac:(lia)). lia.
  - assert (i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8) by lia.
    repeat match goal with H : _ \/ _ |- _ => destruct H end; subst i; vm_compute; intuition congruence.
Qed.

(** The small cosines around -16384 need not fit the fixed-point scale.
    A comparison with one half suffices for them. *)
Definition half := word 1056964608.
Definition check k c :=
  match Rail1177.scaled c with
  | Some t => forallb (fun j =>
      let i := Z.of_nat j in
      (61386 + 513*i <? 16*k) ||
        (2500*t <=? (2500-loss i)*67108864)) (seq 1 8)
  | None => negb (Float32.cmp Clt half c)
  end.
Fixpoint scan k (d : list (init_data * init_data)) :=
  match d with
  | [] => true
  | p::r =>
    ((k <? 2815) || (4093 <? k) ||
     match snd p with Init_float32 c => check k c | _ => false end) &&
    scan (k+1) r
  end.

Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma scanned d k j a c :
  scan k d = true -> nth_error d j = Some (Init_float32 a, Init_float32 c) ->
  2815 <= k + Z.of_nat j <= 4093 -> check (k + Z.of_nat j) c = true.
Proof.
  revert k j. induction d as [|p r IH]; intros k [|j] S H L; try discriminate.
  - simpl in H. inversion H; subst p. apply andb_true_iff in S as [S _].
    rewrite !orb_true_iff, !Z.ltb_lt in S.
    replace (k + Z.of_nat 0) with k by lia. destruct S as [[S|S]|S]; [lia|lia|exact S].
  - simpl in H. apply andb_true_iff in S as [_ S].
    replace (k + Z.of_nat (Datatypes.S j)) with (k + 1 + Z.of_nat j) by lia.
    exact (IH _ _ S H ltac:(lia)).
Qed.

Definition bin yaw := Z.to_nat ((yaw mod 65536)/16).
Local Open Scope R_scope.

Lemma charge table i yaw a c :
  F.complete table = true -> scan 0 (F.dirs table) = true ->
  (1 <= i)%Z -> (-16384 - 513*i <= yaw <= -4150 + 513*i)%Z ->
  nth_error (F.dirs table) (bin yaw) = Some (Init_float32 a, Init_float32 c) ->
  real32 c <= 1 - IZR (loss i)/2500.
Proof.
  intros C S I Y H.
  destruct (F.entry_data F.road_boxes _ _ _ C (nth_error_In _ _ H)
    (or_introl eq_refl)) as [_ [B _]].
  apply F.unit in B as [Fc U].
  destruct (Z_lt_ge_dec 8 i).
  { assert (loss i = 0%Z) as E by (unfold loss, debt; rewrite (proj2 (Z.ltb_ge i 8) ltac:(lia)), (proj2 (Z.ltb_ge (i-1) 8) ltac:(lia)); lia).
    rewrite E. lra. }
  assert (D : (yaw mod 65536 = 65536+yaw)%Z).
  { symmetry. apply Z.mod_unique with (-1)%Z; lia. }
  assert (K : (2815 <= (65536+yaw)/16 <= 4093)%Z).
  { split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia. }
  unfold bin in H. rewrite D in H.
  pose proof (scanned _ _ _ _ _ S H ltac:(rewrite Z2Nat.id; lia)) as L.
  rewrite Z.add_0_l, Z2Nat.id in L by lia.
  unfold check in L. destruct (Rail1177.scaled c) as [t|] eqn:T.
  - rewrite forallb_forall in L. specialize (L (Z.to_nat i) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in L by lia.
    rewrite orb_true_iff, Z.ltb_lt, Z.leb_le in L.
    destruct L as [L|L].
    + pose proof (Z.mul_div_le (65536+yaw) 16 ltac:(lia)). lia.
    + apply IZR_le in L. rewrite !mult_IZR, minus_IZR in L.
      rewrite (Rail1177.scaled_exact _ _ T). lra.
  - apply negb_true_iff in L.
    assert (M : finite32 half) by (vm_compute; reflexivity).
    pose proof (F.no_lt _ _ M Fc L) as P.
    rewrite (Rail1177.scaled_exact half 33554432 eq_refl) in P.
    pose proof (IZR_le _ _ (proj2 (small _ I))). lra.
Qed.

(** Unwrap the yaw so crossing zero or a half turn is harmless. Each
    direction is looked up *after* steering. No additional sideways
    velocity is included in the sum. *)
Inductive path table : Z -> Z -> R -> Prop :=
| start : forall y, (-16384 <= y <= -4150)%Z -> path table 0%Z y 0
| move : forall n y dz y' a c v,
    path table n y dz ->
    (-513 <= y' - y <= 513)%Z ->
    nth_error (F.dirs table) (bin y') = Some (Init_float32 a, Init_float32 c) ->
    0 <= v <= (2001/8) + 4/25 * IZR (n+1) ->
    path table (n+1)%Z y' (dz + v * real32 c).

Definition projection table n dz := exists y, path table n y dz.
Definition cap n := (2001/8) * IZR n + 2/25 * IZR n * (IZR n + 1) - IZR (debt n)/10.

Lemma term i v c :
  (1 <= i)%Z -> 0 <= v <= (2001/8) + 4/25 * IZR i ->
  c <= 1 - IZR (loss i)/2500 ->
  v * c <= (2001/8) + 4/25 * IZR i - IZR (loss i)/10.
Proof.
  intros I [L U] C.
  pose proof (IZR_le _ _ I) as P.
  destruct (small _ I) as [H K]. apply IZR_le in H, K.
  apply Rle_trans with (((2001/8) + 4/25 * IZR i) * (1 - IZR (loss i)/2500)).
  - apply Rle_trans with (v * (1 - IZR (loss i)/2500)).
    + apply Rmult_le_compat_l; assumption.
    + apply Rmult_le_compat_r; lra.
  - nra.
Qed.

Lemma distance table n y dz :
  F.complete table = true -> scan 0 (F.dirs table) = true ->
  path table n y dz ->
  (0 <= n)%Z /\ (-16384 - 513*n <= y <= -4150 + 513*n)%Z /\
  0 <= IZR (debt n) /\ dz <= cap n.
Proof.
  intros C S H. induction H as [y Y|n y dz w a c v H [N [Y [D L]]] W J V].
  - unfold cap. change (debt 0) with 0%Z. repeat split; first [lia|lra].
  - pose proof (charge _ (n+1)%Z w _ _ C S ltac:(lia) ltac:(lia) J) as P.
    pose proof (term (n+1)%Z v (real32 c) ltac:(lia) V P) as Q.
    pose proof (IZR_le _ _ (proj1 (small (n+1) ltac:(lia)))) as M.
    unfold loss in M, Q. replace (n+1-1)%Z with n in M, Q by lia.
    rewrite minus_IZR in M, Q. unfold cap in L |- *.
    rewrite plus_IZR in Q |- *. repeat split; first [lia|lra|nra].
Qed.


Definition blocked d table := forall x y z X Y Z0 k g yaw dz,
 E.projected A.floor1585 x y z -> RoryThird.live d X Y Z0 ->
 (0<=k<=29)%Z -> path table k yaw dz ->
 Rmin 4060 Z0-z<=dz+2 -> g<=A.rise (IZR k)+y-Y+2 -> g<=500.
Lemma show_debt k : (15<=k<=17)%Z -> debt k=420%Z.
Proof. intro H. unfold debt. rewrite (proj2 (Z.ltb_ge k 8) ltac:(lia));reflexivity. Qed.
Lemma blocked_ok d table : gate d ->
 F.complete table=true -> scan 0 (F.dirs table)=true -> blocked d table.
Proof.
 intros G C S x y z X Y Z0 k g yaw dz P L K H D R.
 destruct (distance _ _ _ _ C S H) as [N [_ [B W]]].
 unfold cap in W. apply IZR_le in N.
 assert (U:Rmin 4060 Z0-z<=A.travel_at 251 (IZR k)+2)
   by (unfold A.travel_at;nra).
 destruct (Rle_dec g 500);[assumption|]. exfalso.
 destruct (G x y z X Y Z0 k g P L K U ltac:(lra) R) as [I [_ [_ J]]].
 rewrite (show_debt k I) in W. unfold A.travel_at in J. nra.
Qed.
End Turn.

Definition study d := face d 1585=Some A.floor1585 /\ slope d /\ gate d.
Lemma verify d : A.roads d=true -> NearFinish.room d=true ->
 face d 1585=Some A.floor1585 -> study d.
Proof.
 intros R0 M F. pose proof (slope_ok d R0 M F) as S.
 exact (conj F (conj S (gate_ok d S))).
Qed.
Definition boundary := BounceClock.source /\ study E.jp /\ study E.us /\ windows /\
 Turn.blocked E.jp T11Facing.jp /\ Turn.blocked E.us T11Facing.us.
Lemma checked : boundary.
Proof.
 destruct NearFinish.terrain as [_ [_ [J U]]].
 split;[exact BounceClock.source_ok|].
 assert (P:study E.jp) by (apply (verify _ A.roads_jp J);vm_compute;reflexivity).
 assert (Q:study E.us) by (apply (verify _ A.roads_us U);vm_compute;reflexivity).
 exact (conj P (conj Q (conj windows_ok
    (conj (Turn.blocked_ok _ _ (proj2 (proj2 P)) T11Facing.jp_ok Turn.jp_scan)
          (Turn.blocked_ok _ _ (proj2 (proj2 Q)) T11Facing.us_ok Turn.us_scan))))).
Qed.
End Back1585.
Theorem back1585_checked : Back1585.boundary.
Proof. exact Back1585.checked. Qed.
