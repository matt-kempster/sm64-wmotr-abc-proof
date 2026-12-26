(** The stick that buys yaw cannot also supply full acceleration.
    Check both coordinate bounds on the generated direction tables. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate GroundSource GroundSpeed
 T11Ground T11Facing Rail1177 RoryCosine.
Import ListNotations.

Module RorySteering.
Module F := T11Facing.
Module C := RoryCosine.
Local Open Scope Z_scope.

Definition quarterf := word 1048576000.
Definition small a :=
 negb (Float32.cmp Clt quarterf a) &&
 negb (Float32.cmp Clt a (Float32.neg quarterf)).
Definition trade a c :=
 match Rail1177.scaled a, Rail1177.scaled c with
 | Some s, Some t => 4*Z.abs s + 3*t <=? 5*67108864+512
 | _,_ => small a || small c
 end.

(** Distance of the facing from positive Z, with wraparound. *)
Definition dist y := Z.min (y mod 65536) (65536 - y mod 65536).
Definition clip y := Z.min 12800 (dist y).
Definition tangent k c :=
 let b := clip (16*k) in
 match Rail1177.scaled c with
 | Some t => t*248000000 <=? (248000000-b*b)*67108864
 | None => small c end.
Definition row k p :=
 match p with
 | (Init_float32 a, Init_float32 c) => trade a c && tangent k c
 | _ => false end.
Fixpoint survey k (tab:list (init_data * init_data)) :=
 match tab with
 | [] => true
 | p::r => row k p && survey (k+1) r end.

Lemma jp : survey 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : survey 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma pick tab i k p : survey k tab = true -> nth_error tab i = Some p ->
 row (k + Z.of_nat i) p = true.
Proof.
 revert k i. induction tab as [|q r IH]; intros k [|i] H D; try discriminate.
 - inversion D; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1 + Z.of_nat i) by lia. exact (IH _ _ H D).
Qed.

Lemma distance y : 0 <= dist y <= 32768.
Proof. unfold dist. pose proof (Z.mod_pos_bound y 65536 ltac:(lia)). lia. Qed.
Lemma clipped y : 0 <= clip y <= 12800.
Proof. unfold clip. pose proof (distance y). lia. Qed.
Lemma lipschitz x y : dist x - dist y <= Z.abs (x-y).
Proof.
 unfold dist.
 pose proof (Z.mod_pos_bound x 65536 ltac:(lia)).
 pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
 pose proof (Z.div_mod x 65536 ltac:(lia)).
 pose proof (Z.div_mod y 65536 ltac:(lia)).
 destruct (Z.compare_spec (x/65536) (y/65536)); lia.
Qed.
Lemma trunc y :
 clip y <= clip (16 * Z.of_nat (C.bin y)) + 15.
Proof.
 unfold clip, C.bin, dist. pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
 pose proof (Z.div_mod (y mod 65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (y mod 65536) 16 ltac:(lia)).
 rewrite Z2Nat.id by lia.
 rewrite (Z.mod_small (16 * (y mod 65536 / 16)) 65536) by lia. lia.
Qed.

Local Open Scope R_scope.
Lemma tiny a : finite32 a -> small a = true -> -1/4 <= real32 a <= 1/4.
Proof.
 intros A H. unfold small in H. rewrite andb_true_iff,!negb_true_iff in H.
 assert (Q:finite32 quarterf) by (vm_compute;reflexivity).
 assert (V:real32 quarterf=1/4).
 { rewrite (Rail1177.scaled_exact quarterf 16777216 eq_refl). lra. }
 destruct H as [B D]. pose proof (F.no_lt _ _ Q A B).
 pose proof (F.no_lt _ _ A (neg_finite _ Q) D). rewrite neg_value in *. lra.
Qed.

Definition budget a c :=
 3/2*real32 c + 2*real32 a <= 250001/100000 /\
 3/2*real32 c - 2*real32 a <= 250001/100000.
Lemma trade_ok a c :
 finite32 a -> -1 <= real32 a <= 1 -> finite32 c -> -1 <= real32 c <= 1 ->
 trade a c = true -> budget a c.
Proof.
 intros A B D E H. unfold trade in H. unfold budget.
 destruct (Rail1177.scaled a) as [s|] eqn:S;
 destruct (Rail1177.scaled c) as [t|] eqn:T.
 { apply Z.leb_le in H.
   assert (U:(4*s+3*t <= 5*67108864+512)%Z) by lia.
   assert (V:(-4*s+3*t <= 5*67108864+512)%Z) by lia.
   apply IZR_le in U, V. rewrite !plus_IZR, !mult_IZR in U,V.
   rewrite (Rail1177.scaled_exact _ _ S), (Rail1177.scaled_exact _ _ T). lra. }
 all: apply orb_true_iff in H; destruct H as [H|H];
   [apply (tiny _ A) in H|apply (tiny _ D) in H]; lra.
Qed.

Lemma curve k c : finite32 c -> tangent k c = true ->
 let d := IZR (clip (16*k)) in real32 c <= 1 - d*d/248000000.
Proof.
 intros D H. unfold tangent in H. cbn zeta in H |- *.
 destruct (Rail1177.scaled c) as [t|] eqn:T.
 - apply Z.leb_le in H. apply IZR_le in H. rewrite !mult_IZR, minus_IZR, mult_IZR in H.
   rewrite (Rail1177.scaled_exact _ _ T). lra.
 - destruct (clipped (16*k)) as [L U]. apply IZR_le in L,U.
   apply (tiny _ D) in H. nra.
Qed.

Definition lookup table y a c :=
 nth_error (F.dirs table) (C.bin y) = Some (Init_float32 a, Init_float32 c).
Definition tables table := forall y a c, lookup table y a c ->
 finite32 a /\ -1 <= real32 a <= 1 /\ finite32 c /\ -1 <= real32 c <= 1 /\
 budget a c /\ (let d := IZR (clip (16*Z.of_nat (C.bin y))) in
                real32 c <= 1-d*d/248000000).
Lemma tables_ok table :
 F.complete table = true -> survey 0 (F.dirs table) = true -> tables table.
Proof.
 intros H S y a c L. unfold lookup in L.
 destruct (F.entry_data F.road_boxes _ _ _ H (nth_error_In _ _ L)
    (or_introl eq_refl)) as [A [D _]].
 apply F.unit in A as [A B]. apply F.unit in D as [D E].
 pose proof (pick _ _ _ _ S L) as P. rewrite Z.add_0_l in P.
 unfold row in P. apply andb_true_iff in P as [U V].
 exact (conj A (conj B (conj D (conj E
    (conj (trade_ok _ _ A B D E U) (curve _ _ D V)))))).
Qed.

(** Speed update in the high positive branch of update_air_with_turn.
    The subtractions are written as addition of a negated operand.
    The stick magnitude is the already normalized binary32 number.
    We allow 1.01 yaw units for the float calculation and conversion
    back to an integer. An unwrapped representative handles sign wrap. *)
Definition drag := word 1051931443.
Definition boost := word 1069547520.
Definition airspeed v c m :=
  Float32.add
   (Float32.add (Float32.add v (Float32.neg drag))
    (Float32.mul (Float32.mul boost c) m))
   (Float32.neg (single_int 1)).
Definition tick table y v w u :=
 exists ang a c m,
   lookup table ang a c /\
   finite32 v /\ 36 <= real32 v <= 512 /\
   finite32 m /\ 0 <= real32 m <= 1 /\
   -101/100 <= IZR (w-y) - 512 * real32 a * real32 m <= 101/100 /\
   u = airspeed v c m.

Lemma constants :
 finite32 drag /\ 34999/100000 <= real32 drag <= 35001/100000 /\
 finite32 boost /\ real32 boost = 3/2.
Proof.
 split; [vm_compute;reflexivity|].
 split; [rewrite (Rail1177.scaled_exact drag 23488102 eq_refl);lra|].
 split; [vm_compute;reflexivity|].
 rewrite (Rail1177.scaled_exact boost 100663296 eq_refl). lra.
Qed.

Lemma speed_estimate v c m :
 finite32 v -> 36 <= real32 v <= 512 ->
 finite32 m -> 0 <= real32 m <= 1 ->
 finite32 c -> -1 <= real32 c <= 1 ->
 finite32 (airspeed v c m) /\
 0 <= real32 (airspeed v c m) /\
 real32 (airspeed v c m) <= real32 v - 1347/1000 + 3/2*real32 c*real32 m.
Proof.
 intros V L M N D E.
 destruct constants as [G [Q [B T]]].
 destruct (exact_int 1 ltac:(lia)) as [O F0].
 pose proof (neg_value drag) as H.
 pose proof (neg_value (single_int 1)) as J.
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [V1 [_ U1]].
 destruct (T11Ground.mul13 _ _ B D ltac:(nra)) as [V2 [_ U2]].
 rewrite T in U2.
 assert (B2:-2 <= real32 (Float32.mul boost c) <= 2) by lra.
 assert (B3:-2 <= real32 (Float32.mul boost c)*real32 m <= 2) by (split;nra).
 destruct (T11Ground.mul13 _ _ V2 M ltac:(lra)) as [V3 [_ U3]].
 destruct (T11Ground.plus13 _ _ V1 V3 ltac:(lra)) as [V4 [_ U4]].
 destruct (T11Ground.plus13 _ _ V4 (neg_finite _ F0) ltac:(lra)) as [V5 [_ U5]].
 pose proof (Rmult_le_compat_r _ _ _ (proj1 N) (proj2 U2)).
 unfold airspeed. split; [exact V5|]. split; nra.
Qed.

Definition costs table := forall y v w u, tick table y v w u ->
 finite32 u /\ 0 <= real32 u /\
 (Z.abs (w-y) <= 513)%Z /\
 real32 u <= real32 v+4/25 /\
 real32 u + IZR (Z.abs (w-y))/256 <= real32 v+29/25.
Lemma costs_ok table : tables table -> costs table.
Proof.
 intros H y v w u (ang&a&c&m&D&V&L&M&N&W&->).
 destruct (H _ _ _ D) as [A [E [C0 [K [[P Q] _]]]]].
 destruct (speed_estimate _ _ _ V L M N C0 K) as [G [R U]].
 assert (Y:(Z.abs (w-y) <= 513)%Z).
 { assert (J:-514 < IZR (w-y) < 514) by (split;nra).
   destruct J as [J1 J2]. apply lt_IZR in J1,J2. lia. }
 split; [exact G|]. split; [exact R|]. split; [exact Y|].
 split; [nra|]. destruct (Z_le_gt_dec 0 (w-y)) as [B|B].
 - rewrite Z.abs_eq by lia.
   pose proof (Rmult_le_compat_r _ _ _ (proj1 N) P). nra.
 - rewrite Z.abs_neq, opp_IZR by lia.
   pose proof (Rmult_le_compat_r _ _ _ (proj1 N) Q). nra.
Qed.

(** The first leg may change the stick on every update. *)
Inductive approach (table:list init_data) : Z -> Z -> float32 -> Prop :=
| launch : forall y v, (24000 <= dist y)%Z -> 0 <= real32 v <= 274 ->
                approach table 0%Z y v
| turn : forall n y v w u, approach table n y v -> tick table y v w u ->
                approach table (n+1)%Z w u.
Definition cap y := 463/2 + IZR (clip y) / 256.
Lemma before table n y v : costs table -> approach table n y v ->
 (0 <= n)%Z /\ 0 <= real32 v /\
 real32 v <= 274+4/25*IZR n /\
 real32 v-IZR (dist y)/256 <= 274-24000/256+29/25*IZR n.
Proof.
 intros H P. induction P as [y v D V|n y v w u P [N [V [U A]]] K].
 - apply IZR_le in D. repeat split; first [lia|lra].
 - destruct (H _ _ _ _ K) as [_ [L [_ [T J]]]].
   pose proof (lipschitz y w) as Y.
   replace (Z.abs (y-w)) with (Z.abs (w-y)) in Y by lia. apply IZR_le in Y. rewrite minus_IZR in Y.
   rewrite plus_IZR. repeat split; first [lia|lra].
Qed.

Definition arrival table := forall n y v, approach table n y v ->
 (n <= 44)%Z -> 0 <= real32 v <= cap y.
Lemma arrival_ok table : costs table -> arrival table.
Proof.
 intros H n y v P N.
 destruct (before _ _ _ _ H P) as [_ [L [V W]]]. apply IZR_le in N.
 unfold cap,clip. destruct (Z_le_gt_dec 12800 (dist y)).
 - rewrite Z.min_l by lia. lra.
 - rewrite Z.min_r by lia. lra.
Qed.

Definition result table := tables table /\ costs table /\ arrival table.
Lemma result_ok table : tables table -> result table.
Proof. intro H. exact (conj H (conj (costs_ok _ H) (arrival_ok _ (costs_ok _ H)))). Qed.
Definition boundary := result F.jp /\ result F.us.
Theorem checked : boundary.
Proof. exact (conj (result_ok _ (tables_ok _ F.jp_ok jp))
                   (result_ok _ (tables_ok _ F.us_ok us))). Qed.
End RorySteering.
