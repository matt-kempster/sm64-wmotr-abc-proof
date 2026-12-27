(** T11 via uninterrupted airborne butt-slide steering. Compare two
    observed headings to two prepared targets, allowing arbitrary sticks.
    The speed and angle laws are conditional expressions. The Clight check
    records the timer/height guard, not a proof of action execution. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Clight Cop Floats Integers.
From PSS.Proofs Require Import Source RailGate GroundSource GroundSpeed
 T11Ground T11Facing Rail1177 Aim1001 YawDynamics RorySteering.
Import ListNotations.
Module AirLip.
Module F := T11Facing.
Module D := YawDynamics.
Module S := RorySteering.
Local Open Scope Z_scope.

(** In both builds the timer test and the height test together can
    transfer to freefall BEFORE update_air_with_turn. *)
Definition guard m timer pos floor setter turn fn :=
 match fn_body fn with
 | Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence (Sset a e) (Sset b (Ecast (Ebinop Oadd (Etempvar c _)
              (Econst_int one _) _) _)))
          (Sassign f (Etempvar d _)))
        (Sifthenelse (Ebinop Ogt (Etempvar g _) (Econst_int limit _) _)
          (Ssequence
            (Sset h (Ederef (Ebinop Oadd arr (Econst_int index _) _) _))
            (Ssequence (Sset i field)
              (Sset j (Ecast (Ebinop Ogt
                 (Ebinop Osub (Etempvar x _) (Etempvar y _) _)
                 (Econst_single z _) _) _))))
          (Sset k (Econst_int zero _))))
      (Sifthenelse (Etempvar l _)
        (Ssequence
          (Scall (Some r) (Evar setid _)
            [Etempvar p _; Econst_int action _; Econst_int arg _])
          (Sreturn (Some (Etempvar t _)))) Sskip))
    (Ssequence (Scall None (Evar u _) [Etempvar q _]) _) =>
   Aim1001.member m timer e && Aim1001.member m timer f &&
   Aim1001.member m pos arr && Aim1001.member m floor field &&
   Pos.eqb a c && Pos.eqb b d && Pos.eqb b g && Pos.eqb h x && Pos.eqb i y &&
   Pos.eqb j k && Pos.eqb j l && Pos.eqb r t && Pos.eqb p m && Pos.eqb q m &&
   Pos.eqb setid setter && Pos.eqb u turn &&
   Int.eq one (Int.repr 1) && Int.eq limit (Int.repr 30) &&
   Int.eq index (Int.repr 1) && D.bits z 1140457472 &&
   Int.eq zero (Int.repr 0) && Int.eq action (Int.repr 16779404) &&
   Int.eq arg (Int.repr 1)
 | _ => false end.
Module J := D.AJ.
Module U := D.AU.
Definition source :=
 guard J._m J._actionTimer J._pos J._floorHeight J._set_mario_action
       J._update_air_with_turn J.f_act_butt_slide_air &&
 guard U._m U._actionTimer U._pos U._floorHeight U._set_mario_action
       U._update_air_with_turn U.f_act_butt_slide_air.
Lemma source_ok : source = true.
Proof. vm_compute. reflexivity. Qed.

(** Reverse speed. A large negative cosine reduces drag, but then
    the same stick has too little sine for a sharp turn. *)
Definition pair p :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
   match Rail1177.scaled a, Rail1177.scaled c with
   | Some s, Some t => 179*Z.abs s - 150*t <=? 234*67108864
   | _,_ => S.small a || S.small c end
 | _ => false end.
Definition survey d := forallb pair (F.dirs d) = true.
Lemma jp : survey F.jp. Proof. vm_compute. reflexivity. Qed.
Lemma us : survey F.us. Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.
Lemma trade a c : finite32 a -> -1 <= real32 a <= 1 ->
 finite32 c -> -1 <= real32 c <= 1 ->
 pair (Init_float32 a,Init_float32 c) = true ->
 179*real32 a-150*real32 c <= 234 /\ -179*real32 a-150*real32 c <= 234.
Proof.
 intros A B C E H. unfold pair in H.
 destruct (Rail1177.scaled a) as [s|] eqn:X;
 destruct (Rail1177.scaled c) as [t|] eqn:Y.
 { apply Z.leb_le in H.
   assert (L:(179*s-150*t <= 234*67108864)%Z) by lia.
   assert (R:(-179*s-150*t <= 234*67108864)%Z) by lia.
   apply IZR_le in L,R. rewrite !minus_IZR, !mult_IZR in L,R.
   rewrite (Rail1177.scaled_exact _ _ X), (Rail1177.scaled_exact _ _ Y). lra. }
 all: apply orb_true_iff in H; destruct H as [H|H];
   [apply (S.tiny _ A) in H|apply (S.tiny _ C) in H]; lra.
Qed.

Lemma reverse_v v m c :
 finite32 v -> -1000 <= real32 v <= -36 -> finite32 m ->
 0 <= real32 m <= 1 -> finite32 c -> -1 <= real32 c <= 1 ->
 finite32 (D.air_v true v m c) /\
 real32 v + 2347/1000 + 3/2*real32 c*real32 m <= real32 (D.air_v true v m c) < 0.
Proof.
 intros V L M N C E.
 destruct S.constants as [G [Q [B T]]].
 destruct (exact_int 2 ltac:(lia)) as [O F0].
 destruct (T11Ground.plus13 _ _ V G ltac:(lra)) as [V1 [_ U1]].
 destruct (T11Ground.mul13 _ _ B C ltac:(nra)) as [V2 [_ U2]].
 rewrite T in U2.
 assert (B2:-2 <= real32 (Float32.mul S.boost c) <= 2) by lra.
 assert (B3:-2 <= real32 (Float32.mul S.boost c)*real32 m <= 2) by (split;nra).
 destruct (T11Ground.mul13 _ _ V2 M ltac:(lra)) as [V3 [_ U3]].
 destruct (T11Ground.plus13 _ _ V1 V3 ltac:(lra)) as [V4 [_ U4]].
 destruct (T11Ground.plus13 _ _ V4 F0 ltac:(lra)) as [V5 [_ U5]].
 pose proof (Rmult_le_compat_r _ _ _ (proj1 N) (proj1 U2)).
 split; [exact V5|].
 change (real32 v + 2347/1000 + 3/2*real32 c*real32 m <= real32 (Float32.add
   (Float32.add (Float32.add v S.drag) (Float32.mul (Float32.mul S.boost c) m))
    (single_int 2)) < 0).
 split; nra.
Qed.

(** As in RorySteering.tick, y and w are unwrapped angles. The allowance
    of 1.01 yaw units for conversion and rounding is an explicit premise. *)
Definition backward table y v w u :=
 exists ang a c m,
   S.lookup table ang a c /\
   finite32 v /\ -1000 <= real32 v <= -36 /\
   finite32 m /\ 0 <= real32 m <= 1 /\
   -101/100 <= IZR (w-y) - 512 * real32 a * real32 m <= 101/100 /\
   u = D.air_v true v m c.
Definition costs table := forall y v w u, backward table y v w u ->
 finite32 u /\ real32 u < 0 /\ (Z.abs (w-y) <= 513)%Z /\
 real32 v + 847/1000 <= real32 u /\
 real32 v + 179*IZR (Z.abs (w-y))/51200 <= real32 u.
Lemma costs_ok table : survey table -> S.tables table -> costs table.
Proof.
 intros R T y v w u (ang&a&c&m&H&V&L&M&N&W&->).
 destruct (T _ _ _ H) as [A [E [C [K _]]]].
 unfold survey in R. rewrite forallb_forall in R.
 specialize (R _ (nth_error_In _ _ H)).
 destruct (trade _ _ A E C K R) as [P Q].
 destruct (reverse_v _ _ _ V L M N C K) as [F [U B]].
 assert (Y:(Z.abs (w-y) <= 513)%Z).
 { assert (J:-514 < IZR (w-y) < 514) by (split;nra).
   destruct J as [J1 J2]. apply lt_IZR in J1,J2. lia. }
 split; [exact F|]. split; [exact B|]. split; [exact Y|].
 split; [nra|]. destruct (Z_le_gt_dec 0 (w-y)).
 - rewrite Z.abs_eq by lia.
   pose proof (Rmult_le_compat_r _ _ _ (proj1 N) P). nra.
 - rewrite Z.abs_neq, opp_IZR by lia.
   pose proof (Rmult_le_compat_r _ _ _ (proj1 N) Q). nra.
Qed.

Inductive flight (step : Z -> float32 -> Z -> float32 -> Prop)
                 (start:Z) (initial:float32) : Z -> Z -> float32 -> Prop :=
| begin_flight : flight step start initial 0%Z start initial
| more : forall n y v w u, flight step start initial n y v ->
         step y v w u -> flight step start initial (n+1)%Z w u.
Definition reverse_bound table := forall x b n y v,
 flight (backward table) x b n y v ->
 (Z.abs (y-x) <= 513*n)%Z /\
 real32 b + 847/1000*IZR n <= real32 v /\
 real32 b + 179*IZR (Z.abs (y-x))/51200 <= real32 v.
Lemma reverse_ok table : costs table -> reverse_bound table.
Proof.
 intros H x b n y v P. induction P as [|n y v w u P [A [B C]] K].
 - rewrite Z.sub_diag, Z.abs_0. split; [lia|split;lra].
 - destruct (H _ _ _ _ K) as [_ [_ [T [L R]]]].
   split; [lia|]. split; [rewrite plus_IZR; lra|].
   assert (D:(Z.abs (w-x) <= Z.abs (y-x)+Z.abs (w-y))%Z) by lia.
   apply IZR_le in D. rewrite plus_IZR in D. lra.
Qed.
Definition forward_bound table := forall x b n y v,
 flight (S.tick table) x b n y v ->
 (Z.abs (y-x) <= 513*n)%Z /\
 real32 v <= real32 b + 4/25*IZR n /\
 real32 v + IZR (Z.abs (y-x))/256 <= real32 b + 29/25*IZR n.
Lemma forward_ok table : S.costs table -> forward_bound table.
Proof.
 intros H x b n y v P. induction P as [|n y v w u P [A [B C]] K].
 - rewrite Z.sub_diag, Z.abs_0. split; [lia|split;lra].
 - destruct (H _ _ _ _ K) as [_ [_ [T [L R]]]].
   split; [lia|]. split; [rewrite plus_IZR; lra|].
   assert (D:(Z.abs (w-x) <= Z.abs (y-x)+Z.abs (w-y))%Z) by lia.
   apply IZR_le in D. rewrite plus_IZR in D. rewrite plus_IZR. lra.
Qed.

(** Assume the timer starts at zero and does not wrap. The gap is the
    actual float subtraction result before each attempted update. *)
Definition allowed (gap:Z -> R) (n:Z) :=
 forall i, (1 <= i <= n)%Z -> (i <= 30)%Z \/ gap i <= 500.
Definition targets table :=
 (forall b n k v gap,
   flight (backward table) (-24158)%Z b n (-7554 + 65536*k)%Z v ->
   real32 v <= -3142113/10000 -> allowed gap n ->
   (33 <= n)%Z /\ real32 b <= -37226/100 /\
   forall i, (31 <= i <= 33)%Z -> gap i <= 500) /\
 (forall b n k v,
   flight (S.tick table) (-9467)%Z b n (-20470 + 65536*k)%Z v ->
   real32 v >= 3172113/10000 -> (n <= 30)%Z ->
   (22 <= n)%Z /\ 32539/100 <= real32 b).
Lemma target_ok table : reverse_bound table -> forward_bound table -> targets table.
Proof.
 intros R F. split.
 - intros b n k v gap P V G.
   destruct (R _ _ _ _ _ P) as [A [_ B]].
   assert (D:(16604 <= Z.abs (-7554+65536*k - -24158))%Z) by lia.
   assert (N:(33 <= n)%Z) by lia. apply IZR_le in D.
   split; [exact N|]. split; [lra|].
   intros i I. destruct (G i ltac:(lia)); [lia|assumption].
 - intros b n k v P V N.
   destruct (F _ _ _ _ _ P) as [A [_ B]].
   assert (D:(11003 <= Z.abs (-20470+65536*k - -9467))%Z) by lia.
   split; [lia|]. apply IZR_le in D,N. lra.
Qed.

Definition result table := costs table /\ reverse_bound table /\
 forward_bound table /\ targets table.
Lemma result_ok table : survey table -> S.result table -> result table.
Proof.
 intros H [T [C _]].
 pose proof (costs_ok table H T) as K.
 pose proof (reverse_ok table K) as R.
 pose proof (forward_ok table C) as F.
 exact (conj K (conj R (conj F (target_ok table R F)))).
Qed.
Definition boundary := source = true /\ D.code = true /\ result F.jp /\ result F.us.
Theorem checked : boundary.
Proof.
 destruct S.checked as [A B].
 exact (conj source_ok (conj D.source_checked
    (conj (result_ok _ jp A) (result_ok _ us B)))).
Qed.
End AirLip.
Theorem air_lip_checked : AirLip.boundary.
Proof. exact AirLip.checked. Qed.
