(** Can a fast arch flight turn onto the high inner rail at the tunnel?
    Work from a full airborne update, allowing a partial final movement.
    The floor at the checkpoint can be any upward face in either mesh. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  T11Ground T11Facing EarlyGround Rail1177 Brake868 RoryCosine RorySteering.
Import ListNotations PSSMesh.

Module RoryRail.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module K := RorySteering.
Local Open Scope Z_scope.

Definition xy p := B.px p + B.z p.
Definition xzz p := xy p + B.z p.
Definition tilt p := xy p - 4*(B.y p+3630).
Definition separator t :=
 (B.y (normal t) <=? 0) || (B.low B.y t >? -3630) || (B.high B.y t <? -4155) ||
 (B.high B.px t <=? -5599) || (B.high B.z t <=? -3660) ||
 (B.high xy t <=? -8700) || (B.high tilt t <=? -8700) ||
 (B.high xzz t <=? -12360).
Definition mesh d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with Some t => separator t | _ => false end) (seq 0 1126).
Lemma jp_mesh : mesh E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_mesh : mesh E.us = true. Proof. vm_compute. reflexivity. Qed.

Definition rail1 : triangle :=
 ((-5845,-3931,-1778),(-5721,-3839,-2592),(-5822,-3839,-2610)).
Definition rail2 : triangle :=
 ((-5845,-3931,-1778),(-5743,-3931,-1777),(-5721,-3839,-2592)).
Definition rails d := face d 981 = Some rail1 /\ face d 982 = Some rail2.
Lemma jp_rails : rails E.jp. Proof. vm_compute. split; reflexivity. Qed.
Lemma us_rails : rails E.us. Proof. vm_compute. split; reflexivity. Qed.

(** A six-update window. The first three updates spend at least 59%
    of speed going west. Bound progress along the diagonal in pairs. *)
Definition slot k := 16*k-65536.
Definition coord k a c :=
 match Rail1177.scaled a with
 | None => false
 | Some s =>
  (100*s <=? -46*67108864) &&
  ((-6653 <? slot k) || (100*s <=? -59*67108864)) &&
  match Rail1177.scaled c with
  | None => K.small c
  | Some t =>
   (281*t <=? 250*67108864) && (281*(s+t) <=? 120*67108864) &&
   ((-6140 <? slot k) || (281*(s+t) <=? 80*67108864)) &&
   ((-7166 <? slot k) || (281*(s+t) <=? 40*67108864))
  end
 end.
Fixpoint scan k (l:list (init_data*init_data)) :=
 match l with
 | [] => true
 | p::r => ((slot k <? -25088) || (-5114 <? slot k) ||
       match p with (Init_float32 a,Init_float32 c) => coord k a c | _ => false end)
       && scan (k+1) r
 end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick k l j a c :
 scan k l = true -> nth_error l j = Some (Init_float32 a, Init_float32 c) ->
 -25088 <= slot (k+Z.of_nat j) <= -5114 -> coord (k+Z.of_nat j) a c = true.
Proof.
 revert k j. induction l as [|p r IH]; intros k [|j] S H G; try discriminate.
 - inversion H; subst p. simpl in S. apply andb_true_iff in S as [S _].
   rewrite Z.add_0_r in G |- *. rewrite !orb_true_iff, !Z.ltb_lt in S. intuition lia.
 - apply andb_true_iff in S as [_ S].
   replace (k+Z.of_nat (Datatypes.S j)) with (k+1+Z.of_nat j) in * by lia.
   exact (IH _ _ S H G).
Qed.

Local Open Scope R_scope.
Definition ground d := forall i t x y z, (0<=i<1126)%Z -> B.decode d i = Some t ->
 (0 < B.y (normal t))%Z -> E.projected t x y z -> -4155 <= y <= -3630 ->
 x <= -5599 \/ z <= -3660 \/ x+z <= -8700.
Lemma ground_ok d : mesh d = true -> ground d.
Proof.
 intros Q i t x y z I D N (a&b&c&L&M&U&S&X&Y&Z0) H.
 unfold mesh in Q. rewrite forallb_forall in Q.
 specialize (Q (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, D in Q by lia.
 unfold separator in Q. rewrite !orb_true_iff,!Z.leb_le,Z.gtb_lt,Z.ltb_lt in Q.
 pose proof (B.linear_bounds B.y t _ _ _ L M U S) as V.
 pose proof (B.linear_bounds B.px t _ _ _ L M U S) as W.
 pose proof (B.linear_bounds B.z t _ _ _ L M U S) as A.
 change (B.value B.px t a b c = x) in X.
 change (B.value B.y t a b c = y) in Y.
 change (B.value B.z t a b c = z) in Z0.
 rewrite X in W. rewrite Y in V. rewrite Z0 in A.
 pose proof (B.linear_bounds xy t _ _ _ L M U S) as J.
 pose proof (B.linear_bounds tilt t _ _ _ L M U S) as P.
 pose proof (B.linear_bounds xzz t _ _ _ L M U S) as R.
 assert (E1:B.value xy t a b c = x+z).
 { rewrite <- X, <- Z0. destruct t as [[p q] r]. unfold B.value,E.mix,xy.
   rewrite !plus_IZR. ring. }
 assert (E2:B.value tilt t a b c = x+z-4*(y+3630)).
 { rewrite <- X, <- Z0, <- Y. destruct t as [[p q] r]. unfold B.value,E.mix,tilt,xy.
   rewrite !minus_IZR,!mult_IZR,!plus_IZR. nra. }
 assert (E3:B.value xzz t a b c = x+z+z).
 { rewrite <- X, <- Z0. destruct t as [[p q] r]. unfold B.value,E.mix,xzz,xy.
   rewrite !plus_IZR. ring. }
 rewrite E1 in J. rewrite E2 in P. rewrite E3 in R.
 destruct Q as [[[[[[[Q|Q]|Q]|Q]|Q]|Q]|Q]|Q];
   [lia|apply IZR_lt in Q; lra|apply IZR_lt in Q; lra| | | | | ]; apply IZR_le in Q; lra.
Qed.

Lemma target d k t x y z :
 rails d -> (k=981 \/ k=982)%Z -> face d k = Some t -> E.projected t x y z ->
 -5845 <= x /\ -3931 <= y <= -3839 /\
 -2610+4*(-3839-y) <= z /\ -8432+2*(-3839-y) <= x+z.
Proof.
 intros [A B0] [-> | ->] T (a&b&c&L&M&U&S&X&Y&Z0);
   [rewrite A in T|rewrite B0 in T]; inversion T; subst t;
   cbv beta iota zeta delta [rail1 rail2 E.mix E.py E.pz fst snd] in X,Y,Z0; repeat split; lra.
Qed.

Definition components y a c :=
 real32 a <= -46/100 /\ real32 c <= 250/281 /\ real32 a + real32 c <= 120/281 /\
 ((y <= -6653)%Z -> real32 a <= -59/100) /\
 ((y <= -6140)%Z -> real32 a+real32 c <= 80/281) /\
 ((y <= -7166)%Z -> real32 a+real32 c <= 40/281).

Lemma ranges table y a c : K.tables table -> scan 0 (F.dirs table) = true ->
 K.lookup table y a c -> (-25078<=y<= -5114)%Z -> components y a c.
Proof.
 intros T S L Y. destruct (T _ _ _ L) as [_ [_ [C _]]].
 assert (A:(-25088 <= slot (0+Z.of_nat (RoryCosine.bin y)) <= y)%Z).
 { unfold slot,RoryCosine.bin. replace (y mod 65536)%Z with (y+65536)%Z
     by (pose proof (Z.div_mod y 65536 ltac:(lia)); pose proof (Z.mod_pos_bound y 65536 ltac:(lia)); lia).
   rewrite Z2Nat.id by (apply Z.div_pos;lia).
   pose proof (Z.div_mod (y+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (y+65536) 16 ltac:(lia)). lia. }
 pose proof (pick _ _ _ _ _ S L ltac:(lia)) as D.
 unfold coord in D. destruct (Rail1177.scaled a) as [s|] eqn:M; [|discriminate].
 rewrite !andb_true_iff,orb_true_iff,!Z.leb_le,Z.ltb_lt in D.
 destruct D as [[Q V] D]. apply IZR_le in Q. rewrite !mult_IZR in Q.
 assert (R:(y <= -6653)%Z -> 100*IZR s <= -59*67108864).
 { intro H. destruct V as [V|V]; [lia|]. apply IZR_le in V.
   rewrite !mult_IZR in V. lra. }
 unfold components. rewrite (Rail1177.scaled_exact _ _ M).
 destruct (Rail1177.scaled c) as [v|] eqn:O.
 - rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.ltb_lt in D.
   destruct D as [[[P J] U] W]. apply IZR_le in P,J.
   rewrite !mult_IZR in P. rewrite !mult_IZR,!plus_IZR in J.
   rewrite (Rail1177.scaled_exact _ _ O). repeat split; try lra.
   + intro H. specialize (R H). lra.
   + intro H. destruct U as [U|U]; [lia|]. apply IZR_le in U.
     rewrite !mult_IZR,!plus_IZR in U. lra.
   + intro H. destruct W as [W|W]; [lia|]. apply IZR_le in W.
     rewrite !mult_IZR,!plus_IZR in W. lra.
 - pose proof (K.tiny _ C D) as Tiny. repeat split; try lra. intro H. specialize (R H). lra.
Qed.

(** Allow every stick on every update. Take whole movements first,
    followed by between zero and one more update on the same formula. *)
Inductive run (table:list init_data) : Z -> Z -> float32 -> R -> R -> Prop :=
| start : forall o v, (-22000 <= o <= -8192)%Z -> run table 0%Z o v 0 0
| step : forall n o v x z w u a c,
    run table n o v x z -> K.tick table o v w u -> K.lookup table w a c ->
    175 <= real32 u <= 281 ->
    run table (n+1)%Z w u (x+real32 u*real32 a) (z+real32 u*real32 c).

Definition bill (n:Z) := if (n <=? 2)%Z then 40*IZR n
 else if (n <=? 4)%Z then 80*IZR n-80 else 120*IZR n-240.
Definition west (n:Z) := -103*IZR (Z.min 3 n).
Definition expense (n:Z) := if (n <? 2)%Z then 40 else if (n <? 4)%Z then 80 else 120.
Lemma bill_step n : (0<=n<6)%Z -> bill (n+1) = bill n + expense n.
Proof.
 intro H. assert (n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5)%Z by lia.
 repeat match goal with D : _ \/ _ |- _ => destruct D end; subst n; unfold bill,expense; simpl; lra.
Qed.

Lemma projections n w u a c :
 (0<=n<6)%Z -> (w <= -8192+513*(n+1))%Z ->
 components w a c -> 175 <= u <= 281 ->
 u*real32 a <= west (n+1)-west n /\ u*real32 c <= 250 /\
 u*real32 a + u*real32 c <= expense n.
Proof.
 intros N W [A [C [U [P [D E]]]]] V. split.
 - unfold west. destruct (Z_le_gt_dec 3 n).
   + rewrite !Z.min_l by lia. nra.
   + rewrite !Z.min_r by lia. rewrite plus_IZR. specialize (P ltac:(lia)). nra.
 - split; [nra|]. unfold expense. destruct (n <? 2)%Z eqn:H.
   + apply Z.ltb_lt in H. specialize (E ltac:(lia)). nra.
   + destruct (n <? 4)%Z eqn:G; [apply Z.ltb_lt in G;specialize (D ltac:(lia))|]; nra.
Qed.

Lemma totals table n w u x z :
 K.result table -> scan 0 (F.dirs table) = true -> run table n w u x z ->
 (n <= 6)%Z ->
 (0<=n /\ -22000-513*n<=w<= -8192+513*n)%Z /\
 x <= west n /\ z <= 250*IZR n /\ x+z <= bill n.
Proof.
 intros R S H. destruct R as [T [C L]]. induction H as
   [o v O|n o v x z w u a c H IH Q G V]; intro N.
 - split; [lia|]. change (0<= -103*0 /\ 0<=250*0 /\ 0+0<=40*0). repeat split; lra.
 - specialize (IH ltac:(lia)). destruct IH as [[I Y] [X [Z0 D]]].
   destruct (C _ _ _ _ Q) as [_ [_ [P _]]].
   pose proof (ranges _ _ _ _ T S G ltac:(lia)) as A.
   destruct (projections n w (real32 u) _ _ ltac:(lia) ltac:(lia) A V) as [E [B0 B1]].
   rewrite bill_step by lia. rewrite plus_IZR. split; [lia|repeat split; lra].
Qed.

Definition split_last table t dx dz :=
 exists n o v x z w u a c r,
    run table n o v x z /\ K.tick table o v w u /\ K.lookup table w a c /\
    175 <= real32 u <= 281 /\ 0 <= r <= 1 /\
    t = IZR n + r /\ dx = x + r*(real32 u*real32 a) /\ dz = z + r*(real32 u*real32 c).

Lemma elapsed table n o v x z : run table n o v x z -> (0<=n)%Z.
Proof. intro P. induction P; lia. Qed.

Lemma partial table t dx dz :
 K.result table -> scan 0 (F.dirs table) = true ->
 split_last table t dx dz -> 5/2 <= t < 6 ->
 dx <= -515/2 /\ dz <= 250*t /\ (dx+dz <= 240 \/ dx+dz <= 120*t-240).
Proof.
 intros R S (n&o&v&x&z&w&u&a&c&r&H&Q&G&V&D&I&X&Z0) B0.
 assert (N:(n<6)%Z) by (apply lt_IZR;lra).
 assert (N2:(2<=n)%Z) by (assert (A:(1<n)%Z) by (apply lt_IZR;lra);lia).
 destruct (totals _ _ _ _ _ _ R S H ltac:(lia)) as [[_ Y] [P [J U]]].
 destruct R as [T [C L]]. destruct (C _ _ _ _ Q) as [_ [_ [O _]]].
 pose proof (ranges _ _ _ _ T S G ltac:(lia)) as A.
 destruct (projections n w (real32 u) _ _ ltac:(lia) ltac:(lia) A V) as [A1 [A2 A3]].
 pose proof (Rmult_le_compat_l _ _ _ (proj1 D) A1) as M.
 pose proof (Rmult_le_compat_l _ _ _ (proj1 D) A2) as M2.
 pose proof (Rmult_le_compat_l _ _ _ (proj1 D) A3) as M3.
 rewrite Rmult_plus_distr_l in M3.
 split.
 - unfold west in M,P. rewrite Z.min_l in M by lia.
   destruct (Z.eq_dec n 2).
   + subst n. change (x <= -103*2) in P. change (r*(real32 u*real32 a)<=r*(-103*3 - -103*2)) in M. lra.
   + rewrite Z.min_l in P,M by lia. lra.
 - split; [lra|].
   assert (n=2 \/ n=3 \/ n=4 \/ n=5)%Z by lia.
   repeat match goal with F0 : _ \/ _ |- _ => destruct F0 end;
     subst n; unfold expense in M3; unfold bill in U; simpl in I,M3,U; lra.
Qed.

(** The checkpoint allows the timer to keep the airborne slide alive.
    At the landing query include 80 units for the floor snap and the
    projected coordinates. Count every helpful push against the budgets. *)
Definition exclusion d table :=
 forall i t x y z h k u X Y Z0 time dx dz,
 (0<=i<1126)%Z -> B.decode d i = Some t -> (0<B.y (normal t))%Z ->
 E.projected t x y z -> -3650 <= h <= -3635 -> y <= h+5 -> h-y <= 505 ->
 (k=981 \/ k=982)%Z -> face d k = Some u -> E.projected u X Y Z0 ->
 split_last table time dx dz -> h-75*time-1 <= Y <= h-75*time+80 ->
 X-x-dx <= 6 -> Z0-z-dz <= 6 -> False.
Lemma exclusion_ok d table : ground d -> rails d -> K.result table ->
 scan 0 (F.dirs table) = true -> exclusion d table.
Proof.
 intros F0 R T S i t x y z h k u X Y Z0 time dx dz I Q N P H C G A U W L V E1 E2.
 destruct (target _ _ _ _ _ _ R A U W) as [X0 [Y0 [Z1 XZ]]].
 destruct (partial _ _ _ _ T S L ltac:(lra)) as [M [D O]].
 destruct (F0 _ _ _ _ _ I Q N P ltac:(lra)) as [J|[J|J]]; lra.
Qed.

Definition boundary := exclusion E.jp F.jp /\ exclusion E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. split.
 - exact (exclusion_ok _ _ (ground_ok _ jp_mesh) jp_rails J jp_scan).
 - exact (exclusion_ok _ _ (ground_ok _ us_mesh) us_rails U us_scan).
Qed.
End RoryRail.
