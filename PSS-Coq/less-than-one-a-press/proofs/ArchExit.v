(** Which switches to freefall at the arch can leave enough horizontal
    room? West and positive Z compete for the same displacement. *)
From Coq Require Import List ZArith Lia Reals Lra Bool.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed ChargeLimit
  T11Ground RorySteering SkipPinData SkipDistance Lift1021 Drift
  SkipFlight ArchBudget.
Import PSSMesh.
Module ArchExit.
Import SkipPinData.
Module A := ArchBudget.
Local Open Scope R_scope.

(** A lower speed matters here. Motion in a bad direction cannot be
    discarded, even by always pushing the stick against travel. *)
Lemma brake v c m :
 finite32 v -> 36<=real32 v<=512 -> finite32 m -> 0<=real32 m<=1 ->
 finite32 c -> -1<=real32 c<=1 ->
 real32 v-286/100<=real32 (K.airspeed v c m).
Proof.
 intros V P M Q C H.
 destruct K.constants as [G [D [B J]]]. destruct (exact_int 1 ltac:(lia)) as [I F1].
 pose proof (neg_value K.drag) as N. pose proof (neg_value (single_int 1)) as O.
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [Fa [_ D1]].
 destruct (T11Ground.mul13 _ _ B C ltac:(rewrite J;lra)) as [Fb [_ E]]. rewrite J in E.
 assert (U:-1501/1000<=real32 (Float32.mul K.boost c)*real32 m<=1501/1000) by nra.
 destruct (T11Ground.mul13 _ _ Fb M ltac:(lra)) as [Fc [_ F2]].
 destruct (T11Ground.plus13 _ _ Fa Fc ltac:(lra)) as [Fd [_ F3]].
 destruct (T11Ground.plus13 _ _ Fd (neg_finite _ F1) ltac:(lra)) as [Fe [_ F4]].
 unfold K.airspeed. lra.
Qed.

Definition regular table j s w u r :=
 (K.tick table j s w u /\ r=0) \/
 (exists side, Drift.fast table s u side /\ w=j /\ r=real32 side).
Definition ranges table := forall j s w u r, regular table j s w u r ->
 (Z.abs (w-j)<=513)%Z /\ 0<=real32 u /\
 -286/100<=real32 u-real32 s<=4/25 /\ -10<=r<=10.
Lemma ranges_ok table : K.result table -> Drift.high table -> ranges table.
Proof.
 intros [T [C _]] G j s w u r R.
 destruct R as [[P ->]|(side&P&->&->)].
 - destruct (C _ _ _ _ P) as [_ [U [W [D _]]]].
   destruct P as (ang&a&c&m&L&V&B&M&Q&_&E).
   destruct (T _ _ _ L) as [_ [_ [Y [Z0 _]]]].
   pose proof (brake _ _ _ V B M Q Y Z0). subst u. split; [exact W|lra].
 - destruct (G _ _ _ P) as [U D].
   destruct P as (ang&a&c&m&L&V&B&M&Q&E&_).
   destruct (T _ _ _ L) as [_ [_ [Y [Z0 _]]]].
   destruct (Drift.increment _ _ _ V B M Q Y Z0) as [_ J]. subst u.
   split; [lia|lra].
Qed.

Lemma side r a c : -10<=r<=10 -> a*a+c*c<=1000001/1000000 ->
 r*(c-a)<=1415/100.
Proof.
 intros R D. assert (T:-1415/1000<=c-a<=1415/1000).
 { pose proof (Rle_0_sqr (c+a)). unfold Rsqr in *. nra. } nra.
Qed.
Lemma account v q n u r a c :
 0<=u -> IZR v-286/100*IZR n<=u<=274+4/25*IZR n ->
 -10<=r<=10 -> a*a+c*c<=1000001/1000000 ->
 1000*(a+c)<=IZR (A.curve (Z.min q n)) ->
 100000*((u*a+r*c)+(u*c-r*a))<=IZR (A.debit v q n).
Proof.
 intros U V R B L. pose proof (side _ _ _ R B) as H.
 pose proof (Rmult_le_compat_l _ _ _ U L) as T.
 unfold A.debit. cbn zeta.
 set (g:=A.curve (Z.min q n)) in *.
 destruct (Z_le_gt_dec g 0) as [G|G].
 - rewrite (Z.min_r 0 g),(Z.max_l 0 g) by lia. apply IZR_le in G.
   assert (S:IZR (Z.max 0 (100*v-286*n))<=100*u).
   { destruct (Z_le_gt_dec 0 (100*v-286*n)) as [P|P].
     - rewrite Z.max_r by lia. rewrite minus_IZR,!mult_IZR. lra.
     - rewrite Z.max_l by lia. lra. }
   assert (D:IZR g*(100*u)<=IZR g*IZR (Z.max 0 (100*v-286*n))) by nra.
   rewrite !plus_IZR,!mult_IZR. nra.
 - rewrite (Z.min_l 0 g),(Z.max_r 0 g) by lia. assert (G1:(0<g)%Z) by lia. apply IZR_lt in G1.
   rewrite !plus_IZR,!mult_IZR,!plus_IZR,!mult_IZR. nra.
Qed.

(** Up to q opportunities to turn, then a fixed unwrapped heading.
    A rebound is allowed without resetting facing. Count full update
    velocities and put any difference into the external correction. *)
Inductive route (table:list init_data) (v:float32) (q:Z) :
 Z -> Z -> float32 -> R -> R -> Prop :=
| depart : forall j, A.cone 0 j -> route table v q 0%Z j v 0 0
| update : forall n j s dx dz w u r a c,
    route table v q n j s dx dz ->
    regular table j s w u r -> ((q<=n)%Z -> w=j) ->
    K.lookup table w a c ->
    route table v q (n+1)%Z w u
    (dx+(real32 u*real32 a+r*real32 c)) (dz+(real32 u*real32 c-r*real32 a)).

Lemma loose table v q n j s dx dz :
 route table v q n j s dx dz -> SkipFlight.mixed table v n s dx dz.
Proof.
 intro P. induction P as [j Y|n j s dx dz w u r a c P IH C Q L].
 - constructor.
 - assert (R:SkipFlight.leg table s u r).
   { destruct C as [[S E]|(side&S&_&E)].
     - left. exists j,w. tauto.
     - right;left. exists side. tauto. }
   pose proof (SkipFlight.advance _ _ _ _ _ _ _ _ _ _ _ 1 IH R L ltac:(lra)) as X.
   rewrite !Rmult_1_l in X. exact X.
Qed.

Lemma accumulate table v q base n j s dx dz :
 ranges table -> Drift.almost table -> A.directions table ->
 IZR base<=real32 v<=274 -> (0<=q<=34)%Z -> route table v q n j s dx dz ->
 (0<=n)%Z /\ A.cone (Z.min q n) j /\
 IZR base-286/100*IZR n<=real32 s<=274+4/25*IZR n /\
 100000*(dx+dz)<=IZR (A.total base q n).
Proof.
 intros T U D V Q P. induction P as [j Y|n j s dx dz w u r a c P IH H R L].
 - rewrite Z.min_r by lia. change (A.total base q 0) with 0%Z.
   split; [lia|]. split; [exact Y|lra].
 - destruct IH as [N [Y [B X]]].
   destruct (T _ _ _ _ _ H) as [J [F0 [K0 G]]].
   assert (W:A.cone (Z.min q (n+1)) w).
   { unfold A.cone in *. destruct (Z_le_gt_dec q n);[specialize (R ltac:(lia))|];lia. }
   assert (M:IZR base-286/100*IZR (n+1)<=real32 u<=274+4/25*IZR (n+1))
    by (rewrite plus_IZR;lra).
   pose proof (D (Z.min q (n+1)) _ _ _ ltac:(lia) W L) as C.
   pose proof (account _ q _ _ _ _ _ F0 M G (U _ _ _ L) C) as F1.
   split; [lia|]. split; [exact W|]. split; [exact M|].
   rewrite A.step by lia. rewrite plus_IZR. lra.
Qed.

(** To reach the chosen approach the total east/downhill correction
    must cover the missing X+Z. No particular wall or input is assumed. *)
Definition requirement table base q top :=
 forall v n j s dx dz x y z X Y Z0,
 IZR base<=real32 v<=274 -> route table v q n j s dx dz ->
 x+z<=0 -> z<= -1200 -> y<= -1820 ->
 SkipDistance.heights y Y n -> -4587<=Y -> -6800<=X -> 5400<=Z0 ->
 Z0<=z+dz+500 ->
 (20<=n<=73)%Z /\
 -1400-IZR top/100000<=X+Z0-(x+z+dx+dz).
Lemma required table base q top :
 K.result table -> Drift.high table -> Drift.almost table -> A.directions table ->
 A.band base q top=true -> (0<=q<=34)%Z -> requirement table base q top.
Proof.
 intros T H G C B Q v n j s dx dz x y z X Y Z0 V R D J L F0 P U W E.
 destruct (accumulate _ _ _ _ _ _ _ _ _ (ranges_ok _ T H) G C V Q R) as [N [_ [_ S]]].
 pose proof (Lift1021.time_bound _ _ _ F0 P) as Y0.
 assert (M:(n<=73)%Z).
 { assert (IZR n<74) by lra. apply lt_IZR in H0. lia. }
 assert (K0:(20<=n)%Z).
 { destruct (Z_le_gt_dec 20 n); [assumption|].
   destruct (SkipFlight.motion _ _ _ _ _ _ 274 (proj1 (proj2 T)) H G
      ltac:(lra) (proj2 V) (loose _ _ _ _ _ _ _ _ R)) as [A0 [_ J0]].
   specialize (J0 0 1 ltac:(unfold ChargeLimit.squares;lra)).
   assert (A1:(n<=19)%Z) by lia. apply IZR_le in A1. unfold SkipFlight.radius in J0. nra. }
 pose proof (A.inside _ _ _ _ B (conj K0 M)) as C0.
 apply IZR_le in C0. split; [lia|lra].
Qed.
Definition results table :=
 requirement table 160 30 (-241323250) /\
 requirement table 180 31 (-282475620) /\
 requirement table 200 32 (-253874100) /\
 requirement table 230 33 (-253817508) /\
 requirement table 260 34 (-255687948).
Lemma prove table : K.result table -> Drift.high table -> Drift.almost table ->
 A.directions table -> results table.
Proof.
 intros T H G C. destruct A.grid as [U [V [W [X Y]]]].
 unfold results.
 split; [exact (required _ _ _ _ T H G C U ltac:(lia))|].
 split; [exact (required _ _ _ _ T H G C V ltac:(lia))|].
 split; [exact (required _ _ _ _ T H G C W ltac:(lia))|].
 split; [exact (required _ _ _ _ T H G C X ltac:(lia))|].
 exact (required _ _ _ _ T H G C Y ltac:(lia)).
Qed.

Definition boundary := A.budgets /\ results F.jp /\ results F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. destruct Drift.checked as [_ [G1 [G2 [H1 [H2 _]]]]].
 destruct A.totals_ok as [_ [C1 C2]]. split; [exact A.totals_ok|].
 exact (conj (prove _ J H1 G1 C1) (prove _ U H2 G2 C2)).
Qed.
End ArchExit.
Theorem arch_exit_checked : ArchExit.boundary.
Proof. exact ArchExit.checked. Qed.
