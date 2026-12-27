(** Barriers to delivering positive speed into the three new paired holds.
    Start on a flat support (the usual dry braking entry). Charge every
    non-forward correction to a path budget. There is no limit on time. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate EarlyGround Brake868 Height868
  RoryCosine RorySteering SkipPinData SkipPin SkipGround ArchBins.
Import PSSMesh ListNotations.
Module HoldApproach.
Import SkipPinData.
Local Open Scope Z_scope.

Definition sides t := (B.high B.px t <=? -4434) || (1456 <=? B.low B.px t).
Definition survey d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | None => false
 | Some t => (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
   (((-3900 <? B.low B.px t) || (B.high B.y t <=? -2027) || (2817 <=? B.low B.y t)) &&
    ((B.high B.z t <? -2800) || (-2500 <? B.low B.z t) || sides t) &&
    (((-3900 <? B.low B.px t) || (B.high B.y t <=? -2027)) &&
     ((-2500 <? B.low B.z t) || (B.high B.z t <=? -4702) || sides t) ||
     Height868.slippery t))
 end) (seq 0 1126).
Lemma jp : survey E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : survey E.us=true. Proof. vm_compute. reflexivity. Qed.

(** This interval includes all the sampled lower-bend high-speed bins.
    Westward motion costs at least 10/9 as much along negative Z. *)
Definition direction p :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
   match fixed a,fixed c with
   | Some j,Some k => (j<=?0)&&(k<=?0)&&(9*k<=?10*j)
   | _,_ => false end
 | _ => false end.
Definition directions table := forallb (fun n =>
 match nth_error (F.dirs table) n with Some p => direction p | _ => false end)
 (seq 2480 43).
Lemma jdir : directions F.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma udir : directions F.us=true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition solid d x y z := exists i t, SkipPin.support d i t x y z.
Definition flat d x y z := exists i t, SkipPin.support d i t x y z /\
 Height868.slippery t=false.
Definition map_ok d := forall i t x y z, SkipPin.support d i t x y z ->
 (-3900<x \/ y<= -2027 \/ 2817<=y) /\
 (-2800<=z<= -2500 -> x<= -4434 \/ 1456<=x) /\
 (Height868.slippery t=false ->
   (-3900<x \/ y<= -2027) /\
   (-2500<z \/ z<= -4702 \/ x<= -4434 \/ 1456<=x)).
Lemma inspect d : survey d=true -> map_ok d.
Proof.
 intros H i t x y z [I [T [N [P V]]]].
 unfold survey in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T in H by lia. unfold sides in H.
 repeat first [rewrite orb_true_iff in H|rewrite andb_true_iff in H].
 repeat rewrite Z.leb_le in H. repeat rewrite Z.ltb_lt in H.
 destruct (SkipGround.project _ _ _ _ P) as [X [Y [Z0 _]]].
 unfold SkipGround.spans in X,Y,Z0.
 destruct H as [[H|H]|[[U W] D]]; [lia|apply IZR_le in H;lra|].
 split.
 - destruct U as [[J|J]|J]; [apply IZR_lt in J|apply IZR_le in J|apply IZR_le in J];lra.
 - split.
   + intro L. destruct W as [[J|J]|[J|J]];
     [apply IZR_lt in J|apply IZR_lt in J|apply IZR_le in J|apply IZR_le in J];lra.
   + intro L. destruct D as [[J K0]|J]; [|congruence]. split.
     * destruct J as [J|J]; [apply IZR_lt in J|apply IZR_le in J];lra.
     * clear J. destruct K0 as [[J|J]|[J|J]];
       [apply IZR_lt in J|apply IZR_le in J|apply IZR_le in J|apply IZR_le in J];lra.
Qed.
Definition line table := forall w a c, (-25856<=w<= -25169)%Z ->
 K.lookup table w a c -> real32 a<=0 /\ real32 c<=0 /\ 9*real32 c<=10*real32 a.
Lemma line_ok table : directions table=true -> line table.
Proof.
 intros D w a c H L.
 assert (I:In (RoryCosine.bin w) (seq 2480 43)).
 { apply in_seq. unfold RoryCosine.bin.
   replace (w mod 65536)%Z with (w+65536)%Z by
    (pose proof (Z.div_mod w 65536 ltac:(lia));pose proof (Z.mod_pos_bound w 65536 ltac:(lia));lia).
   pose proof (Z.div_mod (w+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (w+65536) 16 ltac:(lia)). lia. }
 unfold directions in D. rewrite forallb_forall in D. specialize (D _ I).
 unfold K.lookup in L. rewrite L in D. unfold direction in D.
 destruct (fixed a) as [j|] eqn:J;try discriminate.
 destruct (fixed c) as [k|] eqn:K0;try discriminate.
 rewrite !andb_true_iff,!Z.leb_le in D. destruct D as [[A B0] C].
 apply IZR_le in A,B0,C. rewrite !mult_IZR in C.
 rewrite (exact_fixed _ _ J),(exact_fixed _ _ K0). lra.
Qed.

(** Build a path backward from the desired road position. For the
    lower bend, impose a yaw interval only. Speed can change freely.
    Absolute per-axis corrections are added over the entire path. *)
Inductive road (d table:list init_data) (X Z0:R) : R->R->R->R->Prop :=
| here : forall y, solid d X y Z0 -> road d table X Z0 X y Z0 0
| prior : forall x y z u v w k j a c f b e,
   solid d x y z -> road d table X Z0 u v w k ->
   (-25856<=j<= -25169)%Z -> K.lookup table j a c ->
   0<=f -> 0<=b -> 0<=e ->
   -b<=u-x-f*real32 a<=b -> -e<=w-z-f*real32 c<=e ->
   z-w<=300 -> road d table X Z0 x y z (k+b+e).

Definition target X Z0 := -2000<=X<= -1820 /\ -4200<=Z0<= -4030.
Lemma low d table X Z0 x y z k :
 map_ok d -> line table -> target X Z0 -> road d table X Z0 x y z k ->
 k<=500 -> 0<=k /\ X<=x+k /\ Z0<=z+k /\
 9*(Z0-z)<=10*(X-x+k) /\ z< -2800.
Proof.
 intros M L [H P] R. induction R as
  [y Y|x y z u v w k j a c f b e (i&t&S) R IH J K0 F0 B0 D U W Q].
 - intro; lra.
 - intro T. specialize (IH ltac:(lra)).
   destruct (L _ _ _ J K0) as [A [C Y]].
   assert (I: f*real32 a<=0 /\ f*real32 c<=0 /\
              9*(f*real32 c)<=10*(f*real32 a)) by nra.
   assert (O:X<=x+(k+b+e) /\ 9*(Z0-z)<=10*(X-x+(k+b+e))) by lra.
   destruct (M _ _ _ _ _ S) as [_ [G _]].
   destruct (Rlt_le_dec z (-2800)); [lra|].
   destruct (G ltac:(lra));lra.
Qed.
Definition lower d table := forall X Z0 x y z k,
 target X Z0 -> flat d x y z -> road d table X Z0 x y z k -> 500<k.
Lemma lower_ok d table : map_ok d -> line table -> lower d table.
Proof.
 intros M L X Z0 x y z k H (i&t&S&T) R. destruct (Rlt_le_dec 500 k) as [B0|B0];[assumption|].
 destruct (low _ _ _ _ _ _ _ _ M L H R B0) as [A [J [V [Y W]]]].
 destruct (M _ _ _ _ _ S) as [_ [_ G]]. destruct (G T) as [_ U].
 unfold target in H. lra.
Qed.

(** At the upper bends any nonnegative X motion is allowed, subject
    to the cumulative westward correction. A single gain of up to
    4800 in Y is allowed on every supported step. *)
Inductive east (d:list init_data) (X Y:R) : R->R->R->R->Prop :=
| end_at : forall z, solid d X Y z -> east d X Y X Y z 0
| earlier : forall x y z u v w k b,
   solid d x y z -> east d X Y u v w k -> 0<=b ->
   x-u<=b -> v-y<=4800 -> east d X Y x y z (k+b).
Lemma top d X Y x y z k :
 map_ok d -> X<= -4900 -> 2817<=Y -> east d X Y x y z k -> k<=500 ->
 x<=X+k /\ 2817<=y.
Proof.
 intros M H U R. induction R as [z P|x y z u v w k b (i&t&S) R IH B0 A E0].
 - lra.
 - intro L. specialize (IH ltac:(lra)).
   destruct (M _ _ _ _ _ S) as [T _]. lra.
Qed.
Definition upper d := forall X Y x y z k, X<= -4900 -> 2817<=Y ->
 flat d x y z -> east d X Y x y z k -> 500<k.
Lemma upper_ok d : map_ok d -> upper d.
Proof.
 intros M X Y x y z k H U (i&t&S&T) R.
 destruct (Rlt_le_dec 500 k) as [B0|B0];[assumption|].
 destruct (top _ _ _ _ _ _ _ M H U R B0) as [J V].
 destruct (M _ _ _ _ _ S) as [_ [_ G]]. destruct (G T) as [A _]. lra.
Qed.

Definition result d table := map_ok d /\ line table /\ lower d table /\ upper d.
Lemma build d table : survey d=true -> directions table=true -> result d table.
Proof.
 intros B C. pose proof (inspect _ B) as M. pose proof (line_ok _ C) as L.
 exact (conj M (conj L (conj (lower_ok _ _ M L) (upper_ok _ M)))).
Qed.
Definition boundary := Height868.guards=true /\ result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof. exact (conj Height868.guards_ok (conj (build _ _ jp jdir) (build _ _ us udir))). Qed.
End HoldApproach.
Theorem hold_approach_checked : HoldApproach.boundary.
Proof. exact HoldApproach.checked. Qed.
