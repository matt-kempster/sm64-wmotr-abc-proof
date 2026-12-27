(** Steering losses and the update 31 height check after leaving 1021. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import Mesh RailGate EarlyGround Brake868 RoryCosine
  RorySteering Landing1494 SkipPinData SkipPin SkipDistance Height1021.
Import PSSMesh.
Module Lift1021.
Import SkipPinData SkipPin.
Module D := SkipDistance.
Module Ht := Height1021.

(** Even the ideal speed bound cannot all point along +Z in the first
    30 updates. Accumulate a minimum lost projection in integers. *)
Local Open Scope Z_scope.
Definition headroom d i := Z.min 12785 (Z.max 0 (d-15-513*i)).
Definition debit d i := (2200+4*i)*headroom d i*headroom d i.
Fixpoint sum d (n:nat) : Z :=
 match n with O => 0 | S k => sum d k + debit d (Z.of_nat n) end.
Definition total d n := sum d (Z.to_nat (Z.min 30 n)).
Lemma next d n : 0<=n ->
 total d (n+1)=total d n + (if n <? 30 then debit d (n+1) else 0).
Proof.
 intro N. unfold total. destruct (Z.ltb_spec n 30).
 - rewrite !Z.min_r by lia.
   replace (n+1) with (Z.succ n) by lia. rewrite Z2Nat.inj_succ by lia.
   change (sum d (Z.to_nat n)+debit d (Z.of_nat (S (Z.to_nat n)))=sum d (Z.to_nat n)+debit d (Z.succ n)).
   rewrite Nat2Z.inj_succ,Z2Nat.id by lia. reflexivity.
 - rewrite !Z.min_l by lia. lia.
Qed.

Local Open Scope R_scope.
Definition loss d n := IZR (total d n)/6200000000.
Lemma step_cost d n b V f c :
 (0<=n)%Z -> 88<=V -> 0<=f<=V+4/25*(IZR n+1) ->
 (0<=b<=12800)%Z -> (headroom d (n+1)<=b)%Z ->
 c<=1-IZR b*IZR b/248000000 ->
 f*c+loss d (n+1)<=V+4/25*(IZR n+1)+loss d n.
Proof.
 intros N W P [L H] A T.
 assert (NN:0<=IZR n) by (apply IZR_le;lia).
 assert (J:(0<=headroom d (n+1))%Z) by (unfold headroom;lia).
 apply IZR_le in J,L,H,A.
 set (q:=V+4/25*(IZR n+1)).
 assert (E:f*c<=q*(1-IZR b*IZR b/248000000)).
 { apply Rle_trans with (f*(1-IZR b*IZR b/248000000)).
   - apply Rmult_le_compat_l; lra.
   - apply Rmult_le_compat_r; unfold q; nra. }
 unfold loss. rewrite next by lia. rewrite plus_IZR.
 destruct (Z.ltb_spec n 30).
 - unfold debit. rewrite !mult_IZR,!plus_IZR,!mult_IZR,!plus_IZR.
   assert (R:(2200+4*(IZR n+1))*IZR (headroom d (n+1))*IZR (headroom d (n+1))
             <= 25*q*IZR b*IZR b).
   { apply Rmult_le_compat;try nra. unfold q; nra. }
   unfold q in *. nra.
 - assert (0<=q*IZR b*IZR b) by (assert (0<=q) by (unfold q;lra);
      apply Rmult_le_pos; [apply Rmult_le_pos|];lra).
   unfold q in *. nra.
Qed.

Lemma progress table d o v V n j s x z :
 K.result table -> 40<=real32 v<=V -> 88<=V -> (d<=K.dist o)%Z ->
 air table o v n j s x z ->
 (0<=n /\ d<=K.dist j+513*n)%Z /\
 z+loss d n<=D.travel V (IZR n).
Proof.
 intros G U W H A. pose proof G as [T [C _]].
 induction A as [|n j s x z w u a c f A IH P L F0].
 - split; [lia|]. unfold D.travel. replace (loss d 0) with 0 by
     (unfold loss;change (0=0/6200000000);lra). lra.
 - destruct IH as [[N B0] Z0].
   destruct (D.forward _ _ _ _ _ _ _ _ G (proj1 U) A) as [NN [S0 _]].
   assert (M:(Z.abs (w-j)<=513)%Z /\ 0<=real32 u<=V+4/25*(IZR n+1)).
   { destruct P as [P|[P [R J]]].
     - destruct (C _ _ _ _ P) as [_ [L0 [J [R _]]]]. split; [exact J|lra].
     - split;[exact J|lra]. }
   destruct M as [M U0].
   assert (I:(d<=K.dist w+513*(n+1))%Z) by (pose proof (K.lipschitz j w);lia).
   split; [lia|].
   set (k:=(16*Z.of_nat (RoryCosine.bin w))%Z).
   assert (B1:(headroom d (n+1)<=K.clip k)%Z).
   { pose proof (K.trunc w) as H0. fold k in H0. pose proof (K.distance k).
     unfold K.clip,headroom in *. lia. }
   destruct (T _ _ _ L) as [_ [_ [_ [_ [_ R]]]]].
   assert (R1:0<=f*real32 u<=V+4/25*(IZR n+1)) by nra.
   pose proof (step_cost d n _ V _ _ N W R1 (K.clipped k) B1 R).
   unfold D.travel in *. rewrite plus_IZR. nra.
Qed.

(** A necessary duration. Both the final Z and the Z of the floor
    used before movement 31 get their own 500-unit displacement budget. *)
Lemma discounts n : (30<=n)%Z ->
 827<=loss 16000 n /\ 896<=loss 16600 n.
Proof.
 intros N. unfold loss,total. rewrite Z.min_l by lia.
 replace (sum 16000 (Z.to_nat 30)) with 5130849769524%Z by reflexivity.
 replace (sum 16600 (Z.to_nat 30)) with 5560993925016%Z by reflexivity. lra.
Qed.

Definition needs table := forall o v k j s dx dz z,
 40<=real32 v<=90 -> (16000<=K.dist o)%Z -> z<= -5700 ->
 air table o v k j s dx dz -> 5400<=z+dz+500 ->
 (116<=k)%Z /\
 (real32 v<=8883/100 -> (16600<=K.dist o)%Z -> z<= -5707 -> (118<=k)%Z).
Lemma needed table : K.result table -> needs table.
Proof.
 intros G o v k j s dx dz z V H Z0 A F0.
 destruct (D.forward _ _ _ _ _ _ _ _ G (proj1 V) A) as [P [_ S0]].
 unfold D.travel in S0.
 assert (N:(30<=k)%Z).
 { destruct (Z_le_gt_dec 30 k); [assumption|].
   assert (k<=30)%Z by lia. apply IZR_le in H0. nra. }
 destruct (discounts _ N) as [B1 B2].
 split.
 - destruct (Z_le_gt_dec 116 k); [assumption|].
   assert (N0:(k<=115)%Z) by lia. apply IZR_le in N0.
   destruct (progress table 16000 o v 90 _ _ _ _ _ G V ltac:(lra) H A) as [_ L].
   unfold D.travel in L. nra.
 - intros V1 H1 Z1. destruct (Z_le_gt_dec 118 k); [assumption|].
   assert (N0:(k<=117)%Z) by lia. apply IZR_le in N0.
   destruct (progress table 16600 o v (8883/100) _ _ _ _ _ G ltac:(lra)
     ltac:(lra) H1 A) as [_ L]. unfold D.travel in L. nra.
Qed.

(** Keep the last unit discarded by rounding up both legs in the
    older distance screen. Prove the exact peak for the +37.5 rebound. *)
Lemma time_bound y Y k : D.heights y Y k -> -4587<=Y -> 75*IZR k<=y+7314.
Proof.
 intros (n&m&b&[N [M E]]&B0&H) Y0. subst k. rewrite plus_IZR.
 destruct (gravity (n-1) ltac:(lia)) as [_ [_ [_ [G _]]]].
 apply IZR_le in G. rewrite !minus_IZR,!mult_IZR,!minus_IZR in G.
 destruct H as [[H J]|[H J]].
 - rewrite H. lra.
 - destruct (D.falling (m-1) ltac:(lia)) as [_ F0].
   apply IZR_le in F0. rewrite !minus_IZR,!mult_IZR,!minus_IZR in F0. lra.
Qed.
Lemma rebound_peak j : (0<=j)%Z -> (-390<=D.second j)%Z.
Proof.
 intros J. unfold D.second. destruct (Z.leb_spec j 29);
 destruct (Z_le_gt_dec j 9); nia.
Qed.

Definition required_height table := forall o v k j s dx dz y z Y,
 40<=real32 v<=8883/100 -> (16600<=K.dist o)%Z -> z<= -5707 ->
 air table o v k j s dx dz -> 5400<=z+dz+500 ->
 D.heights y Y k -> -4587<=Y -> (118<=k)%Z /\ 1536<=y.
Lemma required table : needs table -> required_height table.
Proof.
 intros H o v k j s dx dz y z Y V O Z0 A F0 L U.
 destruct (H o v k j s dx dz z ltac:(lra) ltac:(lia) ltac:(lra) A F0) as [_ T].
 specialize (T (proj2 V) O Z0). split; [exact T|].
 apply IZR_le in T. pose proof (time_bound _ _ _ L U). lra.
Qed.

(** After 30 updates, allow either a fresh fall from rest and a
    rebound, or a fresh +37.5 rebound. These generous restarts cover
    ordinary continuing descent and an already used rebound. *)
Definition remaining q Y k :=
 D.heights q Y (k-30) \/
 Y<=q+80+75/2-IZR (D.second (k-31))/2.
Definition gate data table := forall o v k j s dx dz z Y j0 s0 dx0 dz0 i t x h w q,
 40<=real32 v<=90 -> (16000<=K.dist o)%Z -> z<= -5700 ->
 air table o v k j s dx dz -> 5400<=z+dz+500 ->
 air table o v 30%Z j0 s0 dx0 dz0 -> w<=z+dz0+500 ->
 (0<=i<1126)%Z -> B.decode data i=Some t -> (0<B.y (normal t))%Z ->
 E.projected t x h w -> h<=q+80 -> q<=h+502 ->
 remaining q Y k -> -4587<=Y -> 3584<=h /\ 3504<=q.
Lemma gate_ok data table :
 Ht.tiers data=true -> K.result table -> needs table -> gate data table.
Proof.
 intros T G H o v k j s dx dz z Y j0 s0 dx0 dz0 i t x h w q
   V O Z0 A F0 A0 W I U P E0 Q C R Y0.
 destruct (H _ _ _ _ _ _ _ _ V O Z0 A F0) as [N _].
 destruct (D.forward _ _ _ _ _ _ _ _ G (proj1 V) A0) as [_ [_ L]].
 unfold D.travel in L.
 destruct (Ht.layers _ _ _ _ _ _ T I U P E0 ltac:(lra)) as [B0|B0]; [|lra].
 pose proof (IZR_le _ _ N) as N0.
 destruct R as [R|R].
 - pose proof (time_bound _ _ _ R Y0) as J. rewrite minus_IZR in J. lra.
 - destruct (D.falling (k-31) ltac:(lia)) as [_ J].
   apply IZR_le in J. rewrite !minus_IZR,!mult_IZR,!minus_IZR in J. lra.
Qed.

(** The old two-leg height relaxation on its own has an exact
    minimum at 118 updates. The real terrain and timer need not permit
    either the intermediate height 932 or the two displacements. *)
Lemma relaxed y : D.heights y (-4587) 118 <-> 1536<=y.
Proof.
 split.
 - intros L. pose proof (time_bound _ _ _ L ltac:(lra)). lra.
 - intros H. exists 20%Z,98%Z,932. split; [lia|].
   split; [change (932<=y+80-684);lra|].
   right. split; [lia|]. change (-4587<=932+80+75/2-11273/2). lra.
Qed.

(** Relate the required height at the timer test to the launch.
    Without a bounce, ordinary gravity from rest loses 1509 units.
    Otherwise the contact uses at most the launch Y plus 80, and we
    even allow the full rebound regardless of how early it happened. *)
Definition first_thirty y q :=
 q<=y-IZR (drop 30) \/
 exists j, (0<=j<30)%Z /\ q<=y+80-IZR (D.second j)/2.
Lemma lift y q : 3504<=q -> first_thirty y q ->
 3229<=y /\ (q<=y-IZR (drop 30) -> 5013<=y).
Proof.
 intros H F. unfold first_thirty in F. change (IZR (drop 30)) with (1509:R) in *.
 split; [|lra]. destruct F as [F|(j&[J _]&P)]; [lra|].
 pose proof (IZR_le _ _ (rebound_peak j J)) as L. lra.
Qed.

Lemma low_window q Y k : (30<=k)%Z -> q<= -885 ->
 remaining q Y k -> -4587<=Y -> (k<=115)%Z.
Proof.
 intros K0 H R P. destruct (Z_le_gt_dec k 115); [assumption|].
 assert (116<=k)%Z by lia. apply IZR_le in H0.
 destruct R as [R|R].
 - pose proof (time_bound _ _ _ R P) as T. rewrite minus_IZR in T. lra.
 - destruct (D.falling (k-31) ltac:(lia)) as [_ T].
   apply IZR_le in T. rewrite !minus_IZR,!mult_IZR,!minus_IZR in T. lra.
Qed.

Definition boundary := Ht.inventory /\ Landing1494.boundary /\
 (forall j, (0<=j)%Z -> (-390<=D.second j)%Z) /\ D.second 10=(-390)%Z /\
 (forall y, D.heights y (-4587) 118 <-> 1536<=y) /\
 (forall y q, 3504<=q -> first_thirty y q ->
    3229<=y /\ (q<=y-IZR (drop 30) -> 5013<=y)) /\
 (forall q Y k, (30<=k)%Z -> q<= -885 ->
    remaining q Y k -> -4587<=Y -> (k<=115)%Z) /\
 needs F.jp /\ needs F.us /\ required_height F.jp /\ required_height F.us /\
 gate E.jp F.jp /\ gate E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. pose proof Ht.inputs as I.
 destruct I as [_ [_ [TJ [TU _]]]].
 pose proof (needed _ J) as P. pose proof (needed _ U) as Q.
 split; [exact Ht.inputs|]. split; [exact landing_1494_checked|].
 split; [exact rebound_peak|]. split; [reflexivity|].
 split; [exact relaxed|]. split; [exact lift|]. split; [exact low_window|].
 exact (conj P (conj Q (conj (required _ P) (conj (required _ Q)
   (conj (gate_ok _ _ TJ J P) (gate_ok _ _ TU U Q)))))).
Qed.
End Lift1021.

Theorem lift_1021_checked : Lift1021.boundary.
Proof. exact Lift1021.checked. Qed.
