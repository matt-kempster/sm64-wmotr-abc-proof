(** Give the fourth landing one extra movement, with arbitrary heading,
    then demand a positive slide launch into the recorded finish bands.
    The check uses unwrapped yaw representatives. The geometry, truncation
    convention and execution of the relevant source paths are premises. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 SlideSpeed ChargeLimit T11Ground T11Facing Plane32 WallOrders
 RorySteering Rebound14 FourReturns FourBridge SlideCarry YawDynamics.
Module FourLanding.
Local Open Scope Z_scope.

Definition high a := match a with
 | Init_int16 v => 3786 <=? Int.signed v
 | _=>false end.
Definition scan tab := FourBridge.scan tab /\ forallb high (skipn 410 tab)=true.
Lemma scans : scan WallOrders.jp_atan /\ scan WallOrders.us_atan.
Proof.
 destruct FourBridge.scans as [J U]. split;split;try assumption;vm_compute;reflexivity.
Qed.

Local Open Scope R_scope.
(** atan2_lookup uses a positive ratio when |X| dominates positive Z.
    Model its three single roundings and the last truncation to an index. *)
Definition index z a (i:nat) :=
 let r:=rn (rn (rn (z/a)*1024)+0.5) in
 IZR (Z.of_nat i)<=r<IZR (Z.of_nat i)+1.
Lemma large z a i : 152<z<=a -> a<=365 -> index z a i -> (410<=i)%nat.
Proof.
 intros Z A I. unfold index in I.
 assert (Q:z/a*a=z) by (field;lra).
 assert (B:0.415<=z/a<=1) by (split;nra).
 pose proof (ChargeLimit.r10 (z/a) ltac:(lra)).
 pose proof (ChargeLimit.r18 (rn (z/a)*1024) ltac:(lra)).
 pose proof (ChargeLimit.r18 (rn (rn (z/a)*1024)+0.5) ltac:(lra)).
 assert (P:(410<Z.of_nat i)%Z) by (apply lt_IZR;lra). lia.
Qed.
Definition lookup tab x z slide := exists (i:nat) t (k:Z),
 nth_error tab i=Some (Init_int16 t) /\
 ((-z<=x<=z /\ (slide-65536*k=Int.signed t \/ slide-65536*k= -Int.signed t)%Z) \/
  (z<=Rabs x /\ index z (Rabs x) i /\
   (slide-65536*k=16384-Int.signed t \/ slide-65536*k=Int.signed t-16384)%Z)).
Lemma mismatch tab x z slide yaw : scan tab -> lookup tab x z slide ->
 FourBridge.forward slide yaw -> (-36553<=yaw<= -29892)%Z ->
 Rabs x<=365 -> 152<z -> False.
Proof.
 intros [T H] (i&t&k&E&D) [r R] Y X Z0.
 unfold FourBridge.scan in T. rewrite forallb_forall in T,H.
 specialize (T _ (nth_error_In _ _ E)).
 change ((0<=?Int.signed t) && (Int.signed t<=?8192)=true)%Z in T.
 rewrite andb_true_iff,!Z.leb_le in T.
 destruct D as [[_ D]|[Z1 [I D]]];[lia|].
 pose proof (large z _ i (conj Z0 Z1) X I) as L.
 assert (Q:nth_error (skipn 410 tab) (i-410)=Some (Init_int16 t)).
 { assert (K:forall (l:list init_data) n j, nth_error (skipn n l) j=nth_error l (n+j)).
   { intros l n. revert l. induction n;intros l j;[reflexivity|].
     destruct l;[destruct j;reflexivity|]. cbn. apply IHn. }
   rewrite K. replace (410+(i-410))%nat with i by lia. exact E. }
 specialize (H _ (nth_error_In _ _ Q)). unfold high in H.
 apply Z.leb_le in H. lia.
Qed.

Definition finish t v yaw := exists j w b n a u,
 (1<=j<=3)%Z /\ (1<=n<=22)%Z /\
 Rebound14.leg t yaw v j b w /\ Rebound14.leg t b w n a u /\
 290<=real32 u<=293.
Lemma bounds t v yaw : RorySteering.tables t -> finish t v yaw ->
 286.175<=real32 v<=364.325.
Proof.
 intros T (j&w&b&n&a&u&J&N&L&M&U).
 pose proof (FourBridge.upper _ _ _ _ _ _ T L).
 pose proof (FourBridge.upper _ _ _ _ _ _ T M).
 pose proof (FourReturns.acceleration _ _ _ _ _ _ T L).
 pose proof (FourReturns.acceleration _ _ _ _ _ _ T M).
 destruct J as [_ J]. apply IZR_le in J.
 destruct N as [_ N]. apply IZR_le in N. lra.
Qed.

Definition aimed t tab x z := exists yaw slide,
 (-36553<=yaw<= -29892)%Z /\ FourBridge.forward slide yaw /\
 (0<real32 z -> lookup tab (real32 x) (real32 z) slide) /\
 small_speed x /\ small_speed z /\ finish t (speed32 x z) yaw.
Lemma component t tab x z : RorySteering.tables t -> scan tab ->
 aimed t tab x z -> real32 z<=152.
Proof.
 intros T A (yaw&slide&Y&F&D&X&Z0&L).
 destruct (Rle_dec (real32 z) 152);[assumption|].
 pose proof (bounds _ _ _ T L) as S.
 destruct (ChargeLimit.speed_err _ _ X Z0) as [_ Q]. unfold ChargeLimit.squares in Q.
 assert (G:Rabs (real32 x)<=365) by (apply Rabs_le;split;nra).
 exfalso. exact (mismatch _ _ _ _ _ A (D ltac:(lra)) F Y G ltac:(lra)).
Qed.

Lemma step p ny z : finite32 p -> -8192<=real32 p<=8192 ->
 finite32 ny -> 0<=real32 ny<=1.001 ->
 small_speed z -> real32 z<=152 ->
 real32 (FourBridge.raw p ny z)<=real32 p+39.
Proof.
 intros P B F Y [Z0 L] U.
 destruct (quarter _ Z0) as [Q [E _]].
 pose proof (T11Ground.round8 (real32 z/4) ltac:(lra)) as R.
 rewrite <-E in R.
 assert (K: -130<=real32 ny*real32 (Float32.div z (single_int 4))<=38.9) by (split;nra).
 destruct (T11Ground.mul13 _ _ F Q ltac:(lra)) as [G [_ M]].
 destruct (Plane32.plus15 _ _ P G ltac:(lra)) as [_ H]. unfold FourBridge.raw. lra.
Qed.

(** Accept arbitrary corrections that leave Z no higher than the
    larger of the requested coordinate and 340. *)
Inductive ground z (p:float32) : Z -> float32 -> Prop :=
 | start : ground z p 0 p
 | move n q ny r : ground z p n q ->
   finite32 q -> -8192<=real32 q<=8192 ->
   finite32 ny -> 0<=real32 ny<=1.001 ->
   (real32 r<=real32 (FourBridge.raw q ny z) \/ real32 r<=340) ->
   ground z p (n+1) r.
Lemma distance z p n r b : small_speed z -> real32 z<=152 ->
 340<=b -> real32 p<=b -> ground z p n r -> (0<=n)%Z /\ real32 r<=b+39*IZR n.
Proof.
 intros S U D B G. induction G as [|n q ny r G [N J] Q X F Y R].
 - split;[lia|lra].
 - pose proof (step q ny z Q X F Y S U). split;[lia|].
   apply IZR_le in N. rewrite plus_IZR. lra.
Qed.
(** The initial body poll has the tighter ceiling of 285. Later polls
    may put Mario anywhere up to 340. The first quarter alone already
    has a budget of 100 beyond 285. *)
Inductive extra (l:R) : Z -> R -> Prop :=
 | body p : p<=Rmax l 285 -> extra l 0 p
 | next n p q : extra l n p -> (q<=p+100 \/ q<=340) -> extra l (n+1) q.
Lemma extra_bound l n p : extra l n p -> (0<=n)%Z /\ p<=Rmax l 285+100*IZR n.
Proof.
 intros E. induction E as [p P|n p q E [N B] D].
 - split;[lia|lra].
 - split;[lia|]. apply IZR_le in N. pose proof (Rmax_r l 285). rewrite plus_IZR. lra.
Qed.
Definition reach t tab := forall x z l p n r,
 aimed t tab x z -> real32 l<=563 -> extra (real32 l) 4 (real32 p) ->
 (1<=n<=4)%Z -> ground z p n r ->
 real32 z<=152 /\ real32 r<=1119 /\ real32 r<1135.875 /\
 (851.15234375<=real32 r -> 295.15234375<=real32 l).
Lemma reach_ok t tab : RorySteering.tables t -> scan tab -> reach t tab.
Proof.
 intros T A x z l p n r C L P [_ N] G.
 pose proof (component _ _ _ _ T A C) as B.
 destruct C as (yaw&slide&Y&F&D&X&Z0&_).
 pose proof (Rmax_r (real32 l) 285) as D0. apply extra_bound in P. destruct P as [_ P].
 destruct (distance z p n r (Rmax (real32 l) 285+400) Z0 B ltac:(lra) ltac:(lra) G) as [_ H].
 apply IZR_le in N. unfold Rmax in *.
 destruct (Rle_dec (real32 l) 285);repeat split;intros;lra.
Qed.

(** First air update starts level. The mesh and first-air-quarter
    bounds are checked separately. *)
Definition recontact t tab := forall x z p ny launch contact sy cy,
 aimed t tab x z -> finite32 p -> -8192<=real32 p<=8192 ->
 finite32 ny -> 0<=real32 ny<=1.001 ->
 (launch<=real32 (FourBridge.raw p ny z) \/ launch<=340) ->
 851.15234375<=launch -> contact<=launch-70 ->
 (contact<=real32 p-31 -> cy+0.155<=sy) -> sy<=cy -> False.
Lemma no_contact t tab : RorySteering.tables t -> scan tab -> recontact t tab.
Proof.
 intros T A x z p ny l c a b C P Q F Y L V K H D.
 pose proof (component _ _ _ _ T A C) as B.
 destruct C as (yaw&slide&U&G&M&X&Z0&_).
 pose proof (step _ _ _ P Q F Y Z0 B).
 specialize (H ltac:(lra)). lra.
Qed.

Definition repeat_slide t := forall x z m a gx gz f yaw,
 small_speed x -> small_speed z -> 100<real32 (speed32 x z) ->
 SlideCarry.small m 1 -> SlideCarry.small a 1 ->
 SlideCarry.small gx 11 -> SlideCarry.small gz 11 -> SlideCarry.dragOK f ->
 ~finish t (SlideCarry.second x z m a gx gz f) yaw.
Lemma repeat_ok t : RorySteering.tables t -> repeat_slide t.
Proof.
 intros T x z m a gx gz f yaw X Z0 C M A G H F L.
 pose proof (SlideCarry.carry_checked _ _ _ _ _ _ _ X Z0 C M A G H F).
 pose proof (bounds _ _ _ T L). lra.
Qed.
(** A backward departure can look well aimed when only facing is
    compared. Grant any cosine and normalized stick independently.
    As in AirLip.reverse_v, the negative branch includes both the
    approach to zero and the additional two units above reverse drag. *)
Lemma negative_tick v m c :
 finite32 v -> -1000 <= real32 v <= -36 -> finite32 m ->
 0 <= real32 m <= 1 -> finite32 c -> -1 <= real32 c <= 1 ->
 finite32 (YawDynamics.air_v true v m c) /\
 real32 v <= real32 (YawDynamics.air_v true v m c) <= real32 v+3.853.
Proof.
 intros V L M N C E.
 destruct RorySteering.constants as [G [Q [B T]]].
 destruct (exact_int 2 ltac:(lia)) as [O F0].
 destruct (T11Ground.plus13 _ _ V G ltac:(lra)) as [V1 [_ U1]].
 destruct (T11Ground.mul13 _ _ B C ltac:(nra)) as [V2 [_ U2]].
 rewrite T in U2.
 assert (B2:-2 <= real32 (Float32.mul RorySteering.boost c) <= 2) by lra.
 assert (B3:-2 <= real32 (Float32.mul RorySteering.boost c)*real32 m <= 2) by (split;nra).
 destruct (T11Ground.mul13 _ _ V2 M ltac:(lra)) as [V3 [_ U3]].
 destruct (T11Ground.plus13 _ _ V1 V3 ltac:(lra)) as [V4 [_ U4]].
 destruct (T11Ground.plus13 _ _ V4 F0 ltac:(lra)) as [V5 [_ U5]].
 pose proof (Rmult_le_compat_r _ _ _ (proj1 N) (proj1 U2)).
 pose proof (Rmult_le_compat_r _ _ _ (proj1 N) (proj2 U2)).
 split; [exact V5|].
 change (real32 v <= real32 (Float32.add
   (Float32.add (Float32.add v RorySteering.drag) (Float32.mul (Float32.mul RorySteering.boost c) m))
    (single_int 2)) <= real32 v+3.853).
 split; nra.
Qed.

Inductive backward v : Z -> float32 -> Prop :=
 | takeoff : backward v 0 v
 | control n w m c : backward v n w ->
   finite32 m -> 0<=real32 m<=1 -> finite32 c -> -1<=real32 c<=1 ->
   backward v (n+1) (YawDynamics.air_v true w m c).
Definition reverse_limit := forall v n u,
 finite32 v -> -512<=real32 v<= -250 -> backward v n u -> (n<=25)%Z ->
 finite32 u /\ real32 v<=real32 u<=real32 v+3.853*IZR n /\
 real32 u<= -153.675.
Lemma reverse_ok : reverse_limit.
Proof.
 intros v n u V B L. induction L as [|n w m c L I M N C K];intro H.
 - split;[assumption|]. repeat split;lra.
 - destruct (I ltac:(lia)) as [W [[A D] E]].
   destruct (negative_tick _ _ _ W ltac:(lra) M N C K) as [U Q].
   apply IZR_le in H. rewrite plus_IZR in H |- *.
   split;[assumption|]. repeat split;lra.
Qed.

Definition pair t tab := recontact t tab /\ reach t tab /\ repeat_slide t.
Definition boundary := reverse_limit /\
 pair T11Facing.jp WallOrders.jp_atan /\
 pair T11Facing.us WallOrders.us_atan.
Theorem checked : boundary.
Proof.
 split;[exact reverse_ok|].
 destruct RorySteering.checked as [[J _] [U _]]. destruct scans as [A B].
 exact (conj (conj (no_contact _ _ J A) (conj (reach_ok _ _ J A) (repeat_ok _ J)))
             (conj (no_contact _ _ U B) (conj (reach_ok _ _ U B) (repeat_ok _ U)))).
Qed.
End FourLanding.
Theorem four_landing_checked : FourLanding.boundary.
Proof. exact FourLanding.checked. Qed.
