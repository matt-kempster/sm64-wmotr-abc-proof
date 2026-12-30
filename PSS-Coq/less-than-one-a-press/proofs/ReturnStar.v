(** Rising freefall from the stair corner on the second visit.
    The controller prefix and game replay are separate evidence. The
    movement hypotheses permit fresh headings on every airborne update. *)
From Coq Require Import ZArith Lia Reals Lra.
From compcert Require Import Floats Integers.
From PSS.Proofs Require Import DeckFloor BoxStar NearFinish PickupWindows RoryThird
  EarlyGround ReturnDrop ReturnFlight DeckPound Plane32 RolloutExit RailGate Source.
Module ReturnStar.
Module N := NearFinish.
Module D := ReturnDrop.
Module E := EarlyGround.
Local Open Scope R_scope.

(** A signed projection is bounded by the length of the velocity vector.
    m is an upper envelope for the magnitude of forward speed. Start at
    10, allow drag of only 1/3, and charge nothing for rotating the basis.
    Allocate 0.1 for error on each displacement. External pushes are not
    assumed to obey this model. No angle links two successive moves. *)
Inductive walk : Z -> R -> R -> Prop :=
| start : walk 0 10 0
| next : forall n m d c s v e,
  walk n m d -> 0<=c<=1 -> c*c+s*s<=10001/10000 ->
  v*v<=(m-1/3+3/2*c)^2+101*s*s -> e<=v+1/10 ->
  walk (n+1) (m-1/3+3/2*c) (d+e).
Definition cap i := 10+7/6*i.
Definition base i := 101/10*i+2/3*i*(i+1).
Definition cost i := 3/4*(12-i).

Lemma charge i : (1<=i<=11)%Z ->
 (cost (IZR i)*cap (IZR i))^2 <=
 204*((IZR i/6+cost (IZR i))*cap (IZR i)-51*10001/10000).
Proof.
 intro I. unfold cost,cap.
 assert (i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/
         i=9 \/ i=10 \/ i=11)%Z by lia.
 repeat match goal with H:_ \/ _ |- _ => destruct H end;subst;lra.
Qed.

Lemma single i c s m v : (1<=i<=11)%Z ->
 0<=m<=cap (IZR i) -> c*c+s*s<=10001/10000 ->
 v*v<=m^2+101*s*s ->
 v<=(cap (IZR i)+m)/2+cost (IZR i)*(1-c)+IZR i/6.
Proof.
 intros I M C V. pose proof (charge i I) as H.
 assert (P:0<cap (IZR i)) by (unfold cap;destruct I as [A B];apply IZR_le in A;lra).
 assert (T:51*s*s<=cap (IZR i)*(cost (IZR i)*(1-c)+IZR i/6)).
 { pose proof (Rle_0_sqr (102*c-cost (IZR i)*cap (IZR i))). unfold Rsqr in *;nra. }
 pose proof (Rle_0_sqr (v-cap (IZR i))). unfold Rsqr in *.
 apply Rmult_le_reg_l with (r:=cap (IZR i));[exact P|]. nra.
Qed.

Lemma invariant n m d : walk n m d -> (n<=11)%Z ->
 (0<=n)%Z /\ 10-IZR n/3<=m<=cap (IZR n) /\
 d-(11-IZR n)/2*(cap (IZR n)-m)<=base (IZR n).
Proof.
 intro T. induction T as [|n m d c s v e T IH C K V L];intro I.
 - unfold base,cap. split;[lia|]. simpl;lra.
 - destruct (IH ltac:(lia)) as [J [M R0]].
   assert (N:IZR n<=10) by (assert (Z0:(n<=10)%Z) by lia;apply IZR_le in Z0;lra).
   assert (A:0<=m-1/3+3/2*c<=cap (IZR (n+1))).
   { unfold cap in *. rewrite plus_IZR. lra. }
   pose proof (single (n+1)%Z c s _ _ ltac:(lia) A K V).
   split;[lia|]. rewrite plus_IZR in *. unfold cap,cost,base in *.
   split;[lra|]. nra.
Qed.

Lemma distance n m d : walk n m d -> (n<=11)%Z -> d<=1991/10.
Proof.
 intros T I. destruct (invariant _ _ _ T I) as [J [M H]].
 apply IZR_le in I,J. unfold cap,base in *.
 assert (P:0<=(11-IZR n)*m) by nra. nra.
Qed.

(** The bare minimum vertical speed in the ideal unrounded arc. *)
Definition minimum := forall v n, (0<=n)%Z ->
 -4435<=PickupWindows.arc v n -> 89/5<=v.
Lemma least : minimum.
Proof.
 intros v n T H. unfold PickupWindows.arc in H.
 assert (P:(0<=(n-5)*(10*n-49))%Z) by (destruct (Z_le_gt_dec n 4);nia).
 apply IZR_le in P. rewrite mult_IZR,!minus_IZR,mult_IZR in P.
 apply IZR_le in T. destruct (Req_dec (IZR n) 0) as [E0|E0];[rewrite E0 in H;lra|].
 apply Rnot_lt_le. intro V. nra.
Qed.

(** The +26 lift loses the two adjacent polls by exactly one unit each.
    The interval still holds if the upper envelope allows half a unit. *)
Lemma arc26 n : (0<=n)%Z ->
 (N.rise 26 n<=98 /\ (49<=N.rise 26 n <-> 3<=n<=11))%Z.
Proof.
 intro T. unfold N.rise. change ((26+78)/4)%Z with 26%Z.
 assert (A:(0<=(n-7)*(n-7))%Z) by (destruct (Z_le_gt_dec n 7);nia).
 destruct (Z.min_spec n 26) as [[L E0]|[L E0]]; rewrite E0;
 destruct (Z_le_gt_dec n 2); destruct (Z_le_gt_dec n 11);repeat split;nia.
Qed.

(** A direct touch, or an ordinary ground pound with at most 110
    additional rise. Even the latter has to reach the disk. *)
Definition chance X Y Z0 :=
 BoxStar.radius_test X Z0 /\ -4435<=Y.
Definition effort n a b X Z0 :=
 forall d, d=X-a \/ d=a-X \/ d=Z0-b \/ d=b-Z0 ->
 exists m r, walk n m r /\ d<=r+19/10.
Definition blocked := forall x y z u h v a b X Y Z0 n,
 D.side x y z u h v -> -1<=u-a<=1 -> -1<=v-b<=1 ->
 (0<=n)%Z -> Y<=y+1/2+IZR (N.rise 26 n) ->
 effort n a b X Z0 -> ~chance X Y Z0.
Lemma corner : blocked.
Proof.
 intros x y z u h v a b X Y Z0 n [[_ [L _]] [_ G]] A B T V M [R K].
 assert (I:48<IZR (N.rise 26 n)) by lra. apply lt_IZR in I.
 assert (U:(n<=11)%Z) by (pose proof (arc26 n T);lia).
 assert (P:forall d, d=X-a \/ d=a-X \/ d=Z0-b \/ d=b-Z0 -> d<=201).
 { intros d H. destruct (M d H) as (m&r&W&Q).
   pose proof (distance _ _ _ W U). lra. }
 specialize (G a b X Z0 A B R). unfold N.gap in G.
 destruct G as [G|[G|[G|G]]]; (apply (Rlt_not_le _ _ G); apply P; auto).
Qed.
Definition coverage d := forall x y z, RailGate.finite32 y ->
 (PickupWindows.later (RailGate.real32 x) (RailGate.real32 y) (RailGate.real32 z) \/
  PickupWindows.contact (RailGate.real32 x) (RailGate.real32 y) (RailGate.real32 z)) ->
 DeckFloor.result d x y z.
Lemma cover d : DeckFloor.extended d -> coverage d.
Proof.
 intros H x y z F G. apply H;[exact F|destruct G as [[A _]|[A _]];exact A|].
 unfold PickupWindows.later,PickupWindows.contact,BoxStar.star_y,DeckFloor.band in *.
 destruct G as [[_ T]|[_ T]];lra.
Qed.
(** Collection does not require an attack. Test the body at any action.
    h may be zero, or any net lift up to the full ground-pound startup.
    X and Z are the coordinates at overlap, including any corrections. *)
Lemma required X Y Z0 h : h<=110 -> PickupWindows.contact X (Y+h) Z0 ->
 chance X Y Z0.
Proof.
 intros T [R K]. split;[exact R|]. unfold BoxStar.star_y in K;lra.
Qed.
Definition all_actions d :=
 (forall x y z X Y Z0 h, RoryThird.live d x y z -> y<= -3938 ->
   Z0<=z+1536 -> Y<=y+48 -> h<=110 -> ~PickupWindows.contact X (Y+h) Z0) /\
 (forall x y z u f v old floor a b X Y Z0 n h,
   RoryThird.live d x y z -> RoryThird.live d u f v ->
   y<= -3938 -> v-z<=500 ->
   finite32 old -> finite32 floor -> -8192<=real32 floor<=8192 ->
   real32 old<=y+1 -> f-1<=real32 floor ->
   Float32.cmp Cgt old (Float32.add floor (single_int 100))=true ->
   -1<=u-a<=1 -> -1<=v-b<=1 ->
   (0<=n)%Z -> Y<=y+1/2+IZR (N.rise 26 n) ->
   effort n a b X Z0 -> h<=110 -> ~PickupWindows.contact X (Y+h) Z0).
Lemma all_block d : N.room d=true -> D.gate d -> all_actions d.
Proof.
 intros M G. split.
 - intros x y z X Y Z0 h L K V U H C. destruct (required _ _ _ _ H C) as [R T].
   pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))).
   pose proof (proj1 (proj2 (N.room_geometry d M x y z L)) ltac:(lra) ltac:(lra)). lra.
 - intros x y z u f v old floor a b X Y Z0 n h L F U V A B C K I H P Q T W J R S.
   pose proof (G x y z u f v old floor L F U V A B C K I H) as Side.
   exact (corner x y z u f v a b X Y Z0 n Side P Q T W J (required _ _ _ _ R S)).
Qed.

Definition boundary := minimum /\ PickupWindows.arc (89/5) 5= -4435 /\
 (forall n, (0<=n)%Z -> (49<=N.rise 26 n <-> 3<=n<=11)%Z) /\
 (forall n m d, walk n m d -> (n<=11)%Z -> d<=1991/10) /\
 blocked /\ coverage E.jp /\ coverage E.us /\
 all_actions E.jp /\ all_actions E.us /\
 ReturnDrop.boundary /\ ReturnFlight.boundary /\ RolloutExit.boundary.
Lemma checked : boundary.
Proof.
 destruct DeckFloor.geometry as [J U]. destruct DeckFloor.scans as [A C].
 destruct Plane32.checked as [F G].
 split;[exact least|]. split;[unfold PickupWindows.arc;lra|].
 split;[intros n T;exact (proj2 (arc26 n T))|]. split;[exact distance|].
 split;[exact corner|]. split;[exact (cover _ (DeckFloor.wide _ J A F))|].
 split;[exact (cover _ (DeckFloor.wide _ U C G))|].
 destruct N.terrain as [_ [_ [P Q]]].
 destruct D.checked as [_ [_ [_ [R [S _]]]]].
 split;[exact (all_block _ P R)|]. split;[exact (all_block _ Q S)|].
 exact (conj return_drop_checked (conj return_flight_checked rollout_exit_checked)).
Qed.
End ReturnStar.
Theorem return_star_checked : ReturnStar.boundary.
Proof. exact ReturnStar.checked. Qed.
