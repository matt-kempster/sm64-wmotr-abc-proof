(** Which ordinary reflection sequences can aim at Rory's pin?
    Each turn uses the glancing guard and reverses the speed sign.
    A correction without a turn does not enter this list. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Integers Floats.
From PSS.Proofs Require Import Mesh EarlyGround InsideRail Brake868 EastTurn
  SecondTurn WallOrders RoryThird LipTurns RailGate T11Facing RorySteering
  RoryCosine SkipPinData.
Import ListNotations SecondTurn.
Module Before1050.
Local Open Scope Z_scope.
Module B := Brake868.
Definition near t :=
 (1150 <=? B.high B.px t) && (B.low B.px t <=? 2500) &&
 (-4697 <=? B.high B.z t) && (B.low B.z t <=? -1300).
Definition walls d := filter near (LipTurns.all_walls d).
Definition local n :=
 let r := n mod 32768 in (r <=? 102) || ((16384 <=? r) && (r <=? 16984)).
Definition data d t :=
 map (EastTurn.yaw d t) [1193;1194;1185;1186;1048;1050;1044;1049] =
 map (@Some Z) [-1297;-1297;-16058;-16058;16445;16445;16984;16984] /\
 length (walls d) = 58%nat /\
 forallb (fun tri => match EastTurn.surface_yaw t tri with
    | Some n => local n | None => false end) (walls d) = true.
Lemma jp : data InsideRail.jp WallOrders.jp_atan.
Proof. unfold data. split; [vm_compute;reflexivity|]. split; vm_compute;reflexivity. Qed.
Lemma us : data InsideRail.us WallOrders.us_atan.
Proof. unfold data. split; [vm_compute;reflexivity|]. split; vm_compute;reflexivity. Qed.
Definition edge a b := exists n, local n=true /\ turns n a b.
Lemma includes d t : data d t -> forall tri n a b,
 In tri (LipTurns.all_walls d) -> near tri=true ->
 EastTurn.surface_yaw t tri=Some n -> turns n a b -> edge a b.
Proof.
 intros [_ [_ H]] tri n a b W P Y T. exists n. split; [|assumption].
 assert (I: In tri (walls d)) by (apply filter_In; auto).
 apply (proj1 (forallb_forall _ _) H) in I. rewrite Y in I. exact I.
Qed.

Definition bends := forall a m b,
 turns (-1297) a m -> turns (-16058) m b ->
 (16384 <= a <= 32767 -> -8973 <= b <= -5137) /\
 (-16384 <= a < 0 -> 23796 <= b <= 27632).
Lemma bend_ok : bends.
Proof.
 intros a m b A T. destruct (RoryThird.guards _ _ _ A) as [H [[i I] U]].
 destruct (RoryThird.guards _ _ _ T) as [K [[j J] V]].
 destruct A as [F _]. unfold passes in F.
 destruct (short_spec (-1297-a)) as [R [l L]].
 pose proof (V 0). pose proof (V 1).
 assert (D : b = a-29522+65536*(j-i)) by lia.
 split; intro Q; lia.
Qed.
Definition third := forall a m b c,
 turns (-1297) a m -> turns (-16058) m b -> turns 16445 b c ->
 (16384 <= a <= 32767 -> -27245 <= c <= -23673) /\
 (-16384 <= a < 0 -> 5524 <= c <= 9094).
Lemma third_ok : third.
Proof.
 intros a m b c A T C. destruct (bend_ok _ _ _ A T) as [U V].
 destruct (RoryThird.guards _ _ _ C) as [R [[i I] P]].
 pose proof (P (-1)). pose proof (P 0). split; intro Q; lia.
Qed.

(** Reduce modulo a half turn. A pair of reflections contributes the
    difference of the two doubled offsets. The map check covers end walls
    as well as rails, even in orders impossible on the actual road. *)
Lemma classify n : local n=true ->
 exists q d, n=32768*q+d /\ (0<=d<=102 \/ 16384<=d<=16984).
Proof.
 unfold local. rewrite orb_true_iff, andb_true_iff, !Z.leb_le.
 intro H. exists (n/32768), (n mod 32768).
 pose proof (Z.mod_pos_bound n 32768 ltac:(lia)).
 pose proof (Z.div_mod n 32768 ltac:(lia)). lia.
Qed.
Lemma one a b : edge a b -> exists j, 0<=b+a-32768*j<=1200.
Proof.
 intros [n [P T]]. destruct (classify n P) as [q [d [D E]]].
 destruct (RoryThird.guards _ _ _ T) as [_ [[i I] _]].
 destruct E; [exists (2*q+2*i)|exists (2*q+2*i+1)];lia.
Qed.
Inductive pairs (a:Z) : nat -> Z -> Prop :=
| none : pairs a O a
| more : forall k b c y, pairs a k b -> edge b c -> edge c y -> pairs a (S k) y.
Lemma drift a k y : pairs a k y ->
 exists j, -1200*Z.of_nat k <= y-a-32768*j <= 1200*Z.of_nat k.
Proof.
 intro D. induction D as [|k b c y L IH E F].
 - exists 0. rewrite Nat2Z.inj_0. lia.
 - destruct IH as [i I]. destruct (one _ _ E) as [p P].
   destruct (one _ _ F) as [q Q]. exists (i+q-p).
   rewrite Nat2Z.inj_succ. lia.
Qed.

(** A nearly axial exit cannot have reflected off the long rails, since
    the glancing check would have discarded that turn. *)
Definition axial a r := exists j, -r<=a-32768*j<=r.
Lemma previous a b r : edge a b -> r<=4800 -> axial b r ->
 exists i, 0<=a+b-32768*i<=204.
Proof.
 intros [n [P T]] R [j J]. destruct (classify n P) as [q [d [D E]]].
 destruct (RoryThird.guards _ _ _ T) as [_ [[i I] V]].
 destruct E as [L|L].
 - exists (2*q+2*i). lia.
 - exfalso. apply (V ((j-q)/2)).
   pose proof (Z.mod_pos_bound (j-q) 2 ltac:(lia)).
   pose proof (Z.div_mod (j-q) 2 ltac:(lia)). lia.
Qed.
Lemma unwind a k y : pairs a k y -> forall r,
 r+204*Z.of_nat k<=4800 -> axial y r -> axial a (r+204*Z.of_nat k).
Proof.
 intro D. induction D as [|k b c y L IH E F];intros r R A.
 - rewrite Nat2Z.inj_0. replace (r+204*0) with r by lia. exact A.
 - rewrite Nat2Z.inj_succ in *.
   destruct (previous c y r F ltac:(lia) A) as [p P].
   destruct A as [j J]. assert (C : axial c (r+204)) by (exists (p-j);lia).
   destruct (previous b c (r+204) E ltac:(lia) C) as [q Q].
   replace (r+204*Z.succ (Z.of_nat k)) with (r+204+204*Z.of_nat k) by lia.
   apply IH;[lia|exists (q-p+j);lia].
Qed.

(** The lifted angle cannot cross the axis in the positive direction.
    If it ever got that close, unwinding the end-wall turns alone
    would put the start closer to the axis than the first bend permits. *)
Lemma sector a k y : pairs a k y -> -8973<=a -> Z.of_nat k<=16 ->
 1200+204*Z.of_nat k < -a ->
 exists j, a-1200*Z.of_nat k <= y-32768*j <= -1200.
Proof.
 intro D. induction D as [|k b c y L IH E F]; intros A K R.
 - exists 0. rewrite Nat2Z.inj_0. lia.
 - rewrite Nat2Z.inj_succ in *.
   destruct (IH A ltac:(lia) ltac:(lia)) as [i I].
   destruct (one _ _ E) as [p P]. destruct (one _ _ F) as [q Q].
   exists (i+q-p). split; [lia|].
   destruct (Z_le_gt_dec (y-32768*(i+q-p)) (-1200)) as [H|H]; [exact H|].
   assert (Y : axial y 1200) by (exists (i+q-p);lia).
   pose proof (unwind _ _ _ (more a k b c y L E F) 1200) as U.
   rewrite Nat2Z.inj_succ in U. destruct (U ltac:(lia) Y) as [v V]. lia.
Qed.
Definition lower := forall a k y, pairs a k y -> -8973<=a<= -5137 ->
 (-32768<=y< -16384 -> 14<=2*Z.of_nat k /\ (a= -5539 -> 20<=2*Z.of_nat k)) /\
 (-24640<=y<= -24064 -> 26<=2*Z.of_nat k) /\
 (a= -5539 -> -24544<=y<= -24529 -> 32<=2*Z.of_nat k).
Lemma limits : lower.
Proof.
 intros a k y L A.
 destruct (Z_le_gt_dec (Z.of_nat k) 16) as [K|K];[|lia].
 destruct (sector _ _ _ L ltac:(lia) K ltac:(lia)) as [j J]. lia.
Qed.

(** Separate the speed sign from the angle. Here the starting and ending
    speeds are positive, with no other sign changes or sources of steering.
    The first comparison even allows half a unit of total extra speed. *)
Module D := SkipPinData.
Module F := T11Facing.
Definition signs k p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a, D.fixed c with
   | Some i,Some j =>
       ((0<=?i) || (0<=?j) || ((2048<=?k) && (k<?3072))) &&
       ((k<?1500) || (1560<?k) || ((0<=?i) && (0<=?12*i+11*j) && (11*i+13*j<=?0)))
   | _,_ => false end
 | _ => false end.
Fixpoint scan k (d:list (init_data*init_data)) :=
 match d with [] => true | p::r => signs k p && scan (k+1) r end.
Lemma scanned d k i p : scan k d=true -> nth_error d i=Some p ->
 signs (k+Z.of_nat i) p=true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T; try discriminate.
 - simpl in T. inversion T; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1+Z.of_nat i) by lia. exact (IH _ _ H T).
Qed.
Lemma directions t y a c : scan 0 (F.dirs t)=true ->
 RorySteering.lookup t y a c -> -32768<=y<=32767 ->
 ((real32 a<0)%R -> (real32 c<0)%R -> -32768<=y< -16384) /\
 (24000<=y<=24975 -> (0<=real32 a /\ 0<=12*real32 a+11*real32 c /\ 11*real32 a+13*real32 c<=0)%R).
Proof.
 intros H L Y. unfold RorySteering.lookup in L.
 pose proof (scanned _ _ _ _ H L) as W. rewrite Z.add_0_l in W.
 unfold signs in W. destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt in W.
 unfold RoryCosine.bin in W.
 pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
 pose proof (Z.div_mod y 65536 ltac:(lia)).
 rewrite Z2Nat.id in W by (apply Z.div_pos;lia).
 pose proof (Z.div_mod (y mod 65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (y mod 65536) 16 ltac:(lia)).
 rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
 destruct W as [P Q]. split.
 - intros X Z0. destruct P as [[P|P]|P];[apply IZR_le in P;lra|apply IZR_le in P;lra|lia].
 - intro Y0. destruct Q as [Q|[[G T] M]]; [lia|].
   apply IZR_le in G,T,M. rewrite plus_IZR,!mult_IZR in T,M. repeat split;lra.
Qed.
Lemma jp_table : scan 0 (F.dirs F.jp)=true. Proof. vm_compute. reflexivity. Qed.
Lemma us_table : scan 0 (F.dirs F.us)=true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition budget t := forall a k y u v s,
 pairs a k y -> (-8973<=a<= -5137)%Z -> (-32768<=y<=32767)%Z ->
 RorySteering.lookup t y u v ->
 9228564/32768 <= s -> s + IZR (2*Z.of_nat k) <= 9656371/32768 + 1/2 ->
 (2*Z.of_nat k<=13)%Z /\ ~ (real32 u<0 /\ real32 v<0).
Lemma budget_ok t : scan 0 (F.dirs t)=true -> budget t.
Proof.
 intros S a k y u v s H A Y L C T. assert (K:(2*Z.of_nat k<=13)%Z).
 { destruct (Z_le_gt_dec (2*Z.of_nat k) 13); [assumption|].
   assert (J:(14<=2*Z.of_nat k)%Z) by lia. apply IZR_le in J. lra. }
 split;[exact K|]. intros [X Z0].
 pose proof (proj1 (directions _ _ _ _ S L Y) X Z0) as W.
 pose proof (proj1 (limits _ _ _ H A) W). lia.
Qed.
Local Open Scope Z_scope.

(** The opposite speed sign needs an odd number of turns. Check which
    single turns can finish west and downhill, including a wall query
    window. The X projection and Z tolerance are explicit premises. *)
Definition place tri :=
 (1354<=?B.low B.px tri) && (-2811<=?B.low B.z tri) &&
 ((B.high B.y tri <? -1965) || (2275<=?B.low B.px tri) ||
  ((B.high B.px tri<=?1456) && (B.high B.z tri<=? -2810)) ||
  ((1405<=?B.low B.px tri) && (-1719<=?B.low B.z tri))).
Definition ends d t := forallb (fun tri =>
 match EastTurn.surface_yaw t tri with
 | Some n => (102 <? n mod 32768) || place tri
 | None => false end) (walls d) = true.
Lemma jp_ends : ends InsideRail.jp WallOrders.jp_atan. Proof. vm_compute. reflexivity. Qed.
Lemma us_ends : ends InsideRail.us WallOrders.us_atan. Proof. vm_compute. reflexivity. Qed.

Lemma last d t tri n a y : data d t -> ends d t -> In tri (walls d) ->
 EastTurn.surface_yaw t tri=Some n -> turns n a y ->
 23796<=a<=27632 -> -32768<=y< -16384 ->
 place tri=true /\ 0<=a+y<=204.
Proof.
 intros [_ [_ W]] H I N T A Y. unfold ends in H.
 pose proof (proj1 (forallb_forall _ _) W tri I) as P.
 pose proof (proj1 (forallb_forall _ _) H tri I) as G.
 cbv beta in P,G. rewrite N in P,G. unfold local in P.
 rewrite orb_true_iff,andb_true_iff,!Z.leb_le in P.
 rewrite orb_true_iff,Z.ltb_lt in G.
 destruct (RoryThird.guards _ _ _ T) as [_ [[j J] _]].
 pose proof (Z.mod_pos_bound n 32768 ltac:(lia)).
 pose proof (Z.div_mod n 32768 ltac:(lia)).
 assert (C:a+y=2*(n mod 32768)+65536*(j+n/32768)) by lia.
 split; [destruct G as [G|G];[exfalso;lia|exact G]|lia].
Qed.
Local Open Scope R_scope.
Definition query tri x z :=
 IZR (B.low B.px tri)<=x<=IZR (B.high B.px tri) /\
 IZR (B.low B.z tri)-51<=z<=IZR (B.high B.z tri)+51.
Definition correction d t table := forall tri n a y u v x z s dx dz,
 In tri (walls d) -> EastTurn.surface_yaw t tri=Some n -> turns n a y ->
 (23796<=a<=27632)%Z -> (-32768<=y< -16384)%Z ->
 ((24000<=a<=24975)%Z \/ (-24640<=y<= -24064)%Z) ->
 RorySteering.lookup table a u v -> s<=0 ->
 query tri (x+s*real32 u+dx) (z+s*real32 v+dz) ->
 (x<=2275 -> z<= -4040 -> 1906<=12*dx+11*dz) /\
 (2224<=x<=2226 -> -2900<=z<= -2810 -> (-1965<=B.high B.y tri)%Z ->
  49<=dx \/ 11*dx+13*dz<= -6615 \/ 1588<=12*dx+11*dz).
Lemma correction_ok d t table : data d t -> ends d t ->
 scan 0 (F.dirs table)=true -> correction d t table.
Proof.
 intros D0 H S tri n a y u v x z s dx dz I N T A Y M L V [X Z0].
 destruct (last _ _ _ _ _ _ D0 H I N T A Y) as [P G].
 destruct (proj2 (directions _ _ _ _ S L ltac:(lia)) ltac:(lia)) as [U [Q R]].
 assert (U0:s*real32 u<=0) by nra.
 assert (Q0:12*(s*real32 u)+11*(s*real32 v)<=0) by nra.
 assert (R0:0<=11*(s*real32 u)+13*(s*real32 v)) by nra.
 unfold place in P. rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le,Z.ltb_lt in P.
 destruct P as [[P1 P2] W]. apply IZR_le in P1,P2. split.
 - intros. lra.
 - intros X0 Z1 Y0. destruct W as [[[W|W]|[W B0]]|[W B0]].
   + lia.
   + left. apply IZR_le in W. lra.
   + right;left. apply IZR_le in W,B0. lra.
   + right;right. apply IZR_le in W,B0. lra.
Qed.
Local Open Scope Z_scope.

Definition other_exit := forall a k y, pairs a k y -> -5211<=a<= -3256 ->
 -32768<=y< -16384 -> 20<=2*Z.of_nat k /\ (a= -4196 -> 22<=2*Z.of_nat k).
Lemma other_ok : other_exit.
Proof.
 intros a k y L A Y. destruct (Z_le_gt_dec (Z.of_nat k) 9) as [K|K].
 - destruct (sector _ _ _ L ltac:(lia) ltac:(lia) ltac:(lia)) as [j J]. lia.
 - split; [lia|]. intro E.
   destruct (Z_le_gt_dec (Z.of_nat k) 10) as [B0|B0];[|lia].
   destruct (sector _ _ _ L ltac:(lia) ltac:(lia) ltac:(lia)) as [j J]. lia.
Qed.
Definition recorded := turns (-1297) 23983 (-26577) /\
 turns (-16058) (-26577) (-5539) /\ turns 16445 (-5539) (-27107) /\
 turns 16445 24912 7978 /\ turns (-16384) 7978 24790 /\
 turns 0 24544 (-24544).
Lemma examples : recorded.
Proof. unfold recorded, turns, passes, bounce, EastTurn.turn, short.
 vm_compute; intuition discriminate. Qed.

Definition instance d t table :=
 data d t /\ ends d t /\ scan 0 (F.dirs table)=true /\
 (forall tri n a b, In tri (LipTurns.all_walls d) -> near tri=true ->
    EastTurn.surface_yaw t tri=Some n -> turns n a b -> edge a b) /\
 budget table /\ correction d t table.
Lemma certify d t table : data d t -> ends d t -> scan 0 (F.dirs table)=true ->
 instance d t table.
Proof. intros W H S. exact (conj W (conj H (conj S (conj (includes _ _ W)
  (conj (budget_ok _ S) (correction_ok _ _ _ W H S)))))). Qed.
(** Isolated 894 turn, with the road still selected at its X endpoint.
    Model the lower end-wall push by its ideal Z target -2786. Explicit
    residuals cover rounding, the upper push and any other displacement. *)
Definition corner k p :=
 (k<?2516) || (2596<?k) ||
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i,Some j =>
       (-77*17179869184<=?100*i) && (100*i<=? -64*17179869184) &&
       (-77*17179869184<=?100*j) && (100*j<=? -64*17179869184)
   | _,_ => false end
 | _ => false end.
Fixpoint corners k (d:list (init_data*init_data)) :=
 match d with [] => true | p::r => corner k p && corners (k+1) r end.
Lemma corner_at d k i p : corners k d=true -> nth_error d i=Some p ->
 corner (k+Z.of_nat i) p=true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T; try discriminate.
 - simpl in T. inversion T; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1+Z.of_nat i) by lia. exact (IH _ _ H T).
Qed.
Local Open Scope R_scope.
Lemma corner_dir t y a c : corners 0 (F.dirs t)=true ->
 RorySteering.lookup t y a c -> (-25280<=y<= -24000)%Z ->
 -77/100<=real32 a<= -64/100 /\ -77/100<=real32 c<= -64/100.
Proof.
 intros H L Y. unfold RorySteering.lookup in L.
 pose proof (corner_at _ _ _ _ H L) as W. rewrite Z.add_0_l in W.
 unfold corner in W. rewrite orb_true_iff,orb_true_iff,!Z.ltb_lt in W.
 destruct W as [W|W].
 - unfold RoryCosine.bin in W. rewrite Z2Nat.id in W by (apply Z.div_pos;
     pose proof (Z.mod_pos_bound y 65536 ltac:(lia));lia).
   pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
   pose proof (Z.div_mod y 65536 ltac:(lia)).
   pose proof (Z.div_mod (y mod 65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (y mod 65536) 16 ltac:(lia)). lia.
 - destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
   destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
   rewrite !andb_true_iff,!Z.leb_le in W. destruct W as [[[U V] G] B0].
   rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
   apply IZR_le in U,V,G,B0. rewrite !mult_IZR in U,V,G,B0. repeat split;lra.
Qed.
Definition after894 d t := forall y a c scale x z,
 RorySteering.lookup t y a c -> (-25280<=y<= -24000)%Z ->
 68<=scale<=80 ->
 -1/4<=x-(1456+scale*real32 a)<=1/4 ->
 -1/4<=z-(-2760+scale*real32 c)<=1/4 ->
 1394<=x<=1413 /\ -2822<=z<= -2803 /\ -24<z+2810<24 /\
 (forall dx dz ix iy iz, -40<=dx<=40 -> -20<=dz<=80 ->
  ix<=x+dx<ix+1 -> iz-1<z+(24-(z+2810))+dz<=iz ->
  ~ RoryThird.live d ix iy iz).
Lemma drop d t : RoryThird.floors d=true -> corners 0 (F.dirs t)=true -> after894 d t.
Proof.
 intros G T y a c scale x z L Y S X Z0.
 destruct (corner_dir _ _ _ _ T L Y) as [U V].
 assert (P:1394<=x<=1413) by nra. assert (Q: -2822<=z<= -2803) by nra.
 split;[exact P|]. split;[exact Q|]. split;[lra|].
 intros dx dz ix iy iz C E B0 A W.
 pose proof (RoryThird.support d G _ _ _ W ltac:(lra) ltac:(lra)). lra.
Qed.
Local Open Scope Z_scope.

Definition boundary :=
 EastTurn.JP.code=true /\ EastTurn.US.code=true /\ SecondTurn.guards=true /\
 instance InsideRail.jp WallOrders.jp_atan F.jp /\
 instance InsideRail.us WallOrders.us_atan F.us /\
 after894 EarlyGround.jp F.jp /\ after894 EarlyGround.us F.us /\
 recorded /\ bends /\ third /\ other_exit /\ lower.
Theorem checked : boundary.
Proof.
 split; [exact (proj1 EastTurn.checked)|].
 split; [exact (proj1 (proj2 EastTurn.checked))|]. split;[vm_compute;reflexivity|].
 split; [exact (certify _ _ _ jp jp_ends jp_table)|].
 split; [exact (certify _ _ _ us us_ends us_table)|].
 split; [apply drop;[exact RoryThird.jp_floors|vm_compute;reflexivity]|].
 split; [apply drop;[exact RoryThird.us_floors|vm_compute;reflexivity]|].
 exact (conj examples (conj bend_ok (conj third_ok (conj other_ok limits)))).
Qed.
End Before1050.
Theorem before1050_checked : Before1050.boundary.
Proof. exact Before1050.checked. Qed.
