(** A backwards test for the last upper-body turn before Rory's brake.
    This is a geometric necessary condition, not an execution theorem.
    Explicit residuals bound departures from a radius-50 normal offset
    and from straight ground movement. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh RailGate Brake868 EarlyGround InsideRail
 EastTurn SecondTurn WallOrders T11Facing RoryCosine RorySteering RoryThird
 SkipPinData Before1050 PinSpeed PinEntry.
Import ListNotations PSSMesh.
Module PinLastWall.
Module B := Brake868.
Module F := T11Facing.
Module D := SkipPinData.
Module W := WallOrders.
Module T := RoryThird.
Local Open Scope Z_scope.

(** Enclose a displacement of 50 along the unit normal. Exact axes
    get the signed offset. A small component costs at most one unit. *)
Definition shift u v h :=
 if (v =? 0) && (h =? 0) then 50*Z.sgn u else 0.
Definition pad u v h :=
 if (v =? 0) && (h =? 0) then 0 else
 if u =? 0 then 0 else if 50*Z.abs u <=? Z.abs v then 1 else 50.
Definition extent f g t :=
 let n := normal t in let u:=f n in let v:=g n in let h:=B.y n in
 let j:=shift u v h in let r:=pad u v h in
 (B.low f t + j-r-3, B.high f t + j+r+3).
Definition xspan := extent B.px B.z.
Definition zspan := extent B.z B.px.

(** A disjunction evaluated on all static walls in both editions. *)
Definition skip t :=
 let '(a,b) := xspan t in let '(l,h) := zspan t in
 (B.high B.y t <? -1965) || (-1600 <? B.low B.y t) ||
 (b <? 1444) || (h <? -2822) || (-1780 <? l) ||
 (2276 <? a) || (470000 <? 100*a-113*h).
Definition survivor d := filter (fun p => negb (skip (snd p))) (W.walls d).
Definition describe table (p:Z*triangle) :=
 let '(i,t):=p in (i,xspan t,zspan t,EastTurn.surface_yaw table t).
Definition rows : list (Z*(Z*Z)*(Z*Z)*option Z) :=
 [(893,(1351,1459),(-2763,-2757),Some 0);
  (894,(1351,1459),(-2763,-2757),Some 0);
  (1048,(1396,1509),(-4033,-2806),Some 16445);
  (1050,(1396,1509),(-4033,-2806),Some 16445)].
Definition survey d table := map (describe table) (survivor d) = rows.
Lemma jp_walls : survey InsideRail.jp W.jp_atan. Proof. vm_compute. reflexivity. Qed.
Lemma us_walls : survey InsideRail.us W.us_atan. Proof. vm_compute. reflexivity. Qed.

(** The slab on which the upper road exists has a stricter east bound
    than the whole level. In particular the high triangles beyond the
    east rail end at or below Z = -2810. *)
Definition floor_row d j :=
 match B.decode d (Z.of_nat j) with
 | None => false
 | Some t => (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
    (-1450 <? B.low B.y t) || (B.high B.px t <=? 2275) || (B.high B.z t <=? -2810)
 end.
Definition floors d := forallb (floor_row d) (seq 0 1126)=true.
Lemma jp_floors : floors EarlyGround.jp. Proof. vm_compute. reflexivity. Qed.
Lemma us_floors : floors EarlyGround.us. Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.
Definition supported d x z := exists ix iy iz,
 T.live d ix iy iz /\ iy<= -1450 /\ ix<=x<ix+1 /\ iz-1<z<=iz.
Lemma east d x z : floors d -> supported d x z -> -2810<z -> x<2276.
Proof.
 intros S (i&j&k&(l&t&I&H&U&(a&b&c&A&B0&C&V&X&Y&Z0)&L)&J&P&Q) Z1.
 unfold floors in S. rewrite forallb_forall in S.
 specialize (S (Z.to_nat l) ltac:(apply in_seq; lia)).
 unfold floor_row in S. rewrite Z2Nat.id in S by lia. rewrite H in S.
 rewrite !orb_true_iff,!Z.leb_le,Z.ltb_lt in S.
 pose proof (B.linear_bounds B.px t _ _ _ A B0 C V) as HX.
 pose proof (B.linear_bounds B.y t _ _ _ A B0 C V) as HY.
 pose proof (B.linear_bounds B.z t _ _ _ A B0 C V) as HZ.
 change (B.value B.px t a b c = i) in X.
 change (B.value B.y t a b c = j) in Y.
 change (B.value B.z t a b c = k) in Z0.
 rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 destruct S as [[[[S|S]|S]|S]|S];[lia|apply IZR_le in S|apply IZR_lt in S|apply IZR_le in S|apply IZR_le in S];lra.
Qed.

Local Open Scope Z_scope.
Definition check k p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i,Some j =>
     ((k<?2516) || (2596<?k) ||
      ((113*j<=?100*i) && (100*i<=?86*j))) &&
     ((k<?3555) || (3635<?k) ||
      ((-77*17179869184<=?100*i) && (100*i<=? -64*17179869184) &&
       (64*17179869184<=?100*j) && (100*j<=?77*17179869184)))
   | _,_ => false end
 | _ => false end.
Fixpoint scan k (d:list (init_data*init_data)) :=
 match d with [] => true | p::r => check k p && scan (k+1) r end.
Lemma checked_at d k i p : scan k d=true -> nth_error d i=Some p ->
 check (k+Z.of_nat i) p=true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T0; try discriminate.
 - simpl in T0. inversion T0; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1+Z.of_nat i) by lia. exact (IH _ _ H T0).
Qed.
Definition tables t := scan 0 (F.dirs t)=true /\ Before1050.corners 0 (F.dirs t)=true.
Lemma jp_table : tables F.jp. Proof. split; vm_compute;reflexivity. Qed.
Lemma us_table : tables F.us. Proof. split; vm_compute;reflexivity. Qed.
Definition aim y := -25280<=y<= -24000.
Definition incoming a := -8646<=a<= -7366.
Lemma inverse a y : SecondTurn.turns 16445 a y -> -32768<=a<=32767 ->
 aim y -> incoming a.
Proof.
 intros H A Y. destruct (T.guards _ _ _ H) as [_ [[j J] _]].
 unfold aim in Y. unfold incoming. lia.
Qed.
Local Open Scope R_scope.
Lemma dirs t y a c : tables t -> RorySteering.lookup t y a c ->
 (aim y -> 113*real32 c<=100*real32 a<=86*real32 c) /\
 (incoming y -> -77/100<=real32 a<= -64/100 /\ 64/100<=real32 c<=77/100).
Proof.
 intros [H _] L. unfold RorySteering.lookup in L.
 pose proof (checked_at _ _ _ _ H L) as M. rewrite Z.add_0_l in M.
 unfold check in M. destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt in M.
 destruct M as [P Q]. unfold RoryCosine.bin in P,Q.
 pose proof (Z.mod_pos_bound y 65536 ltac:(lia)).
 pose proof (Z.div_mod y 65536 ltac:(lia)).
 pose proof (Z.div_mod (y mod 65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (y mod 65536) 16 ltac:(lia)).
 rewrite Z2Nat.id in P,Q by (apply Z.div_pos;lia).
 rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
 unfold aim,incoming. split.
 - intro Y. destruct P as [P|[U V]];[lia|].
   apply IZR_le in U,V. rewrite !mult_IZR in U,V. split;lra.
 - intro Y. destruct Q as [Q|[[[U V] G] B0]];[lia|].
   apply IZR_le in U,V,G,B0. rewrite !mult_IZR in U,V,G,B0. repeat split;lra.
Qed.

(** Three end-of-segment tests. The approach and landing rectangles
    include the previously documented successful starts. A first paired
    query is at least one full high-speed quarter from the last turn. *)
Definition goal x z s :=
 (1476<=x<=1481 /\ -2787<=z<= -2785 /\ 0<=s) \/
 (1966<=x<=1999 /\ -2316<=z<= -2314 /\ 0<=s) \/
 (2199<=x<=2200 /\ -2096<=z<= -2095 /\ 0<=s) \/
 (1405<=x<=14561/10 /\ -2861<=z<= -28099/10 /\ 68<=s).
Definition travel t y x z u v :=
 exists a c s, RorySteering.lookup t y a c /\ aim y /\ goal u v s /\
 -4<=u-(x+s*real32 a)<=4 /\ -4<=v-(z+s*real32 c)<=4.
Definition corridor x z :=
 1444<=x /\ -2822<=z /\ 381300<=100*x-86*z /\ 100*x-113*z<=470000.
Lemma funnel t y x z u v : tables t -> travel t y x z u v -> corridor x z.
Proof.
 intros S (a&c&s&L&A&G&X&Z0).
 destruct (Before1050.corner_dir _ _ _ _ (proj2 S) L A) as [U V].
 destruct (proj1 (dirs _ _ _ _ S L) A) as [J K].
 assert (P:0<=s) by (unfold goal in G; lra).
 assert (H:113*(s*real32 c)<=100*(s*real32 a)<=86*(s*real32 c)) by (split;nra).
 assert (E:s*real32 a<= -64/100*s) by nra.
 assert (R:s*real32 c<= -64/100*s) by nra.
 unfold corridor, goal in *. repeat split;lra.
Qed.

(** The departure bounds permit a projected point anywhere on the wall,
    plus three units of residual displacement in each coordinate.
    A large additional push in the same call is outside this test. *)
Definition exit_box t x z :=
 (-1965<=B.high B.y t /\ B.low B.y t<= -1600)%Z /\
 IZR (fst (xspan t))<=x<=IZR (snd (xspan t)) /\
 IZR (fst (zspan t))<=z<=IZR (snd (zspan t)).
Lemma keep d t x z : floors d -> supported d x z ->
 exit_box t x z -> corridor x z -> skip t=false.
Proof.
 intros H S [[Y Y0] [X Z0]] [A [B0 [C E]]].
 assert (R:x<=2276).
 { destruct (Rlt_dec (-2810) z) as [R|R];[pose proof (east _ _ _ H S R)|];lra. }
 assert (U:z<= -1780) by lra.
 unfold skip. destruct (xspan t) as [a b] eqn:Q.
 destruct (zspan t) as [l h] eqn:P.
 cbn [fst snd] in X,Z0.
 rewrite !orb_false_iff,!Z.ltb_ge. repeat split;try lia;
 apply le_IZR; rewrite ?minus_IZR,?mult_IZR; lra.
Qed.
Definition four i n x z :=
 (((i=893 \/ i=894) /\ n=0)%Z /\ 1351<=x<=1459 /\ -2763<=z<= -2757) \/
 (((i=1048 \/ i=1050) /\ n=16445)%Z /\ 1396<=x<=1509 /\ -4033<=z<= -2806).
Lemma classify d tab i tri n x z : survey d tab -> floors d ->
 In (i,tri) (W.walls d) -> EastTurn.surface_yaw tab tri=Some n ->
 supported d x z -> exit_box tri x z -> corridor x z -> four i n x z.
Proof.
 intros M F0 I N S E C. pose proof (keep _ _ _ _ F0 S E C) as P.
 assert (K:In (i,tri) (survivor d)).
 { apply filter_In. split;[assumption|]. cbn [snd]. rewrite P. reflexivity. }
 pose proof (in_map (describe tab) _ _ K) as H.
 unfold survey in M. rewrite M in H.
 change (In (i,xspan tri,zspan tri,EastTurn.surface_yaw tab tri) rows) in H.
 rewrite N in H. cbn [rows In] in H.
 unfold exit_box in E. destruct E as [_ [X Z0]].
 destruct (xspan tri) as [a b]. destruct (zspan tri) as [l h].
 destruct H as [H|[H|[H|[H|H]]]]; [ | | | |contradiction];
 inversion H; subst; unfold four; [left|left|right|right];
 split; [intuition|exact (conj X Z0)|intuition|exact (conj X Z0)|intuition|exact (conj X Z0)|intuition|exact (conj X Z0)].
Qed.

(** A direct approach to a recorded position, as opposed to the first
    paired wall query. Require no minimum travel time for this branch. *)
Definition direct d tab table := forall i tri n y x z u v,
 In (i,tri) (W.walls d) -> EastTurn.surface_yaw tab tri=Some n ->
 supported d x z -> exit_box tri x z -> travel table y x z u v ->
 four i n x z /\ (1476<=u -> -2787<=v -> False).
Lemma direct_ok d tab table : survey d tab -> floors d -> tables table ->
 direct d tab table.
Proof.
 intros M G S i tri n y x z u v I N P E L.
 pose proof (classify _ _ _ _ _ _ _ M G I N P E (funnel _ _ _ _ _ _ S L)) as J.
 split;[exact J|]. intros U V.
 destruct L as (a&c&s&K&A&Q&X&Z0).
 destruct (Before1050.corner_dir _ _ _ _ (proj2 S) K A) as [B0 D0].
 assert (0<=s) by (unfold goal in Q; lra).
 assert (s*real32 a<=0) by nra. assert (s*real32 c<=0) by nra.
 destruct J as [[_ R]|[_ R]]; lra.
Qed.

(** An independent test of the gap where the 819 alternative starting
    heights would require an upper wall. Use actual projected triangles,
    without assuming a particular wall normal or contact order. *)
Local Open Scope Z_scope.
Definition incline (p:point) := 10*B.y p-B.z p.
Definition outside t :=
 (B.high B.px t <? 2110) || (2390 <? B.low B.px t) ||
 (B.high B.z t <? -2650) || (-1780 <? B.low B.z t) ||
 (B.high B.y t <? -1999) || (-1500 <? B.low B.y t) ||
 (B.high incline t <=? -16640).
Definition clearance d := forallb (fun p => outside (snd p)) (W.walls d)=true.
Lemma jp_open : clearance InsideRail.jp. Proof. vm_compute. reflexivity. Qed.
Lemma us_open : clearance InsideRail.us. Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.
Lemma tilted t a b c :
 B.value incline t a b c = 10*B.value B.y t a b c - B.value B.z t a b c.
Proof.
 destruct t as [[p q] r]. unfold B.value,EarlyGround.mix,incline.
 rewrite !minus_IZR,!mult_IZR. ring.
Qed.
Definition gap d := forall i t x y z,
 In (i,t) (W.walls d) -> EarlyGround.projected t x y z ->
 2110<=x<=2390 -> -2650<=z<= -1780 -> -1999<=y<= -1500 ->
 10*y-z<= -16640.
Lemma gap_ok d : clearance d -> gap d.
Proof.
 intros H i t x y z I (a&b&c&A&B0&C&S&X&Y&Z0) U V G.
 unfold clearance in H. apply (proj1 (forallb_forall _ _) H) in I.
 cbn [snd] in I. unfold outside in I.
 rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in I.
 pose proof (B.linear_bounds B.px t _ _ _ A B0 C S) as HX.
 pose proof (B.linear_bounds B.y t _ _ _ A B0 C S) as HY.
 pose proof (B.linear_bounds B.z t _ _ _ A B0 C S) as HZ.
 pose proof (B.linear_bounds incline t _ _ _ A B0 C S) as HT.
 change (B.value B.px t a b c = x) in X.
 change (B.value B.y t a b c = y) in Y.
 change (B.value B.z t a b c = z) in Z0.
 rewrite tilted,Y,Z0 in HT. rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 destruct I as [[[[[[I|I]|I]|I]|I]|I]|I]; try (apply IZR_lt in I;lra).
 apply IZR_le in I;lra.
Qed.
Definition empty d := forall i t x y z,
 In (i,t) (W.walls d) ->
 2173<=x<=2327 -> -1866<=y<= -1760 -> -2169<=z<= -2038 ->
 ~EarlyGround.projected t x y z.
Lemma clear_ok d : gap d -> empty d.
Proof.
 intros W0 i t x y z I X Y Z0 P.
 pose proof (W0 _ _ _ _ _ I P ltac:(lra) ltac:(lra) ltac:(lra)). lra.
Qed.

(** If a side turn is close enough to follow with an immediate paired
    contact, the incoming negative-speed line needs a large correction.
    This also treats a simultaneous 894/1050 call outside exit_box. *)
Definition side d table := forall a y u v x z r q s dx dz,
 SecondTurn.turns 16445 a y -> (-32768<=a<=32767)%Z -> aim y ->
 RorySteering.lookup table a u v -> 136<=s<=160 ->
 1398<=r<=1507 -> -2862<=q<= -2810 ->
 r=x-s*real32 u+dx -> q=z-s*real32 v+dz ->
 supported d x z -> dx< -35 \/ 35<dx \/ dz< -35 \/ 35<dz.
Lemma side_ok d table : T.floors d=true -> tables table -> side d table.
Proof.
 intros H S a y u v x z r q s dx dz L A Y K U R Q X Z0 (i&j&k&W&J&C&G).
 destruct (proj2 (dirs _ _ _ _ S K) (inverse _ _ L A Y)) as [P E].
 assert (B0: -124<=s*real32 u<= -8704/100) by (split;nra).
 assert (V:8704/100<=s*real32 v<=124) by (split;nra).
 destruct (Rlt_dec dx (-35)); [left;assumption|right].
 destruct (Rlt_dec 35 dx); [left;assumption|right].
 destruct (Rlt_dec dz (-35)); [left;assumption|right].
 destruct (Rlt_dec 35 dz);[assumption|].
 pose proof (T.support d H _ _ _ W ltac:(lra) ltac:(lra)). lra.
Qed.

(** The end faces have the right heading, but even the generous endpoint
    box is still too far west if the first quarter takes the lower push. *)
Definition end_loss d table := forall y a c x z s r q,
 RorySteering.lookup table y a c -> aim y ->
 1444<=x<=1459 -> -2763<=z<= -2757 -> 68<=s<=80 ->
 -1/4<=r-(x+s*real32 a)<=1/4 -> -1/4<=q-(z+s*real32 c)<=1/4 ->
 1382<=r<1416 /\ -24<q+2810<24 /\
 (forall dx dz ix iy iz, -40<=dx<=40 -> -20<=dz<=80 ->
  ix<=r+dx<ix+1 -> iz-1<q+(24-(q+2810))+dz<=iz ->
  ~T.live d ix iy iz).
Lemma loss d table : T.floors d=true -> tables table -> end_loss d table.
Proof.
 intros H S y a c x z s r q L A X Z0 U R Q.
 destruct (Before1050.corner_dir _ _ _ _ (proj2 S) L A) as [P E].
 assert (J:1382<=r<1416) by (split;nra).
 assert (K: -24<q+2810<24) by (split;nra).
 split;[assumption|]. split;[assumption|].
 intros dx dz ix iy iz C G I V W0.
 pose proof (T.support d H _ _ _ W0 ltac:(lra) ltac:(lra)). lra.
Qed.

(** For the eastern end at 1663 the approach is westward even before
    reflection. Use the actual table for all angles in the wide sweep. *)
Local Open Scope Z_scope.
Definition west k (p : init_data*init_data) :=
 (k<?1438) || (1750<?k) ||
 match p with
 | (Init_float32 a,_) => match D.fixed a with
   | Some i => (44*17179869184<=?100*i)
   | None => false end
 | _ => false end.
Fixpoint west_scan k (d:list (init_data*init_data)) :=
 match d with [] => true | p::r => west k p && west_scan (k+1) r end.
Lemma west_at d k i p : west_scan k d=true -> nth_error d i=Some p ->
 west (k+Z.of_nat i) p=true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T0; try discriminate.
 - simpl in T0. inversion T0; subst q. rewrite Z.add_0_r. apply andb_true_iff in H. tauto.
 - apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S i)) with (k+1+Z.of_nat i) by lia. exact (IH _ _ H T0).
Qed.
Definition arch d tab := EastTurn.yaw d tab 1663=Some 32768 /\
 PSSMesh.face d 1663=Some ((2275,-1443,-1719),(2327,-2343,-1719),(2275,-2343,-1719)).
Local Open Scope R_scope.
Definition post d table := forall a y u v x z s r dx,
 SecondTurn.turns 32768 a y -> (-32768<=a<=32767)%Z ->
 (-28000<=y<= -23008)%Z -> RorySteering.lookup table a u v ->
 68<=s -> 2275<=r -> r=x-s*real32 u+dx ->
 supported d x z -> -2810<z -> 28<dx.
Lemma post_ok d table : floors d -> west_scan 0 (F.dirs table)=true -> post d table.
Proof.
 intros H S a y u v x z s r dx T0 A Y L K R E J Z0.
 pose proof (east _ _ _ H J Z0) as P.
 destruct (T.guards _ _ _ T0) as [_ [[i I] _]].
 assert (B0:(23008<=a<=28000)%Z) by lia.
 unfold RorySteering.lookup in L. pose proof (west_at _ _ _ _ S L) as W0.
 rewrite Z.add_0_l in W0. unfold west,RoryCosine.bin in W0.
 rewrite Z.mod_small in W0 by lia. rewrite Z2Nat.id in W0 by (apply Z.div_pos;lia).
 rewrite !orb_true_iff,!Z.ltb_lt in W0.
 pose proof (Z.div_mod a 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound a 16 ltac:(lia)).
 destruct W0 as [W0|W0];[lia|].
 destruct (D.fixed u) as [h|] eqn:U;[|discriminate].
 apply Z.leb_le in W0. apply IZR_le in W0. rewrite !mult_IZR in W0.
 rewrite (D.exact_fixed _ _ U) in E. nra.
Qed.

(** Check the radius envelope against a projected face point and an
    exact radius-50 normal offset. Keep all binary32 and simultaneous
    wall errors explicit as the remaining three units per axis. *)
Lemma component u v h k : 0<=k ->
 (k*IZR u)^2+(k*IZR v)^2+(k*IZR h)^2=2500 ->
 IZR (shift u v h)-IZR (pad u v h)<=k*IZR u<=IZR (shift u v h)+IZR (pad u v h).
Proof.
 intros K E. assert (P: -50<=k*IZR u<=50) by (split;nra).
 assert (Q: -50<=k*IZR v<=50) by (split;nra).
 unfold shift,pad. destruct ((v =? 0) && (h =? 0))%Z eqn:A.
 - rewrite andb_true_iff,!Z.eqb_eq in A. destruct A as [-> ->].
   destruct u as [|p|p].
   + change (0-0<=k*0<=0+0);lra.
   + change (50-0<=k*IZR (Z.pos p)<=50+0).
     assert (G:0<=IZR (Z.pos p)) by (apply IZR_le;lia).
     assert (R:0<=k*IZR (Z.pos p)) by nra. split;nra.
   + change (-50-0<=k*IZR (Z.neg p)<= -50+0).
     assert (G:IZR (Z.neg p)<=0) by (apply IZR_le;lia).
     assert (R:k*IZR (Z.neg p)<=0) by nra. split;nra.
 - destruct (u =? 0)%Z eqn:U; [apply Z.eqb_eq in U;subst;lra|].
   destruct (50*Z.abs u <=? Z.abs v)%Z eqn:V; [|lra].
   apply Z.leb_le in V.
   destruct (Z_le_gt_dec 0 v).
   + assert (M:(50*u<=v)%Z) by lia. assert (N:(-50*u<=v)%Z) by lia.
     apply IZR_le in M,N. rewrite mult_IZR in M,N. split;nra.
   + assert (M:(v<=50*u)%Z) by lia. assert (N:(v<= -50*u)%Z) by lia.
     apply IZR_le in M,N. rewrite mult_IZR in M,N. split;nra.
Qed.
Definition offset t x z :=
 exists u y v k, EarlyGround.projected t u y v /\ -1965<=y<= -1600 /\ 0<=k /\
 (k*IZR (B.px (normal t)))^2+(k*IZR (B.z (normal t)))^2+
 (k*IZR (B.y (normal t)))^2=2500 /\
 -3<=x-u-k*IZR (B.px (normal t))<=3 /\
 -3<=z-v-k*IZR (B.z (normal t))<=3.
Lemma envelope t x z : offset t x z -> exit_box t x z.
Proof.
 intros (u&y&v&k&(a&b&c&A&B0&C&S&X&Y&Z0)&J&K&E&U&V).
 pose proof (B.linear_bounds B.px t _ _ _ A B0 C S) as HX.
 pose proof (B.linear_bounds B.y t _ _ _ A B0 C S) as HY.
 pose proof (B.linear_bounds B.z t _ _ _ A B0 C S) as HZ.
 change (B.value B.px t a b c = u) in X.
 change (B.value B.y t a b c = y) in Y.
 change (B.value B.z t a b c = v) in Z0.
 rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 pose proof (component _ _ _ _ K E) as P.
 pose proof (component (B.z (normal t)) (B.px (normal t))
   (B.y (normal t)) k K ltac:(lra)) as Q.
 unfold exit_box,xspan,zspan,extent. cbn [fst snd].
 split;[split;apply le_IZR;lra|].
 rewrite !minus_IZR,!plus_IZR. repeat split;lra.
Qed.

Local Open Scope Z_scope.
Definition releases :=
 map (fun p => Int.unsigned (Float32.to_bits (PinEntry.run (word (fst p)) (snd p))))
 [(1133766246,154%nat);(1133576192,154%nat);(1133510656,151%nat);
  (1133761371,155%nat);(1133762970,154%nat)] =
 [1134403036;1134212982;1134135041;1134402296;1134399760].
Lemma brakes : releases. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition instance d tab table :=
 survey d tab /\ floors d /\ tables table /\ arch d tab /\
 direct d tab table /\ gap d /\ empty d /\
 side d table /\ end_loss d table /\ post d table.
Lemma certify d tab table : survey d tab -> floors d -> tables table ->
 arch d tab -> clearance d -> T.floors d=true -> west_scan 0 (F.dirs table)=true ->
 instance d tab table.
Proof.
 intros M G S A C H U. pose proof (gap_ok _ C) as L.
 split;[exact M|]. split;[exact G|]. split;[exact S|]. split;[exact A|].
 split; [exact (direct_ok _ _ _ M G S)|]. split;[exact L|].
 split;[exact (clear_ok _ L)|]. split;[exact (side_ok _ _ H S)|].
 split;[exact (loss _ _ H S)|exact (post_ok _ _ G U)].
Qed.
Definition boundary := W.both /\ PinSpeed.source=true /\
 EastTurn.JP.code=true /\ EastTurn.US.code=true /\ SecondTurn.guards=true /\
 releases /\ (forall t x z, offset t x z -> exit_box t x z) /\
 instance InsideRail.jp W.jp_atan F.jp /\ instance InsideRail.us W.us_atan F.us.
Theorem checked : boundary.
Proof.
 split; [exact W.both_checked|]. split;[exact PinSpeed.source_ok|].
 split; [exact (proj1 EastTurn.checked)|].
 split; [exact (proj1 (proj2 EastTurn.checked))|]. split;[vm_compute;reflexivity|].
 split;[exact brakes|]. split;[exact envelope|]. split.
 - apply certify;[exact jp_walls|exact jp_floors|exact jp_table|split;vm_compute;reflexivity|exact jp_open|exact T.jp_floors|vm_compute;reflexivity].
 - apply certify;[exact us_walls|exact us_floors|exact us_table|split;vm_compute;reflexivity|exact us_open|exact T.us_floors|vm_compute;reflexivity].
Qed.
End PinLastWall.
Theorem pin_last_wall_checked : PinLastWall.boundary.
Proof. exact PinLastWall.checked. Qed.
