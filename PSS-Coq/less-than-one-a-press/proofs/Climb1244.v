(** Before Rory's corner. Connect the JP floor 1244 slide formula,
    the ordinary ground departure and the height/speed conditions for
    the remaining PinFeed cases. No reachability premise on sample 3711. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing
 EarlyGround EastTurn RoryCosine RorySteering Departure1040 LipBound LipOpt
 FreshSlide SlideCarry Slide1244 PinFeed SkipGround Brake868 Height868
 Drop1191 PinShift Headroom.
Import ListNotations ChargeLimit.
Module Climb1244.
Module S := Slide1244.
Module D := Departure1040.
Module O := Oblique982.
Module T := T11Ground.
Module F := T11Facing.
Module B := Brake868.
Local Open Scope Z_scope.

(** The full deflection certificate even grants all trig bins.
    Partial deflection uses the observed camera and stored slide yaw. *)
Lemma all_inputs x y : D.band S.top (S.run x y)=true.
Proof.
 pose proof S.check_full as H. pose proof S.check_partial as G.
 destruct (Z_le_gt_dec 4096 (D.radius x y)) as [L|L].
 - assert (U:D.strength x y=D.one).
   { unfold D.strength. rewrite (proj2 (Z.leb_le _ _) L). reflexivity. }
   assert (N:(RoryCosine.bin (D.direction S.snap x y)<length D.jp)%nat).
   { rewrite LipOpt.size. unfold RoryCosine.bin.
     pose proof (Z.mod_pos_bound (D.direction S.snap x y) 65536 ltac:(lia)).
     apply Nat2Z.inj_lt. change (Z.of_nat 4096) with 4096%Z.
     rewrite Z2Nat.id by (apply Z.div_pos;lia). apply Z.div_lt_upper_bound;lia. }
   apply nth_error_Some in N. unfold S.run.
   destruct (nth_error D.jp (RoryCosine.bin (D.direction S.snap x y)))
     as [[a c]|] eqn:E; [|contradiction].
   rewrite forallb_forall in H. specialize (H (a,c) (nth_error_In _ _ E)).
   rewrite U. clear E G U L. unfold S.full in H.
   destruct a,c;try discriminate H;exact H.
 - assert (X: -63<=x<=63 /\ -63<=y<=63) by (unfold D.radius in L;split;split;nia).
   unfold S.partial in G. rewrite forallb_forall in G.
   specialize (G x (LipOpt.small _ (proj1 X))). rewrite forallb_forall in G.
   specialize (G y (LipOpt.small _ (proj2 X))).
   assert (J:(4096<=? D.radius x y)=false) by (apply Z.leb_gt;lia).
   rewrite J in G. exact G.
Qed.
Definition best :=
 LipOpt.legal 46 71 /\ S.raw 46 71=S.top /\
 (forall x y, LipOpt.legal x y -> LipOpt.within (S.raw x y) S.top) /\
 (real32 S.top-real32 (D.v S.snap)= -135458/32768)%R.
Lemma best_ok : best.
Proof.
 split;[unfold LipOpt.legal;lia|]. split;[exact (bits_eq _ _ S.hit)|].
 split;[intros x y _;apply LipOpt.band_ok;[vm_compute;reflexivity|apply all_inputs]|].
 change (8966963/32768-9102421/32768 = -135458/32768)%R. lra.
Qed.
Local Open Scope R_scope.

(** The remaining speed estimate is independent of the angle of the
    incoming vector. Bound each rounded operation, including the
    asymmetric rotation that uses the updated X component. *)
Definition bounded x k := finite32 x /\ -k<=real32 x<=k.
Lemma change_small w m t : bounded w 320 -> bounded m 1 -> bounded t 1 ->
 bounded (SlideCarry.delta w m t) 17.
Proof.
 intros [W U] [M V] [A L].
 destruct (T.mul13 w m W M ltac:(nra)) as [G [_ X]].
 assert (P:-321<=real32 (Float32.mul w m)<=321) by nra.
 destruct (T.mul13 _ t G A ltac:(nra)) as [H [_ Y]].
 assert (R:-322<=real32 (Float32.mul (Float32.mul w m) t)<=322) by nra.
 assert (O0:real32 O.turn=13421773/268435456) by reflexivity.
 destruct (T.mul13 _ O.turn H ltac:(vm_compute;reflexivity)
  ltac:(rewrite O0;lra)) as [I [_ J]].
 rewrite O0 in J. split;[exact I|unfold SlideCarry.delta;lra].
Qed.
Lemma rotated x z m t :
 small_speed x -> small_speed z -> 240<=real32 (speed32 x z)<=300 ->
 bounded m 1 -> bounded t 1 ->
 let a:=O.rot x z m t in let b:=SlideCarry.rotz x z m t in
 small_speed a /\ small_speed b /\ 200<=real32 (speed32 a b).
Proof.
 intros X Z0 V M L a b. destruct (speed_err _ _ X Z0) as [_ E].
 unfold squares in E.
 assert (K: -301<=real32 x<=301 /\ -301<=real32 z<=301) by (split;nra).
 destruct (change_small z m t ltac:(split;[exact (proj1 Z0)|lra]) M L) as [J P].
 destruct (T.plus13 _ _ (proj1 X) J ltac:(lra)) as [A [_ A0]].
 change (finite32 a) in A.
 change (real32 x+real32 (SlideCarry.delta z m t)-/2048<=real32 a<=
          real32 x+real32 (SlideCarry.delta z m t)+/2048) in A0.
 assert (R:-18<=real32 a-real32 x<=18) by lra.
 destruct (change_small a m t ltac:(split;[exact A|lra]) M L) as [G Q].
 destruct (Drop1191.subtracting z (SlideCarry.delta a m t)
  ltac:(split;[exact (proj1 Z0)|lra]) ltac:(split;[exact G|lra])) as [H U].
 change (finite32 b) in H.
 change (real32 b=rn (real32 z-real32 (SlideCarry.delta a m t))) in U.
 pose proof (r10 (real32 z-real32 (SlideCarry.delta a m t)) ltac:(lra)).
 assert (W:-18<=real32 b-real32 z<=18) by lra.
 assert (SA:small_speed a) by (split;[exact A|lra]).
 assert (SB:small_speed b) by (split;[exact H|lra]).
 split;[exact SA|]. split;[exact SB|].
 destruct (speed_err _ _ SA SB) as [_ D0].
 pose proof (SlideCarry.positive _ _ SA SB) as SN. unfold squares in D0.
 assert (VV:240*240<=real32 (speed32 x z)*real32 (speed32 x z)) by (clear - V;nra).
 assert (RX:(real32 a-real32 x)^2<=324) by (clear - R;nra).
 assert (RZ:(real32 b-real32 z)^2<=324) by (clear - W;nra).
 assert (Y:40000<=real32 (speed32 a b)*real32 (speed32 a b)).
 { clear - VV RX RZ E D0.
   pose proof (Rle_0_sqr (real32 a-9*real32 x/10)).
   pose proof (Rle_0_sqr (real32 b-9*real32 z/10)).
   unfold Rsqr in *. lra. }
 clear - SN Y. nra.
Qed.

(** Variant of ChargeLimit.normed_err at the lower 1244 speeds. *)
Lemma scale_err old new v : 0 < real32 old <= 300 -> 200 <= real32 new <= 730 ->
  small_speed v ->
  let w := normed old new v in
  finite32 w /\ -1/10 <= real32 w * real32 new - real32 v * real32 old <= 1/10.
Proof.
  intros O N [Fv V] w.
  assert (B : -154000 <= real32 v * real32 old <= 154000) by nra.
  destruct (mult v old Fv (notzero old ltac:(lra)) ltac:(lra)) as [Fm M].
  pose proof (r18 (real32 v * real32 old) ltac:(lra)) as D. rewrite <- M in D.
  set (p := Float32.mul v old) in *.
  assert (Z : real32 new <> 0) by lra.
  set (q := real32 p / real32 new).
  assert (Q : q * real32 new = real32 p) by (unfold q; field; assumption).
  assert (L : -1024 <= q <= 1024) by nra.
  pose proof (r10 _ L) as E.
  pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new Z) as J.
  fold rn in J. fold real32 in J. fold q in J.
  assert (T : Rabs (rn q) < huge) by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in J by exact T.
  destruct J as [I [G _]].
  change (real32 w = rn q) in I.
  split; [exact (eq_trans G Fm)|]. rewrite I. nra.
Qed.
Lemma resize old x z :
 240<=real32 old<=300 -> small_speed x -> small_speed z ->
 200<=real32 (speed32 x z) ->
 let a:=normed old (speed32 x z) x in let b:=normed old (speed32 x z) z in
 finite32 a /\ finite32 b /\ disc (real32 a) (real32 b) (real32 old+21/10000).
Proof.
 intros O0 X Zs L a b. destruct (speed_err _ _ X Zs) as [U E].
 destruct (scale_err old _ x ltac:(lra) (conj L U) X) as [Fa Ea].
 destruct (scale_err old _ z ltac:(lra) (conj L U) Zs) as [Fb Eb].
 split;[exact Fa|]. split;[exact Fb|].
 fold a in Ea. fold b in Eb. set (n:=real32 (speed32 x z)) in *.
 assert (D0:disc (real32 x) (real32 z) (n+7/10000)) by (apply disc_of;nra).
 intros u v W. specialize (D0 u v W).
 pose proof (perturbed _ _ _ _ W Ea Eb) as K.
 pose proof (Rmult_le_compat_r (real32 old) _ _ ltac:(lra) D0).
 apply Rmult_le_reg_r with n;[lra|]. lra.
Qed.

(** Forward is multiplied by a speed-dependent factor only when
    negative. Bound that entire branch, including the division. *)
Lemma quotient v : finite32 v -> 0<=real32 v<=512 ->
 let q:=Float32.div (Float32.mul D.half v) (single_int 100) in
 finite32 q /\ -1/100<=real32 q<=3.
Proof.
 intros V L q.
 assert (B0:real32 D.half=1/2) by (change (8388608/16777216=1/2);lra).
 destruct (T.mul13 D.half v ltac:(vm_compute;reflexivity) V
   ltac:(rewrite B0;lra)) as [F [_ M]]. rewrite B0 in M.
 destruct (exact_int 100 ltac:(lia)) as [H G]. change (real32 (single_int 100)=100) in H.
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE
   (Float32.mul D.half v) (single_int 100) ltac:(fold real32;rewrite H;lra)) as E.
 fold rn in E. fold real32 in E. rewrite H in E.
 pose proof (r10 (real32 (Float32.mul D.half v)/100) ltac:(lra)).
 assert (Top:Rabs (rn (real32 (Float32.mul D.half v)/100))<huge)
   by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in E by exact Top.
 destruct E as [R [A _]]. change (real32 q=rn (real32 (Float32.mul D.half v)/100)) in R.
 split;[exact (eq_trans A F)|lra].
Qed.
Lemma forward v c : finite32 v -> 0<=real32 v<=512 -> bounded c 1 ->
 finite32 (S.adjusted v c) /\ -4<=real32 (S.adjusted v c)<=1.
Proof.
 intros V L [C0 C1]. unfold S.adjusted.
 destruct (Float32.cmp Clt c (single_int 0)) eqn:H;[|split;[exact C0|lra]].
 destruct (exact_int 0 ltac:(lia)) as [G A].
 apply (proj1 (lt_float _ _ C0 A)) in H. rewrite G in H.
 destruct (quotient _ V L) as [Q R]. assert (B0:real32 D.half=1/2) by (change (8388608/16777216=1/2);lra).
 destruct (T.plus13 D.half _ ltac:(vm_compute;reflexivity) Q ltac:(lra)) as [U [_ W]].
 rewrite B0 in W. destruct (T.mul13 c _ C0 U ltac:(nra)) as [F [_ E]].
 split;[exact F|nra].
Qed.
Lemma friction m f : finite32 m -> 0<=real32 m<=1 ->
 finite32 f -> -4<=real32 f<=1 ->
 finite32 (O.factor m f) /\ 0<=real32 (O.factor m f)<=1000001/1000000.
Proof.
 intros M A H B0.
 destruct (T.mul13 _ _ M H ltac:(nra)) as [P [J _]].
 assert (Q:-4<=real32 (Float32.mul m f)<=1).
 { rewrite J. destruct (exact_int (-4) ltac:(lia)) as [E _].
   destruct (exact_int 1 ltac:(lia)) as [U _].
   change (real32 (single_int (-4))= -4) in E. change (real32 (single_int 1)=1) in U.
   rewrite <- E at 1. rewrite <- U at 1. rewrite <- (rn_repr (single_int (-4))).
   rewrite <- (rn_repr (single_int 1)). split;apply rn_le;nra. }
 assert (S0:real32 O.scale=10737418/536870912) by reflexivity.
 assert (K:real32 O.base=16441672/16777216) by reflexivity.
 destruct (T.mul13 _ O.scale P ltac:(vm_compute;reflexivity)
   ltac:(rewrite S0;lra)) as [V [W _]].
 pose proof (O.r1 (real32 (Float32.mul m f)*real32 O.scale) ltac:(rewrite S0;lra)) as R.
 rewrite <-W in R. rewrite S0 in R.
 destruct (T.plus13 _ O.base V ltac:(vm_compute;reflexivity) ltac:(lra)) as [F [G _]].
 pose proof (O.r1 (real32 (Float32.mul (Float32.mul m f) O.scale)+real32 O.base)
  ltac:(lra)) as L. rewrite <-G in L.
 unfold O.factor. split;[exact F|lra].
Qed.
Lemma applied a g f : bounded a 301 -> bounded g 5 -> finite32 f ->
 0<=real32 f<=1000001/1000000 ->
 let w:=LipBound.apply_loss a g f in small_speed w /\
 -2/1000<=real32 w-(real32 a+real32 g)*real32 f<=2/1000.
Proof.
 intros [A X] [G Y] F L w.
 destruct (T.plus13 _ _ A G ltac:(lra)) as [P [_ B0]].
 destruct (T.mul13 _ _ P F ltac:(nra)) as [Q [_ C0]].
 unfold w,LipBound.apply_loss. split;[split;[exact Q|nra]|nra].
Qed.

Lemma accelerated a b f r : 240<=r<=300 -> finite32 a -> finite32 b ->
 disc (real32 a) (real32 b) (r+21/10000) ->
 finite32 f -> 0<=real32 f<=1000001/1000000 ->
 let x:=LipBound.apply_loss a S.gx f in let z:=LipBound.apply_loss b S.gz f in
 small_speed x /\ small_speed z /\ disc (real32 x) (real32 z) (r+4174/1000).
Proof.
 intros R0 A B0 D0 F0 L x z.
 pose proof (disc_inv _ _ _ D0) as P. unfold squares in P.
 assert (SA:bounded a 301) by (split;[exact A|nra]).
 assert (SB:bounded b 301) by (split;[exact B0|nra]).
 assert (G:real32 S.gx=0) by reflexivity.
 assert (H:real32 S.gz= -8737882/2097152) by reflexivity.
 destruct (applied _ S.gx _ SA ltac:(split;[vm_compute;reflexivity|lra]) F0 L) as [X E].
 destruct (applied _ S.gz _ SB ltac:(split;[vm_compute;reflexivity|lra]) F0 L) as [Z0 K].
 split;[exact X|]. split;[exact Z0|]. fold x in E. fold z in K.
 intros u v W. specialize (D0 _ _ W).
 assert (Q: -1<=u<=1 /\ -1<=v<=1) by (unfold squares in W;nra).
 assert (J:(u*(real32 a+real32 S.gx)+v*(real32 b+real32 S.gz))*real32 f
         <=r+41691/10000).
 { assert (M:u*(real32 a+real32 S.gx)+v*(real32 b+real32 S.gz)
            <=r+41687/10000) by (rewrite G,H;lra).
   nra. }
 assert (E1:u*(real32 x-(real32 a+real32 S.gx)*real32 f)<=2/1000) by nra.
 assert (E2:v*(real32 z-(real32 b+real32 S.gz)*real32 f)<=2/1000) by nra.
 lra.
Qed.
Definition gain := forall x z v m a c, small_speed x -> small_speed z ->
 240<=real32 (speed32 x z)<=300 -> finite32 v -> 0<=real32 v<=512 ->
 finite32 m -> 0<=real32 m<=1 -> bounded a 1 -> bounded c 1 ->
 real32 (S.launch x z v m a c)<real32 (speed32 x z)+4175/1000.
Lemma gain_ok : gain.
Proof.
 intros x z v m a c X Z0 V F0 L M N A C0.
 destruct (rotated x z m a X Z0 V ltac:(split;[exact M|lra]) A) as [J [K W]].
 destruct (resize _ _ _ V J K W) as [H [I R0]].
 destruct (forward _ _ F0 L C0) as [P Q].
 destruct (friction _ _ M N P Q) as [U Y].
 destruct (accelerated _ _ _ _ V H I R0 U Y) as [B1 [B2 D0]].
 pose proof (disc_inv _ _ _ D0).
 destruct (speed_err _ _ B1 B2) as [_ T0].
 unfold S.launch. nra.
Qed.

(** The height estimate has one fewer snap than the generous PinFeed
    envelope. Check the intended Y copy, quarter limit, departure
    branch and early stop at both generated ground-step sites. *)
Module M := jp_mario_step.
Definition stores_y s :=
 match s with
 | Ssequence (Sset a e)
    (Sassign (Ederef (Ebinop Oadd (Evar p _) (Econst_int i _) _) _)
      (Etempvar b _)) =>
    reads_axis (fun j=>Int.eq j Int.one) M._pos e &&
    Pos.eqb p M._intendedPos && Int.eq i Int.one && Pos.eqb a b
 | _=>false end.
Definition leave_y s :=
 match s with
 | Ssequence (Scall None (Evar fn _) [Efield _ p _;Etempvar n _])
     (Ssequence _ (Ssequence (Sassign (Efield _ h _) _)
       (Sreturn (Some (Econst_int i _))))) =>
    Pos.eqb fn M._vec3f_copy && Pos.eqb p M._pos &&
    Pos.eqb n M._nextPos && Pos.eqb h M._floorHeight && Int.eq i Int.zero
 | _=>false end.
Definition four s :=
 match s with
 | Ssequence (Sset a (Econst_int i _))
    (Sloop (Ssequence
       (Sifthenelse (Ebinop Olt (Etempvar b _) (Econst_int k _) _) Sskip Sbreak) _)
     (Sset c (Ebinop Oadd (Etempvar d _) (Econst_int u _) _))) =>
    Pos.eqb a b && Pos.eqb a c && Pos.eqb a d &&
    Int.eq i Int.zero && Int.eq k (Int.repr 4) && Int.eq u Int.one
 | _=>false end.
Definition stop s :=
 match s with
 | Ssequence (Sifthenelse (Ebinop Oeq (Etempvar a _) (Econst_int k _) _)
       (Sset b (Econst_int t _)) _)
     (Sifthenelse (Etempvar c _) Sbreak Sskip) =>
    Pos.eqb a M._stepResult && Pos.eqb b c && Int.eq k Int.zero && Int.eq t Int.one
 | _=>false end.
Definition copies step quarter :=
 occurs four (fn_body step) && occurs stores_y (fn_body step) &&
 occurs stop (fn_body step) && occurs leave_y (fn_body quarter).
Definition source :=
 copies M.f_perform_ground_step M.f_perform_ground_quarter_step &&
 copies us_mario_step.f_perform_ground_step us_mario_step.f_perform_ground_quarter_step.
Lemma copied : source=true. Proof. vm_compute. reflexivity. Qed.
Local Open Scope Z_scope.
Definition butt y := FreshSlide.good (Int.repr (-32768)) (Int.repr y).
Definition downhill_half y := (y <? -16384) || (16384 <? y).
Fixpoint headings (k:nat) (lo:Z) :=
 match k with
 | O => Bool.eqb (butt lo) (downhill_half lo)
 | S k' => headings k' lo && headings k' (lo+2^Z.of_nat k')
 end.
Lemma headings_match k lo : headings k lo=true -> forall y, lo<=y<lo+2^Z.of_nat k ->
 butt y=downhill_half y.
Proof.
 revert lo. induction k as [|k IH];intros lo H y R.
 - change (lo<=y<lo+1) in R. replace y with lo by lia.
   apply Bool.eqb_true_iff. exact H.
 - cbn [headings] in H. apply andb_true_iff in H as [A G].
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
   destruct (Z_lt_dec y (lo+2^Z.of_nat k));[apply (IH _ A)|apply (IH _ G)];lia.
Qed.
Definition facing :=
 FreshSlide.choice (butt 1310)=Int.repr 9176147 /\ butt 16385=true /\
 (forall y k, -32768<=y<=32767 -> butt y=true -> 15075<=Z.abs (y-1310+65536*k)).
Lemma turn : facing.
Proof.
 split;[reflexivity|]. split;[reflexivity|].
 assert (D0:headings 16 (-32768)=true) by (vm_compute;reflexivity).
 intros y k H. rewrite (headings_match _ _ D0 y ltac:(change (-32768<=y< -32768+65536);lia)).
 unfold downhill_half. rewrite orb_true_iff,!Z.ltb_lt. lia.
Qed.
Definition targets : list Z :=
 [1548;1549;1550;1552;1553;1597;1599;1601;1602;1606;1612;1614;1615;1619].
Definition road d :=
 match PSSMesh.face d 1244 with
 | Some t => (B.high B.y t<=? -1244) && (B.high B.z t<=?779) &&
     forallb (fun i => match PSSMesh.face d i with
                        | Some a=>4566<=?B.low B.z a | _=>false end) targets
 | _ => false end.
Lemma roads : road EarlyGround.jp=true /\ road EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Definition probe h f :=
 -8192<=real32 h<=8192 /\ finite32 f /\ -8193<=real32 f<=8193 /\
 Headroom.accepts_floor h f.
Inductive before_edge : nat -> float32 -> float32 -> Prop :=
 | depart : forall y, before_edge 1 y y
 | supported : forall n y f h, probe y f -> before_edge n f h -> before_edge (S n) y h.
Lemma ground n y h : before_edge n y h ->
 real32 h<=real32 y+(INR n-1)*(7902/100).
Proof.
 intro P. induction P as [|n y f h [L [F0 [U A]]] P IH].
 - simpl. lra.
 - rewrite S_INR. pose proof (Headroom.rise_ok _ _ L F0 U A). lra.
Qed.
Definition first y H :=
 exists n h, (n<=4)%nat /\ before_edge n y h /\
  (H<=real32 h \/ exists r f, real32 r<=real32 h /\ probe r f /\ H<=real32 f).
Lemma high y H : first y H -> H<=real32 y+31608/100.
Proof.
 intros (n&h&N&U&V). pose proof (ground _ _ _ U).
 apply le_INR in N. change (INR n<=1+1+1+1) in N.
 destruct V as [J|(r&f&A&[L [F0 [Q G]]]&W)];[lra|].
 pose proof (Headroom.rise_ok _ _ L F0 Q G). lra.
Qed.
Definition forward_z z :=
 Rmin 4380 (Rmax 780 z)-Rmin 750 (Rmax 0 (z-1650)).
Definition fixed d := forall t x y z,
 PSSMesh.face d 1244=Some t -> EarlyGround.projected t x y z ->
 (forall start h, real32 start<=y+2 -> first start h -> h<= -92592/100) /\
 (forall id a X Y Z0 n, In id targets -> PSSMesh.face d id=Some a ->
     EarlyGround.projected a X Y Z0 -> (n<=6)%Z ->
     forward_z Z0>forward_z z+400*(1+IZR n)).
Lemma fixed_ok d : road d=true -> fixed d.
Proof.
 intros F0 t x y z T0 P. unfold road in F0. rewrite T0 in F0.
 rewrite !andb_true_iff,!Z.leb_le in F0. destruct F0 as [[A G] W].
 apply IZR_le in A,G. destruct (SkipGround.project _ _ _ _ P) as [_ [J [K _]]].
 unfold SkipGround.spans in J,K. split.
 - intros st h U R0. pose proof (high _ _ R0). lra.
 - intros id a X Y Z0 n I D0 L N. rewrite forallb_forall in W.
   specialize (W id I). rewrite D0 in W. apply Z.leb_le in W. apply IZR_le in W,N.
   destruct (SkipGround.project _ _ _ _ L) as [_ [_ [V _]]]. unfold SkipGround.spans in V.
   assert (Z1:forward_z z=780) by (unfold forward_z,Rmin,Rmax;repeat destruct Rle_dec;lra).
   assert (Z2:forward_z Z0=3630) by (unfold forward_z,Rmin,Rmax;repeat destruct Rle_dec;lra).
   lra.
Qed.

(** A first-update launch, followed by the bounded PinFeed flight.
    For this test, h is the height of the last support before landing,
    either the takeoff or a single ordinary rebound. *)
Definition transfer n w h :=
 -559<=h /\ (n<=46)%Z /\ 288390625/1000000<=real32 w.
Definition aligned n w h :=
 -906<=h /\ (n<=34)%Z /\ 2905/10<=real32 w.
Definition necessary table := forall v n w start h,
 PinFeed.carry table v n w -> first start h ->
 (transfer n w h -> -87508/100<=real32 start /\ 281352625/1000000<=real32 v) /\
 (aligned n w h -> -122208/100<=real32 start /\ 285298/1000<=real32 v).
Lemma necessary_ok table : PinFeed.data table -> necessary table.
Proof.
 intros J v n w start h P R0.
 pose proof (high _ _ R0). destruct (PinFeed.carries _ _ _ _ J P) as [U L].
 split;intros [Z0 [N V]];apply IZR_le in N;unfold Rmax in L;destruct Rle_dec;split;lra.
Qed.
Definition ruled d := forall t x y z start h n w,
 PSSMesh.face d 1244=Some t -> EarlyGround.projected t x y z ->
 real32 start<=y+2 -> first start h -> ~ (transfer n w h \/ aligned n w h).
Lemma ruled_ok d : fixed d -> ruled d.
Proof.
 intros C0 t x y z start h n w T0 P L E.
 pose proof (proj1 (C0 _ _ _ _ T0 P) _ _ L E).
 unfold transfer,aligned. intros [[G _]|[G _]]; lra.
Qed.
(** Even lifting the launch and granting a different heading cannot
    pay the aligned flight's speed cost at the measured vector length. *)
Definition cost table := forall x z v m a c n w h,
 small_speed x -> small_speed z -> 240<=real32 (speed32 x z)<=300 ->
 finite32 v -> 0<=real32 v<=512 -> finite32 m -> 0<=real32 m<=1 ->
 bounded a 1 -> bounded c 1 ->
 PinFeed.carry table (S.launch x z v m a c) n w -> aligned n w h ->
 281123/1000<real32 (speed32 x z).
Lemma cost_ok table : PinFeed.data table -> cost table.
Proof.
 intros J x z v m a c n w h X Z0 V F0 L M N A C0 P [_ [B1 B2]].
 pose proof (gain_ok _ _ _ _ _ _ X Z0 V F0 L M N A C0).
 destruct (PinFeed.carries _ _ _ _ J P) as [_ K].
 apply IZR_le in B1. unfold Rmax in K. destruct Rle_dec;lra.
Qed.
Definition branch d t := fixed d /\ ruled d /\ necessary t /\ cost t.
Lemma branch_ok d t : road d=true -> PinFeed.data t -> branch d t.
Proof.
 intros J K. pose proof (fixed_ok _ J) as W.
 exact (conj W (conj (ruled_ok _ W) (conj (necessary_ok _ K) (cost_ok _ K)))).
Qed.
Definition us_floor := S.surface EarlyGround.us F.us (gvar_init us_math_util.v_gArctanTable).
Definition boundary :=
 us_floor=true /\
 LipOpt.operations=true /\ S.floor=true /\ FreshSlide.boundary /\ facing /\
 source=true /\ EarlyGround.drop_guards=true /\ Height868.wiring=true /\
 Headroom.code /\ Headroom.rise /\ best /\ gain /\
 branch EarlyGround.jp F.jp /\ branch EarlyGround.us F.us.
Theorem checked : boundary.
Proof.
 destruct roads as [P Q]. destruct PinFeed.band as [J U].
 destruct RorySteering.checked as [[A _] [B0 _]].
 split;[vm_compute;reflexivity|]. split;[exact LipOpt.ops|]. split;[exact S.floor_checked|].
 split;[exact FreshSlide.checked|]. split;[exact turn|].
 split;[exact copied|]. split;[exact EarlyGround.drop_guards_ok|].
 split;[exact Height868.wiring_ok|]. split;[exact Headroom.code_ok|].
 split;[exact Headroom.rise_ok|]. split;[exact best_ok|]. split;[exact gain_ok|].
 exact (conj (branch_ok _ _ P (conj J A)) (branch_ok _ _ Q (conj U B0))).
Qed.
End Climb1244.
Theorem climb1244_checked : Climb1244.boundary.
Proof. exact Climb1244.checked. Qed.
