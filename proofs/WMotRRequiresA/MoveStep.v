(* MoveStep.v -- object_step over any predicate P its callees keep (ostep): finite height and speed in, finite height and speed out. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require OrientFoot WallMiss BuddyCalls BuddyObj BuddyFloat BuddyNear MoveCalc FloorBound.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module SC := surface_collision.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).
Notation low := MoveCalc.low.

(* a float of s32 range is at most 2^31 - 128 *)
Lemma int_top : forall y i, Float32.to_int y = Some i -> low y -> -8193 < Int.signed i <= 2147483520.
Proof.
  intros y i T (Fy & Ly). destruct (FloorBound.to_int_val y i T) as (_ & T1 & T2).
  assert (U : (R2 y < Raux.bpow Zaux.radix2 31)%R).
  { apply Rnot_le_lt. intros C. change (Raux.bpow Zaux.radix2 31) with 2147483648%R in C.
    pose proof (Int.signed_range i) as (_ & Hi). change Int.max_signed with 2147483647 in Hi. apply IZR_le in Hi. lra. }
  assert (Q : (R2 y <= 2147483520)%R).
  { pose proof (Binary.generic_format_B2R 24 128 y) as Gf.
    match type of Gf with Generic_fmt.generic_format _ ?f _ =>
      assert (Gb : Generic_fmt.generic_format Zaux.radix2 f (Raux.bpow Zaux.radix2 31)) by (apply Generic_fmt.generic_format_bpow; vm_compute; intros X; discriminate X) end.
    pose proof HeightFloatSteps.valid_exp_32 as VE. pose proof (Ulp.pred_ge_gt Zaux.radix2 _ _ _ Gf Gb U) as K.
    rewrite Ulp.pred_bpow in K. change (Raux.bpow Zaux.radix2 31) with 2147483648%R in K.
    match type of K with (_ <= _ - ?b)%R => change b with 128%R in K end. lra. }
  assert (IZR (-8193) < IZR (Int.signed i))%R as A1 by lra. assert (IZR (Int.signed i) < IZR 2147483521)%R as A2 by lra.
  apply lt_IZR in A1. apply lt_IZR in A2. lia.
Qed.
Lemma dry : forall n y, -20000 <= n <= -9900 -> low y -> Float32.cmp Cgt (Float32.of_int (Int.repr n)) y = false.
Proof. intros n y Hn (Fy & Ly). apply BuddyObj.low; [ exact Hn | exact Fy | lra ]. Qed.

Section STEP.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Notation calls := (calls ge).
Variables (pool bco bf : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hbf : Genv.find_symbol ge OB._sObjFloor = Some bf.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
Notation fld m a y := (Mem.load Mfloat32 m pool (oo + a) = Some (Vsingle y)).

Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Ltac sq := repeat (apply wp_seq; evs).
Ltac getc := sq; stp; vk; gl; evs; ldk; evs; sq.
Theorem splash_low : forall m n i y t m' vr, -11000 <= n <= -10000 -> cur m -> fld m 164 y -> low y -> Float32.to_int y = Some i ->
  evf m (Internal OB.f_obj_splash) [Vint (Int.repr n); Vint i] t m' vr -> m' = m.
Proof.
  intros m n i y t m' vr Hn Lc Ly Hy Ti H. pose proof (int_top y i Ti Hy) as Hi. fstart OB.f_obj_splash.
  sq. apply wp_seta. intros gt. evs. getc. stp. repeat cpos. ldk. evs. stp. repeat first [ progress cpos | o1 ].
  rewrite dry by first [ lia | assumption ]. apply WallMiss.cond_b; [ discriminate | intros _ ]. repeat stp.
  assert (Sm : forall a, -20000 <= a <= 2147483647 -> Int.signed (Int.repr a) = a) by (intros a Ha; apply Int.signed_repr; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (C : Int.lt (Int.add i (Int.repr 50)) (Int.repr n) = false).
  { unfold Int.lt. rewrite Int.add_signed, (Sm 50), (Sm n), (Sm (Int.signed i + 50)) by lia. apply zlt_false. lia. }
  repeat first [ rewrite C; evs | stp ]. uP. reflexivity.
Qed.

(* the slot's loads off R are kept *)
Definition ks (R : Z -> Prop) (m m' : mem) : Prop := forall ch a, (forall i, a <= i < a + size_chunk ch -> ~ R i) -> Mem.load ch m' pool (oo + a) = Mem.load ch m pool (oo + a).
Definition rwl (d : Z) : Prop := 160 <= d < 172 \/ 200 <= d < 204.
Definition ryw (d : Z) : Prop := 200 <= d < 204.
Definition rxz (d : Z) : Prop := 160 <= d < 164 \/ 168 <= d < 172.
Definition rgs (d : Z) : Prop := 80 <= d < 84 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 200 <= d < 204.
Lemma ks_tr : forall (R : Z -> Prop) m0 m m', (forall d, R d -> rgs d) -> ks rgs m0 m -> ks R m m' -> ks rgs m0 m'.
Proof. intros R m0 m m' I A B ch a H. rewrite (B ch a (fun i Hi X => H i Hi (I i X))). exact (A ch a H). Qed.
Lemma ks_ld : forall (R : Z -> Prop) m m' a y, ks R m m' -> (forall i, a <= i < a + 4 -> ~ R i) -> fld m a y -> fld m' a y.
Proof. intros R m m' a y K N L. rewrite (K Mfloat32 a N). exact L. Qed.
Lemma ks_fr : forall (F : reg) (R : Z -> Prop) m m', fr F m m' -> Mem.valid_block m pool -> (forall i, F pool (oo + i) -> R i) -> ks R m m'.
Proof.
  intros F R m m' K V I ch a H. apply (fr_load F _ _ _ _ _ K V). intros i Hi X. apply (H (i - oo)); [ lia | ]. apply I. replace (oo + (i - oo)) with i by lia. exact X.
Qed.

Variable P : mem -> Prop.
Hypothesis Pcu : forall m, P m -> cur m.
Hypothesis Hwall : forall m x y z vx vz w m', P m -> fld m 164 y -> calls OB._obj_find_wall [x; Vsingle y; z; vx; vz] m w m' -> P m' /\ ks rwl m m' /\ fld m' 164 y.
Hypothesis Hfloor : forall m x y z w m', P m -> calls OB._find_floor [x; y; z; Vptr bf Ptrofs.zero] m w m' ->
  P m' /\ ks (fun _ => False) m m' /\ exists h fl, w = Vsingle h /\ Mem.load Mint32 m' bf 0 = Some fl /\ (fl = Vint Int.zero \/ low h).
Hypothesis Hsteep : forall m fl h vx vz w m', P m -> calls OB._turn_obj_away_from_steep_floor [fl; h; vx; vz] m w m' ->
  P m' /\ ks ryw m m' /\ (w = Vint (Int.repr 0) \/ w = Vint (Int.repr 1) /\ fl <> Vint Int.zero).
Hypothesis Hwater : forall m x z w m', P m -> calls OB._find_water_level [x; z] m w m' -> m' = m /\ w = Vsingle (Float32.of_int (Int.repr (-11000))).
Hypothesis Hcalc : forall m fl h vx vz y v g w m', P m -> fld m 164 y -> fld m 176 v -> fld m 228 g -> F32 y = true -> F32 v = true -> F32 g = true -> low h ->
  calls OB._calc_new_obj_vel_and_pos_y [fl; Vsingle h; vx; vz] m w m' ->
  P m' /\ ks MoveCalc.rgc m m' /\ exists y' v', fld m' 164 y' /\ fld m' 176 v' /\ low y' /\ F32 v' = true.
Hypothesis Hxz : forall m w m', P m -> calls OB._obj_update_pos_vel_xz [] m w m' -> P m' /\ ks rxz m m'.
Hypothesis Rspl : MathGeomGated.resolves_to ge OB._obj_splash OB.f_obj_splash.

(* the slot in the middle of the step *)
Definition Mid (m0 : mem) (y v : float32) (m : mem) : Prop := P m /\ ks rgs m0 m /\ fld m 164 y /\ fld m 176 v.
Definition Done (m0 : mem) (m : mem) : Prop := P m /\ ks rgs m0 m /\ exists y v, fld m 164 y /\ fld m 176 v /\ low y /\ F32 v = true.

Fixpoint nsq (n : nat) (s : statement) : statement := match n, s with S n, Ssequence _ b => nsq n b | _, _ => s end.
Definition f_tail : statement := nsq 10 (fn_body OB.f_object_step).
Ltac tl := let s := eval cbv [f_tail nsq fn_body OB.f_object_step] in f_tail in change s with f_tail.
Ltac any1 := first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp; evs ].
Ltac st1 := lazymatch goal with |- wp _ _ (Ssequence (Ssequence (Scall _ _ _) _) _) _ _ _ => fail | |- wp _ _ (Ssequence _ _) _ _ _ => apply wp_seq; evs
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs end.
Ltac ls := apply fnd_all; repeat constructor; cbn [fst snd fnd up]; clo; reflexivity.
Ltac args := repeat first [ pcast | o1 | progress evs | (apply bop_any; intros ?) | (apply cst_any; intros ?) ].
Lemma cast_n : forall n, In n [-11000; -10000] -> Float32.to_int (Float32.of_int (Int.repr n)) = Some (Int.repr n).
Proof. intros n [<- | [<- | []]]; vm_compute; reflexivity. Qed.
Lemma cst_pp : forall m v t1 t2 (K : val -> Prop), K v -> cst m v (Tpointer t1 noattr) (Tpointer t2 noattr) K.
Proof. intros m v t1 t2 K H. destruct v; try exact H; unfold cst; intros w E; cbn in E; first [ discriminate E | (injection E as <-; exact H) ]. Qed.
Lemma s2i : forall m f v, sem_cast (Vsingle f) tfloat tint m = Some v -> exists i, Float32.to_int f = Some i /\ v = Vint i.
Proof.
  intros m f v H. change (match Float32.to_int f with Some i => Some (Vint i) | None => None end = Some v) in H.
  destruct (Float32.to_int f) as [i|]; [ injection H as <-; eauto | discriminate H ].
Qed.
Lemma tail_ok : forall m0 m h n, Done m0 m -> In n [-11000; -10000] ->
  wp ge empty_env f_tail (retQ tshort (fun _ mf => Done m0 mf)) [(OB._floorY, Vsingle h); (OB._waterY, Vsingle (Float32.of_int (Int.repr n)))] m.
Proof.
  intros m0 m h n (Pm & K & y & v & Ly & Lv & Hy & Fv) Hn.
  let s := eval cbv [f_tail nsq fn_body OB.f_object_step] in f_tail in change f_tail with s.
  apply wp_seq. evs. stp. intros v1 m1 C. apply (Hxz _ _ _ Pm) in C as (P1 & K1).
  assert (D1 : Done m0 m1).
  { split; [ exact P1 | split; [ apply (ks_tr rxz m0 m m1); [ unfold rxz, rgs; intros; lia | exact K | exact K1 ] | ] ].
    exists y, v. split; [ | split; [ | exact (conj Hy Fv) ] ]; eapply ks_ld; try eassumption; unfold rxz; intros; lia. }
  assert (Ly1 : fld m1 164 y) by (eapply ks_ld; try eassumption; unfold rxz; intros; lia).
  pose proof (Pcu _ P1) as Lc. clear K K1 Lv Ly Pm.
  set (L0 := [(OB._floorY, Vsingle h); (OB._waterY, Vsingle (Float32.of_int (Int.repr n)))]).
  eapply (wp_join ge empty_env _ _ _ L0 (fun mm => mm = m1)).
  { unfold L0. evs. repeat any1; split; [ reflexivity | split; [ ls | reflexivity ] | reflexivity | split; [ ls | reflexivity ] ]. }
  intros mm ->. eapply (wp_join ge empty_env _ _ _ L0 (fun mm => mm = m1)).
  { unfold L0. evs. repeat any1; split; [ reflexivity | split; [ ls | reflexivity ] | reflexivity | split; [ ls | reflexivity ] ]. }
  intros mm ->. unfold L0. evs. getc. stp. repeat cpos. ldk. evs. stp.
  intros w Ew. apply s2i in Ew as (i & Ti & ->). rewrite (cast_n n Hn) in Ti. injection Ti as <-. evs.
  intros w Ew. apply s2i in Ew as (i & Ti & ->). evs. intros v2 m2 (bl & fd & t & S & F & C).
  rewrite (OrientFoot.res_f _ _ _ Rspl _ _ S F) in C.
  apply (splash_low m1 n i y) in C; [ | destruct Hn as [<- | [<- | []]]; lia | exact Lc | exact Ly1 | exact Hy | exact Ti ].
  subst m2. stp. evs. intros w0. apply cst_any. intros w. exact D1.
Qed.

Theorem ostep : forall m y v g t m' vr, P m -> fld m 164 y -> fld m 176 v -> fld m 228 g -> low y -> F32 v = true -> F32 g = true ->
  evf m (Internal OB.f_object_step) [] t m' vr -> Done m m'.
Proof.
  intros m y v g t m' vr Pm Ly Lv Lg Hy Fv Fg H. pose proof (Pcu _ Pm) as Lc. pose proof Hy as (Fy & _).
  pattern vr, m'. match goal with |- ?q vr m' => set (Q := q) end. fstart OB.f_object_step. match goal with P := retQ _ _ |- _ => subst P end.
  sq. any1. any1. getc. stp. repeat cpos. ldk. evs. sq. any1. any1. sq.
  stp. evs. intros w Ew. change (Some (Vint (Int.neg (Int.repr 11000))) = Some w) in Ew. injection Ew as <-. evs.
  intros w Ew. match type of Ew with sem_cast (Vint ?a) _ _ _ = _ => change (Some (Vsingle (Float32.of_int a)) = Some w) in Ew;
    assert (E10 : Float32.of_int a = Float32.of_int (Int.repr (-10000))) by (apply bits_inj; vm_compute; reflexivity) end. rewrite E10 in Ew. injection Ew as <-. clear E10. evs.
  repeat st1.
  match goal with |- context [(OB._objX, ?a) :: _] => rename a into x end. match goal with |- context [(OB._objZ, ?a) :: _] => rename a into z end.
  match goal with |- context [(OB._objVelX, ?a) :: _] => rename a into vx end. match goal with |- context [(OB._objVelZ, ?a) :: _] => rename a into vz end.
  set (L1 := [(OB._objX, x); (OB._objY, Vsingle y); (OB._objZ, z); (OB._waterY, Vsingle (Float32.of_int (Int.repr (-10000)))); (OB._objVelX, vx); (OB._objVelZ, vz)]).
  eapply (wp_join ge empty_env _ _ _ L1 (fun mm => P mm /\ ks rgs m mm /\ fld mm 164 y /\ fld mm 176 v /\ fld mm 228 g)).
  { stp. stp. args. intros w m1 C. apply (Hwall _ _ _ _ _ _ _ _ Pm Ly) in C as (P1 & K1 & Y1).
    assert (T1 : P m1 /\ ks rgs m m1 /\ fld m1 164 y /\ fld m1 176 v /\ fld m1 228 g).
    { split; [ exact P1 | split; [ intros ch a Ha; apply K1; intros i Hi X; apply (Ha i Hi); unfold rwl, rgs in *; lia | split; [ exact Y1 | ] ] ].
      split; eapply ks_ld; try eassumption; unfold rwl; intros; lia. }
    evs. repeat any1; split; [ reflexivity | split; [ ls | exact T1 ] | reflexivity | split; [ ls | exact T1 ] ]. }
  clear Pm Ly Lv Lg Lc. intros m1 (Pm & K & Ly & Lv & Lg). unfold L1. evs. sq.
  stp. args. intros b0 Sf. rewrite Hbf in Sf. injection Sf as <-. args. intros w m2 C. apply (Hfloor _ _ _ _ _ _ Pm) in C as (P2 & K2 & h & fl & -> & Lf & Fl).
  assert (N0 : forall i : Z, False -> rgs i) by (intros i []).
  apply (ks_ld _ _ _ _ _ K2 (fun _ _ X => X)) in Ly. apply (ks_ld _ _ _ _ _ K2 (fun _ _ X => X)) in Lv. apply (ks_ld _ _ _ _ _ K2 (fun _ _ X => X)) in Lg.
  pose proof (ks_tr _ _ _ _ N0 K K2) as K0. clear K K2 N0 Pm. rename K0 into K. clear m1. evs. stp. evs. sq.
  stp. evs. intros b0 Sf. rewrite Hbf in Sf. injection Sf as <-. evs. intros w Lw. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in Lw. rewrite Lf in Lw. injection Lw as <-.
  stp. apply cst_pp. args. intros w m3 C. apply (Hsteep _ _ _ _ _ _ _ P2) in C as (P3 & K3 & Hw).
  eapply ks_ld in Ly; [ | exact K3 | unfold ryw; intros; lia ]. eapply ks_ld in Lv; [ | exact K3 | unfold ryw; intros; lia ]. eapply ks_ld in Lg; [ | exact K3 | unfold ryw; intros; lia ].
  pose proof (ks_tr ryw m m2 m3 ltac:(unfold ryw, rgs; intros; lia) K K3) as K0. clear K K3 P2 Lf. rename K0 into K.
  destruct Hw as [-> | (-> & Nf)].
  - evs. stp. repeat first [ BuddyNear.cmpv | progress evs ]. match goal with |- context [Int.eq ?a ?c] => change (Int.eq a c) with false end. unfold Val.of_bool, Vfalse. evs.
    apply wp_seta. intros ?. evs. tl. eapply wp_sub; [ | apply (tail_ok m m3 h (-10000)); [ | right; left; reflexivity ] ]; [ ls | ].
    split; [ exact P3 | split; [ exact K | exists y, v; exact (conj Ly (conj Lv (conj Hy Fv))) ] ].
  - destruct Fl as [E | Hh]; [ destruct (Nf E) | ].
    evs. stp. repeat first [ BuddyNear.cmpv | progress evs ]. match goal with |- context [Int.eq ?a ?c] => change (Int.eq a c) with true end. unfold Val.of_bool, Vtrue. evs.
    sq. stp. args. intros w m4 C. apply (Hwater _ _ _ _ _ P3) in C as (-> & ->). evs. stp. evs. stp. args.
    rewrite (dry (-11000) y ltac:(lia) Hy). apply WallMiss.cond_b; [ discriminate | intros _ ].
    sq. any1. stp. args. intros w m5 C. apply (Hcalc _ _ _ _ _ _ _ _ _ _ P3 Ly Lv Lg Fy Fv Fg Hh) in C as (P5 & K5 & yn & vn & Ly5 & Lv5 & Hy5 & Fv5).
    pose proof (ks_tr MoveCalc.rgc m m3 m5 ltac:(unfold MoveCalc.rgc, rgs; intros; lia) K K5) as K0.
    evs. tl. eapply wp_sub; [ | apply (tail_ok m m5 h (-11000)); [ | left; reflexivity ] ]; [ ls | ].
    split; [ exact P5 | split; [ exact K0 | exists yn, vn; exact (conj Ly5 (conj Lv5 (conj Hy5 Fv5))) ] ].
Qed.
End STEP.
