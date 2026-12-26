(* ======================================================================= *)
(* BuddyObj.v -- the last callees of object_step at the cannon buddy.       *)
(*   turn_run    turn_obj_away_from_steep_floor: 1 and nothing written on a  *)
(*               level floor; 0 and only his yaw written when there is none  *)
(*   xz_run      obj_update_pos_vel_xz at speed +-0 rewrites his x and z     *)
(*               with the values they have                                  *)
(*   splash_run  obj_splash, the water far below him: nothing                *)
(* Not used by a capstone yet.                                              *)
(*                                                                          *)
(* OPEN: object_step itself, then BuddyCalls.step_ok.  Plan (new file, in    *)
(* BuddyCalls' section context): after every callee show BuddyReal.St again, *)
(* so each step takes its facts from St (k_geo, k_sin, k_env, s_plc):        *)
(*   wall    BuddyWall.obj_wall_ok; gNumCalls is in BQ: st_quiet            *)
(*   floor   FloorHeight.ff_pair and FloorList.ff_value_contract at          *)
(*           sObjFloor (in BQ): NULL, or level (BuddyGeo.level).  Both ask   *)
(*           wf_list of the partition lists: MplatKeep.swalk_wf2, from       *)
(*           e_surf by BuddyReal.swalk_fwd as in k_surf's proof             *)
(*   turn    turn_flr / turn_null (his yaw, +200, is not read by H)          *)
(*   water   GeoVals.wat_val and StepCalls.wat_same                          *)
(*   y       BuddyFeet.cy_run, with BuddyReal.st_wide (the speed is +-0,     *)
(*           which `placed` accepts)                                        *)
(*   x z     xz_run with add_fix, then st_wide; splash_run with y_int        *)
(* sqrtf's value and frame stay hypotheses, as in BuddyNear (SV, Hsq).       *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision obj_behaviors mario math_util.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps FloorBound.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallMiss BuddyGeo BuddyFloat.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

(* ---- 1. floats ---- *)
Lemma mulz : forall a f, isz a -> fb 1 f -> isz (Float32.mul a f).
Proof.
  intros a f (s & ->) (F & _). destruct f as [t | t | t pl e | t mm e Hb]; try discriminate F; exists (xorb s t); reflexivity.
Qed.
Lemma add_fix : forall k x w, In k [3684; 4660] -> LidHold.feq x k = true -> isz w -> Float32.add x w = x.
Proof.
  intros k x w I H (s & ->). assert (x = fi k) as ->.
  { apply BuddyFloat.feq_eq; [ | | exact H ]; destruct I as [<- | [<- | []]]; lia. }
  destruct I as [<- | [<- | []]]; destruct s; apply bits_inj; vm_compute; reflexivity.
Qed.
(* y is far over the water *)
Lemma low : forall n y, -20000 <= n <= -9900 -> F32 y = true -> (-8200 <= R2 y)%R -> Float32.cmp Cgt (Float32.of_int (Int.repr n)) y = false.
Proof.
  intros n y Hn Fy Hy. destruct (BuddyFloat.fi_val n ltac:(lia)) as (V & F). unfold LidHold.fi in V, F.
  Local Transparent Float32.cmp.
  unfold Float32.cmp, Float32.compare. rewrite (Binary.Bcompare_correct 24 128 _ _ F Fy), V.
  assert (IZR n <= -9900)%R by (apply IZR_le; lia). rewrite Raux.Rcompare_Lt by lra. reflexivity.
Qed.
Local Opaque Float32.cmp.
Lemma y_int : forall y i, F32 y = true -> (-8200 <= R2 y <= -2000)%R -> Float32.to_int y = Some i -> -8202 < Int.signed i < -1998.
Proof.
  intros y i F H T. destruct (to_int_val y i T) as (_ & T1 & T2). split; apply lt_IZR; lra.
Qed.

Section CY.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hbs0 : exists bs, Genv.find_symbol ge mario._gSineTable = Some bs.
Hypothesis Ncp : bco <> pool.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Definition Yw : reg := fun b i => b = pool /\ oo + 200 <= i < oo + 204.
Definition Xz : reg := fun b i => b = pool /\ (oo + 160 <= i < oo + 164 \/ oo + 168 <= i < oo + 172).

Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Ltac nrm := let v := fresh "v" in let E := fresh "E" in intros v E; rewrite ?padd2 in E;
  match goal with K : Mem.load ?ch ?m ?b ?z = Some ?w |- _ => match type of E with Mem.load ch m b _ = _ =>
    let X := fresh "X" in pose proof (eq_trans (eq_sym K) E) as X; injection X as <-; clear E; evs end end.
Ltac fr0 Hf := apply fr_new; eapply fr_trans; [ eapply fr_alloc; eassumption | ]; eapply fr_trans; [ eapply fr_alloc; eassumption | ].

(* ---- 2. turn_obj_away_from_steep_floor ---- *)
Ltac inF := match goal with
    A1 : Mem.alloc ?m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
    let Fa := fresh "Fa" in let Nx := fresh "Nx" in
    assert (Fa : fr none m M2) by (eapply fr_trans; eapply fr_alloc; eassumption);
    assert (Nx : ~ Mem.valid_block m b1 /\ ~ Mem.valid_block m b2) by (split; [ exact (Mem.fresh_block_alloc _ _ _ _ _ A1)
      | let V := fresh "V" in intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ A2 (Mem.valid_block_alloc _ _ _ _ _ A1 _ V)) ]); clear A1 A2;
    repeat match goal with K : Mem.load ?ch m ?b ?z = Some ?w |- _ =>
      assert (Mem.load ch M2 b z = Some w) by (rewrite (none_ld _ _ _ _ _ Fa (load_valid _ _ _ _ _ K)); exact K); clear K end end.
Theorem turn_null : forall m h vx vz t m' vr, Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  evf m (Internal OB.f_turn_obj_away_from_steep_floor) [Vint Int.zero; Vsingle h; Vsingle vx; Vsingle vz] t m' vr -> vr = Vint (Int.repr 0) /\ fr Yw m m'.
Proof.
  intros m h vx vz t m' vr Lc H. fstartv OB.f_turn_obj_away_from_steep_floor. inF.
  stp. stp. intros w Ew. change (Some (Vint Int.one) = Some w) in Ew. injection Ew as <-. evs.
  stp. stp. stp. vk. gl. evs. ldk. evs. stp. stp. vk. gl. evs. ldk. evs. stp. apply wp_seta. intros w. evs. stp. vk. repeat cpos.
  split; [ reflexivity | ]. apply bop_any. intros w1. apply cst_any. intros w2 mm S. ofs S. evs. stp. uP. intros mf Hf.
  split; [ reflexivity | ]. apply fr_frees in Hf. cbn [map fst In] in Hf. apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact Fa ]; intros ? ? _ [] | ].
  eapply fr_trans; [ apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; left; split; [ reflexivity | lia ] | ].
  eapply fr_impl; [ | exact Hf ]. intros b i _ [<- | [<- | []]]; right; tauto.
Qed.
Theorem turn_flr : forall m b o h vx vz t m' vr, Mem.load Mfloat32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 32))) = Some (Vsingle BuddyGeo.f1) ->
  evf m (Internal OB.f_turn_obj_away_from_steep_floor) [Vptr b o; Vsingle h; Vsingle vx; Vsingle vz] t m' vr -> vr = Vint (Int.repr 1) /\ fr none m m'.
Proof.
  intros m b o h vx vz t m' vr Ln H. fstartv OB.f_turn_obj_away_from_steep_floor. inF. rewrite !padd_add in *.
  stp. stp. repeat first [ pcast | (intros w Ew; change (Some (Vint Int.zero) = Some w) in Ew; injection Ew as <-; evs) ].
  intros w Ew. apply oeq_p0 in Ew. subst w. evs. stp.
  stp. apply wp_seta. intros nx. evs. stp. stp. nrm. stp. apply wp_seta. intros nz. evs.
  stp. stp. stp. o1. assert (C : Float.cmp Clt (Float.of_single BuddyGeo.f1) (Float.of_bits (Int64.repr 4602678819172646912)) = false) by (vm_compute; reflexivity).
  rewrite C. apply WallMiss.cond_b; [ discriminate | intros _ ]. stp. evs. repeat stp. uP. intros mf Hf.
  split; [ reflexivity | ]. apply fr_frees in Hf. cbn [map fst In] in Hf. apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact Fa ]; intros ? ? _ [] | ].
  eapply fr_impl; [ | exact Hf ]. intros ? i _ [<- | [<- | []]]; right; tauto.
Qed.

(* ---- 3. obj_update_pos_vel_xz ---- *)
Ltac sq := repeat (apply wp_seq; evs).
Ltac cur := sq; stp; vk; gl; evs; ldk; evs; sq.
Theorem xz_run : forall m fv x z t m' vr, sine_ok ge m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  Mem.load Mfloat32 m pool (oo + 184) = Some (Vsingle fv) -> isz fv ->
  Mem.load Mfloat32 m pool (oo + 160) = Some (Vsingle x) -> Mem.load Mfloat32 m pool (oo + 168) = Some (Vsingle z) ->
  (forall w, isz w -> Float32.add x w = x) -> (forall w, isz w -> Float32.add z w = z) ->
  evf m (Internal OB.f_obj_update_pos_vel_xz) [] t m' vr ->
  fr Xz m m' /\ Mem.load Mfloat32 m' pool (oo + 160) = Some (Vsingle x) /\ Mem.load Mfloat32 m' pool (oo + 168) = Some (Vsingle z).
Proof.
  intros m fv x z t m' vr SO Lc Lf Zf Lx Lz Ax Az H.
  assert (exists bs, Genv.find_symbol ge mario._gSineTable = Some bs) as (bs & Hbs) by exact Hbs0.
  pose proof (proj1 (proj2 (SO _ Hbs))) as Sv. fstart OB.f_obj_update_pos_vel_xz.
  Ltac sn A := eapply sin_get; [ eassumption | A | reflexivity | ]; let v := fresh "v" in let k := fresh "k" in let E := fresh "E" in intros v k E;
    match goal with Sv : forall z v, Mem.load _ _ _ z = Some v -> _ |- _ => let f := fresh "f" in let F := fresh "F" in destruct (Sv _ _ E) as (f & -> & F); clear E end; evs.
  cur. stp. ldk. evs. cur. apply wp_seta. intros ?. evs. sq. sn ltac:(left; reflexivity). stp. o1.
  cur. stp. ldk. evs. cur. apply wp_seta. intros ?. evs. sq. sn ltac:(right; eexists; reflexivity). stp. o1.
  cur. cur. stp. repeat cpos. ldk. evs. stp. repeat nx1. rewrite Ax by (apply mulz; assumption).
  intros m1 S. ofs S. match type of S with Mem.store _ _ _ ?k _ = _ => replace k with (oo + 160) in S by lia end.
  pose proof (Mem.load_store_same _ _ _ _ _ _ S) as X1. cbn [Val.load_result] in X1. carry S.
  assert (F1 : fr Xz m m1) by (apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ]).
  clear S. repeat match goal with K : Mem.load _ m _ _ = _ |- _ => clear K end. evs.
  cur. cur. stp. repeat cpos. ldk. evs. stp. repeat nx1. rewrite Az by (apply mulz; assumption).
  intros m2 S. ofs S. match type of S with Mem.store _ _ _ ?k _ = _ => replace k with (oo + 168) in S by lia end.
  pose proof (Mem.load_store_same _ _ _ _ _ _ S) as X2. cbn [Val.load_result] in X2.
  uP. split; [ eapply fr_trans; [ exact F1 | ]; apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ] | split; [ | exact X2 ] ].
  rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia). exact X1.
Qed.

(* ---- 4. obj_splash ---- *)
Theorem splash_run : forall m n i y t m' vr, -11000 <= n <= -10000 -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> F32 y = true -> (-8200 <= R2 y)%R -> -8202 < Int.signed i < -1998 ->
  evf m (Internal OB.f_obj_splash) [Vint (Int.repr n); Vint i] t m' vr -> m' = m.
Proof.
  intros m n i y t m' vr Hn Lc Ly Fy Hy Hi H. fstart OB.f_obj_splash.
  sq. apply wp_seta. intros gt. evs. cur. stp. repeat cpos. ldk. evs. stp. repeat first [ progress cpos | o1 ].
  rewrite low by first [ lia | assumption ]. apply WallMiss.cond_b; [ discriminate | intros _ ]. repeat stp.
  assert (Sm : forall a, -20000 <= a <= 20000 -> Int.signed (Int.repr a) = a) by (intros a Ha; apply Int.signed_repr; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (C : Int.lt (Int.add i (Int.repr 50)) (Int.repr n) = false).
  { unfold Int.lt. rewrite Int.add_signed, (Sm 50), (Sm n), (Sm (Int.signed i + 50)) by lia. apply zlt_false. lia. }
  repeat first [ rewrite C; evs | stp ]. uP. reflexivity.
Qed.
End CY.
