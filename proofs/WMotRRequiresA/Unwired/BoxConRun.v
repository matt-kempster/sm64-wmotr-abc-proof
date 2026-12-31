(* BoxConRun.v -- the walk of exclamation_box_spawn_contents: the row of the contents table whose id is the box's byte, one child   *)
(* (BoxCon.kid_step), its speeds and angle, and the box's own oBhvParams.                                                             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario area spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WpKit SurfLeaves SurfRead.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjSelf ObjInv ObjAlloc ObjKit LidReal ObjDroplet BuddyCalls ObjStep ObjLoop ClearKeep BhvStep FpuFloor FpuValue NativeSpawn NativeRun Tabs TabDef
  HoldTer HoldRow SpawnOw SpawnNv SpawnRow ObjCreate ObjCopy ObjOrigin ObjMake ObjChild UnloadRows FreshFlt KidPin SpawnerRun SpawnerTurn ChildLow ObjFamily ObjCensus PostKeep NvTab SurfXf SinkSwap SinkPick BuddyFit StepFree
  BoxUpd TurnRow PollKeep LidView LidHold LidStep NativeVals.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxRows BoxKeep BoxPart BoxCon.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module OH := object_helpers.
Module BS := behavior_script.
Module BD := behavior_data.
Module OLP := object_list_processor.
Module NS := NativeSpawn.
Module NR := NativeRun.
Notation np := BoxPart.np.

Ltac csp := lazymatch goal with |- forall v, sem_cast (Vptr ?b ?o) _ _ _ = Some v -> _ =>
  let p := fresh "p" in let E := fresh "Ep" in intros p E; change (Some (Vptr b o) = Some p) in E; injection E as <- end.
Ltac lkn := match goal with S : lsub ?L0 ?L |- wp _ _ _ _ ?L _ => apply (wp_weak _ _ _ _ _ _ _ S); clear S end.
(* a field of the table's record, whose temp points at a known place *)
Lemma wp_set_at : forall ge ce d x p pt sn sa f ty ch (Q : post) L m b o v0, (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 ce sn f d = true -> access_mode ty = By_value ch -> fnd L p = Some (Vptr b o) -> Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) = Some v0 -> Q Out_normal (up x v0 L) m ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar p pt) (Tstruct sn sa)) f ty)) Q L m.
Proof.
  intros ge ce d x p pt sn sa f ty ch Q L m b o v0 Hce F Am Fp Lv H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (v = v0); [ | subst v; exists (up x v0 L); exact (conj (agree_up _ _ _ _ A) H) ]; inv E end.
  match goal with E : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv E end; cbn [typeof] in *;
    match goal with T : Tstruct _ _ = _ |- _ => first [ discriminate T | injection T as <- <- ] end.
  match goal with C : _ ! sn = Some _, X : field_offset _ _ _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F Hce C) in X; injection X as <- <- end.
  match goal with E : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv E end.
  match goal with E : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv E end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; try (match goal with E1 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv E1 end) end.
  pose proof (A _ _ Fp) as Q1. cbn [typeof] in *.
  repeat match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D; try match goal with M : access_mode (Tstruct _ _) = _ |- _ => discriminate M end end;
    try match goal with X : load_bitfield (Tstruct _ _) _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
  match goal with A1 : access_mode ty = By_value ?c, L1 : Mem.loadv ?c _ _ = Some _ |- _ => assert (c = ch) by congruence; subst c; cbn [Mem.loadv] in L1 end. congruence.
Qed.

Lemma tb_at : forall n d, 0 <= n <= 7 -> 0 <= d < 8 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * n)) (Ptrofs.repr d)) = 8 * n + d.
Proof. intros n d Hn Hd. rewrite ObjSelf.ptrofs_add_repr. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma ce_ba : forall lp, linked12 lp -> forall id co, (prog_comp_env BA.prog) ! id = Some co -> (genv_cenv (lp_ge lp)) ! id = Some co.
Proof. intros lp H12. exact (ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12)). Qed.
Lemma f_id : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._id 0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma f_mdl : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._model 3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma f_beh : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._behavior 4 = true. Proof. vm_compute. reflexivity. Qed.
Lemma f_par : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._bhvParams1stByte 2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma ii_cast : forall v m w, sem_cast v tint tint m = Some w -> w = v.
Proof. intros v m w E. destruct v; cbn in E; try discriminate E; congruence. Qed.
Lemma cst_ii : forall m v (Q : val -> Prop), Q v -> cst m v tint tint Q.
Proof. intros m v Q H. unfold cst. destruct v; try exact H; intros w E; apply ii_cast in E; subst w; exact H. Qed.
Ltac cas := lazymatch goal with |- forall v, sem_cast (?C _) _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- end.
Ltac bnp := lazymatch goal with |- bop _ _ _ _ _ _ _ _ => apply BoxPart.bop_np; [ reflexivity | reflexivity | intros ? ?; evs ] end.
Ltac cnp := lazymatch goal with |- cst _ ?v _ _ _ => apply BoxPart.cst_np; [ left; first [ assumption | discriminate ] | intros ? ?; evs ] end.
(* a step, a known global or load, a pointer's or a known word's cast *)
Ltac ste := first [ stp | gl | ldk | csp | cas | progress (unfold vK at 1; evs) | split; [ reflexivity | ] ]; rewrite ?add_repr; cbn [Z.add]; evs.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs0 : list (list Z)).
Hypothesis B : BoxRows.BX lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0).
Notation Kb := (BoxRows.Kb pool bco k0).
Notation cur m := (BhvStep.cur bco pool oo m).
Let Hco := BoxRows.b_co B.
Let Hcc := BoxRows.b_cc B.
Let Hk0 := BoxRows.b_k B.
Let E0 := BoxRows.b_E B.
Notation Hst := (BoxRows.Hst lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0 B).
Notation ne := (BoxRows.sy_ne lp).
Notation Yh := (BoxCon.Yh pool k0).

Notation cty := (Tstruct BA._ExclamationBoxContents noattr).
Lemma wp_inc : forall x b n (Q : post) L m, 0 <= n <= 7 -> fnd L x = Some (Vptr b (Ptrofs.repr (8 * n))) -> Q Out_normal (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L) m ->
  wp G empty_env (Sset x (Ebinop Oadd (Etempvar x (tptr cty)) (Econst_int (Int.repr 1) tint) (tptr cty))) Q L m.
Proof using All.
  intros x b n Q L m Hn F H le t le' m' out Ag X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (v = Vptr b (Ptrofs.repr (8 * (n + 1)))); [ | subst v; exists (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L); exact (conj (agree_up _ _ _ _ Ag) H) ]; inv E end;
    [ | match goal with E : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv E end ].
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv E1 end ] end.
  match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv E1 end ] end.
  pose proof (Ag _ _ F) as F'. match goal with E1 : le ! x = Some ?w |- _ => rewrite F' in E1; injection E1 as <- end.
  match goal with U3 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [sem_binary_operation typeof] in U3; unfold sem_add, classify_add in U3; cbn [typeconv remove_attributes change_attributes tptr tint] in U3;
    unfold sem_add_ptr_int in U3; apply (f_equal (fun o => match o with Some x => x | None => Vundef end)) in U3; cbv beta iota in U3; rewrite <- U3 end.
  rewrite (sizeof_stable (prog_comp_env BA.prog) G (ce_ba _ H12) cty) by (vm_compute; reflexivity).
  change (sizeof (prog_comp_env BA.prog) cty) with 8. change (ptrofs_of_int Signed (Int.repr 1)) with (Ptrofs.repr 1). rewrite ObjSelf.ptrofs_mul_repr, ObjSelf.ptrofs_add_repr. do 2 f_equal; change (8 * n + 8 * 1 = 8 * (n + 1)); ring.
Qed.

Notation FA := (BoxCon.facts lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B).
Ltac fld F := eapply wp_set_at; [ exact (ce_ba _ H12) | exact F | reflexivity | reflexivity | rewrite tb_at by lia; eassumption | evs ].
Ltac fs := lazymatch goal with |- wp _ _ (Sset _ (Efield (Ederef (Etempvar BA._contents _) _) ?f _)) _ _ _ =>
  match f with BA._bhvParams1stByte => fail | BA._model => fld f_mdl | BA._behavior => fld f_beh end end.
Ltac sf := lazymatch goal with |- wp _ _ (Sset _ (Efield (Ederef (Etempvar BA._contents _) _) _ _)) _ _ _ => fs | |- _ => ste end.
Notation AN := (BoxCon.nia_ang lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B).
Notation OP := (BoxCon.own_put lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B).
Notation KS := (BoxCon.kid_step lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B).
Theorem con_ok : forall m tb N y t m' vr, J_ m -> BoxKeep.act5 pool m oo -> Yh m y -> Genv.find_symbol G BA._sExclamationBoxContents = Some tb -> N = 0 \/ N = 7 ->
  eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_spawn_contents) [Vptr tb Ptrofs.zero; Vint (Int.repr N)] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m tb N y t m' vr J Ac HY Stb HN H. destruct (FA m J) as (_ & _ & Tb). destruct (Tb tb Stb) as (Tid & Tkid). clear Tb.
  destruct (Tkid N HN) as ((im & Lim & _) & c & bsc & Ic & Sbc & Lb).
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (pose proof (BoxRows.b_k B); unfold OW.OSZ, OW.NSLOT in *; lia).
  pose proof (LidReal.Hcs lp H12) as Hcenv. assert (Sco : Genv.find_symbol G BA._gCurrentObject = Some bco) by exact Hco.
  pose proof (LidReal.is_fn_of lp OH.prog OH._spawn_object OH.f_spawn_object (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as Fso.
  assert (Lc : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (proj1 (proj2 (proj1 J))).
  fstart BA.f_exclamation_box_spawn_contents. stp. stp.
  apply wp_loop with (I := fun L mx => mx = m /\ exists n, 0 <= n <= N /\ lsub [(BA._contents, Vptr tb (Ptrofs.repr (8 * n))); (BA._targetContentsID, Vint (Int.repr N))] L).
  { split; [ reflexivity | exists 0; split; [ lia | known ] ]. }
  intros L mx (-> & n & Hn & Hs). lkn. stp. stp.
  eapply (wp_set_at G _ 0); [ exact (ce_ba _ H12) | exact f_id | reflexivity | reflexivity | rewrite tb_at by lia; rewrite Z.add_0_r; exact (Tid n ltac:(lia)) | ]. evs.
  assert (K0 : J_ m /\ Kb m m) by (split; [ exact J | split; auto ]).
  apply BuddyCalls.wp_if_any; [ | stp; unfold Post; evs; exact K0 ]. stp. stp. stp.
  eapply (wp_set_at G _ 0); [ exact (ce_ba _ H12) | exact f_id | reflexivity | reflexivity | rewrite tb_at by lia; rewrite Z.add_0_r; exact (Tid n ltac:(lia)) | ]. evs.
  stp. evs. intros v E. cbn in E. injection E as <-. rewrite LidStep.eq_repr by lia.
  destruct (N =? n) eqn:En; unfold Val.of_bool, Vtrue, Vfalse; evs; [ change (Int.eq Int.one Int.zero) with false | change (Int.eq Int.zero Int.zero) with true ]; cbv iota.
  2:{ stp. apply Z.eqb_neq in En. eapply (wp_inc _ tb n); [ lia | reflexivity | ]. evs. stp. split; [ reflexivity | exists (n + 1); split; [ lia | known ] ]. }
  apply Z.eqb_eq in En. subst n.
  repeat sf.
  callee Fso ms EV. destruct (KS c bsc m _ _ ms _ y J Ic Sbc HY EV) as (k & -> & Hk & Nk & N1 & Va & Ow & Js). clear EV.
  assert (Ro : 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia). unfold OW.slot_v. evs.
  assert (S0 : SurfXf.fr (BoxCon.chc pool (k * OW.OSZ)) ms ms) by apply SurfXf.fr_refl.
  repeat sf. intros m1 St1. ofs St1. replace (k * OW.OSZ + 136 + 0 + 4 * 10) with (k * OW.OSZ + 176) in St1 by lia.
  assert (S1 : SurfXf.fr (BoxCon.chc pool (k * OW.OSZ)) ms m1) by (eapply SurfXf.fr_store; [ exact St1 | cbn [size_chunk]; unfold BoxCon.chc; intros; split; [ reflexivity | lia ] ]).
  assert (N2 : SpawnerRun.NIA lp m m1) by (refine (BoxCon.nia_np lp _ _ _ _ _ _ _ N1 _ St1); discriminate).
  assert (F1 : OW.fin_at pool m1 (k * OW.OSZ + 176)) by (eexists; split; [ exact (Mem.load_store_same _ _ _ _ _ _ St1) | vm_compute; reflexivity ]).
  evs. repeat sf. intros m2 St2. ofs St2. replace (k * OW.OSZ + 136 + 0 + 4 * 12) with (k * OW.OSZ + 184) in St2 by lia.
  assert (S2 : SurfXf.fr (BoxCon.chc pool (k * OW.OSZ)) ms m2) by (eapply SurfXf.fr_trans; [ exact S1 | eapply SurfXf.fr_store; [ exact St2 | cbn [size_chunk]; unfold BoxCon.chc; intros; split; [ reflexivity | lia ] ] ]).
  assert (N3 : SpawnerRun.NIA lp m m2) by (refine (BoxCon.nia_np lp _ _ _ _ _ _ _ N2 _ St2); discriminate).
  assert (F2 : OW.fin_at pool m2 (k * OW.OSZ + 176)) by (destruct F1 as (f & Lf & Ff); exists f; split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ St2); [ exact Lf | right; left; cbn [size_chunk]; lia ] | exact Ff ]).
  destruct (Js m2 S2 N3 F2) as (J2 & _). destruct (FA m2 J2) as (_ & (gmo & kM & HkM & Sg & Lg) & _).
  assert (RM : 0 <= kM * OW.OSZ /\ kM * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia). unfold OW.slot_v in Lg.
  change (Genv.find_symbol G BA._gMarioObject = Some gmo) in Sg.
  evs. repeat sf. intros va Lv. ofs Lv. evs. repeat sf. change (15 + 1)%positive with 16%positive in *.
  apply cst_ii. intros m3 St3. ofs St3. replace (k * OW.OSZ + 136 + 0 + 4 * 16) with (k * OW.OSZ + 200) in St3 by lia.
  assert (S3 : SurfXf.fr (BoxCon.chc pool (k * OW.OSZ)) ms m3) by (eapply SurfXf.fr_trans; [ exact S2 | eapply SurfXf.fr_store; [ exact St3 | cbn [size_chunk]; unfold BoxCon.chc; intros; split; [ reflexivity | lia ] ] ]).
  assert (N4 : SpawnerRun.NIA lp m m3) by (refine (AN m m2 _ _ _ _ _ _ J N3 _ Lv St3); lia).
  assert (F3 : OW.fin_at pool m3 (k * OW.OSZ + 176)) by (destruct F2 as (f & Lf & Ff); exists f; split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ St3); [ exact Lf | right; left; cbn [size_chunk]; lia ] | exact Ff ]).
  destruct (Js m3 S3 N4 F3) as (J3 & K3). assert (Lc3 : Mem.load Mint32 m3 bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (proj1 (proj2 (proj1 J3))).
  assert (A3 : BoxKeep.act5 pool m3 oo) by (destruct Ac as (a & La & Ra); exists a; split; [ apply (proj2 K3 Mint32 332 _ ltac:(cbn [size_chunk]; lia) La) | exact Ra ]).
  evs. repeat sf. intros v9 Lv9. evs. repeat sf.
  eapply (BoxPart.wp_set_fld G _ 2); [ exact (ce_ba _ H12) | exact f_par | reflexivity | reflexivity | intros v10 N10 ]. evs.
  repeat (first [ sf | bnp | cnp ]). intros m4 St4. ofs St4. replace (oo + 136 + 0 + 4 * 64) with (oo + 392) in St4 by lia.
  destruct (OP m3 _ m4 J3 A3 ltac:(eassumption) St4) as (J4 & K4).
  assert (Kf : Kb m m4) by (split; [ intros Q; exact (proj1 K4 (proj1 K3 Q)) | intros chk' dd ww Hdd Lww; exact (proj2 K4 chk' dd ww Hdd (proj2 K3 chk' dd ww Hdd Lww)) ]).
  destruct (FA m4 J4) as (_ & _ & Tb4). destruct (proj2 (Tb4 tb Stb) N HN) as ((im4 & Lim4 & N122) & _).
  evs. repeat sf. intros vc Ec. cbn in Ec. injection Ec as <-. rewrite N122. unfold Val.of_bool, Vfalse. evs. change (Int.eq Int.zero Int.zero) with true. cbv iota.
  repeat sf. unfold Post. evs. exact (conj J4 Kf).
Qed.
End D.
Theorem con_row_ok : BoxRows.con_row lp bm bc oc0 SafeB pool la.
Proof using All.
  intros bco bcc k0 m0 st0 rs B m va t m' vr (tb & p & v & -> & Stb & (y & Hy) & Lp & Cv) J Ac H.
  destruct (BoxCon.facts lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs B m J) as ((q & Lq & Cq) & _).
  rewrite Lq in Lp. injection Lp as <-.
  assert (Ev : v = Vint (Int.repr q)) by (cbn in Cv; injection Cv as <-; f_equal; destruct Cq as [-> | ->]; apply Int.same_if_eq; vm_compute; reflexivity).
  subst v. exact (con_ok bco bcc k0 m0 st0 rs B m tb q y t m' vr J Ac Hy Stb Cq H).
Qed.
End S.
