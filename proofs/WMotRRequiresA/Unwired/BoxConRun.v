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
  BoxUpd TurnRow PollKeep LidView LidHold NativeVals.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxRows BoxPart BoxCon.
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
  pose proof (A _ _ Fp) as Q1.
  repeat match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D; try match goal with M : access_mode (Tstruct _ _) = _ |- _ => discriminate M end end;
    try match goal with X : load_bitfield (Tstruct _ _) _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
  match goal with A1 : access_mode ty = By_value ?c, L1 : Mem.loadv ?c _ _ = Some _ |- _ => assert (c = ch) by congruence; subst c; cbn [Mem.loadv] in L1 end. congruence.
Qed.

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
Definition Yh (m : mem) (y : float32) : Prop := Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) /\ OW.low_ok OW.H1SP y = true.

Lemma ce_ba : forall id co, (prog_comp_env BA.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof using H12. exact (ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12)). Qed.
Lemma f_id : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._id 0 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_mdl : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._model 3 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_beh : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._behavior 4 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_par : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._bhvParams1stByte 2 = true. Proof using. vm_compute. reflexivity. Qed.
Notation cty := (Tstruct BA._ExclamationBoxContents noattr).
Lemma wp_inc : forall x b n (Q : post) L m, 0 <= n <= 7 -> fnd L x = Some (Vptr b (Ptrofs.repr (8 * n))) -> Q Out_normal (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L) m ->
  wp G empty_env (Sset x (Ebinop Oadd (Etempvar x (tptr cty)) (Econst_int (Int.repr 1) tint) (tptr cty))) Q L m.
Proof using H12.
  intros x b n Q L m Hn F H le t le' m' out Ag X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (v = Vptr b (Ptrofs.repr (8 * (n + 1)))); [ | subst v; exists (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L); exact (conj (agree_up _ _ _ _ Ag) H) ]; inv E end;
    [ | match goal with E : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv E end ].
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv E1 end ] end.
  match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv E1 end ] end.
  pose proof (Ag _ _ F) as F'. match goal with E1 : le ! x = Some ?w |- _ => rewrite F' in E1; injection E1 as <- end.
  match goal with U3 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [sem_binary_operation typeof] in U3; unfold sem_add, classify_add in U3; cbn [typeconv remove_attributes change_attributes tptr tint] in U3;
    unfold sem_add_ptr_int in U3; apply (f_equal (fun o => match o with Some x => x | None => Vundef end)) in U3; cbv beta iota in U3; rewrite <- U3 end.
  rewrite (sizeof_stable (prog_comp_env BA.prog) G ce_ba cty) by (vm_compute; reflexivity).
  change (sizeof (prog_comp_env BA.prog) cty) with 8. change (ptrofs_of_int Signed (Int.repr 1)) with (Ptrofs.repr 1). rewrite ObjSelf.ptrofs_mul_repr, ObjSelf.ptrofs_add_repr. f_equal. f_equal. lia.
Qed.
Lemma tb_at : forall n d, 0 <= n <= 7 -> 0 <= d < 8 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * n)) (Ptrofs.repr d)) = 8 * n + d.
Proof using. intros n d Hn Hd. rewrite ObjSelf.ptrofs_add_repr. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.

Theorem con_ok : forall m tb N y t m' vr, J_ m -> BoxKeep.act5 pool m oo -> Yh m y -> Genv.find_symbol G BA._sExclamationBoxContents = Some tb -> N = 0 \/ N = 7 ->
  eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_spawn_contents) [Vptr tb Ptrofs.zero; Vint (Int.repr N)] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m tb N y t m' vr J Ac HY Stb HN H. destruct (facts m J) as (_ & _ & Tb). destruct (Tb tb Stb) as (Tid & Tkid). clear Tb.
  destruct (Tkid N HN) as ((im & Lim & _) & c & bsc & Ic & Sbc & Lb).
  pose proof (LidReal.Hcs lp H12) as Hcenv. assert (Sco : Genv.find_symbol G BA._gCurrentObject = Some bco) by exact Hco.
  pose proof (LidReal.is_fn_of lp OH.prog OH._spawn_object OH.f_spawn_object (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as Fso.
  assert (Lc : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (proj1 (proj2 (proj1 J))).
  fstart BA.f_exclamation_box_spawn_contents. stp. stp.
  apply wp_loop with (I := fun L mx => mx = m /\ exists n, 0 <= n <= N /\ lsub [(BA._contents, Vptr tb (Ptrofs.repr (8 * n))); (BA._targetContentsID, Vint (Int.repr N))] L).
  { split; [ reflexivity | exists 0; split; [ lia | known ] ]. }
  intros L mx (-> & n & Hn & Hs). lkn. idtac.
Qed.
End D.
End S.
