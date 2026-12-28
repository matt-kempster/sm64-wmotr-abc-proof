(* ======================================================================= *)
(* NativeOwn2.v -- the small particle's loop (GOAL 2 objects), in           *)
(* NativeOwn.v's form.                                                      *)
(*   par_good   it spawns only when a slot is free (NativeOwn.tts_good), so *)
(*              it may run in ring 12                                       *)
(*   own2_keep  native_res_on at NativeSweep.own2_sites                     *)
(* The hidden 1-Up's spawner was here until 2026-12-28 (git b0887cb7): its  *)
(* child's height is now pinned (ObjWorld.sink_at), and the native turns    *)
(* the offset (0, 50, 0) by the spawner's angles, so it is a turn script.   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors math_util surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily ObjSelf NvTab
  ObjInv ObjCensus SpawnRow StepFree PreKeep SlotHole PostKeep NativeSweep NativeSpawn NativeBulk NativeRun NativeOwn.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OH := SM64.Generated.object_helpers.

Import NativeRun NativeOwn.
(* the small particle's callees *)
Definition ENTS3 : list ENT :=
  [ (SCO._find_water_level, SCO.f_find_water_level, ([KA; KA], KI));
    (OH._obj_translate_xz_random, OH.f_obj_translate_xz_random, ([KO; KA], KA));
    (BA._scale_bubble_sin, BA.f_scale_bubble_sin, ([], KA)) ].
Definition TE3 : ctab := Eval vm_compute in snd (tab_runc CE TE ENTS3).
Lemma te3_run : tab_runc CE TE ENTS3 = (map (fun _ => true) ENTS3, TE3).
Proof. vm_compute. reflexivity. Qed.

Section KEEP2.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hce : forall id co, CE ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.

  Section ST.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis F1 : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Hypothesis Hnb : Ple (Genv.genv_next G) nb0.
  Definition J : mem -> Prop := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st.
  Notation mono := (mono lp pool k).
  Notation Good := (Good lp pool k J).
  Notation TG := (TG lp pool k J).


  Lemma tgc : forall T f c, TG T -> Good f (fst c) (snd c) -> TG ((f, c) :: T).
  Proof using Type.
    intros T f c HT Hf f1 ks1 rk1 F. cbn [cfind] in F. destruct (Pos.eqb f f1) eqn:Ef; [ | exact (HT _ _ _ F) ].
    apply Pos.eqb_eq in Ef. subst f1. injection F as ->. exact Hf.
  Qed.
  Lemma ops2 : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof. eapply NativeOwn.ops; eassumption. Qed.
  Lemma te2 : TG TE.
  Proof. eapply NativeOwn.te_good; eassumption. Qed.
  Lemma chk2 : forall so si ss sp rk T s, TG T -> chk CE T so si ss sp rk s = true -> SOK lp pool k J nb0 so si ss sp rk s.
  Proof. eapply NativeOwn.chk_s; eassumption. Qed.
  Lemma sr2 : forall m args t m' vr, NS.noev lp pool st0 m -> J m -> Forall2 (fun k0 v => kval lp pool k k0 m v) [KO; KM; KS] args ->
      eval_funcall function_entry2 G m (Internal OH.f_spawn_object) args t m' vr -> J m' /\ mono m m' /\ kval lp pool k KO m' vr.
  Proof. eapply NativeOwn.so_run; eassumption. Qed.
  Lemma fn_oh : forall f fn, (prog_defmap OH.prog) ! f = Some (Gfun (Internal fn)) -> is_fn G f fn.
  Proof. intros f fn D. exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D). Qed.

  Lemma tts3 : TG TE -> Good OH._try_to_spawn_object [KA; KA; KO; KM; KS] KO.
  Proof. eapply NativeOwn.tts_good; eassumption. Qed.
  Lemma te3x : TG TE3.
  Proof.
    destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    refine (tab_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce ENTS3 TE _ TE3 te2 _ te3_run).
    unfold ENTS3. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12)); vm_compute; reflexivity ] | ]). constructor.
  Qed.

  Lemma par_good : Good BA._bhv_particle_loop [] KA.
  Proof.
    destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof (tts3 te2) as G0.
    pose proof (tgc TE3 _ (snd TSe) te3x G0) as HT. change (TG (TSe :: TE3)) in HT.
    assert (Fn : is_fn G BA._bhv_particle_loop BA.f_bhv_particle_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    assert (C : chk_fun CE (TSe :: TE3) BA.f_bhv_particle_loop [] KA = true) by (vm_compute; reflexivity).
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (TSe :: TE3) _ _ _ _ HT Fn C).
  Qed.
  End ST.

  Theorem own2_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) NativeSweep.own2_sites.
  Proof.
    eapply NativeOwn.own_gen; try eassumption. intros s i f [E | []]; injection E as <- <- <-; split; [ vm_compute; reflexivity | ].
    intros st Hst Es HQ F1 Hncf Hnt Hnb. exact (par_good st Hst HQ F1 Hncf Hnt Hnb).
  Qed.
End KEEP2.
