(* DwCell.v -- SinkTurn.DW is kept by a store of a number into any cell of the running slot that no script-independent fact reads
   (NativeRun.okd): the ghost's slot runs a plain stand-in script, so GsfrKeep.gsfr_pc applies to the ghost. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjFamily ObjFrame ObjSelf PreKeep PostKeep PollKeep BhvStep ClearKeep StepFree NvTab SinkSwap SinkTurn GsfrKeep NativeBulk NativeRun.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Variable Sd : ident.
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Hypothesis Nsk : ~ In Sd ObjWorld.sink_ids.
Hypothesis Gn : existsb (Pos.eqb Sd) BhvStep.sp_scripts = false.
Hypothesis Ld : In Sd ObjWorld.live_bhvs.
Hypothesis Ncf : Sd <> ObjWorld.COINF.
Variables (ls : list nat) (hd : val).
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation Vo := (BhvStep.Vo lp pool oo).

Lemma dw_cell : forall m ch d v m', DW m -> NativeRun.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
  Mem.store ch m pool (oo + d) v = Some m' -> DW m'.
Proof using All.
  intros m ch d v m1 D Ok Nv S.
  apply (SinkTurn.dw_st lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd m _ _ _ m1 D S).
  intros g g1 (HP & V & X) _ Sg. destruct (NativeRun.okd_ok _ _ Ok) as (D1 & D2 & D3 & D4).
  assert (Npg : pool <> bco) by exact (SinkTurn.ne lp _ _ _ _ Hp Hco eq_refl).
  assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
  assert (U : Mem.unchanged_on (BhvStep.SFPn lp bco pool oo g) g g1).
  { apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
    rewrite (PreKeep.Uj k0 Hk0) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
    - apply H. unfold ObjWorld.OSZ, ObjFrame.OSZ in *. lia.
    - destruct (D3 r Hr); lia.
    - exact (Npg E).
    - exact (E eq_refl). }
  assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg (Nv _)).
  assert (Hav : v_s sd = ObjWorld.COINF -> Mem.unchanged_on (BhvStep.AVP pool oo) g g1) by (intros E; destruct (Ncf E)).
  assert (Q : ObjFamily.Qfam (v_s sd) sd) by exact (conj eq_refl (conj Ld (conj (fun E => E) Nsk))).
  assert (HP1 : ClearKeep.Pobjc lp bm bc oc0 SafeB g1).
  { exact (GsfrKeep.gsfr_pc lp H12 bm Hbm bc oc0 SafeB Hbc (SinkTurn.scr lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms)
      bco pool k0 sd sd Hp Hk0 g g1 HP V (fun la rs Sl R => SinkTurn.xs_r lp bm pool k0 Hp Hk0 ls hd g la rs X Sl R) Q Gn U NVg Hav NB). }
  split; [ exact HP1 | split ].
  - refine (PostKeep.vo_un lp pool oo g g1 sd _ _ V); [ cbn; lia | ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H). unfold ObjWorld.O_CMD in *. lia.
  - exact (SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd g g1 HP HP1 (GsfrKeep.rings1 lp bco pool k0 sd Hp Hk0 g g1 U Hav NB)
      (GsfrKeep.sfr1 lp bco pool k0 Hp g g1 U NB bm (proj1 (proj2 HP))) X).
Qed.
End S.
