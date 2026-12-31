(* DwType.v -- SinkTurn.DW is kept by a store of a harmless interact type (FreeHole.ty_new) into cell 304 of the running slot, which obj_w reads
   (so DwCell.dw_cell does not apply). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjFamily ObjFrame ObjSelf PreKeep PostKeep PollKeep BhvStep ClearKeep StepFree NvTab SinkSwap SinkTurn GsfrKeep NativeBulk NativeRun FreeHole CoinMid.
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
Hypothesis Fr : FreeHole.free_s Sd = true.
Variables (ls : list nat) (hd : val).
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation Vo := (BhvStep.Vo lp pool oo).

Lemma ity : O_INTERACT_TYPE = 304. Proof. reflexivity. Qed.
Lemma dw_ty : forall m t m', DW m -> FreeHole.ty_new t -> Mem.store Mint32 m pool (oo + O_INTERACT_TYPE) (Vint t) = Some m' -> DW m'.
Proof using All.
  intros m t m1 D Ty S.
  apply (SinkTurn.dw_st lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd m _ _ _ m1 D S).
  intros g g1 (HP & V & X) _ Sg.
  pose proof Fr as F. unfold FreeHole.free_s in F. apply andb_prop in F as [F F3]. apply andb_prop in F as [F1 F2]. apply negb_true_iff in F1, F2, F3.
  assert (Nr : forall s, s <> Sd -> ObjWorld.runs G pool g k0 s = false) by exact (fun s N => SinkTurn.no_run lp pool k0 Sd g s V N).
  assert (Nin : forall l, existsb (Pos.eqb Sd) l = false -> forall s, In s l -> s <> Sd).
  { intros l E s I ->. assert (T : existsb (Pos.eqb Sd) l = true) by (apply existsb_exists; exists Sd; exact (conj I (Pos.eqb_refl _))). congruence. }
  assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
  assert (M : StarKeep.mid_ok lp bm bc oc0 SafeB pool g g1).
  { refine (FreeHole.free_pc lp H12 bm Hbm bc oc0 SafeB Hbc (SinkTurn.scr lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) [] CoinMid.nil_good pool k0 Hp Hk0 g g1 HP
      (fun la rs Sl R => proj1 (SinkTurn.xs_r lp bm pool k0 Hp Hk0 ls hd g la rs X Sl R)) _ _ _ _ _ NB _ _).
    - apply Nr. intros E. rewrite <- E, Pos.eqb_refl in F1. discriminate F1.
    - intros s I. exact (Nr s (Nin _ F2 s I)).
    - intros s I. exact (Nr s (Nin _ F3 s I)).
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi [(_ & H) | (H & _)]; [ apply H | exact (H eq_refl) ].
      unfold FreeHole.Hz, FreeHole.FH in *. rewrite ity in Hi. cbn [size_chunk] in Hi. lia.
    - exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg Logic.I).
    - right. exists t. split; [ exact (Mem.load_store_same _ _ _ _ _ _ Sg) | exact Ty ].
    - left. apply (Mem.load_store_other _ _ _ _ _ _ Sg). right. unfold ObjWorld.O_BHV. rewrite ity. cbn [size_chunk]. lia. }
  destruct M as (HP1 & Rg & _ & _ & Sf). split; [ exact HP1 | split ].
  - refine (PostKeep.vo_un lp pool oo g g1 sd _ _ V); [ cbn; lia | ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H). unfold ObjWorld.O_CMD in *. rewrite ity in Hi. cbn [size_chunk] in Hi. lia.
  - exact (SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd g g1 HP HP1 Rg Sf X).
Qed.
End S.
