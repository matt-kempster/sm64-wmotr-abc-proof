(* BoxDone.v -- the exclamation box's whole update: LidDone.box_ter from SEP, buf_pool and holeM (LidDone proves the last two).         *)
From Coq Require Import ZArith List.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjStep ClearKeep FpuFloor FpuValue HoldTer LidHold NonTerWalk TurnRow SurfRel.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadKeep LidLoad BoxKeep BoxRow BoxOwn BoxAct2Row BoxSpawnRow BoxPart BoxConRun.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Section S.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation RW r pool la := (r lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la).
Theorem box_ter_of : LoadKeep.holeM -> (forall pool la m, HoldTer.PW lp pool la m -> OW.tsa G m = false -> SurfRel.SEP G m) -> (forall m, A m -> LidLoad.buf_pool G m) ->
  TurnRow.at_syms lp (fun pool la => forall k rs m m', A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.BOXS = true ->
  OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
  LidHold.gl G m Mint32 behavior_script._gCurrentObject 0 = Some (OW.slot_v pool k) -> NonTerWalk.cou lp m m' -> A m' /\ ObjStep.ter_abd G m m').
Proof.
  intros HM HS HB pool la Hp Hl.
  assert (Act : forall a, a = 1 \/ a = 4 -> BoxKeep.act_row lp bm bc oc0 SafeB pool la a).
  { apply (BoxSpawnRow.act_j lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl).
    - eapply BoxPart.mark_row_ok; eassumption.
    - eapply BoxConRun.con_row_ok; eassumption.
    - eapply BoxPart.mist_row_ok; eassumption.
    - eapply BoxPart.tri_row_ok; eassumption.
    - eapply BoxPart.snd_row_ok; eassumption. }
  refine (BoxRow.box_turn lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl _).
  apply (BoxOwn.nat_row_of lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl); [ apply Act; auto | | apply Act; auto ].
  eapply BoxAct2Row.act_rowF_2; first [ eassumption | exact (HS pool la) ].
Qed.
End S.
