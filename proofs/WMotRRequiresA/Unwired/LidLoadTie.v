(* LidLoadTie.v -- LidLoadRow.nat_10 is LidRow.nat_row at word 10, once PW gives SEP and the invariant gives buf_pool (the core batch; neither holds of   *)
(* today's PW and Pobjc, so until then only nat_10, which asks them of the update's own start, says something).                                      *)
From Coq Require Import ZArith.
From compcert Require Import AST Globalenvs Memory Clight Values.
From SM64.Generated Require surface_load object_list_processor level_update mario.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ClearKeep HoldTer FpuFloor FpuValue SurfRel.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidRow LidLoad LidLoadRow LoadKeep.
#[local] Existing Instance ClearKeep.pf_on.
Theorem nat_row_10 : forall lp, linked12 lp -> FpuFloor.sqrtf_spec -> FpuValue.sqrtf_value -> forall bm bc oc0 SafeB, SafeB_syms_ok lp SafeB ->
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm -> Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc -> forall pool la,
  Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool -> Genv.find_symbol (lp_ge lp) object_list_processor._gObjectListArray = Some la ->
  LoadKeep.holeM ->
  (forall m, HoldTer.PW lp pool la m -> ObjWorld.tsa (lp_ge lp) m = false -> SurfRel.SEP (lp_ge lp) m) ->
  (forall m, ClearKeep.Pobjc lp bm bc oc0 SafeB m -> LidLoad.buf_pool (lp_ge lp) m) ->
  LidRow.nat_row lp bm bc oc0 SafeB pool la 10 surface_load._load_object_collision_model.
Proof.
  intros lp H12 Hsq Hsv bm bc oc0 SafeB Hsy Hbm Hbc pool la Hp Hl HM Sep Buf. unfold LidRow.nat_row.
  intros fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT P0 HP T0.
  exact (LidLoadRow.nat_10 lp H12 Hsq Hsv bm bc oc0 SafeB Hsy Hbm Hbc pool la Hp Hl HM fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (Sep m0 HP T0) (Buf m0 P0) P0 HP T0).
Qed.
