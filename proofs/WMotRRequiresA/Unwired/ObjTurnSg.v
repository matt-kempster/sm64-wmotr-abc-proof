(* ObjTurnSg.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- one whole cur_obj_update of a slot on any list but Mario's keeps *)
(* SlotGfx.SG and PartInfo.INFO_OK, for every script TurnSg.sg_ok accepts (53 of 61; TurnSg.sg_left names the others). The entry facts are      *)
(* ScriptEntry.script_hold_ow's.                                                                                                             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor object_helpers behavior_script surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld.
From SM64.Proofs.WMotRRequiresA Require FfWorld LinkWalk SpawnWalk LidPlace LidHold LidView OtherKeep ObjRing CollWalk ScriptHold ScriptEntry TabDef FpuFloor BhvVM.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import TurnSg.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Section E.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Theorem turn_sg : forall S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k, ScriptHold.scr_tab BhvVM.vm_tab S0 = true -> ScriptHold.scr_oth S0 = true -> ScriptHold.pol S0 = false ->
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.valid_block m PB ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bsp -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  obj_w G bm m -> ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (* the running slot, on any list but Mario's; not on 12 if a native of the script spawns *)
  (exists i, (0 < i < 13)%nat /\ In k (nth i rs []) /\ (ScriptEntry.nspb (ScriptHold.need_sp S0) (ScriptHold.spk S0) = true -> (i < 12)%nat)) -> runs G pool m k S0 = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  sg_ok S0 = true -> SX.SG G m -> PI.INFO_OK lp m -> SX.SG G m' /\ PI.INFO_OK lp m'.
Proof.
  intros S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k C1 C2 Npo Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N Wh Rk Lc Cam Pin t m' vr Ev H0 Ok Sg Si.
  assert (S : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  destruct (S area.prog SX.LGN _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (ln & Sn).
  destruct (S area.prog SX.LGT _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (tb & St).
  pose proof (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof Wh as (i & Hi & Ik & _).
  assert (Hk : 0 <= k < NSLOT) by exact (LidView.ring_rng pool la m rs i k Vr ltac:(unfold NLIST; lia) Ik).
  destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _).
  assert (Rm : 0 <= km < NSLOT) by exact (LidView.ring_rng pool la m rs 0%nat km Vr ltac:(unfold NLIST; lia) I1).
  assert (Nk : km <> k) by (intros ->; exact (CollWalk.nodup_disj rs 0 i k Nr ltac:(lia) I1 Ik)).
  assert (Q0 : CQ lp pool gmo km m) by exact (conj N (conj L (conj Si Sg))).
  assert (Ca : ScriptEntry.car lp S0 pool la bco PB no so rs k m (CQ lp pool gmo km)).
  { intros LM fl1 gol1 bcc k2 HL Hcc Hf1 Hgl1. exact (sg_carries lp H12 Hsq pool la fl1 bpg gol1 bco gmo ln tb PB no so Hp Hl Hf1 Hb Hgl1 Hmo Hco Sn St km Rm k Hk Nk m N rs I1 S0 bcc k2 Ok HL Hcc). }
  destruct (ScriptEntry.script_carry_ow lp H12 Hsq S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k (CQ lp pool gmo km) Ca Q0 C1 C2 Npo Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N Wh Rk Lc Cam Pin t m' vr Ev H0)
    as ((_ & _ & Si' & Sg') & _).
  exact (conj Sg' Si').
Qed.
End E.
