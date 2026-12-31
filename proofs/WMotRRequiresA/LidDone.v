(* LidDone.v -- TurnRow.turns_ter: one run of a cannon lid's or an exclamation box's whole update keeps the invariant. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import AST Integers Values Memory Globalenvs Clight.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_data behavior_script.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjStep NonTerWalk ClearKeep LidHold HoldTer HoldRow TurnRow FfWorld FpuFloor FpuValue SurfRel SlotHole LidRow LidWord LidLoad LidLoadTie LoadKeep BoxDone.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Lemma hole_m : LoadKeep.holeM.
Proof. unfold LoadKeep.holeM. intros. eapply SlotHole.obj_w_holeM; eassumption. Qed.

Section S.
Variable lp : Clight.program.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Lemma pobj_buf : forall m, A m -> LidLoad.buf_pool G m.
Proof using Type.
  intros m HA. pose proof (proj2 (HoldTer.a_ow lp bm bc oc0 SafeB m HA)) as Ph.
  pose proof (FfWorld.cam_w_buf _ _ (proj1 (HoldRow.ph_facts lp bm m Ph))) as B.
  intros ab z n b o id k bs bp op Sa I L J Sb Lp. exact (proj2 (B ab z n b o Sa I L) id k bs bp op J Sb Lp).
Qed.
Theorem turns_ter_ok : TurnRow.turns_ter lp bm bc oc0 SafeB.
Proof using All.
  assert (HS : forall pool la m, HoldTer.PW lp pool la m -> OW.tsa G m = false -> SurfRel.SEP G m)
    by (intros pool la m (_ & _ & _ & _ & L & _) T; exact (proj2 (proj2 (L T)))).
  intros pool la Hp Hl.
  refine (LidRow.turn_ter_box lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl _ (BoxDone.box_ter_of lp bm bc oc0 SafeB H12 Hsq Hsv Hsyms Hbm Hbc Hoc0 hole_m HS pobj_buf pool la Hp Hl)).
  intros i f [E | [E | [E | []]]]; injection E as <- <-.
  - exact (LidWord.nat_5 lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc pool la Hp Hl).
  - exact (LidWord.nat_8 lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc pool la Hp Hl).
  - exact (LidLoadTie.nat_row_10 lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc pool la Hp Hl hole_m (HS pool la) pobj_buf).
Qed.
End S.
