(* ======================================================================= *)
(* MarioTalkWk9.v -- MarioTalkWk's walk of act_reading_npc_dialog, for the   *)
(* rest of a dialog: actionState 9 .. 22 goes one up and he stays; at 23 he  *)
(* stops reading (bye_ok: the action after is neither WAIT nor READ).       *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require mario level_update mario_actions_cutscene.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FloorExec FfWorld AirRun AirXc WallExec AirMatch AirMove SmaXc AirSum FfClass FfKeepCheck WithGe BoxCheck RetOk FfRun KbRun KbRow
  MvKeep MvRun MvJoin MvRow StWk StRow.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioTalkWk.
Import ListNotations.
Local Open Scope Z_scope.

(* actionState is 9 .. 22; is 23 *)
Definition pcx9 : list fact := tmpcx ++ [cmp24 Olt 8 false; cmp24 Oge 9 true; cmp24 Oeq 23 false; cmp24 One 8 true].
(* the C's && casts its second test to _Bool *)
Definition c17 : fact := Fbool (Scast (Sbinop Olt s24 tushort (Sconst (Vint (Int.repr 17))) tint) tint tbool) tint false.
Definition pcx23 : list fact := tmpcx ++ [cmp24 Olt 8 false; cmp24 Oge 9 true; c17; cmp24 Oeq 23 true].
Definition e9 : list fact * bool * Z * function := (pcx9, true, 536875782, CUT.f_act_reading_npc_dialog).

Definition ndlg (i : int) : bool := negb (existsb (Z.eqb (Int.unsigned i)) dlg_acts).
Definition bye_ok (g : genv) (gs : gst) : bool :=
  match sload NBF (R0F g) (kvM 536875782 g) gs RM 12 Mint32 with Some (Sconst (Vint i)) => ndlg i | _ => false end.
Definition bye1 (g : genv) : bool :=
  match mv_run (Some stH) pcx23 mergeS 536875782 g CUT.f_act_reading_npc_dialog with
  | Some cs => forallb (fun c => mvk_okS false 536875782 g c && bye_ok g (fst c)) cs
  | None => false end.
Lemma e9_check12 : with_ge ge12 false (fun g => tk1 g e9 && bye1 g) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
