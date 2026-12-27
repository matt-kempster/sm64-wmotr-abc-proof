(* ======================================================================= *)
(* MarioTalkWk.v -- the walks of MarioTalk: act_waiting_for_dialog and       *)
(* act_reading_npc_dialog (actionState below 8; actionState 8), each end     *)
(* state passing StRow's checks and tk_ok.                                  *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require mario level_update mario_actions_cutscene.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FloorExec FfWorld AirRun AirXc WallExec AirMatch AirMove SmaXc AirSum FfClass FfKeepCheck WithGe BoxCheck RetOk FfRun KbRun KbRow
  MvKeep MvRun MvJoin MvRow StWk StRow.
Import ListNotations.
Local Open Scope Z_scope.

Definition s24 : sval := Sinit RM 24 Mint16unsigned.
Definition cmp24 (op : binary_operation) (n : Z) (b : bool) : fact :=
  Fbool (Sbinop op s24 tushort (Sconst (Vint (Int.repr n))) tint) tint b.
(* actionState is below 8 (inc) or is 8 *)
Definition stpcx (inc : bool) : list fact :=
  tmpcx ++ [cmp24 Olt 8 inc; cmp24 Oge 9 false; cmp24 Oeq 23 false; cmp24 One 8 inc].
Definition e24 (inc : bool) : sval :=
  if inc then Scast (Sbinop Oadd s24 tushort (Sconst (Vint (Int.repr 1))) tint) tint tushort else s24.

(* the end state: action acn, x and z the entry's, actionState e24 *)
Definition tk_ok (inc : bool) (acn : Z) (g : genv) (gs : gst) : bool :=
  let is o ch e := match sload NBF (R0F g) (kvM acn g) gs RM o ch with Some a => sveqb a e | None => false end in
  is 12 Mint32 (Sconst (Vint (Int.repr acn))) && is 60 Mfloat32 (Sinit RM 60 Mfloat32)
  && is 68 Mfloat32 (Sinit RM 68 Mfloat32) && is 24 Mint16unsigned (e24 inc).
(* his y and vel y, and his object's x y z, are the entry's (TKf) *)
Definition tk_ok2 (acn : Z) (g : genv) (gs : gst) : bool :=
  forallb (fun k : positive * Z => let '(r, o) := k in
    match sload NBF (R0F g) (kvM acn g) gs r o Mfloat32 with Some a => sveqb a (Sinit r o Mfloat32) | None => false end)
    [(RM, 64); (RM, 76); (RO, 160); (RO, 164); (RO, 168)].
Definition tk1 (g : genv) (w : list fact * bool * Z * function) : bool :=
  let '(pcx, inc, acn, fK) := w in
  match mv_run (Some stH) pcx mergeS acn g fK with
  | Some cs => forallb (fun c => mvk_okS false acn g c && (tk_ok inc acn g (fst c) && tk_ok2 acn g (fst c))) cs
  | None => false end.
Definition tk_list : list (list fact * bool * Z * function) :=
  [(tmpcx, false, 4874, CUT.f_act_waiting_for_dialog);
   (stpcx true, true, 536875782, CUT.f_act_reading_npc_dialog);
   (stpcx false, false, 536875782, CUT.f_act_reading_npc_dialog)].
Lemma tk_check12 : with_ge ge12 false (fun g => forallb (tk1 g) tk_list) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
