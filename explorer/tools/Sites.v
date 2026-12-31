From Coq Require Import List String.
From Coq Require Import Bool PArith.
From SM64.Proofs.WMotRRequiresA Require Import NativeSweep.
From SM64.Generated Require behavior_data.
From SM64.Proofs.WMotRRequiresA Require TurnTab MarioDryRow.
Import ListNotations.
Set Printing Depth 2000.
(* Mario's own update stays listed: it still rests on mario_dry *)
Definition proved_turns := filter (fun x => negb (Pos.eqb x SM64.Generated.behavior_data._bhvMario)) MarioDryRow.done_turns.
(* LidDone.turns_ter_ok *)
Definition proved_ter := SM64.Generated.behavior_data._bhvCannonClosed :: SM64.Generated.behavior_data._bhvExclamationBox :: nil.
Eval vm_compute in (map sname (filter (fun x => negb (existsb (Pos.eqb (fst (fst x))) (TurnTab.never_scripts ++ proved_turns ++ proved_ter))) open_sites)).
Eval vm_compute in (map sname done_sites).
