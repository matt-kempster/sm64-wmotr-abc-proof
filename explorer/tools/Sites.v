From Coq Require Import List String.
From Coq Require Import Bool PArith.
From SM64.Proofs.WMotRRequiresA Require Import NativeSweep.
From SM64.Proofs.WMotRRequiresA Require TurnTab ObjWorld.
Import ListNotations.
Set Printing Depth 2000.
Eval vm_compute in (map sname (filter (fun x => negb (existsb (Pos.eqb (fst (fst x))) (TurnTab.never_scripts ++ [ObjWorld.WSPL]))) open_sites)).
Eval vm_compute in (map sname done_sites).
