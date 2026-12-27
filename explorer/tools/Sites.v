From Coq Require Import List String.
From SM64.Proofs.WMotRRequiresA Require Import NativeSweep.
Set Printing Depth 2000.
Eval vm_compute in (map sname open_sites).
Eval vm_compute in (map sname done_sites).
