(* NativeSpawn.v -- natives of the calm scripts that SPAWN (WIP) *)
From Coq Require Import ZArith Lia List Bool String.
From SM64.Proofs.WMotRRequiresA Require NativeSweep.
Eval vm_compute in map NativeSweep.sname NativeSweep.open_sites.
