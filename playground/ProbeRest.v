From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST Values Memory Globalenvs Integers Clight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFamily ObjInv BhvStep.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Generated Require behavior_data.
Import ListNotations.
Module OW := ObjWorld.
(* ANIMATE 40, DROP_TO_FLOOR 30, SPAWN_CHILD 28, SPAWN_WATER_DROPLET 55 *)
Eval vm_compute in
  map (fun st => (opc st, v_s st, v_i st, existsb (Pos.eqb (v_s st)) OW.live_bhvs,
                  existsb (Pos.eqb (v_s st)) OW.sp_scripts,
                  existsb (Pos.eqb (v_s st)) OW.tab_scripts,
                  option_map (fun w => (byte2 w, Int.signed (BhvStep.s16_of w))) (word_at (v_s st) (v_i st))))
    (filter (fun st => existsb (Z.eqb (opc st)) [40; 30; 28; 55]) vm_tab).
Eval vm_compute in (OW.live_bhvs, OW.sp_scripts, OW.tab_scripts).
