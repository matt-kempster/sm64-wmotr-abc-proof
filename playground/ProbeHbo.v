From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST Values Memory Globalenvs Integers.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFamily ObjInv BhvStep.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
Import ListNotations.
(* SET_HITBOX_WITH_OFFSET (43): script, index, live?, Wp?, radius, height, downoffset *)
Eval vm_compute in
  map (fun st => (v_s st, v_i st, existsb (Pos.eqb (v_s st)) ObjWorld.live_bhvs, ObjInv.Wpb st,
                  existsb (Pos.eqb (v_s st)) ObjWorld.sp_scripts,
                  match word_at (v_s st) (v_i st + 1), word_at (v_s st) (v_i st + 2) with
                  | Some z, Some z2 => (Int.signed (BhvStep.rngi_of z), Int.signed (BhvStep.s16_of z), Int.signed (BhvStep.rngi_of z2))
                  | _, _ => (-1, -1, -1) end))
    (filter (fun st => Z.eqb (opc st) 43) vm_tab).
(* LOAD_COLLISION_DATA (42) *)
Eval vm_compute in
  map (fun st => (v_s st, v_i st, ObjInv.Wpb st, nth_error (words (v_s st)) (v_i st + 1)))
    (filter (fun st => Z.eqb (opc st) 42) vm_tab).
(* BEGIN (0) *)
Eval vm_compute in length (filter (fun st => Z.eqb (opc st) 0) vm_tab).
Eval vm_compute in (ObjWorld.POLES, ObjWorld.CANS, ObjWorld.MARIOS, ObjWorld.BOXS, ObjWorld.LIDS, ObjWorld.HSTARS, ObjWorld.sp_scripts).
