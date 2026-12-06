From Coq Require Import ZArith List.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Memory Maps.
From SM64.Generated Require interaction mario.
From SM64.Proofs.WMotRRequiresA Require InteractFoot CollWalk ObjLoop.
Module INT := interaction.
Check InteractFoot.q_store_bm.
Check InteractFoot.q_store_pool.
Check InteractFoot.QX.
Check CollWalk.lv_rawf.
Check InteractFoot.fo_mobj.
Print InteractFoot.FOK.
Eval vm_compute in InteractFoot.fo_get_ce (prog_comp_env INT.prog) INT._Object INT._rawData.
