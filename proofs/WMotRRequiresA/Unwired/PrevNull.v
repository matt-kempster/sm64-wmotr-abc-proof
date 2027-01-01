(* PrevNull.v (unwired: for the drawing walk) -- the clause "Mario's prevObj is NULL", apart from PrevObj's proofs, which need his whole turn. *)
From Coq Require Import ZArith.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Definition O_PREV : Z := 108.
Section P.
Variable G : genv.
Definition prev_null (m : mem) : Prop := forall pool gmo k, Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) ->
  Mem.load Mint32 m pool (k * OW.OSZ + O_PREV) = Some (Vint Int.zero).
End P.
