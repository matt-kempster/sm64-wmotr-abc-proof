(* MarioSg.v (unwired: for the drawing walk) -- execute_mario_action (its footprint MarioFoot.MFw) keeps SlotGfx.SG.                *)
(* Hown: his slot's children, sharedChild and prevObj; EmaKeep.own once FfKeepCheck.own_cells lists bytes 16, 20 and 108.            *)
(* Htab, Htbl: the table and its pointer; no function of a frame writes them (ModelIds.table_kept), MarioFoot.mf_ids has neither.     *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld MarioFoot CollSlots EmaKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module MF := MarioFoot.
Module OLP := object_list_processor.
Module SX := SlotGfx.
Section M.
Variable ge : genv.
Variables (bm pool : block) (k0 : Z) (m m' : mem).
Hypothesis F : MF.MFw ge bm m m'.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Hp : Genv.find_symbol ge OLP._gObjectPool = Some pool.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).
Hypothesis Hown : forall d, d = 16 \/ d = 20 \/ d = 108 -> SX.same m m' pool (k0 * OW.OSZ + d).
Hypothesis Htab : forall b, Genv.find_symbol ge SX.LGN = Some b -> SX.same m m' b 0.
Hypothesis Htbl : forall tb z, Genv.find_symbol ge SX.LGT = Some tb -> In z ModelIds.LOADED -> SX.same m m' tb (4 * z).
Theorem ema_sg : SX.SG ge m -> SX.SG ge m'.
Proof.
  apply SX.sg_keep; [ exact Htab | exact Htbl | | ].
  - intros b S. exact (EmaKeep.gk ge bm m m' F OLP._gMarioObject b Mint32 0 ltac:(vm_compute; reflexivity) S).
  - intros pool0 k d S Hk D. rewrite Hp in S. injection S as <-. destruct (Z.eq_dec k k0) as [-> | N]; [ exact (Hown d D) | ].
    refine (EmaKeep.oth ge bm pool k0 m m' F U Rk0 Lo k d Mint32 Hk N _). unfold MF.offist, MF.MF_IST. cbn [size_chunk]. lia.
Qed.
End M.
