(* MarioSg.v (unwired: for the drawing walk) -- execute_mario_action (its footprint MarioFoot.MFw) keeps SlotGfx.SG.                *)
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
Theorem ema_sg : SX.SG ge m -> SX.SG ge m'.
Proof.
  apply SX.sg_keep.
  - intros b S. exact (EmaKeep.gk ge bm m m' F SX.LGN b Mint32 0 ltac:(vm_compute; reflexivity) S).
  - intros tb z S _. exact (EmaKeep.gk ge bm m m' F SX.LGT tb Mint32 (4 * z) ltac:(vm_compute; reflexivity) S).
  - intros b S. exact (EmaKeep.gk ge bm m m' F OLP._gMarioObject b Mint32 0 ltac:(vm_compute; reflexivity) S).
  - intros pool0 k d S Hk D. rewrite Hp in S. injection S as <-. destruct (Z.eq_dec k k0) as [-> | N]; [ | ].
    { apply (EmaKeep.own ge bm pool k0 m m' F Rk0 Lo d Mint32). clear - D. unfold FfKeepCheck.own_cells. cbn [In]. intuition (subst; tauto). }
    refine (EmaKeep.oth ge bm pool k0 m m' F U Rk0 Lo k d Mint32 Hk N _). unfold MF.offist, MF.MF_IST. cbn [size_chunk]. lia.
Qed.
End M.
