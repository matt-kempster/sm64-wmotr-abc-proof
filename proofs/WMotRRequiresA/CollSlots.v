(* ======================================================================= *)
(* CollSlots (GOAL 2, 2026-12-24): Mario's object and every entry of its    *)
(* collided list is a gObjectPool SLOT (or a NULL entry).                   *)
(*                                                                         *)
(* WHY.  FOUND: NaSplit's mario_process_interactions row was FALSE over     *)
(* FrameSplit.fworld.  fworld keeps each collided object apart from Mario's *)
(* object (ffw's ff_Cd, mobj_apart), but nothing kept two collided objects  *)
(* apart from EACH OTHER: with co2 = co1 + 4, interact_coin's store         *)
(* co1->oInteractStatus = INT_STATUS_INTERACTED lands on co2's              *)
(* oInteractType, and wmotr_world fails after the call.  In the game both   *)
(* are slots of gObjectPool, a whole Object apart.                          *)
(* The fact is carried only from the frame's start to that call             *)
(* (FrameSplit.spre / slot_rows); the object world has it at every frame    *)
(* boundary (CollWalk.coll_slots_obj_w, from ObjWorld's ow_mario and        *)
(* ow_mcoll).                                                               *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia.
From compcert Require Import Coqlib AST Integers Values Memory.
From SM64.Proofs Require Import WMotRWorld.
Local Open Scope Z_scope.

Definition SLOTS : Z := 240.

(* a pointer to a slot of the pool block pb, or NULL *)
Definition slot_or_null (pb : block) (v : val) : Prop :=
  v = Vint Int.zero \/ exists k, 0 <= k < SLOTS /\ v = Vptr pb (Ptrofs.repr (k * OBJ_SPAN)).

(* the four collided-object cells of the object at (mb, mo) hold only those *)
Definition list_slots (m : mem) (mb : block) (mo : ptrofs) : Prop :=
  forall i v, 0 <= i < 4 ->
    Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some v -> slot_or_null mb v.

Definition coll_slots (bm : block) (m : mem) : Prop :=
  forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
    (exists k, 0 <= k < SLOTS /\ mo = Ptrofs.repr (k * OBJ_SPAN)) /\ list_slots m mb mo.

(* it reads five cells: Mario's marioObj pointer and that object's list *)
Lemma coll_slots_ext : forall bm m m',
  Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall mb mo i, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> 0 <= i < 4 ->
     Mem.load Mint32 m' mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)
     = Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)) ->
  coll_slots bm m -> coll_slots bm m'.
Proof.
  intros bm m m' E K H mb mo L. rewrite E in L. destruct (H mb mo L) as (A & B).
  split; [ exact A | ]. intros i v Hi Lv. rewrite (K mb mo i L Hi) in Lv. exact (B i v Hi Lv).
Qed.
