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

From Coq Require Import ZArith Lia List.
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

(* in a pole or cannon action usedObj is a slot too (ObjWorld.tie_ok's T3):
   the calls' stores into a collided object could otherwise land on an
   unaligned used pole's cells *)
Definition used_slot (bm : block) (m : mem) : Prop :=
  forall a, Mem.load Mint32 m bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
    exists mb mo k, 0 <= k < SLOTS /\ Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo)
      /\ Mem.load Mint32 m bm USED_OFF = Some (Vptr mb (Ptrofs.repr (k * OBJ_SPAN))).

Definition mlist_slots (bm : block) (m : mem) : Prop :=
  forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
    (exists k, 0 <= k < SLOTS /\ mo = Ptrofs.repr (k * OBJ_SPAN)) /\ list_slots m mb mo.

Definition coll_slots (bm : block) (m : mem) : Prop := mlist_slots bm m /\ used_slot bm m.

(* it reads Mario's action, usedObj and marioObj cells and that object's list *)
Lemma coll_slots_ext : forall bm m m',
  (forall o, o = MARIOOBJ_OFF \/ o = 12 \/ o = USED_OFF -> Mem.load Mint32 m' bm o = Mem.load Mint32 m bm o) ->
  (forall mb mo i, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> 0 <= i < 4 ->
     Mem.load Mint32 m' mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)
     = Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)) ->
  coll_slots bm m -> coll_slots bm m'.
Proof.
  intros bm m m' E K (H & U). split.
  - intros mb mo L. rewrite E in L by auto. destruct (H mb mo L) as (A & B).
    split; [ exact A | ]. intros i v Hi Lv. rewrite (K mb mo i L Hi) in Lv. exact (B i v Hi Lv).
  - intros a La Ha. rewrite E in La by auto. rewrite !E by auto. exact (U a La Ha).
Qed.
