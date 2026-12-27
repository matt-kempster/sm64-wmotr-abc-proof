(* ======================================================================= *)
(* StepFree.v -- what an object's step may assume about surfaces and         *)
(* gMarioPlatform (GOAL 2 objects).                                          *)
(*   nr9   no surface of a partition list names a slot outside ring 9, so    *)
(*         none names a freed slot (clause S1 of the lid rule, HoldFrame);   *)
(*   pl9   gMarioPlatform is NULL or names a slot of ring 9.                 *)
(* step_row_f / ter_row_f are ObjLoop's rows with such a fact assumed at the *)
(* step's start.  The row does not give the fact back: the walk that uses    *)
(* the row carries it by its own induction (HoldTerX, NonTerWalk).           *)
(* WHY: without nr9 a freed lid's slot is still named by its surfaces while  *)
(* time is stopped, and a spawn could take it (BhvStep.sc_free was false);   *)
(* without pl9 the box's spawn could take the slot Mario's platform names.   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Maps Ctypes Clight ClightBigstep.
From SM64.Generated Require object_list_processor surface_load platform_displacement.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop FloorList.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.

(* a surface of a partition list (floors, ceilings, walls; static and dynamic)
   whose object pointer is slot k *)
Definition names (G : genv) (m : mem) (pool : block) (k : Z) : Prop := exists hd P o,
  FloorList.part_head G m hd /\ FloorList.on_list m hd (Vptr P o)
  /\ Mem.loadv Mint32 m (Vptr P (Ptrofs.add o (Ptrofs.repr OW.S_OBJ))) = Some (OW.slot_v pool k).

Definition nr9 (G : genv) (m : mem) : Prop := forall pool la rs k,
  Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> 0 <= k < OW.NSLOT -> ~ In k (nth 9 rs []) -> ~ names G m pool k.

Definition pl9 (G : genv) (m : mem) : Prop := forall b v,
  Genv.find_symbol G platform_displacement._gMarioPlatform = Some b -> Mem.load Mint32 m b 0 = Some v ->
  v = Vint Int.zero \/ exists pool la rs k, Genv.find_symbol G OLP._gObjectPool = Some pool
    /\ Genv.find_symbol G OLP._gObjectListArray = Some la /\ OW.rings m pool la = Some rs
    /\ 0 <= k < OW.NSLOT /\ v = OW.slot_v pool k /\ In k (nth 9 rs []).

(* so no surface names a free slot *)
Lemma nr9_free : forall G m pool la rs fs k, nr9 G m ->
  Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> NoDup (concat rs ++ fs) -> In k fs -> 0 <= k < OW.NSLOT -> ~ names G m pool k.
Proof.
  intros G m pool la rs fs k H Sp Sl R N I Hk. apply (H pool la rs k Sp Sl R Hk). intros I9.
  assert (Ic : In k (concat rs)).
  { destruct (Nat.lt_ge_cases 9 (length rs)) as [L | L]; [ | rewrite nth_overflow in I9 by exact L; destruct I9 ].
    apply in_concat. exists (nth 9 rs []). split; [ exact (nth_In rs [] L) | exact I9 ]. }
  revert N Ic. generalize (concat rs) as l. induction l as [| x l IH]; intros N Ic; [ destruct Ic | ].
  cbn [app] in N. inversion N as [| ? ? N1 N2]; subst. destruct Ic as [-> | Ic]; [ | exact (IH N2 Ic) ].
  exact (N1 (in_or_app l fs k (or_intror I))).
Qed.

(* ---- the step rows with a fact Q assumed at the step's start ---- *)
Definition step_row_f (G : genv) (Q P : mem -> Prop) (inr : mem -> val -> val -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> Q m -> inr m hd v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    P m' /\ inr m' hd v.

Definition ter_row_f (G : genv) (bm : block) (Q P : mem -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> Q m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd v -> ObjLoop.vbud G m v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    P m' /\ ObjLoop.in_ring_l G bm ObjLoop.ter_ls m' hd v /\ ObjLoop.ter_post G m m' v.

(* the facts of the two stages: Mario's platform is known in the terrain stage only *)
Definition Qt (G : genv) (m : mem) : Prop := nr9 G m /\ pl9 G m.

(* today's rows are the stronger ones *)
Lemma step_row_f_of : forall G Q P inr f, ObjLoop.step_row G P inr f -> step_row_f G Q P inr f.
Proof. intros G Q P inr f H hd v le m t le' m' out HP _. exact (H hd v le m t le' m' out HP). Qed.
Lemma ter_row_f_of : forall G bm Q P f, ObjLoop.ter_row G bm P f -> ter_row_f G bm Q P f.
Proof. intros G bm Q P f H hd v le m t le' m' out HP _. exact (H hd v le m t le' m' out HP). Qed.
