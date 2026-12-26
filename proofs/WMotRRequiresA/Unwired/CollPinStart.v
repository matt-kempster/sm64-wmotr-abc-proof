(* CollPinStart (GOAL 2, check; Unwired): CollPin.coll_set holds for all 240 *)
(* pool slots at the real start state and after the one real frame run from  *)
(* it (TabsStart's states).  coll_cnt: some box or lid slot is past the       *)
(* LOAD_COLLISION_DATA word after the frame, so the check is not vacuous.    *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec WMotREntry EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.TabsStart Unwired.CollPin.
Import ListNotations.
Local Open Scope Z_scope.

Definition slots : list Z := map Z.of_nat (seq 0 240).
Definition coll_all (ge : genv) (pool : block) (m : mem) : bool := forallb (coll_set_b ge pool m) slots.
(* (box?, slot, cursor byte, is collisionData a pointer) *)
Definition coll_rep (ge : genv) (pool : block) (m : mem) : list (bool * Z * Z * bool) :=
  flat_map (fun k => if ObjWorld.runs ge pool m k ObjWorld.BOXS || ObjWorld.runs ge pool m k ObjWorld.LIDS then
      [(ObjWorld.runs ge pool m k ObjWorld.BOXS, k,
        match CM.load Mint32 m pool (k * ObjWorld.OSZ + ObjWorld.O_CMD) with Some (Vptr _ o) => Ptrofs.unsigned o | _ => -1 end,
        match CM.load Mint32 m pool (k * ObjWorld.OSZ + ObjWorld.O_COLL) with Some (Vptr _ _) => true | _ => false end)]
    else []) slots.
Definition coll_cnt (ge : genv) (pool : block) (m : mem) : nat :=
  List.length (filter (fun r => COLL_OFF <=? snd (fst r)) (coll_rep ge pool m)).

Definition coll_run {A} (d : A) (f : genv -> block -> mem -> mem -> A) (oge : option genv)
  (oast : option (AST.program (Ctypes.fundef function) type)) : A :=
  match oge, oast with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 =>
          match Genv.find_symbol ge object_list_processor._gObjectPool, aud_wit ge m0 with
          | Some pool, Some m =>
              match frame_end (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL) m with
              | Some m4 => f ge pool m m4 | None => d end
          | _, _ => d end
      | None => d end
  | _, _ => d end.
Definition coll_chk : option genv -> option (AST.program (Ctypes.fundef function) type) -> bool :=
  coll_run false (fun ge pool m m4 => coll_all ge pool m && coll_all ge pool m4 && Nat.ltb 0 (coll_cnt ge pool m4)).

Lemma coll_all_ok : forall ge pool m, coll_all ge pool m = true -> forall k, 0 <= k < 240 -> coll_set ge pool m k.
Proof.
  intros ge pool m H k Hk. apply coll_set_b_sound. refine (proj1 (forallb_forall _ _) H k _).
  unfold slots. rewrite <- (Z2Nat.id k) by lia. apply in_map, in_seq. lia.
Qed.

Local Opaque FUEL.
Lemma coll_start_of : coll_chk ge12 ast12 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists pool m m4, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool
    /\ aud_wit (lp_ge lp) m0 = Some m /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4)
    /\ (forall k, 0 <= k < 240 -> coll_set (lp_ge lp) pool m k)
    /\ (forall k, 0 <= k < 240 -> coll_set (lp_ge lp) pool m4 k).
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp). unfold coll_chk, coll_run in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (Genv.find_symbol _ object_list_processor._gObjectPool) as [pool|] eqn:Ep; [ | discriminate W ].
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ].
  destruct (frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W ].
  apply andb_prop in W as [W _]. apply andb_prop in W as [W1 W2].
  exists pool, m, m4. split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ exact (proj2 (frame_end_real (globalenv lp) m m4 Ef)) | ].
  split; [ exact (coll_all_ok _ _ _ W1) | exact (coll_all_ok _ _ _ W2) ].
Qed.

Local Transparent FUEL.
(* the slots, printed *)
Eval vm_compute in coll_run None (fun ge pool m m4 =>
  Some (coll_rep ge pool m, coll_rep ge pool m4, coll_all ge pool m, coll_all ge pool m4)) ge12 ast12.
Lemma coll_chk_true : coll_chk ge12 ast12 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem coll_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists pool m m4, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool
    /\ aud_wit (lp_ge lp) m0 = Some m /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4)
    /\ (forall k, 0 <= k < 240 -> coll_set (lp_ge lp) pool m k)
    /\ (forall k, 0 <= k < 240 -> coll_set (lp_ge lp) pool m4 k).
Proof. exact (coll_start_of coll_chk_true). Qed.
