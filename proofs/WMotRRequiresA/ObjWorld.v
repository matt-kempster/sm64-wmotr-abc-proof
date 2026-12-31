(* spine-root: OBJECTS phase S2 -- obj_w, the object-world invariant the
   real update_objects pass carries next to PhiW, and its checker (the boot
   witness checks it on the real clear_objects / spawn_objects_from_info
   output, StartTerrain / StartSat). *)
(* ====================================================================== *)
(* ObjWorld.v                                                             *)
(*                                                                        *)
(* obj_w ge bm m: the object pool is a well-formed world.  Every clause  *)
(* reads real cells (offsets pinned against the composite env, 1.):      *)
(*   LISTS   gObjectLists = &gObjectListArray; each of the 13 object      *)
(*           lists is a doubly-linked ring from its head through pool     *)
(*           slots (header.next @96 / header.prev @100), the free list a *)
(*           chain from gFreeObjectList.next ending in NULL; together     *)
(*           they partition the 240 slots; a free slot is inactive        *)
(*           (activeFlags = 0).                                           *)
(*   MARIO   gMarioObject = m->marioObj = a slot of OBJ_LIST_PLAYER       *)
(*           (Mario's slot is never freed).                               *)
(*   SCRIPT  every listed slot's curBhvCommand points into a live         *)
(*           behavior script (BehaviorScripts.reached_bhvs).  B3 will     *)
(*           sharpen it to a command boundary.                            *)
(*   ACTION  act_in_range: a listed slot running one of the 3 behaviors  *)
(*           whose native calls cur_obj_call_action_function has         *)
(*           0 <= oAction < its table's length (ObjAct's UB-coverage      *)
(*           point, TRUST 3.2).                                           *)
(*   KIND    a listed slot other than Mario's has an interaction type in  *)
(*           wmotr_interact_types, a pole meets pole_obj_ok, a cannon     *)
(*           base cannon_obj_ok (what PhiW's collided list needs once    *)
(*           detect_object_collisions rebuilds it).                        *)
(*   RED     no listed slot runs bhvStarSpawnCoordinates (the red-coin    *)
(*           star), and a listed bhvHiddenRedCoinStar's counter is < 8.   *)
(*   DEBUG   sDebugPage is 0 and gDebugInfoFlags has bit 0 clear        *)
(*           (2026-11-07: the debug prints and the debug spawner's guard *)
(*           are off; see dflags_ok).                                     *)
(*   ORDER   sObjectListUpdateOrder holds its initializer.               *)
(*   STALE   Mario's interactObj / heldObj / usedObj / riddenObj are NULL *)
(*           or a slot-aligned pool pointer.  NOT claimed: that the slot  *)
(*           still holds the object the pointer was stored for (it may   *)
(*           have been freed and reused, "spiny adoption").  A write     *)
(*           through one must be shown harmless by the row that walks it *)
(*           (either the target is still that object, or the write cannot *)
(*           hit a protected slot).                                       *)
(* ow_chk is the executable form; ow_chk_sound.                           *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Ctypesdefs
  Globalenvs Ctypes Clight Errors.
From SM64.Generated Require object_list_processor behavior_data behavior_script object_helpers debug
  surface_load macro_special_objects wmotr_level_data area.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require BehaviorScripts ObjAct ObjCensus BhvVM FloorList BoxCensus.
From SM64.Proofs.WMotRRequiresA Require FieldWin.

Import ListNotations.
Local Open Scope string_scope.
Module CM := SM64.Proofs.Interp.CMem.
Local Open Scope Z_scope.
(* the VM's reachable states: tactics must never reduce them (that runs the
   VM by conversion); vm_compute ignores this *)
Local Opaque BhvVM.vm_tab.

(* ---------------------------------------------------------------------- *)
(* 1. Layout, pinned.                                                       *)
(* ---------------------------------------------------------------------- *)
Definition OSZ : Z := 608.     (* sizeof(struct Object) *)
Definition NSLOT : Z := 240.   (* OBJECT_POOL_CAPACITY *)
Definition NLIST : nat := 13.  (* NUM_OBJ_LISTS *)
Definition NODESZ : Z := 104.  (* sizeof(struct ObjectNode) *)
Definition O_NEXT : Z := 96.   (* header.next *)
Definition O_PREV : Z := 100.  (* header.prev *)
Definition O_FLAGS : Z := 116. (* activeFlags (s16) *)
Definition O_CMD : Z := 460.   (* curBhvCommand *)
Definition O_BHV : Z := 524.   (* behavior *)
Definition O_SIDX : Z := 464.  (* bhvStackIndex (u32) *)
Definition O_STK : Z := 468.   (* bhvStack[8] (uintptr_t) *)
Definition O_ACTION : Z := RAW_OFF + 4 * 49.   (* oAction, 0x14C *)
Definition O_HSCOUNT : Z := RAW_OFF + 4 * 27.  (* oHiddenStarTriggerCounter, 0xF4 *)
Definition O_BP2 : Z := RAW_OFF + 4 * 47.      (* oBehParams2ndByte, 0x144 *)
Definition DBG_ENEMY7 : Z := 2 * (5 * 8 + 7).  (* gDebugInfo[5][7], s16 *)

Definition oce : composite_env := prog_comp_env object_helpers.prog.
Definition fo (s f : ident) : option Z :=
  match oce ! s with
  | Some co => match field_offset oce f (co_members co) with OK (x, _) => Some x | _ => None end
  | None => None
  end.
Definition csz (s : ident) : option Z :=
  match oce ! s with Some co => Some (co_sizeof co) | None => None end.

Lemma layout_pinned :
  (csz object_helpers._Object, csz object_helpers._ObjectNode,
   fo object_helpers._ObjectNode object_helpers._next, fo object_helpers._ObjectNode object_helpers._prev,
   fo object_helpers._Object object_helpers._activeFlags,
   fo object_helpers._Object object_helpers._curBhvCommand,
   fo object_helpers._Object object_helpers._behavior,
   fo object_helpers._Object object_helpers._rawData)
  = (Some OSZ, Some NODESZ, Some O_NEXT, Some O_PREV, Some O_FLAGS, Some O_CMD, Some O_BHV, Some RAW_OFF).
Proof. vm_compute. reflexivity. Qed.

Lemma stack_pinned :
  (fo object_helpers._Object object_helpers._bhvStackIndex,
   fo object_helpers._Object object_helpers._bhvStack) = (Some O_SIDX, Some O_STK).
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The walks.                                                            *)
(* ---------------------------------------------------------------------- *)
Definition slot_v (pool : block) (k : Z) : val := Vptr pool (Ptrofs.repr (k * OSZ)).

(* the slot index of a pool offset *)
Definition slot_of (o : Z) : option Z :=
  if (0 <=? o) && (o <? NSLOT * OSZ) && (o mod OSZ =? 0) then Some (o / OSZ) else None.

Definition ld32 (m : mem) (b : block) (z : Z) : option val := CM.load Mint32 m b z.

Definition veqb (x y : val) : bool := if Val.eq x y then true else false.

(* a ring from head (hb, ho): prev is the node before cur *)
Fixpoint ring_from (m : mem) (pool hb : block) (ho : Z) (prev cur : val) (n : nat) : option (list Z) :=
  match n with
  | O => None
  | S n' =>
      match cur with
      | Vptr b o =>
          if eq_block b hb && Z.eqb (Ptrofs.unsigned o) ho then
            (* back at the head: its prev is the last node *)
            if veqb (match ld32 m hb (ho + O_PREV) with Some v => v | None => Vundef end) prev
            then Some [] else None
          else if eq_block b pool then
            match slot_of (Ptrofs.unsigned o) with
            | Some k =>
                match ld32 m pool (Ptrofs.unsigned o + O_PREV), ld32 m pool (Ptrofs.unsigned o + O_NEXT) with
                | Some p, Some nx =>
                    if veqb p prev then
                      match ring_from m pool hb ho cur nx n' with
                      | Some l => Some (k :: l)
                      | None => None
                      end
                    else None
                | _, _ => None
                end
            | None => None
            end
          else None
      | _ => None
      end
  end.

Definition WFUEL : nat := 300.

Definition ring_i (m : mem) (pool la : block) (i : nat) : option (list Z) :=
  let ho := Z.of_nat i * NODESZ in
  match ld32 m la (ho + O_NEXT) with
  | Some nx => ring_from m pool la ho (Vptr la (Ptrofs.repr ho)) nx WFUEL
  | None => None
  end.

Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: l' => match all_some l' with Some r => Some (x :: r) | None => None end
  | None :: _ => None
  end.

Definition rings (m : mem) (pool la : block) : option (list (list Z)) :=
  all_some (map (ring_i m pool la) (seq 0 NLIST)).

Fixpoint free_from (m : mem) (pool : block) (cur : val) (n : nat) : option (list Z) :=
  match n with
  | O => None
  | S n' =>
      if veqb cur Vnullptr then Some [] else
      match cur with
      | Vptr b o =>
          if eq_block b pool then
            match slot_of (Ptrofs.unsigned o), ld32 m pool (Ptrofs.unsigned o + O_NEXT) with
            | Some k, Some nx =>
                match free_from m pool nx n' with Some l => Some (k :: l) | None => None end
            | _, _ => None
            end
          else None
      | _ => None
      end
  end.

Definition free_list (m : mem) (pool fl : block) : option (list Z) :=
  match ld32 m fl O_NEXT with
  | Some nx => free_from m pool nx WFUEL
  | None => None
  end.

(* ---------------------------------------------------------------------- *)
(* 3. The per-slot clauses.                                                 *)
(* ---------------------------------------------------------------------- *)
(* the three behaviors whose natives index an action table (ObjAct) *)
Definition act_pairs : list (ident * ident) :=
  [(behavior_data._bhvJumpingBox, Ctypesdefs.ident_of_string "sJumpingBoxActions");
   (behavior_data._bhvCannon, Ctypesdefs.ident_of_string "sOpenedCannonActions");
   (behavior_data._bhvExclamationBox, Ctypesdefs.ident_of_string "sExclamationBoxActions")].
Definition tlen (t : ident) : Z := Z.of_nat (List.length (ObjAct.tentries t)).

Lemma act_tables_pinned : map (fun p => tlen (snd p)) act_pairs = [2; 7; 6].
Proof. vm_compute. reflexivity. Qed.

(* SCRIPT, narrowed 2026-11-03 (FOUND, the objects agent): reached_bhvs is
   the closure over every symbol a body or table mentions, so it held the
   exclamation box's koopa-shell content and the shell's flame
   (bhvKoopaShellFlame, INTERACT_FLAME 0x40000, outside
   wmotr_interact_types: a slot running it breaks KIND through its
   SET_INTERACT_TYPE).  WMotR's boxes spawn only the contents of their real
   ids (BoxCensus.wmotr_closure_b, the box-contents edge cut to those ids),
   so the live scripts are reached_bhvs minus the 13 that closure never
   reaches (cut_bhvs, pinned against the closure by vm below: every live
   script is in wmotr_closure_b, and the cut ones are not).  PHANTOM CHECK:
   the boot slots run only closure scripts (m11, vm); in play a slot's
   script changes only by a spawn of a closure behavior.
   STAR FAMILY CUT (2026-11-25, C1; RESTATED, a strengthening): the nine
   star-family scripts (star_cut) are cut too.  They ARE in the closure
   (star_cut_in_closure_b): the hidden red-coin star spawns bhvStar /
   bhvStarSpawnCoordinates, and Mario's star-dance / key-door / ending
   actions spawn the others (NativeSweep.star_fam_referrers).  A slot
   running one would store INTERACT_STAR (bhv_collect_star_init) and break
   KIND, so the invariant now excludes them.  This does not close anything:
   every native that can spawn a member (the referrers) now carries "does
   not spawn a member" inside native_res, undischarged. *)
Definition box_cut : list ident :=
  map Ctypesdefs.ident_of_string
    ["bhvMetalCap"; "bhvObjectWaveTrail"; "bhvSingleCoinGetsSpawned"; "bhvSpawnedStar";
     "bhvKoopaShellUnderwater"; "bhvKoopaShell"; "bhvKoopaShellFlame"; "bhv1UpRunningAway";
     "bhvVanishCap"; "bhvBlueCoinJumping"; "bhvJumpingBox"; "bhvTenCoinsSpawn"; "bhvThreeCoinsSpawn"].
Definition star_cut : list ident :=
  map Ctypesdefs.ident_of_string
    ["bhvStar"; "bhvStarSpawnCoordinates"; "bhvCelebrationStar"; "bhvSpawnedStarNoLevelExit";
     "bhvBowserKeyUnlockDoor"; "bhvBowserKeyCourseExit"; "bhvEndToad"; "bhvEndPeach"; "bhvUnlockDoorStar"].
(* WATER SPAWNERS CUT (2026-12-24, M26; FOUND, a strengthening): these three
   scripts spawn a water mover (bhvWaterDroplet by opcode 55,
   bhvSmallWaterWave by opcode 28) into ring 12, which ow_dry12 excludes, so
   with one of them running the script commands' keeps were FALSE.  They are
   in the closure only through sParticleTypes, read by bhv_mario_update
   (NativeSweep.water_referrers): that one open native must now show Mario's
   particleFlags hold none of their bits.  In the game they need water;
   WMotR has none. *)
Definition water_cut : list ident :=
  map Ctypesdefs.ident_of_string ["bhvShallowWaterSplash"; "bhvShallowWaterWave"; "bhvBubbleParticleSpawner"].
Definition cut_bhvs : list ident := box_cut ++ star_cut ++ water_cut.
Definition live_bhvs : list ident :=
  filter (fun x => negb (existsb (Pos.eqb x) cut_bhvs)) BehaviorScripts.reached_bhvs.

Lemma live_in_closure_b : forallb (fun x => existsb (Pos.eqb x) BoxCensus.wmotr_closure_b) live_bhvs = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cut_not_closure_b : forallb (fun x => negb (existsb (Pos.eqb x) BoxCensus.wmotr_closure_b)) box_cut = true.
Proof. vm_compute. reflexivity. Qed.
(* the star family is reachable in WMotR's closure: cut by the invariant, not by the closure *)
Lemma star_cut_in_closure_b : forallb (fun x => existsb (Pos.eqb x) BoxCensus.wmotr_closure_b) star_cut = true.
Proof. vm_compute. reflexivity. Qed.
Lemma star_cut_not_live : forallb (fun x => negb (existsb (Pos.eqb x) live_bhvs)) star_cut = true.
Proof. vm_compute. reflexivity. Qed.
Lemma flame_not_live : existsb (Pos.eqb behavior_data._bhvKoopaShellFlame) live_bhvs = false.
Proof. vm_compute. reflexivity. Qed.

(* generic over the lists, so nothing unfolds the computed closure *)
Lemma forallb_existsb_incl : forall l1 l2 : list ident,
  forallb (fun x => existsb (Pos.eqb x) l2) l1 = true -> forall x, In x l1 -> In x l2.
Proof.
  intros l1 l2 H x Hin. rewrite forallb_forall in H. specialize (H x Hin). cbv beta in H.
  apply existsb_exists in H as (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy.
Qed.

Lemma live_closure_b : forall id, In id live_bhvs -> In id BoxCensus.wmotr_closure_b.
Proof. exact (forallb_existsb_incl _ _ live_in_closure_b). Qed.

Section CLAUSES.
  Variable ge : genv.
  Variables pool bm : block.
  Variable m : mem.

  Definition is_bhv (k : Z) (id : ident) : Prop :=
    exists b, Genv.find_symbol ge id = Some b
              /\ Mem.load Mint32 m pool (k * OSZ + O_BHV) = Some (Vptr b Ptrofs.zero).

  Definition script_ok (k : Z) : Prop :=
    exists id b o, In id live_bhvs /\ Genv.find_symbol ge id = Some b
                   /\ Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b o).

  (* DRY12 (B3a): a slot of ring 12 (OBJ_LIST_UNIMPORTANT) runs a list-12
     script that is not a water mover (ObjCensus.live12, each DRY). *)
  Definition script12_ok (k : Z) : Prop :=
    exists id b o, In id ObjCensus.live12 /\ Genv.find_symbol ge id = Some b
                   /\ Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b o).

  (* CMDPOS (B3 ii): the slot's script pointer and behavior stack are a
     reachable state of the script VM (BhvVM.vm_tab): the pointer is at a
     command boundary (so the opcode indexes BehaviorCmdTable in bounds),
     bhvStackIndex is the stack depth (<= 8) and each pushed cell is the
     frame the VM expects (a command address, or an int repeat count). *)
  Definition frame_ok (f : BhvVM.frame) (ov : option val) : Prop :=
    match f with
    | BhvVM.FAddr s i => exists b, Genv.find_symbol ge s = Some b
                           /\ ov = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat i)))
    | BhvVM.FCount => exists c, ov = Some (Vint c)
    end.

  Definition stk_cell (k : Z) (d n : nat) : Z := k * OSZ + O_STK + 4 * (Z.of_nat d - 1 - Z.of_nat n).

  Definition vm_ok (k : Z) : Prop :=
    exists st, In st BhvVM.vm_tab
      /\ (exists b, Genv.find_symbol ge (BhvVM.v_s st) = Some b
           /\ Mem.load Mint32 m pool (k * OSZ + O_CMD)
                = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (BhvVM.v_i st)))))
      /\ Mem.load Mint32 m pool (k * OSZ + O_SIDX)
           = Some (Vint (Int.repr (Z.of_nat (List.length (BhvVM.v_k st)))))
      /\ (forall n f, nth_error (BhvVM.v_k st) n = Some f ->
           frame_ok f (Mem.load Mint32 m pool (stk_cell k (List.length (BhvVM.v_k st)) n))).

  Definition act_ok (k : Z) : Prop :=
    forall bh t, In (bh, t) act_pairs -> is_bhv k bh ->
      exists a, Mem.load Mint32 m pool (k * OSZ + O_ACTION) = Some (Vint a)
                /\ 0 <= Int.signed a < tlen t.

  Definition kind_ok (k : Z) : Prop :=
    exists t, Mem.load Mint32 m pool (k * OSZ + O_INTERACT_TYPE) = Some (Vint t)
      /\ In (Int.unsigned t) wmotr_interact_types
      /\ (Int.unsigned t = INTERACT_POLE -> pole_obj_ok m pool (k * OSZ))
      /\ (Int.unsigned t = INTERACT_CANNON_BASE -> cannon_obj_ok m pool (k * OSZ))
      (* 2026-10-26, the x/z pins (WMotRWorld.pole_xz_ok / cannon_xz_ok:
         x, y, z of the same level-data entry) *)
      /\ (Int.unsigned t = INTERACT_POLE -> pole_xz_ok m pool (k * OSZ))
      /\ (Int.unsigned t = INTERACT_CANNON_BASE -> cannon_xz_ok m pool (k * OSZ)).

  Definition red_ok (k : Z) : Prop :=
    ~ is_bhv k behavior_data._bhvStarSpawnCoordinates
    /\ (is_bhv k behavior_data._bhvHiddenRedCoinStar ->
        exists c, Mem.load Mint32 m pool (k * OSZ + O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8).

  Definition slot_ptr (v : val) : Prop :=
    v = Vnullptr \/ exists k, 0 <= k < NSLOT /\ v = slot_v pool k.
End CLAUSES.

(* kind_ok depends only on each slot's cells at offsets >= 96 of the pool
   block (frames call this rather than destructing the clause) *)
(* the collision cells of a slot (2026-11-06, detect_object_collisions):
   collidedObjInteractTypes [112, 116), numCollidedObjs and collidedObjs
   [118, 136) (activeFlags, 116, is not one), rawData word 5
   (oIntangibleTimer, 156) and word 66 (400).  ccl off e: the bytes
   [off, e) miss them *)
Definition ccl (off e : Z) : Prop :=
  (e <= 112 \/ 116 <= off) /\ (e <= 118 \/ 136 <= off) /\ (e <= 156 \/ 160 <= off)
  /\ (e <= 400 \/ 404 <= off) /\ FieldWin.ucl_h off e.
(* 2026-11-08: and the script-written fields no clause reads (FieldWin.ucl_h: since 2026-11-09 not the cannon home) *)

Local Ltac ko := unfold OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, HITBOX_H_OFF,
                   RAW_OFF, ccl, FieldWin.ucl_h; cbn [size_chunk]; lia.
(* the slot fields obj_w reads: from offset 96 on, except the platform
   field (Object.platform, offset 532, which update_mario_platform writes
   and no obj_w clause reads) and the collision cells (ccl) *)
Lemma kind_ok_eq : forall pool m m',
  (forall ch k off, 96 <= off -> off + size_chunk ch <= OSZ -> (off + size_chunk ch <= 532 \/ 536 <= off) ->
     ccl off (off + size_chunk ch) -> (off + size_chunk ch <= 356 \/ 368 <= off) ->
     Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) ->
  forall k, kind_ok pool m k -> kind_ok pool m' k.
Proof.
  intros pool m m' Kp k (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
  assert (S : forall ch off, 96 <= off -> off + size_chunk ch <= OSZ -> (off + size_chunk ch <= 532 \/ 536 <= off) ->
            ccl off (off + size_chunk ch) -> (off + size_chunk ch <= 356 \/ 368 <= off) ->
            Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) by (intros; apply Kp; assumption).
  exists t.
  split; [ rewrite S by ko; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
  - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
    exists base, top. rewrite !S by ko. exact (conj Hb (conj L1 (conj L2 L3))).
  - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite S by ko. exact (conj Hy L).
  - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
    exists x, z, base, top. rewrite !S by ko. exact (conj Hb (conj L1 (conj L2 L3))).
  - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
    exists x, z, y, dj. rewrite !S by ko. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
Qed.

(* ORDER: update_non_terrain_objects / unload_deactivated_objects walk the
   lists in the order of the writable table sObjectListUpdateOrder; its 11
   cells hold their initializer (nothing in the game stores to it). *)
Definition upd_order : list Z := [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1].

Definition order_ok (ge : genv) (m : mem) : Prop :=
  exists b, Genv.find_symbol ge object_list_processor._sObjectListUpdateOrder = Some b
    /\ forall j, (j < 11)%nat ->
         Mem.load Mint8signed m b (Z.of_nat j) = Some (Vint (Int.repr (nth j upd_order 0))).

(* CMDTAB (B3 i): behavior_script.c's static BehaviorCmdTable holds its
   initializer: cell j points to the j-th handler (ObjCensus.cmd_handlers).
   Only cur_obj_update reads it and nothing writes it
   (ObjCensus.cmdtab_read_only / cmdtab_users_value / cmdtab_not_in_inits). *)
Definition cmdtab_ok (ge : genv) (m : mem) : Prop :=
  exists b, Genv.find_symbol ge behavior_script._BehaviorCmdTable = Some b
    /\ forall j id, nth_error ObjCensus.cmd_handlers j = Some id ->
         exists hb, Genv.find_symbol ge id = Some hb
           /\ Mem.load Mint32 m b (4 * Z.of_nat j) = Some (Vptr hb Ptrofs.zero).

(* ---------------------------------------------------------------------- *)
(* 3b. Surfaces (2026-11-02).  FOUND: the per-object step rows             *)
(*     (HeightFrame.Hobj_step_*_terrain) were false over memories whose    *)
(*     sSurfacePool / sSurfaceNodePool point anywhere: alloc_surface and   *)
(*     alloc_surface_node store through sSurfacePool[gSurfacesAllocated] / *)
(*     sSurfaceNodePool[gSurfaceNodesAllocated] unchecked                  *)
(*     (surface_load.c:41-71).  SPOOL pins both pointers into one dynamic  *)
(*     block at their boot offsets, sSurfacePoolSize and the static        *)
(*     counts (nothing writes them after the level load).  The COUNTERS'   *)
(*     bound is NOT here: a fixed bound is false per object step at        *)
(*     saturation (a collision object stepping from a frame whose objects  *)
(*     all loaded already); it is the frame-boundary fact ctr_ok below,    *)
(*     and the step rows' walk-indexed bound is the planned fix.           *)
(*     SURF_OBJ: every list from a partition cell walks through            *)
(*     sSurfaceNodePool slots (in the pools' block P, from its pointer, at *)
(*     stride 8) to NULL, its surfaces are sSurfacePool slots (from its    *)
(*     pointer, at stride 48), and each has object NULL or a pool           *)
(*     slot whose angle velocity (0x23..0x25) is 0 -- what                 *)
(*     update_mario_platform's gMarioPlatform needs (PlatformKeep).        *)
(*     FOUND (phantom forall, 2026-11-02) / REPAIRED (2026-11-03): SURF_OBJ *)
(*     let the nodes and surfaces lie anywhere in any dynamic block, so    *)
(*     the camera row's surf_keep (HeightFrame) ranged over states whose   *)
(*     list nodes sit inside the Camera's bytes (the Camera shares the     *)
(*     main-pool block) -- false there.  Now both are bounded to their     *)
(*     pool's range at its stride; in the game alloc_surface_node /        *)
(*     alloc_surface hand out exactly those slots (surface_load.c:41-71),  *)
(*     and the boot witness checks it by vm (surf_b at m11).  PHANTOM      *)
(*     CHECK: every partition list the game builds is pool nodes ->        *)
(*     pool surfaces, so the bound excludes no reachable state.            *)
(*     COLL: at most WMotR's placed exclamation boxes (each at a placed    *)
(*     position) and cannon lids are listed -- the only collision-loading  *)
(*     behaviors of the closure (BehaviorScripts.reached_bhvs).            *)
(* ---------------------------------------------------------------------- *)
Definition sce : composite_env := prog_comp_env surface_load.prog.
Definition sfo (s f : ident) : option Z :=
  match sce ! s with
  | Some co => match field_offset sce f (co_members co) with OK (x, _) => Some x | _ => None end
  | None => None
  end.
Definition scsz (s : ident) : option Z :=
  match sce ! s with Some co => Some (co_sizeof co) | None => None end.

Definition SURF_SZ : Z := 48.     (* sizeof(struct Surface) *)
Definition S_OBJ : Z := 44.       (* Surface.object *)
Definition SNODE_SZ : Z := 8.     (* sizeof(struct SurfaceNode) *)
Lemma surf_layout_pinned :
  (scsz surface_load._Surface, sfo surface_load._Surface surface_load._object, scsz surface_load._SurfaceNode,
   sfo surface_load._SurfaceNode surface_load._next, sfo surface_load._SurfaceNode surface_load._surface)
  = (Some SURF_SZ, Some S_OBJ, Some SNODE_SZ, Some FloorList.SN_NEXT, Some FloorList.SN_SURF).
Proof. vm_compute. reflexivity. Qed.

Definition SP_CAP : Z := 2300.    (* sSurfacePoolSize = 2300, surface_load.c:522 *)
Definition NP_CAP : Z := 7000.    (* the node pool, surface_load.c:523 *)
Definition NS : Z := 1352.        (* WMotR's static surfaces (WMotRLevel.static_counts) *)
Definition NN : Z := 2908.   (* its static surface nodes (the boot run) *)
Definition PCELLS : nat := 1536.  (* 16 * 16 * 3 SurfaceNode heads, 2 words each *)
Definition SFUEL : nat := 8000.

(* a global's cell holds v *)
Definition gcell (ge : genv) (id : ident) (ch : memory_chunk) (v : val) (m : mem) : Prop :=
  exists b, Genv.find_symbol ge id = Some b /\ Mem.load ch m b 0 = Some v.

Definition spool_ok (ge : genv) (m : mem) : Prop :=
  exists P no so, Ple (Genv.genv_next ge) P
    /\ gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m
    /\ gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m
    /\ gcell ge surface_load._sSurfacePoolSize Mint16signed (Vint (Int.repr SP_CAP)) m
    /\ gcell ge surface_load._gNumStaticSurfaces Mint32 (Vint (Int.repr NS)) m
    /\ gcell ge surface_load._gNumStaticSurfaceNodes Mint32 (Vint (Int.repr NN)) m.

(* 2026-12-24 (docs/anim-layout-plan.md 3.5): the two pools are named by the
   pointers their cells hold, not by the boot run's offsets.  FOUND: the
   offsets (nodes 2672, surfaces 58688) are false in the game, whose 16384-
   byte animation buffer sits below both pools in the same block.  no / so:
   the node pool's / the surface pool's first byte *)
Definition NP_SPAN : Z := NP_CAP * SNODE_SZ.
Definition SP_SPAN : Z := SP_CAP * SURF_SZ.

(* alloc_surface_pools takes the node pool first, then the surface pool,
   both from the main pool's left end, whose offsets only grow *)
Definition pool_lay (no so : ptrofs) : Prop :=
  Ptrofs.unsigned no + NP_SPAN <= Ptrofs.unsigned so
  /\ Ptrofs.unsigned so + SP_SPAN <= Ptrofs.max_unsigned.
Definition pool_lay_b (no so : ptrofs) : bool :=
  (Ptrofs.unsigned no + NP_SPAN <=? Ptrofs.unsigned so)
  && (Ptrofs.unsigned so + SP_SPAN <=? Ptrofs.max_unsigned).
Lemma pool_lay_b_sound : forall no so, pool_lay_b no so = true -> pool_lay no so.
Proof.
  intros no so H. unfold pool_lay_b in H. apply andb_prop in H as [A B].
  apply Z.leb_le in A. apply Z.leb_le in B. exact (conj A B).
Qed.

(* a node / surface is a pool slot: in its pool's range, at its pool's
   stride, and not at the address space's end (no wrap) *)
Definition in_slot (o : ptrofs) (span sz z : Z) : bool :=
  (Ptrofs.unsigned o <=? z) && (z <? Ptrofs.unsigned o + span) && ((z - Ptrofs.unsigned o) mod sz =? 0)
  && (z + sz <=? Ptrofs.max_unsigned).
Definition in_np (no : ptrofs) (z : Z) : bool := in_slot no NP_SPAN SNODE_SZ z.
Definition in_sp (so : ptrofs) (z : Z) : bool := in_slot so SP_SPAN SURF_SZ z.

Lemma in_slot_spec : forall o cap sz z, 0 < sz -> in_slot o (cap * sz) sz z = true ->
  Ptrofs.unsigned o <= z /\ z + sz <= Ptrofs.unsigned o + cap * sz /\ z + sz <= Ptrofs.max_unsigned.
Proof.
  intros o cap sz z P H. unfold in_slot in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3. apply Z.leb_le in H4.
  split; [ exact H1 | split; [ | exact H4 ] ].
  pose proof (Z_div_mod_eq_full (z - Ptrofs.unsigned o) sz) as E. rewrite H3 in E.
  set (q := (z - Ptrofs.unsigned o) / sz) in *. assert (q < cap) by nia. nia.
Qed.

Lemma in_np_spec : forall no z, in_np no z = true ->
  Ptrofs.unsigned no <= z /\ z + SNODE_SZ <= Ptrofs.unsigned no + NP_SPAN.
Proof.
  intros no z H. destruct (in_slot_spec no NP_CAP SNODE_SZ z ltac:(reflexivity) H) as (A & B & _). exact (conj A B).
Qed.
Lemma in_np_lim : forall no z, in_np no z = true -> z + SNODE_SZ <= Ptrofs.max_unsigned.
Proof. intros no z H. exact (proj2 (proj2 (in_slot_spec no NP_CAP SNODE_SZ z ltac:(reflexivity) H))). Qed.

Lemma in_sp_spec : forall so z, in_sp so z = true ->
  Ptrofs.unsigned so <= z /\ z + SURF_SZ <= Ptrofs.unsigned so + SP_SPAN.
Proof.
  intros so z H. destruct (in_slot_spec so SP_CAP SURF_SZ z ltac:(reflexivity) H) as (A & B & _). exact (conj A B).
Qed.
Lemma in_sp_lim : forall so z, in_sp so z = true -> z + SURF_SZ <= Ptrofs.max_unsigned.
Proof. intros so z H. exact (proj2 (proj2 (in_slot_spec so SP_CAP SURF_SZ z ltac:(reflexivity) H))). Qed.

(* a load of either pool's bytes *)
Definition pool_rng (no so : ptrofs) (ch : memory_chunk) (z : Z) : Prop :=
  (Ptrofs.unsigned no <= z /\ z + size_chunk ch <= Ptrofs.unsigned no + NP_SPAN)
  \/ (Ptrofs.unsigned so <= z /\ z + size_chunk ch <= Ptrofs.unsigned so + SP_SPAN).

Lemma uadd_small : forall o d, 0 <= d -> Ptrofs.unsigned o + d <= Ptrofs.max_unsigned ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
Proof.
  intros o d H0 H1. pose proof (Ptrofs.unsigned_range o) as R.
  unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia.
Qed.

(* a list from a partition head: sSurfaceNodePool slots of the pools'
   block P, ending in NULL *)
Fixpoint swalk (P : block) (no : ptrofs) (m : mem) (fuel : nat) (v : val) : option (list val) :=
  match fuel with
  | O => None
  | S f =>
      match v with
      | Vptr b o =>
          if Pos.eqb b P && in_np no (Ptrofs.unsigned o) then
            match CM.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF))),
                  CM.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT))) with
            | Some s, Some nx => option_map (cons s) (swalk P no m f nx)
            | _, _ => None
            end
          else None
      | Vint i => if Int.eq i Int.zero then Some nil else None
      | _ => None
      end
  end.

Lemma swalk_on_list : forall P no m hd s, FloorList.on_list m hd s ->
  forall f l, swalk P no m f hd = Some l -> In s l.
Proof.
  intros P no m hd s H. induction H as [bn on s Hl | bn on nx s Hl Ho IH]; intros f l Hw;
    (destruct f as [| f]; [ discriminate Hw | ]); cbn [swalk] in Hw;
    (destruct (Pos.eqb bn P && in_np no (Ptrofs.unsigned on)); [ | discriminate Hw ]);
    cbn [Mem.loadv] in Hl; rewrite !CM.load_eq in Hw.
  - rewrite Hl in Hw.
    destruct (Mem.load Mint32 m bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr FloorList.SN_NEXT)))); [ | discriminate Hw ].
    destruct (swalk P no m f _); [ | discriminate Hw ]. cbn in Hw. injection Hw as <-. left. reflexivity.
  - rewrite Hl in Hw.
    destruct (Mem.load Mint32 m bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr FloorList.SN_SURF)))); [ | discriminate Hw ].
    destruct (swalk P no m f nx) as [l'|] eqn:Hw'; [ | discriminate Hw ]. cbn in Hw. injection Hw as <-.
    right. exact (IH f l' Hw').
Qed.

(* the walk reads only the node pool's range of P *)
Lemma swalk_ext : forall P no m m',
  (forall ch z, Ptrofs.unsigned no <= z -> z + size_chunk ch <= Ptrofs.unsigned no + NP_SPAN -> Mem.load ch m' P z = Mem.load ch m P z) ->
  forall f v, swalk P no m' f v = swalk P no m f v.
Proof.
  intros P no m m' K. induction f as [| f IH]; intros v; [ reflexivity | ]. cbn [swalk].
  destruct v; try reflexivity.
  destruct (Pos.eqb b P) eqn:E; [ | reflexivity ].
  destruct (in_np no (Ptrofs.unsigned i)) eqn:N; [ | reflexivity ]. cbn [andb].
  apply Pos.eqb_eq in E. subst b. destruct (in_np_spec _ _ N) as (N1 & N2).
  pose proof (in_np_lim _ _ N) as Sm. pose proof (Ptrofs.unsigned_range i) as R.
  unfold FloorList.SN_SURF, FloorList.SN_NEXT.
  rewrite !uadd_small by (unfold SNODE_SZ in *; lia).
  rewrite !CM.load_eq, !K by (cbn [size_chunk]; unfold SNODE_SZ in N2; lia).
  destruct (Mem.load Mint32 m P (Ptrofs.unsigned i + 4)); [ | reflexivity ].
  destruct (Mem.load Mint32 m P (Ptrofs.unsigned i + 0)); [ | reflexivity ].
  rewrite IH. reflexivity.
Qed.

Definition ANGV : list Z := [35; 36; 37].   (* oAngleVelPitch / Yaw / Roll *)

Definition surf_obj_at (P : block) (so : ptrofs) (pool : block) (m : mem) (s : val) : Prop :=
  exists o, s = Vptr P o /\ in_sp so (Ptrofs.unsigned o) = true
    /\ (Mem.load Mint32 m P (Ptrofs.unsigned o + S_OBJ) = Some (Vint Int.zero)
        \/ exists k, 0 <= k < NSLOT
             /\ Mem.load Mint32 m P (Ptrofs.unsigned o + S_OBJ) = Some (slot_v pool k)
             /\ forall j, In j ANGV -> Mem.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * j) = Some (Vint Int.zero)).

(* P is the pools' block (both pointers, as spool_ok pins them; stated
   here too so the clause names the ranges it reads).
   2026-11-03: EVERY word a partition holds (any offset a Mint32 load
   reads), not only the cells 4 * j, j < PCELLS: find_floor's contract
   (FloorList.FL) names its list head by an arbitrary partition offset.
   The two forms agree on every reachable memory: a partition is the
   definer's 6144 bytes and no Clight run grows a block's permissions
   (part_cells below, checked at boot from Generic.MaxPerm). *)
Definition surf_obj_ok (ge : genv) (pool : block) (m : mem) : Prop :=
  exists P no so, Ple (Genv.genv_next ge) P
    /\ gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m
    /\ gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m
    /\ pool_lay no so
    /\ forall id bp z hd, In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
         Mem.load Mint32 m bp z = Some hd ->
         exists l, swalk P no m SFUEL hd = Some l /\ Forall (surf_obj_at P so pool m) l.

(* a partition word is one of its 1536 cells: what the boot witness's
   memories satisfy (a partition is 6144 bytes, StartTerrain.part_bound,
   and Max permissions never grow, Generic.MaxPerm) *)
Definition part_cells (ge : genv) (m : mem) : Prop :=
  forall id bp z hd, In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.load Mint32 m bp z = Some hd -> 0 <= z < 4 * Z.of_nat PCELLS.

(* the globals the clause reads *)
Definition surf_gids : list ident :=
  surface_load._sSurfacePool :: surface_load._sSurfaceNodePool :: FloorList.part_ids.

(* THE KEEP: the clause reads its globals, the two pools' ranges of P and
   the listed slots' angle velocities -- nothing else *)
Lemma surf_obj_ok_ext : forall (ge : genv) pool m m',
  (forall id b, In id surf_gids -> Genv.find_symbol ge id = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall P no so, Ple (Genv.genv_next ge) P ->
     gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
     gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
     forall ch z, pool_rng no so ch z ->
     Mem.load ch m' P z = Mem.load ch m P z) ->
  (forall k j, 0 <= k < NSLOT -> In j ANGV ->
     Mem.load Mint32 m' pool (k * OSZ + RAW_OFF + 4 * j) = Mem.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * j)) ->
  surf_obj_ok ge pool m -> surf_obj_ok ge pool m'.
Proof.
  intros ge pool m m' KG KP KA (P & no & so & HP & G1 & G2 & LY & W).
  assert (Kc : forall id ch v, In id surf_gids -> gcell ge id ch v m -> gcell ge id ch v m').
  { intros id ch v Hin (b & Hs & L). exists b. rewrite (KG id b Hin Hs). exact (conj Hs L). }
  pose proof (KP P no so HP G1 G2) as KR.
  exists P, no, so. split; [ exact HP | split; [ apply Kc; [ cbn; auto | exact G1 ] | split; [ apply Kc; [ cbn; auto | exact G2 ] | split; [ exact LY | ] ] ] ].
  intros id bp z hd Hin Hs L.
  rewrite (KG id bp ltac:(cbn [surf_gids]; right; right; exact Hin) Hs) in L.
  destruct (W id bp z hd Hin Hs L) as (l & Hw & F).
  exists l. rewrite (swalk_ext P no m m' (fun ch z H1 H2 => KR ch z (or_introl (conj H1 H2)))). split; [ exact Hw | ].
  refine (Forall_impl _ _ F). intros s (o & -> & N & H).
  exists o. split; [ reflexivity | split; [ exact N | ] ].
  destruct (in_sp_spec _ _ N) as (N1 & N2).
  rewrite (KR Mint32 (Ptrofs.unsigned o + S_OBJ)) by (right; cbn [size_chunk]; unfold S_OBJ, SURF_SZ in *; lia).
  destruct H as [H | (k & Hk & Lk & A)]; [ left; exact H | right ].
  exists k. split; [ exact Hk | split; [ exact Lk | ] ]. intros j' Hj'. rewrite (KA k j' Hk Hj'). exact (A j' Hj').
Qed.

(* the placed collision objects (WMotRLevel's macro list) *)
Definition placed (b : ident) : list (Z * Z * Z) :=
  map (fun o => (m_x o, m_y o, m_z o)) (filter (fun o => Pos.eqb (bhv_of o) b) wmotr_macro_objs).
Definition box_xyz : list (Z * Z * Z) := placed macro_special_objects._bhvExclamationBox.
Definition N_BOX : Z := Z.of_nat (List.length box_xyz).
Definition N_LID : Z := Z.of_nat (List.length (placed macro_special_objects._bhvCannonClosed)).
Lemma coll_counts : (N_BOX, N_LID) = (7, 2).
Proof. vm_compute. reflexivity. Qed.

Definition is_bhv_b (ge : genv) (pool : block) (m : mem) (id : ident) (k : Z) : bool :=
  match Genv.find_symbol ge id, ld32 m pool (k * OSZ + O_BHV) with
  | Some b, Some v => veqb v (Vptr b Ptrofs.zero)
  | _, _ => false
  end.

(* No box POSITION pin (2026-11-14): a hit box moves (bhv_exclamation_box_loop
   act 3: oVelY, oForwardVel) and act 2 resets only oPosY, so "a box sits at
   a level-data box position" is false in the real game.  The clause's only
   reader was the lid ghost's "not a box", needed only to re-prove it. *)
Definition coll_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  Z.of_nat (List.length (filter (is_bhv_b ge pool m macro_special_objects._bhvExclamationBox) (concat rs))) <= N_BOX
  /\ Z.of_nat (List.length (filter (is_bhv_b ge pool m macro_special_objects._bhvCannonClosed) (concat rs))) <= N_LID.

(* THE FRAME-BOUNDARY COUNTER FACT (not in ow_core: see 3b).  In a frame
   without time stop, clear_dynamic_surfaces resets both counters to the
   static counts and each collision object then loads its mesh at most
   once.  In a time-stop frame (TIME_STOP_ACTIVE at the clear) the clear
   does NOT reset, and load_object_collision_model loads nothing either
   (the same gate; CollisionCensus.gates_value), and no terrain script
   writes gTimeStopState (CollisionCensus.terrain_value), so the counters
   keep the previous frame's values (FOUND 2026-11-02: this comment said
   the clear always resets).  The bound:
   DS = the placed collision objects' triangles (7 boxes x 12 + 2 lids x 2);
   DN = 4 DS: a dynamic triangle spans at most 2 x 2 cells, since its x / z
   extent is at most 2 * scale * |vertex| + 2 <= 802 < 924 (mesh_radius;
   lower_cell_index / upper_cell_index widen by 50 on each side,
   surface_load.c:194-250, so an extent under 924 meets at most 2 cells) *)
Definition mesh_tris (o : mobj) : Z :=
  match collision_of (bhv_of o) with Some (mesh, _) => Z.of_nat (List.length (parse mesh)) | None => 0 end.
Definition DS : Z := fold_right Z.add 0 (map mesh_tris wmotr_macro_objs).
Definition DN : Z := 4 * DS.

Definition vnorm2 (v : vtx) : Z := let '(x, y, z) := v in x * x + y * y + z * z.
Lemma mesh_radius : forallb (fun o => match collision_of (bhv_of o) with
    | Some (mesh, s) => forallb (fun t => (s * s * vnorm2 (t_v1 t) <=? 400 * 400)
                                          && (s * s * vnorm2 (t_v2 t) <=? 400 * 400)
                                          && (s * s * vnorm2 (t_v3 t) <=? 400 * 400)) (parse mesh)
    | None => true end) wmotr_macro_objs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ctr_fits : (DS, DN) = (88, 352) /\ NS + DS <= SP_CAP /\ NN + DN <= NP_CAP.
Proof. vm_compute. repeat split; try reflexivity; discriminate. Qed.

Definition ctr_ok (ge : genv) (m : mem) : Prop :=
  exists a n, gcell ge surface_load._gSurfacesAllocated Mint32 (Vint a) m
    /\ NS <= Int.signed a <= NS + DS
    /\ gcell ge surface_load._gSurfaceNodesAllocated Mint32 (Vint n) m
    /\ NN <= Int.signed n <= NN + DN.

(* ---------------------------------------------------------------------- *)
(* 3c. THE SURFACE BUDGET (2026-11-02; the census: CollisionCensus).       *)
(*   A slot's dynamic surfaces per step, by the script it RUNS (the block  *)
(*   its curBhvCommand points into, not its behavior field): the box      *)
(*   script 12 (its mesh's triangles), the lid script 2, any other 0 (no  *)
(*   other reached script reaches load_object_collision_model:           *)
(*   CollisionCensus.loaders_value); 0 in a time stop (the loader's gate, *)
(*   gates_value).  CTR_S: NS <= gSurfacesAllocated <= NS + DS.  TER: a   *)
(*   slot with dynamic surfaces is in list 9; lists 9 and 11 run only the *)
(*   box, lid and bhvCoinFormation scripts (terrain_value: the reached    *)
(*   scripts that BEGIN in 9 or 11); list 9's budgets sum to at most DS;  *)
(*   a box / lid slot past LOAD_COLLISION_DATA has its mesh in            *)
(*   collisionData (coll_set); both meshes hold their initializers (the arrays are writable   *)
(*   globals, wmotr_level_data, so this is pinned, not assumed).          *)
(*   NOT here: the node counter.  FOUND 2026-11-02: a per-step node bound *)
(*   (4 per triangle) is false over states whose box / lid transform      *)
(*   (header.gfx.throwMatrix, the lid's scale, offsets < 96) is not        *)
(*   pinned; it stays a frame-boundary check (ctr_ok) and an open item.   *)
(* ---------------------------------------------------------------------- *)
Definition O_COLL : Z := 536.     (* collisionData *)
Lemma coll_pinned : fo object_helpers._Object object_helpers._collisionData = Some O_COLL.
Proof. vm_compute. reflexivity. Qed.

Definition BOXS : ident := behavior_data._bhvExclamationBox.
Definition LIDS : ident := behavior_data._bhvCannonClosed.
Definition COINF : ident := behavior_data._bhvCoinFormation.
(* the pole and the cannon base (2026-11-09, pin_ok) *)
Definition POLES : ident := behavior_data._bhvPoleGrabbing.
Definition CANS : ident := behavior_data._bhvCannon.
(* the one script that sets INTERACT_TEXT: the buddy who opens the cannon *)
Definition TEXTS : ident := behavior_data._bhvBobombBuddyOpensCannon.
Definition BOXM : ident := wmotr_level_data._exclamation_box_outline_seg8_collision_08025F78.
Definition LIDM : ident := wmotr_level_data._cannon_lid_seg8_collision_08004950.
Definition D_BOX : Z := 12.
Definition D_LID : Z := 2.

(* the meshes' triangle counts (the parse DS is the sum of) *)
Lemma mesh_tris_pinned :
  (Z.of_nat (List.length (parse (shorts box_init))), Z.of_nat (List.length (parse (shorts lid_init))))
  = (D_BOX, D_LID).
Proof. vm_compute. reflexivity. Qed.

Definition sym_is (ge : genv) (id : ident) (b : block) : bool :=
  match Genv.find_symbol ge id with Some b' => Pos.eqb b b' | None => false end.

(* slot k runs the script id *)
Definition runs (ge : genv) (pool : block) (m : mem) (k : Z) (id : ident) : bool :=
  match ld32 m pool (k * OSZ + O_CMD) with Some (Vptr b _) => sym_is ge id b | _ => false end.

(* PINS (2026-11-09, the INV_k repair of GOAL 2's objects step).  A slot's
   interact type ties it to its script, and the slots whose first update
   sets a pinned type carry, from their spawn, the facts that update needs:
   T  an INTERACT_POLE slot runs bhvPoleGrabbing, an INTERACT_CANNON_BASE
      slot runs bhvCannon (in the game the only writers of those two values
      are those scripts' SET_INT(oInteractType) words);
   C  a bhvCannon slot whose type is not yet CANNON_BASE sits at a level-data
      cannon entry (spawned at its lid: WMotRWorld.cannon_xz_ok), so word 5's
      SET_INT(oInteractType, CANNON_BASE) lands in kind_ok;
   P  a bhvPoleGrabbing slot sits at a level-data pole entry with
      hitboxDownOffset 0 and oBehParams whose second byte is a tenth of the
      pole's height (the level script's OBJECT words), so bhv_pole_init's
      hitboxHeight = 10 * bparam2 lands in kind_ok.
   Checked on the boot witness and after its first objects phase (ow_chk). *)
Definition O_BPARAMS : Z := RAW_OFF + 4 * 64.   (* oBehParams, 0x188 *)

Definition pole_pin (m : mem) (pool : block) (o : Z) : Prop :=
  exists x z base top p, In (x, z, base, top) wmotr_pole_xz_list
    /\ Mem.load Mfloat32 m pool (o + O_POSX) = Some (f32z x)
    /\ Mem.load Mfloat32 m pool (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m pool (o + O_POSZ) = Some (f32z z)
    /\ Mem.load Mfloat32 m pool (o + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
    /\ Mem.load Mint32 m pool (o + O_BPARAMS) = Some (Vint p)
    /\ Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10 = top - base.

(* D (2026-11-09, the cannon repair of INV_k): a bhvCannon slot is, at a
   frame boundary, either not yet updated -- its command pointer at word 0
   and oPosY its lid's y (cannon_door.inc.c: bhv_cannon_closed_init copies
   the lid's home, the macro object's y) -- or past word 6 (in the game, at
   its loop, word 12: the first update runs words 0..14 without a BREAK
   before END_LOOP). *)
Definition cannon_lids : list Z :=
  map m_y (filter (fun o => Pos.eqb (bhv_of o) macro_special_objects._bhvCannonClosed) wmotr_macro_objs).

Definition can_pin (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall b o, Genv.find_symbol ge CANS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
    (Ptrofs.unsigned o = 0
     /\ exists y, In y cannon_lids /\ Mem.load Mfloat32 m pool (k * OSZ + O_POSY) = Some (f32z y))
    \/ 28 <= Ptrofs.unsigned o.

Lemma can_pin_eq : forall ge pool m m' k,
  ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD) ->
  Mem.load Mfloat32 m' pool (k * OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OSZ + O_POSY) ->
  can_pin ge pool m k -> can_pin ge pool m' k.
Proof.
  intros ge pool m m' k E1 E2 D b o Hb L. rewrite E1 in L. rewrite E2. exact (D b o Hb L).
Qed.

(* THE CANNON TRAJECTORY (2026-11-09, the native_res repair; docs/TRUST.md
   row 0.7).  bhv_cannon_base_loop (cannon.inc.c, through
   sOpenedCannonActions) moves the base as a function of (oAction, oTimer):
   act 0 at timer 0 resets oPos := oHome; act 4 adds 5 to oPosY at timers
   0..68 and jitters x / z ((oTimer / 2 & 1) - 0.5) * 2, at 68 once more * 4
   and goes to act 6; act 6 jitters * 4.0f at timers 0..3, goes to act 5 at
   26; act 5 goes to act 1 at 25; act 1 waits (Mario's A press in
   act_in_cannon stores oAction = 2); act 2 goes to act 3; act 3 goes to
   act 0 at 4.  cur_obj_update resets oTimer to 0 (and oPrevAction :=
   oAction) when oAction <> oPrevAction, before and after the script, and
   increments oTimer below 0x3FFFFFFF after it.  So at a frame boundary the
   tuple (oAction, oPrevAction, oTimer, d, k) with oPos = oHome + (d, 5k, d)
   is one traj_b admits, and oHome is its lid's macro position - (0, 340,
   0) (bhv_cannon_closed_init spawns the base at the lid's home; ADD_FLOAT,
   SET_HOME).  The tuple set is closed under the native followed by the
   timer step, under the pre-script reset and under Mario's store
   (1, 1, t) -> (2, 1, t): no A-freedom is used.  Keyed by the VM offset:
     byte 0   (not yet updated; allocate_object zeroed rawData): A = P = t
              = 0, oPos = the lid's macro position (can0);
     byte 28  (word 7: only the RE-ANCHORED ghost after ADD_FLOAT):
              A = P = t = 0, oPos = lid - (0, 340, 0) (can7);
     byte >= 32, not 56 (word 8 on; the ghost after SET_HOME, the loop):
              the trajectory, oHome pinned (can8);
     byte 56  (word 14, END_LOOP): never (no update ends before END_LOOP,
              which BREAKs back to word 12). *)
Definition O_TIMER : Z := RAW_OFF + 4 * 51.      (* oTimer, 0x154 *)
Definition O_PREVACT : Z := RAW_OFF + 4 * 65.    (* oPrevAction, 0x18C *)
Definition O_HOMEX : Z := RAW_OFF + 4 * 55.      (* oHomeX, 0x164 *)
Definition O_HOMEY : Z := RAW_OFF + 4 * 56.      (* oHomeY, 0x168 *)
Definition O_HOMEZ : Z := RAW_OFF + 4 * 57.      (* oHomeZ, 0x16C *)

Definition cannon_lid_xyz : list (Z * Z * Z) :=
  map (fun o => (m_x o, m_y o, m_z o))
      (filter (fun o => Pos.eqb (bhv_of o) macro_special_objects._bhvCannonClosed) wmotr_macro_objs).

Definition TCAP : Z := 1073741823.
Definition jd4 (t : Z) : Z :=
  if t mod 4 =? 1 then -1 else if t mod 4 =? 2 then -2 else if t mod 4 =? 3 then -1 else 0.
Definition jd6 (t : Z) : Z :=
  if t =? 1 then -5 else if t =? 2 then -7 else if t =? 3 then -5 else -3.

Definition traj_b (a p t d k : Z) : bool :=
  (0 <=? t) && (t <=? TCAP) &&
  (   ((a =? 0) && (p =? 0) && (((d =? 0) && (k =? 0)) || ((t =? 0) && (d =? -3) && (k =? 69))))
   || ((a =? 4) && (p =? 4) && (t <=? 68) && (d =? jd4 t) && (k =? t))
   || ((a =? 6) && (p =? 6) && (t <=? 26) && (d =? jd6 t) && (k =? 69))
   || ((a =? 5) && (p =? 5) && (t <=? 25) && (d =? -3) && (k =? 69))
   || ((a =? 1) && (p =? 1) && (d =? -3) && (k =? 69))
   || ((a =? 2) && ((p =? 1) || ((p =? 2) && (t =? 0))) && (d =? -3) && (k =? 69))
   || ((a =? 3) && (p =? 3) && (t <=? 4) && (d =? -3) && (k =? 69))).

Definition can_apt (m : mem) (pool : block) (o : Z) (a p t : int) : Prop :=
  Mem.load Mint32 m pool (o + O_ACTION) = Some (Vint a)
  /\ Mem.load Mint32 m pool (o + O_PREVACT) = Some (Vint p)
  /\ Mem.load Mint32 m pool (o + O_TIMER) = Some (Vint t).

Definition can_pos (m : mem) (pool : block) (o x y z : Z) : Prop :=
  Mem.load Mfloat32 m pool (o + O_POSX) = Some (f32z x)
  /\ Mem.load Mfloat32 m pool (o + O_POSY) = Some (f32z y)
  /\ Mem.load Mfloat32 m pool (o + O_POSZ) = Some (f32z z).

Definition can_home (m : mem) (pool : block) (o x y z : Z) : Prop :=
  Mem.load Mfloat32 m pool (o + O_HOMEX) = Some (f32z x)
  /\ Mem.load Mfloat32 m pool (o + O_HOMEY) = Some (f32z y)
  /\ Mem.load Mfloat32 m pool (o + O_HOMEZ) = Some (f32z z).

Definition can0 (m : mem) (pool : block) (o : Z) : Prop :=
  exists x y z, In (x, y, z) cannon_lid_xyz /\ can_pos m pool o x y z
    /\ can_apt m pool o Int.zero Int.zero Int.zero.

(* word 7: past ADD_FLOAT, dropped to lid - 340 (the ghost is re-anchored
   there in ONE step, drop and command cell together: ObjAnchor) *)
Definition can7 (m : mem) (pool : block) (o : Z) : Prop :=
  exists x y z, In (x, y, z) cannon_lid_xyz /\ can_pos m pool o x (y - CANNON_DROP) z
    /\ can_apt m pool o Int.zero Int.zero Int.zero.

Definition can8 (m : mem) (pool : block) (o : Z) : Prop :=
  exists x y z d kk a p t, In (x, y, z) cannon_lid_xyz
    /\ can_home m pool o x (y - CANNON_DROP) z
    /\ can_pos m pool o (x + d) (y - CANNON_DROP + CANNON_RISE * kk) (z + d)
    /\ can_apt m pool o a p t
    /\ traj_b (Int.signed a) (Int.signed p) (Int.signed t) d kk = true.

(* the clause class of a command-pointer offset *)
Definition ccls (o : Z) : Z :=
  if o =? 0 then 0 else if o =? 28 then 1 else if (32 <=? o) && negb (o =? 56) then 2 else 3.

Definition can_cl (c : Z) (m : mem) (pool : block) (o : Z) : Prop :=
  if c =? 0 then can0 m pool o else if c =? 1 then can7 m pool o else if c =? 2 then can8 m pool o else False.

Definition can_traj (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall b o, Genv.find_symbol ge CANS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
    can_cl (ccls (Ptrofs.unsigned o)) m pool (k * OSZ).

(* the cells can_traj reads besides the command pointer *)
Definition traj_offs : list Z :=
  [O_POSX; O_POSY; O_POSZ; O_ACTION; O_PREVACT; O_TIMER; O_HOMEX; O_HOMEY; O_HOMEZ].

Lemma can_cl_eq : forall c m m' pool o,
  (forall ch off, In off traj_offs -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (o + off) = Mem.load ch m pool (o + off)) ->
  can_cl c m pool o -> can_cl c m' pool o.
Proof.
  intros c m m' pool o L.
  assert (Lx := L Mfloat32 O_POSX ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Ly := L Mfloat32 O_POSY ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Lz := L Mfloat32 O_POSZ ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (La := L Mint32 O_ACTION ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Lp := L Mint32 O_PREVACT ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Lt := L Mint32 O_TIMER ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Hx := L Mfloat32 O_HOMEX ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Hy := L Mfloat32 O_HOMEY ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  assert (Hz := L Mfloat32 O_HOMEZ ltac:(unfold traj_offs; cbn [In]; tauto) ltac:(tauto)).
  unfold can_cl, can0, can7, can8, can_pos, can_apt, can_home.
  rewrite Lx, Ly, Lz, La, Lp, Lt, Hx, Hy, Hz. exact (fun H => H).
Qed.

(* moved command pointer, same clause class *)
Lemma can_traj_mv : forall (ge : genv) pool m m' k,
  (forall ch off, In off traj_offs -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) ->
  (forall b o', Genv.find_symbol ge CANS = Some b -> ld32 m' pool (k * OSZ + O_CMD) = Some (Vptr b o') ->
     exists o, ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) /\ ccls (Ptrofs.unsigned o) = ccls (Ptrofs.unsigned o')) ->
  can_traj ge pool m k -> can_traj ge pool m' k.
Proof.
  intros ge pool m m' k L Ck D b o' Hb L'. destruct (Ck b o' Hb L') as (o & Lo & Eo).
  rewrite <- Eo. exact (can_cl_eq _ m m' pool _ L (D b o Hb Lo)).
Qed.

Lemma can_traj_eq : forall (ge : genv) pool m m' k,
  (forall ch off, In off traj_offs -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) ->
  ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD) ->
  can_traj ge pool m k -> can_traj ge pool m' k.
Proof.
  intros ge pool m m' k L C. apply (can_traj_mv ge pool m m' k L).
  intros b o' Hb L'. exists o'. rewrite <- C. exact (conj L' eq_refl).
Qed.

(* THE SLOT TABLE (2026-11-13, the native_res sweep's repair shape; docs/
   TRUST.md row 0.7).  One table of per-script field pins: a row names a
   script, the cells it reads, and a boolean check over the command offset
   and the loaded cells.  tab_at IS its checker (row_b), so the boot check
   (ow_chk) is the clause itself.  Keyed by the SCRIPT a slot runs (the
   command pointer's block), as native_res's sites are, not by oBehavior.
   A FLAT row (tab_flat: the check ignores the command offset) whose cells
   are off the VM cells, oPosY and the home is kept by every obj_w keeper
   through the one lemma tab_at_scr; a new flat row costs its entry here,
   in tab_scripts / tab_cells, and a class bit in ObjFamily.clsw.
   Row 1, bhvHiddenRedCoinStar: oAction = 0 and oHiddenStarTriggerCounter
   < 8.  bhv_hidden_red_coin_star_loop at oAction 1 spawns a
   bhvStarSpawnCoordinates (red_ok forbids it); it leaves action 0 only at
   counter = 8.  red_ok's own counter bound is keyed by oBehavior, which no
   clause ties to the script, so the row restates it by script.
   Row 2 (2026-11-14), bhvExclamationBox: oBehParams2ndByte (the contents
   id) is 0 or 7, the ids of WMotR's boxes (BoxCensus.box_ids: six wing-cap
   boxes and the 1-up box).  exclamation_box_spawn_contents walks
   sExclamationBoxContents by this id; another id spawns another object
   (or, unlisted, none).  No live script command writes the field (ObjStep.
   set47_dead: only bhvSpawnedStar's word 2 does). *)
Record trow : Type := {
  tr_s : ident;
  tr_cells : list (memory_chunk * Z);
  tr_chk : Z -> list (option val) -> bool
}.

Definition HSTARS : ident := behavior_data._bhvHiddenRedCoinStar.

Definition hstar_chk (_ : Z) (vs : list (option val)) : bool :=
  match vs with
  | [Some (Vint a); Some (Vint c)] => Int.eq a Int.zero && (Int.signed c <? 8)
  | _ => false
  end.

Definition box_chk (_ : Z) (vs : list (option val)) : bool :=
  match vs with
  | [Some (Vint p)] => Int.eq p Int.zero || Int.eq p (Int.repr 7)
  | _ => false
  end.

(* Row 3 (2026-11-25), bhvCannonClosed (the cannon lid), NOT flat: keyed
   by the command offset.  At or before byte 16 (word 4, SET_HOME) the
   lid's position is one of cannon_lid_xyz (a lid's macro position: the
   level's spawn); past it, its HOME is.  bhv_cannon_closed_init (word 5,
   and again from the loop's opening action at timer 80) spawns the cannon
   base at oHome; the opening action moves oPos, never oHome.  The lid's
   first update runs words 0..12 in one frame, so between SET_HOME and
   that frame's end the slot is past word 4 while its frame-start ghost is
   at word 0: INV_k carries the home for that window (ObjInv.HLk).  A
   keeper that moves a lid's position, home or command offset keeps the row
   through lid_at (tab_at_scr's third premise). *)
Definition oveq (a : option val) (v : val) : bool := match a with Some u => veqb u v | None => false end.

Definition lid3 (a b c : option val) : bool :=
  existsb (fun t => match t with (x, y, z) => oveq a (f32z x) && oveq b (f32z y) && oveq c (f32z z) end)
    cannon_lid_xyz.

Definition LID_OFF : Z := 16.

Definition lid_chk (o : Z) (vs : list (option val)) : bool :=
  match vs with
  | [px; py; pz; hx; hy; hz] => if o <=? LID_OFF then lid3 px py pz else lid3 hx hy hz
  | _ => false
  end.

Definition lid_cells : list (memory_chunk * Z) :=
  [(Mfloat32, O_POSX); (Mfloat32, O_POSY); (Mfloat32, O_POSZ);
   (Mfloat32, O_HOMEX); (Mfloat32, O_HOMEY); (Mfloat32, O_HOMEZ)].

Definition LID_ROW : trow := {| tr_s := LIDS; tr_cells := lid_cells; tr_chk := lid_chk |}.

(* Row 4 (2026-11-25, C2), bhvMario, FLAT: Mario's OBJECT height.  The
   slot running bhvMario holds at oPosY (offset 164) a finite binary32 in
   [-11000, 2796]: the bounds Phi (HeightInvariant.InRange / budget_ok)
   puts on Mario's STATE pos[1], in the same form (a Vsingle, finite; a
   non-float or NaN cell fails).  Object natives read gMarioObject's
   oPosY (distance checks, the collision stage); with it unbounded a
   phantom state put Mario's object at red coin #2 (y = 3140).  THE
   KEEPING CODE: copy_mario_state_to_object (object_list_processor.c,
   called by bhv_mario_update, bhvMario word 9), which stores
   gCurrentObject->oPosY := gMarioStates[0].pos[1] -- kept there given
   Phi's bound on pos[1] after Mario's step, an obligation inside
   BhvStep.native_res at bhvMario word 9 (OPEN, like every native_res
   site of a special script).  No other live code stores the cell (see
   docs/TRUST.md row 0.7, C2); every proved keeper keeps it as a cell
   it does not write (tab_at_scr, the pin cells). *)
Definition MARIOS : ident := behavior_data._bhvMario.
Definition MY_HI : float32 := Float32.of_int (Int.repr 2796).
Definition MY_LO : float32 := Float32.of_int (Int.repr (-11000)).

(* Row 4, second half (2026-11-30, C9 = CONTACT step (v)): Mario's
   object's HITBOX.  hitboxDownOffset (offset 520) is +0 and hitboxHeight
   (offset 508) is 100.0f or 160.0f, bit for bit.  THE WRITERS in the
   generated Clight (every store to the two fields): mario.c
   mario_update_hitbox_and_cap_model stores m->marioObj->hitboxHeight :=
   of_bits 0x42C80000 (100.0f, ACT_FLAG_SHORT_HITBOX) or of_bits
   0x43200000 (160.0f) -- inside bhv_mario_update, bhvMario word 9, the
   OPEN native_res site that also keeps oPosY; allocate_object stores
   100.0f / +0 (a fresh slot, not Mario's live one); the script commands
   SET_HITBOX / SET_HITBOX_WITH_OFFSET and every behavior native
   (bhv_pole_init, the warps, flamethrower, beta anchor, ddd pole,
   cur_obj_set_hitbox_radius_and_height, obj_set_hitbox(o, ..)) store into
   gCurrentObject / its o only, so at Mario's slot only bhvMario's own
   pre-loop SET_HITBOX(37, 160) could: it stores 160.0f, and no bhvMario
   state is SET_HITBOX_WITH_OFFSET (NativeSweep.mario_hb_cmds).
   hitboxDownOffset has no writer at a live bhvMario slot.  Read by detect_object_hitbox_overlap (the collision
   pass): WMotRWorld.mario_hb, PoleContact's premise, follows (mario_hb_at,
   at the end of the file). *)
Definition MH_100 : float32 := Float32.of_bits (Int.repr 1120403456).
Definition MH_160 : float32 := Float32.of_bits (Int.repr 1126170624).

Definition my_chk (_ : Z) (vs : list (option val)) : bool :=
  match vs with
  | [Some (Vsingle f); d; h] =>
      Binary.is_finite 24 128 f && Float32.cmp Cle f MY_HI && Float32.cmp Cle MY_LO f
      && oveq d (Vsingle Float32.zero) && (oveq h (Vsingle MH_100) || oveq h (Vsingle MH_160))
  | _ => false
  end.

Definition my_cells : list (memory_chunk * Z) :=
  [(Mfloat32, O_POSY); (Mfloat32, HITBOX_DOWN_OFF); (Mfloat32, HITBOX_H_OFF)].

(* C3 (2026-11-29): the red coin's script; obj_w's ow_coin2 reads a slot
   running it (and its parent running HSTARS), so it is a class bit too *)
Definition REDS : ident := behavior_data._bhvRedCoin.

(* Row 5 (2026-12-24), bhvRedCoin, FLAT: hitboxDownOffset (520) is +0.
   Writers: allocate_object (+0) and obj_set_hitbox from sRedCoinHitbox
   (obj_behaviors.v, downOffset 0), inside bhv_red_coin_loop (word 10, an
   open native_res site).  Read by the collision pass: with it, contact
   puts no coin at y = 3140 on Mario's collided list (mc2_ok). *)
Definition red_chk (_ : Z) (vs : list (option val)) : bool :=
  match vs with [d] => oveq d (Vsingle Float32.zero) | _ => false end.

Definition slot_tab : list trow :=
  [ {| tr_s := HSTARS; tr_cells := [(Mint32, O_ACTION); (Mint32, O_HSCOUNT)]; tr_chk := hstar_chk |};
    {| tr_s := BOXS; tr_cells := [(Mint32, O_BP2)]; tr_chk := box_chk |};
    LID_ROW;
    {| tr_s := MARIOS; tr_cells := my_cells; tr_chk := my_chk |};
    {| tr_s := REDS; tr_cells := [(Mfloat32, HITBOX_DOWN_OFF)]; tr_chk := red_chk |} ].

(* the FLAT rows' scripts and cells (rows 1, 2, 4, 5); each has a class bit
   (ObjFamily.clsw), so a VM step keeps "runs" (ObjVmSwap.runs_k0t) *)
Definition tab_scripts : list ident := [HSTARS; BOXS; MARIOS; REDS].
Definition tab_cells : list (memory_chunk * Z) :=
  [(Mint32, O_ACTION); (Mint32, O_HSCOUNT); (Mint32, O_BP2); (Mfloat32, O_POSY);
   (Mfloat32, HITBOX_DOWN_OFF); (Mfloat32, HITBOX_H_OFF)].

(* a row is the lid's, or flat: its script and cells listed, its check
   ignoring the command offset *)
Lemma tab_rows : forall r, In r slot_tab -> r = LID_ROW \/
  (In (tr_s r) tab_scripts /\ (forall c, In c (tr_cells r) -> In c tab_cells)
   /\ forall o o' vs, tr_chk r o vs = tr_chk r o' vs).
Proof.
  intros r Hr. unfold slot_tab in Hr. destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]].
  - right. split; [ left; reflexivity | split; [ | reflexivity ] ].
    intros c [<- | [<- | []]]; [ left; reflexivity | right; left; reflexivity ].
  - right. split; [ right; left; reflexivity | split; [ | reflexivity ] ].
    intros c [<- | []]. right; right; left; reflexivity.
  - left. reflexivity.
  - right. split; [ right; right; left; reflexivity | split; [ | reflexivity ] ].
    intros c Hc. unfold my_cells in Hc. unfold tab_cells. cbn [In] in Hc |- *.
    destruct Hc as [<- | [<- | [<- | []]]]; repeat (first [ left; reflexivity | right ]).
  - right. split; [ right; right; right; left; reflexivity | split; [ | reflexivity ] ].
    intros c [<- | []]. do 4 right; left; reflexivity.
Qed.

Definition rd_cells (m : mem) (pool : block) (o : Z) (cs : list (memory_chunk * Z)) : list (option val) :=
  map (fun c => CM.load (fst c) m pool (o + snd c)) cs.

Definition row_b (ge : genv) (pool : block) (m : mem) (k : Z) (r : trow) : bool :=
  match Genv.find_symbol ge (tr_s r), ld32 m pool (k * OSZ + O_CMD) with
  | Some b, Some (Vptr b' o) =>
      negb (Pos.eqb b' b) || tr_chk r (Ptrofs.unsigned o) (rd_cells m pool (k * OSZ) (tr_cells r))
  | _, _ => true
  end.

Definition tab_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forallb (row_b ge pool m k) slot_tab = true.

(* what a row says, unfolded: a slot running the row's script passes its check *)
Lemma tab_at_row : forall ge pool m k r b o, tab_at ge pool m k -> In r slot_tab ->
  Genv.find_symbol ge (tr_s r) = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  tr_chk r (Ptrofs.unsigned o) (rd_cells m pool (k * OSZ) (tr_cells r)) = true.
Proof.
  intros ge pool m k r b o H Hr Hs L. unfold tab_at in H. rewrite forallb_forall in H.
  specialize (H r Hr). unfold row_b in H. rewrite Hs, L, Pos.eqb_refl in H. exact H.
Qed.

Lemma hstar_at : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge HSTARS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  Mem.load Mint32 m pool (k * OSZ + O_ACTION) = Some (Vint Int.zero)
  /\ exists c, Mem.load Mint32 m pool (k * OSZ + O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8.
Proof.
  intros ge pool m k b o H Hs L.
  pose proof (tab_at_row ge pool m k _ b o H (or_introl eq_refl) Hs L) as C.
  cbn [tr_chk tr_cells rd_cells map fst snd hstar_chk] in C. rewrite !CM.load_eq in C.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_ACTION)) as [[| a | | | |] |]; try discriminate C.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_HSCOUNT)) as [[| c | | | |] |]; try discriminate C.
  apply andb_prop in C as [C1 C2]. pose proof (Int.eq_spec a Int.zero) as E. rewrite C1 in E. subst a.
  split; [ reflexivity | exists c; split; [ reflexivity | apply Z.ltb_lt; exact C2 ] ].
Qed.

(* row 2, unfolded: a slot running the box script holds contents id 0 or 7 *)
Lemma box_at : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge BOXS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  exists p, Mem.load Mint32 m pool (k * OSZ + O_BP2) = Some (Vint p) /\ (p = Int.zero \/ p = Int.repr 7).
Proof.
  intros ge pool m k b o H Hs L.
  pose proof (tab_at_row ge pool m k _ b o H (or_intror (or_introl eq_refl)) Hs L) as C.
  cbn [tr_chk tr_cells rd_cells map fst snd box_chk] in C. rewrite !CM.load_eq in C.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_BP2)) as [[| p | | | |] |]; try discriminate C.
  exists p. split; [ reflexivity | ]. apply orb_prop in C as [C | C]; [ left | right ].
  - pose proof (Int.eq_spec p Int.zero) as E. rewrite C in E. exact E.
  - pose proof (Int.eq_spec p (Int.repr 7)) as E. rewrite C in E. exact E.
Qed.

(* row 4, unfolded: a slot running bhvMario holds a finite f32 oPosY with
   MY_LO <= y <= MY_HI (as reals: mario_y_real, at the end of the file) *)
Lemma mario_y_at : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge MARIOS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  exists f, Mem.load Mfloat32 m pool (k * OSZ + O_POSY) = Some (Vsingle f)
    /\ Binary.is_finite 24 128 f = true /\ Float32.cmp Cle f MY_HI = true /\ Float32.cmp Cle MY_LO f = true.
Proof.
  intros ge pool m k b o H Hs L.
  pose proof (tab_at_row ge pool m k _ b o H (or_intror (or_intror (or_intror (or_introl eq_refl)))) Hs L) as C.
  cbn [tr_chk tr_cells my_cells rd_cells map fst snd my_chk] in C. rewrite !CM.load_eq in C.
  destruct (Mem.load Mfloat32 m pool (k * OSZ + O_POSY)) as [[| | | | f |] |]; try discriminate C.
  apply andb_prop in C as [C _]. apply andb_prop in C as [C _].
  apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
  exists f. exact (conj eq_refl (conj C1 (conj C2 C3))).
Qed.

Lemma oveq_eq : forall a v, oveq a v = true -> a = Some v.
Proof.
  intros [u |] v H; [ | discriminate H ]. unfold oveq, veqb in H.
  destruct (Val.eq u v) as [-> | _]; [ reflexivity | discriminate H ].
Qed.

Lemma oveq_refl : forall v, oveq (Some v) v = true.
Proof. intros v. unfold oveq, veqb. destruct (Val.eq v v) as [_ | N]; [ reflexivity | exfalso; exact (N eq_refl) ]. Qed.

(* row 4's second half, unfolded: Mario's slot's hitboxDownOffset is +0
   and its hitboxHeight is 100.0f or 160.0f *)
Lemma mario_hbox_at : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge MARIOS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  Mem.load Mfloat32 m pool (k * OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
  /\ (Mem.load Mfloat32 m pool (k * OSZ + HITBOX_H_OFF) = Some (Vsingle MH_100)
      \/ Mem.load Mfloat32 m pool (k * OSZ + HITBOX_H_OFF) = Some (Vsingle MH_160)).
Proof.
  intros ge pool m k b o H Hs L.
  pose proof (tab_at_row ge pool m k _ b o H (or_intror (or_intror (or_intror (or_introl eq_refl)))) Hs L) as C.
  cbn [tr_chk tr_cells my_cells rd_cells map fst snd my_chk] in C. rewrite !CM.load_eq in C.
  destruct (Mem.load Mfloat32 m pool (k * OSZ + O_POSY)) as [[| | | | f |] |]; try discriminate C.
  apply andb_prop in C as [C Ch]. apply andb_prop in C as [_ Cd].
  split; [ exact (oveq_eq _ _ Cd) | ].
  apply orb_prop in Ch as [E | E]; [ left | right ]; exact (oveq_eq _ _ E).
Qed.

(* ROW 3, the lid: its own clause, and its keepers *)
Definition lid_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop := row_b ge pool m k LID_ROW = true.

Definition lid_pos (m : mem) (pool : block) (o : Z) : Prop :=
  exists x y z, In (x, y, z) cannon_lid_xyz /\ can_pos m pool o x y z.
Definition lid_home (m : mem) (pool : block) (o : Z) : Prop :=
  exists x y z, In (x, y, z) cannon_lid_xyz /\ can_home m pool o x y z.

Lemma tab_lid : forall (ge : genv) pool m k, tab_at ge pool m k -> lid_at ge pool m k.
Proof.
  intros ge pool m k H. unfold tab_at in H. rewrite forallb_forall in H. unfold lid_at.
  apply H. unfold slot_tab. right; right; left; reflexivity.
Qed.

Lemma lid3_iff : forall m pool o a b c,
  lid3 (CM.load Mfloat32 m pool (o + a)) (CM.load Mfloat32 m pool (o + b)) (CM.load Mfloat32 m pool (o + c)) = true
  <-> exists x y z, In (x, y, z) cannon_lid_xyz /\ Mem.load Mfloat32 m pool (o + a) = Some (f32z x)
        /\ Mem.load Mfloat32 m pool (o + b) = Some (f32z y) /\ Mem.load Mfloat32 m pool (o + c) = Some (f32z z).
Proof.
  intros m pool o a b c. unfold lid3. rewrite existsb_exists, !CM.load_eq. split.
  - intros (((x & y) & z) & Hin & E). apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    exists x, y, z. exact (conj Hin (conj (oveq_eq _ _ E1) (conj (oveq_eq _ _ E2) (oveq_eq _ _ E3)))).
  - intros (x & y & z & Hin & L1 & L2 & L3). exists (x, y, z). split; [ exact Hin | ].
    rewrite L1, L2, L3, !oveq_refl. reflexivity.
Qed.

Lemma lid_cells_rd : forall m pool o, rd_cells m pool o lid_cells =
  [CM.load Mfloat32 m pool (o + O_POSX); CM.load Mfloat32 m pool (o + O_POSY); CM.load Mfloat32 m pool (o + O_POSZ);
   CM.load Mfloat32 m pool (o + O_HOMEX); CM.load Mfloat32 m pool (o + O_HOMEY); CM.load Mfloat32 m pool (o + O_HOMEZ)].
Proof. reflexivity. Qed.

(* what the row says at a lid slot: by its command offset, pos or home *)
Lemma lid_at_off : forall (ge : genv) pool m k b o, lid_at ge pool m k ->
  Genv.find_symbol ge LIDS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  (Ptrofs.unsigned o <= LID_OFF -> lid_pos m pool (k * OSZ)) /\ (LID_OFF < Ptrofs.unsigned o -> lid_home m pool (k * OSZ)).
Proof.
  intros ge pool m k b o H Hs L. unfold lid_at, row_b in H.
  change (tr_s LID_ROW) with LIDS in H. change (tr_cells LID_ROW) with lid_cells in H.
  change (tr_chk LID_ROW) with lid_chk in H. rewrite Hs, L, Pos.eqb_refl, lid_cells_rd in H.
  cbn [negb orb lid_chk] in H. split; intros Ho.
  - rewrite (proj2 (Z.leb_le _ _) Ho) in H. apply lid3_iff in H as (x & y & z & Hin & L1 & L2 & L3).
    exists x, y, z. exact (conj Hin (conj L1 (conj L2 L3))).
  - rewrite (proj2 (Z.leb_gt _ _) Ho) in H. apply lid3_iff in H as (x & y & z & Hin & L1 & L2 & L3).
    exists x, y, z. exact (conj Hin (conj L1 (conj L2 L3))).
Qed.

(* ... and back: the clause from the pos / home by the offset *)
Lemma lid_at_mk : forall (ge : genv) pool m k,
  (forall b o, Genv.find_symbol ge LIDS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
     (Ptrofs.unsigned o <= LID_OFF -> lid_pos m pool (k * OSZ)) /\ (LID_OFF < Ptrofs.unsigned o -> lid_home m pool (k * OSZ))) ->
  lid_at ge pool m k.
Proof.
  intros ge pool m k H. unfold lid_at, row_b.
  change (tr_s LID_ROW) with LIDS. change (tr_cells LID_ROW) with lid_cells.
  change (tr_chk LID_ROW) with lid_chk. rewrite lid_cells_rd.
  destruct (Genv.find_symbol ge LIDS) as [b |] eqn:Hs; [ | reflexivity ].
  destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b' o] |] eqn:L; try reflexivity.
  destruct (Pos.eqb_spec b' b) as [-> | _]; [ cbn [negb orb lid_chk] | reflexivity ].
  destruct (H b o eq_refl eq_refl) as (H1 & H2).
  destruct (Z.leb_spec (Ptrofs.unsigned o) LID_OFF) as [Ho | Ho].
  - destruct (H1 Ho) as (x & y & z & Hin & L1 & L2 & L3). apply lid3_iff. exists x, y, z. exact (conj Hin (conj L1 (conj L2 L3))).
  - destruct (H2 Ho) as (x & y & z & Hin & L1 & L2 & L3). apply lid3_iff. exists x, y, z. exact (conj Hin (conj L1 (conj L2 L3))).
Qed.

(* a slot not running the lid script passes the row *)
Lemma lid_at_nr : forall (ge : genv) pool m k, runs ge pool m k LIDS = false -> lid_at ge pool m k.
Proof.
  intros ge pool m k R. apply lid_at_mk. intros b o Hs L. exfalso.
  unfold runs, sym_is in R. rewrite L, Hs, Pos.eqb_refl in R. discriminate R.
Qed.

(* the command cell and the six cells kept *)
Lemma lid_at_eq : forall (ge : genv) pool m m' k,
  ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD) ->
  (forall c, In c lid_cells -> Mem.load (fst c) m' pool (k * OSZ + snd c) = Mem.load (fst c) m pool (k * OSZ + snd c)) ->
  lid_at ge pool m k -> lid_at ge pool m' k.
Proof.
  intros ge pool m m' k C L H. unfold lid_at, row_b in *. rewrite C.
  assert (E : rd_cells m' pool (k * OSZ) (tr_cells LID_ROW) = rd_cells m pool (k * OSZ) (tr_cells LID_ROW)).
  { unfold rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. exact (L c Hc). }
  rewrite E. exact H.
Qed.

(* the command cell and the position kept, at a lid slot whose offset is
   at or before SET_HOME (the home is not read there) *)
Lemma lid_at_pos : forall (ge : genv) pool m m' k,
  ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD) ->
  (forall off, In off [O_POSX; O_POSY; O_POSZ] -> Mem.load Mfloat32 m' pool (k * OSZ + off) = Mem.load Mfloat32 m pool (k * OSZ + off)) ->
  (forall b o, Genv.find_symbol ge LIDS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) -> Ptrofs.unsigned o <= LID_OFF) ->
  lid_at ge pool m k -> lid_at ge pool m' k.
Proof.
  intros ge pool m m' k C L Lo H. apply lid_at_mk. intros b o Hs L'. rewrite C in L'.
  pose proof (Lo b o Hs L') as Ho. split; [ intros _ | intros Hg; exfalso; lia ].
  destruct (proj1 (lid_at_off ge pool m k b o H Hs L') Ho) as (x & y & z & Hin & L1 & L2 & L3).
  exists x, y, z. split; [ exact Hin | ]. unfold can_pos.
  rewrite (L O_POSX ltac:(left; reflexivity)), (L O_POSY ltac:(right; left; reflexivity)),
    (L O_POSZ ltac:(right; right; left; reflexivity)).
  exact (conj L1 (conj L2 L3)).
Qed.

(* THE KEEPER: the flat rows' cells and scripts' "runs" kept (the command
   pointer may move inside its script), and the lid row by its own keep *)
Lemma tab_at_scr : forall ge pool m m' k,
  (forall id, In id tab_scripts -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall c, In c tab_cells ->
     Mem.load (fst c) m' pool (k * OSZ + snd c) = Mem.load (fst c) m pool (k * OSZ + snd c)) ->
  (lid_at ge pool m k -> lid_at ge pool m' k) ->
  tab_at ge pool m k -> tab_at ge pool m' k.
Proof.
  intros ge pool m m' k R L LL H. unfold tab_at in *. rewrite forallb_forall in *. intros r Hr.
  specialize (H r Hr). destruct (tab_rows r Hr) as [-> | (Hsr & Hcr & Hfr)]; [ exact (LL H) | ].
  pose proof (R (tr_s r) Hsr) as Rr.
  assert (Ec : rd_cells m' pool (k * OSZ) (tr_cells r) = rd_cells m pool (k * OSZ) (tr_cells r)).
  { unfold rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. exact (L c (Hcr c Hc)). }
  unfold row_b in *. unfold runs, sym_is in Rr.
  destruct (Genv.find_symbol ge (tr_s r)) as [b |]; [ | reflexivity ].
  destruct (ld32 m' pool (k * OSZ + O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H. cbn [negb orb] in H.
  rewrite Ec, (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact H.
Qed.

(* row 4's cell is read only at a slot running bhvMario: a keeper that may
   move oPosY (a cannon base's ADD_FLOAT, ObjVmSwap's k0) keeps the table
   when the cell is kept at a bhvMario slot *)
Lemma tab_at_scr_my : forall ge pool m m' k,
  (forall id, In id tab_scripts -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall c, In c tab_cells -> c <> (Mfloat32, O_POSY) ->
     Mem.load (fst c) m' pool (k * OSZ + snd c) = Mem.load (fst c) m pool (k * OSZ + snd c)) ->
  (runs ge pool m k MARIOS = true ->
     Mem.load Mfloat32 m' pool (k * OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OSZ + O_POSY)) ->
  (lid_at ge pool m k -> lid_at ge pool m' k) ->
  tab_at ge pool m k -> tab_at ge pool m' k.
Proof.
  intros ge pool m m' k R L LY LL H. unfold tab_at in *. rewrite forallb_forall in *. intros r Hr.
  specialize (H r Hr). destruct (tab_rows r Hr) as [-> | (Hsr & Hcr & Hfr)]; [ exact (LL H) | ].
  assert (Ec : runs ge pool m k (tr_s r) = true ->
            rd_cells m' pool (k * OSZ) (tr_cells r) = rd_cells m pool (k * OSZ) (tr_cells r)).
  { intros Rm. unfold rd_cells. apply map_ext_in. intros [ch off] Hc. rewrite !CM.load_eq.
    destruct (chunk_eq ch Mfloat32) as [-> | N1];
      [ destruct (Z.eq_dec off O_POSY) as [-> | N2] | ].
    2: exact (L _ (Hcr _ Hc) (fun E => N2 (f_equal snd E))).
    2: exact (L _ (Hcr _ Hc) (fun E => N1 (f_equal fst E))).
    cbn [fst snd]. apply LY. unfold slot_tab in Hr.
    destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]].
    - exfalso. cbn [tr_cells In] in Hc. repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. cbn [tr_cells In] in Hc. repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. unfold tab_scripts in Hsr. cbn [tr_s LID_ROW In] in Hsr.
      repeat (destruct Hsr as [E | Hsr]; [ vm_compute in E; discriminate E | ]). exact Hsr.
    - exact Rm.
    - exfalso. cbn [tr_cells In] in Hc. destruct Hc as [E | []]. vm_compute in E. discriminate E. }
  pose proof (R (tr_s r) Hsr) as Rr.
  unfold row_b in *. unfold runs, sym_is in Rr, Ec.
  destruct (Genv.find_symbol ge (tr_s r)) as [b |]; [ | reflexivity ].
  destruct (ld32 m' pool (k * OSZ + O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H, Ec. cbn [negb orb] in H.
  rewrite (Ec eq_refl), (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact H.
Qed.

Definition pin_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  (forall t, Mem.load Mint32 m pool (k * OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
     (Int.unsigned t = INTERACT_POLE -> runs ge pool m k POLES = true)
     /\ (Int.unsigned t = INTERACT_CANNON_BASE -> runs ge pool m k CANS = true)
     /\ (runs ge pool m k CANS = true -> Int.unsigned t <> INTERACT_CANNON_BASE -> cannon_xz_ok m pool (k * OSZ))
     /\ (Int.unsigned t = INTERACT_TEXT -> runs ge pool m k TEXTS = true))
  /\ (runs ge pool m k POLES = true -> pole_pin m pool (k * OSZ))
  /\ can_pin ge pool m k
  /\ can_traj ge pool m k
  /\ tab_at ge pool m k.

(* row 5, unfolded: a slot running bhvRedCoin has down offset +0 *)
Lemma red_down_at : forall ge pool m k, tab_at ge pool m k -> runs ge pool m k REDS = true ->
  Mem.load Mfloat32 m pool (k * OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).
Proof.
  intros ge pool m k T R. unfold runs, sym_is in R.
  destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b o] |] eqn:L; try discriminate R.
  destruct (Genv.find_symbol ge REDS) as [b' |] eqn:Hs; [ | discriminate R ].
  apply Pos.eqb_eq in R. subst b'.
  pose proof (tab_at_row ge pool m k _ b o T
                ltac:(unfold slot_tab; do 4 right; left; reflexivity) Hs L) as C.
  cbn [tr_chk tr_cells] in C. unfold red_chk, rd_cells in C. cbn [map fst snd] in C.
  rewrite CM.load_eq in C. unfold oveq in C.
  destruct (Mem.load Mfloat32 m pool (k * OSZ + HITBOX_DOWN_OFF)) as [v |]; [ | discriminate C ].
  unfold veqb in C. destruct (Val.eq v (Vsingle Float32.zero)) as [-> | N]; [ reflexivity | discriminate C ].
Qed.

Definition pin_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall k, In k (concat rs) -> pin_at ge pool m k.

(* the cells pin_at reads besides the command pointer: the six of the
   pole / cannon identity pins (pin_offs0) and the trajectory's *)
Definition pin_offs0 : list Z :=
  [O_INTERACT_TYPE; O_POSX; O_POSY; O_POSZ; HITBOX_DOWN_OFF; O_BPARAMS].
Definition pin_offs : list Z :=
  [O_INTERACT_TYPE; O_POSX; O_POSY; O_POSZ; HITBOX_DOWN_OFF; O_BPARAMS;
   O_ACTION; O_PREVACT; O_TIMER; O_HOMEX; O_HOMEY; O_HOMEZ; O_HSCOUNT; O_BP2; HITBOX_H_OFF].

(* the table's cells are pin_offs cells, int or float *)
Lemma tab_cells_pin : forall c, In c tab_cells ->
  In (snd c) pin_offs /\ (fst c = Mint32 \/ fst c = Mfloat32).
Proof.
  intros c Hc. unfold tab_cells in Hc. cbn [In] in Hc. unfold pin_offs.
  repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd In]; tauto | ]). destruct Hc.
Qed.

Lemma traj_pin_offs : forall off, In off traj_offs -> In off pin_offs.
Proof. intros off H. unfold traj_offs in H. unfold pin_offs. cbn [In] in H |- *. tauto. Qed.

Lemma pin_offs0_offs : forall off, In off pin_offs0 -> In off pin_offs.
Proof. intros off H. unfold pin_offs0 in H. unfold pin_offs. cbn [In] in H |- *. tauto. Qed.

(* the identity pins move with their six cells; the trajectory is carried
   separately (Ct: the frames' callers re-make it, a moved slot by its class) *)
Lemma pin_at_eq : forall ge pool m m' k,
  (forall id, In id [POLES; CANS; TEXTS] -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall ch off, In off pin_offs0 -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) ->
  (can_pin ge pool m k -> can_pin ge pool m' k) ->
  (can_traj ge pool m k -> can_traj ge pool m' k) ->
  (tab_at ge pool m k -> tab_at ge pool m' k) ->
  pin_at ge pool m k -> pin_at ge pool m' k.
Proof.
  intros ge pool m m' k R L Dk Ct Tk (T & P & D & Tr & Tb).
  assert (Lt0 := L Mint32 O_INTERACT_TYPE ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  assert (Lx0 := L Mfloat32 O_POSX ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  assert (Ly0 := L Mfloat32 O_POSY ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  assert (Lz0 := L Mfloat32 O_POSZ ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  assert (Ld0 := L Mfloat32 HITBOX_DOWN_OFF ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  assert (Lp0 := L Mint32 O_BPARAMS ltac:(unfold pin_offs0; cbn [In]; tauto) ltac:(tauto)).
  split; [ | split; [ | split; [ exact (Dk D) | split; [ exact (Ct Tr) | exact (Tk Tb) ] ] ] ].
  - intros t Lt. rewrite Lt0 in Lt. destruct (T t Lt) as (T1 & T2 & T3 & T4).
    rewrite (R POLES (or_introl eq_refl)), (R CANS (or_intror (or_introl eq_refl))), (R TEXTS (or_intror (or_intror (or_introl eq_refl)))).
    split; [ exact T1 | split; [ exact T2 | split; [ | exact T4 ] ] ].
    intros Hc Ht. destruct (T3 Hc Ht) as (x & z & y & dj & Hin & Hdj & Lx & Ly & Lz).
    exists x, z, y, dj. rewrite Lx0, Ly0, Lz0. exact (conj Hin (conj Hdj (conj Lx (conj Ly Lz)))).
  - intros Hp. rewrite (R POLES (or_introl eq_refl)) in Hp. destruct (P Hp) as (x & z & base & top & p & Hin & Lx & Ly & Lz & Ld & Lp & Ep).
    exists x, z, base, top, p. rewrite Lx0, Ly0, Lz0, Ld0, Lp0.
    exact (conj Hin (conj Lx (conj Ly (conj Lz (conj Ld (conj Lp Ep)))))).
Qed.

(* the same when the command pointer and every pinned cell are kept *)
Lemma pin_at_eq' : forall ge pool m m' k,
  (forall id, In id (POLES :: CANS :: TEXTS :: tab_scripts) -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall ch off, In off pin_offs -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off)) ->
  ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD) ->
  pin_at ge pool m k -> pin_at ge pool m' k.
Proof.
  intros ge pool m m' k R L C. apply (pin_at_eq ge pool m m' k).
  - intros id Hid. apply R. cbn [In] in Hid |- *. tauto.
  - intros ch off Hoff Hch. exact (L ch off (pin_offs0_offs off Hoff) Hch).
  - apply (can_pin_eq ge pool m m' k C).
    exact (L Mfloat32 O_POSY ltac:(unfold pin_offs; cbn [In]; tauto) ltac:(tauto)).
  - apply (can_traj_eq ge pool m m' k); [ | exact C ].
    intros ch off Hoff Hch. exact (L ch off (traj_pin_offs off Hoff) Hch).
  - apply (tab_at_scr ge pool m m' k).
    + intros id Hid. apply R. right. right. right. exact Hid.
    + intros c Hc. destruct (tab_cells_pin c Hc) as (Ho & Hch). exact (L (fst c) (snd c) Ho Hch).
    + apply (lid_at_eq ge pool m m' k C). intros c Hc.
      unfold lid_cells in Hc. cbn [In] in Hc.
      repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd]; apply L; [ unfold pin_offs; cbn [In]; tauto | right; reflexivity ] | ]).
      destruct Hc.
Qed.

Definition sdyn (ge : genv) (pool : block) (m : mem) (k : Z) : Z :=
  if runs ge pool m k BOXS then D_BOX else if runs ge pool m k LIDS then D_LID else 0.

Definition sumz (l : list Z) : Z := fold_right Z.add 0 l.

(* COLL (2026-12-26): a box / lid slot whose cursor is past the
   LOAD_COLLISION_DATA command (words 2-3 of both scripts, coll_words; so byte
   16 on) holds ITS mesh.  Before it the clause asks nothing.  It replaces
   coll_pin (NULL or the mesh at any word), which let a slot past the command
   hold NULL: phantom, and the terrain counter row (CtrRow) needs the mesh.
   Checked by ow_chk at the real start and after frame 1. *)
Definition COLL_OFF : Z := 16.
Lemma coll_words :
  nth_error (gvar_init behavior_data.v_bhvExclamationBox) 2 = Some (Init_int32 (Int.repr (42 * 2 ^ 24)))
  /\ nth_error (gvar_init behavior_data.v_bhvExclamationBox) 3 = Some (Init_addrof BOXM Ptrofs.zero)
  /\ nth_error (gvar_init behavior_data.v_bhvCannonClosed) 2 = Some (Init_int32 (Int.repr (42 * 2 ^ 24)))
  /\ nth_error (gvar_init behavior_data.v_bhvCannonClosed) 3 = Some (Init_addrof LIDM Ptrofs.zero).
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition coll_set1 (ge : genv) (pool : block) (m : mem) (k : Z) (s mesh : ident) : Prop :=
  forall b o, Genv.find_symbol ge s = Some b -> Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
    COLL_OFF <= Ptrofs.unsigned o ->
    exists mb, Genv.find_symbol ge mesh = Some mb /\ Mem.load Mint32 m pool (k * OSZ + O_COLL) = Some (Vptr mb Ptrofs.zero).
Definition coll_set (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  coll_set1 ge pool m k BOXS BOXM /\ coll_set1 ge pool m k LIDS LIDM.

(* the keep: a slot whose cursor and collisionData are unchanged *)
Lemma coll_set_ext : forall (ge : genv) pool m m' k,
  Mem.load Mint32 m' pool (k * OSZ + O_CMD) = Mem.load Mint32 m pool (k * OSZ + O_CMD) ->
  Mem.load Mint32 m' pool (k * OSZ + O_COLL) = Mem.load Mint32 m pool (k * OSZ + O_COLL) ->
  coll_set ge pool m k -> coll_set ge pool m' k.
Proof. intros ge pool m m' k E1 E2 H. unfold coll_set, coll_set1. rewrite E1, E2. exact H. Qed.

(* a slot running neither script *)
Lemma coll_set_other : forall (ge : genv) pool m k,
  runs ge pool m k BOXS = false -> runs ge pool m k LIDS = false -> coll_set ge pool m k.
Proof.
  intros ge pool m k Rb Rl.
  assert (X : forall s mesh, runs ge pool m k s = false -> coll_set1 ge pool m k s mesh).
  { intros s mesh R b o Hs L _. exfalso. unfold runs, ld32 in R. rewrite CM.load_eq, L in R.
    unfold sym_is in R. rewrite Hs, Pos.eqb_refl in R. discriminate R. }
  split; apply X; assumption.
Qed.

Definition mesh_ok (ge : genv) (id : ident) (l : list Z) (m : mem) : Prop :=
  exists b, Genv.find_symbol ge id = Some b
    /\ forall j x, nth_error l j = Some x -> Mem.load Mint16signed m b (2 * Z.of_nat j) = Some (Vint (Int.repr x)).

Definition ter_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall i k, In k (nth i rs []) -> sdyn ge pool m k <> 0 -> i = 9%nat)
  /\ (forall i k, (i = 9 \/ i = 11)%nat -> In k (nth i rs []) ->
        runs ge pool m k BOXS = true \/ runs ge pool m k LIDS = true \/ runs ge pool m k COINF = true)
  /\ sumz (map (sdyn ge pool m) (nth 9 rs [])) <= DS
  /\ (forall k, In k (concat rs) -> coll_set ge pool m k)
  /\ mesh_ok ge BOXM (shorts box_init) m /\ mesh_ok ge LIDM (shorts lid_init) m.

Definition ctr_s_ok (ge : genv) (m : mem) : Prop :=
  exists a, gcell ge surface_load._gSurfacesAllocated Mint32 (Vint a) m /\ NS <= Int.signed a <= NS + DS.

(* the time-stop gate and the counter, as values *)
Definition tsa (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge surface_load._gTimeStopState with
  | Some b => match Mem.load Mint32 m b 0 with
              | Some (Vint x) => negb (Int.eq (Int.and x (Int.repr 64)) Int.zero)
              | _ => false
              end
  | None => false
  end.

Definition ctrv (ge : genv) (m : mem) : Z :=
  match Genv.find_symbol ge surface_load._gSurfacesAllocated with
  | Some b => match Mem.load Mint32 m b 0 with Some (Vint a) => Int.signed a | _ => NS + DS + 1 end
  | None => NS + DS + 1
  end.

Definition dyn (ge : genv) (pool : block) (m : mem) (k : Z) : Z :=
  if tsa ge m then 0 else sdyn ge pool m k.

(* THE POST-CLEAR FACT R (ObjPhase 3b): after clear_dynamic_surfaces the
   counter is back at the static count, or a time stop is on.  PHANTOM
   CHECK: on the real path the clear makes it true (surface_load.c:643:
   gSurfacesAllocated = gNumStaticSurfaces, pinned NS by ow_spool, unless
   TIME_STOP_ACTIVE), and the boot witness satisfies it before the first
   objects phase (counters = (NS, NN) at m11, once the boot side checks
   ctr_b there). *)
Definition post_clear (ge : genv) (m : mem) : Prop := tsa ge m = true \/ ctrv ge m = NS.

Lemma sym_load_store : forall (ge : genv) id bs ch m b ofs v m' ch' z,
  Genv.find_symbol ge id = Some bs -> Ple (Genv.genv_next ge) b ->
  Mem.store ch m b ofs v = Some m' -> Mem.load ch' m' bs z = Mem.load ch' m bs z.
Proof.
  intros ge id bs ch m b ofs v m' ch' z Hs Hp Hst.
  apply (Mem.load_store_other _ _ _ _ _ _ Hst). left.
  intros ->. pose proof (Genv.genv_symb_range _ _ Hs) as Hr. unfold Plt, Ple in *. lia.
Qed.

Lemma post_clear_store : forall (ge : genv) ch m b ofs v m', Ple (Genv.genv_next ge) b ->
  post_clear ge m -> Mem.store ch m b ofs v = Some m' -> post_clear ge m'.
Proof.
  intros ge ch m b ofs v m' Hp H Hst. unfold post_clear, tsa, ctrv in *.
  destruct (Genv.find_symbol ge surface_load._gTimeStopState) as [bt|] eqn:Et;
  destruct (Genv.find_symbol ge surface_load._gSurfacesAllocated) as [ba|] eqn:Ea;
  rewrite ?(sym_load_store ge _ _ _ _ _ _ _ _ _ _ Et Hp Hst), ?(sym_load_store ge _ _ _ _ _ _ _ _ _ _ Ea Hp Hst);
  exact H.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3d. Scripts (2026-11-03; designed in BhvStep, B3 iii).  SCR: every      *)
(*     script the behavior VM can reach (the scripts of BhvVM.vm_tab's    *)
(*     states) holds its initializer, word for word.  The scripts are      *)
(*     writable globals in C, so this is a world fact, not a link fact.    *)
(*     PHANTOM CHECK: nothing in the game stores through a script pointer *)
(*     (RoCensus.ro_deep_no_store), so every reachable memory has the      *)
(*     scripts as initialized; the boot witness checks it by vm (scr_b_l  *)
(*     inside ow_chk at m11), and each keeper needs only "no store into a *)
(*     script block" from its footprint.                                  *)
(*     PERF TRAP: never name sdedup (map BhvVM.v_s BhvVM.vm_tab) as a      *)
(*     constant; it is written out where used.                            *)
(* ---------------------------------------------------------------------- *)
Definition init_val (ge : genv) (d : init_data) (v : val) : Prop :=
  match d with
  | Init_int32 n => v = Vint n
  | Init_addrof t o => exists bt, Genv.find_symbol ge t = Some bt /\ v = Vptr bt o
  | _ => True
  end.

Definition scr_ok (ge : genv) (m : mem) : Prop :=
  forall s bs i d, Genv.find_symbol ge s = Some bs -> In s (map BhvVM.v_s BhvVM.vm_tab) ->
    nth_error (BhvVM.words s) i = Some d ->
    exists v, Mem.load Mint32 m bs (4 * Z.of_nat i) = Some v /\ init_val ge d v.

(* the keep: the clause reads only the script blocks *)
Lemma scr_ok_ext : forall (ge : genv) m m',
  (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab) -> Genv.find_symbol ge s = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  scr_ok ge m -> scr_ok ge m'.
Proof.
  intros ge m m' K H s bs i d Hs Hin Hd. rewrite (K s bs Hin Hs). exact (H s bs i d Hs Hin Hd).
Qed.

Fixpoint sdedup (l : list ident) : list ident :=
  match l with
  | [] => []
  | x :: l' => let t := sdedup l' in if existsb (Pos.eqb x) t then t else x :: t
  end.
Lemma sdedup_in : forall x l, In x l -> In x (sdedup l).
Proof.
  intros x l. induction l as [| y l IH]; intros H; [ destruct H | ].
  cbn [sdedup]. destruct (existsb (Pos.eqb y) (sdedup l)) eqn:E.
  - destruct H as [<- | H]; [ | exact (IH H) ].
    apply existsb_exists in E as (z & Hz & Ez). apply Pos.eqb_eq in Ez. subst z. exact Hz.
  - destruct H as [<- | H]; [ left; reflexivity | right; exact (IH H) ].
Qed.

(* ---------------------------------------------------------------------- *)
(* 3e. Mario stays live, respawn targets, graph links (2026-11-03).        *)
(*   FOUND (phantom forall, 2026-11-03): HeightFrame's row Hobj_unload    *)
(*   (unload_deactivated_objects keeps Pobj) was FALSE over memories obj_w *)
(*   allowed, so both capstones assumed a false hypothesis:               *)
(*   (a) Mario's slot with ACTIVE_FLAG_ACTIVE clear: the real             *)
(*       unload_deactivated_objects_in_list frees it, breaking MARIO      *)
(*       (ow_mario) and PhiW;                                             *)
(*   (b) a listed slot of respawnInfoType 1 / 2 whose respawnInfo aims    *)
(*       anywhere (gMarioStates, a list head): set_object_respawn_info_   *)
(*       bits ORs 0xFF00 into it;                                         *)
(*   (c) graph links aimed anywhere: unload_object's geo_remove_child /   *)
(*       geo_add_child (graph_node.c:525-577) store through the node's    *)
(*       prev->next, next->prev, parent->children and the old first       *)
(*       child's prev / last child's next.                                *)
(*   REPAIRED by three clauses, each vm-checked on the real boot memory   *)
(*   (m11, StartTerrain; the probe of 2026-11-03 read: Mario = slot 34,   *)
(*   every live slot's activeFlags 257; respawn targets as listed below;  *)
(*   all 240 nodes under gObjParentGraphNode in one consistent ring whose *)
(*   first child is Mario's node):                                        *)
(*   MACT  Mario's slot has ACTIVE (bit 0 of activeFlags) and runs        *)
(*         bhvMario: curBhvCommand and every pushed bhvStack address lie  *)
(*         in bhvMario's block.  TRUTH: allocate_object sets ACTIVE|UNK8; *)
(*         the clearers are DEACTIVATE (bhv op 29, in no bhvMario command *)
(*         and bhvMario has no CALL / GOTO out: the stepper's census,     *)
(*         BhvStep) and obj_mark_for_deletion, applied to Mario's object  *)
(*         on no WMotR path.                                               *)
(*   RESP  a listed slot's respawnInfoType is an int; type 1 aims at      *)
(*         gPlayerSpawnInfos' behaviorArg (+16, Mario's) or at one of the *)
(*         area's eight SpawnInfo behaviorArg cells in the main-pool block *)
(*         (sSurfacePool's block, SI_SPAN: the level pool's eight          *)
(*         SpawnInfos + 16, just under the node pool, as the real          *)
(*         entry run lays them out, 2026-11-03); type 2 at a macro entry's *)
(*         params word                                                     *)
(*         (wmotr_seg7_macro_objs + 10 i + 8, i < 26).  TRUTH: the pair   *)
(*         is written only by allocate_object (NULL, NULL;                *)
(*         spawn_object.c:281), spawn_objects_from_info (type 1) and      *)
(*         spawn_macro_objects (type 2); the last two run only at area    *)
(*         load, so every slot spawned in play is NULL-typed.              *)
(*   GFX   every slot's graph node (all 240, free ones too) has parent    *)
(*         &gObjParentGraphNode and prev / next slot nodes; the parent's  *)
(*         children is NULL or a slot node.  TRUTH: clear_objects puts    *)
(*         every node under gObjParentGraphNode (geo_reset_object_node,   *)
(*         graph_node.c:686); the in-play relinkers try_allocate_object   *)
(*         and unload_object (spawn_object.c:95-96, 194-195: remove, then  *)
(*         add under gObjParentGraphNode) keep this shape whatever the     *)
(*         ring order; geo_make_first_child runs only at Mario's spawn    *)
(*         (object_list_processor.c:500), gMirrorMario's links only at    *)
(*         area load / unload (mario_misc.c:598-601).  The shape is the   *)
(*         writer-stable one, weaker than the ring the boot shows.        *)
(* ---------------------------------------------------------------------- *)
Definition O_RTYPE : Z := 502.   (* respawnInfoType (s16) *)
Definition O_RINFO : Z := 604.   (* respawnInfo *)
Lemma resp_pinned :
  (fo object_helpers._Object object_helpers._respawnInfoType, fo object_helpers._Object object_helpers._respawnInfo)
  = (Some O_RTYPE, Some O_RINFO).
Proof. vm_compute. reflexivity. Qed.

Definition mact_ok (ge : genv) (pool gmo : block) (m : mem) : Prop :=
  forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    (exists f, Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint f)
               /\ Int.and f Int.one = Int.one)
    /\ (exists b, Genv.find_symbol ge behavior_data._bhvMario = Some b
        /\ (exists o, Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b o))
        /\ (forall d n, Mem.load Mint32 m pool (k * OSZ + O_SIDX) = Some (Vint d) ->
              0 <= n < Z.min (Int.unsigned d) 8 ->
              (exists o, Mem.load Mint32 m pool (k * OSZ + O_STK + 4 * n) = Some (Vptr b o))
              \/ (exists c, Mem.load Mint32 m pool (k * OSZ + O_STK + 4 * n) = Some (Vint c)))).

(* the eight SpawnInfo behaviorArg cells lie in the SI_SPAN bytes below the
   node pool (a range since 2026-12-25; before, eight exact distances).  The
   level script allocates the SpawnInfos last in the level pool, the pool is
   then shrunk to its end, and sSurfaceNodePool is the next allocation.  The
   boot run's distances are 36 .. 308; a real entry adds at most 12 bytes of
   end padding *)
Definition SI_SPAN : Z := 320.
Definition MAC_OFFS : list Z := map (fun i => 10 * Z.of_nat i + 8) (seq 0 26).

Definition resp_ok (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  exists t, Mem.load Mint16signed m pool (k * OSZ + O_RTYPE) = Some (Vint t)
    /\ (Int.unsigned t = 1 -> exists b o, Mem.load Mint32 m pool (k * OSZ + O_RINFO) = Some (Vptr b o)
          /\ ((Genv.find_symbol ge area._gPlayerSpawnInfos = Some b /\ Ptrofs.unsigned o = 16)
              \/ (exists no, gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr b no) m
                  /\ 4 <= Ptrofs.unsigned no - Ptrofs.unsigned o <= SI_SPAN)))
    /\ (Int.unsigned t = 2 -> exists b o, Mem.load Mint32 m pool (k * OSZ + O_RINFO) = Some (Vptr b o)
          /\ Genv.find_symbol ge wmotr_level_data._wmotr_seg7_macro_objs = Some b
          /\ In (Ptrofs.unsigned o) MAC_OFFS).

Definition G_PREV : Z := 4.   (* GraphNode.prev *)
Definition G_NEXT : Z := 8.   (* GraphNode.next *)
Definition G_PAR : Z := 12.   (* GraphNode.parent *)
Definition G_CHILD : Z := 16. (* GraphNode.children *)

Definition slot_node (pool : block) (ov : option val) : Prop :=
  exists j, 0 <= j < NSLOT /\ ov = Some (slot_v pool j).

Definition gfx_ok (ge : genv) (pool : block) (m : mem) : Prop :=
  forall bpg, Genv.find_symbol ge area._gObjParentGraphNode = Some bpg ->
    (forall k, 0 <= k < NSLOT ->
       Mem.load Mint32 m pool (k * OSZ + G_PAR) = Some (Vptr bpg Ptrofs.zero)
       /\ slot_node pool (Mem.load Mint32 m pool (k * OSZ + G_PREV))
       /\ slot_node pool (Mem.load Mint32 m pool (k * OSZ + G_NEXT)))
    /\ (Mem.load Mint32 m bpg G_CHILD = Some (Vint Int.zero)
        \/ slot_node pool (Mem.load Mint32 m bpg G_CHILD)).

(* ---------------------------------------------------------------------- *)
(* 3f. Mario's surfaces are not loose in the main pool (2026-11-03).      *)
(*   FOUND (phantom forall, 2026-11-03): the row Hobj_unload was FALSE     *)
(*   over memories Pobj allowed.  unload_deactivated_objects calls         *)
(*   set_object_respawn_info_bits on a deactivated slot without            *)
(*   OBJ_FLAG_PERSISTENT_RESPAWN; for respawnInfoType 1 it ORs 0xFF00 into  *)
(*   a SpawnInfo behaviorArg cell of the main-pool block P (SI_SPAN,       *)
(*   ow_resp).  Nothing pinned where m->wall / m->ceil / m->floor          *)
(*   point (PhiW's ffw asks only a dynamic block off the frame's regions), *)
(*   so a memory with m->floor = P + 2338, whose s16 "type" reads the low  *)
(*   half of a behaviorArg (0, a WMotR type), met every premise, and the   *)
(*   OR breaks wmotr_world's surface_ok.                                    *)
(*   REPAIRED by MSURF: the floor cell is NULL or points into a            *)
(*   block other than P, or into P at a surface-pool slot                  *)
(*   at the pool's stride (in_sp).  Unload's only                          *)
(*   store into a dynamic block is the respawn OR into P off the surface   *)
(*   pool, so this is what the repair needs.                               *)
(*   TRUTH (in play): the cells are written only with find_floor /         *)
(*   find_ceil / find_wall_collisions results or NULL, and every surface   *)
(*   those return is on a partition list, static or dynamic;               *)
(*   alloc_surface takes every surface, static ones included               *)
(*   (load_area_terrain), from sSurfacePool (surface_load.c                *)
(*   alloc_surface; the lists' surfaces are in_sp by surf_obj_ok): the     *)
(*   in_sp arm.  Since 2026-11-03 the boot witness's cells are the real    *)
(*   init_mario's (StartTerrain.entry: wall = ceil = NULL, floor = the     *)
(*   find_floor hit P + 112592, in_sp), so the in_sp arm holds there too;  *)
(*   the clause still asks only "not loose in P" (all unload needs; until  *)
(*   then the witness's floor was a stand-in block off P).  Checked by vm  *)
(*   on the boot witness (ow_chk, m11).  It reads three gMarioStates      *)
(*   cells and sSurfacePool only: no slot.                                 *)
(* ---------------------------------------------------------------------- *)
(* 2026-12-24: the floor only (docs/anim-layout-plan.md 3.6).  FOUND: the
   wall and ceiling arms are false on a real entry -- init_mario stores
   neither cell, so they can be the last level's stale surfaces, at another
   offset of P -- and nothing needs them (WMotRWorld.wall_ok / ceil_ok are
   True) *)
Definition MSURF : list Z := [FLOOR_OFF].

Definition msurf_ok (ge : genv) (bm : block) (m : mem) : Prop :=
  forall z v, In z MSURF -> Mem.load Mint32 m bm z = Some v ->
    v = Vint Int.zero
    \/ exists b o, v = Vptr b o
         /\ forall P so, gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
              b <> P \/ in_sp so (Ptrofs.unsigned o) = true.

(* ---------------------------------------------------------------------- *)
(* 3g. Parents (2026-11-03, for BhvStep's PARENT_BIT_CLEAR row, row 51).   *)
(*   PAR1  a listed slot's parentObj (offset 104) is NULL or a pool slot.  *)
(*         Not a free slot's: spawn_macro_abs_* leaves &gMacroObjectDefault- *)
(*         Parent there (castle doors), and clear_objects resets no parentObj. *)
(*   PAR2  a listed slot running one of the twelve PARENT_BIT_CLEAR        *)
(*         scripts (BhvVM.pbc_states; pbc_ids_ok) has a pool-slot parent.  *)
(*   TRUTH: parentObj is written only by spawn_object / try_allocate's     *)
(*   callers with the spawning object (a slot), and by allocate_object     *)
(*   (itself); unload_object leaves it.  The twelve particle spawners      *)
(*   are spawned only by Mario's own code with parent gMarioObject.        *)
(*   Checked by vm on the boot witness (ow_chk, m11).  Slot fields from    *)
(*   96 on, so every slot keeper (PollKeep.SKp) keeps them.                *)
(* ---------------------------------------------------------------------- *)
Definition O_PARENT : Z := 104.
Lemma parent_pinned : fo object_helpers._Object object_helpers._parentObj = Some O_PARENT.
Proof. vm_compute. reflexivity. Qed.

Definition pbc_ids : list ident :=
  [behavior_data._bhvTriangleParticleSpawner; behavior_data._bhvHorStarParticleSpawner;
   behavior_data._bhvPlungeBubble; behavior_data._bhvBubbleParticleSpawner;
   behavior_data._bhvVertStarParticleSpawner; behavior_data._bhvSparkleParticleSpawner;
   behavior_data._bhvShallowWaterSplash; behavior_data._bhvShallowWaterWave;
   behavior_data._bhvWhitePuff1; behavior_data._bhvWaveTrail; behavior_data._bhvWaterSplash;
   behavior_data._bhvMistParticleSpawner].

(* the list is the VM table's PARENT_BIT_CLEAR states' scripts *)
Lemma pbc_ids_ok : map BhvVM.v_s (filter (fun st => BhvVM.opc st =? 51) BhvVM.vm_tab) = pbc_ids.
Proof. vm_compute. reflexivity. Qed.

Definition par_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall k, In k (concat rs) ->
     Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (Vint Int.zero)
     \/ slot_node pool (Mem.load Mint32 m pool (k * OSZ + O_PARENT)))
  /\ (forall k id, In k (concat rs) -> In id pbc_ids -> runs ge pool m k id = true ->
        slot_node pool (Mem.load Mint32 m pool (k * OSZ + O_PARENT))).

(* ---------------------------------------------------------------------- *)
(* 3h. Mario's VM state, the animation data, the special-slot tie         *)
(*     (2026-11-03, for BhvStep's init chain, ANIMATE row and sfr_keep).   *)
(*   MVM   Mario's slot's VM cells (curBhvCommand @460, bhvStackIndex     *)
(*         @464, bhvStack @468) are a reachable state OF bhvMario (vm_tab *)
(*         filtered to v_s = bhvMario: ten states, all at depth <= 1).    *)
(*         TRUTH: create_object starts him at &bhvMario[0], depth 0, and  *)
(*         bhvMario has no CALL / GOTO out.  The boot witness has him at  *)
(*         &bhvMario[0], depth 0 (checked by vm, m11).                     *)
(*   ANIM  the tables LOAD_ANIMATIONS (0x27) loads -- word 1 of every     *)
(*         reachable 0x27 state, anim_tabs_ok -- and the Animation structs *)
(*         those tables point at hold their initializers, chunk by chunk  *)
(*         (the s16 fields as Mint16signed, the words as Mint32: what     *)
(*         geo_obj_init_animation's *(oAnimations + i), flags, startFrame *)
(*         read).  They are writable globals (gvar_readonly false), so,   *)
(*         like SCR, a world fact; nothing in the game stores into them.  *)
(*   CLS   a listed slot whose interactType is POLE or CANNON_BASE, and   *)
(*         any slot a partition surface points at, runs a VM state of     *)
(*         sp_scripts: every script a VM state reachable from the special *)
(*         behaviors runs in (sp_bhvs; the same computation as BhvStep's *)
(*         sp_scripts, whose list is this one plus bhvRedCoin since       *)
(*         2026-11-29 C5 -- kept out here, so CLS stays as strong: a      *)
(*         POLE / CANNON slot runs one of these seven behaviors' scripts, *)
(*         a subset of BhvStep's).  So a slot running a generic script   *)
(*         is read by no pole / cannon pin (kind_ok) and no ANGV pin      *)
(*         (surf_obj_at).                                                 *)
(*         Reads the slots' VM cells and interactType, the partitions and *)
(*         the surfaces' object words; no allow_n global.                 *)
(*   PERF TRAP: sp_scripts runs the VM explorer; never unfold it in a     *)
(*   proof (the checker takes it, and vm_tab, as arguments).              *)
(* ---------------------------------------------------------------------- *)

(* the cells of slot k hold VM state st (vm_ok's body, named) *)
Definition vm_at (ge : genv) (pool : block) (m : mem) (k : Z) (st : BhvVM.vst) : Prop :=
  (exists b, Genv.find_symbol ge (BhvVM.v_s st) = Some b
     /\ Mem.load Mint32 m pool (k * OSZ + O_CMD)
          = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (BhvVM.v_i st)))))
  /\ Mem.load Mint32 m pool (k * OSZ + O_SIDX)
       = Some (Vint (Int.repr (Z.of_nat (List.length (BhvVM.v_k st)))))
  /\ (forall n f, nth_error (BhvVM.v_k st) n = Some f ->
       frame_ok ge f (Mem.load Mint32 m pool (stk_cell k (List.length (BhvVM.v_k st)) n))).

Lemma vm_ok_at : forall ge pool m k,
  vm_ok ge pool m k <-> exists st, In st BhvVM.vm_tab /\ vm_at ge pool m k st.
Proof. intros. unfold vm_ok, vm_at. apply iff_refl. Qed.

(* MVM *)
Definition mvm_ok (ge : genv) (pool gmo : block) (m : mem) : Prop :=
  forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    exists st, In st BhvVM.vm_tab /\ BhvVM.v_s st = behavior_data._bhvMario
               /\ vm_at ge pool m k st.

(* ANIM *)
Definition ldata_words (t : ident) : list init_data :=
  match find (fun p => Pos.eqb (fst p) t) wmotr_level_data.global_definitions with
  | Some (_, Gvar v) => gvar_init v
  | _ => []
  end.

(* the cells of an initializer: (byte offset, datum) *)
Fixpoint icells (z : Z) (l : list init_data) : list (Z * init_data) :=
  match l with
  | [] => []
  | d :: l' => (z, d) :: icells (z + init_data_size d) l'
  end.

Definition init_ld (ge : genv) (m : mem) (b : block) (z : Z) (d : init_data) : Prop :=
  match d with
  | Init_int16 n => Mem.load Mint16signed m b z = Some (Vint (Int.sign_ext 16 n))
  | Init_int32 n => Mem.load Mint32 m b z = Some (Vint n)
  | Init_addrof t o => exists bt, Genv.find_symbol ge t = Some bt /\ Mem.load Mint32 m b z = Some (Vptr bt o)
  | _ => True
  end.

Definition anim_tabs : list ident :=
  [wmotr_level_data._bobomb_seg8_anims_0802396C; wmotr_level_data._bowser_key_seg3_anims_list;
   wmotr_level_data._toad_seg6_anims_0600FB58; wmotr_level_data._peach_seg5_anims_0501C41C].

Definition anim_structs : list ident :=
  [wmotr_level_data._bobomb_seg8_anim_080237FC; wmotr_level_data._bobomb_seg8_anim_08023954;
   wmotr_level_data._bowser_key_seg3_anim_unlock_door; wmotr_level_data._bowser_key_seg3_anim_course_exit;
   wmotr_level_data._toad_seg6_anim_0600B66C; wmotr_level_data._toad_seg6_anim_0600CE78;
   wmotr_level_data._toad_seg6_anim_0600E414; wmotr_level_data._toad_seg6_anim_0600FB40;
   wmotr_level_data._toad_seg6_anim_060099F0; wmotr_level_data._toad_seg6_anim_0600A0D0;
   wmotr_level_data._toad_seg6_anim_06008F7C; wmotr_level_data._toad_seg6_anim_06009310;
   wmotr_level_data._peach_seg5_anim_0500C638; wmotr_level_data._peach_seg5_anim_0500E6B4;
   wmotr_level_data._peach_seg5_anim_0500ED94; wmotr_level_data._peach_seg5_anim_0500F474;
   wmotr_level_data._peach_seg5_anim_0500FE84; wmotr_level_data._peach_seg5_anim_05011050;
   wmotr_level_data._peach_seg5_anim_05012F40; wmotr_level_data._peach_seg5_anim_05015468;
   wmotr_level_data._peach_seg5_anim_05016798; wmotr_level_data._peach_seg5_anim_05018664;
   wmotr_level_data._peach_seg5_anim_0501B328; wmotr_level_data._peach_seg5_anim_0501C404].

Definition anim_ids : list ident := anim_tabs ++ anim_structs.

(* the lists are the generated data's: every reachable LOAD_ANIMATIONS
   state's word 1 is a listed table, ... *)
Lemma anim_tabs_ok :
  forallb (fun st => implb (BhvVM.opc st =? 39)
             (match BhvVM.ptr_at st 1 with Some t => existsb (Pos.eqb t) anim_tabs | None => false end))
    BhvVM.vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* ... every pointer a table holds is a listed struct, and every listed
   global has a nonempty initializer in the linked level data (no vacuous
   pin) *)
Lemma anim_structs_ok :
  forallb (fun t => forallb (fun d => match d with
                                      | Init_addrof a _ => existsb (Pos.eqb a) anim_structs
                                      | Init_int32 _ => true | _ => false end) (ldata_words t)) anim_tabs
  && forallb (fun t => Nat.ltb 0 (List.length (ldata_words t))) anim_ids = true.
Proof. vm_compute. reflexivity. Qed.

Definition anim_ok (ge : genv) (m : mem) : Prop :=
  forall t bt z d, In t anim_ids -> Genv.find_symbol ge t = Some bt ->
    In (z, d) (icells 0 (ldata_words t)) -> init_ld ge m bt z d.

(* the keep: the clause reads only the listed blocks *)
Lemma anim_ok_ext : forall (ge : genv) m m',
  (forall t b, In t anim_ids -> Genv.find_symbol ge t = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  anim_ok ge m -> anim_ok ge m'.
Proof.
  intros ge m m' K H t bt z d Ht Hs Hi. pose proof (H t bt z d Ht Hs Hi) as A.
  destruct d; cbn [init_ld] in A |- *; rewrite ?(K t bt Ht Hs); exact A.
Qed.

(* 3i, 2026-11-03 (OBJECTS row 55, SPAWN_WATER_DROPLET): the two droplet
   parameter structs name bhvWaterDroplet in their behavior field (byte 4,
   after two s16s).  TRUTH: index 2 of both initializers is
   Init_addrof _bhvWaterDroplet 0 (BhvStep.dparams_init); no code writes
   these globals (they are read only through spawn_water_droplet's params
   pointer).  Checked by vm on the boot witness (ow_chk). *)
Definition dparams : list ident :=
  [behavior_data._gShallowWaterSplashDropletParams; behavior_data._gShallowWaterWaveDropletParams].

Definition dp_ok (ge : genv) (m : mem) : Prop :=
  forall p bp, In p dparams -> Genv.find_symbol ge p = Some bp ->
    exists bwd, Genv.find_symbol ge behavior_data._bhvWaterDroplet = Some bwd
      /\ Mem.load Mint32 m bp 4 = Some (Vptr bwd Ptrofs.zero).

(* the keep: the clause reads only the two structs' blocks *)
Lemma dp_ok_ext : forall (ge : genv) m m',
  (forall p b, In p dparams -> Genv.find_symbol ge p = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  dp_ok ge m -> dp_ok ge m'.
Proof.
  intros ge m m' K H p bp Hp Hs. destruct (H p bp Hp Hs) as (bwd & S & L).
  exists bwd. split; [ exact S | rewrite (K p bp Hp Hs); exact L ].
Qed.

(* 3j, 2026-11-03 (detect_object_collisions, unload): every listed slot's
   numCollidedObjs (s16 at 118) is in [0, 4], and Mario's collidedObjs[0..3]
   (120..136) are NULL or slots.  TRUTH: numCollidedObjs is written by
   allocate_object (0), clear_object_collision (0) and
   detect_object_hitbox_overlap (++, only after the >= 4 tests);
   collidedObjs[i] only by detect_object_hitbox_overlap, with an object of
   a walked list (a slot), and the pool starts zeroed.  Checked by vm on the
   boot witness (ow_chk).  No PhiW clause reads an object's
   oIntangibleTimer (rawData word 5, offset 156), which
   clear_object_collision decrements (grep, 2026-11-03). *)
Definition O_NCOLL : Z := 118.
Definition O_COLLS : Z := 120.

Definition ncoll_ok (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall k, In k (concat rs) -> exists n, Mem.load Mint16signed m pool (k * OSZ + O_NCOLL) = Some (Vint n)
    /\ 0 <= Int.signed n <= 4.

Definition mcoll_ok (pool gmo : block) (m : mem) : Prop :=
  forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    forall i, 0 <= i < 4 -> exists v, Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) = Some v
      /\ slot_ptr pool v.

(* CLS *)
Definition sp_bhvs : list ident :=
  [behavior_data._bhvPoleGrabbing; behavior_data._bhvCannon; behavior_data._bhvJumpingBox;
   behavior_data._bhvExclamationBox; behavior_data._bhvCannonClosed;
   behavior_data._bhvHiddenRedCoinStar; behavior_data._bhvMario].
Definition sp_states : list BhvVM.vst :=
  BhvVM.opt_list (BhvVM.explore 100000 (flat_map BhvVM.entries sp_bhvs) []).
Definition sp_scripts : list ident := map BhvVM.v_s sp_states.

(* slot k runs a special state *)
Definition sp_vm (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  exists st, In st BhvVM.vm_tab /\ In (BhvVM.v_s st) sp_scripts /\ vm_at ge pool m k st.

(* the surface half, with the walk read on mw and the slot's VM cells on
   mv (so a keeper keeps the two halves separately: the walk exactly as
   surf_obj_ok_ext keeps surf_obj_ok, the VM cells as slot fields) *)
(* a partition's words lie below 2^32 (each array is 6144 bytes; part_cells
   gives it at the boot, and a store never makes a word readable) *)
Definition part_bd (ge : genv) (m : mem) : Prop :=
  forall id bp z, In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.load Mint32 m bp z <> None -> 0 <= z <= Ptrofs.max_unsigned.

(* 2026-12-27: with part_bd (ObjStep's reader names a head by a pointer, the
   clause by any offset; without it a phantom head past 2^32 was allowed) *)
Definition cls_surf_at (ge : genv) (pool : block) (mw mv : mem) : Prop :=
  part_bd ge mw /\
  forall P no so id bp z hd l o k,
    Ple (Genv.genv_next ge) P ->
    gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) mw ->
    gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) mw ->
    In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.load Mint32 mw bp z = Some hd -> swalk P no mw SFUEL hd = Some l ->
    In (Vptr P o) l -> in_sp so (Ptrofs.unsigned o) = true -> 0 <= k < NSLOT ->
    Mem.load Mint32 mw P (Ptrofs.unsigned o + S_OBJ) = Some (slot_v pool k) ->
    sp_vm ge pool mv k.

Definition cls_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall k t, In k (concat rs) ->
     Mem.load Mint32 m pool (k * OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
     Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE ->
     sp_vm ge pool m k)
  /\ cls_surf_at ge pool m m.

(* the walk half's keep: the hypotheses of surf_obj_ok_ext *)
Lemma cls_surf_ext : forall (ge : genv) pool m m' mv,
  (forall id b, In id surf_gids -> Genv.find_symbol ge id = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall P no so, Ple (Genv.genv_next ge) P ->
     gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
     gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
     forall ch z, pool_rng no so ch z ->
     Mem.load ch m' P z = Mem.load ch m P z) ->
  cls_surf_at ge pool m mv -> cls_surf_at ge pool m' mv.
Proof.
  intros ge pool m m' mv KG KP (B & C). split.
  { intros id bp z Hin Hs L. rewrite (KG id bp ltac:(cbn [surf_gids]; right; right; exact Hin) Hs) in L.
    exact (B id bp z Hin Hs L). }
  intros P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo.
  assert (Kc : forall id ch v, In id surf_gids -> gcell ge id ch v m' -> gcell ge id ch v m).
  { intros id' ch v Hin' (b & Hs' & L'). exists b. rewrite <- (KG id' b Hin' Hs'). exact (conj Hs' L'). }
  pose proof (Kc surface_load._sSurfacePool _ _ ltac:(cbn; auto) G1) as G1'.
  pose proof (Kc surface_load._sSurfaceNodePool _ _ ltac:(cbn; auto) G2) as G2'.
  pose proof (KP P no so HP G1' G2') as KR.
  rewrite (KG id bp ltac:(cbn [surf_gids]; right; right; exact Hin) Hs) in L.
  rewrite (swalk_ext P no m m' (fun ch z H1 H2 => KR ch z (or_introl (conj H1 H2)))) in Hw.
  destruct (in_sp_spec _ _ N) as (N1 & N2).
  rewrite (KR Mint32 (Ptrofs.unsigned o + S_OBJ)) in Lo by (right; cbn [size_chunk]; unfold S_OBJ, SURF_SZ in *; lia).
  exact (C P no so id bp z hd l o k HP G1' G2' Hin Hs L Hw Ho N Hk Lo).
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. obj_w.                                                                *)
(* ---------------------------------------------------------------------- *)
(* gDebugInfoFlags has DEBUG_INFO_FLAG_DPRINT (bit 0) clear (2026-11-07):
   the gate of debug.c's print_debug_top_down_mapinfo / _bottom_up /
   _top_down_objectinfo.  In the game: the global boots 0; its only
   generated store is debug_unknown_level_select_check's (from
   clear_objects), of 0 << 0 or 1 << 1, both with bit 0 clear
   (DebugKeep.dlsc_keeps). *)
Definition dflags_ok (ge : genv) (m : mem) : Prop :=
  forall b, Genv.find_symbol ge debug._gDebugInfoFlags = Some b ->
    exists n, Mem.load Mint32 m b 0 = Some (Vint n) /\ Int.and n Int.one = Int.zero.

Lemma dflags_ok_ext : forall (ge : genv) m m',
  (forall b, Genv.find_symbol ge debug._gDebugInfoFlags = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) ->
  dflags_ok ge m -> dflags_ok ge m'.
Proof. intros ge m m' K D b Hs. rewrite (K b Hs). exact (D b Hs). Qed.

(* TIE (2026-11-07, for the generic frame keep of GOAL 2's object step):
   the slots whose fields obj_w reads by behavior run a special script.
   T1: a slot whose behavior is one of the act_pairs behaviors or the
   hidden red-coin star (act_ok / red_ok / coll_ok read its oAction,
   oHiddenStarTriggerCounter, position) runs an sp_scripts state.  In the
   game: a spawn sets the behavior and the script together, and every VM
   step keeps the script's class (ObjFamily.fam_chk_ok).
   T3: in a pole or cannon action (used_acts, Mario's action at bm 12),
   usedObj (bm 128) is a slot running an sp_scripts state.  In the game:
   only interact_pole / interact_cannon_base enter those actions, with
   usedObj the POLE / CANNON_BASE object, which runs a special state
   (ow_cls).  Both are checked on the boot witness (tie_b, in ow_chk).
   SHARPENED (2026-12-27): that slot is LISTED and runs bhvPoleGrabbing or
   bhvCannon (pc_run).  Without it a phantom state had usedObj on the free
   list (a freed slot keeps its cursor), and a spawn into it broke T3
   (ObjStep.sc_rest was false).  In the game: a collided slot is listed, its
   interact type names its script (ow_pin), and it stays listed because it
   stays active (ow_pca below, UnloadOw).  NOT asked of every slot: a slot
   left over from an EARLIER level keeps a pole / cannon cursor too
   (clear_objects resets only activeFlags and the graph node). *)
Definition pc_run (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  runs ge pool m k POLES = true \/ runs ge pool m k CANS = true.
Lemma pc_run_ext : forall (ge : genv) pool m m' k,
  (forall id, In id [POLES; CANS] -> runs ge pool m' k id = runs ge pool m k id) ->
  pc_run ge pool m k -> pc_run ge pool m' k.
Proof.
  intros ge pool m m' k R [P | P]; [ left | right ]; rewrite R; [ exact P | left; reflexivity | exact P | right; left; reflexivity ].
Qed.

(* PCA (2026-12-27): a listed pole or cannon is active (activeFlags bit 0).
   In the game no code deactivates one: neither script has a DEACTIVATE, the
   evicted slots are list 12's, and the far-away / room code writes other
   bits.  Boot: ow_chk (pca_b). *)
Definition pca_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall k, In k (concat rs) -> pc_run ge pool m k ->
    exists f, Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one.
Lemma pca_ok_ext : forall (ge : genv) pool m m' rs rs',
  (forall k, In k (concat rs') -> pc_run ge pool m' k -> In k (concat rs) /\ pc_run ge pool m k
     /\ Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) ->
  pca_ok ge pool m rs -> pca_ok ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K H k Hk P. destruct (K k Hk P) as (Hk0 & P0 & E). rewrite E. exact (H k Hk0 P0).
Qed.
Definition tie_bhvs : list ident :=
  [behavior_data._bhvJumpingBox; behavior_data._bhvCannon; behavior_data._bhvExclamationBox;
   behavior_data._bhvHiddenRedCoinStar].

Definition tie_ok (ge : genv) (pool bm : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall k bh, In k (concat rs) -> In bh tie_bhvs -> is_bhv ge pool m k bh -> sp_vm ge pool m k)
  /\ (forall a, Mem.load Mint32 m bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
        exists k, 0 <= k < NSLOT /\ Mem.load Mint32 m bm USED_OFF = Some (slot_v pool k)
                  /\ sp_vm ge pool m k /\ In k (concat rs) /\ pc_run ge pool m k).

(* C3 (2026-11-29): RED COIN #2 IS LIVE AND NOT COLLECTED.  WMotR's eight
   red coins are macro objects (WMotRLevel.wmotr_macro_objs; coin2_macro
   below); the second sits at (2735, 3140, -3085), out of no-A reach.
   The hidden red-coin star (bhvHiddenRedCoinStar) counts collections in
   oHiddenStarTriggerCounter (rawData[27]): bhv_red_coin_loop, on its own
   INT_STATUS_INTERACTED bit (1 << 15 of oInteractStatus, rawData[43]),
   adds 1 to its parentObj's counter; bhv_hidden_red_coin_star_init sets
   it to 8 - count_objects_with_behavior(bhvRedCoin) and spawns bhvStar at
   count 0; its loop spawns the star at counter 8.  Without this clause
   obj_w admitted a phantom world with every coin collected.  THE CLAUSE:
   a listed slot runs bhvRedCoin at coin #2's position, active (activeFlags
   bit 0), and its INTERACTED bit clear.  FLAT: no command offset.  (Until
   2026-12-27 it also named the coin's parentObj; no proof read that, and a
   phantom free parent made ObjStep.sc_rest false.)
   Boot: ow_chk (coin2_b).  KEPT by every proved keeper as cells it does
   not write (coin2_at_ext).  OPEN (inside native_res and the open ghost
   rows): the red coin's and the hidden star's natives, and the store of
   INTERACTED by Mario's interactions (C4(ii)); docs/TRUST.md row 0.7, C3.
   RESTATED 2026-11-29 (C3'): coin2_ok also carries the COUNT (rcount_ok)
   and its tie (rc_tie), below; "< 8" alone was not inductive. *)
Definition O_INTSTAT : Z := RAW_OFF + 4 * 43.   (* oInteractStatus, 0x134 *)
Definition INTERACTED : int := Int.repr 32768.  (* INT_STATUS_INTERACTED, 1 << 15 *)
Definition C2X : Z := 2735.
Definition C2Y : Z := 3140.
Definition C2Z : Z := -3085.

Definition coin2_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  runs ge pool m k REDS = true /\ is_bhv ge pool m k REDS
  /\ can_pos m pool (k * OSZ) C2X C2Y C2Z
  /\ (exists f, Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one)
  /\ (exists s, Mem.load Mint32 m pool (k * OSZ + O_INTSTAT) = Some (Vint s) /\ Int.and s INTERACTED = Int.zero).

(* THE COUNT FORM (RESTATED 2026-11-29, C3'): "counter < 8" alone is not
   inductive across bhv_red_coin_loop (a phantom state with counter 7 and
   another coin collectable steps to 8).  The real game keeps a COUNT:
   for every pool slot j running bhvHiddenRedCoinStar,
     oHiddenStarTriggerCounter(j) + #{listed slots pending for j} <= 8,
   where k is PENDING (rc_pend) when k runs bhvRedCoin and k is not DONE
   (C3' also asked parentObj = j or k itself; C5 dropped that, see
   rc_pend): done = activeFlags
   bit 0 clear AND INTERACTED clear (what bhv_red_coin_loop leaves after
   counting: coin_collected stores activeFlags := 0, then
   oInteractStatus := 0).  Read from the generated Clight:
   - bhv_red_coin_loop: INTERACTED set -> (parent != NULL ->
     parent.rawData[27] += 1); coin_collected; oInteractStatus := 0: the
     coin leaves every pending set as its parent's counter gains 1;
   - bhv_red_coin_init: parentObj := nearest bhvHiddenRedCoinStar (or the
     Bowser star, or NULL): no count reads parentObj (C5), so unchanged;
   - bhv_hidden_red_coin_star_init: counter := 8 - (s16)
     count_objects_with_behavior(bhvRedCoin) (oBehavior, in bhvRedCoin's
     list): <= 8 - #pending once every listed bhvRedCoin-running slot has
     oBehavior bhvRedCoin in that list (a tie, NOT stated here);
   - bhv_hidden_red_coin_star_loop: reads the counter only.
   With coin #2 pending (active, INTERACTED clear) the count gives
   counter(j) <= 7 for every hidden star j (rcount_lt8).  Boot: ow_chk (rcount_b). *)
Definition rc_done (pool : block) (m : mem) (k : Z) : bool :=
  match CM.load Mint16signed m pool (k * OSZ + O_FLAGS), ld32 m pool (k * OSZ + O_INTSTAT) with
  | Some (Vint f), Some (Vint s) => Int.eq (Int.and f Int.one) Int.zero && Int.eq (Int.and s INTERACTED) Int.zero
  | _, _ => false
  end.

(* C5 (2026-11-29): PARENT-BLIND.  A coin counts for EVERY hidden star j,
   whatever its parentObj (C3' counted it only for j or itself).  So no
   parentObj store moves the count: bhv_red_coin_init's repoint (the
   phantom gap of C3', a pre-init coin with a foreign parent becoming
   pending) is no longer a count change.  Stronger (it counts at least as
   many coins), and true in the game: WMotR has one hidden star, whose
   counter plus its uncollected coins is 8.  The other cases above are
   unchanged (the loop's coin leaves every count as its parent's counter
   gains 1; the star's init still needs the tie). *)
Definition rc_pend (ge : genv) (pool : block) (m : mem) (j k : Z) : bool :=
  runs ge pool m k REDS && negb (rc_done pool m k).

Definition rc_cnt (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) (j : Z) : Z :=
  Z.of_nat (List.length (filter (rc_pend ge pool m j) (concat rs))).

(* listed stars only: a free slot keeps an earlier course's star and count *)
Definition rcount_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall j c, In j (concat rs) -> runs ge pool m j HSTARS = true ->
    Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT) = Some (Vint c) ->
    Int.signed c + rc_cnt ge pool m rs j <= 8.

(* the tie the hidden star's init needs (count_objects_with_behavior
   counts oBehavior == bhvRedCoin in gObjectLists[OBJ_LIST_LEVEL = 6],
   bhvRedCoin's BEGIN list, rc_list_pinned): a listed slot running
   bhvRedCoin has oBehavior bhvRedCoin and sits in ring 6 *)
Definition RC_LIST : nat := 6.

Definition rc_tie (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall k, In k (concat rs) -> runs ge pool m k REDS = true -> is_bhv ge pool m k REDS /\ In k (nth RC_LIST rs []).

Lemma rc_list_pinned : BhvVM.word_at REDS 0 = Some (Z.shiftl (Z.of_nat RC_LIST) 16).
Proof. vm_compute. reflexivity. Qed.

(* C6 (2026-11-29): THE HIDDEN STAR IS THERE.  bhv_red_coin_init (generated
   obj_behaviors.v, f_bhv_red_coin_init) sets parentObj := cur_obj_nearest_
   object_with_behavior(bhvHiddenRedCoinStar), else the Bowser-course star,
   else NULL.  The search (object_helpers.v, f_cur_obj_find_nearest_object_
   with_behavior) walks gObjectLists[list of the behavior] (BEGIN's list,
   hs_list_pinned: 6) and keeps an obj with obj->behavior == the script,
   activeFlags != 0, obj != gCurrentObject and dist_between_objects < the
   running minimum (first 131072.0f).  Without a clause, obj_w admitted a
   pool with no hidden star, where coin #2's init stores parent NULL and
   no hidden star would be there (the C5 "still open at word 7" phantom).  THE CLAUSE:
   (1) a slot in ring 6 runs bhvHiddenRedCoinStar (script + oBehavior),
   sits at the level's position (-160, 1950, -470) (hstar_pos: the one
   OBJECT command for it in generated/wmotr_script.v) and is active
   (activeFlags bit 0); (2) hs_tie: a listed slot whose oBehavior is the
   hidden star runs its script (so whatever the search returns runs
   HSTARS, and rcount_lt8 gives its counter < 8).  True in the game: the
   star deactivates itself only at counter 8 (its loop) or at init with no
   red coin (counter 8 - 0); coin #2 pending keeps every counter < 8
   (rcount_lt8), and it counts itself at init.  So no "counter < 8 ->"
   guard is needed: obj_w already says coin #2 is pending.  Boot: ow_chk
   (hsl_b).  Kept by the proved keepers (cells unwritten; UnloadOw: the
   star is active, so not the freed slot).  OPEN inside native_res: the
   star's own natives (@2 init, @5 loop) and every other residual native
   not clearing its flags / moving it. *)
Definition HS_LIST : nat := 6.
Definition HSX : Z := -160.
Definition HSY : Z := 1950.
Definition HSZ : Z := -470.

Lemma hs_list_pinned : BhvVM.word_at HSTARS 0 = Some (Z.shiftl (Z.of_nat HS_LIST) 16).
Proof. vm_compute. reflexivity. Qed.

Definition hsl_at (ge : genv) (pool : block) (m : mem) (j : Z) : Prop :=
  runs ge pool m j HSTARS = true /\ is_bhv ge pool m j HSTARS
  /\ can_pos m pool (j * OSZ) HSX HSY HSZ
  /\ (exists f, Mem.load Mint16signed m pool (j * OSZ + O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one).

Definition hs_tie (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  forall j, In j (concat rs) -> is_bhv ge pool m j HSTARS -> runs ge pool m j HSTARS = true.

Definition hsl_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (exists j, In j (nth HS_LIST rs []) /\ hsl_at ge pool m j) /\ hs_tie ge pool m rs.

Lemma hsl_at_ext : forall ge pool m m' j,
  runs ge pool m' j HSTARS = runs ge pool m j HSTARS ->
  Mem.load Mint32 m' pool (j * OSZ + O_BHV) = Mem.load Mint32 m pool (j * OSZ + O_BHV) ->
  Mem.load Mfloat32 m' pool (j * OSZ + O_POSX) = Mem.load Mfloat32 m pool (j * OSZ + O_POSX) ->
  Mem.load Mfloat32 m' pool (j * OSZ + O_POSY) = Mem.load Mfloat32 m pool (j * OSZ + O_POSY) ->
  Mem.load Mfloat32 m' pool (j * OSZ + O_POSZ) = Mem.load Mfloat32 m pool (j * OSZ + O_POSZ) ->
  Mem.load Mint16signed m' pool (j * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (j * OSZ + O_FLAGS) ->
  hsl_at ge pool m j -> hsl_at ge pool m' j.
Proof.
  intros ge pool m m' j Rr Lb Lx Ly Lz Lf (R & (b & Hb & B) & (Px & Py & Pz) & F).
  split; [ rewrite Rr; exact R | split; [ exists b; rewrite Lb; exact (conj Hb B) | ] ].
  split; [ unfold can_pos; rewrite Lx, Ly, Lz; exact (conj Px (conj Py Pz)) | rewrite Lf; exact F ].
Qed.

Lemma hs_tie_ext : forall ge pool m m' rs rs',
  (forall j, In j (concat rs') -> In j (concat rs) /\ runs ge pool m' j HSTARS = runs ge pool m j HSTARS
     /\ Mem.load Mint32 m' pool (j * OSZ + O_BHV) = Mem.load Mint32 m pool (j * OSZ + O_BHV)) ->
  hs_tie ge pool m rs -> hs_tie ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K T j Hj (b & Hb & Lb). destruct (K j Hj) as (Hj0 & Er & Eb).
  rewrite Er. apply (T j Hj0). exists b. rewrite <- Eb. exact (conj Hb Lb).
Qed.

Lemma hs_tie_same : forall ge pool m m' rs,
  (forall j, runs ge pool m' j HSTARS = runs ge pool m j HSTARS) ->
  (forall j, In j (concat rs) ->
     Mem.load Mint32 m' pool (j * OSZ + O_BHV) = Mem.load Mint32 m pool (j * OSZ + O_BHV)) ->
  hs_tie ge pool m rs -> hs_tie ge pool m' rs.
Proof.
  intros ge pool m m' rs R B. apply hs_tie_ext. intros j Hj. exact (conj Hj (conj (R j) (B j Hj))).
Qed.

Lemma hsl_ok_ext : forall ge pool m m' rs rs',
  (forall j, In j (nth HS_LIST rs []) -> hsl_at ge pool m j -> In j (nth HS_LIST rs' []) /\ hsl_at ge pool m' j) ->
  (hs_tie ge pool m rs -> hs_tie ge pool m' rs') ->
  hsl_ok ge pool m rs -> hsl_ok ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K T ((j & Hj & C) & Tc).
  split; [ exists j; exact (K j Hj C) | exact (T Tc) ].
Qed.

Definition coin2_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (exists k, In k (concat rs) /\ coin2_at ge pool m k) /\ rcount_ok ge pool m rs /\ rc_tie ge pool m rs
  /\ hsl_ok ge pool m rs.

(* the keep: the cells the clause reads, unwritten *)
Lemma coin2_at_ext : forall ge pool m m' k,
  runs ge pool m' k REDS = runs ge pool m k REDS ->
  Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV) ->
  Mem.load Mfloat32 m' pool (k * OSZ + O_POSX) = Mem.load Mfloat32 m pool (k * OSZ + O_POSX) ->
  Mem.load Mfloat32 m' pool (k * OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OSZ + O_POSY) ->
  Mem.load Mfloat32 m' pool (k * OSZ + O_POSZ) = Mem.load Mfloat32 m pool (k * OSZ + O_POSZ) ->
  Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) ->
  Mem.load Mint32 m' pool (k * OSZ + O_INTSTAT) = Mem.load Mint32 m pool (k * OSZ + O_INTSTAT) ->
  coin2_at ge pool m k -> coin2_at ge pool m' k.
Proof.
  intros ge pool m m' k Rr Lb Lx Ly Lz Lf Ls (R & (b & Hb & B) & (Px & Py & Pz) & F & S).
  split; [ rewrite Rr; exact R | split; [ exists b; rewrite Lb; exact (conj Hb B) | ] ].
  split; [ unfold can_pos; rewrite Lx, Ly, Lz; exact (conj Px (conj Py Pz)) | ].
  split; [ rewrite Lf; exact F | rewrite Ls; exact S ].
Qed.

Lemma coin2_ok_ext : forall ge pool m m' rs rs',
  (forall k, In k (concat rs) -> coin2_at ge pool m k -> In k (concat rs') /\ coin2_at ge pool m' k) ->
  (rcount_ok ge pool m rs -> rcount_ok ge pool m' rs') ->
  (rc_tie ge pool m rs -> rc_tie ge pool m' rs') ->
  (hsl_ok ge pool m rs -> hsl_ok ge pool m' rs') ->
  coin2_ok ge pool m rs -> coin2_ok ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K R T H ((k & Hk & C) & Rc & Tc & Hc).
  split; [ exists k; exact (K k Hk C) | exact (conj (R Rc) (conj (T Tc) (H Hc))) ].
Qed.

(* the tie's keep: scripts, oBehavior and ring 6 membership kept *)
Lemma rc_tie_ext : forall ge pool m m' rs rs',
  (forall k, In k (concat rs') -> In k (concat rs) /\ runs ge pool m' k REDS = runs ge pool m k REDS
     /\ Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV)
     /\ (In k (nth RC_LIST rs []) -> In k (nth RC_LIST rs' []))) ->
  rc_tie ge pool m rs -> rc_tie ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K T k Hk Rk. destruct (K k Hk) as (Hk0 & Er & Eb & Hn).
  rewrite Er in Rk. destruct (T k Hk0 Rk) as ((b & Hb & Lb) & Hr).
  split; [ exists b; rewrite Eb; exact (conj Hb Lb) | exact (Hn Hr) ].
Qed.

(* the count's keeps (the parentObj premise of rc_pend_ext is unused
   since C5, kept so the keepers' calls stand) *)
Lemma rc_pend_ext : forall ge pool m m' j k,
  runs ge pool m' k REDS = runs ge pool m k REDS ->
  Mem.load Mint32 m' pool (k * OSZ + O_PARENT) = Mem.load Mint32 m pool (k * OSZ + O_PARENT) ->
  Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) ->
  Mem.load Mint32 m' pool (k * OSZ + O_INTSTAT) = Mem.load Mint32 m pool (k * OSZ + O_INTSTAT) ->
  rc_pend ge pool m' j k = rc_pend ge pool m j k.
Proof.
  intros ge pool m m' j k R _ F S. unfold rc_pend.
  rewrite R. unfold rc_done, ld32. rewrite !CM.load_eq, F, S. reflexivity.
Qed.

Lemma filter_len_mono : forall (A : Type) (p p' : A -> bool) l,
  (forall x, In x l -> p' x = true -> p x = true) ->
  (List.length (filter p' l) <= List.length (filter p l))%nat.
Proof.
  intros A p p' l. induction l as [| a l IH]; intros H; cbn [filter]; [ apply le_n | ].
  pose proof (IH (fun x Hx => H x (or_intror Hx))) as IH'.
  destruct (p' a) eqn:E'.
  - rewrite (H a (or_introl eq_refl) E'). cbn [List.length]. lia.
  - destruct (p a); cbn [List.length]; lia.
Qed.

(* a ring loses x (UnloadOw's shape: UnloadOw.concat_old / concat_new) *)
Lemma filter_len_del : forall (A : Type) (p p' : A -> bool) X l1 x l2 Y,
  (forall y, In y (X ++ (l1 ++ l2) ++ Y) -> p' y = true -> p y = true) ->
  (List.length (filter p' (X ++ (l1 ++ l2) ++ Y)) <= List.length (filter p (X ++ (l1 ++ x :: l2) ++ Y)))%nat.
Proof.
  intros A p p' X l1 x l2 Y H.
  assert (Hm : forall l, (forall y, In y l -> In y (X ++ (l1 ++ l2) ++ Y)) ->
                 (List.length (filter p' l) <= List.length (filter p l))%nat).
  { intros l Hl. apply filter_len_mono. intros y Hy. exact (H y (Hl y Hy)). }
  pose proof (Hm X ltac:(intros y Hy; apply in_or_app; left; exact Hy)) as H1.
  pose proof (Hm l1 ltac:(intros y Hy; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hy)) as H2.
  pose proof (Hm l2 ltac:(intros y Hy; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hy)) as H3.
  pose proof (Hm Y ltac:(intros y Hy; apply in_or_app; right; apply in_or_app; right; exact Hy)) as H4.
  rewrite !filter_app. cbn [filter]. destruct (p x); rewrite !app_length; cbn [List.length]; lia.
Qed.

Lemma rcount_ext : forall ge pool m m' rs rs', incl (concat rs') (concat rs) ->
  (forall j, runs ge pool m' j HSTARS = runs ge pool m j HSTARS) ->
  (forall j, Mem.load Mint32 m' pool (j * OSZ + O_HSCOUNT) = Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT)) ->
  (forall j, (List.length (filter (rc_pend ge pool m' j) (concat rs'))
              <= List.length (filter (rc_pend ge pool m j) (concat rs)))%nat) ->
  rcount_ok ge pool m rs -> rcount_ok ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' Hs Rh Lc Hl C j c Hj Rj Lj.
  rewrite Rh in Rj. rewrite Lc in Lj. pose proof (C j c (Hs j Hj) Rj Lj) as Hc.
  unfold rc_cnt in *. pose proof (Hl j) as L. lia.
Qed.

(* the keep of a frame that writes none of the count's cells (same rings) *)
Lemma rcount_same : forall ge pool m m' rs,
  (forall j, runs ge pool m' j HSTARS = runs ge pool m j HSTARS) ->
  (forall j, Mem.load Mint32 m' pool (j * OSZ + O_HSCOUNT) = Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT)) ->
  (forall k, In k (concat rs) -> runs ge pool m' k REDS = runs ge pool m k REDS) ->
  (forall k, In k (concat rs) ->
     Mem.load Mint32 m' pool (k * OSZ + O_PARENT) = Mem.load Mint32 m pool (k * OSZ + O_PARENT)) ->
  (forall k, In k (concat rs) ->
     Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) ->
  (forall k, In k (concat rs) ->
     Mem.load Mint32 m' pool (k * OSZ + O_INTSTAT) = Mem.load Mint32 m pool (k * OSZ + O_INTSTAT)) ->
  rcount_ok ge pool m rs -> rcount_ok ge pool m' rs.
Proof.
  intros ge pool m m' rs Rh Lc Rr Lp Lf Ls. apply (rcount_ext ge pool m m' rs rs (incl_refl _) Rh Lc).
  intros j. apply filter_len_mono. intros k Hk E.
  rewrite (rc_pend_ext ge pool m m' j k (Rr k Hk) (Lp k Hk) (Lf k Hk) (Ls k Hk)) in E. exact E.
Qed.

(* (2) the count bounds the counter while a coin is pending: coin #2
   (active, so not done) keeps EVERY hidden star's counter < 8 (C5: the
   count is parent-blind, so whichever star bhv_red_coin_init picks) *)
Lemma rcount_lt8 : forall ge pool m rs k j c,
  rcount_ok ge pool m rs -> In k (concat rs) -> runs ge pool m k REDS = true ->
  (exists f, Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one) ->
  In j (concat rs) -> runs ge pool m j HSTARS = true ->
  Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT) = Some (Vint c) -> Int.signed c < 8.
Proof.
  intros ge pool m rs k j c C Hk Rk (f & Lf & Ef) Hj Rj Lj.
  assert (P : rc_pend ge pool m j k = true).
  { assert (Hd : rc_done pool m k = false).
    { unfold rc_done, ld32. rewrite CM.load_eq, Lf, Ef.
      destruct (CM.load Mint32 m pool (k * OSZ + O_INTSTAT)) as [[]|]; reflexivity. }
    unfold rc_pend. rewrite Rk, Hd. reflexivity. }
  assert (L : (1 <= List.length (filter (rc_pend ge pool m j) (concat rs)))%nat).
  { assert (Hi : In k (filter (rc_pend ge pool m j) (concat rs))) by (apply filter_In; exact (conj Hk P)).
    destruct (filter (rc_pend ge pool m j) (concat rs)) as [| a l]; [ destruct Hi | cbn [List.length]; lia ]. }
  pose proof (C j c Hj Rj Lj) as H. unfold rc_cnt in H. lia.
Qed.

Lemma filter_len_drop : forall (A : Type) (p p1 : A -> bool) l x,
  NoDup l -> In x l -> p x = true -> p1 x = false ->
  (forall y, In y l -> y <> x -> p1 y = true -> p y = true) ->
  (List.length (filter p1 l) + 1 <= List.length (filter p l))%nat.
Proof.
  intros A p p1 l. induction l as [| a l IH]; intros x Nd Hx Px P1x H; [ destruct Hx | ].
  inversion Nd as [| a' l' Na Nd' ]; subst a' l'.
  cbn [filter]. destruct Hx as [<- | Hx].
  - rewrite Px, P1x. cbn [List.length].
    assert (M : (List.length (filter p1 l) <= List.length (filter p l))%nat).
    { apply filter_len_mono. intros y Hy E. apply (H y (or_intror Hy)); [ | exact E ].
      intros Q. subst. exact (Na Hy). }
    lia.
  - assert (Na' : a <> x) by (intros Q; subst; exact (Na Hx)).
    pose proof (IH x Nd' Hx Px P1x (fun y Hy Ne E => H y (or_intror Hy) Ne E)) as IH'.
    destruct (p1 a) eqn:E1.
    + rewrite (H a (or_introl eq_refl) Na' E1). cbn [List.length]. lia.
    + destruct (p a); cbn [List.length]; lia.
Qed.

(* THE COUNT IS INDUCTIVE ACROSS bhv_red_coin_loop's STORES (the FOUND
   7 -> 8 case): coin k has INTERACTED set and parentObj slot j0; the
   loop stores j0's counter := c0 + 1 (Oadd tint), coin_collected stores
   k's activeFlags := 0 and the loop k's oInteractStatus := 0; nothing
   else the count reads changes.  Then the count still holds.  This is
   the arithmetic core only: the site's keep (native_res at ("bhvRedCoin",
   10, "bhv_red_coin_loop"): every clause, through coin_collected's
   spawn_object, spawn_orange_number, play_sound) stays OPEN. *)
Lemma rc_loop_step : forall ge pool m m1 rs k j0 c0,
  NoDup (concat rs) -> rcount_ok ge pool m rs -> In k (concat rs) -> runs ge pool m k REDS = true ->
  (exists s, Mem.load Mint32 m pool (k * OSZ + O_INTSTAT) = Some (Vint s) /\ Int.and s INTERACTED <> Int.zero) ->
  Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (slot_v pool j0) ->
  Mem.load Mint32 m pool (j0 * OSZ + O_HSCOUNT) = Some (Vint c0) ->
  Mem.load Mint32 m1 pool (j0 * OSZ + O_HSCOUNT) = Some (Vint (Int.add c0 Int.one)) ->
  (forall j, j <> j0 -> Mem.load Mint32 m1 pool (j * OSZ + O_HSCOUNT) = Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT)) ->
  Mem.load Mint16signed m1 pool (k * OSZ + O_FLAGS) = Some (Vint Int.zero) ->
  Mem.load Mint32 m1 pool (k * OSZ + O_INTSTAT) = Some (Vint Int.zero) ->
  (forall j, runs ge pool m1 j HSTARS = runs ge pool m j HSTARS) ->
  (forall x, runs ge pool m1 x REDS = runs ge pool m x REDS) ->
  (forall x, Mem.load Mint32 m1 pool (x * OSZ + O_PARENT) = Mem.load Mint32 m pool (x * OSZ + O_PARENT)) ->
  (forall x, x <> k ->
     Mem.load Mint16signed m1 pool (x * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (x * OSZ + O_FLAGS)
     /\ Mem.load Mint32 m1 pool (x * OSZ + O_INTSTAT) = Mem.load Mint32 m pool (x * OSZ + O_INTSTAT)) ->
  rcount_ok ge pool m1 rs.
Proof.
  intros ge pool m m1 rs k j0 c0 Nd C Hk Rk (s & Ls & Es) Lp Lc0 Lc1 Lcj Lf1 Ls1 Rh Rr Lpx Lfx j c Hj Rj Lj.
  (* k is done in m1, and the other slots' pending bits are m's *)
  assert (D1 : forall j', rc_pend ge pool m1 j' k = false).
  { intros j'. assert (Hd1 : rc_done pool m1 k = true).
    { unfold rc_done, ld32. rewrite !CM.load_eq, Lf1, Ls1. reflexivity. }
    unfold rc_pend. rewrite Hd1. cbn [negb]. rewrite andb_false_r. reflexivity. }
  assert (Px : forall j' x, x <> k -> rc_pend ge pool m1 j' x = rc_pend ge pool m j' x).
  { intros j' x Nx. destruct (Lfx x Nx) as (F & S). exact (rc_pend_ext ge pool m m1 j' x (Rr x) (Lpx x) F S). }
  assert (Sub : forall j', (List.length (filter (rc_pend ge pool m1 j') (concat rs))
                            <= List.length (filter (rc_pend ge pool m j') (concat rs)))%nat).
  { intros j'. apply filter_len_mono. intros x _ E.
    destruct (Z.eq_dec x k) as [-> | Nx]; [ rewrite D1 in E; discriminate E | rewrite <- (Px j' x Nx); exact E ]. }
  rewrite Rh in Rj. unfold rc_cnt.
  destruct (Z.eq_dec j j0) as [-> | Nj].
  - rewrite Lc1 in Lj. injection Lj as <-.
    assert (Pk : rc_pend ge pool m j0 k = true).
    { assert (Hd : rc_done pool m k = false).
      { unfold rc_done, ld32. rewrite !CM.load_eq, Ls.
        destruct (Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) as [[| f | | | |] |]; try reflexivity.
        destruct (Int.eq (Int.and f Int.one) Int.zero); [ | reflexivity ]. cbn [andb].
        destruct (Int.eq (Int.and s INTERACTED) Int.zero) eqn:E; [ | reflexivity ].
        exfalso. apply Es. exact (Int.same_if_eq _ _ E). }
      unfold rc_pend. rewrite Rk, Hd. reflexivity. }
    assert (Dr : (List.length (filter (rc_pend ge pool m1 j0) (concat rs)) + 1
                  <= List.length (filter (rc_pend ge pool m j0) (concat rs)))%nat).
    { apply (filter_len_drop Z _ _ (concat rs) k Nd Hk Pk (D1 j0)).
      intros y _ Ny E. rewrite <- (Px j0 y Ny). exact E. }
    pose proof (C j0 c0 Hj Rj Lc0) as B. unfold rc_cnt in B.
    assert (Hs : Int.signed (Int.add c0 Int.one) = Int.signed c0 + 1).
    { rewrite Int.add_signed. apply Int.signed_repr.
      pose proof (Int.signed_range c0) as Rg. change (Int.signed Int.one) with 1.
      assert (Int.signed c0 <= 7) by lia. change Int.max_signed with 2147483647 in *. lia. }
    rewrite Hs. lia.
  - rewrite (Lcj j Nj) in Lj. pose proof (C j c Hj Rj Lj) as B. unfold rc_cnt in B.
    pose proof (Sub j) as S. lia.
Qed.

Lemma coin2_lt8 : forall ge pool m rs, coin2_ok ge pool m rs ->
  exists k, In k (concat rs) /\ coin2_at ge pool m k
    /\ forall j c, In j (concat rs) -> runs ge pool m j HSTARS = true ->
         Mem.load Mint32 m pool (j * OSZ + O_HSCOUNT) = Some (Vint c) -> Int.signed c < 8.
Proof.
  intros ge pool m rs ((k & Hk & Ck) & R & _). exists k. split; [ exact Hk | split; [ exact Ck | ] ].
  intros j c Hj Rj Lj. destruct Ck as (Rk & _ & _ & F & _).
  exact (rcount_lt8 ge pool m rs k j c R Hk Rk F Hj Rj Lj).
Qed.

(* the position is the level's: WMotR's macro list holds eight bhvRedCoin
   objects, the second at (C2X, C2Y, C2Z) *)
Definition red_macros : list (Z * Z * Z) :=
  map (fun o => (m_x o, m_y o, m_z o)) (filter (fun o => Pos.eqb (bhv_of o) REDS) wmotr_macro_objs).

Lemma coin2_macro : List.length red_macros = 8%nat /\ nth 1 red_macros (0, 0, 0) = (C2X, C2Y, C2Z).
Proof. split; vm_compute; reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* MC2 (2026-12-24): NO ENTRY OF MARIO'S COLLIDED LIST IS RED COIN #2.    *)
(*   mc2_ok: for each of the first numCollidedObjs collidedObjs cells of   *)
(*   gMarioObject's slot that names a slot running bhvRedCoin, that slot's *)
(*   oPosY is not 3140.  Not the cells past the count: allocate_object     *)
(*   resets only the count, so they hold the slot's previous owner's list. *)
(*   PROVED at the detection pass from contact                             *)
(*   (CollWalk.partner_nc2, RedLow).   WHY: without it obj_w held of a memory *)
(*   whose list names coin #2, where the real interact_coin sets its       *)
(*   INTERACTED bit, so native_res_on at bhvMario@9 was FALSE there.       *)
(*   ASKED of native_res_on; PostKeep, the bulk natives (GsfrKeep) and    *)
(*   the code before the script (PreKeep) keep it.  Boot: ow_chk (mc2_b).  *)
(* ---------------------------------------------------------------------- *)
(* 2026-12-28, THE SECOND HALF: a collided pole or cannon base (by its
   interact type) has activeFlags bit 0, so it is LISTED (a free slot has 0:
   ow_free_off) and runs its script (ow_pin): pty_listed.  WHY: without it a
   phantom list named a FREE slot with a pole's fields, Mario grabbed it, and
   tie_ok failed: native_res_on at bhvMario@9 was FALSE there.  NOT "every
   slot with a pole's type is listed": false in the real game, where
   clear_objects leaves the fields of an earlier level's pole.
   KEPT: the detection pass (partners are listed: pin_ok, pca_ok), the
   unload (pca_ok), a spawn (the child is active).  Boot: ow_chk (mc2_b). *)
Definition pty (pool : block) (m : mem) (j : Z) : Prop :=
  exists t, Mem.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE) = Some (Vint t)
    /\ (Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE).
Definition off0 (pool : block) (m : mem) (j : Z) : Prop :=
  exists f, Mem.load Mint16signed m pool (j * OSZ + O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.zero.
Lemma off0_zero : forall pool m j,
  Mem.load Mint16signed m pool (j * OSZ + O_FLAGS) = Some (Vint Int.zero) -> off0 pool m j.
Proof. intros pool m j L. exists Int.zero. split; [ exact L | apply Int.and_zero_l ]. Qed.

Lemma pty_eq : forall pool m m' j,
  Mem.load Mint32 m' pool (j * OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE) ->
  pty pool m' j -> pty pool m j.
Proof. intros pool m m' j E (t & L & H). exists t. rewrite <- E. exact (conj L H). Qed.

Definition nc2 (ge : genv) (pool : block) (m : mem) (j : Z) : Prop :=
  (runs ge pool m j REDS = true -> Mem.load Mfloat32 m pool (j * OSZ + O_POSY) <> Some (f32z C2Y))
  /\ (pty pool m j -> ~ off0 pool m j)
  (* 2026-12-28 (P16): a pole, whether or not its script has set its type,
     is not a high one: its first update sets the type while Mario's list
     may already hold it *)
  /\ (runs ge pool m j POLES = true -> forall b, 2957 <= b <= 16777216 ->
       Mem.load Mfloat32 m pool (j * OSZ + O_POSY) <> Some (f32z b)).

(* a listed pole / cannon, by type, is active *)
Lemma pty_active : forall ge pool m rs j, pin_ok ge pool m rs -> pca_ok ge pool m rs ->
  In j (concat rs) -> pty pool m j -> ~ off0 pool m j.
Proof.
  intros ge pool m rs j P A Hj (t & Lt & Ht) (f0 & L0 & E0). destruct (P j Hj) as (T & _). destruct (T t Lt) as (Tp & Tc & _).
  assert (R : pc_run ge pool m j) by (destruct Ht as [E | E]; [ left; exact (Tp E) | right; exact (Tc E) ]).
  destruct (A j Hj R) as (f & Lf & Ef). rewrite Lf in L0. injection L0 as <-.
  rewrite Ef in E0. discriminate E0.
Qed.

(* the use: such a slot is in the lists and runs its script *)
Lemma pty_listed : forall ge pool m rs fs j, 0 <= j < NSLOT ->
  (forall k, 0 <= k < NSLOT -> In k (concat rs) \/ In k fs) ->
  (forall k, In k fs -> off0 pool m k) -> pin_ok ge pool m rs ->
  nc2 ge pool m j -> pty pool m j -> In j (concat rs) /\ pc_run ge pool m j.
Proof.
  intros ge pool m rs fs j Hj Cov F P (_ & N & _) T. destruct (Cov j Hj) as [I | I]; [ | contradiction (N T (F j I)) ].
  split; [ exact I | ]. destruct T as (t & Lt & Ht). destruct (P j I) as (T & _). destruct (T t Lt) as (Tp & Tc & _).
  destruct Ht as [E | E]; [ left; exact (Tp E) | right; exact (Tc E) ].
Qed.

(* cell i of slot k's collided list counts *)
Definition coll_in (pool : block) (m : mem) (k i : Z) : Prop :=
  exists n, Mem.load Mint16signed m pool (k * OSZ + O_NCOLL) = Some (Vint n) /\ i < Int.signed n.
Lemma coll_in_eq : forall pool m m' k i,
  Mem.load Mint16signed m' pool (k * OSZ + O_NCOLL) = Mem.load Mint16signed m pool (k * OSZ + O_NCOLL) ->
  coll_in pool m' k i -> coll_in pool m k i.
Proof. intros pool m m' k i E (n & L & H). exists n. rewrite <- E. exact (conj L H). Qed.
Definition mc2_ok (ge : genv) (pool gmo : block) (m : mem) : Prop :=
  forall k i j, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    0 <= i < 4 -> coll_in pool m k i -> 0 <= j < NSLOT ->
    Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) = Some (slot_v pool j) -> nc2 ge pool m j.

(* what a change does to the list: an entry is old, or not coin #2 *)
Definition lst_keep (ge : genv) (pool gmo : block) (m m' : mem) : Prop :=
  forall k i j, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    0 <= i < 4 -> coll_in pool m' k i -> 0 <= j < NSLOT ->
    Mem.load Mint32 m' pool (k * OSZ + O_COLLS + 4 * i) = Some (slot_v pool j) ->
    (coll_in pool m k i /\ Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) = Some (slot_v pool j)) \/ nc2 ge pool m j.

Lemma lst_same : forall ge pool gmo m m',
  (forall k i, 0 <= k < NSLOT -> 0 <= i < 4 ->
     Mem.load Mint32 m' pool (k * OSZ + O_COLLS + 4 * i) = Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i)) ->
  (forall k, 0 <= k < NSLOT ->
     Mem.load Mint16signed m' pool (k * OSZ + O_NCOLL) = Mem.load Mint16signed m pool (k * OSZ + O_NCOLL)) ->
  lst_keep ge pool gmo m m'.
Proof.
  intros ge pool gmo m m' L N k i j Hk _ Hi Hn _ H. left.
  split; [ exact (coll_in_eq pool m m' k i (N k Hk) Hn) | rewrite <- (L k i Hk Hi); exact H ].
Qed.

(* THE KEEPER *)
Lemma mc2_keep : forall ge pool gmo m m',
  Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0 ->
  lst_keep ge pool gmo m m' ->
  (forall j s, 0 <= j < NSLOT -> s = REDS \/ s = POLES -> runs ge pool m' j s = true -> runs ge pool m j s = true
     /\ Mem.load Mfloat32 m' pool (j * OSZ + O_POSY) = Mem.load Mfloat32 m pool (j * OSZ + O_POSY)) ->
  (forall j, 0 <= j < NSLOT -> pty pool m' j -> off0 pool m' j -> pty pool m j /\ off0 pool m j) ->
  mc2_ok ge pool gmo m -> mc2_ok ge pool gmo m'.
Proof.
  intros ge pool gmo m m' Kg KL KR KT C k i j Hk Lg Hi Hn Hj Le. rewrite Kg in Lg.
  assert (N : nc2 ge pool m j)
    by (destruct (KL k i j Hk Lg Hi Hn Hj Le) as [(N0 & L0) | N]; [ exact (C k i j Hk Lg Hi N0 Hj L0) | exact N ]).
  destruct N as (N1 & N2 & N3). split; [ | split ].
  - intros R. destruct (KR j REDS Hj (or_introl eq_refl) R) as (R0 & Ly). rewrite Ly. exact (N1 R0).
  - intros T F. destruct (KT j Hj T F) as (T0 & F0). exact (N2 T0 F0).
  - intros R. destruct (KR j POLES Hj (or_intror eq_refl) R) as (R0 & Ly). rewrite Ly. exact (N3 R0).
Qed.

(* the usual case: both cells of every slot are kept *)
Lemma pty_same : forall pool m m',
  (forall j, Mem.load Mint32 m' pool (j * OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE)) ->
  (forall j, Mem.load Mint16signed m' pool (j * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (j * OSZ + O_FLAGS)) ->
  forall j, 0 <= j < NSLOT -> pty pool m' j -> off0 pool m' j -> pty pool m j /\ off0 pool m j.
Proof.
  intros pool m m' ET EF j _ T F. split; [ exact (pty_eq pool m m' j (ET j) T) | ].
  unfold off0 in *. rewrite <- (EF j). exact F.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3k. BHV (2026-12-24): a listed slot's oBehavior (@524) is the address  *)
(*     of a live script, and bhvHauntedChair / bhvMadPiano /              *)
(*     bhvMessagePanel (the three bhv_cmd_begin compares it with) are     *)
(*     linked blocks whose first word is there.  BH3 also has             *)
(*     bhvBowserCourseRedCoinStar, whose first word is BEGIN(OBJ_LIST_    *)
(*     LEVEL): bhv_red_coin_init reads the list number there when its     *)
(*     search for the hidden star fails (no game code stores to a         *)
(*     script).  Boot: ow_chk (bhv_b, bh3_b).  create_object stores the pointer; cur_obj_set_behavior    *)
(*     only sets bhvYellowCoin here (live).  Read by BhvStep.begin_ok     *)
(*     (ObjStep.begin_g).  The open rows of the dispatch loop get the     *)
(*     fact at their end memory as a premise (ObjRows.BW): it is PROVED   *)
(*     from their footprints, not asked.                                  *)
(* ---------------------------------------------------------------------- *)
Definition BH3 : list ident :=
  [behavior_data._bhvHauntedChair; behavior_data._bhvMadPiano; behavior_data._bhvMessagePanel;
   behavior_data._bhvBowserCourseRedCoinStar].

Lemma bh3_not_live : forallb (fun x => negb (existsb (Pos.eqb x) live_bhvs)) BH3 = true.
Proof. vm_compute. reflexivity. Qed.

(* the live scripts proper: live_bhvs also holds a few data symbols the
   closure walked over (two meshes, five animation tables), no behavior *)
Definition is_scr (x : ident) : bool := match BhvVM.words x with Init_int32 _ :: _ => true | _ => false end.
Definition bhv_ids : list ident := filter is_scr live_bhvs.

(* PERF TRAP: any conversion of `In x bhv_ids` with `In x (filter ..)`
   evaluates the lists; go by the equation *)
Lemma bhv_ids_eq : bhv_ids = filter is_scr live_bhvs.
Proof. unfold bhv_ids. exact eq_refl. Qed.
Lemma bhv_ids_in : forall x, In x bhv_ids -> In x live_bhvs /\ is_scr x = true.
Proof. intros x Hx. rewrite bhv_ids_eq in Hx. exact (proj1 (filter_In is_scr x live_bhvs) Hx). Qed.

Lemma bhv_ids_scr_b : forallb (fun x => existsb (Pos.eqb x) (map BhvVM.v_s BhvVM.vm_tab)) bhv_ids = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bhv_ids_ok : forall x, In x bhv_ids -> In x (map BhvVM.v_s BhvVM.vm_tab)
  /\ exists n, nth_error (BhvVM.words x) 0 = Some (Init_int32 n).
Proof.
  intros x Hx. split; [ exact (forallb_existsb_incl _ _ bhv_ids_scr_b x Hx) | ].
  destruct (bhv_ids_in x Hx) as (_ & H). unfold is_scr in H. destruct (BhvVM.words x) as [| d l]; [ discriminate H | ].
  destruct d; try discriminate H. eexists. reflexivity.
Qed.

(* BH3 is not among them *)
Lemma bhv_ids_n3 : forall x y, In x bhv_ids -> In y BH3 -> y <> x.
Proof.
  intros x y Hx Hy ->. pose proof (proj1 (bhv_ids_in x Hx)) as Hl. clear Hx.
  pose proof (proj1 (forallb_forall _ _) bh3_not_live x Hy) as A. cbv beta in A.
  apply negb_true_iff in A.
  assert (B : existsb (Pos.eqb x) live_bhvs = true) by (apply existsb_exists; exists x; split; [ exact Hl | apply Pos.eqb_refl ]).
  rewrite B in A. discriminate A.
Qed.

(* cur_obj_set_behavior's one argument here is one of them *)
Lemma ycoin_bhv : existsb (Pos.eqb behavior_data._bhvYellowCoin) bhv_ids = true.
Proof. vm_compute. reflexivity. Qed.

Definition bhv_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  exists id, In id bhv_ids /\ is_bhv ge pool m k id.

Definition bh3_ok (ge : genv) (m : mem) : Prop :=
  forall id, In id BH3 -> exists b v, Genv.find_symbol ge id = Some b /\ Mem.load Mint32 m b 0 = Some v
    /\ (id = behavior_data._bhvBowserCourseRedCoinStar -> v = Vint (Int.repr 393216)).

(* the three bhv_cmd_begin compares with *)
Lemma bh3_three : forall x,
  In x [behavior_data._bhvHauntedChair; behavior_data._bhvMadPiano; behavior_data._bhvMessagePanel] -> In x BH3.
Proof. intros x [H | [H | [H | []]]]; [ left | right; left | right; right; left ]; exact H. Qed.

Lemma bh3_rcs : forall (ge : genv) m b, bh3_ok ge m ->
  Genv.find_symbol ge behavior_data._bhvBowserCourseRedCoinStar = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)).
Proof.
  intros ge m b H Hs. destruct (H _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as (b' & v & Hs' & L & V).
  rewrite Hs in Hs'. injection Hs' as <-. rewrite (V eq_refl) in L. exact L.
Qed.

Definition bhv_w (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall k, In k (concat rs) -> bhv_at ge pool m k) /\ bh3_ok ge m.

Lemma bhv_at_eq : forall (ge : genv) pool m m' k,
  Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV) ->
  bhv_at ge pool m k -> bhv_at ge pool m' k.
Proof.
  intros ge pool m m' k L (id & Hin & b & Hs & H). exists id. split; [ exact Hin | ].
  exists b. split; [ exact Hs | rewrite L; exact H ].
Qed.

Lemma bh3_ok_ext : forall (ge : genv) m m',
  (forall s b, In s BH3 -> Genv.find_symbol ge s = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) ->
  bh3_ok ge m -> bh3_ok ge m'.
Proof.
  intros ge m m' K H id Hin. destruct (H id Hin) as (b & v & Hs & L & V). exists b, v.
  split; [ exact Hs | split; [ rewrite (K id b Hin Hs); exact L | exact V ] ].
Qed.

Lemma bhv_w_ext : forall (ge : genv) pool m m' rs rs',
  (forall k, In k (concat rs') -> In k (concat rs)
     /\ Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV)) ->
  (forall s b, In s BH3 -> Genv.find_symbol ge s = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) ->
  bhv_w ge pool m rs -> bhv_w ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' K K3 (H & H3). split; [ | exact (bh3_ok_ext ge m m' K3 H3) ].
  intros k Hk. destruct (K k Hk) as (Hk0 & L). exact (bhv_at_eq ge pool m m' k L (H k Hk0)).
Qed.

(* ---------------------------------------------------------------------- *)
(* 3l. FLG (2026-12-25): NO MOVING FLAG AT A PINNED SCRIPT.  A listed     *)
(*     slot running one of flg_ids has oFlags (field 1, @140) off msk.    *)
(*     cur_obj_update's tail (BhvStep.COU_POST) moves oPos when oFlags    *)
(*     has a bit of 0x206 (MOVE_XZ_USING_FVEL, MOVE_Y_WITH_TERMINAL_VEL,  *)
(*     TRANSFORM_RELATIVE_TO_PARENT) and stores throwMatrix at 0x800      *)
(*     (SET_THROW_MATRIX_FROM_TRANSFORM): 0xA06.  Mario's slot also has   *)
(*     bit 0 (UPDATE_GFX_POS_AND_ANGLE) clear: 0xA07.  Read by            *)
(*     PostKeep.  Boot: ow_chk (flg_slot_b).  Censuses: ObjFlags.v.       *)
(* ---------------------------------------------------------------------- *)
Definition O_OFLAGS : Z := 140.              (* rawData[1], oFlags *)
Definition MOVES : int := Int.repr 2566.     (* 0xA06 *)
Definition MOVES0 : int := Int.repr 2567.    (* 0xA07 *)
Definition msk (s : ident) : int := if Pos.eqb s MARIOS then MOVES0 else MOVES.

(* every script of BhvStep.sp_scripts (ObjFlags.flg_sp): the two boxes too,
   though no clause reads their position, because a slot Mario USES is only
   known to run a special script (ow_tie) and PhiW reads its oPosY *)
(* 2026-12-28 (P14, P15): and the scripts whose HEIGHT fix_at pins.  The
   first four move by object_step only, the splash not at all.  All five are
   turn scripts (TurnTab): their whole update is an open row. *)
Definition WSPL : ident := behavior_data._bhvWaterSplash.
Definition H1SP : ident := behavior_data._bhvHidden1UpInPoleSpawner.
Definition sink_ids : list ident :=
  [behavior_data._bhv1UpWalking; behavior_data._bhvWingCap; behavior_data._bhvHidden1UpInPole; H1SP; WSPL].
Definition flg_ids : list ident :=
  [REDS; HSTARS; POLES; CANS; LIDS; MARIOS; BOXS; behavior_data._bhvJumpingBox;
   behavior_data._bhv1UpWalking; behavior_data._bhvWingCap; behavior_data._bhvHidden1UpInPole; H1SP; WSPL].

(* The three that call object_step have a finite oVelY (176) and oGravity (228): else the sum could be NaN, which
   no floor test snaps. *)
Definition vel_ids : list ident :=
  [behavior_data._bhv1UpWalking; behavior_data._bhvWingCap; behavior_data._bhvHidden1UpInPole].
Definition fin_at (pool : block) (m : mem) (o : Z) : Prop :=
  exists f, Mem.load Mfloat32 m pool o = Some (Vsingle f) /\ Binary.is_finite 24 128 f = true.
Definition fin_b (pool : block) (m : mem) (o : Z) : bool :=
  match CM.load Mfloat32 m pool o with Some (Vsingle f) => Binary.is_finite 24 128 f | _ => false end.
Definition vel_at (pool : block) (m : mem) (k : Z) : Prop := fin_at pool m (k * OSZ + 176) /\ fin_at pool m (k * OSZ + 228).
Definition flg_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall s, In s flg_ids -> runs ge pool m k s = true ->
    (exists f, Mem.load Mint32 m pool (k * OSZ + O_OFLAGS) = Some (Vint f) /\ Int.and f (msk s) = Int.zero)
    /\ (In s vel_ids -> vel_at pool m k).
(* the cells flg_at reads *)
Definition flg_same (pool : block) (m m' : mem) (k : Z) : Prop :=
  Mem.load Mint32 m' pool (k * OSZ + O_OFLAGS) = Mem.load Mint32 m pool (k * OSZ + O_OFLAGS)
  /\ Mem.load Mfloat32 m' pool (k * OSZ + 176) = Mem.load Mfloat32 m pool (k * OSZ + 176)
  /\ Mem.load Mfloat32 m' pool (k * OSZ + 228) = Mem.load Mfloat32 m pool (k * OSZ + 228).
Lemma vel_flg : forall s, In s vel_ids -> In s flg_ids.
Proof. intros s H. do 8 right. exact (in_or_app vel_ids [H1SP; WSPL] s (or_introl H)). Qed.
Lemma vel_sink : forall s, In s vel_ids -> In s sink_ids.
Proof. intros s H. exact (in_or_app vel_ids [H1SP; WSPL] s (or_introl H)). Qed.
Lemma fin_b_sound : forall pool m o, fin_b pool m o = true -> fin_at pool m o.
Proof.
  intros pool m o H. unfold fin_b in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mfloat32 m pool o) as [[| | | | f |]|] eqn:E; try discriminate H. exists f. exact (conj E H).
Qed.

Definition flg_slot_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  forallb (fun s => negb (runs ge pool m k s)
  || match CM.load Mint32 m pool (k * OSZ + O_OFLAGS) with
     | Some (Vint f) => Int.eq (Int.and f (msk s)) Int.zero
     | _ => false
     end) flg_ids
  && forallb (fun s => negb (runs ge pool m k s) || fin_b pool m (k * OSZ + 176) && fin_b pool m (k * OSZ + 228)) vel_ids.

Lemma flg_slot_b_sound : forall (ge : genv) pool m k, flg_slot_b ge pool m k = true -> flg_at ge pool m k.
Proof.
  intros ge pool m k H s Hs R. unfold flg_slot_b in H. apply andb_prop in H as [H HV]. split.
  2: { intros Iv. pose proof (proj1 (forallb_forall _ _) HV s Iv) as E. cbv beta in E. rewrite R in E. cbn [negb orb] in E.
    apply andb_prop in E as [E1 E2]. exact (conj (fin_b_sound _ _ _ E1) (fin_b_sound _ _ _ E2)). }
  rewrite forallb_forall in H. specialize (H s Hs). cbv beta in H. rewrite R in H. cbn [negb orb] in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_OFLAGS)) as [[| f | | | |] |]; try discriminate H.
  exists f. split; [ reflexivity | apply Int.same_if_eq; exact H ].
Qed.

(* a slot whose script (among flg_ids) and cells are unchanged *)
Lemma flg_at_ext : forall (ge : genv) pool m m' k,
  (forall s, In s flg_ids -> runs ge pool m' k s = true -> runs ge pool m k s = true) ->
  Mem.load Mint32 m' pool (k * OSZ + O_OFLAGS) = Mem.load Mint32 m pool (k * OSZ + O_OFLAGS) ->
  (forall s, In s vel_ids -> runs ge pool m k s = true ->
     Mem.load Mfloat32 m' pool (k * OSZ + 176) = Mem.load Mfloat32 m pool (k * OSZ + 176)
     /\ Mem.load Mfloat32 m' pool (k * OSZ + 228) = Mem.load Mfloat32 m pool (k * OSZ + 228)) ->
  flg_at ge pool m k -> flg_at ge pool m' k.
Proof.
  intros ge pool m m' k R L V H s Hs Rs. destruct (H s Hs (R s Hs Rs)) as (F & W). rewrite L. split; [ exact F | intros Iv ].
  destruct (V s Iv (R s Hs Rs)) as (L1 & L2). unfold vel_at, fin_at. rewrite L1, L2. exact (W Iv).
Qed.
Lemma flg_at_same : forall (ge : genv) pool m m' k,
  (forall s, In s flg_ids -> runs ge pool m' k s = true -> runs ge pool m k s = true) ->
  flg_same pool m m' k -> flg_at ge pool m k -> flg_at ge pool m' k.
Proof. intros ge pool m m' k R (L & V) H. exact (flg_at_ext ge pool m m' k R L (fun _ _ _ => V) H). Qed.

(* a slot running none of the scripts, whatever its oFlags *)
Lemma flg_other : forall (ge : genv) pool m k, (forall s, In s flg_ids -> runs ge pool m k s = false) -> flg_at ge pool m k.
Proof. intros ge pool m k N s Hs R. rewrite (N s Hs) in R. discriminate R. Qed.


(* ---------------------------------------------------------------------- *)
(* NODE24 (2026-12-26): every pool slot's header.gfx.node.type (bytes 0-1)  *)
(* is 24 (GRAPH_NODE_TYPE_OBJECT), free slots too.  TRUTH: clear_objects    *)
(* sets it at the area load, and no walked store reaches the two bytes      *)
(* (the protected windows ObjFrame.XBn, SlotHole.SPW, ObjCreate.KP hold     *)
(* them).  Used by the terrain counter row (CtrRow): with a number there    *)
(* the slot's first word is no pointer into the surface pools.              *)
(* Boot: ow_chk (node24_b).                                                 *)
(* ---------------------------------------------------------------------- *)
Definition node24 (pool : block) (m : mem) : Prop :=
  forall k, 0 <= k < NSLOT -> Mem.load Mint16signed m pool (k * OSZ) = Some (Vint (Int.repr 24)).
Definition node24_b (pool : block) (m : mem) : bool :=
  forallb (fun k => match CM.load Mint16signed m pool (k * OSZ) with Some (Vint i) => Int.eq i (Int.repr 24) | _ => false end)
    (map Z.of_nat (seq 0 240)).
Lemma node24_b_sound : forall pool m, node24_b pool m = true -> node24 pool m.
Proof.
  intros pool m H k Hk. change NSLOT with 240 in Hk.
  assert (Hin : In k (map Z.of_nat (seq 0 240))).
  { rewrite <- (Z2Nat.id k) by lia. apply in_map, in_seq. lia. }
  pose proof (proj1 (forallb_forall _ _) H k Hin) as E. cbv beta in E. rewrite CM.load_eq in E.
  destruct (Mem.load Mint16signed m pool (k * OSZ)) as [[| i | | | |]|]; try discriminate E.
  apply Int.same_if_eq in E. subst i. reflexivity.
Qed.
Lemma node24_ext : forall pool m m',
  (forall k, 0 <= k < NSLOT -> Mem.load Mint16signed m' pool (k * OSZ + 0) = Mem.load Mint16signed m pool (k * OSZ + 0)) ->
  node24 pool m -> node24 pool m'.
Proof. intros pool m m' E H k Hk. pose proof (E k Hk) as X. rewrite Z.add_0_r in X. rewrite X. exact (H k Hk). Qed.

(* ---------------------------------------------------------------------- *)
(* 3m. FIX (2026-12-28): four facts about listed slots that open native   *)
(*     rows need (phantoms P2, P5, P6, P9: without them an obj_w memory   *)
(*     the game never reaches broke the row).                             *)
(*   P2  the exclamation box and the cannon lid have angle velocity 0     *)
(*       (allocate_object zeroes it, neither script nor native writes it):*)
(*       their load makes surfaces name them (surf_obj_ok).               *)
(*   P5  a slot running bhvHiddenRedCoinStar has that oBehavior (hs_tie's *)
(*       converse; cur_obj_set_behavior is called by coin scripts only):  *)
(*       else the 1up pole trigger counts in the star's counter word.     *)
(*   P17 likewise bhvCannon: its native sets oAction 6, and act_ok's      *)
(*       bound goes by oBehavior (7 for the cannon, 6 for the box).       *)
(*       Likewise bhvMario: a native that looks an object up by oBehavior *)
(*       (the pole's 1-Up trigger) must not find Mario's slot.            *)
(*   P6  the parent of a bhvCoinFormationSpawn slot does not run the star *)
(*       (its parent is its coin formation): bhv_coin_formation_spawn     *)
(*       ORs into the parent's word 27, the star's counter.  Nor is that  *)
(*       parent Mario's slot.                                             *)
(*   P9  a red coin's gfx.scale[1] (@48) is 1.0f (geo_obj_init; no red    *)
(*       coin code scales): obj_set_hitbox multiplies by it.              *)
(*   P14, P15 (sink_at): HEIGHTS.  A water splash stands at -11000, the   *)
(*       level's "no water" height, or has not run yet (timer 0, command  *)
(*       at word 0: its first native then puts it there); above -10000 it *)
(*       would spawn droplets.  A walking 1-Up, a wing cap and the hidden *)
(*       1-Up of the pole are at -9000 or above: object_step snaps them   *)
(*       up to a floor (none is below -8191), and off every floor leaves  *)
(*       the height alone; below -10050 it would spawn a bubble.  The     *)
(*       hidden 1-Up's spawner is at -8191 or above: its child starts at  *)
(*       most 50 below it (the offset (0, 50, 0) turned by its angles).   *)
(*       A droplet or a bubble in list 12 breaks ow_dry12.  The height    *)
(*       is finite: object_step casts it to an integer.                   *)
(*   P20 (star_par): at most one listed slot runs bhvHiddenRedCoinStar,   *)
(*       and a listed red coin whose parentObj slot runs it has a LISTED  *)
(*       parent: else the coin counts in a freed slot that a spawn in the *)
(*       same native may take.  Nor is that parent Mario's slot (his word *)
(*       27 would take the count).  TRUE: the level places one such star; a   *)
(*       macro coin's parent is outside the pool until bhv_red_coin_init  *)
(*       takes a star found in the lists; the one star is active (hsl_at),*)
(*       so it is never the slot unloaded.                                *)
(*     Boot: ow_chk (fix_b, star_par_b).                                  *)
(* ---------------------------------------------------------------------- *)
Definition sink_lo (s : ident) : Z := if Pos.eqb s H1SP then -8191 else -9000.
Definition low_ok (s : ident) (f : float32) : bool := Binary.is_finite 24 128 f && Float32.cmp Cge f (Float32.of_int (Int.repr (sink_lo s))).
Definition sink_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  (forall s, In s sink_ids -> s <> WSPL -> runs ge pool m k s = true ->
     exists f, Mem.load Mfloat32 m pool (k * OSZ + O_POSY) = Some (Vsingle f) /\ low_ok s f = true)
  /\ (runs ge pool m k WSPL = true ->
       Mem.load Mfloat32 m pool (k * OSZ + O_POSY) = Some (f32z (-11000))
       \/ (Mem.load Mint32 m pool (k * OSZ + O_TIMER) = Some (Vint Int.zero)
           /\ exists b, Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b Ptrofs.zero))).
(* the cells sink_at reads are kept, if the slot runs one of its scripts *)
Definition sink_same (ge : genv) (pool : block) (m m' : mem) (k : Z) : Prop :=
  forall s, In s sink_ids -> runs ge pool m k s = true ->
    Mem.load Mfloat32 m' pool (k * OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OSZ + O_POSY)
    /\ Mem.load Mint32 m' pool (k * OSZ + O_TIMER) = Mem.load Mint32 m pool (k * OSZ + O_TIMER)
    /\ Mem.load Mint32 m' pool (k * OSZ + O_CMD) = Mem.load Mint32 m pool (k * OSZ + O_CMD).
Lemma wspl_sink : In WSPL sink_ids.
Proof. do 4 right. left. reflexivity. Qed.
Lemma sink_other : forall (ge : genv) pool m k, (forall s, In s sink_ids -> runs ge pool m k s = false) -> sink_at ge pool m k.
Proof.
  intros ge pool m k N. split.
  - intros s Hs _ R. rewrite (N s Hs) in R. discriminate R.
  - intros R. rewrite (N WSPL wspl_sink) in R. discriminate R.
Qed.
Lemma sink_none : forall (ge : genv) pool m m' k, (forall s, In s sink_ids -> runs ge pool m k s = false) -> sink_same ge pool m m' k.
Proof. intros ge pool m m' k N s Hs R. rewrite (N s Hs) in R. discriminate R. Qed.
Lemma sink_at_ext : forall (ge : genv) pool m m' k,
  (forall s, In s sink_ids -> runs ge pool m' k s = runs ge pool m k s) ->
  sink_same ge pool m m' k -> sink_at ge pool m k -> sink_at ge pool m' k.
Proof.
  intros ge pool m m' k R E (S1 & S2). split.
  - intros s Hs Ns Rs. rewrite (R s Hs) in Rs. rewrite (proj1 (E s Hs Rs)). exact (S1 s Hs Ns Rs).
  - intros Rs. rewrite (R WSPL wspl_sink) in Rs. destruct (E WSPL wspl_sink Rs) as (E1 & E2 & E3).
    rewrite E1, E2, E3. exact (S2 Rs).
Qed.
Definition COINFS : ident := behavior_data._bhvCoinFormationSpawn.
Definition O_SCALEY : Z := 48.   (* header.gfx.scale[1] *)
Definition F32_1 : float32 := Float32.of_bits (Int.repr 1065353216).
Definition fix_ids : list ident :=
  [BOXS; LIDS; HSTARS; COINFS; REDS; CANS;
   behavior_data._bhv1UpWalking; behavior_data._bhvWingCap; behavior_data._bhvHidden1UpInPole; H1SP; WSPL; MARIOS].
Lemma sink_fix : forall s, In s sink_ids -> In s fix_ids.
Proof. intros s H. do 6 right. exact (in_or_app sink_ids [MARIOS] s (or_introl H)). Qed.
Lemma fix_marios : In MARIOS fix_ids.
Proof. do 6 right. exact (in_or_app sink_ids [MARIOS] MARIOS (or_intror (or_introl eq_refl))). Qed.
Definition fix_at (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  (runs ge pool m k BOXS = true \/ runs ge pool m k LIDS = true ->
     forall a, In a ANGV -> Mem.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * a) = Some (Vint Int.zero))
  /\ (forall s, s = HSTARS \/ s = CANS \/ s = MARIOS -> runs ge pool m k s = true -> is_bhv ge pool m k s)
  /\ (runs ge pool m k COINFS = true -> forall j, 0 <= j < NSLOT ->
        Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (slot_v pool j) -> runs ge pool m j HSTARS = false /\ runs ge pool m j MARIOS = false)
  /\ (runs ge pool m k REDS = true -> Mem.load Mfloat32 m pool (k * OSZ + O_SCALEY) = Some (Vsingle F32_1))
  /\ sink_at ge pool m k.
Definition star_par (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall i j, In i (concat rs) -> In j (concat rs) -> runs ge pool m i HSTARS = true -> runs ge pool m j HSTARS = true -> i = j)
  /\ (forall k j, In k (concat rs) -> runs ge pool m k REDS = true -> 0 <= j < NSLOT ->
        Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (slot_v pool j) ->
        runs ge pool m j MARIOS = false /\ (runs ge pool m j HSTARS = true -> In j (concat rs))).
Definition fix_ok (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : Prop :=
  (forall k, In k (concat rs) -> fix_at ge pool m k) /\ star_par ge pool m rs.

(* old rings to new: the listed stars and coins of the new state were there,
   and a star that some coin names is still listed *)
Lemma star_par_ext : forall (ge : genv) pool m m' rs rs',
  (forall j, runs ge pool m' j HSTARS = true -> runs ge pool m j HSTARS = true) ->
  (forall j, runs ge pool m' j MARIOS = true -> runs ge pool m j MARIOS = true) ->
  (forall j, In j (concat rs') -> runs ge pool m' j HSTARS = true -> In j (concat rs)) ->
  (forall k, In k (concat rs') -> runs ge pool m' k REDS = true -> In k (concat rs) /\ runs ge pool m k REDS = true
     /\ Mem.load Mint32 m' pool (k * OSZ + O_PARENT) = Mem.load Mint32 m pool (k * OSZ + O_PARENT)) ->
  (forall j, In j (concat rs) -> runs ge pool m j HSTARS = true -> In j (concat rs')) ->
  star_par ge pool m rs -> star_par ge pool m' rs'.
Proof.
  intros ge pool m m' rs rs' RJ RM I RK O (U & P). split.
  - intros i j Hi Hj Ri Rj. exact (U i j (I i Hi Ri) (I j Hj Rj) (RJ i Ri) (RJ j Rj)).
  - intros k j Hk Rk Hj L. destruct (RK k Hk Rk) as (Hk0 & Rk0 & E). rewrite E in L.
    destruct (P k j Hk0 Rk0 Hj L) as (NM & PJ). split.
    + destruct (runs ge pool m' j MARIOS) eqn:E'; [ | reflexivity ]. rewrite (RM j E') in NM. discriminate NM.
    + intros Rj. exact (O j (PJ (RJ j Rj)) (RJ j Rj)).
Qed.

(* a slot running none of them *)
Lemma fix_other : forall (ge : genv) pool m k,
  (forall id, In id fix_ids -> runs ge pool m k id = false) -> fix_at ge pool m k.
Proof.
  intros ge pool m k N.
  assert (N' : forall id, In id fix_ids -> runs ge pool m k id = true -> False)
    by (intros id Hin R; rewrite (N id Hin) in R; discriminate R).
  split; [ intros [R | R] | split; [ intros s [-> | [-> | ->]] R | split; [ intros R | split; [ intros R | exact (sink_other ge pool m k (fun s Hs => N s (sink_fix s Hs))) ] ] ] ]; exfalso.
  - exact (N' BOXS (or_introl eq_refl) R).
  - exact (N' LIDS (or_intror (or_introl eq_refl)) R).
  - exact (N' HSTARS (or_intror (or_intror (or_introl eq_refl))) R).
  - exact (N' CANS (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) R).
  - exact (N' MARIOS fix_marios R).
  - exact (N' COINFS (or_intror (or_intror (or_intror (or_introl eq_refl)))) R).
  - exact (N' REDS (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))) R).
Qed.

(* THE KEEPER, one slot; then the whole, old rings to new *)
Lemma fix_at_ext : forall (ge : genv) pool m m' k,
  (forall id, In id fix_ids -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall j, runs ge pool m' j HSTARS = true -> runs ge pool m j HSTARS = true) ->
  (forall j, runs ge pool m' j MARIOS = true -> runs ge pool m j MARIOS = true) ->
  (runs ge pool m k BOXS = true \/ runs ge pool m k LIDS = true -> forall a, In a ANGV ->
     Mem.load Mint32 m' pool (k * OSZ + RAW_OFF + 4 * a) = Mem.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * a)) ->
  Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV) ->
  Mem.load Mint32 m' pool (k * OSZ + O_PARENT) = Mem.load Mint32 m pool (k * OSZ + O_PARENT) ->
  (runs ge pool m k REDS = true ->
     Mem.load Mfloat32 m' pool (k * OSZ + O_SCALEY) = Mem.load Mfloat32 m pool (k * OSZ + O_SCALEY)) ->
  (sink_at ge pool m k -> sink_at ge pool m' k) ->
  fix_at ge pool m k -> fix_at ge pool m' k.
Proof.
  intros ge pool m m' k R RJ RM KA KB KP KS KH (F1 & F2 & F3 & F4 & F5).
  assert (R5 : forall id, id = BOXS \/ id = LIDS \/ id = HSTARS \/ id = COINFS \/ id = REDS \/ id = CANS -> runs ge pool m' k id = runs ge pool m k id)
    by (intros id H; apply R; unfold fix_ids; cbn [In]; destruct H as [-> | [-> | [-> | [-> | [-> | ->]]]]]; auto 7).
  unfold fix_at. rewrite (R5 BOXS), (R5 LIDS), (R5 COINFS), (R5 REDS) by auto 7. split; [ | split; [ | split; [ | split; [ | exact (KH F5) ] ] ] ].
  - intros H a Ha. rewrite (KA H a Ha). exact (F1 H a Ha).
  - intros s Es H.
    assert (Rs : runs ge pool m' k s = runs ge pool m k s) by (destruct Es as [-> | [-> | ->]]; [ apply R5; auto 7 | apply R5; auto 7 | exact (R MARIOS fix_marios) ]).
    rewrite Rs in H.
    destruct (F2 s Es H) as (b & Hs & L). exists b. rewrite KB. exact (conj Hs L).
  - intros H j Hj L. rewrite KP in L. destruct (F3 H j Hj L) as (E & Em). split.
    + destruct (runs ge pool m' j HSTARS) eqn:E'; [ | reflexivity ]. rewrite (RJ j E') in E. discriminate E.
    + destruct (runs ge pool m' j MARIOS) eqn:E'; [ | reflexivity ]. rewrite (RM j E') in Em. discriminate Em.
  - intros H. rewrite (KS H). exact (F4 H).
Qed.
Lemma fix_ext : forall (ge : genv) pool m m' rs,
  (forall k id, In id fix_ids -> runs ge pool m' k id = runs ge pool m k id) ->
  (forall k, runs ge pool m k BOXS = true \/ runs ge pool m k LIDS = true -> forall a, In a ANGV ->
     Mem.load Mint32 m' pool (k * OSZ + RAW_OFF + 4 * a) = Mem.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * a)) ->
  (forall k, Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Mem.load Mint32 m pool (k * OSZ + O_BHV)) ->
  (forall k, Mem.load Mint32 m' pool (k * OSZ + O_PARENT) = Mem.load Mint32 m pool (k * OSZ + O_PARENT)) ->
  (forall k, runs ge pool m k REDS = true ->
     Mem.load Mfloat32 m' pool (k * OSZ + O_SCALEY) = Mem.load Mfloat32 m pool (k * OSZ + O_SCALEY)) ->
  (forall k, In k (concat rs) -> sink_at ge pool m k -> sink_at ge pool m' k) ->
  fix_ok ge pool m rs -> fix_ok ge pool m' rs.
Proof.
  intros ge pool m m' rs R KA KB KP KS KH (F & SP).
  assert (RH : forall j, runs ge pool m' j HSTARS = true -> runs ge pool m j HSTARS = true)
    by (intros j E; rewrite (R j HSTARS) in E by (do 2 right; left; reflexivity); exact E).
  assert (RM : forall j, runs ge pool m' j MARIOS = true -> runs ge pool m j MARIOS = true)
    by (intros j E; rewrite (R j MARIOS fix_marios) in E; exact E).
  split; [ intros k Hk | apply (star_par_ext ge pool m m' rs rs RH RM); [ intros j Hj _; exact Hj | | intros j Hj _; exact Hj | exact SP ];
    intros k Hk Rk; rewrite (R k REDS) in Rk by (do 4 right; left; reflexivity); exact (conj Hk (conj Rk (KP k))) ].
  apply (fix_at_ext ge pool m m' k); [ exact (R k) | exact RH | exact RM | exact (KA k) | exact (KB k) | exact (KP k) | exact (KS k) | exact (KH k Hk) | exact (F k Hk) ].
Qed.

Record ow_core (ge : genv) (pool la fl gol gmo sdp gdi bm : block) (m : mem)
    (rs : list (list Z)) (fs : list Z) : Prop := {
  ow_gol : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
  ow_rings : rings m pool la = Some rs;
  ow_free : free_list m pool fl = Some fs;
  ow_part : NoDup (concat rs ++ fs) /\ Z.of_nat (List.length (concat rs ++ fs)) = NSLOT;
  ow_free_off : forall k, In k fs -> Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint Int.zero);
  ow_mario : exists k, In k (nth 0%nat rs [])
               /\ Mem.load Mint32 m gmo 0 = Some (slot_v pool k)
               /\ Mem.load Mint32 m bm MARIOOBJ_OFF = Some (slot_v pool k)
               /\ (forall j, In j (concat rs) -> j <> k -> kind_ok pool m j);
  ow_script : forall k, In k (concat rs) -> script_ok ge pool m k;
  ow_act : forall k, In k (concat rs) -> act_ok ge pool m k;
  ow_red : forall k, In k (concat rs) -> red_ok ge pool m k;
  (* 2026-11-07: sDebugPage is 0 (it boots 0 and no generated code stores
     it by name: try_modify_debug_controls, its only writer in debug.c, has
     no caller), so the debug spawner's guard (sDebugPage == STAGEINFO) and
     try_print_debug_mario_object_info's page switch are off *)
  ow_debug : Mem.load Mint8signed m sdp 0 = Some (Vint Int.zero) /\ dflags_ok ge m;
  ow_stale : forall z, In z [120; 124; 128; 132] ->
               exists v, Mem.load Mint32 m bm z = Some v /\ slot_ptr pool v;
  ow_order : order_ok ge m;
  ow_dry12 : forall k, In k (nth 12%nat rs []) -> script12_ok ge pool m k;
  ow_cmdtab : cmdtab_ok ge m;
  ow_vm : forall k, In k (concat rs) -> vm_ok ge pool m k;
  (* 3b, 2026-11-02 *)
  ow_spool : spool_ok ge m;
  ow_surf_obj : surf_obj_ok ge pool m;
  ow_coll : coll_ok ge pool m rs;
  (* 3c, 2026-11-02 *)
  ow_ctr : ctr_s_ok ge m;
  ow_ter : ter_ok ge pool m rs;
  (* 3d, 2026-11-03 *)
  ow_scr : scr_ok ge m;
  (* 3e, 2026-11-03 *)
  ow_mact : mact_ok ge pool gmo m;
  ow_resp : forall k, In k (concat rs) -> resp_ok ge pool m k;
  ow_gfx : gfx_ok ge pool m;
  (* 3f, 2026-11-03 *)
  ow_msurf : msurf_ok ge bm m;
  (* 3g, 2026-11-03 *)
  ow_par : par_ok ge pool m rs;
  (* 3h, 2026-11-03 *)
  ow_mvm : mvm_ok ge pool gmo m;
  ow_anim : anim_ok ge m;
  ow_cls : cls_ok ge pool m rs;
  (* 3i, 2026-11-03 *)
  ow_dp : dp_ok ge m;
  (* 3j, 2026-11-03 *)
  ow_ncoll : ncoll_ok pool m rs;
  ow_mcoll : mcoll_ok pool gmo m;
  (* 2026-11-07 *)
  ow_tie : tie_ok ge pool bm m rs;
  (* 2026-11-09 *)
  ow_pin : pin_ok ge pool m rs;
  (* 2026-11-29 (C3): red coin #2 live, not collected *)
  ow_coin2 : coin2_ok ge pool m rs;
  (* 2026-12-24: oBehavior is a live script's address *)
  ow_bhv : bhv_w ge pool m rs;
  (* 2026-12-24: no collided entry of Mario's is red coin #2 *)
  ow_mc2 : mc2_ok ge pool gmo m;
  (* 2026-12-25: FLG, no moving flag at a pinned script *)
  ow_flg : forall k, In k (concat rs) -> flg_at ge pool m k;
  (* 2026-12-26: NODE24, every slot *)
  ow_n24 : node24 pool m;
  (* 2026-12-27: PCA, a listed pole / cannon is active *)
  ow_pca : pca_ok ge pool m rs;
  (* 2026-12-28: FIX (P2, P5, P6, P9, P14, P15, P20) *)
  ow_fix : fix_ok ge pool m rs
}.

Definition obj_w (ge : genv) (bm : block) (m : mem) : Prop :=
  exists pool la fl gol gmo sdp gdi rs fs,
    Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
    /\ Genv.find_symbol ge object_list_processor._gObjectListArray = Some la
    /\ Genv.find_symbol ge object_list_processor._gFreeObjectList = Some fl
    /\ Genv.find_symbol ge object_list_processor._gObjectLists = Some gol
    /\ Genv.find_symbol ge object_list_processor._gMarioObject = Some gmo
    /\ Genv.find_symbol ge debug._sDebugPage = Some sdp
    /\ Genv.find_symbol ge debug._gDebugInfo = Some gdi
    /\ ow_core ge pool la fl gol gmo sdp gdi bm m rs fs.

(* ---------------------------------------------------------------------- *)
(* 5. The checker (stronger than obj_w where that is cheaper: a pole or    *)
(*    cannon base, an action-table behavior, the hidden red-coin star    *)
(*    are checked against their clause: 2026-11-02, the real-order boot  *)
(*    witness holds WMotR's placed objects -- exclamation boxes, the red- *)
(*    coin star, poles, cannons).                                         *)
(* ---------------------------------------------------------------------- *)
Fixpoint nodupb (l : list Z) : bool :=
  match l with [] => true | x :: l' => negb (existsb (Z.eqb x) l') && nodupb l' end.

Lemma nodupb_sound : forall l, nodupb l = true -> NoDup l.
Proof.
  induction l as [| x l IH]; intros H; [ constructor | ].
  cbn in H. apply andb_prop in H as [H1 H2]. constructor; [ | exact (IH H2) ].
  intro Hin. apply negb_true_iff in H1. apply (proj2 (not_true_iff_false _) H1).
  apply existsb_exists. exists x. split; [ exact Hin | apply Z.eqb_refl ].
Qed.

Definition vint_eqb (ov : option val) (z : Z) : bool :=
  match ov with Some (Vint i) => Int.eq i (Int.repr z) | _ => false end.

Lemma vint_eqb_sound : forall ov z, vint_eqb ov z = true -> ov = Some (Vint (Int.repr z)).
Proof.
  intros ov z H. destruct ov as [[| i | | | |]|]; try discriminate H.
  cbn in H. apply Int.same_if_eq in H. subst i. reflexivity.
Qed.

Section CHK.
  Variable ge : genv.
  Variables pool bm : block.
  Variable m : mem.

  Definition not_bhv_b (k : Z) (id : ident) : bool :=
    match Genv.find_symbol ge id, ld32 m pool (k * OSZ + O_BHV) with
    | Some b, Some v => negb (veqb v (Vptr b Ptrofs.zero))
    | _, _ => true
    end.

  Lemma not_bhv_b_sound : forall k id, not_bhv_b k id = true -> ~ is_bhv ge pool m k id.
  Proof.
    intros k id H (b & Hs & Hl). unfold not_bhv_b, ld32 in H.
    rewrite Hs, CM.load_eq, Hl in H. unfold veqb in H.
    destruct (Val.eq _ _) as [_ | N]; [ discriminate H | exact (N eq_refl) ].
  Qed.

  Definition script_b (k : Z) : bool :=
    match ld32 m pool (k * OSZ + O_CMD) with
    | Some (Vptr b _) =>
        existsb (fun id => match Genv.find_symbol ge id with Some b' => Pos.eqb b b' | None => false end)
          live_bhvs
    | _ => false
    end.

  Definition script12_b (k : Z) : bool :=
    match ld32 m pool (k * OSZ + O_CMD) with
    | Some (Vptr b _) =>
        existsb (fun id => match Genv.find_symbol ge id with Some b' => Pos.eqb b b' | None => false end)
          ObjCensus.live12
    | _ => false
    end.

  Lemma script12_b_sound : forall k, script12_b k = true -> script12_ok ge pool m k.
  Proof.
    intros k H. unfold script12_b, ld32 in H. rewrite CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_CMD)) as [[| | | | | b o]|] eqn:Hl;
      [ discriminate H .. | | discriminate H ].
    apply existsb_exists in H as (id & Hin & Hb).
    destruct (Genv.find_symbol ge id) as [b'|] eqn:Hs; [ | discriminate Hb ].
    apply Pos.eqb_eq in Hb. subst b'. exists id, b, o. exact (conj Hin (conj Hs Hl)).
  Qed.

  Lemma script_b_sound : forall k, script_b k = true -> script_ok ge pool m k.
  Proof.
    intros k H. unfold script_b, ld32 in H. rewrite CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_CMD)) as [[| | | | | b o]|] eqn:Hl;
      [ discriminate H .. | | discriminate H ].
    apply existsb_exists in H as (id & Hin & Hb).
    destruct (Genv.find_symbol ge id) as [b'|] eqn:Hs; [ | discriminate Hb ].
    apply Pos.eqb_eq in Hb. subst b'. exists id, b, o. exact (conj Hin (conj Hs Hl)).
  Qed.

  Definition sym_ptr_b (s : ident) (i : nat) (ov : option val) : bool :=
    match Genv.find_symbol ge s, ov with
    | Some b, Some (Vptr b' o) => Pos.eqb b b' && Ptrofs.eq o (Ptrofs.repr (4 * Z.of_nat i))
    | _, _ => false
    end.

  Lemma sym_ptr_b_sound : forall s i ov, sym_ptr_b s i ov = true ->
      exists b, Genv.find_symbol ge s = Some b /\ ov = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat i))).
  Proof.
    intros s i ov H. unfold sym_ptr_b in H.
    destruct (Genv.find_symbol ge s) as [b|]; [ | discriminate H ].
    destruct ov as [[| | | | | b' o]|]; try discriminate H.
    apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. subst b'.
    pose proof (Ptrofs.eq_spec o (Ptrofs.repr (4 * Z.of_nat i))) as E. rewrite H2 in E. subst o.
    exists b. split; reflexivity.
  Qed.

  Definition frame_b (f : BhvVM.frame) (ov : option val) : bool :=
    match f with
    | BhvVM.FAddr s i => sym_ptr_b s i ov
    | BhvVM.FCount => match ov with Some (Vint _) => true | _ => false end
    end.

  Lemma frame_b_sound : forall f ov, frame_b f ov = true -> frame_ok ge f ov.
  Proof.
    intros [s i |] ov H; cbn in H |- *.
    - exact (sym_ptr_b_sound s i ov H).
    - destruct ov as [[| c | | | |]|]; try discriminate H. exists c. reflexivity.
  Qed.

  Fixpoint frames_b (k : Z) (d n : nat) (l : list BhvVM.frame) : bool :=
    match l with
    | [] => true
    | f :: r => frame_b f (CM.load Mint32 m pool (stk_cell k d n)) && frames_b k d (S n) r
    end.

  Lemma frames_b_sound : forall k d l n0 n f, frames_b k d n0 l = true -> nth_error l n = Some f ->
      frame_ok ge f (Mem.load Mint32 m pool (stk_cell k d (n0 + n))).
  Proof.
    intros k d l. induction l as [| x r IH]; intros n0 n f H E; [ destruct n; discriminate E | ].
    cbn in H. apply andb_prop in H as [H1 H2]. destruct n as [| n].
    - cbn in E. injection E as <-. rewrite Nat.add_0_r. rewrite CM.load_eq in H1.
      exact (frame_b_sound _ _ H1).
    - cbn in E. rewrite <- Nat.add_succ_comm. exact (IH (S n0) n f H2 E).
  Qed.

  Definition st_b (k : Z) (st : BhvVM.vst) : bool :=
    sym_ptr_b (BhvVM.v_s st) (BhvVM.v_i st) (CM.load Mint32 m pool (k * OSZ + O_CMD))
    && vint_eqb (CM.load Mint32 m pool (k * OSZ + O_SIDX)) (Z.of_nat (List.length (BhvVM.v_k st)))
    && frames_b k (List.length (BhvVM.v_k st)) 0 (BhvVM.v_k st).

  (* stated over ANY state list, so no step can reduce BhvVM.vm_tab (it
     would run the VM) *)
  Lemma vm_b_sound_gen : forall k (l : list BhvVM.vst), existsb (st_b k) l = true ->
    exists st, In st l
      /\ (exists b, Genv.find_symbol ge (BhvVM.v_s st) = Some b
           /\ Mem.load Mint32 m pool (k * OSZ + O_CMD)
                = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (BhvVM.v_i st)))))
      /\ Mem.load Mint32 m pool (k * OSZ + O_SIDX)
           = Some (Vint (Int.repr (Z.of_nat (List.length (BhvVM.v_k st)))))
      /\ (forall n f, nth_error (BhvVM.v_k st) n = Some f ->
           frame_ok ge f (Mem.load Mint32 m pool (stk_cell k (List.length (BhvVM.v_k st)) n))).
  Proof.
    intros k l H. apply existsb_exists in H as (st & Hin & H).
    unfold st_b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    rewrite CM.load_eq in H1, H2.
    exists st. split; [ exact Hin | split; [ | split ] ].
    - exact (sym_ptr_b_sound _ _ _ H1).
    - exact (vint_eqb_sound _ _ H2).
    - intros n f E. exact (frames_b_sound k _ _ 0 n f H3 E).
  Qed.


  Definition act_in_b (k t : Z) : bool :=
    match ld32 m pool (k * OSZ + O_ACTION) with
    | Some (Vint a) => Z.leb 0 (Int.signed a) && Z.ltb (Int.signed a) t
    | _ => false
    end.

  Definition act_b (k : Z) : bool :=
    forallb (fun p => not_bhv_b k (fst p) || act_in_b k (tlen (snd p))) act_pairs.

  Lemma act_b_sound : forall k, act_b k = true -> act_ok ge pool m k.
  Proof.
    intros k H bh t Hin Hb.
    pose proof (proj1 (forallb_forall _ _) H _ Hin) as Hn. cbn [fst snd] in Hn.
    apply orb_true_iff in Hn as [Hn | Hn]; [ exfalso; exact (not_bhv_b_sound k bh Hn Hb) | ].
    unfold act_in_b, ld32 in Hn. rewrite CM.load_eq in Hn.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_ACTION)) as [[| a | | | |]|]; try discriminate Hn.
    apply andb_prop in Hn as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    exists a. split; [ reflexivity | lia ].
  Qed.

  (* the float cells of a pole / cannon base (WMotRWorld's pins) *)
  Definition f32_at_b (o : Z) (v : val) : bool :=
    match CM.load Mfloat32 m pool o with Some w => veqb w v | None => false end.

  Lemma f32_at_b_sound : forall o v, f32_at_b o v = true -> Mem.load Mfloat32 m pool o = Some v.
  Proof.
    intros o v H. unfold f32_at_b in H. rewrite CM.load_eq in H.
    destruct (Mem.load Mfloat32 m pool o) as [w|]; [ | discriminate H ]. unfold veqb in H.
    destruct (Val.eq w v) as [-> | _]; [ reflexivity | discriminate H ].
  Qed.

  Definition pole_b (o : Z) : bool :=
    existsb (fun '(base, top) => f32_at_b (o + O_POSY) (f32z base)
                                 && f32_at_b (o + HITBOX_DOWN_OFF) (Vsingle Float32.zero)
                                 && f32_at_b (o + HITBOX_H_OFF) (f32z (top - base))) wmotr_pole_list.

  Lemma pole_b_sound : forall o, pole_b o = true -> pole_obj_ok m pool o.
  Proof.
    intros o H. apply existsb_exists in H as ([base top] & Hin & H).
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exists base, top. split; [ exact Hin | ].
    exact (conj (f32_at_b_sound _ _ H1) (conj (f32_at_b_sound _ _ H2) (f32_at_b_sound _ _ H3))).
  Qed.

  Definition cannon_b (o : Z) : bool :=
    existsb (fun y => f32_at_b (o + O_POSY) (f32z (y - CANNON_SEAT))) wmotr_cannon_list.

  Lemma cannon_b_sound : forall o, cannon_b o = true -> cannon_obj_ok m pool o.
  Proof.
    intros o H. apply existsb_exists in H as (y & Hin & H).
    exists y. exact (conj Hin (f32_at_b_sound _ _ H)).
  Qed.

  Definition pole_xz_b (o : Z) : bool :=
    existsb (fun '(x, z, base, top) => f32_at_b (o + O_POSX) (f32z x)
                                       && f32_at_b (o + O_POSY) (f32z base)
                                       && f32_at_b (o + O_POSZ) (f32z z)) wmotr_pole_xz_list.

  Lemma pole_xz_b_sound : forall o, pole_xz_b o = true -> pole_xz_ok m pool o.
  Proof.
    intros o H. apply existsb_exists in H as ([[[x z] base] top] & Hin & H).
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exists x, z, base, top. split; [ exact Hin | ].
    exact (conj (f32_at_b_sound _ _ H1) (conj (f32_at_b_sound _ _ H2) (f32_at_b_sound _ _ H3))).
  Qed.

  Definition cannon_xz_b (o : Z) : bool :=
    existsb (fun '(x, z, y) => existsb (fun d => f32_at_b (o + O_POSX) (f32z (x + d))
                               && f32_at_b (o + O_POSY) (f32z (y - CANNON_SEAT))
                               && f32_at_b (o + O_POSZ) (f32z (z + d))) cannon_jit) wmotr_cannon_xzy.

  Lemma cannon_xz_b_sound : forall o, cannon_xz_b o = true -> cannon_xz_ok m pool o.
  Proof.
    intros o H. apply existsb_exists in H as ([[x z] y] & Hin & H).
    apply existsb_exists in H as (d & Hd & H).
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exists x, z, y, d. split; [ exact Hin | split; [ exact Hd | ] ].
    exact (conj (f32_at_b_sound _ _ H1) (conj (f32_at_b_sound _ _ H2) (f32_at_b_sound _ _ H3))).
  Qed.

  Definition kind_b (k : Z) : bool :=
    match ld32 m pool (k * OSZ + O_INTERACT_TYPE) with
    | Some (Vint t) => existsb (Z.eqb (Int.unsigned t)) wmotr_interact_types
                       && (negb (Z.eqb (Int.unsigned t) INTERACT_POLE)
                           || (pole_b (k * OSZ) && pole_xz_b (k * OSZ)))
                       && (negb (Z.eqb (Int.unsigned t) INTERACT_CANNON_BASE)
                           || (cannon_b (k * OSZ) && cannon_xz_b (k * OSZ)))
    | _ => false
    end.

  Lemma kind_b_sound : forall k, kind_b k = true -> kind_ok pool m k.
  Proof.
    intros k H. unfold kind_b, ld32 in H. rewrite CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_INTERACT_TYPE)) as [[| t | | | |]|] eqn:Hl; try discriminate H.
    apply andb_prop in H as [H Hc]. apply andb_prop in H as [Hi Hp].
    apply existsb_exists in Hi as (z & Hz & E). apply Z.eqb_eq in E. subst z.
    exists t. split; [ exact Hl | split; [ exact Hz | ] ].
    split; [ | split; [ | split ] ].
    - intro E. apply Z.eqb_eq in E. rewrite E in Hp. cbn in Hp.
      apply andb_prop in Hp as [Hp _]. exact (pole_b_sound _ Hp).
    - intro E. apply Z.eqb_eq in E. rewrite E in Hc. cbn in Hc.
      apply andb_prop in Hc as [Hc _]. exact (cannon_b_sound _ Hc).
    - intro E. apply Z.eqb_eq in E. rewrite E in Hp. cbn in Hp.
      apply andb_prop in Hp as [_ Hp]. exact (pole_xz_b_sound _ Hp).
    - intro E. apply Z.eqb_eq in E. rewrite E in Hc. cbn in Hc.
      apply andb_prop in Hc as [_ Hc]. exact (cannon_xz_b_sound _ Hc).
  Qed.

  Definition red_b (k : Z) : bool :=
    not_bhv_b k behavior_data._bhvStarSpawnCoordinates
    && (not_bhv_b k behavior_data._bhvHiddenRedCoinStar
        || match ld32 m pool (k * OSZ + O_HSCOUNT) with
           | Some (Vint c) => Z.ltb (Int.signed c) 8
           | _ => false
           end).

  Lemma red_b_sound : forall k, red_b k = true -> red_ok ge pool m k.
  Proof.
    intros k H. apply andb_prop in H as [H1 H2].
    split; [ exact (not_bhv_b_sound _ _ H1) | intros Hb ].
    apply orb_true_iff in H2 as [H2 | H2]; [ exfalso; exact (not_bhv_b_sound _ _ H2 Hb) | ].
    unfold ld32 in H2. rewrite CM.load_eq in H2.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_HSCOUNT)) as [[| c | | | |]|]; try discriminate H2.
    apply Z.ltb_lt in H2. exists c. split; [ reflexivity | exact H2 ].
  Qed.

  Definition slot_ptr_b (v : val) : bool :=
    veqb v Vnullptr ||
    match v with
    | Vptr b o => (if eq_block b pool then true else false)
                  && match slot_of (Ptrofs.unsigned o) with Some _ => true | None => false end
    | _ => false
    end.

  Lemma slot_of_spec : forall o k, slot_of o = Some k ->
      0 <= k < NSLOT /\ o = k * OSZ.
  Proof.
    intros o k H. unfold slot_of in H.
    destruct ((0 <=? o) && (o <? NSLOT * OSZ) && (o mod OSZ =? 0)) eqn:E; [ | discriminate H ].
    injection H as <-. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Z.eqb_eq in E3.
    unfold OSZ, NSLOT in *.
    pose proof (Z.div_mod o 608 ltac:(lia)) as D. rewrite E3 in D.
    split; [ split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ] | lia ].
  Qed.

  Lemma slot_ptr_b_sound : forall v, slot_ptr_b v = true -> slot_ptr pool v.
  Proof.
    intros v H. unfold slot_ptr_b, veqb in H. apply orb_true_iff in H as [H | H].
    - destruct (Val.eq v Vnullptr) as [E | _]; [ left; exact E | discriminate H ].
    - destruct v as [| | | | | b o]; try discriminate H.
      apply andb_prop in H as [Hb Hs]. destruct (eq_block b pool) as [-> | _]; [ | discriminate Hb ].
      destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:Hk; [ | discriminate Hs ].
      destruct (slot_of_spec _ _ Hk) as (Hr & Ho). right. exists k. split; [ exact Hr | ].
      unfold slot_v. rewrite <- Ho, Ptrofs.repr_unsigned. reflexivity.
  Qed.
End CHK.

Definition vint_is (ov : option val) (z : Z) : bool :=
  match ov with Some (Vint i) => Z.eqb (Int.unsigned i) z | _ => false end.

Definition order_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge object_list_processor._sObjectListUpdateOrder with
  | Some b => forallb (fun j => match CM.load Mint8signed m b (Z.of_nat j) with
                                | Some (Vint i) => Int.eq i (Int.repr (nth j upd_order 0))
                                | _ => false end) (seq 0 11)
  | None => false
  end.

Lemma order_b_sound : forall ge m, order_b ge m = true -> order_ok ge m.
Proof.
  intros ge m H. unfold order_b in H.
  destruct (Genv.find_symbol ge object_list_processor._sObjectListUpdateOrder) as [b|] eqn:Hs; [ | discriminate H ].
  exists b. split; [ exact Hs | ]. intros j Hj.
  pose proof (proj1 (forallb_forall _ _) H j (proj2 (in_seq 11 0 j) (conj (Nat.le_0_l j) Hj))) as Hz.
  cbn beta in Hz. rewrite CM.load_eq in Hz.
  destruct (Mem.load Mint8signed m b (Z.of_nat j)) as [[| i | | | |]|]; try discriminate Hz.
  apply Int.same_if_eq in Hz. subst i. reflexivity.
Qed.

Section CMDTAB.
  Variable ge : genv.
  Variable m : mem.
  Variable b : block.

  Definition cell_b (j : nat) (id : ident) : bool :=
    match Genv.find_symbol ge id, CM.load Mint32 m b (4 * Z.of_nat j) with
    | Some hb, Some (Vptr hb' o) => Pos.eqb hb hb' && Ptrofs.eq o Ptrofs.zero
    | _, _ => false
    end.

  Fixpoint cells_from (j : nat) (l : list ident) : bool :=
    match l with [] => true | id :: r => cell_b j id && cells_from (S j) r end.

  Lemma cells_from_sound : forall l j n id, cells_from j l = true -> nth_error l n = Some id ->
      cell_b (j + n) id = true.
  Proof.
    induction l as [| x r IH]; intros j n id H E; [ destruct n; discriminate E | ].
    cbn in H. apply andb_prop in H as [H1 H2]. destruct n as [| n].
    - cbn in E. injection E as <-. rewrite Nat.add_0_r. exact H1.
    - cbn in E. rewrite <- Nat.add_succ_comm. exact (IH (S j) n id H2 E).
  Qed.

  Lemma cell_b_sound : forall j id, cell_b j id = true ->
      exists hb, Genv.find_symbol ge id = Some hb
        /\ Mem.load Mint32 m b (4 * Z.of_nat j) = Some (Vptr hb Ptrofs.zero).
  Proof.
    intros j id H. unfold cell_b in H. rewrite CM.load_eq in H.
    destruct (Genv.find_symbol ge id) as [hb|]; [ | discriminate H ].
    destruct (Mem.load Mint32 m b (4 * Z.of_nat j)) as [[| | | | | hb' o]|]; try discriminate H.
    apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. subst hb'.
    pose proof (Ptrofs.eq_spec o Ptrofs.zero) as E. rewrite H2 in E. subst o.
    exists hb. split; reflexivity.
  Qed.
End CMDTAB.

Definition cmdtab_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge behavior_script._BehaviorCmdTable with
  | Some b => cells_from ge m b 0 ObjCensus.cmd_handlers
  | None => false
  end.

Lemma cmdtab_b_sound : forall ge m, cmdtab_b ge m = true -> cmdtab_ok ge m.
Proof.
  intros ge m H. unfold cmdtab_b in H.
  destruct (Genv.find_symbol ge behavior_script._BehaviorCmdTable) as [b|] eqn:Hs; [ | discriminate H ].
  exists b. split; [ exact Hs | ]. intros j id E.
  exact (cell_b_sound ge m b j id (cells_from_sound ge m b _ 0 j id H E)).
Qed.

Lemma veqb_eq : forall x y, veqb x y = true -> x = y.
Proof. intros x y H. unfold veqb in H. destruct (Val.eq x y); [ assumption | discriminate H ]. Qed.

(* the surface clauses' checkers (3b) *)
Definition gcell_b (ge : genv) (id : ident) (ch : memory_chunk) (v : val) (m : mem) : bool :=
  match Genv.find_symbol ge id with
  | Some b => match CM.load ch m b 0 with Some w => veqb w v | None => false end
  | None => false
  end.

Lemma gcell_b_sound : forall ge id ch v m, gcell_b ge id ch v m = true -> gcell ge id ch v m.
Proof.
  intros ge id ch v m H. unfold gcell_b in H.
  destruct (Genv.find_symbol ge id) as [b|] eqn:Hs; [ | discriminate H ]. rewrite CM.load_eq in H.
  destruct (Mem.load ch m b 0) as [w|] eqn:L; [ | discriminate H ].
  apply veqb_eq in H. subst w. exists b. split; [ exact Hs | exact L ].
Qed.

(* the offset a global's pointer cell holds *)
Definition ptr_of (ge : genv) (id : ident) (m : mem) : option ptrofs :=
  match Genv.find_symbol ge id with
  | Some s => match CM.load Mint32 m s 0 with Some (Vptr _ o) => Some o | _ => None end
  | None => None
  end.

Definition spool_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge surface_load._sSurfacePool with
  | Some sp =>
      match CM.load Mint32 m sp 0 with
      | Some (Vptr P so) =>
          Pos.leb (Genv.genv_next ge) P
          && gcell_b ge surface_load._sSurfacePool Mint32 (Vptr P so) m
          && match ptr_of ge surface_load._sSurfaceNodePool m with
             | Some no => gcell_b ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m
             | None => false end
          && gcell_b ge surface_load._sSurfacePoolSize Mint16signed (Vint (Int.repr SP_CAP)) m
          && gcell_b ge surface_load._gNumStaticSurfaces Mint32 (Vint (Int.repr NS)) m
          && gcell_b ge surface_load._gNumStaticSurfaceNodes Mint32 (Vint (Int.repr NN)) m
      | _ => false
      end
  | None => false
  end.

Lemma spool_b_sound : forall ge m, spool_b ge m = true -> spool_ok ge m.
Proof.
  intros ge m H. unfold spool_b in H.
  destruct (Genv.find_symbol ge surface_load._sSurfacePool) as [sp|]; [ | discriminate H ].
  destruct (CM.load Mint32 m sp 0) as [[| | | | | P so]|]; try discriminate H.
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
  destruct (ptr_of ge surface_load._sSurfaceNodePool m) as [no|]; [ | discriminate H2 ].
  exists P, no, so. split; [ apply Pos.leb_le in H0; exact H0 | ].
  exact (conj (gcell_b_sound _ _ _ _ _ H1) (conj (gcell_b_sound _ _ _ _ _ H2)
          (conj (gcell_b_sound _ _ _ _ _ H3) (conj (gcell_b_sound _ _ _ _ _ H4) (gcell_b_sound _ _ _ _ _ H5))))).
Qed.

Definition surf_obj_at_b (P : block) (so : ptrofs) (pool : block) (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o =>
      Pos.eqb b P && in_sp so (Ptrofs.unsigned o)
      && match CM.load Mint32 m b (Ptrofs.unsigned o + S_OBJ) with
         | Some (Vint i) => Int.eq i Int.zero
         | Some (Vptr pb po) =>
             (if eq_block pb pool then true else false)
             && match slot_of (Ptrofs.unsigned po) with
                | Some k => forallb (fun j => vint_eqb (CM.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * j)) 0) ANGV
                | None => false
                end
         | _ => false
         end
  | _ => false
  end.

Lemma surf_obj_at_b_sound : forall P so pool m s, surf_obj_at_b P so pool m s = true -> surf_obj_at P so pool m s.
Proof.
  intros P so pool m s H. destruct s as [| | | | | b o]; try discriminate H.
  cbn [surf_obj_at_b] in H. apply andb_prop in H as [H0 H]. apply andb_prop in H0 as [Hb0 Hn].
  apply Pos.eqb_eq in Hb0. subst b.
  exists o. split; [ reflexivity | split; [ exact Hn | ] ]. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m P (Ptrofs.unsigned o + S_OBJ)) as [[| i | | | | pb po]|] eqn:L; try discriminate H.
  - left. apply Int.same_if_eq in H. subst i. reflexivity.
  - right. apply andb_prop in H as [Hb Hs]. destruct (eq_block pb pool) as [-> | _]; [ | discriminate Hb ].
    destruct (slot_of (Ptrofs.unsigned po)) as [k|] eqn:Hk; [ | discriminate Hs ].
    destruct (slot_of_spec _ _ Hk) as (Hr & Ho). exists k. split; [ exact Hr | split ].
    + unfold slot_v. rewrite <- Ho, Ptrofs.repr_unsigned. reflexivity.
    + intros j Hj. pose proof (proj1 (forallb_forall _ _) Hs j Hj) as E. cbv beta in E.
      rewrite CM.load_eq in E. exact (vint_eqb_sound _ _ E).
Qed.

Definition surf_b (ge : genv) (pool : block) (m : mem) : bool :=
  match Genv.find_symbol ge surface_load._sSurfaceNodePool with
  | Some nb =>
      match CM.load Mint32 m nb 0 with
      | Some (Vptr P no) =>
          match ptr_of ge surface_load._sSurfacePool m with None => false | Some so =>
          Pos.leb (Genv.genv_next ge) P
          && gcell_b ge surface_load._sSurfacePool Mint32 (Vptr P so) m
          && gcell_b ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m
          && pool_lay_b no so
          && forallb (fun id =>
               match Genv.find_symbol ge id with
               | Some bp =>
                   forallb (fun j => match CM.load Mint32 m bp (4 * Z.of_nat j) with
                                     | Some hd => match swalk P no m SFUEL hd with
                                                  | Some l => forallb (surf_obj_at_b P so pool m) l
                                                  | None => false end
                                     | None => true end) (seq 0 PCELLS)
               | None => false
               end) FloorList.part_ids
          end
      | _ => false
      end
  | None => false
  end.

Lemma surf_b_sound : forall ge pool m, part_cells ge m -> surf_b ge pool m = true -> surf_obj_ok ge pool m.
Proof.
  intros ge pool m PC H. unfold surf_b in H.
  destruct (Genv.find_symbol ge surface_load._sSurfaceNodePool) as [nb|]; [ | discriminate H ].
  destruct (CM.load Mint32 m nb 0) as [[| | | | | P no]|]; try discriminate H.
  destruct (ptr_of ge surface_load._sSurfacePool m) as [so|]; [ | discriminate H ].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H Hly]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
  exists P, no, so. split; [ apply Pos.leb_le in H0; exact H0 | ].
  split; [ exact (gcell_b_sound _ _ _ _ _ H1) | split; [ exact (gcell_b_sound _ _ _ _ _ H2)
    | split; [ exact (pool_lay_b_sound _ _ Hly) | ] ] ].
  intros id bp z hd Hin Hs L.
  pose proof (PC id bp z hd Hin Hs L) as Bz.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (_ & (q & Eq)). cbn [align_chunk] in Eq.
  change (Z.of_nat PCELLS) with 1536 in Bz.
  assert (Hq : 0 <= q < 1536) by lia.
  set (j := Z.to_nat q).
  assert (Ez : z = 4 * Z.of_nat j) by (unfold j; rewrite Z2Nat.id by lia; lia).
  assert (Hj : (j < PCELLS)%nat)
    by (apply Nat2Z.inj_lt; unfold j; rewrite Z2Nat.id by lia; change (Z.of_nat PCELLS) with 1536; lia).
  rewrite Ez in L. clearbody j. clear Eq Bz Ez Hq.
  pose proof (proj1 (forallb_forall _ _) H3 id Hin) as H4. cbv beta in H4. rewrite Hs in H4.
  pose proof (proj1 (forallb_forall _ _) H4 j (proj2 (in_seq PCELLS 0 j) (conj (Nat.le_0_l j) Hj))) as H5.
  cbv beta in H5. rewrite CM.load_eq, L in H5.
  destruct (swalk P no m SFUEL hd) as [l|]; [ | discriminate H5 ].
  exists l. split; [ reflexivity | ]. apply Forall_forall. intros s Hs'.
  exact (surf_obj_at_b_sound _ _ _ _ _ (proj1 (forallb_forall _ _) H5 s Hs')).
Qed.

Definition coll_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  (Z.of_nat (List.length (filter (is_bhv_b ge pool m macro_special_objects._bhvExclamationBox) (concat rs))) <=? N_BOX)
  && (Z.of_nat (List.length (filter (is_bhv_b ge pool m macro_special_objects._bhvCannonClosed) (concat rs))) <=? N_LID).

Lemma coll_b_sound : forall ge pool m rs, coll_b ge pool m rs = true -> coll_ok ge pool m rs.
Proof.
  intros ge pool m rs H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. exact (conj H1 H2).
Qed.

Definition ctr_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge surface_load._gSurfacesAllocated, Genv.find_symbol ge surface_load._gSurfaceNodesAllocated with
  | Some ba, Some bn =>
      match CM.load Mint32 m ba 0, CM.load Mint32 m bn 0 with
      | Some (Vint a), Some (Vint n) =>
          (NS <=? Int.signed a) && (Int.signed a <=? NS + DS) && (NN <=? Int.signed n) && (Int.signed n <=? NN + DN)
      | _, _ => false
      end
  | _, _ => false
  end.

Lemma ctr_b_sound : forall ge m, ctr_b ge m = true -> ctr_ok ge m.
Proof.
  intros ge m H. unfold ctr_b in H.
  destruct (Genv.find_symbol ge surface_load._gSurfacesAllocated) as [ba|] eqn:Ha; [ | discriminate H ].
  destruct (Genv.find_symbol ge surface_load._gSurfaceNodesAllocated) as [bn|] eqn:Hn; [ | discriminate H ].
  rewrite !CM.load_eq in H.
  destruct (Mem.load Mint32 m ba 0) as [[| a | | | |]|] eqn:La; try discriminate H.
  destruct (Mem.load Mint32 m bn 0) as [[| n | | | |]|] eqn:Ln; try discriminate H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H2, H3, H4.
  exists a, n. split; [ exists ba; exact (conj Ha La) | split; [ lia | split; [ exists bn; exact (conj Hn Ln) | lia ] ] ].
Qed.

Definition ctr_s_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge surface_load._gSurfacesAllocated with
  | Some ba => match CM.load Mint32 m ba 0 with
               | Some (Vint a) => (NS <=? Int.signed a) && (Int.signed a <=? NS + DS)
               | _ => false
               end
  | None => false
  end.

Lemma ctr_s_b_sound : forall ge m, ctr_s_b ge m = true -> ctr_s_ok ge m.
Proof.
  intros ge m H. unfold ctr_s_b in H.
  destruct (Genv.find_symbol ge surface_load._gSurfacesAllocated) as [ba|] eqn:Ha; [ | discriminate H ].
  rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m ba 0) as [[| a | | | |]|] eqn:La; try discriminate H.
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1, H2.
  exists a. split; [ exists ba; exact (conj Ha La) | lia ].
Qed.

Fixpoint idx_from (n : nat) (l : list Z) : list (nat * Z) :=
  match l with [] => [] | x :: r => (n, x) :: idx_from (S n) r end.

Lemma idx_from_in : forall l n j x, nth_error l j = Some x -> In (n + j, x)%nat (idx_from n l).
Proof.
  induction l as [| y l IH]; intros n j x H; [ destruct j; discriminate H | ].
  destruct j as [| j]; cbn in H.
  - injection H as <-. left. f_equal. lia.
  - right. replace (n + S j)%nat with (S n + j)%nat by lia. exact (IH _ _ _ H).
Qed.

Definition mesh_b (ge : genv) (id : ident) (l : list Z) (m : mem) : bool :=
  match Genv.find_symbol ge id with
  | Some b => forallb (fun p => match CM.load Mint16signed m b (2 * Z.of_nat (fst p)) with
                               | Some v => veqb v (Vint (Int.repr (snd p)))
                               | None => false
                               end) (idx_from 0 l)
  | None => false
  end.

Lemma mesh_b_sound : forall ge id l m, mesh_b ge id l m = true -> mesh_ok ge id l m.
Proof.
  intros ge id l m H. unfold mesh_b in H.
  destruct (Genv.find_symbol ge id) as [b|] eqn:Hs; [ | discriminate H ].
  exists b. split; [ first [ exact Hs | reflexivity ] | ]. intros j x Hj.
  pose proof (proj1 (forallb_forall _ _) H _ (idx_from_in l 0 j x Hj)) as E. cbv beta in E.
  cbn [fst snd Nat.add] in E. rewrite CM.load_eq in E.
  destruct (Mem.load Mint16signed m b (2 * Z.of_nat j)) as [v|]; [ | discriminate E ].
  rewrite (veqb_eq _ _ E). reflexivity.
Qed.

Definition coll_set1_b (ge : genv) (pool : block) (m : mem) (k : Z) (s mesh : ident) : bool :=
  match CM.load Mint32 m pool (k * OSZ + O_CMD) with
  | Some (Vptr b o) =>
      if sym_is ge s b && (COLL_OFF <=? Ptrofs.unsigned o)
      then match CM.load Mint32 m pool (k * OSZ + O_COLL) with
           | Some (Vptr mb z) => sym_is ge mesh mb && Ptrofs.eq z Ptrofs.zero
           | _ => false end
      else true
  | _ => true end.
Definition coll_set_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  coll_set1_b ge pool m k BOXS BOXM && coll_set1_b ge pool m k LIDS LIDM.

Lemma coll_set1_b_sound : forall ge pool m k s mesh, coll_set1_b ge pool m k s mesh = true -> coll_set1 ge pool m k s mesh.
Proof.
  intros ge pool m k s mesh H b o Hs Hl Ho. unfold coll_set1_b in H. rewrite !CM.load_eq, Hl in H.
  unfold sym_is at 1 in H. rewrite Hs, Pos.eqb_refl in H.
  rewrite (proj2 (Z.leb_le _ _) Ho) in H. cbn [andb] in H.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_COLL)) as [[| | | | | mb z]|]; try discriminate H.
  apply andb_prop in H as [H1 H2]. unfold sym_is in H1.
  destruct (Genv.find_symbol ge mesh) as [b'|] eqn:Hm; [ | discriminate H1 ].
  apply Pos.eqb_eq in H1. subst b'. apply Ptrofs.same_if_eq in H2. subst z.
  exists mb. split; reflexivity.
Qed.
Lemma coll_set_b_sound : forall ge pool m k, coll_set_b ge pool m k = true -> coll_set ge pool m k.
Proof.
  intros ge pool m k H. apply andb_prop in H as [H1 H2].
  split; apply coll_set1_b_sound; assumption.
Qed.

Definition ter_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  forallb (fun i => forallb (fun k => Z.eqb (sdyn ge pool m k) 0 || Nat.eqb i 9) (nth i rs []))
          (seq 0 (List.length rs))
  && forallb (fun k => runs ge pool m k BOXS || runs ge pool m k LIDS || runs ge pool m k COINF)
             (nth 9 rs [] ++ nth 11 rs [])
  && (sumz (map (sdyn ge pool m) (nth 9 rs [])) <=? DS)
  && forallb (coll_set_b ge pool m) (concat rs)
  && mesh_b ge BOXM (shorts box_init) m && mesh_b ge LIDM (shorts lid_init) m.

Lemma ter_b_sound : forall ge pool m rs, ter_b ge pool m rs = true -> ter_ok ge pool m rs.
Proof.
  intros ge pool m rs H. unfold ter_b in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - intros i k Hk Hn. destruct (Nat.lt_ge_cases i (List.length rs)) as [Hi | Hi].
    + assert (Hs : In i (seq 0 (List.length rs))) by (apply in_seq; lia).
      pose proof (proj1 (forallb_forall _ _) H1 i Hs) as E. cbv beta in E.
      pose proof (proj1 (forallb_forall _ _) E k Hk) as E2. apply orb_true_iff in E2 as [E2 | E2].
      * apply Z.eqb_eq in E2. contradiction.
      * apply Nat.eqb_eq in E2. exact E2.
    + rewrite nth_overflow in Hk by exact Hi. destruct Hk.
  - intros i k Hi Hk.
    assert (Hk' : In k (nth 9 rs [] ++ nth 11 rs []))
      by (apply in_or_app; destruct Hi as [-> | ->]; [ left | right ]; exact Hk).
    pose proof (proj1 (forallb_forall _ _) H2 k Hk') as E. cbv beta in E.
    apply orb_true_iff in E as [E | E]; [ apply orb_true_iff in E as [E | E] | ].
    + left. exact E.
    + right. left. exact E.
    + right. right. exact E.
  - apply Z.leb_le. exact H3.
  - intros k Hk. exact (coll_set_b_sound _ _ _ _ (proj1 (forallb_forall _ _) H4 k Hk)).
  - exact (mesh_b_sound _ _ _ _ H5).
  - exact (mesh_b_sound _ _ _ _ H6).
Qed.

(* the scripts' checker (3d): each cell of each listed script against its
   initializer *)
Section ScrCheck.
  Variable G : genv.

  Definition scell_b (m : mem) (b : block) (i : nat) (d : init_data) : bool :=
    match d with
    | Init_int32 n =>
        match CM.load Mint32 m b (4 * Z.of_nat i) with Some (Vint n') => Int.eq n n' | _ => false end
    | Init_addrof t o =>
        match Genv.find_symbol G t, CM.load Mint32 m b (4 * Z.of_nat i) with
        | Some bt, Some (Vptr b' o') => Pos.eqb bt b' && Ptrofs.eq o o'
        | _, _ => false
        end
    | _ => match CM.load Mint32 m b (4 * Z.of_nat i) with Some _ => true | None => false end
    end.

  Fixpoint scells_b (m : mem) (b : block) (i : nat) (l : list init_data) : bool :=
    match l with [] => true | d :: l' => scell_b m b i d && scells_b m b (S i) l' end.

  (* the check over a symbol list l; used with l := sdedup (map v_s vm_tab),
     written out (PERF TRAP) *)
  Definition scr_b_l (l : list ident) (m : mem) : bool :=
    forallb (fun s => match Genv.find_symbol G s with
                      | Some b => scells_b m b 0 (BhvVM.words s) | None => false end) l.

  Lemma scell_b_sound : forall m b i d, scell_b m b i d = true ->
    exists v, Mem.load Mint32 m b (4 * Z.of_nat i) = Some v /\ init_val G d v.
  Proof.
    intros m b i d H. unfold scell_b in H. rewrite !CM.load_eq in H. revert H.
    generalize (4 * Z.of_nat i) as z. intros z H. destruct d;
      try (destruct (Mem.load Mint32 m b z) as [v|]; [ exists v; split; [ reflexivity | exact I ] | discriminate H ]).
    - destruct (Mem.load Mint32 m b z) as [[]|]; try discriminate H.
      apply Int.same_if_eq in H. subst. eexists; split; reflexivity.
    - destruct (Genv.find_symbol G i0) as [bt|] eqn:Eb; [ | discriminate H ].
      destruct (Mem.load Mint32 m b z) as [[]|]; try discriminate H.
      apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. apply Ptrofs.same_if_eq in H2.
      subst. eexists; split; [ reflexivity | exists b0; auto ].
  Qed.

  Lemma scells_b_sound : forall m b l i, scells_b m b i l = true ->
    forall k d, nth_error l k = Some d ->
      exists v, Mem.load Mint32 m b (4 * Z.of_nat (i + k)) = Some v /\ init_val G d v.
  Proof.
    intros m b l. induction l as [| d0 l IH]; intros i H k d Hk; [ destruct k; discriminate Hk | ].
    cbn [scells_b] in H. apply andb_prop in H as [H1 H2].
    destruct k as [|k]; cbn in Hk.
    - injection Hk as <-. rewrite Nat.add_0_r. exact (scell_b_sound _ _ _ _ H1).
    - replace (i + S k)%nat with (S i + k)%nat by lia. exact (IH _ H2 k d Hk).
  Qed.

  Lemma scr_b_l_sound : forall l, (forall s, In s (map BhvVM.v_s BhvVM.vm_tab) -> In s l) ->
    forall m, scr_b_l l m = true -> scr_ok G m.
  Proof.
    intros l Hl m H s bs i d Hs Hin Hd. unfold scr_b_l in H.
    pose proof (proj1 (forallb_forall _ l) H s (Hl s Hin)) as H1. clear H.
    cbv beta in H1. rewrite Hs in H1.
    exact (scells_b_sound _ _ _ _ H1 i d Hd).
  Qed.

  (* SOUND: the deduplicated check over every script the VM can reach *)
  Theorem scr_b_sound : forall m, scr_b_l (sdedup (map BhvVM.v_s BhvVM.vm_tab)) m = true -> scr_ok G m.
  Proof.
    exact (scr_b_l_sound (sdedup (map BhvVM.v_s BhvVM.vm_tab)) (fun s => sdedup_in s (map BhvVM.v_s BhvVM.vm_tab))).
  Qed.
End ScrCheck.

(* 3e's checkers *)
Definition mstk_b (m : mem) (pool b : block) (k : Z) : bool :=
  match ld32 m pool (k * OSZ + O_SIDX) with
  | Some (Vint d) =>
      forallb (fun n => negb (n <? Z.min (Int.unsigned d) 8)
                        || match ld32 m pool (k * OSZ + O_STK + 4 * n) with
                           | Some (Vptr b' _) => Pos.eqb b' b
                           | Some (Vint _) => true
                           | _ => false
                           end) (map Z.of_nat (seq 0 8))
  | _ => true
  end.

Definition mact_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  match CM.load Mint16signed m pool (k * OSZ + O_FLAGS) with
  | Some (Vint f) => Int.eq (Int.and f Int.one) Int.one
  | _ => false
  end
  && match Genv.find_symbol ge behavior_data._bhvMario, ld32 m pool (k * OSZ + O_CMD) with
     | Some b, Some (Vptr b' _) => Pos.eqb b' b && mstk_b m pool b k
     | _, _ => false
     end.

Lemma slot_v_inj : forall pool k k', 0 <= k < NSLOT -> 0 <= k' < NSLOT ->
  slot_v pool k = slot_v pool k' -> k = k'.
Proof.
  intros pool k k' Hk Hk' E0. unfold slot_v in E0.
  assert (E : Ptrofs.repr (k * OSZ) = Ptrofs.repr (k' * OSZ)) by congruence.
  apply (f_equal Ptrofs.unsigned) in E.
  rewrite !Ptrofs.unsigned_repr in E
    by (unfold OSZ, NSLOT in *; change Ptrofs.max_unsigned with 4294967295; lia).
  unfold OSZ in E. lia.
Qed.

Lemma in_seq8 : forall n, 0 <= n < 8 -> In n (map Z.of_nat (seq 0 8)).
Proof.
  intros n Hn. apply in_map_iff. exists (Z.to_nat n). split; [ lia | ].
  apply in_seq. lia.
Qed.

Lemma mact_b_sound : forall ge pool gmo m k, 0 <= k < NSLOT ->
  Mem.load Mint32 m gmo 0 = Some (slot_v pool k) -> mact_b ge pool m k = true -> mact_ok ge pool gmo m.
Proof.
  intros ge pool gmo m k Hk Lg H k' Hk' Lg'.
  rewrite Lg in Lg'. assert (Ek : slot_v pool k = slot_v pool k') by congruence.
  apply (slot_v_inj pool k k' Hk Hk') in Ek. subst k'.
  unfold mact_b in H. rewrite !CM.load_eq in H. apply andb_prop in H as [H1 H2]. split.
  - destruct (Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) as [[| f | | | |]|]; try discriminate H1.
    exists f. split; [ reflexivity | apply Int.same_if_eq; exact H1 ].
  - destruct (Genv.find_symbol ge behavior_data._bhvMario) as [b|] eqn:Hs; [ | discriminate H2 ].
    unfold ld32 in H2. rewrite CM.load_eq in H2.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_CMD)) as [[| | | | | b' o]|] eqn:Lc; try discriminate H2.
    apply andb_prop in H2 as [E Hst]. apply Pos.eqb_eq in E. subst b'.
    exists b. split; [ reflexivity | split; [ exists o; reflexivity | ] ].
    intros d n Ld Hn. unfold mstk_b, ld32 in Hst. rewrite CM.load_eq, Ld in Hst.
    assert (Hn8 : 0 <= n < 8) by lia.
    pose proof (proj1 (forallb_forall _ _) Hst n (in_seq8 n Hn8)) as Hc. cbv beta in Hc.
    assert (Lt : (n <? Z.min (Int.unsigned d) 8) = true) by (apply Z.ltb_lt; lia).
    rewrite Lt in Hc. cbn [negb orb] in Hc. rewrite CM.load_eq in Hc.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_STK + 4 * n)) as [[| c | | | | b' o']|]; try discriminate Hc.
    + right. exists c. reflexivity.
    + left. apply Pos.eqb_eq in Hc. subst b'. exists o'. reflexivity.
Qed.

Definition resp_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  match CM.load Mint16signed m pool (k * OSZ + O_RTYPE) with
  | Some (Vint t) =>
      (negb (Z.eqb (Int.unsigned t) 1)
       || match ld32 m pool (k * OSZ + O_RINFO) with
          | Some (Vptr b o) =>
              (sym_is ge area._gPlayerSpawnInfos b && Z.eqb (Ptrofs.unsigned o) 16)
              || match Genv.find_symbol ge surface_load._sSurfaceNodePool with
                 | Some s => match CM.load Mint32 m s 0 with
                             | Some (Vptr b' no) =>
                                 Pos.eqb b' b && (4 <=? Ptrofs.unsigned no - Ptrofs.unsigned o)
                                 && (Ptrofs.unsigned no - Ptrofs.unsigned o <=? SI_SPAN)
                             | _ => false
                             end
                 | None => false
                 end
          | _ => false
          end)
      && (negb (Z.eqb (Int.unsigned t) 2)
          || match ld32 m pool (k * OSZ + O_RINFO) with
             | Some (Vptr b o) =>
                 sym_is ge wmotr_level_data._wmotr_seg7_macro_objs b
                 && existsb (Z.eqb (Ptrofs.unsigned o)) MAC_OFFS
             | _ => false
             end)
  | _ => false
  end.

Lemma sym_is_sound : forall ge id b, sym_is ge id b = true -> Genv.find_symbol ge id = Some b.
Proof.
  intros ge id b H. unfold sym_is in H. destruct (Genv.find_symbol ge id) as [b'|]; [ | discriminate H ].
  apply Pos.eqb_eq in H. subst b'. reflexivity.
Qed.

Lemma existsb_eqb_in : forall z l, existsb (Z.eqb z) l = true -> In z l.
Proof.
  intros z l H. apply existsb_exists in H as (x & Hx & E). apply Z.eqb_eq in E. subst x. exact Hx.
Qed.

Lemma resp_b_sound : forall ge pool m k, resp_b ge pool m k = true -> resp_ok ge pool m k.
Proof.
  intros ge pool m k H. unfold resp_ok. unfold resp_b, ld32 in H. rewrite !CM.load_eq in H.
  destruct (Mem.load Mint16signed m pool (k * OSZ + O_RTYPE)) as [[| t | | | |]|]; try discriminate H.
  apply andb_prop in H as [H1 H2]. exists t. split; [ reflexivity | split ].
  - intros Et. rewrite Et in H1. cbn [Z.eqb negb orb Pos.eqb] in H1.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_RINFO)) as [[| | | | | b o]|]; try discriminate H1.
    exists b, o. split; [ reflexivity | ].
    apply orb_true_iff in H1 as [H1 | H1]; [ left | right ].
    + apply andb_prop in H1 as [A B]. split; [ exact (sym_is_sound _ _ _ A) | apply Z.eqb_eq; exact B ].
    + destruct (Genv.find_symbol ge surface_load._sSurfaceNodePool) as [s|] eqn:Hs; [ | discriminate H1 ].
      rewrite CM.load_eq in H1.
      destruct (Mem.load Mint32 m s 0) as [[| | | | | b' no]|] eqn:Ls; try discriminate H1.
      apply andb_prop in H1 as [H1 C]. apply andb_prop in H1 as [A B]. apply Pos.eqb_eq in A. subst b'.
      apply Z.leb_le in B. apply Z.leb_le in C.
      exists no. split; [ exists s; exact (conj Hs Ls) | exact (conj B C) ].
  - intros Et. rewrite Et in H2. cbn [Z.eqb negb orb Pos.eqb] in H2.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_RINFO)) as [[| | | | | b o]|]; try discriminate H2.
    exists b, o. split; [ reflexivity | ].
    apply andb_prop in H2 as [A B]. exact (conj (sym_is_sound _ _ _ A) (existsb_eqb_in _ _ B)).
Qed.

Definition slot_node_b (pool : block) (ov : option val) : bool :=
  match ov with
  | Some (Vptr b o) => Pos.eqb b pool && match slot_of (Ptrofs.unsigned o) with Some _ => true | None => false end
  | _ => false
  end.

Lemma slot_node_b_sound : forall pool ov, slot_node_b pool ov = true -> slot_node pool ov.
Proof.
  intros pool ov H. destruct ov as [[| | | | | b o]|]; try discriminate H.
  cbn [slot_node_b] in H. apply andb_prop in H as [Hb Hs]. apply Pos.eqb_eq in Hb. subst b.
  destruct (slot_of (Ptrofs.unsigned o)) as [j|] eqn:Hj; [ | discriminate Hs ].
  destruct (slot_of_spec _ _ Hj) as (Hr & Ho). exists j. split; [ exact Hr | ].
  unfold slot_v. rewrite <- Ho, Ptrofs.repr_unsigned. reflexivity.
Qed.

Definition gfx_b (ge : genv) (pool : block) (m : mem) : bool :=
  match Genv.find_symbol ge area._gObjParentGraphNode with
  | Some bpg =>
      forallb (fun k => match ld32 m pool (k * OSZ + G_PAR) with
                        | Some v => veqb v (Vptr bpg Ptrofs.zero) | None => false end
                        && slot_node_b pool (ld32 m pool (k * OSZ + G_PREV))
                        && slot_node_b pool (ld32 m pool (k * OSZ + G_NEXT)))
              (map Z.of_nat (seq 0 240))
      && match ld32 m bpg G_CHILD with
         | Some (Vint i) => Int.eq i Int.zero
         | ov => slot_node_b pool ov
         end
  | None => false
  end.

Lemma gfx_b_sound : forall ge pool m, gfx_b ge pool m = true -> gfx_ok ge pool m.
Proof.
  intros ge pool m H bpg Hs. unfold gfx_b in H. rewrite Hs in H. apply andb_prop in H as [H1 H2]. split.
  - intros k Hk.
    assert (Hin : In k (map Z.of_nat (seq 0 240))).
    { apply in_map_iff. exists (Z.to_nat k). split; [ lia | apply in_seq; unfold NSLOT in Hk; lia ]. }
    pose proof (proj1 (forallb_forall _ _) H1 k Hin) as Hc. cbv beta in Hc.
    apply andb_prop in Hc as [Hc Hn]. apply andb_prop in Hc as [Hp Hv].
    unfold ld32 in *. rewrite !CM.load_eq in *.
    split; [ | split; [ exact (slot_node_b_sound _ _ Hv) | exact (slot_node_b_sound _ _ Hn) ] ].
    destruct (Mem.load Mint32 m pool (k * OSZ + G_PAR)) as [v|]; [ | discriminate Hp ].
    apply veqb_eq in Hp. subst v. reflexivity.
  - unfold ld32 in H2. rewrite CM.load_eq in H2.
    destruct (Mem.load Mint32 m bpg G_CHILD) as [[| i | | | | b o]|] eqn:L.
    + right. exact (slot_node_b_sound _ _ H2).
    + left. apply Int.same_if_eq in H2. subst i. reflexivity.
    + right. exact (slot_node_b_sound _ _ H2).
    + right. exact (slot_node_b_sound _ _ H2).
    + right. exact (slot_node_b_sound _ _ H2).
    + right. exact (slot_node_b_sound _ _ H2).
    + right. exact (slot_node_b_sound _ _ H2).
Qed.

Definition msurf_b (ge : genv) (bm : block) (m : mem) : bool :=
  forallb (fun z => match ld32 m bm z with
                    | Some (Vint i) => Int.eq i Int.zero
                    | Some (Vptr b o) =>
                        match Genv.find_symbol ge surface_load._sSurfacePool with
                        | Some s => match ld32 m s 0 with
                                    | Some (Vptr P so) => negb (Pos.eqb b P) || in_sp so (Ptrofs.unsigned o)
                                    | _ => true
                                    end
                        | None => true
                        end
                    | _ => false
                    end) MSURF.

Lemma msurf_b_sound : forall ge bm m, msurf_b ge bm m = true -> msurf_ok ge bm m.
Proof.
  intros ge bm m H z v Hz L. pose proof (proj1 (forallb_forall _ _) H z Hz) as Hc. cbv beta in Hc.
  unfold ld32 in Hc. rewrite CM.load_eq, L in Hc.
  destruct v as [| i | | | | P o]; try discriminate Hc.
  - left. apply Int.same_if_eq in Hc. subst i. reflexivity.
  - right. exists P, o. split; [ reflexivity | ]. intros Q so (s & Hs & Ls).
    rewrite Hs in Hc. unfold ld32 in Hc. rewrite CM.load_eq, Ls in Hc.
    apply orb_true_iff in Hc as [Hc | Hc]; [ left | right; exact Hc ].
    intros E. subst Q. rewrite Pos.eqb_refl in Hc. discriminate Hc.
Qed.

Definition par_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  forallb (fun k => match ld32 m pool (k * OSZ + O_PARENT) with
                    | Some (Vint i) => Int.eq i Int.zero
                    | ov => slot_node_b pool ov
                    end) (concat rs)
  && forallb (fun k => forallb (fun id => negb (runs ge pool m k id)
                                          || slot_node_b pool (ld32 m pool (k * OSZ + O_PARENT))) pbc_ids)
       (concat rs).

Lemma par_b_sound : forall ge pool m rs, par_b ge pool m rs = true -> par_ok ge pool m rs.
Proof.
  intros ge pool m rs H. unfold par_b in H. apply andb_prop in H as [H1 H2]. split.
  - intros k Hk.
    pose proof (proj1 (forallb_forall _ _) H1 k Hk) as Hc. cbv beta in Hc.
    unfold ld32 in Hc. rewrite CM.load_eq in Hc.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_PARENT)) as [[| i | | | | b o]|] eqn:L;
      try (right; exact (slot_node_b_sound _ _ Hc)).
    left. cbv iota beta in Hc. apply Int.same_if_eq in Hc. subst i. reflexivity.
  - intros k id Hk Hid Hr. pose proof (proj1 (forallb_forall _ _) H2 k Hk) as Hc. cbv beta in Hc.
    pose proof (proj1 (forallb_forall _ _) Hc id Hid) as Hd. cbv beta in Hd.
    rewrite Hr in Hd. cbn [negb orb] in Hd. unfold ld32 in Hd. rewrite CM.load_eq in Hd.
    exact (slot_node_b_sound _ _ Hd).
Qed.

(* 3h's checkers: vm_tab and sp_scripts come in as arguments (vt, sp), so
   each is computed once per check and no proof unfolds them *)
Section Chk3h.
  Variable ge : genv.
  Variables pool : block.
  Variable m : mem.

  Lemma st_b_sound : forall k st, st_b ge pool m k st = true -> vm_at ge pool m k st.
  Proof.
    intros k st H. destruct (vm_b_sound_gen ge pool m k [st] ltac:(cbn [existsb]; rewrite H; reflexivity))
      as (st' & Hin & R). destruct Hin as [<- | []]. exact R.
  Qed.

  (* MVM at Mario's slot k *)
  Definition mvm_b (vt : list BhvVM.vst) (k : Z) : bool :=
    existsb (fun st => Pos.eqb (BhvVM.v_s st) behavior_data._bhvMario && st_b ge pool m k st) vt.

  Lemma mvm_b_sound : forall gmo k, 0 <= k < NSLOT ->
    Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    mvm_b BhvVM.vm_tab k = true -> mvm_ok ge pool gmo m.
  Proof.
    intros gmo k Hk Lg H k' Hk' Lg'.
    rewrite Lg in Lg'. assert (Ek : slot_v pool k = slot_v pool k') by congruence.
    apply (slot_v_inj pool k k' Hk Hk') in Ek. subst k'.
    unfold mvm_b in H. apply (proj1 (existsb_exists _ _)) in H as (st & Hin & H). apply andb_prop in H as [E H].
    apply Pos.eqb_eq in E. exists st. exact (conj Hin (conj E (st_b_sound k st H))).
  Qed.

  (* ANIM *)
  Definition init_ld_b (b : block) (z : Z) (d : init_data) : bool :=
    match d with
    | Init_int16 n =>
        match CM.load Mint16signed m b z with Some (Vint n') => Int.eq (Int.sign_ext 16 n) n' | _ => false end
    | Init_int32 n =>
        match CM.load Mint32 m b z with Some (Vint n') => Int.eq n n' | _ => false end
    | Init_addrof t o =>
        match Genv.find_symbol ge t, CM.load Mint32 m b z with
        | Some bt, Some (Vptr b' o') => Pos.eqb bt b' && Ptrofs.eq o o'
        | _, _ => false
        end
    | _ => true
    end.

  Lemma init_ld_b_sound : forall b z d, init_ld_b b z d = true -> init_ld ge m b z d.
  Proof.
    intros b z d H. unfold init_ld_b in H.
    destruct d as [n | n | n | n | f | f | sz | t o]; cbn [init_ld]; try exact I;
      rewrite ?CM.load_eq in H.
    - destruct (Mem.load Mint16signed m b z) as [[| i | | | | ]|]; try discriminate H.
      apply Int.same_if_eq in H. rewrite H. reflexivity.
    - destruct (Mem.load Mint32 m b z) as [[| i | | | | ]|]; try discriminate H.
      apply Int.same_if_eq in H. rewrite H. reflexivity.
    - destruct (Genv.find_symbol ge t) as [bt|] eqn:Eb; [ | discriminate H ].
      destruct (Mem.load Mint32 m b z) as [[| | | | | b' o']|]; try discriminate H.
      apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. apply Ptrofs.same_if_eq in H2.
      subst b' o'. exists bt. split; reflexivity.
  Qed.

  Definition anim_b : bool :=
    forallb (fun t => match Genv.find_symbol ge t with
                      | Some b => forallb (fun zd => init_ld_b b (fst zd) (snd zd)) (icells 0 (ldata_words t))
                      | None => true end) anim_ids.

  Lemma anim_b_sound : anim_b = true -> anim_ok ge m.
  Proof.
    intros H t bt z d Ht Hs Hi. unfold anim_b in H.
    pose proof (proj1 (forallb_forall _ _) H t Ht) as H1. cbv beta in H1. rewrite Hs in H1.
    exact (init_ld_b_sound _ _ _ (proj1 (forallb_forall _ _) H1 (z, d) Hi)).
  Qed.

  Definition dp_b : bool :=
    forallb (fun p => match Genv.find_symbol ge p with
                      | Some bp => match Genv.find_symbol ge behavior_data._bhvWaterDroplet with
                                   | Some bwd => veqb (match CM.load Mint32 m bp 4 with Some v => v | None => Vundef end)
                                                      (Vptr bwd Ptrofs.zero)
                                   | None => false end
                      | None => true end) dparams.

  Lemma dp_b_sound : dp_b = true -> dp_ok ge m.
  Proof.
    intros H p bp Hp Hs. unfold dp_b in H.
    pose proof (proj1 (forallb_forall _ _) H p Hp) as H1. cbv beta in H1. rewrite Hs in H1.
    destruct (Genv.find_symbol ge behavior_data._bhvWaterDroplet) as [bwd|]; [ | discriminate H1 ].
    exists bwd. split; [ reflexivity | ].
    apply veqb_eq in H1. rewrite CM.load_eq in H1.
    destruct (Mem.load Mint32 m bp 4); [ congruence | discriminate H1 ].
  Qed.

  Definition ncoll_b (rs : list (list Z)) : bool :=
    forallb (fun k => match CM.load Mint16signed m pool (k * OSZ + O_NCOLL) with
                      | Some (Vint n) => (0 <=? Int.signed n) && (Int.signed n <=? 4)
                      | _ => false end) (concat rs).

  Lemma ncoll_b_sound : forall rs, ncoll_b rs = true -> ncoll_ok pool m rs.
  Proof.
    intros rs H k Hk. pose proof (proj1 (forallb_forall _ _) H k Hk) as H1. cbv beta in H1.
    rewrite CM.load_eq in H1.
    destruct (Mem.load Mint16signed m pool (k * OSZ + O_NCOLL)) as [[| n | | | |]|]; try discriminate H1.
    apply andb_prop in H1 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B.
    exists n. split; [ reflexivity | lia ].
  Qed.

  Definition mcoll_b (k : Z) : bool :=
    forallb (fun i => match CM.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) with
                      | Some v => slot_ptr_b pool v | None => false end) [0; 1; 2; 3].

  Lemma mcoll_b_sound : forall gmo k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    mcoll_b k = true -> mcoll_ok pool gmo m.
  Proof.
    intros gmo k Hk Lg H k' Hk' Lg' i Hi.
    rewrite Lg in Lg'. assert (Ek : slot_v pool k = slot_v pool k') by congruence.
    apply (slot_v_inj pool k k' Hk Hk') in Ek. subst k'.
    assert (Hin : In i [0; 1; 2; 3]) by (cbn; lia).
    pose proof (proj1 (forallb_forall _ _) H i Hin) as H1. cbv beta in H1. rewrite CM.load_eq in H1.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i)) as [v|]; [ | discriminate H1 ].
    exists v. split; [ reflexivity | exact (slot_ptr_b_sound pool v H1) ].
  Qed.

  (* CLS *)
  Definition sp_b (vt : list BhvVM.vst) (sp : list ident) (k : Z) : bool :=
    existsb (fun st => existsb (Pos.eqb (BhvVM.v_s st)) sp && st_b ge pool m k st) vt.

  Lemma sp_b_sound : forall k, sp_b BhvVM.vm_tab sp_scripts k = true -> sp_vm ge pool m k.
  Proof.
    intros k H. unfold sp_b in H.
    apply (proj1 (existsb_exists _ _)) in H as (st & Hin & H). apply andb_prop in H as [E H].
    apply (proj1 (existsb_exists _ _)) in E as (s & Hs & E). apply Pos.eqb_eq in E.
    exists st. split; [ exact Hin | split; [ rewrite E; exact Hs | exact (st_b_sound k st H) ] ].
  Qed.

  Definition cls_type_b (vt : list BhvVM.vst) (sp : list ident) (rs : list (list Z)) : bool :=
    forallb (fun k => match ld32 m pool (k * OSZ + O_INTERACT_TYPE) with
                      | Some (Vint t) => negb (Z.eqb (Int.unsigned t) INTERACT_POLE
                                               || Z.eqb (Int.unsigned t) INTERACT_CANNON_BASE)
                                         || sp_b vt sp k
                      | _ => true end) (concat rs).

  Definition owner_b (vt : list BhvVM.vst) (sp : list ident) (P : block) (s : val) : bool :=
    match s with
    | Vptr b o =>
        if eq_block b P then
          match CM.load Mint32 m P (Ptrofs.unsigned o + S_OBJ) with
          | Some (Vptr pb po) =>
              if eq_block pb pool then
                match slot_of (Ptrofs.unsigned po) with Some k => sp_b vt sp k | None => true end
              else true
          | _ => true
          end
        else true
    | _ => true
    end.

  Definition cls_surf_b (vt : list BhvVM.vst) (sp : list ident) : bool :=
    match Genv.find_symbol ge surface_load._sSurfaceNodePool with
    | Some nb =>
        match CM.load Mint32 m nb 0 with
        | Some (Vptr P no) =>
            forallb (fun id =>
              match Genv.find_symbol ge id with
              | Some bp =>
                  forallb (fun j => match CM.load Mint32 m bp (4 * Z.of_nat j) with
                                    | Some hd => match swalk P no m SFUEL hd with
                                                 | Some l => forallb (owner_b vt sp P) l
                                                 | None => true end
                                    | None => true end) (seq 0 PCELLS)
              | None => true
              end) FloorList.part_ids
        | _ => true
        end
    | None => true
    end.

  Definition cls_b (vt : list BhvVM.vst) (sp : list ident) (rs : list (list Z)) : bool :=
    cls_type_b vt sp rs && cls_surf_b vt sp.

  Lemma cls_b_sound : forall rs, part_cells ge m ->
    cls_b BhvVM.vm_tab sp_scripts rs = true -> cls_ok ge pool m rs.
  Proof.
    intros rs PC H. unfold cls_b in H. apply andb_prop in H as [Ht Hs]. split.
    - intros k t Hk L Ht'. unfold cls_type_b in Ht.
      pose proof (proj1 (forallb_forall _ _) Ht k Hk) as E. cbv beta in E.
      unfold ld32 in E. rewrite CM.load_eq, L in E.
      apply orb_true_iff in E as [E | E]; [ | exact (sp_b_sound k E) ].
      exfalso. apply negb_true_iff in E. apply orb_false_iff in E as [E1 E2].
      apply Z.eqb_neq in E1. apply Z.eqb_neq in E2. destruct Ht'; contradiction.
    - split.
      { intros id bp z Hin Hsy L. destruct (Mem.load Mint32 m bp z) as [hd |] eqn:L0; [ | destruct (L eq_refl) ].
        pose proof (PC id bp z hd Hin Hsy L0) as Bz. change (Z.of_nat PCELLS) with 1536 in Bz.
        change Ptrofs.max_unsigned with 4294967295. lia. }
      intros P no so id bp z hd l o k _ _ (nb & Hnb & Lnb) Hin Hsy L Hw Ho _ Hk Lo.
      unfold cls_surf_b in Hs. rewrite Hnb, CM.load_eq, Lnb in Hs.
      pose proof (PC id bp z hd Hin Hsy L) as Bz.
      destruct (Mem.load_valid_access _ _ _ _ _ L) as (_ & (q & Eq)). cbn [align_chunk] in Eq.
      change (Z.of_nat PCELLS) with 1536 in Bz.
      assert (Hq : 0 <= q < 1536) by lia.
      set (j := Z.to_nat q).
      assert (Ez : z = 4 * Z.of_nat j) by (unfold j; rewrite Z2Nat.id by lia; lia).
      assert (Hj : (j < PCELLS)%nat)
        by (apply Nat2Z.inj_lt; unfold j; rewrite Z2Nat.id by lia; change (Z.of_nat PCELLS) with 1536; lia).
      rewrite Ez in L. clearbody j. clear Eq Bz Ez Hq.
      pose proof (proj1 (forallb_forall _ _) Hs id Hin) as H4. cbv beta in H4. rewrite Hsy in H4.
      pose proof (proj1 (forallb_forall _ _) H4 j (proj2 (in_seq PCELLS 0 j) (conj (Nat.le_0_l j) Hj))) as H5.
      cbv beta in H5. rewrite CM.load_eq, L, Hw in H5.
      pose proof (proj1 (forallb_forall _ _) H5 _ Ho) as H6. unfold owner_b in H6.
      destruct (eq_block P P) as [_ | N]; [ | contradiction N; reflexivity ].
      rewrite CM.load_eq, Lo in H6. unfold slot_v in H6.
      destruct (eq_block pool pool) as [_ | N]; [ | contradiction N; reflexivity ].
      rewrite Ptrofs.unsigned_repr in H6
        by (unfold OSZ, NSLOT in *; change Ptrofs.max_unsigned with 4294967295; lia).
      assert (Sk : slot_of (k * OSZ) = Some k).
      { unfold slot_of. unfold OSZ, NSLOT in *.
        replace ((0 <=? k * 608) && (k * 608 <? 240 * 608) && ((k * 608) mod 608 =? 0)) with true
          by (symmetry; rewrite Z_mod_mult; apply andb_true_iff; split; [ apply andb_true_iff; split | ];
              [ apply Z.leb_le; lia | apply Z.ltb_lt; lia | apply Z.eqb_refl ]).
        rewrite Z_div_mult by lia. reflexivity. }
      rewrite Sk in H6. exact (sp_b_sound k H6).
  Qed.
End Chk3h.

(* TIE's checker (2026-11-07) *)
Section ChkTie.
  Variable ge : genv.
  Variables pool bm : block.
  Variable m : mem.

  Lemma is_bhv_b_true : forall k id, is_bhv ge pool m k id -> is_bhv_b ge pool m id k = true.
  Proof.
    intros k id (b & Hs & L). unfold is_bhv_b, ld32. rewrite Hs, CM.load_eq, L. unfold veqb.
    destruct (Val.eq _ _) as [_ | N]; [ reflexivity | contradiction N; reflexivity ].
  Qed.

  Definition pc_run_b (k : Z) : bool := runs ge pool m k POLES || runs ge pool m k CANS.
  Lemma pc_run_b_iff : forall k, pc_run_b k = true <-> pc_run ge pool m k.
  Proof. intros k. exact (orb_true_iff _ _). Qed.

  Definition pca_b (rs : list (list Z)) : bool :=
    forallb (fun k => negb (pc_run_b k)
      || match CM.load Mint16signed m pool (k * OSZ + O_FLAGS) with
         | Some (Vint f) => Int.eq (Int.and f Int.one) Int.one | _ => false end) (concat rs).
  Lemma pca_b_sound : forall rs, pca_b rs = true -> pca_ok ge pool m rs.
  Proof.
    intros rs H k Hk P. pose proof (proj1 (forallb_forall _ _) H k Hk) as E. cbv beta in E.
    rewrite (proj2 (pc_run_b_iff k) P) in E. cbn [negb orb] in E. rewrite CM.load_eq in E.
    destruct (Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) as [[| f | | | |]|]; try discriminate E.
    exists f. split; [ reflexivity | exact (Int.same_if_eq _ _ E) ].
  Qed.

  Definition tie_b (vt : list BhvVM.vst) (sp : list ident) (rs : list (list Z)) : bool :=
    forallb (fun k => forallb (fun bh => negb (is_bhv_b ge pool m bh k) || sp_b ge pool m vt sp k) tie_bhvs)
      (concat rs)
    && match ld32 m bm 12 with
       | Some (Vint a) =>
           negb (existsb (Z.eqb (Int.unsigned a)) used_acts)
           || match ld32 m bm USED_OFF with
              | Some (Vptr b o) =>
                  (if eq_block b pool then true else false)
                  && match slot_of (Ptrofs.unsigned o) with
                     | Some k => sp_b ge pool m vt sp k && (existsb (Z.eqb k) (concat rs) && pc_run_b k)
                     | None => false end
              | _ => false
              end
       | _ => true
       end.

  Lemma tie_b_sound : forall rs, tie_b BhvVM.vm_tab sp_scripts rs = true -> tie_ok ge pool bm m rs.
  Proof.
    intros rs H. unfold tie_b in H. apply andb_prop in H as [H1 H2]. split.
    - intros k bh Hk Hb Hi.
      pose proof (proj1 (forallb_forall _ _) H1 k Hk) as E. cbv beta in E.
      pose proof (proj1 (forallb_forall _ _) E bh Hb) as E2. cbv beta in E2.
      rewrite (is_bhv_b_true k bh Hi) in E2. cbn [negb orb] in E2. exact (sp_b_sound ge pool m k E2).
    - intros a La Ha. unfold ld32 in H2. rewrite !CM.load_eq, La in H2.
      assert (Ea : existsb (Z.eqb (Int.unsigned a)) used_acts = true)
        by (apply existsb_exists; exists (Int.unsigned a); split; [ exact Ha | apply Z.eqb_refl ]).
      rewrite Ea in H2. cbn [negb orb] in H2.
      destruct (Mem.load Mint32 m bm USED_OFF) as [[| | | | | b o]|]; try discriminate H2.
      destruct (eq_block b pool) as [-> | _]; [ | discriminate H2 ]. cbn [andb] in H2.
      destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:Hk; [ | discriminate H2 ].
      destruct (slot_of_spec _ _ Hk) as (Rk & Eo).
      apply andb_prop in H2 as [H2 H3]. apply andb_prop in H3 as [H3 H4].
      apply existsb_exists in H3 as (k' & Hin & E3). apply Z.eqb_eq in E3. subst k'.
      exists k. split; [ exact Rk | split; [ | exact (conj (sp_b_sound ge pool m k H2) (conj Hin (proj1 (pc_run_b_iff k) H4))) ] ].
      unfold slot_v. rewrite <- Eo, Ptrofs.repr_unsigned. reflexivity.
  Qed.
End ChkTie.

(* PINS' checker (2026-11-09) *)
Section ChkPin.
  Variable ge : genv.
  Variable pool : block.
  Variable m : mem.

  Definition pole_pin_b (o : Z) : bool :=
    existsb (fun '(x, z, base, top) =>
               f32_at_b pool m (o + O_POSX) (f32z x) && f32_at_b pool m (o + O_POSY) (f32z base)
               && f32_at_b pool m (o + O_POSZ) (f32z z)
               && f32_at_b pool m (o + HITBOX_DOWN_OFF) (Vsingle Float32.zero)
               && match ld32 m pool (o + O_BPARAMS) with
                  | Some (Vint p) => Z.eqb (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10) (top - base)
                  | _ => false
                  end) wmotr_pole_xz_list.

  Lemma pole_pin_b_sound : forall o, pole_pin_b o = true -> pole_pin m pool o.
  Proof.
    intros o H. apply existsb_exists in H as ([[[x z] base] top] & Hin & H).
    apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    unfold ld32 in H5. rewrite CM.load_eq in H5.
    destruct (Mem.load Mint32 m pool (o + O_BPARAMS)) as [[| p | | | |]|] eqn:Lp; try discriminate H5.
    exists x, z, base, top, p. split; [ exact Hin | ].
    split; [ exact (f32_at_b_sound _ _ _ _ H1) | split; [ exact (f32_at_b_sound _ _ _ _ H2) | ] ].
    split; [ exact (f32_at_b_sound _ _ _ _ H3) | split; [ exact (f32_at_b_sound _ _ _ _ H4) | ] ].
    split; [ exact Lp | apply Z.eqb_eq; exact H5 ].
  Qed.

  Definition pin_b (k : Z) : bool :=
    match ld32 m pool (k * OSZ + O_INTERACT_TYPE) with
    | Some (Vint t) =>
        (negb (Z.eqb (Int.unsigned t) INTERACT_POLE) || runs ge pool m k POLES)
        && (negb (Z.eqb (Int.unsigned t) INTERACT_CANNON_BASE) || runs ge pool m k CANS)
        && (negb (runs ge pool m k CANS) || Z.eqb (Int.unsigned t) INTERACT_CANNON_BASE
            || cannon_xz_b pool m (k * OSZ))
        && (negb (Z.eqb (Int.unsigned t) INTERACT_TEXT) || runs ge pool m k TEXTS)
    | Some _ => false
    | None => true
    end
    && (negb (runs ge pool m k POLES) || pole_pin_b (k * OSZ)).

  Definition can_pin_b0 (k : Z) : bool :=
    match Genv.find_symbol ge CANS with
    | Some b => match ld32 m pool (k * OSZ + O_CMD) with
                | Some (Vptr b' o) =>
                    negb (Pos.eqb b b')
                    || (Z.eqb (Ptrofs.unsigned o) 0
                        && existsb (fun y => f32_at_b pool m (k * OSZ + O_POSY) (f32z y)) cannon_lids)
                    || Z.leb 28 (Ptrofs.unsigned o)
                | _ => true end
    | None => true
    end.

  Lemma can_pin_b0_sound : forall k, can_pin_b0 k = true -> can_pin ge pool m k.
  Proof.
    intros k H b o Hb L. unfold can_pin_b0 in H. rewrite Hb, L, Pos.eqb_refl in H. cbn [negb orb] in H.
    apply orb_true_iff in H as [H | H]; [ left | right; apply Z.leb_le; exact H ].
    apply andb_prop in H as [H1 H2]. split; [ apply Z.eqb_eq; exact H1 | ].
    apply existsb_exists in H2 as (y & Hy & Ly). exists y. exact (conj Hy (f32_at_b_sound _ _ _ _ Ly)).
  Qed.

  (* the cannon trajectory's checker (2026-11-09) *)
  Definition i32_at_b (o : Z) (i : int) : bool :=
    match ld32 m pool o with Some (Vint j) => Int.eq j i | _ => false end.

  Lemma i32_at_b_sound : forall o i, i32_at_b o i = true -> Mem.load Mint32 m pool o = Some (Vint i).
  Proof.
    intros o i H. unfold i32_at_b, ld32 in H. rewrite CM.load_eq in H.
    destruct (Mem.load Mint32 m pool o) as [[| j | | | |]|]; try discriminate H.
    apply Int.same_if_eq in H. subst j. reflexivity.
  Qed.

  Definition pos_b (o x y z : Z) : bool :=
    f32_at_b pool m (o + O_POSX) (f32z x) && f32_at_b pool m (o + O_POSY) (f32z y)
    && f32_at_b pool m (o + O_POSZ) (f32z z).

  Lemma pos_b_sound : forall o x y z, pos_b o x y z = true -> can_pos m pool o x y z.
  Proof.
    intros o x y z H. unfold pos_b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exact (conj (f32_at_b_sound _ _ _ _ H1) (conj (f32_at_b_sound _ _ _ _ H2) (f32_at_b_sound _ _ _ _ H3))).
  Qed.

  Definition home_b (o x y z : Z) : bool :=
    f32_at_b pool m (o + O_HOMEX) (f32z x) && f32_at_b pool m (o + O_HOMEY) (f32z y)
    && f32_at_b pool m (o + O_HOMEZ) (f32z z).

  Lemma home_b_sound : forall o x y z, home_b o x y z = true -> can_home m pool o x y z.
  Proof.
    intros o x y z H. unfold home_b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exact (conj (f32_at_b_sound _ _ _ _ H1) (conj (f32_at_b_sound _ _ _ _ H2) (f32_at_b_sound _ _ _ _ H3))).
  Qed.

  Definition apt0_b (o : Z) : bool :=
    i32_at_b (o + O_ACTION) Int.zero && i32_at_b (o + O_PREVACT) Int.zero && i32_at_b (o + O_TIMER) Int.zero.

  Lemma apt0_b_sound : forall o, apt0_b o = true -> can_apt m pool o Int.zero Int.zero Int.zero.
  Proof.
    intros o H. unfold apt0_b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    exact (conj (i32_at_b_sound _ _ H1) (conj (i32_at_b_sound _ _ H2) (i32_at_b_sound _ _ H3))).
  Qed.

  Definition can0_b (o : Z) : bool :=
    existsb (fun '(x, y, z) => pos_b o x y z) cannon_lid_xyz && apt0_b o.
  Definition can7_b (o : Z) : bool :=
    existsb (fun '(x, y, z) => pos_b o x (y - CANNON_DROP) z) cannon_lid_xyz && apt0_b o.
  Definition can8_b (o : Z) : bool :=
    match ld32 m pool (o + O_ACTION), ld32 m pool (o + O_PREVACT), ld32 m pool (o + O_TIMER) with
    | Some (Vint a), Some (Vint p), Some (Vint t) =>
        existsb (fun '(x, y, z) =>
          home_b o x (y - CANNON_DROP) z
          && existsb (fun d => existsb (fun kk =>
               pos_b o (x + d) (y - CANNON_DROP + CANNON_RISE * kk) (z + d)
               && traj_b (Int.signed a) (Int.signed p) (Int.signed t) d kk)
               (map Z.of_nat (seq 0 70))) cannon_jit) cannon_lid_xyz
    | _, _, _ => false
    end.

  Lemma can0_b_sound : forall o, can0_b o = true -> can0 m pool o.
  Proof.
    intros o H. unfold can0_b in H. apply andb_prop in H as [H Ha].
    apply existsb_exists in H as ([[x y] z] & Hin & Hp).
    exists x, y, z. exact (conj Hin (conj (pos_b_sound _ _ _ _ Hp) (apt0_b_sound _ Ha))).
  Qed.

  Lemma can7_b_sound : forall o, can7_b o = true -> can7 m pool o.
  Proof.
    intros o H. unfold can7_b in H. apply andb_prop in H as [H Ha].
    apply existsb_exists in H as ([[x y] z] & Hin & Hp).
    exists x, y, z. exact (conj Hin (conj (pos_b_sound _ _ _ _ Hp) (apt0_b_sound _ Ha))).
  Qed.

  Lemma can8_b_sound : forall o, can8_b o = true -> can8 m pool o.
  Proof.
    intros o H. unfold can8_b, ld32 in H. rewrite !CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (o + O_ACTION)) as [[| a | | | |]|] eqn:La; try discriminate H.
    destruct (Mem.load Mint32 m pool (o + O_PREVACT)) as [[| p | | | |]|] eqn:Lp; try discriminate H.
    destruct (Mem.load Mint32 m pool (o + O_TIMER)) as [[| t | | | |]|] eqn:Lt; try discriminate H.
    apply existsb_exists in H as ([[x y] z] & Hin & H). apply andb_prop in H as [Hh H].
    apply existsb_exists in H as (d & _ & H). apply existsb_exists in H as (kk & _ & H).
    apply andb_prop in H as [Hp Ht].
    exists x, y, z, d, kk, a, p, t. split; [ exact Hin | split; [ exact (home_b_sound _ _ _ _ Hh) | ] ].
    split; [ exact (pos_b_sound _ _ _ _ Hp) | split; [ exact (conj La (conj Lp Lt)) | exact Ht ] ].
  Qed.

  Definition can_cl_b (c o : Z) : bool :=
    if c =? 0 then can0_b o else if c =? 1 then can7_b o else if c =? 2 then can8_b o else false.

  Lemma can_cl_b_sound : forall c o, can_cl_b c o = true -> can_cl c m pool o.
  Proof.
    intros c o H. unfold can_cl_b in H. unfold can_cl.
    destruct (c =? 0); [ exact (can0_b_sound _ H) | ].
    destruct (c =? 1); [ exact (can7_b_sound _ H) | ].
    destruct (c =? 2); [ exact (can8_b_sound _ H) | discriminate H ].
  Qed.

  Definition can_traj_b (k : Z) : bool :=
    match Genv.find_symbol ge CANS with
    | Some b => match ld32 m pool (k * OSZ + O_CMD) with
                | Some (Vptr b' o) => negb (Pos.eqb b b') || can_cl_b (ccls (Ptrofs.unsigned o)) (k * OSZ)
                | _ => true end
    | None => true
    end.

  Lemma can_traj_b_sound : forall k, can_traj_b k = true -> can_traj ge pool m k.
  Proof.
    intros k H b o Hb L. unfold can_traj_b in H. rewrite Hb, L, Pos.eqb_refl in H. cbn [negb orb] in H.
    exact (can_cl_b_sound _ _ H).
  Qed.

  (* the slot table (2026-11-13) is its own checker *)
  Definition can_pin_b (k : Z) : bool :=
    can_pin_b0 k && can_traj_b k && forallb (row_b ge pool m k) slot_tab.

  Lemma pin_b_sound : forall k, pin_b k = true -> can_pin_b k = true -> pin_at ge pool m k.
  Proof.
    intros k H Hcb. unfold can_pin_b in Hcb. apply andb_prop in Hcb as [Hcb Htb]. apply andb_prop in Hcb as [Hcb Hct].
    split; [ | split; [ | split; [ exact (can_pin_b0_sound k Hcb) | split; [ exact (can_traj_b_sound k Hct) | exact Htb ] ] ] ].
    all: unfold pin_b in H; apply andb_prop in H as [H Hp].
    2: { intros Hr. rewrite Hr in Hp. cbn [negb orb] in Hp. exact (pole_pin_b_sound _ Hp). }
    - intros t Lt. unfold ld32 in H. rewrite CM.load_eq, Lt in H.
      apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
      split; [ | split; [ | split ] ].
      + intros E. rewrite E, Z.eqb_refl in H1. cbn [negb orb] in H1. exact H1.
      + intros E. rewrite E, Z.eqb_refl in H2. cbn [negb orb] in H2. exact H2.
      + intros Hc Ht. rewrite Hc in H3. cbn [negb orb] in H3.
        apply Z.eqb_neq in Ht. rewrite Ht in H3. cbn [orb] in H3. exact (cannon_xz_b_sound _ _ _ H3).
      + intros E. rewrite E, Z.eqb_refl in H4. cbn [negb orb] in H4. exact H4.
  Qed.
End ChkPin.

Definition dflags_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge debug._gDebugInfoFlags with
  | Some b => match CM.load Mint32 m b 0 with
              | Some (Vint n) => Int.eq (Int.and n Int.one) Int.zero
              | _ => false end
  | None => true
  end.

Lemma dflags_b_sound : forall ge m, dflags_b ge m = true -> dflags_ok ge m.
Proof.
  intros ge m H b Hs. unfold dflags_b in H. rewrite Hs, CM.load_eq in H.
  destruct (Mem.load Mint32 m b 0) as [[| n | | | |]|]; try discriminate H.
  exists n. split; [ reflexivity | exact (Int.same_if_eq _ _ H) ].
Qed.

(* C3's checker: a listed slot is red coin #2 *)
Definition coin2_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  runs ge pool m k REDS && is_bhv_b ge pool m REDS k
  && oveq (CM.load Mfloat32 m pool (k * OSZ + O_POSX)) (f32z C2X)
  && oveq (CM.load Mfloat32 m pool (k * OSZ + O_POSY)) (f32z C2Y)
  && oveq (CM.load Mfloat32 m pool (k * OSZ + O_POSZ)) (f32z C2Z)
  && match CM.load Mint16signed m pool (k * OSZ + O_FLAGS) with
     | Some (Vint f) => Int.eq (Int.and f Int.one) Int.one | _ => false end
  && match CM.load Mint32 m pool (k * OSZ + O_INTSTAT) with
     | Some (Vint s) => Int.eq (Int.and s INTERACTED) Int.zero | _ => false end.

Lemma coin2_b_sound : forall ge pool m k, coin2_b ge pool m k = true -> coin2_at ge pool m k.
Proof.
  intros ge pool m k H. unfold coin2_b in H.
  apply andb_prop in H as [H Hs]. apply andb_prop in H as [H Hf].
  apply andb_prop in H as [H Hz]. apply andb_prop in H as [H Hy]. apply andb_prop in H as [H Hx].
  apply andb_prop in H as [Hr Hbh].
  rewrite CM.load_eq in Hx, Hy, Hz, Hf, Hs.
  split; [ exact Hr | split ].
  { unfold is_bhv_b, ld32 in Hbh. rewrite CM.load_eq in Hbh.
    destruct (Genv.find_symbol ge REDS) as [b|] eqn:Sb; [ | discriminate Hbh ].
    destruct (Mem.load Mint32 m pool (k * OSZ + O_BHV)) as [v|] eqn:Lv; [ | discriminate Hbh ].
    rewrite (veqb_eq _ _ Hbh) in Lv. exists b. exact (conj Sb Lv). }
  split; [ unfold can_pos; split; [ exact (oveq_eq _ _ Hx) | split; [ exact (oveq_eq _ _ Hy) | exact (oveq_eq _ _ Hz) ] ] | ].
  split.
  { destruct (Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)) as [[| f | | | |]|]; try discriminate Hf.
    exists f. split; [ reflexivity | exact (Int.same_if_eq _ _ Hf) ]. }
  destruct (Mem.load Mint32 m pool (k * OSZ + O_INTSTAT)) as [[| s | | | |]|]; try discriminate Hs.
  exists s. split; [ reflexivity | exact (Int.same_if_eq _ _ Hs) ].
Qed.

(* C3' the count's checker: every listed slot running bhvHiddenRedCoinStar *)
Definition rcount_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  forallb (fun j => if runs ge pool m j HSTARS then
                      match CM.load Mint32 m pool (j * OSZ + O_HSCOUNT) with
                      | Some (Vint c) => Int.signed c + rc_cnt ge pool m rs j <=? 8
                      | _ => true
                      end
                    else true) (concat rs).

Lemma rcount_b_sound : forall ge pool m rs, rcount_b ge pool m rs = true -> rcount_ok ge pool m rs.
Proof.
  intros ge pool m rs H j c Hj Rj Lj. unfold rcount_b in H.
  pose proof (proj1 (forallb_forall _ _) H j Hj) as Hc. cbv beta in Hc.
  rewrite Rj, CM.load_eq, Lj in Hc. apply Z.leb_le. exact Hc.
Qed.

Definition rc_tie_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  forallb (fun k => if runs ge pool m k REDS
                    then is_bhv_b ge pool m REDS k && existsb (Z.eqb k) (nth RC_LIST rs [])
                    else true) (concat rs).

Lemma rc_tie_b_sound : forall ge pool m rs, rc_tie_b ge pool m rs = true -> rc_tie ge pool m rs.
Proof.
  intros ge pool m rs H k Hk Rk. unfold rc_tie_b in H.
  pose proof (proj1 (forallb_forall _ _) H k Hk) as Hc. cbv beta in Hc. rewrite Rk in Hc.
  apply andb_prop in Hc as [Hbh Hn]. split.
  - unfold is_bhv_b, ld32 in Hbh. rewrite CM.load_eq in Hbh.
    destruct (Genv.find_symbol ge REDS) as [b|] eqn:Sb; [ | discriminate Hbh ].
    destruct (Mem.load Mint32 m pool (k * OSZ + O_BHV)) as [v|] eqn:Lv; [ | discriminate Hbh ].
    rewrite (veqb_eq _ _ Hbh) in Lv. exists b. exact (conj Sb Lv).
  - apply existsb_exists in Hn as (x & Hx & E). apply Z.eqb_eq in E. subst x. exact Hx.
Qed.

(* C6's checker: the hidden star *)
Definition hsl_at_b (ge : genv) (pool : block) (m : mem) (j : Z) : bool :=
  runs ge pool m j HSTARS && is_bhv_b ge pool m HSTARS j
  && oveq (CM.load Mfloat32 m pool (j * OSZ + O_POSX)) (f32z HSX)
  && oveq (CM.load Mfloat32 m pool (j * OSZ + O_POSY)) (f32z HSY)
  && oveq (CM.load Mfloat32 m pool (j * OSZ + O_POSZ)) (f32z HSZ)
  && match CM.load Mint16signed m pool (j * OSZ + O_FLAGS) with
     | Some (Vint f) => Int.eq (Int.and f Int.one) Int.one | _ => false end.

Definition hsl_b (ge : genv) (pool : block) (m : mem) (rs : list (list Z)) : bool :=
  existsb (hsl_at_b ge pool m) (nth HS_LIST rs [])
  && forallb (fun j => if is_bhv_b ge pool m HSTARS j then runs ge pool m j HSTARS else true) (concat rs).

Lemma is_bhv_b_sound' : forall ge pool m bh j, is_bhv_b ge pool m bh j = true -> is_bhv ge pool m j bh.
Proof.
  intros ge pool m bh j H. unfold is_bhv_b, ld32 in H. rewrite CM.load_eq in H.
  destruct (Genv.find_symbol ge bh) as [b|] eqn:Sb; [ | discriminate H ].
  destruct (Mem.load Mint32 m pool (j * OSZ + O_BHV)) as [v|] eqn:Lv; [ | discriminate H ].
  rewrite (veqb_eq _ _ H) in Lv. exists b. exact (conj Sb Lv).
Qed.

Lemma hsl_b_sound : forall ge pool m rs, hsl_b ge pool m rs = true -> hsl_ok ge pool m rs.
Proof.
  intros ge pool m rs H. unfold hsl_b in H. apply andb_prop in H as [He Ht]. split.
  - apply existsb_exists in He as (j & Hj & C). exists j. split; [ exact Hj | ].
    unfold hsl_at_b in C.
    apply andb_prop in C as [C Hf]. apply andb_prop in C as [C Hz]. apply andb_prop in C as [C Hy].
    apply andb_prop in C as [C Hx]. apply andb_prop in C as [Hr Hbh].
    rewrite CM.load_eq in Hx, Hy, Hz, Hf.
    split; [ exact Hr | split; [ exact (is_bhv_b_sound' _ _ _ _ _ Hbh) | split ] ].
    + unfold can_pos. split; [ exact (oveq_eq _ _ Hx) | split; [ exact (oveq_eq _ _ Hy) | exact (oveq_eq _ _ Hz) ] ].
    + destruct (Mem.load Mint16signed m pool (j * OSZ + O_FLAGS)) as [[| f | | | |]|]; try discriminate Hf.
      exists f. split; [ reflexivity | exact (Int.same_if_eq _ _ Hf) ].
  - intros j Hj Hb. pose proof (proj1 (forallb_forall _ _) Ht j Hj) as Hc. cbv beta in Hc.
    destruct (is_bhv_b ge pool m HSTARS j) eqn:E; [ exact Hc | ].
    exfalso. destruct Hb as (b & Sb & Lb). unfold is_bhv_b, ld32 in E. rewrite CM.load_eq, Sb, Lb in E.
    unfold veqb in E. destruct (Val.eq (Vptr b Ptrofs.zero) (Vptr b Ptrofs.zero)) as [_ | N];
      [ discriminate E | exact (N eq_refl) ].
Qed.

Definition bhv_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  match ld32 m pool (k * OSZ + O_BHV) with
  | Some (Vptr b o) => Ptrofs.eq o Ptrofs.zero
      && existsb (fun id => match Genv.find_symbol ge id with Some b' => Pos.eqb b b' | None => false end) bhv_ids
  | _ => false
  end.

Lemma bhv_b_sound : forall ge pool m k, bhv_b ge pool m k = true -> bhv_at ge pool m k.
Proof.
  intros ge pool m k H. unfold bhv_b, ld32 in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_BHV)) as [[| | | | | b o]|] eqn:Hl;
    [ discriminate H .. | | discriminate H ].
  apply andb_prop in H as [Ho H].
  apply existsb_exists in H as (id & Hin & Hb).
  destruct (Genv.find_symbol ge id) as [b'|] eqn:Hs; [ | discriminate Hb ].
  apply Pos.eqb_eq in Hb. subst b'. exists id. split; [ exact Hin | ]. exists b. split; [ exact Hs | ].
  pose proof (Ptrofs.eq_spec o Ptrofs.zero) as E. rewrite Ho in E. rewrite Hl, E. reflexivity.
Qed.

Definition bh3_b (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
                     | Some b => match ld32 m b 0 with
                                 | Some v => negb (Pos.eqb id behavior_data._bhvBowserCourseRedCoinStar) || veqb v (Vint (Int.repr 393216))
                                 | None => false end
                     | None => false end) BH3.

Lemma bh3_b_sound : forall ge m, bh3_b ge m = true -> bh3_ok ge m.
Proof.
  intros ge m H id Hin. pose proof (proj1 (forallb_forall _ _) H id Hin) as A. cbv beta in A.
  destruct (Genv.find_symbol ge id) as [b|] eqn:Hs; [ | discriminate A ].
  unfold ld32 in A. rewrite CM.load_eq in A.
  destruct (Mem.load Mint32 m b 0) as [v|] eqn:L; [ | discriminate A ]. exists b, v. split; [ reflexivity | split; [ exact L | ] ].
  intros ->. rewrite Pos.eqb_refl in A. cbn [negb orb] in A. exact (veqb_eq _ _ A).
Qed.

Definition pty_b (pool : block) (m : mem) (j : Z) : bool :=
  match CM.load Mint32 m pool (j * OSZ + O_INTERACT_TYPE) with
  | Some (Vint t) => Z.eqb (Int.unsigned t) INTERACT_POLE || Z.eqb (Int.unsigned t) INTERACT_CANNON_BASE
  | _ => false end.
Lemma pty_b_true : forall pool m j, pty pool m j -> pty_b pool m j = true.
Proof.
  intros pool m j (t & L & H). unfold pty_b. rewrite CM.load_eq, L. apply orb_true_iff.
  destruct H as [H | H]; [ left | right ]; apply Z.eqb_eq; exact H.
Qed.

Definition off0_b (pool : block) (m : mem) (j : Z) : bool :=
  match CM.load Mint16signed m pool (j * OSZ + O_FLAGS) with
  | Some (Vint f) => Int.eq (Int.and f Int.one) Int.zero | _ => false end.
Lemma off0_b_true : forall pool m j, off0 pool m j -> off0_b pool m j = true.
Proof. intros pool m j (f & L & E). unfold off0_b. rewrite CM.load_eq, L, E. apply Int.eq_true. Qed.

Definition mc2_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  forallb (fun i => match CM.load Mint16signed m pool (k * OSZ + O_NCOLL) with
                    | Some (Vint n) => Int.signed n <=? i | _ => false end || match CM.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) with
                    | Some (Vptr _ o) =>
                        match slot_of (Ptrofs.unsigned o) with
                        | Some j => negb (runs ge pool m j REDS
                                          && oveq (CM.load Mfloat32 m pool (j * OSZ + O_POSY)) (f32z C2Y))
                                    && negb (pty_b pool m j
                                             && off0_b pool m j)
                                    && negb (runs ge pool m j POLES)
                        | None => false
                        end
                    | _ => true end) [0; 1; 2; 3].

Lemma mc2_b_sound : forall ge pool m gmo k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
  mc2_b ge pool m k = true -> mc2_ok ge pool gmo m.
Proof.
  intros ge pool m gmo k Hk Lg H k' i j Hk' Lg' Hi (n & Ln & Hn) Hj Le.
  rewrite Lg in Lg'. assert (Ek : slot_v pool k = slot_v pool k') by congruence.
  apply (slot_v_inj pool k k' Hk Hk') in Ek. subst k'.
  assert (Hin : In i [0; 1; 2; 3]) by (cbn; lia).
  pose proof (proj1 (forallb_forall _ _) H i Hin) as H1. cbv beta in H1. rewrite !CM.load_eq, Ln, Le in H1.
  rewrite (proj2 (Z.leb_gt _ _) Hn) in H1. cbn [orb] in H1.
  unfold slot_v in H1.
  assert (U : Ptrofs.unsigned (Ptrofs.repr (j * OSZ)) = j * OSZ)
    by (apply Ptrofs.unsigned_repr; unfold OSZ, NSLOT in *; change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite U in H1. destruct (slot_of (j * OSZ)) as [j' |] eqn:Es; [ | discriminate H1 ].
  assert (E : j' = j).
  { destruct (slot_of_spec _ _ Es) as (_ & E). unfold OSZ in E. lia. }
  subst j'. apply andb_prop in H1 as [H1 H3]. apply andb_prop in H1 as [H1 H2].
  assert (T : forall v, oveq (Some v) v = true)
    by (intros v; unfold oveq, veqb; destruct (Val.eq v v); [ reflexivity | congruence ]).
  split; [ | split ].
  - intros R Ly. rewrite R, CM.load_eq, Ly, T in H1. discriminate H1.
  - intros P F. rewrite (pty_b_true pool m j P), (off0_b_true pool m j F) in H2. discriminate H2.
  - intros R. rewrite R in H3. discriminate H3.
Qed.

Section ChkFix.
  Variable ge : genv.
  Variable pool : block.
  Variable m : mem.
  Definition sink_b (k : Z) : bool :=
    forallb (fun s => negb (runs ge pool m k s) || Pos.eqb s WSPL
       || match CM.load Mfloat32 m pool (k * OSZ + O_POSY) with Some (Vsingle f) => low_ok s f | _ => false end) sink_ids
    && negb (runs ge pool m k WSPL).
  Lemma sink_b_sound : forall k, sink_b k = true -> sink_at ge pool m k.
  Proof.
    intros k H. apply andb_prop in H as [H1 H2]. split.
    - intros s Hs Ns R. pose proof (proj1 (forallb_forall _ _) H1 s Hs) as E. cbv beta in E.
      rewrite R, (proj2 (Pos.eqb_neq s WSPL) Ns), CM.load_eq in E. cbn [negb orb] in E.
      destruct (Mem.load Mfloat32 m pool (k * OSZ + O_POSY)) as [[| | | | f |]|]; try discriminate E.
      exists f. exact (conj eq_refl E).
    - intros R. rewrite R in H2. discriminate H2.
  Qed.
  Definition star_par_b (rs : list (list Z)) : bool :=
    match filter (fun j => runs ge pool m j HSTARS) (concat rs) with [] | [_] => true | _ => false end
    && forallb (fun k => negb (runs ge pool m k REDS)
         || forallb (fun j => (negb (runs ge pool m j MARIOS) && (negb (runs ge pool m j HSTARS) || existsb (Z.eqb j) (concat rs)))
              || negb (veqb (match ld32 m pool (k * OSZ + O_PARENT) with Some v => v | None => Vundef end) (slot_v pool j)))
              (map Z.of_nat (seq 0 240))) (concat rs).
  Lemma star_par_b_sound : forall rs, star_par_b rs = true -> star_par ge pool m rs.
  Proof.
    intros rs H. apply andb_prop in H as [H1 H2]. split.
    - intros i j Hi Hj Ri Rj.
      pose proof (proj2 (filter_In (fun j => runs ge pool m j HSTARS) i (concat rs)) (conj Hi Ri)) as Fi.
      pose proof (proj2 (filter_In (fun j => runs ge pool m j HSTARS) j (concat rs)) (conj Hj Rj)) as Fj.
      destruct (filter (fun j => runs ge pool m j HSTARS) (concat rs)) as [| x [| y l]]; [ destruct Fi | | discriminate H1 ].
      destruct Fi as [<- | []]. destruct Fj as [<- | []]. reflexivity.
    - intros k j Hk Rk Hj L. pose proof (proj1 (forallb_forall _ _) H2 k Hk) as E. cbv beta in E.
      rewrite Rk in E. cbn [negb orb] in E.
      assert (Hin : In j (map Z.of_nat (seq 0 240))).
      { rewrite <- (Z2Nat.id j) by lia. apply in_map, in_seq. unfold NSLOT in Hj. lia. }
      pose proof (proj1 (forallb_forall _ _) E j Hin) as X. cbv beta in X.
      unfold ld32 in X. rewrite CM.load_eq, L in X. unfold veqb in X.
      destruct (Val.eq (slot_v pool j) (slot_v pool j)) as [_ | N]; [ | exfalso; exact (N eq_refl) ].
      cbn [negb] in X. rewrite orb_false_r in X. apply andb_prop in X as [X1 X].
      split; [ exact (proj1 (negb_true_iff _) X1) | intros Rj ]. rewrite Rj in X. cbn [negb orb] in X.
      apply existsb_exists in X as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx.
  Qed.
  Definition fix_b (rs : list (list Z)) : bool :=
    star_par_b rs && forallb (fun k =>
      (negb (runs ge pool m k BOXS || runs ge pool m k LIDS)
         || forallb (fun a => vint_eqb (CM.load Mint32 m pool (k * OSZ + RAW_OFF + 4 * a)) 0) ANGV)
      && forallb (fun s => negb (runs ge pool m k s) || is_bhv_b ge pool m s k) [HSTARS; CANS; MARIOS]
      && (negb (runs ge pool m k COINFS)
         || forallb (fun j => (negb (runs ge pool m j HSTARS) && negb (runs ge pool m j MARIOS))
              || negb (veqb (match ld32 m pool (k * OSZ + O_PARENT) with Some v => v | None => Vundef end) (slot_v pool j)))
              (map Z.of_nat (seq 0 240)))
      && (negb (runs ge pool m k REDS)
         || match CM.load Mfloat32 m pool (k * OSZ + O_SCALEY) with
            | Some (Vsingle f) => Int.eq (Float32.to_bits f) (Int.repr 1065353216) | _ => false end)
      && sink_b k) (concat rs).
  Lemma fix_b_sound : forall rs, fix_b rs = true -> fix_ok ge pool m rs.
  Proof.
    intros rs H. apply andb_prop in H as [H0 H]. split; [ | exact (star_par_b_sound rs H0) ].
    intros k Hk. pose proof (proj1 (forallb_forall _ _) H k Hk) as E. cbv beta in E.
    apply andb_prop in E as [E E5]. apply andb_prop in E as [E E4]. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    split; [ | split; [ | split; [ | split; [ | exact (sink_b_sound k E5) ] ] ] ].
    - intros R a Ha. rewrite (proj2 (orb_true_iff _ _) R) in E1. cbn [negb orb] in E1.
      pose proof (proj1 (forallb_forall _ _) E1 a Ha) as X. cbv beta in X. rewrite CM.load_eq in X.
      exact (vint_eqb_sound _ _ X).
    - intros s Es R. assert (Hin : In s [HSTARS; CANS; MARIOS]) by (destruct Es as [-> | [-> | ->]]; [ left | right; left | do 2 right; left ]; reflexivity).
      pose proof (proj1 (forallb_forall _ _) E2 s Hin) as X. cbv beta in X. rewrite R in X.
      exact (is_bhv_b_sound' ge pool m s k X).
    - intros R j Hj L. rewrite R in E3. cbn [negb orb] in E3.
      assert (Hin : In j (map Z.of_nat (seq 0 240))).
      { rewrite <- (Z2Nat.id j) by lia. apply in_map, in_seq. unfold NSLOT in Hj. lia. }
      pose proof (proj1 (forallb_forall _ _) E3 j Hin) as X. cbv beta in X.
      unfold ld32 in X. rewrite CM.load_eq, L in X. unfold veqb in X.
      destruct (Val.eq (slot_v pool j) (slot_v pool j)) as [_ | N]; [ | exfalso; exact (N eq_refl) ].
      cbn [negb] in X. rewrite orb_false_r in X. apply andb_prop in X as [X1 X2].
      exact (conj (proj1 (negb_true_iff _) X1) (proj1 (negb_true_iff _) X2)).
    - intros R. rewrite R in E4. cbn [negb orb] in E4. rewrite CM.load_eq in E4.
      destruct (Mem.load Mfloat32 m pool (k * OSZ + O_SCALEY)) as [[| | | | f |]|]; try discriminate E4.
      apply Int.same_if_eq in E4. unfold F32_1. rewrite <- E4, Float32.of_to_bits. reflexivity.
  Qed.
End ChkFix.

Definition ow_chk_core (ge : genv) (pool la fl gol gmo sdp gdi bm : block) (m : mem) : bool :=
  match rings m pool la, free_list m pool fl, ld32 m gmo 0 with
  | Some rs, Some fs, Some (Vptr pb po) =>
      match slot_of (Ptrofs.unsigned po) with
      | Some k =>
      veqb (match ld32 m gol 0 with Some v => v | None => Vundef end) (Vptr la Ptrofs.zero)
      && nodupb (concat rs ++ fs) && Z.eqb (Z.of_nat (List.length (concat rs ++ fs))) NSLOT
      && forallb (fun k => match CM.load Mint16signed m pool (k * OSZ + O_FLAGS) with
                           | Some (Vint i) => Int.eq i Int.zero | _ => false end) fs
      && existsb (Z.eqb k) (nth 0%nat rs [])
      && veqb (match ld32 m bm MARIOOBJ_OFF with Some v => v | None => Vundef end) (slot_v pool k)
      && veqb (Vptr pb po) (slot_v pool k)
      && forallb (fun j => Z.eqb j k || kind_b pool m j) (concat rs)
      && forallb (fun k => script_b ge pool m k && act_b ge pool m k && red_b ge pool m k) (concat rs)
      && vint_is (CM.load Mint8signed m sdp 0) 0 && dflags_b ge m
      && forallb (fun z => match ld32 m bm z with Some v => slot_ptr_b pool v | None => false end)
           [120; 124; 128; 132]
      && order_b ge m
      && forallb (script12_b ge pool m) (nth 12%nat rs [])
      && cmdtab_b ge m
      && forallb (fun k => existsb (st_b ge pool m k) BhvVM.vm_tab) (concat rs)
      && spool_b ge m && surf_b ge pool m && coll_b ge pool m rs
      && ctr_s_b ge m && ter_b ge pool m rs
      && scr_b_l ge (sdedup (map BhvVM.v_s BhvVM.vm_tab)) m
      && mact_b ge pool m k && forallb (resp_b ge pool m) (concat rs) && gfx_b ge pool m
      && msurf_b ge bm m && par_b ge pool m rs
      && mvm_b ge pool m BhvVM.vm_tab k && anim_b ge m && cls_b ge pool m BhvVM.vm_tab sp_scripts rs
      && dp_b ge m && ncoll_b pool m rs && mcoll_b pool m k
      && tie_b ge pool bm m BhvVM.vm_tab sp_scripts rs
      && forallb (pin_b ge pool m) (concat rs) && forallb (can_pin_b ge pool m) (concat rs)
      && existsb (coin2_b ge pool m) (concat rs) && rcount_b ge pool m rs && rc_tie_b ge pool m rs
      && hsl_b ge pool m rs
      && forallb (bhv_b ge pool m) (concat rs) && bh3_b ge m && mc2_b ge pool m k
      && forallb (flg_slot_b ge pool m) (concat rs) && node24_b pool m && pca_b ge pool m rs
      && fix_b ge pool m rs
      | None => false
      end
  | _, _, _ => false
  end.


Lemma vint_is_ne : forall ov z, 0 <= z <= Int.max_unsigned -> vint_is ov z = false -> ov <> Some (Vint (Int.repr z)).
Proof.
  intros ov z Hz H E. subst ov. cbn in H. rewrite Int.unsigned_repr in H by exact Hz.
  rewrite Z.eqb_refl in H. discriminate H.
Qed.

Lemma ld_dflt : forall m b z v, veqb (match ld32 m b z with Some v => v | None => Vundef end) v = true ->
    v <> Vundef -> Mem.load Mint32 m b z = Some v.
Proof.
  intros m b z v H Hn. apply veqb_eq in H. unfold ld32 in H. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m b z); [ congruence | subst v; contradiction ].
Qed.

Lemma ow_chk_core_sound : forall ge pool la fl gol gmo sdp gdi bm m,
    part_cells ge m ->
    ow_chk_core ge pool la fl gol gmo sdp gdi bm m = true ->
    exists rs fs, ow_core ge pool la fl gol gmo sdp gdi bm m rs fs.
Proof.
  intros ge pool la fl gol gmo sdp gdi bm m PC H. unfold ow_chk_core in H.
  destruct (rings m pool la) as [rs|] eqn:Hr; [ | discriminate H ].
  destruct (free_list m pool fl) as [fs|] eqn:Hf; [ | discriminate H ].
  destruct (ld32 m gmo 0) as [[| | | | | pb po]|] eqn:Hg;
    [ discriminate H .. | | discriminate H ].
  destruct (slot_of (Ptrofs.unsigned po)) as [k|] eqn:Hk; [ | discriminate H ].
  apply andb_prop in H as [H Hfix]. apply andb_prop in H as [H Hpca]. apply andb_prop in H as [H Hn24]. apply andb_prop in H as [H Hflg].
  apply andb_prop in H as [H Hmc2]. apply andb_prop in H as [H Hbh3]. apply andb_prop in H as [H Hbh].
  apply andb_prop in H as [H Hhs].
  apply andb_prop in H as [H Hrt]. apply andb_prop in H as [H Hrc].
  apply andb_prop in H as [H Hc2].
  apply andb_prop in H as [H Hcpin]. apply andb_prop in H as [H Hpin].
  apply andb_prop in H as [H Htie].
  apply andb_prop in H as [H Hmco]. apply andb_prop in H as [H Hnco].
  apply andb_prop in H as [H Hdp].
  apply andb_prop in H as [H Hcls]. apply andb_prop in H as [H Hanim]. apply andb_prop in H as [H Hmvm].
  apply andb_prop in H as [H Hpar]. apply andb_prop in H as [H Hms].
  apply andb_prop in H as [H Hgfx]. apply andb_prop in H as [H Hresp]. apply andb_prop in H as [H Hmact].
  apply andb_prop in H as [H Hscr].
  apply andb_prop in H as [H Hter]. apply andb_prop in H as [H Hctr].
  apply andb_prop in H as [H Hcoll]. apply andb_prop in H as [H Hsurf]. apply andb_prop in H as [H Hspool].
  apply andb_prop in H as [H Hvm].
  apply andb_prop in H as [H Hcmd].
  apply andb_prop in H as [H Hd12].
  apply andb_prop in H as [H Hord].
  apply andb_prop in H as [H Hst]. apply andb_prop in H as [H Hdf]. apply andb_prop in H as [H Hdb].
  apply andb_prop in H as [H Hsar]. apply andb_prop in H as [H Hkd].
  apply andb_prop in H as [H Hpo]. apply andb_prop in H as [H Hbm].
  apply andb_prop in H as [H Hin]. apply andb_prop in H as [H Hff].
  apply andb_prop in H as [H Hlen]. apply andb_prop in H as [Hgol Hnd].
  exists rs, fs. constructor.
  - exact (ld_dflt _ _ _ _ Hgol ltac:(discriminate)).
  - exact Hr.
  - exact Hf.
  - split; [ apply nodupb_sound; exact Hnd | apply Z.eqb_eq; exact Hlen ].
  - intros j Hj. pose proof (proj1 (forallb_forall _ _) Hff j Hj) as Hz.
    cbn beta in Hz. rewrite CM.load_eq in Hz.
    destruct (Mem.load Mint16signed m pool (j * OSZ + O_FLAGS)) as [[| i | | | |]|]; try discriminate Hz.
    apply Int.same_if_eq in Hz. subst i. reflexivity.
  - exists k. split; [ | split; [ | split ] ].
    + apply existsb_exists in Hin as (j & Hj & E). apply Z.eqb_eq in E. subst j. exact Hj.
    + apply veqb_eq in Hpo. rewrite <- Hpo. unfold ld32 in Hg. rewrite CM.load_eq in Hg. exact Hg.
    + exact (ld_dflt _ _ _ _ Hbm ltac:(unfold slot_v; discriminate)).
    + intros j Hj Hne. pose proof (proj1 (forallb_forall _ _) Hkd j Hj) as Hz.
      apply orb_true_iff in Hz as [E | Hz]; [ apply Z.eqb_eq in E; contradiction | exact (kind_b_sound _ _ _ Hz) ].
  - intros j Hj. pose proof (proj1 (forallb_forall _ _) Hsar j Hj) as Hz.
    apply andb_prop in Hz as [Hz _]. apply andb_prop in Hz as [Hz _]. exact (script_b_sound _ _ _ _ Hz).
  - intros j Hj. pose proof (proj1 (forallb_forall _ _) Hsar j Hj) as Hz.
    apply andb_prop in Hz as [Hz _]. apply andb_prop in Hz as [_ Hz]. exact (act_b_sound _ _ _ _ Hz).
  - intros j Hj. pose proof (proj1 (forallb_forall _ _) Hsar j Hj) as Hz.
    apply andb_prop in Hz as [_ Hz]. exact (red_b_sound _ _ _ _ Hz).
  - split; [ | exact (dflags_b_sound _ _ Hdf) ].
    rewrite CM.load_eq in Hdb. destruct (Mem.load Mint8signed m sdp 0) as [[| i | | | |]|]; try discriminate Hdb.
    cbn in Hdb. apply Z.eqb_eq in Hdb. rewrite <- (Int.repr_unsigned i), Hdb. reflexivity.
  - intros z Hz. pose proof (proj1 (forallb_forall _ _) Hst z Hz) as Hy.
    cbn beta in Hy. unfold ld32 in Hy. rewrite CM.load_eq in Hy.
    destruct (Mem.load Mint32 m bm z) as [v|]; [ | discriminate Hy ].
    exists v. split; [ reflexivity | exact (slot_ptr_b_sound _ _ Hy) ].
  - exact (order_b_sound _ _ Hord).
  - intros j Hj. exact (script12_b_sound _ _ _ _ (proj1 (forallb_forall _ _) Hd12 j Hj)).
  - exact (cmdtab_b_sound _ _ Hcmd).
  - (* no conversion may unfold BhvVM.vm_tab: the checker names it directly *)
    intros j Hj. pose proof (proj1 (forallb_forall _ _) Hvm j Hj) as Hj'. cbv beta in Hj'.
    unfold vm_ok. exact (vm_b_sound_gen _ _ _ j BhvVM.vm_tab Hj').
  - exact (spool_b_sound _ _ Hspool).
  - exact (surf_b_sound _ _ _ PC Hsurf).
  - exact (coll_b_sound _ _ _ _ Hcoll).
  - exact (ctr_s_b_sound _ _ Hctr).
  - exact (ter_b_sound _ _ _ _ Hter).
  - exact (scr_b_sound _ _ Hscr).
  - apply (mact_b_sound _ _ _ _ k (proj1 (slot_of_spec _ _ Hk))); [ | exact Hmact ].
    apply veqb_eq in Hpo. rewrite <- Hpo. unfold ld32 in Hg. rewrite CM.load_eq in Hg. exact Hg.
  - intros j Hj. exact (resp_b_sound _ _ _ _ (proj1 (forallb_forall _ _) Hresp j Hj)).
  - exact (gfx_b_sound _ _ _ Hgfx).
  - exact (msurf_b_sound _ _ _ Hms).
  - exact (par_b_sound _ _ _ _ Hpar).
  - apply (mvm_b_sound _ _ _ _ k (proj1 (slot_of_spec _ _ Hk))); [ | exact Hmvm ].
    apply veqb_eq in Hpo. rewrite <- Hpo. unfold ld32 in Hg. rewrite CM.load_eq in Hg. exact Hg.
  - exact (anim_b_sound _ _ Hanim).
  - exact (cls_b_sound _ _ _ _ PC Hcls).
  - exact (dp_b_sound _ _ Hdp).
  - exact (ncoll_b_sound _ _ _ Hnco).
  - apply (mcoll_b_sound _ _ _ k (proj1 (slot_of_spec _ _ Hk))); [ | exact Hmco ].
    apply veqb_eq in Hpo. rewrite <- Hpo. unfold ld32 in Hg. rewrite CM.load_eq in Hg. exact Hg.
  - exact (tie_b_sound _ _ _ _ _ Htie).
  - intros j Hj. exact (pin_b_sound _ _ _ j (proj1 (forallb_forall _ _) Hpin j Hj) (proj1 (forallb_forall _ _) Hcpin j Hj)).
  - split; [ | exact (conj (rcount_b_sound _ _ _ _ Hrc) (conj (rc_tie_b_sound _ _ _ _ Hrt) (hsl_b_sound _ _ _ _ Hhs))) ].
    apply existsb_exists in Hc2 as (j & Hj & Cj). exists j. exact (conj Hj (coin2_b_sound _ _ _ _ Cj)).
  - split; [ | exact (bh3_b_sound _ _ Hbh3) ].
    intros j Hj. exact (bhv_b_sound _ _ _ j (proj1 (forallb_forall _ _) Hbh j Hj)).
  - apply (mc2_b_sound _ _ _ _ k (proj1 (slot_of_spec _ _ Hk))); [ | exact Hmc2 ].
    apply veqb_eq in Hpo. rewrite <- Hpo. unfold ld32 in Hg. rewrite CM.load_eq in Hg. exact Hg.
  - intros j Hj. exact (flg_slot_b_sound _ _ _ j (proj1 (forallb_forall _ _) Hflg j Hj)).
  - exact (node24_b_sound _ _ Hn24).
  - exact (pca_b_sound _ _ _ _ Hpca).
  - exact (fix_b_sound _ _ _ _ Hfix).
Qed.

Definition ow_chk (ge : genv) (bm : block) (m : mem) : bool :=
  match Genv.find_symbol ge object_list_processor._gObjectPool,
        Genv.find_symbol ge object_list_processor._gObjectListArray,
        Genv.find_symbol ge object_list_processor._gFreeObjectList,
        Genv.find_symbol ge object_list_processor._gObjectLists,
        Genv.find_symbol ge object_list_processor._gMarioObject,
        Genv.find_symbol ge debug._sDebugPage, Genv.find_symbol ge debug._gDebugInfo with
  | Some pool, Some la, Some fl, Some gol, Some gmo, Some sdp, Some gdi =>
      ow_chk_core ge pool la fl gol gmo sdp gdi bm m
  | _, _, _, _, _, _, _ => false
  end.

Theorem ow_chk_sound : forall ge bm m, part_cells ge m -> ow_chk ge bm m = true -> obj_w ge bm m.
Proof.
  intros ge bm m PC H. unfold ow_chk in H.
  destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|] eqn:H1; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|] eqn:H2; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gFreeObjectList) as [fl|] eqn:H3; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectLists) as [gol|] eqn:H4; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gMarioObject) as [gmo|] eqn:H5; [ | discriminate H ].
  destruct (Genv.find_symbol ge debug._sDebugPage) as [sdp|] eqn:H6; [ | discriminate H ].
  destruct (Genv.find_symbol ge debug._gDebugInfo) as [gdi|] eqn:H7; [ | discriminate H ].
  destruct (ow_chk_core_sound _ _ _ _ _ _ _ _ _ _ PC H) as (rs & fs & C).
  exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 C))))))).
Qed.

(* ---------------------------------------------------------------------- *)
(* 6. Row 4 (C2) as reals: the slot running bhvMario has a finite oPosY   *)
(*    with -11000 <= y <= 2796, Phi's bounds on Mario's state pos[1]      *)
(*    (HeightInvariant.InRange, budget_ok; PHI_YMAX = 2796).  Reals are    *)
(*    imported here only, after everything else.                          *)
(* ---------------------------------------------------------------------- *)
From Coq Require Import Reals Lra.
From compcert Require IEEE754_extra.
From Flocq Require Raux.
Local Transparent Float32.of_int Float32.cmp Float32.compare.

Lemma my_bounds_real : Binary.B2R 24 128 MY_HI = 2796%R /\ Binary.is_finite 24 128 MY_HI = true
  /\ Binary.B2R 24 128 MY_LO = (-11000)%R /\ Binary.is_finite 24 128 MY_LO = true.
Proof.
  unfold MY_HI, MY_LO, Float32.of_int.
  destruct (IEEE754_extra.BofZ_exact 24 128 eq_refl eq_refl (Int.signed (Int.repr 2796))) as (A & B & _);
    [ vm_compute; first [ discriminate | split; discriminate ] | ].
  destruct (IEEE754_extra.BofZ_exact 24 128 eq_refl eq_refl (Int.signed (Int.repr (-11000)))) as (C & D & _);
    [ vm_compute; first [ discriminate | split; discriminate ] | ].
  split; [ refine (eq_trans A _); reflexivity | split; [ exact B | split; [ refine (eq_trans C _); reflexivity | exact D ] ] ].
Qed.

Lemma cle_real : forall x y, Binary.is_finite 24 128 x = true -> Binary.is_finite 24 128 y = true ->
  Float32.cmp Cle x y = true -> (Binary.B2R 24 128 x <= Binary.B2R 24 128 y)%R.
Proof.
  intros x y Fx Fy H. unfold Float32.cmp, Float32.compare in H.
  rewrite Binary.Bcompare_correct in H by assumption.
  destruct (Raux.Rcompare_spec (Binary.B2R 24 128 x) (Binary.B2R 24 128 y)) as [L | L | L];
    cbn in H; try discriminate H; lra.
Qed.

Lemma mario_y_real : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge MARIOS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  exists f, Mem.load Mfloat32 m pool (k * OSZ + O_POSY) = Some (Vsingle f)
    /\ Binary.is_finite 24 128 f = true
    /\ (-11000 <= Binary.B2R 24 128 f <= 2796)%R.
Proof.
  intros ge pool m k b o H Hs L.
  destruct (mario_y_at ge pool m k b o H Hs L) as (f & Lf & Ff & C1 & C2).
  destruct my_bounds_real as (Hh & Fh & Hl & Fl).
  exists f. split; [ exact Lf | split; [ exact Ff | split ] ].
  - rewrite <- Hl. exact (cle_real _ _ Fl Ff C2).
  - rewrite <- Hh. exact (cle_real _ _ Ff Fh C1).
Qed.

(* ---------------------------------------------------------------------- *)
(* 7. Row 4 whole (C9, 2026-11-30) as WMotRWorld.mario_hb, the premise of *)
(*    the contact payoff (WMotRWorld.PoleContact): at a slot running      *)
(*    bhvMario, oPosY in [-11000, 2796], hitboxDownOffset +0, and         *)
(*    hitboxHeight (100.0f or 160.0f) finite in [0, 160].                 *)
(* ---------------------------------------------------------------------- *)
Lemma hb_bounds : forall h, h = MH_100 \/ h = MH_160 ->
  Binary.is_finite 24 128 h = true /\ (0 <= Binary.B2R 24 128 h <= 160)%R.
Proof.
  intros h Hh.
  assert (F : Binary.is_finite 24 128 h = true) by (destruct Hh as [-> | ->]; vm_compute; reflexivity).
  assert (Fz : Binary.is_finite 24 128 Float32.zero = true) by reflexivity.
  assert (C0 : Float32.cmp Cle Float32.zero h = true) by (destruct Hh as [-> | ->]; vm_compute; reflexivity).
  assert (C1 : Float32.cmp Cle h (Float32.of_int (Int.repr 160)) = true)
    by (destruct Hh as [-> | ->]; vm_compute; reflexivity).
  unfold Float32.of_int in C1.
  destruct (IEEE754_extra.BofZ_exact 24 128 eq_refl eq_refl (Int.signed (Int.repr 160))) as (A & B & _);
    [ vm_compute; first [ discriminate | split; discriminate ] | ].
  split; [ exact F | split ].
  - pose proof (cle_real _ _ Fz F C0) as R. exact R.
  - pose proof (cle_real _ _ F B C1) as R.
    refine (Rle_trans _ _ _ R (Req_le _ _ (eq_trans A _))). reflexivity.
Qed.

Lemma mario_hb_at : forall ge pool m k b o, tab_at ge pool m k ->
  Genv.find_symbol ge MARIOS = Some b -> ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
  mario_hb m pool (k * OSZ).
Proof.
  intros ge pool m k b o H Hs L.
  destruct (mario_y_real ge pool m k b o H Hs L) as (f & Lf & Ff & Hf).
  destruct (mario_hbox_at ge pool m k b o H Hs L) as (Ld & Lh).
  assert (Hh : exists h, Mem.load Mfloat32 m pool (k * OSZ + HITBOX_H_OFF) = Some (Vsingle h)
                         /\ (h = MH_100 \/ h = MH_160))
    by (destruct Lh as [Lh | Lh]; [ exists MH_100 | exists MH_160 ]; auto).
  destruct Hh as (h & Lh' & Eh). destruct (hb_bounds h Eh) as (Fh & Bh).
  exists f, h. exact (conj Lf (conj Ff (conj Hf (conj Ld (conj Lh' (conj Fh Bh)))))).
Qed.
