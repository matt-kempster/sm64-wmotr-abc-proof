(* ======================================================================= *)
(* GOAL 2: THE WMOTR WORLD INVARIANT.                                        *)
(*                                                                          *)
(* The height rows are about one real execute_mario_action, and that code   *)
(* reads the world: the surfaces Mario stands on / hits, whether he holds   *)
(* or rides an object, his quicksand depth.  Over an ARBITRARY memory the   *)
(* rows are false (a BURNING floor sends Mario to ACT_LAVA_BOOST; a         *)
(* quicksand depth lowers gfx.pos every frame; docs/goal2-value-walk-       *)
(* plan.md §1).  `wmotr_world` says the world is WMotR's:                   *)
(*   - m->floor is NULL or points at a surface whose (wall / ceil: no      *)
(*     constraint, below)                                                   *)
(*     type is one of the types WMotR's collision data uses (computed from  *)
(*     the generated terrain and object meshes, not listed by hand);        *)
(*   - no held and no ridden object (WMotR has nothing grabbable or         *)
(*     rideable: the buddy is holdable-flagged but INTERACT_TEXT);          *)
(*   - quicksandDepth = 0 (no quicksand surface type in the level).         *)
(* It is carried by the run next to Phi.  Its preservation by the Mario     *)
(* frame is a row (HeightFrame.Hframe_keeps_world); by the flanks, part of  *)
(* their specs (TRUST.md 0.7).  Object collisions are the next conjunct,    *)
(* once the symbolic walk says what the frame reads from them.              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Reals.
From compcert Require Import Coqlib Errors Maps Integers Floats AST Values Memory Ctypes.
From SM64.Generated Require mario.
From SM64.Proofs Require Import Generic.SymbolicLinking.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel.
From SM64.Proofs Require Import HeightInvariant.
Import ListNotations.

Local Open Scope Z_scope.

(* ---- the MarioState fields, pinned against mario.c's own composite ---- *)
Definition WALL_OFF : Z := 96.
Definition CEIL_OFF : Z := 100.
Definition FLOOR_OFF : Z := 104.
Definition HELD_OFF : Z := 124.
Definition RIDDEN_OFF : Z := 132.
Definition QSD_OFF : Z := 192.

Lemma world_field_offsets :
  field_offset (prog_comp_env mario.prog) mario._wall mario_state_members = OK (WALL_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._ceil mario_state_members = OK (CEIL_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._floor mario_state_members = OK (FLOOR_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._heldObj mario_state_members = OK (HELD_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._riddenObj mario_state_members = OK (RIDDEN_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._quicksandDepth mario_state_members = OK (QSD_OFF, Full).
Proof. vm_compute. repeat split. Qed.

(* Surface.type is the first member (s16, offset 0) *)
Definition surface_members : members :=
  match (prog_comp_env mario.prog) ! mario._Surface with
  | Some co => co_members co
  | None => nil
  end.

Lemma surface_type_offset :
  field_offset (prog_comp_env mario.prog) mario._type surface_members = OK (0, Full).
Proof. vm_compute. reflexivity. Qed.

(* ---- WMotR's surface types, from the generated collision data ---- *)
Definition nodup_z (l : list Z) : list Z :=
  fold_right (fun x acc => if existsb (Z.eqb x) acc then acc else x :: acc) nil l.

Definition wmotr_surface_types : list Z :=
  nodup_z (map t_type (static_tris ++ parse (shorts box_init) ++ parse (shorts lid_init))).

(* SURFACE_DEFAULT 0, SURFACE_HANGABLE 5, SURFACE_DEATH_PLANE 10,
   SURFACE_NOT_SLIPPERY 21, SURFACE_HARD_NOT_SLIPPERY 55 (surface_terrains.h);
   in particular no BURNING (1), no wind (12/56), no quicksand, no warps *)
Lemma wmotr_surface_types_value : wmotr_surface_types = [5; 10; 21; 55; 0].
Proof. vm_compute. reflexivity. Qed.

(* ---- the invariant ---- *)
Definition surface_ok (m : mem) (v : val) : Prop :=
  v = Vnullptr
  \/ exists b o t, v = Vptr b o
       /\ Mem.load Mint16signed m b (Ptrofs.unsigned o) = Some (Vint t)
       /\ In (Int.signed t) wmotr_surface_types.

(* a non-NULL WMotR surface.  RESTATED 2026-11-24: this used to be
   wmotr_world's floor clause ("the floor is never NULL at a frame
   boundary"), which is FALSE: update_mario_inputs leaves m->floor NULL
   when both find_floor calls miss, execute_mario_action then returns
   before the dispatch, and the frame ends with a NULL floor.  The world
   clause is now surface_ok (NULL or a typed surface); a reader that needs
   a pointer gets it from FfWorld.floor_nn / fresh, which the dispatch
   carries past execute_mario_action's `floor == NULL` return. *)
Definition surface_nonnull_ok (m : mem) (v : val) : Prop :=
  exists b o t, v = Vptr b o
    /\ Mem.load Mint16signed m b (Ptrofs.unsigned o) = Some (Vint t)
    /\ In (Int.signed t) wmotr_surface_types.

Lemma surface_nn_ok : forall m v, surface_nonnull_ok m v -> surface_ok m v.
Proof. intros m v H. right. exact H. Qed.

Lemma surface_ok_ptr : forall m v b o, v = Vptr b o -> surface_ok m v -> surface_nonnull_ok m v.
Proof.
  intros m v b o -> [Hn | H]; [| exact H].
  exfalso. unfold Vnullptr in Hn. destruct Archi.ptr64; discriminate Hn.
Qed.

(* ---- 3. object collisions (the frame reads them in                     *)
(*      mario_process_interactions and update_mario_inputs).  The fields   *)
(*      are the ones experiments/symexec found the whole frame reads;      *)
(*      Phi depends on object memory ONLY through a collided pole's        *)
(*      oPosY / hitboxDownOffset / hitboxHeight and a collided cannon      *)
(*      base's oPosY.                                                       *)
Definition MARIOOBJ_OFF : Z := 136.   (* MarioState.marioObj *)

Definition object_members : members :=
  match (prog_comp_env mario.prog) ! mario._Object with
  | Some co => co_members co
  | None => nil
  end.

Definition NUMCOLL_OFF : Z := 118.    (* Object.numCollidedObjs, s16 *)
Definition COLL_OFF : Z := 120.       (* Object.collidedObjs[4] *)
Definition RAW_OFF : Z := 136.        (* Object.rawData *)
Definition HITBOX_H_OFF : Z := 508.   (* Object.hitboxHeight *)
Definition HITBOX_DOWN_OFF : Z := 520. (* Object.hitboxDownOffset *)
(* rawData slots (object_fields.h): OBJECT_FIELD_*(i) is rawData + 4 i *)
Definition O_POSY : Z := RAW_OFF + 4 * 7.            (* 0xA4 *)
Definition O_INTERACT_TYPE : Z := RAW_OFF + 4 * 42.  (* 0x130 *)
Definition O_INTERACT_STATUS : Z := RAW_OFF + 4 * 43. (* 0x134 *)

Lemma object_field_offsets :
  field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members = OK (MARIOOBJ_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._numCollidedObjs object_members = OK (NUMCOLL_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._collidedObjs object_members = OK (COLL_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._rawData object_members = OK (RAW_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._hitboxHeight object_members = OK (HITBOX_H_OFF, Full)
  /\ field_offset (prog_comp_env mario.prog) mario._hitboxDownOffset object_members = OK (HITBOX_DOWN_OFF, Full).
Proof. vm_compute. repeat split. Qed.

(* interaction.h *)
Definition INTERACT_COIN : Z := 16.
Definition INTERACT_CAP : Z := 32.
Definition INTERACT_POLE : Z := 64.
Definition INTERACT_BREAKABLE : Z := 512.
Definition INTERACT_CANNON_BASE : Z := 16384.
Definition INTERACT_TEXT : Z := 8388608.
(* INT_STATUS_MARIO_STUNNED | _KNOCKBACK_DMG | _SHOCKWAVE: the INPUT_STOMPED
   bits (mario.c update_mario_inputs), set only by Bowser / shock waves /
   enemies absent from WMotR (docs/goal2-wmotr-behavior-census.md §3) *)
Definition STOMP_BITS : Z := 19.

(* The interact types of WMotR's collidable objects (docs/goal2-wmotr-
   behavior-census.md): red coins and 1-ups (COIN), the wing cap (CAP), the
   6 poles (POLE), the ! boxes (BREAKABLE), the 2 cannons (CANNON_BASE), the
   bob-omb buddy (TEXT); 0 = no interaction.  A hand census, tethered by
   experiments/oracle/ywatch.py (every collided object at every frame
   entry).  NOT here: the red-coin star (INTERACT_STAR_OR_KEY).  It exists
   only after all 8 red coins, and coin #2 needs y >= 2980 > YMAX
   (TRUST.md 0.3, docs/goal2-coin-star-chain.md); experiments/symexec found
   that collecting it reaches STAR_DANCE_* / FALL_AFTER_STAR_GRAB, which are
   outside R_noA, so this exclusion is load-bearing. *)
Definition wmotr_interact_types : list Z :=
  [0; INTERACT_COIN; INTERACT_CAP; INTERACT_POLE; INTERACT_BREAKABLE;
   INTERACT_CANNON_BASE; INTERACT_TEXT].

Definition f32z (z : Z) : val := Vsingle (Float32.of_int (Int.repr z)).

(* a collided pole is one of the level script's (WMotRLevel §5): oPosY =
   base, hitboxDownOffset = 0 (spawn_object.c), hitboxHeight = top - base
   (pole.inc.c: 10 * bparam2) *)
Definition pole_obj_ok (m : mem) (b : block) (o : Z) : Prop :=
  exists base top, In (base, top) wmotr_pole_list
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m b (o + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
    /\ Mem.load Mfloat32 m b (o + HITBOX_H_OFF) = Some (f32z (top - base)).

(* a collided cannon base sits at its lid's y - 340 (WMotRLevel §5b), or
   up to 69 steps of 5 above it while it rises with Mario inside
   (opened_cannon_act_4; FOUND 2026-10-24: the exact-home clause was false
   during the rise, both for usedObj and for the tangible base in Mario's
   collided list), so act_in_cannon's seat, oPosY + 350, is in
   wmotr_cannon_list (all <= 1182 < K) *)
Definition cannon_obj_ok (m : mem) (b : block) (o : Z) : Prop :=
  exists y, In y wmotr_cannon_list
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z (y - CANNON_SEAT)).

(* x / z pins (2026-10-26, for the Phi x/z box).  oPosX / oPosZ are
   OBJECT_FIELD_F32(0x06) / (0x08) (object_fields.h).  Each accessor pins
   x, y and z of the SAME level-data entry (WMotRLevel.wmotr_pole_xz_list /
   wmotr_cannon_xzy, vm-decoded from the generated script / macro words), so
   the pairing with the y-only predicates above is explicit
   (pole_xz_base / cannon_xz_seat). *)
Definition O_POSX : Z := RAW_OFF + 4 * 6.            (* 0xA0 *)
Definition O_POSZ : Z := RAW_OFF + 4 * 8.            (* 0xA8 *)

Definition pole_xz_ok (m : mem) (b : block) (o : Z) : Prop :=
  exists x z base top, In (x, z, base, top) wmotr_pole_xz_list
    /\ Mem.load Mfloat32 m b (o + O_POSX) = Some (f32z x)
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m b (o + O_POSZ) = Some (f32z z).

(* THE CANNON'S X / Z JITTER (FOUND 2026-11-09; this pin was exact x / z,
   false in the game with Mario in a cannon).  opened_cannon_act_4
   (cannon.inc.c:45-50) adds (f32)((oTimer / 2 & 1) - 0.5) * 2 (+-1) to BOTH
   oPosX and oPosZ every frame, and at its last timer (68) another * 4
   (+-2); act_6 (:60-62) adds * 4.0f (+-2) at timers 0..3.  Over the real run
   the offset from the spawn x / z (the lid's; SET_HOME's) is: act 4 at
   timer t, entering with [0; -1; -2; -1] (t mod 4) and leaving at t = 68
   with -3; act 6, timers 0..3: -5, -7, -5, -3; then -3 through acts 5, 1,
   2, 3 until act_0's timer-0 reset (oPos := oHome: 0).  x and z get the SAME
   offset (one formula, one timer).  Small integers: exact in binary32.
   So: x, z = an entry's + d, d in cannon_jit.  Nothing downstream reads a
   cannon's x / z (cannon_xz_seat has no user): the pin is carried, for the
   word-5 re-make of kind_ok (ObjWorld pin C) and a future x / z box. *)
Definition cannon_jit : list Z := [0; -1; -2; -3; -5; -7].

Definition cannon_xz_ok (m : mem) (b : block) (o : Z) : Prop :=
  exists x z y d, In (x, z, y) wmotr_cannon_xzy /\ In d cannon_jit
    /\ Mem.load Mfloat32 m b (o + O_POSX) = Some (f32z (x + d))
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z (y - CANNON_SEAT))
    /\ Mem.load Mfloat32 m b (o + O_POSZ) = Some (f32z (z + d)).

Lemma cannon_jit_range : forall d, In d cannon_jit -> -7 <= d <= 0.
Proof. intros d H. unfold cannon_jit in H. cbn [In] in H. lia. Qed.

Lemma pole_xz_base : forall m b o, pole_xz_ok m b o ->
  exists x z base top, In (base, top) wmotr_pole_list /\ (-8192 < x < 8192 /\ -8192 < z < 8192)
    /\ Mem.load Mfloat32 m b (o + O_POSX) = Some (f32z x)
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m b (o + O_POSZ) = Some (f32z z).
Proof.
  intros m b o (x & z & base & top & Hin & Lx & Ly & Lz).
  exists x, z, base, top. split; [ exact (pole_xz_in_list _ _ _ _ Hin) | ].
  split; [ exact (pole_xz_box _ _ _ _ Hin) | exact (conj Lx (conj Ly Lz)) ].
Qed.

Lemma cannon_xz_seat : forall m b o, cannon_xz_ok m b o ->
  exists x z y, In y wmotr_cannon_list /\ (-8192 < x < 8192 /\ -8192 < z < 8192)
    /\ Mem.load Mfloat32 m b (o + O_POSX) = Some (f32z x)
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z (y - CANNON_SEAT))
    /\ Mem.load Mfloat32 m b (o + O_POSZ) = Some (f32z z).
Proof.
  intros m b o (x & z & y & d & Hin & Hd & Lx & Ly & Lz).
  exists (x + d), (z + d), y. split; [ exact (cannon_xzy_in_list _ _ _ Hin) | ].
  pose proof (cannon_jit_range d Hd) as Rd.
  pose proof (proj1 (forallb_forall _ _) cannon_xzy_xz _ Hin) as A. cbn beta iota in A.
  split; [ | exact (conj Lx (conj Ly Lz)) ].
  apply orb_true_iff in A as [A | A]; apply andb_true_iff in A as [A1 A2];
    apply Z.eqb_eq in A1; apply Z.eqb_eq in A2; subst x z; lia.
Qed.

(* both accessors survive any change that keeps the object's block's loads *)
Lemma pole_xz_ok_eq : forall m m' b o, (forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  pole_xz_ok m b o -> pole_xz_ok m' b o.
Proof.
  intros m m' b o K (x & z & base & top & Hin & Lx & Ly & Lz).
  exists x, z, base, top. rewrite !K. exact (conj Hin (conj Lx (conj Ly Lz))).
Qed.

Lemma cannon_xz_ok_eq : forall m m' b o, (forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  cannon_xz_ok m b o -> cannon_xz_ok m' b o.
Proof.
  intros m m' b o K (x & z & y & d & Hin & Hd & Lx & Ly & Lz).
  exists x, z, y, d. rewrite !K. exact (conj Hin (conj Hd (conj Lx (conj Ly Lz)))).
Qed.

(* a low pole of the level script: top + POLE_UP <= K (WMotRLevel.POLE_UP_val) *)
Definition low_pole_obj (m : mem) (b : block) (o : Z) : Prop :=
  exists base top, In (base, top) wmotr_pole_list /\ top + 160 <= 2424
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m b (o + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
    /\ Mem.load Mfloat32 m b (o + HITBOX_H_OFF) = Some (f32z (top - base)).

(* ---- C13 (2026-11-30): a COLLIDED pole is a LOW pole.  RESTATED: the
   pole clause of coll_obj_ok was pole_obj_ok (any of the six poles), and
   with it NaSplit.na_open's mario_process_interactions row was false over
   fworld (a collided high pole, base >= 3154, and the real interact_pole
   checks no distance, so usedObj would be a high pole: used_ok fails).  In
   the game Mario's collided list is written only by object_collision.c
   (clear_object_collision empties it at the start of
   detect_object_collisions; detect_object_hitbox_overlap appends a partner
   after its two height tests), by allocate_object (a fresh slot) and by
   heave_ho_act_3 (gCurrentObject, not in WMotR).  At detection Mario's
   object has oPosY <= 2796 and hitboxHeight <= 160 (ObjWorld's slot-table
   row 4, CollWalk.obj_w_mario_hb), so a pole based at >= 3154 fails the
   second test (PoleContact.contact_pole_low).  PROVED where the clause is
   made: CollWalk.cv_partner / cv_inc -> CollKeep.kind_low.  Kept like the
   old clause: low_pole_obj reads the same three cells as pole_obj_ok.
   coll_pole_ok is low_pole_obj over the filtered list (coll_pole_iff), the
   same destruct shape as pole_obj_ok, so the keepers' proofs are unchanged. *)
Definition wmotr_low_pole_list : list (Z * Z) :=
  filter (fun p => Z.leb (snd p + 160) 2424) wmotr_pole_list.

Definition coll_pole_ok (m : mem) (b : block) (o : Z) : Prop :=
  exists base top, In (base, top) wmotr_low_pole_list
    /\ Mem.load Mfloat32 m b (o + O_POSY) = Some (f32z base)
    /\ Mem.load Mfloat32 m b (o + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
    /\ Mem.load Mfloat32 m b (o + HITBOX_H_OFF) = Some (f32z (top - base)).

Lemma coll_pole_iff : forall m b o, coll_pole_ok m b o <-> low_pole_obj m b o.
Proof.
  intros m b o. split.
  - intros (base & top & Hin & L1 & L2 & L3). unfold wmotr_low_pole_list in Hin.
    apply filter_In in Hin as (Hin & Ht). cbn [snd] in Ht. apply Z.leb_le in Ht.
    exists base, top. auto.
  - intros (base & top & Hin & Ht & L1 & L2 & L3). exists base, top.
    split; [ | auto ]. unfold wmotr_low_pole_list. apply filter_In.
    split; [ exact Hin | cbn [snd]; apply Z.leb_le; exact Ht ].
Qed.

Lemma low_pole_pole : forall m b o, low_pole_obj m b o -> pole_obj_ok m b o.
Proof. intros m b o (base & top & Hin & _ & L1 & L2 & L3). exists base, top. auto. Qed.

Lemma coll_pole_pole : forall m b o, coll_pole_ok m b o -> pole_obj_ok m b o.
Proof. intros m b o H. exact (low_pole_pole m b o (proj1 (coll_pole_iff m b o) H)). Qed.

Definition coll_obj_ok (m : mem) (v : val) : Prop :=
  exists b o t, v = Vptr b o
    /\ Mem.load Mint32 m b (Ptrofs.unsigned o + O_INTERACT_TYPE) = Some (Vint t)
    /\ In (Int.unsigned t) wmotr_interact_types
    /\ (Int.unsigned t = INTERACT_POLE -> coll_pole_ok m b (Ptrofs.unsigned o))
    /\ (Int.unsigned t = INTERACT_CANNON_BASE -> cannon_obj_ok m b (Ptrofs.unsigned o)).

Definition wmotr_objects (bm : block) (m : mem) : Prop :=
  exists mb mo s n,
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo)
    /\ Mem.load Mint32 m mb (Ptrofs.unsigned mo + O_INTERACT_STATUS) = Some (Vint s)
    /\ Int.and s (Int.repr STOMP_BITS) = Int.zero
    /\ Mem.load Mint16signed m mb (Ptrofs.unsigned mo + NUMCOLL_OFF) = Some (Vint n)
    /\ 0 <= Int.signed n <= 4
    /\ forall i v, 0 <= i < Int.signed n ->
         Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some v ->
         coll_obj_ok m v.

(* ---- CONTACT (2026-11-29).  FOUND: the mario_process_interactions row
   (NaSplit.na_open) was false over fworld -- coll_obj_ok lets a collided
   object be ANY WMotR pole (a high one too) and nothing ties it to Mario's
   hitbox, while the real interact_pole checks no distance.  In the game a
   collided object is one detect_object_hitbox_overlap(a, b)
   (object_collision.c) registered, and it registers only past its two
   vertical tests, in binary32:
     sp3C = a->oPosY - a->hitboxDownOffset   sp20 = a->hitboxHeight + sp3C
     sp38 = b->oPosY - b->hitboxDownOffset   sp1C = b->hitboxHeight + sp38
     if (sp3C > sp1C) return 0;   if (sp20 < sp38) return 0;
   obj_contact is those two tests, false, over the two objects' fields
   (symmetric: sp20 < sp38 is sp38 > sp20, Float32.cmp_swap).  The
   horizontal test (radius sum > sqrtf(dx*dx + dz*dz)) is NOT carried:
   sqrtf's result is unconstrained (TRUST 4.1 pins only its memory).
   mario_contact: every object in Mario's object's collided list is in
   contact with it.  PROVED after the real detect_object_collisions
   (CollWalk.detect_contact); NOT a conjunct of wmotr_world -- it is false
   between Mario's update and the next detection (copy_mario_state_to_object
   moves his object; mario_update_hitbox_and_cap_model changes its height),
   so the honest place is the world at Mario's update (see SKILL.md). *)
Definition hb_obj (m : mem) (b : block) (o : Z) (y d h : float32) : Prop :=
  Mem.load Mfloat32 m b (o + O_POSY) = Some (Vsingle y)
  /\ Mem.load Mfloat32 m b (o + HITBOX_DOWN_OFF) = Some (Vsingle d)
  /\ Mem.load Mfloat32 m b (o + HITBOX_H_OFF) = Some (Vsingle h).

Definition obj_contact (m : mem) (b1 : block) (o1 : Z) (b2 : block) (o2 : Z) : Prop :=
  exists y1 d1 h1 y2 d2 h2, hb_obj m b1 o1 y1 d1 h1 /\ hb_obj m b2 o2 y2 d2 h2
    /\ Float32.cmp Cgt (Float32.sub y1 d1) (Float32.add h2 (Float32.sub y2 d2)) = false
    /\ Float32.cmp Cgt (Float32.sub y2 d2) (Float32.add h1 (Float32.sub y1 d1)) = false.

Lemma obj_contact_sym : forall m b1 o1 b2 o2, obj_contact m b1 o1 b2 o2 -> obj_contact m b2 o2 b1 o1.
Proof.
  intros m b1 o1 b2 o2 (y1 & d1 & h1 & y2 & d2 & h2 & H1 & H2 & C1 & C2).
  exists y2, d2, h2, y1, d1, h1. auto.
Qed.

(* the fields obj_contact reads survive a change that keeps them *)
Lemma obj_contact_eq : forall m m' b1 o1 b2 o2,
  (forall b o, (b = b1 /\ o = o1) \/ (b = b2 /\ o = o2) ->
     forall z, z = O_POSY \/ z = HITBOX_DOWN_OFF \/ z = HITBOX_H_OFF ->
     Mem.load Mfloat32 m' b (o + z) = Mem.load Mfloat32 m b (o + z)) ->
  obj_contact m b1 o1 b2 o2 -> obj_contact m' b1 o1 b2 o2.
Proof.
  intros m m' b1 o1 b2 o2 K (y1 & d1 & h1 & y2 & d2 & h2 & (A1 & A2 & A3) & (B1 & B2 & B3) & C1 & C2).
  exists y1, d1, h1, y2, d2, h2.
  split; [ | split; [ | exact (conj C1 C2) ] ].
  - split; [ | split ]; (rewrite K; [ assumption | left; auto | auto ]).
  - split; [ | split ]; (rewrite K; [ assumption | right; auto | auto ]).
Qed.

Definition mario_contact (bm : block) (m : mem) : Prop :=
  forall mb mo n, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
    Mem.load Mint16signed m mb (Ptrofs.unsigned mo + NUMCOLL_OFF) = Some (Vint n) ->
    forall i cb co, 0 <= i < Int.signed n ->
      Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
      obj_contact m mb (Ptrofs.unsigned mo) cb (Ptrofs.unsigned co).

(* m->wall / m->ceil: NO constraint (2026-11-08, coverage track).
   On a real entry both hold the castle's last values: stale pointers into
   the castle's surface pool (docs/wmotr-entry-census.md §3), which the
   start premise cannot describe.  Nothing in the frame proofs reads their
   type: until 2026-11-08 each was `forall v, load = Some v -> surface_ok m v`,
   and every use was a keep (wall_ok_keep / ceil_ok_keep below), so the
   clauses are dropped, and the capstone's start premise leaves both cells
   unconstrained.  The names stay so wmotr_world keeps its shape. *)
Definition wall_ok (bm : block) (m : mem) : Prop := True.
Definition ceil_ok (bm : block) (m : mem) : Prop := True.

Lemma wall_ok_keep : forall bm m m',
  ((forall v, Mem.load Mint32 m bm WALL_OFF = Some v -> surface_ok m v) ->
   (forall v, Mem.load Mint32 m' bm WALL_OFF = Some v -> surface_ok m' v)) ->
  wall_ok bm m -> wall_ok bm m'.
Proof. intros. exact I. Qed.

Lemma ceil_ok_keep : forall bm m m',
  ((forall v, Mem.load Mint32 m bm CEIL_OFF = Some v -> surface_ok m v) ->
   (forall v, Mem.load Mint32 m' bm CEIL_OFF = Some v -> surface_ok m' v)) ->
  ceil_ok bm m -> ceil_ok bm m'.
Proof. intros. exact I. Qed.

Definition wmotr_world (bm : block) (m : mem) : Prop :=
  wall_ok bm m
  /\ ceil_ok bm m
  /\ (forall v, Mem.load Mint32 m bm FLOOR_OFF = Some v -> surface_ok m v)
  /\ Mem.load Mint32 m bm HELD_OFF = Some Vnullptr
  /\ Mem.load Mint32 m bm RIDDEN_OFF = Some Vnullptr
  /\ Mem.load Mfloat32 m bm QSD_OFF = Some (Vsingle Float32.zero)
  /\ wmotr_objects bm m.

(* ---- Mario's usedObj, in the actions whose handlers read it (2026-10-21).
   FOUND: the frame rows were FALSE over memories the game never produces.
   The six pole actions run set_pole_position on m->usedObj (pos[1] :=
   usedObj->oPosY + oMarioPolePos + offsetY, mario_actions_automatic.c:75),
   and ACT_IN_CANNON seats Mario at usedObj->oPosY + 350; nothing above
   said what usedObj is, so a memory in ACT_HOLDING_POLE whose usedObj is
   one of WMotR's HIGH poles (oPosY 3154..4048) met every premise of the
   rows, and one real frame puts Mario at that pole (> YMAX).  In the game
   usedObj is the object interact_pole / interact_cannon_base stored along
   with the action (interaction.c), and Mario only reaches the LOW pole: a
   high pole's grab window starts at base - 160 >= 2994 > YMAX (WMotRLevel
   §5).  interact_pole also zeroes vel[1], and nothing on the pole writes
   it.  So:
     - in a pole action, usedObj is a low WMotR pole object (oPosY,
       hitboxDownOffset 0 and hitboxHeight from the level script, and
       top + POLE_UP (160) <= K), a whole Object away from Mario's object,
       and vel[1] <= 0;
     - in ACT_IN_CANNON, usedObj is a WMotR cannon base (cannon_obj_ok), a
       whole Object away from Mario's object, in his object's block, and the
       same slot as each collided object or a whole Object away from it
       (cannon_pos_ok, 2026-10-22). ---- *)
Definition USED_OFF : Z := 128.

Lemma used_field_offset :
  field_offset (prog_comp_env mario.prog) mario._usedObj mario_state_members = OK (USED_OFF, Full).
Proof. vm_compute. reflexivity. Qed.

(* ACT_GRAB_POLE_SLOW, _FAST, CLIMBING_POLE, TOP_OF_POLE_TRANSITION,
   TOP_OF_POLE, HOLDING_POLE (sm64.h; pinned to the automatic dispatcher's
   switch in AutoSplit) *)
Definition pole_acts : list Z := [1049409; 1049410; 1049411; 1049412; 1049413; 135267136].
Definition ACT_IN_CANNON_Z : Z := 4977.
Definition used_acts : list Z := ACT_IN_CANNON_Z :: pole_acts.

Definition OBJ_SPAN : Z := 608.   (* sizeof(struct Object) = FrameSplit.OBJ_SIZE *)

(* not in Mario's state block, and a whole Object away from Mario's object
   (m->marioObj).  In the game usedObj is a gObjectPool slot.  The first
   conjunct was added 2026-10-21 (AutoSplit): the automatic dispatcher stores
   m->quicksandDepth = 0 before every case, and without it a phantom usedObj
   overlapping that cell (usedObj = bm + 28, so oPosY at bm + 192) met
   used_ok before the store and failed it after. *)
Definition used_apart (bm : block) (m : mem) (ub : block) (uo : ptrofs) : Prop :=
  ub <> bm
  /\ forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
    ub <> mb \/ Ptrofs.unsigned uo + OBJ_SPAN <= Ptrofs.unsigned mo
    \/ Ptrofs.unsigned mo + OBJ_SPAN <= Ptrofs.unsigned uo.

(* low_pole_obj (a low pole of the level script) is defined above
   coll_obj_ok since C13 *)

(* Mario's object's oMarioPolePos (object_fields.h: OBJECT_FIELD_F32(0x22)) *)
Definition POLEPOS_OFF : Z := RAW_OFF + 4 * 34.   (* 0x110 *)

(* the pole facts set_pole_position's height needs (2026-10-22, the pole
   walks): the used pole lies in Mario's object's block (both are
   gObjectPool slots) and fits in it, and Mario's oMarioPolePos is a finite
   float >= -8261.  C14 (2026-11-30) RESTATED from >= -1000: the real
   interact_pole stores pos[1] - oPosY with no distance check, and the
   invariant bounds pos[1] only by -11000 (InRange) while the used pole is
   the low pole (oPosY = -2739), so -11000 - -2739 = -8261 is exactly what
   the invariant itself guarantees after that store (the old -1000 needed
   hitbox contact at the call, a fact not carried).  Every pole frame that
   keeps a pole action leaves it >= 0 or the entry's (PoleClass.ppb);
   set_pole_position computes oPosY + polePos with no clamp below, and the
   walks bound the resulting pos[1] from below by the find_floor test that
   follows (PoleClass.flr: !(pos[1] < floorHeight), floorHeight >= -11000).
   -8261 still keeps the s16 casts of find_ceil / find_floor away from
   their wrap. *)
Definition pole_pos_ok (bm : block) (m : mem) (ub : block) (uo : ptrofs) : Prop :=
  Ptrofs.unsigned uo + OBJ_SPAN <= Ptrofs.modulus
  /\ forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
       ub = mb /\ exists p, Mem.load Mfloat32 m mb (Ptrofs.unsigned mo + POLEPOS_OFF) = Some (Vsingle p)
                    /\ F32 p = true /\ (-8261 <= R2 p)%R.

(* the cannon facts the cannon walk needs (2026-10-22, CannonRow): the
   cannon lies in Mario's object's block (both are gObjectPool slots) and
   fits in it, and each object Mario collided with is the cannon itself or a
   whole Object away from it (gObjectPool slots are disjoint), so the walk's
   store of usedObj->oInteractStatus keeps every other collided object. *)
Definition cannon_pos_ok (bm : block) (m : mem) (ub : block) (uo : ptrofs) : Prop :=
  Ptrofs.unsigned uo + OBJ_SPAN <= Ptrofs.modulus
  /\ forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
       ub = mb /\ forall i cb co, 0 <= i < 4 ->
         Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
         co = uo \/ Ptrofs.unsigned co + OBJ_SPAN <= Ptrofs.unsigned uo
         \/ Ptrofs.unsigned uo + OBJ_SPAN <= Ptrofs.unsigned co.

Definition used_ok (bm : block) (m : mem) : Prop :=
  forall a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
    (In (Int.unsigned a) pole_acts ->
       exists ub uo, Mem.load Mint32 m bm USED_OFF = Some (Vptr ub uo)
         /\ low_pole_obj m ub (Ptrofs.unsigned uo) /\ used_apart bm m ub uo
         /\ pole_pos_ok bm m ub uo
         /\ forall v, Mem.load Mfloat32 m bm OFS_VELY = Some (Vsingle v) -> (R2 v <= 0)%R)
    /\ (Int.unsigned a = ACT_IN_CANNON_Z ->
       exists ub uo, Mem.load Mint32 m bm USED_OFF = Some (Vptr ub uo)
         /\ cannon_obj_ok m ub (Ptrofs.unsigned uo) /\ used_apart bm m ub uo
         /\ cannon_pos_ok bm m ub uo).

(* outside those actions it says nothing *)
Lemma used_ok_other : forall bm m a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
  ~ In (Int.unsigned a) used_acts -> used_ok bm m.
Proof.
  intros bm m a Hl Hn a' Hl'. rewrite Hl in Hl'. injection Hl' as <-.
  split; intros H; exfalso; apply Hn; [right; exact H | left; symmetry; exact H].
Qed.

(* it survives a memory change that keeps Mario's action, usedObj, vel[1]
   and marioObj cells, and the used object's oPosY / hitbox cells *)
Lemma used_ok_keep : forall bm m m',
  (forall o ch, In (o, ch) [(12, Mint32); (USED_OFF, Mint32); (OFS_VELY, Mfloat32); (MARIOOBJ_OFF, Mint32)] ->
     Mem.load ch m' bm o = Mem.load ch m bm o) ->
  (forall ub uo, Mem.load Mint32 m bm USED_OFF = Some (Vptr ub uo) -> used_apart bm m ub uo ->
     forall z, z = O_POSY \/ z = HITBOX_DOWN_OFF \/ z = HITBOX_H_OFF ->
     Mem.load Mfloat32 m' ub (Ptrofs.unsigned uo + z) = Mem.load Mfloat32 m ub (Ptrofs.unsigned uo + z)) ->
  (forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
     Mem.load Mfloat32 m' mb (Ptrofs.unsigned mo + POLEPOS_OFF)
     = Mem.load Mfloat32 m mb (Ptrofs.unsigned mo + POLEPOS_OFF)) ->
  (forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
     forall i, 0 <= i < 4 ->
     Mem.load Mint32 m' mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)
     = Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)) ->
  used_ok bm m -> used_ok bm m'.
Proof.
  intros bm m m' Hc Hu Hpp Hcl U a La.
  rewrite (Hc 12 Mint32) in La by (cbn; auto).
  destruct (U a La) as (U1 & U2).
  assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
  { intros ub uo A. split; [exact (proj1 A) |]. intros mb mo Hl.
    rewrite (Hc MARIOOBJ_OFF Mint32) in Hl by (cbn; auto 6). exact (proj2 A mb mo Hl). }
  split.
  - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & (base & top & Hin & Ht & P1 & P2 & P3) & A & (S & PP) & V).
    exists ub, uo. split; [rewrite (Hc USED_OFF Mint32) by (cbn; auto); exact Lu |].
    split; [| split; [exact (Ap ub uo A) | split]].
    + exists base, top. split; [exact Hin |]. split; [exact Ht |].
      rewrite !(Hu ub uo Lu A) by auto. auto.
    + split; [exact S |]. intros mb mo Hl.
      rewrite (Hc MARIOOBJ_OFF Mint32) in Hl by (cbn; auto 6).
      rewrite (Hpp mb mo Hl). exact (PP mb mo Hl).
    + intros v Lv. rewrite (Hc OFS_VELY Mfloat32) in Lv by (cbn; auto 6). exact (V v Lv).
  - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
    exists ub, uo. split; [rewrite (Hc USED_OFF Mint32) by (cbn; auto); exact Lu |].
    split; [| split; [exact (Ap ub uo A) |]].
    + exists y. split; [exact Hin |]. rewrite (Hu ub uo Lu A) by auto. exact P1.
    + split; [exact S |]. intros mb mo Hl.
      rewrite (Hc MARIOOBJ_OFF Mint32) in Hl by (cbn; auto 6).
      destruct (CP mb mo Hl) as (Eu & CC). split; [exact Eu |].
      intros i cb co Hi Hl2. rewrite (Hcl mb mo Hl i Hi) in Hl2. exact (CC i cb co Hi Hl2).
Qed.

(* ---- THE CONTACT PAYOFF (2026-11-29).  With Mario's object's hitbox as
   the game keeps it (mario_hb: oPosY finite in [-11000, 2796] -- the C2
   row's range, ObjWorld; hitboxDownOffset +0, never written for Mario;
   hitboxHeight finite in [0, 160] -- mario_update_hitbox_and_cap_model
   stores 160 or 100), contact with a WMotR pole forces:
     - the pole is LOW (contact_pole_low): a high pole's base is >= 3154,
       Mario's top is <= rnd(2796 + 160) = 2956;
     - Mario's object's y is in the low pole's window
       (contact_pole_window): base - 161 <= y <= top, i.e. y in
       [-2900, -1919] for WMotR's one low pole (-2739, -1919), far below
       K = 2424 (the moat).
   mario_hb is NOT pinned by any world clause yet (the hitbox cells of
   Mario's object would be an ObjWorld table row, like C2's oPosY). ---- *)
Definition mario_hb (m : mem) (b : block) (o : Z) : Prop :=
  exists y h, Mem.load Mfloat32 m b (o + O_POSY) = Some (Vsingle y) /\ F32 y = true
    /\ (-11000 <= R2 y <= 2796)%R
    /\ Mem.load Mfloat32 m b (o + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero)
    /\ Mem.load Mfloat32 m b (o + HITBOX_H_OFF) = Some (Vsingle h) /\ F32 h = true
    /\ (0 <= R2 h <= 160)%R.

Module PoleContact.
From Coq Require Import Lra Lia.
From Flocq Require Import Binary Raux Zaux Defs Generic_fmt.
From SM64.Proofs Require Import HeightFloatSteps.
Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare Float32.of_int.

Lemma f32_ofint : forall z, (- 16777216 <= z <= 16777216)%Z ->
  R2 (Float32.of_int (Int.repr z)) = IZR z /\ F32 (Float32.of_int (Int.repr z)) = true.
Proof.
  intros z Hz. unfold Float32.of_int.
  rewrite Int.signed_repr by (cbn; lia).
  destruct (IEEE754_extra.BofZ_exact 24 128 eq_refl eq_refl z ltac:(cbn; lia)) as (A & B & _).
  split; [ exact A | exact B ].
Qed.

Lemma sub_zero_r : forall x, F32 x = true -> Float32.sub x Float32.zero = x.
Proof.
  intros [s | s | s pl Hpl | s mx ex Hx] Fx; try discriminate Fx; [destruct s |]; reflexivity.
Qed.

Lemma cmp_gt_true : forall x y, F32 x = true -> F32 y = true -> R2 y < R2 x -> Float32.cmp Cgt x y = true.
Proof.
  intros x y Fx Fy H. unfold Float32.cmp, Float32.compare.
  rewrite Binary.Bcompare_correct by assumption.
  destruct (Rcompare_spec (R2 x) (R2 y)) as [E | E | E]; [ lra | lra | reflexivity ].
Qed.

Lemma cmp_gt_false : forall x y, F32 x = true -> F32 y = true -> Float32.cmp Cgt x y = false -> R2 x <= R2 y.
Proof.
  intros x y Fx Fy H. unfold Float32.cmp, Float32.compare in H.
  rewrite Binary.Bcompare_correct in H by assumption.
  destruct (Rcompare_spec (R2 x) (R2 y)) as [E | E | E]; [ lra | lra | discriminate H ].
Qed.

(* Mario's top, add h y, is finite and its value is rnd(h + y) *)
Lemma mario_top : forall y h, F32 y = true -> F32 h = true -> -11000 <= R2 y <= 2796 -> 0 <= R2 h <= 160 ->
  R2 (Float32.add h y) = rnd (R2 h + R2 y) /\ F32 (Float32.add h y) = true
  /\ Rabs (rnd (R2 h + R2 y) - (R2 h + R2 y)) <= / 1024.
Proof.
  intros y h Fy Fh Hy Hh.
  assert (S : Rabs (R2 h + R2 y) <= bpow radix2 14) by (simpl; apply Rabs_le; lra).
  destruct (f32_add_val h y Fh Fy (small_le_bpow100 _ S)) as [V F].
  split; [ exact V | split; [ exact F | ] ].
  pose proof (rnd_err _ 14 ltac:(lia) S) as E.
  replace (bpow radix2 (14 - 24)) with (/ 1024) in E by (simpl; lra). exact E.
Qed.

(* a pole based at b >= 3154 is above Mario's top: the second test fires *)
Lemma high_apart : forall y h b, F32 y = true -> F32 h = true -> -11000 <= R2 y <= 2796 -> 0 <= R2 h <= 160 ->
  (3154 <= b <= 16777216)%Z ->
  Float32.cmp Cgt (Float32.sub (Float32.of_int (Int.repr b)) Float32.zero)
    (Float32.add h (Float32.sub y Float32.zero)) = true.
Proof.
  intros y h b Fy Fh Hy Hh Hb.
  destruct (f32_ofint b ltac:(lia)) as (Vb & Fb).
  rewrite (sub_zero_r _ Fb), (sub_zero_r _ Fy).
  destruct (mario_top y h Fy Fh Hy Hh) as (V & F & _).
  apply cmp_gt_true; [ exact Fb | exact F | ].
  destruct (f32_ofint 2956 ltac:(lia)) as (V2 & _).
  assert (R : rnd (R2 h + R2 y) <= 2956).
  { rewrite <- V2, <- (rnd_B2R (Float32.of_int (Int.repr 2956))). apply rnd_mono. rewrite V2. lra. }
  rewrite V, Vb.
  assert (B : 3154 <= IZR b) by (apply IZR_le; lia). lra.
Qed.

Lemma contact_pole_low : forall m mb mo cb co,
  obj_contact m mb mo cb co -> mario_hb m mb mo -> pole_obj_ok m cb co -> low_pole_obj m cb co.
Proof.
  intros m mb mo cb co (y1 & d1 & h1 & y2 & d2 & h2 & (A1 & A2 & A3) & (B1 & B2 & B3) & C1 & C2)
    (y & h & Ly & Fy & Hy & Ld & Lh & Fh & Hh) (base & top & Hin & Py & Pd & Ph).
  rewrite A1 in Ly. injection Ly as <-. rewrite A2 in Ld. injection Ld as ->.
  rewrite A3 in Lh. injection Lh as <-.
  rewrite B1 in Py. injection Py as ->. rewrite B2 in Pd. injection Pd as ->.
  pose proof Hin as Hin'. rewrite pole_list_value in Hin'. cbn [In] in Hin'.
  destruct Hin' as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as <- <-.
  1: exists (-2739)%Z, (-1919)%Z; split; [ exact Hin | split; [ lia | exact (conj B1 (conj B2 Ph)) ] ].
  all: exfalso; rewrite (high_apart y1 h1 _ Fy Fh Hy Hh) in C2; [ discriminate C2 | lia ].
Qed.

Lemma contact_pole_window : forall m mb mo cb co,
  obj_contact m mb mo cb co -> mario_hb m mb mo -> pole_obj_ok m cb co ->
  exists base top y, In (base, top) wmotr_pole_list /\ (top + 160 <= 2424)%Z
    /\ Mem.load Mfloat32 m mb (mo + O_POSY) = Some (Vsingle y)
    /\ IZR base - 161 <= R2 y <= IZR top.
Proof.
  intros m mb mo cb co Hc Hm Hp.
  destruct (contact_pole_low m mb mo cb co Hc Hm Hp) as (base & top & Hin & Ht & Py & Pd & Ph).
  destruct Hc as (y1 & d1 & h1 & y2 & d2 & h2 & (A1 & A2 & A3) & (B1 & B2 & B3) & C1 & C2).
  destruct Hm as (y & h & Ly & Fy & Hy & Ld & Lh & Fh & Hh).
  rewrite A1 in Ly. injection Ly as <-. rewrite A2 in Ld. injection Ld as ->.
  rewrite A3 in Lh. injection Lh as <-.
  rewrite B1 in Py. injection Py as ->. rewrite B2 in Pd. injection Pd as ->.
  rewrite B3 in Ph. injection Ph as ->.
  pose proof Hin as Hin'. rewrite pole_list_value in Hin'. cbn [In] in Hin'.
  destruct Hin' as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as <- <-;
    try (cbn in Ht; lia).
  exists (-2739)%Z, (-1919)%Z, y1. split; [ exact Hin | split; [ lia | split; [ exact A1 | ] ] ].
  destruct (f32_ofint (-2739) ltac:(lia)) as (Vb & Fb).
  destruct (f32_ofint (-1919) ltac:(lia)) as (Vt & Ft).
  change (-1919 - -2739)%Z with 820%Z in *.
  destruct (f32_ofint 820 ltac:(lia)) as (Vh & Fh2).
  rewrite (sub_zero_r _ Fb), (sub_zero_r _ Fy) in *.
  destruct (f32_add_val _ _ Fh2 Fb) as (Va & Fa).
  { rewrite Vh, Vb. apply small_le_bpow100. simpl. apply Rabs_le. lra. }
  assert (Et : R2 (Float32.add (Float32.of_int (Int.repr 820)) (Float32.of_int (Int.repr (-2739)))) = -1919).
  { rewrite Va, Vh, Vb. replace (IZR 820 + IZR (-2739)) with (R2 (Float32.of_int (Int.repr (-1919))))
      by (rewrite Vt; lra).
    rewrite rnd_B2R. exact Vt. }
  destruct (mario_top y1 h1 Fy Fh Hy Hh) as (V & F & Er).
  split.
  - apply (cmp_gt_false _ _ Fb F) in C2. rewrite Vb, V in C2.
    apply Rabs_le_inv in Er. lra.
  - apply (cmp_gt_false _ _ Fy Fa) in C1. rewrite Et in C1. lra.
Qed.

(* the world level: every POLE in Mario's collided list is the low pole, and
   Mario's object's y is in its window *)
Lemma collided_pole_low : forall bm m mb mo n i cb co t,
  mario_contact bm m -> wmotr_objects bm m ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> mario_hb m mb (Ptrofs.unsigned mo) ->
  Mem.load Mint16signed m mb (Ptrofs.unsigned mo + NUMCOLL_OFF)%Z = Some (Vint n) -> (0 <= i < Int.signed n)%Z ->
  Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)%Z = Some (Vptr cb co) ->
  Mem.load Mint32 m cb (Ptrofs.unsigned co + O_INTERACT_TYPE)%Z = Some (Vint t) -> Int.unsigned t = INTERACT_POLE ->
  low_pole_obj m cb (Ptrofs.unsigned co)
  /\ exists base top y, In (base, top) wmotr_pole_list /\ (top + 160 <= 2424)%Z
       /\ Mem.load Mfloat32 m mb (Ptrofs.unsigned mo + O_POSY)%Z = Some (Vsingle y)
       /\ IZR base - 161 <= R2 y <= IZR top.
Proof.
  intros bm m mb mo n i cb co t Hct Hob Lm Hhb Ln Hi Le Lt Ht.
  pose proof (Hct mb mo n Lm Ln i cb co Hi Le) as Hc.
  destruct Hob as (mb' & mo' & s & n' & Lm' & _ & _ & Ln' & _ & Hall).
  rewrite Lm in Lm'. injection Lm' as <- <-. rewrite Ln in Ln'. injection Ln' as <-.
  destruct (Hall i (Vptr cb co) Hi Le) as (b & o & t' & E & Lt' & _ & Hpole & _).
  injection E as <- <-. rewrite Lt in Lt'. injection Lt' as <-.
  pose proof (Hpole Ht) as Hp.
  split; [ exact (proj1 (coll_pole_iff _ _ _) Hp)
         | exact (contact_pole_window m mb _ cb _ Hc Hhb (coll_pole_pole _ _ _ Hp)) ].
Qed.

(* C13: since the pole clause is coll_pole_ok, the LOW part needs neither
   mario_contact nor mario_hb: wmotr_objects alone *)
Lemma collided_pole_low_inv : forall bm m mb mo n i cb co t,
  wmotr_objects bm m ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
  Mem.load Mint16signed m mb (Ptrofs.unsigned mo + NUMCOLL_OFF)%Z = Some (Vint n) -> (0 <= i < Int.signed n)%Z ->
  Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)%Z = Some (Vptr cb co) ->
  Mem.load Mint32 m cb (Ptrofs.unsigned co + O_INTERACT_TYPE)%Z = Some (Vint t) -> Int.unsigned t = INTERACT_POLE ->
  low_pole_obj m cb (Ptrofs.unsigned co).
Proof.
  intros bm m mb mo n i cb co t Hob Lm Ln Hi Le Lt Ht.
  destruct Hob as (mb' & mo' & s & n' & Lm' & _ & _ & Ln' & _ & Hall).
  rewrite Lm in Lm'. injection Lm' as <- <-. rewrite Ln in Ln'. injection Ln' as <-.
  destruct (Hall i (Vptr cb co) Hi Le) as (b & o & t' & E & Lt' & _ & Hpole & _).
  injection E as <- <-. rewrite Lt in Lt'. injection Lt' as <-.
  exact (proj1 (coll_pole_iff _ _ _) (Hpole Ht)).
Qed.

End PoleContact.
