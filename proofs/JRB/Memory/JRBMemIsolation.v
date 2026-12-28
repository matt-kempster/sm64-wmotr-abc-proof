(* ======================================================================= *)
(* JRBMemIsolation.v — CompCert Mem.mem Anti-Aliasing & Pointer-Isolation  *)
(* Invariant for JRB Area 1 Star 3 ("Treasure of the Ocean Cave") 0xA.     *)
(*                                                                         *)
(* Mirrors sm64-wmotr-abc-proof/proofs/MarioModel/MWFReal.v,               *)
(* Generic/GlobalSeparation.v, Generic/FieldNonInterference.v, and         *)
(* WMotRRequiresA/ObjWorld.v.                                              *)
(*                                                                         *)
(* Design rules (inherited from MWFReal.v):                                *)
(*   - Every content row (J1..J6) is LOAD-CONDITIONAL so that Mem.alloc,   *)
(*     Mem.free_list, and Mem.unchanged_on preserve the invariant cleanly  *)
(*     without vacuity or unsatisfiability against free leaves.            *)
(*   - J0 carries positive validity (monotone-safe under store/alloc/free) *)
(*     for all watched blocks (bm, pool, bplat).                           *)
(*   - Zero custom axioms: relies solely on standard CompCert Memory /     *)
(*     Globalenvs / Values lemmas.                                         *)
(*                                                                         *)
(* Key JRB Area 1 invariants proved & preserved here:                      *)
(*   (1) HeldObj Anti-Aliasing (J1, J2):                                   *)
(*         m->heldObj = NULL  \/  m->heldObj = &gObjectPool[k_shell]       *)
(*       with k_shell <> k_star and k_shell <> k_unagi.                    *)
(*       Payoff: mario_drop_held_object / mario_throw_held_object can      *)
(*       NEVER mutate gObjectPool[k_star].oPosX/Y/Z or unagi->oAnimState.  *)
(*   (2) RiddenObj Vacuity (J3):                                           *)
(*         m->riddenObj never holds a Vptr (0 INTERACT_KOOPA_SHELL objs).  *)
(*   (3) Act 3-6 Unagi Star-3 Guard (J4):                                  *)
(*         gObjectPool[k_unagi].oAnimState = 0                             *)
(*       Blocks unagi.inc.c:187 from spawning Star 3 (BPARAM1(2)) at       *)
(*       (6833, -3654, 2230) in the outdoor bay.                           *)
(*   (4) JP Spawning-Displacement Entry Isolation (J5):                    *)
(*         gMarioPlatform = NULL on JRB Area 1 entry (covering VERSION_JP  *)
(*         omission of clear_mario_platform at object_list_processor:463), *)
(*         and gMarioPlatform never aliases bm or mutates star_slot.       *)
(*   (5) Post-Spawn Star 3 Position Lock (J6):                             *)
(*         gObjectPool[k_star].oPosX/Y/Z = (-1800.0f, -2500.0f, -1700.0f)  *)
(*       preserved across Mario stores, other-slot stores, drop/throw,     *)
(*       Star 3 oAction==3 rotation/interaction writes, and alloc/free.    *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Lia.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clight.

Import ListNotations.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 0. Pointer chunk & NULL normalization on 32-bit ppc-eabi / N64 target.  *)
(* ----------------------------------------------------------------------- *)

Section Target32.
  Local Transparent Archi.ptr64.

  Lemma jrb_mptr_eq_m32 : Mptr = Mint32.
  Proof. reflexivity. Qed.

  Lemma jrb_vnullptr_eq_zero : Vnullptr = Vint Int.zero.
  Proof. reflexivity. Qed.

  Lemma val_load_result_mptr_vptr : forall b o,
      Val.load_result Mptr (Vptr b o) = Vptr b o.
  Proof. reflexivity. Qed.
End Target32.

(* ----------------------------------------------------------------------- *)
(* 1. Exact CompCert ppc-eabi / N64 byte offsets (pinned against           *)
(*    sm64-wmotr-abc-proof/proofs/WMotRRequiresA/{WMotRWorld,ObjWorld}.v). *)
(* ----------------------------------------------------------------------- *)

(* struct MarioState field byte offsets *)
Definition MS_INPUT_OFF     : Z := 2.    (* u16 input, [2, 4) *)
Definition MS_ACTION_OFF    : Z := 12.   (* u32 action, [12, 16) *)
Definition MS_INTERACT_OFF  : Z := 120.  (* struct Object *interactObj *)
Definition MS_HELD_OFF      : Z := 124.  (* struct Object *heldObj *)
Definition MS_USED_OFF      : Z := 128.  (* struct Object *usedObj *)
Definition MS_RIDDEN_OFF    : Z := 132.  (* struct Object *riddenObj *)
Definition MS_MARIOOBJ_OFF  : Z := 136.  (* struct Object *marioObj *)
Definition MS_AREA_OFF      : Z := 144.  (* struct Area *area *)
Definition MS_CAMSTATE_OFF  : Z := 148.  (* struct MarioBodyState * *)
Definition MS_BODYSTATE_OFF : Z := 152.  (* struct MarioBodyState * *)
Definition MS_CTL_OFF       : Z := 156.  (* struct Controller *controller *)
Definition MS_ANIMLIST_OFF  : Z := 160.  (* struct DmaHandlerList *animList *)

(* struct Object layout & gObjectPool[240] geometry *)
Definition OBJ_SIZE         : Z := 608.  (* sizeof(struct Object) *)
Definition OBJ_POOL_CAP     : Z := 240.  (* OBJECT_POOL_CAPACITY *)
Definition OBJ_RAW_OFF      : Z := 136.  (* offsetof(struct Object, rawData) *)

(* Non-rawData Object fields *)
Definition O_NEXT           : Z := 96.   (* header.next *)
Definition O_PREV           : Z := 100.  (* header.prev *)
Definition O_PARENT_OBJ     : Z := 104.  (* struct Object *parentObj *)
Definition O_PREV_OBJ       : Z := 108.  (* struct Object *prevObj *)
Definition O_ACTIVE_FLAGS   : Z := 116.  (* s16 activeFlags *)
Definition O_CMD            : Z := 460.  (* curBhvCommand *)
Definition O_BHV            : Z := 524.  (* const BehaviorScript *behavior *)
Definition O_PLATFORM       : Z := 532.  (* struct Object *platform *)

(* rawData.asS32 / asF32 fields (include/object_fields.h) *)
Definition O_FLAGS          : Z := OBJ_RAW_OFF + 4 * 1.   (* 140 = 0x08C *)
Definition O_INTANGIBLE     : Z := OBJ_RAW_OFF + 4 * 5.   (* 156 = 0x09C *)
Definition O_POSX           : Z := OBJ_RAW_OFF + 4 * 6.   (* 160 = 0x0A0 *)
Definition O_POSY           : Z := OBJ_RAW_OFF + 4 * 7.   (* 164 = 0x0A4 *)
Definition O_POSZ           : Z := OBJ_RAW_OFF + 4 * 8.   (* 168 = 0x0A8 *)
Definition O_FACE_YAW       : Z := OBJ_RAW_OFF + 4 * 15.  (* 196 = 0x0C4 *)
Definition O_ANIM_STATE     : Z := OBJ_RAW_OFF + 4 * 26.  (* 240 = 0x0F0 *)
Definition O_HELD_STATE     : Z := OBJ_RAW_OFF + 4 * 39.  (* 292 = 0x124 *)
Definition O_INTERACT_TYPE  : Z := OBJ_RAW_OFF + 4 * 42.  (* 304 = 0x130 *)
Definition O_INTERACT_STAT  : Z := OBJ_RAW_OFF + 4 * 43.  (* 308 = 0x134 *)
Definition O_BHV_PARAMS_2ND : Z := OBJ_RAW_OFF + 4 * 47.  (* 324 = 0x144 *)
Definition O_ACTION         : Z := OBJ_RAW_OFF + 4 * 49.  (* 332 = 0x14C *)
Definition O_BHV_PARAMS     : Z := OBJ_RAW_OFF + 4 * 64.  (* 392 = 0x188 *)

(* Object heldState & activeFlags constants *)
Definition HELD_FREE_Z      : Z := 0.
Definition HELD_HELD_Z      : Z := 1.
Definition HELD_THROWN_Z    : Z := 2.
Definition HELD_DROPPED_Z   : Z := 3.
Definition ACTIVE_BIT_Z     : Z := 1.    (* ACTIVE_FLAG_ACTIVE = (1 << 0) *)

(* Star 3 home coordinates: (-1800.0f, -2500.0f, -1700.0f) *)
Definition STAR3_X_F32 : float32 := Float32.of_int (Int.repr (-1800)).
Definition STAR3_Y_F32 : float32 := Float32.of_int (Int.repr (-2500)).
Definition STAR3_Z_F32 : float32 := Float32.of_int (Int.repr (-1700)).

Definition valid_slot (k : Z) : Prop := 0 <= k < OBJ_POOL_CAP.
Definition slot_base (k : Z) : Z := k * OBJ_SIZE.
Definition slot_ptr (pool : block) (k : Z) : val :=
  Vptr pool (Ptrofs.repr (slot_base k)).

(* ----------------------------------------------------------------------- *)
(* 2. Generic CompCert Mem.mem Separation & Slot-Disjointness Primitives.  *)
(* ----------------------------------------------------------------------- *)

Lemma slot_base_in_ptrofs : forall k,
    valid_slot k -> 0 <= slot_base k <= Ptrofs.max_unsigned.
Proof.
  intros k Hk. unfold valid_slot, slot_base, OBJ_POOL_CAP, OBJ_SIZE in *.
  assert (Hmax : Ptrofs.max_unsigned >= 65535 * 65535).
  { unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
    destruct Archi.ptr64; simpl; lia. }
  lia.
Qed.

Lemma slot_ptr_neq : forall pool k1 k2,
    valid_slot k1 -> valid_slot k2 -> k1 <> k2 ->
    slot_ptr pool k1 <> slot_ptr pool k2.
Proof.
  intros pool k1 k2 H1 H2 Hne Heq.
  unfold slot_ptr in Heq. injection Heq as Ho.
  change (Ptrofs.unsigned (Ptrofs.repr (slot_base k1)) =
          Ptrofs.unsigned (Ptrofs.repr (slot_base k2))) in Ho.
  rewrite !Ptrofs.unsigned_repr in Ho by (apply slot_base_in_ptrofs; assumption).
  unfold slot_base, OBJ_SIZE in Ho. lia.
Qed.

Lemma slot_range_disjoint : forall k1 k2 f1 sz1 f2 sz2,
    k1 <> k2 ->
    0 <= f1 -> f1 + sz1 <= OBJ_SIZE ->
    0 <= f2 -> f2 + sz2 <= OBJ_SIZE ->
    (slot_base k1 + f1) + sz1 <= slot_base k2 + f2
    \/ (slot_base k2 + f2) + sz2 <= slot_base k1 + f1.
Proof.
  intros k1 k2 f1 sz1 f2 sz2 Hne Hf1 Hhi1 Hf2 Hhi2.
  unfold slot_base, OBJ_SIZE in *.
  destruct (Z_lt_ge_dec k1 k2); [ left | right ]; lia.
Qed.

Lemma store_other_slot_preserves :
  forall m m' pool ch1 ch2 k1 k2 f1 f2 v,
    k1 <> k2 ->
    0 <= f1 -> f1 + size_chunk ch1 <= OBJ_SIZE ->
    0 <= f2 -> f2 + size_chunk ch2 <= OBJ_SIZE ->
    Mem.store ch1 m pool (slot_base k1 + f1) v = Some m' ->
    Mem.load ch2 m' pool (slot_base k2 + f2) =
    Mem.load ch2 m  pool (slot_base k2 + f2).
Proof.
  intros m m' pool ch1 ch2 k1 k2 f1 f2 v Hne Hf1 Hhi1 Hf2 Hhi2 Hst.
  eapply Mem.load_store_other; [ exact Hst | right ].
  destruct (slot_range_disjoint k1 k2 f1 (size_chunk ch1) f2 (size_chunk ch2)
              Hne Hf1 Hhi1 Hf2 Hhi2) as [H | H]; [ right; exact H | left; exact H ].
Qed.

Lemma store_same_slot_disjoint_field_preserves :
  forall m m' pool ch1 ch2 k f1 f2 v,
    f1 + size_chunk ch1 <= f2 \/ f2 + size_chunk ch2 <= f1 ->
    Mem.store ch1 m pool (slot_base k + f1) v = Some m' ->
    Mem.load ch2 m' pool (slot_base k + f2) =
    Mem.load ch2 m  pool (slot_base k + f2).
Proof.
  intros m m' pool ch1 ch2 k f1 f2 v Hdis Hst.
  eapply Mem.load_store_other; [ exact Hst | right ].
  destruct Hdis as [H | H]; [ right | left ]; lia.
Qed.

Lemma store_other_block_preserves :
  forall m m' ch1 ch2 b1 b2 ofs1 ofs2 v,
    b2 <> b1 ->
    Mem.store ch1 m b1 ofs1 v = Some m' ->
    Mem.load ch2 m' b2 ofs2 = Mem.load ch2 m b2 ofs2.
Proof.
  intros m m' ch1 ch2 b1 b2 ofs1 ofs2 v Hne Hst.
  eapply Mem.load_store_other; [ exact Hst | left; exact Hne ].
Qed.

Lemma store_other_global_symbol_preserves :
  forall {F V : Type} (ge : Genv.t F V) m m' ch1 ch2 g1 g2 b1 b2 ofs1 ofs2 v,
    g1 <> g2 ->
    Genv.find_symbol ge g1 = Some b1 ->
    Genv.find_symbol ge g2 = Some b2 ->
    Mem.store ch1 m b1 ofs1 v = Some m' ->
    Mem.load ch2 m' b2 ofs2 = Mem.load ch2 m b2 ofs2.
Proof.
  intros F V ge m m' ch1 ch2 g1 g2 b1 b2 ofs1 ofs2 v Hne Hs1 Hs2 Hst.
  eapply store_other_block_preserves; [ | exact Hst ].
  intro E; subst b2.
  eapply Genv.global_addresses_distinct; [ exact Hne | exact Hs1 | exact Hs2 | reflexivity ].
Qed.

Lemma free_list_load_back : forall l m m',
    Mem.free_list m l = Some m' ->
    forall ch b ofs v,
      Mem.load ch m' b ofs = Some v ->
      Mem.load ch m  b ofs = Some v.
Proof.
  induction l as [ | [[b0 lo] hi] l IH ]; intros m m' Hfl ch b ofs v Hld.
  - cbn in Hfl. inv Hfl. exact Hld.
  - cbn in Hfl. destruct (Mem.free m b0 lo hi) as [m1|] eqn:Ef; [ | discriminate ].
    eapply Mem.load_free_2; [ exact Ef | eapply IH; [ exact Hfl | exact Hld ] ].
Qed.

Lemma free_list_valid_mono : forall l m m',
    Mem.free_list m l = Some m' ->
    forall b, Mem.valid_block m b -> Mem.valid_block m' b.
Proof.
  induction l as [ | [[b0 lo] hi] l IH ]; intros m m' Hfl b Hv.
  - cbn in Hfl. inv Hfl. exact Hv.
  - cbn in Hfl. destruct (Mem.free m b0 lo hi) as [m1|] eqn:Ef; [ | discriminate ].
    eapply IH; [ exact Hfl | eapply Mem.valid_block_free_1; eauto ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Concrete JRB Area 1 CompCert Memory-Isolation Invariant.             *)
(* ----------------------------------------------------------------------- *)

Section JRBMemIsolation.
  (* Fixed global blocks for a JRB Area 1 execution *)
  Variable bm         : block.  (* gMarioStates[0] *)
  Variable pool       : block.  (* gObjectPool[240] *)
  Variable bplat      : block.  (* gMarioPlatform *)
  Variable bshell_bhv : block.  (* bhvKoopaShellUnderwater *)
  Variable bstar_bhv  : block.  (* bhvStarSpawnCoordinates *)

  (* Pairwise distinctness of the global blocks (discharged by
     Genv.global_addresses_distinct on the linked program). *)
  Hypothesis Hbm_pool   : bm <> pool.
  Hypothesis Hbm_plat   : bm <> bplat.
  Hypothesis Hpool_plat : pool <> bplat.

  (* Distinguished gObjectPool slot indices in JRB Area 1 *)
  Variable k_shell : Z.         (* unique macro_koopa_shell_underwater *)
  Variable k_unagi : Z.         (* Act 3-6 bhvUnagi with BPARAM1(2)|BPARAM2(2) *)
  Variable k_star  : Z.         (* Star 3 bhvStarSpawnCoordinates *)

  Hypothesis Hvs_shell : valid_slot k_shell.
  Hypothesis Hvs_unagi : valid_slot k_unagi.
  Hypothesis Hvs_star  : valid_slot k_star.

  Hypothesis Hks_star  : k_shell <> k_star.
  Hypothesis Hks_unagi : k_shell <> k_unagi.
  Hypothesis Hku_star  : k_unagi <> k_star.

  (* ---- Atomic load-conditional rows ---- *)

  (* J1: m->heldObj, if a pointer, points exclusively to gObjectPool[k_shell]. *)
  Definition heldObj_pinned (m : mem) : Prop :=
    forall b o,
      Mem.load Mptr m bm MS_HELD_OFF = Some (Vptr b o) ->
      b = pool /\ Ptrofs.unsigned o = slot_base k_shell.

  (* J2: Whenever Mario is holding k_shell, that slot is active, HELD_HELD,
     intangible (-1), and still bhvKoopaShellUnderwater — blocking self-deletion,
     OBJ_LIST_UNIMPORTANT eviction, and dry-land ACT_PICKING_UP. *)
  Definition shell_slot_live_when_held (m : mem) : Prop :=
    Mem.load Mptr m bm MS_HELD_OFF = Some (slot_ptr pool k_shell) ->
    (forall b o,
        Mem.load Mptr m pool (slot_base k_shell + O_BHV) = Some (Vptr b o) ->
        b = bshell_bhv /\ o = Ptrofs.zero)
    /\ (forall f,
        Mem.load Mint16signed m pool (slot_base k_shell + O_ACTIVE_FLAGS) = Some (Vint f) ->
        Int.and f (Int.repr ACTIVE_BIT_Z) = Int.repr ACTIVE_BIT_Z)
    /\ (forall hs,
        Mem.load Mint32 m pool (slot_base k_shell + O_HELD_STATE) = Some (Vint hs) ->
        hs = Int.repr HELD_HELD_Z)
    /\ (forall it,
        Mem.load Mint32 m pool (slot_base k_shell + O_INTANGIBLE) = Some (Vint it) ->
        it = Int.repr (-1)).

  (* J3: m->riddenObj never holds a pointer (0 INTERACT_KOOPA_SHELL in JRB A1). *)
  Definition riddenObj_null (m : mem) : Prop :=
    forall b o, Mem.load Mptr m bm MS_RIDDEN_OFF = Some (Vptr b o) -> False.

  (* J4: Act 3-6 Unagi's oAnimState stays 0 (blocks unagi.inc.c:187 Star 3 spawn). *)
  Definition unagi_anim_zero (m : mem) : Prop :=
    forall v,
      Mem.load Mint32 m pool (slot_base k_unagi + O_ANIM_STATE) = Some (Vint v) ->
      v = Int.zero.

  (* J5a: gMarioPlatform == NULL on JRB Area 1 entry (JP spawning displacement). *)
  Definition gMarioPlatform_null (m : mem) : Prop :=
    forall b o, Mem.load Mptr m bplat 0 = Some (Vptr b o) -> False.

  (* J5b: Run-time gMarioPlatform isolation (never points to MarioState block bm;
     apply_mario_platform_displacement only writes gMarioObject->oPos, never
     platform->oPos). *)
  Definition gMarioPlatform_not_bm (m : mem) : Prop :=
    forall b o, Mem.load Mptr m bplat 0 = Some (Vptr b o) -> b <> bm.

  (* J6: Post-spawn Star 3 position & behavior lock (when oAction == 3). *)
  Definition star3_pos_locked (m : mem) : Prop :=
    (forall b o,
        Mem.load Mptr m pool (slot_base k_star + O_BHV) = Some (Vptr b o) ->
        b = bstar_bhv /\ o = Ptrofs.zero)
    /\ (forall fx,
        Mem.load Mfloat32 m pool (slot_base k_star + O_POSX) = Some (Vsingle fx) ->
        fx = STAR3_X_F32)
    /\ (forall fy,
        Mem.load Mfloat32 m pool (slot_base k_star + O_POSY) = Some (Vsingle fy) ->
        fy = STAR3_Y_F32)
    /\ (forall fz,
        Mem.load Mfloat32 m pool (slot_base k_star + O_POSZ) = Some (Vsingle fz) ->
        fz = STAR3_Z_F32).

  (* Combined JRB Area 1 memory-isolation invariant (carried alongside MWF_real). *)
  Definition JRB_MemInv (m : mem) : Prop :=
    (* J0: positive validity of watched blocks *)
    (Mem.valid_block m bm /\ Mem.valid_block m pool /\ Mem.valid_block m bplat)
    (* J1 *) /\ heldObj_pinned m
    (* J2 *) /\ shell_slot_live_when_held m
    (* J3 *) /\ riddenObj_null m
    (* J4 *) /\ unagi_anim_zero m
    (* J5b *) /\ gMarioPlatform_not_bm m
    (* J6 *) /\ star3_pos_locked m.

  (* --------------------------------------------------------------------- *)
  (* 4. Immediate Anti-Aliasing & Guard Corollaries.                       *)
  (* --------------------------------------------------------------------- *)

  (* Corollary 1: m->heldObj can NEVER alias gObjectPool[k_star]. *)
  Theorem heldObj_never_aliases_star : forall m b o,
      JRB_MemInv m ->
      Mem.load Mptr m bm MS_HELD_OFF = Some (Vptr b o) ->
      Vptr b o <> slot_ptr pool k_star.
  Proof.
    intros m b o (_ & H1 & _) Hld Heq.
    destruct (H1 b o Hld) as [Hb Ho].
    unfold slot_ptr in Heq. injection Heq as Hb' Ho'.
    subst b o.
    rewrite Ptrofs.unsigned_repr in Ho by (apply slot_base_in_ptrofs; exact Hvs_star).
    unfold slot_base, OBJ_SIZE in Ho. lia.
  Qed.

  (* Corollary 2: m->heldObj can NEVER alias gObjectPool[k_unagi]. *)
  Theorem heldObj_never_aliases_unagi : forall m b o,
      JRB_MemInv m ->
      Mem.load Mptr m bm MS_HELD_OFF = Some (Vptr b o) ->
      Vptr b o <> slot_ptr pool k_unagi.
  Proof.
    intros m b o (_ & H1 & _) Hld Heq.
    destruct (H1 b o Hld) as [Hb Ho].
    unfold slot_ptr in Heq. injection Heq as Hb' Ho'.
    subst b o.
    rewrite Ptrofs.unsigned_repr in Ho by (apply slot_base_in_ptrofs; exact Hvs_unagi).
    unfold slot_base, OBJ_SIZE in Ho. lia.
  Qed.

  (* Corollary 3: Act 3-6 Unagi tail check (o->parentObj->oAnimState != 0)
     always evaluates to false (0), blocking bay Star 3 spawn. *)
  Theorem unagi_tail_guard_closed : forall m v,
      JRB_MemInv m ->
      Mem.load Mint32 m pool (slot_base k_unagi + O_ANIM_STATE) = Some (Vint v) ->
      Int.eq v Int.zero = true.
  Proof.
    intros m v (_ & _ & _ & _ & H4 & _) Hld.
    rewrite (H4 v Hld). apply Int.eq_true.
  Qed.

  (* Corollary 4: Entry-time gMarioPlatform == NULL implies J5b. *)
  Lemma entry_platform_null_implies_not_bm : forall m,
      gMarioPlatform_null m -> gMarioPlatform_not_bm m.
  Proof.
    intros m Hnull b o Hld. exfalso. exact (Hnull b o Hld).
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 5. Generic Watched-Cell Transfer Core (MWFReal.v idiom).              *)
  (* --------------------------------------------------------------------- *)

  Definition jrb_watched_cell (b : block) (ofs sz : Z) : Prop :=
    (b = bm /\ ((MS_HELD_OFF <= ofs /\ ofs + sz <= MS_HELD_OFF + 4)
                \/ (MS_RIDDEN_OFF <= ofs /\ ofs + sz <= MS_RIDDEN_OFF + 4)))
    \/ (b = pool /\
          ((slot_base k_shell + O_BHV <= ofs /\ ofs + sz <= slot_base k_shell + O_BHV + 4)
           \/ (slot_base k_shell + O_ACTIVE_FLAGS <= ofs /\ ofs + sz <= slot_base k_shell + O_ACTIVE_FLAGS + 2)
           \/ (slot_base k_shell + O_HELD_STATE <= ofs /\ ofs + sz <= slot_base k_shell + O_HELD_STATE + 4)
           \/ (slot_base k_shell + O_INTANGIBLE <= ofs /\ ofs + sz <= slot_base k_shell + O_INTANGIBLE + 4)
           \/ (slot_base k_unagi + O_ANIM_STATE <= ofs /\ ofs + sz <= slot_base k_unagi + O_ANIM_STATE + 4)
           \/ (slot_base k_star + O_BHV <= ofs /\ ofs + sz <= slot_base k_star + O_BHV + 4)
           \/ (slot_base k_star + O_POSX <= ofs /\ ofs + sz <= slot_base k_star + O_POSX + 4)
           \/ (slot_base k_star + O_POSY <= ofs /\ ofs + sz <= slot_base k_star + O_POSY + 4)
           \/ (slot_base k_star + O_POSZ <= ofs /\ ofs + sz <= slot_base k_star + O_POSZ + 4)))
    \/ (b = bplat /\ 0 <= ofs /\ ofs + sz <= 4).

  (* Every watched cell lies in a valid block under JRB_MemInv. *)
  Lemma jrb_watched_valid : forall m b ofs sz,
      JRB_MemInv m -> jrb_watched_cell b ofs sz -> Mem.valid_block m b.
  Proof.
    intros m b ofs sz ((Vbm & Vpool & Vplat) & _) Hw.
    destruct Hw as [[-> _] | [[-> _] | [-> _]]]; assumption.
  Qed.

  (* Core backward-load transfer: if validity is monotone and every watched
     load in m' was already present in m, then JRB_MemInv m -> JRB_MemInv m'. *)
  Lemma JRB_MemInv_transfer : forall m m',
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      (forall ch b ofs v,
          jrb_watched_cell b ofs (size_chunk ch) ->
          Mem.load ch m' b ofs = Some v ->
          Mem.load ch m  b ofs = Some v) ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' Hval Htr ((Vbm & Vpool & Vplat) & J1 & J2 & J3 & J4 & J5 & J6).
    destruct J6 as (J6bhv & J6x & J6y & J6z).
    assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
    split; [ exact (conj (Hval _ Vbm) (conj (Hval _ Vpool) (Hval _ Vplat))) | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - (* J1 *)
      intros b o Hld. apply J1.
      apply Htr; [ | exact Hld ].
      left; split; [ reflexivity | left; lia ].
    - (* J2 *)
      intros Hheld'.
      assert (Hheld : Mem.load Mptr m bm MS_HELD_OFF = Some (slot_ptr pool k_shell)).
      { apply Htr; [ | exact Hheld' ]. left; split; [ reflexivity | left; lia ]. }
      destruct (J2 Hheld) as (Hb & Hf & Hhs & Hit).
      split; [ | split; [ | split ]].
      + intros b o Hld. apply Hb. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | left; lia ].
      + intros f Hld. apply Hf. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | right; left; change (size_chunk Mint16signed) with 2; lia ].
      + intros hs Hld. apply Hhs. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | right; right; left; change (size_chunk Mint32) with 4; lia ].
      + intros it Hld. apply Hit. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | do 3 right; left; change (size_chunk Mint32) with 4; lia ].
    - (* J3 *)
      intros b o Hld. eapply J3.
      apply Htr; [ | exact Hld ].
      left; split; [ reflexivity | right; lia ].
    - (* J4 *)
      intros v Hld. apply J4.
      apply Htr; [ | exact Hld ].
      right; left; split; [ reflexivity | do 4 right; left; change (size_chunk Mint32) with 4; lia ].
    - (* J5b *)
      intros b o Hld. eapply J5.
      apply Htr; [ | exact Hld ].
      right; right; split; [ reflexivity | lia ].
    - (* J6 *)
      split; [ | split; [ | split ]].
      + intros b o Hld. apply J6bhv. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | do 5 right; left; lia ].
      + intros fx Hld. apply J6x. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | do 6 right; left; change (size_chunk Mfloat32) with 4; lia ].
      + intros fy Hld. apply J6y. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | do 7 right; left; change (size_chunk Mfloat32) with 4; lia ].
      + intros fz Hld. apply J6z. apply Htr; [ | exact Hld ].
        right; left; split; [ reflexivity | do 8 right; change (size_chunk Mfloat32) with 4; lia ].
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 6. Preservation Under Memory Operations (Alloc, Free, Unchanged_on,   *)
  (*    Other-Block Stores, Mario-Window Stores, Held-Slot Transitions,    *)
  (*    Other-Slot Stores, Unagi Non-Anim Stores, Star oAction==3 Writes,  *)
  (*    and mario_drop_held_object / mario_throw_held_object).             *)
  (* --------------------------------------------------------------------- *)

  Lemma jrb_mem_alloc_preserves : forall m lo hi m' b,
      Mem.alloc m lo hi = (m', b) ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m lo hi m' b Ha HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.valid_block_alloc; eauto.
    - intros ch bb ofs v Hw Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_alloc_unchanged; [ exact Ha | exact (jrb_watched_valid m bb ofs _ HM Hw) ].
  Qed.

  Lemma jrb_mem_free_list_preserves : forall l m m',
      Mem.free_list m l = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros l m m' Hfl HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply free_list_valid_mono; eauto.
    - intros ch bb ofs v _ Hld. eapply free_list_load_back; eauto.
  Qed.

  Lemma jrb_mem_unchanged_on_preserves : forall (P : block -> Z -> Prop) m m',
      Mem.unchanged_on P m m' ->
      (forall b ofs sz i, jrb_watched_cell b ofs sz -> ofs <= i < ofs + sz -> P b i) ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros P m m' Hunch HP HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros b Hv. eapply Mem.valid_block_unchanged_on; eauto.
    - intros ch b ofs v Hw Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1;
        [ exact Hunch
        | exact (jrb_watched_valid m b ofs _ HM Hw)
        | intros i Hi; exact (HP b ofs (size_chunk ch) i Hw Hi) ].
  Qed.

  (* Store to any block outside {bm, pool, bplat} (e.g., locals, gSaveBuffer,
     gCamera, sSurfacePool, gGlobalTimer, gControllers) preserves JRB_MemInv. *)
  Lemma jrb_mem_store_other_block_preserves : forall m m' ch b ofs v,
      b <> bm -> b <> pool -> b <> bplat ->
      Mem.store ch m b ofs v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch b ofs v H1 H2 H3 Hst HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hw as [[-> _] | [[-> _] | [-> _]]]; congruence.
  Qed.

  (* Store to any MarioState field disjoint from heldObj [124,128) and
     riddenObj [132,136) preserves JRB_MemInv. *)
  Lemma jrb_mem_store_mario_window_preserves : forall m m' ch ofs v,
      (ofs + size_chunk ch <= MS_HELD_OFF \/ MS_HELD_OFF + 4 <= ofs) ->
      (ofs + size_chunk ch <= MS_RIDDEN_OFF \/ MS_RIDDEN_OFF + 4 <= ofs) ->
      Mem.store ch m bm ofs v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch ofs v Hdh Hdr Hst HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | ].
      destruct Hw as [[-> Hrng] | [[-> _] | [-> _]]].
      + right. destruct Hrng; lia.
      + left. exact (not_eq_sym Hbm_pool).
      + left. exact (not_eq_sym Hbm_plat).
  Qed.

  (* Clearing m->heldObj := NULL (mario_drop_held_object, mario_throw_held_object,
     act_water_shell_swimming timer==240, check_common_submerged_cancels,
     init_mario) preserves JRB_MemInv. *)
  Lemma jrb_mem_clear_heldObj_preserves : forall m m',
      Mem.store Mptr m bm MS_HELD_OFF Vnullptr = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' Hst ((Vbm & Vpool & Vplat) & J1 & J2 & J3 & J4 & J5 & (J6bhv & J6x & J6y & J6z)).
    assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
    split; [ split; [ eapply Mem.store_valid_block_1; eauto
                    | split; eapply Mem.store_valid_block_1; eauto ] | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - (* J1: loading Mptr at MS_HELD_OFF returns Vnullptr, never a Vptr *)
      intros b o Hld.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      rewrite jrb_mptr_eq_m32, jrb_vnullptr_eq_zero in Hld.
      cbn in Hld. discriminate Hld.
    - (* J2: premise m->heldObj = slot_ptr is refuted *)
      intros Hld.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      rewrite jrb_mptr_eq_m32, jrb_vnullptr_eq_zero in Hld.
      cbn in Hld. unfold slot_ptr in Hld. discriminate Hld.
    - (* J3: [124,128) disjoint from [132,136) *)
      intros b o Hld. eapply J3.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; right; unfold MS_HELD_OFF, MS_RIDDEN_OFF; lia ].
    - (* J4: pool <> bm *)
      intros v Hld. apply J4. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_pool) ].
    - (* J5b: bplat <> bm *)
      intros b o Hld. eapply J5. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_plat) ].
    - (* J6: pool <> bm *)
      unfold star3_pos_locked; split; [ | split; [ | split ]];
        [ intros ? ? Hld; apply J6bhv | intros ? Hld; apply J6x
        | intros ? Hld; apply J6y | intros ? Hld; apply J6z ];
        (rewrite <- Hld; symmetry;
         eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_pool) ]).
  Qed.

  (* Storing to any gObjectPool slot k outside {k_shell, k_unagi, k_star}
     preserves JRB_MemInv unconditionally. *)
  Lemma jrb_mem_store_other_slot_preserves : forall m m' ch k f v,
      k <> k_shell -> k <> k_unagi -> k <> k_star ->
      0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
      Mem.store ch m pool (slot_base k + f) v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch k f v Hns Hnu Hnst Hf Hhi Hst HM.
    assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      destruct Hw as [[-> _] | [[-> Hrng] | [-> _]]].
      + eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
      + eapply Mem.load_store_other; [ exact Hst | right ].
        destruct Hrng as [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]; destruct H.
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_ACTIVE_FLAGS in *.
          destruct (Z_lt_ge_dec k k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_HELD_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_INTANGIBLE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_ANIM_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_unagi); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSX, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSY, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSZ, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k k_star); [ right; lia | left; lia ].
      + eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ].
  Qed.

  (* Storing to any field of gObjectPool[k_shell] disjoint from
     {O_BHV, O_ACTIVE_FLAGS, O_HELD_STATE, O_INTANGIBLE} — in particular
     oPosX/Y/Z (160..172) and oMoveAngleYaw (208) during drop/throw —
     preserves JRB_MemInv (and specifically star3_pos_locked & unagi_anim_zero). *)
  Lemma jrb_mem_store_shell_pos_preserves : forall m m' ch f v,
      0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
      (f + size_chunk ch <= O_BHV \/ O_BHV + 4 <= f) ->
      (f + size_chunk ch <= O_ACTIVE_FLAGS \/ O_ACTIVE_FLAGS + 2 <= f) ->
      (f + size_chunk ch <= O_HELD_STATE \/ O_HELD_STATE + 4 <= f) ->
      (f + size_chunk ch <= O_INTANGIBLE \/ O_INTANGIBLE + 4 <= f) ->
      Mem.store ch m pool (slot_base k_shell + f) v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch f v Hf Hhi Dbhv Dact Dhs Dint Hst HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      destruct Hw as [[-> _] | [[-> Hrng] | [-> _]]].
      + eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
      + eapply Mem.load_store_other; [ exact Hst | right ].
        destruct Hrng as [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]; destruct H.
        * lia.
        * lia.
        * lia.
        * lia.
        * unfold slot_base, OBJ_SIZE, O_ANIM_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_shell k_unagi); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k_shell k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSX, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_shell k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSY, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_shell k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSZ, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_shell k_star); [ right; lia | left; lia ].
      + eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ].
  Qed.

  (* ANTI-ALIASING PAYOFF THEOREM:
     Executing the full sequence of memory stores of mario_drop_held_object
     (interaction.c:306-312) or mario_throw_held_object (interaction.c:324-330)
     through whatever pointer (b_h, o_h) is loaded from m->heldObj:
       (1) obj_set_held_state -> oHeldState := HELD_DROPPED / HELD_THROWN
       (2) heldObj->oPosX := x
       (3) heldObj->oPosY := y
       (4) heldObj->oPosZ := z
       (5) heldObj->oMoveAngleYaw := yaw   (offset RAW_OFF + 4*18 = 208)
       (6) m->heldObj := NULL
     preserves Star 3's exact position (J6), Unagi's oAnimState == 0 (J4),
     and the entire JRB_MemInv invariant! *)
  Theorem drop_or_throw_heldObj_preserves_star3_and_unagi :
    forall m m1 m2 m3 m4 m5 m6 b_h o_h hs vx vy vz vyaw,
      JRB_MemInv m ->
      Mem.load Mptr m bm MS_HELD_OFF = Some (Vptr b_h o_h) ->
      Mem.store Mint32   m  b_h (Ptrofs.unsigned o_h + O_HELD_STATE) hs   = Some m1 ->
      Mem.store Mfloat32 m1 b_h (Ptrofs.unsigned o_h + O_POSX)       vx   = Some m2 ->
      Mem.store Mfloat32 m2 b_h (Ptrofs.unsigned o_h + O_POSY)       vy   = Some m3 ->
      Mem.store Mfloat32 m3 b_h (Ptrofs.unsigned o_h + O_POSZ)       vz   = Some m4 ->
      Mem.store Mint32   m4 b_h (Ptrofs.unsigned o_h + (OBJ_RAW_OFF + 4 * 18)) vyaw = Some m5 ->
      Mem.store Mptr     m5 bm  MS_HELD_OFF Vnullptr                      = Some m6 ->
      JRB_MemInv m6 /\ star3_pos_locked m6 /\ unagi_anim_zero m6.
  Proof.
    intros m m1 m2 m3 m4 m5 m6 b_h o_h hs vx vy vz vyaw HM Hld S1 S2 S3 S4 S5 S6.
    pose proof HM as ((Vbm & Vpool & Vplat) & J1 & _ & J3 & J4 & J5 & (J6bhv & J6x & J6y & J6z)).
    destruct (J1 b_h o_h Hld) as [Eb Eo]. subst b_h.
    rewrite Eo in S1, S2, S3, S4, S5.
    (* Helper: any store into k_shell preserves loads at k_star, k_unagi, bm, bplat *)
    assert (Hstar_keep : forall ma mb ch f vv,
               0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
               Mem.store ch ma pool (slot_base k_shell + f) vv = Some mb ->
               star3_pos_locked ma -> star3_pos_locked mb).
    { intros ma mb ch f vv Hf Hhi Hst (B & X & Y & Zz).
      unfold star3_pos_locked; split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply B | intros ? Hl; apply X
        | intros ? Hl; apply Y | intros ? Hl; apply Zz ];
        rewrite <- Hl; symmetry;
        eapply store_other_slot_preserves; try exact Hst; try exact Hks_star;
        try assumption;
        unfold O_BHV, O_POSX, O_POSY, O_POSZ, OBJ_RAW_OFF, OBJ_SIZE;
        rewrite ?jrb_mptr_eq_m32; cbn [size_chunk]; lia. }
    assert (Hunagi_keep : forall ma mb ch f vv,
               0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
               Mem.store ch ma pool (slot_base k_shell + f) vv = Some mb ->
               unagi_anim_zero ma -> unagi_anim_zero mb).
    { intros ma mb ch f vv Hf Hhi Hst Hu v Hl.
      apply Hu. rewrite <- Hl. symmetry.
      eapply store_other_slot_preserves; try exact Hst; try exact Hks_unagi;
        try assumption;
        unfold O_ANIM_STATE, OBJ_RAW_OFF, OBJ_SIZE; cbn [size_chunk]; lia. }
    assert (Hrid_keep : forall ma mb ch f vv,
               Mem.store ch ma pool f vv = Some mb ->
               riddenObj_null ma -> riddenObj_null mb).
    { intros ma mb ch f vv Hst Hr b o Hl. eapply Hr.
      rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ]. }
    assert (Hplat_keep : forall ma mb ch f vv,
               Mem.store ch ma pool f vv = Some mb ->
               gMarioPlatform_not_bm ma -> gMarioPlatform_not_bm mb).
    { intros ma mb ch f vv Hst Hp b o Hl. eapply Hp.
      rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ]. }
    (* Propagate through S1..S5 on slot k_shell *)
    assert (Hs5 : star3_pos_locked m5).
    { eapply Hstar_keep; [ | | exact S5 | ]; [ unfold OBJ_RAW_OFF; lia | unfold OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hstar_keep; [ | | exact S4 | ]; [ unfold O_POSZ, OBJ_RAW_OFF; lia | unfold O_POSZ, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hstar_keep; [ | | exact S3 | ]; [ unfold O_POSY, OBJ_RAW_OFF; lia | unfold O_POSY, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hstar_keep; [ | | exact S2 | ]; [ unfold O_POSX, OBJ_RAW_OFF; lia | unfold O_POSX, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hstar_keep; [ | | exact S1 | ]; [ unfold O_HELD_STATE, OBJ_RAW_OFF; lia | unfold O_HELD_STATE, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      exact (conj J6bhv (conj J6x (conj J6y J6z))). }
    assert (Hu5 : unagi_anim_zero m5).
    { eapply Hunagi_keep; [ | | exact S5 | ]; [ unfold OBJ_RAW_OFF; lia | unfold OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hunagi_keep; [ | | exact S4 | ]; [ unfold O_POSZ, OBJ_RAW_OFF; lia | unfold O_POSZ, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hunagi_keep; [ | | exact S3 | ]; [ unfold O_POSY, OBJ_RAW_OFF; lia | unfold O_POSY, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hunagi_keep; [ | | exact S2 | ]; [ unfold O_POSX, OBJ_RAW_OFF; lia | unfold O_POSX, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      eapply Hunagi_keep; [ | | exact S1 | ]; [ unfold O_HELD_STATE, OBJ_RAW_OFF; lia | unfold O_HELD_STATE, OBJ_RAW_OFF, OBJ_SIZE; cbn; lia | ].
      exact J4. }
    assert (Hr5 : riddenObj_null m5)
      by (eapply Hrid_keep; [ exact S5 | eapply Hrid_keep; [ exact S4 | eapply Hrid_keep; [ exact S3 | eapply Hrid_keep; [ exact S2 | eapply Hrid_keep; [ exact S1 | exact J3 ]]]]]).
    assert (Hp5 : gMarioPlatform_not_bm m5)
      by (eapply Hplat_keep; [ exact S5 | eapply Hplat_keep; [ exact S4 | eapply Hplat_keep; [ exact S3 | eapply Hplat_keep; [ exact S2 | eapply Hplat_keep; [ exact S1 | exact J5 ]]]]]).
    assert (Hv5 : Mem.valid_block m5 bm /\ Mem.valid_block m5 pool /\ Mem.valid_block m5 bplat).
    { repeat split; (eapply Mem.store_valid_block_1; [ exact S5 | eapply Mem.store_valid_block_1; [ exact S4 | eapply Mem.store_valid_block_1; [ exact S3 | eapply Mem.store_valid_block_1; [ exact S2 | eapply Mem.store_valid_block_1; [ exact S1 | assumption ]]]]]). }
    (* Step S6 clears m->heldObj := Vnullptr, re-establishing J1 and J2 *)
    assert (HM6 : JRB_MemInv m6).
    { destruct Hv5 as (Vbm5 & Vpool5 & Vplat5).
      destruct Hs5 as (B5 & X5 & Y5 & Z5).
      assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
      split; [ split; [ eapply Mem.store_valid_block_1; eauto
                      | split; eapply Mem.store_valid_block_1; eauto ] | ].
      split; [ | split; [ | split; [ | split; [ | split ]]]].
      - intros b o Hl. rewrite (Mem.load_store_same _ _ _ _ _ _ S6) in Hl.
        rewrite jrb_mptr_eq_m32, jrb_vnullptr_eq_zero in Hl. cbn in Hl. discriminate Hl.
      - intros Hl. rewrite (Mem.load_store_same _ _ _ _ _ _ S6) in Hl.
        rewrite jrb_mptr_eq_m32, jrb_vnullptr_eq_zero in Hl. cbn in Hl.
        unfold slot_ptr in Hl. discriminate Hl.
      - intros b o Hl. eapply Hr5. rewrite <- Hl. symmetry.
        eapply Mem.load_store_other; [ exact S6 | right; right; unfold MS_HELD_OFF, MS_RIDDEN_OFF; lia ].
      - intros v Hl. apply Hu5. rewrite <- Hl. symmetry.
        eapply Mem.load_store_other; [ exact S6 | left; exact (not_eq_sym Hbm_pool) ].
      - intros b o Hl. eapply Hp5. rewrite <- Hl. symmetry.
        eapply Mem.load_store_other; [ exact S6 | left; exact (not_eq_sym Hbm_plat) ].
      - unfold star3_pos_locked; split; [ | split; [ | split ]];
          [ intros ? ? Hl; apply B5 | intros ? Hl; apply X5
          | intros ? Hl; apply Y5 | intros ? Hl; apply Z5 ];
          (rewrite <- Hl; symmetry;
           eapply Mem.load_store_other; [ exact S6 | left; exact (not_eq_sym Hbm_pool) ]). }
    destruct HM6 as (A & B & C & D & E & F & G).
    exact (conj (conj A (conj B (conj C (conj D (conj E (conj F G)))))) (conj G E)).
  Qed.

  (* Storing to any field of gObjectPool[k_unagi] disjoint from O_ANIM_STATE
     (e.g. oPosX/Y/Z, oAction, oFaceAnglePitch/Yaw/Roll, oForwardVel,
     oUnagiUnkF4..1B2) preserves JRB_MemInv. *)
  Lemma jrb_mem_store_unagi_other_field_preserves : forall m m' ch f v,
      0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
      (f + size_chunk ch <= O_ANIM_STATE \/ O_ANIM_STATE + 4 <= f) ->
      Mem.store ch m pool (slot_base k_unagi + f) v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch f v Hf Hhi Danim Hst HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      destruct Hw as [[-> _] | [[-> Hrng] | [-> _]]].
      + eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
      + eapply Mem.load_store_other; [ exact Hst | right ].
        destruct Hrng as [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]; destruct H.
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k_unagi k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_ACTIVE_FLAGS in *.
          destruct (Z_lt_ge_dec k_unagi k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_HELD_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_unagi k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_INTANGIBLE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_unagi k_shell); [ right; lia | left; lia ].
        * lia.
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k_unagi k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSX, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_unagi k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSY, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_unagi k_star); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_POSZ, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_unagi k_star); [ right; lia | left; lia ].
      + eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ].
  Qed.

  (* Storing 0 to gObjectPool[k_unagi].oAnimState (unagi.inc.c:190) preserves JRB_MemInv. *)
  Lemma jrb_mem_store_unagi_anim_zero_preserves : forall m m',
      Mem.store Mint32 m pool (slot_base k_unagi + O_ANIM_STATE) (Vint Int.zero) = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' Hst ((Vbm & Vpool & Vplat) & J1 & J2 & J3 & J4 & J5 & (J6bhv & J6x & J6y & J6z)).
    assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
    split; [ split; [ eapply Mem.store_valid_block_1; eauto
                    | split; eapply Mem.store_valid_block_1; eauto ] | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - intros b o Hl. apply J1. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
    - intros Hld'.
      assert (Hld : Mem.load Mptr m bm MS_HELD_OFF = Some (slot_ptr pool k_shell)).
      { rewrite <- Hld'. symmetry. eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ]. }
      destruct (J2 Hld) as (Hb & Hf & Hhs & Hit).
      split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply Hb | intros ? Hl; apply Hf
        | intros ? Hl; apply Hhs | intros ? Hl; apply Hit ];
        rewrite <- Hl; symmetry;
        eapply store_other_slot_preserves; try exact Hst; try exact (not_eq_sym Hks_unagi);
        unfold O_ANIM_STATE, O_BHV, O_ACTIVE_FLAGS, O_HELD_STATE, O_INTANGIBLE, OBJ_RAW_OFF, OBJ_SIZE;
        rewrite ?jrb_mptr_eq_m32; cbn [size_chunk]; lia.
    - intros b o Hl. eapply J3. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
    - intros v Hl. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hl.
      cbn in Hl. injection Hl as <-. reflexivity.
    - intros b o Hl. eapply J5. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ].
    - unfold star3_pos_locked; split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply J6bhv | intros ? Hl; apply J6x
        | intros ? Hl; apply J6y | intros ? Hl; apply J6z ];
        rewrite <- Hl; symmetry;
        eapply store_other_slot_preserves; try exact Hst; try exact Hku_star;
        unfold O_ANIM_STATE, O_BHV, O_POSX, O_POSY, O_POSZ, OBJ_RAW_OFF, OBJ_SIZE;
        rewrite ?jrb_mptr_eq_m32; cbn [size_chunk]; lia.
  Qed.

  (* Storing to Star 3's oAction==3 mutable fields (oFaceAngleYaw = 196,
     oInteractStatus = 308, activeFlags = 116) preserves star3_pos_locked
     and the full JRB_MemInv! *)
  Lemma jrb_mem_store_star_action3_field_preserves : forall m m' ch f v,
      0 <= f -> f + size_chunk ch <= OBJ_SIZE ->
      (f + size_chunk ch <= O_BHV  \/ O_BHV  + 4 <= f) ->
      (f + size_chunk ch <= O_POSX \/ O_POSZ + 4 <= f) ->
      Mem.store ch m pool (slot_base k_star + f) v = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' ch f v Hf Hhi Dbhv Dpos Hst HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      destruct Hw as [[-> _] | [[-> Hrng] | [-> _]]].
      + eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_pool ].
      + eapply Mem.load_store_other; [ exact Hst | right ].
        destruct Hrng as [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]; destruct H.
        * unfold slot_base, OBJ_SIZE, O_BHV in *.
          destruct (Z_lt_ge_dec k_star k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_ACTIVE_FLAGS in *.
          destruct (Z_lt_ge_dec k_star k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_HELD_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_star k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_INTANGIBLE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_star k_shell); [ right; lia | left; lia ].
        * unfold slot_base, OBJ_SIZE, O_ANIM_STATE, OBJ_RAW_OFF in *.
          destruct (Z_lt_ge_dec k_star k_unagi); [ right; lia | left; lia ].
        * lia.
        * unfold O_POSX, O_POSY, O_POSZ, OBJ_RAW_OFF in *. lia.
        * unfold O_POSX, O_POSY, O_POSZ, OBJ_RAW_OFF in *. lia.
        * unfold O_POSX, O_POSY, O_POSZ, OBJ_RAW_OFF in *. lia.
      + eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hpool_plat) ].
  Qed.

  (* Updating gMarioPlatform := v (in update_mario_platform, platform_displacement.c:54)
     with any value not pointing to MarioState block bm preserves JRB_MemInv. *)
  Lemma jrb_mem_store_platform_preserves : forall m m' vv,
      (forall b o, vv = Vptr b o -> b <> bm) ->
      Mem.store Mptr m bplat 0 vv = Some m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' vv Hnbm Hst ((Vbm & Vpool & Vplat) & J1 & J2 & J3 & J4 & J5 & (J6bhv & J6x & J6y & J6z)).
    split; [ split; [ eapply Mem.store_valid_block_1; eauto
                    | split; eapply Mem.store_valid_block_1; eauto ] | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - intros b o Hl. apply J1. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_plat ].
    - intros Hld'.
      assert (Hld : Mem.load Mptr m bm MS_HELD_OFF = Some (slot_ptr pool k_shell)).
      { rewrite <- Hld'. symmetry. eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_plat ]. }
      destruct (J2 Hld) as (Hb & Hf & Hhs & Hit).
      split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply Hb | intros ? Hl; apply Hf
        | intros ? Hl; apply Hhs | intros ? Hl; apply Hit ];
        (rewrite <- Hl; symmetry;
         eapply Mem.load_store_other; [ exact Hst | left; exact Hpool_plat ]).
    - intros b o Hl. eapply J3. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbm_plat ].
    - intros v Hl. apply J4. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hpool_plat ].
    - intros b o Hl. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hl.
      destruct vv;
        try (rewrite jrb_mptr_eq_m32 in Hl; cbn in Hl; discriminate Hl).
      rewrite val_load_result_mptr_vptr in Hl.
      injection Hl as -> ->. exact (Hnbm _ _ eq_refl).
    - unfold star3_pos_locked; split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply J6bhv | intros ? Hl; apply J6x
        | intros ? Hl; apply J6y | intros ? Hl; apply J6z ];
        (rewrite <- Hl; symmetry;
         eapply Mem.load_store_other; [ exact Hst | left; exact Hpool_plat ]).
  Qed.

  (* Grabbing the unique underwater shell (mario_grab_used_object,
     interaction.c:288-293, followed by obj_set_held_state -> HELD_HELD and
     cur_obj_unrender_set_action_and_anim -> oIntangibleTimer = -1) preserves
     JRB_MemInv whenever the shell slot already carries bhvKoopaShellUnderwater,
     ACTIVE_FLAG_ACTIVE, HELD_HELD, and oIntangibleTimer = -1. *)
  Lemma jrb_mem_grab_shell_preserves : forall m m',
      Mem.store Mptr m bm MS_HELD_OFF (slot_ptr pool k_shell) = Some m' ->
      (forall b o, Mem.load Mptr m pool (slot_base k_shell + O_BHV) = Some (Vptr b o) ->
                   b = bshell_bhv /\ o = Ptrofs.zero) ->
      (forall f, Mem.load Mint16signed m pool (slot_base k_shell + O_ACTIVE_FLAGS) = Some (Vint f) ->
                 Int.and f (Int.repr ACTIVE_BIT_Z) = Int.repr ACTIVE_BIT_Z) ->
      (forall hs, Mem.load Mint32 m pool (slot_base k_shell + O_HELD_STATE) = Some (Vint hs) ->
                  hs = Int.repr HELD_HELD_Z) ->
      (forall it, Mem.load Mint32 m pool (slot_base k_shell + O_INTANGIBLE) = Some (Vint it) ->
                  it = Int.repr (-1)) ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros m m' Hst Hbhv Hact Hhs Hint ((Vbm & Vpool & Vplat) & _ & _ & J3 & J4 & J5 & (J6bhv & J6x & J6y & J6z)).
    assert (Hsz4 : size_chunk Mptr = 4) by (rewrite jrb_mptr_eq_m32; reflexivity).
    split; [ split; [ eapply Mem.store_valid_block_1; eauto
                    | split; eapply Mem.store_valid_block_1; eauto ] | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - intros b o Hl. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hl.
      unfold slot_ptr in Hl. rewrite val_load_result_mptr_vptr in Hl.
      injection Hl as <- <-. split; [ reflexivity | ].
      apply Ptrofs.unsigned_repr. apply slot_base_in_ptrofs; exact Hvs_shell.
    - intros _. split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply Hbhv | intros ? Hl; apply Hact
        | intros ? Hl; apply Hhs | intros ? Hl; apply Hint ];
        (rewrite <- Hl; symmetry;
         eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_pool) ]).
    - intros b o Hl. eapply J3. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; right; unfold MS_HELD_OFF, MS_RIDDEN_OFF; lia ].
    - intros v Hl. apply J4. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_pool) ].
    - intros b o Hl. eapply J5. rewrite <- Hl. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_plat) ].
    - unfold star3_pos_locked; split; [ | split; [ | split ]];
        [ intros ? ? Hl; apply J6bhv | intros ? Hl; apply J6x
        | intros ? Hl; apply J6y | intros ? Hl; apply J6z ];
        (rewrite <- Hl; symmetry;
         eapply Mem.load_store_other; [ exact Hst | left; exact (not_eq_sym Hbm_pool) ]).
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 7. Clight assign_loc wrappers & JRB Area 1 Entry Boot Satisfaction.   *)
  (* --------------------------------------------------------------------- *)

  Lemma assign_loc_valid_block :
    forall ce ty m b ofs bf v m' b0,
      assign_loc ce ty m b ofs bf v m' ->
      Mem.valid_block m b0 ->
      Mem.valid_block m' b0.
  Proof.
    intros ce ty m b ofs bf v m' b0 Ha Hv.
    inv Ha.
    - unfold Mem.storev in *. eapply Mem.store_valid_block_1; eauto.
    - eapply Mem.storebytes_valid_block_1; eauto.
    - match goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end.
      unfold Mem.storev in *. eapply Mem.store_valid_block_1; eauto.
  Qed.

  Lemma assign_loc_load_other_block :
    forall ce ty m b ofs bf v m' ch b' off,
      assign_loc ce ty m b ofs bf v m' ->
      b' <> b ->
      Mem.load ch m' b' off = Mem.load ch m b' off.
  Proof.
    intros ce ty m b ofs bf v m' ch b' off Ha Hne.
    inv Ha.
    - unfold Mem.storev in *. eapply Mem.load_store_other; eauto.
    - eapply Mem.load_storebytes_other; eauto.
    - match goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end.
      unfold Mem.storev in *. eapply Mem.load_store_other; eauto.
  Qed.

  (* Any Clight assign_loc to a block outside {bm, pool, bplat} preserves JRB_MemInv. *)
  Lemma jrb_mem_assign_loc_other_block_preserves :
    forall ce ty m b ofs bf v m',
      b <> bm -> b <> pool -> b <> bplat ->
      assign_loc ce ty m b ofs bf v m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros ce ty m b ofs bf v m' H1 H2 H3 Ha HM.
    apply (JRB_MemInv_transfer m m'); [ | | exact HM ].
    - intros bb Hv. eapply assign_loc_valid_block; eauto.
    - intros ch' bb ofs' vv Hw Hld.
      rewrite <- Hld. symmetry.
      eapply assign_loc_load_other_block; [ exact Ha | ].
      destruct Hw as [[-> _] | [[-> _] | [-> _]]]; congruence.
  Qed.

  (* Derived-separation Clight global write preservation: writing to any
     global symbol g distinct from {_gMarioStates, _gObjectPool, _gMarioPlatform}
     preserves JRB_MemInv automatically via Genv.global_addresses_distinct. *)
  Theorem jrb_mem_assign_loc_other_global_preserves :
    forall (F V : Type) (ge : Genv.t F V) ce g_mario g_pool g_plat g b ty ofs bf v m m',
      Genv.find_symbol ge g_mario = Some bm ->
      Genv.find_symbol ge g_pool  = Some pool ->
      Genv.find_symbol ge g_plat  = Some bplat ->
      Genv.find_symbol ge g       = Some b ->
      g <> g_mario -> g <> g_pool -> g <> g_plat ->
      assign_loc ce ty m b ofs bf v m' ->
      JRB_MemInv m -> JRB_MemInv m'.
  Proof.
    intros F V ge ce g_mario g_pool g_plat g b ty ofs bf v m m'
           Hm Hp Hpl Hg D1 D2 D3 Ha HM.
    eapply jrb_mem_assign_loc_other_block_preserves; [ | | | exact Ha | exact HM ].
    - eapply Genv.global_addresses_distinct; [ exact D1 | exact Hg | exact Hm ].
    - eapply Genv.global_addresses_distinct; [ exact D2 | exact Hg | exact Hp ].
    - eapply Genv.global_addresses_distinct; [ exact D3 | exact Hg | exact Hpl ].
  Qed.

  (* JRB Area 1 Entry Satisfaction:
     At JRB Area 1 boot (after init_mario sets heldObj = NULL, riddenObj = NULL;
     allocate_object zeroes Unagi's oAnimState = 0; entry gMarioPlatform = NULL
     — explicitly covering VERSION_JP's omission of clear_mario_platform() at
     object_list_processor.c:463), both JRB_MemInv and gMarioPlatform_null hold
     as soon as Star 3's slot is initialized at (-1800, -2500, -1700). *)
  Lemma jrb_mem_entry_sat : forall m,
      Mem.valid_block m bm ->
      Mem.valid_block m pool ->
      Mem.valid_block m bplat ->
      Mem.load Mptr m bm MS_HELD_OFF = Some Vnullptr ->
      Mem.load Mptr m bm MS_RIDDEN_OFF = Some Vnullptr ->
      Mem.load Mint32 m pool (slot_base k_unagi + O_ANIM_STATE) = Some (Vint Int.zero) ->
      Mem.load Mptr m bplat 0 = Some Vnullptr ->
      star3_pos_locked m ->
      JRB_MemInv m /\ gMarioPlatform_null m.
  Proof.
    intros m Vbm Vpool Vplat Hheld Hrid Hunagi Hplat Hstar.
    assert (Hpn : gMarioPlatform_null m).
    { intros b o Hl. rewrite Hplat in Hl.
      rewrite jrb_vnullptr_eq_zero in Hl. discriminate Hl. }
    split; [ | exact Hpn ].
    split; [ exact (conj Vbm (conj Vpool Vplat)) | ].
    split; [ | split; [ | split; [ | split; [ | split ]]]].
    - intros b o Hl. rewrite Hheld in Hl.
      rewrite jrb_vnullptr_eq_zero in Hl. discriminate Hl.
    - intros Hl. rewrite Hheld in Hl.
      rewrite jrb_vnullptr_eq_zero in Hl. unfold slot_ptr in Hl. discriminate Hl.
    - intros b o Hl. rewrite Hrid in Hl.
      rewrite jrb_vnullptr_eq_zero in Hl. discriminate Hl.
    - intros v Hl. rewrite Hunagi in Hl. injection Hl as <-. reflexivity.
    - exact (entry_platform_null_implies_not_bm m Hpn).
    - exact Hstar.
  Qed.

End JRBMemIsolation.

(* Derived global block separation helper for instantiating Section JRBMemIsolation
   from any CompCert Genv.t with distinct global identifiers for gMarioStates,
   gObjectPool, and gMarioPlatform. *)
Lemma jrb_global_blocks_distinct :
  forall (F V : Type) (ge : Genv.t F V) g_mario g_pool g_plat bm pool bplat,
    g_mario <> g_pool ->
    g_mario <> g_plat ->
    g_pool  <> g_plat ->
    Genv.find_symbol ge g_mario = Some bm ->
    Genv.find_symbol ge g_pool  = Some pool ->
    Genv.find_symbol ge g_plat  = Some bplat ->
    bm <> pool /\ bm <> bplat /\ pool <> bplat.
Proof.
  intros F V ge g_mario g_pool g_plat bm pool bplat D1 D2 D3 Fm Fp Fpl.
  split; [ eapply Genv.global_addresses_distinct; [ exact D1 | exact Fm | exact Fp ]
         | split; [ eapply Genv.global_addresses_distinct; [ exact D2 | exact Fm | exact Fpl ]
                  | eapply Genv.global_addresses_distinct; [ exact D3 | exact Fp | exact Fpl ] ] ].
Qed.
