(* ====================================================================== *)
(* MWF_real -- the CONCRETE run invariant (Unwired STAGING).               *)
(*                                                                         *)
(* The v2 grounded capstone carries an ABSTRACT MWF with ~12 stability     *)
(* hypotheses (projections, per-cell store stability, entry/free/umbi      *)
(* crossings). This file instantiates MWF concretely so those hypotheses   *)
(* become PROVED lemmas, leaving only block-distinctness side conditions   *)
(* + the init condition + the genuinely-residual external contract.        *)
(*                                                                         *)
(* DESIGN RULES (each learned from a satisfiability repair):               *)
(*  - every row is load-CONDITIONAL (premise = the load returns a          *)
(*    Vint/Vptr): positive "the load succeeds" rows are jointly            *)
(*    unsatisfiable with the engine's free leaf (free kills loads);        *)
(*  - EXCEPT R0, the validity rows, which are positive but MONOTONE-SAFE:  *)
(*    valid_block survives stores, alloc and even free (nextblock-based),  *)
(*    and unchanged_on implies nextblock growth. R0 is FORCED: without     *)
(*    it an adversary ALLOCATES the fixed controller block fresh with      *)
(*    corrupt content under Hmwf_umbi's unchanged_on premise (which        *)
(*    constrains only blocks valid in m);                                  *)
(*  - the store window (CensusV2.store_window_ok) already excludes         *)
(*    [2,4) input, [12,16) action, [136,140) marioObj and [148,160)        *)
(*    {statusForCamera,marioBodyState,controller} -- so censused window    *)
(*    stores cannot touch any bm cell a row reads.                         *)
(*                                                                         *)
(* WIRING (the promotion step): a third grounded capstone section in       *)
(* NoAImpliesNoFlyLinked instantiates MWF := MWF_real, consuming the       *)
(* lemmas below for its Hmwf_* hypotheses.                                 *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking Errors.
From SM64.Generated Require mario interaction mario_actions_moving audio_external buffers.
From SM64.Proofs Require Import SymbolicLinking Flying Taint
  ActionValueFrame RealFrameValue RealFrameLinked AGates.
From SM64.Proofs Require Import CensusV2.

Import ListNotations.
Local Open Scope Z_scope.

(* ---- two cast-shape facts feeding the body-store discharge below ----
   sem_cast never turns a Vint INTO a Vptr (any types, any memory): on
   ptr32 the int<->pointer passthrough (cast_case_pointer) passes the
   Vint through unchanged, every other case lands in Vint/Vlong/Vfloat/
   Vsingle or fails. *)
Lemma sem_cast_vint_not_vptr : forall i t1 t2 m v,
    sem_cast (Vint i) t1 t2 m = Some v -> forall bb oo, v <> Vptr bb oo.
Proof.
  intros i t1 t2 m v H bb oo Heq; subst v.
  unfold sem_cast in H.
  destruct (classify_cast t1 t2); cbn in H;
    try discriminate H;
    try (destruct Archi.ptr64; discriminate H).
Qed.

(* a cast landing in tshort (Tint I16) is always cast_case_i2i -- even on
   ptr32, where only an I32 destination triggers the pointer passthrough --
   so the result is a Vint no matter what the source value was. *)
Lemma sem_cast_tint_tshort_vint : forall v2 m v,
    sem_cast v2 tint tshort m = Some v -> exists vi, v = Vint vi.
Proof.
  intros v2 m v H.
  unfold sem_cast in H.
  change (classify_cast tint tshort) with (cast_case_i2i I16 Signed) in H.
  cbv beta iota in H.
  destruct v2; try discriminate H.
  inversion H; subst; eauto.
Qed.

(* the untainted-action GLOBAL TABLES whose Mint32 contents reach the
   action cell and which the run never writes through.  Two families,
   one R10 row:
   (a) the two knockback-action lookup tables (writable statics in
       interaction.c).  determine_knockback_action reads _bonkAction out
       of them and the value flows into the action cell through
       drop_and_set_mario_action.
   (b) the nine landing-action descriptor globals (LandingAction structs
       in mario_actions_moving.c -- sJumpLandAction etc.).  Moving's
       common_landing_cancels LOADS landingAction->{verySteep,slide,end,
       offFloor,aPressed}Action out of one of these and set_mario_action's
       it; every action field of every one is an UNTAINTED constant
       (vm-verified, landtab_init_int32_untainted below).  The run never
       stores through them.
   Both qualify for the same R10 row (any Mint32 load = an untainted
   scalar).  The list name is historical; semantically these are
   "untainted action-constant tables the frame leaves untouched". *)
Definition knockback_table_ids : list ident :=
  interaction._sBackwardKnockbackActions ::
  interaction._sForwardKnockbackActions ::
  mario_actions_moving._sJumpLandAction ::
  mario_actions_moving._sFreefallLandAction ::
  mario_actions_moving._sSideFlipLandAction ::
  mario_actions_moving._sHoldJumpLandAction ::
  mario_actions_moving._sHoldFreefallLandAction ::
  mario_actions_moving._sLongJumpLandAction ::
  mario_actions_moving._sDoubleJumpLandAction ::
  mario_actions_moving._sTripleJumpLandAction ::
  mario_actions_moving._sBackflipLandAction :: nil.

(* satisfiability witness for R10 at the initial memory: all 18 table
   initializers are untainted action constants (vm over the generated
   gvar_init lists). *)
Lemma ktab_init_values_untainted :
  forallb (fun iv => match iv with
                     | Init_int32 c => negb (is_tainted c)
                     | _ => false
                     end)
    (gvar_init interaction.v_sBackwardKnockbackActions
     ++ gvar_init interaction.v_sForwardKnockbackActions) = true.
Proof. vm_compute. reflexivity. Qed.

(* satisfiability witness for the LANDING-table half of R10: every
   Init_int32 action field of every LandingAction global is untainted
   (the int16 numFrames/unk02 header slots are skipped -- the run only
   ever Mint32-loads the u32 action fields, via field_offset >= 4).  The
   aPressedAction field (loaded only under the dead INPUT_A_PRESSED arm)
   is included and is itself untainted, so the offset-free R10 row holds
   without an offset side condition. *)
Lemma landtab_init_int32_untainted :
  forallb (fun iv => match iv with
                     | Init_int32 c => negb (is_tainted c)
                     | _ => true
                     end)
    (gvar_init mario_actions_moving.v_sJumpLandAction
     ++ gvar_init mario_actions_moving.v_sFreefallLandAction
     ++ gvar_init mario_actions_moving.v_sSideFlipLandAction
     ++ gvar_init mario_actions_moving.v_sHoldJumpLandAction
     ++ gvar_init mario_actions_moving.v_sHoldFreefallLandAction
     ++ gvar_init mario_actions_moving.v_sLongJumpLandAction
     ++ gvar_init mario_actions_moving.v_sDoubleJumpLandAction
     ++ gvar_init mario_actions_moving.v_sTripleJumpLandAction
     ++ gvar_init mario_actions_moving.v_sBackflipLandAction) = true.
Proof. vm_compute. reflexivity. Qed.

(* THE HANDLER TABLE'S CELLS (R9, 2026-11-29).  sInteractionHandlers is a
   writable static of 31 {u32 interactType; handler funptr} entries; its
   initializer (the generated gvar_init, not a hand-typed table) is a list
   of 4-byte Init_int32 / Init_addrof cells, so the cell at byte 4 k is the
   k-th initializer.  idata_val says what a load of such a cell returns:
   the int, or the address of the named symbol. *)
Definition itab_init : list init_data := gvar_init interaction.v_sInteractionHandlers.

Definition idata_val (ge : genv) (d : init_data) (v : val) : Prop :=
  match d with
  | Init_int32 i => v = Vint i
  | Init_addrof id o => exists b, Genv.find_symbol ge id = Some b /\ v = Vptr b o
  | _ => False
  end.

Definition itab_val (ge : genv) (ofs : Z) (v : val) : Prop :=
  exists k d, ofs = 4 * Z.of_nat k /\ nth_error itab_init k = Some d /\ idata_val ge d v.

(* every cell is an int or a censused handler's address at offset 0 *)
Definition itab_cell_ok (d : init_data) : bool :=
  match d with
  | Init_int32 _ => true
  | Init_addrof i o => mem_id i interaction_handler_ids && Ptrofs.eq o Ptrofs.zero
  | _ => false
  end.

Lemma itab_shape : forallb itab_cell_ok itab_init = true.
Proof. vm_compute. reflexivity. Qed.

Lemma itab_len : length itab_init = 62%nat.
Proof. vm_compute. reflexivity. Qed.

Section MPTR.
Local Transparent Archi.ptr64.
Lemma mptr_eq_m32 : Mptr = Mint32.
Proof. reflexivity. Qed.
End MPTR.

(* nextblock monotonicity from valid-block preservation: if every block valid
   in m stays valid in m', nextblock does not decrease.  Feeds the R0
   nextblock-bound preservation in MWF_real_transfer -- every operation that
   preserves valid blocks preserves the genv_next <= nextblock bound. *)
Lemma valid_mono_nextblock : forall m m',
    (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
    Ple (Mem.nextblock m) (Mem.nextblock m').
Proof.
  intros m m' H.
  destruct (plt (Mem.nextblock m') (Mem.nextblock m)) as [Hlt | Hge].
  - exfalso. apply (Plt_strict (Mem.nextblock m')). apply H. exact Hlt.
  - unfold Ple, Plt in *. lia.
Qed.

(* ---- THE AUDIO STATE (R15, 2026-12-28) ----
   maud_ids: the blocks load_sequence writes (LsContract.ls_ids).
   maud_w: a pointer stored in one of them points into an audio block, and
   at offset 0 if into gSequenceChannelNone (seqplayer.c compares with
   &gSequenceChannelNone only).  The same proposition as AudioInv.AudioInv
   and FfWorld.aud_w, stated here because this file is below both. *)
Definition maud_ids : list ident :=
  [audio_external._gAudioLoadLock; audio_external._gSequencePlayers; audio_external._gSeqLoadedPool;
   audio_external._gBankLoadedPool; buffers._gAudioHeap].
Definition maud_all : list ident := maud_ids ++ [audio_external._gSequenceChannelNone].

Definition maud_blk (G : genv) (ids : list ident) (b : block) : Prop :=
  exists g, In g ids /\ Genv.find_symbol G g = Some b.

Definition maud_w (G : genv) (m : mem) : Prop :=
  forall b ch z b' o, maud_blk G maud_ids b -> Mem.load ch m b z = Some (Vptr b' o) ->
    maud_blk G maud_all b'
    /\ (Genv.find_symbol G audio_external._gSequenceChannelNone = Some b' -> o = Ptrofs.zero).

(* a symbol outside the list is another block *)
Lemma maud_sym : forall (G : genv) g b,
    mem_id g maud_ids = false -> Genv.find_symbol G g = Some b -> ~ maud_blk G maud_ids b.
Proof.
  intros G g b Hg Hfs (g' & Hin & Hfs').
  assert (g' = g) by (eapply Genv.genv_vars_inj; [ exact Hfs' | exact Hfs ]). subst g'.
  assert (T : mem_id g maud_ids = true).
  { unfold mem_id. apply existsb_exists. exists g. split; [ exact Hin | apply Pos.eqb_refl ]. }
  rewrite T in Hg. discriminate Hg.
Qed.

(* no new pointer in an audio block *)
Lemma maud_w_sub : forall (G : genv) m m',
    (forall ch b z b' o, maud_blk G maud_ids b ->
       Mem.load ch m' b z = Some (Vptr b' o) -> Mem.load ch m b z = Some (Vptr b' o)) ->
    maud_w G m -> maud_w G m'.
Proof. intros G m m' U A b ch z b' o Hb Hl. exact (A b ch z b' o Hb (U _ _ _ _ _ Hb Hl)). Qed.

Lemma maud_ids_ne : forall g id, In g maud_ids -> mem_id id maud_ids = false -> g <> id.
Proof.
  intros g id Hg H ->. unfold mem_id in H. apply not_true_iff_false in H. apply H.
  apply existsb_exists. exists id. split; [ exact Hg | apply Pos.eqb_refl ].
Qed.

(* every audio symbol's block reads the same *)
Lemma maud_w_syms : forall (G : genv) m m',
    (forall ch g b z, In g maud_ids -> Genv.find_symbol G g = Some b ->
       Mem.load ch m' b z = Mem.load ch m b z) ->
    maud_w G m -> maud_w G m'.
Proof.
  intros G m m' U. apply maud_w_sub. intros ch b z b' o (g & Hin & Hg) Hl.
  rewrite <- (U ch g b z Hin Hg). exact Hl.
Qed.

Lemma maud_w_store_other : forall (G : genv) ch m b z v m',
    Mem.store ch m b z v = Some m' -> ~ maud_blk G maud_ids b -> maud_w G m -> maud_w G m'.
Proof.
  intros G ch m b z v m' Hst Hb. apply maud_w_sub. intros ch1 b1 z1 b' o H1 Hl.
  rewrite <- Hl. symmetry. eapply Mem.load_store_other; [ exact Hst | left ].
  intros ->. exact (Hb H1).
Qed.

Lemma maud_w_store_np : forall (G : genv) ch m b z v m',
    Mem.store ch m b z v = Some m' -> (forall bb oo, v <> Vptr bb oo) -> maud_w G m -> maud_w G m'.
Proof.
  intros G ch m b z v m' Hst Hv. apply maud_w_sub. intros ch1 b1 z1 b' o _ Hl.
  destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ Hst Hl) as [(Ev & _) | D];
    [ exfalso; exact (Hv _ _ Ev) | ].
  rewrite <- Hl. symmetry. eapply Mem.load_store_other; [ exact Hst | exact D ].
Qed.

Section MWFReal.
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.

  (* Mario's MarioState block (runtime, abstract -- see bm-is-runtime). *)
  Variable bm : block.
  (* the controller block + Mario's controller-pointer offset into it:
     fixed across the run (the ctl-ptr cell bm@156 is outside every
     write the run performs -- window-excluded, footprint-excluded). *)
  Variable bc : block.
  Variable oc0 : ptrofs.
  (* the chase-safe block set (still abstract; its instantiation is a
     separate brick -- the rows below only need its closure shape). *)
  Variable SafeB : block -> Prop.

  (* block-distinctness side conditions: the controller, the gms global
     and the censused stored globals are pairwise apart from Mario's
     block / each other / SafeB. Each is per-symbol satisfiable. *)
  Hypothesis Hbc_bm : bc <> bm.
  Hypothesis HSafeB_not_bm : forall b, SafeB b -> b <> bm.
  Hypothesis HSafeB_not_bc : ~ SafeB bc.
  Hypothesis Hgms_blk : forall gb,
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
  Hypothesis Hglob_blk : forall gid bg,
      mem_id gid stored_globals = true ->
      Genv.find_symbol (lp_ge lp) gid = Some bg ->
      bg <> bm /\ bg <> bc /\ ~ SafeB bg.
  (* the gGlobalTimer block: the interaction helpers READ it and store
     its VALUE into object timestamp cells, so its cell carries the R8
     non-pointer row below.  Per-symbol satisfiable like Hgms_blk. *)
  Hypothesis Hgtimer_blk : forall gb,
      Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
  (* the sInteractionHandlers block: the dispatch table is a WRITABLE
     static (gvar_readonly = false) holding the 31 handler funptrs, so its
     contents must be CARRIED (row R9 below), grounded on this block being
     disjoint from everything the run stores through.  Per-symbol
     satisfiable like Hgtimer_blk. *)
  Hypothesis Htable_blk : forall tb,
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
        = Some tb ->
      tb <> bm /\ tb <> bc /\ ~ SafeB tb.
  (* the knockback-table blocks: read-only in practice (nothing in the
     run stores through them), but writable statics in the AST, so their
     untainted contents are CARRIED (row R10 below), grounded on these
     blocks being disjoint from everything the run stores through.
     Per-symbol satisfiable like Hgtimer_blk / Htable_blk. *)
  Hypothesis Hktab_blk : forall gid kb,
      mem_id gid knockback_table_ids = true ->
      Genv.find_symbol (lp_ge lp) gid = Some kb ->
      kb <> bm /\ kb <> bc /\ ~ SafeB kb.

  (* ---------------- the invariant ---------------- *)

  Definition MWF_real (m : mem) : Prop :=
    (* R0: validity (positive, monotone-safe -- NEVER add positive
       LOAD facts here). Covers every block the rows read: without
       e.g. bc's validity, an adversary ALLOCATES it fresh with bad
       content under Hmwf_umbi's unchanged_on premise. *)
    (Mem.valid_block m bm /\ Mem.valid_block m bc
     /\ (forall gb, Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
            Mem.valid_block m gb)
     /\ (forall b, SafeB b -> Mem.valid_block m b)
     /\ (forall gb, Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer
            = Some gb -> Mem.valid_block m gb)
     /\ (forall tb, Genv.find_symbol (lp_ge lp)
            interaction._sInteractionHandlers = Some tb ->
            Mem.valid_block m tb)
     /\ (forall gid kb, mem_id gid knockback_table_ids = true ->
            Genv.find_symbol (lp_ge lp) gid = Some kb ->
            Mem.valid_block m kb)
     (* R0-nextbound: the genv symbol range sits below nextblock m.  True at
        init (init_mem_genv_next) and run-monotone (every op only grows
        nextblock), so it is preserved by all the store/alloc/free/unchanged
        bricks below.  Grounds the GENERAL Hglob_valid (forall m, MWF m -> ...)
        via SpawnInit.glob_valid_of_nextbound. *)
     /\ Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock m))
    (* R1: the input A-bit is clear (conditional). *)
    /\ input_a_clear m bm
    (* R2: the controller pointer cell, IF a pointer, is (bc, oc0). *)
    /\ (forall b' o',
           Mem.load Mptr m bm 156 = Some (Vptr b' o') ->
           b' = bc /\ o' = oc0)
    (* R3: the controller's buttonPressed halfword, IF an int, has the
       A_BUTTON bit clear. *)
    /\ (forall v,
           Mem.load Mint16unsigned m bc
             (Ptrofs.unsigned (Ptrofs.add oc0 (Ptrofs.repr 18)))
             = Some (Vint v) ->
           Int.and v (Int.repr 32768) = Int.zero)
    (* R4: the action cell never holds a pointer (Vundef escape). *)
    /\ (forall av,
           Mem.load Mint32 m bm 12 = Some av ->
           av = Vundef \/ exists vi, av = Vint vi)
    (* R5: the gMarioState cell, IF a pointer, is (bm, 0). *)
    /\ (forall gb b o,
           Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
           Mem.loadv Mptr m (Vptr gb Ptrofs.zero) = Some (Vptr b o) ->
           b = bm /\ o = Ptrofs.zero)
    (* R6: the tabled chase-root cells hold SafeB pointers. *)
    /\ (forall fld delta b' o',
           mem_id fld chase_root_fields = true ->
           field_offset (prog_comp_env mario.prog) fld mario_state_members
             = OK (delta, Full) ->
           Mem.loadv Mptr m
             (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta)))
             = Some (Vptr b' o') ->
           SafeB b')
    (* R7: SafeB is load-closed. *)
    /\ (forall b ofs b' o',
           SafeB b ->
           Mem.loadv Mptr m (Vptr b ofs) = Some (Vptr b' o') ->
           SafeB b')
    (* R8: the gGlobalTimer cell never holds a pointer.  Its value is
       stored into object rawData (SafeB) cells by the interaction
       helpers; a pointer there would breach R7 through that store. *)
    /\ (forall gb v,
           Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
           Mem.load Mint32 m gb 0 = Some v ->
           forall bb oo, v <> Vptr bb oo)
    (* R9: ANY Mint32 (= Mptr) load from the sInteractionHandlers table
       block returns that cell's BOOT value (itab_val: the k-th initializer
       of the generated v_sInteractionHandlers at byte 4 k: the interactType
       int, or the handler's address).  Until 2026-11-29 the row said only
       that a loaded POINTER is one of the censused handlers; it left the
       type words and the type -> handler pairing free (FOUND 2026-11-25:
       GOAL 2's mario_process_interactions row ranged over phantom tables).
       Conditional like R10 -- monotone-safe, never a positive load fact;
       kept by the transfer's table-block load preservation (Htable_blk:
       no store the run performs aims at the table).  Consumers: the
       InterSurface indirect-call arm (mwf_real_itab, derived) and the
       per-cell accessor mwf_real_itab_cell. *)
    /\ (forall tb (ofs : Z) v,
           Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
             = Some tb ->
           Mem.load Mint32 m tb ofs = Some v ->
           itab_val (lp_ge lp) ofs v)
    (* R10: any Mint32 load from a knockback-table block is an UNTAINTED
       scalar.  determine_knockback_action loads _bonkAction from these
       tables and the value reaches the action cell through
       drop_and_set_mario_action, so the table contents are part of the
       taint perimeter.  Offset-free on purpose (Mint32 alignment makes
       only the 18 constant slots loadable); conditional like R8/R9 --
       monotone-safe, never a positive load fact.  Satisfiable at init
       (ktab_init_values_untainted); preserved because no store the run
       performs aims at the table blocks (Hktab_blk).  Consumer: the
       dka table-load arm (InterSurface). *)
    /\ (forall gid kb (ofs : Z) v,
           mem_id gid knockback_table_ids = true ->
           Genv.find_symbol (lp_ge lp) gid = Some kb ->
           Mem.load Mint32 m kb ofs = Some v ->
           v = Vundef \/ exists vi, v = Vint vi /\ not_tainted vi)
    (* R11-R14 (2026-10-19): Mario's ANIMATION LIST.  init_mario_from_save_file
       (mario.c:1879) stores &gMarioAnimsBuf into m->animList and nothing in a
       frame writes that cell (it is store-window-excluded), so it is a PINNED
       cell like the controller pointer (R2), not a chase root.  The list
       block ab is kept OUT of SafeB (SpawnInit.non_safeb_syms): the only
       store into it is load_patchable_table's list->currentAddr, so its
       bufTarget cell is stable, and R13 says the DMA buffer it names is not
       Mario's object block -- the anim-layout fact GOAL 2 needs (a DMA into
       marioObj would rewrite gfx.pos[1]).
       R11: the animList cell, IF a pointer, is (ab, 0). *)
    /\ (forall ab b o,
           Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
           Mem.load Mptr m bm 160 = Some (Vptr b o) ->
           b = ab /\ o = Ptrofs.zero)
    (* R12: every pointer the list block holds (dmaTable, currentAddr,
       bufTarget) is SafeB -- R7 for the one non-SafeB chase block. *)
    /\ (forall ab (ofs : Z) b' o',
           Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
           Mem.load Mptr m ab ofs = Some (Vptr b' o') -> SafeB b')
    (* R13: the DMA buffer (bufTarget, offset 8) is not Mario's object block. *)
    /\ (forall ab bt ot mb mo,
           Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
           Mem.load Mptr m ab 8 = Some (Vptr bt ot) ->
           Mem.load Mptr m bm 136 = Some (Vptr mb mo) ->
           bt <> mb)
    (* R14: the list block is valid and apart from bm, bc and SafeB (static;
       from SpawnInit's symbol facts at the capstone). *)
    /\ (forall ab,
           Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
           ab <> bm /\ ab <> bc /\ ~ SafeB ab /\ Mem.valid_block m ab)
    (* R15 (2026-12-28): load_sequence's written blocks are apart from bm,
       bc and SafeB (static, a condition on the start: SafeB_syms_ok does
       not say it), and the pointers in them stay in the audio state.  With
       it, load_sequence's footprint (AudioInv.ls_frame_ai) gives that it
       keeps MWF_real (AudioInv.ls_first_half). *)
    /\ ((forall b, maud_blk (lp_ge lp) maud_ids b -> b <> bm /\ b <> bc /\ ~ SafeB b)
        /\ maud_w (lp_ge lp) m).

  (* ---------------- the projection discharges ----------------
     Each is the v2 capstone hypothesis of the same shape, with
     MWF := MWF_real. *)

  Lemma mwf_real_valid : forall m, MWF_real m -> Mem.valid_block m bm.
  Proof. intros m M. exact (proj1 (proj1 M)). Qed.

  Lemma mwf_real_valid_bc : forall m, MWF_real m -> Mem.valid_block m bc.
  Proof. intros m M. exact (proj1 (proj2 (proj1 M))). Qed.

  (* R0's SafeB-validity conjunct: every chase-reachable block is valid.
     Feeds the local-vars / out-param arc (alloc_variables_hlocal needs
     SafeB blocks valid to prove a fresh local is SafeB-disjoint). *)
  Lemma mwf_real_safe_valid :
    forall m, MWF_real m -> forall b, SafeB b -> Mem.valid_block m b.
  Proof. intros m M. exact (proj1 (proj2 (proj2 (proj2 (proj1 M))))). Qed.

  (* R0's nextblock-bound conjunct: the genv symbol range is below nextblock m.
     Feeds the GENERAL Hglob_valid discharge (glob_valid_of_nextbound). *)
  Lemma mwf_real_nextbound :
    forall m, MWF_real m ->
      Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock m).
  Proof.
    intros m M.
    exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 M)))))))).
  Qed.

  (* Hmwf_inp *)
  Lemma mwf_real_inp : forall m, MWF_real m -> input_a_clear m bm.
  Proof. intros m M. exact (proj1 (proj2 M)). Qed.

  (* Hmwf_ctl (and, at the capstone's NoA_real, Hmwf_noa) *)
  Lemma mwf_real_ctl : forall m, MWF_real m -> ctl_a_clear m bm.
  Proof.
    intros m (_ & _ & R2 & R3 & _) bc' oc' v Hld156 Hldbtn.
    destruct (R2 _ _ Hld156) as [Eb Eo]. subst bc' oc'.
    exact (R3 _ Hldbtn).
  Qed.

  (* HactVint *)
  Lemma mwf_real_act_vint : forall m, MWF_real m -> forall av,
      Mem.load Mint32 m bm 12 = Some av ->
      av = Vundef \/ exists vi, av = Vint vi.
  Proof. intros m (_ & _ & _ & _ & R4 & _) av H. exact (R4 _ H). Qed.

  (* HPgms (conditional shape) *)
  Lemma mwf_real_pgms : forall m gb b o, MWF_real m ->
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      Mem.loadv Mptr m (Vptr gb Ptrofs.zero) = Some (Vptr b o) ->
      b = bm /\ o = Ptrofs.zero.
  Proof.
    intros m gb b o (_ & _ & _ & _ & _ & R5 & _) Hfs Hld.
    exact (R5 _ _ _ Hfs Hld).
  Qed.

  (* HchaseRoot *)
  Lemma mwf_real_chase_root : forall fld delta m b' o',
      mem_id fld chase_root_fields = true ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = OK (delta, Full) ->
      MWF_real m ->
      Mem.loadv Mptr m (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta)))
        = Some (Vptr b' o') ->
      SafeB b'.
  Proof.
    intros fld delta m b' o' Hmem Hfo (_ & _ & _ & _ & _ & _ & R6 & _) Hld.
    exact (R6 _ _ _ _ Hmem Hfo Hld).
  Qed.

  (* HchaseStep *)
  Lemma mwf_real_chase_step : forall m b ofs b' o',
      MWF_real m -> SafeB b ->
      Mem.loadv Mptr m (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Proof.
    intros m b ofs b' o' (_ & _ & _ & _ & _ & _ & _ & R7 & _) Hs Hld.
    exact (R7 _ _ _ _ Hs Hld).
  Qed.

  (* HMWF_sglob *)
  Lemma mwf_real_sglob : forall m gb v, MWF_real m ->
      Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
      Mem.load Mint32 m gb 0 = Some v ->
      forall bb oo, v <> Vptr bb oo.
  Proof.
    intros m gb v (_ & _ & _ & _ & _ & _ & _ & _ & R8 & _) Hfs Hld.
    exact (R8 _ _ Hfs Hld).
  Qed.

  (* the R9 projection: the table row the InterSurface indirect-call arm
     consumes. *)
  Lemma mwf_real_itab : forall m tb (ofs : Z) b o, MWF_real m ->
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
        = Some tb ->
      Mem.load Mptr m tb ofs = Some (Vptr b o) ->
      exists fid,
        In fid interaction_handler_ids /\
        Genv.find_symbol (lp_ge lp) fid = Some b /\
        o = Ptrofs.zero.
  Proof.
    intros m tb ofs b o (_ & _ & _ & _ & _ & _ & _ & _ & _ & R9 & _) Hfs Hld.
    rewrite mptr_eq_m32 in Hld.
    destruct (R9 _ _ _ Hfs Hld) as (k & d & _ & Hk & Hv).
    pose proof (proj1 (forallb_forall _ _) itab_shape d (nth_error_In _ _ Hk)) as Hc.
    destruct d as [ | | | | | | | i o' ]; cbn in Hv; cbv beta iota delta [itab_cell_ok] in Hc;
      try contradiction; try discriminate Hv; try discriminate Hc.
    destruct Hv as (b' & Hb' & E). injection E as <- <-.
    apply andb_prop in Hc as [Hi Ho].
    exists i. split; [ | split; [ exact Hb' | exact (Ptrofs.same_if_eq _ _ Ho) ] ].
    unfold mem_id in Hi. apply existsb_exists in Hi as (x & Hx & Ex).
    apply Pos.eqb_eq in Ex. subst x. exact Hx.
  Qed.

  (* the per-cell accessor: a load of cell k of the table returns the k-th
     boot initializer's value (what discharges a table-at-boot premise) *)
  Lemma mwf_real_itab_cell : forall m tb k d v, MWF_real m ->
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some tb ->
      nth_error itab_init k = Some d ->
      Mem.load Mint32 m tb (4 * Z.of_nat k) = Some v ->
      idata_val (lp_ge lp) d v.
  Proof.
    intros m tb k d v (_ & _ & _ & _ & _ & _ & _ & _ & _ & R9 & _) Hfs Hk Hld.
    destruct (R9 _ _ _ Hfs Hld) as (k' & d' & E & Hk' & Hv).
    assert (k' = k) by lia. subst k'. rewrite Hk in Hk'. injection Hk' as <-. exact Hv.
  Qed.

  (* the R10 projection: the untainted knockback-table row the dka
     table-load arm consumes. *)
  Lemma mwf_real_ktab : forall m gid kb (ofs : Z) v, MWF_real m ->
      mem_id gid knockback_table_ids = true ->
      Genv.find_symbol (lp_ge lp) gid = Some kb ->
      Mem.load Mint32 m kb ofs = Some v ->
      v = Vundef \/ exists vi, v = Vint vi /\ not_tainted vi.
  Proof.
    intros m gid kb ofs v
           (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & _) Hgid Hfs Hld.
    exact (R10 _ _ _ _ Hgid Hfs Hld).
  Qed.

  (* the R11 projection: the animList cell is pinned to the list block *)
  Lemma mwf_real_anim_root : forall m ab b o, MWF_real m ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      Mem.load Mptr m bm 160 = Some (Vptr b o) -> b = ab /\ o = Ptrofs.zero.
  Proof.
    intros m ab b o (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R11 & _) Hfs Hld.
    exact (R11 _ _ _ Hfs Hld).
  Qed.

  (* the R12 projection: pointers loaded from the list block are SafeB *)
  Lemma mwf_real_anim_step : forall m ab ofs b' o', MWF_real m ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      Mem.load Mptr m ab ofs = Some (Vptr b' o') -> SafeB b'.
  Proof.
    intros m ab ofs b' o' (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & _) Hfs Hld.
    exact (R12 _ _ _ _ Hfs Hld).
  Qed.

  (* the R13 projection: the DMA buffer is not Mario's object block *)
  Lemma mwf_real_anim_layout : forall m ab bt ot mb mo, MWF_real m ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      Mem.load Mptr m ab 8 = Some (Vptr bt ot) ->
      Mem.load Mptr m bm 136 = Some (Vptr mb mo) -> bt <> mb.
  Proof.
    intros m ab bt ot mb mo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R13 & _) Hfs H1 H2.
    exact (R13 _ _ _ _ _ Hfs H1 H2).
  Qed.

  (* the R14 projection *)
  Lemma mwf_real_anim_blk : forall m ab, MWF_real m ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      ab <> bm /\ ab <> bc /\ ~ SafeB ab /\ Mem.valid_block m ab.
  Proof.
    intros m ab (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R14 & _) Hfs.
    exact (R14 _ Hfs).
  Qed.

  (* the R15 projections *)
  Lemma mwf_real_aud : forall m, MWF_real m -> maud_w (lp_ge lp) m.
  Proof.
    intros m (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A). exact A.
  Qed.

  Lemma mwf_real_aud_blk : forall m b, MWF_real m -> maud_blk (lp_ge lp) maud_ids b ->
      b <> bm /\ b <> bc /\ ~ SafeB b /\ Mem.valid_block m b.
  Proof.
    intros m b M Hb.
    pose proof M as ((_ & _ & _ & _ & _ & _ & _ & Hnb)
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
    destruct (R15 b Hb) as (B1 & B2 & B3).
    split; [ exact B1 | split; [ exact B2 | split; [ exact B3 | ] ] ].
    destruct Hb as (g & _ & Hfs). unfold Mem.valid_block.
    eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ Hfs) | exact Hnb ].
  Qed.

  Lemma mwf_real_aud_bm : forall m, MWF_real m -> ~ maud_blk (lp_ge lp) maud_ids bm.
  Proof. intros m M H. exact (proj1 (mwf_real_aud_blk m bm M H) eq_refl). Qed.

  Lemma mwf_real_aud_safe : forall m b, MWF_real m -> SafeB b -> ~ maud_blk (lp_ge lp) maud_ids b.
  Proof. intros m b M Hs H. exact (proj1 (proj2 (proj2 (mwf_real_aud_blk m b M H))) Hs). Qed.

  (* a change that leaves every audio block's loads *)
  Lemma mwf_real_aud_keep : forall m m', MWF_real m ->
      (forall ch b z, maud_blk (lp_ge lp) maud_ids b ->
         b <> bm /\ b <> bc /\ ~ SafeB b /\ Mem.valid_block m b ->
         Mem.load ch m' b z = Mem.load ch m b z) ->
      maud_w (lp_ge lp) m -> maud_w (lp_ge lp) m'.
  Proof.
    intros m m' M U. apply maud_w_sub. intros ch b z b' o Hb Hl.
    rewrite (U ch b z Hb (mwf_real_aud_blk m b M Hb)) in Hl. exact Hl.
  Qed.

  (* ---------------- the row-transfer core ----------------
     Every "MWF_real survives operation X" lemma below reduces to:
     (a) validity monotonicity, (b) load transfer on the PINNED row
     cells (the bm windows / the controller block / the gms cell),
     (c) R1 and R7 re-established directly (each operation has its own
     argument: same-cell stored value, footprint, ptr-store refutation,
     or full transfer). *)

  (* the eight tabled chase-root cells, as literals (vm_compute over the
     generated composite layout) *)
  Lemma chase_root_offsets : forall fld delta,
      mem_id fld chase_root_fields = true ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = OK (delta, Full) ->
      delta = 136 \/ delta = 148 \/ delta = 152
      \/ delta = 124 \/ delta = 128 \/ delta = 132 \/ delta = 160
      \/ delta = 120 \/ delta = 144.
  Proof.
    intros fld delta Hmem Hfo.
    change ((Pos.eqb fld mario._marioObj
             || (Pos.eqb fld mario._marioBodyState
                 || (Pos.eqb fld mario._statusForCamera
                     || (Pos.eqb fld mario._heldObj
                         || (Pos.eqb fld mario._usedObj
                             || (Pos.eqb fld mario._riddenObj
                                 || (Pos.eqb fld mario._interactObj
                                     || (Pos.eqb fld mario._area
                                         || false))))))))%bool = true)
      in Hmem.
    repeat (apply orb_true_iff in Hmem; destruct Hmem as [Hm | Hmem]);
      try discriminate Hmem; apply Pos.eqb_eq in Hm; subst fld.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._marioObj
                    mario_state_members = OK (136, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._marioBodyState
                    mario_state_members = OK (152, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto 7.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._statusForCamera
                    mario_state_members = OK (148, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._heldObj
                    mario_state_members = OK (124, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto 7.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._usedObj
                    mario_state_members = OK (128, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto 8.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._riddenObj
                    mario_state_members = OK (132, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto 9.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._interactObj
                    mario_state_members = OK (120, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. auto 10.
    - assert (E : field_offset (prog_comp_env mario.prog) mario._area
                    mario_state_members = OK (144, Full))
        by (vm_compute; reflexivity).
      rewrite E in Hfo. inv Hfo. lia.
  Qed.

  (* the root cells a body may STORE into: every chase root but marioObj
     (no frame body writes m->marioObj; R13 reads it) *)
  Lemma root_store_offsets : forall fld delta,
      mem_id fld chase_root_fields = true -> fld <> mario._marioObj ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = OK (delta, Full) ->
      delta = 148 \/ delta = 152 \/ delta = 124 \/ delta = 128
      \/ delta = 132 \/ delta = 120 \/ delta = 144.
  Proof.
    intros fld delta Hmem Hne Hfo.
    change ((Pos.eqb fld mario._marioObj
             || (Pos.eqb fld mario._marioBodyState
                 || (Pos.eqb fld mario._statusForCamera
                     || (Pos.eqb fld mario._heldObj
                         || (Pos.eqb fld mario._usedObj
                             || (Pos.eqb fld mario._riddenObj
                                 || (Pos.eqb fld mario._interactObj
                                     || (Pos.eqb fld mario._area
                                         || false))))))))%bool = true)
      in Hmem.
    repeat (apply orb_true_iff in Hmem; destruct Hmem as [Hm | Hmem]);
      try discriminate Hmem; apply Pos.eqb_eq in Hm; subst fld;
      [ exfalso; exact (Hne eq_refl) | .. ];
      match type of Hfo with
      | field_offset _ ?f _ = _ =>
          let d := eval vm_compute in (field_offset (prog_comp_env mario.prog) f mario_state_members) in
          assert (E : field_offset (prog_comp_env mario.prog) f mario_state_members = d)
            by (vm_compute; reflexivity);
          rewrite E in Hfo; inv Hfo; lia
      end.
  Qed.

  Lemma stored_globals_not_anim :
    mem_id mario._gMarioAnimsBuf stored_globals = false.
  Proof. vm_compute. reflexivity. Qed.

  Definition bm_row_cell (ofs sz : Z) : Prop :=
    (12 <= ofs /\ ofs + sz <= 16)
    \/ (120 <= ofs /\ ofs + sz <= 140)
    \/ (144 <= ofs /\ ofs + sz <= 164).

  (* the core, general form (2026-10-23, the controller poll): the controller
     block's R3 is re-established by the caller (read_controller_inputs
     STORES buttonPressed); the other pinned rows transfer *)
  Lemma MWF_real_transfer_core_gen : forall m m',
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      input_a_clear m' bm ->
      (forall ch b ofs v,
          (b = bm /\ bm_row_cell ofs (size_chunk ch))
          \/ False
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioState = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
             = Some b
          \/ (exists gid, mem_id gid knockback_table_ids = true
                /\ Genv.find_symbol (lp_ge lp) gid = Some b) ->
          Mem.load ch m' b ofs = Some v -> Mem.load ch m b ofs = Some v) ->
      (forall v,
          Mem.load Mint16unsigned m' bc
            (Ptrofs.unsigned (Ptrofs.add oc0 (Ptrofs.repr 18))) = Some (Vint v) ->
          Int.and v (Int.repr 32768) = Int.zero) ->
      (forall b ofs b' o', SafeB b ->
          Mem.loadv Mptr m' (Vptr b ofs) = Some (Vptr b' o') -> SafeB b') ->
      (forall ab (ofs : Z) b' o',
          Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
          Mem.load Mptr m' ab ofs = Some (Vptr b' o') -> SafeB b') ->
      (forall ab bt ot mb mo,
          Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
          Mem.load Mptr m' ab 8 = Some (Vptr bt ot) ->
          Mem.load Mptr m' bm 136 = Some (Vptr mb mo) -> bt <> mb) ->
      (maud_w (lp_ge lp) m -> maud_w (lp_ge lp) m') ->
      MWF_real m -> MWF_real m'.
  Proof.
    intros m m' Hval Hinp' Htr R3' Hsafe' R12' R13' Haud'
           ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb)
            & _ & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
            & R11 & R12 & R13 & R14 & (R15 & Raud)).
    split;
      [ | split; [ exact Hinp'
        | split; [ | split; [ | split; [ | split; [ | split;
            [ | split; [ exact Hsafe' | split; [ | split; [ | split;
              [ | split; [ | split; [ | split; [ | split ]]]]]]]]]]]]]].
    - (* R0 *)
      split; [ exact (Hval _ Vbm)
             | split; [ exact (Hval _ Vbc)
                      | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ].
      + intros gb Hfs. exact (Hval _ (Vgms _ Hfs)).
      + intros b Hb. exact (Hval _ (Vsafe _ Hb)).
      + intros gb Hfs. exact (Hval _ (Vgt _ Hfs)).
      + intros tb Hfs. exact (Hval _ (Vtb _ Hfs)).
      + intros gid kb Hgid Hfs. exact (Hval _ (Vkt _ _ Hgid Hfs)).
      + eapply Ple_trans; [ exact Hnb | apply valid_mono_nextblock; exact Hval ].
    - (* R2 *)
      intros b' o' Hld. apply R2.
      apply (Htr Mptr bm 156 (Vptr b' o')); [ | exact Hld ].
      left. split; [ reflexivity | ]. right. right.
      change (size_chunk Mptr) with 4. lia.
    - (* R3: re-established by the caller *)
      exact R3'.
    - (* R4 *)
      intros av Hld. apply R4.
      apply (Htr Mint32 bm 12 av); [ | exact Hld ].
      left. split; [ reflexivity | ]. left.
      change (size_chunk Mint32) with 4. lia.
    - (* R5 *)
      intros gb b o Hfs Hld. eapply R5; [ exact Hfs | ].
      change (Mem.loadv Mptr m' (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr m' gb 0) in Hld.
      change (Mem.loadv Mptr m (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr m gb 0).
      apply (Htr Mptr gb 0 (Vptr b o));
        [ right; right; left; exact Hfs | exact Hld ].
    - (* R6 *)
      intros fld delta b' o' Hmem Hfo Hld.
      eapply R6; [ exact Hmem | exact Hfo | ].
      destruct (chase_root_offsets _ _ Hmem Hfo)
        as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; subst delta.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr m' bm 136) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr m bm 136).
        apply (Htr Mptr bm 136 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr m' bm 148) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr m bm 148).
        apply (Htr Mptr bm 148 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. right.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr m' bm 152) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr m bm 152).
        apply (Htr Mptr bm 152 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. right.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr m' bm 124) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr m bm 124).
        apply (Htr Mptr bm 124 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr m' bm 128) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr m bm 128).
        apply (Htr Mptr bm 128 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr m' bm 132) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr m bm 132).
        apply (Htr Mptr bm 132 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr m' bm 160) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr m bm 160).
        apply (Htr Mptr bm 160 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. right.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr m' bm 120) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr m bm 120).
        apply (Htr Mptr bm 120 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr m'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr m' bm 144) in Hld.
        change (Mem.loadv Mptr m
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr m bm 144).
        apply (Htr Mptr bm 144 (Vptr b' o')); [ | exact Hld ].
        left. split; [ reflexivity | ]. right. right.
        change (size_chunk Mptr) with 4. lia.
    - (* R8 *)
      intros gb v Hfs Hld. eapply R8; [ exact Hfs | ].
      apply (Htr Mint32 gb 0 v);
        [ right; right; right; left; exact Hfs | exact Hld ].
    - (* R9 *)
      intros tb ofs v Hfs Hld.
      eapply R9; [ exact Hfs | ].
      apply (Htr Mint32 tb ofs v);
        [ right; right; right; right; left; exact Hfs | exact Hld ].
    - (* R10 *)
      intros gid kb ofs v Hgid Hfs Hld.
      eapply R10; [ exact Hgid | exact Hfs | ].
      apply (Htr Mint32 kb ofs v); [ | exact Hld ].
      right; right; right; right; right.
      exists gid. exact (conj Hgid Hfs).
    - (* R11: the animList cell is a bm row cell *)
      intros ab b o Hfs Hld. apply (R11 _ _ _ Hfs).
      apply (Htr Mptr bm 160 (Vptr b o)); [ | exact Hld ].
      left. split; [ reflexivity | ]. right. right.
      change (size_chunk Mptr) with 4. lia.
    - exact R12'.
    - exact R13'.
    - (* R14: static, plus validity *)
      intros ab Hfs. destruct (R14 ab Hfs) as (A1 & A2 & A3 & A4).
      exact (conj A1 (conj A2 (conj A3 (Hval _ A4)))).
    - (* R15 *)
      exact (conj R15 (Haud' Raud)).
  Qed.

  (* the core: the six pinned rows transfer; the list block's R12/R13 are
     re-established by the caller (load_patchable_table STORES into it) *)
  Lemma MWF_real_transfer_core : forall m m',
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      input_a_clear m' bm ->
      (forall ch b ofs v,
          (b = bm /\ bm_row_cell ofs (size_chunk ch))
          \/ b = bc
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioState = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
             = Some b
          \/ (exists gid, mem_id gid knockback_table_ids = true
                /\ Genv.find_symbol (lp_ge lp) gid = Some b) ->
          Mem.load ch m' b ofs = Some v -> Mem.load ch m b ofs = Some v) ->
      (forall b ofs b' o', SafeB b ->
          Mem.loadv Mptr m' (Vptr b ofs) = Some (Vptr b' o') -> SafeB b') ->
      (forall ab (ofs : Z) b' o',
          Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
          Mem.load Mptr m' ab ofs = Some (Vptr b' o') -> SafeB b') ->
      (forall ab bt ot mb mo,
          Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
          Mem.load Mptr m' ab 8 = Some (Vptr bt ot) ->
          Mem.load Mptr m' bm 136 = Some (Vptr mb mo) -> bt <> mb) ->
      (maud_w (lp_ge lp) m -> maud_w (lp_ge lp) m') ->
      MWF_real m -> MWF_real m'.
  Proof.
    intros m m' Hval Hinp' Htr Hsafe' R12' R13' Haud' M.
    pose proof M as (_ & _ & _ & R3 & _).
    apply (MWF_real_transfer_core_gen m m' Hval Hinp');
      [ | | exact Hsafe' | exact R12' | exact R13' | exact Haud' | exact M ].
    - intros ch b ofs v Hrow. apply Htr.
      destruct Hrow as [ H | [ [] | H ] ]; [ left; exact H | right; right; exact H ].
    - intros v Hld. apply R3.
      apply (Htr _ bc _ (Vint v)); [ right; left; reflexivity | exact Hld ].
  Qed.

  Lemma MWF_real_transfer : forall m m',
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      input_a_clear m' bm ->
      (forall ch b ofs v,
          (b = bm /\ bm_row_cell ofs (size_chunk ch))
          \/ b = bc
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioState = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
             = Some b
          \/ (exists gid, mem_id gid knockback_table_ids = true
                /\ Genv.find_symbol (lp_ge lp) gid = Some b)
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some b ->
          Mem.load ch m' b ofs = Some v -> Mem.load ch m b ofs = Some v) ->
      (forall b ofs b' o', SafeB b ->
          Mem.loadv Mptr m' (Vptr b ofs) = Some (Vptr b' o') -> SafeB b') ->
      (maud_w (lp_ge lp) m -> maud_w (lp_ge lp) m') ->
      MWF_real m -> MWF_real m'.
  Proof.
    intros m m' Hval Hinp' Htr Hsafe' Haud' M.
    pose proof M as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & R13 & _).
    apply (MWF_real_transfer_core m m' Hval Hinp'); [ | exact Hsafe' | | | exact Haud' | exact M ].
    - intros ch b ofs v Hrow. apply Htr.
      destruct Hrow as [ H | [ H | [ H | [ H | [ H | H ] ] ] ] ];
        [ left | right; left | do 2 right; left | do 3 right; left
        | do 4 right; left | do 5 right; left ]; exact H.
    - intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      apply (Htr Mptr ab ofs (Vptr b' o')); [ | exact Hld ].
      do 6 right. exact Hfs.
    - intros ab bt ot mb mo Hfs H1 H2. apply (R13 ab bt ot mb mo Hfs).
      + apply (Htr Mptr ab 8 (Vptr bt ot)); [ | exact H1 ].
        do 6 right. exact Hfs.
      + apply (Htr Mptr bm 136 (Vptr mb mo)); [ | exact H2 ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
  Qed.

  (* MWF_real_transfer with the controller block written (2026-10-23,
     PollFlank): every row but R3 transfers; the caller supplies R3 *)
  Lemma MWF_real_transfer_r3 : forall m m',
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      input_a_clear m' bm ->
      (forall ch b ofs v,
          (b = bm /\ bm_row_cell ofs (size_chunk ch))
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioState = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some b
          \/ Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers
             = Some b
          \/ (exists gid, mem_id gid knockback_table_ids = true
                /\ Genv.find_symbol (lp_ge lp) gid = Some b)
          \/ Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some b ->
          Mem.load ch m' b ofs = Some v -> Mem.load ch m b ofs = Some v) ->
      (forall v,
          Mem.load Mint16unsigned m' bc
            (Ptrofs.unsigned (Ptrofs.add oc0 (Ptrofs.repr 18))) = Some (Vint v) ->
          Int.and v (Int.repr 32768) = Int.zero) ->
      (forall b ofs b' o', SafeB b ->
          Mem.loadv Mptr m' (Vptr b ofs) = Some (Vptr b' o') -> SafeB b') ->
      (maud_w (lp_ge lp) m -> maud_w (lp_ge lp) m') ->
      MWF_real m -> MWF_real m'.
  Proof.
    intros m m' Hval Hinp' Htr R3' Hsafe' Haud' M.
    pose proof M as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & R13 & _).
    apply (MWF_real_transfer_core_gen m m' Hval Hinp'); [ | exact R3' | exact Hsafe' | | | exact Haud' | exact M ].
    - intros ch b ofs v Hrow. apply Htr.
      destruct Hrow as [ H | [ [] | [ H | [ H | [ H | H ] ] ] ] ];
        [ left | right; left | do 2 right; left | do 3 right; left | do 4 right; left ]; exact H.
    - intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      apply (Htr Mptr ab ofs (Vptr b' o')); [ | exact Hld ].
      do 5 right. exact Hfs.
    - intros ab bt ot mb mo Hfs H1 H2. apply (R13 ab bt ot mb mo Hfs).
      + apply (Htr Mptr ab 8 (Vptr bt ot)); [ | exact H1 ].
        do 5 right. exact Hfs.
      + apply (Htr Mptr bm 136 (Vptr mb mo)); [ | exact H2 ].
        left. split; [ reflexivity | ]. right. left.
        change (size_chunk Mptr) with 4. lia.
  Qed.

  (* a change confined to the controller block (2026-10-23, PollFlank: the
     real read_controller_inputs stores into gControllers): every old block
     but bc reads the same, and the caller re-establishes R3 *)
  Lemma mwf_real_bc_frame : forall (Ch : block -> Prop) m m',
      MWF_real m ->
      (forall b, Ch b -> b <> bm /\ ~ SafeB b
         /\ ~ Genv.find_symbol (lp_ge lp) mario._gMarioState = Some b
         /\ ~ Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some b
         /\ ~ Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some b
         /\ ~ (exists gid, mem_id gid knockback_table_ids = true
                          /\ Genv.find_symbol (lp_ge lp) gid = Some b)
         /\ ~ Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some b
         /\ ~ maud_blk (lp_ge lp) maud_ids b) ->
      (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
      (forall ch b z, b <> bc -> ~ Ch b -> Mem.valid_block m b ->
          Mem.load ch m' b z = Mem.load ch m b z) ->
      (forall v,
          Mem.load Mint16unsigned m' bc
            (Ptrofs.unsigned (Ptrofs.add oc0 (Ptrofs.repr 18))) = Some (Vint v) ->
          Int.and v (Int.repr 32768) = Int.zero) ->
      MWF_real m'.
  Proof.
    intros Ch m m' M HCh Hval HL R3'.
    pose proof M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & _) & R1 & _ & _ & _ & _ & _ & R7 & _).
    assert (NCbm : ~ Ch bm) by (intros C; exact (proj1 (HCh _ C) eq_refl)).
    apply (MWF_real_transfer_r3 m m' Hval); [ | | exact R3' | | | exact M ].
    - intros v Hld. apply R1. rewrite <- Hld. symmetry.
      exact (HL _ _ _ (not_eq_sym Hbc_bm) NCbm Vbm).
    - intros ch b ofs v Hrow Hld. rewrite <- Hld. symmetry.
      destruct Hrow as [ [Eb _] | [ Hfs2 | [ Hfs2 | [ Hfs2 | [ (gid & Hg & Hfs2) | Hab ] ] ] ] ].
      + subst b. exact (HL _ _ _ (not_eq_sym Hbc_bm) NCbm Vbm).
      + apply HL; [ exact (proj1 (proj2 (Hgms_blk _ Hfs2))) | | exact (Vgms _ Hfs2) ].
        intros C. exact (proj1 (proj2 (proj2 (HCh _ C))) Hfs2).
      + apply HL; [ exact (proj1 (proj2 (Hgtimer_blk _ Hfs2))) | | exact (Vgt _ Hfs2) ].
        intros C. exact (proj1 (proj2 (proj2 (proj2 (HCh _ C)))) Hfs2).
      + apply HL; [ exact (proj1 (proj2 (Htable_blk _ Hfs2))) | | exact (Vtb _ Hfs2) ].
        intros C. exact (proj1 (proj2 (proj2 (proj2 (proj2 (HCh _ C))))) Hfs2).
      + apply HL; [ exact (proj1 (proj2 (Hktab_blk _ _ Hg Hfs2))) | | exact (Vkt _ _ Hg Hfs2) ].
        intros C. apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (HCh _ C))))))).
        exists gid. split; [ exact Hg | exact Hfs2 ].
      + destruct (mwf_real_anim_blk m b M Hab) as (_ & Nc & _ & Va).
        apply HL; [ exact Nc | | exact Va ].
        intros C. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HCh _ C))))))) Hab).
    - intros b ofs b' o' Hs Hld. apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      apply HL; [ intro E; subst b; exact (HSafeB_not_bc Hs)
                | intros C; exact (proj1 (proj2 (HCh _ C)) Hs) | exact (Vsafe _ Hs) ].
    - apply (mwf_real_aud_keep _ _ M). intros ch b z Hb (_ & Nc & _ & V).
      apply HL; [ exact Nc | | exact V ].
      intros C. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HCh _ C))))))) Hb).
  Qed.

  Lemma mwf_real_bc_store : forall mm ch (d : Z) vv mm',
      MWF_real mm -> Mem.store ch mm bc d vv = Some mm' ->
      (forall v,
          Mem.load Mint16unsigned mm' bc
            (Ptrofs.unsigned (Ptrofs.add oc0 (Ptrofs.repr 18))) = Some (Vint v) ->
          Int.and v (Int.repr 32768) = Int.zero) ->
      MWF_real mm'.
  Proof.
    intros mm ch d vv mm' M Hst R3'.
    apply (mwf_real_bc_frame (fun _ => False) mm mm' M); [ intros b [] | | | exact R3' ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros ch1 b z Hne _ _. eapply Mem.load_store_other; [ exact Hst | left; exact Hne ].
  Qed.

  (* ---------------- the anim-list currentAddr store ----------------
     load_patchable_table's ONE store: list->currentAddr = addr, at
     (ab, 4), of a SafeB-if-pointer value.  Every other row transfers;
     R12 is re-established cell by cell (Mptr is 4-aligned, so a load
     either IS the stored cell or misses it); R13's bufTarget cell (ab, 8)
     is untouched. *)
  Lemma mwf_real_anim_cur_store : forall mm mm' ab vv,
      MWF_real mm ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      (forall b o, vv = Vptr b o -> SafeB b) ->
      Mem.store Mptr mm ab 4 vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' ab vv M Hfs Hvv Hst.
    pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _ & _ & _ & _ & R12 & R13 & R14 & _).
    destruct (R14 ab Hfs) as (Abm & Abc & Asafe & Aval).
    assert (Hgms_ne : forall gb,
        Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb -> ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hgt_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb -> ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hitab_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some gb ->
        ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hktab_ne : forall gid2 kb,
        mem_id gid2 knockback_table_ids = true ->
        Genv.find_symbol (lp_ge lp) gid2 = Some kb -> ab <> kb).
    { intros gid2 kb Hg2 Hfs2 E. subst kb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      intro E2. subst gid2. vm_compute in Hg2. discriminate Hg2. }
    apply (MWF_real_transfer_core mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | Hkt ] ] ] ] ].
      + subst b. congruence.
      + subst b. congruence.
      + intro E. exact (Hgms_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hgt_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hitab_ne _ Hfs2 (eq_sym E)).
      + destruct Hkt as (gid2 & Hg2 & Hfs2).
        intro E. exact (Hktab_ne _ _ Hg2 Hfs2 (eq_sym E)).
    - intros b ofs b' o' Hs Hld.
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      intro E. subst b. exact (Asafe Hs).
    - intros ab' ofs b' o' Hfs' Hld.
      rewrite Hfs in Hfs'. injection Hfs' as <-.
      destruct (zeq ofs 4) as [-> | Hne4].
      + rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
        injection Hld as Ev.
        destruct vv; cbn in Ev; try discriminate Ev.
        injection Ev as <- <-. exact (Hvv _ _ eq_refl).
      + destruct (zle (ofs + 4) 4) as [Hl | Hl].
        * apply (R12 ab ofs b' o' Hfs). rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right; left; exact Hl ].
        * destruct (zle (4 + 4) ofs) as [Hr | Hr].
          -- apply (R12 ab ofs b' o' Hfs). rewrite <- Hld. symmetry.
             eapply Mem.load_store_other; [ exact Hst | right; right; exact Hr ].
          -- exfalso. apply Mem.load_valid_access in Hld.
             destruct Hld as [_ Hal]. change (align_chunk Mptr) with 4 in Hal.
             destruct Hal as [k Hk]. lia.
    - intros ab' bt ot mb mo Hfs' H1 H2.
      rewrite Hfs in Hfs'. injection Hfs' as <-.
      apply (R13 ab bt ot mb mo Hfs).
      + rewrite <- H1. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right; change (size_chunk Mptr) with 4; lia ].
      + rewrite <- H2. symmetry.
        eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - apply (maud_w_store_other _ _ _ _ _ _ _ Hst).
      exact (maud_sym _ mario._gMarioAnimsBuf ab eq_refl Hfs).
  Qed.

  (* ---------------- the bufTarget store ----------------
     setup_dma_table_list's list->bufTarget = buffer, at (ab, 8), of a
     SafeB-if-pointer value whose block is not Mario's object.  Not a
     frame store; used by the GOAL-2 start witness (StartSat). *)
  Lemma mwf_real_buf_store : forall mm mm' ab vv,
      MWF_real mm ->
      Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
      (forall b o, vv = Vptr b o -> SafeB b) ->
      (forall b o mb mo, vv = Vptr b o -> Mem.load Mptr mm bm 136 = Some (Vptr mb mo) -> b <> mb) ->
      Mem.store Mptr mm ab 8 vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' ab vv M Hfs Hvv Hlay Hst.
    pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _ & _ & _ & _ & R12 & R13 & R14 & _).
    destruct (R14 ab Hfs) as (Abm & Abc & Asafe & Aval).
    assert (Hgms_ne : forall gb,
        Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb -> ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hgt_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb -> ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hitab_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some gb ->
        ab <> gb).
    { intros gb Hfs2 E. subst gb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      vm_compute. discriminate. }
    assert (Hktab_ne : forall gid2 kb,
        mem_id gid2 knockback_table_ids = true ->
        Genv.find_symbol (lp_ge lp) gid2 = Some kb -> ab <> kb).
    { intros gid2 kb Hg2 Hfs2 E. subst kb.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 | reflexivity ].
      intro E2. subst gid2. vm_compute in Hg2. discriminate Hg2. }
    apply (MWF_real_transfer_core mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | Hkt ] ] ] ] ].
      + subst b. congruence.
      + subst b. congruence.
      + intro E. exact (Hgms_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hgt_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hitab_ne _ Hfs2 (eq_sym E)).
      + destruct Hkt as (gid2 & Hg2 & Hfs2).
        intro E. exact (Hktab_ne _ _ Hg2 Hfs2 (eq_sym E)).
    - intros b ofs b' o' Hs Hld.
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      intro E. subst b. exact (Asafe Hs).
    - intros ab' ofs b' o' Hfs' Hld.
      rewrite Hfs in Hfs'. injection Hfs' as <-.
      destruct (zeq ofs 8) as [-> | Hne4].
      + rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
        injection Hld as Ev.
        destruct vv; cbn in Ev; try discriminate Ev.
        injection Ev as <- <-. exact (Hvv _ _ eq_refl).
      + destruct (zle (ofs + 4) 8) as [Hl | Hl].
        * apply (R12 ab ofs b' o' Hfs). rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right; left; exact Hl ].
        * destruct (zle (8 + 4) ofs) as [Hr | Hr].
          -- apply (R12 ab ofs b' o' Hfs). rewrite <- Hld. symmetry.
             eapply Mem.load_store_other; [ exact Hst | right; right; exact Hr ].
          -- exfalso. apply Mem.load_valid_access in Hld.
             destruct Hld as [_ Hal]. change (align_chunk Mptr) with 4 in Hal.
             destruct Hal as [k Hk]. lia.
    - intros ab' bt ot mb mo Hfs' H1 H2.
      rewrite Hfs in Hfs'. injection Hfs' as <-.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in H1.
      injection H1 as E.
      destruct vv; cbn in E; try discriminate E.
      injection E as <- <-.
      apply (Hlay _ _ mb mo eq_refl).
      rewrite <- H2. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - apply (maud_w_store_other _ _ _ _ _ _ _ Hst).
      exact (maud_sym _ mario._gMarioAnimsBuf ab eq_refl Hfs).
  Qed.

  (* ---------------- Hmwf_window ---------------- *)
  Lemma mwf_real_window : forall mm mm' ch (delta : Z) vv,
      MWF_real mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' ch delta vv M Hwin Hst.
    unfold store_window_ok in Hwin.
    apply andb_true_iff in Hwin as [Hwin Hw148].
    apply andb_true_iff in Hwin as [Hwin Hw136].
    apply andb_true_iff in Hwin as [Hwin Hw12].
    apply andb_true_iff in Hwin as [_ Hw2].
    assert (W2 : delta + size_chunk ch <= 2 \/ 4 <= delta)
      by (apply orb_true_iff in Hw2 as [h|h]; apply Z.leb_le in h; auto).
    assert (W12 : delta + size_chunk ch <= 12 \/ 16 <= delta)
      by (apply orb_true_iff in Hw12 as [h|h]; apply Z.leb_le in h; auto).
    assert (W136 : delta + size_chunk ch <= 120 \/ 140 <= delta)
      by (apply orb_true_iff in Hw136 as [h|h]; apply Z.leb_le in h; auto).
    assert (W148 : delta + size_chunk ch <= 144 \/ 164 <= delta)
      by (apply orb_true_iff in Hw148 as [h|h]; apply Z.leb_le in h; auto).
    pose proof M as (_ & R1 & _).
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - (* R1: the [2,4) cell is window-excluded *)
      intros v Hld. apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right ].
      change (size_chunk Mint16unsigned) with 2. lia.
    - (* the pinned row cells *)
      intros ch0 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | ].
      destruct Hrow as [ [Eb Hcell] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. right. unfold bm_row_cell in Hcell. lia.
      + subst b. left. exact Hbc_bm.
      + left. exact (proj1 (Hgms_blk _ Hfs)).
      + left. exact (proj1 (Hgtimer_blk _ Hfs)).
      + left. exact (proj1 (Htable_blk _ Hfs)).
      + destruct Hkt as (gid & Hgid & Hfs).
        left. exact (proj1 (Hktab_blk _ _ Hgid Hfs)).
      + left. exact (proj1 (mwf_real_anim_blk _ _ M Hab)).
    - (* R7: SafeB blocks are not bm *)
      intros b ofs b' o' Hs Hld.
      destruct M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (HSafeB_not_bm _ Hs) ].
    - exact (maud_w_store_other _ _ _ _ _ _ _ Hst (mwf_real_aud_bm _ M)).
  Qed.

  (* ---------------- the ACTION-CELL store row ----------------
     The one store the window deliberately excludes: writing the action
     field itself (bm, [12,16)).  MWF_real survives ANY non-pointer
     value there: R4 is re-established from the stored value (Vint
     stays Vint, everything else decodes to Vundef; a Vptr would
     SURVIVE a Mint32 round-trip on ptr64=false, hence the premise),
     and every other row's cell is disjoint from [12,16).  The taint
     side (the stored value being untainted) is NOT this lemma's job:
     action_sat is the separately-carried fact, updated by
     load_store_same at the consumer (the act-writer surface). *)
  Lemma mwf_real_act_store : forall mm mm' vv,
      MWF_real mm ->
      (forall bb oo, vv <> Vptr bb oo) ->
      Mem.store Mint32 mm bm 12 vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' vv M Hnoptr Hst.
    destruct M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb)
                   & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                   & R11 & R12 & R13 & R14 & (R15 & Raud)).
    split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split ]]]]]]]]]]]]]].
    - (* R0: validity is store-stable *)
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgms _ Hfs) ].
      + intros b Hb. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vsafe _ Hb) ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgt _ Hfs) ].
      + intros tb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vtb _ Hfs) ].
      + intros gid kb Hgid Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vkt _ _ Hgid Hfs) ].
      + rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). exact Hnb.
    - (* R1: [2,4) ends before the store's [12,16) *)
      intros v Hld. apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; left ].
      change (size_chunk Mint16unsigned) with 2. lia.
    - (* R2: the store's [12,16) ends before [156,160) *)
      intros b' o' Hld. apply R2.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; right ].
      change (size_chunk Mint32) with 4. lia.
    - (* R3: bc is not bm *)
      intros v Hld. apply R3.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbc_bm ].
    - (* R4: THE stored cell -- re-established from the stored value *)
      intros av Hld.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      injection Hld as <-.
      destruct vv as [ | vi | | | | bb oo ].
      + left; reflexivity.
      + right; eexists; reflexivity.
      + left; reflexivity.
      + left; reflexivity.
      + left; reflexivity.
      + exfalso; exact (Hnoptr bb oo eq_refl).
    - (* R5: the gMarioState block is not bm *)
      intros gb b o Hfs Hld. eapply R5; [ exact Hfs | ].
      change (Mem.loadv Mptr mm' (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm' gb 0) in Hld.
      change (Mem.loadv Mptr mm (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm gb 0).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgms_blk _ Hfs)) ].
    - (* R6: chase roots live at 120..136/148..160, past the store's end *)
      intros fld delta b' o' Hmem Hfo Hld.
      eapply R6; [ exact Hmem | exact Hfo | ].
      destruct (chase_root_offsets _ _ Hmem Hfo)
        as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; subst delta.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr mm' bm 136) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr mm bm 136).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr mm' bm 148) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr mm bm 148).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr mm' bm 152) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr mm bm 152).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr mm' bm 124) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr mm bm 124).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr mm' bm 128) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr mm bm 128).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr mm' bm 132) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr mm bm 132).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr mm' bm 160) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr mm bm 160).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr mm' bm 120) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr mm bm 120).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr mm' bm 144) in Hld.
        change (Mem.loadv Mptr mm
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr mm bm 144).
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
    - (* R7: SafeB blocks are not bm *)
      intros b ofs b' o' Hs Hld.
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (HSafeB_not_bm _ Hs) ].
    - (* R8: the gGlobalTimer block is not bm *)
      intros gb v Hfs Hld. eapply R8; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgtimer_blk _ Hfs)) ].
    - (* R9: the table block is not bm *)
      intros tb ofs2 v Hfs Hld.
      eapply R9; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Htable_blk _ Hfs)) ].
    - (* R10: the knockback-table blocks are not bm *)
      intros gid kb ofs2 v Hgid Hfs Hld.
      eapply R10; [ exact Hgid | exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hktab_blk _ _ Hgid Hfs)) ].
    - (* R11: [12,16) ends before the animList cell *)
      intros ab b o Hfs Hld. apply (R11 _ _ _ Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; right ].
      change (size_chunk Mint32) with 4. lia.
    - (* R12: the list block is not bm *)
      intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ].
    - (* R13: the list block is not bm; [12,16) ends before marioObj *)
      intros ab bt ot mb mo Hfs H1 H2. apply (R13 ab bt ot mb mo Hfs).
      + rewrite <- H1. symmetry.
        eapply Mem.load_store_other;
          [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ].
      + rewrite <- H2. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right; right ].
        change (size_chunk Mint32) with 4. lia.
    - (* R14: static, plus validity *)
      intros ab Hfs. destruct (R14 ab Hfs) as (A1 & A2 & A3 & A4).
      exact (conj A1 (conj A2 (conj A3 (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ A4)))).
    - (* R15 *)
      split; [ exact R15 | ].
      apply (maud_w_store_other _ _ _ _ _ _ _ Hst); [ | exact Raud ].
      intros H. exact (proj1 (R15 _ H) eq_refl).
  Qed.

  (* ---------------- the chase-ROOT-cell store row ----------------
     The object-family helpers write the tabled root cells THEMSELVES
     (mario_grab_used_object: m->heldObj = m->usedObj; the drop/throw
     helpers: m->heldObj = NULL).  MWF_real survives storing any value
     that is SafeB-if-a-pointer into a root cell: R6 on the stored
     cell is re-established from the premise (a Vptr survives the
     Mptr round-trip on ptr64=false; everything else decodes away
     from Vptr), every OTHER root cell is >= 4 bytes apart (the 8
     root literals are 4-separated), and the low cells ([2,4) input,
     [12,16) action) end before 120. *)
  Lemma mwf_real_root_store : forall mm mm' fld delta vv,
      mem_id fld chase_root_fields = true -> fld <> mario._marioObj ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = OK (delta, Full) ->
      (forall bb oo, vv = Vptr bb oo -> SafeB bb) ->
      MWF_real mm ->
      Mem.store Mptr mm bm delta vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' fld delta vv Hmem Hnmo Hfo Hsafe M Hst.
    pose proof (chase_root_offsets _ _ Hmem Hfo) as Hd7.
    pose proof (root_store_offsets _ _ Hmem Hnmo Hfo) as Hd6.
    destruct M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb)
                   & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                   & R11 & R12 & R13 & R14 & (R15 & Raud)).
    split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split ]]]]]]]]]]]]]].
    - (* R0: validity is store-stable *)
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgms _ Hfs) ].
      + intros b Hb. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vsafe _ Hb) ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgt _ Hfs) ].
      + intros tb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vtb _ Hfs) ].
      + intros gid kb Hgid Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vkt _ _ Hgid Hfs) ].
      + rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). exact Hnb.
    - (* R1: [2,4) ends before every root cell *)
      intros v Hld. apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; left ].
      change (size_chunk Mint16unsigned) with 2. lia.
    - (* R2: [156,160) is 4-separated from every root cell *)
      intros b' o' Hld. apply R2.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right ].
      change (size_chunk Mptr) with 4. lia.
    - (* R3: bc is not bm *)
      intros v Hld. apply R3.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbc_bm ].
    - (* R4: [12,16) ends before every root cell *)
      intros av Hld. apply R4.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; left ].
      change (size_chunk Mint32) with 4. lia.
    - (* R5: the gMarioState block is not bm *)
      intros gb b o Hfs Hld. eapply R5; [ exact Hfs | ].
      change (Mem.loadv Mptr mm' (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm' gb 0) in Hld.
      change (Mem.loadv Mptr mm (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm gb 0).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgms_blk _ Hfs)) ].
    - (* R6: the stored cell via the premise; other roots 4-separated *)
      intros fld' delta' b' o' Hmem' Hfo' Hld.
      destruct (chase_root_offsets _ _ Hmem' Hfo')
        as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; subst delta'.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr mm' bm 136) in Hld.
        destruct (Z.eq_dec delta 136) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
            with (Mem.load Mptr mm bm 136).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr mm' bm 148) in Hld.
        destruct (Z.eq_dec delta 148) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
            with (Mem.load Mptr mm bm 148).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr mm' bm 152) in Hld.
        destruct (Z.eq_dec delta 152) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
            with (Mem.load Mptr mm bm 152).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr mm' bm 124) in Hld.
        destruct (Z.eq_dec delta 124) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
            with (Mem.load Mptr mm bm 124).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr mm' bm 128) in Hld.
        destruct (Z.eq_dec delta 128) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
            with (Mem.load Mptr mm bm 128).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr mm' bm 132) in Hld.
        destruct (Z.eq_dec delta 132) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
            with (Mem.load Mptr mm bm 132).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr mm' bm 160) in Hld.
        destruct (Z.eq_dec delta 160) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
            with (Mem.load Mptr mm bm 160).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr mm' bm 120) in Hld.
        destruct (Z.eq_dec delta 120) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
            with (Mem.load Mptr mm bm 120).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr mm' bm 144) in Hld.
        destruct (Z.eq_dec delta 144) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
            with (Mem.load Mptr mm bm 144).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
    - (* R7: SafeB blocks are not bm *)
      intros b ofs b' o' Hs Hld.
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (HSafeB_not_bm _ Hs) ].
    - (* R8: the gGlobalTimer block is not bm *)
      intros gb v Hfs Hld. eapply R8; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgtimer_blk _ Hfs)) ].
    - (* R9: the table block is not bm *)
      intros tb ofs2 v Hfs Hld.
      eapply R9; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Htable_blk _ Hfs)) ].
    - (* R10: the knockback-table blocks are not bm *)
      intros gid kb ofs2 v Hgid Hfs Hld.
      eapply R10; [ exact Hgid | exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hktab_blk _ _ Hgid Hfs)) ].
    - (* R11: no store-root cell overlaps the animList cell *)
      intros ab b o Hfs Hld. apply (R11 _ _ _ Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right ].
      change (size_chunk Mptr) with 4. lia.
    - (* R12: the list block is not bm *)
      intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ].
    - (* R13: the list block is not bm; the store is not marioObj's cell *)
      intros ab bt ot mb mo Hfs H1 H2. apply (R13 ab bt ot mb mo Hfs).
      + rewrite <- H1. symmetry.
        eapply Mem.load_store_other;
          [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ].
      + rewrite <- H2. symmetry.
        eapply Mem.load_store_other; [ exact Hst | right ].
        change (size_chunk Mptr) with 4. lia.
    - (* R14: static, plus validity *)
      intros ab Hfs. destruct (R14 ab Hfs) as (A1 & A2 & A3 & A4).
      exact (conj A1 (conj A2 (conj A3 (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ A4)))).
    - (* R15 *)
      split; [ exact R15 | ].
      apply (maud_w_store_other _ _ _ _ _ _ _ Hst); [ | exact Raud ].
      intros H. exact (proj1 (R15 _ H) eq_refl).
  Qed.

  (* ---------------- the marioObj store ----------------
     Not a frame store (no frame body writes m->marioObj; root stores
     exclude it).  Used by the GOAL-2 start witness (StartSat), which
     builds a memory with m->marioObj = &gObjectPool[0]: R6 needs the
     value SafeB, R13 needs it apart from the anim DMA buffer. *)
  Lemma mwf_real_mobj_store : forall mm mm' delta vv,
      delta = 136 ->
      (forall bb oo, vv = Vptr bb oo -> SafeB bb) ->
      (forall ab bt ot bb oo,
         Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab ->
         Mem.load Mptr mm ab 8 = Some (Vptr bt ot) -> vv = Vptr bb oo -> bt <> bb) ->
      MWF_real mm ->
      Mem.store Mptr mm bm delta vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' delta vv Hd Hsafe Hlay M Hst.
    destruct M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb)
                   & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                   & R11 & R12 & R13 & R14 & (R15 & Raud)).
    split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split ]]]]]]]]]]]]]].
    - (* R0: validity is store-stable *)
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgms _ Hfs) ].
      + intros b Hb. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vsafe _ Hb) ].
      + intros gb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vgt _ Hfs) ].
      + intros tb Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vtb _ Hfs) ].
      + intros gid kb Hgid Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vkt _ _ Hgid Hfs) ].
      + rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). exact Hnb.
    - (* R1: [2,4) ends before every root cell *)
      intros v Hld. apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; left ].
      change (size_chunk Mint16unsigned) with 2. lia.
    - (* R2: [156,160) is 4-separated from every root cell *)
      intros b' o' Hld. apply R2.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right ].
      change (size_chunk Mptr) with 4. lia.
    - (* R3: bc is not bm *)
      intros v Hld. apply R3.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; exact Hbc_bm ].
    - (* R4: [12,16) ends before every root cell *)
      intros av Hld. apply R4.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right; left ].
      change (size_chunk Mint32) with 4. lia.
    - (* R5: the gMarioState block is not bm *)
      intros gb b o Hfs Hld. eapply R5; [ exact Hfs | ].
      change (Mem.loadv Mptr mm' (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm' gb 0) in Hld.
      change (Mem.loadv Mptr mm (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm gb 0).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgms_blk _ Hfs)) ].
    - (* R6: the stored cell via the premise; other roots 4-separated *)
      intros fld' delta' b' o' Hmem' Hfo' Hld.
      destruct (chase_root_offsets _ _ Hmem' Hfo')
        as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; subst delta'.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
          with (Mem.load Mptr mm' bm 136) in Hld.
        destruct (Z.eq_dec delta 136) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136))))
            with (Mem.load Mptr mm bm 136).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
          with (Mem.load Mptr mm' bm 148) in Hld.
        destruct (Z.eq_dec delta 148) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 148))))
            with (Mem.load Mptr mm bm 148).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
          with (Mem.load Mptr mm' bm 152) in Hld.
        destruct (Z.eq_dec delta 152) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 152))))
            with (Mem.load Mptr mm bm 152).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
          with (Mem.load Mptr mm' bm 124) in Hld.
        destruct (Z.eq_dec delta 124) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 124))))
            with (Mem.load Mptr mm bm 124).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
          with (Mem.load Mptr mm' bm 128) in Hld.
        destruct (Z.eq_dec delta 128) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))))
            with (Mem.load Mptr mm bm 128).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
          with (Mem.load Mptr mm' bm 132) in Hld.
        destruct (Z.eq_dec delta 132) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 132))))
            with (Mem.load Mptr mm bm 132).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
          with (Mem.load Mptr mm' bm 160) in Hld.
        destruct (Z.eq_dec delta 160) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 160))))
            with (Mem.load Mptr mm bm 160).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
          with (Mem.load Mptr mm' bm 120) in Hld.
        destruct (Z.eq_dec delta 120) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))))
            with (Mem.load Mptr mm bm 120).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
      + change (Mem.loadv Mptr mm'
                  (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
          with (Mem.load Mptr mm' bm 144) in Hld.
        destruct (Z.eq_dec delta 144) as [-> | Hne].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
          injection Hld as E.
          destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
          injection E as E1 E2; subst.
          exact (Hsafe _ _ eq_refl).
        * eapply R6; [ exact Hmem' | exact Hfo' | ].
          change (Mem.loadv Mptr mm
                    (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 144))))
            with (Mem.load Mptr mm bm 144).
          rewrite <- Hld. symmetry.
          eapply Mem.load_store_other; [ exact Hst | right ].
          change (size_chunk Mptr) with 4. lia.
    - (* R7: SafeB blocks are not bm *)
      intros b ofs b' o' Hs Hld.
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (HSafeB_not_bm _ Hs) ].
    - (* R8: the gGlobalTimer block is not bm *)
      intros gb v Hfs Hld. eapply R8; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hgtimer_blk _ Hfs)) ].
    - (* R9: the table block is not bm *)
      intros tb ofs2 v Hfs Hld.
      eapply R9; [ exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Htable_blk _ Hfs)) ].
    - (* R10: the knockback-table blocks are not bm *)
      intros gid kb ofs2 v Hgid Hfs Hld.
      eapply R10; [ exact Hgid | exact Hfs | ].
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (Hktab_blk _ _ Hgid Hfs)) ].
    - (* R11: no store-root cell overlaps the animList cell *)
      intros ab b o Hfs Hld. apply (R11 _ _ _ Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | right ].
      change (size_chunk Mptr) with 4. lia.
    - (* R12: the list block is not bm *)
      intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ].
    - (* R13: the stored marioObj is not the buffer's block (premise) *)
      intros ab bt ot mb mo Hfs H1 H2.
      assert (H1' : Mem.load Mptr mm ab 8 = Some (Vptr bt ot)).
      { rewrite <- H1. symmetry.
        eapply Mem.load_store_other;
          [ exact Hst | left; exact (proj1 (R14 _ Hfs)) ]. }
      subst delta. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in H2.
      injection H2 as E.
      destruct vv as [ | vi | vl | vf | vs | bb oo ]; try discriminate E.
      injection E as E1 E2; subst.
      exact (Hlay _ _ _ _ _ Hfs H1' eq_refl).
    - (* R14: static, plus validity *)
      intros ab Hfs. destruct (R14 ab Hfs) as (A1 & A2 & A3 & A4).
      exact (conj A1 (conj A2 (conj A3 (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ A4)))).
    - (* R15 *)
      split; [ exact R15 | ].
      apply (maud_w_store_other _ _ _ _ _ _ _ Hst); [ | exact Raud ].
      intros H. exact (proj1 (R15 _ H) eq_refl).
  Qed.
  (* ---------------- the two PINNED-cell stores ----------------
     init_mario_from_save_file (mario.c:1874-1879) is the only code that
     writes Mario's controller pointer (bm+156) and animation-list pointer
     (bm+160); it stores &gControllers[0] and &gMarioAnimsBuf, exactly the
     values R2 / R11 pin.  No chase root sits at or above 156. *)
  Lemma chase_root_below_156 : forall fld delta,
      mem_id fld chase_root_fields = true ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = OK (delta, Full) ->
      120 <= delta /\ delta + 4 <= 156.
  Proof.
    intros fld delta Hmem Hfo.
    change ((Pos.eqb fld mario._marioObj
             || (Pos.eqb fld mario._marioBodyState
                 || (Pos.eqb fld mario._statusForCamera
                     || (Pos.eqb fld mario._heldObj
                         || (Pos.eqb fld mario._usedObj
                             || (Pos.eqb fld mario._riddenObj
                                 || (Pos.eqb fld mario._interactObj
                                     || (Pos.eqb fld mario._area
                                         || false))))))))%bool = true)
      in Hmem.
    repeat (apply orb_true_iff in Hmem; destruct Hmem as [Hm | Hmem]);
      try discriminate Hmem; apply Pos.eqb_eq in Hm; subst fld;
      match type of Hfo with
      | field_offset _ ?f _ = _ =>
          let d := eval vm_compute in (field_offset (prog_comp_env mario.prog) f mario_state_members) in
          assert (E : field_offset (prog_comp_env mario.prog) f mario_state_members = d)
            by (vm_compute; reflexivity);
          rewrite E in Hfo; inv Hfo; lia
      end.
  Qed.

  Lemma mwf_real_pin_store : forall mm mm' delta vv,
      MWF_real mm ->
      (delta = 156 /\ vv = Vptr bc oc0)
      \/ (delta = 160 /\ exists ab, Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf
                                     = Some ab /\ vv = Vptr ab Ptrofs.zero) ->
      Mem.store Mptr mm bm delta vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' delta vv M Hcase Hst.
    assert (Hd : delta = 156 \/ delta = 160) by (destruct Hcase as [[-> _] | [-> _]]; auto).
    assert (Hoth : forall ch b ofs,
               b <> bm \/ ofs + size_chunk ch <= delta \/ delta + 4 <= ofs ->
               Mem.load ch mm' b ofs = Mem.load ch mm b ofs).
    { intros ch b ofs Hdis. eapply Mem.load_store_other; [ exact Hst | ].
      change (size_chunk Mptr) with 4. exact Hdis. }
    destruct M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb)
                   & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                   & R11 & R12 & R13 & R14 & (R15 & Raud)).
    split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split;
      [ | split; [ | split; [ | split; [ | split; [ | split ]]]]]]]]]]]]]].
    - (* R0 *)
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ eapply Mem.store_valid_block_1; eauto | ].
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros gb Hfs. eapply Mem.store_valid_block_1; [ exact Hst | exact (Vgms _ Hfs) ].
      + intros b Hb. eapply Mem.store_valid_block_1; [ exact Hst | exact (Vsafe _ Hb) ].
      + intros gb Hfs. eapply Mem.store_valid_block_1; [ exact Hst | exact (Vgt _ Hfs) ].
      + intros tb Hfs. eapply Mem.store_valid_block_1; [ exact Hst | exact (Vtb _ Hfs) ].
      + intros gid kb Hgid Hfs. eapply Mem.store_valid_block_1;
          [ exact Hst | exact (Vkt _ _ Hgid Hfs) ].
      + rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). exact Hnb.
    - (* R1 *)
      intros v Hld. apply R1. rewrite <- Hld. symmetry. apply Hoth.
      right; left. change (size_chunk Mint16unsigned) with 2. lia.
    - (* R2 *)
      intros b' o' Hld. destruct Hcase as [[-> ->] | [-> _]].
      + rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
        cbn in Hld. injection Hld as <- <-. split; reflexivity.
      + apply R2. rewrite <- Hld. symmetry. apply Hoth.
        right; left. change (size_chunk Mptr) with 4. lia.
    - (* R3 *)
      intros v Hld. apply R3. rewrite <- Hld. symmetry. apply Hoth. left. exact Hbc_bm.
    - (* R4 *)
      intros av Hld. apply R4. rewrite <- Hld. symmetry. apply Hoth.
      right; left. change (size_chunk Mint32) with 4. lia.
    - (* R5 *)
      intros gb b o Hfs Hld. eapply R5; [ exact Hfs | ].
      change (Mem.loadv Mptr mm' (Vptr gb Ptrofs.zero))
        with (Mem.load Mptr mm' gb 0) in Hld.
      change (Mem.loadv Mptr mm (Vptr gb Ptrofs.zero)) with (Mem.load Mptr mm gb 0).
      rewrite <- Hld. symmetry. apply Hoth. left. exact (proj1 (Hgms_blk _ Hfs)).
    - (* R6: every chase root ends at or below 156 *)
      intros fld delta' b' o' Hmem Hfo Hld.
      pose proof (chase_root_below_156 _ _ Hmem Hfo) as Hlt.
      eapply R6; [ exact Hmem | exact Hfo | ].
      unfold Mem.loadv in Hld |- *.
      rewrite <- Hld. symmetry. apply Hoth. right; left.
      change (size_chunk Mptr) with 4.
      assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
      rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by lia. lia.
    - (* R7 *)
      intros b ofs b' o' Hs Hld. apply (R7 b ofs b' o' Hs).
      unfold Mem.loadv in Hld |- *. rewrite <- Hld. symmetry. apply Hoth.
      left. exact (HSafeB_not_bm _ Hs).
    - (* R8 *)
      intros gb v Hfs Hld. apply (R8 gb v Hfs).
      rewrite <- Hld. symmetry. apply Hoth. left. exact (proj1 (Hgtimer_blk _ Hfs)).
    - (* R9 *)
      intros tb ofs v Hfs Hld. apply (R9 tb ofs v Hfs).
      rewrite <- Hld. symmetry. apply Hoth. left. exact (proj1 (Htable_blk _ Hfs)).
    - (* R10 *)
      intros gid kb ofs v Hgid Hfs Hld. apply (R10 gid kb ofs v Hgid Hfs).
      rewrite <- Hld. symmetry. apply Hoth. left. exact (proj1 (Hktab_blk _ _ Hgid Hfs)).
    - (* R11 *)
      intros ab b o Hfs Hld. destruct Hcase as [[-> _] | [-> (ab0 & Hfs0 & ->)]].
      + apply (R11 ab b o Hfs). rewrite <- Hld. symmetry. apply Hoth.
        right; right. lia.
      + rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
        cbn in Hld. injection Hld as <- <-.
        rewrite Hfs in Hfs0. injection Hfs0 as ->. split; reflexivity.
    - (* R12 *)
      intros ab ofs b' o' Hfs Hld. apply (R12 ab ofs b' o' Hfs).
      rewrite <- Hld. symmetry. apply Hoth. left. exact (proj1 (R14 _ Hfs)).
    - (* R13 *)
      intros ab bt ot mb mo Hfs H1 H2. apply (R13 ab bt ot mb mo Hfs).
      + rewrite <- H1. symmetry. apply Hoth. left. exact (proj1 (R14 _ Hfs)).
      + rewrite <- H2. symmetry. apply Hoth. right; left.
        change (size_chunk Mptr) with 4. lia.
    - (* R14 *)
      intros ab Hfs. destruct (R14 ab Hfs) as (A1 & A2 & A3 & A4).
      exact (conj A1 (conj A2 (conj A3 (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ A4)))).
    - (* R15 *)
      split; [ exact R15 | ].
      apply (maud_w_store_other _ _ _ _ _ _ _ Hst); [ | exact Raud ].
      intros H. exact (proj1 (R15 _ H) eq_refl).
  Qed.

  (* ---------------- Hmwf_input ---------------- *)
  Lemma mwf_real_input : forall mm mm' vv,
      MWF_real mm -> Int.and vv (Int.repr 2) = Int.zero ->
      Mem.store Mint16unsigned mm bm 2 (Vint vv) = Some mm' -> MWF_real mm'.
  Proof.
    intros mm mm' vv M Hclr Hst.
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - (* R1: the stored value itself is A-clear (zero_ext keeps bit 1) *)
      intros v Hld.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      cbn in Hld. injection Hld as <-.
      rewrite and2_zero_ext16. exact Hclr.
    - (* the pinned row cells: all disjoint from [2,4) *)
      intros ch0 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | ].
      destruct Hrow as [ [Eb Hcell] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. right. unfold bm_row_cell in Hcell.
        change (size_chunk Mint16unsigned) with 2. lia.
      + subst b. left. exact Hbc_bm.
      + left. exact (proj1 (Hgms_blk _ Hfs)).
      + left. exact (proj1 (Hgtimer_blk _ Hfs)).
      + left. exact (proj1 (Htable_blk _ Hfs)).
      + destruct Hkt as (gid & Hgid & Hfs).
        left. exact (proj1 (Hktab_blk _ _ Hgid Hfs)).
      + left. exact (proj1 (mwf_real_anim_blk _ _ M Hab)).
    - (* R7 *)
      intros b ofs b' o' Hs Hld.
      destruct M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other;
        [ exact Hst | left; exact (HSafeB_not_bm _ Hs) ].
    - exact (maud_w_store_other _ _ _ _ _ _ _ Hst (mwf_real_aud_bm _ M)).
  Qed.

  (* ---------------- Hmwf_glob ---------------- *)

  Lemma stored_globals_not_gms :
    mem_id mario._gMarioState stored_globals = false.
  Proof. vm_compute. reflexivity. Qed.

  Lemma stored_globals_not_gtimer :
    mem_id interaction._gGlobalTimer stored_globals = false.
  Proof. vm_compute. reflexivity. Qed.

  Lemma stored_globals_not_itab :
    mem_id interaction._sInteractionHandlers stored_globals = false.
  Proof. vm_compute. reflexivity. Qed.

  (* the censused stored globals and the knockback tables are disjoint
     ident lists (vm per table symbol). *)
  Lemma stored_globals_not_ktab : forall gid,
      mem_id gid knockback_table_ids = true ->
      mem_id gid stored_globals = false.
  Proof.
    intros gid H.
    unfold mem_id in H; cbn [existsb] in H.
    repeat (apply Bool.orb_true_iff in H as [E | H];
            [ apply Pos.eqb_eq in E; subst gid; vm_compute; reflexivity | ]).
    discriminate H.
  Qed.

  Lemma stored_globals_not_aud : forall gid,
      mem_id gid stored_globals = true -> mem_id gid maud_ids = false.
  Proof.
    intros gid Hg.
    assert (T : forallb (fun g => negb (mem_id g maud_ids)) stored_globals = true)
      by (vm_compute; reflexivity).
    unfold mem_id in Hg. apply existsb_exists in Hg as (g & Hin & E).
    apply Pos.eqb_eq in E. subst g.
    apply negb_true_iff. exact (proj1 (forallb_forall _ _) T gid Hin).
  Qed.

  Lemma mwf_real_glob : forall gid, mem_id gid stored_globals = true ->
      forall bg, Genv.find_symbol (lp_ge lp) gid = Some bg ->
        bg <> bm /\
        (forall mm mm' ch0 (d : Z) vv,
            MWF_real mm -> Mem.store ch0 mm bg d vv = Some mm' -> MWF_real mm').
  Proof.
    intros gid Hgid bg Hfs.
    destruct (Hglob_blk _ _ Hgid Hfs) as (Hbm & Hbc & Hsafe).
    split; [ exact Hbm | ].
    intros mm mm' ch0 d vv M Hst.
    assert (Hgms_ne : forall gb,
        Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb -> bg <> gb).
    { intros gb Hfs2.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 ].
      intro E. subst gid. rewrite stored_globals_not_gms in Hgid.
      discriminate Hgid. }
    assert (Hgt_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
        bg <> gb).
    { intros gb Hfs2.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 ].
      intro E. subst gid. rewrite stored_globals_not_gtimer in Hgid.
      discriminate Hgid. }
    assert (Hitab_ne : forall gb,
        Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some gb ->
        bg <> gb).
    { intros gb Hfs2.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 ].
      intro E. subst gid. rewrite stored_globals_not_itab in Hgid.
      discriminate Hgid. }
    assert (Hktab_ne : forall gid2 kb,
        mem_id gid2 knockback_table_ids = true ->
        Genv.find_symbol (lp_ge lp) gid2 = Some kb -> bg <> kb).
    { intros gid2 kb Hg2 Hfs2.
      eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hfs2 ].
      intro E. subst gid2.
      rewrite (stored_globals_not_ktab _ Hg2) in Hgid.
      discriminate Hgid. }
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. congruence.
      + subst b. congruence.
      + intro E. exact (Hgms_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hgt_ne _ Hfs2 (eq_sym E)).
      + intro E. exact (Hitab_ne _ Hfs2 (eq_sym E)).
      + destruct Hkt as (gid2 & Hg2 & Hfs2).
        intro E. exact (Hktab_ne _ _ Hg2 Hfs2 (eq_sym E)).
      + intro E. subst b.
        eapply Genv.global_addresses_distinct; [ | exact Hfs | exact Hab | reflexivity ].
        intro E2. subst gid. rewrite stored_globals_not_anim in Hgid.
        discriminate Hgid.
    - intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs).
      cbn in Hld |- *. rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      intro E. subst b. exact (Hsafe Hs).
    - exact (maud_w_store_other _ _ _ _ _ _ _ Hst
               (maud_sym _ gid bg (stored_globals_not_aud _ Hgid) Hfs)).
  Qed.

  (* ---------------- Hmwf_chase ---------------- *)
  Lemma mwf_real_chase : forall mm ch bsafe (d : Z) vv mm',
      MWF_real mm -> SafeB bsafe ->
      (forall bb oo, vv <> Vptr bb oo) ->
      Mem.store ch mm bsafe d vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm ch bsafe d vv mm' M Hsb Hnoptr Hst.
    assert (Hsbm : bsafe <> bm) by exact (HSafeB_not_bm _ Hsb).
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. congruence.
      + subst b. intro E. subst bsafe. exact (HSafeB_not_bc Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Hgms_blk _ Hfs2)) Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Hgtimer_blk _ Hfs2)) Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Htable_blk _ Hfs2)) Hsb).
      + destruct Hkt as (gid & Hgid & Hfs2).
        intro E. subst b. exact (proj2 (proj2 (Hktab_blk _ _ Hgid Hfs2)) Hsb).
      + intro E. subst b.
        exact (proj1 (proj2 (proj2 (mwf_real_anim_blk _ _ M Hab))) Hsb).
    - (* R7: a non-pointer store cannot forge a chase pointer *)
      intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      cbn in Hld.
      destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ Hst Hld)
        as [ (Evv & _) | Hdis ].
      + exfalso. exact (Hnoptr _ _ Evv).
      + apply (R7 b ofs b' o' Hs). cbn.
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | exact Hdis ].
    - exact (maud_w_store_other _ _ _ _ _ _ _ Hst (mwf_real_aud_safe _ _ M Hsb)).
  Qed.

  (* the chase-PTR store row: a store of a SafeB-IF-POINTER value into a
     SafeB block (sma stores targetAnim -- a chased SafeB pointer -- into
     o->...curAnim).  Same skeleton as mwf_real_chase; only R7's
     same-cell case changes: the stored pointer IS SafeB by premise. *)
  Lemma mwf_real_chase_ptr : forall mm ch bsafe (d : Z) vv mm',
      MWF_real mm -> SafeB bsafe ->
      (forall bb oo, vv = Vptr bb oo -> SafeB bb) ->
      Mem.store ch mm bsafe d vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm ch bsafe d vv mm' M Hsb Hsafe Hst.
    assert (Hsbm : bsafe <> bm) by exact (HSafeB_not_bm _ Hsb).
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. congruence.
      + subst b. intro E. subst bsafe. exact (HSafeB_not_bc Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Hgms_blk _ Hfs2)) Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Hgtimer_blk _ Hfs2)) Hsb).
      + intro E. subst b. exact (proj2 (proj2 (Htable_blk _ Hfs2)) Hsb).
      + destruct Hkt as (gid & Hgid & Hfs2).
        intro E. subst b. exact (proj2 (proj2 (Hktab_blk _ _ Hgid Hfs2)) Hsb).
      + intro E. subst b.
        exact (proj1 (proj2 (proj2 (mwf_real_anim_blk _ _ M Hab))) Hsb).
    - (* R7: the stored pointer, when loaded back, is SafeB by premise *)
      intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      cbn in Hld.
      destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ Hst Hld)
        as [ (Evv & _) | Hdis ].
      + exact (Hsafe _ _ Evv).
      + apply (R7 b ofs b' o' Hs). cbn.
        rewrite <- Hld. symmetry.
        eapply Mem.load_store_other; [ exact Hst | exact Hdis ].
    - exact (maud_w_store_other _ _ _ _ _ _ _ Hst (mwf_real_aud_safe _ _ M Hsb)).
  Qed.

  (* ---- the CAPSTONE WRAPPER ROWS, discharged (the P5 payoff): the two
     rows the re-rooted frame wrapper carries about the root body's own
     stores.  Until 2026-06-10 both were ASSUMED at the live capstone. ---- *)

  (* Hchase_safe: the _marioObj chase-root row, restated without the
     add-zero normal form (the wrapper's shape).  Pure projection of R6. *)
  Lemma mwf_real_chase_safe : forall delta m b' o',
      field_offset (prog_comp_env mario.prog) mario._marioObj
        mario_state_members = OK (delta, Full) ->
      MWF_real m ->
      Mem.loadv Mptr m (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
      SafeB b'.
  Proof.
    intros delta m b' o' Hfo HM Hld.
    eapply (mwf_real_chase_root mario._marioObj delta m b' o');
      [ vm_compute; reflexivity | exact Hfo | exact HM
      | rewrite Ptrofs.add_zero_l; exact Hld ].
  Qed.

  (* Hstore_safe: the two REAL body stores of f_execute_mario_action
     (prov_ok pins the Sassign to store1/store2), executed with the
     SafeB provenance the walk carries for _t'49/_t'13, preserve
     ctl_a_clear (= the capstone's NoA_real) and MWF_real.
       - the target block is the temp's block (store1_loc_is_t49_lp /
         store2_loc_is_t13_lp), SafeB by the carried gate;
       - the stored value is a Vint (store1: any source cast to tshort
         is i2i; store2: the RHS is Econst_int 0; bitfield carriers
         store Vint by construction) -- so mwf_real_chase applies and
         R7 survives via load_pointer_store;
       - ctl_a_clear m' then follows from MWF_real m' (mwf_real_ctl). *)
  Lemma mwf_real_store_safe :
    forall e le m a1 a2 tr le' m' out,
      ctl_a_clear m bm -> MWF_real m ->
      RealFrameValue.prov_ok (Sassign a1 a2) ->
      (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
      (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
      exec_stmt function_entry2 (lp_ge lp) e le m (Sassign a1 a2) tr le' m' out ->
      ctl_a_clear m' bm /\ MWF_real m'.
  Proof.
    intros e le m a1 a2 tr le' m' out Hno HM Hck T49 T13 Hexec.
    cbn [RealFrameValue.prov_ok] in Hck.
    assert (HM' : MWF_real m').
    { destruct Hck as [ [Ha1 Ha2] | [Ha1 Ha2] ]; subst a1 a2;
        inversion Hexec; subst.
      - (* store1: halfword store through _t'49 into its SafeB block *)
        match goal with
        | Hlv : eval_lvalue _ _ _ _ store1_lval _ _ _ |- _ =>
            apply store1_loc_is_t49_lp in Hlv as (dd & Hle)
        end.
        pose proof (T49 _ _ Hle) as Hsafe.
        (* the cast to tshort makes the stored value a Vint *)
        match goal with
        | Hca : sem_cast _ (typeof store1_rval) (typeof store1_lval) _
                  = Some _ |- _ =>
            apply sem_cast_tint_tshort_vint in Hca as (vi & ->)
        end.
        match goal with
        | Hal : assign_loc _ (typeof store1_lval) _ _ _ _ _ _ |- _ =>
            inversion Hal; subst
        end.
        + (* By_value: a Vint store into the SafeB block *)
          match goal with
          | Hst : Mem.storev _ _ (Vptr _ _) _ = Some m' |- _ => cbn in Hst
          end.
          eapply mwf_real_chase; [ exact HM | exact Hsafe | | eassumption ].
          intros bb oo Heq; discriminate Heq.
        + (* bitfield: the carrier store is a Vint store
             (the By_copy case is auto-refuted by inversion: v = Vint vi) *)
          match goal with
          | Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ =>
              inversion Hsb; subst
          end.
          match goal with
          | Hst : Mem.storev _ _ (Vptr _ _) (Vint _) = Some m' |- _ =>
              cbn in Hst
          end.
          eapply mwf_real_chase; [ exact HM | exact Hsafe | | eassumption ].
          intros bb oo Heq; discriminate Heq.
      - (* store2: word store of Vint 0 through _t'13 *)
        match goal with
        | Hlv : eval_lvalue _ _ _ _ store2_lval _ _ _ |- _ =>
            apply store2_loc_is_t13_lp in Hlv as (dd & Hle)
        end.
        pose proof (T13 _ _ Hle) as Hsafe.
        (* the RHS is Econst_int: it evaluates only to Vint 0 *)
        match goal with
        | Hev : eval_expr _ _ _ _ store2_rval _ |- _ =>
            unfold store2_rval in Hev;
            inversion Hev; subst;
            [ | match goal with
                | Hx : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ =>
                    inversion Hx
                end ]
        end.
        match goal with
        | Hca : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
            pose proof (sem_cast_vint_not_vptr _ _ _ _ _ Hca) as Hnp
        end.
        match goal with
        | Hal : assign_loc _ (typeof store2_lval) _ _ _ _ _ _ |- _ =>
            inversion Hal; subst
        end.
        + (* By_value *)
          match goal with
          | Hst : Mem.storev _ _ (Vptr _ _) _ = Some m' |- _ => cbn in Hst
          end.
          eapply mwf_real_chase; [ exact HM | exact Hsafe | | eassumption ].
          exact Hnp.
        + (* By_copy: the stored value is a Vptr, refuted by Hnp *)
          exfalso. eapply Hnp; reflexivity.
        + (* bitfield: the carrier store is a Vint store *)
          match goal with
          | Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ =>
              inversion Hsb; subst
          end.
          match goal with
          | Hst : Mem.storev _ _ (Vptr _ _) (Vint _) = Some m' |- _ =>
              cbn in Hst
          end.
          eapply mwf_real_chase; [ exact HM | exact Hsafe | | eassumption ].
          intros bb oo Heq; discriminate Heq.
    }
    split; [ | exact HM' ].
    intros bc' oc' v Hld156 Hldbtn.
    pose proof HM' as (_ & _ & R2 & R3 & _).
    destruct (R2 _ _ Hld156) as [Eb Eo]; subst bc' oc'.
    exact (R3 _ Hldbtn).
  Qed.

  (* the LOCAL-STORE row: a store into a fully watched-disjoint block b0 (a
     function stack local: b0 <> bm, b0 <> bc, ~SafeB b0, b0 distinct from
     every find_symbol global) preserves MWF_real.  Every MWF_real row reads
     bm / bc / gMarioState / gGlobalTimer / a SafeB block -- all <> b0 -- so
     each load is store_other and the row transfers unchanged.  This is the
     Hls_real brick the wwalk engine's Tier-2 indexed-local-store AND the
     out-param (oc) arm consume; the b0 <> bc premise is supplied at the
     capstone from local_blk's global clause + bc's symbol grounding (bc is
     the static controller block). *)
  Lemma mwf_real_local_store : forall mm ch b0 (d : Z) vv mm',
      MWF_real mm ->
      b0 <> bm -> b0 <> bc -> ~ SafeB b0 ->
      (forall gid bg, Genv.find_symbol (lp_ge lp) gid = Some bg -> b0 <> bg) ->
      Mem.store ch mm b0 d vv = Some mm' -> MWF_real mm'.
  Proof.
    intros mm ch b0 d vv mm' M Hbm Hbc HnS Hglob Hst.
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - (* R0 validity is monotone under store *)
      intros b Hv. eapply Mem.store_valid_block_1; eauto.
    - (* R1 input_a_clear: bm's input cell is untouched (b0 <> bm) *)
      intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left; congruence ].
    - (* the watched cells (bm / bc / gMarioState / gGlobalTimer) are all
         in blocks <> b0, so their loads transfer unchanged *)
      intros ch1 b ofs v Hrow Hld.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      destruct Hrow as [ [Eb _] | [ Eb | [ Hfs2 | [ Hfs2 | [ Hfs2 | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. congruence.
      + subst b. congruence.
      + apply not_eq_sym. exact (Hglob _ _ Hfs2).
      + apply not_eq_sym. exact (Hglob _ _ Hfs2).
      + apply not_eq_sym. exact (Hglob _ _ Hfs2).
      + destruct Hkt as (gid & _ & Hfs2).
        apply not_eq_sym. exact (Hglob _ _ Hfs2).
      + apply not_eq_sym. exact (Hglob _ _ Hab).
    - (* R7: SafeB blocks are <> b0 (b0 is not SafeB), so their loads are
         unchanged and SafeB-closure transfers *)
      intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs). cbn in Hld |- *.
      rewrite <- Hld. symmetry.
      eapply Mem.load_store_other; [ exact Hst | left ].
      intro E. subst b. exact (HnS Hs).
    - apply (maud_w_store_other _ _ _ _ _ _ _ Hst).
      intros (g & _ & Hg). exact (Hglob _ _ Hg eq_refl).
  Qed.

  (* ---------------- Hmwf_umbi ---------------- *)
  Lemma mwf_real_umbi : forall mm mm',
      MWF_real mm ->
      Mem.unchanged_on (fun b o => ~ umbi_footprint bm b o) mm mm' ->
      input_a_clear mm' bm -> MWF_real mm'.
  Proof.
    intros mm mm' M Hunch Hinp'.
    pose proof M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & _) & _).
    apply (MWF_real_transfer mm mm'); [ .. | exact M ].
    - intros b Hv. eapply Mem.valid_block_unchanged_on; eauto.
    - exact Hinp'.
    - intros ch b ofs v Hrow Hld.
      assert (Vb : Mem.valid_block mm b).
      { destruct Hrow as [ [Eb _] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ];
          [ subst b; exact Vbm | subst b; exact Vbc
            | exact (Vgms _ Hfs) | exact (Vgt _ Hfs) | exact (Vtb _ Hfs)
            | destruct Hkt as (gid & Hgid & Hfs); exact (Vkt _ _ Hgid Hfs)
            | exact (proj2 (proj2 (proj2 (mwf_real_anim_blk _ _ M Hab)))) ]. }
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1; [ exact Hunch | exact Vb | ].
      intros i Hi. unfold umbi_footprint.
      destruct Hrow as [ [Eb Hcell] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ].
      + subst b. intros [_ Hor]. unfold bm_row_cell in Hcell. lia.
      + subst b. intros [E _]. exact (Hbc_bm E).
      + intros [E _]. exact (proj1 (Hgms_blk _ Hfs) E).
      + intros [E _]. exact (proj1 (Hgtimer_blk _ Hfs) E).
      + intros [E _]. exact (proj1 (Htable_blk _ Hfs) E).
      + destruct Hkt as (gid & Hgid & Hfs).
        intros [E _]. exact (proj1 (Hktab_blk _ _ Hgid Hfs) E).
      + intros [E _]. exact (proj1 (mwf_real_anim_blk _ _ M Hab) E).
    - intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs). cbn in Hld |- *.
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1; [ exact Hunch | exact (Vsafe _ Hs) | ].
      intros i _ [E _]. exact (HSafeB_not_bm _ Hs E).
    - apply (mwf_real_aud_keep _ _ M). intros ch b z _ (Nb & _ & _ & V).
      eapply Mem.load_unchanged_on_1; [ exact Hunch | exact V | ].
      intros i _ [E _]. exact (Nb E).
  Qed.

  (* ---------------- Hmwf_entry ---------------- *)
  Lemma mwf_real_entry : forall f vargs m e le m1,
      function_entry2 (lp_ge lp) f vargs m e le m1 ->
      MWF_real m -> MWF_real m1.
  Proof.
    intros f vargs m e le m1 Hentry M.
    pose proof M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & _) & _).
    assert (Hunch : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m1)
      by (eapply FieldNonInterference.function_entry2_unchanged_on; eauto).
    apply (MWF_real_transfer m m1); [ .. | exact M ].
    - intros b Hv. eapply Mem.valid_block_unchanged_on; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1;
        [ exact Hunch | exact Vbm | intros; exact Vbm ].
    - intros ch b ofs v Hrow Hld.
      assert (Vb : Mem.valid_block m b).
      { destruct Hrow as [ [Eb _] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ];
          [ subst b; exact Vbm | subst b; exact Vbc
            | exact (Vgms _ Hfs) | exact (Vgt _ Hfs) | exact (Vtb _ Hfs)
            | destruct Hkt as (gid & Hgid & Hfs); exact (Vkt _ _ Hgid Hfs)
            | exact (proj2 (proj2 (proj2 (mwf_real_anim_blk _ _ M Hab)))) ]. }
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1;
        [ exact Hunch | exact Vb | intros; exact Vb ].
    - intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs). cbn in Hld |- *.
      rewrite <- Hld. symmetry.
      eapply Mem.load_unchanged_on_1;
        [ exact Hunch | exact (Vsafe _ Hs) | intros; exact (Vsafe _ Hs) ].
    - apply (mwf_real_aud_keep _ _ M). intros ch b z _ (_ & _ & _ & V).
      eapply Mem.load_unchanged_on_1; [ exact Hunch | exact V | intros; exact V ].
  Qed.

  (* ---------------- Hmwf_free ---------------- *)

  Lemma free_list_load_2 : forall l m m',
      Mem.free_list m l = Some m' ->
      forall ch b ofs v, Mem.load ch m' b ofs = Some v ->
                         Mem.load ch m b ofs = Some v.
  Proof.
    induction l as [ | [[b0 lo] hi] l IH ]; intros m m' Hfl ch b ofs v Hld.
    - cbn in Hfl. inv Hfl. exact Hld.
    - cbn in Hfl.
      destruct (Mem.free m b0 lo hi) as [m2|] eqn:E; [ | discriminate ].
      eapply Mem.load_free_2; [ exact E | ].
      eapply IH; [ exact Hfl | exact Hld ].
  Qed.

  Lemma free_list_valid_1 : forall l m m',
      Mem.free_list m l = Some m' ->
      forall b, Mem.valid_block m b -> Mem.valid_block m' b.
  Proof.
    induction l as [ | [[b0 lo] hi] l IH ]; intros m m' Hfl b Hv.
    - cbn in Hfl. inv Hfl. exact Hv.
    - cbn in Hfl.
      destruct (Mem.free m b0 lo hi) as [m2|] eqn:E; [ | discriminate ].
      eapply IH; [ exact Hfl | ].
      eapply Mem.valid_block_free_1; eauto.
  Qed.

  Lemma mwf_real_free : forall m2 m3 l,
      Mem.free_list m2 l = Some m3 -> MWF_real m2 -> MWF_real m3.
  Proof.
    intros m2 m3 l Hfl M.
    apply (MWF_real_transfer m2 m3); [ .. | exact M ].
    - intros b Hv. eapply free_list_valid_1; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      eapply free_list_load_2; eauto.
    - intros ch b ofs v _ Hld. eapply free_list_load_2; eauto.
    - intros b ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 b ofs b' o' Hs). cbn in Hld |- *.
      eapply free_list_load_2; eauto.
    - apply maud_w_sub. intros ch b z b' o _ Hld. eapply free_list_load_2; eauto.
  Qed.

  (* ---------------- Hmwf_alloc (the local-vars entry brick) ----------------
     a single Mem.alloc preserves MWF_real: it only adds a fresh block, so every
     watched cell's load is unchanged and every valid block stays valid.
     Discharges ActWriterSurface's HMWF_alloc (consumed per-var by
     alloc_variables_carried at a local-var funcall entry). *)
  Lemma mwf_real_alloc : forall m lo hi m' b,
      Mem.alloc m lo hi = (m', b) -> MWF_real m -> MWF_real m'.
  Proof.
    intros m lo hi m' b Ha M.
    pose proof M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & _) & _).
    apply (MWF_real_transfer m m'); [ .. | exact M ].
    - intros bb Hv. eapply Mem.valid_block_alloc; eauto.
    - intros v Hld. pose proof M as (_ & R1 & _). apply R1.
      rewrite <- Hld. symmetry.
      eapply Mem.load_alloc_unchanged; [ exact Ha | exact Vbm ].
    - intros ch bb ofs v Hrow Hld.
      assert (Vb : Mem.valid_block m bb).
      { destruct Hrow as [ [Eb _] | [ Eb | [ Hfs | [ Hfs | [ Hfs | [ Hkt | Hab ] ] ] ] ] ];
          [ subst bb; exact Vbm | subst bb; exact Vbc
            | exact (Vgms _ Hfs) | exact (Vgt _ Hfs) | exact (Vtb _ Hfs)
            | destruct Hkt as (gid & Hgid & Hfs); exact (Vkt _ _ Hgid Hfs)
            | exact (proj2 (proj2 (proj2 (mwf_real_anim_blk _ _ M Hab)))) ]. }
      rewrite <- Hld. symmetry.
      eapply Mem.load_alloc_unchanged; [ exact Ha | exact Vb ].
    - intros bb ofs b' o' Hs Hld.
      pose proof M as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
      apply (R7 bb ofs b' o' Hs). cbn in Hld |- *.
      rewrite <- Hld. symmetry.
      eapply Mem.load_alloc_unchanged; [ exact Ha | exact (Vsafe _ Hs) ].
    - apply (mwf_real_aud_keep _ _ M). intros ch bb z _ (_ & _ & _ & V).
      eapply Mem.load_alloc_unchanged; [ exact Ha | exact V ].
  Qed.

End MWFReal.
