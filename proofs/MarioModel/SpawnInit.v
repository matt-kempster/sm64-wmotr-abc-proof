(* kept: P5 slices 0-2 -- the init-grounding PRODUCER for the twelve-TU
   bucket-B runtime-layout rows.  Grounds the CHEAP bucket-B hypotheses of
   NoAImpliesNoFlyTwelve (the bc/bm/global-block DISTINCTNESS content, plus
   bm/bc validity and the Hglob_valid discharge path) in Genv.init_mem +
   find_symbol facts about the LINKED program, under an explicit, faithful
   spawn condition `spawn_ok` (design memo: docs/p5-init-grounding-design.md,
   Candidate A).

   Load-bearing status (honest): NOT yet consumed by the capstone.  Each
   capstone distinctness row bundles a `~ SafeB _` conjunct with the
   `<> bm /\ <> bc` conjuncts this file proves; SafeB is concretized in the
   director's slices 3-5, and only then can these lemmas be combined into the
   full rows and swapped in.  What this file establishes is that the bucket-B
   distinctness content is a COROLLARY of the linked AST's symbol table (via
   Genv.global_addresses_distinct + genv_symb_range), not a standalone
   assumption -- and that the spawn condition is non-vacuous modulo the single
   named residual `exists init, Genv.init_mem lp = Some init` (the abstract
   link's init-data well-formedness; not computable from `linked12` alone).

   FAITHFULNESS of spawn_ok's symbol choices:
    - the MarioState array is `level_update._gMarioStates` (a DEFINED 200-byte
      static, generated/level_update.v; mario.v carries only the extern
      pointer `_gMarioState`).  Under `linked12` it wins the varinit merge, so
      `bm` = its symbol block is the faithful choice (memo section 0, R5).
    - the controller struct `bc` is NOT symbol-addressed inside MWF_real (R2/R3
      reach it only through Mario's `controller` pointer cell bm@156).  But the
      real game sets `m->controller = &gControllers[0]`, and
      `mario._gControllers` IS a genuine defined static (generated/mario.v),
      so `bc` = its symbol block, `oc0 = 0`, is the faithful run-consistent
      choice.  This makes Hbc_bm / Hbc_sym provable. *)

From Coq Require Import List.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs
  Ctypes Clight Linking.
From SM64.Generated Require mario level_update interaction mario_actions_moving game_init behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2 MWFReal
  LinkedTwelve.
Import ListNotations.

(* ---------------------------------------------------------------------- *)
(* Slice 0a: the symbol-resolution primitive.  Any TU q with linkorder q lp *)
(* contributes each of its defined symbols (gvar OR gfun) to lp's genv --   *)
(* the gvar analogue of SymbolicLinking.linkorder_resolves_internal.  lp    *)
(* stays abstract; the only computation is the caller's per-TU defmap       *)
(* lookup.                                                                  *)
(* ---------------------------------------------------------------------- *)

Lemma linkorder_resolves_symbol :
  forall (lp q : Clight.program) (id : ident) (gd : globdef Clight.fundef type),
    linkorder q lp ->
    (prog_defmap q) ! id = Some gd ->
    exists b, Genv.find_symbol (globalenv lp) id = Some b.
Proof.
  intros lp q id gd LOq Hdm.
  Local Transparent Linker_program.
  unfold linkorder, Linker_program, linkorder_program in LOq.
  destruct LOq as [LOast _].
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hdm) as (gd' & Hgd' & _).
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd'.
  destruct Hgd' as (b & Hsym & _). exists b. exact Hsym.
Qed.

(* the two per-TU defmap lookups (the only vm computations here) *)
Lemma lvl_defmap_gMarioStates :
  (prog_defmap level_update.prog) ! level_update._gMarioStates
    = Some (Gvar level_update.v_gMarioStates).
Proof. vm_compute. reflexivity. Qed.

Lemma mario_defmap_gControllers :
  (prog_defmap mario.prog) ! mario._gControllers
    = Some (Gvar mario.v_gControllers).
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* Slice 0b: the spawn condition (memo Candidate A), decomposed -- three    *)
(* find_symbol equations over the LINKED genv + one init_mem anchor + the   *)
(* controller offset pin.  None of the bucket-B rows appears in it; each is *)
(* DERIVED below.                                                           *)
(* ---------------------------------------------------------------------- *)

Definition spawn_ok (lp : Clight.program) (init : mem)
                    (bm bc : block) (oc0 : ptrofs) : Prop :=
  Genv.init_mem lp = Some init
  /\ Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm
  /\ Genv.find_symbol (lp_ge lp) mario._gControllers        = Some bc
  /\ oc0 = Ptrofs.zero.

(* ---------------------------------------------------------------------- *)
(* Slice 2 (anchor): the symbols resolve, and spawn_ok is satisfiable       *)
(* modulo init_mem success.                                                 *)
(* ---------------------------------------------------------------------- *)

Section SpawnSat.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.

  (* the find_symbol part of spawn_ok holds for EVERY twelve-TU link,
     purely from linkorder (no init_mem needed). *)
  Lemma spawn_symbols_resolve :
    exists bm bc,
      Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm
      /\ Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Proof.
    destruct (linkorder_resolves_symbol lp level_update.prog
                level_update._gMarioStates _
                (linked12_LO_lvl lp H12) lvl_defmap_gMarioStates) as (bm & Hbm).
    destruct (linkorder_resolves_symbol lp mario.prog
                mario._gControllers _
                (linked12_LO_mario lp H12) mario_defmap_gControllers) as (bc & Hbc).
    exists bm, bc. unfold lp_ge. split; assumption.
  Qed.

  (* non-vacuity: the ONLY residual is that the abstract link has an init
     memory.  `exists init, init_mem lp = Some init` is not derivable from
     `linked12` (init_mem of an abstract lp is not computable, and
     init_mem_exists needs the init-data well-formedness of lp's whole
     defmap) -- so it is discharged as an explicit premise, kept honest. *)
  Lemma spawn_ok_sat :
    (exists init, Genv.init_mem lp = Some init) ->
    exists init bm bc oc0, spawn_ok lp init bm bc oc0.
  Proof.
    intros (init & Hinit).
    destruct spawn_symbols_resolve as (bm & bc & Hbm & Hbc).
    exists init, bm, bc, Ptrofs.zero.
    unfold spawn_ok. repeat split; assumption.
  Qed.
End SpawnSat.

(* ---------------------------------------------------------------------- *)
(* Slice 1 + slice-2 validity: the CHEAP injectivity rows and bm/bc         *)
(* validity, for any lp with spawn_ok.  The `~ SafeB _` conjuncts of the    *)
(* capstone distinctness rows are DELIBERATELY absent (slices 3-5).         *)
(* ---------------------------------------------------------------------- *)

Section SpawnRows.
  Variable lp : Clight.program.
  Variable init : mem.
  Variable bm bc : block.
  Variable oc0 : ptrofs.
  Hypothesis Hspawn : spawn_ok lp init bm bc oc0.

  (* ---- pure injectivity (no SafeB): fully discharges capstone rows ---- *)

  Lemma spawn_Hbc_bm : bc <> bm.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _).
    eapply Genv.global_addresses_distinct; [ | exact Hbc | exact Hbm ].
    vm_compute; discriminate.
  Qed.

  Lemma spawn_Hbc_sym :
    exists gid, Genv.find_symbol (lp_ge lp) gid = Some bc.
  Proof.
    destruct Hspawn as (_ & _ & Hbc & _).
    exists mario._gControllers. exact Hbc.
  Qed.

  (* ---- the <> bm /\ <> bc conjuncts of the five distinctness rows ---- *)

  (* Hgms_blk (fixed symbol mario._gMarioState -- the extern POINTER, distinct
     from the level_update array bm and from the controller bc). *)
  Lemma spawn_Hgms_neq : forall gb,
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      gb <> bm /\ gb <> bc.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _). intros gb Hs. split.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbm ];
        vm_compute; discriminate.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbc ];
        vm_compute; discriminate.
  Qed.

  Lemma spawn_Hgtimer_neq : forall gb,
      Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
      gb <> bm /\ gb <> bc.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _). intros gb Hs. split.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbm ];
        vm_compute; discriminate.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbc ];
        vm_compute; discriminate.
  Qed.

  Lemma spawn_Htable_neq : forall tb,
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some tb ->
      tb <> bm /\ tb <> bc.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _). intros tb Hs. split.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbm ];
        vm_compute; discriminate.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbc ];
        vm_compute; discriminate.
  Qed.

  (* Hglob_blk: gid quantified over the censused stored_globals list.  gid
     cannot BE the array/controller symbol (neither is in the list -- vm), so
     global_addresses_distinct applies per conjunct. *)
  Lemma spawn_Hglob_neq : forall gid bg,
      mem_id gid stored_globals = true ->
      Genv.find_symbol (lp_ge lp) gid = Some bg ->
      bg <> bm /\ bg <> bc.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _). intros gid bg Hmem Hs. split.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbm ].
      intro Heq; subst gid; vm_compute in Hmem; discriminate.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbc ].
      intro Heq; subst gid; vm_compute in Hmem; discriminate.
  Qed.

  (* Hktab_blk: gid quantified over knockback_table_ids (MWFReal). *)
  Lemma spawn_Hktab_neq : forall gid kb,
      mem_id gid knockback_table_ids = true ->
      Genv.find_symbol (lp_ge lp) gid = Some kb ->
      kb <> bm /\ kb <> bc.
  Proof.
    destruct Hspawn as (_ & Hbm & Hbc & _). intros gid kb Hmem Hs. split.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbm ].
      intro Heq; subst gid; vm_compute in Hmem; discriminate.
    - eapply Genv.global_addresses_distinct; [ | exact Hs | exact Hbc ].
      intro Heq; subst gid; vm_compute in Hmem; discriminate.
  Qed.

  (* ---- bm/bc validity at the init memory (find_symbol_not_fresh) ---- *)

  Lemma spawn_bm_valid : Mem.valid_block init bm.
  Proof.
    destruct Hspawn as (Hinit & Hbm & _ & _).
    eapply Genv.find_symbol_not_fresh; [ exact Hinit | exact Hbm ].
  Qed.

  Lemma spawn_bc_valid : Mem.valid_block init bc.
  Proof.
    destruct Hspawn as (Hinit & _ & Hbc & _).
    eapply Genv.find_symbol_not_fresh; [ exact Hinit | exact Hbc ].
  Qed.

  (* Hglob_valid AT INIT: every symbol block is valid in the initial memory.
     (The capstone's Hglob_valid ranges over all m with MWF m -- see the
     conditional glob_valid_of_nextbound below and the report's residual.) *)
  Lemma spawn_glob_valid_init : forall gid bg,
      Genv.find_symbol (lp_ge lp) gid = Some bg -> Mem.valid_block init bg.
  Proof.
    destruct Hspawn as (Hinit & _ & _ & _). intros gid bg Hs.
    eapply Genv.find_symbol_not_fresh; [ exact Hinit | exact Hs ].
  Qed.

End SpawnRows.

(* ---------------------------------------------------------------------- *)
(* The Hglob_valid discharge path for an ARBITRARY run memory (not just     *)
(* init).  The capstone states Hglob_valid as `forall m, MWF m -> ...`, but *)
(* MWF_real R0 only carries validity for the SPECIFIC symbols it reads.     *)
(* The general fact needs a `genv_next <= nextblock m` bound (true at init  *)
(* by init_mem_genv_next, run-monotone because every step only grows        *)
(* nextblock).  Stated here as an explicit premise so the discharge path is *)
(* on record; wiring it requires the MWF_real R0 strengthening flagged in   *)
(* the memo (docs/p5-init-grounding-design.md section 5, MEDIUM tier).      *)
(* ---------------------------------------------------------------------- *)

Lemma glob_valid_of_nextbound :
  forall (lp : Clight.program) (m : mem),
    Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock m) ->
    forall gid bg, Genv.find_symbol (lp_ge lp) gid = Some bg ->
                   Mem.valid_block m bg.
Proof.
  intros lp m Hple gid bg Hs. red.
  eapply Plt_Ple_trans; [ eapply Genv.genv_symb_range; exact Hs | exact Hple ].
Qed.

(* the init memory satisfies that nextblock bound (the base case of the
   run-monotone argument), so glob_valid_of_nextbound instantiated at init
   agrees with spawn_glob_valid_init. *)
Lemma init_genv_next_bound :
  forall (lp : Clight.program) (init : mem),
    Genv.init_mem lp = Some init ->
    Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock init).
Proof.
  intros lp init Hinit.
  rewrite <- (Genv.init_mem_genv_next _ Hinit). apply Ple_refl.
Qed.

(* ---------------------------------------------------------------------- *)
(* P5 SLICE 3, REPAIRED 2026-10-19: the consolidated SafeB symbol row.      *)
(*                                                                          *)
(* WHAT IT SAYS.  On the LINKED symbol table, SafeB (the blocks the pointer *)
(* chase may reach) (a) never contains one of the `non_safeb_syms` -- the   *)
(* blocks the proof keeps apart from the chase: Mario's gMarioStates, the   *)
(* controllers, the gMarioState cell, gGlobalTimer, the interaction-handler *)
(* table, the anim DMA list gMarioAnimsBuf, the knockback / landing tables *)
(* and every censused stored global -- and (b) contains sFloorAlignMatrix (align_with_floor stores its        *)
(* address into marioObj->throwMatrix).  From it the seven negative rows and *)
(* the one positive row are DERIVED below.                                  *)
(*                                                                          *)
(* WHY IT IS ONE-DIRECTIONAL (the repair).  It used to be an IFF pinning    *)
(* SafeB's symbol part to the singleton {sFloorAlignMatrix}.  That made     *)
(* MWF_real FALSE of every real gameplay memory: init_mario_from_save_file  *)
(* (mario.c:1874-1879, linked) stores &gPlayerCameraState[0],               *)
(* &gBodyStates[0] and &gMarioAnimsBuf into the chase-root cells            *)
(* statusForCamera / marioBodyState / animList, so R6 forces those symbol   *)
(* blocks into SafeB; and R7 (load closure) then also forces every symbol   *)
(* the real object graph points at -- o->behavior (bhvYellowCoin, ...),      *)
(* collision data, the function pointers inside behavior scripts.  No       *)
(* fixed finite list is right, and none is needed: the consumers only use   *)
(* direction (a) and the one positive fact (b).                              *)
(*                                                                          *)
(* NON-VACUITY: the SafeB of a real memory is the pointer closure of the    *)
(* chase roots (plus sFloorAlignMatrix); R6/R7 hold of it by construction,  *)
(* and (a) is the claim that the closure never reaches a non_safeb_syms     *)
(* block (nothing in the object graph holds &gMarioStates, &gControllers,   *)
(* &gGlobalTimer, ... -- gMarioState / gPlayer1Controller hold them, and    *)
(* neither is itself pointed at).  safeb_wit_sat below is the Qed'd         *)
(* certificate that the row is satisfiable together with arbitrary runtime  *)
(* (>= genv_next) object blocks and any set of permitted symbols.           *)
(* ---------------------------------------------------------------------- *)

Definition non_safeb_syms : list ident :=
  [ level_update._gMarioStates; mario._gControllers; mario._gMarioState;
    interaction._gGlobalTimer; interaction._sInteractionHandlers;
    mario._gMarioAnimsBuf;
    (* 2026-10-20: game_init.c (linked as the 16th TU) initializes these to
       &gControllers[0..2], so they point at a non-SafeB block. *)
    game_init._gPlayer1Controller; game_init._gPlayer2Controller;
    game_init._gPlayer3Controller ]
  ++ stored_globals ++ knockback_table_ids.

(* Standalone (NOT sectioned) so that ALL exports share a UNIFORM explicit
   telescope (lp init bm bc oc0 SafeB) + Hspawn + Hsyms -- a section would
   drop the variables an individual lemma does not use, giving each a
   different arity and breaking the capstone's `exact` applications. *)

(* (d)'s symbols (2026-11-07): behavior_data.c's defined globals -- the
   behavior scripts and their data.  Every script the objects step runs is
   one (WMotRRequiresA/ObjStep.scr_bd, vm). *)
Definition bhv_data_syms : list ident :=
  map fst (filter (fun d => match snd d with
                            | Gvar v => match gvar_init v with nil => false | _ => true end
                            | _ => false end) (prog_defs behavior_data.prog)).

Definition SafeB_syms_ok (lp : Clight.program) (SafeB : block -> Prop) : Prop :=
  (forall id b,
     Genv.find_symbol (lp_ge lp) id = Some b ->
     SafeB b -> mem_id id non_safeb_syms = false)
  /\ (forall b,
     Genv.find_symbol (lp_ge lp) mario_actions_moving._sFloorAlignMatrix = Some b ->
     SafeB b)
  (* (c) 2026-10-19: the cutscene object-pointer globals and gCurrentObject
     are SafeB blocks, so MWF's R7 keeps what they hold SafeB
     (CensusV2.safe_ptr_syms). *)
  /\ (forall id b, mem_id id safe_ptr_syms = true ->
     Genv.find_symbol (lp_ge lp) id = Some b -> SafeB b)
  (* (d) 2026-11-07: behavior_data's globals -- the behavior scripts -- are
     SafeB.  The objects step's VM cells and cursor hold script pointers,
     and its exit re-establishes MWF's R7 there (WMotRRequiresA/ObjExit).
     Held by the chase closure of a real memory (objects point at their
     scripts) and by every witness (no script is a non_safeb_syms symbol,
     bhv_not_nonsafe, vm). *)
  /\ (forall id b, mem_id id bhv_data_syms = true ->
     Genv.find_symbol (lp_ge lp) id = Some b -> SafeB b).

(* accessors (2026-11-07): consumers read SafeB_syms_ok's clauses through
   these, never positionally, so a clause can be added behind them *)
Section SBS.
  Variables (lp : Clight.program) (SafeB : block -> Prop).
  Hypothesis H : SafeB_syms_ok lp SafeB.
  (* (a) a non_safeb_syms symbol is not SafeB *)
  Lemma sbs_neg : forall id b, Genv.find_symbol (lp_ge lp) id = Some b ->
    SafeB b -> mem_id id non_safeb_syms = false.
  Proof. exact (proj1 H). Qed.
  (* (b) sFloorAlignMatrix is SafeB *)
  Lemma sbs_fam : forall b,
    Genv.find_symbol (lp_ge lp) mario_actions_moving._sFloorAlignMatrix = Some b -> SafeB b.
  Proof. exact (proj1 (proj2 H)). Qed.
  (* (c) the safe_ptr_syms are SafeB *)
  Lemma sbs_ptr : forall id b, mem_id id safe_ptr_syms = true ->
    Genv.find_symbol (lp_ge lp) id = Some b -> SafeB b.
  Proof. exact (proj1 (proj2 (proj2 H))). Qed.
  (* (d) behavior_data's globals (the scripts) are SafeB *)
  Lemma sbs_bhv : forall id b, mem_id id bhv_data_syms = true ->
    Genv.find_symbol (lp_ge lp) id = Some b -> SafeB b.
  Proof. exact (proj2 (proj2 (proj2 H))). Qed.
End SBS.

(* the ~SafeB micro-brick: a non_safeb_syms symbol is not SafeB *)
Lemma safeb_of_nonfam_sym :
  forall (lp : Clight.program) (SafeB : block -> Prop),
    SafeB_syms_ok lp SafeB ->
    forall id b,
      Genv.find_symbol (lp_ge lp) id = Some b ->
      mem_id id non_safeb_syms = true ->
      ~ SafeB b.
Proof.
  intros lp SafeB Hsy id b Hs Hin HS.
  rewrite (sbs_neg lp SafeB Hsy _ _ Hs HS) in Hin. discriminate.
Qed.

(* the stored globals and the knockback tables are non_safeb_syms *)
Lemma mem_id_app_l : forall x l1 l2,
    mem_id x l1 = true -> mem_id x (l1 ++ l2) = true.
Proof.
  intros x l1 l2 H. unfold mem_id in *.
  apply existsb_exists in H. apply existsb_exists.
  destruct H as (y & Hin & Heq). exists y.
  split; [ apply in_or_app; left; exact Hin | exact Heq ].
Qed.

Lemma mem_id_app_r : forall x l1 l2,
    mem_id x l2 = true -> mem_id x (l1 ++ l2) = true.
Proof.
  intros x l1 l2 H. unfold mem_id in *.
  apply existsb_exists in H. apply existsb_exists.
  destruct H as (y & Hin & Heq). exists y.
  split; [ apply in_or_app; right; exact Hin | exact Heq ].
Qed.

Lemma non_safeb_stored : forall gid,
    mem_id gid stored_globals = true -> mem_id gid non_safeb_syms = true.
Proof.
  intros gid H. unfold non_safeb_syms.
  apply mem_id_app_r, mem_id_app_l, H.
Qed.

Lemma non_safeb_ktab : forall gid,
    mem_id gid knockback_table_ids = true -> mem_id gid non_safeb_syms = true.
Proof.
  intros gid H. unfold non_safeb_syms.
  apply mem_id_app_r, mem_id_app_r, H.
Qed.

(* ---- the eight rows, each in the EXACT shape of the capstone row it
   replaces, with a uniform (lp init bm bc oc0 SafeB) + Hspawn + Hsyms
   telescope. ---- *)

Lemma safeb_not_bm :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall b, SafeB b -> b <> bm.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms.
  destruct Hspawn as (_ & Hbm & _ & _).
  intros b HS Heq. subst b.
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hbm eq_refl HS).
Qed.

Lemma safeb_not_bc :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    ~ SafeB bc.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms.
  destruct Hspawn as (_ & _ & Hbc & _).
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hbc eq_refl).
Qed.

Lemma sfam_safe :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall gb,
      Genv.find_symbol (lp_ge lp) mario_actions_moving._sFloorAlignMatrix
        = Some gb -> SafeB gb.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms gb Hs.
  exact (sbs_fam lp SafeB Hsyms gb Hs).
Qed.

Lemma gms_blk :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall gb,
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms gb Hs.
  destruct (spawn_Hgms_neq lp init bm bc oc0 Hspawn gb Hs) as (Hnbm & Hnbc).
  split; [exact Hnbm | split; [exact Hnbc | ]].
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hs eq_refl).
Qed.

Lemma gtimer_blk :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall gb,
      Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms gb Hs.
  destruct (spawn_Hgtimer_neq lp init bm bc oc0 Hspawn gb Hs) as (Hnbm & Hnbc).
  split; [exact Hnbm | split; [exact Hnbc | ]].
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hs eq_refl).
Qed.

Lemma table_blk :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall tb,
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some tb ->
      tb <> bm /\ tb <> bc /\ ~ SafeB tb.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms tb Hs.
  destruct (spawn_Htable_neq lp init bm bc oc0 Hspawn tb Hs) as (Hnbm & Hnbc).
  split; [exact Hnbm | split; [exact Hnbc | ]].
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hs eq_refl).
Qed.

Lemma glob_blk :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall gid bg,
      mem_id gid stored_globals = true ->
      Genv.find_symbol (lp_ge lp) gid = Some bg ->
      bg <> bm /\ bg <> bc /\ ~ SafeB bg.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms gid bg Hmem Hs.
  destruct (spawn_Hglob_neq lp init bm bc oc0 Hspawn gid bg Hmem Hs)
    as (Hnbm & Hnbc).
  split; [exact Hnbm | split; [exact Hnbc | ]].
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hs (non_safeb_stored _ Hmem)).
Qed.

Lemma ktab_blk :
  forall (lp : Clight.program) (init : mem) (bm bc : block) (oc0 : ptrofs)
         (SafeB : block -> Prop),
    spawn_ok lp init bm bc oc0 -> SafeB_syms_ok lp SafeB ->
    forall gid kb,
      mem_id gid knockback_table_ids = true ->
      Genv.find_symbol (lp_ge lp) gid = Some kb ->
      kb <> bm /\ kb <> bc /\ ~ SafeB kb.
Proof.
  intros lp init bm bc oc0 SafeB Hspawn Hsyms gid kb Hmem Hs.
  destruct (spawn_Hktab_neq lp init bm bc oc0 Hspawn gid kb Hmem Hs)
    as (Hnbm & Hnbc).
  split; [exact Hnbm | split; [exact Hnbc | ]].
  exact (safeb_of_nonfam_sym lp SafeB Hsyms _ _ Hs (non_safeb_ktab _ Hmem)).
Qed.

(* ---------------------------------------------------------------------- *)
(* NON-VACUITY CERTIFICATE for HSafeB_syms: any runtime object blocks       *)
(* (>= genv_next) plus ANY set of permitted symbols (in particular the      *)
(* chase closure's: gBodyStates, gPlayerCameraState, the                    *)
(* behavior scripts, ...) plus sFloorAlignMatrix satisfies the row.          *)
(* ---------------------------------------------------------------------- *)

Definition SafeB_wit (lp : Clight.program) (objblks : block -> Prop)
  (symok : ident -> Prop) : block -> Prop :=
  fun b => objblks b
        \/ exists id, (symok id \/ id = mario_actions_moving._sFloorAlignMatrix)
                    /\ Genv.find_symbol (lp_ge lp) id = Some b.

Lemma safeb_wit_sat :
  forall (lp : Clight.program) (objblks : block -> Prop) (symok : ident -> Prop),
    (forall b, objblks b -> Plt (Genv.genv_next (lp_ge lp)) b) ->
    (forall id, symok id -> mem_id id non_safeb_syms = false) ->
    (forall id, mem_id id safe_ptr_syms = true -> symok id) ->
    (forall id, mem_id id bhv_data_syms = true -> symok id) ->
    SafeB_syms_ok lp (SafeB_wit lp objblks symok).
Proof.
  intros lp objblks symok Hfresh Hok Hgobj Hbhv. split; [ | split; [ | split ] ].
  - intros id b Hs [Hobj | (id' & Hid' & Hs')].
    + (* objblks b => b >= genv_next, but Hs gives b < genv_next: impossible *)
      exfalso. apply (Plt_strict b).
      eapply Plt_trans; [ eapply Genv.genv_symb_range; exact Hs | apply Hfresh; exact Hobj ].
    + assert (E : id = id') by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hs' ]).
      subst id'. destruct Hid' as [Hk | ->]; [ exact (Hok _ Hk) | vm_compute; reflexivity ].
  - intros b Hs. right. exists mario_actions_moving._sFloorAlignMatrix.
    split; [ right; reflexivity | exact Hs ].
  - intros id b Hg Hs. right. exists id.
    split; [ left; exact (Hgobj id Hg) | exact Hs ].
  - intros id b Hg Hs. right. exists id.
    split; [ left; exact (Hbhv id Hg) | exact Hs ].
Qed.

(* no behavior_data global is a non_safeb_syms symbol (vm) *)
Lemma bhv_not_nonsafe_b : forallb (fun id => negb (mem_id id non_safeb_syms)) bhv_data_syms = true.
Proof. vm_compute. reflexivity. Qed.

(* generic in the list, so no conversion ever unfolds a computed list
   (bhv_data_syms is read off behavior_data.prog: the kernel unfolding it
   hung for hours) *)
Lemma mem_forallb : forall (P : ident -> bool) (l : list ident), forallb P l = true ->
    forall id, mem_id id l = true -> P id = true.
Proof.
  intros P l H id Hm. unfold mem_id in Hm. apply existsb_exists in Hm as (y & Hy & E).
  apply Pos.eqb_eq in E. subst y. exact (proj1 (forallb_forall P l) H id Hy).
Qed.

Lemma bhv_not_nonsafe : forall id,
    mem_id id bhv_data_syms = true -> mem_id id non_safeb_syms = false.
Proof.
  intros id H. apply negb_true_iff.
  exact (mem_forallb (fun id => negb (mem_id id non_safeb_syms)) bhv_data_syms bhv_not_nonsafe_b id H).
Qed.

(* what the witnesses keep out of SafeB: non_safeb_syms and the audio blocks
   load_sequence writes (MWF_real's R15, 2026-12-28).  SafeB_syms_ok itself
   does not ask for the second part. *)
Definition nonsafe_all : list ident := non_safeb_syms ++ maud_ids.

Lemma nonsafe_all_split : forall id, mem_id id nonsafe_all = false ->
    mem_id id non_safeb_syms = false /\ mem_id id maud_ids = false.
Proof.
  intros id H. unfold nonsafe_all, mem_id in *. rewrite existsb_app in H.
  apply orb_false_elim in H. exact H.
Qed.

Lemma nonsafe_all_ns : forall id, mem_id id nonsafe_all = false -> mem_id id non_safeb_syms = false.
Proof. intros id H. exact (proj1 (nonsafe_all_split id H)). Qed.

Lemma bhv_not_nonsafe_all_b : forallb (fun id => negb (mem_id id nonsafe_all)) bhv_data_syms = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bhv_not_nonsafe_all : forall id,
    mem_id id bhv_data_syms = true -> mem_id id nonsafe_all = false.
Proof.
  intros id H. apply negb_true_iff.
  exact (mem_forallb (fun id => negb (mem_id id nonsafe_all)) bhv_data_syms bhv_not_nonsafe_all_b id H).
Qed.

Lemma gobj_not_nonsafe_all : forall id,
    mem_id id safe_ptr_syms = true -> mem_id id nonsafe_all = false.
Proof.
  intros id H. apply negb_true_iff.
  assert (T : forallb (fun id => negb (mem_id id nonsafe_all)) safe_ptr_syms = true)
    by (vm_compute; reflexivity).
  exact (mem_forallb (fun id => negb (mem_id id nonsafe_all)) safe_ptr_syms T id H).
Qed.

(* R15's static half, for a witness-shaped SafeB: fresh object blocks and
   symbols outside nonsafe_all *)
Lemma safeb_wit_aud : forall (lp : Clight.program) (objblks : block -> Prop),
    (forall b, objblks b -> Ple (Genv.genv_next (lp_ge lp)) b) ->
    forall b, maud_blk (lp_ge lp) maud_ids b ->
      ~ SafeB_wit lp objblks (fun id => mem_id id nonsafe_all = false) b.
Proof.
  intros lp objblks Hf b Hb [Ho | (id & Hid & Hs)].
  - destruct Hb as (g & _ & Hs). apply (Plt_strict b).
    eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ Hs) | exact (Hf b Ho) ].
  - refine (maud_sym (lp_ge lp) id b _ Hs Hb).
    destruct Hid as [H | ->]; [ exact (proj2 (nonsafe_all_split id H)) | vm_compute; reflexivity ].
Qed.

(* the gobj symbols are permitted SafeB symbols *)
Lemma gobj_not_nonsafe : forall id,
    mem_id id safe_ptr_syms = true -> mem_id id non_safeb_syms = false.
Proof.
  intros id H. unfold safe_ptr_syms, gobj_syms, bhv_held_syms, spawn_safe_syms, spawn_bhv_syms,
    gfx_safe_syms, print_safe_syms, camera_safe_syms in H.
  cbn [mem_id existsb app] in H.
  repeat (apply orb_true_iff in H as [E | H];
          [ apply Pos.eqb_eq in E; subst id; vm_compute; reflexivity | ]).
  discriminate H.
Qed.

(* the two symbols init_mario_from_save_file stores into chase roots are
   permitted (the case the old singleton iff got wrong).  The third,
   &gMarioAnimsBuf -> m->animList, is NOT a chase root any more: animList is
   pinned to gMarioAnimsBuf by MWF_real R11-R14 and gMarioAnimsBuf is kept
   OUT of SafeB (the anim DMA writes through its bufTarget, and the GOAL-1
   offset-free SafeB stores must not reach its dmaTable/currentAddr cells) *)
Lemma init_mario_syms_permitted :
  mem_id mario._gBodyStates non_safeb_syms = false
  /\ mem_id mario._gPlayerCameraState non_safeb_syms = false.
Proof. vm_compute. auto. Qed.
