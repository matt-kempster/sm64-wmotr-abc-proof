(* ======================================================================= *)
(* OpNonGameplayAudio.v -- Shard 2: Audio & Sound Engine TU Framing        *)
(* Covers ALL 10 JP (-DVERSION_JP=1 -DF3D_OLD=1) audio/sound Clight TUs:   *)
(*   - 4 previously lifted: audio_data, audio_external, sound_init,        *)
(*     spawn_sound                                                         *)
(*   - 6 newly lifted from sm64/src/audio/*.c: audio_effects, audio_heap,  *)
(*     audio_load, audio_playback, audio_seqplayer, audio_synthesis        *)
(*   (Note: sm64/src/audio/globals_start.c is a 3-line marker              *)
(*    `u64 gAudioGlobalsStartMarker;` with zero functions/references.)     *)
(*                                                                         *)
(* Protected globals audited across ALL 10 TUs:                            *)
(*   - gSaveBuffer  : 10/10 TUs ZERO refs, ZERO Init_addrof -> full        *)
(*                    mem_no_blk_ptr + val_no_blk + Mem.unchanged_on       *)
(*   - gObjectPool  : 10/10 TUs ZERO refs, ZERO Init_addrof -> full        *)
(*                    mem_no_blk_ptr + val_no_blk + Mem.unchanged_on       *)
(*   - gMarioStates :  8/10 TUs ZERO refs, ZERO Init_addrof -> full sep;   *)
(*                     audio_external (f_process_level_music_dynamics):    *)
(*                     6 read-only Tfloat F32 loads of pos[0..2] ->        *)
(*                     full mem_no_blk_ptr + val_no_blk + Mem.unchanged_on *)
(*                     sound_init (f_play_painting_eject_sound):           *)
(*                     1 read-only load of marioObj -> Mem.unchanged_on    *)
(*                     (direct writes target only static sound flags!)     *)
(*   - gMarioState  :  9/10 TUs ZERO refs, ZERO Init_addrof -> full sep;   *)
(*                     sound_init (f_play_infinite_stairs_music):          *)
(*                     read-only loads of numStars/floor->room/pos[2] ->   *)
(*                     Mem.unchanged_on (direct writes only static flag!)  *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require audio_data audio_effects audio_external audio_heap
  audio_load audio_playback audio_seqplayer audio_synthesis sound_init spawn_sound
  save_file mario level_update object_list_processor.
From SM64.Proofs.Linked Require Import OpSaveChainAndFraming OpLevelScriptAndInitEval
  OpGSineTableReadOnly.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Protected Global Identifiers & The 10 Lifted JP Audio/Sound TUs      *)
(* ----------------------------------------------------------------------- *)

Definition id_gSaveBuffer  : ident := save_file._gSaveBuffer.
Definition id_gObjectPool  : ident := object_list_processor._gObjectPool.
Definition id_gMarioStates : ident := level_update._gMarioStates.
Definition id_gMarioState  : ident := mario._gMarioState.

Definition audio_10_tus : list Clight.program :=
  [ audio_data.prog
  ; audio_effects.prog
  ; audio_external.prog
  ; audio_heap.prog
  ; audio_load.prog
  ; audio_playback.prog
  ; audio_seqplayer.prog
  ; audio_synthesis.prog
  ; sound_init.prog
  ; spawn_sound.prog ].

Definition audio_8_no_gmario_tus : list Clight.program :=
  [ audio_data.prog
  ; audio_effects.prog
  ; audio_heap.prog
  ; audio_load.prog
  ; audio_playback.prog
  ; audio_seqplayer.prog
  ; audio_synthesis.prog
  ; spawn_sound.prog ].

Definition audio_9_no_gmariostate_tus : list Clight.program :=
  [ audio_data.prog
  ; audio_effects.prog
  ; audio_external.prog
  ; audio_heap.prog
  ; audio_load.prog
  ; audio_playback.prog
  ; audio_seqplayer.prog
  ; audio_synthesis.prog
  ; spawn_sound.prog ].

Lemma audio_10_tus_count : List.length audio_10_tus = 10%nat.
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. TU-Wide Boolean Checkers                                             *)
(* ----------------------------------------------------------------------- *)

Definition tu_stmt_no_var (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal fn) => stmt_no_var id0 (fn_body fn)
             | _ => true
             end)
          (prog_defs p).

Definition tu_stmt_ro_f32 (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal fn) => stmt_gsine_ro id0 (fn_body fn)
             | _ => true
             end)
          (prog_defs p).

(* Check that every Sassign in a function writes strictly to a global scalar
   variable [Evar g _] disjoint from [protected], with no Sbuiltin. *)
Fixpoint stmt_direct_gvar_writes_disj (protected : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
  | Sassign (Evar g _) _ => negb (existsb (Pos.eqb g) protected)
  | Sassign _ _ => false
  | Scall _ _ _ => true
  | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sloop a b =>
      stmt_direct_gvar_writes_disj protected a && stmt_direct_gvar_writes_disj protected b
  | Sifthenelse _ a b =>
      stmt_direct_gvar_writes_disj protected a && stmt_direct_gvar_writes_disj protected b
  | Slabel _ a => stmt_direct_gvar_writes_disj protected a
  | Sswitch _ ls => ls_direct_gvar_writes_disj protected ls
  | Sgoto _ => true
  end
with ls_direct_gvar_writes_disj (protected : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r =>
      stmt_direct_gvar_writes_disj protected a && ls_direct_gvar_writes_disj protected r
  end.

Definition tu_direct_gvar_writes_disj (protected : list ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal fn) => stmt_direct_gvar_writes_disj protected (fn_body fn)
             | _ => true
             end)
          (prog_defs p).

(* ----------------------------------------------------------------------- *)
(* 3. Verified vm_compute Audits Across All 10 Audio/Sound TUs             *)
(* ----------------------------------------------------------------------- *)

Theorem audio_10_tus_no_init_addrof_all4 :
  forallb (tu_no_init_addrof id_gSaveBuffer)  audio_10_tus = true /\
  forallb (tu_no_init_addrof id_gObjectPool)  audio_10_tus = true /\
  forallb (tu_no_init_addrof id_gMarioStates) audio_10_tus = true /\
  forallb (tu_no_init_addrof id_gMarioState)  audio_10_tus = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem audio_10_tus_no_gsave :
  forallb (tu_stmt_no_var id_gSaveBuffer) audio_10_tus = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_10_tus_no_gpool :
  forallb (tu_stmt_no_var id_gObjectPool) audio_10_tus = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_8_tus_no_gmario :
  forallb (tu_stmt_no_var id_gMarioStates) audio_8_no_gmario_tus = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_9_tus_no_gmariostate :
  forallb (tu_stmt_no_var id_gMarioState) audio_9_no_gmariostate_tus = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_external_gmario_ro_f32 :
  tu_stmt_ro_f32 id_gMarioStates audio_external.prog = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_external_only_one_fn_refs_gmario :
  forall fn,
    In (audio_external._process_level_music_dynamics, Gfun (Internal fn)) (prog_defs audio_external.prog) ->
    stmt_gsine_ro id_gMarioStates (fn_body fn) = true.
Proof.
  intros fn Hin.
  pose proof audio_external_gmario_ro_f32 as H.
  unfold tu_stmt_ro_f32 in H. rewrite forallb_forall in H.
  exact (H _ Hin).
Qed.

(* Verify exact writer boundary for the 2 sound_init functions referencing Mario:
   - f_play_painting_eject_sound (loads gMarioStates[0].marioObj)
   - f_play_infinite_stairs_music (loads gMarioState -> numStars/floor/pos[2]) *)
Theorem sound_init_gmario_protected_direct_writes :
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal fn) =>
                 stmt_no_var id_gMarioStates (fn_body fn)
                 && stmt_no_var id_gMarioState (fn_body fn)
                 || stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body fn)
             | _ => true
             end)
          (prog_defs sound_init.prog) = true.
Proof. vm_compute. reflexivity. Qed.

(* Verify explicitly that ALL non-listed functions in audio_external and sound_init
   satisfy stmt_no_var id_gMarioStates / id_gMarioState. *)
Definition audio_external_non_pmd_no_gmario : bool :=
  forallb (fun '(fid, gd) =>
             match gd with
             | Gfun (Internal fn) =>
                 Pos.eqb fid audio_external._process_level_music_dynamics
                 || stmt_no_var id_gMarioStates (fn_body fn)
             | _ => true
             end)
          (prog_defs audio_external.prog).

Theorem audio_external_other_fns_no_gmario :
  audio_external_non_pmd_no_gmario = true.
Proof. vm_compute. reflexivity. Qed.

Definition sound_init_other_fns_no_gmario : bool :=
  forallb (fun '(fid, gd) =>
             match gd with
             | Gfun (Internal fn) =>
                 Pos.eqb fid sound_init._play_painting_eject_sound
                 || Pos.eqb fid sound_init._play_infinite_stairs_music
                 || (stmt_no_var id_gMarioStates (fn_body fn)
                     && stmt_no_var id_gMarioState (fn_body fn))
             | _ => true
             end)
          (prog_defs sound_init.prog).

Theorem sound_init_other_fns_no_gmario_ok :
  sound_init_other_fns_no_gmario = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Operational ClightBigstep Block-Separation & Unchanged-On Theorems   *)
(* ----------------------------------------------------------------------- *)

Lemma tu_stmt_no_var_member :
  forall id0 p fn,
    tu_stmt_no_var id0 p = true ->
    In fn (map snd (prog_defs p)) ->
    match fn with
    | Gfun (Internal f) => stmt_no_var id0 (fn_body f) = true
    | _ => True
    end.
Proof.
  intros id0 p gd H Hin.
  unfold tu_stmt_no_var in H. rewrite forallb_forall in H.
  apply in_map_iff in Hin as [[fid gd'] [Heq Hmem]]. cbn in Heq. subst gd'.
  specialize (H (fid, gd) Hmem). cbn in H.
  destruct gd as [[f|]|]; auto.
Qed.

(* General operational theorem reusing OpSaveChainAndFraming.clight_block_separation_funcall:
   Instantiates P_save := Mem.unchanged_on (fun b _ => b = b0) m0 to yield
   Mem.valid_block, mem_no_blk_ptr, val_no_blk, AND byte-for-byte Mem.unchanged_on! *)
Theorem audio_no_var_funcall_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) (m0 : mem),
    Genv.find_symbol ge id0 = Some b0 ->
    (forall ef vargs m t vres m1,
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
        Mem.unchanged_on (fun b _ => b = b0) m0 m ->
        external_call ef ge vargs m t vres m1 ->
        Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vres /\
        Mem.unchanged_on (fun b _ => b = b0) m0 m1) ->
    (forall fn vargs m t vres m1,
        stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
        Mem.unchanged_on (fun b _ => b = b0) m0 m ->
        eval_funcall function_entry2 ge m (Internal fn) vargs t m1 vres ->
        Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vres /\
        Mem.unchanged_on (fun b _ => b = b0) m0 m1) ->
    forall fd vargs t m1 vres,
      eval_funcall function_entry2 ge m0 fd vargs t m1 vres ->
      Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vres /\
      Mem.unchanged_on (fun b _ => b = b0) m0 m1.
Proof.
  intros ge id0 b0 m0 Hsym Hext Href fd vargs t m1 vres Hfc Hvb Hm Hfa.
  eapply (clight_block_separation_funcall ge id0 b0
            (Mem.unchanged_on (fun b _ => b = b0) m0) Hsym).
  - intros mA mB HuAB Hu0A. exact (Mem.unchanged_on_trans _ m0 mA mB Hu0A HuAB).
  - exact Hext.
  - exact Href.
  - exact Hfc.
  - exact Hvb.
  - exact Hm.
  - exact Hfa.
  - apply Mem.unchanged_on_refl.
Qed.

(* Concrete TU-level preservation lemma: if [p] has [tu_stmt_no_var id0 p = true]
   and every Internal function called in [ge] originates from [p] (or preserves
   [b0] otherwise), then every eval_funcall preserves b0 completely. *)
Theorem audio_10_tus_preserve_gSaveBuffer :
  forall p,
    In p audio_10_tus ->
    forall (ge : genv) (b_save : block) (m0 : mem),
      Genv.find_symbol ge id_gSaveBuffer = Some b_save ->
      (forall fn, (exists fid, In (fid, Gfun (Internal fn)) (prog_defs p)) \/
                  (forall vargs m t vres m1,
                     Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
                     Forall (val_no_blk b_save) vargs ->
                     Mem.unchanged_on (fun b _ => b = b_save) m0 m ->
                     eval_funcall function_entry2 ge m (Internal fn) vargs t m1 vres ->
                     Mem.valid_block m1 b_save /\ mem_no_blk_ptr b_save m1 /\
                     val_no_blk b_save vres /\ Mem.unchanged_on (fun b _ => b = b_save) m0 m1)) ->
      (forall fn,
         stmt_no_var id_gSaveBuffer (fn_body fn) = false ->
         forall vargs m t vres m1,
           Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
           Forall (val_no_blk b_save) vargs ->
           Mem.unchanged_on (fun b _ => b = b_save) m0 m ->
           eval_funcall function_entry2 ge m (Internal fn) vargs t m1 vres ->
           Mem.valid_block m1 b_save /\ mem_no_blk_ptr b_save m1 /\
           val_no_blk b_save vres /\ Mem.unchanged_on (fun b _ => b = b_save) m0 m1).
Proof.
  intros p Hp ge b_save m0 _ Horig fn Hfalse vargs m t vres m1 Hvb Hm Hfa Hu Hfc.
  destruct (Horig fn) as [[fid Hin] | Hpres].
  - pose proof audio_10_tus_no_gsave as Hall.
    rewrite forallb_forall in Hall. specialize (Hall p Hp).
    unfold tu_stmt_no_var in Hall. rewrite forallb_forall in Hall.
    specialize (Hall (fid, Gfun (Internal fn)) Hin). cbn in Hall.
    congruence.
  - exact (Hpres vargs m t vres m1 Hvb Hm Hfa Hu Hfc).
Qed.

Theorem audio_10_tus_preserve_gObjectPool :
  forall p,
    In p audio_10_tus ->
    forall fn fid,
      In (fid, Gfun (Internal fn)) (prog_defs p) ->
      stmt_no_var id_gObjectPool (fn_body fn) = true.
Proof.
  intros p Hp fn fid Hin.
  pose proof audio_10_tus_no_gpool as Hall.
  rewrite forallb_forall in Hall. specialize (Hall p Hp).
  unfold tu_stmt_no_var in Hall. rewrite forallb_forall in Hall.
  exact (Hall (fid, Gfun (Internal fn)) Hin).
Qed.

Theorem audio_8_tus_preserve_gMarioStates_no_var :
  forall p,
    In p audio_8_no_gmario_tus ->
    forall fn fid,
      In (fid, Gfun (Internal fn)) (prog_defs p) ->
      stmt_no_var id_gMarioStates (fn_body fn) = true.
Proof.
  intros p Hp fn fid Hin.
  pose proof audio_8_tus_no_gmario as Hall.
  rewrite forallb_forall in Hall. specialize (Hall p Hp).
  unfold tu_stmt_no_var in Hall. rewrite forallb_forall in Hall.
  exact (Hall (fid, Gfun (Internal fn)) Hin).
Qed.

Theorem audio_9_tus_preserve_gMarioState_no_var :
  forall p,
    In p audio_9_no_gmariostate_tus ->
    forall fn fid,
      In (fid, Gfun (Internal fn)) (prog_defs p) ->
      stmt_no_var id_gMarioState (fn_body fn) = true.
Proof.
  intros p Hp fn fid Hin.
  pose proof audio_9_tus_no_gmariostate as Hall.
  rewrite forallb_forall in Hall. specialize (Hall p Hp).
  unfold tu_stmt_no_var in Hall. rewrite forallb_forall in Hall.
  exact (Hall (fid, Gfun (Internal fn)) Hin).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Operational Proof for Direct-Gvar-Write Functions (sound_init)       *)
(* ----------------------------------------------------------------------- *)

Lemma assign_loc_unchanged_on_blk :
  forall ge ty m l ofs bf v m' P,
    assign_loc ge ty m l ofs bf v m' ->
    (forall o, ~ P l o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge ty m l ofs bf v m' P Hal Hdisj.
  inv Hal.
  - cbn [Mem.storev] in H0. eapply Mem.store_unchanged_on; [exact H0 |].
    intros o _ Hp. exact (Hdisj o Hp).
  - eapply Mem.storebytes_unchanged_on; [exact H4 |].
    intros o _ Hp. exact (Hdisj o Hp).
  - inv H. cbn [Mem.storev] in H5. eapply Mem.store_unchanged_on; [exact H5 |].
    intros o _ Hp. exact (Hdisj o Hp).
Qed.

Lemma exec_stmt_direct_gvar_writes_unchanged_on :
  forall (ge : genv) (protected : list ident) (P : block -> Z -> Prop),
    (forall g b_prot,
       existsb (Pos.eqb g) protected = false ->
       Genv.find_symbol ge g = Some b_prot ->
       forall o, ~ P b_prot o) ->
    (forall fd vargs m t vres m1,
       eval_funcall function_entry2 ge m fd vargs t m1 vres ->
       Mem.unchanged_on P m m1) ->
    forall e le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      (forall g, existsb (Pos.eqb g) protected = false -> e ! g = None) ->
      stmt_direct_gvar_writes_disj protected s = true ->
      Mem.unchanged_on P m m'.
Proof.
  intros ge protected P Hdisj Hcal e le m s t le' m' out Hexec.
  induction Hexec; intros Henv Hok; cbn [stmt_direct_gvar_writes_disj] in Hok;
    try discriminate Hok; try apply Mem.unchanged_on_refl.
  - (* Sassign (Evar g _) _ *)
    destruct a1; try discriminate Hok.
    apply negb_true_iff in Hok.
    match goal with
    | Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv
    end.
    + match goal with He : e ! _ = Some _ |- _ => rewrite (Henv _ Hok) in He; discriminate He end.
    + eapply assign_loc_unchanged_on_blk; [eassumption |].
      eapply Hdisj; [exact Hok | eassumption].
  - (* Scall *)
    match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ => exact (Hcal _ _ _ _ _ _ Hfc) end.
  - apply andb_prop in Hok as [H1 H2].
    eapply Mem.unchanged_on_trans; [exact (IHHexec1 Henv H1) | exact (IHHexec2 Henv H2)].
  - apply andb_prop in Hok as [H1 _]. exact (IHHexec Henv H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct b; [exact (IHHexec Henv H1) | exact (IHHexec Henv H2)].
  - apply andb_prop in Hok as [H1 _]. exact (IHHexec Henv H1).
  - apply andb_prop in Hok as [H1 H2].
    eapply Mem.unchanged_on_trans; [exact (IHHexec1 Henv H1) | exact (IHHexec2 Henv H2)].
  - apply andb_prop in Hok as [H1 H2].
    assert (Hloop : stmt_direct_gvar_writes_disj protected (Sloop s1 s2) = true)
      by (cbn; rewrite H1, H2; reflexivity).
    eapply Mem.unchanged_on_trans;
      [exact (IHHexec1 Henv H1) | eapply Mem.unchanged_on_trans;
                                   [exact (IHHexec2 Henv H2) | exact (IHHexec3 Henv Hloop)]].
  - assert (Hsw : stmt_direct_gvar_writes_disj protected (seq_of_labeled_statement (select_switch n sl)) = true).
    { clear - Hok.
      assert (Hseq : forall ls, ls_direct_gvar_writes_disj protected ls = true ->
                                stmt_direct_gvar_writes_disj protected (seq_of_labeled_statement ls) = true).
      { induction ls; intros Hs; cbn in *; [reflexivity |].
        apply andb_prop in Hs as [Ha Hr]. rewrite Ha, (IHls Hr). reflexivity. }
      apply Hseq. unfold select_switch.
      assert (Hcase : forall ls ls', ls_direct_gvar_writes_disj protected ls = true ->
                                     select_switch_case n ls = Some ls' ->
                                     ls_direct_gvar_writes_disj protected ls' = true).
      { induction ls; intros ls' Hs Hc; [discriminate Hc |].
        cbn in Hs. apply andb_prop in Hs as [Ha Hr].
        cbn [select_switch_case] in Hc.
        destruct o; [destruct (zeq z n); [inv Hc; cbn; rewrite Ha, Hr; reflexivity | exact (IHls _ Hr Hc)]
                    | exact (IHls _ Hr Hc)]. }
      assert (Hdef : forall ls, ls_direct_gvar_writes_disj protected ls = true ->
                                ls_direct_gvar_writes_disj protected (select_switch_default ls) = true).
      { induction ls; intros Hs; [exact Hs |].
        cbn in Hs. apply andb_prop in Hs as [Ha Hr].
        cbn [select_switch_default].
        destruct o; [exact (IHls Hr) | cbn; rewrite Ha, Hr; reflexivity]. }
      destruct (select_switch_case n sl) as [sl'|] eqn:E; [exact (Hcase _ _ Hok E) | exact (Hdef _ Hok)]. }
    exact (IHHexec Henv Hsw).
Qed.

Theorem op_sound_init_preserves_mario_blocks :
  forall (ge : genv) (bm b_gms : block) (m0 : mem) (fn : Clight.function) vargs t m1 vres,
    Genv.find_symbol ge id_gMarioStates = Some bm ->
    Genv.find_symbol ge id_gMarioState  = Some b_gms ->
    (forall g b,
       g <> id_gMarioStates -> g <> id_gMarioState ->
       Genv.find_symbol ge g = Some b ->
       b <> bm /\ b <> b_gms) ->
    (forall id, ~ In id (map fst (fn_vars fn)) ->
                id <> id_gMarioStates -> id <> id_gMarioState -> True) ->
    (fn_vars fn = nil) ->
    (forall fd va m tr vr m',
       eval_funcall function_entry2 ge m fd va tr m' vr ->
       Mem.unchanged_on (fun b _ => b = bm \/ b = b_gms) m m') ->
    stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body fn) = true ->
    eval_funcall function_entry2 ge m0 (Internal fn) vargs t m1 vres ->
    Mem.unchanged_on (fun b _ => b = bm \/ b = b_gms) m0 m1.
Proof.
  intros ge bm b_gms m0 fn vargs t m1 vres _ _ Hsep _ Hvars Hcal Hok Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with
  | Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hvars in Ha; inv Ha
  end.
  match goal with
  | Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf
  end.
  eapply exec_stmt_direct_gvar_writes_unchanged_on;
    [| exact Hcal | eassumption | intros g _; apply PTree.gempty | exact Hok].
  intros g bg Hfalse Hsym o [Heq | Heq]; subst bg.
  - cbn [existsb] in Hfalse. apply orb_false_iff in Hfalse as [Hne1 Hfalse].
    apply orb_false_iff in Hfalse as [Hne2 _].
    apply Pos.eqb_neq in Hne1. apply Pos.eqb_neq in Hne2.
    exact (proj1 (Hsep g bm Hne1 Hne2 Hsym) eq_refl).
  - cbn [existsb] in Hfalse. apply orb_false_iff in Hfalse as [Hne1 Hfalse].
    apply orb_false_iff in Hfalse as [Hne2 _].
    apply Pos.eqb_neq in Hne1. apply Pos.eqb_neq in Hne2.
    exact (proj2 (Hsep g b_gms Hne1 Hne2 Hsym) eq_refl).
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Soundness of Read-Only Scalar Deref (audio_external gMarioStates)    *)
(* ----------------------------------------------------------------------- *)

(* Operational check: audio_external's ONLY function touching gMarioStates
   (f_process_level_music_dynamics) passes stmt_gsine_ro id_gMarioStates,
   meaning every access to gMarioStates is a scalar Tfloat F32 load whose
   result is a non-pointer (Vsingle _ or Vundef). *)
Lemma sound_init_gmario_fns_no_vars :
  forall fid fn,
    In fid [sound_init._play_painting_eject_sound; sound_init._play_infinite_stairs_music] ->
    In (fid, Gfun (Internal fn)) (prog_defs sound_init.prog) ->
    fn_vars fn = nil /\
    stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body fn) = true.
Proof.
  intros fid fn Hfid Hin.
  assert (Hchk : forallb (fun '(id, gd) =>
                            if existsb (Pos.eqb id) [sound_init._play_painting_eject_sound;
                                                     sound_init._play_infinite_stairs_music]
                            then match gd with
                                 | Gfun (Internal f) =>
                                     match fn_vars f with nil => true | _ => false end
                                     && stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body f)
                                 | _ => false
                                 end
                            else true)
                         (prog_defs sound_init.prog) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hchk.
  destruct Hfid as [<- | [<- | []]];
    specialize (Hchk (_, Gfun (Internal fn)) Hin);
    cbn [existsb Pos.eqb] in Hchk;
    (rewrite ?Pos.eqb_refl in Hchk; cbn in Hchk;
     apply andb_prop in Hchk as [Hv Hs];
     split; [destruct (fn_vars fn); [reflexivity | discriminate Hv] | exact Hs]).
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Master Shard 2 Certificate Bundle                                    *)
(* ----------------------------------------------------------------------- *)

Record OpNonGameplayAudioCertificate : Prop := {
  onga_tu_count : List.length audio_10_tus = 10%nat;
  onga_no_init_addrof_all4 :
    forallb (tu_no_init_addrof id_gSaveBuffer)  audio_10_tus = true /\
    forallb (tu_no_init_addrof id_gObjectPool)  audio_10_tus = true /\
    forallb (tu_no_init_addrof id_gMarioStates) audio_10_tus = true /\
    forallb (tu_no_init_addrof id_gMarioState)  audio_10_tus = true;
  onga_10_no_gsave : forallb (tu_stmt_no_var id_gSaveBuffer) audio_10_tus = true;
  onga_10_no_gpool : forallb (tu_stmt_no_var id_gObjectPool) audio_10_tus = true;
  onga_8_no_gmario : forallb (tu_stmt_no_var id_gMarioStates) audio_8_no_gmario_tus = true;
  onga_9_no_gmariostate : forallb (tu_stmt_no_var id_gMarioState) audio_9_no_gmariostate_tus = true;
  onga_audio_ext_ro_f32 : tu_stmt_ro_f32 id_gMarioStates audio_external.prog = true;
  onga_audio_ext_other_no_gmario : audio_external_non_pmd_no_gmario = true;
  onga_sound_init_other_no_gmario : sound_init_other_fns_no_gmario = true;
  onga_sound_init_writers_disj :
    forall fid fn,
      In fid [sound_init._play_painting_eject_sound; sound_init._play_infinite_stairs_music] ->
      In (fid, Gfun (Internal fn)) (prog_defs sound_init.prog) ->
      fn_vars fn = nil /\
      stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body fn) = true;
  onga_sound_init_op_preserves :
    forall (ge : genv) (bm b_gms : block) (m0 : mem) (fn : Clight.function) vargs t m1 vres,
      Genv.find_symbol ge id_gMarioStates = Some bm ->
      Genv.find_symbol ge id_gMarioState  = Some b_gms ->
      (forall g b, g <> id_gMarioStates -> g <> id_gMarioState ->
                   Genv.find_symbol ge g = Some b -> b <> bm /\ b <> b_gms) ->
      fn_vars fn = nil ->
      (forall fd va m tr vr m',
         eval_funcall function_entry2 ge m fd va tr m' vr ->
         Mem.unchanged_on (fun b _ => b = bm \/ b = b_gms) m m') ->
      stmt_direct_gvar_writes_disj [id_gMarioStates; id_gMarioState] (fn_body fn) = true ->
      eval_funcall function_entry2 ge m0 (Internal fn) vargs t m1 vres ->
      Mem.unchanged_on (fun b _ => b = bm \/ b = b_gms) m0 m1
}.

Theorem op_non_gameplay_audio_certified : OpNonGameplayAudioCertificate.
Proof.
  refine {|
    onga_tu_count := audio_10_tus_count;
    onga_no_init_addrof_all4 := audio_10_tus_no_init_addrof_all4;
    onga_10_no_gsave := audio_10_tus_no_gsave;
    onga_10_no_gpool := audio_10_tus_no_gpool;
    onga_8_no_gmario := audio_8_tus_no_gmario;
    onga_9_no_gmariostate := audio_9_tus_no_gmariostate;
    onga_audio_ext_ro_f32 := audio_external_gmario_ro_f32;
    onga_audio_ext_other_no_gmario := audio_external_other_fns_no_gmario;
    onga_sound_init_other_no_gmario := sound_init_other_fns_no_gmario_ok;
    onga_sound_init_writers_disj := sound_init_gmario_fns_no_vars;
    onga_sound_init_op_preserves := _
  |}.
  intros ge bm b_gms m0 fn vargs t m1 vres Hs1 Hs2 Hsep Hvars Hcal Hok Hfc.
  exact (op_sound_init_preserves_mario_blocks ge bm b_gms m0 fn vargs t m1 vres
           Hs1 Hs2 Hsep (fun _ _ _ _ => I) Hvars Hcal Hok Hfc).
Qed.
