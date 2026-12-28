(* ======================================================================= *)
(* OpTopHitboxSync70A.v -- 70-TU Lift of `OpMarioHitboxSync.v` (Part 1/2): *)
(*   - `jrb_linked_full_70_has_mario_hitbox_cenv`                          *)
(*   - `linked_full_70_preserves_mario_hitbox_sync`                        *)
(*   - `op_full70_copy_mario_state_to_object_exec`                         *)
(*   - `op_full70_update_and_return_cap_flags_capTimer0_pure`              *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor behavior_script behavior_data object_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpMarioHitboxSync.

Local Open Scope Z_scope.
Local Opaque Float32.of_int Float32.of_bits Float32.to_bits
  mario.prog object_list_processor.prog behavior_script.prog behavior_data.prog object_collision.prog prog_comp_env.

(* ----------------------------------------------------------------------- *)
(* 1. 70-TU `mario_hitbox_cenv` & Symbol/Function Resolution               *)
(* ----------------------------------------------------------------------- *)

Local Lemma hs70_lo_fo : forall (p lp : Clight.program) id co fid ofs,
  linkorder p lp -> (genv_cenv (globalenv p)) ! id = Some co ->
  field_offset (genv_cenv (globalenv p)) fid (co_members co) = OK (ofs, Full) ->
  field_offset (genv_cenv (globalenv lp)) fid (co_members co) = OK (ofs, Full).
Proof.
  intros p lp id co fid ofs Hlo Hco Hfo.
  pose proof (build_composite_env_consistent _ _ (prog_comp_env_eq p)) as Hcons.
  change (genv_cenv (globalenv p)) with (prog_comp_env p) in Hco, Hfo.
  rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp p fid (co_members co) Hlo (co_consistent_complete _ _ (Hcons id co Hco))).
  exact Hfo.
Qed.

Lemma jrb_linked_full_70_has_mario_hitbox_cenv :
  forall lp, jrb_linked_full_70 lp -> mario_hitbox_cenv (genv_cenv (globalenv lp)).
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lpc & Hcore & Hlo).
  destruct (jrb_linked_core_has_mario_hitbox_cenv lpc Hcore) as (Hms & Hob & Hon & Hgo & Hgn & Hbs & Hu).
  Local Ltac hce Hlo Hco := exact (JRBLinkCore.linkorder_genv_cenv_extends _ _ _ _ Hlo Hco).
  Local Ltac hfo Hlo Hco F := exact (hs70_lo_fo _ _ _ _ _ _ Hlo Hco F).
  split; [destruct Hms as (co & Hco & Hsu & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & Hsz);
          pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp lpc _ co Hlo Hco) as Hco';
          exists co; split; [exact Hco' |]; split; [exact Hsu |];
          split; [hfo Hlo Hco F1 | split; [hfo Hlo Hco F2 | split; [hfo Hlo Hco F3 | split; [hfo Hlo Hco F4 |
          split; [hfo Hlo Hco F5 | split; [hfo Hlo Hco F6 | split; [hfo Hlo Hco F7 | split; [hfo Hlo Hco F8 |
          split; [hfo Hlo Hco F9 | split; [hfo Hlo Hco F10 | cbn [sizeof] in Hsz |- *; rewrite Hco in Hsz; rewrite Hco'; exact Hsz]]]]]]]]]] |].
  split; [destruct Hob as (co & Hco & Hsu & F1 & F2 & F3 & F4 & F5); exists co;
          split; [hce Hlo Hco | split; [exact Hsu | split; [hfo Hlo Hco F1 | split; [hfo Hlo Hco F2 | split; [hfo Hlo Hco F3 | split; [hfo Hlo Hco F4 | hfo Hlo Hco F5]]]]]] |].
  split; [destruct Hon as (co & Hco & Hsu & F1); exists co; split; [hce Hlo Hco | split; [exact Hsu | hfo Hlo Hco F1]] |].
  split; [destruct Hgo as (co & Hco & Hsu & F1 & F2 & F3); exists co; split; [hce Hlo Hco | split; [exact Hsu | split; [hfo Hlo Hco F1 | split; [hfo Hlo Hco F2 | hfo Hlo Hco F3]]]] |].
  split; [destruct Hgn as (co & Hco & Hsu & F1); exists co; split; [hce Hlo Hco | split; [exact Hsu | hfo Hlo Hco F1]] |].
  split; [destruct Hbs as (co & Hco & Hsu & F1 & F2 & F3); exists co; split; [hce Hlo Hco | split; [exact Hsu | split; [hfo Hlo Hco F1 | split; [hfo Hlo Hco F2 | hfo Hlo Hco F3]]]] |].
  destruct Hu as (co & Hco & Hsu & F1 & F2); exists co; split; [hce Hlo Hco | split; [exact Hsu | split; eapply union_field_offset_full_indep; eassumption]].
Qed.

Local Lemma hs70_lo_sym : forall (p lp : Clight.program) id,
  linkorder p lp -> (exists b, Genv.find_symbol (globalenv p) id = Some b) -> exists b, Genv.find_symbol (globalenv lp) id = Some b.
Proof.
  intros p lp id [Hlo _] (b & Hs).
  pose proof (Genv.find_symbol_inversion _ _ Hs) as Hin.
  apply (prog_defmap_dom (program_of_program p)) in Hin as [gd Hdm].
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
  destruct (proj1 (Genv.find_def_symbol (program_of_program lp) id gd') Hgd') as (b' & Hs' & _); exists b'; exact Hs'.
Qed.

Local Lemma hs70_lo_fn : forall (p lp : Clight.program) id fn,
  linkorder p lp ->
  (exists b, Genv.find_symbol (globalenv p) id = Some b /\ Genv.find_funct (globalenv p) (Vptr b Ptrofs.zero) = Some (Internal fn)) ->
  exists b, Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal fn).
Proof.
  intros p lp id fn [Hlo _] (b & Hs & Hf); rewrite Genv.find_funct_find_funct_ptr in Hf; apply Genv.find_funct_ptr_iff in Hf.
  pose proof (proj2 (Genv.find_def_symbol (program_of_program p) id (Gfun (Internal fn))) (ex_intro _ b (conj Hs Hf))) as Hdm.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
  destruct (proj1 (Genv.find_def_symbol (program_of_program lp) id gd') Hgd') as (b' & Hs' & Hf').
  inv Hlg; lazymatch goal with Hlf : linkorder (Internal _) _ |- _ => inv Hlf end.
  exists b'; split; [exact Hs' | rewrite Genv.find_funct_find_funct_ptr; apply Genv.find_funct_ptr_iff; exact Hf'].
Qed.

Theorem linked_full_70_preserves_mario_hitbox_sync :
  forall lp, jrb_linked_full_70 lp ->
    linkorder mario.prog lp /\ linkorder object_list_processor.prog lp /\
    linkorder behavior_script.prog lp /\ linkorder behavior_data.prog lp /\ linkorder object_collision.prog lp /\
    mario_hitbox_cenv (genv_cenv (globalenv lp)) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_script._gCurBhvCommand = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._gMarioState = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_data._bhvMario = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._copy_mario_state_to_object = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_copy_mario_state_to_object)) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._mario_update_hitbox_and_cap_model = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal mario.f_mario_update_hitbox_and_cap_model)) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._update_and_return_cap_flags = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal mario.f_update_and_return_cap_flags)) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_script._bhv_cmd_set_hitbox = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal behavior_script.f_bhv_cmd_set_hitbox)) /\
    (exists b, Genv.find_symbol (globalenv lp) object_collision._detect_object_hitbox_overlap = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_hitbox_overlap)).
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lpc & Hcore & Hlo).
  destruct (linked_core_preserves_mario_hitbox_sync lpc Hcore)
    as (Hm & Ho & Hbs & Hbd & Hoc & _ & S1 & S2 & S3 & S4 & S5 & S6 & F1 & F2 & F3 & F4 & F5).
  split; [exact (linkorder_trans _ _ _ Hm Hlo) |];
  split; [exact (linkorder_trans _ _ _ Ho Hlo) |];
  split; [exact (linkorder_trans _ _ _ Hbs Hlo) |];
  split; [exact (linkorder_trans _ _ _ Hbd Hlo) |];
  split; [exact (linkorder_trans _ _ _ Hoc Hlo) |];
  split; [exact (jrb_linked_full_70_has_mario_hitbox_cenv lp H70) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S1) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S2) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S3) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S4) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S5) |];
  split; [exact (hs70_lo_sym lpc lp _ Hlo S6) |];
  split; [exact (hs70_lo_fn lpc lp _ _ Hlo F1) |];
  split; [exact (hs70_lo_fn lpc lp _ _ Hlo F2) |];
  split; [exact (hs70_lo_fn lpc lp _ _ Hlo F3) |];
  split; [exact (hs70_lo_fn lpc lp _ _ Hlo F4) | exact (hs70_lo_fn lpc lp _ _ Hlo F5)].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. 70-TU `copy_mario_state_to_object` & `update_and_return_cap_flags`   *)
(* ----------------------------------------------------------------------- *)

Local Ltac hs70_step_f32 idx_z Hce Hsym_cur Hld_cur_now Hi_now Hval_out Hunc_out :=
  lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_cur ?m_cur (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
    let le_i := fresh "le_i" in let v_i := fresh "v_i" in let He_i := fresh "He_i" in let Hi_nxt := fresh "Hi_nxt" in
    inv Hsq;
    [ lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ ?m_nxt Out_normal |- _ =>
        eapply (exec_copy_rawdata_f32_step _ _ _ _ _ _ _ idx_z) in Hst1;
        [ destruct Hst1 as (-> & _ & Hi_nxt & Hval_out & Hunc_out); rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
        | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
        | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ] end
    | lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        eapply (exec_copy_rawdata_f32_step _ _ _ _ _ _ _ idx_z) in Hst1;
        [ destruct Hst1 as (_ & Ho & _); congruence
        | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
        | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ] end ] end.

Local Ltac hs70_step_s32 idx_z Hce Hsym_cur Hld_cur_now Hi_now Hunc_out :=
  lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_cur ?m_cur (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
    let le_i := fresh "le_i" in let v_i := fresh "v_i" in let He_i := fresh "He_i" in
    let la := fresh "la" in let ta := fresh "ta" in let lb := fresh "lb" in let mb := fresh "mb" in
    let ob := fresh "ob" in let Hsl := fresh "Hsl" in let Hpres := fresh "Hpres" in let Hi_nxt := fresh "Hi_nxt" in
    inv Hsq;
    [ lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ ?m_nxt Out_normal |- _ =>
        first
        [ eapply (exec_copy_rawdata_s32_step2 _ _ _ _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (-> & _ & Hi_nxt & Hunc_out); rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
          | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
          | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ]
        | eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (-> & _ & Hi_nxt & Hunc_out); rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
          | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq
          | intros la ta lb mb ob Hsl; destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres); repeat split; try assumption; apply Hpres; fast_id_neq
          | reflexivity | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ] ] end
    | lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        first
        [ eapply (exec_copy_rawdata_s32_step2 _ _ _ _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (_ & Ho & _); congruence
          | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
          | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ]
        | eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (_ & Ho & _); congruence
          | exact Hce | exact Hsym_cur | exact Hld_cur_now | fast_id_neq
          | intros la ta lb mb ob Hsl; destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres); repeat split; try assumption; apply Hpres; fast_id_neq
          | reflexivity | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity] | lia ] ] end ] end.

Local Ltac hs70_widen Hunc :=
  eapply Mem.unchanged_on_implies; [exact Hunc | intros b0 o0 [Hnb | Ho] _; [left; exact Hnb | right; unfold MHS_OBJ_RAWDATA_OFF in *; lia]].

Theorem op_full70_copy_mario_state_to_object_exec :
  forall lp m b_curobj b_mobj b_ms b_obj px py pz tr m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_obj <> b_curobj -> b_obj <> b_mobj -> b_obj <> b_ms ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mfloat32 m b_ms 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m b_ms 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m b_ms 68 = Some (Vsingle pz) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_list_processor.f_copy_mario_state_to_object) nil tr m' vres ->
    tr = E0 /\ vres = Vundef /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSX_OFF = Some (Vsingle px) /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSY_OFF = Some (Vsingle py) /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSZ_OFF = Some (Vsingle pz) /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) m m'.
Proof.
  intros lp m b_curobj b_mobj b_ms b_obj px py pz tr m' vres
         H70 Hsym_cur Hsym_mo Hsym_ms Hne_cur Hne_mo Hne_ms Hld_cur Hld_mo Hpx Hpy Hpz Hfun.
  pose proof (jrb_linked_full_70_has_mario_hitbox_cenv lp H70) as Hce.
  inv Hfun; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps object_list_processor.f_copy_mario_state_to_object] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr; injection Hfr as <- end.
  cbn [fn_body object_list_processor.f_copy_mario_state_to_object] in *.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._i _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._i _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'37 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'37 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
      inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'38 _) _) _ _ _ ?o |- _ =>
        inv H2; [match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ ?o |- _ => destruct b; cbv iota in *; inv Hb; congruence end end
        | match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end
      | match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'37 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'37 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cur in *; match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_cur in *; match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'38 _) _) _ _ _ Out_normal |- _ =>
    inv H2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'38 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gMarioObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_mo in *; match goal with E : Some b_mobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_mo in *; match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ Sskip) _ _ _ Out_normal |- _ => inv Hi end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'37 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'38 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup.
  match goal with Hop : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hop; apply mhs_sem_cmp_ne_same_ptr in Hop; subst end.
  match goal with Hbv : bool_val Vfalse _ _ = Some _ |- _ => cbn [typeof] in Hbv; apply mhs_bool_val_vfalse in Hbv; subst end.
  cbv iota in *; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hsk end.
  match goal with Hrem : exec_stmt _ _ empty_env ?le0 _ _ _ _ _ _ |- _ =>
    assert (Hi0 : le0 ! object_list_processor._i = Some (Vint Int.zero)) by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity) end.
  hs70_step_f32 9 Hce Hsym_cur Hld_cur Hi0 Hv1 Hu1; clear Hv1.
  assert (Hc1 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu1 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  hs70_step_f32 10 Hce Hsym_cur Hc1 Hi0 Hv2 Hu2; clear Hv2.
  assert (Hc2 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu2 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc1]).
  hs70_step_f32 11 Hce Hsym_cur Hc2 Hi0 Hv3 Hu3; clear Hv3.
  assert (Hu13 : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) _ _) by (eapply Mem.unchanged_on_trans; [hs70_widen Hu1 | eapply Mem.unchanged_on_trans; [hs70_widen Hu2 | hs70_widen Hu3]]).
  assert (Hc3 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu13 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  assert (Hpx3 : Mem.load Mfloat32 _ b_ms 60 = Some (Vsingle px)) by (eapply mhs_load_unchanged_on; [exact Hu13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpx]).
  assert (Hpy3 : Mem.load Mfloat32 _ b_ms 64 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hu13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpy]).
  assert (Hpz3 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hu13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz]).
  assert (Hip4 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  hs70_step_f32 6 Hce Hsym_cur Hc3 Hi0 Hv4 Hu4; destruct Hv4 as (vpx & Hepx & Hspx).
  assert (vpx = Vsingle px) by (eapply eval_gMarioStates0_pos_c with (c := 0) in Hepx; [exact Hepx | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hip4 | lia | exact Hpx3]).
  specialize (Hspx px ltac:(assumption)); change (MHS_OBJ_RAWDATA_OFF + 4 * 6) with 160 in Hspx; clear Hip4 Hepx.
  assert (Hc4 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu4 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc3]).
  assert (Hpy4 : Mem.load Mfloat32 _ b_ms 64 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hu4 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpy3]).
  assert (Hpz4 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hu4 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz3]).
  assert (Hip5 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  hs70_step_f32 7 Hce Hsym_cur Hc4 Hi0 Hv5 Hu5; destruct Hv5 as (vpy & Hepy & Hspy).
  assert (vpy = Vsingle py) by (eapply eval_gMarioStates0_pos_c with (c := 1) in Hepy; [exact Hepy | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hip5 | lia | exact Hpy4]).
  specialize (Hspy py ltac:(assumption)); change (MHS_OBJ_RAWDATA_OFF + 4 * 7) with 164 in Hspy; clear Hip5 Hepy.
  assert (Hspx5 : Mem.load Mfloat32 _ b_obj 160 = Some (Vsingle px)) by (eapply mhs_load_unchanged_on; [exact Hu5 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hspx]).
  assert (Hc5 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu5 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc4]).
  assert (Hpz5 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hu5 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz4]).
  assert (Hip6 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  hs70_step_f32 8 Hce Hsym_cur Hc5 Hi0 Hv6 Hu6; destruct Hv6 as (vpz & Hepz & Hspz).
  assert (vpz = Vsingle pz) by (eapply eval_gMarioStates0_pos_c with (c := 2) in Hepz; [exact Hepz | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hip6 | lia | exact Hpz5]).
  specialize (Hspz pz ltac:(assumption)); change (MHS_OBJ_RAWDATA_OFF + 4 * 8) with 168 in Hspz; clear Hip6 Hepz.
  assert (Hspx6 : Mem.load Mfloat32 _ b_obj 160 = Some (Vsingle px)) by (eapply mhs_load_unchanged_on; [exact Hu6 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hspx5]).
  assert (Hspy6 : Mem.load Mfloat32 _ b_obj 164 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hu6 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hspy]).
  assert (Hu16 : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) _ _)
    by (eapply Mem.unchanged_on_trans; [exact Hu13 | eapply Mem.unchanged_on_trans; [hs70_widen Hu4 | eapply Mem.unchanged_on_trans; [hs70_widen Hu5 | hs70_widen Hu6]]]).
  assert (Hc6 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu16 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  hs70_step_s32 15 Hce Hsym_cur Hc6 Hi0 Hu7.
  assert (Hc7 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu7 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc6]).
  hs70_step_s32 16 Hce Hsym_cur Hc7 Hi0 Hu8.
  assert (Hc8 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu8 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc7]).
  hs70_step_s32 17 Hce Hsym_cur Hc8 Hi0 Hu9.
  assert (Hc9 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu9 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc8]).
  hs70_step_s32 18 Hce Hsym_cur Hc9 Hi0 Hu10.
  assert (Hc10 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu10 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc9]).
  hs70_step_s32 19 Hce Hsym_cur Hc10 Hi0 Hu11.
  assert (Hc11 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu11 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc10]).
  hs70_step_s32 20 Hce Hsym_cur Hc11 Hi0 Hu12.
  assert (Hc12 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu12 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc11]).
  hs70_step_s32 35 Hce Hsym_cur Hc12 Hi0 Hu13b.
  assert (Hc13 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu13b | intros; left; exact (not_eq_sym Hne_cur) | exact Hc12]).
  hs70_step_s32 36 Hce Hsym_cur Hc13 Hi0 Hu14.
  assert (Hc14 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hu14 | intros; left; exact (not_eq_sym Hne_cur) | exact Hc13]).
  match goal with Hlast : exec_stmt _ _ empty_env ?le14 ?m14 ?slast _ _ _ _ |- _ =>
    eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ 37) in Hlast;
    [ destruct Hlast as (-> & -> & _ & Hu15)
    | exact Hce | exact Hsym_cur | exact Hc14 | fast_id_neq
    | intros la ta lb mb ob Hsl; destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres); repeat split; try assumption; apply Hpres; fast_id_neq
    | reflexivity | intros le_i v_i He_i; exact (eval_const_int_expr _ le_i m14 37 v_i He_i) | lia ] end.
  match type of Hu16 with Mem.unchanged_on _ _ ?ma =>
  match type of Hu15 with Mem.unchanged_on _ _ ?mb =>
    assert (Hu_tail : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 196 \/ 288 <= o) ma mb) end end.
  { eapply Mem.unchanged_on_trans; [hs70_widen Hu7 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu8 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu9 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu10 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu11 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu12 |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu13b |].
    eapply Mem.unchanged_on_trans; [hs70_widen Hu14 | hs70_widen Hu15]. }
  match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ =>
    cbn [outcome_result_value fn_return object_list_processor.f_copy_mario_state_to_object tvoid] in Ho; subst end.
  repeat (rewrite E0_left || rewrite E0_right); split_and; [reflexivity | reflexivity | | | |].
  - unfold OpGoalSpec.OBJ_POSX_OFF; eapply mhs_load_unchanged_on; [exact Hu_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hspx6].
  - unfold OpGoalSpec.OBJ_POSY_OFF; eapply mhs_load_unchanged_on; [exact Hu_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hspy6].
  - unfold OpGoalSpec.OBJ_POSZ_OFF; eapply mhs_load_unchanged_on; [exact Hu_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hspz].
  - eapply Mem.unchanged_on_trans; [exact Hu16 | eapply Mem.unchanged_on_implies; [exact Hu_tail | intros b0 o0 [Hnb | Ho] _; [left; exact Hnb | right; lia]]].
Qed.

Theorem op_full70_update_and_return_cap_flags_capTimer0_pure :
  forall lp m b_ms fl tr m' vres,
    jrb_linked_full_70 lp ->
    Mem.load Mint32 m b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint16unsigned m b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_update_and_return_cap_flags) [Vptr b_ms Ptrofs.zero] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint fl.
Proof.
  intros lp m b_ms fl tr m' vres H70 Hfl Hct Hfun.
  destruct (jrb_linked_full_70_has_mario_hitbox_cenv lp H70) as (Hms & _).
  destruct Hms as (co_ms & Hco_ms & Hsu_ms & Hfo_fl & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_ct & _).
  inv Hfun; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps mario.f_update_and_return_cap_flags] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr; injection Hfr as <- end.
  cbn [fn_body mario.f_update_and_return_cap_flags] in *.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._flags _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._flags _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._flags _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup; repeat match goal with H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; inv H2 | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; inv H2 end;
    inv_deref_any; rewrite (mhs_ptrofs_zero_add MHS_MS_FLAGS_OFF ltac:(unfold MHS_MS_FLAGS_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *; rewrite Hfl in *;
    match goal with E : Some (Vint fl) = Some _ |- _ => inv E end end.
  Ltac hs70_ct0_skip Hco_ms Hfo_ct Hct :=
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'5 _) _) _ _ _ _ |- _ =>
      inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'5 _) _ _ _ Out_normal |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._capTimer _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      resolve_temp_lookup; repeat match goal with H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; inv H2 | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; inv H2 end;
      inv_deref_any; rewrite (mhs_ptrofs_zero_add MHS_MS_CAPTIMER_OFF ltac:(unfold MHS_MS_CAPTIMER_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *; rewrite Hct in *;
      match goal with E : Some (Vint Int.zero) = Some _ |- _ => inv E end end;
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hi end;
    match goal with Hg : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ => inv Hg; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'5 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation sem_cmp classify_cmp sem_binarith classify_binarith tushort tint Val.of_bool Int.lt] in Hop; inv Hop end;
    match goal with Hbv : bool_val _ _ _ = Some _ |- _ => cbn [typeof] in Hbv; apply mhs_bool_val_vfalse in Hbv; subst end;
    cbv iota in *; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'5 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [hs70_ct0_skip Hco_ms Hfo_ct Hct | hs70_ct0_skip Hco_ms Hfo_ct Hct; congruence] end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Etempvar mario._flags tuint))) _ _ _ _ |- _ => inv Hr end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._flags tuint) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return mario.f_update_and_return_cap_flags typeof sem_cast classify_cast cast_int_int tuint] in Ho;
    destruct Ho as [_ Hca]; inv Hca end.
  repeat (rewrite E0_left || rewrite E0_right); repeat split; reflexivity.
Qed.
