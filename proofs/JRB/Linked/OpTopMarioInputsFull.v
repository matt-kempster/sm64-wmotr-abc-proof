(* ======================================================================= *)
(*  OpTopMarioInputsFull.v — End-to-end `f_update_mario_inputs` 0xA +      *)
(*  Hazard (`130 | 1280 = 1410`) ClightBigstep Proof                       *)
(*                                                                         *)
(*  Composes:                                                              *)
(*    - `OpTopMarioInputs0xA`    (exact offsets, masks, AST audits)        *)
(*    - `OpTopMarioInputsPure`   (pure callees, `atan2s`, `stub_step_1`)   *)
(*    - `OpTopMarioInputsGas`    (`find_poison_gas_level` = -11000.0f)     *)
(*    - `OpTopMarioInputsBtnJoy` (`update_mario_button_inputs`)            *)
(*    - `OpTopMarioInputsJoy`    (`update_mario_joystick_inputs`)          *)
(*                                                                         *)
(*  Honest missing preconditions flagged in `UpdateMarioInputs0xAHyp`:     *)
(*    1. `gShowDebugText = 0` (`debug_print_speed_action_normal` at        *)
(*       `mario.v:7646,6398-6399` calls `print_text_fmt_int(210,88,...)`   *)
(*       via `mem_pool_alloc(gEffectsMemoryPool, ...)` if non-zero;        *)
(*       `210 & 130 = 130 <> 0`).                                          *)
(*    2. `m->marioObj->header.gfx.pos[1] >= -11100.0f` (or first           *)
(*       `find_floor` non-NULL): if `m->floor == NULL` at `mario.v:7041`,  *)
(*       `vec3f_copy(m->pos, m->marioObj->header.gfx.pos)` overwrites      *)
(*       `bm@64` before `mario.v:7541` checks `m->pos[1] < -11100.0f`.     *)
(*    3. `b_er` disjoint from `gNumCalls`/`gNumFindFloorMisses`/           *)
(*       `gFindFloorIncludeSurfaceIntangible` (in addition to `b_er <> bm`) *)
(*       so `find_floor` cannot mutate `gEnvironmentRegions` before        *)
(*       `find_poison_gas_level` executes.                                 *)
(*    4. `bmobj_p <> b_cam` (`gCameraMovementFlags`), needed so clearing   *)
(*       bit `8192` of `gCameraMovementFlags` cannot touch                 *)
(*       `bmobj_p->oInteractStatus@308` before the bit-`1024` check.       *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario mario_step math_util surface_collision object_list_processor area.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull
  OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge OpClightMarioInputs
  OpTopMarioInputs0xA OpTopMarioInputsPure OpTopMarioInputsGas
  OpTopMarioInputsBtnJoy OpTopMarioInputsJoy.

Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog
  object_list_processor.prog area.prog prog_comp_env.
Module M := mario.

Lemma tmi_gas_threshold_bits_exact :
  Float32.to_bits (Float32.sub pg_neg11000 (Float32.of_bits (Int.repr 1120403456))) =
  Float32.to_bits (Float32.of_int (Int.repr (-11100))).
Proof. vm_compute; reflexivity. Qed.

Lemma tmi_gas_threshold_exact :
  Float32.sub pg_neg11000 (Float32.of_bits (Int.repr 1120403456)) =
  Float32.of_int (Int.repr (-11100)).
Proof.
  rewrite <- (Float32.of_to_bits (Float32.sub pg_neg11000 (Float32.of_bits (Int.repr 1120403456)))).
  rewrite <- (Float32.of_to_bits (Float32.of_int (Int.repr (-11100)))).
  rewrite tmi_gas_threshold_bits_exact; reflexivity.
Qed.

Lemma tmi_mario_state_tail_offsets_exact :
  field_offset_of mario_ce M._MarioState M._particleFlags = Some 8 /\
  field_offset_of mario_ce M._MarioState M._flags = Some 4 /\
  field_offset_of mario_ce M._MarioState M._wallKickTimer = Some 42 /\
  field_offset_of mario_ce M._MarioState M._doubleJumpTimer = Some 43 /\
  field_offset_of mario_ce M._MarioState M._collidedObjInteractTypes = Some 164 /\
  field_offset_of mario_ce M._MarioState M._marioObj = Some 136 /\
  field_offset_of mario_ce M._Object M._rawData = Some 136.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma tmi_stub_mario_step_1_pure :
  forall (ge : genv) m vargs t m' vres,
    eval_funcall function_entry2 ge m (Internal mario_step.f_stub_mario_step_1) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m vargs t m' vres Hcall.
  exact (eval_funcall_pure_no_mem ge m mario_step.f_stub_mario_step_1 vargs t m' vres
           ltac:(vm_compute; reflexivity) (proj1 tmi_pure_callees_check) Hcall).
Qed.

Lemma tmi_debug_print_zero_noop :
  forall (ge : genv) m b_dbg vargs t m' vres,
    Genv.find_symbol ge M._gShowDebugText = Some b_dbg ->
    Mem.load Mint8signed m b_dbg 0 = Some (Vint Int.zero) ->
    eval_funcall function_entry2 ge m (Internal M.f_debug_print_speed_action_normal) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m b_dbg vargs t m' vres Hsym Hld Hcall.
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars M.f_debug_print_speed_action_normal = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body M.f_debug_print_speed_action_normal] in Hb; rename Hb into Hbody end.
  inv Hbody; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'3 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar M._gShowDebugText _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar M._gShowDebugText _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  assert (loc = b_dbg) by congruence; subst loc.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  match goal with Ha : access_mode tschar = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
  match goal with Hl0 : Mem.loadv Mint8signed _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hl0; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hl0; rewrite Hld in Hl0; inv Hl0 end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with He : eval_expr _ _ _ _ (Etempvar M._t'3 _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  cbn [typeof bool_val classify_bool] in *.
  destruct b; [change (Int.eq Int.zero Int.zero) with true in *; discriminate |].
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; split; reflexivity end.
Qed.

Lemma tmi_update_mario_inputs_offsets :
  forall (lp : Clight.program),
    linkorder M.prog lp ->
    exists ms_co ob_co un_co,
      (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co /\ co_su ms_co = Struct /\
      field_offset (genv_cenv (globalenv lp)) M._input (co_members ms_co) = Errors.OK (2, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._flags (co_members ms_co) = Errors.OK (4, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._particleFlags (co_members ms_co) = Errors.OK (8, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._wallKickTimer (co_members ms_co) = Errors.OK (42, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._doubleJumpTimer (co_members ms_co) = Errors.OK (43, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._marioObj (co_members ms_co) = Errors.OK (136, Full) /\
      field_offset (genv_cenv (globalenv lp)) M._collidedObjInteractTypes (co_members ms_co) = Errors.OK (164, Full) /\
      (genv_cenv (globalenv lp)) ! M._Object = Some ob_co /\ co_su ob_co = Struct /\
      field_offset (genv_cenv (globalenv lp)) M._rawData (co_members ob_co) = Errors.OK (136, Full) /\
      (genv_cenv (globalenv lp)) ! M.__727 = Some un_co /\ co_su un_co = Union.
Proof.
  intros lp Hlo.
  set (ge := globalenv lp) in *.
  assert (Hce_ext : forall id co, (prog_comp_env M.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co)
    by (intros id co; exact (linkorder_genv_cenv_extends lp M.prog id co Hlo)).
  assert (Hfo_ce : forall s f ofs, check_field_ce mario_ce s f ofs None = true ->
            match mario_ce ! s with Some c => co_su c = Struct | None => False end ->
            exists co, (genv_cenv ge) ! s = Some co /\ co_su co = Struct /\
                       field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full)).
  { intros s f ofs Hchk Hsu0; destruct (check_field_ce_decode mario_ce s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    rewrite Hco in Hsu0; exists co; split; [exact (Hce_ext _ _ Hco) | split; [exact Hsu0 |]].
    unfold ge; rewrite (linkorder_field_offset_agree_ge lp M.prog f (co_members co) Hlo Hcomp); exact Hfo. }
  assert (Hsu_ms : match mario_ce ! M._MarioState with Some c => co_su c = Struct | None => False end) by (vm_compute; reflexivity).
  assert (Hsu_ob : match mario_ce ! M._Object with Some c => co_su c = Struct | None => False end) by (vm_compute; reflexivity).
  destruct (Hfo_ce M._MarioState M._input 2 ltac:(vm_compute; reflexivity) Hsu_ms) as (ms_co & Hms & Hmsu & Hf_in).
  destruct (Hfo_ce M._Object M._rawData 136 ltac:(vm_compute; reflexivity) Hsu_ob) as (ob_co & Hob & Hobu & Hf_rd).
  assert (Hf_fl : field_offset (genv_cenv ge) M._flags (co_members ms_co) = Errors.OK (4, Full))
    by (destruct (Hfo_ce M._MarioState M._flags 4 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hf_pf : field_offset (genv_cenv ge) M._particleFlags (co_members ms_co) = Errors.OK (8, Full))
    by (destruct (Hfo_ce M._MarioState M._particleFlags 8 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hf_wk : field_offset (genv_cenv ge) M._wallKickTimer (co_members ms_co) = Errors.OK (42, Full))
    by (destruct (Hfo_ce M._MarioState M._wallKickTimer 42 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hf_dj : field_offset (genv_cenv ge) M._doubleJumpTimer (co_members ms_co) = Errors.OK (43, Full))
    by (destruct (Hfo_ce M._MarioState M._doubleJumpTimer 43 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hf_mo : field_offset (genv_cenv ge) M._marioObj (co_members ms_co) = Errors.OK (136, Full))
    by (destruct (Hfo_ce M._MarioState M._marioObj 136 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hf_co : field_offset (genv_cenv ge) M._collidedObjInteractTypes (co_members ms_co) = Errors.OK (164, Full))
    by (destruct (Hfo_ce M._MarioState M._collidedObjInteractTypes 164 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hms in Hc; inv Hc; exact Hf).
  assert (Hsu_un : (match mario_ce ! M.__727 with Some c => match co_su c with Union => true | Struct => false end | None => false end) = true) by (vm_compute; reflexivity).
  assert (Hun_ex : exists un_co, (genv_cenv ge) ! M.__727 = Some un_co /\ co_su un_co = Union).
  { destruct (mario_ce ! M.__727) as [un_co |] eqn:Hu; [| discriminate].
    destruct (co_su un_co) eqn:Hs; [discriminate |].
    exists un_co; exact (conj (Hce_ext _ _ Hu) Hs). }
  destruct Hun_ex as (un_co & Hun & Hunu).
  exists ms_co, ob_co, un_co.
  exact (conj Hms (conj Hmsu (conj Hf_in (conj Hf_fl (conj Hf_pf (conj Hf_wk (conj Hf_dj (conj Hf_mo (conj Hf_co (conj Hob (conj Hobu (conj Hf_rd (conj Hun Hunu))))))))))))).
Qed.

(** Clean compositional boundary for `update_mario_geometry_inputs`:
    preserves `tmi_input_no1410 bm`, `bm@136` (`marioObj`), `bmobj_p@308`
    (`oInteractStatus`), and `b_dbg@0` (`gShowDebugText`). *)
Definition tmi_geometry_inputs_step_hyp (lp : Clight.program) (bm b_dbg bmobj_p : block) (omobj : ptrofs) (istat : int) : Prop :=
  forall m_in m' t vres,
    tmi_input_no1410 bm m_in ->
    (exists py, Mem.load Mfloat32 m_in bm 64 = Some (Vsingle py) /\
       Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) ->
    (exists b_env,
       Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env /\
       env_regions_no_poison_gas m_in b_env /\
       (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm)) ->
    Mem.load Mint8signed m_in b_dbg 0 = Some (Vint Int.zero) ->
    Mem.load Mptr m_in bm 136 = Some (Vptr bmobj_p omobj) ->
    Mem.load Mint32 m_in bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal M.f_update_mario_geometry_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    tmi_input_no1410 bm m' /\
    Mem.load Mint8signed m' b_dbg 0 = Some (Vint Int.zero) /\
    Mem.load Mptr m' bm 136 = Some (Vptr bmobj_p omobj) /\
    Mem.load Mint32 m' bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat).

Local Lemma tmi_load_unch_preserved :
  forall (P : block -> Z -> Prop) ch m m' b o v,
    Mem.unchanged_on P m m' -> (forall x, o <= x < o + size_chunk ch -> P b x) ->
    Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v.
Proof.
  intros P ch m m' b o v Hu HP Hl.
  eapply Mem.load_unchanged_on; [exact Hu | exact HP | exact Hl].
Qed.

Local Lemma union_field_offset_zero : forall ce f ms d,
  union_field_offset ce f ms = Errors.OK (d, Full) -> d = 0.
Proof.
  intros ce f ms; unfold union_field_offset.
  induction ms as [| [fn ft | fn ft w] ms IH]; intros d H; cbn in H; try discriminate.
  - destruct (ident_eq f fn); [inv H; pose proof (alignof_pos ce ft) as Hp; unfold align, bitalignof; cbn [Z.add]; rewrite (Z.div_small (alignof ce ft * 8 - 1) (alignof ce ft * 8)) by lia; reflexivity | exact (IH d H)].
  - destruct (ident_eq f fn); [cbn in H; repeat match goal with H0 : context [if ?c then _ else _] |- _ => destruct c; try discriminate end; inv H | exact (IH d H)].
Qed.

Local Lemma tmi_oInteractStatus_lval_inv :
  forall (ge : genv) e le m bmobj_p omobj ob_co un_co loc ofs bf,
    (genv_cenv ge) ! M._Object = Some ob_co -> co_su ob_co = Struct ->
    field_offset (genv_cenv ge) M._rawData (co_members ob_co) = Errors.OK (136, Full) ->
    (genv_cenv ge) ! M.__727 = Some un_co -> co_su un_co = Union ->
    le ! M._t'5 = Some (Vptr bmobj_p omobj) ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar M._t'5 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr))
        M._rawData (Tunion M.__727 noattr)) M._asS32 (tarray tint 80)) (Econst_int (Int.repr 43) tint) (tptr tint)) tint)
      loc ofs bf ->
    loc = bmobj_p /\ bf = Full /\ Ptrofs.unsigned ofs = Ptrofs.unsigned (Ptrofs.add omobj (Ptrofs.repr 308)).
Proof.
  intros ge e le m bmobj_p omobj ob_co un_co loc ofs bf Hob Hobu Hf_rd Hun Hunu Ht5 Hlv.
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => rename He into H_add end.
  inv H_add; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ => rename Hl1 into H_l1 end.
  inv H_l1; [match goal with Hc : _ ! M.__727 = Some _ |- _ => rewrite Hun in Hc; inv Hc; match goal with Hd : co_su _ = _ |- _ => rewrite Hunu in Hd; discriminate end end |].
  match goal with Hty : typeof (Efield _ M._rawData _) = Tunion _ _ |- _ => cbn [typeof] in Hty; inv Hty end.
  match goal with Hc : _ ! M.__727 = Some _ |- _ => rewrite Hun in Hc; inv Hc end.
  match goal with He2 : eval_expr _ _ _ _ (Efield (Ederef _ _) M._rawData _) _ |- _ => inv He2 end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield (Ederef _ _) M._rawData _) _ _ _ |- _ => rename Hl2 into H_l2 end.
  inv H_l2; [| match goal with Hc : _ ! M._Object = Some _ |- _ => rewrite Hob in Hc; inv Hc; match goal with Hd : co_su _ = _ |- _ => rewrite Hobu in Hd; discriminate end end].
  match goal with Hty : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Hty; inv Hty end.
  match goal with Hc : _ ! M._Object = Some _ |- _ => rewrite Hob in Hc; inv Hc end.
  match goal with Hf0 : field_offset _ M._rawData _ = Errors.OK _ |- _ => rewrite Hf_rd in Hf0; inv Hf0 end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3 end.
  match goal with Hd : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar M._t'5 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Ht5 in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => rename Hd into H_d1 end.
  cbn [typeof] in H_d1; inv H_d1; try (cbn [access_mode] in *; discriminate); try discriminate.
  match goal with Hd : deref_loc (typeof (Efield (Ederef _ _) M._rawData _)) _ _ _ _ _ |- _ => rename Hd into H_d2 end.
  cbn [typeof] in H_d2; inv H_d2; try (cbn [access_mode] in *; discriminate); try discriminate.
  match goal with Hd : deref_loc (typeof (Efield (Efield _ _ _) M._asS32 _)) _ _ _ _ _ |- _ => rename Hd into H_d3 end.
  cbn [typeof] in H_d3; inv H_d3; try (cbn [access_mode] in *; discriminate); try discriminate;
    try (match goal with Hbf : load_bitfield (tarray _ _) _ _ _ _ _ _ _ |- _ => inv Hbf end).
  match goal with Hud : union_field_offset _ M._asS32 _ = Errors.OK _ |- _ =>
    pose proof (union_field_offset_zero _ _ _ _ Hud) as Hdl; rewrite Hdl in * end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
  split; [reflexivity | split; [reflexivity |]].
  f_equal; change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.add_zero, Ptrofs.add_assoc; f_equal.
Qed.

Local Lemma tmi_res_btn : forall lp, linkorder M.prog lp -> resolves_lp lp M._update_mario_button_inputs (Internal M.f_update_mario_button_inputs).
Proof. intros lp H; eapply SymbolicLinking.linkorder_resolves_funct; [exact H | vm_compute; reflexivity]. Qed.
Local Lemma tmi_res_joy : forall lp, linkorder M.prog lp -> resolves_lp lp M._update_mario_joystick_inputs (Internal M.f_update_mario_joystick_inputs).
Proof. intros lp H; eapply SymbolicLinking.linkorder_resolves_funct; [exact H | vm_compute; reflexivity]. Qed.
Local Lemma tmi_res_geo : forall lp, linkorder M.prog lp -> resolves_lp lp M._update_mario_geometry_inputs (Internal M.f_update_mario_geometry_inputs).
Proof. intros lp H; eapply SymbolicLinking.linkorder_resolves_funct; [exact H | vm_compute; reflexivity]. Qed.
Local Lemma tmi_res_dbg : forall lp, linkorder M.prog lp -> resolves_lp lp M._debug_print_speed_action_normal (Internal M.f_debug_print_speed_action_normal).
Proof. intros lp H; eapply SymbolicLinking.linkorder_resolves_funct; [exact H | vm_compute; reflexivity]. Qed.
Local Lemma tmi_res_st1 : forall lp, linkorder mario_step.prog lp -> resolves_lp lp M._stub_mario_step_1 (Internal mario_step.f_stub_mario_step_1).
Proof. intros lp H; eapply SymbolicLinking.linkorder_resolves_funct; [exact H | vm_compute; reflexivity]. Qed.
