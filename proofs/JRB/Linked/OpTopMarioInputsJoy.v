(* ======================================================================= *)
(*  OpTopMarioInputsJoy.v — `f_update_mario_joystick_inputs` preserves     *)
(*  `tmi_input_no1410` (calling pure `atan2s`, writing offsets 2, 32, 36). *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge OpClightMarioInputs
  OpTopMarioInputs0xA OpTopMarioInputsPure OpTopMarioInputsBtnJoy.

Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog prog_comp_env.
Module M := mario.

Lemma tmi_linkorder_resolves : forall (q lp : Clight.program) fid (fn : Clight.function),
  linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) ->
  forall b, Genv.find_symbol (globalenv lp) fid = Some b ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn).
Proof.
  Local Transparent Linker_program Linker_def Linker_fundef.
  intros q lp fid fn Hlo Hdm b Hsym.
  unfold linkorder, Linker_program, linkorder_program in Hlo; destruct Hlo as [LOast _].
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hdm) as (gd' & Hdm' & Hlo_gd).
  destruct gd' as [fd' | v']; [| inv Hlo_gd].
  inversion Hlo_gd as [? ? Hflo |]; subst.
  inversion Hflo as [? |]; subst.
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hdm'; destruct Hdm' as (b0 & Hs0 & Hd0).
  change (Genv.find_symbol (globalenv lp) fid = Some b0) in Hs0; rewrite Hsym in Hs0; inv Hs0.
  exact (proj2 (Genv.find_funct_ptr_iff (Genv.globalenv lp) b0 (Internal fn)) Hd0).
Qed.

Lemma tmi_assign_ms_input_or_safe :
  forall (ge : genv) e le m bm ms_co tid k (Q : block -> Z -> Prop) tr le' m' out,
    (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv ge) M._input (co_members ms_co) = Errors.OK (2, Full) ->
    In k tmi_safe_input_bits ->
    (forall x, le ! tid = Some x -> Mem.load Mint16unsigned m bm 2 = Some x) ->
    (forall x, 2 <= x < 4 -> ~ Q bm x) ->
    le ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr)))
                               (Tstruct M._MarioState noattr)) M._input tushort)
               (Ebinop Oor (Etempvar tid tushort) (Econst_int (Int.repr k) tint) tint))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\ le' = le /\ tmi_input_no1410 bm m' /\
    Mem.unchanged_on Q m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros ge e le m bm ms_co tid k Q tr le' m' out Hco Hsu Hf_in Hk Hld Hdq Hm Hno Hex.
  inv Hex.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm Hco Hsu Hf_in Hlv) as (-> & -> & ->) end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rewrite Ptrofs.add_zero_l in Has; cbn [typeof] in Has; inv Has; [| cbn [access_mode] in *; discriminate] end.
  match goal with Ha : access_mode tushort = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
  cbn [Mem.storev] in *.
  match goal with Hst : Mem.store Mint16unsigned m bm (Ptrofs.unsigned (Ptrofs.repr 2)) _ = Some m' |- _ =>
    change (Ptrofs.unsigned (Ptrofs.repr 2)) with 2 in Hst; rename Hst into H_st end.
  destruct (tmi_store_unch_except Q Mint16unsigned m bm 2 _ m' H_st Hdq) as [Hu Hnb].
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ => rename Hev into H_ev end.
  inv H_ev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hlt : _ ! tid = Some _ |- _ => pose proof (Hld _ Hlt) as Hml end.
  destruct Hno as (inp0 & Hl0 & Hz0); rewrite Hl0 in Hml; inv Hml.
  match goal with Hs : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ =>
    change (sem_binary_operation ge Oor (Vint inp0) tushort (Vint (Int.repr k)) tint m)
      with (Some (Vint (Int.or inp0 (Int.repr k)))) in Hs; inv Hs end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hsc; inv Hsc end.
  assert (Hn' : tmi_input_no1410 bm m').
  { exists (Int.zero_ext 16 (Int.or inp0 (Int.repr k))); split.
    - pose proof (Mem.load_store_same _ _ _ _ _ _ H_st) as Hls.
      cbn [Val.load_result] in Hls.
      change (cast_int_int I16 Unsigned (Int.or inp0 (Int.repr k))) with (Int.zero_ext 16 (Int.or inp0 (Int.repr k))) in Hls.
      rewrite Int.zero_ext_idem in Hls by lia; exact Hls.
    - exact (tmi_or_safe_bit_preserves_1410_zero inp0 k Hz0 Hk). }
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hn' | split; [exact Hu | exact Hnb]]]]].
Qed.

Lemma tmi_update_mario_joystick_inputs_1410 :
  forall (lp : Clight.program) bm m t m' vres,
    linkorder M.prog lp -> linkorder math_util.prog lp -> tmi_input_no1410 bm m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal M.f_update_mario_joystick_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    t = E0 /\ tmi_input_no1410 bm m' /\
    Mem.unchanged_on (fun b o => b <> bm \/ (o <> 2 /\ o <> 3 /\ (o < 32 \/ 38 <= o))) m m' /\
    Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros lp bm m t m' vres HloM HloMU Hno Hcall.
  set (ge := globalenv lp) in *.
  set (Q := fun b o => b <> bm \/ (o <> 2 /\ o <> 3 /\ (o < 32 \/ 38 <= o))).
  assert (Hce_ext : forall id co, (prog_comp_env M.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co)
    by (intros id co; exact (linkorder_genv_cenv_extends lp M.prog id co HloM)).
  assert (Hfo_ce : forall s f ofs, check_field_ce mario_ce s f ofs None = true ->
            match mario_ce ! s with Some c => co_su c = Struct | None => False end ->
            exists co, (genv_cenv ge) ! s = Some co /\ co_su co = Struct /\
                       field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full)).
  { intros s f ofs Hchk Hsu0; destruct (check_field_ce_decode mario_ce s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    rewrite Hco in Hsu0; exists co; split; [exact (Hce_ext _ _ Hco) | split; [exact Hsu0 |]].
    unfold ge; rewrite (linkorder_field_offset_agree_ge lp M.prog f (co_members co) HloM Hcomp); exact Hfo. }
  assert (Hsu_ms : match mario_ce ! M._MarioState with Some c => co_su c = Struct | None => False end) by (vm_compute; reflexivity).
  destruct (Hfo_ce M._MarioState M._input 2 ltac:(vm_compute; reflexivity) Hsu_ms) as (ms_co & Hco & Hsu & Hf_in).
  assert (Hf_im : field_offset (genv_cenv ge) M._intendedMag (co_members ms_co) = Errors.OK (32, Full))
    by (destruct (Hfo_ce M._MarioState M._intendedMag 32 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hco in Hc; inv Hc; exact Hf).
  assert (Hf_iy : field_offset (genv_cenv ge) M._intendedYaw (co_members ms_co) = Errors.OK (36, Full))
    by (destruct (Hfo_ce M._MarioState M._intendedYaw 36 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hco in Hc; inv Hc; exact Hf).
  clear Hfo_ce Hsu_ms.
  assert (Hres_at : forall b, Genv.find_symbol ge math_util._atan2s = Some b -> Genv.find_funct_ptr ge b = Some (Internal math_util.f_atan2s))
    by (exact (tmi_linkorder_resolves math_util.prog lp math_util._atan2s math_util.f_atan2s HloMU ltac:(vm_compute; reflexivity))).
  assert (Hres_al : forall b, Genv.find_symbol ge math_util._atan2_lookup = Some b -> Genv.find_funct_ptr ge b = Some (Internal math_util.f_atan2_lookup))
    by (exact (tmi_linkorder_resolves math_util.prog lp math_util._atan2_lookup math_util.f_atan2_lookup HloMU ltac:(vm_compute; reflexivity))).
  assert (Hpure_set : forall le0 m0 s tr le1 m1 out,
            stmt_only_set_outside [M._m] s = true ->
            exec_stmt function_entry2 ge empty_env le0 m0 s tr le1 m1 out ->
            m1 = m0 /\ tr = E0 /\ out = Out_normal /\ le1 ! M._m = le0 ! M._m).
  { intros le0 m0 s tr le1 m1 out Hs Hex.
    pose proof (tmi_exec_pure_preserves_temps [M._m] _ _ _ _ _ _ _ _ _ Hex Hs) as (-> & -> & -> & HK).
    repeat split; exact (HK M._m (or_introl eq_refl)). }
  assert (Hdq_im : forall x, 32 <= x < 32 + size_chunk Mfloat32 -> ~ Q bm x) by (intros x Hx HQ; unfold Q in HQ; cbn in Hx; intuition lia).
  assert (Hdq_iy : forall x, 36 <= x < 36 + size_chunk Mint16signed -> ~ Q bm x) by (intros x Hx HQ; unfold Q in HQ; cbn in Hx; intuition lia).
  assert (Hdq_in : forall x, 2 <= x < 4 -> ~ Q bm x) by (intros x Hx HQ; unfold Q in HQ; intuition lia).
  assert (Hmod_f32 : 32 + size_chunk Mfloat32 <= Ptrofs.modulus) by (change (size_chunk Mfloat32) with 4; change Ptrofs.modulus with 4294967296; lia).
  assert (Hmod_s16 : 36 + size_chunk Mint16signed <= Ptrofs.modulus) by (change (size_chunk Mint16signed) with 2; change Ptrofs.modulus with 4294967296; lia).
  assert (Hge4_32 : 4 <= 32) by lia.
  assert (Hge4_36 : 4 <= 36) by lia.
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars M.f_update_mario_joystick_inputs = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params M.f_update_mario_joystick_inputs bind_parameter_temps] in Hbt; inv Hbt end.
  assert (Hm0 : (PTree.set M._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps M.f_update_mario_joystick_inputs))) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gss; reflexivity).
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body M.f_update_mario_joystick_inputs] in Hb; rename Hb into Hbody end.
  inv Hbody; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset M._controller _) _ _ _ _ |- _ => rename H1 into H_c end.
  apply Hpure_set in H_c; [destruct H_c as (-> & -> & _ & Hm1); rewrite PTree.gss in Hm1 | vm_compute; reflexivity].
  match goal with Hr1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'11 _) _) _) _ _ _ _ |- _ =>
    inv Hr1; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'11 _) _) _ _ _ _ |- _ =>
      apply Hpure_set in Hx; [destruct Hx as (_ & _ & Ho & _); congruence | vm_compute; reflexivity] end] end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'11 _) _) _ _ _ _ |- _ =>
    apply Hpure_set in H2; [destruct H2 as (-> & -> & _ & Hm2); rewrite Hm1 in Hm2 | vm_compute; reflexivity] end.
  assert (Hsq10 : forall le_s m_s tr_s le_o m_o out_s, le_s ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m_s ->
            exec_stmt function_entry2 ge empty_env le_s m_s
              (Ssequence (Sset M._t'10 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._squishTimer tuchar))
                (Sifthenelse (Ebinop Oeq (Etempvar M._t'10 tuchar) (Econst_int (Int.repr 0) tint) tint)
                  (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._intendedMag tfloat)
                    (Ebinop Odiv (Etempvar M._mag tfloat) (Econst_single (Float32.of_bits (Int.repr 1073741824)) tfloat) tfloat))
                  (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._intendedMag tfloat)
                    (Ebinop Odiv (Etempvar M._mag tfloat) (Econst_single (Float32.of_bits (Int.repr 1090519040)) tfloat) tfloat)))) tr_s le_o m_o out_s ->
            tr_s = E0 /\ out_s = Out_normal /\ le_o ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m_o /\
            Mem.unchanged_on Q m_s m_o /\ Mem.nextblock m_o = Mem.nextblock m_s).
  { intros le_s m_s tr_s le_o m_o out_s Hm_s Hn_s Hsq; inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
    match goal with Hx : exec_stmt _ _ _ _ _ (Sset M._t'10 _) _ _ _ _ |- _ => apply Hpure_set in Hx; [destruct Hx as (-> & -> & _ & Hmt); rewrite Hm_s in Hmt | vm_compute; reflexivity] end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end; destruct b.
    - match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        pose proof (tmi_assign_ms_field_safe ge empty_env _ _ bm ms_co M._intendedMag 32 tfloat Mfloat32 _ Q _ _ _ _
                      Hco Hsu Hf_im eq_refl Hge4_32 Hmod_f32 Hdq_im Hmt Hn_s Has) as (-> & -> & -> & Hn1 & Hu1 & Hnb1) end.
      split; [reflexivity | split; [reflexivity | split; [exact Hmt | split; [exact Hn1 | split; [exact Hu1 | exact Hnb1]]]]].
    - match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        pose proof (tmi_assign_ms_field_safe ge empty_env _ _ bm ms_co M._intendedMag 32 tfloat Mfloat32 _ Q _ _ _ _
                      Hco Hsu Hf_im eq_refl Hge4_32 Hmod_f32 Hdq_im Hmt Hn_s Has) as (-> & -> & -> & Hn1 & Hu1 & Hnb1) end.
      split; [reflexivity | split; [reflexivity | split; [exact Hmt | split; [exact Hn1 | split; [exact Hu1 | exact Hnb1]]]]]. }
  match goal with Hr2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'10 _) _) _) _ _ _ _ |- _ =>
    inv Hr2; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'10 _) _) _ _ _ _ |- _ => apply Hsq10 in Hx; [destruct Hx as (_ & Ho & _); congruence | exact Hm2 | exact Hno] end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'10 _) _) _ _ _ _ |- _ =>
    apply Hsq10 in Hsq; [destruct Hsq as (-> & _ & Hm3 & Hn3 & Hu3 & Hnb3) | exact Hm2 | exact Hno] end.
  match goal with Htail : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ _ |- _ =>
    inv Htail; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset M._t'2 _) _ _ _ _ |- _ => apply Hpure_set in Hx; [destruct Hx as (_ & _ & Ho & _); congruence | vm_compute; reflexivity] end] end.
  match goal with Ht2 : exec_stmt _ _ _ _ _ (Sset M._t'2 _) _ _ _ _ |- _ =>
    apply Hpure_set in Ht2; [destruct Ht2 as (-> & -> & _ & Hm4); rewrite Hm3 in Hm4 | vm_compute; reflexivity] end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - assert (Hatan_seq : forall le_a m_a tr_a le_o m_o out_a, le_a ! M._m = Some (Vptr bm Ptrofs.zero) ->
              exec_stmt function_entry2 ge empty_env le_a m_a
                (Ssequence (Sset M._t'8 (Efield (Ederef (Etempvar M._controller (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._stickY tfloat))
                  (Ssequence (Sset M._t'9 (Efield (Ederef (Etempvar M._controller (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._stickX tfloat))
                    (Scall (Some M._t'1) (Evar math_util._atan2s (Tfunction (tfloat :: tfloat :: nil) tshort cc_default))
                      (Eunop Oneg (Etempvar M._t'8 tfloat) tfloat :: Etempvar M._t'9 tfloat :: nil)))) tr_a le_o m_o out_a ->
              m_o = m_a /\ tr_a = E0 /\ out_a = Out_normal /\ le_o ! M._m = Some (Vptr bm Ptrofs.zero)).
    { intros le_a m_a tr_a le_o m_o out_a Hma Ha.
      inv Ha; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
      match goal with Hx : exec_stmt _ _ _ _ _ (Sset M._t'8 _) _ _ _ _ |- _ => apply Hpure_set in Hx; [destruct Hx as (-> & -> & _ & Hma1); rewrite Hma in Hma1 | vm_compute; reflexivity] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'9 _) _) _ _ _ _ |- _ => inv Hs; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with Hx : exec_stmt _ _ _ _ _ (Sset M._t'9 _) _ _ _ _ |- _ => apply Hpure_set in Hx; [destruct Hx as (-> & -> & _ & Hma2); rewrite Hma1 in Hma2 | vm_compute; reflexivity] end.
      match goal with Hsc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hsc end.
      match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [cbn [access_mode] in *; discriminate | | cbn [access_mode] in *; discriminate] end.
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr in Hfp; match goal with Hsy : Genv.find_symbol _ _ = Some _ |- _ => rewrite (Hres_at _ Hsy) in Hfp; inv Hfp end end.
      match goal with Hfc : eval_funcall _ _ _ (Internal math_util.f_atan2s) _ _ _ _ |- _ => destruct (tmi_atan2s_pure _ _ _ _ _ _ Hres_al Hfc) as [-> ->] end.
      split; [reflexivity | split; [reflexivity | split; [reflexivity | cbn [set_opttemp]; rewrite PTree.gso by discriminate; exact Hma2]]]. }
    assert (Hpre : forall le_a m_a tr_a le_o m_o out_a, le_a ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m_a ->
              exec_stmt function_entry2 ge empty_env le_a m_a
                (Ssequence
                  (Ssequence (Sset M._t'8 (Efield (Ederef (Etempvar M._controller (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._stickY tfloat))
                    (Ssequence (Sset M._t'9 (Efield (Ederef (Etempvar M._controller (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._stickX tfloat))
                      (Scall (Some M._t'1) (Evar math_util._atan2s (Tfunction (tfloat :: tfloat :: nil) tshort cc_default))
                        (Eunop Oneg (Etempvar M._t'8 tfloat) tfloat :: Etempvar M._t'9 tfloat :: nil))))
                  (Ssequence (Sset M._t'5 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._area (tptr (Tstruct M._Area noattr))))
                    (Ssequence (Sset M._t'6 (Efield (Ederef (Etempvar M._t'5 (tptr (Tstruct M._Area noattr))) (Tstruct M._Area noattr)) M._camera (tptr (Tstruct M._Camera noattr))))
                      (Ssequence (Sset M._t'7 (Efield (Ederef (Etempvar M._t'6 (tptr (Tstruct M._Camera noattr))) (Tstruct M._Camera noattr)) M._yaw tshort))
                        (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._intendedYaw tshort)
                          (Ebinop Oadd (Etempvar M._t'1 tshort) (Etempvar M._t'7 tshort) tint)))))) tr_a le_o m_o out_a ->
              tr_a = E0 /\ out_a = Out_normal /\ le_o ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m_o /\
              Mem.unchanged_on Q m_a m_o /\ Mem.nextblock m_o = Mem.nextblock m_a).
    { intros le_a m_a tr_a le_o m_o out_a Hma Hna Hpre0.
      inv Hpre0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'8 _) _) _ _ _ _ |- _ => apply Hatan_seq in Ha; [destruct Ha as (_ & _ & Ho & _); congruence | exact Hma] end].
      match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'8 _) _) _ _ _ _ |- _ => apply Hatan_seq in Ha; [destruct Ha as (-> & -> & _ & Hm5) | exact Hma] end.
      match goal with Hp : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'5 _) _) _ _ _ _ |- _ => inv Hp; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with H5 : exec_stmt _ _ _ _ _ (Sset M._t'5 _) _ _ _ _ |- _ => apply Hpure_set in H5; [destruct H5 as (-> & -> & _ & Hm6); rewrite Hm5 in Hm6 | vm_compute; reflexivity] end.
      match goal with Hp2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'6 _) _) _ _ _ _ |- _ => inv Hp2; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with H6 : exec_stmt _ _ _ _ _ (Sset M._t'6 _) _ _ _ _ |- _ => apply Hpure_set in H6; [destruct H6 as (-> & -> & _ & Hm7); rewrite Hm6 in Hm7 | vm_compute; reflexivity] end.
      match goal with Hp3 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'7 _) _) _ _ _ _ |- _ => inv Hp3; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with H7 : exec_stmt _ _ _ _ _ (Sset M._t'7 _) _ _ _ _ |- _ => apply Hpure_set in H7; [destruct H7 as (-> & -> & _ & Hm8); rewrite Hm7 in Hm8 | vm_compute; reflexivity] end.
      match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        pose proof (tmi_assign_ms_field_safe ge empty_env _ _ bm ms_co M._intendedYaw 36 tshort Mint16signed _ Q _ _ _ _
                      Hco Hsu Hf_iy eq_refl Hge4_36 Hmod_s16 Hdq_iy Hm8 Hna Has) as (-> & -> & -> & Hn9 & Hu9 & Hnb9) end.
      split; [reflexivity | split; [reflexivity | split; [exact Hm8 | split; [exact Hn9 | split; [exact Hu9 | exact Hnb9]]]]]. }
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
      inv Hbr; [| match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'8 _) _) _) _ _ _ _ |- _ =>
        apply Hpre in Hs1; [destruct Hs1 as (_ & Ho & _); congruence | exact Hm4 | exact Hn3] end] end.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'8 _) _) _) _ _ _ _ |- _ =>
      apply Hpre in Hs1; [destruct Hs1 as (-> & _ & Hm8 & Hn9 & Hu9 & Hnb9) | exact Hm4 | exact Hn3] end.
    match goal with Hin : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'4 _) _) _ _ _ _ |- _ =>
      inv Hin; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
    match goal with H4 : exec_stmt _ _ _ _ _ (Sset M._t'4 _) _ _ _ _ |- _ => inv H4 end.
    match goal with Hev : eval_expr _ _ _ _ (Efield _ M._input _) _ |- _ => inv Hev end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._input _) _ _ _ |- _ =>
      pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm8 Hco Hsu Hf_in Hlv) as (-> & -> & ->) end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
    match goal with Ha : access_mode tushort = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
    match goal with Hl0 : Mem.loadv Mint16unsigned _ _ = Some _ |- _ =>
      rewrite Ptrofs.add_zero_l in Hl0; unfold Mem.loadv in Hl0; change (Ptrofs.unsigned (Ptrofs.repr 2)) with 2 in Hl0; rename Hl0 into H_lin end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply tmi_assign_ms_input_or_safe in Has;
        [destruct Has as (-> & _ & _ & Hn10 & Hu10 & Hnb10) | exact Hco | exact Hsu | exact Hf_in | cbn; tauto |
         intros x Hx; rewrite PTree.gss in Hx; inv Hx; exact H_lin | exact Hdq_in | rewrite PTree.gso by discriminate; exact Hm8 | exact Hn9] end.
    split; [reflexivity | split; [exact Hn10 | split;
      [eapply Mem.unchanged_on_trans; [exact Hu3 | eapply Mem.unchanged_on_trans; [exact Hu9 | exact Hu10]] | congruence]]].
  - match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ _ |- _ =>
      inv Hbr; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset M._t'3 _) _ _ _ _ |- _ => apply Hpure_set in H3; [destruct H3 as (-> & -> & _ & Hm5); rewrite Hm4 in Hm5 | vm_compute; reflexivity] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      pose proof (tmi_assign_ms_field_safe ge empty_env _ _ bm ms_co M._intendedYaw 36 tshort Mint16signed _ Q _ _ _ _
                    Hco Hsu Hf_iy eq_refl Hge4_36 Hmod_s16 Hdq_iy Hm5 Hn3 Has) as (-> & _ & _ & Hn6 & Hu6 & Hnb6) end.
    split; [reflexivity | split; [exact Hn6 | split; [eapply Mem.unchanged_on_trans; [exact Hu3 | exact Hu6] | congruence]]].
Qed.
