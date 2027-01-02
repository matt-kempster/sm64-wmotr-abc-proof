(* OpTopMarioInputsWrap.v — Top-level `f_update_mario_inputs` 0xA + Hazard
   (`130 | 1280 = 1410`) ClightBigstep wrapper. Composes `OpTopMarioInputsFull`.
   Honest preconditions beyond `UpdateMarioInputs0xAHyp` (#426):
     1. `gShowDebugText = 0` (`b_dbg@0 = 0`)
     2. `bm@64 >= -11100.0f` (`m->pos[1]` above poison gas threshold)
     3. `b_er, b_env, bc, b_dbg, bmobj_p <> bm`
     4. `b_cam <> bm /\ b_cam <> bmobj_p` (`gCameraMovementFlags`)
     5. `Ptrofs.unsigned omobj + 308 <= Ptrofs.max_unsigned`
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore OpOutsideSaveCore OpClight0xAActionSafety OpClight0xAEvalExprSound OpClight0xASetterDischarge OpClightMarioInputs OpTopMarioInputs0xA OpTopMarioInputsPure OpTopMarioInputsGas OpTopMarioInputsBtnJoy OpTopMarioInputsJoy OpTopMarioInputsFull.

Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog prog_comp_env.
Module M := mario.

Definition tmi_wrap_Q (bm b : block) (o : Z) : Prop :=
  b <> bm \/ (o <> 2 /\ o <> 3 /\ (o < 4 \/ 12 <= o) /\ (o < 32 \/ 38 <= o) /\
              o <> 40 /\ o <> 41 /\ (o < 164 \/ 168 <= o)).

Local Lemma tmi_load_unch : forall (P : block -> Z -> Prop) ch m m' b o v,
  Mem.unchanged_on P m m' -> (forall x, o <= x < o + size_chunk ch -> P b x) ->
  Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v.
Proof. intros P ch m m' b o v Hu HP Hl; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu HP Hl). Qed.

Local Lemma tmi_env_no_gas_unch : forall m m' bm b_env,
  b_env <> bm -> (forall b_er o_er, Mem.load Mptr m b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm) ->
  Mem.unchanged_on (tmi_wrap_Q bm) m m' -> env_regions_no_poison_gas m b_env ->
  env_regions_no_poison_gas m' b_env /\
  (forall b_er o_er, Mem.load Mptr m' b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm).
Proof.
  intros m m' bm b_env Hne Hdisj Hu Hgas.
  assert (Hld : forall v, Mem.load Mptr m b_env 0 = Some v -> Mem.load Mptr m' b_env 0 = Some v) by (intros v Hl; exact (tmi_load_unch _ Mptr m m' b_env 0 v Hu (fun _ _ => or_introl Hne) Hl)).
  destruct Hgas as [Hnull | (b_er & o_er & nreg & Hptr & Hnn & Hbd & Hn & Hk)].
  - pose proof (Hld _ Hnull) as Hn'; split; [left; exact Hn' | intros b0 o0 H0; rewrite Hn' in H0; discriminate].
  - pose proof (Hld _ Hptr) as Hp'; pose proof (Hdisj _ _ Hptr) as Her; split; [right; exists b_er, o_er, nreg; repeat split; try assumption | intros b0 o0 H0; rewrite Hp' in H0; inv H0; exact Her].
    + exact (tmi_load_unch _ Mint16signed m m' b_er (Ptrofs.unsigned o_er) _ Hu (fun _ _ => or_introl Her) Hn).
    + intros k Hkr; destruct (Hk k Hkr) as (vid & Hlv & Hc); exists vid; split; [exact (tmi_load_unch _ Mint16signed m m' b_er _ _ Hu (fun _ _ => or_introl Her) Hlv) | exact Hc].
Qed.

Local Lemma tmi_union_fo_zero : forall ce f ms d, union_field_offset ce f ms = Errors.OK (d, Full) -> d = 0.
Proof.
  intros ce f ms; unfold union_field_offset.
  induction ms as [| [fn ft | fn ft w] ms IH]; intros d H; cbn in H; try discriminate.
  - destruct (ident_eq f fn); [inv H; pose proof (alignof_pos ce ft); unfold align, bitalignof; cbn [Z.add];
      rewrite (Z.div_small (alignof ce ft * 8 - 1) (alignof ce ft * 8)) by lia; reflexivity | exact (IH d H)].
  - destruct (ident_eq f fn); [cbn in H; repeat match goal with H0 : context [if ?c then _ else _] |- _ => destruct c; try discriminate end; inv H | exact (IH d H)].
Qed.

Local Lemma tmi_oInteractStatus_lval_inv : forall (ge : genv) e le m bmobj_p omobj ob_co un_co loc ofs bf,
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
  inv Hlv; match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  match goal with Hf : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf end;
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ => inv Hl1; [match goal with Hc : _ ! M.__727 = Some _ |- _ => rewrite Hun in Hc; inv Hc; match goal with Hd : co_su _ = _ |- _ => rewrite Hunu in Hd; discriminate end end |] end;
  match goal with Hty : typeof (Efield _ M._rawData _) = Tunion _ _ |- _ => cbn [typeof] in Hty; inv Hty end;
  match goal with Hc : _ ! M.__727 = Some _ |- _ => rewrite Hun in Hc; inv Hc end;
  match goal with He2 : eval_expr _ _ _ _ (Efield (Ederef _ _) M._rawData _) _ |- _ => inv He2 end;
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield (Ederef _ _) M._rawData _) _ _ _ |- _ => inv Hl2; [| match goal with Hc : _ ! M._Object = Some _ |- _ => rewrite Hob in Hc; inv Hc; match goal with Hd : co_su _ = _ |- _ => rewrite Hobu in Hd; discriminate end end] end;
  match goal with Hty : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Hty; inv Hty end;
  match goal with Hc : _ ! M._Object = Some _ |- _ => rewrite Hob in Hc; inv Hc end;
  match goal with Hf0 : field_offset _ M._rawData _ = Errors.OK _ |- _ => rewrite Hf_rd in Hf0; inv Hf0 end;
  match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3 end;
  match goal with Hd : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hd end;
  match goal with Ht : eval_expr _ _ _ _ (Etempvar M._t'5 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  rewrite Ht5 in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end;
  repeat match goal with Hd : deref_loc (typeof _) _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try discriminate; try (match goal with Hbf : load_bitfield (tarray _ _) _ _ _ _ _ _ _ |- _ => inv Hbf end) end;
  match goal with Hud : union_field_offset _ M._asS32 _ = Errors.OK _ |- _ => rewrite (tmi_union_fo_zero _ _ _ _ Hud) in * end;
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end;
  split; [reflexivity | split; [reflexivity | f_equal; change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.add_zero, Ptrofs.add_assoc; f_equal]].
Qed.

Local Notation tmi_ms_fn := (Tfunction ((tptr (Tstruct M._MarioState noattr)) :: nil) tvoid cc_default).

Local Lemma tmi_call_m_resolve : forall (lp : Clight.program) le m fid fn bm t le' m' out,
  resolves_lp lp fid (Internal fn) -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m
    (Scall None (Evar fid tmi_ms_fn) [Etempvar M._m (tptr (Tstruct M._MarioState noattr))]) t le' m' out ->
  exists vres, out = Out_normal /\ le' = le /\
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) [Vptr bm Ptrofs.zero] t m' vres.
Proof.
  intros lp le m fid fn bm t le' m' out Hres Hm Hsc.
  destruct (exec_call_inv Hsc) as (tyargs & tyres & cconv & vf & vargs & fd & vres & Hcf & Ha & Hargs & Hff & _ & Hfc & -> & ->).
  pose proof (ose_call_resolve_lp Hres Ha Hff) as ->.
  cbn [typeof classify_fun] in Hcf; inv Hcf.
  inv Hargs; match goal with Hr : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hr end.
  match goal with Hx : eval_expr _ _ _ _ (Etempvar M._m _) _ |- _ =>
    inv Hx; [match goal with Hv : _ ! M._m = Some _ |- _ => rewrite Hm in Hv; inv Hv end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
  cbn [set_opttemp]; exists vres; exact (conj eq_refl (conj eq_refl Hfc)).
Qed.

Local Lemma tmi_pure_set_m : forall ge le0 m0 s tr le1 m1 out,
  stmt_only_set_outside [M._m] s = true -> exec_stmt function_entry2 ge empty_env le0 m0 s tr le1 m1 out ->
  m1 = m0 /\ tr = E0 /\ out = Out_normal /\ le1 ! M._m = le0 ! M._m.
Proof.
  intros ge le0 m0 s tr le1 m1 out Hs Hex.
  pose proof (tmi_exec_pure_preserves_temps [M._m] _ _ _ _ _ _ _ _ _ Hex Hs) as (-> & -> & -> & HK).
  repeat split; exact (HK M._m (or_introl eq_refl)).
Qed.

Local Lemma tmi_set_normal : forall ge e le m id a t le' m' o, exec_stmt function_entry2 ge e le m (Sset id a) t le' m' o -> o = Out_normal.
Proof. intros ge e le m id a t le' m' o H; inv H; reflexivity. Qed.
Local Lemma tmi_assign_normal : forall ge e le m l r t le' m' o, exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' o -> o = Out_normal.
Proof. intros ge e le m l r t le' m' o H; inv H; reflexivity. Qed.
Local Lemma tmi_seq_normal : forall ge le m s1 s2 t le' m' out,
  (forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env le m s1 t0 l0 m0 o0 -> o0 = Out_normal) ->
  exec_stmt function_entry2 ge empty_env le m (Ssequence s1 s2) t le' m' out ->
  exists t1 t2 l1 m1, exec_stmt function_entry2 ge empty_env le m s1 t1 l1 m1 Out_normal /\
    exec_stmt function_entry2 ge empty_env l1 m1 s2 t2 le' m' out.
Proof. intros ge le m s1 s2 t le' m' out Hn H; inv H; [eauto 8 | exfalso; match goal with Hne : ?o <> Out_normal, Hs : exec_stmt _ _ _ _ _ _ _ _ _ ?o |- _ => exact (Hne (Hn _ _ _ _ Hs)) end]. Qed.
Local Lemma tmi_seq_set : forall ge le m id a s2 t le' m' out,
  exec_stmt function_entry2 ge empty_env le m (Ssequence (Sset id a) s2) t le' m' out ->
  exists t1 t2 l1 m1, exec_stmt function_entry2 ge empty_env le m (Sset id a) t1 l1 m1 Out_normal /\
    exec_stmt function_entry2 ge empty_env l1 m1 s2 t2 le' m' out.
Proof. intros ge le m id a s2 t le' m' out H; exact (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_set_normal _ _ _ _ _ _) H). Qed.
Local Lemma tmi_set_m_keep : forall ge le m id a t le' m' out,
  exec_stmt function_entry2 ge empty_env le m (Sset id a) t le' m' out -> id <> M._m ->
  m' = m /\ le' ! M._m = le ! M._m.
Proof. intros ge le m id a t le' m' out H Hne; inv H; split; [reflexivity | rewrite PTree.gso by (exact (not_eq_sym Hne)); reflexivity]. Qed.

Local Lemma tmi_stmt_normal_inv : forall ge le m s, stmt_only_set_outside [M._m] s = true ->
  forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env le m s t0 l0 m0 o0 -> o0 = Out_normal.
Proof. intros ge le m s Hs t0 l0 m0 o0 H; exact (proj1 (proj2 (proj2 (tmi_pure_set_m _ _ _ _ _ _ _ _ Hs H)))). Qed.

Local Lemma tmi_assign_ms_input_zero : forall ge le m bm ms_co tr le' m' out,
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) M._input (co_members ms_co) = Errors.OK (2, Full) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m
    (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort) (Econst_int (Int.repr 0) tint))
    tr le' m' out ->
  tr = E0 /\ out = Out_normal /\ le' = le /\ tmi_input_no1410 bm m' /\ Mem.unchanged_on (tmi_wrap_Q bm) m m'.
Proof.
  intros ge le m bm ms_co tr le' m' out Hms Hmsu Hf_in Hm Hex; inv Hex.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm Hms Hmsu Hf_in Hlv) as (-> & -> & ->) end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rewrite Ptrofs.add_zero_l in Has; cbn [typeof] in Has; inv Has; [| cbn [access_mode] in *; discriminate] end.
  cbn [tushort tuint tshort tint tptr access_mode Mem.storev] in *; try (match goal with Hc : By_value _ = By_value _ |- _ => inv Hc end).
  match goal with Hst : Mem.store Mint16unsigned m bm (Ptrofs.unsigned (Ptrofs.repr 2)) _ = Some m' |- _ =>
    change (Ptrofs.unsigned (Ptrofs.repr 2)) with 2 in Hst; rename Hst into H_st end.
  match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hsc; inv Hsc end.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split]]].
  - apply tmi_input_no1410_zero_init; pose proof (Mem.load_store_same _ _ _ _ _ _ H_st) as Hls; cbn [Val.load_result] in Hls; exact Hls.
  - eapply Mem.store_unchanged_on; [exact H_st | intros x Hx; unfold tmi_wrap_Q; cbn in Hx; intuition lia].
Qed.

Local Lemma tmi_or_input_stmt_safe : forall ge le m bm ms_co tid k tr le' m' out,
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) M._input (co_members ms_co) = Errors.OK (2, Full) ->
  tid <> M._m -> In k tmi_safe_input_bits -> le ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m ->
  exec_stmt function_entry2 ge empty_env le m
    (Ssequence (Sset tid (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
               (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                        (Ebinop Oor (Etempvar tid tushort) (Econst_int (Int.repr k) tint) tint)))
    tr le' m' out ->
  out = Out_normal /\ le' ! M._m = Some (Vptr bm Ptrofs.zero) /\
  tmi_input_no1410 bm m' /\ Mem.unchanged_on (fun b o => b <> bm \/ o < 2 \/ 4 <= o) m m'.
Proof.
  intros ge le m bm ms_co tid k tr le' m' out Hms Hmsu Hf_in Hne Hk Hm Hno Hseq.
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_set_normal _ _ _ _ _ _) Hseq) as (? & ? & l1 & m1 & Hs1 & Hs2).
  inv Hs1; match goal with Hev : eval_expr _ _ _ _ (Efield _ M._input _) _ |- _ => inv Hev end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._input _) _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm Hms Hmsu Hf_in Hlv) as (-> & -> & ->) end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  cbn [tushort tuint tshort tint tptr access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end).
  match goal with Hl : Mem.loadv Mint16unsigned _ _ = Some ?vv |- _ =>
    rewrite Ptrofs.add_zero_l in Hl; unfold Mem.loadv in Hl; change (Ptrofs.unsigned (Ptrofs.repr 2)) with 2 in Hl; rename Hl into Hld;
    assert (Hm1 : (PTree.set tid vv le) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm) end.
  eapply tmi_assign_ms_input_or_safe in Hs2;
    [destruct Hs2 as (-> & Ho & -> & Hn' & Hu' & _); exact (conj Ho (conj Hm1 (conj Hn' Hu')))
    | exact Hms | exact Hmsu | exact Hf_in | exact Hk | intros x Hx; rewrite PTree.gss in Hx; inv Hx; exact Hld
    | intros x Hx; cbn in Hx; intuition lia | exact Hm1 | exact Hno].
Qed.

Local Ltac tmi_call_step lp le m bm Hres Hl Hbody l' m' v' Hfc :=
  let Htmp := fresh "Htmp" in
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ H => match tmi_call_m_resolve lp le m _ _ bm _ _ _ _ Hres Hl H with ex_intro _ _ (conj Ho _) => Ho end) Hbody)
    as (? & ? & l' & m' & ?Hsc & Htmp);
  clear Hbody; rename Htmp into Hbody;
  destruct (tmi_call_m_resolve lp le m _ _ bm _ _ _ _ Hres Hl Hsc) as (v' & _ & -> & Hfc); clear Hsc.

Theorem tmi_update_mario_inputs_0xA_and_hazards :
  forall (lp : Clight.program) bm bc b_env b_dbg bmobj_p omobj bd bp istat m_in m' t vres,
    linkorder M.prog lp -> linkorder math_util.prog lp -> linkorder mario_step.prog lp ->
    bc <> bm -> b_env <> bm -> b_dbg <> bm -> bmobj_p <> bm ->
    (forall b_cam, Genv.find_symbol (globalenv lp) M._gCameraMovementFlags = Some b_cam -> b_cam <> bm /\ b_cam <> bmobj_p) ->
    Mem.load Mptr m_in bm 156 = Some (Vptr bc Ptrofs.zero) -> Mem.load Mint16unsigned m_in bc 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in bc 18 = Some (Vint bp) -> Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env -> env_regions_no_poison_gas m_in b_env ->
    (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm) ->
    Genv.find_symbol (globalenv lp) M._gShowDebugText = Some b_dbg -> Mem.load Mint8signed m_in b_dbg 0 = Some (Vint Int.zero) ->
    (exists py, Mem.load Mfloat32 m_in bm 64 = Some (Vsingle py) /\ Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) ->
    Mem.load Mptr m_in bm 136 = Some (Vptr bmobj_p omobj) -> Ptrofs.unsigned omobj + 308 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m_in bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) -> Int.and istat (Int.repr 19) = Int.zero ->
    tmi_geometry_inputs_step_hyp lp bm b_dbg bmobj_p omobj istat ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal M.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    exists inp, Mem.load Mint16unsigned m' bm 2 = Some (Vint inp) /\ Int.and inp (Int.repr 130) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.
Proof.
  intros lp bm bc b_env b_dbg bmobj_p omobj bd bp istat m_in m' t vres
    HloM HloMU HloMS Hbc_ne Henv_ne Hdbg_ne Hmo_ne Hcam_disj
    Hctrl Hbd Hbp Hbd0 Hbp0 Hsym_env Hgas Henv_disj Hsym_dbg Hdbg0 Hpy Hmo Hom_bd Histat Histat0 Hgeo_hyp Hcall.
  set (ge := globalenv lp) in *.
  destruct (tmi_update_mario_inputs_offsets lp HloM) as
    (ms_co & ob_co & un_co & Hms & Hmsu & Hf_in & Hf_fl & Hf_pf & Hf_wk & Hf_dj & Hf_mo & Hf_co & Hob & Hobu & Hf_rd & Hun & Hunu).
  assert (Hres_btn : resolves_lp lp M._update_mario_button_inputs (Internal M.f_update_mario_button_inputs)) by (eapply SymbolicLinking.linkorder_resolves_funct; [exact HloM | vm_compute; reflexivity]);
  assert (Hres_joy : resolves_lp lp M._update_mario_joystick_inputs (Internal M.f_update_mario_joystick_inputs)) by (eapply SymbolicLinking.linkorder_resolves_funct; [exact HloM | vm_compute; reflexivity]);
  assert (Hres_geo : resolves_lp lp M._update_mario_geometry_inputs (Internal M.f_update_mario_geometry_inputs)) by (eapply SymbolicLinking.linkorder_resolves_funct; [exact HloM | vm_compute; reflexivity]);
  assert (Hres_dbg : resolves_lp lp M._debug_print_speed_action_normal (Internal M.f_debug_print_speed_action_normal)) by (eapply SymbolicLinking.linkorder_resolves_funct; [exact HloM | vm_compute; reflexivity]);
  assert (Hres_st1 : resolves_lp lp M._stub_mario_step_1 (Internal mario_step.f_stub_mario_step_1)) by (eapply SymbolicLinking.linkorder_resolves_funct; [exact HloMS | vm_compute; reflexivity]).
  assert (Hmod32 : forall ofs, 0 <= ofs <= 200 -> ofs + size_chunk Mint32 <= Ptrofs.modulus) by (intros ofs Ho; change (size_chunk Mint32) with 4; change Ptrofs.modulus with 4294967296; lia);
  assert (Hmod8 : forall ofs, 0 <= ofs <= 200 -> ofs + size_chunk Mint8unsigned <= Ptrofs.modulus) by (intros ofs Ho; change (size_chunk Mint8unsigned) with 1; change Ptrofs.modulus with 4294967296; lia).
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  assert (Hvars : fn_vars M.f_update_mario_inputs = []) by (vm_compute; reflexivity);
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end;
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end;
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params M.f_update_mario_inputs bind_parameter_temps] in Hbt; inv Hbt end;
  assert (Hm0 : (PTree.set M._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps M.f_update_mario_inputs))) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gss; reflexivity);
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body M.f_update_mario_inputs] in Hb; rename Hb into Hbody end;
  match goal with H : Mem.load Mptr ?mi bm 156 = Some (Vptr bc Ptrofs.zero) |- _ => try rename mi into m_in end.
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_assign_normal _ _ _ _ _ _) Hbody) as (? & ? & l1 & mm1 & Hs1 & Hbody1); clear Hbody; rename Hbody1 into Hbody.
  assert (Hm1 : l1 ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on (tmi_wrap_Q bm) m_in mm1).
  { inv Hs1; match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._particleFlags 8 tuint _ _ _ Hm0 Hms Hmsu Hf_pf Hlv) as (-> & -> & ->) end.
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rewrite Ptrofs.add_zero_l in Has; cbn [typeof] in Has; inv Has; [| cbn [access_mode] in *; discriminate] end.
    cbn [tushort tuint tshort tint tptr access_mode Mem.storev] in *; try (match goal with Hc : By_value _ = By_value _ |- _ => inv Hc end).
    match goal with Hst : Mem.store Mint32 _ bm (Ptrofs.unsigned (Ptrofs.repr 8)) _ = Some mm1 |- _ => change (Ptrofs.unsigned (Ptrofs.repr 8)) with 8 in Hst; split; [exact Hm0 | eapply Mem.store_unchanged_on; [exact Hst | intros x Hx; unfold tmi_wrap_Q; cbn in Hx; intuition lia]] end. }
  destruct Hm1 as [Hl1 Hu1]; destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_assign_normal _ _ _ _ _ _) Hbody) as (? & ? & l2 & m2 & Hs2 & Hbody2); clear Hbody; rename Hbody2 into Hbody; destruct (tmi_assign_ms_input_zero _ _ _ _ _ _ _ _ _ Hms Hmsu Hf_in Hl1 Hs2) as (? & ? & -> & Hn2 & Hu2).
  assert (H3_n : forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env l1 m2 (Ssequence (Sset M._t'15 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._marioObj (tptr (Tstruct M._Object noattr)))) (Ssequence (Sset M._t'16 (Efield (Ederef (Etempvar M._t'15 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr)) M._collidedObjInteractTypes tuint)) (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._collidedObjInteractTypes tuint) (Etempvar M._t'16 tuint)))) t0 l0 m0 o0 -> o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m0 /\ Mem.unchanged_on (tmi_wrap_Q bm) m2 m0).
  { intros t0 l0 m0 o0 Hst3; destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hst3) as (? & ? & la & ma & Ha & Hb); destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Ha ltac:(discriminate)) as (-> & Hma); rewrite Hl1 in Hma; destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hb) as (? & ? & lb & mb & Hb1 & Hb2); destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Hb1 ltac:(discriminate)) as (-> & Hmb); rewrite Hma in Hmb; pose proof (tmi_assign_ms_field_safe _ _ _ _ bm ms_co M._collidedObjInteractTypes 164 tuint Mint32 _ (tmi_wrap_Q bm) _ _ _ _ Hms Hmsu Hf_co eq_refl ltac:(lia) (Hmod32 164 ltac:(lia)) (fun x Hx => ltac:(unfold tmi_wrap_Q; cbn in Hx; intuition lia)) Hmb Hn2 Hb2) as (_ & Ho & -> & Hn' & Hu' & _); exact (conj Ho (conj Hmb (conj Hn' Hu'))). }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (H3_n _ _ _ _ H)) Hbody) as (? & ? & l3 & m3 & Hs3 & Hbody3); clear Hbody; rename Hbody3 into Hbody; destruct (H3_n _ _ _ _ Hs3) as (_ & Hl3 & Hn3 & Hu3).
  assert (H4_n : forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env l3 m3 (Ssequence (Sset M._t'14 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._flags tuint)) (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._flags tuint) (Ebinop Oand (Etempvar M._t'14 tuint) (Econst_int (Int.repr 16777215) tint) tuint))) t0 l0 m0 o0 -> o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m0 /\ Mem.unchanged_on (tmi_wrap_Q bm) m3 m0).
  { intros t0 l0 m0 o0 Hst4; destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hst4) as (? & ? & la & ma & Ha & Hb); destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Ha ltac:(discriminate)) as (-> & Hma); rewrite Hl3 in Hma; pose proof (tmi_assign_ms_field_safe _ _ _ _ bm ms_co M._flags 4 tuint Mint32 _ (tmi_wrap_Q bm) _ _ _ _ Hms Hmsu Hf_fl eq_refl ltac:(lia) (Hmod32 4 ltac:(lia)) (fun x Hx => ltac:(unfold tmi_wrap_Q; cbn in Hx; intuition lia)) Hma Hn3 Hb) as (_ & Ho & -> & Hn' & Hu' & _); exact (conj Ho (conj Hma (conj Hn' Hu'))). }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (H4_n _ _ _ _ H)) Hbody) as (? & ? & l4 & m4 & Hs4 & Hbody4); clear Hbody; rename Hbody4 into Hbody; destruct (H4_n _ _ _ _ Hs4) as (_ & Hl4 & Hn4 & Hu4).
  assert (Hu_pre : Mem.unchanged_on (tmi_wrap_Q bm) m_in m4) by (eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.unchanged_on_trans; [exact Hu3 | exact Hu4]]]).
  (* 5-8. button, joystick, geometry, debug_print *)
  tmi_call_step lp l4 m4 bm Hres_btn Hl4 Hbody l5 m5 v5 Hfc5.
  destruct (tmi_update_mario_button_inputs_1410 lp bm bc bd bp m4 _ m5 v5 HloM Hbd0 Hbp0
              (tmi_load_unch _ Mptr m_in m4 bm 156 _ Hu_pre (fun x Hx => ltac:(unfold tmi_wrap_Q; unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; right; intuition lia)) Hctrl)
              (tmi_load_unch _ Mint16unsigned m_in m4 bc 16 _ Hu_pre (fun _ _ => or_introl Hbc_ne) Hbd)
              (tmi_load_unch _ Mint16unsigned m_in m4 bc 18 _ Hu_pre (fun _ _ => or_introl Hbc_ne) Hbp) Hn4 Hfc5) as (_ & Hn5 & Hu5_0 & _).
  assert (Hu5 : Mem.unchanged_on (tmi_wrap_Q bm) m4 m5) by (eapply Mem.unchanged_on_implies; [exact Hu5_0 | intros b o HQ _; unfold tmi_wrap_Q in HQ; destruct HQ as [Hb0 | (Hq2 & Hq3 & _ & _ & Hq40 & Hq41 & _)]; [left; exact Hb0 | right; exact (conj Hq2 (conj Hq3 (conj Hq40 Hq41)))]]).
  tmi_call_step lp l4 m5 bm Hres_joy Hl4 Hbody l6 m6 v6 Hfc6.
  destruct (tmi_update_mario_joystick_inputs_1410 lp bm m5 _ m6 v6 HloM HloMU Hn5 Hfc6) as (_ & Hn6 & Hu6_0 & _).
  assert (Hu6 : Mem.unchanged_on (tmi_wrap_Q bm) m5 m6) by (eapply Mem.unchanged_on_implies; [exact Hu6_0 | intros b o HQ _; unfold tmi_wrap_Q in HQ; destruct HQ as [Hb0 | (Hq2 & Hq3 & _ & Hq32 & _)]; [left; exact Hb0 | right; exact (conj Hq2 (conj Hq3 Hq32))]]).
  assert (Hu_6 : Mem.unchanged_on (tmi_wrap_Q bm) m_in m6) by (eapply Mem.unchanged_on_trans; [exact Hu_pre | eapply Mem.unchanged_on_trans; [exact Hu5 | exact Hu6]]).
  tmi_call_step lp l4 m6 bm Hres_geo Hl4 Hbody l7 m7 v7 Hfc7.
  destruct (tmi_env_no_gas_unch m_in m6 bm b_env Henv_ne Henv_disj Hu_6 Hgas) as [Hgas6 Henv_disj6].
  destruct (Hgeo_hyp m6 m7 _ v7 Hn6
              (let (py, Hp) := Hpy in ex_intro _ py (conj (tmi_load_unch _ Mfloat32 m_in m6 bm 64 _ Hu_6 (fun x Hx => ltac:(unfold tmi_wrap_Q; cbn [size_chunk] in Hx; right; intuition lia)) (proj1 Hp)) (proj2 Hp)))
              (ex_intro _ b_env (conj Hsym_env (conj Hgas6 Henv_disj6)))
              (tmi_load_unch _ Mint8signed m_in m6 b_dbg 0 _ Hu_6 (fun _ _ => or_introl Hdbg_ne) Hdbg0)
              (tmi_load_unch _ Mptr m_in m6 bm 136 _ Hu_6 (fun x Hx => ltac:(unfold tmi_wrap_Q; unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; right; intuition lia)) Hmo)
              (tmi_load_unch _ Mint32 m_in m6 bmobj_p _ _ Hu_6 (fun _ _ => or_introl Hmo_ne) Histat) Hfc7) as (Hn7 & Hdbg7 & Hmo7 & Histat7).
  tmi_call_step lp l4 m7 bm Hres_dbg Hl4 Hbody l8 m8 v8 Hfc8.
  destruct (tmi_debug_print_zero_noop ge m7 b_dbg [Vptr bm Ptrofs.zero] _ m8 v8 Hsym_dbg Hdbg7 Hfc8) as [-> _].
  (* 9. gCameraMovementFlags & 8192 *)
  assert (H9_n : forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env l4 m7
      (Ssequence (Sset M._t'10 (Evar M._gCameraMovementFlags tshort))
        (Sifthenelse (Ebinop Oand (Etempvar M._t'10 tshort) (Econst_int (Int.repr 8192) tint) tint)
          (Ssequence (Sset M._t'11 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._action tuint))
            (Sifthenelse (Ebinop Oand (Etempvar M._t'11 tuint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 26) tint) tint) tuint)
              (Ssequence (Sset M._t'13 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort) (Ebinop Oor (Etempvar M._t'13 tushort) (Econst_int (Int.repr 16) tint) tint)))
              (Ssequence (Sset M._t'12 (Evar M._gCameraMovementFlags tshort))
                (Sassign (Evar M._gCameraMovementFlags tshort) (Ebinop Oand (Etempvar M._t'12 tshort) (Eunop Onotint (Econst_int (Int.repr 8192) tint) tint) tint))))) Sskip))
      t0 l0 m0 o0 -> o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m0 /\
        Mem.load Mptr m0 bm 136 = Some (Vptr bmobj_p omobj) /\ Mem.load Mint32 m0 bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat)).
  { intros t0 l0 m0 o0 Hst9;
    destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hst9) as (? & ? & la & ma & Ha & Hb).
    destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Ha ltac:(discriminate)) as (-> & Hma); rewrite Hl4 in Hma.
    inv Hb; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; repeat split; assumption end].
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'11 _) _) _ _ _ _ |- _ =>
      destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hbr) as (? & ? & lb & mb & Hb1 & Hb2) end.
    destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Hb1 ltac:(discriminate)) as (-> & Hmb); rewrite Hma in Hmb.
    inv Hb2; destruct b.
    - match goal with Hi16 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'13 _) _) _ _ _ _ |- _ =>
        destruct (tmi_or_input_stmt_safe _ _ _ _ _ M._t'13 16 _ _ _ _ Hms Hmsu Hf_in ltac:(discriminate) ltac:(cbn; tauto) Hmb Hn7 Hi16) as (Ho & Hml & Hn9 & Hu9) end.
      repeat split; try assumption; [exact (tmi_load_unch _ Mptr m7 m0 bm 136 _ Hu9 (ltac:(intros y Hy; right; right; lia)) Hmo7)
                                    | exact (tmi_load_unch _ Mint32 m7 m0 bmobj_p _ _ Hu9 (fun _ _ => or_introl Hmo_ne) Histat7)].
    - match goal with Hcm : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'12 _) _) _ _ _ _ |- _ =>
        destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hcm) as (? & ? & lc & mc & Hc1 & Hc2) end.
      destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Hc1 ltac:(discriminate)) as (-> & Hmc); rewrite Hmb in Hmc.
      inv Hc2; match goal with Hlv : eval_lvalue _ _ _ _ (Evar M._gCameraMovementFlags _) _ _ _ |- _ => inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
      match goal with Hsy : Genv.find_symbol _ M._gCameraMovementFlags = Some ?bc0 |- _ => pose proof (Hcam_disj bc0 Hsy) as [Hcbm Hcmo] end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has; [| cbn [access_mode] in *; discriminate] end.
      cbn [tushort tuint tshort tint tptr access_mode Mem.storev] in *; try (match goal with Hc : By_value _ = By_value _ |- _ => inv Hc end).
      match goal with Hst : Mem.store _ _ ?bc0 _ _ = Some _ |- _ =>
        pose proof (Mem.store_unchanged_on (fun b _ => b <> bc0) _ _ _ _ _ _ Hst (fun _ _ H => H eq_refl)) as Hu_cam end.
      repeat split; try assumption.
      + destruct Hn7 as (inp & Hl0 & Hz0); exists inp; split; [exact (tmi_load_unch _ Mint16unsigned m7 m0 bm 2 _ Hu_cam (fun _ _ => not_eq_sym Hcbm) Hl0) | exact Hz0].
      + exact (tmi_load_unch _ Mptr m7 m0 bm 136 _ Hu_cam (fun _ _ => not_eq_sym Hcbm) Hmo7).
      + exact (tmi_load_unch _ Mint32 m7 m0 bmobj_p _ _ Hu_cam (fun _ _ => not_eq_sym Hcmo) Histat7). }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (H9_n _ _ _ _ H)) Hbody) as (? & ? & l9 & m9 & Hs9 & Hbody9); clear Hbody; rename Hbody9 into Hbody.
  destruct (H9_n _ _ _ _ Hs9) as (_ & Hl9 & Hn9 & Hmo9 & Histat9).
  (* 10. if (!(m->input & 3)) m->input |= 32; *)
  assert (H10_n : forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env l9 m9
      (Ssequence (Sset M._t'8 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
        (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar M._t'8 tushort) (Ebinop Oor (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 2) tint) tint) tint) tint)
          (Ssequence (Sset M._t'9 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
            (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort) (Ebinop Oor (Etempvar M._t'9 tushort) (Econst_int (Int.repr 32) tint) tint))) Sskip))
      t0 l0 m0 o0 -> o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m0 /\
        Mem.load Mptr m0 bm 136 = Some (Vptr bmobj_p omobj) /\ Mem.load Mint32 m0 bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat)).
  { intros t0 l0 m0 o0 Hst10;
    destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hst10) as (? & ? & la & ma & Ha & Hb).
    destruct (tmi_set_m_keep _ _ _ _ _ _ _ _ _ Ha ltac:(discriminate)) as (-> & Hma); rewrite Hl9 in Hma.
    inv Hb; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; repeat split; assumption end].
    match goal with Hi32 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'9 _) _) _ _ _ _ |- _ =>
      destruct (tmi_or_input_stmt_safe _ _ _ _ _ M._t'9 32 _ _ _ _ Hms Hmsu Hf_in ltac:(discriminate) ltac:(cbn; tauto) Hma Hn9 Hi32) as (Ho & Hml & Hn10 & Hu10) end.
    repeat split; try assumption; [exact (tmi_load_unch _ Mptr m9 m0 bm 136 _ Hu10 (ltac:(intros y Hy; right; right; lia)) Hmo9)
                                  | exact (tmi_load_unch _ Mint32 m9 m0 bmobj_p _ _ Hu10 (fun _ _ => or_introl Hmo_ne) Histat9)]. }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (H10_n _ _ _ _ H)) Hbody) as (? & ? & l10 & m10 & Hs10 & Hbody10); clear Hbody; rename Hbody10 into Hbody.
  destruct (H10_n _ _ _ _ Hs10) as (_ & Hl10 & Hn10 & Hmo10 & Histat10).
  (* 11. if (m->marioObj->oInteractStatus & 19) m->input |= 1024;  --> skipped *)
  assert (H11_n : forall t0 l0 m0 o0, exec_stmt function_entry2 ge empty_env l10 m10
      (Ssequence (Sset M._t'5 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._marioObj (tptr (Tstruct M._Object noattr))))
        (Ssequence (Sset M._t'6 (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar M._t'5 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr)) M._rawData (Tunion M.__727 noattr)) M._asS32 (tarray tint 80)) (Econst_int (Int.repr 43) tint) (tptr tint)) tint))
          (Sifthenelse (Ebinop Oand (Etempvar M._t'6 tint) (Ebinop Oor (Ebinop Oor (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 0) tint) tint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 1) tint) tint) tint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 4) tint) tint) tint) tint)
            (Ssequence (Sset M._t'7 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
              (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort) (Ebinop Oor (Etempvar M._t'7 tushort) (Econst_int (Int.repr 1024) tint) tint))) Sskip)))
      t0 l0 m0 o0 -> o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ m0 = m10).
  { intros t0 l0 m0 o0 Hst11;
    destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hst11) as (? & ? & l11a & m11a & Hs11a & Hs11b).
    assert (Ht5 : l11a ! M._t'5 = Some (Vptr bmobj_p omobj) /\ m11a = m10 /\ l11a ! M._m = Some (Vptr bm Ptrofs.zero)).
    { inv Hs11a; match goal with He : eval_expr _ _ _ _ (Efield _ M._marioObj _) _ |- _ => inv He end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._marioObj _) _ _ _ |- _ => pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._marioObj 136 _ _ _ _ Hl10 Hms Hmsu Hf_mo Hlv) as (-> & -> & ->) end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
      cbn [tushort tuint tshort tint tptr access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end).
      match goal with Hl : Mem.loadv Mptr _ _ = Some _ |- _ => rewrite Ptrofs.add_zero_l in Hl; unfold Mem.loadv in Hl; rewrite (Ptrofs.unsigned_repr 136) in Hl by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Hmo10 in Hl; inv Hl end.
      split; [rewrite PTree.gss; reflexivity | split; [reflexivity | rewrite PTree.gso by discriminate; exact Hl10]]. }
    destruct Ht5 as (Ht5 & -> & Hl11a).
    destruct (tmi_seq_set _ _ _ _ _ _ _ _ _ _ Hs11b) as (? & ? & l11b & m11b & Hs11b1 & Hs11b2).
    assert (Ht6 : l11b ! M._t'6 = Some (Vint istat) /\ m11b = m10 /\ l11b ! M._m = Some (Vptr bm Ptrofs.zero)).
    { inv Hs11b1; match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => pose proof (tmi_oInteractStatus_lval_inv _ empty_env _ _ bmobj_p omobj ob_co un_co _ _ _ Hob Hobu Hf_rd Hun Hunu Ht5 Hlv) as (-> & -> & Hofs_u) end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
      cbn [tushort tuint tshort tint tptr access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end).
      match goal with Hl : Mem.loadv Mint32 _ _ = Some _ |- _ => rename Hl into Hld end.
      unfold Mem.loadv in Hld; rewrite Hofs_u in Hld; unfold Ptrofs.add in Hld; rewrite (Ptrofs.unsigned_repr 308) in Hld by (change Ptrofs.max_unsigned with 4294967295; lia); pose proof (Ptrofs.unsigned_range omobj) as Homr; rewrite Ptrofs.unsigned_repr in Hld by (split; [lia | exact Hom_bd]); rewrite Histat10 in Hld; inv Hld.
      split; [rewrite PTree.gss; reflexivity | split; [reflexivity | rewrite PTree.gso by discriminate; exact Hl11a]]. }
    destruct Ht6 as (Ht6 & -> & Hl11b).
    inv Hs11b2; match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar M._t'6 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite Ht6 in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    repeat match goal with
           | Hx : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv Hx; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
           | Hx : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hx; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    repeat match goal with
           | H : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => vm_compute in H; inv H
           | H : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => vm_compute in H; inv H end.
    match goal with H : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => rename H into Hand end.
    unfold sem_binary_operation, sem_and, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast, tint in Hand; cbn [Archi.ptr64] in Hand; cbn in Hand; inv Hand.
    cbn [typeof bool_val classify_bool Archi.ptr64] in *; match goal with H : context [Int.and istat ?k] |- _ => assert (Hk19 : k = Int.repr 19) by (apply Int.same_bits_eq; intros i Hi; vm_compute; reflexivity); rewrite Hk19, Histat0 in H end; destruct b; [change (Int.eq Int.zero Int.zero) with true in *; discriminate |].
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; split; [reflexivity | split; [exact Hl11b | reflexivity]] end. }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (H11_n _ _ _ _ H)) Hbody) as (? & ? & l11 & m11 & Hs11 & Hbody11); clear Hbody; rename Hbody11 into Hbody.
  destruct (H11_n _ _ _ _ Hs11) as (_ & Hl11 & ->).
  (* 12-14. stub_mario_step_1(m), wallKickTimer (42), doubleJumpTimer (43) *)
  tmi_call_step lp l11 m10 bm Hres_st1 Hl11 Hbody l12 m12 v12 Hfc12.
  destruct (tmi_stub_mario_step_1_pure ge m10 [Vptr bm Ptrofs.zero] _ m12 v12 Hfc12) as [-> _].
  assert (Hdec : forall le0 m0 t_a t_b fld ofs tr le1 m1 outd, le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> (ofs = 42 \/ ofs = 43) ->
    field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) -> tmi_input_no1410 bm m0 ->
    stmt_only_set_outside [M._m] (Sset t_a (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld tuchar)) = true ->
    stmt_only_set_outside [M._m] (Sset t_b (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld tuchar)) = true ->
    exec_stmt function_entry2 ge empty_env le0 m0
      (Ssequence (Sset t_a (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld tuchar))
        (Sifthenelse (Ebinop Ogt (Etempvar t_a tuchar) (Econst_int (Int.repr 0) tint) tint)
          (Ssequence (Sset t_b (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld tuchar))
            (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld tuchar) (Ebinop Osub (Etempvar t_b tuchar) (Econst_int (Int.repr 1) tint) tint))) Sskip))
      tr le1 m1 outd -> outd = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m1).
  { intros le0 m0 t_a t_b fld ofs tr le1 m1 outd Hm_d Hofs Hff Hn_d Hsa Hsb Hex.
    destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_stmt_normal_inv _ _ _ _ Hsa) Hex) as (? & ? & la & ma & Ha & Hb).
    destruct (tmi_pure_set_m _ _ _ _ _ _ _ _ Hsa Ha) as (-> & _ & _ & Hma); rewrite Hm_d in Hma.
    inv Hb; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; auto end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_b _) _) _ _ _ _ |- _ =>
      destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (tmi_stmt_normal_inv _ _ _ _ Hsb) Hs) as (? & ? & lb & mb & Hb1 & Hb2) end.
    destruct (tmi_pure_set_m _ _ _ _ _ _ _ _ Hsb Hb1) as (-> & _ & _ & Hmb); rewrite Hma in Hmb.
    pose proof (tmi_assign_ms_field_safe _ _ _ _ bm ms_co fld ofs tuchar Mint8unsigned _ (fun _ _ => False) _ _ _ _
                  Hms Hmsu Hff eq_refl ltac:(destruct Hofs; lia) (Hmod8 ofs ltac:(destruct Hofs; lia)) (fun _ _ H => H) Hmb Hn_d Hb2) as (_ & Ho & -> & Hn1 & _ & _); auto. }
  destruct (tmi_seq_normal _ _ _ _ _ _ _ _ _ (fun _ _ _ _ H => proj1 (Hdec _ _ M._t'3 M._t'4 M._wallKickTimer 42 _ _ _ _ Hl11 (or_introl eq_refl) Hf_wk Hn10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H)) Hbody) as (? & ? & l13 & m13 & Hs13 & Hs14).
  destruct (Hdec _ _ M._t'3 M._t'4 M._wallKickTimer 42 _ _ _ _ Hl11 (or_introl eq_refl) Hf_wk Hn10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hs13) as (_ & Hl13 & Hn13); destruct (Hdec _ _ M._t'1 M._t'2 M._doubleJumpTimer 43 _ _ _ _ Hl13 (or_intror eq_refl) Hf_dj Hn13 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hs14) as (? & ? & Hn14); exact (tmi_input_no1410_split bm m' Hn14). Qed.
