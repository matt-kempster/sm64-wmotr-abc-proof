(* ======================================================================= *)
(* UmiSplit (GOAL 2, 2026-11-30): update_mario_inputs = prefix ; geometry  *)
(* call ; suffix, on the twelve-unit link, from the generated body.        *)
(* The walks are UmiFoot's (checked once on ge12: umi_chk12).              *)
(*   umi_split: every run of the real body is the prefix (footprint        *)
(*     pre_cells on Mario, input free of 0x8C2 given the controller's A    *)
(*     clear), one real run of update_mario_geometry_inputs on Mario, then *)
(*     the suffix statement;                                               *)
(*   umi_suf: with gShowDebugText FALSE the suffix writes only Mario's     *)
(*     input / wallKickTimer / doubleJumpTimer and gCameraMovementFlags,   *)
(*     and adds neither 0x882 nor INPUT_SQUISHED to input.                 *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require mario math_util mario_step camera level_update.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv MarioModel.MathGeomGated
  MarioModel.MathBodies MarioModel.RealFrameValue MarioModel.RealFrameLinked
  WMotRRequiresA.AirXc WMotRRequiresA.FpWalk WMotRRequiresA.UmiFoot.
From SM64.Proofs.WMotRRequiresA Require FlagBit MarioFoot BodyFrame FrameSplit ProRows RenderAnim CollWalk WMotRWorld.
(* the INPUT_SQUISHED repair's proved pieces (SKILL.md 2026-11-30 SQUISH,
   2026-12-06 SQ_DATA): who sets SURFACE_FLAG_DYNAMIC, the level's
   dynamic-surface gaps, and the world clause sq_data with its payoff at
   the squish test (SquishData.sq_guard_false) and its keepers *)
From SM64.Proofs.WMotRRequiresA Require SquishFlags SquishGap SquishData.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Definition u1_lv : expr := match upc 1 with Sassign lv _ => lv | _ => Evar 1%positive tint end.
Lemma upc1_eq : upc 1 = Sassign u1_lv (Econst_int (Int.repr 0) tint).
Proof. reflexivity. Qed.
Definition u6_a : expr := match upc 6 with Scall _ a _ => a | _ => Evar 1%positive tint end.
Definition u6_al : list expr := match upc 6 with Scall _ _ al => al | _ => [] end.
Lemma upc6_eq : upc 6 = Scall None u6_a u6_al.
Proof. reflexivity. Qed.
Definition s0_a : expr := match spc 0 with Scall _ a _ => a | _ => Evar 1%positive tint end.
Definition s0_al : list expr := match spc 0 with Scall _ _ al => al | _ => [] end.
Lemma spc0_eq : spc 0 = Scall None s0_a s0_al.
Proof. reflexivity. Qed.
Lemma u4_eq : exists a al, upc 4 = Scall None a al /\ mcall [M._update_mario_button_inputs] a al = true.
Proof. do 2 eexists. split; [reflexivity | vm_compute; reflexivity]. Qed.
Lemma u5_eq : exists a al, upc 5 = Scall None a al /\ mcall [M._update_mario_joystick_inputs] a al = true.
Proof. do 2 eexists. split; [reflexivity | vm_compute; reflexivity]. Qed.
Lemma mcall_geo : mcall [M._update_mario_geometry_inputs] u6_a u6_al = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mcall_dbg : mcall [M._debug_print_speed_action_normal] s0_a s0_al = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mobj136 : FrameSplit.mario_fo M._MarioState M._marioObj = Some (136, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma bits0 : bits_ok KM (Int.repr 0) = true /\ is_ti tint = true.
Proof. vm_compute. split; reflexivity. Qed.

Lemma mcall_inv : forall ids a al, mcall ids a al = true ->
  exists fid ta1 ta2 tr cc ta3 ta4,
    a = Evar fid (Tfunction [Tpointer (Tstruct M._MarioState ta1) ta2] tr cc)
    /\ al = [Etempvar M._m (Tpointer (Tstruct M._MarioState ta3) ta4)] /\ In fid ids.
Proof.
  intros ids a al H. unfold mcall in H.
  repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x; try discriminate H
    end.
  repeat match type of H with (_ && _) = true => apply andb_true_iff in H as [H ?] end.
  repeat match goal with E : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in E; subst end.
  apply existsb_exists in H as (x & Hin & Ex). apply Pos.eqb_eq in Ex. subst.
  do 7 eexists. split; [reflexivity |]. split; [reflexivity | exact Hin].
Qed.

Lemma scall_le : forall ge e le m optid a al t le' m' out,
  exec_stmt function_entry2 ge e le m (Scall optid a al) t le' m' out ->
  exists v, le' = set_opttemp optid v le /\ out = Out_normal.
Proof. intros. inv H. eauto. Qed.

Lemma no_call_inv : forall a al, no_call a al = true -> False.
Proof. intros a al H. discriminate H. Qed.

Ltac in_lit := solve [repeat (first [left; reflexivity | right])].

(* ---------------------------------------------------------------------- *)
(* 5. On the link.                                                          *)
(* ---------------------------------------------------------------------- *)

(* ... and in its last piece the flags are written by `t = flags; flags = t & e` only *)
Lemma spc_fw12 : match ge12 with Some ge => FlagBit.fw ge M._m suf_cells (mcall [M._stub_mario_step_1]) (spc 1) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.

Local Notation G := (lp_ge lp).
Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.
Let LOmath : linkorder math_util.prog lp := linked12_LO_math lp H12.
Let LOstp : linkorder mario_step.prog lp := linked12_LO_stp lp H12.
Let Rat : resolves_to G math_util._atan2_lookup math_util.f_atan2_lookup :=
  res_link lp _ _ _ LOmath math_dm_atan2_lookup.

Lemma walks : umi_walks G = true.
Proof. pose proof umi_chk12 as W. rewrite (ge12_ok lp H12) in W. exact W. Qed.

Ltac from_walks :=
  let W := fresh "W" in
  pose proof walks as W; unfold umi_walks in W;
  repeat match type of W with (_ && _) = true => apply andb_true_iff in W as [W ?] end;
  assumption.

Lemma gl0 : forall x b, In x [] -> Genv.find_symbol G x = Some b -> b <> bm.
Proof. intros x b []. Qed.

Lemma gl_cmf : forall x b, In x [M._gCameraMovementFlags] -> Genv.find_symbol G x = Some b -> b <> bm.
Proof.
  intros x b [<- | []] Hs E. subst b.
  assert (E : M._gCameraMovementFlags = level_update._gMarioStates)
    by (eapply Genv.genv_vars_inj; [exact Hs | exact Hbm]).
  destruct ids_chk as (_ & _ & _ & _ & N). rewrite E, Pos.eqb_refl in N. discriminate N.
Qed.

(* a no-locals one-parameter function: its body's run *)
Lemma fc1 : forall f g0 ty m v t m' vr,
  eval_funcall function_entry2 G m (Internal f) [v] t m' vr ->
  fn_vars f = nil -> fn_params f = [(g0, ty)] ->
  exists le le' t' out, le ! g0 = Some v
    /\ exec_stmt function_entry2 G empty_env le m (fn_body f) t' le' m' out.
Proof.
  intros f g0 ty m v t m' vr H Hv Hp.
  destruct (ProRows.fc_entry G m f [v] t m' vr Hv H) as (le & le' & t' & out & Hb & Hx).
  rewrite Hp in Hb. cbn [bind_parameter_temps] in Hb. injection Hb as <-.
  do 4 eexists. split; [apply PTree.gss | exact Hx].
Qed.

Lemma mcall_run : forall ids optid a al le m t le' m' out,
  mcall ids a al = true -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
  exists fid b fd vres, In fid ids /\ Genv.find_symbol G fid = Some b
    /\ Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd
    /\ eval_funcall function_entry2 G m fd [Vptr bm Ptrofs.zero] t m' vres.
Proof.
  intros ids optid a al le m t le' m' out Hc Hg Hx.
  destruct (mcall_inv _ _ _ Hc) as (fid & ta1 & ta2 & tr & cc & ta3 & ta4 & -> & -> & Hin).
  destruct (scall_evar_inv2 _ _ _ _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _) eq_refl)
    as (b & fd & tyargs & tyres & cc' & vargs & vres & Hs & Hf & Hcl & Hel & Hev).
  cbn in Hcl. injection Hcl as <- <- <-.
  inv Hel. match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in H end.
  match goal with H : le ! M._m = Some ?v |- _ => rewrite Hg in H; injection H as <- end.
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  exists fid, b, fd, vres. auto.
Qed.

(* ---- update_mario_button_inputs ---- *)
Definition ctl_ok (m : mem) : Prop :=
  forall bc oc, Mem.load Mint32 m bm 156 = Some (Vptr bc oc) ->
    bc <> bm /\ forall d w, (d = 16 \/ d = 18) ->
      Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr d))) = Some (Vint w) ->
      Int.and w (Int.repr 32768) = Int.zero.

Lemma ctl_skip : forall t1 t2 fld d s le m t le' m' out,
  FrameSplit.fo_of (prog_comp_env mario.prog) M._Controller fld = Some (d, Full) -> (d = 16 \/ d = 18) ->
  Pos.eqb t1 M._m = false -> Pos.eqb t2 M._m = false ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) -> ctl_ok m ->
  exec_stmt function_entry2 G empty_env le m (ctl_blk t1 t2 fld s) t le' m' out ->
  m' = m /\ le' ! M._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal.
Proof.
  intros t1 t2 fld d s le m t le' m' out Hfo Hd N1 N2 Hg Hc Hx.
  apply Pos.eqb_neq in N1, N2.
  unfold ctl_blk in Hx.
  apply (FrameSplit.seq_set_inv lp) in Hx as (v1 & E1 & Hx).
  destruct fo_chk as (Fc & _ & _).
  destruct (ProRows.ev_fld lp H12 bm _ _ _ _ _ (tptr (Tstruct M._Controller noattr)) Mint32 156 _ Hg (conj eq_refl eq_refl) Fc
              ltac:(lia) eq_refl E1) as (_ & L1).
  apply (FrameSplit.seq_set_inv lp) in Hx as (v2 & E2 & Hx).
  assert (Hfo' : forall co, (genv_cenv G) ! M._Controller = Some co ->
            field_offset G fld (co_members co) = OK (d, Full))
    by (intros co Hco; exact (FrameSplit.lp_fo lp LOm _ _ co _ Hco Hfo)).
  destruct (RenderAnim.ev_fld G empty_env m _ t1 M._Controller fld tushort v2 Mint16unsigned d Hfo'
              eq_refl E2) as (b & o & Hb & L2).
  rewrite PTree.gss in Hb. injection Hb as ->.
  cbn [Mem.loadv] in L2.
  destruct (Hc b o L1) as (_ & Hw).
  apply ProRows.x_if in Hx as (vc & bc & Ec & Bc & Hx).
  apply eval_expr_Ebinop_inv in Ec as (va & vb & Ea & Eb & Sb).
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  apply eval_expr_Econst_int_val in Eb. subst vb.
  destruct v2; try (cbn in Sb; discriminate Sb).
  cbn in Sb. injection Sb as <-.
  rewrite (Hw d i Hd L2) in Bc.
  apply ProRows.bv_int in Bc. subst bc. cbv iota in Hx. cbn in Hx.
  apply ProRows.x_skip in Hx as (-> & -> & ->).
  split; [reflexivity |]. split; [| reflexivity].
  rewrite PTree.gso by exact (not_eq_sym N2). rewrite PTree.gso by exact (not_eq_sym N1). exact Hg.
Qed.

Lemma ctl_seq : forall t1 t2 fld d s s2 le m t le' m' out,
  FrameSplit.fo_of (prog_comp_env mario.prog) M._Controller fld = Some (d, Full) -> (d = 16 \/ d = 18) ->
  Pos.eqb t1 M._m = false -> Pos.eqb t2 M._m = false ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) -> ctl_ok m ->
  exec_stmt function_entry2 G empty_env le m (Ssequence (ctl_blk t1 t2 fld s) s2) t le' m' out ->
  exists le1 t1', le1 ! M._m = Some (Vptr bm Ptrofs.zero)
    /\ exec_stmt function_entry2 G empty_env le1 m s2 t1' le' m' out.
Proof.
  intros t1 t2 fld d s s2 le m t le' m' out Hfo Hd N1 N2 Hg Hc Hx. inv Hx.
  - match goal with H : exec_stmt _ _ _ _ _ (ctl_blk _ _ _ _) _ _ _ _ |- _ =>
      destruct (ctl_skip _ _ _ _ _ _ _ _ _ _ _ Hfo Hd N1 N2 Hg Hc H) as (-> & G1 & _) end.
    eauto.
  - match goal with H : exec_stmt _ _ _ _ _ (ctl_blk _ _ _ _) _ _ _ _ |- _ =>
      destruct (ctl_skip _ _ _ _ _ _ _ _ _ _ _ Hfo Hd N1 N2 Hg Hc H) as (_ & _ & E) end.
    congruence.
Qed.

Lemma btn_run : forall m t m' vr,
  eval_funcall function_entry2 G m (Internal M.f_update_mario_button_inputs) [Vptr bm Ptrofs.zero] t m' vr ->
  fp bm Ptrofs.zero btn_cells m m' /\ (ctl_ok m -> ib bm KM m -> ib bm KM m').
Proof.
  intros m t m' vr Hev. split.
  - eapply (fp_funcall G M._m _ bm Ptrofs.zero btn_cells no_call M.f_update_mario_button_inputs);
      [reflexivity | reflexivity | | from_walks | exact Hev].
    intros optid a al le m0 t0 le' m0' out Hok. discriminate Hok.
  - intros Hc Hib.
    destruct (fc1 _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le & le' & t' & out & Hg & Hx).
    rewrite btn_body_eq in Hx.
    destruct bpc0_eq as (s0 & E0). destruct bpc1_eq as (s1 & E1).
    destruct fo_chk as (_ & F18 & F16). destruct ids_chk as (I20 & I21 & I17 & I18 & _).
    rewrite E0 in Hx.
    destruct (ctl_seq _ _ _ _ _ _ _ _ _ _ _ _ F18 (or_intror eq_refl) I20 I21 Hg Hc Hx) as (le1 & t1 & G1 & Hx1).
    rewrite E1 in Hx1.
    destruct (ctl_seq _ _ _ _ _ _ _ _ _ _ _ _ F16 (or_introl eq_refl) I17 I18 G1 Hc Hx1) as (le2 & t2 & G2 & Hx2).
    refine (proj1 (ib_walk G M._m bm KM [] gl0 no_call _ _ _ _ _ _ _ _ _ Hx2 eq_refl _ G2 Hib)).
    + intros optid a al le0 m0 t0 le0' m0' out0 Hok. discriminate Hok.
    + from_walks.
Qed.

(* ---- update_mario_joystick_inputs ---- *)
Lemma atan_memid : forall optid a al le m t le' m' out,
  atan_ok a al = true ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out -> m' = m.
Proof.
  intros optid a al le m t le' m' out Hok Hx.
  destruct (is_call_inv _ _ Hok) as (fid & targs & tres & cc & -> & [<- | []]).
  destruct (scall_evar_inv2 _ _ _ _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _) eq_refl)
    as (b & fd & tyargs & tyres & cc' & vargs & vres & Hs & Hf & _ & _ & Hev).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOmath dm_atan) Hs Hf) in Hev.
  exact (proj1 (atan2s_value_contract G Rat _ _ _ _ _ Hev)).
Qed.

Lemma joy_run : forall m t m' vr,
  eval_funcall function_entry2 G m (Internal M.f_update_mario_joystick_inputs) [Vptr bm Ptrofs.zero] t m' vr ->
  fp bm Ptrofs.zero joy_cells m m' /\ (ib bm KM m -> ib bm KM m').
Proof.
  intros m t m' vr Hev. split.
  - eapply (fp_funcall G M._m _ bm Ptrofs.zero joy_cells atan_ok M.f_update_mario_joystick_inputs);
      [reflexivity | reflexivity | | from_walks | exact Hev].
    intros optid a al le m0 t0 le' m0' out Hok _ Hx.
    rewrite (atan_memid _ _ _ _ _ _ _ _ _ Hok Hx). apply fp_refl.
  - intros Hib.
    destruct (fc1 _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le & le' & t' & out & Hg & Hx).
    refine (proj1 (ib_walk G M._m bm KM [] gl0 atan_ok _ _ _ _ _ _ _ _ _ Hx eq_refl _ Hg Hib)).
    + intros optid a al le0 m0 t0 le0' m0' out0 Hok _ Hx0 H0.
      rewrite (atan_memid _ _ _ _ _ _ _ _ _ Hok Hx0). exact H0.
    + from_walks.
Qed.

(* ---- stub_mario_step_1, debug_print_speed_action_normal ---- *)
Lemma stub_memid : forall optid a al le m t le' m' out,
  mcall [M._stub_mario_step_1] a al = true -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out -> m' = m.
Proof.
  intros optid a al le m t le' m' out Hc Hg Hx.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ Hc Hg Hx) as (fid & b & fd & vres & [<- | []] & Hs & Hf & Hev).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOstp dm_stub) Hs Hf) in Hev.
  destruct (fc1 _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le0 & le0' & t' & out0 & _ & Hx0).
  apply ProRows.x_skip in Hx0 as (_ & -> & _). reflexivity.
Qed.

Definition dbg_off (m : mem) : Prop :=
  forall b, Genv.find_symbol G M._gShowDebugText = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).

Lemma dbg_memid : forall optid a al le m t le' m' out,
  mcall [M._debug_print_speed_action_normal] a al = true -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  dbg_off m ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out -> m' = m.
Proof.
  intros optid a al le m t le' m' out Hc Hg Hd Hx.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ Hc Hg Hx) as (fid & b & fd & vres & [<- | []] & Hs & Hf & Hev).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_dbg) Hs Hf) in Hev.
  destruct (fc1 _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le0 & le0' & t' & out0 & _ & Hx0).
  rewrite dbg_body_eq in Hx0.
  apply (FrameSplit.seq_set_inv lp) in Hx0 as (v3 & E3 & Hx0).
  destruct (ProRows.ev_gvar G _ _ _ tschar Mint8signed _ eq_refl E3) as (bd & Sd & Ld).
  rewrite (Hd bd Sd) in Ld. injection Ld as <-.
  apply ProRows.x_if in Hx0 as (vc & bc & Ec & Bc & Hx0).
  apply eval_expr_Etempvar_val in Ec. rewrite PTree.gss in Ec. injection Ec as <-.
  cbn in Bc. injection Bc as <-. cbn in Hx0.
  apply ProRows.x_skip in Hx0 as (_ & -> & _). reflexivity.
Qed.

(* ---- the footprint, read off ---- *)
Lemma fpx_load : forall cells gl m m' ch b z,
  fpx G bm cells gl m m' ->
  (forall i, z <= i < z + size_chunk ch -> ~ incell bm Ptrofs.zero cells b i) -> ~ gblk G gl b ->
  Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros cells gl m m' ch b z (U & N & P) Hc Hg.
  destruct (plt b (Mem.nextblock m)) as [V | V].
  - eapply Mem.load_unchanged_on_1; [exact U | exact V |]. intros i Hi. split; [exact (Hc i Hi) | exact Hg].
  - rewrite (ProRows.load_invalid m ch b z V). apply ProRows.load_invalid.
    unfold Mem.valid_block in *. rewrite N. exact V.
Qed.

Ltac nocell := let i := fresh "i" in let Hi := fresh "Hi" in let d := fresh "d" in
  let s := fresh "s" in let Hin := fresh "Hin" in let R := fresh "R" in let E := fresh "E" in
  intros i Hi (_ & d & s & Hin & R); cbn [size_chunk] in Hi;
  cbn [In pre_cells suf_cells btn_cells joy_cells] in Hin;
  repeat (destruct Hin as [E | Hin]; [injection E as <- <-; rewrite cbase0 in R by lia; lia |]);
  destruct Hin.

Lemma ctl_keep : forall m m', fpx G bm pre_cells [] m m' -> ctl_ok m -> ctl_ok m'.
Proof.
  intros m m' F Hc bc oc L.
  rewrite (fpx_load _ _ _ _ _ _ _ F) in L; [| nocell | intros (x & [] & _)].
  destruct (Hc bc oc L) as (Nb & Hw). split; [exact Nb |].
  intros d w Hd L2. rewrite (fpx_load _ _ _ _ _ _ _ F) in L2; [exact (Hw d w Hd L2) | | intros (x & [] & _)].
  intros i _ (E & _). exact (Nb E).
Qed.

Lemma pre_call_fpx : forall optid a al le m t le' m' out,
  mcall [M._update_mario_button_inputs; M._update_mario_joystick_inputs] a al = true ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out -> fpx G bm pre_cells [] m m'.
Proof.
  intros optid a al le m t le' m' out Hc Hg Hx.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ Hc Hg Hx) as (fid & b & fd & vres & Hin & Hs & Hf & Hev).
  destruct Hin as [<- | [<- | []]].
  - rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_btn) Hs Hf) in Hev.
    apply fp_fpx. refine (fp_mono _ _ btn_cells _ _ _ _ (proj1 (btn_run _ _ _ _ Hev))).
    intros c Hc'. cbn [btn_cells In] in Hc'. unfold pre_cells.
    repeat (destruct Hc' as [<- | Hc']; [in_lit |]). destruct Hc'.
  - rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_joy) Hs Hf) in Hev.
    apply fp_fpx. refine (fp_mono _ _ joy_cells _ _ _ _ (proj1 (joy_run _ _ _ _ Hev))).
    intros c Hc'. cbn [joy_cells In] in Hc'. unfold pre_cells.
    repeat (destruct Hc' as [<- | Hc']; [in_lit |]). destruct Hc'.
Qed.

(* ==================================================================== *)
(* THE SPLIT                                                            *)
(* ==================================================================== *)
Theorem umi_split : forall m t m' vr,
  eval_funcall function_entry2 G m (Internal M.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vr ->
  exists m1 t1 m2 vr1 le2 t2 le' out,
    fpx G bm pre_cells [] m m1
    /\ (ctl_ok m -> ib bm KM m1)
    /\ eval_funcall function_entry2 G m1 (Internal M.f_update_mario_geometry_inputs)
         [Vptr bm Ptrofs.zero] t1 m2 vr1
    /\ le2 ! M._m = Some (Vptr bm Ptrofs.zero)
    /\ exec_stmt function_entry2 G empty_env le2 m2 (upc 7) t2 le' m' out.
Proof.
  intros m t m' vr Hev.
  destruct (fc1 _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le0 & le' & t' & out & Hg0 & Hx).
  rewrite umi_body_eq in Hx.
  assert (S0 : strt (upc 0) = true) by (vm_compute; reflexivity).
  assert (S1 : strt (upc 1) = true) by (vm_compute; reflexivity).
  assert (S2 : strt (upc 2) = true) by (vm_compute; reflexivity).
  assert (S3 : strt (upc 3) = true) by (vm_compute; reflexivity).
  assert (S4 : strt (upc 4) = true) by (vm_compute; reflexivity).
  assert (S5 : strt (upc 5) = true) by (vm_compute; reflexivity).
  assert (S6 : strt (upc 6) = true) by (vm_compute; reflexivity).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx S0) as (ta0 & le1 & m01 & tb0 & X0 & Hx1).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx1 S1) as (ta1 & le2 & m02 & tb1 & X1 & Hx2).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx2 S2) as (ta2 & le3 & m03 & tb2 & X2 & Hx3).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx3 S3) as (ta3 & le4 & m04 & tb3 & X3 & Hx4).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx4 S4) as (ta4 & le5 & m05 & tb4 & X4 & Hx5).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx5 S5) as (ta5 & le6 & m06 & tb5 & X5 & Hx6).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx6 S6) as (ta6 & le7 & m07 & tb6 & X6 & Hx7).
  (* the prefix footprint *)
  assert (FW : forallb (fpx_chk G M._m pre_cells [] (mcall [M._update_mario_button_inputs; M._update_mario_joystick_inputs]))
       [upc 0; upc 1; upc 2; upc 3; upc 4; upc 5] = true) by from_walks.
  rewrite forallb_forall in FW.
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X0 eq_refl (FW (upc 0) ltac:(in_lit)) Hg0) as (F0 & G1).
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X1 eq_refl (FW (upc 1) ltac:(in_lit)) G1) as (F1 & G2).
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X2 eq_refl (FW (upc 2) ltac:(in_lit)) G2) as (F2 & G3).
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X3 eq_refl (FW (upc 3) ltac:(in_lit)) G3) as (F3 & G4).
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X4 eq_refl (FW (upc 4) ltac:(in_lit)) G4) as (F4 & G5).
  destruct (fpx_walk G M._m bm pre_cells [] _ pre_call_fpx _ _ _ _ _ _ _ _ X5 eq_refl (FW (upc 5) ltac:(in_lit)) G5) as (F5 & G6).
  (* the geometry call *)
  rewrite upc6_eq in X6.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ mcall_geo G6 X6) as (fid & b & fd & vres & [<- | []] & Hs & Hf & Hev6).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_geo) Hs Hf) in Hev6.
  destruct (scall_le _ _ _ _ _ _ _ _ _ _ _ X6) as (v7 & E7 & _). cbn [set_opttemp] in E7. subst le7.
  exists m06, ta6, m07, vres, le6, tb6, le', out.
  split; [exact (fpx_trans _ _ _ _ _ _ _ F0 (fpx_trans _ _ _ _ _ _ _ F1 (fpx_trans _ _ _ _ _ _ _ F2
                   (fpx_trans _ _ _ _ _ _ _ F3 (fpx_trans _ _ _ _ _ _ _ F4 F5))))) |].
  split; [| split; [exact Hev6 | split; [exact G6 | exact Hx7]]].
  intros Hc.
  (* input := 0 *)
  rewrite upc1_eq in X1.
  destruct bits0 as (B0 & T0).
  assert (Hlv : inp_lv G M._m u1_lv = true) by from_walks.
  pose proof (inp_const_ib G M._m bm KM _ _ _ _ _ _ _ _ _ Hlv B0 T0 G1 X1) as I2.
  (* the two stores *)
  assert (IW : forallb (ib_chk G M._m KM [] no_call) [upc 2; upc 3] = true) by from_walks.
  rewrite forallb_forall in IW.
  assert (NC : forall optid a al le m t le' m' out, no_call a al = true -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
             exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out -> ib bm KM m -> ib bm KM m')
    by (intros optid a al le0' m0 t0 le0'' m0' out0 Hok; discriminate Hok).
  destruct (ib_walk G M._m bm KM [] gl0 no_call NC _ _ _ _ _ _ _ _ X2 eq_refl (IW (upc 2) ltac:(in_lit)) G2 I2) as (I3 & _).
  destruct (ib_walk G M._m bm KM [] gl0 no_call NC _ _ _ _ _ _ _ _ X3 eq_refl (IW (upc 3) ltac:(in_lit)) G3 I3) as (I4 & _).
  (* the button call: A clear at its entry *)
  assert (Hc4 : ctl_ok m04).
  { apply (ctl_keep m); [| exact Hc].
    exact (fpx_trans _ _ _ _ _ _ _ F0 (fpx_trans _ _ _ _ _ _ _ F1 (fpx_trans _ _ _ _ _ _ _ F2 F3))). }
  destruct u4_eq as (a4 & al4 & E4 & C4). rewrite E4 in X4.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ C4 G4 X4) as (fid4 & b4 & fd4 & vres4 & [<- | []] & Hs4 & Hf4 & Hev4).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_btn) Hs4 Hf4) in Hev4.
  pose proof (proj2 (btn_run _ _ _ _ Hev4) Hc4 I4) as I5.
  destruct u5_eq as (a5 & al5 & E5 & C5). rewrite E5 in X5.
  destruct (mcall_run _ _ _ _ _ _ _ _ _ _ C5 G5 X5) as (fid5 & b5 & fd5 & vres5 & [<- | []] & Hs5 & Hf5 & Hev5).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_joy) Hs5 Hf5) in Hev5.
  exact (proj2 (joy_run _ _ _ _ Hev5) I5).
Qed.

(* Mario's object, off his state and the camera flags, with the stomp bits
   of its oInteractStatus clear (WMotRWorld.wmotr_objects) *)
Definition stomp_ok (m : mem) : Prop :=
  exists ob oo s, Mem.load Mint32 m bm 136 = Some (Vptr ob oo) /\ ob <> bm
    /\ (forall b, Genv.find_symbol G M._gCameraMovementFlags = Some b -> b <> ob)
    /\ Ptrofs.unsigned oo + 608 <= Ptrofs.modulus
    /\ Mem.load Mint32 m ob (Ptrofs.unsigned oo + WMotRWorld.O_INTERACT_STATUS) = Some (Vint s)
    /\ Int.and s (Int.repr WMotRWorld.STOMP_BITS) = Int.zero.

Lemma stomp_keep : forall m m', fpx G bm suf_cells [M._gCameraMovementFlags] m m' -> stomp_ok m -> stomp_ok m'.
Proof.
  intros m m' F (ob & oo & s & L & Nb & Nc & R & Ls & Hs). exists ob, oo, s.
  assert (Ng : ~ gblk G [M._gCameraMovementFlags] bm)
    by (intros (x & Hin & Hx); exact (gl_cmf x bm Hin Hx eq_refl)).
  split; [rewrite (fpx_load _ _ _ _ _ _ _ F); [exact L | nocell | exact Ng] |].
  split; [exact Nb |]. split; [exact Nc |]. split; [exact R |]. split; [| exact Hs].
  rewrite (fpx_load _ _ _ _ _ _ _ F); [exact Ls | intros i _ (E & _); exact (Nb E) |].
  intros (x & [<- | []] & Hx). exact (Nc _ Hx eq_refl).
Qed.

(* the stomp block: with those bits clear it does nothing *)
Lemma stomp_run : forall le m t le' m' out, stomp_ok m -> le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (tqc 2) t le' m' out ->
  m' = m /\ le' ! M._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros le m t le' m' out (ob & oo & s & L & Nb & _ & R & Ls & Hs) Hg X. rewrite stomp_eq in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X); [| reflexivity].
  apply RenderAnim.set_inv in X1 as (v1 & E1 & -> & -> & _).
  destruct (RenderAnim.ev_fld G empty_env m le M._m M._MarioState M._marioObj (tptr (Tstruct M._Object noattr)) _ Mint32 136
              (fun co Hco => FrameSplit.lp_fo lp LOm _ _ co _ Hco mobj136) eq_refl E1)
    as (b & o & A & B). rewrite Hg in A. injection A as <- <-.
  rewrite Ptrofs.add_zero_l in B. cbn [Mem.loadv] in B. change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in B.
  rewrite L in B. injection B as <-.
  apply seq_n in X as (t3 & le3 & m3 & t4 & X3 & X); [| reflexivity].
  apply RenderAnim.set_inv in X3 as (v3 & E3 & -> & -> & _). unfold stomp_e in E3.
  inv E3. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hl into HL end.
  destruct (CollWalk.lv_rawk lp H12 _ _ M._t'5 M._asS32 tint 43 _ _ _ (CollWalk.ufo_s32 lp H12) HL)
    as (b0 & o0 & Hx & -> & Sb).
  rewrite PTree.gss in Hx. injection Hx as <- <-.
  cbn in Sb. injection Sb as <- <-.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
  match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
  match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rename Hl into L3 end.
  assert (Eo : Ptrofs.add (Ptrofs.add (Ptrofs.add oo (Ptrofs.repr 136)) (Ptrofs.repr 0))
                 (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43)))
               = Ptrofs.add oo (Ptrofs.repr 308))
    by (rewrite !Ptrofs.add_assoc; reflexivity).
  rewrite Eo in L3. rewrite Ptrofs.add_unsigned in L3. change (Ptrofs.unsigned (Ptrofs.repr 308)) with 308 in L3.
  rewrite Ptrofs.unsigned_repr in L3
    by (pose proof (Ptrofs.unsigned_range oo); change Ptrofs.max_unsigned with 4294967295;
        change Ptrofs.modulus with 4294967296 in R; lia).
  change (Ptrofs.unsigned oo + 308) with (Ptrofs.unsigned oo + WMotRWorld.O_INTERACT_STATUS) in L3.
  rewrite Ls in L3. injection L3 as <-.
  apply RenderAnim.if_inv in X as (vc & bc & Ec & Bc & X).
  apply RenderAnim.ev_binop in Ec as (a1 & a2 & Ea & Eb & Sb).
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  assert (K : a2 = Vint (Int.repr 19)).
  { unfold sh1 in Eb.
    repeat match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply RenderAnim.ev_binop in H as (? & ? & ? & ? & ?) end.
    repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply eval_expr_Econst_int_val in H; subst end.
    repeat match goal with H : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      cbn in H; injection H as <- end.
    repeat match goal with H : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ =>
      cbn in H; injection H as <- end.
    reflexivity. }
  subst a2. cbn [typeof stomp_e] in Sb. change (Some (Vint (Int.and s (Int.repr 19))) = Some vc) in Sb.
  injection Sb as <-. change (Int.repr 19) with (Int.repr WMotRWorld.STOMP_BITS) in Bc. rewrite Hs in Bc.
  cbn in Bc. injection Bc as <-.
  apply RenderAnim.skip_inv in X as (-> & -> & _). split; [reflexivity |].
  rewrite !PTree.gso by (intros HH; vm_compute in HH; discriminate HH). exact Hg.
Qed.

(* the no-input block tests m->input before anything else, so past it the
   cell holds an integer (ffw's ff_Li) *)
Lemma u1_ty : typeof u1_lv = tushort.
Proof. reflexivity. Qed.
Lemma u1_fld : exists a f ty, u1_lv = Efield a f ty.
Proof. do 3 eexists. reflexivity. Qed.
Lemma inp_read : forall le m v, le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  eval_expr G empty_env le m u1_lv v -> Mem.load Mint16unsigned m bm 2 = Some v.
Proof.
  intros le m v Hg H.
  assert (Hlv : inp_lv G M._m u1_lv = true) by from_walks.
  unfold inp_lv in Hlv. apply andb_true_iff in Hlv as [Hlv Hu].
  destruct (lv_cell G M._m u1_lv) as [[d s] |] eqn:Hc; [| discriminate Hlv].
  apply andb_true_iff in Hlv as [Hd Hs]. apply Z.eqb_eq in Hd, Hs. subst d s.
  pose proof u1_ty as Ty. destruct u1_fld as (a0 & f0 & ty0 & E). rewrite E in *. clear E.
  apply eval_expr_Efield_load in H as (loc & ofs & bf & L & D).
  destruct (lv_cell_sound G M._m bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg Hc L) as (-> & -> & -> & _).
  cbn [typeof] in Ty. rewrite Ty in D. inv D;
    match goal with H : access_mode _ = _ |- _ => cbn in H; first [discriminate H | injection H as <-] end.
  match goal with H : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in H; rewrite ofs2 in H; exact H end.
Qed.
Lemma tq1_eq : exists k, tqc 1 =
  Ssequence (Sset M._t'8 u1_lv)
    (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar M._t'8 tushort) k tint) tint)
      (Ssequence (Sset M._t'9 u1_lv)
         (Sassign u1_lv (Ebinop Oor (Etempvar M._t'9 tushort) (Econst_int (Int.repr 32) tint) tint)))
      Sskip) /\ typeof k = tint.
Proof. eexists. split; reflexivity. Qed.
Lemma noin_run : forall le m t le' m' out, le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (tqc 1) t le' m' out ->
  exists i, Mem.load Mint16unsigned m' bm 2 = Some (Vint i).
Proof.
  intros le m t le' m' out Hg X. destruct tq1_eq as (k & E & Tk). rewrite E in X. clear E.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X); [| reflexivity].
  apply RenderAnim.set_inv in X1 as (v & Ev & -> & -> & _).
  pose proof (inp_read _ _ _ Hg Ev) as L.
  apply RenderAnim.if_inv in X as (vc & b & Ec & _ & X).
  assert (I : exists i, v = Vint i).
  { inv Ec; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply RenderAnim.ev_binop in H as (a1 & a2 & Ea & _ & Sb) end.
    apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
    rewrite Tk in Sb. cbn [typeof] in Sb.
    destruct v; try (destruct a2; cbn in Sb; discriminate Sb). eauto. }
  destruct I as (i & ->). destruct b.
  2: { apply RenderAnim.skip_inv in X as (-> & _ & _). eauto. }
  apply seq_n in X as (t3 & le3 & m3 & t4 & X3 & X); [| reflexivity].
  apply RenderAnim.set_inv in X3 as (v3 & E3 & -> & -> & _).
  assert (Hg1 : (PTree.set M._t'8 (Vint i) le) ! M._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact Hg).
  rewrite (inp_read _ _ _ Hg1 E3) in L. injection L as ->.
  apply RenderAnim.assign_inv in X as (bl & ol & bf & v2 & vs & HL & E2 & C & A & _).
  assert (Hlv : inp_lv G M._m u1_lv = true) by from_walks.
  unfold inp_lv in Hlv. apply andb_true_iff in Hlv as [Hlv Hu].
  destruct (lv_cell G M._m u1_lv) as [[d s] |] eqn:Hc; [| discriminate Hlv].
  apply andb_true_iff in Hlv as [Hd Hs]. apply Z.eqb_eq in Hd, Hs. subst d s.
  assert (Hg2 : (PTree.set M._t'9 (Vint i) (PTree.set M._t'8 (Vint i) le)) ! M._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact Hg1).
  destruct (lv_cell_sound G M._m bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg2 Hc HL) as (-> & -> & -> & _).
  apply RenderAnim.ev_binop in E2 as (a1 & a2 & Ea & Eb & Sb).
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  apply eval_expr_Econst_int_val in Eb. subst a2.
  rewrite u1_ty in C, A. cbn in Sb. injection Sb as <-. cbn in C. injection C as <-.
  inv A;
    match goal with H : access_mode _ = _ |- _ => cbn in H; first [discriminate H | injection H as <-] end.
  match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite ofs2 in H;
    rewrite (Mem.load_store_same _ _ _ _ _ _ H) end.
  cbn. eauto.
Qed.

Lemma gl_cmf1 : forall b, Genv.find_symbol G FlagBit.FLG = Some b -> b <> bm.
Proof. intros b S. exact (gl_cmf _ b (or_introl eq_refl) S). Qed.
Theorem umi_suf : forall le m2 t le' m' out,
  le ! M._m = Some (Vptr bm Ptrofs.zero) -> dbg_off m2 ->
  exec_stmt function_entry2 G empty_env le m2 (upc 7) t le' m' out ->
  fpx G bm suf_cells [M._gCameraMovementFlags] m2 m'
  /\ (ib bm KA m2 -> ib bm KA m') /\ (ib bm KS m2 -> ib bm KS m')
  /\ (ib bm KG m2 -> ib bm KG m') /\ (stomp_ok m2 -> (ib bm KT m2 -> ib bm KT m') /\ exists i, Mem.load Mint16unsigned m' bm 2 = Some (Vint i)).
Proof.
  intros le m2 t le' m' out Hg Hd Hx.
  rewrite suf_eq in Hx.
  assert (S0 : strt (spc 0) = true) by (vm_compute; reflexivity).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx S0) as (ta & le1 & m3 & tb & X0 & X1).
  rewrite spc0_eq in X0.
  pose proof (dbg_memid _ _ _ _ _ _ _ _ _ mcall_dbg Hg Hd X0) as E3. subst m3.
  destruct (scall_le _ _ _ _ _ _ _ _ _ _ _ X0) as (v & E1 & _). cbn [set_opttemp] in E1. subst le1.
  assert (HS : forall optid a al le m t le' m' out, mcall [M._stub_mario_step_1] a al = true ->
             le ! M._m = Some (Vptr bm Ptrofs.zero) ->
             exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
             fpx G bm suf_cells [M._gCameraMovementFlags] m m').
  { intros optid a al le0 m0 t0 le0' m0' out0 Hc Hg0 Hx0.
    rewrite (stub_memid _ _ _ _ _ _ _ _ _ Hc Hg0 Hx0). apply fpx_refl. }
  assert (HI : forall K optid a al le m t le' m' out, mcall [M._stub_mario_step_1] a al = true ->
             le ! M._m = Some (Vptr bm Ptrofs.zero) ->
             exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
             ib bm K m -> ib bm K m').
  { intros K optid a al le0 m0 t0 le0' m0' out0 Hc Hg0 Hx0.
    rewrite (stub_memid _ _ _ _ _ _ _ _ _ Hc Hg0 Hx0). exact (fun H => H). }
  split; [exact (proj1 (fpx_walk G M._m bm suf_cells [M._gCameraMovementFlags] _ HS
                          _ _ _ _ _ _ _ _ X1 eq_refl ltac:(from_walks) Hg)) |].
  split; [| split; [| split]].
  - intros Hib. exact (proj1 (ib_walk G M._m bm KA [M._gCameraMovementFlags] gl_cmf _ (HI KA)
                    _ _ _ _ _ _ _ _ X1 eq_refl ltac:(from_walks) Hg Hib)).
  - intros Hib. exact (proj1 (ib_walk G M._m bm KS [M._gCameraMovementFlags] gl_cmf _ (HI KS)
                    _ _ _ _ _ _ _ _ X1 eq_refl ltac:(from_walks) Hg Hib)).
  - intros Hib. exact (proj1 (ib_walk G M._m bm KG [M._gCameraMovementFlags] gl_cmf _ (HI KG)
                    _ _ _ _ _ _ _ _ X1 eq_refl ltac:(from_walks) Hg Hib)).
  - (* INPUT_STOMPED: around the stomp block *)
    intros Hst.
    assert (FT : forallb (ib_chk G M._m KT [M._gCameraMovementFlags] (mcall [M._stub_mario_step_1])) [tqc 0; tqc 1; tqc 3] = true)
      by from_walks.
    rewrite forallb_forall in FT.
    rewrite tq_eq in X1.
    destruct (seq_n _ _ _ _ _ _ _ _ _ _ X1 ltac:(from_walks)) as (ta1 & lea & ma & tb1 & Xa & X2).
    pose proof (proj2 (fpx_walk G M._m bm suf_cells _ _ HS _ _ _ _ _ _ _ _ Xa eq_refl ltac:(from_walks) Hg)) as Ga.
    pose proof (proj1 (fpx_walk G M._m bm suf_cells _ _ HS _ _ _ _ _ _ _ _ Xa eq_refl ltac:(from_walks) Hg)) as Fa.
    destruct (seq_n _ _ _ _ _ _ _ _ _ _ X2 ltac:(from_walks)) as (ta2 & leb & mb & tb2 & Xb & X3).
    pose proof (proj2 (fpx_walk G M._m bm suf_cells _ _ HS _ _ _ _ _ _ _ _ Xb eq_refl ltac:(from_walks) Ga)) as Gb.
    pose proof (proj1 (fpx_walk G M._m bm suf_cells _ _ HS _ _ _ _ _ _ _ _ Xb eq_refl ltac:(from_walks) Ga)) as Fb.
    destruct (seq_n _ _ _ _ _ _ _ _ _ _ X3 ltac:(from_walks)) as (ta3 & lec & mc & tb3 & Xc & X4).
    destruct (stomp_run _ _ _ _ _ _ (stomp_keep _ _ Fb (stomp_keep _ _ Fa Hst)) Gb Xc) as (-> & Gc).
    split.
    + intros Hib.
      pose proof (proj1 (ib_walk G M._m bm KT _ gl_cmf _ (HI KT) _ _ _ _ _ _ _ _ Xa eq_refl (FT (tqc 0) ltac:(in_lit)) Hg Hib)) as Ia.
      pose proof (proj1 (ib_walk G M._m bm KT _ gl_cmf _ (HI KT) _ _ _ _ _ _ _ _ Xb eq_refl (FT (tqc 1) ltac:(in_lit)) Ga Ia)) as Ib.
      exact (proj1 (ib_walk G M._m bm KT _ gl_cmf _ (HI KT) _ _ _ _ _ _ _ _ X4 eq_refl (FT (tqc 3) ltac:(in_lit)) Gc Ib)).
    + destruct (noin_run _ _ _ _ _ _ Ga Xb) as (i & Li). exists i.
      assert (HS3 : forall optid a al le m t le' m' out, mcall [M._stub_mario_step_1] a al = true ->
             le ! M._m = Some (Vptr bm Ptrofs.zero) ->
             exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
             fpx G bm tim_cells [] m m').
      { intros optid a al le0 m0 t0 le0' m0' out0 Hc Hg0 Hx0.
        rewrite (stub_memid _ _ _ _ _ _ _ _ _ Hc Hg0 Hx0). apply fpx_refl. }
      pose proof (proj1 (fpx_walk G M._m bm tim_cells [] _ HS3 _ _ _ _ _ _ _ _ X4 eq_refl ltac:(from_walks) Gc)) as F3.
      rewrite (fpx_load _ _ _ _ _ _ _ F3); [exact Li | | intros (x & [] & _)].
      unfold tim_cells. nocell.
Qed.

(* The whole call: everything outside update_mario_geometry_inputs is
   footprinted, and INPUT_SQUISHED (0x40) at the end can only have come from
   the geometry call (the prefix zeroes input, the suffix never ORs 0x40). *)
Lemma spc_fw : FlagBit.fw G M._m suf_cells (mcall [M._stub_mario_step_1]) (spc 1) = true.
Proof. pose proof spc_fw12 as W. rewrite (ge12_ok lp H12) in W. exact W. Qed.
(* bit 11 of the flags is not turned on *)
Theorem umi_suf_flg : forall le m2 t le' m' out, Ple (Genv.genv_next G) (Mem.nextblock m2) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) -> dbg_off m2 ->
  exec_stmt function_entry2 G empty_env le m2 (upc 7) t le' m' out -> MarioFoot.flg_ok G m2 m'.
Proof.
  intros le m2 t le' m' out N Hg Hd Hx. rewrite suf_eq in Hx.
  assert (S0 : strt (spc 0) = true) by (vm_compute; reflexivity).
  destruct (seq_n _ _ _ _ _ _ _ _ _ _ Hx S0) as (ta & le1 & m3 & tb & X0 & X1). rewrite spc0_eq in X0.
  pose proof (dbg_memid _ _ _ _ _ _ _ _ _ mcall_dbg Hg Hd X0) as E3. subst m3.
  destruct (scall_le _ _ _ _ _ _ _ _ _ _ _ X0) as (v & E1 & _). cbn [set_opttemp] in E1. subst le1.
  refine (FlagBit.fw_flg G M._m bm suf_cells (mcall [M._stub_mario_step_1]) gl_cmf1 _ _ _ _ _ _ _ _ _ X1 spc_fw Hg _).
  - intros optid a al le0 m0 t0 le0' m0' out0 Hc Hg0 Hx0. rewrite (stub_memid _ _ _ _ _ _ _ _ _ Hc Hg0 Hx0). apply fpx_refl.
  - intros optid a al le0 m0 t0 le0' m0' out0 Hc Hg0 Hx0. rewrite (stub_memid _ _ _ _ _ _ _ _ _ Hc Hg0 Hx0). apply fpx_refl.
  - intros b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N).
Qed.
Theorem umi_shape : forall m t m' vr,
  eval_funcall function_entry2 G m (Internal M.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vr ->
  ctl_ok m ->
  exists m1 t1 m2 vr1,
    fpx G bm pre_cells [] m m1 /\ ib bm KM m1
    /\ eval_funcall function_entry2 G m1 (Internal M.f_update_mario_geometry_inputs)
         [Vptr bm Ptrofs.zero] t1 m2 vr1
    /\ (dbg_off m2 ->
          (fpx G bm suf_cells [M._gCameraMovementFlags] m2 m' /\ (Ple (Genv.genv_next G) (Mem.nextblock m2) -> MarioFoot.flg_ok G m2 m'))
          /\ (ib bm KA m2 -> ib bm KA m') /\ (ib bm KS m2 -> ib bm KS m')
          /\ (ib bm KG m2 -> ib bm KG m') /\ (stomp_ok m2 -> (ib bm KT m2 -> ib bm KT m') /\ exists i, Mem.load Mint16unsigned m' bm 2 = Some (Vint i))).
Proof.
  intros m t m' vr Hev Hc.
  destruct (umi_split _ _ _ _ Hev) as (m1 & t1 & m2 & vr1 & le2 & t2 & le' & out & F & I & Hg & G2 & X).
  exists m1, t1, m2, vr1. split; [exact F |]. split; [exact (I Hc) |]. split; [exact Hg |].
  intros Hd. destruct (umi_suf _ _ _ _ _ _ G2 Hd X) as (A & B). split; [split; [exact A | intros N; exact (umi_suf_flg _ _ _ _ _ _ N G2 Hd X)] | exact B].
Qed.
End LP.
