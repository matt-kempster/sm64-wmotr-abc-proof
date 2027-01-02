(* ======================================================================= *)
(*  OpTopMarioInputsBtnJoy.v                                               *)
(*                                                                         *)
(*  Full `ClightBigstep` `eval_funcall` proofs of:                         *)
(*    1. Generic `tmi_input_no1410` & `Mem.unchanged_on` preservation for  *)
(*       `m->input |= k` (`k in tmi_safe_input_bits`) and safe `m->fld`    *)
(*       writes (disjoint from `[2,4)` and any protected offset set).      *)
(*    2. `mario.f_update_mario_button_inputs` under hardware 0xA           *)
(*       (`bd & 32768 = 0`, `bp & 32768 = 0`, `bm@156 = Vptr bc Ptrofs.0`).*)
(*    3. `mario.f_update_mario_joystick_inputs` (calling pure `atan2s`).   *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
From Coq Require Import Bool ZArith List Lia.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore OpClight0xAActionSafety OpClight0xAEvalExprSound OpClight0xASetterDischarge OpClightMarioInputs OpTopMarioInputs0xA OpTopMarioInputsPure.
Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog prog_comp_env.
Module M := mario.
Definition tmi_input_no1410 (bm : block) (m : mem) : Prop := exists inp : int, Mem.load Mint16unsigned m bm 2 = Some (Vint inp) /\ Int.and inp (Int.repr TMI_MASK_ALL) = Int.zero.
Lemma tmi_input_no1410_zero_init : forall bm m, Mem.load Mint16unsigned m bm 2 = Some (Vint Int.zero) -> tmi_input_no1410 bm m.
Proof.
  intros bm m Hl; exists Int.zero; split; [exact Hl |].
  apply Int.and_zero_l.
Qed.
Lemma tmi_input_no1410_split : forall bm m, tmi_input_no1410 bm m -> exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp) /\ Int.and inp (Int.repr 130) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.
Proof.
  intros bm m (inp & Hl & Hz).
  exists inp; split; [exact Hl |].
  exact (proj1 (tmi_zero_split_130_1280 inp) Hz).
Qed.
Lemma tmi_store_other_preserves_no1410 : forall bm ch m b o v m', (b <> bm \/ o + size_chunk ch <= 2 \/ 4 <= o) -> Mem.store ch m b o v = Some m' -> tmi_input_no1410 bm m -> tmi_input_no1410 bm m'.
Proof.
  intros bm ch m b o v m' Hdisj Hst (inp & Hl & Hz).
  exists inp; split; [| exact Hz].
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint16unsigned bm 2); [exact Hl |].
  destruct Hdisj as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; right; exact Hlo | right; left; cbn; exact Hhi].
Qed.
Lemma tmi_store_input_or_preserves_no1410 : forall ge e le m bm tid k v m', le ! tid = Some v -> In k tmi_safe_input_bits -> Mem.load Mint16unsigned m bm 2 = Some v -> tmi_input_no1410 bm m -> forall vr,
      eval_expr ge e le m (Ebinop Oor (Etempvar tid tushort) (Econst_int (Int.repr k) tint) tint) vr -> Mem.store Mint16unsigned m bm 2 vr = Some m' -> tmi_input_no1410 bm m'.
Proof.
  intros ge e le m bm tid k v m' Ht Hk Hlv (inp & Hl & Hz) vr Hev Hst.
  rewrite Hl in Hlv; inv Hlv.
  inv Hev; [| inv H].
  match goal with H1 : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv H1; [| inv H] end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| inv H] end.
  match goal with Hl0 : _ ! tid = Some _ |- _ => rewrite Ht in Hl0; inv Hl0 end.
  match goal with Hs : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => change (sem_binary_operation ge Oor (Vint inp) tushort (Vint (Int.repr k)) tint m)
      with (Some (Vint (Int.or inp (Int.repr k)))) in Hs; inv Hs end.
  exists (Int.zero_ext 16 (Int.or inp (Int.repr k))).
  split.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls.
    cbn [Val.load_result] in Hls; exact Hls.
  - exact (tmi_or_safe_bit_preserves_1410_zero inp k Hz Hk).
Qed.
Lemma tmi_store_unch_except : forall (Q : block -> Z -> Prop) ch m b o v m', Mem.store ch m b o v = Some m' -> (forall x, o <= x < o + size_chunk ch -> ~ Q b x) ->
    Mem.unchanged_on Q m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros Q ch m b o v m' Hst Hdisj.
  split.
  - eapply Mem.store_unchanged_on; [exact Hst |].
    intros x Hx HQ; exact (Hdisj x Hx HQ).
  - exact (Mem.nextblock_store _ _ _ _ _ _ Hst).
Qed.
Lemma tmi_eval_ms_input_or_rhs : forall ge e le m bm tid k vr m', le ! M._m = Some (Vptr bm Ptrofs.zero) -> In k tmi_safe_input_bits -> (forall x, le ! tid = Some x -> Mem.load Mint16unsigned m bm 2 = Some x) ->
    eval_expr ge e le m (Ebinop Oor (Etempvar tid tushort) (Econst_int (Int.repr k) tint) tint) vr -> Mem.store Mint16unsigned m bm 2 vr = Some m' -> tmi_input_no1410 bm m -> tmi_input_no1410 bm m'.
Proof.
  intros ge e le m bm tid k vr m' Hm Hk Hload Hev Hst Hno.
  assert (Hev0 := Hev).
  inv Hev; [| inv H].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [| inv H] end.
  match goal with Hl0 : _ ! tid = Some _ |- _ => exact (tmi_store_input_or_preserves_no1410 ge e le m bm tid k _ m' Hl0 Hk (Hload _ Hl0) Hno vr Hev0 Hst) end.
Qed.
(** Key field-assignment helper: storing to `m->fld` for a scalar/ptr field with `ofs >= 4` preserves `tmi_input_no1410` and `Mem.unchanged_on` outside `bm@[ofs .. ofs+size)`. *)
Lemma tmi_assign_ms_field_safe : forall (ge : genv) e le m bm ms_co fld ofs ty ch rhs (Q : block -> Z -> Prop) tr le' m' out, (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) -> access_mode ty = By_value ch -> 4 <= ofs -> ofs + size_chunk ch <= Ptrofs.modulus ->
    (forall x, ofs <= x < ofs + size_chunk ch -> ~ Q bm x) -> le ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m -> exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld ty) rhs) tr le' m' out -> tr = E0 /\ out = Out_normal /\ le' = le /\ tmi_input_no1410 bm m' /\
    Mem.unchanged_on Q m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros ge e le m bm ms_co fld ofs ty ch rhs Q tr le' m' out Hco Hsu Hfo Ham Hge4 Hmod Hdisj Hm Hno Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co fld ofs ty _ _ _ Hm Hco Hsu Hfo Hlv) as (-> & -> & ->) end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Has into H_as end.
  rewrite Ptrofs.add_zero_l in H_as; cbn [typeof] in H_as; inv H_as; [| rewrite Ham in *; discriminate].
  rewrite Ham in *; match goal with Hc : By_value _ = By_value _ |- _ => inv Hc end.
  cbn [Mem.storev] in *.
  match goal with Hst : Mem.store ?chk m bm ?oo _ = Some m' |- _ => rename Hst into H_st; pose proof (size_chunk_pos chk) as Hsz end.
  assert (Hofs_u : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs) by (apply Ptrofs.unsigned_repr; assert (Ptrofs.max_unsigned = Ptrofs.modulus - 1) by (vm_compute; reflexivity); lia).
  rewrite Hofs_u in H_st.
  destruct (tmi_store_unch_except Q _ m bm ofs _ m' H_st Hdisj) as [Hunch Hnb].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [| split; [exact Hunch | exact Hnb]]]]].
  eapply tmi_store_other_preserves_no1410; [right; right; exact Hge4 | exact H_st | exact Hno].
Qed.
Lemma tmi_update_mario_button_inputs_1410 : forall (lp : Clight.program) bm bc bd bp m t m' vres, linkorder M.prog lp -> Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Mem.load Mptr m bm 156 = Some (Vptr bc Ptrofs.zero) -> Mem.load Mint16unsigned m bc 16 = Some (Vint bd) -> Mem.load Mint16unsigned m bc 18 = Some (Vint bp) -> tmi_input_no1410 bm m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal M.f_update_mario_button_inputs) [Vptr bm Ptrofs.zero] t m' vres -> t = E0 /\ tmi_input_no1410 bm m' /\
    Mem.unchanged_on (fun b o => b <> bm \/ (o <> 2 /\ o <> 3 /\ o <> 40 /\ o <> 41)) m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros lp bm bc bd bp m t m' vres Hlo Hbd0 Hbp0 Hctrl Hbd Hbp Hno Hcall.
  set (ge := globalenv lp) in *.
  set (Q := fun b o => b <> bm \/ (o <> 2 /\ o <> 3 /\ o <> 40 /\ o <> 41)).
  assert (Hce_ext : forall id co, (prog_comp_env M.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) by (intros id co; exact (linkorder_genv_cenv_extends lp M.prog id co Hlo)).
  assert (Hfo_ce : forall s f ofs, check_field_ce mario_ce s f ofs None = true -> match mario_ce ! s with Some c => co_su c = Struct | None => False end -> exists co, (genv_cenv ge) ! s = Some co /\ co_su co = Struct /\
                       field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full)).
  { intros s f ofs Hchk Hsu0.
    destruct (check_field_ce_decode mario_ce s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    rewrite Hco in Hsu0.
    exists co; split; [exact (Hce_ext _ _ Hco) |].
    split; [exact Hsu0 |].
    unfold ge; rewrite (linkorder_field_offset_agree_ge lp M.prog f (co_members co) Hlo Hcomp).
    exact Hfo. } assert (Hsu_ms : match mario_ce ! M._MarioState with Some c => co_su c = Struct | None => False end) by (vm_compute; reflexivity).
  assert (Hsu_ct : match mario_ce ! M._Controller with Some c => co_su c = Struct | None => False end) by (vm_compute; reflexivity).
  destruct (Hfo_ce M._MarioState M._input 2 ltac:(vm_compute; reflexivity) Hsu_ms) as (ms_co & Hco & Hsu & Hf_in).
  assert (Hf_fa : field_offset (genv_cenv ge) M._framesSinceA (co_members ms_co) = Errors.OK (40, Full))
    by (destruct (Hfo_ce M._MarioState M._framesSinceA 40 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hco in Hc; inv Hc; exact Hf).
  assert (Hf_fb : field_offset (genv_cenv ge) M._framesSinceB (co_members ms_co) = Errors.OK (41, Full))
    by (destruct (Hfo_ce M._MarioState M._framesSinceB 41 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hco in Hc; inv Hc; exact Hf).
  assert (Hf_ct : field_offset (genv_cenv ge) M._controller (co_members ms_co) = Errors.OK (156, Full))
    by (destruct (Hfo_ce M._MarioState M._controller 156 ltac:(vm_compute; reflexivity) Hsu_ms) as (c & Hc & _ & Hf); rewrite Hco in Hc; inv Hc; exact Hf).
  destruct (Hfo_ce M._Controller M._buttonDown 16 ltac:(vm_compute; reflexivity) Hsu_ct) as (ct_co & Hcco & Hcsu & Hf_bd).
  assert (Hf_bp : field_offset (genv_cenv ge) M._buttonPressed (co_members ct_co) = Errors.OK (18, Full))
    by (destruct (Hfo_ce M._Controller M._buttonPressed 18 ltac:(vm_compute; reflexivity) Hsu_ct) as (c & Hc & _ & Hf); rewrite Hcco in Hc; inv Hc; exact Hf).
  clear Hfo_ce Hsu_ms Hsu_ct.
  assert (Hsafe_or : forall le0 m0 t1 t2 t3 cf mask ob tr le1 m1 out, le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> t1 <> M._m -> t2 <> M._m -> t3 <> M._m -> In ob tmi_safe_input_bits -> tmi_input_no1410 bm m0 ->
             exec_stmt function_entry2 ge empty_env le0 m0 (Ssequence (Sset t1 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._controller
                                  (tptr (Tstruct M._Controller noattr)))) (Ssequence (Sset t2 (Efield (Ederef (Etempvar t1 (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) cf tushort))
                   (Sifthenelse (Ebinop Oand (Etempvar t2 tushort) (Econst_int (Int.repr mask) tint) tint) (Ssequence (Sset t3 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr)))
                                         (Tstruct M._MarioState noattr)) M._input tushort)) (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                                (Ebinop Oor (Etempvar t3 tushort) (Econst_int (Int.repr ob) tint) tint))) Sskip))) tr le1 m1 out -> tr = E0 /\ out = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\
             tmi_input_no1410 bm m1 /\ Mem.unchanged_on Q m0 m1 /\ Mem.nextblock m1 = Mem.nextblock m0).
  { intros le0 m0 t1 t2 t3 cf mask ob tr le1 m1 out Hm0 N1 N2 N3 Hob Hn0 Hex.
    inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 _) _ _ _ _ |- _ => inv H1 end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset t2 _) _) _ _ _ _ |- _ => inv Hq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 _) _ _ _ _ |- _ => inv H2 end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    destruct b.
    - match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hb; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset t3 _) _ _ _ _ |- _ => inv H3 end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hlv : eval_lvalue _ _ ?l _ _ _ _ _ |- _ => assert (Hm3 : l ! M._m = Some (Vptr bm Ptrofs.zero))
          by (repeat (rewrite PTree.gso by (exact (not_eq_sym N3) || exact (not_eq_sym N2) || exact (not_eq_sym N1))); exact Hm0);
        pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm3 Hco Hsu Hf_in Hlv) as (-> & -> & ->) end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Has into H_as end.
      rewrite Ptrofs.add_zero_l in H_as; cbn [typeof] in H_as; inv H_as; [| cbn [access_mode] in *; discriminate].
      match goal with Hc : access_mode tushort = By_value _ |- _ => change (access_mode tushort) with (By_value Mint16unsigned) in Hc; inv Hc end.
      cbn [Mem.storev] in *.
      match goal with Hst : Mem.store Mint16unsigned _ bm _ _ = Some m1 |- _ => rename Hst into H_st end.
      match goal with He : eval_expr _ _ _ _ (Efield _ M._input _) _ |- _ => rename He into H_ev_in end.
      inv H_ev_in.
      { match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ M._input _) _ _ _ |- _ => pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _
                        ltac:(rewrite PTree.gso by (exact (not_eq_sym N2)); rewrite PTree.gso by (exact (not_eq_sym N1)); exact Hm0) Hco Hsu Hf_in Hl2) as (-> & -> & ->) end.
        match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => rename Hd2 into H_d2 end.
        cbn [typeof] in H_d2; inv H_d2; [| discriminate | discriminate].
        match goal with Ha2 : access_mode tushort = By_value _ |- _ => rename Ha2 into H_a2 end.
        cbn [access_mode] in H_a2; inv H_a2.
        match goal with Hld2 : Mem.loadv _ _ _ = Some _ |- _ => rename Hld2 into H_ld0 end.
        rewrite Ptrofs.add_zero_l in H_ld0; unfold Mem.loadv in H_ld0; rewrite (Ptrofs.unsigned_repr 2) in H_ld0 by (change Ptrofs.max_unsigned with 4294967295; lia).
        rewrite (Ptrofs.unsigned_repr 2) in H_st by (change Ptrofs.max_unsigned with 4294967295; lia).
        split; [reflexivity | split; [reflexivity | split; [exact Hm3 | split; [| split]]]].
        + match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => rename Hsc into H_sc end.
          match goal with Heo : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ => rename Heo into H_eo end.
          inv H_eo; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end].
          match goal with Ht3 : eval_expr _ _ _ _ (Etempvar t3 _) _ |- _ => inv Ht3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
          match goal with Hc3 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc3; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
          match goal with Hl3 : _ ! t3 = Some _ |- _ => rewrite PTree.gss in Hl3; inv Hl3 end.
          destruct Hn0 as (inp0 & Hli0 & Hz0); rewrite Hli0 in H_ld0; inv H_ld0.
          match goal with Hso : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => change (sem_binary_operation ge Oor (Vint inp0) tushort (Vint (Int.repr ob)) tint _)
              with (Some (Vint (Int.or inp0 (Int.repr ob)))) in Hso; inv Hso end.
          cbn [typeof] in H_sc.
          change (sem_cast (Vint (Int.or inp0 (Int.repr ob))) tint tushort _) with (Some (Vint (Int.zero_ext 16 (Int.or inp0 (Int.repr ob))))) in H_sc; inv H_sc.
          exists (Int.zero_ext 16 (Int.or inp0 (Int.repr ob))); split; [pose proof (Mem.load_store_same _ _ _ _ _ _ H_st) as Hls;
             cbn [Val.load_result cast_int_int] in Hls; rewrite Int.zero_ext_idem in Hls by lia; exact Hls | exact (tmi_or_safe_bit_preserves_1410_zero inp0 ob Hz0 Hob)].
        + destruct (tmi_store_unch_except Q Mint16unsigned _ bm 2 _ _ H_st (fun x Hx HQ => ltac:(destruct HQ as [Hne | (Hn2 & Hn3 & _)]; [contradiction | cbn in Hx; lia]))) as [Hu1 _]; exact Hu1.
        + exact (Mem.nextblock_store _ _ _ _ _ _ H_st). }
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      split; [reflexivity | split; [reflexivity | split; [| split; [exact Hn0 | split; [apply Mem.unchanged_on_refl | reflexivity]]]]].
      repeat (rewrite PTree.gso by (exact (not_eq_sym N2) || exact (not_eq_sym N1))); exact Hm0. } assert (Hgate_skip : forall le0 m0 t1 t2 t3 cf mask ob tr le1 m1 out fld_ofs fld_val,
             le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> t1 <> M._m -> t2 <> M._m -> (fld_ofs = 16 \/ fld_ofs = 18) -> field_offset (genv_cenv ge) cf (co_members ct_co) = Errors.OK (fld_ofs, Full) ->
             Mem.load Mptr m0 bm 156 = Some (Vptr bc Ptrofs.zero) -> Mem.load Mint16unsigned m0 bc fld_ofs = Some (Vint fld_val) -> Int.and fld_val (Int.repr mask) = Int.zero ->
             exec_stmt function_entry2 ge empty_env le0 m0 (Ssequence (Sset t1 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._controller
                                  (tptr (Tstruct M._Controller noattr)))) (Ssequence (Sset t2 (Efield (Ederef (Etempvar t1 (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) cf tushort))
                   (Sifthenelse (Ebinop Oand (Etempvar t2 tushort) (Econst_int (Int.repr mask) tint) tint) (Ssequence (Sset t3 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr)))
                                         (Tstruct M._MarioState noattr)) M._input tushort)) (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                                (Ebinop Oor (Etempvar t3 tushort) (Econst_int (Int.repr ob) tint) tint))) Sskip))) tr le1 m1 out -> tr = E0 /\ out = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\ m1 = m0).
  { intros le0 m0 t1 t2 t3 cf mask ob tr le1 m1 out fld_ofs fld_val Hm0 N1 N2 Hfo_rng Hfc Hlct Llf Hand0 Hex.
    inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 _) _ _ _ _ |- _ => inv H1 end.
    match goal with He : eval_expr _ _ _ _ (Efield _ M._controller _) _ |- _ => rename He into H_ec end.
    inv H_ec.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._controller _) _ _ _ |- _ => pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._controller 156 _ _ _ _ Hm0 Hco Hsu Hf_ct Hl) as (-> & -> & ->) end.
      match goal with Hd : deref_loc (typeof (Efield _ M._controller _)) _ _ _ _ _ |- _ => rename Hd into H_d0 end.
      cbn [typeof] in H_d0; inv H_d0; [| cbn [access_mode] in *; discriminate | cbn [access_mode] in *; discriminate].
      match goal with Ha : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
      match goal with Hl0 : Mem.loadv Mptr _ _ = Some _ |- _ => rewrite Ptrofs.add_zero_l in Hl0; unfold Mem.loadv in Hl0; rewrite (Ptrofs.unsigned_repr 156) in Hl0 by (change Ptrofs.max_unsigned with 4294967295; lia);
        rewrite Hlct in Hl0; inv Hl0 end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset t2 _) _) _ _ _ _ |- _ => inv Hq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 _) _ _ _ _ |- _ => inv H2 end.
    assert (Ht1 : (PTree.set t1 (Vptr bc Ptrofs.zero) le0) ! t1 = Some (Vptr bc Ptrofs.zero)) by (apply PTree.gss).
    match goal with He : eval_expr _ _ _ _ (Efield _ cf _) _ |- _ => rename He into H_ef end.
    inv H_ef.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ cf _) _ _ _ |- _ => inv Hlv; [| cbn in *; congruence] end.
      match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => rename Hd into H_ed end.
      inv H_ed.
      match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar t1 _) _ |- _ => rename Ht into H_et end.
      inv H_et; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end].
      match goal with Hl1 : _ ! t1 = Some _ |- _ => rewrite Ht1 in Hl1; inv Hl1 end.
      match goal with Hty : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Hty; inv Hty end.
      match goal with Hc1 : (genv_cenv ge) ! M._Controller = Some _ |- _ => progress (rewrite Hcco in Hc1); inv Hc1 end.
      match goal with Hf' : field_offset (genv_cenv ge) cf (co_members _) = Errors.OK (_, _) |- _ => progress (rewrite Hfc in Hf'); inv Hf' end.
      match goal with Hd : deref_loc (typeof (Efield _ cf _)) _ _ _ _ _ |- _ => rename Hd into H_d0 end.
      cbn [typeof] in H_d0; inv H_d0; [| cbn [access_mode] in *; discriminate | cbn [access_mode] in *; discriminate].
      match goal with Ha : access_mode tushort = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
      match goal with Hd_st : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => rename Hd_st into H_dst end.
      cbn [typeof] in H_dst; inv H_dst; [cbn [access_mode] in *; discriminate | cbn [access_mode] in *; discriminate |].
      match goal with Hl0 : Mem.loadv Mint16unsigned _ (Vptr _ (Ptrofs.add _ (Ptrofs.repr _))) = Some _ |- _ => rename Hl0 into H_l0 end.
      rewrite Ptrofs.add_zero_l in H_l0; unfold Mem.loadv in H_l0.
      match type of H_l0 with Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.repr ?dd)) = _ => rewrite (Ptrofs.unsigned_repr dd) in H_l0 by (change Ptrofs.max_unsigned with 4294967295; destruct Hfo_rng; lia) end.
      rewrite Llf in H_l0; inv H_l0.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hif into H_if end.
    inv H_if.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => rename He into H_e end.
    inv H_e; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    match goal with Ht : eval_expr _ _ _ _ (Etempvar t2 _) _ |- _ => rename Ht into H_t end.
    inv H_t; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => rename Hc into H_c end.
    inv H_c; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    rewrite PTree.gss in *.
    match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hb : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => rename Hb into H_b end.
    assert (H_beq : sem_binary_operation ge Oand (Vint fld_val) tushort (Vint (Int.repr mask)) tint m2 = Some (Vint (Int.and fld_val (Int.repr mask)))) by
      (unfold sem_binary_operation, sem_and, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast; unfold tushort, tint; cbn; reflexivity).
    cbn [typeof] in H_b; rewrite H_beq in H_b; inv H_b; rewrite Hand0 in *.
    cbn [bool_val classify_bool] in *; destruct b; [change (Int.eq Int.zero Int.zero) with true in *; discriminate |].
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    repeat split; try reflexivity.
    repeat (rewrite PTree.gso by (exact (not_eq_sym N2) || exact (not_eq_sym N1))); exact Hm0. } assert (Hfs : forall le0 m0 t_in t_a t_b fl_in fl_f ofs_f tr le1 m1 out, le0 ! M._m = Some (Vptr bm Ptrofs.zero) ->
            t_in <> M._m -> t_a <> M._m -> t_b <> M._m -> (ofs_f = 40 \/ ofs_f = 41) -> field_offset (genv_cenv ge) fl_f (co_members ms_co) = Errors.OK (ofs_f, Full) -> tmi_input_no1410 bm m0 ->
            exec_stmt function_entry2 ge empty_env le0 m0 (Ssequence (Sset t_in (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                (Sifthenelse (Ebinop Oand (Etempvar t_in tushort) (Econst_int (Int.repr fl_in) tint) tint) (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr)))
                                     (Tstruct M._MarioState noattr)) fl_f tuchar) (Econst_int (Int.repr 0) tint)) (Ssequence (Sset t_a (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr)))
                                        (Tstruct M._MarioState noattr)) fl_f tuchar)) (Sifthenelse (Ebinop Olt (Etempvar t_a tuchar) (Econst_int (Int.repr 255) tint) tint) (Ssequence
                        (Sset t_b (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fl_f tuchar))
                        (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fl_f tuchar)
                                 (Ebinop Oadd (Etempvar t_b tuchar) (Econst_int (Int.repr 1) tint) tint))) Sskip)))) tr le1 m1 out -> tr = E0 /\ out = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\
            tmi_input_no1410 bm m1 /\ Mem.unchanged_on Q m0 m1 /\ Mem.nextblock m1 = Mem.nextblock m0).
  { intros le0 m0 t_in t_a t_b fl_in fl_f ofs_f tr le1 m1 out Hm0 Ni Na Nb Hofs Hff Hn0 Hex.
    assert (Hdq : forall x, ofs_f <= x < ofs_f + size_chunk Mint8unsigned -> ~ Q bm x) by (intros x Hx HQ; cbn in Hx; destruct HQ as [Hne | (_ & _ & H40 & H41)]; [contradiction | destruct Hofs as [-> | ->]; lia]).
    inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset t_in _) _ _ _ _ |- _ => inv H1 end.
    match goal with Hif0 : exec_stmt _ _ _ ?l _ (Sifthenelse _ _ _) _ _ _ _ |- _ => assert (Hmi : l ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by (exact (not_eq_sym Ni)); exact Hm0) end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    destruct b.
    - match goal with Has : exec_stmt _ _ _ ?l _ (Sassign _ _) _ _ _ _ |- _ => pose proof (tmi_assign_ms_field_safe ge empty_env l _ bm ms_co fl_f ofs_f tuchar Mint8unsigned _ Q _ _ _ _
                      Hco Hsu Hff eq_refl ltac:(destruct Hofs; lia) ltac:(change (size_chunk Mint8unsigned) with 1; change Ptrofs.modulus with 4294967296; destruct Hofs; lia)
                      Hdq Hmi Hn0 Has) as (-> & -> & -> & Hn1 & Hu1 & Hnb1) end.
      split; [reflexivity | split; [reflexivity | split; [exact Hmi | split; [exact Hn1 | split; [exact Hu1 | exact Hnb1]]]]].
    - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_a _) _) _ _ _ _ |- _ => inv Hs; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Sset t_a _) _ _ _ _ |- _ => inv H2 end.
      match goal with Hif2 : exec_stmt _ _ _ ?l _ (Sifthenelse _ _ _) _ _ _ _ |- _ => assert (Hma : l ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by (exact (not_eq_sym Na)); exact Hmi) end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end.
      destruct b.
      + match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sset t_b _) _) _ _ _ _ |- _ => inv Hs2; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
        match goal with H3 : exec_stmt _ _ _ _ _ (Sset t_b _) _ _ _ _ |- _ => inv H3 end.
        match goal with Has : exec_stmt _ _ _ ?l _ (Sassign _ _) _ _ _ _ |- _ => assert (Hmb : l ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by (exact (not_eq_sym Nb)); exact Hma);
          pose proof (tmi_assign_ms_field_safe ge empty_env l _ bm ms_co fl_f ofs_f tuchar Mint8unsigned _ Q _ _ _ _ Hco Hsu Hff eq_refl ltac:(destruct Hofs; lia)
                        ltac:(change (size_chunk Mint8unsigned) with 1; change Ptrofs.modulus with 4294967296; destruct Hofs; lia) Hdq Hmb Hn0 Has) as (-> & -> & -> & Hn1 & Hu1 & Hnb1) end.
        split; [reflexivity | split; [reflexivity | split; [exact Hmb | split; [exact Hn1 | split; [exact Hu1 | exact Hnb1]]]]].
      + match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        split; [reflexivity | split; [reflexivity | split; [exact Hma | split; [exact Hn0 | split; [apply Mem.unchanged_on_refl | reflexivity]]]]]. }
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars M.f_update_mario_button_inputs = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body M.f_update_mario_button_inputs] in Hb; rename Hb into Hbody end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params M.f_update_mario_button_inputs bind_parameter_temps] in Hbt; inv Hbt end.
  assert (Hm0 : (PTree.set M._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps M.f_update_mario_button_inputs))) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gss; reflexivity).
  inv Hbody; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply (Hgate_skip _ _ M._t'20 M._t'21 M._t'22 M._buttonPressed 32768 2 _ _ _ _ 18 bp) in Hx;
           [destruct Hx as (_ & Ho & _); congruence | exact Hm0 | discriminate | discriminate | exact (or_intror eq_refl) | exact Hf_bp | exact Hctrl | exact Hbp | exact Hbp0] end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'20 _) _) _ _ _ _ |- _ => eapply (Hgate_skip _ _ M._t'20 M._t'21 M._t'22 M._buttonPressed 32768 2 _ _ _ _ 18 bp) in H1;
      [destruct H1 as (-> & _ & Hm1 & ->) | exact Hm0 | discriminate | discriminate | exact (or_intror eq_refl) | exact Hf_bp | exact Hctrl | exact Hbp | exact Hbp0] end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'17 _) _) _) _ _ _ _ |- _ => inv Hr; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'17 _) _) _ _ _ _ |- _ =>
           eapply (Hgate_skip _ _ M._t'17 M._t'18 M._t'19 M._buttonDown 32768 128 _ _ _ _ 16 bd) in Hx;
             [destruct Hx as (_ & Ho & _); congruence | exact Hm1 | discriminate | discriminate | exact (or_introl eq_refl) | exact Hf_bd | exact Hctrl | exact Hbd | exact Hbd0] end] end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'17 _) _) _ _ _ _ |- _ => eapply (Hgate_skip _ _ M._t'17 M._t'18 M._t'19 M._buttonDown 32768 128 _ _ _ _ 16 bd) in H2;
      [destruct H2 as (-> & _ & Hm2 & ->) | exact Hm1 | discriminate | discriminate | exact (or_introl eq_refl) | exact Hf_bd | exact Hctrl | exact Hbd | exact Hbd0] end.
  assert (Hsq7 : forall le_s m_s tr_s le_o m_o out_s, le_s ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m_s -> exec_stmt function_entry2 ge empty_env le_s m_s
              (Ssequence (Sset M._t'7 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._squishTimer tuchar))
                (Sifthenelse (Ebinop Oeq (Etempvar M._t'7 tuchar) (Econst_int (Int.repr 0) tint) tint) (Ssequence
                    (Ssequence (Sset M._t'14 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._controller (tptr (Tstruct M._Controller noattr))))
                      (Ssequence (Sset M._t'15 (Efield (Ederef (Etempvar M._t'14 (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._buttonPressed tushort))
                        (Sifthenelse (Ebinop Oand (Etempvar M._t'15 tushort) (Econst_int (Int.repr 16384) tint) tint)
                          (Ssequence (Sset M._t'16 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                            (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                              (Ebinop Oor (Etempvar M._t'16 tushort) (Econst_int (Int.repr 8192) tint) tint))) Sskip))) (Ssequence
                      (Ssequence (Sset M._t'11 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._controller (tptr (Tstruct M._Controller noattr))))
                        (Ssequence (Sset M._t'12 (Efield (Ederef (Etempvar M._t'11 (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._buttonDown tushort))
                          (Sifthenelse (Ebinop Oand (Etempvar M._t'12 tushort) (Econst_int (Int.repr 8192) tint) tint)
                            (Ssequence (Sset M._t'13 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                              (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                                (Ebinop Oor (Etempvar M._t'13 tushort) (Econst_int (Int.repr 16384) tint) tint))) Sskip)))
                      (Ssequence (Sset M._t'8 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._controller (tptr (Tstruct M._Controller noattr))))
                        (Ssequence (Sset M._t'9 (Efield (Ederef (Etempvar M._t'8 (tptr (Tstruct M._Controller noattr))) (Tstruct M._Controller noattr)) M._buttonPressed tushort))
                          (Sifthenelse (Ebinop Oand (Etempvar M._t'9 tushort) (Econst_int (Int.repr 8192) tint) tint)
                            (Ssequence (Sset M._t'10 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                              (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                                (Ebinop Oor (Etempvar M._t'10 tushort) (Econst_int (Int.repr 32768) tint) tint))) Sskip))))) Sskip)) tr_s le_o m_o out_s ->
            tr_s = E0 /\ out_s = Out_normal /\ le_o ! M._m = Some (Vptr bm Ptrofs.zero) /\ tmi_input_no1410 bm m_o /\ Mem.unchanged_on Q m_s m_o /\ Mem.nextblock m_o = Mem.nextblock m_s).
  { intros le_s m_s tr_s le_o m_o out_s Hm_s Hn_s Hsq.
    inv Hsq; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end].
    match goal with H7 : exec_stmt _ _ _ _ _ (Sset M._t'7 _) _ _ _ _ |- _ => inv H7 end.
    match goal with Hif0 : exec_stmt _ _ _ ?l _ (Sifthenelse _ _ _) _ _ _ _ |- _ => assert (Hm7 : l ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by discriminate; exact Hm_s) end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
                   split; [reflexivity | split; [reflexivity | split; [exact Hm7 | split; [exact Hn_s | split; [apply Mem.unchanged_on_refl | reflexivity]]]]]].
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs; [| match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'14 _) _) _ _ _ _ |- _ =>
        eapply (Hsafe_or _ _ M._t'14 M._t'15 M._t'16 M._buttonPressed 16384 8192) in Ha;
          [destruct Ha as (_ & Ho & _); congruence | exact Hm7 | discriminate | discriminate | discriminate | cbn; tauto | exact Hn_s] end] end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'14 _) _) _ _ _ _ |- _ => eapply (Hsafe_or _ _ M._t'14 M._t'15 M._t'16 M._buttonPressed 16384 8192) in Ha;
        [destruct Ha as (-> & _ & Hma & Hna & Hua & Hnba) | exact Hm7 | discriminate | discriminate | discriminate | cbn; tauto | exact Hn_s] end.
    match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs2; [| match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'11 _) _) _ _ _ _ |- _ =>
        eapply (Hsafe_or _ _ M._t'11 M._t'12 M._t'13 M._buttonDown 8192 16384) in Hb2;
          [destruct Hb2 as (_ & Ho & _); congruence | exact Hma | discriminate | discriminate | discriminate | cbn; tauto | exact Hna] end] end.
    match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'11 _) _) _ _ _ _ |- _ => eapply (Hsafe_or _ _ M._t'11 M._t'12 M._t'13 M._buttonDown 8192 16384) in Hb2;
        [destruct Hb2 as (-> & _ & Hmb & Hnb & Hub & Hnbb) | exact Hma | discriminate | discriminate | discriminate | cbn; tauto | exact Hna] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'8 _) _) _ _ _ _ |- _ => eapply (Hsafe_or _ _ M._t'8 M._t'9 M._t'10 M._buttonPressed 8192 32768) in Hc;
        [destruct Hc as (-> & Ho_c & Hmc & Hnc & Huc & Hnbc) | exact Hmb | discriminate | discriminate | discriminate | cbn; tauto | exact Hnb] end.
    split; [reflexivity | split; [exact Ho_c | split; [exact Hmc | split; [exact Hnc | split; [eapply Mem.unchanged_on_trans; [exact Hua | eapply Mem.unchanged_on_trans; [exact Hub | exact Huc]] | congruence]]]]]. }
  match goal with Hr2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'7 _) _) _) _ _ _ _ |- _ => inv Hr2; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'7 _) _) _ _ _ _ |- _ =>
      apply Hsq7 in Hx; [destruct Hx as (_ & Ho & _); congruence | exact Hm2 | exact Hno] end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'7 _) _) _ _ _ _ |- _ => apply Hsq7 in Hsq; [destruct Hsq as (-> & _ & Hm7 & Hn7 & Hu7 & Hnb7) | exact Hm2 | exact Hno] end.
  assert (Hrest : forall le0 m0 tr, le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m0 -> Mem.unchanged_on Q m1 m0 -> Mem.nextblock m0 = Mem.nextblock m1 -> exec_stmt function_entry2 ge empty_env le0 m0
              (Ssequence (Ssequence (Sset M._t'4 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                  (Sifthenelse (Ebinop Oand (Etempvar M._t'4 tushort) (Econst_int (Int.repr 2) tint) tint)
                    (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceA tuchar) (Econst_int (Int.repr 0) tint))
                    (Ssequence (Sset M._t'5 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceA tuchar))
                      (Sifthenelse (Ebinop Olt (Etempvar M._t'5 tuchar) (Econst_int (Int.repr 255) tint) tint)
                        (Ssequence (Sset M._t'6 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceA tuchar))
                          (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceA tuchar)
                            (Ebinop Oadd (Etempvar M._t'6 tuchar) (Econst_int (Int.repr 1) tint) tint))) Sskip))))
                (Ssequence (Sset M._t'1 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
                  (Sifthenelse (Ebinop Oand (Etempvar M._t'1 tushort) (Econst_int (Int.repr 8192) tint) tint)
                    (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceB tuchar) (Econst_int (Int.repr 0) tint))
                    (Ssequence (Sset M._t'2 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceB tuchar))
                      (Sifthenelse (Ebinop Olt (Etempvar M._t'2 tuchar) (Econst_int (Int.repr 255) tint) tint)
                        (Ssequence (Sset M._t'3 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceB tuchar))
                          (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._framesSinceB tuchar)
                            (Ebinop Oadd (Etempvar M._t'3 tuchar) (Econst_int (Int.repr 1) tint) tint))) Sskip))))) tr le2 m' out ->
            tr = E0 /\ tmi_input_no1410 bm m' /\ Mem.unchanged_on Q m1 m' /\ Mem.nextblock m' = Mem.nextblock m1).
  { intros le_r m_r tr Hmm Hnm Hum Hnbm Htail.
    inv Htail; [| match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'4 _) _) _ _ _ _ |- _ => eapply (Hfs _ _ M._t'4 M._t'5 M._t'6 2 M._framesSinceA 40) in Ha;
        [destruct Ha as (_ & Ho & _); congruence | exact Hmm | discriminate | discriminate | discriminate | exact (or_introl eq_refl) | exact Hf_fa | exact Hnm] end].
    match goal with Hfa : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'4 _) _) _ _ _ _ |- _ => eapply (Hfs _ _ M._t'4 M._t'5 M._t'6 2 M._framesSinceA 40) in Hfa;
        [destruct Hfa as (-> & _ & Hma & Hna & Hua & Hnba) | exact Hmm | discriminate | discriminate | discriminate | exact (or_introl eq_refl) | exact Hf_fa | exact Hnm] end.
    match goal with Hfb : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'1 _) _) _ _ _ _ |- _ => eapply (Hfs _ _ M._t'1 M._t'2 M._t'3 8192 M._framesSinceB 41) in Hfb;
        [destruct Hfb as (-> & _ & _ & Hnb & Hub & Hnbb) | exact Hma | discriminate | discriminate | discriminate | exact (or_intror eq_refl) | exact Hf_fb | exact Hna] end.
    split; [reflexivity | split; [exact Hnb | split; [eapply Mem.unchanged_on_trans; [exact Hum | eapply Mem.unchanged_on_trans; [exact Hua | exact Hub]] | congruence]]]. }
  match goal with Ht : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'4 _) _) _) _ _ _ _ |- _ => apply (Hrest _ _ _ Hm7 Hn7 Hu7 Hnb7) in Ht; exact Ht end.
Qed.
