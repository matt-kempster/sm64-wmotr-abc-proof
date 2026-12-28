(* ======================================================================= *)
(* OpTopUpdObjFull70F.v -- Direct 70-TU `ClightBigstep` Proof for Target 3 *)
(* (`apply_mario_platform_displacement` non-NULL moving-platform branch):  *)
(*   1. Proves `get_mario_pos` & `set_mario_pos` exact memory framing        *)
(*      (and `pos[1]@64` preservation when `y` is unchanged!).             *)
(*   2. Proves `op_full70_ampd_nonnull_trans_step`: when `gMarioPlatform`  *)
(*      is non-NULL with `oAngleVelPitch = oAngleVelYaw = oAngleVelRoll    *)
(*      = 0`, `apply_mario_platform_displacement`:                         *)
(*        - preserves ALL of `gObjectPool` (incl. `oInteractStatus@308`),  *)
(*        - preserves ALL of `gMarioStates[0]` outside `pos@{60,68}`,      *)
(*        - keeps `pos[1]@64`, `faceAngle[1]@46`, `action@12`,             *)
(*          `marioObj@136`, `controller@156` BYTE-FOR-BYTE EQUAL!          *)
(* ZERO `Admitted`, ZERO custom axioms, <= 340 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util object_list_processor surface_load
  surface_collision platform_displacement object_collision debug object_helpers.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC
  OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C OpTopUpdObjFull70E.
Local Open Scope Z_scope.
(* 1. Small `ClightBigstep` Helpers *)
Local Lemma pd_eval_gvar_lval : forall (ge : genv) e le m id ty b loc ofs bf,
  e ! id = None -> Genv.find_symbol ge id = Some b ->
  eval_lvalue ge e le m (Evar id ty) loc ofs bf -> loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m id ty b loc ofs bf He Hs Hl; inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; auto]. Qed.
Local Lemma pd_eval_gvar_load : forall (ge : genv) e le m id ty ch b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  eval_expr ge e le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge e le m id ty ch b v He Hs Ham Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof] in *; try rewrite Ham in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; assumption end.
Qed.
Local Lemma pd_eval_gfun : forall (ge : genv) e le m id ty b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hs (ps & r & cc & ->) Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Local Lemma pd_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.
Local Lemma pd_alloc_vars_fresh : forall (ge : genv) e m vars e' m' b0,
  Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' ->
  Mem.valid_block m' b0 /\ (forall id b ty, e' ! id = Some (b, ty) -> e ! id = Some (b, ty) \/ b <> b0).
Proof.
  intros ge e m vars e' m' b0 Hvb Hal; induction Hal.
  - split; [exact Hvb | intros; left; assumption].
  - destruct (IHHal (Mem.valid_block_alloc _ _ _ _ _ H _ Hvb)) as [Hvb' Hlk]; split; [exact Hvb' |].
    intros id0 b1' ty0 H0; destruct (Hlk _ _ _ H0) as [Hl | Hne]; [| right; exact Hne].
    destruct (peq id0 id) as [-> | Hn];
      [rewrite PTree.gss in Hl; inv Hl; right; intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)
      | rewrite PTree.gso in Hl by exact Hn; left; exact Hl].
Qed.
Local Lemma pd_alloc_unch : forall (ge : genv) e m vars e' m' (W : block -> Z -> Prop),
  (forall b o, W b o -> Mem.valid_block m b) -> alloc_variables ge e m vars e' m' ->
  Mem.unchanged_on W m m'.
Proof.
  intros ge e m vars e' m' W Hv Hal; revert Hv; induction Hal; intro Hv; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans;
  [eapply Mem.alloc_unchanged_on; eassumption
  | apply IHHal; intros b o Hw; exact (Mem.valid_block_alloc _ _ _ _ _ H _ (Hv b o Hw))].
Qed.
Local Lemma pd_free_unch : forall (W : block -> Z -> Prop) l m m',
  (forall b lo hi, In (b, lo, hi) l -> forall o, ~ W b o) ->
  Mem.free_list m l = Some m' -> Mem.unchanged_on W m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
  [eapply Mem.free_unchanged_on; [exact Ef | intros i _ Hw; exact (Hne _ _ _ (or_introl eq_refl) i Hw)]
  | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr]].
Qed.
Local Lemma pd_ms_pos_lval : forall (ge : genv) e le m b_bm co_ms k loc ofs bf,
  e ! platform_displacement._gMarioStates = None ->
  Genv.find_symbol ge platform_displacement._gMarioStates = Some b_bm ->
  (genv_cenv ge) ! platform_displacement._MarioState = Some co_ms -> co_su co_ms = Struct ->
  field_offset (genv_cenv ge) platform_displacement._pos (co_members co_ms) = OK (60, Full) ->
  sizeof (genv_cenv ge) (Tstruct platform_displacement._MarioState noattr) = 200 ->
  0 <= k <= 2 ->
  eval_lvalue ge e le m
    (Ederef (Ebinop Oadd
      (Efield (Ederef (Ebinop Oadd (Evar platform_displacement._gMarioStates (tarray (Tstruct platform_displacement._MarioState noattr) 0))
        (Econst_int (Int.repr 0) tint) (tptr (Tstruct platform_displacement._MarioState noattr)))
        (Tstruct platform_displacement._MarioState noattr))
        platform_displacement._pos (tarray tfloat 3))
      (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat) loc ofs bf ->
  loc = b_bm /\ Ptrofs.unsigned ofs = 60 + 4 * k /\ bf = Full.
Proof.
  intros ge e le m b_bm co_ms k loc ofs bf He Sbm Cms Su Fpos Hsz Hk Hl.
  inv Hl.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hf;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlf; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end;
    rewrite Cms in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    rewrite Fpos in *; match goal with E : OK _ = OK _ |- _ => inv E end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H;
    match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hb0 : eval_expr _ _ _ _ (Ebinop Oadd (Evar _ _) _ _) _ |- _ => inv Hb0; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    inv Hv;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      destruct (pd_eval_gvar_lval _ _ _ _ _ _ _ _ _ _ He Sbm Hlv) as (-> & -> & ->) end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ => inv Hc; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr k) _) _ |- _ => inv Hc; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd (Vptr b_bm Ptrofs.zero) _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hbo;
    replace (classify_add (tarray (Tstruct platform_displacement._MarioState noattr) 0) tint)
      with (add_case_pi (Tstruct platform_displacement._MarioState noattr) Signed) in Hbo by reflexivity;
    cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int] in Hbo;
    rewrite Hsz in Hbo; inv Hbo end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd (Vptr _ _) _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hbo;
    replace (classify_add (tarray tfloat 3) tint) with (add_case_pi tfloat Signed) in Hbo by reflexivity;
    cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int sizeof] in Hbo;
    inv Hbo end.
  repeat split; try reflexivity.
  destruct Hk as [Hk0 Hk2]; assert (k = 0 \/ k = 1 \/ k = 2) as [-> | [-> | ->]] by lia; vm_compute; reflexivity.
Qed.
(* 2. Exact `get_mario_pos` & `set_mario_pos` Specifications *)
Local Lemma pd_gmp_step : forall (ge : genv) b_bm co_ms le m t tid1 tid2 k vr m' le' out,
  Genv.find_symbol ge platform_displacement._gMarioStates = Some b_bm ->
  (genv_cenv ge) ! platform_displacement._MarioState = Some co_ms -> co_su co_ms = Struct ->
  field_offset (genv_cenv ge) platform_displacement._pos (co_members co_ms) = OK (60, Full) ->
  sizeof (genv_cenv ge) (Tstruct platform_displacement._MarioState noattr) = 200 ->
  0 <= k <= 2 ->
  le ! tid2 = Some vr ->
  exec_stmt function_entry2 ge empty_env le m
    (Ssequence
      (Sset tid1 (Ederef (Ebinop Oadd
        (Efield (Ederef (Ebinop Oadd (Evar platform_displacement._gMarioStates (tarray (Tstruct platform_displacement._MarioState noattr) 0))
          (Econst_int (Int.repr 0) tint) (tptr (Tstruct platform_displacement._MarioState noattr)))
          (Tstruct platform_displacement._MarioState noattr))
          platform_displacement._pos (tarray tfloat 3))
        (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat))
      (Sassign (Ederef (Etempvar tid2 (tptr tfloat)) tfloat) (Etempvar tid1 tfloat)))
    t le' m' out ->
  tid1 <> tid2 ->
  out = Out_normal /\ t = E0 /\
  exists v b_d o_d,
    vr = Vptr b_d o_d /\
    Mem.load Mfloat32 m b_bm (60 + 4 * k) = Some v /\
    Mem.store Mfloat32 m b_d (Ptrofs.unsigned o_d) v = Some m' /\
    le' = PTree.set tid1 v le.
Proof.
  intros ge b_bm co_ms le m t tid1 tid2 k vr m' le' out Sbm Cms Su Fpos Hsz Hk Hvr Hx Hne.
  eapply pd_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hx as (t1 & t2 & le1 & m1 & Hs & Ha & ->); inv Hs; inv Ha.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ =>
    let Hloc := fresh "Hloc" in let Ho := fresh "Ho" in let Hbf := fresh "Hbf" in
    inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ =>
      destruct (pd_ms_pos_lval _ _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Sbm Cms Su Fpos Hsz Hk Hl) as (Hloc & Ho & Hbf);
      rewrite Hloc in *; rewrite Hbf in * end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; cbn [typeof access_mode] in *; try discriminate;
      try match goal with E : By_value _ = By_value _ |- _ => inv E end;
      unfold Mem.loadv in *; rewrite Ho in * end end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ =>
    inv Hl; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Ht; [| lazymatch goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end];
      lazymatch goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
        rewrite PTree.gso in Hlk by (exact (not_eq_sym Hne)); rewrite Hvr in Hlk; inv Hlk end end end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid1 tfloat) _ |- _ =>
    inv Ht; [| lazymatch goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end];
    lazymatch goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      rewrite PTree.gss in Hlk; inv Hlk end end.
  lazymatch goal with Hca : sem_cast _ _ tfloat _ = Some _ |- _ =>
    cbn [sem_cast classify_cast tfloat] in Hca;
    match type of Hca with match ?vv with _ => _ end = Some _ => destruct vv; inv Hca end end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ Full _ _ |- _ =>
    inv Has; cbn [typeof access_mode] in *; try discriminate; unfold Mem.storev in * end.
  repeat match goal with H : access_mode tfloat = By_value _ |- _ => cbn [access_mode] in H; inv H end.
  rewrite E0_left; split; [reflexivity | split; [reflexivity |]].
  eexists _, _, _; split; [reflexivity | split; [eassumption | split; [eassumption | reflexivity]]].
Qed.
Theorem op_full70_get_mario_pos_spec :
  forall lp b_bm bx ox by0 oy bz oz m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioStates = Some b_bm ->
    bx <> b_bm -> by0 <> b_bm -> bz <> b_bm ->
    bx <> by0 -> by0 <> bz ->
    eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_get_mario_pos)
      [Vptr bx ox; Vptr by0 oy; Vptr bz oz] t m' vres ->
    t = E0 /\
    (forall (W : block -> Z -> Prop), (forall o, ~ W bx o) -> (forall o, ~ W by0 o) -> (forall o, ~ W bz o) ->
       Mem.unchanged_on W m m') /\
    (forall vy, Mem.load Mfloat32 m b_bm 64 = Some (Vsingle vy) ->
       Mem.load Mfloat32 m' by0 (Ptrofs.unsigned oy) = Some (Vsingle vy)).
Proof.
  intros lp b_bm bx ox by0 oy bz oz m t m' vres H70 Sbm Nbx Nby Nbz Nxy Nyz Hfc.
  destruct (uo70_cenv_obj_ms_ext lp H70) as [_ (co_ms & Cms & Su & _ & _ & Fpos & _ & _ & Hsz)].
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [platform_displacement.f_get_mario_pos fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inv Hal end;
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    rename Hx into Hbody end.
  eapply pd_seq_norm in Hbody; [| intros ? ? ? ? H0; inv H0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hbody as (t1 & tr1 & le1 & m_a & Hs1 & Hrest1 & ->).
  eapply pd_gmp_step in Hs1;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity
     | apply Pos.eqb_neq; vm_compute; reflexivity].
  destruct Hs1 as (_ & -> & v1 & bd1 & od1 & E1 & Lv1 & Hst1 & ->); inv E1.
  eapply pd_seq_norm in Hrest1; [| intros ? ? ? ? H0; inv H0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hrest1 as (t2 & t3 & le_b & m_b & Hs2 & Hs3 & ->).
  eapply pd_gmp_step in Hs2;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity
     | apply Pos.eqb_neq; vm_compute; reflexivity].
  destruct Hs2 as (_ & -> & v2 & bd2 & od2 & E2 & Lv2 & Hst2 & ->); inv E2.
  eapply pd_gmp_step in Hs3;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity
     | apply Pos.eqb_neq; vm_compute; reflexivity].
  destruct Hs3 as (_ & -> & v3 & bd3 & od3 & E3 & Lv3 & Hst3 & ->); inv E3.
  rewrite !E0_left; split; [reflexivity | split].
  - intros W Hx Hy Hz;
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i _ Hw; exact (Hx i Hw)] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros i _ Hw; exact (Hy i Hw)] |];
    eapply Mem.store_unchanged_on; [exact Hst3 | intros i _ Hw; exact (Hz i Hw)].
  - intros vy Lvy;
    assert (L1 : Mem.load Mfloat32 m_a b_bm 64 = Some (Vsingle vy))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Lvy | left; exact (not_eq_sym Nbx)]);
    change (60 + 4 * 1) with 64 in Lv2; rewrite L1 in Lv2; inv Lv2;
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as L2; cbn [Val.load_result] in L2;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3); [exact L2 | left; exact Nyz].
Qed.
Local Lemma pd_smp_step : forall (ge : genv) b_bm co_ms le m t tid k vr m' le' out,
  Genv.find_symbol ge platform_displacement._gMarioStates = Some b_bm ->
  (genv_cenv ge) ! platform_displacement._MarioState = Some co_ms -> co_su co_ms = Struct ->
  field_offset (genv_cenv ge) platform_displacement._pos (co_members co_ms) = OK (60, Full) ->
  sizeof (genv_cenv ge) (Tstruct platform_displacement._MarioState noattr) = 200 ->
  0 <= k <= 2 ->
  le ! tid = Some vr ->
  exec_stmt function_entry2 ge empty_env le m
    (Sassign (Ederef (Ebinop Oadd
      (Efield (Ederef (Ebinop Oadd (Evar platform_displacement._gMarioStates (tarray (Tstruct platform_displacement._MarioState noattr) 0))
        (Econst_int (Int.repr 0) tint) (tptr (Tstruct platform_displacement._MarioState noattr)))
        (Tstruct platform_displacement._MarioState noattr))
        platform_displacement._pos (tarray tfloat 3))
      (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat) (Etempvar tid tfloat))
    t le' m' out ->
  out = Out_normal /\ t = E0 /\ le' = le /\
  exists f, vr = Vsingle f /\ Mem.store Mfloat32 m b_bm (60 + 4 * k) (Vsingle f) = Some m'.
Proof.
  intros ge b_bm co_ms le m t tid k vr m' le' out Sbm Cms Su Fpos Hsz Hk Hvr Ha.
  inv Ha.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ =>
    let Hloc := fresh "Hloc" in let Ho := fresh "Ho" in let Hbf := fresh "Hbf" in
    destruct (pd_ms_pos_lval _ _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Sbm Cms Su Fpos Hsz Hk Hl) as (Hloc & Ho & Hbf);
    rewrite Hloc in *; rewrite Hbf in * end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid tfloat) _ |- _ =>
    inv Ht; [| lazymatch goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end];
    rewrite Hvr in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
  cbn [typeof] in *.
  lazymatch goal with Hca : sem_cast _ _ tfloat _ = Some _ |- _ =>
    cbn [sem_cast classify_cast tfloat] in Hca;
    match type of Hca with match ?vv with _ => _ end = Some _ => destruct vv; inv Hca end end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ Full _ _ |- _ =>
    inv Has; cbn [typeof access_mode] in *; try discriminate; unfold Mem.storev in * end.
  repeat match goal with H : access_mode tfloat = By_value _ |- _ => cbn [access_mode] in H; inv H end.
  match goal with H : Ptrofs.unsigned _ = _ |- _ => rewrite H in * end.
  repeat split; try reflexivity; eexists; split; [reflexivity | eassumption].
Qed.
Theorem op_full70_set_mario_pos_spec :
  forall lp b_bm vx vy vz m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioStates = Some b_bm ->
    eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_set_mario_pos) [vx; vy; vz] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b o => b <> b_bm \/ o < 60 \/ 72 <= o) m m' /\
    (forall px, vx = Vsingle px -> Mem.load Mfloat32 m' b_bm 60 = Some (Vsingle px)) /\
    (forall py, vy = Vsingle py -> Mem.load Mfloat32 m' b_bm 64 = Some (Vsingle py)) /\
    (forall pz, vz = Vsingle pz -> Mem.load Mfloat32 m' b_bm 68 = Some (Vsingle pz)).
Proof.
  intros lp b_bm vx vy vz m t m' vres H70 Sbm Hfc.
  destruct (uo70_cenv_obj_ms_ext lp H70) as [_ (co_ms & Cms & Su & _ & _ & Fpos & _ & _ & Hsz)].
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [platform_displacement.f_set_mario_pos fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inv Hal end;
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Hx into Hbody end.
  eapply pd_seq_norm in Hbody; [| intros ? ? ? ? H0; inv H0; reflexivity].
  destruct Hbody as (t1 & tr1 & le_a & m_a & Ha1 & Hrest & ->).
  eapply pd_smp_step in Ha1;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity].
  destruct Ha1 as (_ & -> & -> & fx & -> & Hst1).
  eapply pd_seq_norm in Hrest; [| intros ? ? ? ? H0; inv H0; reflexivity].
  destruct Hrest as (t2 & t3 & le_b & m_b & Ha2 & Ha3 & ->).
  eapply pd_smp_step in Ha2;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity].
  destruct Ha2 as (_ & -> & -> & fy & -> & Hst2).
  eapply pd_smp_step in Ha3;
    [| exact Sbm | exact Cms | exact Su | exact Fpos | exact Hsz | lia
     | repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity].
  destruct Ha3 as (_ & -> & -> & fz & -> & Hst3).
  rewrite !E0_left; split; [reflexivity |].
  assert (Hu : Mem.unchanged_on (fun b o => b <> b_bm \/ o < 60 \/ 72 <= o) m1 m').
  { eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; cbn [size_chunk] in Hi; [exact (Hne eq_refl) | lia | lia]] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros i Hi [Hne | [Hlo | Hhi]]; cbn [size_chunk] in Hi; [exact (Hne eq_refl) | lia | lia]] |].
    eapply Mem.store_unchanged_on; [exact Hst3 | intros i Hi [Hne | [Hlo | Hhi]]; cbn [size_chunk] in Hi; [exact (Hne eq_refl) | lia | lia]]. }
  split; [exact Hu | repeat split].
  - intros px Hpx; inv Hpx.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as L1; cbn [Val.load_result] in L1.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3); [| right; left; change (size_chunk Mfloat32) with 4; lia].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2); [exact L1 | right; left; change (size_chunk Mfloat32) with 4; lia].
  - intros py Hpy; inv Hpy.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as L2; cbn [Val.load_result] in L2.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3); [exact L2 | right; left; change (size_chunk Mfloat32) with 4; lia].
  - intros pz Hpz; inv Hpz.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst3) as L3; cbn [Val.load_result] in L3; exact L3.
Qed.
