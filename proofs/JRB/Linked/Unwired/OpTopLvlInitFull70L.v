(* OpTopLvlInitFull70L.v -- Shared field/call helpers, `check_instant_warp`  *)
(* (5 idle cases), & `initiate_painting_warp` (4 idle + intangible, <=250L).*)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70 OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

(* 1. Reusable Struct Field, Pure/Alloc-Free & Direct Stepping Helpers *)
Lemma l_fo_ok : forall (q lp : Clight.program) sid fld z, linkorder q lp ->
  match (prog_comp_env q) ! sid with
  | Some co => complete_members (prog_comp_env q) (co_members co) &&
      (match co_su co with Struct => true | Union => false end) &&
      (match field_offset (prog_comp_env q) fld (co_members co) with OK (o', Full) => Z.eqb o' z | _ => false end)
  | None => false end = true ->
  exists co, (genv_cenv (globalenv lp)) ! sid = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv (globalenv lp)) fld (co_members co) = OK (z, Full).
Proof.
  intros q lp sid fld z Hlo H; destruct ((prog_comp_env q) ! sid) as [co|] eqn:E; [| discriminate H].
  apply andb_prop in H as [H Hf]; apply andb_prop in H as [Hc Hs].
  assert (Hsu : co_su co = Struct) by (destruct (co_su co); [reflexivity | discriminate Hs]).
  destruct (field_offset (prog_comp_env q) fld (co_members co)) as [[o' []]|] eqn:Ef; try discriminate Hf.
  apply Z.eqb_eq in Hf; subst o'; destruct (cl_linkorder_field_offset q lp sid fld co z Full Hlo E Hc Ef); eauto.
Qed.
Lemma l_sz_ok : forall (q lp : Clight.program) sid z, linkorder q lp ->
  match (prog_comp_env q) ! sid with Some co => Z.eqb (co_sizeof co) z | None => false end = true ->
  exists co, (genv_cenv (globalenv lp)) ! sid = Some co /\ co_sizeof co = z.
Proof.
  intros q lp sid z Hlo H; destruct ((prog_comp_env q) ! sid) as [co|] eqn:E; [| discriminate H].
  apply Z.eqb_eq in H; exists co; exact (conj (linkorder_genv_cenv_extends lp q sid co Hlo E) H).
Qed.
Lemma l_ld_pf : forall (ge : genv) le m p sid pty fty fld ch co fofs b o0 v,
  (genv_cenv ge) ! sid = Some co -> co_su co = Struct ->
  field_offset (genv_cenv ge) fld (co_members co) = OK (fofs, Full) -> access_mode fty = By_value ch ->
  le ! p = Some (Vptr b o0) ->
  eval_expr ge empty_env le m (Efield (Ederef (Etempvar p pty) (Tstruct sid noattr)) fld fty) v ->
  Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr fofs))) = Some v.
Proof.
  intros ge le m p sid pty fty fld ch co fofs b o0 v Hco Hsu Hfo Ham Hp He.
  inv He; eapply cl_eval_field_struct_lval_inv in H; [| reflexivity | exact Hco | exact Hsu | exact Hfo].
  destruct H as (oa & Ha & -> & ->); inv Ha; inv H; inv H1; cbn [typeof access_mode] in *; try discriminate.
  inv H7; [| inv H]; rewrite Hp in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  inv H0; cbn [typeof] in *; try rewrite Ham in *; try discriminate; inv H; exact H1.
Qed.
Lemma l_inv_unch_full : forall lp (f : LvlUpdFullBlocks) m m' b_fd fd va t vr,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
  LvlUpdFullBlocksMatch (globalenv lp) f -> Genv.find_funct_ptr (globalenv lp) b_fd = Some fd ->
  Forall (fun v => spec_val_no_blk (lb_dbgtxt (fb_lg f)) v /\ spec_val_no_blk (lb_dbgsel (fb_lg f)) v /\
                   spec_val_no_blk (lb_cred (fb_lg f)) v /\ spec_val_no_blk (lb_demo (fb_lg f)) v) va ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m -> Mem.unchanged_on (lu_fb_W f) m m' ->
  eval_funcall function_entry2 (globalenv lp) m fd va t m' vr ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m m' b_fd fd va t vr H70 Habi Hm Hff Hfa Hv Hfi Hu Hfc.
  destruct (lu_z4_nb_preserved lp (fb_save f) (fb_bm f) (fb_pool f) (fb_lg f) b_fd fd m va t m' vr
              H70 Habi (proj1 Hm) Hff Hfc (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) Hfa) as [Hvb' Hnb'].
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f m m' He' Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu)).
Qed.
Lemma l_ev_cmp_int : forall (ge : genv) le m op p t1 n t2 b,
  eval_expr ge empty_env le m (Ebinop op (Etempvar p t1) (Econst_int n t2) tint) b ->
  exists v, le ! p = Some v /\ Cop.sem_binary_operation (genv_cenv ge) op v t1 (Vint n) t2 m = Some b.
Proof.
  intros ge le m op p t1 n t2 b H; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (v1&v2&H1&H2&Ho).
  apply cl_eval_temp_inv in H1; apply cl_eval_const_int_inv in H2; subst; eauto.
Qed.
Lemma l_ev_t_ne_null : forall (ge : genv) le m p ty v,
  eval_expr ge empty_env le m (Ebinop One (Etempvar p (tptr ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) v ->
  exists vp, le ! p = Some vp /\ (vp = Vint Int.zero -> v = Vint Int.zero) /\ ((exists b o, vp = Vptr b o) -> v = Vint Int.one).
Proof.
  intros ge le m p ty v H; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (v1&v2&H1&H2&Ho).
  apply cl_eval_temp_inv in H1; inv H2; [| inv H0].
  match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint tptr tvoid Archi.ptr64] in Hc; inv Hc end.
  exists v1; split; [exact H1 | split];
  [intros ->; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr in Ho;
   cbn [Cop.classify_cmp typeof tint tptr tvoid Archi.ptr64 Val.cmpu_bool Val.cmplu_bool Int.eq Val.of_bool] in Ho; inv Ho; reflexivity |].
  intros (b & o & ->); unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr in Ho;
  cbn [Cop.classify_cmp typeof tint tptr tvoid Archi.ptr64 Val.cmpu_bool Val.cmplu_bool Int.eq Val.of_bool] in Ho;
  match type of Ho with context [if ?c then _ else _] => destruct c; inv Ho; reflexivity end.
Qed.

(* 2. `check_instant_warp` — Check 1 Clean Helper + All 5 Idle Cases *)
Local Definition ciw_c1 :=
  Ssequence (Sset LU._t'51 (Evar LU._gCurrLevelNum tshort))
    (Sifthenelse (Ebinop Oeq (Etempvar LU._t'51 tshort) (Econst_int (Int.repr 6) tint) tint)
      (Ssequence (Ssequence (Sset LU._t'52 (Evar LU._gCurrSaveFileNum tshort))
          (Scall (Some LU._t'2) (Evar LU._save_file_get_total_star_count (Tfunction (tint::tint::tint::nil) tint cc_default))
            ((Ebinop Osub (Etempvar LU._t'52 tshort) (Econst_int (Int.repr 1) tint) tint) ::
             (Ebinop Osub (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 1) tint) tint) ::
             (Ebinop Osub (Econst_int (Int.repr 25) tint) (Econst_int (Int.repr 1) tint) tint) :: nil)))
        (Sset LU._t'1 (Ecast (Ebinop Oge (Etempvar LU._t'2 tint) (Econst_int (Int.repr 70) tint) tint) tbool)))
      (Sset LU._t'1 (Econst_int (Int.repr 0) tint))).

Local Lemma l_ciw_c1_eval : forall lp b_lvl lvl le m t le' m' o,
  linkorder SF.prog lp -> Genv.find_symbol (globalenv lp) LU._gCurrLevelNum = Some b_lvl ->
  Mem.load Mint16signed m b_lvl 0 = Some (Vint lvl) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m ciw_c1 t le' m' o ->
  o = Out_normal /\
  ((Int.eq lvl (Int.repr 6) = false /\ m' = m /\ le' ! LU._t'1 = Some (Vint Int.zero)) \/
   (Int.eq lvl (Int.repr 6) = true /\ exists b_t va0 st,
      Genv.find_funct_ptr (globalenv lp) b_t = Some (Internal SF.f_save_file_get_total_star_count) /\
      Forall (fun v => exists n, v = Vint n) va0 /\
      eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_get_total_star_count) va0 t m' st /\
      exists n, st = Vint n /\ le' ! LU._t'1 = Some (Val.of_bool (negb (Int.lt n (Int.repr 70)))))).
Proof.
  intros lp b_lvl lvl le m t le' m' o LO_sf Slvl Hlvl Hx; unfold ciw_c1 in Hx.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hx) as (vl & t2 & Hevl & Hif & ->).
  eapply lu_ev_gld in Hevl; [| exact Slvl | reflexivity]; rewrite Hlvl in Hevl; inv Hevl.
  inv Hif; match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ He) as (v0 & Hv0 & Ho) end;
  rewrite PTree.gss in Hv0; inv Hv0.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in Ho.
  cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Val.cmp_bool Val.of_bool Archi.ptr64] in Ho; inv Ho.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [Cop.bool_val Cop.classify_bool typeof tint Val.of_bool Archi.ptr64] in Hb;
    destruct (Int.eq lvl (Int.repr 6)) eqn:E6; cbn in Hb; inv Hb end;
  match goal with Hx : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
    cbn [negb Int.eq Int.one Int.zero] in Hx;
    try change (negb (Int.eq Int.one Int.zero)) with true in Hx;
    try change (negb (Int.eq Int.zero Int.zero)) with false in Hx;
    cbn in Hx end.
  - (* lvl = 6 *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ (Sset _ _)) _ _ _ _ |- _ =>
      inv Hs; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
        inv Ha; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end
                | match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht; contradiction end] end] end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq) as (vs & t3 & Hevs & Hsc & ->) end.
    destruct (lo_resolves_symbol _ lp SF._save_file_get_total_star_count (Gfun (Internal SF.f_save_file_get_total_star_count)) LO_sf ltac:(vm_compute; reflexivity)) as [bf Hs].
    pose proof (tmi_linkorder_fun _ lp SF._save_file_get_total_star_count SF.f_save_file_get_total_star_count LO_sf ltac:(vm_compute; reflexivity) bf Hs) as Hfp.
    inv Hsc.
    match goal with He : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ => eapply lu_ev_fn in He; [| exact Hs | do 3 eexists; reflexivity]; subst end.
    rewrite Hfp in H11; inv H11.
    cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|?]; [| congruence].
    repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end.
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  match goal with Hst1 : exec_stmt _ _ _ _ _ (Sset LU._t'1 _) _ _ _ _ |- _ => inv Hst1 end;
    split; [reflexivity | right; split; [reflexivity |]].
    match goal with Hf0 : eval_funcall _ _ _ (Internal SF.f_save_file_get_total_star_count) ?va _ _ _ |- _ =>
      exists bf, va, vres; repeat split; try exact Hfp end.
    + destruct vs as [|sfn| | | |];
        try (solve [exfalso; repeat match goal with H : eval_expr _ _ _ _ (Ebinop Osub (Etempvar _ _) _ _) _ |- _ =>
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (?&?&Ht&?&Ho); apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht; cbn in Ho; discriminate Ho end]).
      * repeat match goal with H : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (?&?&?&?&?); clear H end;
        repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in H; rewrite PTree.gss in H; inv H end;
        repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
        repeat match goal with H : Cop.sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
          unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith, Cop.sem_cast in H;
          cbn [Cop.classify_sub Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in H; inv H end;
        repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          cbn [Cop.sem_cast Cop.classify_cast typeof tint Archi.ptr64] in H; inv H end;
        constructor; [eexists; reflexivity | constructor; [eexists; reflexivity | constructor; [eexists; reflexivity | constructor]]].
      * exfalso; inv Hevs; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ Full _ |- _ =>
          inv Hd; cbn [access_mode typeof tshort] in *; try discriminate;
          match goal with E : By_value _ = By_value _ |- _ => inv E end;
          match goal with Hm : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn [Mem.loadv] in Hm; pose proof (Mem.load_result _ _ _ _ _ Hm) as Hr;
            change (size_chunk_nat Mint16signed) with 2%nat in Hr; unfold decode_val in Hr;
            destruct (proj_bytes (Mem.getN 2 (Ptrofs.unsigned Ptrofs.zero) (PMap.get _ (Mem.mem_contents m)))); discriminate Hr end end.
    + rewrite ?E0_left, ?E0_right; eassumption.
    + destruct vres as [|n| | | |];
        try (solve [exfalso;
          match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end;
          match goal with Hb : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
            destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ Hb) as (vr' & Hvr' & Hor) end;
          cbn [set_opttemp] in Hvr'; rewrite PTree.gss in Hvr'; inv Hvr';
          unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in Hor;
          cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tint Archi.ptr64] in Hor;
          try (match type of Hor with context [if ?c then _ else _] => destruct c end); discriminate Hor]).
      exists n; split; [reflexivity |].
      match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end;
      match goal with Hb : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
        destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ Hb) as (vr' & Hvr' & Hor) end;
      cbn [set_opttemp] in Hvr'; rewrite PTree.gss in Hvr'; inv Hvr';
      unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in Hor;
      cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tint Val.cmp_bool Val.of_bool Archi.ptr64] in Hor; inv Hor;
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64] in Hc;
        destruct (Int.lt n (Int.repr 70)); cbn in Hc; inv Hc end;
      rewrite PTree.gss; reflexivity.
  - (* lvl <> 6 *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'1 _) _ _ _ _ |- _ => inv Hs end;
    match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end;
    split; [reflexivity | left; repeat split; try reflexivity; rewrite PTree.gss; reflexivity].
Qed.

Local Ltac l_ciw_c1_inv LO_sf Slvl Hlvl :=
  match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'51 _) _) _) _ _ _ _ |- _ =>
    inv Hc; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'51 _) _) _ _ _ _ |- _ =>
      pose proof (proj1 (l_ciw_c1_eval _ _ _ _ _ _ _ _ _ LO_sf Slvl Hlvl H1)); congruence end] end;
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'51 _) _) _ _ _ _ |- _ =>
    destruct (proj2 (l_ciw_c1_eval _ _ _ _ _ _ _ _ _ LO_sf Slvl Hlvl H1)) as [Hnc | Hc6]; clear H1 end.

Local Ltac l_cmp_r H := unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cmp, typeconv, Int.cmp in H;
  cbn [Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tuchar tint Val.cmp_bool Val.of_bool Archi.ptr64] in H;
  try (change (Int.repr 0) with Int.zero in H); inv H.
Local Ltac l_bv_r H := cbn [Cop.bool_val Cop.classify_bool typeof tint tuchar Val.of_bool Archi.ptr64 Int.eq Int.one Int.zero] in H; inv H.
Local Ltac l_if_r H :=
  repeat (first [ change (Int.eq Int.one Int.zero) with false in H
                | change (Int.eq Int.zero Int.zero) with true in H
                | change (Int.eq (Int.repr 1) Int.zero) with false in H
                | change (Int.eq (Int.repr 0) Int.zero) with true in H ]; cbn [negb] in H; cbn iota in H);
  cbn [negb] in H; cbn iota in H.
Local Ltac l_if_all :=
  repeat match goal with
  | H : context [Int.eq Int.zero Int.zero] |- _ => change (Int.eq Int.zero Int.zero) with true in H; cbn [negb] in H; cbn iota in H
  | H : context [Int.eq Int.one Int.zero] |- _ => change (Int.eq Int.one Int.zero) with false in H; cbn [negb] in H; cbn iota in H
  | H : context [Int.eq (Int.repr 0) Int.zero] |- _ => change (Int.eq (Int.repr 0) Int.zero) with true in H; cbn [negb] in H; cbn iota in H
  | H : context [Int.eq (Int.repr 1) Int.zero] |- _ => change (Int.eq (Int.repr 1) Int.zero) with false in H; cbn [negb] in H; cbn iota in H
  end.
Local Ltac l_nn := exfalso; repeat match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv H
  | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv H
  | H : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset _ _) (Sset _ _)) _ _ _ ?o, N : ?o <> Out_normal |- _ =>
    inv H; match goal with Ht : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; inv Ht end
  end; try contradiction; try congruence.

Definition ciw_idle_cond (lp : Clight.program) (f : LvlUpdFullBlocks) (b_gms : block) (m : mem) : Prop :=
  (exists lvl, Mem.load Mint16signed m (fb_lvl f) 0 = Some (Vint lvl) /\ Int.eq lvl (Int.repr 6) = true /\
     forall va0 t0 m0 st, eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_get_total_star_count) va0 t0 m0 (Vint st) ->
       Int.lt st (Int.repr 70) = false) \/
  (exists lvl, Mem.load Mint16signed m (fb_lvl f) 0 = Some (Vint lvl) /\ Int.eq lvl (Int.repr 6) = false /\
     Mem.load Mptr m b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero) /\
     (Mem.load Mptr m (fb_bm f) 104 = Some (Vint Int.zero) \/
      exists b_fl o_fl ft, Mem.load Mptr m (fb_bm f) 104 = Some (Vptr b_fl o_fl) /\
        Mem.load Mint16signed m b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
        ((Int.lt (Int.sub ft (Int.repr 27)) Int.zero = true \/ Int.lt (Int.sub ft (Int.repr 27)) (Int.repr 4) = false) \/
         exists b_ar o_ar, Mem.load Mptr m (lb_curarea (fb_lg f)) 0 = Some (Vptr b_ar o_ar) /\
           (Mem.load Mptr m b_ar (Ptrofs.unsigned (Ptrofs.add o_ar (Ptrofs.repr 28))) = Some (Vint Int.zero) \/
            exists b_iw o_iw, Mem.load Mptr m b_ar (Ptrofs.unsigned (Ptrofs.add o_ar (Ptrofs.repr 28))) = Some (Vptr b_iw o_iw) /\
              Mem.load Mint8unsigned m b_iw (Ptrofs.unsigned (Ptrofs.add o_iw (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.sub ft (Int.repr 27)))))) = Some (Vint Int.zero))))).

Theorem op_full70_check_instant_warp_idle :
  forall lp (f : LvlUpdFullBlocks) b_gms m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f -> Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m -> ciw_idle_cond lp f b_gms m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_check_instant_warp) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_gms m t m' vr H70 Habi Hm Sgms Hv Hfi Hidle Hfc.
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_sf : linkorder SF.prog lp) by h_lo H70.
  pose proof Hm as ((_&Sdm&Sca&_&_&_&_&_&_&_&_&_&_)&_&_&_&_&Slvl&_).
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd.
  destruct (l_fo_ok LU.prog lp LU._MarioState LU._floor 104 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (mco&Hmco&Hmsu&Hfflr).
  destruct (l_fo_ok LU.prog lp LU._Surface LU._type 0 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (sco&Hsco&Hssu&Hftyp).
  destruct (l_fo_ok LU.prog lp LU._Area LU._instantWarps 28 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (aco&Haco&Hasu&Hfiw).
  destruct (l_fo_ok LU.prog lp LU._InstantWarp LU._id 0 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (ico&Hico&Hisu&Hfid).
  inv_fn_no_vars Hfc LU.f_check_instant_warp; repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
  destruct Hidle as [(lvl&Hlvl&Hl6&Hst) | (lvl&Hlvl&Hlne&Hgms&Hrest)].
  - (* Case 1: lvl = 6, stars >= 70 -> returns early *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end.
    + exfalso; l_ciw_c1_inv LO_sf Slvl Hlvl; [destruct Hnc as [E _]; rewrite Hl6 in E; discriminate |].
      destruct Hc6 as (_&b_t&va0&st&Hft&Hfa&Hf0&n&->&Hle1).
      match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hr end;
      match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'1 _) _ |- _ => apply cl_eval_temp_inv in He end;
      pose proof (Hst _ _ _ _ Hf0) as Hge; rewrite Hge in Hle1; rewrite Hle1 in *;
      match goal with E : Some _ = Some _ |- _ => inv E end;
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => cbn [Cop.bool_val Cop.classify_bool typeof tint Archi.ptr64 Int.eq Int.one Int.zero] in Hb; inv Hb end;
      match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hs; inv Hs end.
    + l_ciw_c1_inv LO_sf Slvl Hlvl; [destruct Hnc as [E _]; rewrite Hl6 in E; discriminate |].
      destruct Hc6 as (_&b_t&va0&st&Hft&Hfa&Hf0&_).
      match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hr; match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => destruct b; inv Hs; [| congruence] end end.
      pose proof (op_full70_leaf_ext_frames lp (lu_fb_W f) H70 Hgd _ _ _ _ _ Hv (or_intror (or_intror (or_intror (or_intror (or_intror Hf0)))))) as Hu.
      refine (l_inv_unch_full lp f _ _ b_t _ va0 _ _ H70 Habi Hm Hft _ Hv Hfi Hu Hf0).
      eapply Forall_impl; [| exact Hfa]; intros ? [n ->]; repeat split; exact I.
  - (* Cases 2..5: lvl <> 6 -> m' = m *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end;
    [| exfalso; l_ciw_c1_inv LO_sf Slvl Hlvl;
       [destruct Hnc as (_&_&Hl1); match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hr end;
        match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'1 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite Hl1 in He; inv He end;
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => cbn [Cop.bool_val Cop.classify_bool typeof tint Archi.ptr64 Int.eq Int.zero] in Hb; inv Hb end;
        match goal with Hr : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hr; inv Hr; congruence end
       | destruct Hc6 as (E&_); rewrite Hlne in E; discriminate]].
    l_ciw_c1_inv LO_sf Slvl Hlvl; [destruct Hnc as (_&->&Hl1) | destruct Hc6 as (E&_); rewrite Hlne in E; discriminate].
    match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'1 _) _ _) _ _ _ _ |- _ =>
      inv Hr; match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'1 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite Hl1 in He; inv He end;
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => cbn [Cop.bool_val Cop.classify_bool typeof tint Archi.ptr64 Int.eq Int.zero] in Hb; inv Hb end;
      match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hs; inv Hs end end.
    (* Cases 2..5: floor = NULL | idx OOB | instantWarps = NULL | warp->id = 0 *)
    match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse (Ebinop One _ _ _) _ _)) _ _ _ _ |- _ =>
      inv Hb; [| l_nn] end.
    match goal with Hsfl : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset LU._floor _)) _ _ _ _ |- _ =>
      inv Hsfl; [| l_nn] end.
    match goal with H49 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'49 _) _) _ _ _ _ |- _ =>
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H49) as (vg&?&Heg&H50&_) end.
    eapply lu_ev_gld in Heg; [| exact Sgms | reflexivity]; rewrite Hgms in Heg; inv Heg.
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H50) as (vf&?&Hef&Ht5&_);
    eapply l_ld_pf in Hef; [| exact Hmco | exact Hmsu | exact Hfflr | reflexivity | rewrite PTree.gss; reflexivity];
    rewrite Ptrofs.add_zero_l in Hef; change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hef.
    destruct Hrest as [Hfl0 | (b_fl&o_fl&ft&Hflp&Hft&Hrest2)].
    + (* Case 2: floor = NULL *)
      rewrite Hfl0 in Hef; inv Hef; inv Ht5.
      match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'50 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tptr Archi.ptr64] in Hc; inv Hc end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._floor _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
      match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_t_ne_null _ _ _ _ _ _ He) as (vp&Hp&Hz&_) end.
      rewrite PTree.gso in Hp; [| discriminate]; rewrite PTree.gss in Hp; inv Hp.
      rewrite (Hz eq_refl) in *.
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end.
      match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hs; inv Hs; exact (conj Hfi Hv) end.
    + (* Cases 3..5: floor <> NULL *)
      rewrite Hflp in Hef; inv Hef; inv Ht5.
      match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'50 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tptr Archi.ptr64] in Hc; inv Hc end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._floor _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
      match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => destruct b; cbn iota in Hs; [| inv Hs; exact (conj Hfi Hv)] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'48 _) _) _) _ _ _ _ |- _ => inv Hs; [| l_nn] end.
      match goal with H48 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'48 _) _) _ _ _ _ |- _ =>
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H48) as (vt&?&Het&Hind&_) end.
      eapply l_ld_pf in Het; [| exact Hsco | exact Hssu | exact Hftyp | reflexivity |
        match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'5 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He; rewrite PTree.gss; reflexivity end].
      rewrite Ptrofs.add_zero, Hft in Het; inv Het; inv Hind.
      match goal with Ho : eval_expr _ _ _ _ (Ebinop Osub (Etempvar LU._t'48 tshort) _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Ho) as (?&?&Ht&Hc&Hso);
        apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht;
        apply cl_eval_const_int_inv in Hc; subst;
        unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith, Cop.sem_cast in Hso;
        cbn [Cop.classify_sub Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in Hso; inv Hso end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sifthenelse _ _ _) _) _) _ _ _ _ |- _ =>
        inv Hs; [| exfalso;
          repeat match goal with
          | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv H
          | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv H
          | H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ =>
            inv H; match goal with Ht : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbn iota in Ht end
          end; congruence] end.
      destruct Hrest2 as [[Hlt|Hge] | (b_ar&o_ar&Har&Hrest3)].
      * (* Case 3a: index < 0 *)
        match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oge _ _ _) _ _) _) _ _ _ _ |- _ => inv Hq; [| l_nn] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hr end.
        match goal with He : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ He) as (vx&Hx&Hox) end.
        rewrite PTree.gss in Hx; inv Hx; l_cmp_r Hox; rewrite Hlt in *.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_all; inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end.
        match goal with Ht : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Ht; match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end end.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_all; inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end.
        match goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ => inv H4; match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end end.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_all; inv Hs; exact (conj Hfi Hv) end.
      * (* Case 3b: index >= 4 *)
        match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oge _ _ _) _ _) _) _ _ _ _ |- _ => inv Hq; [| l_nn] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hr end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
          destruct b; cbn iota in Hs; inv Hs;
          [match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end;
           match goal with Hb : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ Hb) as (vy&Hy&Hoy) end;
           rewrite PTree.gss in Hy; inv Hy; l_cmp_r Hoy; rewrite Hge in *;
           match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Val.of_bool Archi.ptr64 Int.eq Int.zero] in Hc; inv Hc end |
           match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end] end;
        l_if_all;
        match goal with Ht : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Ht; match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end end;
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end;
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_all; inv Hs end;
        match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end;
        match goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ => inv H4; match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end end;
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l_bv_r Hb end;
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_all; inv Hs; exact (conj Hfi Hv) end.
      * (* Cases 4..5: 0 <= index < 4 *)
        match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oge _ _ _) _ _) _) _ _ _ _ |- _ => inv Hq; [| l_nn] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hr end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then Sset LU._t'3 (Ecast _ _) else Sset LU._t'3 _) _ _ _ _ |- _ =>
          destruct bb; cbn iota in Hs; inv Hs end;
        [match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end;
         match goal with Hb : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ Hb) as (vy&Hy&Hoy) end;
         rewrite PTree.gss in Hy; inv Hy; l_cmp_r Hoy;
         match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
           cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64] in Hc;
           unfold Val.of_bool in Hc; destruct (Int.lt (Int.sub ft (Int.repr 27)) (Int.repr 4)); cbn [Int.eq Int.one Int.zero] in Hc; inv Hc end
        | match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end].
        all: l_if_all; match goal with Ht : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Ht end.
        all: match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
        all: match goal with Hb : Cop.bool_val (Vint _) _ _ = Some _ |- _ => l_bv_r Hb end.
        all: l_if_all.
        2,3: (match goal with Hs' : exec_stmt _ _ _ _ _ (Sset LU._t'4 _) _ _ _ _ |- _ => inv Hs' end;
              match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end;
              match goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ => inv H4 end;
              match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end;
              match goal with Hb : Cop.bool_val (Vint _) _ _ = Some _ |- _ => l_bv_r Hb end;
              l_if_all; match goal with Hs2 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs2; exact (conj Hfi Hv) end).
        match goal with H46 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'46 _) _) _ _ _ _ |- _ =>
          destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H46) as (va0&?&Hea&H47&_) end.
        eapply lu_ev_gld in Hea; [| exact Sca | reflexivity]; rewrite Har in Hea; inv Hea.
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H47) as (viw&?&Heiw&Ht4&_);
        eapply l_ld_pf in Heiw; [| exact Haco | exact Hasu | exact Hfiw | reflexivity | rewrite PTree.gss; reflexivity].
        destruct Hrest3 as [Hiw0 | (b_iw&o_iw&Hiwp&Hwid)].
        -- (* Case 4: instantWarps = NULL *)
           rewrite Hiw0 in Heiw; inv Heiw; inv Ht4.
           match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end.
           match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_t_ne_null _ _ _ _ _ _ Hn) as (vp&Hp&Hz&_) end.
           rewrite PTree.gss in Hp; inv Hp.
           match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => rewrite (Hz eq_refl) in Hc; cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64 Int.eq Int.zero] in Hc; inv Hc end.
           match goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ => inv H4 end.
           match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
           match goal with Hb : Cop.bool_val (Vint _) _ _ = Some _ |- _ => l_bv_r Hb end.
           l_if_all; match goal with Hs2 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs2; exact (conj Hfi Hv) end.
        -- (* Case 5: warp->id = 0 *)
           rewrite Hiwp in Heiw; inv Heiw; inv Ht4.
           match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| inv H] end.
           match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_t_ne_null _ _ _ _ _ _ Hn) as (vp&Hp&_&Hnz) end.
           rewrite PTree.gss in Hp; inv Hp.
           match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
             specialize (Hnz (ex_intro _ b_iw (ex_intro _ o_iw eq_refl)));
             rewrite Hnz in Hc; cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64 Int.eq Int.one Int.zero] in Hc; inv Hc end.
           match goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ => inv H4 end.
           match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
           match goal with Hb : Cop.bool_val (Vint _) _ _ = Some _ |- _ => l_bv_r Hb end.
           match goal with Hw : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hw; inv Hw end.
           2: (exfalso;
               match goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'44 _) _) _ _ _ _ |- _ => inv Hm end;
               repeat match goal with
               | Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'45 _) _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv Hs
               | Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv Ht
               end; congruence).
           match goal with H44 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'44 _) _) _ _ _ _ |- _ =>
             destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H44) as (va1&?&Hea1&H45&_) end.
           eapply lu_ev_gld in Hea1; [| exact Sca | reflexivity]; rewrite Har in Hea1; inv Hea1.
           destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H45) as (viw1&?&Heiw1&Hws&_);
           eapply l_ld_pf in Heiw1; [| exact Haco | exact Hasu | exact Hfiw | reflexivity | rewrite PTree.gss; reflexivity];
           rewrite Hiwp in Heiw1; inv Heiw1; inv Hws.
           match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
             destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Ha) as (va_p&va_i&Hvp&Hvi&Hao);
             apply cl_eval_temp_inv in Hvp; rewrite PTree.gss in Hvp; inv Hvp;
             apply cl_eval_temp_inv in Hvi;
             do 6 (rewrite PTree.gso in Hvi; [| vm_compute; discriminate]);
             rewrite PTree.gss in Hvi; inv Hvi end.
           unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_int, Cop.classify_add, typeconv, remove_attributes, change_attributes in Hao;
           cbn [typeof tptr tint noattr Archi.ptr64 ptrofs_of_int] in Hao; cbn iota in Hao;
           cbn [sizeof] in Hao; rewrite Hico in Hao.
           assert (Hsz8 : co_sizeof ico = 8) by
             (destruct (l_sz_ok LU.prog lp LU._InstantWarp 8 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (ico'&Hico'&Hz);
              rewrite Hico in Hico'; inv Hico'; exact Hz).
           rewrite Hsz8 in Hao; inv Hao.
           match goal with Hid : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ _ |- _ =>
             destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hid) as (vid&?&Heid&Hlast&_) end.
           eapply l_ld_pf in Heid; [| exact Hico | exact Hisu | exact Hfid | reflexivity | rewrite PTree.gss; reflexivity].
           rewrite Ptrofs.add_zero, Hwid in Heid; inv Heid; inv Hlast.
           match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ He) as (vx&Hx&Hox) end.
           rewrite PTree.gss in Hx; inv Hx; l_cmp_r Hox.
           match goal with Hb : Cop.bool_val (Val.of_bool _) _ _ = Some _ |- _ => l_if_r Hb; l_bv_r Hb end.
           match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l_if_r Hs; inv Hs; exact (conj Hfi Hv) end.
Qed.
