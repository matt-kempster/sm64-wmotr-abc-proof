(* ======================================================================= *)
(* OpTopUpdObjFull70J.v -- Store preservation, `sqrtf` purity, and Clight  *)
(* field/next helpers for `detect_object_collisions` (Target 2b).          *)
(* ZERO `Admitted`, ZERO custom axioms, <= 250 lines.                      *)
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
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC
  OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C OpTopUpdObjFull70E
  OpTopUpdObjFull70G.
Local Open Scope Z_scope.

(* 1. Store Preservation of `doc_mem_wf` and `doc_pool_safe_post` *)

Lemma doc_store_preserves_post : forall b_pool b_ola omobj ch m b o delta v m',
  doc_mem_wf b_pool b_ola omobj m ->
  doc_aligned_obj b_pool omobj b o ->
  ((112 <= delta /\ delta + size_chunk ch <= 160) \/ (400 <= delta /\ delta + size_chunk ch <= 404)) ->
  Mem.store ch m b (Ptrofs.unsigned o + delta) v = Some m' ->
  (forall o' nc, (Ptrofs.unsigned o' - omobj) mod 608 = 0 -> Ptrofs.unsigned o' + 608 <= Ptrofs.modulus ->
     Mem.load Mint16signed m' b_pool (Ptrofs.unsigned o' + 118) = Some (Vint nc) -> 0 <= Int.signed nc) ->
  doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros b_pool b_ola omobj ch m b o delta v m' (Hvp & Hne & Hol & Hnc) (-> & Hmod & _) Hrng Hst Hnc'.
  assert (Hmod_d : (Ptrofs.unsigned o + delta - omobj) mod 608 = delta).
  { replace (Ptrofs.unsigned o + delta - omobj) with ((Ptrofs.unsigned o - omobj) + delta) by lia.
    rewrite Z.add_mod by lia; rewrite Hmod, Z.add_0_l.
    rewrite (Z.mod_small delta) by (pose proof (size_chunk_pos ch); lia).
    rewrite Z.mod_small by (pose proof (size_chunk_pos ch); lia); reflexivity. }
  pose proof (doc_store_preserves_safe b_pool omobj ch m b_pool (Ptrofs.unsigned o + delta) v m' delta Hst eq_refl Hmod_d Hrng) as Hu.
  assert (Hvp' : Mem.valid_block m' b_pool) by (eapply Mem.store_valid_block_1; eassumption).
  split; [exact Hvp' | split; [exact Hu | split]].
  - split; [exact Hvp' | split; [exact Hne | split]].
    + intros i Hi; destruct (Hol i Hi) as (bx & ox & Ll & Hch).
      exists bx, ox; split; [exact (doc_safe_ola_load _ _ _ _ _ _ _ _ Hne Hu Ll) | exact (doc_chain_unchanged _ _ _ _ _ _ _ Hu Hch)].
    + intros o' Hm' Hr' nc Lnc; exact (Hnc' o' nc Hm' Hr' Lnc).
  - intros ist List; eapply Mem.load_unchanged_on; [exact Hu | | exact List].
    intros i Hi; replace i with (omobj + 308 + (i - (omobj + 308))) by lia.
    apply doc_safe_istat; change (size_chunk Mint32) with 4 in Hi; lia.
Qed.

Lemma doc_store_non118_post : forall b_pool b_ola omobj ch m b o delta v m',
  doc_mem_wf b_pool b_ola omobj m ->
  doc_aligned_obj b_pool omobj b o ->
  ((112 <= delta /\ delta + size_chunk ch <= 118) \/ (120 <= delta /\ delta + size_chunk ch <= 160) \/
   (400 <= delta /\ delta + size_chunk ch <= 404)) ->
  Mem.store ch m b (Ptrofs.unsigned o + delta) v = Some m' ->
  doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros b_pool b_ola omobj ch m b o delta v m' Hwf Hal Hrng Hst.
  eapply doc_store_preserves_post with (ch := ch) (delta := delta); [exact Hwf | exact Hal | destruct Hrng as [? | [? | ?]]; [left | left | right]; lia | exact Hst |].
  destruct Hal as (-> & Hmod & _); destruct Hwf as (_ & _ & _ & Hnc).
  intros o' nc Hmod' Hr' Lnc.
  assert (Lold : Mem.load Mint16signed m b_pool (Ptrofs.unsigned o' + 118) = Some (Vint nc)).
  { rewrite <- (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Lnc |].
    right; change (size_chunk Mint16signed) with 2.
    assert (Hd1 : (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118)) mod 608 = (delta - 118) mod 608).
    { replace (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118))
        with ((Ptrofs.unsigned o - omobj) - (Ptrofs.unsigned o' - omobj) + (delta - 118)) by lia.
      rewrite Z.add_mod by lia; rewrite Zminus_mod by lia; rewrite Hmod, Hmod'; rewrite Z.sub_diag, Z.mod_0_l, Z.add_0_l, Z.mod_mod by lia; reflexivity. }
    pose proof (size_chunk_pos ch) as Hsp.
    destruct (Z_le_gt_dec (Ptrofs.unsigned o + delta + size_chunk ch) (Ptrofs.unsigned o' + 118)); [right; lia |].
    destruct (Z_le_gt_dec (Ptrofs.unsigned o' + 120) (Ptrofs.unsigned o + delta)); [left; lia |].
    exfalso.
    assert (Hrng_z : -118 <= Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118) < 2) by lia.
    destruct Hrng as [[H1 H2] | [[H1 H2] | [H1 H2]]];
    [ assert (Hm0 : (delta - 118) mod 608 = 608 + (delta - 118)) by (rewrite <- (Z.mod_add (delta - 118) 1 608) by lia; rewrite Z.mod_small by lia; lia)
    | assert (Hm0 : (delta - 118) mod 608 = delta - 118) by (rewrite Z.mod_small by lia; reflexivity)
    | assert (Hm0 : (delta - 118) mod 608 = delta - 118) by (rewrite Z.mod_small by lia; reflexivity) ];
    assert (Hbad : (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118)) mod 608 =
                   (if Z_lt_dec (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118)) 0 then 608 else 0) +
                   (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118)))
      by (destruct Z_lt_dec; [rewrite <- (Z.mod_add _ 1 608) by lia; rewrite Z.mod_small by lia; lia | rewrite Z.mod_small by lia; lia]);
    destruct (Z_lt_dec (Ptrofs.unsigned o + delta - (Ptrofs.unsigned o' + 118)) 0) in Hbad; lia. }
  exact (Hnc o' Hmod' Hr' nc Lold).
Qed.

Lemma doc_store_118_nonneg_post : forall b_pool b_ola omobj m b o nc m',
  doc_mem_wf b_pool b_ola omobj m ->
  doc_aligned_obj b_pool omobj b o ->
  0 <= Int.signed (Int.sign_ext 16 nc) ->
  Mem.store Mint16signed m b (Ptrofs.unsigned o + 118) (Vint nc) = Some m' ->
  doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros b_pool b_ola omobj m b o nc m' Hwf Hal Hnn Hst.
  eapply doc_store_preserves_post with (ch := Mint16signed) (delta := 118); [exact Hwf | exact Hal | left; change (size_chunk Mint16signed) with 2; lia | exact Hst |].
  destruct Hal as (-> & Hmod & _); destruct Hwf as (_ & _ & _ & Hnc).
  intros o' nc' Hmod' Hr' Lnc.
  destruct (Z.eq_dec (Ptrofs.unsigned o') (Ptrofs.unsigned o)) as [Eeq | Hne].
  - rewrite Eeq in Lnc; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Lnc; inv Lnc; exact Hnn.
  - assert (Hgap : Ptrofs.unsigned o + 120 <= Ptrofs.unsigned o' + 118 \/ Ptrofs.unsigned o' + 120 <= Ptrofs.unsigned o + 118).
    { assert (Hd : (Ptrofs.unsigned o' - Ptrofs.unsigned o) mod 608 = 0).
      { replace (Ptrofs.unsigned o' - Ptrofs.unsigned o) with ((Ptrofs.unsigned o' - omobj) - (Ptrofs.unsigned o - omobj)) by lia.
        rewrite Zminus_mod by lia; rewrite Hmod', Hmod; reflexivity. }
      apply Z.mod_divide in Hd as [q Hq]; [| lia].
      assert (q <> 0) by (intro E; subst q; lia); lia. }
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Lnc; [| right; change (size_chunk Mint16signed) with 2; lia].
    exact (Hnc o' Hmod' Hr' nc' Lnc).
Qed.

(* 2. `detect_object_collisions` `sqrtf` Purity *)

Lemma doc_resolve_sqrtf : forall lp b_save bm b_pool,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  exists b sq_ef,
    Genv.find_symbol (globalenv lp) object_collision._sqrtf = Some b /\
    Genv.find_funct_ptr (globalenv lp) b = Some (External sq_ef (tfloat :: nil) tfloat cc_default) /\
    (forall m va t vr m', external_call sq_ef (globalenv lp) va m t vr m' -> t = E0 /\ m' = m).
Proof.
  intros lp b_save bm b_pool H70 (_ & _ & Hsq & _).
  pose proof (po70_LO_oc lp H70) as Loc.
  pose (sq_ef := EF_external "sqrtf"%string (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default)).
  destruct Loc as [Hlo_a _]. Local Transparent Linker_program Linker_def Linker_fundef.
  assert (Hd : (prog_defmap object_collision.prog) ! object_collision._sqrtf =
               Some (Gfun (External sq_ef (tfloat :: nil) tfloat cc_default))) by (vm_compute; reflexivity).
  destruct (prog_defmap_linkorder _ _ _ _ Hlo_a Hd) as (gd' & Hgd' & Hlo_g).
  destruct gd' as [[f_i | ef ta tr cc] |]; [| | inv Hlo_g].
  - exfalso; assert (Hno_sq : forallb (fun q => forallb (fun ig => match ig with (id, Gfun (Internal _)) => negb (Pos.eqb id object_collision._sqrtf) | _ => true end) (prog_defs q)) jrb_full_tus = true) by (vm_compute; reflexivity);
    rewrite forallb_forall in Hno_sq;
    destruct (link_chain_internal_origin _ _ _ _ _ H70 Hgd') as [Hmi | (q0 & Hq0 & Hdm0)];
    [ pose proof (Hno_sq mario.prog ltac:(unfold jrb_full_tus; apply in_or_app; left; left; reflexivity)) as Hm1; rewrite forallb_forall in Hm1; specialize (Hm1 _ (in_prog_defmap _ _ Hmi)); cbn in Hm1; discriminate
    | apply in_app_or in Hq0 as [Hc | Ht];
      [ pose proof (Hno_sq q0 ltac:(unfold jrb_full_tus; apply in_or_app; left; right; exact Hc)) as H1; rewrite forallb_forall in H1; specialize (H1 _ (in_prog_defmap _ _ Hdm0)); cbn in H1; discriminate
      | apply in_app_or in Ht as [Hng | [<- | []]];
        [ pose proof (Hno_sq q0 ltac:(unfold jrb_full_tus; apply in_or_app; right; exact Hng)) as H1; rewrite forallb_forall in H1; specialize (H1 _ (in_prog_defmap _ _ Hdm0)); cbn in H1; discriminate
        | pose proof (in_prog_defmap _ _ Hdm0) as Hl; assert (Hl0 : forallb (fun ig => match ig with (_, Gfun (Internal _)) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_compute; reflexivity);
          rewrite forallb_forall in Hl0; specialize (Hl0 _ Hl); discriminate ] ] ].
  - inv Hlo_g; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end;
    destruct (proj1 (Genv.find_def_symbol _ _ _) Hgd') as (b & Hs & Hd0);
    exists b, sq_ef; split; [exact Hs | split; [apply Genv.find_funct_ptr_iff; exact Hd0 |]].
    intros m va t vr m' Hec; destruct (Hsq _ _ _ _ _ _ Hec) as (-> & -> & _); auto.
Qed.

(* 3. Generic Clight Field/Next/Eval Helpers for `object_collision` *)

Lemma dj_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.

Lemma dj_obj_field_lval : forall (ge : genv) e le m tid b o co_obj fld fty d loc ofs bf,
  le ! tid = Some (Vptr b o) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) fld (co_members co_obj) = OK (d, Full) ->
  eval_lvalue ge e le m
    (Efield (Ederef (Etempvar tid (tptr (Tstruct object_list_processor._Object noattr)))
                    (Tstruct object_list_processor._Object noattr)) fld fty) loc ofs bf ->
  loc = b /\ ofs = Ptrofs.add o (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m tid b o co_obj fld fty d loc ofs bf Hle Cco Fld Hl.
  inv Hl; cbn [typeof] in *; try discriminate.
  match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  rewrite Cco in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Fld in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hd; match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end];
    rewrite Hle in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
  auto.
Qed.

Lemma dj_obj_next_load : forall (ge : genv) e le m tid b o co_obj co_node v,
  le ! tid = Some (Vptr b o) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  (genv_cenv ge) ! object_list_processor._ObjectNode = Some co_node ->
  field_offset (genv_cenv ge) object_collision._header (co_members co_obj) = OK (0, Full) ->
  field_offset (genv_cenv ge) object_collision._next (co_members co_node) = OK (96, Full) ->
  eval_expr ge e le m
    (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct object_list_processor._Object noattr)))
                            (Tstruct object_list_processor._Object noattr))
                    object_collision._header (Tstruct object_list_processor._ObjectNode noattr))
            object_collision._next (tptr (Tstruct object_list_processor._ObjectNode noattr))) v ->
  Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 96))) = Some v.
Proof.
  intros ge e le m tid b o co_obj co_node v Hle Cco Cnd Fhdr Fnxt He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
    inv Hl; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Cnd in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Fnxt in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end.
  match goal with Hc : By_value Mptr = By_value _ |- _ => inv Hc end.
  inv H4.
  inv H0; cbn [typeof access_mode] in *; try discriminate;
    pose proof (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hle Cco Fhdr H) as (Hb & Hof & Hbf);
    try discriminate Hbf;
    subst; unfold Mem.loadv in H1; replace (Ptrofs.add o (Ptrofs.repr 0)) with o in H1 by (symmetry; apply Ptrofs.add_zero); exact H1.
Qed.

Lemma dj_ptr_add_96_ok : forall m b o v,
  Ptrofs.unsigned o + 608 <= Ptrofs.modulus ->
  Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 96))) = Some v ->
  Mem.load Mptr m b (Ptrofs.unsigned o + 96) = Some v.
Proof.
  intros m b o v Ho Hl; pose proof (Ptrofs.unsigned_range o) as Hr.
  assert (Hm : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 96) in Hl by lia.
  rewrite Ptrofs.unsigned_repr in Hl by lia; exact Hl.
Qed.

Lemma dj_ptr_add_d_ok : forall ch m b o d v,
  Ptrofs.unsigned o + 608 <= Ptrofs.modulus -> 0 <= d < 608 ->
  Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) v =
  Mem.store ch m b (Ptrofs.unsigned o + d) v.
Proof.
  intros ch m b o d v Ho Hd; pose proof (Ptrofs.unsigned_range o) as Hr.
  assert (Hm : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia.
  rewrite Ptrofs.unsigned_repr by lia; reflexivity.
Qed.
