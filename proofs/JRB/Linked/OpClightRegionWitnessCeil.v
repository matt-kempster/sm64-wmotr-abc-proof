(* ======================================================================= *)
(*  OpClightRegionWitnessCeil.v                                            *)
(*                                                                         *)
(*  Concrete 1-node `tunnel_tri_113` `SC.f_find_ceil` hit lemma for        *)
(*  per-constructor constructive non-vacuity Witness `#4`                  *)
(*  (`crs_tunnel_water_seal`).                                             *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_collision.
From SM64.Proofs.Linked Require
  JRBLinkCore OpSurfaceCollision OpFindFloorCeilFull OpRegionPartition
  OpClightStepHelpers OpClightRegionWitnessSC.
Import OpClightRegionWitnessSC.

Local Open Scope Z_scope.

Module SC  := SM64.Generated.surface_collision.
Module OSC := OpSurfaceCollision.
Module OFC := OpFindFloorCeilFull.
Module ORP := OpRegionPartition.
Module CSH := OpClightStepHelpers.

(** Exact concrete `struct Surface` layout for `JRBSeamProof.tunnel_tri_113`
    (`v1 = (4842, -3900, -590)`, `v2 = (5457, -2401, -2665)`,
     `v3 = (5457, -3900, -590)`, `type = 0`, `lowerY = -3900`, `upperY = -2401`,
     `normal = (0, -1, 0)`, `originOffset = -3900.0f`). *)
Definition tunnel113_surf_in_mem (m : mem) (b_s : block) : Prop :=
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 0))  = Some (Vint (Int.repr 0)) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 6))  = Some (Vint (Int.repr (-3900))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 8))  = Some (Vint (Int.repr (-2401))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 10)) = Some (Vint (Int.repr 4842)) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 14)) = Some (Vint (Int.repr (-590))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 16)) = Some (Vint (Int.repr 5457)) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 20)) = Some (Vint (Int.repr (-2665))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 22)) = Some (Vint (Int.repr 5457)) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 26)) = Some (Vint (Int.repr (-590))) /\
  Mem.loadv Mfloat32     m (Vptr b_s (Ptrofs.repr 28)) = Some (Vsingle (OSC.f32_z 0)) /\
  Mem.loadv Mfloat32     m (Vptr b_s (Ptrofs.repr 32)) = Some (Vsingle (OSC.f32_z (-1))) /\
  Mem.loadv Mfloat32     m (Vptr b_s (Ptrofs.repr 36)) = Some (Vsingle (OSC.f32_z 0)) /\
  Mem.loadv Mfloat32     m (Vptr b_s (Ptrofs.repr 40)) = Some (Vsingle (OSC.f32_z (-3900))).

Lemma tunnel113_surf_in_mem_unch :
  forall (P : block -> Z -> Prop) m1 m2 b_s,
    Mem.unchanged_on P m1 m2 ->
    (forall o, P b_s o) ->
    tunnel113_surf_in_mem m1 b_s ->
    tunnel113_surf_in_mem m2 b_s.
Proof.
  intros P m1 m2 b_s Hu HP (L0 & L6 & L8 & L10 & L14 & L16 & L20 & L22 & L26 & L28 & L32 & L36 & L40).
  unfold tunnel113_surf_in_mem; repeat (match goal with |- _ /\ _ => split end);
    (eapply OFC.unchanged_on_loadv; [exact Hu | intros; apply HP | assumption]).
Qed.

Local Lemma fo_surf_extra_chk :
  OSC.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._type 0 = true /\
  OSC.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex1 10 = true /\
  OSC.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex2 16 = true /\
  OSC.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex3 22 = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

Local Lemma eval_surf_s16_arr :
  forall ge e le m b_s fld f_ofs idx v,
    OSC.cenv_has_sc ge ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    (fld = SC._vertex1 /\ f_ofs = 10 \/
     fld = SC._vertex2 /\ f_ofs = 16 \/
     fld = SC._vertex3 /\ f_ofs = 22) ->
    (idx = 0 \/ idx = 2) ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd
                 (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr)))
                                 (Tstruct SC._Surface noattr))
                         fld (tarray tshort 3))
                 (Econst_int (Int.repr idx) tint) (tptr tshort)) tshort) v ->
    Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr (f_ofs + 2 * idx))) = Some v.
Proof.
  intros ge e le m b_s fld f_ofs idx v HC Hsurf Hfld Hidx Hev.
  destruct fo_surf_extra_chk as (_ & Hv1 & Hv2 & Hv3).
  inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ fld _) _ |- _ =>
    inv He1; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ => inv Hl; [| cbn in *; discriminate] end end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._surf _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hsurf in *; match goal with E : Some (Vptr _ _) = Some _ |- _ => inv E end end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  cbn [typeof] in *.
  match goal with Ht : Tstruct SC._Surface noattr = Tstruct _ _ |- _ => inv Ht end.
  match goal with Hc : (genv_cenv ge) ! SC._Surface = Some _, Hfo : field_offset _ fld _ = OK _ |- _ =>
    destruct Hfld as [[-> ->] | [[-> ->] | [-> ->]]];
    [ rewrite (OSC.fo_chk_env_ge _ ge _ _ _ HC Hv1 _ Hc) in Hfo
    | rewrite (OSC.fo_chk_env_ge _ ge _ _ _ HC Hv2 _ Hc) in Hfo
    | rewrite (OSC.fo_chk_env_ge _ ge _ _ _ HC Hv3 _ Hc) in Hfo ];
    inv Hfo; clear Hv1 Hv2 Hv3 end.
  all: match goal with Hd1 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd1; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end;
    match goal with Hd2 : deref_loc (tarray _ _) _ _ _ _ _ |- _ => inv Hd2; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end;
    match goal with Hs : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.classify_add Cop.sem_add_ptr_int sizeof tshort] in Hs;
      change Archi.ptr64 with false in Hs; cbn in Hs; inv Hs end;
    match goal with Hd3 : deref_loc tshort _ _ _ _ _ |- _ =>
      inv Hd3; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
      match goal with Hm : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Hm; inv Hm end end;
    match goal with Hi : _ = 0 \/ _ = 2 |- _ => destruct Hi as [-> | ->] end;
    match goal with Hld : Mem.loadv Mint16signed _ (Vptr _ ?ofs) = Some _ |- Mem.loadv Mint16signed _ (Vptr _ ?tgt) = Some _ =>
      replace tgt with ofs by (vm_compute; reflexivity); exact Hld end.
Qed.

Local Lemma eval_surf_type_s16 :
  forall ge e le m b_s v,
    OSC.cenv_has_sc ge ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr)))
                      (Tstruct SC._Surface noattr))
              SC._type tshort) v ->
    Mem.loadv Mint16signed m (Vptr b_s Ptrofs.zero) = Some v.
Proof.
  intros ge e le m b_s v HC Hsurf Hev.
  destruct fo_surf_extra_chk as (Hty_chk & _).
  inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._type _) _ _ _ |- _ => inv Hl; [| cbn in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._surf _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hsurf in *; match goal with E : Some (Vptr _ _) = Some _ |- _ => inv E end end.
  cbn [typeof] in *.
  match goal with Ht : Tstruct SC._Surface noattr = Tstruct _ _ |- _ => inv Ht end.
  match goal with Hc : (genv_cenv ge) ! SC._Surface = Some _, Hfo : field_offset _ SC._type _ = OK _ |- _ =>
    rewrite (OSC.fo_chk_env_ge _ ge _ _ _ HC Hty_chk _ Hc) in Hfo; inv Hfo; clear Hty_chk end.
  match goal with Hd1 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd1; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end.
  match goal with Hd2 : deref_loc tshort _ _ _ _ _ |- _ =>
    inv Hd2; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
    match goal with Hm : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Hm; inv Hm end end.
  match goal with Hld : Mem.loadv Mint16signed m _ = Some v |- _ => rewrite Ptrofs.add_zero_l in Hld; exact Hld end.
Qed.

(** Concrete 1-node `SC.f_find_ceil_from_list` hit on `tunnel_tri_113` at
    `(x = 5400, y = -10920, z = -685)`: ALWAYS hits `b_s_c` and writes
    `f32_z (-3900)` into `*b_ph`! *)
Local Ltac cnv_some :=
  repeat match goal with
  | H : Some _ = Some ?x |- _ => is_var x; inv H
  | H : Some ?x = Some _ |- _ => is_var x; inv H
  end.

Lemma op_find_ceil_from_list_single_tunnel113_hits :
  forall ge m b_sn b_s b_cam b_ph t m' vres,
    OSC.cenv_has_sc ge ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    tunnel113_surf_in_mem m b_s ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
      [Vptr b_sn Ptrofs.zero; Vint (Int.repr 5400); Vint (Int.repr (-10920));
       Vint (Int.repr (-685)); Vptr b_ph Ptrofs.zero] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_ph Ptrofs.zero) = Some (Vsingle (OSC.f32_z (-3900))) /\
    vres = Vptr b_s Ptrofs.zero.
Proof.
  intros ge m b_sn b_s b_cam b_ph t m' vres HC Hscam Lcam Lnx Lsf Hsurf Hfun.
  destruct Hsurf as (Lt & Lly & Luy & Lx1 & Lz1 & Lx2 & Lz2 & Lx3 & Lz3 & Lnx_s & Lny_s & Lnz_s & Loo_s).
  inv Hfun; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_ceil_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps SC.f_find_ceil_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body SC.f_find_ceil_from_list] in Hx end.
  (* ceil = NULL (twice) *)
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._ceil _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._ceil _) _ _ _ _ |- _ => inv Hs; cnv_eexpr end;
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hc; inv Hc end).
  (* while (surfaceNode != NULL) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Swhile _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso;
      match goal with Hlp : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        change (Swhile _ _) with OSC.fcl_loop in Hlp;
        destruct (OSC.fcl_loop_inv ge _ _ _ (Vptr b_sn Ptrofs.zero) (Vint (Int.repr 5400)) (Vint (Int.repr (-10920))) (Vint (Int.repr (-685))) (Vptr b_ph Ptrofs.zero) _ _ _ _ HC Hlp)
          as [Ho _]; [exists (Vptr b_sn Ptrofs.zero); repeat split; try (intros s Hs; exact Hs);
                      repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity
                     | rewrite Ho in *; contradiction] end] end.
  (* First iteration MUST break on `b_s`! *)
  match goal with Hlp : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ Out_normal |- _ => inv Hlp end.
  - (* Case 1: loop body broke on iteration 1 *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ Sskip Sbreak) _) _ _ _ _ |- _ => inv Hsq end;
      [| exfalso; lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
           inv Hi; destruct b; [match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end |];
           cnv_eexpr; repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
           lazymatch goal with E : Some (Vptr _ _) = Some _ |- _ => inv E end;
           lazymatch goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hc; inv Hc end;
           lazymatch goal with Hb : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _, Hbv : Cop.bool_val _ _ _ = Some false |- _ =>
             cbn [typeof] in Hb, Hbv;
             unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.cmp_ptr, Val.cmpu, Val.cmpu_bool, Val.of_optbool in Hb;
             cbn in Hb; change Archi.ptr64 with false in Hb; cbn in Hb;
             replace (Int.eq (Int.repr 0) Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb;
             match type of Hb with
             | option_map _ (if ?c then Some _ else None) = Some _ => destruct c; cbn in Hb; [inv Hb | discriminate Hb]
             end;
             unfold Cop.bool_val, Cop.classify_bool in Hbv; cbn in Hbv;
             replace (Int.eq Int.one Int.zero) with false in Hbv by (vm_compute; reflexivity); cbn in Hbv; discriminate Hbv end end ].
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; destruct b; [match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end | match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbr end] end.
    (* Pop `surf = b_s` and `surfaceNode = NULL` *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surf _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surf _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      eapply OSC.eval_sn_field in He;
        [| exact HC | intros co Hc; exact (proj2 (OSC.sn_offsets_ge ge co HC Hc)) | reflexivity
         | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
      destruct He as (bn & on & Ebn & Hld_s); inv Ebn;
      change Mptr with Mint32 in Lsf; unfold OSC.SN_SURF in Hld_s; rewrite Ptrofs.add_zero_l in Hld_s; rewrite Lsf in Hld_s; inv Hld_s end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surfaceNode _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceNode _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      eapply OSC.eval_sn_field in He;
        [| exact HC | intros co Hc; exact (proj1 (OSC.sn_offsets_ge ge co HC Hc)) | reflexivity
         | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
      destruct He as (bn2 & on2 & Ebn & Hld_n); inv Ebn;
      change Mptr with Mint32 in Lnx; unfold OSC.SN_NEXT in Hld_n; rewrite Ptrofs.add_zero_l in Hld_n; rewrite Lnx in Hld_n; inv Hld_n end.
    (* Apply `OSC.exec_fcl_suffix` via `OSC.exec_split_seq`! Since iteration broke (`Out_break`), it MUST have hit `b_s`! *)
    lazymatch goal with Hrem : exec_stmt _ _ _ _ _ ?s_rem _ _ _ ?ob, Hob : out_break_or_return ?ob _ |- _ =>
      change s_rem with OSC.fcl_after_pop in Hrem;
      destruct (OSC.exec_split_seq _ _ _ _ OSC.fcl_after_pop OSC.fcl_prefix OSC.fcl_suffix _ _ _ _
                  (surjective_pairing _) Hrem)
        as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)];
      [ destruct (OSC.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref OSC.fcl_prefix_is_filter)
          as (-> & -> & _ & Hkeep);
        match type of Lsf with Mem.loadv _ ?m_c (Vptr ?b_sn_c _) = Some (Vptr ?b_s_c _) =>
          assert (Hon_s : OSC.on_list m_c (Vptr b_sn_c Ptrofs.zero) (Vptr b_s_c Ptrofs.zero))
            by (eapply OSC.ol_here; change Mptr with Mint32 in Lsf; unfold OSC.SN_SURF; rewrite Ptrofs.add_zero_l; exact Lsf) end;
        eapply OSC.exec_fcl_suffix in Hsuf;
          [| exact HC | exact Hon_s
           | rewrite Hkeep by reflexivity; rewrite PTree.gso by cnv_id_neq; rewrite PTree.gss; reflexivity
           | rewrite Hkeep by reflexivity; repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
           | rewrite Hkeep by reflexivity; repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
           | rewrite Hkeep by reflexivity; repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
           | rewrite Hkeep by reflexivity; repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
           | rewrite Hkeep by reflexivity; repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity ];
        destruct Hsuf as [(-> & _) | (-> & -> & Hcl_res & Hhit)];
          [ inv Hob
          | inv Hob;
            destruct Hhit as (bs & os & X & Z & nx & ny & nz & oo & h &
              Ebs & _ & HX & HZ & Hnx & Hny & Hnz & Hoo & _ & -> & _ & Hst);
            inv Ebs; inv HX; inv HZ;
            rewrite Ptrofs.add_zero_l in Hnx, Hny, Hnz, Hoo;
            rewrite Lnx_s in Hnx; inv Hnx; rewrite Lny_s in Hny; inv Hny;
            rewrite Lnz_s in Hnz; inv Hnz; rewrite Loo_s in Hoo; inv Hoo;
            assert (Hh_eq : OSC.surface_plane_h_f32 (Int.repr 5400) (Int.repr (-685))
                              (OSC.f32_z 0) (OSC.f32_z (-1)) (OSC.f32_z 0) (OSC.f32_z (-3900)) = OSC.f32_z (-3900))
              by (rewrite <- (Float32.of_to_bits (OSC.surface_plane_h_f32 _ _ _ _ _ _)), <- (Float32.of_to_bits (OSC.f32_z (-3900))); f_equal; vm_compute; reflexivity);
            rewrite Hh_eq in Hst;
            match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; cnv_eexpr end;
            rewrite Hcl_res in *; match goal with E : Some (Vptr _ _) = Some _ |- _ => inv E end;
            match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => cbn in Hfl; inv Hfl end;
            match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
              cbn [outcome_result_value fn_return SC.f_find_ceil_from_list] in Ho;
              destruct Ho as [_ Hc2]; apply OSC.cast_ptr_same in Hc2; subst vres end;
            cbn [Mem.storev Mem.loadv] in *;
            repeat (rewrite E0_left in * || rewrite E0_right in *);
            repeat (match goal with |- _ /\ _ => split end);
            [ reflexivity
            | eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hne; exact (Hne eq_refl)]
            | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); reflexivity
            | reflexivity ] ]
      | destruct (OSC.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref OSC.fcl_prefix_is_filter)
          as (-> & -> & [-> | ->] & _); [congruence | inv Hob] ] end.
  - (* Case 2: Sskip cannot break or return *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _, Ho : out_break_or_return _ _ |- _ => inv Hsk; inv Ho end.
  - (* Case 3: loop body returned `Out_normal` or `Out_continue` -> IMPOSSIBLE on `tunnel_tri_113` at `(5400, -10920, -685)`! *)
    exfalso.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ Sskip Sbreak) _) _ _ _ _ |- _ => inv Hsq end;
      [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _, Hc : out_normal_or_continue _ |- _ =>
           inv Hi; destruct b; [match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end
                               | match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr; inv Hc end] end].
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hev : eval_expr _ _ _ _ (Ebinop One _ _ _) _, Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev Hbv; destruct bb end;
      [match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end
      | match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbr end] end.
    (* Pop `surf = b_s` and `surfaceNode = NULL` *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surf _) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surf _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      eapply OSC.eval_sn_field in He;
        [| exact HC | intros co Hc; exact (proj2 (OSC.sn_offsets_ge ge co HC Hc)) | reflexivity
         | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
      destruct He as (bn & on & Ebn & Hld_s); inv Ebn;
      change Mptr with Mint32 in Lsf; unfold OSC.SN_SURF in Hld_s; rewrite Ptrofs.add_zero_l in Hld_s; rewrite Lsf in Hld_s; inv Hld_s end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surfaceNode _) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceNode _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) _ |- _ => clear He end.
    (* Step through x1, z1, z2, x2, edge1, x3, z3, edge2, edge3, camera/type, nx, ny, nz, oo, ny==0, height, y-(height-(-78))>0 -> reaches Sbreak! *)
    Ltac step_vset id Hld HC :=
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset id _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset id _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ _ _) _ _) tshort) _ |- _ =>
        eapply eval_surf_s16_arr in He;
          [| exact HC
           | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
           | first [left; split; reflexivity | right; left; split; reflexivity | right; right; split; reflexivity]
           | first [left; reflexivity | right; reflexivity] ];
        cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hld in He; inv He end.
    Ltac kill_edge_gt :=
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Ogt _ _ _) Scontinue Sskip) _) _ _ _ _ |- _ =>
        inv Hsq;
        [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
            inv Hi; match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _, Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev Hbv; destruct bb end;
            [match goal with Hc : exec_stmt _ _ _ _ _ Scontinue _ _ _ Out_normal |- _ => inv Hc end
            | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end
        | lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            inv Hi; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
            [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end];
            cnv_eexpr;
            repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
              first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end);
            repeat (match goal with Hsb : Cop.sem_binary_operation _ _ (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
              cbn [typeof] in Hsb;
              unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_mul, Cop.sem_cmp, Cop.classify_sub, Cop.classify_binarith, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cast, Cop.classify_cmp, cast_int_int, Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue in Hsb;
              change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end);
            lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ =>
              cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv;
              vm_compute in Hbv; discriminate Hbv end end ] end.
    step_vset SC._x1 Lx1 HC.
    step_vset SC._z1 Lz1 HC.
    step_vset SC._z2 Lz2 HC.
    step_vset SC._x2 Lx2 HC.
    kill_edge_gt.
    step_vset SC._x3 Lx3 HC.
    step_vset SC._z3 Lz3 HC.
    kill_edge_gt.
    kill_edge_gt.
    (* gCheckingSurfaceCollisionsForCamera = 0 -> else branch -> type = 0 <> 114 -> Sskip *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'1 _) (Sifthenelse _ _ _)) _) _ _ _ _ |- _ => inv Hsq end.
    2:{ lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
          inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'1 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with He : eval_expr _ _ _ _ (Evar SC._gCheckingSurfaceCollisionsForCamera _) _ |- _ =>
          inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gCheckingSurfaceCollisionsForCamera _) _ _ _ |- _ =>
            inv Hl; [rewrite PTree.gempty in *; discriminate | rewrite Hscam in *; lazymatch goal with E : Some b_cam = Some _ |- _ => inv E end] end;
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cnv_kill_am; lazymatch goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end;
          rewrite Lcam in *; cnv_some end.
        lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hi; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end end.
        - cnv_eexpr;
          lazymatch goal with Hlk : (PTree.set SC._t'1 _ _) ! SC._t'1 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end.
          lazymatch goal with Hsb : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hsb;
            unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith, Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast, cast_int_int, Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue in Hsb;
            change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
          lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv; vm_compute in Hbv; discriminate Hbv end.
        - lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'2 _) (Sifthenelse _ Scontinue Sskip)) _ _ _ _ |- _ =>
            inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
          lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'2 _) _ _ _ _ |- _ => inv Hs end.
          lazymatch goal with He : eval_expr _ _ _ _ (Efield _ SC._type _) _ |- _ =>
            eapply eval_surf_type_s16 in He; [| exact HC | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
            change (Ptrofs.repr 0) with Ptrofs.zero in Lt; rewrite Lt in He; inv He end.
          lazymatch goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            inv Hi2; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
            [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end];
            cnv_eexpr;
            lazymatch goal with Hlk : (PTree.set SC._t'2 _ _) ! SC._t'2 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
            lazymatch goal with Hsb : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
              cbn [typeof] in Hsb;
              unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith, Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast, cast_int_int, Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue in Hsb;
              change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end;
            lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv; vm_compute in Hbv; discriminate Hbv end end. }
    (* Now step through nx, ny, nz, oo, ny == 0, height, y - (height - -78) > 0 -> reaches Sbreak! *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'1 _) _) _ _ _ Out_normal |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'1 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hev : eval_expr _ _ _ _ (Ebinop One _ _ _) _, Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev Hbv; destruct bb end;
      [ match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'3 _) _) _ _ _ Out_normal |- _ =>
          inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'3 _) _ _ _ _ |- _ => inv Hs end;
        match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
          inv Hi2; match goal with Hev2 : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _, Hbv2 : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev2 Hbv2; destruct bb end;
          [match goal with Hc : exec_stmt _ _ _ _ _ Scontinue _ _ _ Out_normal |- _ => inv Hc end
          | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end
      | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'2 _) _) _ _ _ Out_normal |- _ =>
          inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'2 _) _ _ _ _ |- _ => inv Hs end;
        match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
          inv Hi2; match goal with Hev2 : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _, Hbv2 : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev2 Hbv2; destruct bb end;
          [match goal with Hc : exec_stmt _ _ _ _ _ Scontinue _ _ _ Out_normal |- _ => inv Hc end
          | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end ] end.
    Ltac finish_ceil_body ge HC Lnx_s Lny_s Lnz_s Loo_s :=
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._nx _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._nx _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
        eapply OSC.eval_surf_normal_comp in He; [| exact HC | exact (OSC.fo_vec3f_x ge HC) | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
        destruct He as (? & ? & E1 & Hld); inv E1; rewrite Ptrofs.add_zero_l in Hld; cbn [Z.add] in Hld; rewrite Lnx_s in Hld; inv Hld end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._ny _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._ny _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._y tfloat) _ |- _ =>
        eapply OSC.eval_surf_normal_comp in He; [| exact HC | exact (OSC.fo_vec3f_y ge HC) | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
        destruct He as (? & ? & E1 & Hld); inv E1; rewrite Ptrofs.add_zero_l in Hld; cbn [Z.add Pos.add Pos.succ] in Hld; rewrite Lny_s in Hld; inv Hld end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._nz _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._nz _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
        eapply OSC.eval_surf_normal_comp in He; [| exact HC | exact (OSC.fo_vec3f_z ge HC) | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
        destruct He as (? & ? & E1 & Hld); inv E1; rewrite Ptrofs.add_zero_l in Hld; cbn [Z.add Pos.add Pos.succ] in Hld; rewrite Lnz_s in Hld; inv Hld end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._oo _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._oo _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield _ SC._originOffset tfloat) _ |- _ =>
        eapply OSC.eval_surf_oo in He; [| exact HC | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity];
        destruct He as (? & ? & E1 & Hld); inv E1; rewrite Ptrofs.add_zero_l in Hld; rewrite Loo_s in Hld; inv Hld end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) Scontinue Sskip) _) _ _ _ _ |- _ =>
        inv Hsq;
        [ lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
            inv Hi; match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _, Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev Hbv; destruct bb end;
            [match goal with Hc : exec_stmt _ _ _ _ _ Scontinue _ _ _ Out_normal |- _ => inv Hc end
            | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end
        | lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            inv Hi; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
            [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end];
            cnv_eexpr;
            lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._ny = Some _ |- _ =>
              repeat (rewrite PTree.gso in Hlk by cnv_id_neq); rewrite PTree.gss in Hlk; inv Hlk end;
            lazymatch goal with Hsb : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
              cbn [typeof] in Hsb;
              unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, Val.cmpfs, Val.cmpfs_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue, tfloat, tint in Hsb;
              cbv beta iota in Hsb;
              match type of Hsb with context [Float32.cmp Ceq ?a ?b] =>
                replace (Float32.cmp Ceq a b) with false in Hsb by (vm_compute; reflexivity) end;
              cbv beta iota in Hsb; inv Hsb end;
            lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv; vm_compute in Hbv; discriminate Hbv end end ] end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._height _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._height _) _ _ _ _ |- _ => inv Hs end;
      cnv_eexpr;
      repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
        first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end);
      repeat (match goal with
      | H : Cop.sem_binary_operation _ Omul (Vint _) _ (Vsingle _) _ _ = Some _ |- _ =>
          cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_mul, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
      | H : Cop.sem_binary_operation _ Omul (Vsingle _) _ (Vint _) _ _ = Some _ |- _ =>
          cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_mul, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
      | H : Cop.sem_binary_operation _ Oadd (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ =>
          cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
      | H : Cop.sem_binary_operation _ Odiv (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ =>
          cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_div, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
      | H : Cop.sem_unary_operation Oneg (Vsingle _) _ _ = Some _ |- _ =>
          cbn [typeof] in H; unfold Cop.sem_unary_operation, Cop.sem_neg, Cop.classify_neg, typeconv, tfloat, tint in H; cbv beta iota in H; inv H
      end);
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Ogt _ _ _) Scontinue Sskip) _) _ _ _ _ |- _ =>
        inv Hsq;
        [ lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
            inv Hi; match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _, Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => clear Hev Hbv; destruct bb end;
            [match goal with Hc : exec_stmt _ _ _ _ _ Scontinue _ _ _ Out_normal |- _ => inv Hc end
            | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end
        | lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            inv Hi; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
            [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end];
            cnv_eexpr;
            repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
              first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end);
            repeat (match goal with
            | H : Cop.sem_unary_operation Oneg (Vsingle _) _ _ = Some _ |- _ =>
                cbn [typeof] in H; unfold Cop.sem_unary_operation, Cop.sem_neg, Cop.classify_neg, typeconv, tfloat, tint in H; cbv beta iota in H; inv H
            | H : Cop.sem_binary_operation _ Osub (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ =>
                cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.classify_sub, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
            | H : Cop.sem_binary_operation _ Osub (Vint _) _ (Vsingle _) _ _ = Some _ |- _ =>
                cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.classify_sub, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, tfloat, tint in H; cbv beta iota in H; inv H
            | H : Cop.sem_binary_operation _ Ogt (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ =>
                cbn [typeof] in H; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, Val.cmpfs, Val.cmpfs_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue, tfloat, tint in H; cbv beta iota in H;
                match type of H with context [Float32.cmp Cgt ?a ?b] =>
                  replace (Float32.cmp Cgt a b) with false in H by (vm_compute; reflexivity) end;
                cbv beta iota in H; inv H
            end);
            lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv; vm_compute in Hbv; discriminate Hbv end end ] end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end;
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._ceil _) Sbreak) _ _ _ _ |- _ =>
        inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      lazymatch goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _, Hc : out_normal_or_continue _ |- _ => inv Hbr; inv Hc end.
    + finish_ceil_body ge HC Lnx_s Lny_s Lnz_s Loo_s.
    + finish_ceil_body ge HC Lnx_s Lny_s Lnz_s Loo_s.
Qed.

(** Full `SC.f_find_ceil` hit on `tunnel_tri_113` in cell `(13, 7)` (slot 1, offset 3008)
    at `(5400.0f, Float32.add (f32_z (-11000)) CSH.CKS_F32_80, -685.0f)`:
    ALWAYS returns `Vsingle (f32_z (-3900))`! *)
Lemma op_find_ceil_single_tunnel113_hits :
  forall lp m b_pc b_dyn b_stat b_cam b_sn b_s t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    OFC.globals_valid ge m ->
    Mem.valid_block m b_pc ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    b_pc <> b_dyn -> b_pc <> b_stat -> b_pc <> b_cam -> b_pc <> b_sn -> b_pc <> b_s ->
    Mem.valid_block m b_sn -> Mem.valid_block m b_s ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr 3008)) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr 3008)) = Some (Vptr b_sn Ptrofs.zero) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    tunnel113_surf_in_mem m b_s ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil)
      [Vsingle (OSC.f32_z 5400); Vsingle (Float32.add (OSC.f32_z (-11000)) CSH.CKS_F32_80);
       Vsingle (OSC.f32_z (-685)); Vptr b_pc Ptrofs.zero] t m' vres ->
    t = E0 /\ vres = Vsingle (OSC.f32_z (-3900)).
Proof.
  intros lp m b_pc b_dyn b_stat b_cam b_sn b_s t m' vres
    Hcore ge Hgv Hvb Hsdyn Hsstat Hscam Hpc_d Hpc_s Hpc_cam Hpc_sn Hpc_sf Hvb_sn Hvb_s
    Lcam Ldyn Lstat Lnx Lsf Hsurf Hfun.
  pose proof (ORP.linked_core_cenv_has_sc lp Hcore) as HC; fold ge in HC.
  destruct (JRBLinkCore.jrb_core_resolves_find_ceil_from_list lp Hcore) as (b_fcl & Hsfcl & Hffcl); fold ge in Hsfcl, Hffcl.
  assert (Hsx : OSC.f32_to_s16_Z (OSC.f32_z 5400) = Some 5400) by (vm_compute; reflexivity).
  assert (Hsy : OSC.f32_to_s16_Z (Float32.add (OSC.f32_z (-11000)) CSH.CKS_F32_80) = Some (-10920)) by (vm_compute; reflexivity).
  assert (Hsz : OSC.f32_to_s16_Z (OSC.f32_z (-685)) = Some (-685)) by (vm_compute; reflexivity).
  inv Hfun; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_ceil fn_vars] in Ha; inv Ha;
    match goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2;
      match goal with Ha3 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha3 end end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps SC.f_find_ceil fn_params] in Hb; inv Hb end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
    rename b1 into bH; rename b2 into bD; rename A1 into HA1; rename A2 into HA2; rename M2 into mB end.
  cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD) by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD) by (intro Heq; subst bD; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpc : bH <> b_pc) by (intro Heq; subst; exact (HnvH Hvb)).
  assert (HneDpc : bD <> b_pc) by (intro Heq; subst; exact (HnvD Hvb)).
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body SC.f_find_ceil] in Hx end.
  (* 1. height = 20000.0f; dynamicHeight = 20000.0f *)
  OSC.step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._height _) _) _ _ _ Out_normal |- _ => inv Ha; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *;
    [match goal with E : Some (bH, _) = Some (?l, _) |- _ => injection E as <- end
    | match goal with E : Some _ = None |- _ => discriminate E end] end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cnv_kill_am;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end end.
  OSC.step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ Out_normal |- _ => inv Ha; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gss in *;
    [match goal with E : Some (bD, _) = Some (?l, _) |- _ => injection E as <- end
    | match goal with E : Some _ = None |- _ => discriminate E end] end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cnv_kill_am;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end end.
  (* 2. x = 5400, y = -10920, z = -685 *)
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Ecast _ tshort)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ (Ecast _ tshort)) _ _ _ _ |- _ => inv Hs; cnv_eexpr end;
    repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end)).
  lazymatch goal with Hc1 : Cop.sem_cast (Vsingle (OSC.f32_z 5400)) _ tshort _ = Some ?v1, Hc2 : Cop.sem_cast ?v1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2; pose proof (OSC.sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as Ev1; rewrite Ev1 in Hc2; pose proof (OSC.sem_cast_s16_s16 5400 _ _ ltac:(clear; lia) Hc2) as Ev2; subst; clear Hc1 Hc2 end.
  lazymatch goal with Hc1 : Cop.sem_cast (Vsingle (Float32.add _ _)) _ tshort _ = Some ?v1, Hc2 : Cop.sem_cast ?v1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2; pose proof (OSC.sem_cast_f32_to_s16 _ _ _ _ Hsy Hc1) as Ev1; rewrite Ev1 in Hc2; pose proof (OSC.sem_cast_s16_s16 (-10920) _ _ ltac:(clear; lia) Hc2) as Ev2; subst; clear Hc1 Hc2 end.
  lazymatch goal with Hc1 : Cop.sem_cast (Vsingle (OSC.f32_z (-685))) _ tshort _ = Some ?v1, Hc2 : Cop.sem_cast ?v1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2; pose proof (OSC.sem_cast_f32_to_s16 _ _ _ _ Hsz Hc1) as Ev1; rewrite Ev1 in Hc2; pose proof (OSC.sem_cast_s16_s16 (-685) _ _ ltac:(clear; lia) Hc2) as Ev2; subst; clear Hc1 Hc2 end.
  (* 3. *pceil = NULL *)
  OSC.step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ => inv Ha; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; cnv_eexpr end.
  repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *.
  match goal with E : Some (Vptr ?b0 ?o0) = Some (Vptr ?l ?o) |- _ => injection E as <- <- end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0, Hc2 : Cop.sem_cast ?v0 _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1; cbn [typeof] in Hc2; apply OSC.cast_ptr_same in Hc2; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cnv_kill_am;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some ?mZ |- _ => rename Hs into HstPC0; rename mZ into m_f0 end end.
  assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f0).
  { cbn [Mem.storev] in HstH0, HstD0, HstPC0.
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA2 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact HstH0 | intros _ _ [Hv _]; exact (HnvH Hv)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact HstD0 | intros _ _ [Hv _]; exact (HnvD Hv)] |].
    eapply Mem.store_unchanged_on; [exact HstPC0 | intros _ _ [_ Hne]; exact (Hne eq_refl)]. }
  assert (HlD0 : Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (OSC.f32_z 20000))).
  { cbn [Mem.storev Mem.loadv] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ HstPC0) by (left; exact HneDpc).
    rewrite (Mem.load_store_same _ _ _ _ _ _ HstD0); reflexivity. }
  (* 4. OOB guards for x=5400, z=-685 -> Sskip *)
  OSC.step_seq_pair;
    [| OSC.split_oob_seq SC._t'1; [| match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
         eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as [? _]; subst; contradiction | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end];
       match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
         eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as (? & ? & ? & ?); subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end;
       match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
         inv Hi; cnv_eexpr; rewrite PTree.gss in *; cnv_some;
         match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OSC.bool_val_of_bool_tint false _ _ Hbv) as Ebb; subst; clear Hbv end;
         match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end ].
  OSC.split_oob_seq SC._t'1; [| match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
    eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as [? _]; subst; contradiction | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end].
  match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
    eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as (? & ? & ? & ?); subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; cnv_eexpr; rewrite PTree.gss in *; cnv_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OSC.bool_val_of_bool_tint false _ _ Hbv) as Ebb; subst; clear Hbv end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  OSC.step_seq_pair;
    [| OSC.split_oob_seq SC._t'2; [| match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ _ |- _ =>
         eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as [? _]; subst; contradiction | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end];
       match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ _ |- _ =>
         eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as (? & ? & ? & ?); subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end;
       match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
         inv Hi; cnv_eexpr; rewrite PTree.gss in *; cnv_some;
         match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OSC.bool_val_of_bool_tint false _ _ Hbv) as Ebb; subst; clear Hbv end;
         match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end ].
  OSC.split_oob_seq SC._t'2; [| match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ _ |- _ =>
    eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as [? _]; subst; contradiction | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end].
  match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ _ |- _ =>
    eapply OSC.exec_oob_guard_s16 in Hg; [destruct Hg as (? & ? & ? & ?); subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; cnv_eexpr; rewrite PTree.gss in *; cnv_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OSC.bool_val_of_bool_tint false _ _ Hbv) as Ebb; subst; clear Hbv end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  (* 5. cellX = 13, cellZ = 7 *)
  OSC.step_seq_pair; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellX _) _ _ _ Out_normal |- _ => inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OFC.eval_cell_index_expr _ _ _ _ SC._x 5400) in He;
        [subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end end.
  OSC.step_seq_pair; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellZ _) _ _ _ Out_normal |- _ => inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OFC.eval_cell_index_expr _ _ _ _ SC._z (-685)) in He;
        [subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia] end end.
  replace (ORP.point_cell_index 5400) with 13 in * by (vm_compute; reflexivity).
  replace (ORP.point_cell_index (-685)) with 7 in * by (vm_compute; reflexivity).
  (* 6. Dynamic list = Vnullptr -> no-op! *)
  OSC.step_seq_pair; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ => inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OFC.eval_partition_slot_load _ _ _ _ SC._gDynamicSurfacePartition b_dyn 7 13 1) in He;
        [| exact HC | repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gempty | exact Hsdyn | rewrite PTree.gss; reflexivity
         | rewrite PTree.gso by cnv_id_neq; rewrite PTree.gss; reflexivity | clear; lia | clear; lia | clear; lia];
      change (OFC.part_slot_ofs 7 13 1) with 3008 in He;
      rewrite (OFC.unchanged_on_loadv _ _ _ _ _ _ _ HuM0 (fun _ _ => conj (Hgv _ _ Hsdyn) (not_eq_sym Hpc_d)) Ldyn) in He; inv He end end.
  OSC.step_seq_pair;
    [| OSC.step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
       match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end ].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'3) _ _) _ _ _ Out_normal |- _ => inv Hc end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicCeil _) _ _ _ Out_normal |- _ => inv Hs; cnv_eexpr end.
  cbn [set_opttemp] in *; rewrite PTree.gss in *; cnv_some.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_ceil_from_list _) _ _ _ |- _ =>
    inv Hl;
    [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._find_ceil_from_list = Some _ |- _ =>
        repeat (rewrite PTree.gso in Hlk by cnv_id_neq); rewrite PTree.gempty in Hlk; discriminate Hlk end
    | ] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end.
  rewrite Hsfcl in *; cnv_some; rewrite Hffcl in *; cnv_some.
  repeat (match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end).
  cnv_eexpr.
  lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._surfaceList = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end.
  lazymatch goal with Hc1 : Cop.sem_cast Vnullptr _ _ _ = Some _ |- _ => cbn [typeof] in Hc1; apply OSC.cast_ptr_same in Hc1; subst end.
  lazymatch goal with Hfc_d : eval_funcall _ _ ?m0 (Internal SC.f_find_ceil_from_list) [Vnullptr; _; _; _; _] _ _ _ |- _ =>
    destruct (OSC.op_find_ceil_from_list_nil ge m0 _ _ _ _ _ _ _ HC Hfc_d) as (-> & -> & ->); clear Hfc_d end.
  repeat (match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => clear Hargs end).
  (* 7. Static list = Vptr b_sn 0 -> hits `tunnel_tri_113` -> bH@0 = -3900.0f! *)
  OSC.step_seq_pair; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ => inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OFC.eval_partition_slot_load _ _ _ _ SC._gStaticSurfacePartition b_stat 7 13 1) in He;
        [| exact HC | repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gempty | exact Hsstat
         | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity
         | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | clear; lia | clear; lia | clear; lia];
      change (OFC.part_slot_ofs 7 13 1) with 3008 in He;
      rewrite (OFC.unchanged_on_loadv _ _ _ _ _ _ _ HuM0 (fun _ _ => conj (Hgv _ _ Hsstat) (not_eq_sym Hpc_s)) Lstat) in He; inv He end end.
  OSC.step_seq_pair;
    [| OSC.step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
       match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end ].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'4) _ _) _ _ _ Out_normal |- _ => inv Hc end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._ceil _) _ _ _ Out_normal |- _ => inv Hs; cnv_eexpr end.
  cbn [set_opttemp] in *; rewrite PTree.gss in *; cnv_some.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_ceil_from_list _) _ _ _ |- _ =>
    inv Hl;
    [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._find_ceil_from_list = Some _ |- _ =>
        repeat (rewrite PTree.gso in Hlk by cnv_id_neq); rewrite PTree.gempty in Hlk; discriminate Hlk end
    | ] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end.
  rewrite Hsfcl in *; cnv_some; rewrite Hffcl in *; cnv_some.
  repeat (match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end).
  cnv_eexpr.
  repeat (match goal with
  | Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq]
  | Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
      inv Hl;
      [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = Some _ |- _ =>
          rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; injection Hlk as <- end
      | lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = None |- _ =>
          rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; discriminate Hlk end ]
  | Hc : Cop.sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hc; apply OSC.cast_ptr_same in Hc; subst
  | Hc : Cop.sem_cast (Vint _) _ tint _ = Some _ |- _ => cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc; inv Hc
  end).
  lazymatch goal with Hfc_s : eval_funcall _ _ ?m0 (Internal SC.f_find_ceil_from_list) _ _ ?mS _ |- _ =>
    destruct (op_find_ceil_from_list_single_tunnel113_hits ge m0 b_sn b_s b_cam bH _ mS _
                HC Hscam
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ HuM0 (fun _ _ => conj (Hgv _ _ Hscam) (not_eq_sym Hpc_cam)) Lcam)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ HuM0 (fun _ _ => conj Hvb_sn (not_eq_sym Hpc_sn)) Lnx)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ HuM0 (fun _ _ => conj Hvb_sn (not_eq_sym Hpc_sn)) Lsf)
                (tunnel113_surf_in_mem_unch _ _ _ _ HuM0 (fun _ => conj Hvb_s (not_eq_sym Hpc_sf)) Hsurf)
                Hfc_s)
      as (-> & Hu_s & HlH2 & ->); rename mS into m_f2 end.
  assert (HlD2 : Mem.loadv Mfloat32 m_f2 (Vptr bD Ptrofs.zero) = Some (Vsingle (OSC.f32_z 20000)))
    by (eapply OFC.unchanged_on_loadv; [exact Hu_s | intros; exact (not_eq_sym HneHD) | exact HlD0]).
  (* 8. Merge: 20000.0f < -3900.0f is FALSE -> Sskip, bH@0 stays -3900.0f! *)
  OSC.step_seq_pair;
    [| match goal with Hmrg : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
         eapply OFC.exec_height_merge in Hmrg;
           [destruct Hmrg as (_ & Ho & _); contradiction | exact HneHD
            | cnv_id_neq | cnv_id_neq | cnv_id_neq | cnv_id_neq | cnv_id_neq
            | rewrite PTree.gss; reflexivity | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity
            | exact HlH2 | exact HlD2] end ].
  match goal with Hmrg : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) (Ssequence (Sset SC._t'8 _) (Sifthenelse _ _ Sskip))) _ _ _ Out_normal |- _ =>
    inv Hmrg; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ Out_normal |- _ => inv Hs; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight tfloat) _ _ _ |- _ =>
    inv Hl;
    [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._dynamicHeight = Some _ |- _ =>
        rewrite PTree.gss in Hlk; injection Hlk as <- end
    | lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._dynamicHeight = None |- _ =>
        rewrite PTree.gss in Hlk; discriminate Hlk end ] end.
  match goal with Hd : deref_loc _ _ bD Ptrofs.zero _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; cnv_kill_am; match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
  rewrite HlD2 in *; cnv_some.
  match goal with Hm2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
    inv Hm2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'8 _) _ _ _ Out_normal |- _ => inv Hs; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
    inv Hl;
    [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = Some _ |- _ =>
        rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; injection Hlk as <- end
    | lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = None |- _ =>
        rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; discriminate Hlk end ] end.
  match goal with Hd : deref_loc _ _ bH Ptrofs.zero _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; cnv_kill_am; match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
  rewrite HlH2 in *; cnv_some.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; destruct b;
    [ exfalso; cnv_eexpr;
      repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end);
      match goal with Hsb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hsb;
        unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith, Cop.classify_binarith, Cop.binarith_type, typeconv, Cop.sem_cast, Cop.classify_cast, Val.cmpfs, Val.cmpfs_bool, Val.of_optbool, Val.of_bool, Vfalse, Vtrue, tfloat, tint in Hsb;
        cbv beta iota in Hsb;
        replace (Float32.cmp Clt (OSC.f32_z 20000) (OSC.f32_z (-3900))) with false in Hsb by (vm_compute; reflexivity);
        cbv beta iota in Hsb; inv Hsb end;
      match goal with Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn [typeof Cop.bool_val Cop.classify_bool] in Hbv; vm_compute in Hbv; discriminate Hbv end
    | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
  (* 9. *pceil = ceil *)
  OSC.step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ => inv Ha; cnv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; cnv_eexpr end.
  repeat (match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by cnv_id_neq] end).
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cnv_kill_am;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 ?m_pre (Vptr ?bpc Ptrofs.zero) _ = Some ?m_post |- _ =>
      assert (Hunc34 : Mem.unchanged_on (fun b _ => b <> bpc) m_pre m_post)
        by (cbn [Mem.storev] in Hs; eapply Mem.store_unchanged_on; [exact Hs | intros _ _ Hne; exact (Hne eq_refl)]) end end.
  assert (HlH4 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle (OSC.f32_z (-3900))))
    by (eapply OFC.unchanged_on_loadv; [exact Hunc34 | intros; exact HneHpc | exact HlH2]).
  (* 10. gNumCalls.ceil++ *)
  OSC.step_seq_pair;
    [| match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ =>
         eapply OFC.exec_gNumCalls_inc in Hnc; [destruct Hnc as (_ & Ho & _); contradiction | repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gempty] end ].
  match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ Out_normal |- _ =>
    eapply OFC.exec_gNumCalls_inc in Hnc;
      [destruct Hnc as (-> & _ & b_nc & Hsnc & Hunc45) | repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gempty] end.
  assert (Hne_nc_H : b_nc <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsnc))).
  assert (HlH5 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle (OSC.f32_z (-3900))))
    by (eapply OFC.unchanged_on_loadv; [exact Hunc45 | intros; exact (not_eq_sym Hne_nc_H) | exact HlH4]).
  (* 11. return height *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'5 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
      inv Hl;
      [ lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = Some _ |- _ =>
          rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; injection Hlk as <- end
      | lazymatch goal with Hlk : (PTree.set _ _ _) ! SC._height = None |- _ =>
          rewrite PTree.gso in Hlk by cnv_id_neq; rewrite PTree.gss in Hlk; discriminate Hlk end ] end;
    match goal with Hd : deref_loc _ _ bH Ptrofs.zero _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd; cnv_kill_am; match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end end.
  rewrite HlH5 in *; cnv_some.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; cnv_eexpr end.
  rewrite PTree.gss in *; cnv_some.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_ceil] in Horv;
    destruct Horv as [_ Hc_ret]; cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc_ret; inv Hc_ret end.
  repeat (rewrite E0_left in * || rewrite E0_right in *); split; reflexivity.
Qed.
