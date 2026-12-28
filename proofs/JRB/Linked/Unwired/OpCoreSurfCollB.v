(* OpCoreSurfCollB.v -- 70-TU `ClightBigstep` Contract for `SC.f_find_floor`
   (`+78u` gate `floor_height_ok_f32` + `*pfloor`) & `surface_collision` tactics. *)
From Coq Require Import Bool ZArith Reals List Lia. Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpCoreSurfCollA.
Local Open Scope Z_scope. Local Opaque surface_collision.prog prog_comp_env jrb_linked_full_70. Module SC := surface_collision.
Ltac sc_inv_e :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in H
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  end.
Ltac sc_ptree_in H := repeat first [ rewrite PTree.gss in H | rewrite PTree.gso in H by cl_ident_neq ].
Ltac sc_assign_val Has :=
  cbn [typeof] in Has; inv Has;
  try (lazymatch goal with Hm : access_mode _ = By_copy |- _ => cbn [tptr tint tfloat access_mode] in Hm; discriminate Hm end);
  try (lazymatch goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
  lazymatch goal with Hm : access_mode _ = By_value _ |- _ => cbn [tptr tint tfloat access_mode Mptr Archi.ptr64] in Hm; inv Hm end.
Ltac sc_deref_val Hd :=
  cbn [typeof] in Hd; inv Hd;
  try (lazymatch goal with Hm : access_mode _ = By_reference |- _ => cbn [tptr tint tfloat access_mode] in Hm; discriminate Hm end);
  try (lazymatch goal with Hm : access_mode _ = By_copy |- _ => cbn [tptr tint tfloat access_mode] in Hm; discriminate Hm end);
  try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hbf end);
  lazymatch goal with Hm : access_mode _ = By_value _ |- _ => cbn [tptr tint tfloat access_mode Mptr Archi.ptr64] in Hm; inv Hm end.
Ltac sc_init_const_h Hin :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
    inv Ha; sc_inv_e; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! _ = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <- end end;
    try lazymatch goal with Hu : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ => cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hu; inv Hu; clear Hu end;
    lazymatch goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; try rewrite Hin in Hc; inv Hc; clear Hc end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => sc_assign_val Has end end.
Ltac sc_cast_xyz Hconv Hrng :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs; sc_inv_e; lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; inv E; clear E end;
    lazymatch goal with Hc1 : Cop.sem_cast (Vsingle _) _ tshort _ = Some _, Hc2 : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [typeof] in Hc1, Hc2; pose proof (sem_cast_f32_to_s16 _ _ _ _ Hconv Hc1) as ->; pose proof (sem_cast_s16_s16 _ _ _ Hrng Hc2) as ->; clear Hc1 Hc2 end end.
Ltac sc_store_null_ptr m_out Hst_out :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ => inv Ha; sc_inv_e; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; sc_inv_e end;
    lazymatch goal with E : _ ! _ = Some (Vptr _ _) |- _ => sc_ptree_in E; injection E as <- <- end;
    lazymatch goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _, Hc2 : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1; cbn [typeof] in Hc2; apply cast_ptr_same in Hc2; subst; clear Hc1 end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => sc_assign_val Has; lazymatch goal with Hs : Mem.storev Mint32 _ _ _ = Some ?mZ |- _ => rename Hs into Hst_out; rename mZ into m_out end end end.
Ltac sc_oob_skip s Hrng :=
  assert (Eok : ((s <=? -8192) || (8192 <=? s)) = false) by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia);
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sifthenelse _ _ _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv H2; [| lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ _ |- _ =>
        pose proof (fun Hlu => exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hlu Hrng Hg) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as [Ho _]; contradiction end];
      lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar _ tint) _ Sskip) _ _ _ _ |- _ =>
        pose proof (fun Hlu => exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hlu Hrng Hg) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (_ & -> & -> & ->);
        rewrite Eok in Hi; inv Hi; sc_inv_e; lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E; clear E end;
        lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => cbn in Hbv; rewrite ?Int.eq_true in Hbv; inv Hbv; clear Hbv end;
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; contradiction end end end] end;
  lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
    inv H2; [| lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ _ |- _ =>
      pose proof (fun Hlu => exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hlu Hrng Hg) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as [Ho _]; contradiction end];
    lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar _ tint) _ Sskip) _ _ _ Out_normal |- _ =>
      pose proof (fun Hlu => exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hlu Hrng Hg) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (_ & -> & -> & ->); clear Hres;
      rewrite Eok in Hi; inv Hi; sc_inv_e; lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E; clear E end;
      lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => cbn in Hbv; rewrite ?Int.eq_true in Hbv; inv Hbv; clear Hbv end;
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hs end end end; clear Eok.

Ltac sc_cell_idx Hrng :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs; lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
    pose proof (fun Hlu => eval_cell_index_expr _ _ _ _ _ _ _ Hlu Hrng He) as Hci; rewrite (Hci ltac:(cl_ptree_lookup; reflexivity)) in *; clear Hci end end.
Ltac sc_part_load HC Hsym Hld cz cx slot :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surfaceList _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ => inv Hs; lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
    pose proof (fun He0 Hcz Hcx => eval_partition_slot_load _ _ _ _ _ _ cz cx slot _ HC He0 Hsym Hcz Hcx ltac:(lia) ltac:(lia) ltac:(lia) He) as Htmp;
    specialize (Htmp ltac:(cl_ptree_lookup; reflexivity) ltac:(cl_ptree_lookup; reflexivity) ltac:(cl_ptree_lookup; reflexivity)); rewrite Hld in Htmp; injection Htmp as <- end end.

Ltac sc_call_from_list Hsym_fl Hfd_fl b_t :=
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv H2; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end;
  lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv H2; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ =>
      inv Hc; inv Hs; sc_inv_e;
      lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf; clear Hcf end;
      lazymatch goal with E : (set_opttemp _ _ _) ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E; clear E end;
      lazymatch goal with Hf : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
        inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hbf end) end end;
      lazymatch goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym_fl in E; inv E; clear E end;
      lazymatch goal with E : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfd_fl in E; inv E; clear E end;
      lazymatch goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs; sc_inv_e; lazymatch goal with E : _ ! SC._surfaceList = Some _ |- _ => sc_ptree_in E; injection E as <- end;
        lazymatch goal with Hc1 : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
        do 3 (lazymatch goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs; sc_inv_e; lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; inv E; clear E end;
          lazymatch goal with Hci : Cop.sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hci; inv Hci; clear Hci end end);
        lazymatch goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs;
          lazymatch goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar _ tfloat) _) _ |- _ =>
            inv Ha; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
            lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ tfloat) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! _ = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <- end end end;
          lazymatch goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ => cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
          lazymatch goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end.

Lemma on_list_load_result : forall m sn s, on_list m sn s -> Val.load_result Mint32 s = s.
Proof. intros m sn s H; induction H; [cbn [Mem.loadv] in H; pose proof (Mem.load_type _ _ _ _ _ H) as Ht; destruct s; try contradiction; reflexivity | exact IHon_list]. Qed.
Theorem op_core70_find_floor :
  forall lp (P_stat P_dyn : mem -> val -> float32 -> Prop)
         m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_dyn sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z yPos = Some sy -> f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -32768 <= sy <= 32767 -> -8191 <= sz <= 8191 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn -> Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat -> (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pf <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_dyn ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_dyn -> list_disjoint_from b_pf m sn_dyn -> list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat -> no_intangible_on_list m sn_stat ->
    (forall s bs os nx ny nz oo, on_list m sn_dyn s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false -> P_dyn m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    (forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false -> P_stat m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor) [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\ (exists s_ret h, vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pf o_pf) = Some s_ret /\
      ((s_ret = Vnullptr /\ h = f32_z (-11000)) \/ (on_list m sn_stat s_ret /\ P_stat m s_ret h /\ floor_height_ok_f32 (Vint (Int.repr sy)) h) \/
       (on_list m sn_dyn s_ret /\ P_dyn m s_ret h /\ floor_height_ok_f32 (Vint (Int.repr sy)) h))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m'.
Proof.
  intros lp P_stat P_dyn m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_dyn sn_stat tr m' vres H70 Hgv Hvb Hsx Hsy Hsz Hinx Hiny Hinz Hsym_d Hsym_s Hne_pfd Hne_pfs Hne_pfnc Hld_d Hld_s Hval_d Hdisj_d Hval_s Hdisj_s Hnoint HP_d HP_s Hfun.
  pose proof (jrb_full70_cenv_has_sc lp H70) as HC; destruct (jrb_full70_resolves_sc_fns lp H70) as (_ & (b_ffl & Hsym_ffl & Hfd_ffl) & _).
  assert (Hrx : -32768 <= sx <= 32767) by lia; assert (Hrz : -32768 <= sz <= 32767) by lia.
  destruct (point_cell_index_in_bounds sx ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx_rng]; destruct (point_cell_index_in_bounds sz ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz_rng].
  unfold NUM_CELLS_INDEX in Hcx_rng, Hcz_rng; set (cx := point_cell_index sx) in *; set (cz := point_cell_index sz) in *.
  inv Hfun; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  do 3 (lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_floor fn_vars] in Ha; inv Ha end).
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps SC.f_find_floor fn_params] in Hb; inv Hb end.
  lazymatch goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ => rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB end; cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD) by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD) by (intro Heq; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpf : bH <> b_pf) by (intro Heq; subst; exact (HnvH Hvb)); assert (HneDpf : bD <> b_pf) by (intro Heq; subst; exact (HnvD Hvb)).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body SC.f_find_floor] in Hx end.
  sc_init_const_h int_neg_11000; lazymatch goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end.
  sc_init_const_h int_neg_11000; lazymatch goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end.
  sc_cast_xyz Hsx Hrx; sc_cast_xyz Hsy Hiny; sc_cast_xyz Hsz Hrz; sc_store_null_ptr m_f0 HstPF0.
  assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mB) by (eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
  assert (Hm0 : Mem.loadv Mfloat32 m_f0 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\ Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\
                Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m_f0 /\
                Mem.loadv Mint32 m_f0 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_dyn /\ Mem.loadv Mint32 m_f0 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_stat).
  { cbn [Mem.storev] in HstH0, HstD0, HstPF0; match type of HstH0 with Mem.store _ mB _ _ _ = Some ?mH0 => match type of HstD0 with Mem.store _ mH0 _ _ _ = Some ?mD0 =>
      assert (HuBD0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b) mB mD0) by (eapply cl_unch_trans; [eapply cl_store_unch_other; [exact HstH0 | intros _ _ Hv; exact (HnvH Hv)] | eapply cl_store_unch_other; [exact HstD0 | intros _ _ Hv; exact (HnvD Hv)]]);
      assert (HuPF : Mem.unchanged_on (fun b _ => b <> b_pf) mD0 m_f0) by (eapply cl_store_unch_blk; exact HstPF0) end end;
    assert (HuB0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m_f0) by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuBD0 | intros ? _ [Hv _] _; exact Hv] | eapply cl_unch_weaken; [exact HuPF | intros ? _ [_ Hn] _; exact Hn]]);
    assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f0) by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuAB | intros ? _ [Hv _] _; exact Hv] | exact HuB0]);
    split; [cbn [Mem.loadv]; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPF0) by (left; exact HneHpf); rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstD0) by (left; exact HneHD); rewrite (cl_load_store_eq _ _ _ _ _ _ HstH0); reflexivity
      | split; [cbn [Mem.loadv]; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPF0) by (left; exact HneDpf); rewrite (cl_load_store_eq _ _ _ _ _ _ HstD0); reflexivity
      | split; [exact HuM0 | split; [exact HuB0 | split; [eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_d) | congruence] | exact Hld_d] | eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]]]]]]. }
  destruct Hm0 as (HlH0 & HlD0 & HuM0 & HuB0 & Hld_d0 & Hld_s0); destruct (list_valid_disjoint_unchanged _ b_pf m m_f0 sn_dyn HuM0 (fun _ _ Hv Hn => conj Hv Hn) Hval_d Hdisj_d) as (Hrev_d0 & Hsv_d0).
  sc_oob_skip sx Hrx; sc_oob_skip sz Hrz; sc_cell_idx Hinx; fold cx; sc_cell_idx Hinz; fold cz; sc_part_load HC Hsym_d Hld_d0 cz cx 0; sc_call_from_list Hsym_ffl Hfd_ffl bD.
  lazymatch goal with Hcall : eval_funcall _ _ ?m_c (Internal SC.f_find_floor_from_list) _ ?td ?m1 ?sd |- _ =>
    assert (Hd_res : td = E0 /\ Mem.unchanged_on (fun b _ => b <> bD) m_c m1 /\ exists hd, Mem.loadv Mfloat32 m1 (Vptr bD Ptrofs.zero) = Some (Vsingle hd) /\
      ((sd = Vnullptr /\ hd = f32_z (-11000)) \/ (on_list m sn_dyn sd /\ P_dyn m sd hd /\ floor_height_ok_f32 (Vint (Int.repr sy)) hd)));
    [ destruct (op_find_floor_from_list_cell_inv (fun _ s => on_list m sn_dyn s) _ _ _ _ _ _ _ _ _ _ _ HC Hrev_d0 Hcall) as [(-> & -> & ->) | (Hon_d & -> & HuD1 & Hhit_d)];
      [ split; [reflexivity | split; [apply cl_unch_refl | exists (f32_z (-11000)); exact (conj HlD0 (or_introl (conj eq_refl eq_refl)))]]
      | destruct Hhit_d as (bs & os & X & Z & nx & ny & nz & oo & hd & -> & _ & HX & HZ & Lnx & Lny & Lnz & Loo & Hny0 & -> & Hok & HstD); inv HX; inv HZ; destruct (Hsv_d0 _ bs os Hon_d eq_refl) as [Hvbs Hne_pf];
        assert (HPd : P_dyn m (Vptr bs os) (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) by (eapply HP_d; try exact Hon_d; try reflexivity; try exact Hny0; (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvbs | intros; exact (conj Hvbs Hne_pf) | eassumption]));
        split; [reflexivity | split; [exact HuD1 | eexists; split; [cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstD); reflexivity | right; exact (conj Hon_d (conj HPd Hok))]]] ]
    | destruct Hd_res as (-> & HuD1 & h_dyn & HlD1 & Hdyn_spec) ] end.
  match type of HlD1 with Mem.loadv _ ?m1 _ = _ =>
    assert (HuM1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m1) by (eapply cl_unch_trans; [exact HuM0 | eapply cl_unch_weaken; [exact HuD1 | intros b _ [Hv _] _ ->; exact (HnvD Hv)]]);
    assert (HuB1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m1) by (eapply cl_unch_trans; [exact HuB0 | eapply cl_unch_weaken; [exact HuD1 | intros b _ [Hv _] _ ->; exact (HnvD Hv)]]);
    assert (HlH1 : Mem.loadv Mfloat32 m1 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000)))) by (eapply unchanged_on_loadv; [exact HuD1 | intros; exact HneHD | exact HlH0]);
    assert (Hld_s1 : Mem.loadv Mint32 m1 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_stat) by (eapply unchanged_on_loadv; [exact HuM1 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]) end.
  destruct (list_valid_disjoint_unchanged _ b_pf m _ sn_stat HuM1 (fun _ _ Hv Hn => conj Hv Hn) Hval_s Hdisj_s) as (Hrev_s1 & Hsv_s1); sc_part_load HC Hsym_s Hld_s1 cz cx 0; sc_call_from_list Hsym_ffl Hfd_ffl bH.
  lazymatch goal with Hcall : eval_funcall _ _ ?m1 (Internal SC.f_find_floor_from_list) _ ?ts ?m2 ?ss |- _ =>
    assert (Hs_res : ts = E0 /\ Mem.unchanged_on (fun b _ => b <> bH) m1 m2 /\ exists hs, Mem.loadv Mfloat32 m2 (Vptr bH Ptrofs.zero) = Some (Vsingle hs) /\
      ((ss = Vnullptr /\ hs = f32_z (-11000)) \/ (on_list m sn_stat ss /\ P_stat m ss hs /\ floor_height_ok_f32 (Vint (Int.repr sy)) hs)));
    [ destruct (op_find_floor_from_list_cell_inv (fun _ s => on_list m sn_stat s) _ _ _ _ _ _ _ _ _ _ _ HC Hrev_s1 Hcall) as [(-> & -> & ->) | (Hon_s & -> & HuH2 & Hhit_s)];
      [ split; [reflexivity | split; [apply cl_unch_refl | exists (f32_z (-11000)); exact (conj HlH1 (or_introl (conj eq_refl eq_refl)))]]
      | destruct Hhit_s as (bs & os & X & Z & nx & ny & nz & oo & hs & -> & _ & HX & HZ & Lnx & Lny & Lnz & Loo & Hny0 & -> & Hok & HstH); inv HX; inv HZ; destruct (Hsv_s1 _ bs os Hon_s eq_refl) as [Hvbs Hne_pf];
        assert (HPs : P_stat m (Vptr bs os) (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) by (eapply HP_s; try exact Hon_s; try reflexivity; try exact Hny0; (eapply unchanged_on_loadv_rev; [exact HuM1 | exact Hvbs | intros; exact (conj Hvbs Hne_pf) | eassumption]));
        split; [reflexivity | split; [exact HuH2 | eexists; split; [cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstH); reflexivity | right; exact (conj Hon_s (conj HPs Hok))]]] ]
    | destruct Hs_res as (-> & HuH2 & h_stat & HlH2 & Hstat_spec) ] end.
  match type of HlH2 with Mem.loadv _ ?m2 _ = _ =>
    assert (HuM2 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m2) by (eapply cl_unch_trans; [exact HuM1 | eapply cl_unch_weaken; [exact HuH2 | intros b _ [Hv _] _ ->; exact (HnvH Hv)]]);
    assert (HuB2 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m2) by (eapply cl_unch_trans; [exact HuB1 | eapply cl_unch_weaken; [exact HuH2 | intros b _ [Hv _] _ ->; exact (HnvH Hv)]]);
    assert (HlD2 : Mem.loadv Mfloat32 m2 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn)) by (eapply unchanged_on_loadv; [exact HuH2 | intros; exact (not_eq_sym HneHD) | exact HlD1]) end.
  lazymatch goal with Hsq : exec_stmt _ _ ?e_s ?le_s ?m_s (Ssequence ?sA (Ssequence ?sB ?sC)) ?t_s ?le_f ?m_f ?o_f |- _ =>
    assert (Hre : exists tIM leIM mIM tRest, exec_stmt function_entry2 (globalenv lp) e_s le_s m_s (Ssequence s_floor_intang s_floor_miss) tIM leIM mIM Out_normal /\ exec_stmt function_entry2 (globalenv lp) e_s leIM mIM sC tRest le_f m_f o_f /\ t_s = tIM ** tRest) end; [| destruct Hre as (tIM & leIM & mIM & tRest & Him & Htail & Etra)].
  { lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence ?sA (Ssequence ?sB ?sC)) _ _ _ _ |- _ =>
      inv Hsq;
      [ lazymatch goal with Ha : exec_stmt _ _ _ _ _ sA ?t1 ?le1 ?m1 Out_normal, Hbc : exec_stmt _ _ _ ?le1 ?m1 (Ssequence sB sC) _ _ _ _ |- _ =>
          inv Hbc;
          [ lazymatch goal with Hb : exec_stmt _ _ _ ?le1 ?m1 sB ?t2 ?le2 ?m2 Out_normal, Hc : exec_stmt _ _ _ ?le2 ?m2 sC ?t3 _ _ _ |- _ =>
              exists (t1 ** t2), le2, m2, t3; repeat split; [eapply exec_Sseq_1; [exact Ha | exact Hb] | exact Hc | rewrite Eapp_assoc; reflexivity] end
          | lazymatch goal with Hb : exec_stmt _ _ _ ?le1 ?m1 sB ?t2 ?le2 ?m2 ?o2, Hne : ?o2 <> Out_normal |- _ =>
              exfalso; assert (Hcomb : exec_stmt function_entry2 (globalenv lp) _ _ _ (Ssequence s_floor_intang s_floor_miss) (t1 ** t2) le2 m2 o2) by (eapply exec_Sseq_1; [exact Ha | exact Hb]);
              destruct (exec_floor_intangible_and_miss_70 _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hgv HnvH HnvD Hval_s Hdisj_s Hnoint ltac:(rewrite PTree.gss; reflexivity) ltac:(destruct Hstat_spec as [[Hsp0 _] | [Hon _]]; [left; exact Hsp0 | right; exact Hon]) HuM2 Hcomb) as (_ & Ho & _); exact (Hne Ho) end ] end
      | lazymatch goal with Ha : exec_stmt _ _ _ _ _ sA ?t1 ?le1 ?m1 ?o1, Hne : ?o1 <> Out_normal |- _ =>
          exfalso; assert (Hcomb : exec_stmt function_entry2 (globalenv lp) _ _ _ (Ssequence s_floor_intang s_floor_miss) t1 le1 m1 o1) by (eapply exec_Sseq_2; [exact Ha | exact Hne]);
          destruct (exec_floor_intangible_and_miss_70 _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hgv HnvH HnvD Hval_s Hdisj_s Hnoint ltac:(rewrite PTree.gss; reflexivity) ltac:(destruct Hstat_spec as [[Hsp0 _] | [Hon _]]; [left; exact Hsp0 | right; exact Hon]) HuM2 Hcomb) as (_ & Ho & _); exact (Hne Ho) end ] end. }
  destruct (exec_floor_intangible_and_miss_70 _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hgv HnvH HnvD Hval_s Hdisj_s Hnoint ltac:(rewrite PTree.gss; reflexivity) ltac:(destruct Hstat_spec as [[Hsp0 _] | [Hon _]]; [left; exact Hsp0 | right; exact Hon]) HuM2 Him) as (-> & _ & HleIM & HuIM).
  assert (HlH_im : Mem.loadv Mfloat32 mIM (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat)) by (eapply unchanged_on_loadv; [exact HuIM | intros; left; reflexivity | exact HlH2]).
  assert (HlD_im : Mem.loadv Mfloat32 mIM (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn)) by (eapply unchanged_on_loadv; [exact HuIM | intros; right; left; reflexivity | exact HlD2]).
  inv Htail; [| lazymatch goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
    destruct (exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor h_stat h_dyn _ _ _ _ _ _ HneHD ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq)
      ltac:(rewrite HleIM by cl_ident_neq; rewrite PTree.gss; reflexivity) ltac:(rewrite HleIM by cl_ident_neq; cl_ptree_lookup; reflexivity) HlH_im HlD_im Hm) as (_ & Ho & _); contradiction end].
  lazymatch goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ Out_normal, Ht2 : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Ederef _ _) _) _) _ _ _ _ |- _ =>
    destruct (exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor h_stat h_dyn _ _ _ _ _ _ HneHD ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq) ltac:(cl_ident_neq)
      ltac:(rewrite HleIM by cl_ident_neq; rewrite PTree.gss; reflexivity) ltac:(rewrite HleIM by cl_ident_neq; cl_ptree_lookup; reflexivity) HlH_im HlD_im Hm) as (-> & _ & HuMg & Hmg_res & HleMg); inv_sseq Ht2 end.
  lazymatch type of Hmg_res with (Mem.loadv _ ?mMg _ = _ /\ ?leMg ! _ = _) \/ _ =>
    assert (Hfin : exists s_ret h_ret, ((s_ret = Vnullptr /\ h_ret = f32_z (-11000)) \/ (on_list m sn_stat s_ret /\ P_stat m s_ret h_ret /\ floor_height_ok_f32 (Vint (Int.repr sy)) h_ret) \/ (on_list m sn_dyn s_ret /\ P_dyn m s_ret h_ret /\ floor_height_ok_f32 (Vint (Int.repr sy)) h_ret)) /\ Mem.loadv Mfloat32 mMg (Vptr bH Ptrofs.zero) = Some (Vsingle h_ret) /\ leMg ! SC._floor = Some s_ret)
      by (destruct Hmg_res as [[Hl Hf] | [Hl Hf]]; [eexists _, h_stat; split; [destruct Hstat_spec as [Hsp0 | Hsp1]; [left; exact Hsp0 | right; left; exact Hsp1] | split; [exact Hl | exact Hf]] | eexists _, h_dyn; split; [destruct Hdyn_spec as [Hsp0 | Hsp1]; [left; exact Hsp0 | right; right; exact Hsp1] | split; [exact Hl | exact Hf]]]) end.
  destruct Hfin as (s_ret & h_ret & Hret_spec & HlH_mg & Hfl_mg).
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal, Ht3 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'8 _) _) _) _ _ _ _ |- _ =>
    inv Ha; sc_inv_e; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; sc_inv_e end;
    lazymatch goal with E : _ ! SC._pfloor = Some (Vptr _ _) |- _ => rewrite HleMg in E by cl_ident_neq; rewrite HleIM in E by cl_ident_neq; sc_ptree_in E; injection E as <- <- end;
    lazymatch goal with E : _ ! SC._floor = Some _ |- _ => rewrite Hfl_mg in E; injection E as <- end;
    lazymatch goal with Hcs : Cop.sem_cast s_ret _ _ _ = Some _ |- _ => cbn [typeof] in Hcs; apply cast_ptr_same in Hcs; subst end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => sc_assign_val Has; lazymatch goal with Hst : Mem.storev Mint32 _ (Vptr b_pf o_pf) s_ret = Some ?m_pf |- _ => rename Hst into HstPF; rename m_pf into mPF end end;
    inv Ht3; [| lazymatch goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ _ |- _ => pose proof (fun He0 => exec_gNumCalls_inc _ _ _ _ SC._floor SC._t'8 _ _ _ _ He0 Hnc) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (_ & Ho & _); contradiction end] end.
  lazymatch goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ Out_normal, Hret : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) (Sreturn _)) _ _ _ _ |- _ =>
    pose proof (fun He0 => exec_gNumCalls_inc _ _ _ _ SC._floor SC._t'8 _ _ _ _ He0 Hnc) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (-> & _ & b_nc & Hsym_nc & HuNC); clear Hres; inv_sseq Hret;
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ Out_normal, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hs; inv Hr; sc_inv_e; lazymatch goal with E : _ ! SC._t'7 = Some _ |- _ => rewrite PTree.gss in E; inv E end;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
        inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! _ = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <- end end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => sc_deref_val Hd end end end end.
  assert (Hne_nc_H : b_nc <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym_nc))).
  lazymatch type of HuNC with Mem.unchanged_on _ mPF ?mNC =>
    assert (HlH_nc : Mem.loadv Mfloat32 mNC (Vptr bH Ptrofs.zero) = Some (Vsingle h_ret)) by (eapply unchanged_on_loadv; [exact HuNC | intros; exact (not_eq_sym Hne_nc_H) | cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPF) by (left; exact HneHpf); exact HlH_mg]) end.
  match goal with L1 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some ?v1 |- _ => is_var v1; rewrite HlH_nc in L1; inv L1 end.
  lazymatch goal with Horv : outcome_result_value (Out_return _) _ _ _ |- _ => inv Horv end;
  repeat match goal with Hcs : Cop.sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn [typeof fn_return SC.f_find_floor Cop.sem_cast Cop.classify_cast tfloat] in Hcs; inv Hcs end.
  lazymatch goal with Hfl : Mem.free_list ?mm (blocks_of_env _ _) = Some m' |- _ => first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl ]; rename Hfl into Hfree end.
  assert (HuAll : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m').
  { match type of Hfree with Mem.free_list _ [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      eapply (free_two_fresh_unchanged_gen _ _ mB _ _ b1 b2); [intros b _ [Hv _]; exact Hv | assumption | assumption | eapply cl_unch_weaken; [exact HuAB | intros b _ [Hv _] _; exact Hv] | | exact Hfree] end.
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuB2 | intros b _ [Hv [Hne _]] _; exact (conj Hv Hne)] |]; eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuIM | intros b _ [Hv [_ Hall]] _; right; right; split; [exact Hv | intros id Hs; destruct (Hall id Hs) as (_ & Ha_ & Hb_); exact (conj Ha_ Hb_)]] |]; eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuMg | intros b _ [Hv _] _ ->; exact (HnvH Hv)] |]; eapply cl_unch_trans; [eapply cl_store_unch_other; [exact HstPF | intros _ _ [_ [Hne _]]; exact (Hne eq_refl)] |]; eapply cl_unch_weaken; [exact HuNC | intros b _ [_ [_ Hall]] _ ->; exact (proj1 (Hall _ Hsym_nc) eq_refl)]. }
  split; [cbn [Eapp E0]; reflexivity | split; [| exact HuAll]]; exists s_ret, h_ret; split; [reflexivity | split; [| exact Hret_spec]];
  assert (Hlr : Val.load_result Mint32 s_ret = s_ret) by (destruct Hret_spec as [[-> _] | [[Hon _] | [Hon _]]]; [reflexivity | exact (on_list_load_result _ _ _ Hon) | exact (on_list_load_result _ _ _ Hon)]);
  assert (Hpf1 : Mem.loadv Mptr mPF (Vptr b_pf o_pf) = Some s_ret) by (cbn [Mptr Archi.ptr64 Mem.loadv Mem.storev] in HstPF |- *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstPF), Hlr; reflexivity);
  lazymatch type of HuNC with Mem.unchanged_on _ mPF ?mNC =>
    assert (Hpf2 : Mem.loadv Mptr mNC (Vptr b_pf o_pf) = Some s_ret) by (eapply unchanged_on_loadv; [exact HuNC | intros; exact (Hne_pfnc _ Hsym_nc) | exact Hpf1]);
    match type of Hfree with Mem.free_list mNC [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      cbn [Mem.free_list] in Hfree; destruct (Mem.free mNC b1 0 4) as [mF1|] eqn:HF1; [| discriminate]; destruct (Mem.free mF1 b2 0 4) as [mF2|] eqn:HF2; [| discriminate]; inv Hfree;
      eapply unchanged_on_loadv; [eapply (Mem.free_unchanged_on (fun b _ => b <> b2)); [exact HF2 | intros ? _ Hne; exact (Hne eq_refl)] | intros; intro Heq; subst; first [exact (HneHpf eq_refl) | exact (HneDpf eq_refl)] | eapply unchanged_on_loadv; [eapply (Mem.free_unchanged_on (fun b _ => b <> b1)); [exact HF1 | intros ? _ Hne; exact (Hne eq_refl)] | intros; intro Heq; subst; first [exact (HneHpf eq_refl) | exact (HneDpf eq_refl)] | exact Hpf2]] end end.
Qed.
