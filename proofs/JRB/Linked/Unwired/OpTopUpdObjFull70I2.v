(* ======================================================================= *)
(* OpTopUpdObjFull70I2.v -- Direct 70-TU `ClightBigstep` Proof for         *)
(* Target 3: `apply_mario_platform_displacement` non-NULL translational    *)
(* step (`op_full70_ampd_nonnull_trans_step`), reusing `F/H/I`.            *)
(* ZERO `Admitted`, ZERO custom axioms, <= 250 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor platform_displacement.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC
  OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C OpTopUpdObjFull70E
  OpTopUpdObjFull70F OpTopUpdObjFull70H OpTopUpdObjFull70I.
Local Open Scope Z_scope.

Local Ltac pi_lkp := try match goal with He : _ = _ |- _ => match type of He with (PTree.set _ _ _) = _ => rewrite <- He end end;
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]); reflexivity.
Local Ltac pi_gnone :=
  try match goal with He : (PTree.set _ _ _) = _ |- _ => rewrite <- He end;
  try match goal with He : _ = (PTree.set _ _ _) |- _ => rewrite He end;
  repeat (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)); apply PTree.gempty.

Theorem op_full70_ampd_nonnull_trans_step :
  forall lp b_bm b_pool b_plat b_d80 op m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioStates = Some b_bm ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat ->
    Genv.find_symbol (globalenv lp) platform_displacement._D_8032FEC0 = Some b_d80 ->
    b_d80 <> b_bm -> b_d80 <> b_pool -> b_pool <> b_bm ->
    Mem.valid_block m b_bm -> Mem.valid_block m b_pool -> Mem.valid_block m b_d80 ->
    Mem.load Mptr m b_plat 0 = Some (Vptr b_pool op) ->
    Ptrofs.unsigned op + 608 <= Ptrofs.modulus ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned op + 136 + 4 * 35) = Some (Vint Int.zero) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned op + 136 + 4 * 36) = Some (Vint Int.zero) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned op + 136 + 4 * 37) = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b = b_pool) m m' /\
    Mem.unchanged_on (fun b o => b = b_bm /\ (o < 60 \/ 72 <= o)) m m' /\
    (forall py, Mem.load Mfloat32 m b_bm 64 = Some (Vsingle py) -> Mem.load Mfloat32 m' b_bm 64 = Some (Vsingle py)) /\
    (forall act, Mem.load Mint32 m b_bm 12 = Some (Vint act) -> Mem.load Mint32 m' b_bm 12 = Some (Vint act)) /\
    (forall fa, Mem.load Mint16signed m b_bm 46 = Some (Vint fa) -> Mem.load Mint16signed m' b_bm 46 = Some (Vint fa)) /\
    (forall ist, Mem.load Mint32 m b_pool (Ptrofs.unsigned op + 308) = Some (Vint ist) -> Mem.load Mint32 m' b_pool (Ptrofs.unsigned op + 308) = Some (Vint ist)).
Proof.
  intros lp b_bm b_pool b_plat b_d80 op m t m' vres H70 Sbm Sp Sd80 Hdb Hdp Hpb Hvb Hvp Hvb_d80 Lp Hop Hav0 Hav1 Hav2 Hfc.
  pose proof (po70_LO_pd lp H70) as Lpd.
  destruct (linkorder_resolves_funct lp platform_displacement.prog platform_displacement._apply_platform_displacement platform_displacement.f_apply_platform_displacement Lpd ltac:(vm_compute; reflexivity)) as [bapd [Sapd Fapd]].
  destruct (linkorder_resolves_funct lp platform_displacement.prog platform_displacement._get_mario_pos platform_displacement.f_get_mario_pos Lpd ltac:(vm_compute; reflexivity)) as [bgmp [Sgmp Fgmp]].
  destruct (linkorder_resolves_funct lp platform_displacement.prog platform_displacement._set_mario_pos platform_displacement.f_set_mario_pos Lpd ltac:(vm_compute; reflexivity)) as [bsmp [Ssmp Fsmp]].
  destruct (uo70_cenv_obj_ms_ext lp H70) as [(co_obj & Cco & _ & _ & _ & _ & _ & Frd & _ & _) _].
  destruct (pd_union727_ok lp H70) as (co_u & Cu & Hs32 & Hf32).
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [platform_displacement.f_apply_mario_platform_displacement fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inv Hal end;
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Hx into Hb end.
  eapply pi_seq_norm in Hb; [| intros ? ? ? ? H0; inv H0; reflexivity].
  destruct Hb as (t_pl & t_r & le_pl & m_pl & Hs_pl & Hrest & ->); inv Hs_pl.
  match goal with Hv : eval_expr _ _ _ _ (Evar platform_displacement._gMarioPlatform _) _ |- _ =>
    eapply pi_eval_gvar_load in Hv; [rewrite Lp in Hv; inv Hv | exact (PTree.gempty _ _) | exact Sp | reflexivity] end.
  eapply pi_seq_norm in Hrest; [| intros ? ? ? ? H0; destruct (pi_ampd_cond_noop _ _ _ _ _ _ _ H0) as [-> _]; reflexivity].
  destruct Hrest as (t_c & t_k & le_c & m_c & Hcond & Hcall & ->).
  destruct (pi_ampd_cond_noop _ _ _ _ _ _ _ Hcond) as (_ & -> & -> & Hpl_c).
  rewrite PTree.gss in Hpl_c.
  inv Hcall; destruct b;
  [| match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end;
     rewrite !E0_left; repeat split; try reflexivity; try apply Mem.unchanged_on_refl; auto ].
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with He : eval_expr _ _ _ _ (Evar platform_displacement._apply_platform_displacement _) _ |- _ =>
    pose proof (pi_eval_gfun _ _ _ _ _ _ _ _ (PTree.gempty _ _) Sapd (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fapd in Hf; inv Hf end.
  match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hal; match goal with Hal2 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
      inv Hal2; match goal with Hal3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  match goal with Hc1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc1; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end] end.
  match goal with Ht1 : eval_expr _ _ _ _ (Etempvar platform_displacement._platform _) _ |- _ =>
    inv Ht1; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end]; rewrite Hpl_c in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
  repeat match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbv [typeof sem_cast classify_cast typeconv remove_attributes tint tuint tptr Archi.ptr64] in Hca; inv Hca end.
  match goal with Hfa : eval_funcall _ _ _ (Internal platform_displacement.f_apply_platform_displacement) _ _ _ _ |- _ =>
    inv Hfa; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end end;
  cbn [platform_displacement.f_apply_platform_displacement fn_vars fn_params fn_temps fn_body fn_return] in *.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hbt; inv Hbt end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ ?m_fin |- _ =>
    assert (Hu_al : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool) m_pl m_fin)
      by (eapply pi_alloc_unch; [intros b _ [-> | ->]; assumption | exact Hal]);
    inversion Hal as [| ? ? ? ? ? ? ? ? ? A1 Hal1]; clear Hal;
    inversion Hal1 as [| ? ? ? ? ? ? ? ? ? A2 Hal2]; clear Hal1;
    inversion Hal2 as [| ? ? ? ? ? ? ? ? ? A3 Hal3]; clear Hal2;
    inversion Hal3 as [| ? ? ? ? ? ? ? ? ? A4 Hal4]; clear Hal3;
    inversion Hal4 as [| ? ? ? ? ? ? ? ? ? A5 Hal5]; clear Hal4;
    inversion Hal5 as [| ? ? ? ? ? ? ? ? ? A6 Hal6]; clear Hal5;
    inversion Hal6 as [| ? ? ? ? ? ? ? ? ? A7 Hal7]; clear Hal6;
    inversion Hal7 as [| ? ? ? ? ? ? ? ? ? A8 Hal8]; clear Hal7;
    inversion Hal8; clear Hal8;
    match type of A1 with Mem.alloc _ _ _ = (_, ?bb1) =>
    match type of A2 with Mem.alloc _ _ _ = (_, ?bb2) =>
    match type of A3 with Mem.alloc _ _ _ = (_, ?bb3) =>
    match type of A4 with Mem.alloc _ _ _ = (_, ?bb4) =>
    match type of A5 with Mem.alloc _ _ _ = (_, ?bb5) =>
    match type of A6 with Mem.alloc _ _ _ = (_, ?bb6) =>
    match type of A7 with Mem.alloc _ _ _ = (_, ?bb7) =>
    match type of A8 with Mem.alloc _ _ _ = (_, ?bb8) =>
      let Hfr := fresh "Hfr" in
      assert (Hfr : forall ma mb lo hi b_old b_new, Mem.alloc ma lo hi = (mb, b_new) -> Mem.valid_block ma b_old -> b_new <> b_old)
        by (intros ma mb lo hi b_old b_new Ha Hv E; subst b_old; exact (Mem.fresh_block_alloc _ _ _ _ _ Ha Hv));
      assert (Hnb8 : forall b, Mem.valid_block m_pl b -> bb1 <> b /\ bb2 <> b /\ bb3 <> b /\ bb4 <> b /\ bb5 <> b /\ bb6 <> b /\ bb7 <> b /\ bb8 <> b) by
        (intros b Hb;
         pose proof (Mem.valid_block_alloc _ _ _ _ _ A1 _ Hb) as H1a; pose proof (Mem.valid_block_alloc _ _ _ _ _ A2 _ H1a) as H2a;
         pose proof (Mem.valid_block_alloc _ _ _ _ _ A3 _ H2a) as H3a; pose proof (Mem.valid_block_alloc _ _ _ _ _ A4 _ H3a) as H4a;
         pose proof (Mem.valid_block_alloc _ _ _ _ _ A5 _ H4a) as H5a; pose proof (Mem.valid_block_alloc _ _ _ _ _ A6 _ H5a) as H6a;
         pose proof (Mem.valid_block_alloc _ _ _ _ _ A7 _ H6a) as H7a;
         exact (conj (Hfr _ _ _ _ _ _ A1 Hb) (conj (Hfr _ _ _ _ _ _ A2 H1a) (conj (Hfr _ _ _ _ _ _ A3 H2a) (conj (Hfr _ _ _ _ _ _ A4 H3a) (conj (Hfr _ _ _ _ _ _ A5 H4a) (conj (Hfr _ _ _ _ _ _ A6 H5a) (conj (Hfr _ _ _ _ _ _ A7 H6a) (Hfr _ _ _ _ _ _ A8 H7a)))))))));
      destruct (Hnb8 b_bm Hvb) as (Hxbm & Hybm & Hzbm & Hcobm & Hrobm & Hnobm & Hrotbm & Hmatbm);
      destruct (Hnb8 b_pool Hvp) as (Hxpl & Hypl & Hzpl & Hcopl & Hropl & Hnopl & Hrotpl & Hmatpl);
      destruct (Hnb8 b_d80 Hvb_d80) as (Hxd8 & Hyd8 & Hzd8 & _ & _ & _ & Hrotd8 & _);
      assert (Hxy : bb1 <> bb2) by (apply not_eq_sym; exact (Hfr _ _ _ _ _ _ A2 (Mem.valid_new_block _ _ _ _ _ A1)));
      assert (Hyz : bb2 <> bb3) by (apply not_eq_sym; exact (Hfr _ _ _ _ _ _ A3 (Mem.valid_new_block _ _ _ _ _ A2)));
      assert (Hxrot : bb1 <> bb7) by (apply not_eq_sym; exact (Hfr _ _ _ _ _ _ A7 (Mem.valid_block_alloc _ _ _ _ _ A6 _ (Mem.valid_block_alloc _ _ _ _ _ A5 _ (Mem.valid_block_alloc _ _ _ _ _ A4 _ (Mem.valid_block_alloc _ _ _ _ _ A3 _ (Mem.valid_block_alloc _ _ _ _ _ A2 _ (Mem.valid_new_block _ _ _ _ _ A1))))))));
      assert (Hyrot : bb2 <> bb7) by (apply not_eq_sym; exact (Hfr _ _ _ _ _ _ A7 (Mem.valid_block_alloc _ _ _ _ _ A6 _ (Mem.valid_block_alloc _ _ _ _ _ A5 _ (Mem.valid_block_alloc _ _ _ _ _ A4 _ (Mem.valid_block_alloc _ _ _ _ _ A3 _ (Mem.valid_new_block _ _ _ _ _ A2)))))));
      assert (Hzrot : bb3 <> bb7) by (apply not_eq_sym; exact (Hfr _ _ _ _ _ _ A7 (Mem.valid_block_alloc _ _ _ _ _ A6 _ (Mem.valid_block_alloc _ _ _ _ _ A5 _ (Mem.valid_block_alloc _ _ _ _ _ A4 _ (Mem.valid_new_block _ _ _ _ _ A3))))));
      assert (Ubm_al : Mem.unchanged_on (fun b _ => b = b_bm) m_pl m_fin) by (eapply Mem.unchanged_on_implies; [exact Hu_al | intros; left; assumption]);
      assert (Upl_al : Mem.unchanged_on (fun b _ => b = b_pool) m_pl m_fin) by (eapply Mem.unchanged_on_implies; [exact Hu_al | intros; right; assumption]);
      assert (Hld_pl : forall o v, Mem.load Mint32 m_pl b_pool o = Some v -> Mem.load Mint32 m_fin b_pool o = Some v)
        by (intros o v Hl; eapply Mem.load_unchanged_on; [exact Upl_al | intros; exact eq_refl | exact Hl])
    end end end end end end end end end.
  lazymatch goal with Hfr_l : Mem.free_list ?mp _ = Some ?mq |- _ =>
    assert (Ufr : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool) mp mq) by
      (eapply pi_free_unch; [| exact Hfr_l];
       intros b lo hi Hin o Hw; apply in_map_iff in Hin; destruct Hin as ([idx [bx0 tx0]] & Heq & Hin);
       cbn [block_of_binding] in Heq; inv Heq;
       pose proof (PTree.elements_complete _ _ _ Hin) as Hl;
       repeat (match type of Hl with (PTree.set ?k _ _) ! _ = Some _ =>
         destruct (peq idx k) as [-> | ?]; [rewrite PTree.gss in Hl; inv Hl; destruct Hw as [Hw | Hw]; solve [apply Hxbm in Hw; auto | apply Hybm in Hw; auto | apply Hzbm in Hw; auto | apply Hcobm in Hw; auto | apply Hrobm in Hw; auto | apply Hnobm in Hw; auto | apply Hrotbm in Hw; auto | apply Hmatbm in Hw; auto | apply Hxpl in Hw; auto | apply Hypl in Hw; auto | apply Hzpl in Hw; auto | apply Hcopl in Hw; auto | apply Hropl in Hw; auto | apply Hnopl in Hw; auto | apply Hrotpl in Hw; auto | apply Hmatpl in Hw; auto | contradiction] | rewrite PTree.gso in Hl by assumption] end);
       try (rewrite PTree.gempty in Hl; discriminate)) end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Hx into Hs_r0 end.
  eapply pi_seq_norm in Hs_r0; [| intros ? ? ? ? Hs0; inv Hs0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hs_r0 as (tr0 & t_r1 & le_r0 & m_r0 & Hr0 & Hs_r1 & ->).
  change (Int.repr 35) with (Int.repr (35 + 0)) in Hr0;
  eapply pd_rot_init_step in Hr0; [| pi_lkp | pi_lkp | exact Cco | exact Frd | exact Cu | exact Hs32 | lia | exact Hop | exact (Hld_pl _ _ Hav0)].
  destruct Hr0 as (_ & -> & Hst_r0 & ->).
  eapply pi_seq_norm in Hs_r1; [| intros ? ? ? ? Hs0; inv Hs0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hs_r1 as (tr1 & t_r2 & le_r1 & m_r1 & Hr1 & Hs_r2 & ->).
  change (Int.repr 36) with (Int.repr (35 + 1)) in Hr1;
  eapply pd_rot_init_step in Hr1; [| pi_lkp | pi_lkp | exact Cco | exact Frd | exact Cu | exact Hs32 | lia | exact Hop
     | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r0); [exact (Hld_pl _ _ Hav1) | left; exact (not_eq_sym Hrotpl)]].
  destruct Hr1 as (_ & -> & Hst_r1 & ->).
  eapply pi_seq_norm in Hs_r2; [| intros ? ? ? ? Hs0; inv Hs0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hs_r2 as (tr2 & t_r3 & le_r2 & m_r2 & Hr2 & Hs_isM1 & ->).
  change (Int.repr 37) with (Int.repr (35 + 2)) in Hr2;
  eapply pd_rot_init_step in Hr2; [| pi_lkp | pi_lkp | exact Cco | exact Frd | exact Cu | exact Hs32 | lia | exact Hop
     | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r1); [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r0); [exact (Hld_pl _ _ Hav2) | left; exact (not_eq_sym Hrotpl)] | left; exact (not_eq_sym Hrotpl)]].
  destruct Hr2 as (_ & -> & Hst_r2 & ->).
  assert (U_r : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool) m1 m_r2)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_r0 | intros i _ [Hb0 | Hb0]; [exact (Hrotbm Hb0) | exact (Hrotpl Hb0)]] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_r1 | intros i _ [Hb0 | Hb0]; [exact (Hrotbm Hb0) | exact (Hrotpl Hb0)]] |];
        eapply Mem.store_unchanged_on; [exact Hst_r2 | intros i _ [Hb0 | Hb0]; [exact (Hrotbm Hb0) | exact (Hrotpl Hb0)]]).
  eapply pi_seq_norm in Hs_isM1; [| intros ? ? ? ? Hs0; inv Hs0;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._isMario _) _ |- _ =>
      inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
      match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => repeat (rewrite PTree.gso in Hlk by (apply Pos.eqb_neq; vm_compute; reflexivity)); rewrite PTree.gss in Hlk; inv Hlk end end;
    match goal with Hb0 : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb0; inv Hb0 end; cbn iota in *;
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
      inv Hbr; [match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; reflexivity end
               | match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha0; contradiction end] end].
  destruct Hs_isM1 as (t_g1 & t_xz & le_g1 & m_g1 & HisM1 & Hs_xz & ->).
  inv HisM1; match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._isMario _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => repeat (rewrite PTree.gso in Hlk by (apply Pos.eqb_neq; vm_compute; reflexivity)); rewrite PTree.gss in Hlk; inv Hlk end end.
  match goal with Hb0 : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb0; inv Hb0 end; cbn iota in *.
  match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
    inv Hbr; [| match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha0; contradiction end];
    match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Ha0; inv Hc0 end end.
  lazymatch goal with Hl0 : eval_lvalue _ _ _ _ (Evar platform_displacement._D_8032FEC0 _) _ _ _ |- _ =>
    let Hloc := fresh "Hloc" in let Hof := fresh "Hof" in let Hbf := fresh "Hbf" in
    eapply pi_eval_gvar_lval in Hl0; [destruct Hl0 as (Hloc & Hof & Hbf) | pi_gnone | exact Sd80];
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      rewrite Hloc, Hof, Hbf in Has;
      inv Has; [| cbn [typeof access_mode] in *; discriminate];
      unfold Mem.storev in *;
      match goal with Hst : Mem.store _ _ _ (Ptrofs.unsigned Ptrofs.zero) _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hst end end end.
  lazymatch goal with He0 : eval_expr _ _ _ _ (Evar platform_displacement._get_mario_pos _) _ |- _ =>
    eapply pi_eval_gfun in He0; [subst | pi_gnone | exact Sgmp | exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl)))] end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with Hf0 : Genv.find_funct _ _ = Some _ |- _ => rewrite Fgmp in Hf0; inv Hf0 end.
  match goal with Hal0 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hal0; match goal with Hal2 : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
      inv Hal2; match goal with Hal3 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
        inv Hal3; match goal with Hal4 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal4 end end end end.
  match goal with He0 : eval_expr _ _ _ _ (Eaddrof (Evar platform_displacement._x tfloat) _) _ |- _ => eapply pd_eval_local_addrof in He0; [subst | pi_lkp] end.
  match goal with He0 : eval_expr _ _ _ _ (Eaddrof (Evar platform_displacement._y tfloat) _) _ |- _ => eapply pd_eval_local_addrof in He0; [subst | pi_lkp] end.
  match goal with He0 : eval_expr _ _ _ _ (Eaddrof (Evar platform_displacement._z tfloat) _) _ |- _ => eapply pd_eval_local_addrof in He0; [subst | pi_lkp] end.
  repeat match goal with Ev : _ = Vptr _ _ |- _ => subst end.
  repeat match goal with Hc : sem_cast (Vptr _ _) _ (tptr tfloat) _ = Some _ |- _ =>
    cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hc; inv Hc end.
  lazymatch goal with Hst_d8 : Mem.store _ m_r2 b_d80 0 _ = Some ?md, Hfg : eval_funcall _ _ ?md (Internal platform_displacement.f_get_mario_pos) [Vptr ?bx0 _; Vptr ?by0' _; Vptr ?bz0 _] _ _ _ |- _ =>
    assert (U_d8 : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool \/ b = b6) m_r2 md)
      by (eapply Mem.store_unchanged_on; [exact Hst_d8 | intros i _ [Hb0 | [Hb0 | Hb0]]; [exact (Hdb Hb0) | exact (Hdp Hb0) | exact (Hrotd8 (eq_sym Hb0))]]);
    destruct (op_full70_get_mario_pos_spec lp b_bm bx0 Ptrofs.zero by0' Ptrofs.zero bz0 Ptrofs.zero md _ _ _ H70 Sbm Hxbm Hybm Hzbm Hxy Hyz Hfg) as (-> & Ugmp_W & Hgmp_y);
    assert (U_gmp : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool \/ b = b6) md m_g1)
      by (apply Ugmp_W; [intros _ [Hb0 | [Hb0 | Hb0]]; [exact (Hxbm Hb0) | exact (Hxpl Hb0) | exact (Hxrot Hb0)]
                        | intros _ [Hb0 | [Hb0 | Hb0]]; [exact (Hybm Hb0) | exact (Hypl Hb0) | exact (Hyrot Hb0)]
                        | intros _ [Hb0 | [Hb0 | Hb0]]; [exact (Hzbm Hb0) | exact (Hzpl Hb0) | exact (Hzrot Hb0)]]) end.
  eapply pi_seq_norm in Hs_xz; [| intros ? ? ? ? Hs0; inv Hs0;
    [ match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hq; [match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha0; reflexivity end
                | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; contradiction end] end
    | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; contradiction end ]].
  destruct Hs_xz as (tx & t_z & le_x & m_x & Hs_x & Hs_z & ->).
  eapply pi_add_vel_step in Hs_x; [| pi_lkp | pi_lkp | exact Cco | exact Frd | exact Cu | exact Hf32 | lia | apply Pos.eqb_neq; vm_compute; reflexivity].
  destruct Hs_x as (_ & -> & fx1 & fx2 & Lx1 & Hst_x & ->).
  eapply pi_seq_norm in Hs_z; [| intros ? ? ? ? Hs0; inv Hs0;
    [ match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hq; [match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha0; reflexivity end
                | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; contradiction end] end
    | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; contradiction end ]].
  destruct Hs_z as (tz & t_rot & le_z & m_z & Hs_z0 & Hs_rot & ->).
  eapply pi_add_vel_step in Hs_z0; [| pi_lkp | pi_lkp | exact Cco | exact Frd | exact Cu | exact Hf32 | lia | apply Pos.eqb_neq; vm_compute; reflexivity].
  destruct Hs_z0 as (_ & -> & fz1 & fz2 & Lz1 & Hst_z & ->).
  assert (U_xz : Mem.unchanged_on (fun b _ => b = b_bm \/ b = b_pool \/ b = b0 \/ b = b6) m_g1 m_z)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_x | intros i _ [-> | [-> | [-> | ->]]]; auto] |];
        eapply Mem.store_unchanged_on; [exact Hst_z | intros i _ [-> | [-> | [-> | ->]]]; auto]).
  assert (Lrot : forall k, 0 <= k <= 2 -> Mem.load Mint16signed m_z b6 (2 * k) = Some (Vint Int.zero)).
  { intros k Hk.
    eapply Mem.load_unchanged_on; [exact U_xz | intros ? _; cbn; auto 10 |].
    eapply Mem.load_unchanged_on; [exact U_gmp | intros ? _; cbn; auto 10 |].
    eapply Mem.load_unchanged_on; [exact U_d8 | intros ? _; cbn; auto 10 |].
    destruct Hk as [Hk0 Hk2]; assert (k = 0 \/ k = 1 \/ k = 2) as [-> | [-> | ->]] by lia;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r2); [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r1); [pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_r0) as L; cbn in L; exact L | right; left; change (size_chunk Mint16signed) with 2; lia] | right; left; change (size_chunk Mint16signed) with 2; lia]
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_r2); [pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_r1) as L; cbn in L; exact L | right; left; change (size_chunk Mint16signed) with 2; lia]
    | pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_r2) as L; cbn in L; exact L ]. }
  inv Hs_rot; [| match goal with Hrc0 : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
    inv Hrc0; [ match goal with Hsk0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _,
                                Hr0' : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
                  exfalso; eapply pi_rot_check_zero in Hr0'; [| pi_lkp | exact Lrot | pi_lkp];
                  destruct Hr0' as (_ & _ & _ & Ht2_0 & _);
                  inv Hsk0;
                  match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
                    inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end]; rewrite Ht2_0 in *; match goal with E : Some _ = Some _ |- _ => inv E end end;
                  match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end;
                  cbn iota in *;
                  match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; contradiction end end
              | match goal with Hr0' : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
                  eapply pi_rot_check_zero in Hr0'; [destruct Hr0' as [? _]; congruence | pi_lkp | exact Lrot | pi_lkp] end ] end].
  match goal with Hrc0 : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
    inv Hrc0; [| match goal with Hr0' : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      eapply pi_rot_check_zero in Hr0'; [destruct Hr0' as [? _]; contradiction | pi_lkp | exact Lrot | pi_lkp] end] end.
  match goal with Hr0' : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
    eapply pi_rot_check_zero in Hr0'; [| pi_lkp | exact Lrot | pi_lkp];
    destruct Hr0' as (_ & -> & -> & Ht2_0 & HisM_1) end.
  match goal with Hsk : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
    inv Hsk;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
      inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end]; rewrite Ht2_0 in *; match goal with E : Some _ = Some _ |- _ => inv E end end;
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end;
    cbn iota in *;
    match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end end.
  match goal with Hs_smp : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._isMario tuint) _ _) _ _ _ _ |- _ =>
    inv Hs_smp;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._isMario _) _ |- _ =>
      inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end]; rewrite HisM_1 in *; match goal with E : Some _ = Some _ |- _ => inv E end end;
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end;
    cbn iota in * end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Scall _ _ _)))) _ _ _ _ |- _ =>
    inv Hc; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end];
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hr1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv Hs1; inv Hr1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end];
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hr2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        inv Hs2; inv Hr2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end];
        match goal with Hs3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hsc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hs3; inv Hsc end end end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar platform_displacement._set_mario_pos _) ?vv |- _ =>
    eapply pi_eval_gfun in He; [| pi_gnone | exact Ssmp | exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl)))];
    match goal with Hf : Genv.find_funct _ vv = Some ?ff |- _ => is_var ff; rewrite He, Fsmp in Hf; inv Hf end end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hal; match goal with Hal2 : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
      inv Hal2; match goal with Hal3 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
        inv Hal3; match goal with Hal4 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal4 end end end end.
  match goal with Ey : eval_expr _ _ _ _ (Evar platform_displacement._y tfloat) _ |- _ =>
    eapply pd_eval_local_var_load in Ey; [rename Ey into Ly_arg | pi_lkp | reflexivity] end.
  lazymatch goal with Hfs : eval_funcall _ _ _ (Internal platform_displacement.f_set_mario_pos) _ _ _ _ |- _ =>
    pose proof (op_full70_set_mario_pos_spec _ _ _ _ _ _ _ _ _ H70 Sbm Hfs) as (Ht_s & Usmp & _ & Hsmp_y & _) end.
  assert (Hup_all : Mem.unchanged_on (fun b _ => b = b_pool) m_pl m')
    by (eapply Mem.unchanged_on_trans; [exact Upl_al |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_r | intros; cbn in *; auto 5] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_d8 | intros; cbn in *; auto 5] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_gmp | intros; cbn in *; auto 5] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_xz | intros; cbn in *; auto 5] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Usmp | intros; cbn in *; left; congruence] |];
        eapply Mem.unchanged_on_implies; [exact Ufr | intros; cbn in *; auto 5]).
  assert (Hubm_all : Mem.unchanged_on (fun b o => b = b_bm /\ (o < 60 \/ 72 <= o)) m_pl m')
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Ubm_al | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_r | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_d8 | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_gmp | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact U_xz | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Usmp | intros; cbn in *; tauto] |];
        eapply Mem.unchanged_on_implies; [exact Ufr | intros; cbn in *; tauto]).
  rewrite ?Ht_s, !E0_left; split; [reflexivity | split; [exact Hup_all | split; [exact Hubm_all | split; [| split; [| split]]]]].
  - intros py Lpy.
    assert (Lpy_r : Mem.load Mfloat32 m1 b_bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact Ubm_al | intros ? _; cbn; reflexivity | exact Lpy]).
    assert (Lpy_r2 : Mem.load Mfloat32 m_r2 b_bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact U_r | intros ? _; cbn; auto 10 | exact Lpy_r]).
    assert (Lpy_d : Mem.load Mfloat32 m3 b_bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact U_d8 | intros ? _; cbn; auto 10 | exact Lpy_r2]).
    specialize (Hgmp_y py Lpy_d); rewrite Ptrofs.unsigned_zero in Hgmp_y.
    assert (Lpy_z : Mem.load Mfloat32 m6 b0 0 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact U_xz | intros ? _; cbn; auto 10 | exact Hgmp_y]).
    rewrite Lpy_z in Ly_arg; inv Ly_arg.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._t'10 _) _ |- _ =>
      inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end];
      match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => repeat (first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by (apply Pos.eqb_neq; vm_compute; reflexivity)]) end end.
    match goal with Hca : sem_cast (Vsingle py) _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end.
    specialize (Hsmp_y py eq_refl).
    eapply Mem.load_unchanged_on; [exact Ufr | intros ? _; cbn; auto 10 | exact Hsmp_y].
  - intros act Lact; eapply Mem.load_unchanged_on; [exact Hubm_all | intros i Hi; split; [reflexivity | left; change (size_chunk Mint32) with 4 in Hi; lia] | exact Lact].
  - intros fa Lfa; eapply Mem.load_unchanged_on; [exact Hubm_all | intros i Hi; split; [reflexivity | left; change (size_chunk Mint16signed) with 2 in Hi; lia] | exact Lfa].
  - intros ist List; eapply Mem.load_unchanged_on; [exact Hup_all | intros; reflexivity | exact List].
Qed.
