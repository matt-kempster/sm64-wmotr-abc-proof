(* OpCoreMarioStepC2.v -- 70-TU `ClightBigstep` Contract for `MAS.f_perform_water_step`
   (full framing preserving `vel[0,2]/forwardVel/slideVel/faceAngle/action/waterLevel` +
   exact 4-case `py'` postcondition + Tunnel Airlock `< -3712` seal). 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia Lra. Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision mario_actions_submerged.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBTopSpec OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpMarioStep OpQuarterStepAndPlatform OpClightStepHelpers OpClightStepLoops OpCoreSurfCollA OpCoreSurfCollB OpCoreSurfCollC OpCoreMarioStep0 OpCoreMarioStepC.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog mario_actions_submerged.prog prog_comp_env jrb_linked_full_70.
Module M := mario. Module MS := mario_step. Module MU := math_util. Module SC := surface_collision. Module MAS := mario_actions_submerged.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. Unconditional Generic-`ge` Write-Set for `MU.f_vec3f_copy` (0 source load hyps!) *)
Lemma vec3f_copy_writes_only :
  forall ge m b_d o_d v_s t m' vres,
    Mem.valid_block m b_d ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3f_copy) [Vptr b_d o_d; v_s] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m m'.
Proof.
  intros ge m b_d o_d v_s t m' vres Hvb_d Hfc; inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MU.f_vec3f_copy create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables ge empty_env m (fn_vars MU.f_vec3f_copy) e1 m1) by exact Ha;
    cbn [fn_vars MU.f_vec3f_copy] in Ha; inv Ha; lazymatch goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  lazymatch goal with Hal : Mem.alloc m 0 _ = (?mA, ?bl) |- _ =>
    assert (Hfr : ~ Mem.valid_block m bl) by (eapply Mem.fresh_block_alloc; exact Hal);
    assert (Hne : bl <> b_d) by (intros ->; exact (Hfr Hvb_d));
    rename mA into m_al, bl into b_loc, Hal into Hal_l end.
  assert (Hu_al : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m m_al) by (eapply cl_unch_weaken; [eapply Mem.alloc_unchanged_on; exact Hal_l | intros ? ? [Hv _] _; exact Hv]).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MU.f_vec3f_copy) _ _ _ _ |- _ => cbn [fn_body MU.f_vec3f_copy] in Hx end.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar MU._dest _) _) _) _ _ _ _ |- _ => inv_sseq Hsq; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ Out_normal |- _ => inv Ha end end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E; try rename loc into b_loc end | rewrite PTree.gss in *; discriminate] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ => apply cl_eval_temp_inv in He; sc_ptree_in He; injection He as <-; clear He end.
  lazymatch goal with Hcs : Cop.sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end);
    lazymatch goal with Ham : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham; inv Ham end;
    lazymatch goal with Hst : Mem.storev _ _ _ _ = Some ?m1 |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0; cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) _ _ _ _ _ _ Hst (fun _ _ H => Hfr (proj1 H))) as Hu0; clear Hst end end.
  assert (Hstep : forall le0 m0 tid_p tid_v idx s_rhs t0 le_o m_o out0,
    Mem.load Mptr m0 b_loc 0 = Some (Vptr b_d o_d) -> tid_v <> tid_p ->
    exec_stmt function_entry2 ge (PTree.set MU._dest (b_loc, tptr tfloat) empty_env) le0 m0
      (Ssequence (Sset tid_p (Evar MU._dest (tptr tfloat)))
        (Ssequence (Sset tid_v s_rhs) (Sassign (Ederef (Ebinop Oadd (Etempvar tid_p (tptr tfloat)) (Econst_int idx tint) (tptr tfloat)) tfloat) (Etempvar tid_v tfloat))))
      t0 le_o m_o out0 ->
    t0 = E0 /\ out0 = Out_normal /\ Mem.load Mptr m_o b_loc 0 = Some (Vptr b_d o_d) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m0 m_o).
  { intros le0 m0 tid_p tid_v idx s_rhs t0 le_o m_o out0 Hld Hne_t Hxs; inv_sseq Hxs.
    lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sset tid_p _) _ _ _ Out_normal, Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset tid_v _) _) _ _ _ _ |- _ =>
      inv Hs1; inv_sseq Hsq; lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset tid_v _) _ _ _ Out_normal, Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs2; inv Ha end end.
    lazymatch goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
      inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite PTree.gss in *; discriminate] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end); cbn [access_mode tptr tfloat tarray tshort tint] in *; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; cbn [Mem.loadv] in *; rewrite Ptrofs.unsigned_zero, Hld in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end end.
    lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ =>
      inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [| lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl2 end];
        lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid_p _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gso, PTree.gss in Ht by exact (not_eq_sym Hne_t); inv Ht end;
        lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl3 end] end;
        lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ => cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int Cop.classify_add tptr tfloat tint sizeof Archi.ptr64] in Hbo; inv Hbo end end end.
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Has; inv Has; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end);
      lazymatch goal with Ham : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham; inv Ham end;
      lazymatch goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | split; [reflexivity | split; [eapply Mem.load_store_other in Hst; [rewrite Hld in Hst; exact Hst | left; exact Hne] | eapply Mem.store_unchanged_on; [exact Hst | intros _ _ [_ Hnb]; exact (Hnb eq_refl)]]]] end end. }
  do 3 (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Evar MU._dest _)) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply Hstep in H1; [destruct H1 as (_ & Hno & _); contradiction | eassumption | cl_ident_neq] end];
    lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ =>
      let Hl := fresh "Hloc" in let Hu := fresh "Hu" in
      eapply Hstep in H1; [destruct H1 as (-> & _ & Hl & Hu) | eassumption | cl_ident_neq] end end).
  lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity |].
  eapply core70_alloc_free_fresh_unch; [intros ? ? [Hv _]; exact Hv | exact Hal_c | eapply cl_unch_trans; [exact Hu0 | eapply cl_unch_trans; [exact Hu | eapply cl_unch_trans; [exact Hu1 | exact Hu2]]] | eassumption].
Qed.

(* 2. Static Framing of `MAS.f_perform_water_step` Prefix (Steps 2-6: `vec3f_copy` -> `waterLevel - 80` clamp) *)
Fixpoint pws_pre_ok (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset id _ => negb (Pos.eqb id MAS._m) && negb (Pos.eqb id MAS._marioObj)
  | Sassign (Ederef (Ebinop Oadd (Evar id (Tarray _ _ _)) idx _) _) _ =>
      Pos.eqb id MAS._nextPos && match typeof idx with Tint _ _ _ => true | _ => false end
  | Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar id _) (Tstruct sid _)) fid (Tarray (Tfloat F32 _) _ _)) (Econst_int n (Tint I32 Signed _)) _) (Tfloat F32 _)) _ =>
      Pos.eqb id MAS._m && Pos.eqb sid MAS._MarioState && Pos.eqb fid MAS._vel && Z.eqb (Int.signed n) 1
  | Scall None (Evar fid (Tfunction _ _ _)) [a0; a1] =>
      if Pos.eqb fid MAS._vec3f_copy then
        match a0 with Evar aid (Tarray _ _ _) => Pos.eqb aid MAS._step | _ => false end
      else if Pos.eqb fid MAS._apply_water_current then
        match a0, a1 with Etempvar mid (Tpointer _ _), Evar aid (Tarray _ _ _) => Pos.eqb mid MAS._m && Pos.eqb aid MAS._step | _, _ => false end
      else false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => pws_pre_ok s1 && pws_pre_ok s2
  | _ => false
  end.

Local Lemma exec_pws_pre_ok :
  forall lp b_save bm b_pool b_np b_step e le m s t le' m' out,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    e ! MAS._nextPos = Some (b_np, tarray tfloat 3) -> e ! MAS._step = Some (b_step, tarray tfloat 3) ->
    e ! MAS._vec3f_copy = None -> e ! MAS._apply_water_current = None ->
    Mem.valid_block m b_step -> le ! MAS._m = Some (Vptr bm Ptrofs.zero) ->
    pws_pre_ok s = true ->
    exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' ! MAS._m = Some (Vptr bm Ptrofs.zero) /\ le' ! MAS._marioObj = le ! MAS._marioObj /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ b <> b_step /\ b <> b_np /\ (b <> bm \/ o < 76 \/ 80 <= o)) m m'.
Proof.
  intros lp b_save bm b_pool b_np b_step e le m s t le' m' out H70 Habi Henp Hest Hevc Heawc Hvb_st Hlem Hok Hx.
  pose proof (jrb_full70_cenv_has_mario_step lp H70) as Hce.
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&(b_vc&Hsym_vc&Hfd_vc)&_&_&_&_&_&(b_awc&Hsym_awc&Hfd_awc)).
  revert Hvb_st Hlem Hok; induction Hx; intros Hvb_st Hlem Hok; cbn [pws_pre_ok] in Hok; try discriminate Hok.
  - split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | apply cl_unch_refl]]]].
  - destruct a1; try discriminate Hok; destruct a1; try discriminate Hok; destruct b; try discriminate Hok.
    destruct a1_1; try discriminate Hok.
    + destruct t1; try discriminate Hok; apply andb_prop in Hok as [Hid Hidx]; apply Pos.eqb_eq in Hid; subst i.
      inv H; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hv : eval_expr _ _ _ _ (Evar MAS._nextPos _) _ |- _ =>
          inv Hv; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._nextPos _) _ _ _ |- _ => inv Hl; [rewrite Henp in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite Henp in *; discriminate] end;
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end;
        lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr _ Ptrofs.zero) _ ?vv _ _ = Some _ |- _ =>
          destruct (typeof a1_2); try discriminate Hidx; destruct i; destruct vv; cbn [typeof tarray tfloat Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int Archi.ptr64] in Hbo;
          try discriminate Hbo; inv Hbo end end;
      (inv H2; [lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | eapply Mem.store_unchanged_on; [exact Hs | intros _ _ (_ & _ & Hnb & _); exact (Hnb eq_refl)]]]]] end
              | split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | eapply Mem.storebytes_unchanged_on; [eassumption | intros _ _ (_ & _ & Hnb & _); exact (Hnb eq_refl)]]]]] ]).
    + destruct a1_1; try discriminate Hok; destruct a1_1; try discriminate Hok; destruct t2; try discriminate Hok; destruct t1; try discriminate Hok; destruct t1; try discriminate Hok; destruct f; try discriminate Hok; destruct a1_2; try discriminate Hok; destruct t1; try discriminate Hok; destruct i3; try discriminate Hok; destruct s; try discriminate Hok; destruct t; try discriminate Hok; destruct f; try discriminate Hok.
      apply andb_prop in Hok as [H123 Hn]; apply andb_prop in H123 as [H12 Hfid]; apply andb_prop in H12 as [Hid Hsid]; apply Pos.eqb_eq in Hid; apply Pos.eqb_eq in Hsid; apply Pos.eqb_eq in Hfid; apply Z.eqb_eq in Hn; subst i0 i1 i;
      replace i2 with (Int.repr 1) in * by (rewrite <- Hn, Int.repr_signed; reflexivity).
      inv H; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hf : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._vel _) _ |- _ =>
          inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ MAS._vel _) _ _ _ |- _ => inv Hl; [| discriminate] end;
          lazymatch goal with He2 : eval_expr _ _ _ _ (Ederef (Etempvar MAS._m _) _) _ |- _ =>
            inv He2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar MAS._m _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hlem in Ht; inv Ht end end;
            lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end;
          destruct Hce as ([co0 [Hco [Hmem Hfog]]] & _); lazymatch goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
          lazymatch goal with Ec : (genv_cenv _) ! MAS._MarioState = Some _ |- _ => change MAS._MarioState with MS._MarioState in Ec; rewrite Hco in Ec; inv Ec end;
          destruct ms_offsets_exact as (_&_&_&_&_&_&_&Hvel&_ );
          lazymatch goal with Ef : field_offset _ MAS._vel _ = OK _ |- _ => rewrite Hmem in Ef; change MAS._vel with MS._vel in Ef; rewrite (Hfog _ _ Hvel) in Ef; inv Ef end;
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end;
        lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end;
        lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
          cbn [typeof tarray tfloat tint Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int Archi.ptr64 sizeof] in Hbo; inv Hbo end end.
      inv H2; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end).
      lazymatch goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham; inv Ham end.
      lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hs;
        lazymatch type of Hs with Mem.store _ _ _ (Ptrofs.unsigned ?o76) _ = Some _ =>
          replace (Ptrofs.unsigned o76) with 76 in Hs by (vm_compute; reflexivity) end;
        split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | eapply Mem.store_unchanged_on; [exact Hs | intros j Hj (_ & _ & _ & [Hnb | [Hlo | Hhi]]); [exact (Hnb eq_refl) | cbn [size_chunk] in Hj; lia | cbn [size_chunk] in Hj; lia]]]]]] end.
  - apply andb_prop in Hok as [Hn1 Hn2]; apply negb_true_iff, Pos.eqb_neq in Hn1; apply negb_true_iff, Pos.eqb_neq in Hn2.
    split; [reflexivity | split; [reflexivity | split; [rewrite PTree.gso; [exact Hlem | exact (not_eq_sym Hn1)] | split; [rewrite PTree.gso; [reflexivity | exact (not_eq_sym Hn2)] | apply cl_unch_refl]]]].
  - destruct optid; try discriminate Hok; destruct a; try discriminate Hok;
    lazymatch goal with He : eval_expr _ _ _ _ (Evar ?fid ?tf) _ |- _ =>
      destruct tf; try discriminate Hok; destruct al as [| a0 [| a1 [|]]]; try discriminate Hok;
      cbv iota in Hok; destruct (Pos.eqb fid MAS._vec3f_copy) eqn:Evc end.
    + destruct a0; try discriminate Hok;
      lazymatch type of Hok with context [match ?ta with Tarray _ _ _ => _ | _ => _ end] =>
        destruct ta; try discriminate Hok end;
      apply Pos.eqb_eq in Evc; subst i; apply Pos.eqb_eq in Hok; subst i0.
      inv H0; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._vec3f_copy _) _ _ _ |- _ => inv Hl; [rewrite Hevc in *; discriminate |] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
      lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_copy with MU._vec3f_copy in Hs; rewrite Hsym_vc in Hs; inv Hs end;
      rewrite Hfd_vc in H2; inv H2; cbn [type_of_fundef MU.f_vec3f_copy fn_params fn_return fn_callconv type_of_params] in H3; inv H3.
      inv H1; lazymatch goal with Ha1 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha1; lazymatch goal with Ha2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha2 end end.
      lazymatch goal with He0 : eval_expr _ _ _ _ (Evar MAS._step _) _ |- _ =>
        inv He0; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._step _) _ _ _ |- _ => inv Hl; [rewrite Hest in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite Hest in *; discriminate] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end.
      lazymatch goal with Hcs : Cop.sem_cast (Vptr _ Ptrofs.zero) _ _ _ = Some _ |- _ => cbn [typeof tarray tfloat tptr Cop.sem_cast Cop.classify_cast Archi.ptr64] in Hcs; inv Hcs end.
      lazymatch goal with Hfc_ : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ _ _ |- _ =>
        destruct (vec3f_copy_writes_only _ _ _ _ _ _ _ _ Hvb_st Hfc_) as [-> Hu_c] end;
      split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | eapply cl_unch_weaken; [exact Hu_c | intros ? ? (Hv & Hns & _) _; exact (conj Hv Hns)]]]]].
    + destruct (Pos.eqb i MAS._apply_water_current) eqn:Eawc; [| discriminate Hok];
      destruct a0; try discriminate Hok;
      lazymatch type of Hok with context [match ?tp with Tpointer _ _ => _ | _ => _ end] =>
        destruct tp; try discriminate Hok end;
      destruct a1; try discriminate Hok;
      lazymatch type of Hok with context [match ?ta with Tarray _ _ _ => _ | _ => _ end] =>
        destruct ta; try discriminate Hok end;
      apply Pos.eqb_eq in Eawc; subst i; apply andb_prop in Hok as [Hmid Haid]; apply Pos.eqb_eq in Hmid; apply Pos.eqb_eq in Haid; subst i0 i1.
      inv H0; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._apply_water_current _) _ _ _ |- _ => inv Hl; [rewrite Heawc in *; discriminate |] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
      lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym_awc in Hs; inv Hs end;
      rewrite Hfd_awc in H2; inv H2; cbn [type_of_fundef MAS.f_apply_water_current fn_params fn_return fn_callconv type_of_params] in H3; inv H3.
      inv H1; lazymatch goal with Ha1 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha1; lazymatch goal with Ha2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha2 end end.
      lazymatch goal with He0 : eval_expr _ _ _ _ (Etempvar MAS._m _) _ |- _ => apply cl_eval_temp_inv in He0; rewrite Hlem in He0; inv He0 end.
      lazymatch goal with He1 : eval_expr _ _ _ _ (Evar MAS._step _) _ |- _ =>
        inv He1; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._step _) _ _ _ |- _ => inv Hl; [rewrite Hest in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite Hest in *; discriminate] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end.
      repeat match goal with Hcs : Cop.sem_cast (Vptr _ Ptrofs.zero) _ _ _ = Some _ |- _ => cbn [typeof tarray tfloat tptr Cop.sem_cast Cop.classify_cast Archi.ptr64] in Hcs; inv Hcs end.
      lazymatch goal with Hfc_ : eval_funcall _ _ _ (Internal MAS.f_apply_water_current) _ _ _ _ |- _ =>
        destruct (op_core70_apply_water_current_writes_only lp b_save bm b_pool _ _ _ _ _ _ H70 Habi Hfc_) as [-> Hu_a] end;
      split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [reflexivity | eapply cl_unch_weaken; [exact Hu_a | intros ? ? (_ & Hns & _) _; exact Hns]]]]].
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHx1 Henp Hest Hevc Heawc Hvb_st Hlem H1) as (-> & _ & Hlem1 & Hmo1 & Hu1).
    assert (Hvb_st1 : Mem.valid_block m1 b_step) by (eapply Mem.valid_block_unchanged_on; [exact Hu1 | exact Hvb_st]).
    destruct (IHHx2 Henp Hest Hevc Heawc Hvb_st1 Hlem1 H2) as (-> & -> & Hlem2 & Hmo2 & Hu2).
    split; [reflexivity | split; [reflexivity | split; [exact Hlem2 | split; [rewrite Hmo2, Hmo1; reflexivity | eapply cl_unch_trans; [exact Hu1 | eapply cl_unch_weaken; [exact Hu2 | intros ? ? (Hv & R) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu1 | exact Hv] | exact R]]]]]]].
  - apply andb_prop in Hok as [H1 _]; destruct (IHHx Henp Hest Hevc Heawc Hvb_st Hlem H1) as (_ & Ho & _); contradiction.
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHx Henp Hest Hevc Heawc Hvb_st Hlem H1) | exact (IHHx Henp Hest Hevc Heawc Hvb_st Hlem H2)].
Qed.

(* 3. 70-TU `MAS.f_perform_water_step`: Full Framing + Exact 4-Case `py'` *)
Definition pws_bm_preserved (ge : genv) (m : mem) (bm b_mo : block) (b : block) (o : Z) : Prop :=
  Mem.valid_block m b /\ b <> b_mo /\
  (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
  (b <> bm \/ o < 60 \/ (72 <= o < 76) \/ (80 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o).

Theorem op_core70_perform_water_step_exact :
  forall lp b_save bm b_pool b_mo b_nc m py t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m) ->
    Mem.valid_block m bm -> Mem.valid_block m b_mo -> b_mo <> bm ->
    Mem.load Mptr m bm 136 = Some (Vptr b_mo Ptrofs.zero) ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some bm -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAS.f_perform_water_step) [Vptr bm Ptrofs.zero] t m' vres ->
    t = E0 /\ Mem.unchanged_on (pws_bm_preserved (globalenv lp) m bm b_mo) m m' /\
    exists b_np m_pre m_al1 m_al2 b_cl b_fl m_rwr m_ff m_vfc nx1 ny1 nz1 fl_h ceil_h py',
      ~ Mem.valid_block m b_np /\ Mem.valid_block m_pre b_np /\
      Mem.alloc m_pre 0 4 = (m_al1, b_cl) /\ Mem.alloc m_al1 0 4 = (m_al2, b_fl) /\
      (exists v_r, eval_funcall function_entry2 (globalenv lp) m_al2 (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_np Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))] E0 m_rwr v_r) /\
      Mem.load Mfloat32 m_ff b_np 0 = Some (Vsingle nx1) /\ Mem.load Mfloat32 m_ff b_np 8 = Some (Vsingle nz1) /\
      eval_funcall function_entry2 (globalenv lp) m_rwr (Internal SC.f_find_floor) [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] E0 m_ff (Vsingle fl_h) /\
      eval_funcall function_entry2 (globalenv lp) m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_np Ptrofs.zero; Vsingle fl_h; Vptr b_cl Ptrofs.zero] E0 m_vfc (Vsingle ceil_h) /\
      Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o) /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_ff /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      (py' = py \/ (py' = ny1 /\ Float32.cmp Cge (Float32.sub ceil_h ny1) CKS_F32_160 = true) \/ py' = Float32.sub ceil_h CKS_F32_160 \/ (py' = fl_h /\ Float32.cmp Clt (Float32.sub ceil_h fl_h) CKS_F32_160 = false)).
Proof.
  intros lp b_save bm b_pool b_mo b_nc m py t m' vres H70 Habi Hgv Hvb_bm Hvb_mo Hmo_bm Hmo_ld Hsym_nc Hbm_gl Hpy Hfc.
  pose proof (jrb_full70_cenv_has_mario_step lp H70) as Hce.
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&(b_vc&Hsym_vc&Hfd_vc)&_&(b_v3s&Hsym_v3s&Hfd_v3s)&_&_&(b_wfs&Hsym_wfs&Hfd_wfs)&_).
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MAS.f_perform_water_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables (globalenv lp) empty_env m (fn_vars MAS.f_perform_water_step) e1 m1) by exact Hal;
    cbn [fn_vars MAS.f_perform_water_step] in Hal; inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2; lazymatch goal with Hal3 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal3; lazymatch goal with Hal4 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal4 end end end end.
  lazymatch goal with Ha1 : Mem.alloc m 0 _ = (?ma1, ?bf_), Ha2 : Mem.alloc ?ma1 0 _ = (?ma2, ?bnp_), Ha3 : Mem.alloc ?ma2 0 _ = (?ma3, ?bst_) |- _ =>
    rename ma1 into m_a1, ma2 into m_a2, ma3 into m_a3, bf_ into b_fil, bnp_ into b_np, bst_ into b_st, Ha1 into Hal1, Ha2 into Hal2, Ha3 into Hal3 end.
  assert (Hfr_fil : ~ Mem.valid_block m b_fil) by (eapply Mem.fresh_block_alloc; exact Hal1).
  assert (Hfr_np : ~ Mem.valid_block m b_np) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]).
  assert (Hfr_st : ~ Mem.valid_block m b_st) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]).
  assert (Hnp_bm : b_np <> bm) by (intros ->; exact (Hfr_np Hvb_bm)).
  assert (Hvb_np_a3 : Mem.valid_block m_a3 b_np) by (eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]).
  assert (Hvb_st_a3 : Mem.valid_block m_a3 b_st) by (eapply Mem.valid_new_block; exact Hal3).
  assert (Hu_al : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_a3) by (eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 | eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact Hal2 | eapply Mem.alloc_unchanged_on; exact Hal3]]).
  assert (Hmo_a3 : Mem.load Mptr m_a3 bm 136 = Some (Vptr b_mo Ptrofs.zero)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact Hvb_bm | exact Hmo_ld]).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MAS.f_perform_water_step) _ _ _ _ |- _ => cbn [fn_body MAS.f_perform_water_step] in Hx end.
  (* Step 1: marioObj = m->marioObj *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._marioObj _) _) _ _ _ _ |- _ => inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._marioObj _) _ _ _ Out_normal |- _ => inv Hs end end;
  lazymatch goal with Hal3 : Mem.alloc m_a2 0 _ = (?ma3, b_st) |- _ => try rename ma3 into m_a3 end.
  lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._marioObj _) _ |- _ =>
    change MAS._m with MS._m in He; change MAS._MarioState with MS._MarioState in He; change MAS._marioObj with MS._marioObj in He;
    eapply (sl_eval_marioObj_load _ _ _ _ bm) in He; [rewrite Hmo_a3 in He; inv He | exact Hce | change MS._m with MAS._m; apply PTree.gss] end.
  (* Steps 2-6: 6 sequential prefix statements framed by exec_pws_pre_ok *)
  assert (Hpre_step : forall le0 m0 s1 s2 t0 le_o m_o out_o,
    le0 ! MAS._m = Some (Vptr bm Ptrofs.zero) -> Mem.valid_block m0 b_st -> pws_pre_ok s1 = true ->
    exec_stmt function_entry2 (globalenv lp) (PTree.set MAS._step (b_st, tarray tfloat 3) (PTree.set MAS._nextPos (b_np, tarray tfloat 3) (PTree.set MAS._filler (b_fil, tarray tuchar 4) empty_env))) le0 m0 (Ssequence s1 s2) t0 le_o m_o out_o ->
    exists t2 le1 m1, t0 = Eapp E0 t2 /\ le1 ! MAS._m = Some (Vptr bm Ptrofs.zero) /\ le1 ! MAS._marioObj = le0 ! MAS._marioObj /\
      Mem.valid_block m1 b_st /\
      Mem.unchanged_on (fun b o => Mem.valid_block m0 b /\ b <> b_st /\ b <> b_np /\ (b <> bm \/ o < 76 \/ 80 <= o)) m0 m1 /\
      exec_stmt function_entry2 (globalenv lp) (PTree.set MAS._step (b_st, tarray tfloat 3) (PTree.set MAS._nextPos (b_np, tarray tfloat 3) (PTree.set MAS._filler (b_fil, tarray tuchar 4) empty_env))) le1 m1 s2 t2 le_o m_o out_o).
  { intros le0 m0 s1 s2 t0 le_o m_o out_o Hlm Hvs Hok Hsq; inv Hsq;
      [ lazymatch goal with H1 : exec_stmt _ _ _ _ _ s1 _ ?le1_ ?m1_ Out_normal, H2 : exec_stmt _ _ _ _ _ s2 ?t2_ _ _ _ |- _ =>
          eapply (exec_pws_pre_ok lp b_save bm b_pool b_np b_st) in H1;
            [destruct H1 as (-> & _ & Hlm1 & Hmo1 & Hu1);
             exists t2_, le1_, m1_; split; [reflexivity | split; [exact Hlm1 | split; [exact Hmo1 | split; [eapply Mem.valid_block_unchanged_on; [exact Hu1 | exact Hvs] | split; [exact Hu1 | exact H2]]]]]
            | exact H70 | exact Habi | rewrite PTree.gso by cl_ident_neq; apply PTree.gss | apply PTree.gss | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty | exact Hvs | exact Hlm | exact Hok] end
      | lazymatch goal with H1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
          eapply (exec_pws_pre_ok lp b_save bm b_pool b_np b_st) in H1;
            [destruct H1 as (_ & Ho & _); contradiction
            | exact H70 | exact Habi | rewrite PTree.gso by cl_ident_neq; apply PTree.gss | apply PTree.gss | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty | exact Hvs | exact Hlm | exact Hok] end ]. }
  assert (Hu_pre : exists le_p m_p t_r,
    (exec_stmt function_entry2 (globalenv lp) (PTree.set MAS._step (b_st, tarray tfloat 3) (PTree.set MAS._nextPos (b_np, tarray tfloat 3) (PTree.set MAS._filler (b_fil, tarray tuchar 4) empty_env))) le_p m_p
      (Ssequence (Ssequence (Scall (Some MAS._t'1) (Evar MAS._perform_water_full_step (Tfunction (tptr (Tstruct MAS._MarioState noattr) :: tptr tfloat :: nil) tuint cc_default)) (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr)) :: Evar MAS._nextPos (tarray tfloat 3) :: nil)) (Sset MAS._stepResult (Etempvar MAS._t'1 tuint)))
        (Ssequence (Scall None (Evar MAS._vec3f_copy (Tfunction (tptr tfloat :: tptr tfloat :: nil) (tptr tvoid) cc_default)) (Efield (Efield (Efield (Ederef (Etempvar MAS._marioObj (tptr (Tstruct MAS._Object noattr))) (Tstruct MAS._Object noattr)) MAS._header (Tstruct MAS._ObjectNode noattr)) MAS._gfx (Tstruct MAS._GraphNodeObject noattr)) MAS._pos (tarray tfloat 3) :: Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._pos (tarray tfloat 3) :: nil))
          (Ssequence (Ssequence (Sset MAS._t'2 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 0) tint) (tptr tshort)) tshort)) (Ssequence (Sset MAS._t'3 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort)) (Ssequence (Sset MAS._t'4 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 2) tint) (tptr tshort)) tshort)) (Scall None (Evar MAS._vec3s_set (Tfunction (tptr tshort :: tshort :: tshort :: tshort :: nil) (tptr tvoid) cc_default)) (Efield (Efield (Efield (Ederef (Etempvar MAS._marioObj (tptr (Tstruct MAS._Object noattr))) (Tstruct MAS._Object noattr)) MAS._header (Tstruct MAS._ObjectNode noattr)) MAS._gfx (Tstruct MAS._GraphNodeObject noattr)) MAS._angle (tarray tshort 3) :: Eunop Oneg (Etempvar MAS._t'2 tshort) tint :: Etempvar MAS._t'3 tshort :: Etempvar MAS._t'4 tshort :: nil)))))
            (Sreturn (Some (Etempvar MAS._stepResult tuint)))))) t_r le2 m2 out) /\
    le_p ! MAS._m = Some (Vptr bm Ptrofs.zero) /\ le_p ! MAS._marioObj = Some (Vptr b_mo Ptrofs.zero) /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o)) m_a3 m_p /\
    Mem.valid_block m_p b_np /\ t2 = t_r).
  { lazymatch goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      eapply Hpre_step in Hx; [| rewrite PTree.gso by cl_ident_neq; apply PTree.gss | exact Hvb_st_a3 | vm_compute; reflexivity];
      destruct Hx as (t1_ & l1 & m1 & Et1 & Hlm1 & Hmo1 & Hvs1 & Hu1 & Hx1);
      eapply Hpre_step in Hx1; [| exact Hlm1 | exact Hvs1 | vm_compute; reflexivity];
      destruct Hx1 as (t2_ & l2 & m2p & Et2 & Hlm2 & Hmo2 & Hvs2 & Hu2 & Hx2);
      eapply Hpre_step in Hx2; [| exact Hlm2 | exact Hvs2 | vm_compute; reflexivity];
      destruct Hx2 as (t3_ & l3 & m3 & Et3 & Hlm3 & Hmo3 & Hvs3 & Hu3 & Hx3);
      eapply Hpre_step in Hx3; [| exact Hlm3 | exact Hvs3 | vm_compute; reflexivity];
      destruct Hx3 as (t4_ & l4 & m4 & Et4 & Hlm4 & Hmo4 & Hvs4 & Hu4 & Hx4);
      eapply Hpre_step in Hx4; [| exact Hlm4 | exact Hvs4 | vm_compute; reflexivity];
      destruct Hx4 as (t5_ & l5 & m5 & Et5 & Hlm5 & Hmo5 & Hvs5 & Hu5 & Hx5);
      eapply Hpre_step in Hx5; [| exact Hlm5 | exact Hvs5 | vm_compute; reflexivity];
      destruct Hx5 as (t6_ & l6 & m6 & Et6 & Hlm6 & Hmo6 & Hvs6 & Hu6 & Hx6);
      exists l6, m6, t6_; split; [exact Hx6 | split; [exact Hlm6 | split; [rewrite Hmo6, Hmo5, Hmo4, Hmo3, Hmo2, Hmo1; apply PTree.gss | split; [| split; [| rewrite Et1, Et2, Et3, Et4, Et5, Et6; repeat rewrite E0_left; reflexivity]]]]] end.
    - assert (Hu_s : forall ma mb, Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o)) m_a3 ma ->
        Mem.unchanged_on (fun b o => Mem.valid_block ma b /\ b <> b_st /\ b <> b_np /\ (b <> bm \/ o < 76 \/ 80 <= o)) ma mb ->
        Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o)) m_a3 mb)
        by (intros ma mb Ha Hb; eapply cl_unch_trans; [exact Ha | eapply cl_unch_weaken; [exact Hb | intros b o [Hv Hr] _; repeat split; [eapply Mem.valid_block_unchanged_on; [exact Ha | eapply Mem.valid_block_unchanged_on; [exact Hu_al | exact Hv]] | intros ->; exact (Hfr_st Hv) | intros ->; exact (Hfr_np Hv) | exact Hr]]]).
      eapply Hu_s; [eapply Hu_s; [eapply Hu_s; [eapply Hu_s; [eapply Hu_s; [eapply Hu_s; [apply cl_unch_refl | exact Hu1] | exact Hu2] | exact Hu3] | exact Hu4] | exact Hu5] | exact Hu6].
    - eapply Mem.valid_block_unchanged_on; [exact Hu6 | eapply Mem.valid_block_unchanged_on; [exact Hu5 | eapply Mem.valid_block_unchanged_on; [exact Hu4 | eapply Mem.valid_block_unchanged_on; [exact Hu3 | eapply Mem.valid_block_unchanged_on; [exact Hu2 | eapply Mem.valid_block_unchanged_on; [exact Hu1 | exact Hvb_np_a3]]]]]]. }
  destruct Hu_pre as (le_p & m_pre & t_r & Hx_p & Hlm_p & Hmo_p & Hu_a3_pre & Hvb_np_p & ->).
  assert (Hu_m_pre : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o)) m m_pre)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al | intros ? ? [Hv _] _; exact Hv] | exact Hu_a3_pre]).
  (* Step 7: stepResult = perform_water_full_step(m, nextPos) *)
  inv Hx_p; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end].
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MAS._t'1) _ _) (Sset MAS._stepResult _)) _ _ _ Out_normal |- _ =>
    inv H1; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MAS._stepResult _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._perform_water_full_step _) ?vf, Hff : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym_wfs in Hs; inv Hs end;
    rewrite Hfd_wfs in Hff; inv Hff end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar MAS._m _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hlm_p in Ht; inv Ht end.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar MAS._nextPos _) _ |- _ =>
    inv Hv; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._nextPos _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! MAS._nextPos = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by cl_ident_neq; injection E as <-; clear E end | lazymatch goal with E : _ ! MAS._nextPos = None |- _ => rewrite PTree.gso, PTree.gss in E by cl_ident_neq; discriminate E end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end end.
  repeat match goal with Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs end.
  assert (Hvb_bm_p : Mem.valid_block m_pre bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hvb_bm]).
  assert (Hpy_p : Mem.load Mfloat32 m_pre bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_m_pre | intros i Hi; split; [exact Hvb_bm | right; left; cbn [size_chunk] in Hi; lia] | exact Hpy]).
  assert (Hnp_gl : forall id, Genv.find_symbol (globalenv lp) id = Some b_np -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)
    by (intros id Hs; exfalso; apply Hfr_np; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hgv)).
  lazymatch goal with Hwfs : eval_funcall _ _ m_pre (Internal MAS.f_perform_water_full_step) [Vptr bm Ptrofs.zero; Vptr b_np Ptrofs.zero] _ ?mW _ |- _ =>
    change Ptrofs.zero with (Ptrofs.repr 0) in Hwfs;
    destruct (op_core70_water_full_step_exact lp m_pre bm b_np 0 b_nc py _ mW _ H70 Hvb_bm_p Hvb_np_p ltac:(lia) Hnp_bm Hsym_nc Hbm_gl Hnp_gl Hpy_p Hwfs)
      as (-> & Hu_wfs & m_al1 & m_al2 & b_cl & b_fl & m_rwr & m_ff & m_vfc & nx1 & ny1 & nz1 & fl_h & ceil_h & py' & Hal_cl & Hal_fl & Hrwr & Lx_r & Ly_r & Lz_r & Hff & Hvfc & Hu_pre_ff & Lpy_w & Hdisj);
    rename mW into m_wfs; cbn [Z.add] in Lx_r, Ly_r, Lz_r; change (Ptrofs.repr 0) with Ptrofs.zero in Hrwr, Hvfc end.
  (* Step 8: vec3f_copy(marioObj->header.gfx.pos, m->pos); vec3s_set(marioObj->header.gfx.angle, ...); return stepResult *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hc end end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3f_copy _) ?vf, Hff' : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_copy with MU._vec3f_copy in Hs; rewrite Hsym_vc in Hs; inv Hs end;
    rewrite Hfd_vc in Hff'; inv Hff' end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  destruct mbs_surf_obj_offsets_exact as (_&_&_&_&_&_&Ho_ang&Ho_pos).
  lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield (Ederef (Etempvar MAS._marioObj _) _) _ _) _ _) MAS._pos _) _ |- _ =>
    change MAS._Object with MS._Object in He; change MAS._ObjectNode with MS._ObjectNode in He; change MAS._GraphNodeObject with MS._GraphNodeObject in He;
    change MAS._header with MS._header in He; change MAS._gfx with MS._gfx in He; change MAS._pos with MS._pos in He;
    eapply (sl_eval_mobj_gfx_field _ _ _ _ MAS._marioObj b_mo MS._pos (tarray tfloat 3) 32) in He; [subst | exact Hce | cbn [set_opttemp]; rewrite PTree.gso, PTree.gso by cl_ident_neq; exact Hmo_p | exact Ho_pos | reflexivity | lia] end.
  lazymatch goal with Hcs : Cop.sem_cast (Vptr b_mo _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs end.
  assert (Hvb_mo_w : Mem.valid_block m_wfs b_mo) by (eapply Mem.valid_block_unchanged_on; [exact Hu_wfs | eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hvb_mo]]).
  lazymatch goal with Hfc_vc : eval_funcall _ _ m_wfs (Internal MU.f_vec3f_copy) _ _ ?mC _ |- _ =>
    destruct (vec3f_copy_writes_only _ _ _ _ _ _ _ _ Hvb_mo_w Hfc_vc) as [-> Hu_vc]; rename mC into m_vc end.
  (* vec3s_set(marioObj->header.gfx.angle, -faceAngle[0], faceAngle[1], faceAngle[2]); return stepResult *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'2 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'2 _) _) _ _ _ _ |- _ =>
      inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'3 _) _) _ _ _ _ |- _ =>
        inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'4 _) _) _ _ _ _ |- _ =>
          inv_sseq H3; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end end];
    lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'2 _) _) _ _ _ Out_normal, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'3 _) _) _ _ _ Out_normal |- _ => inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'4 _) _) _ _ _ Out_normal |- _ => inv_sseq H3 end end;
      lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset MAS._t'2 _) _ _ _ Out_normal, Hs3 : exec_stmt _ _ _ _ _ (Sset MAS._t'3 _) _ _ _ Out_normal, Hs4 : exec_stmt _ _ _ _ _ (Sset MAS._t'4 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hs2; inv Hs3; inv Hs4; inv Hc; inv Hr end end end;
  lazymatch type of Hu_vc with Mem.unchanged_on _ _ ?mvc => try rename mvc into m_vc end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3s_set _) ?vf, Hff' : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3s_set with MU._vec3s_set in Hs; rewrite Hsym_v3s in Hs; inv Hs end;
    rewrite Hfd_v3s in Hff'; inv Hff' end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield (Ederef (Etempvar MAS._marioObj _) _) _ _) _ _) MAS._angle _) _ |- _ =>
    change MAS._Object with MS._Object in He; change MAS._ObjectNode with MS._ObjectNode in He; change MAS._GraphNodeObject with MS._GraphNodeObject in He;
    change MAS._header with MS._header in He; change MAS._gfx with MS._gfx in He; change MAS._angle with MS._angle in He;
    eapply (sl_eval_mobj_gfx_field _ _ _ _ MAS._marioObj b_mo MS._angle (tarray tshort 3) 26) in He; [subst | exact Hce | cbn [set_opttemp]; do 5 (rewrite PTree.gso by cl_ident_neq); exact Hmo_p | exact Ho_ang | reflexivity | lia] end.
  lazymatch goal with Hcs : Cop.sem_cast (Vptr b_mo _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs end.
  repeat match goal with Hcs : Cop.sem_cast ?vv _ tshort _ = Some _ |- _ => destruct vv; cbn [typeof Cop.sem_cast Cop.classify_cast tshort] in Hcs; try discriminate Hcs; try (destruct (Float.to_int _); discriminate Hcs); try (destruct (Float32.to_int _); discriminate Hcs); inv Hcs end.
  assert (Hvb_mo_vc : Mem.valid_block m_vc b_mo) by (eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_mo_w]).
  lazymatch goal with Hfc_vs : eval_funcall _ _ m_vc (Internal MU.f_vec3s_set) _ _ ?mV _ |- _ =>
    eapply op_vec3s_set_unchanged in Hfc_vs; [destruct Hfc_vs as [-> Hu_vs] | exact Hvb_mo_vc | lia]; rename mV into m_vs end.
  (* Compose all framing + loads and close! *)
  assert (Hu_al_vs : Mem.unchanged_on (pws_bm_preserved (globalenv lp) m bm b_mo) m_a3 m_vs).
  { eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_a3_pre | intros b o (Hv & _ & _ & Hbm) _; split; [exact Hv | destruct Hbm as [Hne | [Hlo | [Ho1 | [Ho2 | [Ho3 | Hhi]]]]]; [left; exact Hne | right; left; lia | right; left; lia | right; right; lia | right; right; lia | right; right; lia]]] |].
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_wfs | intros b o (Hv & _ & Hgl & Hbm) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hv] | split; [intros ->; exact (Hfr_np Hv) | split; [exact Hgl | destruct Hbm as [Hne | [Hlo | [Ho1 | [Ho2 | [Ho3 | Hhi]]]]]; [left; exact Hne | right; left; lia | right; right; left; lia | right; right; left; lia | right; right; right; left; lia | right; right; right; right; lia]]]]] |].
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vc | intros b o (Hv & Hnmo & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_wfs | eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hv]] | exact Hnmo]] |].
    eapply cl_unch_weaken; [exact Hu_vs | intros b o (Hv & Hnmo & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_vc | eapply Mem.valid_block_unchanged_on; [exact Hu_wfs | eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hv]]] | exact Hnmo]]. }
  assert (Hu_final : Mem.unchanged_on (pws_bm_preserved (globalenv lp) m bm b_mo) m m')
    by (eapply core70_alloc_free_fresh_unch; [intros ? ? (Hv & _); exact Hv | exact Hal_c | exact Hu_al_vs | eassumption]).
  assert (Lpy_vs : Mem.load Mfloat32 m_vs bm 64 = Some (Vsingle py')).
  { eapply Mem.load_unchanged_on with (P := fun b _ => b = bm); [| intros; reflexivity | exact Lpy_w].
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vc | intros b o -> _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_wfs | exact Hvb_bm_p] | exact (not_eq_sym Hmo_bm)]] | eapply cl_unch_weaken; [exact Hu_vs | intros b o -> _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_vc | eapply Mem.valid_block_unchanged_on; [exact Hu_wfs | exact Hvb_bm_p]] | exact (not_eq_sym Hmo_bm)]]]. }
  assert (Lpy' : Mem.load Mfloat32 m' bm 64 = Some (Vsingle py')).
  { eapply Mem.load_unchanged_on with (P := fun b _ => b = bm); [| intros; reflexivity | exact Lpy_vs]; eapply free_list_unchanged_on_pred; [eassumption |].
    intros b lo hi Hin o _ ->; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin; destruct Hin as [[id [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq; apply PTree.elements_complete in Hin_e.
    destruct (Pos.eq_dec id MAS._step) as [-> | Hn1]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hfr_st Hvb_bm) | rewrite PTree.gso in Hin_e by exact Hn1; destruct (Pos.eq_dec id MAS._nextPos) as [-> | Hn2]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hfr_np Hvb_bm) | rewrite PTree.gso in Hin_e by exact Hn2; destruct (Pos.eq_dec id MAS._filler) as [-> | Hn3]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hfr_fil Hvb_bm) | rewrite PTree.gso in Hin_e by exact Hn3; rewrite PTree.gempty in Hin_e; discriminate Hin_e]]]. }
  destruct (op_core70_find_floor_writes_only lp m_rwr _ _ _ b_fl Ptrofs.zero E0 m_ff (Vsingle fl_h) H70 Hff) as [_ Hu_ff].
  assert (Hvb_np_rwr : Mem.valid_block m_rwr b_np) by (eapply Mem.load_valid_access in Lx_r as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 0 ltac:(cbn; lia))).
  assert (Hnp_nfl : b_np <> b_fl) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_np_p]]).
  assert (Lx_ff : Mem.load Mfloat32 m_ff b_np 0 = Some (Vsingle nx1)) by (eapply Mem.load_unchanged_on with (P := fun b _ => b = b_np); [eapply cl_unch_weaken; [exact Hu_ff | intros b o -> _; exact (conj Hvb_np_rwr (conj Hnp_nfl Hnp_gl))] | intros; reflexivity | exact Lx_r]).
  assert (Lz_ff : Mem.load Mfloat32 m_ff b_np 8 = Some (Vsingle nz1)) by (eapply Mem.load_unchanged_on with (P := fun b _ => b = b_np); [eapply cl_unch_weaken; [exact Hu_ff | intros b o -> _; exact (conj Hvb_np_rwr (conj Hnp_nfl Hnp_gl))] | intros; reflexivity | exact Lz_r]).
  assert (Hu_m_ff : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 76 \/ 80 <= o) /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_ff)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_m_pre | intros ? ? (Hv & Hbm & _) _; exact (conj Hv Hbm)] | eapply cl_unch_weaken; [exact Hu_pre_ff | intros ? ? (Hv & _ & Hgl) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_pre | exact Hv] | split; [intros ->; exact (Hfr_np Hv) | exact Hgl]]]]).
  repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | split; [exact Hu_final |]].
  exists b_np, m_pre, m_al1, m_al2, b_cl, b_fl, m_rwr, m_ff, m_vfc, nx1, ny1, nz1, fl_h, ceil_h, py'.
  exact (conj Hfr_np (conj Hvb_np_p (conj Hal_cl (conj Hal_fl (conj Hrwr (conj Lx_ff (conj Lz_ff (conj Hff (conj Hvfc (conj Hu_m_ff (conj Lpy' Hdisj))))))))))).
Qed.

(* 4. Tunnel Airlock Submerged Vertical Seal Corollary (`f32_R py' < -3712 < -3116`) *)
Theorem op_core70_water_step_ceil_seal_lt_neg3712 :
  forall py ny1 fl_h ceil_h py',
    f32_fin py -> (f32_R py < -3712)%R ->
    f32_fin ny1 -> (-100000 <= f32_R ny1 <= 100000)%R ->
    f32_fin fl_h -> (-100000 <= f32_R fl_h <= 100000)%R ->
    f32_fin ceil_h -> (-100000 <= f32_R ceil_h)%R -> (f32_R ceil_h - 160 < -3712)%R ->
    (py' = py \/ (py' = ny1 /\ Float32.cmp Cge (Float32.sub ceil_h ny1) CKS_F32_160 = true) \/
     py' = Float32.sub ceil_h CKS_F32_160 \/ (py' = fl_h /\ Float32.cmp Clt (Float32.sub ceil_h fl_h) CKS_F32_160 = false)) ->
    f32_fin py' /\ (f32_R py' < -3712)%R /\ (f32_R py' < -3116)%R.
Proof. Local Transparent Float32.cmp Float32.compare.
  intros py ny1 fl_h ceil_h py' Hpyf Hpylt Hnyf Hnyb Hflf Hflb Hchf Hchlo Hchlt [-> | [[-> Hge] | [-> | [-> Hnlt]]]].
  - repeat split; [exact Hpyf | exact Hpylt | lra].
  - pose proof (f32_sub_ge_160_implies_lt_neg3712 ceil_h ny1 Hchf Hnyf Hchlo Hnyb Hchlt Hge); repeat split; [exact Hnyf | exact H | lra].
  - destruct (f32_sub_160_lt_neg3712 ceil_h Hchf Hchlo Hchlt) as [Hf Hlt]; repeat split; [exact Hf | exact Hlt | lra].
  - assert (Hge : Float32.cmp Cge (Float32.sub ceil_h fl_h) CKS_F32_160 = true).
    { pose proof (Float32.cmp_le_lt_eq (Float32.sub ceil_h fl_h) CKS_F32_160) as _;
      assert (H160f : f32_fin CKS_F32_160 /\ f32_R CKS_F32_160 = 160%R) by (split; [vm_compute; reflexivity | vm_compute; field]);
      destruct H160f as [Hf160 Hr160];
      assert (Hsubf : f32_fin (Float32.sub ceil_h fl_h)).
      { change (Float32.sub ceil_h fl_h) with (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE ceil_h fl_h);
        pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE ceil_h fl_h Hchf Hflf) as Hbm;
        assert (Hfmt_hi : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) 262144%R) by (apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 1 18); [unfold Defs.F2R; cbn; lra | simpl; lia | simpl; lia]);
        assert (Hfmt_lo : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-262144)%R) by (apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 (-1) 18); [unfold Defs.F2R; cbn; lra | simpl; lia | simpl; lia]);
        set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R ceil_h - f32_R fl_h)%R) in Hbm;
        assert (Hrb : (-262144 <= r <= 262144)%R) by (split; [unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-262144)%R Hfmt_lo); apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra] | unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 262144%R Hfmt_hi); apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]]);
        assert (Hltb : (Rabs r < Raux.bpow Zaux.radix2 128)%R) by (apply Rle_lt_trans with 262144%R; [apply Rabs_le; lra | apply Rlt_trans with (Raux.bpow Zaux.radix2 20); [assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576%R) by (cbn; lra); lra | apply Raux.bpow_lt; lia]]);
        rewrite (Raux.Rlt_bool_true _ _ Hltb) in Hbm; exact (proj1 (proj2 Hbm)). }
      unfold Float32.cmp, Float32.compare in *; rewrite (Binary.Bcompare_correct 24 128 _ _ Hsubf Hf160) in *;
      destruct (Raux.Rcompare_spec (f32_R (Float32.sub ceil_h fl_h)) (f32_R CKS_F32_160)); cbn [cmp_of_comparison] in *; try discriminate Hnlt; reflexivity. }
    pose proof (f32_sub_ge_160_implies_lt_neg3712 ceil_h fl_h Hchf Hflf Hchlo Hflb Hchlt Hge); repeat split; [exact Hflf | exact H | lra].
Local Opaque Float32.cmp Float32.compare. Qed.
