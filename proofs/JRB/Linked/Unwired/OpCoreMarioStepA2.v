(* OpCoreMarioStepA2.v -- 70-TU `ClightBigstep` Contract for `MS.f_perform_ground_step`
   (parameterized `Vmax : R` `f32_ground_intended` bound + full 4-qstep loop driver +
   unconditional 0-post-state-hyp framing preserving `flags/action/faceAngle/vel/forwardVel/
   slideVel/waterLevel/marioObj` + `floorCap` corollary). 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia Lra Psatz. Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull OpSurfaceCollision OpMarioStep OpQuarterStepAndPlatform OpPerformStepLoops OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightRwrCore OpCoreSurfCollA OpCoreMarioStep0 OpCoreMarioStepC2 OpCoreMarioStepA1.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog prog_comp_env jrb_linked_full_70.
Module M := mario. Module MS := mario_step. Module MU := math_util. Module SC := surface_collision.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Ltac a2_resolve_call fid fid_sym Hsym Hfd :=
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar fid _) ?vf, Hff : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar fid _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! fid = Some _ |- _ => repeat (rewrite PTree.gso in E by cl_ident_neq); rewrite PTree.gempty in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Hm; discriminate Hm end) end;
    lazymatch goal with Hs : Genv.find_symbol _ fid = Some _ |- _ => change fid with fid_sym in Hs; rewrite Hsym in Hs; inv Hs end;
    rewrite Hfd in Hff; inv Hff end;
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.

(* 1. Parameterized `Vmax : R` Binary32 Quarter-Step Displacement Bound (`0 <= Vmax <= 400`) *)
Theorem f32_ground_intended_Vmax :
  forall (Vmax : R) (p ny v : float32),
    (0 <= Vmax <= 400)%R -> f32_fin p -> f32_fin ny -> f32_fin v ->
    (Rabs (f32_R p) <= 16000)%R -> (Rabs (f32_R ny) <= 1001 / 1000)%R -> (Rabs (f32_R v) <= Vmax)%R ->
    f32_fin (f32_ground_intended p ny v) /\
    (Rabs ((f32_R (f32_ground_intended p ny v) - f32_R p) - f32_R ny * (f32_R v / 4)) <= / 512)%R /\
    (Rabs (f32_R (f32_ground_intended p ny v) - f32_R p) <= (1001 / 1000) * (Vmax / 4) + / 512)%R.
Proof.
  intros Vmax p ny v HV Hfp Hfny Hfv Hp Hny Hv.
  destruct (f32_div_4_bounds v Hfv ltac:(lra)) as (Hf_q & He_q).
  set (q := Float32.div v f32_4) in *.
  assert (Hq_abs : (Rabs (f32_R q) <= Vmax / 4 + / 16384)%R)
    by (replace (f32_R q) with ((f32_R q - f32_R v / 4) + f32_R v / 4)%R by ring; eapply Rle_trans; [apply Rabs_triang | unfold Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) by lra; lra]).
  set (prod := Float32.mul ny q).
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE ny q) as Hmc.
  set (r_m := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R ny * f32_R q)%R) in Hmc.
  assert (Hprod_ex : (Rabs (f32_R ny * f32_R q) <= (1001 / 1000) * (Vmax / 4 + / 16384))%R)
    by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R ny)); pose proof (Rabs_pos (f32_R q)); nra).
  assert (He_m : (Rabs (r_m - f32_R ny * f32_R q) <= / 16384)%R)
    by (unfold r_m; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24); eapply f32_round_err_le_half_ulp with (M := 1024%R); [lra | lra | rewrite f32_ulp_1024; lra]).
  assert (Hrm_abs : (Rabs r_m <= (1001 / 1000) * (Vmax / 4 + / 16384) + / 16384)%R)
    by (replace r_m with ((r_m - f32_R ny * f32_R q) + f32_R ny * f32_R q)%R by ring; eapply Rle_trans; [apply Rabs_triang | lra]).
  assert (Hbm_lt : (Rabs r_m < Raux.bpow Zaux.radix2 128)%R) by (apply bpow_2_128_gt; lra).
  rewrite (Raux.Rlt_bool_true _ _ Hbm_lt), Hfny, Hf_q in Hmc; cbn [andb] in Hmc; destruct Hmc as (HmR & Hmf & _).
  assert (HprodR : f32_R prod = r_m) by exact HmR; assert (Hprodf : f32_fin prod) by exact Hmf.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE p prod Hfp Hprodf) as Hpc.
  set (r_a := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R p + f32_R prod)%R) in Hpc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R prod) <= 16384)%R) by (eapply Rle_trans; [apply Rabs_triang | rewrite HprodR; lra]).
  assert (He_a : (Rabs (r_a - (f32_R p + f32_R prod)) <= / 1024)%R)
    by (unfold r_a; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24); eapply f32_round_err_le_half_ulp with (M := 16384%R); [lra | exact Hsum_abs | rewrite f32_ulp_16384; lra]).
  assert (Hba_lt : (Rabs r_a < Raux.bpow Zaux.radix2 128)%R)
    by (eapply Rle_lt_trans with 32768%R; [replace r_a with ((r_a - (f32_R p + f32_R prod)) + (f32_R p + f32_R prod))%R by ring; eapply Rle_trans; [apply Rabs_triang | lra] | apply Rlt_trans with (Raux.bpow Zaux.radix2 20); [assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576%R) by (cbn; lra); lra | apply Raux.bpow_lt; lia]]).
  rewrite (Raux.Rlt_bool_true _ _ Hba_lt) in Hpc; destruct Hpc as (HaR & Haf & _).
  assert (HgiR : f32_R (f32_ground_intended p ny v) = r_a) by exact HaR.
  assert (Hgif : f32_fin (f32_ground_intended p ny v)) by exact Haf.
  assert (Herr1 : (Rabs ((r_a - f32_R p) - f32_R ny * (f32_R v / 4)) <= / 512)%R).
  { replace ((r_a - f32_R p) - f32_R ny * (f32_R v / 4))%R with ((r_a - (f32_R p + r_m)) + (r_m - f32_R ny * f32_R q) + f32_R ny * (f32_R q - f32_R v / 4))%R by ring.
    eapply Rle_trans; [apply Rabs_triang | eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang | rewrite Rabs_mult; rewrite HprodR in He_a; pose proof (Rabs_pos (f32_R ny)); pose proof (Rabs_pos (f32_R q - f32_R v / 4)); nra]]. }
  split; [exact Hgif | rewrite HgiR; split; [exact Herr1 |]].
  replace (r_a - f32_R p)%R with (((r_a - f32_R p) - f32_R ny * (f32_R v / 4)) + f32_R ny * (f32_R v / 4))%R by ring.
  eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_mult; unfold Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) by lra; pose proof (Rabs_pos (f32_R ny)); pose proof (Rabs_pos (f32_R v)); nra].
Qed.

(* 2. Local Helpers for Reading `floor->normal.y` & Evaluating `intendedPos` Without `Hrd` *)
Local Lemma a2_eval_surf_ny :
  forall ge e le m tid bfl o_fl v,
    cenv_has_mario_step ge -> le ! tid = Some (Vptr bfl o_fl) ->
    eval_expr ge e le m (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct MS._Surface noattr))) (Tstruct MS._Surface noattr)) MS._normal (Tstruct MS.__732 noattr)) MS._y tfloat) v ->
    Mem.loadv Mfloat32 m (Vptr bfl (Ptrofs.add o_fl (Ptrofs.repr 32))) = Some v.
Proof.
  intros ge e le m tid bfl o_fl v Hce Hlt He.
  destruct mbs_surf_obj_offsets_exact as (_ & _ & Hsn & Hny & _).
  destruct Hce as (_ & _ & [co_s [Hco_s [Hms_s Hfg_s]]] & [co_v [Hco_v [Hms_v Hfg_v]]] & _).
  inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._y _) _ _ _ |- _ => inv Hl; [| discriminate] end.
  lazymatch goal with He2 : eval_expr _ _ _ _ (Efield _ MS._normal _) _ |- _ => inv He2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ MS._normal _) _ _ _ |- _ => inv Hl2; [| discriminate] end end.
  lazymatch goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3; lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hlt in Ht; inv Ht end end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end end.
  repeat match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  lazymatch goal with Ec : (genv_cenv ge) ! MS._Surface = Some _ |- _ => rewrite Hco_s in Ec; inv Ec end;
  lazymatch goal with Ef : field_offset _ MS._normal _ = OK _ |- _ => rewrite Hms_s in Ef; rewrite (Hfg_s _ _ Hsn) in Ef; inv Ef end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end.
  lazymatch goal with Ec : (genv_cenv ge) ! MS.__732 = Some _ |- _ => rewrite Hco_v in Ec; inv Ec end;
  lazymatch goal with Ef : field_offset _ MS._y _ = OK _ |- _ => rewrite Hms_v in Ef; rewrite (Hfg_v _ _ Hny) in Ef; inv Ef end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode tfloat] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end); cbn [access_mode tfloat] in *; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; rewrite Ptrofs.add_assoc in *; replace (Ptrofs.add (Ptrofs.repr 28) (Ptrofs.repr 4)) with (Ptrofs.repr 32) in * by (vm_compute; reflexivity); eassumption end.
Qed.

Local Lemma a2_exec_intended_expr_store :
  forall ge e le m b_ip idx tid_p tid_ny tid_v vp vny vv t le' m' out,
    e ! MS._intendedPos = Some (b_ip, tarray tfloat 3) -> 0 <= idx < 3 ->
    le ! tid_p = Some vp -> le ! tid_ny = Some vny -> le ! tid_v = Some vv ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Ederef (Ebinop Oadd (Evar MS._intendedPos (tarray tfloat 3)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
        (Ebinop Oadd (Etempvar tid_p tfloat) (Ebinop Omul (Etempvar tid_ny tfloat) (Ebinop Odiv (Etempvar tid_v tfloat) (Econst_single f32_4 tfloat) tfloat) tfloat) tfloat))
      t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    exists px ny vx, vp = Vsingle px /\ vny = Vsingle ny /\ vv = Vsingle vx /\
      Mem.store Mfloat32 m b_ip (4 * idx) (Vsingle (f32_ground_intended px ny vx)) = Some m'.
Proof.
  intros ge e le m b_ip idx tid_p tid_ny tid_v vp vny vv t le' m' out Heip Hidx Hp Hny Hv Hx.
  inv Hx; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Etempvar tid_p _) _ _) _ |- _ =>
    inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
    lazymatch goal with Hp1 : eval_expr _ _ _ _ (Etempvar tid_p _) _ |- _ => apply cl_eval_temp_inv in Hp1; rewrite Hp in Hp1; inv Hp1 end;
    lazymatch goal with Hm : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
      inv Hm; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hn1 : eval_expr _ _ _ _ (Etempvar tid_ny _) _ |- _ => apply cl_eval_temp_inv in Hn1; rewrite Hny in Hn1; inv Hn1 end;
      lazymatch goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
        inv Hd; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hv1 : eval_expr _ _ _ _ (Etempvar tid_v _) _ |- _ => apply cl_eval_temp_inv in Hv1; rewrite Hv in Hv1; inv Hv1 end;
        lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end] end end end end.
  lazymatch goal with Hbo : Cop.sem_binary_operation _ Odiv ?vv_ _ (Vsingle _) _ _ = Some _ |- _ => destruct vv_; cbn [typeof Cop.sem_binary_operation Cop.sem_div Cop.classify_binarith Cop.sem_binarith Cop.sem_cast Cop.classify_cast] in Hbo; try discriminate Hbo; inv Hbo end.
  lazymatch goal with Hbo : Cop.sem_binary_operation _ Omul ?vn_ _ (Vsingle _) _ _ = Some _ |- _ => destruct vn_; cbn [typeof Cop.sem_binary_operation Cop.sem_mul Cop.classify_binarith Cop.sem_binarith Cop.sem_cast Cop.classify_cast] in Hbo; try discriminate Hbo; inv Hbo end.
  lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd ?vp_ _ (Vsingle _) _ _ = Some _ |- _ => destruct vp_; cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.classify_add Cop.classify_binarith Cop.sem_binarith Cop.sem_cast Cop.classify_cast] in Hbo; try discriminate Hbo; inv Hbo end.
  lazymatch goal with Hcs : Cop.sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast] in Hcs; inv Hcs end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ =>
    inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl2 end];
      lazymatch goal with Hv_ : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ => inv Hv_; lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Evar MS._intendedPos _) _ _ _ |- _ => inv Hl3; [rewrite Heip in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; clear E end | rewrite Heip in *; discriminate] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode tarray] in Hm; discriminate Hm end) end end;
      lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl4 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl4 end] end;
      lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr b_ip Ptrofs.zero) _ (Vint _) _ _ = Some _ |- _ => cbn [typeof tarray tfloat tint Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int Archi.ptr64 sizeof] in Hbo; inv Hbo end end end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode tfloat] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end); cbn [access_mode tfloat] in *; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; lazymatch goal with Hst : Mem.storev Mfloat32 m _ _ = Some m' |- _ =>
    cbn [Mem.storev] in Hst; replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx))))) with (4 * idx) in Hst by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add; rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); rewrite Ptrofs.unsigned_zero, !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr idx), !(Ptrofs.unsigned_repr (4 * idx)), !(Ptrofs.unsigned_repr (0 + 4 * idx)) by (change Ptrofs.max_unsigned with 4294967295; lia); lia);
    split; [reflexivity | split; [reflexivity | split; [reflexivity | do 3 eexists; repeat split; exact Hst]]] end end.
Qed.

(* 3. 70-TU 4-Quarter-Step Loop Driver for `MS.f_perform_ground_step` (0 `Hrd` hyps!) *)
Theorem op_core70_perform_ground_step_loop_inv :
  forall lp (P : Z -> mem -> Prop) m0 bm b_o t m' vres,
    jrb_linked_full_70 lp -> Mem.valid_block m0 bm -> b_o <> bm -> P 0 m0 ->
    (forall k m m1 b_ip, 0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m1 -> P k m -> P k m1) ->
    (forall k m m_ip b_ip px py pz vx vz bfl o_fl ny ny2 tq mq vq,
      0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip -> Mem.valid_block m_ip b_ip -> P k m ->
      Mem.load Mfloat32 m bm 60 = Some (Vsingle px) -> Mem.load Mfloat32 m bm 64 = Some (Vsingle py) -> Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
      Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) -> Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
      Mem.load Mptr m bm 104 = Some (Vptr bfl o_fl) -> Mem.loadv Mfloat32 m (Vptr bfl (Ptrofs.add o_fl (Ptrofs.repr 32))) = Some (Vsingle ny) ->
      (bfl <> b_ip -> ny2 = ny) ->
      Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (f32_ground_intended px ny vx)) ->
      Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle py) ->
      Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (f32_ground_intended pz ny2 vz)) ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
      eval_funcall function_entry2 (globalenv lp) m_ip (Internal MS.f_perform_ground_quarter_step) [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero] tq mq vq ->
      P (k + 1) mq /\ Mem.valid_block mq bm /\ Mem.valid_block mq b_ip) ->
    (forall j m_l, 0 <= j <= 4 -> P j m_l -> Mem.load Mptr m_l bm 136 = Some (Vptr b_o Ptrofs.zero) /\ Mem.valid_block m_l b_o) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal MS.f_perform_ground_step) [Vptr bm Ptrofs.zero] t m' vres ->
    exists j m_loop, 0 <= j <= 4 /\ P j m_loop /\
      Mem.unchanged_on (fun b o => Mem.valid_block m0 b /\ b <> b_o /\ (b <> bm \/ o < 20 \/ 24 <= o)) m_loop m'.
Proof.
  intros lp P m0 bm b_o t m' vres H70 Hvb0 Hbo_bm HP0 Hframe Hqs Hpost Hfc.
  pose proof (jrb_full70_cenv_has_mario_step lp H70) as Hce.
  destruct (jrb_full70_resolves_step_fns lp H70) as ((b_gq&Hsym_gq&Hfd_gq)&_&_&_&_&_&(b_ts&Hsym_ts&Hfd_ts)&(b_vc&Hsym_vc&Hfd_vc)&_&(b_vs&Hsym_vs&Hfd_vs)&_).
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MS.f_perform_ground_step] in Ha; inv Ha; lazymatch goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MS.f_perform_ground_step bind_parameter_temps create_undef_temps] in Hb; inv Hb end.
  lazymatch goal with Hbs : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_ground_step) _ _ _ _ |- _ => cbn [fn_body MS.f_perform_ground_step] in Hbs end.
  rename b1 into b_ip.
  lazymatch goal with Halc : Mem.alloc m0 0 _ = (?mA, b_ip) |- _ =>
    assert (Hbip_fr : ~ Mem.valid_block m0 b_ip) by (eapply Mem.fresh_block_alloc; exact Halc);
    assert (Hbip_ne : b_ip <> bm) by (intros ->; exact (Hbip_fr Hvb0));
    pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> b_ip) _ _ _ _ _ Halc) as Hu_al;
    assert (HPA : P 0 mA) by (eapply Hframe; [lia | exact Hbip_ne | exact Hbip_fr | exact Hu_al | exact HP0]);
    assert (HvbA : Mem.valid_block mA bm) by (eapply Mem.valid_block_alloc; [exact Halc | exact Hvb0]);
    assert (HvbipA : Mem.valid_block mA b_ip) by (eapply Mem.valid_new_block; exact Halc) end.
  set (Pinv := fun k (le : temp_env) (m : mem) => P k m /\ le ! MS._m = Some (Vptr bm Ptrofs.zero) /\ Mem.valid_block m bm /\ Mem.valid_block m b_ip).
  lazymatch goal with Hlp : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._i _) (Sloop _ _)) _) _ _ _ _ |- _ =>
    eapply (exec_seq_for_lt4_inv (globalenv lp) (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env) _ _ MS._i _ _ Pinv) in Hlp end.
  - (* Post-loop tail: terrainSoundAddend, vec3f_copy(mObj->pos, m->pos), vec3s_set(mObj->angle, 0, faceAngle[1], 0), remap & return *)
    lazymatch goal with Hlp : exists j le_l m_l t_t, _ /\ Pinv j le_l m_l /\ _ |- _ =>
      destruct Hlp as (j & le_l & m_l & t_t & Hj & (HPj & Hlem_l & Hvb_l & Hvbip_l) & Htail_l) end.
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'3) _ _) (Sassign _ _)) _ _ _ Out_normal |- _ =>
      inv Hsq; [| exfalso; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end];
      lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ Out_normal |- _ => inv Hc end end.
    a2_resolve_call MS._mario_get_terrain_sound_addend M._mario_get_terrain_sound_addend Hsym_ts Hfd_ts.
    lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end; lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ => apply cl_eval_temp_inv in He; rewrite Hlem_l in He; inv He end.
    lazymatch goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hc; inv Hc end.
    lazymatch goal with Hfc_ts : eval_funcall _ _ _ (Internal M.f_mario_get_terrain_sound_addend) _ _ _ _ |- _ =>
      destruct (op_mario_get_terrain_sound_addend_pure _ _ _ _ _ _ Hfc_ts) as [-> ->] end.
    lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
      destruct ms_offsets_exact as (_&_&_&Hts_o&_);
      eapply (sl_exec_m_field_assign _ _ _ _ bm MS._terrainSoundAddend tuint Mint32 20) in Has;
        [destruct Has as (_ & -> & _ & v_ts & Hst_ts) | exact Hce | cbn [set_opttemp]; rewrite PTree.gso by cl_ident_neq; exact Hlem_l | exact Hts_o | reflexivity | lia] end.
    pose proof (Mem.store_unchanged_on (fun b ofs => Mem.valid_block m0 b /\ b <> b_o /\ (b <> bm \/ ofs < 20 \/ 24 <= ofs)) _ _ _ _ _ _ Hst_ts ltac:(intros i Hi (_ & _ & [Hne | Hdj]); [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia])) as Hu_ts.
    destruct (Hpost j _ Hj HPj) as (Hmo_l & Hvbo_l).
    assert (Hmo1 : Mem.load Mptr _ bm 136 = Some (Vptr b_o Ptrofs.zero)) by (eapply Mem.load_unchanged_on with (P := fun b o => b = bm /\ 136 <= o < 140); [eapply Mem.store_unchanged_on; [exact Hst_ts | intros i Hi [_ Ho]; cbv [size_chunk Mptr Archi.ptr64] in Hi; lia] | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hmo_l]).
    assert (Hvbo1 : Mem.valid_block _ b_o) by (eapply Mem.store_valid_block_1; [exact Hst_ts | exact Hvbo_l]).
    destruct mbs_surf_obj_offsets_exact as (_&_&_&_&_&_&Ho_ang&Ho_pos).
    (* vec3f_copy(m->marioObj->header.gfx.pos, m->pos) *)
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'6 _) (Scall None _ _)) _ _ _ Out_normal |- _ =>
      inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'6 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hs; inv Hc end end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MS._m _) _) MS._marioObj _) _ |- _ =>
      eapply (sl_eval_marioObj_load _ _ _ _ bm) in He; [rewrite Hmo1 in He; inv He | exact Hce | cbn [set_opttemp]; rewrite PTree.gso by cl_ident_neq; exact Hlem_l] end.
    a2_resolve_call MS._vec3f_copy MU._vec3f_copy Hsym_vc Hfd_vc.
    do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield (Ederef (Etempvar MS._t'6 _) _) _ _) _ _) MS._pos _) _ |- _ =>
      eapply (sl_eval_mobj_gfx_field _ _ _ _ MS._t'6 b_o MS._pos (tarray tfloat 3) 32) in He; [subst | exact Hce | apply PTree.gss | exact Ho_pos | reflexivity | lia] end.
    lazymatch goal with Hcs : Cop.sem_cast (Vptr b_o _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr tarray Archi.ptr64] in Hcs; inv Hcs end.
    lazymatch goal with Hfc_vc : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ ?mC _ |- _ =>
      destruct (vec3f_copy_writes_only _ _ _ _ _ _ _ _ Hvbo1 Hfc_vc) as [-> Hu_vc]; rename mC into m_vc end.
    assert (Hmo2 : Mem.load Mptr m_vc bm 136 = Some (Vptr b_o Ptrofs.zero)) by (eapply Mem.load_unchanged_on; [exact Hu_vc | intros; split; [eapply Mem.store_valid_block_1; [exact Hst_ts | exact Hvb_l] | exact (not_eq_sym Hbo_bm)] | exact Hmo1]).
    assert (Hvbo2 : Mem.valid_block m_vc b_o) by (eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvbo1]).
    (* vec3s_set(m->marioObj->header.gfx.angle, 0, m->faceAngle[1], 0) *)
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'4 _) (Ssequence (Sset MS._t'5 _) (Scall None _ _))) _ _ _ Out_normal |- _ =>
      inv_sseq Hsq; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'5 _) (Scall None _ _)) _ _ _ Out_normal |- _ => inv_sseq H2 end;
      lazymatch goal with Hs4 : exec_stmt _ _ _ _ _ (Sset MS._t'4 _) _ _ _ Out_normal, Hs5 : exec_stmt _ _ _ _ _ (Sset MS._t'5 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hs4; inv Hs5; inv Hc end end.
    lazymatch type of Hu_vc with Mem.unchanged_on _ _ ?mvc => try rename mvc into m_vc end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MS._m _) _) MS._marioObj _) _ |- _ =>
      eapply (sl_eval_marioObj_load _ _ _ _ bm) in He; [rewrite Hmo2 in He; inv He | exact Hce | cbn [set_opttemp]; do 2 (rewrite PTree.gso by cl_ident_neq); exact Hlem_l] end.
    a2_resolve_call MS._vec3s_set MU._vec3s_set Hsym_vs Hfd_vs.
    do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield (Ederef (Etempvar MS._t'4 _) _) _ _) _ _) MS._angle _) _ |- _ =>
      eapply (sl_eval_mobj_gfx_field _ _ _ _ MS._t'4 b_o MS._angle (tarray tshort 3) 26) in He; [subst | exact Hce | rewrite PTree.gso, PTree.gss by cl_ident_neq; reflexivity | exact Ho_ang | reflexivity | lia] end.
    lazymatch goal with Hcs : Cop.sem_cast (Vptr b_o _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr tarray Archi.ptr64] in Hcs; inv Hcs end.
    repeat match goal with Hcs : Cop.sem_cast ?vv _ tshort _ = Some _ |- _ => destruct vv; cbn [typeof Cop.sem_cast Cop.classify_cast tshort] in Hcs; try discriminate Hcs; try (destruct (Float.to_int _); discriminate Hcs); try (destruct (Float32.to_int _); discriminate Hcs); inv Hcs end.
    lazymatch goal with Hfc_vs : eval_funcall _ _ m_vc (Internal MU.f_vec3s_set) _ _ ?mV _ |- _ =>
      eapply op_vec3s_set_unchanged in Hfc_vs; [destruct Hfc_vs as [-> Hu_vs] | exact Hvbo2 | lia]; rename mV into m_vs end.
    lazymatch goal with Hrem : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
      eapply exec_stmt_no_mem_write in Hrem; [destruct Hrem as [-> ->] | vm_compute; reflexivity] end.
    lazymatch goal with Hfr : Mem.free_list _ _ = Some m' |- _ =>
      pose proof (cks_free_single_env_unch (fun b o => Mem.valid_block m0 b /\ b <> b_o /\ (b <> bm \/ o < 20 \/ 24 <= o)) _ _ _ _ _ _ Hfr ltac:(intros _ [Hv _]; exact (Hbip_fr Hv))) as Hu_fr end.
    exists j, m_l; split; [exact Hj | split; [exact HPj |]].
    eapply cl_unch_trans; [exact Hu_ts | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vc | intros b o (Hv & Hno & _) Hvm; exact (conj Hvm Hno)] | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vs | intros b o (Hv & Hno & _) Hvm; exact (conj Hvm Hno)] | exact Hu_fr]]].
  - intros k le m v (HPk & Hlem & Hvb & Hvbip); repeat split; [exact HPk | rewrite PTree.gso by cl_ident_neq; exact Hlem | exact Hvb | exact Hvbip].
  - intros k le m tr1 le1 m_end1 out1 Hk Hi (HPk & Hlem & Hvb & Hvbip) Hbody.
    (* intendedPos[0] *)
    step_seq_na; repeat (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end).
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 0) _) _) _) ?v12 |- _ => eapply (eval_expr_pos_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rename He into Hpx_v | exact Hce | exact Hlem | lia] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ MS._floor _) ?v13 |- _ => eapply eval_expr_floor_load in He; [rename He into Hfl_v | exact Hce | rewrite PTree.gso by cl_ident_neq; exact Hlem] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Ederef (Etempvar MS._t'13 _) _) MS._normal _) MS._y _) ?v14 |- _ =>
      assert (Hfl_ptr : exists bfl o_fl, (PTree.set MS._t'13 _ _) ! MS._t'13 = Some (Vptr bfl o_fl)) by (inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._y _) _ _ _ |- _ => inv Hl; [| discriminate] end; lazymatch goal with He2 : eval_expr _ _ _ _ (Efield _ MS._normal _) _ |- _ => inv He2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ MS._normal _) _ _ _ |- _ => inv Hl2; [| discriminate] end end; lazymatch goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3; lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar MS._t'13 _) _ |- _ => apply cl_eval_temp_inv in Ht; eexists; eexists; exact Ht end end end);
      destruct Hfl_ptr as (bfl & o_fl & Ht13); rewrite PTree.gss in Ht13; inv Ht13;
      eapply (a2_eval_surf_ny _ _ _ _ MS._t'13 bfl o_fl) in He; [rename He into Hny_v | exact Hce | apply PTree.gss] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 0) _) _) _) ?v15 |- _ => eapply (eval_expr_vel_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rename He into Hvx_v | exact Hce | do 3 (rewrite PTree.gso by cl_ident_neq); exact Hlem | lia] end.
    lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
      eapply (a2_exec_intended_expr_store _ _ _ _ b_ip 0 MS._t'12 MS._t'14 MS._t'15) in Has;
        [| apply PTree.gss | lia | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | rewrite PTree.gso, PTree.gss by cl_ident_neq; reflexivity | apply PTree.gss];
      destruct Has as (-> & _ & -> & px & ny & vx & -> & -> & -> & Hst0) end.
    pose proof (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst0 ltac:(intros ? ? Hne; exact (Hne eq_refl))) as Hu0.
    (* intendedPos[2] *)
    step_seq_na; repeat (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end).
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ => eapply (eval_expr_pos_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rename He into Hpz_v0 | exact Hce | do 4 (rewrite PTree.gso by cl_ident_neq); exact Hlem | lia] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ MS._floor _) _ |- _ => eapply eval_expr_floor_load in He; [pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu0 ltac:(intros; exact (not_eq_sym Hbip_ne)) Hfl_v) as Hfl0; rewrite Hfl0 in He; inv He | exact Hce | do 5 (rewrite PTree.gso by cl_ident_neq); exact Hlem] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Efield (Ederef (Etempvar MS._t'9 _) _) MS._normal _) MS._y _) _ |- _ =>
      eapply (a2_eval_surf_ny _ _ _ _ MS._t'9 bfl o_fl) in He; [rename He into Hny2_v | exact Hce | apply PTree.gss] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 2) _) _) _) _ |- _ => eapply (eval_expr_vel_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rename He into Hvz_v0 | exact Hce | do 7 (rewrite PTree.gso by cl_ident_neq); exact Hlem | lia] end.
    lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
      eapply (a2_exec_intended_expr_store _ _ _ _ b_ip 2 MS._t'8 MS._t'10 MS._t'11) in Has;
        [| apply PTree.gss | lia | do 3 (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | rewrite PTree.gso, PTree.gss by cl_ident_neq; reflexivity | apply PTree.gss];
      destruct Has as (-> & _ & -> & pz & ny2 & vz & -> & -> & -> & Hst2) end.
    assert (Hny2_eq : bfl <> b_ip -> ny2 = ny) by (intros Hnb; cbn [Mem.loadv] in Hny_v, Hny2_v; pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu0 ltac:(intros; exact Hnb) Hny_v); congruence).
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst2 ltac:(intros ? ? Hne; exact (Hne eq_refl)))) as Hu02.
    (* intendedPos[1] *)
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'7 _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'7 _) _ _ _ Out_normal |- _ => inv Hs end end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ => eapply (eval_expr_pos_load _ _ _ _ bm 1) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rename He into Hpy_v2 | exact Hce | do 8 (rewrite PTree.gso by cl_ident_neq); exact Hlem | lia] end.
    lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
      inv Has; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'7 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end;
      lazymatch goal with Hcs : Cop.sem_cast ?vv _ (typeof _) _ = Some _ |- _ => cbn [typeof] in Hcs; unfold Cop.sem_cast, Cop.classify_cast in Hcs; destruct vv; cbn in Hcs; try discriminate Hcs; inv Hcs end;
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ => inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl2 end]; lazymatch goal with Hv_ : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ => inv Hv_; lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Evar MS._intendedPos _) _ _ _ |- _ => inv Hl3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as ->; clear E end | rewrite PTree.gss in *; discriminate] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode tarray] in Hm; discriminate Hm end) end end; lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl4 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl4 end] end; lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr _ Ptrofs.zero) _ (Vint _) _ _ = Some _ |- _ => cbn [typeof tarray tfloat tint Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int Archi.ptr64 sizeof] in Hbo; inv Hbo end end end;
      lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Hal; inv Hal; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode tfloat] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end); cbn [access_mode tfloat] in *; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; lazymatch goal with Hst1 : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst1; replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1))))) with 4 in Hst1 by (vm_compute; reflexivity); rename Hst1 into Hst_y end end end;
    lazymatch type of Hst_y with Mem.store Mfloat32 _ ?bip _ _ = _ => try rename bip into b_ip end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu02 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst_y ltac:(intros ? ? Hne; exact (Hne eq_refl)))) as Hu_ip0.
    lazymatch type of Hu_ip0 with Mem.unchanged_on _ ?m_orig _ => try rename m_orig into m end.
    assert (Hu_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m _) by (eapply cl_unch_weaken; [exact Hu_ip0 | intros ? ? [_ Hne] _; exact Hne]).
    cbn [Z.mul Pos.mul] in Hst0, Hst2.
    assert (Hpz_m : Mem.load Mfloat32 m bm 68 = Some (Vsingle pz)) by (destruct (Mem.load Mfloat32 m bm 68) as [v0_m|] eqn:L0; [pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu0 ltac:(intros; exact (not_eq_sym Hbip_ne)) L0); congruence | exfalso; destruct (Mem.load_valid_access _ _ _ _ _ Hpz_v0) as [Hp Hal]; destruct (Mem.valid_access_load m Mfloat32 bm 68 (conj (fun o Ho => proj2 (Mem.unchanged_on_perm _ _ _ Hu0 bm o Cur Readable (not_eq_sym Hbip_ne) Hvb) (Hp o Ho)) Hal)) as [v0_m Lv0]; congruence]).
    assert (Hvz_m : Mem.load Mfloat32 m bm 80 = Some (Vsingle vz)) by (destruct (Mem.load Mfloat32 m bm 80) as [v0_m|] eqn:L0; [pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu0 ltac:(intros; exact (not_eq_sym Hbip_ne)) L0); congruence | exfalso; destruct (Mem.load_valid_access _ _ _ _ _ Hvz_v0) as [Hp Hal]; destruct (Mem.valid_access_load m Mfloat32 bm 80 (conj (fun o Ho => proj2 (Mem.unchanged_on_perm _ _ _ Hu0 bm o Cur Readable (not_eq_sym Hbip_ne) Hvb) (Hp o Ho)) Hal)) as [v0_m Lv0]; congruence]).
    lazymatch type of Hpy_v2 with Mem.load Mfloat32 _ bm 64 = Some (Vsingle ?py_) =>
      rename py_ into py;
      assert (Hpy_m : Mem.load Mfloat32 m bm 64 = Some (Vsingle py)) by (destruct (Mem.load Mfloat32 m bm 64) as [v0_m|] eqn:L0; [pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu02 ltac:(intros; exact (not_eq_sym Hbip_ne)) L0); congruence | exfalso; destruct (Mem.load_valid_access _ _ _ _ _ Hpy_v2) as [Hp Hal]; destruct (Mem.valid_access_load m Mfloat32 bm 64 (conj (fun o Ho => proj2 (Mem.unchanged_on_perm _ _ _ Hu02 bm o Cur Readable (not_eq_sym Hbip_ne) Hvb) (Hp o Ho)) Hal)) as [v0_m Lv0]; congruence]) end.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_y) as Hip1; cbn [Val.load_result] in Hip1.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst_y Mfloat32 b_ip 8 ltac:(right; right; cbn [size_chunk]; lia)) as Hip2; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2) in Hip2; cbn [Val.load_result] in Hip2.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst_y Mfloat32 b_ip 0 ltac:(right; left; cbn [size_chunk]; lia)) as Hip0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 Mfloat32 b_ip 0 ltac:(right; left; cbn [size_chunk]; lia)) in Hip0; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0) in Hip0; cbn [Val.load_result] in Hip0.
    (* Scall perform_ground_quarter_step *)
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._stepResult _)) _ _ _ Out_normal |- _ =>
      inv Hsq; [| exfalso; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end];
      lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._stepResult _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end end.
    a2_resolve_call MS._perform_ground_quarter_step MS._perform_ground_quarter_step Hsym_gq Hfd_gq.
    do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ => apply cl_eval_temp_inv in He; do 9 (rewrite PTree.gso in He by cl_ident_neq); rewrite Hlem in He; inv He end.
    lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ => eapply sl_eval_intendedPos_ptr in He; [subst | apply PTree.gss] end.
    repeat match goal with Hc : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr tarray Archi.ptr64] in Hc; inv Hc end.
    assert (Hvbip_ip : Mem.valid_block _ b_ip) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvbip]).
    lazymatch goal with Hfc_q : eval_funcall _ _ _ (Internal MS.f_perform_ground_quarter_step) _ _ _ _ |- _ =>
      destruct (Hqs k _ _ b_ip px py pz vx vz bfl o_fl ny ny2 _ _ _ Hk Hbip_ne Hbip_fr Hvbip_ip HPk Hpx_v Hpy_m Hpz_m Hvx_v Hvz_m Hfl_v Hny_v Hny2_eq Hip0 Hip1 Hip2 Hu_ip Hfc_q) as (HPk1 & Hvb1 & Hvbip1) end.
    lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sifthenelse _ Sbreak Sskip)) _ _ _ _ |- _ =>
      eapply (exec_sl_temp_only _ _ _ _ _ _ _ _ _ [MS._m; MS._i]) in Hbr; [destruct Hbr as (-> & _ & [Ho | Ho] & Hkeep) | vm_compute; reflexivity] end.
    + left; repeat split; [exact Ho | rewrite Hkeep by (right; left; reflexivity); rewrite PTree.gso by cl_ident_neq; cbn [set_opttemp]; do 10 (rewrite PTree.gso by cl_ident_neq); exact Hi | exact HPk1 | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by cl_ident_neq; cbn [set_opttemp]; do 10 (rewrite PTree.gso by cl_ident_neq); exact Hlem | exact Hvb1 | exact Hvbip1].
    + right; right; repeat split; [exact Ho | exact HPk1 | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by cl_ident_neq; cbn [set_opttemp]; do 10 (rewrite PTree.gso by cl_ident_neq); exact Hlem | exact Hvb1 | exact Hvbip1].
  - split; [exact HPA | split; [apply PTree.gss | exact (conj HvbA HvbipA)]].
Qed.

(* 4. Unconditional 70-TU `MS.f_perform_ground_step` Contract (0 `eval_funcall` / post-state hyps!) *)
Definition gs_bm_preserved (ge : genv) (m0 : mem) (bm b_o : block) (b : block) (o : Z) : Prop :=
  Mem.valid_block m0 b /\ b <> b_o /\ ~ is_sc_counter_sym ge b /\
  (b <> bm \/ o < 20 \/ (24 <= o < 60) \/ (72 <= o < 96) \/ (100 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o).

Theorem op_core70_perform_ground_step_exact :
  forall lp m0 bm b_nc b_o act px0 py0 pz0 t m' vres,
    jrb_linked_full_70 lp -> let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm -> ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc -> Mem.valid_block m0 b_nc ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ is_sc_counter_sym ge b_o ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle py0) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle pz0) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_ground_step) [Vptr bm Ptrofs.zero] t m' vres ->
    Mem.valid_block m' bm /\
    Mem.unchanged_on (gs_bm_preserved ge m0 bm b_o) m0 m' /\
    exists px' py' pz',
      Mem.load Mfloat32 m' bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 m' bm 68 = Some (Vsingle pz').
Proof.
  intros lp m0 bm b_nc b_o act px0 py0 pz0 t m' vres H70 ge Hnb0 Hvb0 Hbm_nsc Hsym_nc Hvb_nc0 Hmo0 Hbo_bm Hvbo0 Hbo_nsc Hpx0 Hpy0 Hpz0 Hact0 Hnshell Hfc.
  set (P := fun (_ : Z) (m : mem) =>
    Ple (Genv.genv_next ge) (Mem.nextblock m) /\ Mem.valid_block m bm /\ Mem.valid_block m b_o /\ Mem.valid_block m b_nc /\
    Mem.unchanged_on (gs_bm_preserved ge m0 bm b_o) m0 m /\
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) /\ Mem.load Mint32 m bm 12 = Some (Vint act) /\
    exists px py pz, Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\ Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\ Mem.load Mfloat32 m bm 68 = Some (Vsingle pz)).
  assert (HP0 : P 0 m0) by (split; [exact Hnb0 | split; [exact Hvb0 | split; [exact Hvbo0 | split; [exact Hvb_nc0 | split; [apply cl_unch_refl | split; [exact Hmo0 | split; [exact Hact0 | exists px0, py0, pz0; exact (conj Hpx0 (conj Hpy0 Hpz0))]]]]]]]).
  destruct (op_core70_perform_ground_step_loop_inv lp P m0 bm b_o t m' vres H70 Hvb0 Hbo_bm HP0)
    as (j & m_l & _ & (_ & Hvb_l & _ & _ & Hu_0l & _ & _ & px_l & py_l & pz_l & Lpx_l & Lpy_l & Lpz_l) & Hu_end).
  - intros k m m1 b_ip _ Hbip Hbip_fr Hu (Hnb & Hvb & Hvbo & Hvbnc & Hu0 & Hmo & Ha & px & py & pz & Hpx & Hpy & Hpz).
    split; [eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu)] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu | exact Hvb] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu | exact Hvbo] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu | exact Hvbnc] |].
    split; [eapply cl_unch_trans; [exact Hu0 | eapply cl_unch_weaken; [exact Hu | intros b o (Hv & _) Hvm; split; [exact Hvm | intros ->; exact (Hbip_fr Hv)]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Hmo] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Ha] |].
    exists px, py, pz; repeat split; (eapply Mem.load_unchanged_on; [exact Hu | intros; exact (conj Hvb (not_eq_sym Hbip)) | assumption]).
  - intros k m m_ip b_ip px py pz vx vz bfl o_fl ny ny2 tq mq vq _ Hbip Hbip_fr Hvbip_ip (Hnb & Hvb & Hvbo & Hvbnc & Hu0 & Hmo & Ha & _) Hpx Hpy Hpz _ _ _ _ _ Hip0 Hip1 Hip2 Hu_ip Hfc_q.
    assert (Hnb_ip : Ple (Genv.genv_next ge) (Mem.nextblock m_ip)) by (eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_ip)]).
    assert (Hvb_ip_bm : Mem.valid_block m_ip bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvb]).
    assert (Hvb_ip_nc : Mem.valid_block m_ip b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvbnc]).
    assert (Hip_nsc : ~ is_sc_counter_sym ge b_ip) by (intros (sym & Hs & _); exact (Hbip_fr (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hnb0))).
    assert (Hpx_ip : Mem.load Mfloat32 m_ip bm 60 = Some (Vsingle px)) by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Hpx]).
    assert (Hpy_ip : Mem.load Mfloat32 m_ip bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Hpy]).
    assert (Hpz_ip : Mem.load Mfloat32 m_ip bm 68 = Some (Vsingle pz)) by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Hpz]).
    assert (Ha_ip : Mem.load Mint32 m_ip bm 12 = Some (Vint act)) by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; exact (conj Hvb (not_eq_sym Hbip)) | exact Ha]).
    destruct (op_core70_perform_ground_quarter_step_exact lp m_ip bm b_ip b_nc act px py pz tq mq vq H70 Hnb_ip Hbip Hvb_ip_bm Hvbip_ip Hvb_ip_nc Hbm_nsc Hip_nsc Hsym_nc Hpx_ip Hpy_ip Hpz_ip Ha_ip Hnshell (ex_intro _ _ Hip0) Hip1 (ex_intro _ _ Hip2) Hfc_q)
      as (_ & Hvb_q & Hu_q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & px' & py' & pz' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lpx' & Lpy' & Lpz' & _).
    assert (Hu_m_mq : Mem.unchanged_on (gs_bm_preserved ge m0 bm b_o) m mq).
    { eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_ip | intros b o (Hv & _) Hvm; split; [exact Hvm | intros ->; exact (Hbip_fr Hv)]] |].
      eapply cl_unch_weaken; [exact Hu_q | intros b o (Hv & Hnbo & Hnsc & Hrng) Hvm; split; [exact Hvm | split; [intros ->; exact (Hbip_fr Hv) | split; [exact Hnsc | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]]]]. }
    split; [| split; [exact Hvb_q | eapply Plt_Ple_trans; [exact Hvbip_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)]]].
    split; [eapply Ple_trans; [exact Hnb_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)] |].
    split; [exact Hvb_q |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu_q | eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvbo]] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu_q | exact Hvb_ip_nc] |].
    split; [eapply cl_unch_trans; [exact Hu0 | exact Hu_m_mq] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_m_mq | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [exact Hvb0 | split; [exact (not_eq_sym Hbo_bm) | split; [exact Hbm_nsc | right; lia]]] | exact Hmo] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_m_mq | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb0 | split; [exact (not_eq_sym Hbo_bm) | split; [exact Hbm_nsc | right; lia]]] | exact Ha] |].
    exists px', py', pz'; exact (conj Lpx' (conj Lpy' Lpz')).
  - intros j m_l _ (_ & _ & Hvbo & _ & _ & Hmo & _); exact (conj Hmo Hvbo).
  - exact Hfc.
  - split; [eapply Mem.valid_block_unchanged_on; [exact Hu_end | exact Hvb_l] |].
    split; [eapply cl_unch_trans; [exact Hu_0l | eapply cl_unch_weaken; [exact Hu_end | intros b o (Hv & Hnbo & _ & Hrng) _; split; [exact Hv | split; [exact Hnbo | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]]]] |].
    exists px_l, py_l, pz_l; repeat split; (eapply Mem.load_unchanged_on; [exact Hu_end | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb0 | split; [exact (not_eq_sym Hbo_bm) | right; lia]] | assumption]).
Qed.
