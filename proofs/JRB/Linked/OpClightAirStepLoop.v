(* ======================================================================= *)
(* OpClightAirStepLoop.v -- Operational `ClightBigstep` Loop Driver for    *)
(*   `mario_step.f_perform_air_step` (split from OpClightStepLoops.v)      *)
(*                                                                         *)
(* Directly instantiates `OpPerformStepLoops.exec_for_lt4_invariant` via   *)
(* `OpClightStepLoops.exec_seq_for_lt4_inv` on the REAL `for (i=0;i<4;i++)`*)
(* loop of `MS.f_perform_air_step`, deriving exact `f32_air_intended`,     *)
(* chaining `peakHeight`, `mario_get_terrain_sound_addend`,                *)
(* `apply_gravity` (`OpMarioStep.linked_apply_gravity_default`),           *)
(* `apply_vertical_wind` (`OpClightStepHelpers.op_apply_vertical_wind_noop`*)
(* ), `vec3f_copy`, `vec3s_set`, and stack `free_list`.                    *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform
  OpPerformStepLoops OpClightStepHelpers OpClightStepLoops.

Local Open Scope Z_scope.

Module M   := mario.
Module MS  := mario_step.
Module MU  := math_util.
Module CSH := OpClightStepHelpers.
Import OpClightStepLoops.


(* ----------------------------------------------------------------------- *)
(* 3. Full `ClightBigstep` Loop Driver: `mario_step.f_perform_air_step`    *)
(* ----------------------------------------------------------------------- *)

Theorem op_clight_perform_air_step_loop_inv :
  forall lp (P : Z -> mem -> Prop) (Qgrav : mem -> mem -> Prop) m0 bm stepArg t m' vres,
    JRBLinkCore.jrb_linked_core lp -> Mem.valid_block m0 bm -> P 0 m0 ->
    (forall k m m1 b_ip,
       0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
       Mem.unchanged_on (fun b ofs => Mem.valid_block m b /\ b <> b_ip /\ (b <> bm \/ ofs < 96 \/ 100 <= ofs)) m m1 ->
       P k m -> P k m1) ->
    (forall k m,
       0 <= k < 4 -> P k m ->
       exists px py pz vx vy vz,
         Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\ Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\
         Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) /\ Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) /\
         Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) /\ Mem.load Mfloat32 m bm 80 = Some (Vsingle vz)) ->
    (forall k m m_ip b_ip px py pz vx vy vz tq mq vq,
       0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip -> P k m ->
       Mem.load Mfloat32 m bm 60 = Some (Vsingle px) -> Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
       Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) -> Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
       Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) -> Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
       Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (OpMarioStep.f32_air_intended px vx)) ->
       Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle (OpMarioStep.f32_air_intended py vy)) ->
       Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (OpMarioStep.f32_air_intended pz vz)) ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
       eval_funcall function_entry2 (globalenv lp) m_ip
         (Internal MS.f_perform_air_quarter_step) [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero; Vint stepArg] tq mq vq ->
       P (k + 1) mq /\ Mem.valid_block mq bm) ->
    (forall j m_l,
       0 <= j <= 4 -> P j m_l ->
       exists b_o px py pz,
         Mem.load Mptr m_l bm 136 = Some (Vptr b_o Ptrofs.zero) /\
         Mem.load Mfloat32 m_l bm 60 = Some (Vsingle px) /\
         Mem.load Mfloat32 m_l bm 64 = Some (Vsingle py) /\
         Mem.load Mfloat32 m_l bm 68 = Some (Vsingle pz) /\
         b_o <> bm /\ Mem.valid_block m_l bm /\ Mem.valid_block m_l b_o /\
         exists b_fl o_fl ft,
           Mem.load Mptr m_l bm 104 = Some (Vptr b_fl o_fl) /\ 0 <= Ptrofs.unsigned o_fl <= 1000000 /\
           Mem.load Mint16signed m_l b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\ Int.signed ft <> 56 /\
           (b_fl <> bm \/ Ptrofs.unsigned o_fl + 2 <= 20 \/ 192 <= Ptrofs.unsigned o_fl)) ->
    (forall j m_l m_pre,
       0 <= j <= 4 -> P j m_l ->
       Mem.unchanged_on (fun b ofs => b <> bm \/ ofs < 20 \/ (24 <= ofs /\ ofs < 188) \/ 192 <= ofs) m_l m_pre ->
       (forall t_g m_g v_g,
          eval_funcall function_entry2 (globalenv lp) m_pre (Internal MS.f_apply_gravity) [Vptr bm Ptrofs.zero] t_g m_g v_g ->
          Qgrav m_l m_g /\
          Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_pre m_g /\
          (forall b_fl o_fl ft,
             Mem.load Mint16signed m_l b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) ->
             (b_fl <> bm \/ Ptrofs.unsigned o_fl + 2 <= 20 \/ 192 <= Ptrofs.unsigned o_fl) ->
             Mem.load Mint16signed m_g b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft))) /\
       (Mem.load Mint32 m_pre bm 12 = Some (Vint (Int.repr OpPerformStepLoops.PSL_ACT_FLYING)) ->
        Qgrav m_l m_pre)) ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal MS.f_perform_air_step) [Vptr bm Ptrofs.zero; Vint stepArg] t m' vres ->
    exists j m_loop m_grav,
      0 <= j <= 4 /\ P j m_loop /\ Qgrav m_loop m_grav /\ Mem.unchanged_on (fun b _ => b = bm) m_grav m'.
Proof.
  intros lp P Qgrav m0 bm stepArg t m' vres Hcore Hvb0 HP0 Hframe Hrd Hqs Hpost Hgrav Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore)
    as (_ & Hce & _ & _ & _ & (b_aq & Hsym_aq & Hfd_aq) &
        (b_ag & Hsym_ag & Hfd_ag) & (b_vw & Hsym_vw & Hfd_vw) & (b_ts & Hsym_ts & Hfd_ts)).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MS.f_perform_air_step] in Ha; inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MS.f_perform_air_step bind_parameter_temps create_undef_temps] in Hb; inv Hb end.
  match goal with Hbs : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_air_step) _ _ _ _ |- _ => cbn [fn_body MS.f_perform_air_step] in Hbs end.
  rename b1 into b_ip.
  match goal with Halc : Mem.alloc m0 0 _ = (?mA, b_ip) |- _ =>
    assert (Hbip_fr : ~ Mem.valid_block m0 b_ip) by (eapply Mem.fresh_block_alloc; exact Halc);
    assert (Hbip_ne : b_ip <> bm) by (intro Heq; subst b_ip; exact (Hbip_fr Hvb0));
    pose proof (Mem.alloc_unchanged_on (fun b ofs => Mem.valid_block m0 b /\ b <> b_ip /\ (b <> bm \/ ofs < 96 \/ 100 <= ofs)) _ _ _ _ _ Halc) as Hu_al;
    assert (HvbA : Mem.valid_block mA bm) by (eapply Mem.valid_block_alloc; [exact Halc | exact Hvb0]) end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._stepResult _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._stepResult _) _ _ _ _ |- _ => inv Hs end.
  OpMarioStep.step_seq_na.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hw_o & _);
    eapply (sl_exec_m_field_assign _ _ _ _ bm MS._wall (tptr (Tstruct MS._Surface noattr)) Mptr 96) in Has;
      [destruct Has as (_ & -> & _ & v_w & Hst_w)
      | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | exact Hw_o | reflexivity | lia] end.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al
                (Mem.store_unchanged_on (fun b ofs => Mem.valid_block m0 b /\ b <> b_ip /\ (b <> bm \/ ofs < 96 \/ 100 <= ofs)) _ _ _ _ _ _ Hst_w
                   ltac:(intros i Hi (_ & _ & [Hne | [Hlo | Hhi]]); [congruence | cbn [size_chunk Mptr Archi.ptr64] in Hi; lia | cbn [size_chunk Mptr Archi.ptr64] in Hi; lia]))) as Hu_aw.
  assert (HPW : P 0 _) by (eapply Hframe; [lia | exact Hbip_ne | exact Hbip_fr | exact Hu_aw | exact HP0]).
  assert (HvbW : Mem.valid_block _ bm) by (eapply Mem.store_valid_block_1; [exact Hst_w | exact HvbA]).
  set (Pinv := fun k (le : temp_env) (m : mem) =>
         P k m /\ le ! MS._m = Some (Vptr bm Ptrofs.zero) /\ le ! MS._stepArg = Some (Vint stepArg) /\ Mem.valid_block m bm).
  match goal with Hlp : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._i _) (Sloop _ _)) _) _ _ _ _ |- _ =>
    eapply (exec_seq_for_lt4_inv
              (globalenv lp) (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env)
              _ _ MS._i _ _ Pinv) in Hlp end.
  - match goal with Hlp : exists j le_l m_l t_t, _ /\ Pinv j le_l m_l /\ _ |- _ =>
      destruct Hlp as (j & le_l & m_l & t_t & Hj & (HPj & Hlem_l & _ & Hvb_l) & Htail_l) end.
    (* 1. peakHeight *)
    OpMarioStep.step_seq_na.
    match goal with Hpk : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'10 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv Hpk; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'10 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end.
    match goal with
    | Hpk_if : exec_stmt _ _ _ _ ?m_cur (if b then _ else Sskip) _ _ _ _,
      Htail0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some MS._t'5) ?ef ?ea) ?sa) ?sr) ?t_rest ?le_rest ?m_rest ?out_rest |- _ =>
      assert (Hu_pk : exists m_pk le_pk,
        le_pk ! MS._m = Some (Vptr bm Ptrofs.zero) /\
        Mem.unchanged_on (fun b ofs => b <> bm \/ ofs < 20 \/ (24 <= ofs /\ ofs < 188) \/ 192 <= ofs) m_cur m_pk /\
        exec_stmt function_entry2 (globalenv lp) (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env)
          le_pk m_pk (Ssequence (Ssequence (Scall (Some MS._t'5) ef ea) sa) sr) t_rest le_rest m_rest out_rest) end.
    { destruct b.
      - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'11 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'11 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._peakHeight _) _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpk_o & _);
          eapply (sl_exec_m_field_assign _ _ _ _ bm MS._peakHeight tfloat Mfloat32 188) in Has;
            [destruct Has as (_ & -> & _ & v_pk & Hst_pk)
            | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem_l | exact Hpk_o | reflexivity | lia] end.
        match goal with Htail0 : exec_stmt _ _ _ ?leP ?mP (Ssequence (Ssequence (Scall (Some MS._t'5) _ _) _) _) _ _ _ _ |- _ =>
          exists mP, leP; split; [repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem_l | split; [| exact Htail0]] end.
        eapply Mem.store_unchanged_on; [exact Hst_pk | intros i Hi [Hne | Hdj]; [congruence | cbn [size_chunk Mptr Archi.ptr64] in Hi; lia]].
      - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        match goal with Htail0 : exec_stmt _ _ _ ?leP ?mP (Ssequence (Ssequence (Scall (Some MS._t'5) _ _) _) _) _ _ _ _ |- _ =>
          exists mP, leP; split; [rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_l | split; [apply Mem.unchanged_on_refl | exact Htail0]] end. }
    destruct Hu_pk as (m_pk & le_pk & Hlem_pk & Hu_pk & Htail).
    (* 2. terrainSoundAddend *)
    inv Htail; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'5) _ _) _) _ _ _ _ |- _ =>
      inv Hs; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
              | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end].
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'5) _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ _ |- _ => inv Hc end.
    sl_resolve_call MS._mario_get_terrain_sound_addend Hsym_ts Hfd_ts.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite Hlem_pk in He; inv He end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
    match goal with Hfc_ts : eval_funcall _ _ _ (Internal M.f_mario_get_terrain_sound_addend) _ _ _ _ |- _ =>
      pose proof (CSH.op_mario_get_terrain_sound_addend_pure _ _ _ _ _ _ Hfc_ts) as [-> _]; clear Hfc_ts end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & Hts_o & _);
      eapply (sl_exec_m_field_assign _ _ _ _ bm MS._terrainSoundAddend tuint Mint32 20) in Has;
        [destruct Has as (_ & -> & _ & v_ts & Hst_ts)
        | exact Hce | cbn [set_opttemp]; rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_pk
        | exact Hts_o | reflexivity | lia] end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_pk
                  (Mem.store_unchanged_on (fun b ofs => b <> bm \/ ofs < 20 \/ (24 <= ofs /\ ofs < 188) \/ 192 <= ofs) _ _ _ _ _ _ Hst_ts
                     ltac:(intros i Hi [Hne | Hdj]; [congruence | cbn [size_chunk Mptr Archi.ptr64] in Hi; lia]))) as Hu_pre.
    (* 3. if (m->action != ACT_FLYING) apply_gravity(m) *)
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'9 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'9 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ MS._action _) _ |- _ =>
      eapply OpMarioStep.eval_expr_action_load in He; [| exact Hce | cbn [set_opttemp]; rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_pk] end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end.
    destruct (Hgrav j _ _ Hj HPj Hu_pre) as [Hgrav_call Hgrav_fly].
    match goal with
    | Hpj0 : P j ?m_l0,
      Hg_if : exec_stmt _ _ _ _ ?m_pre0 (if _ then Scall None (Evar MS._apply_gravity _) _ else Sskip) _ _ _ _,
      Htg0 : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar MS._apply_vertical_wind ?et) ?ea) ?sr) ?t_g0 ?le_g1 ?m_g1 ?out_g1 |- _ =>
      assert (Hpost_g : exists m_g le_g,
        le_g ! MS._m = Some (Vptr bm Ptrofs.zero) /\
        Qgrav m_l0 m_g /\
        Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_pre0 m_g /\
        (forall b_fl o_fl ft,
           Mem.load Mint16signed m_l0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) ->
           (b_fl <> bm \/ Ptrofs.unsigned o_fl + 2 <= 20 \/ 192 <= Ptrofs.unsigned o_fl) ->
           Mem.load Mint16signed m_g b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft)) /\
        exec_stmt function_entry2 (globalenv lp) (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env)
          le_g m_g (Ssequence (Scall None (Evar MS._apply_vertical_wind et) ea) sr) t_g0 le_g1 m_g1 out_g1) end.
    { match goal with Hg_if : exec_stmt _ _ _ _ _ (if ?bb then Scall None (Evar MS._apply_gravity _) _ else Sskip) _ _ _ _ |- _ => destruct bb; [cbn in Hg_if; inv Hg_if | cbn in Hg_if; inv Hg_if] end.
      - sl_resolve_call MS._apply_gravity Hsym_ag Hfd_ag.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gso in He by (intro H_; discriminate H_);
          cbn [set_opttemp] in He; rewrite PTree.gso in He by (intro H_; discriminate H_); rewrite Hlem_pk in He; inv He end.
        match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
        repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
        match goal with Hfc_g : eval_funcall _ _ _ (Internal MS.f_apply_gravity) _ _ ?mg _,
                        Htg : exec_stmt _ _ _ ?leg ?mg (Ssequence (Scall None (Evar MS._apply_vertical_wind _) _) _) _ _ _ _ |- _ =>
          destruct (Hgrav_call _ _ _ Hfc_g) as (HQ & Hug & Hflg); exists mg, leg;
          split; [cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem_pk
                 | split; [exact HQ | split; [exact Hug | split; [exact Hflg | exact Htg]]]] end.
      - match goal with Heq : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
          inv Heq; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
          match goal with H1 : eval_expr _ _ _ _ (Etempvar MS._t'9 _) _ |- _ =>
            apply OpMarioStep.eval_expr_Etempvar_inv in H1; rewrite PTree.gss in H1; inv H1 end;
          match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
            apply OpMarioStep.eval_expr_Econst_int_inv in H2; subst end;
          match goal with Hs : sem_binary_operation ?ce_c One ?vv _ _ _ ?m_c = Some _ |- _ =>
            destruct vv as [| ii | | | |]; cbn [typeof] in Hs;
            try (cbn [sem_binary_operation sem_cmp classify_cmp sem_binarith sem_cast classify_cast binarith_type] in Hs; discriminate Hs);
            change (sem_binary_operation ce_c One (Vint ii) tuint (Vint (Int.repr 277350553)) tint m_c)
              with (Some (Val.of_bool (negb (Int.eq ii (Int.repr 277350553))))) in Hs;
            inv Hs end end.
        lazymatch goal with
        | Hld : Mem.load Mint32 _ bm 12 = Some (Vint ?ii),
          Hb : bool_val (Val.of_bool (negb (Int.eq ?ii ?c))) _ ?m_c = Some false |- _ =>
          assert (Hi_fly : ii = Int.repr OpPerformStepLoops.PSL_ACT_FLYING)
            by (assert (Hb' : bool_val (Val.of_bool (negb (Int.eq ii c))) tint m_c = Some false) by exact Hb;
                destruct (Int.eq ii c) eqn:E;
                [pose proof (Int.eq_spec ii c) as Hs; rewrite E in Hs; exact Hs
                | unfold tint in Hb'; cbn [negb Val.of_bool Vtrue Vfalse bool_val classify_bool] in Hb'; discriminate Hb']);
          subst ii end.
        match goal with Htg0 : exec_stmt _ _ _ ?leg ?m_pre0 (Ssequence (Scall None (Evar MS._apply_vertical_wind _) _) _) _ _ _ _ |- _ =>
          exists m_pre0, leg; split; [cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem_pk
                                     | split; [apply Hgrav_fly; assumption | split; [apply Mem.unchanged_on_refl | split; [| exact Htg0]]]] end.
        intros b_fl o_fl ft Hfl Hdj; eapply Mem.load_unchanged_on;
          [exact Hu_pre | intros off Hof; cbn [size_chunk Mptr Archi.ptr64] in Hof; destruct Hdj as [Hne | [Hlo | Hhi]]; [left; exact Hne | right; lia | right; lia] | exact Hfl]. }
    destruct Hpost_g as (m_g & le_g & Hlem_g & HQg & Hu_g & Hfl_g & Htail_g).
    (* 4. apply_vertical_wind(m) -> noop *)
    destruct (Hpost j _ Hj HPj) as (b_o & px_l & py_l & pz_l & Hmo_l & Hpx_l & Hpy_l & Hpz_l & Hbo_ne & _ & Hvbo_l &
      (b_fl & o_fl & ft & Hfl_l & Hofl & Hft_l & Hne56 & Hdj)).
    assert (Hmo_g : Mem.load Mptr m_g bm 136 = Some (Vptr b_o Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] |
          eapply Mem.load_unchanged_on; [exact Hu_pre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hmo_l]]).
    assert (Hpx_g : Mem.load Mfloat32 m_g bm 60 = Some (Vsingle px_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] |
          eapply Mem.load_unchanged_on; [exact Hu_pre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hpx_l]]).
    assert (Hpy_g : Mem.load Mfloat32 m_g bm 64 = Some (Vsingle py_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] |
          eapply Mem.load_unchanged_on; [exact Hu_pre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hpy_l]]).
    assert (Hpz_g : Mem.load Mfloat32 m_g bm 68 = Some (Vsingle pz_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] |
          eapply Mem.load_unchanged_on; [exact Hu_pre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hpz_l]]).
    assert (Hvbo_g : Mem.valid_block m_g b_o)
      by (eapply Plt_Ple_trans; [eapply Plt_Ple_trans; [exact Hvbo_l | exact (Mem.unchanged_on_nextblock _ _ _ Hu_pre)] | exact (Mem.unchanged_on_nextblock _ _ _ Hu_g)]).
    assert (Hfl_g_ptr : Mem.load Mptr m_g bm 104 = Some (Vptr b_fl o_fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] |
          eapply Mem.load_unchanged_on; [exact Hu_pre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hfl_l]]).
    assert (Hft_g : Mem.loadv Mint16signed m_g (Vptr b_fl o_fl) = Some (Vint ft))
      by (cbn [Mem.loadv]; exact (Hfl_g _ _ _ Hft_l Hdj)).
    assert (Hvb_g : Mem.valid_block m_g bm)
      by (eapply Mem.load_valid_access in Hmo_g as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 136 ltac:(cbn [size_chunk Mptr Archi.ptr64]; lia))).
    inv Htail_g; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar MS._apply_vertical_wind _) _) _ _ _ _ |- _ => inv Hc; congruence end].
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar MS._apply_vertical_wind _) _) _ _ _ _ |- _ => inv Hc end.
    sl_resolve_call MS._apply_vertical_wind Hsym_vw Hfd_vw.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite Hlem_g in He; inv He end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
    repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
    match goal with Hfc_vw : eval_funcall _ _ m_g (Internal MS.f_apply_vertical_wind) _ _ _ _ |- _ =>
      pose proof (CSH.op_apply_vertical_wind_noop lp m_g bm b_fl o_fl ft _ _ _ Hcore Hfl_g_ptr Hft_g Hne56 Hfc_vw) as [-> _]; clear Hfc_vw end.
    (* 5. vec3f_copy + vec3s_set + return + free_list *)
    OpMarioStep.step_seq_na.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'8 _) _) _ _ _ _,
                    Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'6 _) _) _) _ _ _ _ |- _ =>
      inv Hs2; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'6 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'7 _) _) _ _ _ _ |- _ =>
          inv H3; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                  | match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end] end
                | match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end] end];
      match goal with Hga : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'6 _) _) _ _ _ _ |- _ =>
        assert (Hgfx : exec_stmt function_entry2 (globalenv lp)
                         (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env) _ _
                         (Ssequence _ _) _ _ _ _) by (eapply exec_Sseq_1; [exact Hs1 | exact Hga]) end end.
    eapply (sl_exec_gfx_copy_and_angle_preserves_bm lp _ _ _ bm b_o px_l py_l pz_l MS._t'8 MS._t'6 MS._t'7) in Hgfx;
      [destruct Hgfx as [_ Hu_gfx]
      | exact Hcore | rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gempty | rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gempty
      | discriminate | discriminate | discriminate | discriminate
      | cbn [set_opttemp]; exact Hlem_g
      | exact Hmo_g | exact Hpx_g | exact Hpy_g | exact Hpz_g | exact Hbo_ne | exact Hvb_g | exact Hvbo_g].
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      eapply CSH.exec_stmt_no_mem_write in Hr; [destruct Hr as [-> _] | vm_compute; reflexivity] end.
    match goal with Hfr : Mem.free_list _ _ = Some m' |- _ =>
      pose proof (CSH.cks_free_single_env_unch (fun b _ => b = bm) _ _ _ _ _ _ Hfr
                    ltac:(intros ? Heq; exact (Hbip_ne Heq))) as Hu_fr end.
    match goal with Hpj0 : P j ?m_l0 |- _ =>
      exists j, m_l0, m_g; split; [exact Hj | split; [exact Hpj0 | split; [exact HQg | eapply Mem.unchanged_on_trans; [exact Hu_gfx | exact Hu_fr]]]] end.
  - intros k le m v_i [HPk [Hlem [Hsa Hvb]]]; repeat split; [exact HPk | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem | rewrite PTree.gso by (intro H_; discriminate H_); exact Hsa | exact Hvb].
  - intros k le m tr1 le1 m_end1 out1 Hk Hi [HPk [Hlem [Hsa Hvb]]] Hbody; clear Hcore.
    destruct (Hrd k m Hk HPk) as (px & py & pz & vx & vy & vz & Hpx & Hpy & Hpz & Hvx & Hvy & Hvz).
    (* intendedPos[0] *)
    OpMarioStep.step_seq_na.
    repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpx in He; inv He | exact Hce | exact Hlem | lia] end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvx in He; inv He | exact Hce | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 0 _ (OpMarioStep.f32_air_intended px vx)) in Has;
        [destruct Has as (_ & -> & _ & Hst0) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; eapply sl_eval_air_intended_inv in Hv0; [exact Hv0 | rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gss | apply PTree.gss]] end.
    pose proof (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst0 ltac:(intros ? ? Hne; congruence)) as Hu0.
    (* intendedPos[1] *)
    OpMarioStep.step_seq_na.
    assert (Hpy0 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu0 | intros; congruence | exact Hpy]).
    assert (Hvy0 : Mem.load Mfloat32 _ bm 76 = Some (Vsingle vy)) by (eapply Mem.load_unchanged_on; [exact Hu0 | intros; congruence | exact Hvy]).
    repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 1) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpy0 in He; inv He | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | lia] end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 1) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvy0 in He; inv He | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 1 _ (OpMarioStep.f32_air_intended py vy)) in Has;
        [destruct Has as (_ & -> & _ & Hst1) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; eapply sl_eval_air_intended_inv in Hv0; [exact Hv0 | rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gss | apply PTree.gss]] end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst1 ltac:(intros ? ? Hne; congruence))) as Hu01.
    (* intendedPos[2] *)
    OpMarioStep.step_seq_na.
    assert (Hpz1 : Mem.load Mfloat32 _ bm 68 = Some (Vsingle pz)) by (eapply Mem.load_unchanged_on; [exact Hu01 | intros; congruence | exact Hpz]).
    assert (Hvz1 : Mem.load Mfloat32 _ bm 80 = Some (Vsingle vz)) by (eapply Mem.load_unchanged_on; [exact Hu01 | intros; congruence | exact Hvz]).
    repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpz1 in He; inv He | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | lia] end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvz1 in He; inv He | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 2 _ (OpMarioStep.f32_air_intended pz vz)) in Has;
        [destruct Has as (_ & -> & _ & Hst2) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; eapply sl_eval_air_intended_inv in Hv0; [exact Hv0 | rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gss | apply PTree.gss]] end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu01 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst2 ltac:(intros ? ? Hne; congruence))) as Hu_ip0.
    match goal with Hu : Mem.unchanged_on (fun b _ => b <> b_ip) ?mA ?mB |- _ =>
      tryif constr_eq Hu Hu_ip0 then
        assert (Hu_ip : Mem.unchanged_on (fun b _ => Mem.valid_block mA b /\ b <> b_ip) mA mB)
          by (eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? [_ Hne] _; exact Hne])
      else fail end.
    cbn [Z.mul Pos.mul] in Hst0, Hst1, Hst2.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as Hip2; cbn [Val.load_result] in Hip2.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst2 Mfloat32 b_ip 4 ltac:(right; first [left; cbn [size_chunk Mptr Archi.ptr64]; lia | right; cbn [size_chunk Mptr Archi.ptr64]; lia])) as Hip1;
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1) in Hip1; cbn [Val.load_result] in Hip1.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst2 Mfloat32 b_ip 0 ltac:(right; first [left; cbn [size_chunk Mptr Archi.ptr64]; lia | right; cbn [size_chunk Mptr Archi.ptr64]; lia])) as Hip0;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 Mfloat32 b_ip 0 ltac:(right; first [left; cbn [size_chunk Mptr Archi.ptr64]; lia | right; cbn [size_chunk Mptr Archi.ptr64]; lia])) in Hip0;
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0) in Hip0; cbn [Val.load_result] in Hip0.
    (* Scall perform_air_quarter_step *)
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._quarterStepResult _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
    sl_resolve_call MS._perform_air_quarter_step Hsym_aq Hfd_aq.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite Hlem in He; inv He end.
    match goal with He : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ => eapply sl_eval_intendedPos_ptr in He; [subst | apply PTree.gss] end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._stepArg _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite Hsa in He; inv He end.
    repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
  repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
    match goal with Hfc_q : eval_funcall _ _ _ (Internal MS.f_perform_air_quarter_step) _ _ _ _ |- _ =>
      pose proof (Hqs k _ _ b_ip px py pz vx vy vz _ _ _ Hk Hbip_ne Hbip_fr HPk Hpx Hpy Hpz Hvx Hvy Hvz Hip0 Hip1 Hip2 Hu_ip Hfc_q) as [HPk1 Hvb1] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._quarterStepResult _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop One _ _ _) _ _) _) _ _ _ _ |- _ =>
      eapply (exec_sl_temp_only _ _ _ _ _ _ _ _ _ [MS._m; MS._i; MS._stepArg]) in Hbr; [destruct Hbr as (-> & _ & [Ho | Ho] & Hkeep) | vm_compute; reflexivity] end.
    + left; repeat split;
      [exact Ho
      | rewrite Hkeep by (right; left; reflexivity); rewrite PTree.gso by (intro H_; discriminate H_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hi
      | exact HPk1
      | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by (intro H_; discriminate H_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem
      | rewrite Hkeep by (right; right; left; reflexivity); rewrite PTree.gso by (intro H_; discriminate H_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hsa
      | exact Hvb1].
    + right; right; repeat split;
      [exact Ho | exact HPk1
      | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by (intro H_; discriminate H_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem
      | rewrite Hkeep by (right; right; left; reflexivity); rewrite PTree.gso by (intro H_; discriminate H_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hsa
      | exact Hvb1].
  - split; [exact HPW | split; [repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | split; [rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gss | exact HvbW]]].
Qed.

Definition default_grav_ok (m : mem) (bm : block) (vy : float32) : Prop :=
  exists act flags input,
    Mem.load Mint32 m bm 12 = Some (Vint act) /\
    Mem.load Mint32 m bm 4 = Some (Vint flags) /\
    Mem.load Mint16unsigned m bm 2 = Some (Vint input) /\
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) /\
    act <> Int.repr OpPerformStepLoops.PSL_ACT_FLYING /\
    act <> Int.repr OpMarioStep.c_ACT_TWIRLING /\
    act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON /\
    act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP /\
    act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK /\
    act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN /\
    act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST /\
    act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB /\
    act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN /\
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero /\
    (Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
     Float32.cmp Cgt vy OpMarioStep.f32_20 = false) /\
    (Int.and flags (Int.repr OpMarioStep.c_MARIO_WING_CAP) = Int.zero \/
     Int.and input (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero).

Theorem op_clight_air_step_default_gravity_bridge :
  forall lp m_l m_pre bm vy,
    JRBLinkCore.jrb_linked_core lp ->
    default_grav_ok m_l bm vy ->
    Mem.unchanged_on (fun b ofs => b <> bm \/ ofs < 20 \/ (24 <= ofs /\ ofs < 188) \/ 192 <= ofs) m_l m_pre ->
    (forall t_g m_g v_g,
       eval_funcall function_entry2 (globalenv lp) m_pre (Internal MS.f_apply_gravity) [Vptr bm Ptrofs.zero] t_g m_g v_g ->
       (Mem.load Mfloat32 m_g bm 76 = Some (Vsingle (OpMarioStep.f32_grav_step vy OpMarioStep.f32_4 OpMarioStep.f32_neg75)) /\
        Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_l m_g) /\
       Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_pre m_g /\
       (forall b_fl o_fl ft,
          Mem.load Mint16signed m_l b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) ->
          (b_fl <> bm \/ Ptrofs.unsigned o_fl + 2 <= 20 \/ 192 <= Ptrofs.unsigned o_fl) ->
          Mem.load Mint16signed m_g b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft))) /\
    (Mem.load Mint32 m_pre bm 12 = Some (Vint (Int.repr OpPerformStepLoops.PSL_ACT_FLYING)) ->
     Mem.load Mfloat32 m_pre bm 76 = Some (Vsingle (OpMarioStep.f32_grav_step vy OpMarioStep.f32_4 OpMarioStep.f32_neg75)) /\
     Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_l m_pre).
Proof.
  intros lp m_l m_pre bm vy Hcore
    (act & flags & input & Hact & Hflg & Hin & Hvy & Hnfly & Hn1 & Hn2 & Hn3 & Hn4 & Hn5 & Hn6 & Hn7 & Hn8 & Hmw & Hcj & Hwc) Hupre.
  assert (Hact_p : Mem.load Mint32 m_pre bm 12 = Some (Vint act)) by (eapply Mem.load_unchanged_on; [exact Hupre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hact]).
  assert (Hflg_p : Mem.load Mint32 m_pre bm 4 = Some (Vint flags)) by (eapply Mem.load_unchanged_on; [exact Hupre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hflg]).
  assert (Hin_p : Mem.load Mint16unsigned m_pre bm 2 = Some (Vint input)) by (eapply Mem.load_unchanged_on; [exact Hupre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hin]).
  assert (Hvy_p : Mem.load Mfloat32 m_pre bm 76 = Some (Vsingle vy)) by (eapply Mem.load_unchanged_on; [exact Hupre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Hvy]).
  split.
  - intros t_g m_g v_g Hfcg.
    destruct (OpMarioStep.linked_apply_gravity_default lp Hcore m_pre bm act flags input vy t_g m_g v_g
                Hact_p Hflg_p Hin_p Hvy_p Hn1 Hn2 Hn3 Hn4 Hn5 Hn6 Hn7 Hn8 Hmw Hcj Hwc Hfcg) as [Hu_g Hvy_g].
    assert (Hvb_p : Mem.valid_block m_pre bm)
      by (eapply Mem.load_valid_access in Hact_p as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 12 ltac:(cbn; lia))).
    assert (Hu_st : Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_pre m_g).
    { eapply Mem.unchanged_on_implies; [exact Hu_g | intros b ofs [-> Hdj] _; unfold OpMarioStep.outside_m_ranges_valid; split; [exact Hvb_p | right; intros Hex; inv Hex; [unfold OpMarioStep.in_range in *; cbn in *; lia | match goal with H : Exists _ nil |- _ => inv H end]]]. }
    split; [split | split].
    + exact Hvy_g.
    + eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hupre | intros b ofs [-> Hdj] _; right; lia] | exact Hu_st].
    + exact Hu_st.
    + intros b_fl o_fl ft Hfl Hdj.
      assert (Hfl_p : Mem.load Mint16signed m_pre b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft))
        by (eapply Mem.load_unchanged_on; [exact Hupre | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; destruct Hdj as [Hne | [Hlo | Hhi]]; [left; exact Hne | right; lia | right; lia] | exact Hfl]).
      assert (Hvb_fl : Mem.valid_block m_pre b_fl)
        by (eapply Mem.load_valid_access in Hfl_p as [Hp _]; eapply Mem.perm_valid_block; exact (Hp (Ptrofs.unsigned o_fl) ltac:(cbn; lia))).
      eapply Mem.load_unchanged_on; [exact Hu_g | intros i Hi; cbn [size_chunk Mptr Archi.ptr64] in Hi; unfold OpMarioStep.outside_m_ranges_valid; split; [exact Hvb_fl |] | exact Hfl_p].
      destruct Hdj as [Hne | [Hlo | Hhi]]; [left; exact Hne | right; intros Hex; inv Hex; [unfold OpMarioStep.in_range in *; cbn in *; lia | match goal with H : Exists _ nil |- _ => inv H end] | right; intros Hex; inv Hex; [unfold OpMarioStep.in_range in *; cbn in *; lia | match goal with H : Exists _ nil |- _ => inv H end]].
  - intros Hfly; rewrite Hact_p in Hfly; inv Hfly; congruence.
Qed.
