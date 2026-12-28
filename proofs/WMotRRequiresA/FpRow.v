(* ====================================================================== *)
(* FpRow (GOAL 2, 2026-12-25): act_first_person's case row, from fworld   *)
(* and PoolData.pool_w (fp_row_pool: StatSplit.grp_case_row at the label  *)
(* ACT_FIRST_PERSON with pool_w at the call).                             *)
(*                                                                        *)
(* The handler calls set_camera_mode(m->area->camera, ..) before anything *)
(* it walks: on entry (after lower_background_noise) and on leaving       *)
(* (after raise_background_noise).  ScmHole crosses both, StCut walks the *)
(* rest.  Its level_trigger_warp(m, WARP_OP_LOOK_UP) is never reached: it *)
(* needs a SURFACE_LOOK_UP_WARP (47) floor, and WMotR has none, so no     *)
(* general form of StHole.ltw_hole is needed (that warp's source node is  *)
(* not one warp_w allows).                                                *)
(* ====================================================================== *)
From Coq Require Import List ZArith Lia Bool Relations Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs
  Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_stationary level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor
  RealFrameValue ActionValueFrame HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked AirborneSurface.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirSplit AirXc AirRun AirSum
  FfRun KbRun WithGe MvKeep KbRow MovSplit StatSplit MvRun MvJoin MvRow ProRows StCut StWk.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
From SM64.Proofs.WMotRRequiresA Require Import PoolData ScmHole StaCan.
From SM64.Proofs.WMotRRequiresA Require StRow.
Import ListNotations.
Local Open Scope Z_scope.

Definition ACT_FP : Z := 201327143.
Definition fp_b : statement := fn_body STA.f_act_first_person.
Definition fp_if : statement := s2of (s1of (s2of fp_b)).            (* if (m->actionState == 0) *)
Definition fp_store : statement := s2of (s2of (s1of fp_if)).        (* m->actionState = 1; *)
Definition fp_leave : statement := s2of (s2of (s1of (s2of (s2of fp_if)))).  (* return set_mario_action(m, ACT_IDLE, 0); *)
Definition fp_tail : statement := s2of (s2of (s2of fp_b)).          (* the ground step, the animation, return 0 *)
Definition fp_stay (o : option outs) : bool :=
  match o with Some l => forallb (fun x => Z.eqb (snd x) ACT_FP) l | None => false end.
Definition fp_any (o : option outs) : bool := match o with Some _ => true | None => false end.
Definition fp_walk : bool := with_ge ge12 false (fun g =>
  fp_stay (atom stH mergeS tmpcx g [] ACT_FP fp_store) && fp_any (atom stH mergeS tmpcx g [] ACT_FP fp_leave)
  && fp_any (atom stH mergeS tmpcx g [] ACT_FP fp_tail)).
Lemma fpcheck12 : fp_walk = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma fp_acts_ok : forall a, In a [ACT_FP] -> (forall st, mode_of_action (Int.repr a) st = M_Ground)
  /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr SB_ACT) = false.
Proof.
  intros a [<- | []]. split; [intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
    | split; [vm_compute; discriminate | vm_compute; reflexivity]].
Qed.
Lemma dm_fp : (prog_defmap STA.prog) ! STA._act_first_person = Some (Gfun (Internal STA.f_act_first_person)).
Proof. vm_compute. reflexivity. Qed.

Section FP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.
Local Notation xs := (exec_stmt function_entry2 G empty_env).
Local Notation V0 := (Vptr bm Ptrofs.zero).
Local Notation P1 := (fun _ : mem => True).
Local Notation Iv := (Inv lp bm).

Lemma hwb_step : forall s m0 le m t le' m' out, xs le m s t le' m' out -> Iv m0 m le ->
  match hw [] s with Some _ => true | None => false end = true ->
  (out = Out_normal \/ exists r, out = Out_return r) /\ Iv m0 m' le'.
Proof.
  intros s m0 le m t le' m' out X J Hh. destruct (hw [] s) as [k |] eqn:E; [| discriminate Hh].
  exact (hw_step lp H12 Hsq Hlsai bm Hbm s k E m0 le m t le' m' out X J).
Qed.

(* the floor is no SURFACE_LOOK_UP_WARP *)
Lemma no_lookup : forall s1 s2 le m t le' m' out, le ! mario._m = Some V0 -> fworld lp bm m -> fresh bm m ->
  xs le m (Ssequence
    (Ssequence
      (Sset STA._t'11 (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
      (Ssequence
        (Sset STA._t'12 (Efield (Ederef (Etempvar STA._t'11 (tptr (Tstruct mario._Surface noattr))) (Tstruct mario._Surface noattr)) mario._type tshort))
        (Sifthenelse (Ebinop Oeq (Etempvar STA._t'12 tshort) (Econst_int (Int.repr 47) tint) tint)
          s1 (Sset STA._t'4 (Econst_int (Int.repr 0) tint)))))
    (Sifthenelse (Etempvar STA._t'4 tint) s2 Sskip)) t le' m' out ->
  m' = m /\ out = Out_normal /\ le' ! mario._m = Some V0.
Proof.
  intros s1 s2 le m t0 le2 m2 out0 Hl0 (_ & (_ & _ & Hfl & _) & _) (_ & _ & (fnb & fno & Lfn)) H0.
  assert (K : forall ta lea ma oa, xs le m
      (Ssequence
        (Sset STA._t'11 (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
        (Ssequence
          (Sset STA._t'12 (Efield (Ederef (Etempvar STA._t'11 (tptr (Tstruct mario._Surface noattr))) (Tstruct mario._Surface noattr)) mario._type tshort))
          (Sifthenelse (Ebinop Oeq (Etempvar STA._t'12 tshort) (Econst_int (Int.repr 47) tint) tint)
            s1 (Sset STA._t'4 (Econst_int (Int.repr 0) tint))))) ta lea ma oa ->
      ma = m /\ oa = Out_normal /\ lea ! mario._m = Some V0 /\ lea ! STA._t'4 = Some (Vint Int.zero)).
  { intros ta lea ma oa Ha. apply (seq_set_inv lp) in Ha as (vf & Ef & Ha).
    destruct (ev_fld lp H12 bm mario._m le m _ mario._floor (tptr (Tstruct mario._Surface noattr)) Mint32 104 vf Hl0
                (conj eq_refl eq_refl) fo_floor ltac:(lia) eq_refl Ef) as (_ & Lf).
    assert (Efn : vf = Vptr fnb fno) by (change FFW_FLOOR with 104 in Lfn; congruence).
    destruct (Hfl vf Lf) as [E0 | (sb & so & ty & E1 & Lty & Hin)]; [rewrite Efn in E0; discriminate E0 |]. subst vf.
    apply (seq_set_inv lp) in Ha as (vt & Et & Ha).
    pose proof (ev_stype lp H12 _ _ _ _ _ _ ltac:(apply PTree.gss) Et) as Lt.
    injection E1 as -> ->. rewrite Lty in Lt. injection Lt as <-.
    assert (Hne : Int.eq ty (Int.repr 47) = false)
      by (rewrite <- (Int.repr_signed ty); rewrite wmotr_surface_types_value in Hin;
          destruct Hin as [X|[X|[X|[X|[X|[]]]]]]; rewrite <- X; reflexivity).
    apply x_if in Ha as (vc & bc & Ec & Bc & Ha).
    apply eval_expr_Ebinop_inv in Ec as (va & vb & Ea & Eb & Sb).
    apply eval_expr_Etempvar_val in Ea; rewrite PTree.gss in Ea; injection Ea as <-.
    apply eval_expr_Econst_int_val in Eb; subst vb.
    cbn [typeof] in Sb, Bc; rewrite sb_eq_si in Sb; injection Sb as <-.
    apply bv_of_bool in Bc; subst bc; rewrite Hne in Ha; cbv iota in Ha.
    apply x_set in Ha as (v4 & E4 & -> & -> & Eo). apply eval_expr_Econst_int_val in E4; subst v4.
    split; [reflexivity | split; [exact Eo | split; [| apply PTree.gss]]].
    rewrite !PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity). exact Hl0. }
  apply seq_inv in H0 as [(ta & lea & ma & tb & Ha & Hb') | (ta & Ha & Hn)];
    destruct (K _ _ _ _ Ha) as (-> & Eo & Hm & H4); [| congruence].
  apply x_if in Hb' as (vc & bc & Ec & Bc & Hb').
  apply eval_expr_Etempvar_val in Ec. rewrite H4 in Ec. injection Ec as <-.
  cbn [typeof] in Bc. apply bv_int in Bc. subst bc.
  change (negb (Int.eq Int.zero Int.zero)) with false in Hb'. cbv iota in Hb'.
  apply x_skip in Hb' as (-> & -> & ->). auto.
Qed.

Theorem fp_row_pool : forall q fd v, resolves lp STA._act_first_person fd ->
  seg_okR lp bm MWF fd [v]
    (fun m => pool_w (lp_ge lp) bm m /\ v = V0 /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr ACT_FP))
              /\ fresh bm m /\ phantom_bits bm m false /\ qs_done bm q m)
    (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
Proof.
  intros q fd v Hr m t m' vr c Hok Hw (Pw & -> & Hact & Hfr & _) Hok' Hc Hb Hev.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_sta lp H12) dm_fp Hr) as ->.
  destruct (fc_entry G m STA.f_act_first_person [V0] t m' vr eq_refl Hev) as (le0 & le' & t' & out & Hbind & X).
  change (fn_params STA.f_act_first_person) with [(mario._m, tyMSp)] in Hbind.
  pose proof (inv_start lp bm m Hw Pw _ _ Hbind) as I0.
  destruct (obj_start lp bm m Hw) as (vo & HO).
  assert (S0 : St lp bm P1 c vo m ACT_FP m).
  { split; [exact Hw | split; [exact Hact | split; [exact Hfr | split; [exact I | split; [exact HO |]]]]]. exists c. split; [exact Hc | exact (conj (rt_refl _ _ _) (MarioFoot.MFt_refl _ _ _))]. }
  assert (Fin : (exists a1, St lp bm P1 c vo m a1 m') -> MarioFoot.MF G bm m m' /\ fworld lp bm m'
            /\ (exists c', read_cells bm m' c' /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c c')
            /\ (vr = Vint Int.zero \/ fresh bm m')).
  { intros (a1 & A & _ & B & _ & _ & c' & R' & M' & K').
    exact (conj (MarioFoot.mf_of_no G bm m m' K' (MarioFoot.stopa_ns bm m ACT_FP Hact eq_refl)) (conj A (conj (ex_intro _ c' (conj R' M')) (or_intror B)))). }
  apply Fin. clear Fin.
  pose proof fpcheck12 as Wk. unfold fp_walk, with_ge in Wk. rewrite (ge12_ok lp H12) in Wk.
  apply andb_prop in Wk as [Wk W3]. apply andb_prop in Wk as [W1 W2].
  destruct (atom stH mergeS tmpcx G [] ACT_FP fp_store) as [o1 |] eqn:A1; [| discriminate W1].
  destruct (atom stH mergeS tmpcx G [] ACT_FP fp_leave) as [o2 |] eqn:A2; [| discriminate W2].
  destruct (atom stH mergeS tmpcx G [] ACT_FP fp_tail) as [o3 |] eqn:A3; [| discriminate W3]. clear W2 W3.
  pose proof (fun a s o => atom_step lp H12 Hdma Hsq Hsqf bm Hbm stH mergeS [ACT_FP] stH_ok fp_acts_ok c vo m a s o Hb) as AS.
  pose proof (AS ACT_FP fp_store o1 (or_introl eq_refl) A1) as Q1.
  pose proof (AS ACT_FP fp_leave o2 (or_introl eq_refl) A2) as Q2.
  pose proof (AS ACT_FP fp_tail o3 (or_introl eq_refl) A3) as Q3. clear AS A2 A3.
  (* after the if: the action is still ACT_FIRST_PERSON, or the handler returned *)
  assert (K : forall le1 m1 t2 le2 m2 out2, Iv m m1 le1 -> xs le1 m1 (s1of (s2of fp_b)) t2 le2 m2 out2 ->
            (out2 = Out_normal -> St lp bm P1 c vo m ACT_FP m2 /\ Tm vo V0 [] le2) /\ exists a2, St lp bm P1 c vo m a2 m2).
  { intros le1 m1 t2 le2 m2 out2 I1 Y.
    assert (Done : forall m3 le3, Iv m m3 le3 -> (out2 = Out_normal -> St lp bm P1 c vo m ACT_FP m3 /\ Tm vo V0 [] le3) /\ exists a2, St lp bm P1 c vo m a2 m3).
    { intros m3 le3 J. pose proof (inv_st lp bm c vo m ACT_FP _ _ _ J S0) as SJ.
      split; [intros _; exact (conj SJ (inv_tm lp bm vo _ _ _ J)) | exists ACT_FP; exact SJ]. }
    unfold fp_b, STA.f_act_first_person in Y. cbn [fn_body s1of s2of] in Y.
    apply seq_inv in Y as [(ta & lea & ma & tb & Ya & Y) | (ta & Ya & Hn)];
      destruct (set_step lp bm _ _ _ _ _ _ _ _ _ Ya I1 eq_refl) as (Ea & -> & I2); [| congruence].
    apply x_if in Y as (vc & bc & _ & _ & Y). destruct bc.
    - (* on entry *)
      apply seq_inv in Y as [(tc & lec & mc & td & Yc & Y) | (tc & Yc & Hn)];
        destruct (hwb_step _ _ _ _ _ _ _ _ Yc I2 ltac:(vm_compute; reflexivity)) as (Ec & I3); [| exact (Done _ _ I3)].
      apply seq_inv in Y as [(te & lee & me & tf & Ye & Y) | (te & Ye & Hn)];
        destruct (hwb_step _ _ _ _ _ _ _ _ Ye I3 ltac:(vm_compute; reflexivity)) as (Ee & I4); [| exact (Done _ _ I4)].
      destruct (Q1 _ _ _ _ _ _ (inv_st lp bm c vo m ACT_FP _ _ _ I4 S0) (inv_tm lp bm vo _ _ _ I4) (proj2 (proj2 I4)) Y) as (k & a' & Ia & Km & S5).
      pose proof (proj1 (forallb_forall _ _) W1 _ Ia) as Ea'. cbv beta in Ea'. cbn [snd] in Ea'. apply Z.eqb_eq in Ea'. subst a'.
      split; [| exists ACT_FP; exact S5]. intros _. split; [exact S5 |]. split; [| intros ? ? []].
      inv Y. exact (proj1 (proj2 I4)).
    - (* later frames *)
      apply seq_inv in Y as [(tc & lec & mc & td & Yc & Y) | (tc & Yc & Hn)];
        destruct (hwb_step _ _ _ _ _ _ _ _ Yc I2 ltac:(vm_compute; reflexivity)) as (Ec & I3); [| exact (Done _ _ I3)].
      apply x_if in Y as (vd & bd & _ & _ & Y). destruct bd; [| apply x_skip in Y as (-> & -> & _); exact (Done _ _ I3)].
      apply seq_inv in Y as [(te & lee & me & tf & Ye & Y) | (te & Ye & Hn)];
        destruct (hwb_step _ _ _ _ _ _ _ _ Ye I3 ltac:(vm_compute; reflexivity)) as (Ee & I4); [| exact (Done _ _ I4)].
      apply seq_inv in Y as [(tg & leg & mg & th & Yg & Y) | (tg & Yg & Hn)];
        destruct (hwb_step _ _ _ _ _ _ _ _ Yg I4 ltac:(vm_compute; reflexivity)) as (Eg & I5); [| exact (Done _ _ I5)].
      destruct (Q2 _ _ _ _ _ _ (inv_st lp bm c vo m ACT_FP _ _ _ I5 S0) (inv_tm lp bm vo _ _ _ I5) (proj2 (proj2 I5)) Y) as (k & a' & Ia & Km & S6).
      split; [| exists a'; exact S6]. intros ->.
      (* it returns *)
      exfalso. apply seq_inv in Y as [(tk & lek & mk & tl & _ & Y) | (tk & _ & Hn)]; [inv Y | exact (Hn eq_refl)]. }
  change (fn_body STA.f_act_first_person) with fp_b in X.
  change fp_b with (Ssequence (s1of fp_b) (Ssequence (s1of (s2of fp_b)) (Ssequence (s1of (s2of (s2of fp_b))) fp_tail))) in X.
  apply seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X) | (t1 & X1 & Hn)];
    destruct (hwb_step (s1of fp_b) _ _ _ _ _ _ _ X1 I0 ltac:(vm_compute; reflexivity)) as (_ & I1);
    [| exists ACT_FP; exact (inv_st lp bm c vo m ACT_FP _ _ _ I1 S0)].
  apply seq_inv in X as [(t3 & le3 & m3 & t4 & X3 & X) | (t3 & X3 & Hn)];
    destruct (K _ _ _ _ _ _ I1 X3) as (N3 & D3); [| exact D3].
  destruct (N3 eq_refl) as (S3 & T3). pose proof (cl_exec lp _ _ _ _ _ _ _ X3 (proj2 (proj2 I1))) as C3.
  pose proof S3 as (Hw3 & _ & Hf3 & _).
  unfold fp_b, STA.f_act_first_person in X. cbn [fn_body s1of s2of] in X.
  apply seq_inv in X as [(t5 & le5 & m5 & t6 & X5 & X) | (t5 & X5 & Hn)];
    destruct (no_lookup _ _ _ _ _ _ _ _ (proj1 T3) Hw3 Hf3 X5) as (-> & Eo & Hm5); [| congruence].
  destruct (Q3 _ _ _ _ _ _ S3 (conj Hm5 (fun x k (H : In (x, k) []) => match H with end)) (cl_exec lp _ _ _ _ _ _ _ X5 C3) X)
    as (k & a' & _ & _ & S7).
  exists a'. exact S7.
Qed.

(* THE LAST CASES of the standing, object and cutscene groups: every live
   label is one of StRow's walked cases or ACT_FIRST_PERSON *)
Lemma rest_cov : forallb (fun x => existsb (Pos.eqb (snd x)) StRow.st_done
    || (Pos.eqb (snd x) STA._act_first_person && Z.eqb (fst x) ACT_FP)) StRow.st_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Theorem st_rest_proved : StRow.st_rest_rows lp bm MWF.
Proof.
  intros q n f I N. pose proof (proj1 (forallb_forall _ _) rest_cov _ (StRow.st_listq_in _ _ I)) as X.
  cbn beta in X. cbn [fst snd] in X. apply orb_true_iff in X as [X | X].
  - exfalso. apply N. apply existsb_exists in X as (g & Ig & E). apply Pos.eqb_eq in E. subst g. exact Ig.
  - apply andb_true_iff in X as [E1 E2]. apply Pos.eqb_eq in E1. apply Z.eqb_eq in E2. subst f n.
    intros fd v Hr m t m' vr c Hok Hw Hp.
    pose proof Hw as (_ & _ & _ & _ & Hf & _).
    exact (fp_row_pool q fd v Hr m t m' vr c Hok Hw (conj (ffw_pool (lp_ge lp) bm m Hf) Hp)).
Qed.
End FP.
