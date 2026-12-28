(* ====================================================================== *)
(* StaCan (GOAL 2, 2026-12-25): the standing dispatcher's first call, the *)
(* real check_common_stationary_cancels, from fworld and PoolData.pool_w  *)
(* (sta_cancel_pool: StatSplit.sta_cancel_row with pool_w at the call).   *)
(*                                                                        *)
(* The water-plunge and INPUT_SQUISHED tests are false (fresh) and change *)
(* nothing.  What is left is the low-health branch:                       *)
(* update_mario_sound_and_camera (ScmHole.usc_hole), then the change to   *)
(* ACT_STANDING_DEATH, walked as one StCut piece per live label.          *)
(*   Inv / hw_step   ScmHole's walker along a handler: what holds before  *)
(*   the first walked piece (FpRow uses it too)                           *)
(* pool_w is in the frame world: sta_cancel_proved is sta_cancel_row.     *)
(* ====================================================================== *)
From Coq Require Import List ZArith Lia Bool Relations Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs
  Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_stationary level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor
  RealFrameValue ActionValueFrame HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked AirborneSurface.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirSplit AirXc AirRun AirSum
  FfRun KbRun WithGe MvKeep KbRow MovSplit StatSplit MvRun MvJoin MvRow ProRows StCut.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
From SM64.Proofs.WMotRRequiresA Require Import PoolData ScmHole.
Import ListNotations.
Local Open Scope Z_scope.

Definition s1of (s : statement) : statement := match s with Ssequence a _ => a | Sifthenelse _ a _ => a | _ => Sskip end.
Definition s2of (s : statement) : statement := match s with Ssequence _ b => b | Sifthenelse _ _ b => b | _ => Sskip end.

(* the last statements of the low-health branch: t = drop_and_set_mario_action(m, ACT_STANDING_DEATH, 0); return t; *)
Definition scn_low : statement := s1of (s2of (s1of (s2of (s1of (s2of (s2of (fn_body STA.f_check_common_stationary_cancels))))))).
Definition scn_walk : bool :=
  with_ge ge12 false (fun g => forallb (fun nf : Z * ident =>
    match atom [] mergeS tmpcx g [] (fst nf) (s2of scn_low) with Some _ => true | None => false end) sta_case_list).
Lemma scncheck12 : scn_walk = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma scn_walk_in : forall lp, linked12 lp -> forall n f, In (n, f) sta_case_list ->
  exists o, atom [] mergeS tmpcx (globalenv lp) [] n (s2of scn_low) = Some o.
Proof.
  intros lp H12 n f I. pose proof scncheck12 as W. unfold scn_walk, with_ge in W. rewrite (ge12_ok lp H12) in W.
  pose proof (proj1 (forallb_forall _ _) W _ I) as X. cbv beta in X. cbn [fst] in X.
  destruct (atom [] mergeS tmpcx (globalenv lp) [] n (s2of scn_low)) as [o |]; [exists o; reflexivity | discriminate X].
Qed.

Definition sta_acts : list Z := map fst sta_case_list.
Lemma sta_acts_ok : forall a, In a sta_acts -> (forall st, mode_of_action (Int.repr a) st = M_Ground)
  /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr SB_ACT) = false.
Proof.
  intros a I. unfold sta_acts in I. rewrite sta_case_list_eq in I. cbn [map fst In] in I.
  repeat (destruct I as [<- | I];
    [split; [intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
            | split; [vm_compute; discriminate | vm_compute; reflexivity]] |]).
  destruct I.
Qed.
Lemma dm_scn : (prog_defmap STA.prog) ! STA._check_common_stationary_cancels
  = Some (Gfun (Internal STA.f_check_common_stationary_cancels)).
Proof. vm_compute. reflexivity. Qed.
Lemma no_jhelp : jhelp_ok []. Proof. intros id f []. Qed.

Section SCN.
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

(* before the first walked piece, from the handler's entry m0 *)
Definition Inv (m0 m : mem) (le : temp_env) : Prop := holeP lp bm m0 m /\ le ! mario._m = Some V0 /\ Cl lp le m.

Lemma hw_step : forall s k, hw [] s = Some k -> forall m0 le m t le' m' out, xs le m s t le' m' out -> Inv m0 m le ->
  (out = Out_normal \/ exists r, out = Out_return r) /\ Inv m0 m' le'.
Proof.
  intros s k Hh m0 le m t le' m' out X (HH & Hm & HC).
  destruct (hw_sound lp H12 Hsq Hlsai bm Hbm s [] k Hh le m t le' m' out X (holeP_W lp bm _ _ HH) Hm HC) as (O & P & M & _);
    [intros y [] |].
  split; [exact O | split; [exact (holeP_trans lp bm _ _ _ HH P) | split; [exact M | exact (cl_exec lp _ _ _ _ _ _ _ X HC)]]].
Qed.

Lemma set_step : forall m0 x e le m t le' m' out,
  xs le m (Sset x e) t le' m' out -> Inv m0 m le -> Pos.eqb mario._m x = false -> out = Out_normal /\ m' = m /\ Inv m0 m le'.
Proof.
  intros m0 x e le m t le' m' out X (HH & Hm & HC) N. pose proof (cl_exec lp _ _ _ _ _ _ _ X HC) as HC'.
  apply Pos.eqb_neq in N. inv X. split; [reflexivity | split; [reflexivity |]].
  split; [exact HH | split; [rewrite PTree.gso by exact N; exact Hm | exact HC']].
Qed.

(* the call update_mario_sound_and_camera(m); *)
Lemma usc_step : forall x rt cc m0 le m t le' m' out, x = mario._m ->
  xs le m (Scall None (Evar mario._update_mario_sound_and_camera (Tfunction [tyMSp] rt cc)) [Etempvar x tyMSp]) t le' m' out ->
  Inv m0 m le -> out = Out_normal /\ Inv m0 m' le'.
Proof.
  intros x rt cc m0 le m t le' m' out -> X (HH & Hm & HC).
  pose proof (cl_exec lp _ _ _ _ _ _ _ X HC) as HC'.
  destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X) as (b & fd & vargs & vres & Hs & Hfd & Hal & Hev & -> & ->).
  split; [reflexivity |]. cbn [set_opttemp] in *.
  assert (vargs = [V0]).
  { inv Hal. match goal with Q : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Q end.
    match goal with Q : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in Q; rewrite Hm in Q; injection Q as <- end.
    match goal with Q : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Q; injection Q as <- end. reflexivity. }
  subst vargs. destruct HC as (g & Cg & Sg & Tg).
  assert (HE : CC.env_mapped g empty_env) by (intros id b' ty E; rewrite PTree.gempty in E; discriminate E).
  pose proof (CC.eval_exprlist_ok G g empty_env le m Cg Sg HE Tg _ _ _ Hal) as V.
  split; [| split; [exact Hm | exact HC']].
  refine (holeP_trans lp bm _ _ _ HH (usc_hole lp H12 Hsq Hlsai bm Hbm m m' fd t vres _ (holeP_W lp bm _ _ HH) Hev _)).
  - exists b. split; assumption.
  - exists g. exact (conj Cg (conj Sg V)).
Qed.

Lemma inv_st : forall c0 vo m00 a m0 m le, Inv m0 m le -> St lp bm P1 c0 vo m00 a m0 -> St lp bm P1 c0 vo m00 a m.
Proof. intros c0 vo m00 a m0 m le ((HH & _) & _) HS. exact (hole_st lp bm P1 (fun _ _ _ P => P) c0 vo m00 TS a m0 m HH HS). Qed.
Lemma inv_tm : forall vo m0 m le, Inv m0 m le -> Tm vo V0 [] le.
Proof. intros vo m0 m le (_ & Hm & _). split; [exact Hm | intros ? ? []]. Qed.

(* a handler's entry *)
Lemma inv_start : forall m, fworld lp bm m -> pool_w (lp_ge lp) bm m -> forall temps le,
  bind_parameter_temps [(mario._m, tyMSp)] [V0] (create_undef_temps temps) = Some le -> Inv m m le.
Proof.
  intros m Hw Pw temps le Hb. cbn [bind_parameter_temps] in Hb. injection Hb as <-.
  split; [exact (holeP_refl lp bm m (conj Hw Pw)) |]. split; [apply PTree.gss |].
  destruct (cl_start lp bm m Hw) as (g & Cg & Sg & Vg). exists g. split; [exact Cg | split; [exact Sg |]].
  apply CC.temps_set; [apply CC.create_undef_ok | exact Vg].
Qed.

(* a walked piece *)
Lemma atom_step : forall js mg acts, jhelp_ok js -> (forall a, In a acts -> (forall st, mode_of_action (Int.repr a) st = M_Ground)
    /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr SB_ACT) = false) ->
  forall c0 vo m00 a s o, budget_ok c0 -> In a acts -> atom js mg tmpcx G [] a s = Some o ->
  forall le m t le' m' out, St lp bm P1 c0 vo m00 a m -> Tm vo V0 [] le -> Cl lp le m -> xs le m s t le' m' out ->
  exists k a', In (k, a') o /\ kmatch k out /\ St lp bm P1 c0 vo m00 a' m'.
Proof.
  intros js mg acts Hjs HA c0 vo m00 a s o Hb0 Ia At.
  refine (atom_sound lp H12 Hdma Hsq Hsqf bm Hbm js mg tmpcx acts Hjs P1 _ tm_nlt (fun _ _ _ P => P) HA c0 Hb0 vo m00 [] a s o Ia At TS).
  intros m gp E c1 A B C _. exact (tm_start lp bm m gp E c1 A B C).
Qed.

(* INPUT_SQUISHED is clear *)
Lemma sq_skip : forall ti s le m t le' m' out, Pos.eqb mario._m ti = false -> le ! mario._m = Some V0 -> fresh bm m ->
  xs le m (Ssequence (Sset ti (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._input tushort))
     (Sifthenelse (Ebinop Oand (Etempvar ti tushort) (Econst_int (Int.repr 64) tint) tint) s Sskip)) t le' m' out ->
  m' = m /\ out = Out_normal /\ le' ! mario._m = Some V0.
Proof.
  intros ti s le m t0 le2 m2 out0 Nt Hl0 (_ & (_ & INP) & _) H0. apply Pos.eqb_neq in Nt.
  apply (seq_set_inv lp) in H0 as (vi & Ei & H0).
  destruct (ev_fld lp H12 bm mario._m le m _ mario._input tushort Mint16unsigned 2 vi Hl0 (conj eq_refl eq_refl)
              fo_input ltac:(lia) eq_refl Ei) as (_ & Li).
  apply x_if in H0 as (vc & bc & Ec & Bc & H0).
  apply eval_expr_Ebinop_inv in Ec as (va & vb & Ea & Eb & Sb).
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  apply eval_expr_Econst_int_val in Eb. subst vb. cbn [typeof] in Sb, Bc.
  pose proof (Mem.load_cast _ _ _ _ _ Li) as Hz. cbn in Hz.
  destruct vi; try (cbn in Hz; discriminate Hz); try (cbn in Sb; discriminate Sb).
  rewrite sb_and_usi in Sb. injection Sb as <-.
  rewrite (proj1 (INP _ Li)) in Bc. apply bv_int in Bc. subst bc.
  change (negb (Int.eq Int.zero Int.zero)) with false in H0. cbv iota in H0.
  apply x_skip in H0 as (-> & -> & ->).
  split; [reflexivity |]. split; [reflexivity |]. rewrite PTree.gso by exact Nt. exact Hl0.
Qed.

Theorem sta_cancel_pool : forall fd v, resolves lp STA._check_common_stationary_cancels fd ->
  seg_okR lp bm MWF fd [v]
    (fun m => pool_w (lp_ge lp) bm m /\ marg_ok bm [v] /\ has_label bm sta_case_list m /\ fresh bm m) (fun m' _ => fresh bm m').
Proof.
  intros fd v Hr m t m' vr c Hok Hw (Pw & Hmarg & (n & f & Hin & Hact) & Hfr) Hok' Hc Hb Hev.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_sta lp H12) dm_scn Hr) as ->.
  destruct (fc_entry G m STA.f_check_common_stationary_cancels [v] t m' vr eq_refl Hev) as (le0 & le' & t' & out & Hbind & X).
  change (fn_params STA.f_check_common_stationary_cancels) with [(mario._m, tyMSp)] in Hbind.
  assert (Hle : le0 ! mario._m = Some v)
    by (cbn [bind_parameter_temps] in Hbind; injection Hbind as <-; apply PTree.gss).
  pose proof Hfr as (_ & (WL & _) & _).
  destruct (obj_start lp bm m Hw) as (vo & HO).
  assert (S0 : St lp bm P1 c vo m n m).
  { split; [exact Hw | split; [exact Hact | split; [exact Hfr | split; [exact I | split; [exact HO |]]]]]. exists c. split; [exact Hc | exact (conj (rt_refl _ _ _) (MarioFoot.MFt_refl _ _ _))]. }
  assert (NS : MarioFoot.nostop n = true)
    by exact (proj1 (forallb_forall (fun x => MarioFoot.nostop (fst x)) sta_case_list) ltac:(vm_compute; reflexivity) _ Hin).
  assert (Fin : forall c1 a1 m1, St lp bm P1 c1 vo m a1 m1 -> c1 = c ->
            MarioFoot.MF G bm m m1 /\ fworld lp bm m1 /\ (exists c', read_cells bm m1 c' /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c c') /\ fresh bm m1).
  { intros c1 a1 m1 (A & _ & B & _ & _ & c' & R' & M' & K') ->.
    exact (conj (MarioFoot.mf_of_no G bm m m1 K' (MarioFoot.stopa_ns bm m n Hact NS)) (conj A (conj (ex_intro _ c' (conj R' M')) B))). }
  assert (Ia : In n sta_acts) by (unfold sta_acts; exact (in_map fst _ _ Hin)).
  unfold STA.f_check_common_stationary_cancels in X. cbn [fn_body] in X.
  apply seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X) | (t1 & X1 & Hn)];
    pose proof (plunge_skip lp H12 bm _ _ _ _ _ _ _ _ _ _ _ c Hle Hmarg WL Hc Hb X1 eq_refl eq_refl eq_refl) as (-> & Eo & -> & Hle1);
    [| congruence].
  pose proof (inv_start m Hw Pw _ _ Hbind) as (HH0 & _ & HC0).
  pose proof (cl_exec lp _ _ _ _ _ _ _ X1 HC0) as HC1. clear X1 Eo.
  apply seq_inv in X as [(t3 & le3 & m3 & t4 & X3 & X) | (t3 & X3 & Hn)];
    pose proof (sq_skip STA._t'6 _ _ _ _ _ _ _ eq_refl Hle1 Hfr X3) as (-> & Eo & Hle3); [| congruence].
  pose proof (conj HH0 (conj Hle3 (cl_exec lp _ _ _ _ _ _ _ X3 HC1)) : Inv m m le3) as I3. clear X3 Eo.
  (* the health branch; else return 0 *)
  assert (K : forall t5 le5 m5 out5, xs le3 m (s1of (s2of (s2of (fn_body STA.f_check_common_stationary_cancels)))) t5 le5 m5 out5 ->
            exists a5, St lp bm P1 c vo m a5 m5).
  { intros t5 le5 m5 out5 Y. change (s1of (s2of (s2of (fn_body STA.f_check_common_stationary_cancels)))) with
      (Ssequence (s1of (s1of (s2of (s2of (fn_body STA.f_check_common_stationary_cancels)))))
         (s2of (s1of (s2of (s2of (fn_body STA.f_check_common_stationary_cancels)))))) in Y.
    cbn [s1of s2of fn_body STA.f_check_common_stationary_cancels] in Y.
    apply seq_inv in Y as [(ta & lea & ma & tb & Ya & Y) | (ta & Ya & Hn)];
      destruct (set_step _ _ _ _ _ _ _ _ _ Ya I3 eq_refl) as (Eo & -> & I4); [| congruence].
    apply x_if in Y as (vc & bc & _ & _ & Y). destruct bc; [| apply x_skip in Y as (_ & -> & _); exists n; exact S0].
    apply seq_inv in Y as [(tc & lec & mc & td & Yc & Y) | (tc & Yc & Hn)];
      destruct (set_step _ _ _ _ _ _ _ _ _ Yc I4 eq_refl) as (Ec & -> & I5); [| congruence].
    apply x_if in Y as (vd & bd & _ & _ & Y). destruct bd; [| apply x_skip in Y as (_ & -> & _); exists n; exact S0].
    apply seq_inv in Y as [(t6 & le6 & m6 & t7 & Y1 & Y2) | (t6 & Y1 & Hn)];
      destruct (usc_step _ _ _ _ _ _ _ _ _ _ eq_refl Y1 I5) as (E6 & I6); [| congruence].
    destruct (scn_walk_in lp H12 n f Hin) as (o & At).
    destruct (atom_step [] mergeS sta_acts no_jhelp sta_acts_ok c vo m n _ o Hb Ia At _ _ _ _ _ _
                (inv_st c vo m n _ _ _ I6 S0) (inv_tm vo _ _ _ I6) (proj2 (proj2 I6)) Y2) as (k & a' & _ & _ & S7).
    exists a'. exact S7. }
  apply seq_inv in X as [(t5 & le5 & m5 & t6 & X5 & X6) | (t5 & X5 & _)].
  - destruct (K _ _ _ _ X5) as (a5 & S5). rewrite (x_ret _ _ _ _ _ _ _ _ _ X6). exact (Fin _ _ _ S5 eq_refl).
  - destruct (K _ _ _ _ X5) as (a5 & S5). exact (Fin _ _ _ S5 eq_refl).
Qed.

(* THE ROW: the frame world has pool_w (FfWorld.ffw_pool) *)
Theorem sta_cancel_proved : sta_cancel_row lp bm MWF.
Proof.
  intros fd v Hr m t m' vr c Hok Hw Hp.
  pose proof Hw as (_ & _ & _ & _ & Hf & _).
  exact (sta_cancel_pool fd v Hr m t m' vr c Hok Hw (conj (ffw_pool (lp_ge lp) bm m Hf) Hp)).
Qed.
End SCN.
