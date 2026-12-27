(* ======================================================================= *)
(* CamLeft.v -- the bodies CamEffTab leaves (ef_left), by hand.  Done:      *)
(*   start_fun   start_cutscene(c, n) leaves Camera.cutscene = n, and keeps *)
(*               every other cell the camera shares with clause H.           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff.
From SM64.Proofs Require FpuFloor OsDmaFloor MtxfBody.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Notation CAMT := (Tstruct camera._Camera noattr).
Definition cutf (t : ident) : expr := Efield (Ederef (Etempvar t (tptr CAMT)) CAMT) camera._cutscene tuchar.
Definition cut_chk (ce : composite_env) : bool := match ce ! camera._Camera with
  | Some c => complete_members ce (co_members c) && match field_offset ce camera._cutscene (co_members c) with OK (d, Full) => Z.eqb d 48 | _ => false end
  | None => false end.
Lemma cut_chk_ok : cut_chk (prog_comp_env camera.prog) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cut_chk_off : forall ce, cut_chk ce = true -> exists c, ce ! camera._Camera = Some c /\ complete_members ce (co_members c) = true
  /\ field_offset ce camera._cutscene (co_members c) = OK (48, Full).
Proof.
  intros ce H. unfold cut_chk in H. destruct (ce ! camera._Camera) as [c|]; [ | discriminate H ]. exists c. apply andb_prop in H as (A & B).
  destruct (field_offset ce camera._cutscene (co_members c)) as [[d [| ]]|]; try discriminate B. apply Z.eqb_eq in B. subst d. auto.
Qed.
Definition cam_cut_off := cut_chk_off _ cut_chk_ok.

Lemma ne_false : forall ce m m1 i n v, sem_binary_operation ce One (Vint i) tuchar (Vint n) tuchar m = Some v -> bool_val v tint m1 = Some false -> i = n.
Proof.
  intros ce m m1 i n v H B. change (Some (Val.of_bool (negb (Int.eq i n))) = Some v) in H. injection H as <-.
  pose proof (Int.eq_spec i n) as Q. destruct (Int.eq i n); [ exact Q | ]. vm_compute in B. discriminate B.
Qed.
Section LEFT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
  Hypothesis Hfloor : OsDmaFloor.os_dma_floor.
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + cf_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Variable nl : block.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hcbnl : Plt cb nl.
  Notation AI := (AudioInv.AudioInv ge).
  Notation vokm := (vokm ge ch_FP cb co cf_SZ nl).
  Notation St := (St ge ch_FP ch_pins cb co cf_SZ nl AI).
  Notation FR := (FR ge ch_FP ch_pins cb co cf_SZ nl).
  Notation KTP := (KTP ge ch_FP cb co cf_SZ nl).
  Notation FK := (FK ge).
  Notation ce := (prog_comp_env camera.prog).
  Notation cp := (Vptr cb (Ptrofs.repr co)).
  Notation rdc m := (Mem.load Mint8unsigned m cb (co + 48)).

  Lemma cam_ce : CEok ge ce.
  Proof. exact (fun id c Hc => linkorder_comp_env_extends lp _ id c (cfLO lp H12 34%nat _ eq_refl) Hc). Qed.
  Lemma cut_lv : forall e le m t b o bf, le ! t = Some cp -> eval_lvalue ge e le m (cutf t) b o bf -> b = cb /\ Ptrofs.unsigned o = co + 48 /\ bf = Full.
  Proof.
    intros e le m t b o bf L X. unfold cutf in X. inv X; [ | match goal with T : typeof _ = Tunion _ _ |- _ => discriminate T end ].
    match goal with T : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in T; injection T as <- <- end.
    match goal with C : (genv_cenv ge) ! _ = Some ?c0, X : field_offset _ _ _ = OK _ |- _ => rename C into Hc0; rename X into Hfo end.
    destruct cam_cut_off as (c1 & E1 & Cm & Fo). rewrite (cam_ce _ _ E1) in Hc0. injection Hc0 as <-.
    rewrite (field_offset_stable ce (genv_cenv ge) cam_ce _ _ Cm), Fo in Hfo. injection Hfo as <- <-.
    match goal with V : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv V end.
    match goal with V : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv V end.
    match goal with V : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (tv_inv _ _ _ _ _ _ _ _ V L) as Ev; clear V; injection Ev; intros; subst; clear Ev end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try am_no end.
    split; [ reflexivity | split; [ | reflexivity ] ]. unfold cf_SZ in *.
    rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 48), (Ptrofs.unsigned_repr co), Ptrofs.unsigned_repr; [ lia | lia | lia | split; [ lia | vm_compute; discriminate ] ].
  Qed.
  (* the read, and the write, of c->cutscene *)
  Lemma cut_read : forall e le m t v, le ! t = Some cp -> eval_expr ge e le m (cutf t) v -> rdc m = Some v.
  Proof.
    intros e le m t v L X. inv X. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (cut_lv _ _ _ _ _ _ _ L H) as (-> & Eo & ->) end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try am_no end.
    match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.loadv] in *. rewrite Eo in *. assumption.
  Qed.
  Lemma cut_write : forall e le m t r tr le' m' out n, le ! t = Some cp -> exec_stmt function_entry2 ge e le m (Sassign (cutf t) r) tr le' m' out ->
    typeof r = tuchar -> (forall v, eval_expr ge e le m r v -> v = Vint n) ->
    le' = le /\ out = Out_normal /\ rdc m' = Some (Vint (Int.zero_ext 8 n)) /\ gkeep lp Mint16signed TIMER m m' /\ gkeep lp Mint32 TS m m' /\ EF2 lp e_id m m'.
  Proof.
    intros e le m t r tr le' m' out n L X Tr V. inv X.
    match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (cut_lv _ _ _ _ _ _ _ L H) as (-> & Eo & ->) end.
    match goal with E : eval_expr _ _ _ _ r _ |- _ => apply V in E; subst end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => rewrite Tr in C; cbn in C; injection C as <- end.
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; try am_no end.
    match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. rewrite Eo in *.
    match goal with E : Mem.store _ _ _ _ _ = Some _ |- _ => rename E into St0 end.
    split; [ reflexivity | split; [ reflexivity | split; [ | split; [ | split; [ | repeat split; intros b Sb; apply (Mem.load_store_other _ _ _ _ _ _ St0); left; exact (Hgcb _ _ Sb) ] ] ] ] ].
    - rewrite (Mem.load_store_same _ _ _ _ _ _ St0). cbn [Val.load_result]. rewrite Int.zero_ext_idem by lia. reflexivity.
    - intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ St0). left. exact (Hgcb _ _ Sb).
    - intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ St0). left. exact (Hgcb _ _ Sb).
  Qed.

  Lemma byte_np : forall m b z b0 o0, forall v, Mem.load Mint8unsigned m b z = Some v -> v = Vptr b0 o0 -> False.
  Proof. intros m b z b0 o0 v L ->. pose proof (Mem.load_cast _ _ _ _ _ L) as Q. cbn in Q. discriminate Q. Qed.
  Lemma cp_ok : forall m, vokm m (fC cf_SZ) cp.
  Proof. intros m b o E. injection E as <- <-. cbn [fpc]. unfold cf_SZ in *. rewrite Ptrofs.unsigned_repr by lia. split; [ reflexivity | lia ]. Qed.

  Definition st_tc (t : ident) : fcls := if Pos.eqb t camera._c then fC cf_SZ else fN.
  Definition st_asg : statement := Sassign (cutf camera._c) (Etempvar camera._cutscene tuchar).
  Lemma st_asg_ok : fp_storeF TSF ce ch_FP ch_pins [] st_tc (cutf camera._c) (Etempvar camera._cutscene tuchar) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma ccv_tab : ft_find camera._clear_cutscene_vars ch_tab = Some ([fC cf_SZ], fN).
  Proof. vm_compute. reflexivity. Qed.

  Theorem start_fun : forall b fd, Genv.find_symbol ge camera._start_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m n t m' vres, eval_funcall function_entry2 ge m fd [cp; Vint n] t m' vres -> Int.zero_ext 8 n = n -> St m ->
    FR XP2 m m' /\ St m' /\ FK m m' /\ gkeep lp Mint16signed TIMER m m' /\ gkeep lp Mint32 TS m m' /\ rdc m' = Some (Vint n) /\ EF2 lp e_id m m'.
  Proof.
    intros b fd S F m n t m' vres X Zn S0.
    assert (fd = Internal camera.f_start_cutscene) by (eapply (find_int lp H12 _ 34%nat); try exact S; try exact F; try reflexivity; vm_compute; reflexivity). subst fd.
    inv X. match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.free_list _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    match goal with H : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body camera.f_start_cutscene] in H; rename H into X end.
    inv X; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    match type of S0 with St ?q => rename q into m end.
    match goal with H : eval_expr _ _ _ _ (Efield _ _ _) ?v |- _ => assert (Rd : rdc m = Some v) by (refine (cut_read _ _ _ camera._c _ _ H); reflexivity); clear H; rename v into k end.
    match goal with H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ => rename H into X; destruct c end.
    - inv X; [ | match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H; congruence end ].
      match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => rename H into XA end.
      match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => rename H into XC end.
      match type of XA with exec_stmt _ _ _ ?l _ _ _ _ _ _ => set (le0 := l) in * end.
      assert (Lc : le0 ! camera._c = Some cp) by reflexivity.
      assert (Ln : le0 ! camera._cutscene = Some (Vint n)) by reflexivity.
      assert (P : KTP m st_tc le0).
      { intros tq vq Hg. unfold le0 in Hg. rewrite !PTree.gsspec in Hg.
        destruct (peq tq camera._t'1) as [-> | _]; [ injection Hg as <-; intros bq oq E; exfalso; exact (byte_np _ _ _ _ _ _ Rd E) | ].
        destruct (peq tq camera._cutscene) as [-> | _]; [ injection Hg as <-; intros bq oq E; discriminate E | ].
        destruct (peq tq camera._c) as [-> | _]; [ injection Hg as <-; exact (cp_ok m) | ].
        rewrite PTree.gempty in Hg; discriminate Hg. }
      destruct (ts_store lp cb co HSZ Hgcb nl HG ce [] st_tc empty_env _ _ _ _ _ _ _ _ cam_ce st_asg_ok (empty_keil nl m) P S0 XA) as (F1 & K1 & S1).
      destruct (cut_write _ _ _ camera._c _ _ _ _ _ n Lc XA eq_refl (fun v E => tv_inv _ _ _ _ _ _ _ _ E Ln)) as (-> & _ & W1 & T1 & U1 & Z1). rewrite Zn in W1.
      inv XC. match goal with H : classify_fun _ = _ |- _ => cbn in H; injection H as <- <- <- end.
      match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end.
      match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H; [ match goal with Q : empty_env ! _ = Some _ |- _ => unfold empty_env in Q; rewrite PTree.gempty in Q; discriminate Q end | ] end.
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; try am_no end.
      repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
      match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by exact (tv_inv _ _ _ _ _ _ _ _ E Lc); subst w end.
      match goal with C : sem_cast cp _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
      match goal with Sy : Genv.find_symbol _ camera._clear_cutscene_vars = Some _, Ff : Genv.find_funct _ _ = Some _, Ev : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
        destruct (ch_fsd lp H12 Hsq Hlsai Hfloor cb co HSZ Hgcb nl HG Hcbnl _ _ ccv_tab _ _ Sy Ff _ _ _ _ _ Ev (Forall2_cons _ _ (cp_ok _) (Forall2_nil _)) S1)
          as (F2 & S2 & _ & K2 & u & [<- | []] & (C2 & T2 & U2 & Z2)) end.
      cbn [e_cut e_tim e_ts e_id] in C2, T2, U2.
      refine (conj (FR_tr lp cb co nl _ _ _ _ F1 F2) (conj S2 (conj (FK_tr lp _ _ _ K1 K2) (conj _ (conj _ (conj _ (EF2_seq lp e_id e_id _ _ _ Z1 Z2))))))).
      + intros g Sg. rewrite (T2 g Sg). exact (T1 g Sg).
      + intros g Sg. rewrite (U2 g Sg). exact (U1 g Sg).
      + rewrite C2. exact W1.
    - inv X. refine (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ _) (conj S0 (conj (FK_rf lp _) (conj (fun g _ => eq_refl) (conj (fun g _ => eq_refl) (conj _ (conj (fun g _ => eq_refl) (conj (fun g _ => eq_refl) (fun g _ => eq_refl))))))))).
      rewrite Rd. f_equal.
      match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [ | match goal with Q : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Q end ] end.
      match goal with E : eval_expr _ _ _ _ (Etempvar camera._t'1 _) ?w |- _ => assert (w = k) by (refine (tv_inv _ _ _ _ _ _ _ _ E _); reflexivity); subst w end.
      match goal with E : eval_expr _ _ _ _ (Etempvar camera._cutscene _) ?w |- _ => assert (w = Vint n) by (refine (tv_inv _ _ _ _ _ _ _ _ E _); reflexivity); subst w end.
      destruct k as [ | i | | | | ]; try (match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; discriminate H end).
      f_equal. match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _, B : bool_val _ _ _ = Some false |- _ => exact (ne_false _ _ _ _ _ _ H B) end.
  Qed.
End LEFT.
