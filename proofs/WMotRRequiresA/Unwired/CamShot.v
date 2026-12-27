(* ======================================================================= *)
(* CamShot.v -- one shot of play_cutscene, run on the real tables.           *)
(*   shot_run    a case of the switch (CamPlayTab.shot_stm) from a memory    *)
(*               with TABS and the known cells: the shot number names a row  *)
(*               of play_rows, cutsceneDuration is the row's duration, and   *)
(*               the memory changes by one of the row's effects              *)
(*   sw_run      so does the switch; a cutscene that is no case leaves       *)
(*               cutsceneDuration as it was (the UB of CamPlayTab's header)  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require AudioInv TabDef Tabs.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Lemma tabs_off : forallb off_fp TabDef.tab_ids = true.
Proof. vm_compute. reflexivity. Qed.
Definition cs_chk (ce : composite_env) : bool := match ce ! camera._Cutscene with
  | Some c => Z.eqb (co_sizeof c) 8 && complete_members ce (co_members c)
     && match field_offset ce camera._shot (co_members c), field_offset ce camera._duration (co_members c) with OK (a, Full), OK (b, Full) => Z.eqb a 0 && Z.eqb b 4 | _, _ => false end
  | None => false end.
Lemma cs_chk_ok : cs_chk (prog_comp_env camera.prog) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cs_chk_off : forall ce, cs_chk ce = true -> exists c, ce ! camera._Cutscene = Some c /\ co_sizeof c = 8 /\ complete_members ce (co_members c) = true
  /\ field_offset ce camera._shot (co_members c) = OK (0, Full) /\ field_offset ce camera._duration (co_members c) = OK (4, Full).
Proof.
  intros ce H. unfold cs_chk in H. destruct (ce ! camera._Cutscene) as [c|]; [ | discriminate H ]. exists c. split; [ reflexivity | ].
  apply andb_prop in H as (H & F). apply andb_prop in H as (Sz & Cm). apply Z.eqb_eq in Sz.
  destruct (field_offset _ camera._shot _) as [[a [| ]]|]; try discriminate F. destruct (field_offset _ camera._duration _) as [[b [| ]]|]; try discriminate F.
  apply andb_prop in F as (A & B). apply Z.eqb_eq in A, B. subst. auto.
Qed.
Definition cs_off := cs_chk_off _ cs_chk_ok.
(* the cases: temporaries apart, small arrays *)
Definition KEEPT : list ident := [camera._c; camera._oldCutscene; camera._t'4].
Lemma cases_chk : forallb (fun p => Z.leb 0 (pc_n p) && Z.leb (pc_n p) 1000 && Z.leb 0 (pc_k p) && Z.ltb (pc_k p) 256 && (existsb (Z.eqb (pc_k p)) NO_CUT || mem_idf (pc_A p) TabDef.tab_ids)
  && negb (Pos.eqb (pc_A p) camera._filler)
  && negb (Pos.eqb (pc_3 p) camera._cutsceneDuration) && negb (Pos.eqb (pc_4 p) camera._cutsceneDuration) && forallb (fun x => nin x (asgd (shot_stm p))) KEEPT) play_cases = true.
Proof. vm_compute. reflexivity. Qed.
Lemma row_of : forall p s, In p play_cases -> ~ In (pc_k p) NO_CUT -> 0 <= s < pc_n p ->
  exists r, In r play_rows /\ pr_k r = pc_k p /\ pr_A r = pc_A p /\ pr_n r = pc_n p /\ pr_s r = s.
Proof.
  intros p s I N B. pose proof (proj1 (forallb_forall _ _) rows_all p I) as Q. cbv beta in Q. apply orb_prop in Q as [Q | Q].
  - exfalso. apply N. apply existsb_exists in Q as (z & Iz & E). apply Z.eqb_eq in E. rewrite E. exact Iz.
  - pose proof (proj1 (forallb_forall _ _) Q (Z.to_nat s) ltac:(apply in_seq; lia)) as R. cbv beta in R. apply existsb_exists in R as (r & Ir & E).
    rewrite Z2Nat.id in E by lia. repeat (apply andb_prop in E as [E ?]). exists r.
    repeat match goal with K : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in K | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K end. auto.
Qed.
Definition sgn16 (d : Z) : Prop := -32768 <= d < 32768.
Lemma s16 : forall n, sgn16 (Int.signed (Int.sign_ext 16 n)).
Proof. intros n. pose proof (Int.sign_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)) as H. change (two_p (16 - 1)) with 32768 in H. unfold sgn16. lia. Qed.
Lemma row_cells : forall r, In r play_rows -> exists d, pr_d r = Int.signed (Int.sign_ext 16 d) /\ In (8 * pr_s r + 4, Init_int16 d) (Tabs.cells 0 (TabDef.tini (pr_A r)))
  /\ In (8 * pr_s r, Init_addrof (pr_f r) Ptrofs.zero) (Tabs.cells 0 (TabDef.tini (pr_A r))) /\ init_data_list_size (TabDef.tini (pr_A r)) = 8 * pr_n r
  /\ sh_eff (pr_f r) = Some (pr_l r).
Proof.
  intros r I. pose proof (proj1 (forallb_forall _ _) rows_ok r I) as Q. cbv beta in Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (Q & El).
  unfold rcells in Q. cbv zeta in Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (Q & Sz). apply andb_prop in Q as (Q1 & Q2). apply Z.eqb_eq in Sz.
  apply existsb_exists in Q1 as ([z1 i1] & I1 & E1). apply existsb_exists in Q2 as ([z2 i2] & I2 & E2). cbn [fst snd] in E1, E2.
  apply andb_prop in E1 as (A1 & B1). apply andb_prop in E2 as (A2 & B2). apply Z.eqb_eq in A1, A2. subst z1 z2. destruct i1; try discriminate B1. destruct i2; try discriminate B2.
  apply andb_prop in B1 as (B1 & B3). apply Pos.eqb_eq in B1. subst. pose proof (Ptrofs.eq_spec i0 Ptrofs.zero) as Z0. rewrite B3 in Z0. subst i0. apply Z.eqb_eq in B2.
  eexists. split; [ symmetry; exact B2 | ]. split; [ exact I2 | split; [ exact I1 | split; [ exact Sz | ] ] ].
  unfold eff_l in El. destruct (sh_eff (pr_f r)) as [l|]; [ | discriminate El ]. unfold eff_same in El. destruct (list_eq_dec eff_eq l (pr_l r)) as [-> | ]; [ reflexivity | discriminate El ].
Qed.

Section SHOTS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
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
  Notation FK := (FK ge).
  Notation ce := (prog_comp_env camera.prog).
  Notation cp := (Vptr cb (Ptrofs.repr co)).
  Notation X := (exec_stmt function_entry2 ge).
  Notation TABS := (TabDef.TABS ge).
  Notation cce := (CamLeft.cam_ce lp H12).
  Definition ld (ch : memory_chunk) (x : ident) (m : mem) : option val := match Genv.find_symbol ge x with Some b => Mem.load ch m b 0 | None => None end.

  Lemma TABS_fr : forall m m', FR XP2 m m' -> St m -> TABS m -> TABS m'.
  Proof.
    intros m m' F (_ & N). apply TabDef.tabs_keep. intros b ch z (t & It & S).
    exact (fr_cell lp cb co nl Hgcb HG t b m m' (proj1 (forallb_forall _ _) tabs_off t It) S N F ch z).
  Qed.
  Lemma TABS_old : forall m m1, olds nl m m1 -> TABS m -> TABS m1.
  Proof. intros m m1 L. apply TabDef.tabs_keep. intros b ch z (t & _ & S). exact (L b ch z (HG _ _ S)). Qed.

  (* a cell of a shot array *)
  Lemma acell_i : forall e le m A n t fld ty ch dz s v, eval_expr ge e le m (acell A n t fld ty) v -> e ! A = None -> le ! t = Some (Vint (Int.repr s)) -> sgn16 s ->
    In A TabDef.tab_ids -> TABS m -> init_data_list_size (TabDef.tini A) = 8 * n -> 0 <= n <= 1000 -> access_mode ty = By_value ch ->
    (fld = camera._shot /\ dz = 0 \/ fld = camera._duration /\ dz = 4) ->
    0 <= s < n /\ exists b, Genv.find_symbol ge A = Some b /\ Mem.load ch m b (8 * s + dz) = Some v.
  Proof.
    intros e le m A n t fld ty ch dz s v H NA Lt Hs IA T Sz Hn Am Fd. unfold acell in H. inv H. rename H0 into Hl. rename H1 into Hd.
    destruct cs_off as (c & Ec & S8 & Cm & F0 & F4). pose proof (cce _ _ Ec) as Eg.
    inv Hl; [ | match goal with K : typeof _ = Tunion _ _ |- _ => discriminate K end ].
    match goal with K : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in K; injection K as <- <- end.
    match goal with K : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Eg in K; injection K as <- end.
    match goal with K : field_offset _ _ _ = OK _ |- _ => rewrite (field_offset_stable ce (genv_cenv ge) cce _ _ Cm) in K; rename K into Fo end.
    assert (E0 : delta = dz /\ bf = Full) by (destruct Fd as [(-> & ->) | (-> & ->)]; [ rewrite F0 in Fo | rewrite F4 in Fo ]; injection Fo; auto). destruct E0 as (-> & ->). clear Fo.
    match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
    match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
    match goal with K : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => inv K; try am_no end.
    match goal with K : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply bin_i in K as (x & y & Kx & Ky & Kb) end.
    inv Kx. match goal with K : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv K; [ congruence | ] end.
    match goal with K : deref_loc (typeof (Evar _ _)) _ _ _ _ _ |- _ => inv K; try am_no end.
    apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q Lt) in Ky. subst y.
    cbn [typeof] in Kb. unfold sem_binary_operation, sem_add in Kb. change (classify_add (tarray CUTT n) tshort) with (add_case_pi CUTT Signed) in Kb. cbv iota in Kb. unfold sem_add_ptr_int in Kb.
    pose proof (cce _ _ Ec : (prog_comp_env lp) ! camera._Cutscene = Some c) as Eg2. cbn [complete_type sizeof] in Kb. repeat first [ rewrite Eg in Kb | rewrite Eg2 in Kb ]. rewrite S8 in Kb. cbn [align_attr attr_alignas noattr] in Kb. injection Kb as <- <-.
    inv Hd; cbn [typeof] in *; try congruence. match goal with K : access_mode _ = By_value _ |- _ => cbn [typeof] in K; rewrite Am in K; injection K as <- end.
    match goal with K : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in K; rename K into L end.
    match goal with K : Genv.find_symbol _ A = Some ?q |- _ => rename K into Sy; rename q into b end.
    assert (U : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (ptrofs_of_int Signed (Int.repr s)))) (Ptrofs.repr dz)) = (8 * s + dz) mod 4294967296).
    { unfold ptrofs_of_int, Ptrofs.of_ints. rewrite Int.signed_repr by (unfold sgn16 in Hs; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
      rewrite Ptrofs.add_zero_l. unfold Ptrofs.add, Ptrofs.mul. rewrite !Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with 4294967296.
      rewrite <- Zmult_mod, <- Zplus_mod. reflexivity. }
    match type of L with Mem.load _ _ _ ?z = _ => assert (U' : z = (8 * s + dz) mod 4294967296) by exact U; rewrite U' in L end. destruct (T A b IA Sy) as (_ & Bd). destruct (Bd _ _ _ L) as (_ & Hi). rewrite Sz in Hi. pose proof (size_chunk_pos ch) as Pc. unfold sgn16 in Hs.
    assert (Dz : dz = 0 \/ dz = 4) by tauto.
    destruct (Z_lt_le_dec s 0) as [Ng | Ps].
    - exfalso. rewrite <- (Z_mod_plus_full _ 1), Z.mod_small in Hi by lia. lia.
    - rewrite Z.mod_small in L, Hi by lia. split; [ lia | exists b; auto ].
  Qed.

  Lemma cell_dur : forall m A b s d v, In A TabDef.tab_ids -> TABS m -> Genv.find_symbol ge A = Some b -> In (8 * s + 4, Init_int16 d) (Tabs.cells 0 (TabDef.tini A)) ->
    Mem.load Mint16signed m b (8 * s + 4) = Some v -> v = Vint (Int.sign_ext 16 d).
  Proof.
    intros m A b s d v IA T Sy I L. pose proof (Tabs.tabs_cell ge m A b _ _ T IA Sy I) as Q. cbn [Tabs.cell_val] in Q. rewrite Mem.load_int16_signed_unsigned, Q in L. cbn in L. injection L as <-.
    rewrite Int.sign_ext_zero_ext by lia. reflexivity.
  Qed.
  Lemma cell_shot : forall m A b s f v, In A TabDef.tab_ids -> TABS m -> Genv.find_symbol ge A = Some b -> In (8 * s, Init_addrof f Ptrofs.zero) (Tabs.cells 0 (TabDef.tini A)) ->
    Mem.load Mint32 m b (8 * s) = Some v -> forall fd, Genv.find_funct ge v = Some fd -> exists bf, Genv.find_symbol ge f = Some bf /\ v = Vptr bf Ptrofs.zero.
  Proof.
    intros m A b s f v IA T Sy I L fd F. pose proof (Tabs.tabs_cell ge m A b _ _ T IA Sy I) as Q. cbn [Tabs.cell_val] in Q. destruct Q as (w & Lw & Ew). rewrite Lw in L. injection L as ->.
    exact Ew.
  Qed.

  (* the shot itself *)
  Lemma call_eff : forall f l bf fd m t m' vres, sh_eff f = Some l -> Genv.find_symbol ge f = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [cp] t m' vres -> St m -> KF lp m -> FR XP2 m m' /\ St m' /\ FK m m' /\ exists x, In x l /\ EF lp cb co x m m'.
  Proof.
    intros f l bf fd m t m' vres E S F Ev S0 K0. unfold sh_eff in E.
    assert (A : forall s, c1_ok s = true -> Forall2 (vokm m) (fst s) [cp]).
    { intros s C. unfold c1_ok in C. destruct (fst s) as [| c [| ]]; try discriminate C. constructor; [ | constructor ]. exact (fle_vok _ _ _ _ _ _ _ C (cp_ok lp cb co HSZ nl m)). }
    destruct (Pos.eqb_spec f camera._cutscene_door_mode) as [-> | Nd].
    - injection E as <-. destruct (door_fun lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl bf fd S F m _ _ _ _ K0 Ev (A ([fC cf_SZ], fN) eq_refl) S0) as (B1 & B2 & _ & B3 & B4). auto.
    - destruct (ft_find f ch_tab) as [s|] eqn:Ef.
      + destruct (c1_ok s) eqn:C; [ | discriminate E ]. injection E as <-. destruct (ch_fsd lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl f s Ef bf fd S F m _ _ _ _ Ev (A s C) S0) as (B1 & B2 & _ & B3 & B4). auto.
      + destruct (et_find f ef_tab) as [[s l']|] eqn:Et; [ | discriminate E ]. destruct (c1_ok s) eqn:C; [ | discriminate E ]. injection E as <-.
        destruct (ef_sound lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl f s l' Et bf fd S F m _ _ _ _ Ev (A s C) S0) as (B1 & B2 & _ & B3 & B4). auto.
  Qed.

  (* what the switch leaves *)
  Definition SHOTR (k s : Z) (le' : temp_env) (m m' : mem) : Prop := exists r x, In r play_rows /\ In x (pr_l r) /\ pr_k r = k /\ pr_s r = s /\ sgn16 (pr_d r) /\
    le' ! camera._cutsceneDuration = Some (Vint (Int.repr (pr_d r))) /\ FR XP2 m m' /\ St m' /\ FK m m' /\ EF lp cb co x m m'.
  Theorem shot_run : forall p e le m t le' m' out s, In p play_cases -> ~ In (pc_k p) NO_CUT -> X e le m (shot_stm p) t le' m' out ->
    (forall x, x <> camera._filler -> e ! x = None) -> le ! camera._c = Some cp -> St m -> KF lp m -> TABS m -> ld Mint16signed SHOT m = Some (Vint (Int.repr s)) -> sgn16 s ->
    out = Out_break /\ SHOTR (pc_k p) s le' m m'.
  Proof.
    intros p e le m t le' m' out s Ip Nk R Ee Lc S0 K0 T Ls Hs. pose proof (proj1 (forallb_forall _ _) cases_chk p Ip) as Q. cbv beta in Q.
    apply andb_prop in Q as (Q & Kt). repeat (apply andb_prop in Q as [Q ?]).
    repeat match goal with K : negb (Pos.eqb _ _) = true |- _ => apply negb_true_iff, Pos.eqb_neq in K | K : Z.leb _ _ = true |- _ => apply Z.leb_le in K | K : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in K end.
    match goal with K : existsb _ NO_CUT || _ = true |- _ => apply orb_prop in K as [K | K]; [ exfalso; apply Nk; apply existsb_exists in K as (z & Iz & Ez); apply Z.eqb_eq in Ez; rewrite Ez; exact Iz | ] end.
    match goal with K : mem_idf _ TabDef.tab_ids = true |- _ => apply existsb_exists in K as (A' & IA & EA); apply Pos.eqb_eq in EA; subst A' end.
    pose proof (proj1 (forallb_forall _ _) Kt camera._c ltac:(left; reflexivity)) as Nc. cbv beta in Nc.
    assert (Nn : forall x, nin camera._c (asgd (shot_stm p)) = true -> In x [pc_1 p; pc_2 p; pc_3 p; pc_4 p] -> x <> camera._c).
    { intros x N I ->. unfold nin in N. apply negb_true_iff in N. assert (Y : mem_idf camera._c (asgd (shot_stm p)) = true); [ | congruence ].
      apply In_mem_idf. cbn [asgd shot_stm app In] in *. tauto. }
    pose proof (Nn (pc_1 p) Nc ltac:(cbn; tauto)) as N1. pose proof (Nn (pc_2 p) Nc ltac:(cbn; tauto)) as N2. pose proof (Nn (pc_3 p) Nc ltac:(cbn; tauto)) as N3. pose proof (Nn (pc_4 p) Nc ltac:(cbn; tauto)) as N4. clear Nn Nc Kt.
    unfold shot_stm in R.
    assert (Rs : forall le0 z v, eval_expr ge e le0 m (Evar SHOT tshort) v -> (z = 0 -> v = Vint (Int.repr s))).
    { intros le0 z v Q0 _. destruct (gv_i _ _ _ _ _ _ _ _ Q0 (Ee SHOT ltac:(discriminate)) eq_refl) as (b & Sb & Lb). unfold ld in Ls. rewrite Sb, Lb in Ls. injection Ls as ->. reflexivity. }
    repeat match goal with
    | K : X _ _ _ (Ssequence _ _) _ _ _ _ |- _ => apply sq_i in K as [(? & ? & ? & ? & ? & K) | (K & ?)]
    | K : X _ _ _ (Sset _ _) _ _ _ _ |- _ => apply st_i in K as (? & ? & ? & ? & ?); subst; try congruence end.
    all: try (match goal with K : X _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv K; congruence end).
    match goal with K : X _ _ _ Sbreak _ _ _ _ |- _ => inv K end. split; [ reflexivity | ].
    match goal with K : eval_expr _ _ ?l _ (acell _ _ _ camera._duration _) _ |- _ => rename K into Hd end.
    match goal with K : eval_expr _ _ ?l _ (acell _ _ _ camera._shot _) _ |- _ => rename K into Hf end.
    match goal with K : X _ _ _ (Scall _ _ _) _ _ _ _ |- _ => rename K into Hc end.
    match goal with K : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => apply ca_i in K as (vd & Hd2 & Hcast) end.
    apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in Hd2. subst vd.
    repeat match goal with K : eval_expr _ _ _ _ (Evar SHOT tshort) _ |- _ => apply (Rs _ 0) in K; [ | reflexivity ]; subst end.
    assert (Sz : init_data_list_size (TabDef.tini (pc_A p)) = 8 * pc_n p).
    { destruct (Z.eq_dec (pc_n p) 0) as [Z0 | Z0].
      - (* no array is empty *) exfalso. revert Z0. assert (Y : forallb (fun p => negb (Z.eqb (pc_n p) 0)) play_cases = true) by (vm_compute; reflexivity).
        pose proof (proj1 (forallb_forall _ _) Y p Ip) as Y0. cbv beta in Y0. apply negb_true_iff, Z.eqb_neq in Y0. exact Y0.
      - destruct (row_of p 0 Ip Nk ltac:(lia)) as (r & Ir & _ & EA & En & _). destruct (row_cells r Ir) as (_ & _ & _ & _ & Q0 & _). rewrite EA, En in Q0. exact Q0. }
    destruct (acell_i _ _ _ _ _ _ _ _ Mint16signed 4 s _ Hd (Ee (pc_A p) ltac:(match goal with K : pc_A p <> _ |- _ => exact K end)) (PTree.gss _ _ _) Hs IA T Sz ltac:(lia) eq_refl ltac:(auto)) as (Bs & b1 & Sb1 & L1).
    destruct (acell_i _ _ _ _ _ _ _ _ Mint32 0 s _ Hf (Ee (pc_A p) ltac:(match goal with K : pc_A p <> _ |- _ => exact K end)) (PTree.gss _ _ _) Hs IA T Sz ltac:(lia) eq_refl ltac:(auto)) as (_ & b2 & Sb2 & L2).
    rewrite Sb1 in Sb2. injection Sb2 as <-. rewrite Z.add_0_r in L2.
    destruct (row_of p s Ip Nk Bs) as (r & Ir & Ek & EA & En & Es). destruct (row_cells r Ir) as (d & Ed & I1 & I2 & _ & El). rewrite EA, Es in I1, I2.
    pose proof (cell_dur _ _ _ _ _ _ IA T Sb1 I1 L1) as Ev. subst.
    inv Hc. match goal with K : classify_fun _ = _ |- _ => cbn in K; injection K as <- <- <- end.
    match goal with K : eval_expr _ _ _ _ (Etempvar (pc_4 p) _) _ |- _ => apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in K; subst end.
    match goal with K : Genv.find_funct _ _ = Some _ |- _ => destruct (cell_shot _ _ _ _ _ _ IA T Sb1 I2 L2 _ K) as (bf & Sf & ->); rename K into Ff end.
    repeat match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end.
    match goal with K : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = cp) by (refine (tv_inv _ _ _ _ _ _ _ _ K _); rewrite !PTree.gso by first [ congruence | discriminate ]; exact Lc); subst w end.
    match goal with K : sem_cast cp _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
    match goal with K : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename K into Hr end.
    destruct (call_eff _ _ _ _ _ _ _ _ El Sf Ff Hr S0 K0) as (F & S' & Fk & xx & Ix & Ex).
    exists r, xx. refine (conj Ir (conj Ix (conj Ek (conj eq_refl (conj _ (conj _ (conj F (conj S' (conj Fk Ex))))))))); [ rewrite Ed; apply s16 | ].
    cbn [set_opttemp]. do 2 (rewrite PTree.gso by (apply not_eq_sym; assumption)). rewrite PTree.gss. cbn in Hcast. injection Hcast as <-. rewrite Ed, Int.repr_signed, Int.sign_ext_idem by lia. reflexivity.
  Qed.

  (* the switch *)
  Lemma sel_case : forall l k, 0 <= k -> (exists p r, In p l /\ pc_k p = k /\ select_switch k (mk_cases l) = LScons (Some (pc_k p)) (shot_stm p) r)
    \/ select_switch k (mk_cases l) = LSnil.
  Proof.
    intros l k Hk. assert (D : select_switch_default (mk_cases l) = LSnil) by (induction l as [| p l IH]; [ reflexivity | exact IH ]).
    assert (C : select_switch_case k (mk_cases l) = None \/ exists p r, In p l /\ pc_k p = k /\ select_switch_case k (mk_cases l) = Some (LScons (Some (pc_k p)) (shot_stm p) r)).
    { clear D. induction l as [| p l IH]; [ left; reflexivity | ]. unfold mk_cases. cbn [fold_right select_switch_case]. destruct (zeq (pc_k p) k) as [E | N].
      - right. exists p. eexists. split; [ left; reflexivity | split; [ exact E | reflexivity ] ].
      - destruct IH as [IH | (q & r & I & Ek & IH)]; [ left; exact IH | right; exists q, r; split; [ right; exact I | split; [ exact Ek | exact IH ] ] ]. }
    unfold select_switch. destruct C as [C | (p & r & I & Ek & C)]; rewrite C; [ right; exact D | left; exists p, r; auto ].
  Qed.
  Theorem sw_run : forall e le m k t le' m' out s, X e le m (Sswitch (Etempvar camera._t'10 tuchar) (mk_cases play_cases)) t le' m' out ->
    le ! camera._t'10 = Some (Vint (Int.repr k)) -> 0 <= k < 256 -> ~ In k NO_CUT ->
    (forall x, x <> camera._filler -> e ! x = None) -> le ! camera._c = Some cp -> St m -> KF lp m -> TABS m -> ld Mint16signed SHOT m = Some (Vint (Int.repr s)) -> sgn16 s ->
    out = Out_normal /\ (forall x, In x KEEPT -> le' ! x = le ! x) /\ (SHOTR k s le' m m' \/ (le' = le /\ m' = m)).
  Proof.
    intros e le m k t le' m' out s R Lk Hk Nk Ee Lc S0 K0 T Ls Hs. remember (mk_cases play_cases) as L eqn:EL. inv R.
    match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q Lk) in K; subst end.
    match goal with K : sem_switch_arg _ _ = Some ?q |- _ => assert (Eq : q = k) by (change (Some (Int.unsigned (Int.repr k)) = Some q) in K; rewrite Int.unsigned_repr in K by (change Int.max_unsigned with 4294967295; lia); injection K; auto); clear K; subst q end.
    match goal with K : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename K into R end.
    destruct (sel_case play_cases k ltac:(lia)) as [(p & r & Ip & Ek & E) | E]; rewrite E in R; cbn [seq_of_labeled_statement] in R.
    - apply sq_i in R as [(t1 & le1 & m1 & t2 & R & _) | (R & _)]; destruct (shot_run p _ _ _ _ _ _ _ s Ip ltac:(rewrite Ek; exact Nk) R Ee Lc S0 K0 T Ls Hs) as (Eo & Q); [ discriminate Eo | subst ].
      split; [ reflexivity | split; [ | left; exact Q ] ]. intros x Ix. apply (asgd_ok _ _ _ _ _ _ _ _ _ _ R).
      pose proof (proj1 (forallb_forall _ _) cases_chk p Ip) as Q0. cbv beta in Q0. apply andb_prop in Q0 as (_ & Kt). exact (proj1 (forallb_forall _ _) Kt x Ix).
    - apply sk_i in R as (-> & -> & ->). split; [ reflexivity | auto ].
  Qed.
End SHOTS.
