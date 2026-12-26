(* ====================================================================== *)
(* CamFootRo (GOAL 2, 2026-12-25): CamFootSound's walk with READ-ONLY pins *)
(*                                                                        *)
(* CamFootSound's pin cells may change to another value of their class:   *)
(* too weak for FfWorld.cam_pins, which wants sMarioCamState to go on     *)
(* naming gPlayerCameraState.  Here no walked body assigns a pin          *)
(* (fp_storeR), the pin cells are NOT in the footprint, and what the walk *)
(* trusts about them comes from the carried invariant Inv (HRp).          *)
(*   The specs (fspec, FR, St) are CamFootSound's with an empty pin list, *)
(* so its leaf lemmas (shadow_leaf) apply as they are.  The induction is  *)
(* a COPY of CamFootSound's section 4, from `Variable tab`, with those    *)
(* changes: generalising CamFootSound itself rebuilds the camera's whole  *)
(* walk (CamFootTable .. CamRows, HeightFrame).                           *)
(* ====================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Proofs Require Import CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit.
From SM64.Proofs.WMotRRequiresA Require CamFootSound.
From SM64.Proofs Require CameraModeBody MtxfBody RetSurface ActWriterSurface SpawnBodies
  SaveDoSaveBody MathGeomGated MWFReal LocalVarsSurface ObjHelpersBodies PrintBodies.
Import ListNotations.
Local Open Scope Z_scope.
Module CS := CamFootSound.
Import CS(FBn, FB0, fvok_mono, fle_l_forall2, fle_l_refl, fx_sound, flv_sound, fargs_sound, free_list_unchanged_on,
  av_unchanged_on, av_blocks, fpar_ok_nth, assign_store).

(* no assignment to a global outside the footprint, a pin's included *)
Definition fp_storeR ce FP pins lv tc (l r : expr) : bool :=
  fp_store ce FP pins lv tc l r &&
  match l with Evar x _ => mem_idf x lv || mem_idf x FP | _ => true end.
Definition fchkR ce FP pins (t : ftab) (it : fitab) (s : fsig) (f : Clight.function) : bool :=
  let '(pcs, rc) := s in
  let lv := map fst (fn_vars f) in
  let tc := ftc_of ce FP pins t it pcs f in
  SpawnBodies.sw_chk (fp_set ce FP pins lv tc) (fp_storeR ce FP pins lv tc)
    (fp_call ce FP pins t it lv tc) (fp_ret ce FP pins lv tc rc) (fn_body f)
  && fpar_ok tc (map fst (fn_params f)) pcs
  && Nat.eqb (List.length (fn_params f)) (List.length pcs).

Section WALK.
  Variable ge : genv.
  Variable FP : list ident.
  (* the READ-ONLY pins *)
  Variable pins : list (ident * fcls).
  Variables (cb : block) (co SZ : Z) (nl : block).
  Hypothesis HSZ : 0 <= co /\ co + SZ <= Ptrofs.max_unsigned.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Variable XP : list ident.
  Variable Inv : mem -> Prop.
  Notation np := (@nil (ident * fcls)).
  Hypothesis HInv : forall m m', Ple nl (Mem.nextblock m) ->
    Mem.unchanged_on (fun b z => ~ (FB0 ge FP b \/ Ple nl b \/ (b = cb /\ co <= z < co + SZ)) /\
                                  ~ (exists x c, pin_of x np = Some c /\ Genv.find_symbol ge x = Some b /\ 0 <= z < 4))
      m m' -> Inv m -> Inv m'.

  Notation vokm := (CS.vokm ge FP cb co SZ nl).
  Notation pcm := (CS.pcm ge FP cb co SZ nl).
  Notation A0 := (CS.A0 ge FP cb co SZ nl).
  Notation FR := (CS.FR ge FP np cb co SZ nl XP).
  Notation St := (CS.St ge FP np cb co SZ nl Inv).
  Notation KTP := (CS.KTP ge FP cb co SZ nl).
  Notation KEIL := (CS.KEIL nl).
  Notation CEok := (CS.CEok ge).
  Notation out_ok := (CS.out_ok ge FP cb co SZ nl).
  Notation fspec := (CS.fspec ge FP np cb co SZ nl XP Inv).

  (* what Inv says of the pins *)
  Hypothesis HRp : forall m, Inv m -> forall x c b, pin_of x pins = Some c -> Genv.find_symbol ge x = Some b ->
      forall v, Mem.load Mint32 m b 0 = Some v -> vokm m c v.

  Lemma np_fp : forall x c, pin_of x np = Some c -> mem_idf x FP = false.
  Proof. intros x c H. discriminate H. Qed.
  Lemma np_cb : forall x c b, pin_of x np = Some c -> Genv.find_symbol ge x = Some b -> b <> cb.
  Proof. intros x c b H. discriminate H. Qed.
  Let FR_refl := CS.FR_refl ge FP np cb co SZ nl XP.
  Let FR_trans := CS.FR_trans ge FP np cb co SZ nl XP.
  Let FR_nb := CS.FR_nb ge FP np cb co SZ nl XP.
  Let store_A0 := CS.store_A0 ge FP np cb co SZ nl HG np_fp np_cb XP Inv HInv.
  Let cls_store_A0 := CS.cls_store_A0 ge FP cb co SZ nl.
  Let KTP_mono := CS.KTP_mono ge FP cb co SZ nl.
  Let KEIL_mono := CS.KEIL_mono nl.
  Let pins_unch := CS.pins_unch ge FP np cb co SZ nl HG np_fp np_cb Inv HInv.

  Variable tab : ftab.
  Variable it : fitab.
  Variable Leaf : Clight.fundef -> fsig -> Prop.
  Hypothesis HLeaf : forall fd s, Leaf fd s -> fspec fd s.

  Definition Good (fd : Clight.fundef) (s : fsig) : Prop :=
    (exists f ce, fd = Internal f /\ CEok ce /\ fchkR ce FP pins tab it s f = true) \/ Leaf fd s.

  Definition TabGood : Prop :=
    forall fid s, ft_find fid tab = Some s ->
      forall b fd, Genv.find_symbol ge fid = Some b ->
        Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Good fd s.

  Definition ItGood : Prop :=
    forall ty s, fit_find ty it = Some s ->
      forall vf fd, Genv.find_funct ge vf = Some fd -> type_of_fundef fd = ty ->
        exists se, Good fd se /\ ffits se s = true.

  Hypothesis HTab : TabGood.
  Hypothesis HIt : ItGood.

  Definition Pstmt (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace)
      (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
    exec_stmt function_entry2 ge e le m s t le' m' out /\
    forall ce lv tc rc, CEok ce -> KEIL m lv e ->
      SpawnBodies.sw_chk (fp_set ce FP pins lv tc) (fp_storeR ce FP pins lv tc)
        (fp_call ce FP pins tab it lv tc) (fp_ret ce FP pins lv tc rc) s = true ->
      KTP m tc le -> St m ->
      FR m m' /\ St m' /\ KTP m' tc le' /\ out_ok m' rc out.

  Definition Pfun (m : mem) (fd : Clight.fundef) (vargs : list val) (t : trace)
      (m' : mem) (vres : val) : Prop :=
    eval_funcall function_entry2 ge m fd vargs t m' vres /\
    forall s, Good fd s ->
      let '(pcs, rc) := s in
      Forall2 (vokm m) pcs vargs -> St m -> FR m m' /\ St m' /\ vokm m' rc vres.

  Section Fn.
    Variable ce : composite_env.
    Hypothesis Hce : CEok ce.
    Variable lv : list ident.
    Variable tc : ident -> fcls.
    Variable e : env.

    Lemma ro_x : forall le m a v, KEIL m lv e -> KTP m tc le -> St m ->
        eval_expr ge e le m a v -> vokm m (fx ce FP pins lv tc a) v.
    Proof.
      intros le m a v (He & He2) HP ((_ & Hpn) & _) Hev.
      exact (fx_sound ge e le m ce FP pins lv tc cb co SZ nl Hce HSZ HP He He2 (HRp m Hpn) a v Hev).
    Qed.

    Lemma ro_lv : forall le m a b o bf, KEIL m lv e -> KTP m tc le -> St m ->
        eval_lvalue ge e le m a b o bf ->
        pcm m (flv ce FP pins lv tc a) b o /\ (bf = Full \/ fblk (flv ce FP pins lv tc a) = flv ce FP pins lv tc a).
    Proof.
      intros le m a b o bf (He & He2) HP ((_ & Hpn) & _) Hev.
      exact (flv_sound ge e le m ce FP pins lv tc cb co SZ nl Hce HSZ HP He He2 (HRp m Hpn) a b o bf Hev).
    Qed.

    Lemma ro_set : forall id a le m v,
        fp_set ce FP pins lv tc id a = true -> KEIL m lv e -> KTP m tc le -> St m ->
        eval_expr ge e le m a v -> KTP m tc (PTree.set id v le).
    Proof.
      intros id a le m v Hok HK HP Hs Hev t v' Hg.
      destruct (peq t id) as [-> | Hne].
      - rewrite PTree.gss in Hg. injection Hg as <-.
        exact (fle_vok _ _ _ _ _ _ _ Hok (ro_x _ _ _ _ HK HP Hs Hev)).
      - rewrite PTree.gso in Hg by exact Hne. exact (HP _ _ Hg).
    Qed.

    Lemma ro_store : forall l r le m t le' m' out,
        fp_storeR ce FP pins lv tc l r = true -> KEIL m lv e -> KTP m tc le -> St m ->
        exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out ->
        FR m m' /\ St m'.
    Proof.
      intros l r le m t le' m' out Hok HK HP Hs Hx.
      unfold fp_storeR in Hok. apply andb_prop in Hok as [Hok Hro].
      unfold fp_store in Hok. apply andb_prop in Hok as [Hbv Hcl].
      inv Hx.
      match goal with HL : eval_lvalue _ _ _ _ l ?loc ?ofs ?bf,
                      HR : eval_expr _ _ _ _ r ?v2,
                      HC : sem_cast ?v2 _ _ _ = Some ?vv,
                      HA : assign_loc _ _ _ ?loc ?ofs ?bf ?vv _ |- _ =>
        rename HL into Hlv; rename HR into Hre; rename HC into Hc; rename HA into Ha
      end.
      destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & Hfull).
      pose proof (ro_lv _ _ _ _ _ _ HK HP Hs Hlv) as (Hpc & Hbf).
      assert (Gen : fstorable (flv ce FP pins lv tc l) (chunk_size_of (typeof l)) = true -> FR m m' /\ St m').
      { intros Hfs. refine (store_A0 _ _ _ _ _ _ Hst _ Hs).
        refine (cls_store_A0 m _ _ _ _ ch _ Hpc Hbf Hfs _).
        intros E. exact (proj1 (Hfull E)). }
      destruct l as [ | | | | x ty | | | | | | | | | ];
        try (apply Gen; exact Hcl).
      apply Gen. cbn [flv]. unfold fvar.
      destruct (mem_idf x lv); [ reflexivity | ]. cbn [orb] in Hro. rewrite Hro. reflexivity.
    Qed.

    Lemma ro_ret : forall rc a le m v,
        fp_ret ce FP pins lv tc rc a = true -> KEIL m lv e -> KTP m tc le -> St m ->
        eval_expr ge e le m a v -> vokm m rc v.
    Proof.
      intros rc a le m v Hok HK HP Hs Hev.
      exact (fle_vok _ _ _ _ _ _ _ Hok (ro_x _ _ _ _ HK HP Hs Hev)).
    Qed.

    Lemma ro_callee : forall a le m vf fd targs tres cc sg,
        KEIL m lv e ->
        match CameraModeBody.direct_fid a with Some fid => negb (mem_idf fid lv) | None => true end = true ->
        f_call_sig tab it a = Some sg ->
        classify_fun (typeof a) = fun_case_f targs tres cc ->
        eval_expr ge e le m a vf -> Genv.find_funct ge vf = Some fd ->
        type_of_fundef fd = Tfunction targs tres cc ->
        exists se, Good fd se /\ ffits se sg = true.
    Proof.
      intros a le m vf fd targs tres cc sg HK Hnl Hsig Hcf Hev Hff Hty.
      unfold f_call_sig in Hsig.
      destruct (CameraModeBody.direct_fid a) as [fid|] eqn:Ed.
      - destruct (CameraModeBody.direct_fid_inv _ _ Ed) as (targs' & tres' & cc' & ->).
        apply negb_true_iff in Hnl.
        assert (Hnone : e ! fid = None).
        { destruct (e ! fid) as [[b ty]|] eqn:E; [ | reflexivity ].
          destruct (proj1 HK _ _ _ E) as (Hm & _). congruence. }
        destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hev Hnone) as (lf & Hsy & ->).
        exists sg. split; [ exact (HTab _ _ Hsig lf fd Hsy Hff) | ].
        destruct sg as [pcs rc]. unfold ffits. rewrite fle_l_refl, fle_refl. reflexivity.
      - rewrite Hcf in Hsig. exact (HIt _ _ Hsig vf fd Hff Hty).
    Qed.
  End Fn.

  Lemma ro_call_ih : forall ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres,
      CEok ce -> KEIL m lv e ->
      fp_call ce FP pins tab it lv tc optid a al = true -> KTP m tc le -> St m ->
      classify_fun (typeof a) = fun_case_f targs tres cc ->
      eval_expr ge e le m a vf -> eval_exprlist ge e le m al targs vargs ->
      Genv.find_funct ge vf = Some fd -> type_of_fundef fd = Tfunction targs tres cc ->
      Pfun m fd vargs t m' vres ->
      FR m m' /\ St m' /\ KTP m' tc (set_opttemp optid vres le).
  Proof.
    intros ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres
      Hce HK Hok HP Hs Hcf Hev Hel Hff Hty (_ & IH).
    unfold fp_call in Hok. apply andb_prop in Hok as [Hnl Hok].
    destruct (f_call_sig tab it a) as [[pcs rc]|] eqn:Hsig; [ | discriminate Hok ].
    apply andb_prop in Hok as [Hal Hopt].
    destruct (ro_callee lv e a le m vf fd targs tres cc _ HK Hnl Hsig Hcf Hev Hff Hty)
      as ([pcs' rc'] & Hgood & Hfit).
    unfold ffits in Hfit. apply andb_prop in Hfit as [Hpl Hrc].
    pose proof (IH _ Hgood) as IH'. cbv beta iota in IH'.
    pose proof (fargs_sound ge e le m ce FP pins lv tc cb co SZ nl Hce HSZ HP (proj1 HK) (proj2 HK)
                  (HRp m (proj2 (proj1 Hs))) _ _ _ Hel _ Hal) as Hargs.
    assert (Hargs' : Forall2 (vokm m) pcs' vargs).
    { refine (fle_l_forall2 (vokm m) _ _ _ _ Hpl Hargs).
      intros c d v H Hv. exact (fle_vok _ _ _ _ _ _ _ H Hv). }
    destruct (IH' Hargs' Hs) as (HF & Hs' & Hr).
    split; [ exact HF | split; [ exact Hs' | ] ].
    intros t0 v0 Hg. destruct optid as [ti|]; cbn [set_opttemp] in Hg.
    - destruct (peq t0 ti) as [-> | Hne].
      + rewrite PTree.gss in Hg. injection Hg as <-.
        exact (fle_vok _ _ _ _ _ _ _ Hopt (fle_vok _ _ _ _ _ _ _ Hrc Hr)).
      + rewrite PTree.gso in Hg by exact Hne. exact (KTP_mono _ _ _ _ (FR_nb _ _ HF) HP _ _ Hg).
    - exact (KTP_mono _ _ _ _ (FR_nb _ _ HF) HP _ _ Hg).
  Qed.

  Lemma ro_body : forall f vargs m e le1 m1 t le2 m2 out vres m3 ce s,
      function_entry2 ge f vargs m e le1 m1 ->
      Pstmt e le1 m1 (fn_body f) t le2 m2 out ->
      outcome_result_value out (fn_return f) vres m2 ->
      Mem.free_list m2 (blocks_of_env ge e) = Some m3 ->
      CEok ce -> fchkR ce FP pins tab it s f = true ->
      let '(pcs, rc) := s in
      Forall2 (vokm m) pcs vargs -> St m -> FR m m3 /\ St m3 /\ vokm m3 rc vres.
  Proof.
    intros f vargs m e le1 m1 t le2 m2 out vres m3 ce [pcs rc] Hentry (_ & IHb) Hor Hfree Hce Hchk
      Hva (HP & Hnl).
    unfold fchkR in Hchk. set (tc := ftc_of ce FP pins tab it pcs f) in Hchk.
    apply andb_prop in Hchk as [Hchk Hlen]. apply andb_prop in Hchk as [Hsw Hpar].
    inv Hentry.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    match goal with Hn : list_norepet (var_names (fn_vars f)) |- _ => rename Hn into Hnr end.
    set (lv := map fst (fn_vars f)) in *.
    destruct (av_old ge _ _ _ _ _ Hav) as (N1 & P1).
    pose proof (av_blocks ge _ _ _ _ _ (Mem.nextblock m) Hav
                  ltac:(intros x b ty Hx; rewrite PTree.gempty in Hx; discriminate Hx)
                  (Ple_refl _)) as Hblk.
    assert (HK : KEIL m1 lv e).
    { split.
      - intros x b ty Hx. destruct (Hblk _ _ _ Hx) as (B1 & B2).
        split; [ | split; [ exact (Ple_trans _ _ _ Hnl B1) | exact B2 ] ].
        destruct (mem_idf x lv) eqn:E; [ reflexivity | exfalso ].
        rewrite (av_unbound ge _ _ _ _ _ Hav x (inl_id_notin _ _ E)) in Hx.
        rewrite PTree.gempty in Hx. discriminate Hx.
      - intros x Hx. destruct (LocalVarsSurface.alloc_variables_in_bound _ _ _ _ _ _ Hav x (inl_id_In _ _ Hx))
          as (b & ty & E). congruence. }
    assert (HP1 : KTP m1 tc le1).
    { intros t0 v Hg.
      destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hg) as [Hu | (i & Hi & Hvi)].
      - apply MtxfBody.create_undef_temps_get in Hu. subst v. apply fvok_undef.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (c & Hc).
        refine (fle_vok _ _ _ _ _ _ _ (fpar_ok_nth _ _ _ _ _ _ Hpar Hi Hc) _).
        exact (fvok_mono _ _ _ _ _ _ _ _ _ _ N1 (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hc Hvi)). }
    assert (Hs1 : St m1).
    { split; [ exact (pins_unch _ _ HP Hnl (av_unchanged_on _ _ _ _ _ _ _ Hav)) | exact (Ple_trans _ _ _ Hnl N1) ]. }
    destruct (IHb ce lv tc rc Hce HK Hsw HP1 Hs1) as ((PK2 & U2) & (HP2 & Hnl2) & _ & Hout).
    assert (Fr : forall id b ty, e ! id = Some (b, ty) -> ~ Mem.valid_block m b).
    { intros id b ty He. destruct (Hblk _ _ _ He) as (B1 & _). unfold Mem.valid_block.
      intros V. exact (Plt_strict _ (Plt_Ple_trans _ _ _ V B1)). }
    assert (Hfresh : forall b lo hi i, In (b, lo, hi) (blocks_of_env ge e) -> lo <= i < hi -> A0 b i).
    { intros b lo hi i Hin _. destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He).
      destruct (Hblk _ _ _ He) as (B1 & _). right; left. exact (Ple_trans _ _ _ Hnl B1). }
    assert (Nb3 : Mem.nextblock m3 = Mem.nextblock m2) by exact (fl_next _ _ _ Hfree).
    split; [ split | split; [ split | ] ].
    - (* PK *)
      destruct PK2 as (N2 & P2 & F2).
      split; [ | split ].
      + rewrite Nb3. exact (Ple_trans _ _ _ N1 N2).
      + intros b o k p Hv.
        assert (Hv1 : Mem.valid_block m1 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
        rewrite (P1 b o k p Hv), (P2 b o k p Hv1).
        split; [ | exact (fl_back _ _ _ _ _ _ _ Hfree) ].
        apply (fl_keep _ _ _ _ _ _ _ Hfree).
        intros lo hi Hin. destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He). exact (Fr id b ty He Hv).
      + intros b o k p Hv Hp.
        pose proof (fl_back _ _ _ _ _ _ _ Hfree Hp) as Hp2.
        destruct (plt b (Mem.nextblock m1)) as [V1 | V1]; [ | exact (F2 b o k p V1 Hp2) ].
        apply (P2 b o k p V1) in Hp2.
        destruct (av_new ge _ _ _ _ _ (Mem.nextblock m) Hav Hnr
                    ltac:(intros b0 o0 k0 p0 Hn Hp0; exfalso; exact (Hn (Mem.perm_valid_block _ _ _ _ _ Hp0)))
                    b o k p Hv Hp2) as (id & ty & He & R).
        exact (fl_kill _ _ _ _ _ _ _ _ _ Hfree (boe_in ge _ _ _ _ He) R Hp).
    - eapply Mem.unchanged_on_trans; [ exact (av_unchanged_on _ _ _ _ _ _ _ Hav) | ].
      eapply Mem.unchanged_on_trans; [ exact U2 | ].
      apply (free_list_unchanged_on _ _ _ _ Hfree).
      intros b lo hi i Hin Hi (N & _). exact (N (Hfresh _ _ _ _ Hin Hi)).
    - refine (pins_unch _ _ HP2 Hnl2 _).
      apply (free_list_unchanged_on _ _ _ _ Hfree).
      intros b lo hi i Hin Hi N. exact (N (Hfresh _ _ _ _ Hin Hi)).
    - rewrite Nb3. exact Hnl2.
    - intros bb oo Ev. subst vres. unfold vokm. rewrite Nb3.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor.
      + contradiction Hor.
      + contradiction Hor.
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
      + destruct Hor as (_ & Hc). exact (Hout _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)).
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
  Qed.

  (* THE MUTUAL INDUCTION *)
  Lemma ro_mutual :
    (forall e le m s t le' m' out,
        exec_stmt function_entry2 ge e le m s t le' m' out -> Pstmt e le m s t le' m' out) /\
    (forall m fd vargs t m' vres,
        eval_funcall function_entry2 ge m fd vargs t m' vres -> Pfun m fd vargs t m' vres).
  Proof.
    apply (exec_stmt_funcall_ind function_entry2 ge Pstmt Pfun); unfold Pstmt, Pfun.
    - (* Sskip *)
      intros e le m. split; [ constructor | ].
      intros ce lv tc rc _ _ _ HP Hs. exact (conj (FR_refl m) (conj Hs (conj HP I))).
    - (* Sassign *)
      intros e le m a1 a2 loc ofs bf v2 v m' Hl Hr Hc Ha.
      assert (Hx : exec_stmt function_entry2 ge e le m (Sassign a1 a2) E0 le m' Out_normal)
        by (eapply exec_Sassign; eassumption).
      split; [ exact Hx | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      destruct (ro_store ce Hce lv tc e _ _ _ _ _ _ _ _ Hchk HK HP Hs Hx) as (HF & Hs').
      exact (conj HF (conj Hs' (conj (KTP_mono _ _ _ _ (FR_nb _ _ HF) HP) I))).
    - (* Sset *)
      intros e le m id a v Hev.
      split; [ exact (exec_Sset _ _ _ _ _ _ _ _ Hev) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      exact (conj (FR_refl m) (conj Hs (conj (ro_set ce Hce lv tc e _ _ _ _ _ Hchk HK HP Hs Hev) I))).
    - (* Scall *)
      intros e le m optid a al targs tres cc vf vargs fd t m' vres Hcf Hev Hel Hff Hty _ IHf.
      split; [ exact (exec_Scall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcf Hev Hel Hff Hty (proj1 IHf)) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      destruct (ro_call_ih ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres
                  Hce HK Hchk HP Hs Hcf Hev Hel Hff Hty IHf) as (HF & Hs' & HP').
      exact (conj HF (conj Hs' (conj HP' I))).
    - (* Sbuiltin *)
      intros e le m optid ef al targs vargs t m' vres Hel Hext.
      split; [ exact (exec_Sbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ Hel Hext) | ].
      intros ce lv tc rc _ _ Hchk. cbn [SpawnBodies.sw_chk] in Hchk. discriminate Hchk.
    - (* Sseq_1 *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out D1 (_ & IH1) D2 (_ & IH2).
      split; [ exact (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ D1 D2) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce lv tc rc Hce HK H1 HP Hs) as (HF1 & Hs1 & HP1 & _).
      destruct (IH2 ce lv tc rc Hce (KEIL_mono _ _ _ _ (FR_nb _ _ HF1) HK) H2 HP1 Hs1) as (HF2 & Hs2 & HP2 & Ho2).
      exact (conj (FR_trans _ _ _ HF1 HF2) (conj Hs2 (conj HP2 Ho2))).
    - (* Sseq_2 *)
      intros e le m s1 s2 t1 le1 m1 out D1 (_ & IH1) Hne.
      split; [ exact (exec_Sseq_2 _ _ _ _ _ _ _ _ _ _ _ D1 Hne) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 _].
      exact (IH1 ce lv tc rc Hce HK H1 HP Hs).
    - (* Sifthenelse *)
      intros e le m a s1 s2 v1 b t le' m' out Hev Hbv D (_ & IH).
      split; [ exact (exec_Sifthenelse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hev Hbv D) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 H2].
      apply (IH ce lv tc rc Hce HK); [ destruct b; assumption | exact HP | exact Hs ].
    - (* Sreturn None *)
      intros e le m. split; [ constructor | ].
      intros ce lv tc rc _ _ _ HP Hs. exact (conj (FR_refl m) (conj Hs (conj HP I))).
    - (* Sreturn Some *)
      intros e le m a v Hev. split; [ exact (exec_Sreturn_some _ _ _ _ _ _ _ Hev) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      exact (conj (FR_refl m) (conj Hs (conj HP (ro_ret ce Hce lv tc e _ _ _ _ _ Hchk HK HP Hs Hev)))).
    - (* Sbreak *)
      intros e le m. split; [ constructor | ].
      intros ce lv tc rc _ _ _ HP Hs. exact (conj (FR_refl m) (conj Hs (conj HP I))).
    - (* Scontinue *)
      intros e le m. split; [ constructor | ].
      intros ce lv tc rc _ _ _ HP Hs. exact (conj (FR_refl m) (conj Hs (conj HP I))).
    - (* Sloop_stop1 *)
      intros e le m s1 s2 t le' m' out' out D (_ & IH) Hbr.
      split; [ exact (exec_Sloop_stop1 _ _ _ _ _ _ _ _ _ _ _ _ D Hbr) | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 _].
      destruct (IH ce lv tc rc Hce HK H1 HP Hs) as (HF1 & Hs1 & HP1 & Ho1).
      split; [ exact HF1 | split; [ exact Hs1 | split; [ exact HP1 | ] ] ].
      inv Hbr; [ exact I | exact Ho1 ].
    - (* Sloop_stop2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out D1 (_ & IH1) Hnc D2 (_ & IH2) Hbr.
      split; [ eapply exec_Sloop_stop2; [ exact D1 | exact Hnc | exact D2 | exact Hbr ] | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce lv tc rc Hce HK H1 HP Hs) as (HF1 & Hs1 & HP1 & _).
      destruct (IH2 ce lv tc rc Hce (KEIL_mono _ _ _ _ (FR_nb _ _ HF1) HK) H2 HP1 Hs1) as (HF2 & Hs2 & HP2 & Ho2).
      split; [ exact (FR_trans _ _ _ HF1 HF2) | split; [ exact Hs2 | split; [ exact HP2 | ] ] ].
      inv Hbr; [ exact I | exact Ho2 ].
    - (* Sloop_loop *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out D1 (_ & IH1) Hnc D2 (_ & IH2) D3 (_ & IH3).
      split; [ eapply exec_Sloop_loop; [ exact D1 | exact Hnc | exact D2 | exact D3 ] | ].
      intros ce lv tc rc Hce HK Hchk HP Hs.
      pose proof Hchk as Hchk'. cbn [SpawnBodies.sw_chk] in Hchk.
      apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce lv tc rc Hce HK H1 HP Hs) as (HF1 & Hs1 & HP1 & _).
      pose proof (KEIL_mono _ _ _ _ (FR_nb _ _ HF1) HK) as HK1.
      destruct (IH2 ce lv tc rc Hce HK1 H2 HP1 Hs1) as (HF2 & Hs2 & HP2 & _).
      destruct (IH3 ce lv tc rc Hce (KEIL_mono _ _ _ _ (FR_nb _ _ HF2) HK1) Hchk' HP2 Hs2)
        as (HF3 & Hs3 & HP3 & Ho3).
      exact (conj (FR_trans _ _ _ HF1 (FR_trans _ _ _ HF2 HF3)) (conj Hs3 (conj HP3 Ho3))).
    - (* Sswitch *)
      intros e le m a t v n sl le1 m1 out Hev Hsw D (_ & IH).
      split; [ eapply exec_Sswitch; [ exact Hev | exact Hsw | exact D ] | ].
      intros ce lv tc rc Hce HK Hchk HP Hs. cbn [SpawnBodies.sw_chk] in Hchk.
      destruct (IH ce lv tc rc Hce HK (SpawnBodies.sw_chk_select _ _ _ _ _ _ Hchk) HP Hs)
        as (HF & Hs1 & HP1 & Ho1).
      split; [ exact HF | split; [ exact Hs1 | split; [ exact HP1 | ] ] ].
      destruct out as [ | | | [[vr tyr]|] ]; cbn; auto.
    - (* funcall internal *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Hentry _ IHb Hor Hfree.
      assert (D : eval_funcall function_entry2 ge m (Internal f) vargs t m3 vres)
        by (eapply eval_funcall_internal; [ exact Hentry | exact (proj1 IHb) | exact Hor | exact Hfree ]).
      split; [ exact D | ].
      intros [pcs rc] Hg.
      destruct Hg as [(f' & ce & Ef & Hce & Hchk) | Hlf].
      + injection Ef as <-.
        exact (ro_body f vargs m e le1 m1 t le2 m2 out vres m3 ce (pcs, rc) Hentry IHb Hor Hfree Hce Hchk).
      + intros Hva Hs. exact (HLeaf _ _ Hlf _ _ _ _ _ D Hva Hs).
    - (* funcall external *)
      intros m ef targs tres cc vargs t vres m' Hext.
      assert (D : eval_funcall function_entry2 ge m (External ef targs tres cc) vargs t m' vres)
        by (eapply eval_funcall_external; exact Hext).
      split; [ exact D | ].
      intros [pcs rc] Hg.
      destruct Hg as [(f' & ce & Ef & _) | Hlf]; [ discriminate Ef | ].
      intros Hva Hs. exact (HLeaf _ _ Hlf _ _ _ _ _ D Hva Hs).
  Qed.

  (* THE RESULT: every function the table vouches for meets its spec *)
  Theorem ro_good_spec : forall fd s, Good fd s -> fspec fd s.
  Proof.
    intros fd [pcs rc] Hg m vargs t m' vres Hev Hva Hs.
    destruct (proj2 ro_mutual _ _ _ _ _ _ Hev) as (_ & IH).
    exact (IH (pcs, rc) Hg Hva Hs).
  Qed.
End WALK.
