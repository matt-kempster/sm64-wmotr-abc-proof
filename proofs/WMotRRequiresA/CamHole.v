(* ======================================================================= *)
(* CamHole.v -- CamHoleTab's walk is sound: a body it passes, run from any   *)
(* memory whose pins hold, writes no byte of the globals ch_cells           *)
(* (gCutsceneTimer, sCutsceneShot, gRecentCutscene, sObjectCutscene,         *)
(* gTimeStopState, gMarioStates) and not the Camera's byte 48 (cutscene).    *)
(* The globals: CamFootSound's theorem at the smaller footprint ch_FP.       *)
(* The byte: a second induction (hk_mutual) whose intermediate facts all     *)
(* come from CamFootSound.cf_mutual.  The vec leaves: CamFootSound's leaf    *)
(* specs at a Camera of 48 bytes.                                            *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require mario camera math_util audio_external object_list_processor level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA Require Import CamFlag CamHoleTab.
From SM64.Proofs Require UcTable UpdateCameraBody CameraModeBody MtxfBody FpuFloor MathGeomGated ObjHelpersBodies PrintBodies LocalVarsSurface SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require LsContract BodyFrame CamFootSave FootWalk AudioInv CapAudio AudioWire.
From SM64.Proofs Require OsDmaFloor.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* ---- 1. the byte, for a checked table ---- *)
(* ---- 0. a flag store turns bit 11 on for nobody ---- *)
Lemma bit11 : forall x, Int.testbit (Int.sign_ext 16 x) 11 = Int.testbit x 11.
Proof. intros x. rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; lia). reflexivity. Qed.
Lemma kval_ok : forall ge e le m a n v, kval a = Some n -> eval_expr ge e le m a v -> v = Vint n /\ typeof a = tint.
Proof.
  intros ge e le m a. induction a; intros n v K E; try discriminate K; cbn [kval] in K.
  - destruct (type_eq t tint) as [-> | ]; [ | discriminate K ]. injection K as <-. inv E; [ auto | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
  - destruct b; try discriminate K; (destruct (type_eq t tint) as [-> | ]; [ | discriminate K ]);
      (destruct (kval a1) as [i|] eqn:K1; [ | discriminate K ]); (destruct (kval a2) as [j|] eqn:K2; [ | discriminate K ]);
      try (destruct (Int.ltu j Int.iwordsize) eqn:Lt; [ | discriminate K ]); injection K as <-;
    (inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]);
    match goal with A : eval_expr _ _ _ _ a1 _, B : eval_expr _ _ _ _ a2 _, S : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
      destruct (IHa1 _ _ eq_refl A) as (-> & T1); destruct (IHa2 _ _ eq_refl B) as (-> & T2); rewrite T1, T2 in S; cbn in S; try rewrite Lt in S; injection S as <- end; auto.
Qed.
Lemma fl_rhs_ok : forall ge e le m t r f v2 v, fl_rhs t r = true -> le ! t = Some (Vint f) -> eval_expr ge e le m r v2 -> sem_cast v2 (typeof r) tshort m = Some v ->
  exists f', v = Vint (Int.sign_ext 16 f') /\ (Int.testbit f' 11 = true -> Int.testbit f 11 = true).
Proof.
  intros ge e le m t r f v2 v H L E C. destruct r as [ | | | | | | | | | op a k ty | | | | ]; try discriminate H. destruct a as [ | | | | | u ut | | | | | | | | ]; try discriminate H.
  cbn [fl_rhs] in H. apply andb_prop in H as (H & Hop). apply andb_prop in H as (H & Ht). apply andb_prop in H as (Hu & Hut). apply Pos.eqb_eq in Hu. subst u.
  destruct (type_eq ut tshort) as [-> | ]; [ | discriminate Hut ]. destruct (type_eq ty tint) as [-> | ]; [ | discriminate Ht ].
  inv E; [ | match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end ].
  match goal with A : eval_expr _ _ _ _ (Etempvar t _) ?w |- _ => assert (w = Vint f) by (inv A; [ congruence | match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end ]); subst w end.
  match goal with B : eval_expr _ _ _ _ k _, S : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => rename B into Hk; rename S into So end.
  cbn [typeof] in So, C. destruct op; try discriminate Hop.
  - assert (Q : exists n, v2 = Vint (Int.and f n)).
    { apply orb_prop in Hop as [T | T]; [ destruct (type_eq (typeof k) tint) as [Tk | ] | destruct (type_eq (typeof k) tushort) as [Tk | ] ]; try discriminate T;
        rewrite Tk in So; match type of So with sem_binary_operation _ _ _ _ ?w _ _ = _ => destruct w end; cbn in So; try discriminate So; injection So as <-; eexists; reflexivity. }
    destruct Q as (n & ->). cbn in C. injection C as <-. exists (Int.and f n). split; [ reflexivity | ].
    rewrite Int.bits_and by (change Int.zwordsize with 32; lia). intros K. apply andb_prop in K as (K & _). exact K.
  - destruct (kval k) as [n|] eqn:Kv; [ | discriminate Hop ]. apply negb_true_iff in Hop. destruct (kval_ok _ _ _ _ _ _ _ Kv Hk) as (-> & Tk). rewrite Tk in So. cbn in So. injection So as <-.
    cbn in C. injection C as <-. exists (Int.or f n). split; [ reflexivity | ]. rewrite Int.bits_or by (change Int.zwordsize with 32; lia). rewrite Hop, orb_false_r. auto.
Qed.

Section BYTE.
  Variables (ge : genv) (FP : list ident) (pins : list (ident * fcls)) (cb : block) (co : Z) (nl : block).
  Notation SZ := cf_SZ.
  Hypothesis HSZ : 0 <= co /\ co + SZ <= Ptrofs.max_unsigned.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Hypothesis Hcbnl : Plt cb nl.
  Hypothesis HPfp : forall x c, pin_of x pins = Some c -> mem_idf x FP = false.
  Variables (XP : list ident) (Inv : mem -> Prop).
  Hypothesis HInv : forall m m', Ple nl (Mem.nextblock m) ->
    Mem.unchanged_on (fun b z => ~ (FB0 ge FP b \/ Ple nl b \/ (b = cb /\ co <= z < co + SZ)) /\
                                  ~ (exists x c, pin_of x pins = Some c /\ Genv.find_symbol ge x = Some b /\ 0 <= z < 4))
      m m' -> Inv m -> Inv m'.
  Let HPcb : forall x c b, pin_of x pins = Some c -> Genv.find_symbol ge x = Some b -> b <> cb := fun x _ b _ S => Hgcb x b S.
  Variables (tab : ftab) (it : fitab) (Leaf : Clight.fundef -> fsig -> Prop).
  Hypothesis Hspc : forall x, ch_spc x = true -> mem_idf x XP = true /\ mem_idf x (map fst pins) = false.
  Hypothesis HInvS : forall x b, ch_spc x = true -> Genv.find_symbol ge x = Some b -> forall ch m z v m', Mem.store ch m b z v = Some m' -> Inv m -> Inv m'.
  Hypothesis HflFP : mem_idf FLGID FP = false /\ forallb (fun g => negb (mem_idf g FP)) GCS = true.
  Notation St := (St ge FP pins cb co SZ nl Inv).
  Notation FR := (FR ge FP pins cb co SZ nl XP).
  Notation vokm := (vokm ge FP cb co SZ nl).
  Notation KTP := (KTP ge FP cb co SZ nl).
  Notation KEIL := (KEIL nl).
  Notation CEok := (CEok ge).
  Hypothesis HLeaf : forall fd s, Leaf fd s -> fspec ge FP pins cb co SZ nl XP Inv fd s.

  Definition HB (m m' : mem) : Prop := Mem.unchanged_on (fun b z => b = cb /\ z = co + 48) m m'.
  (* the flags: still an int, bit 11 not turned on *)
  Definition FKF (m m' : mem) : Prop := forall bf f, Genv.find_symbol ge FLGID = Some bf -> Mem.load Mint16signed m bf 0 = Some (Vint f) ->
    exists f', Mem.load Mint16signed m' bf 0 = Some (Vint f') /\ (Int.testbit f' 11 = true -> Int.testbit f 11 = true).
  (* and the cells of gCamera, sMarioCamState and sLuigiCamState are not written at all *)
  Definition GK (m m' : mem) : Prop := Mem.unchanged_on (fun b _ => exists g, In g GCS /\ Genv.find_symbol ge g = Some b) m m'.
  Definition FK (m m' : mem) : Prop := FKF m m' /\ GK m m'.
  Definition HK (m m' : mem) : Prop := HB m m' /\ FK m m'.
  Hypothesis HLeafK : forall fd pcs rc, Leaf fd (pcs, rc) -> forall m vargs t m' vres,
    eval_funcall function_entry2 ge m fd vargs t m' vres -> Forall2 (vokm m) pcs vargs -> St m -> HK m m'.
  Definition bodyK (ce : composite_env) (s : fsig) (f : Clight.function) : bool :=
    ch_stm ce FP pins (map fst (fn_vars f)) (ftc_of ce FP pins tab it (fst s) f) (fn_body f) && fl_stm (map fst (fn_vars f)) (fn_body f).
  Definition GoodK (fd : Clight.fundef) (s : fsig) : Prop :=
    (exists f ce, fd = Internal f /\ CEok ce /\ fchkF ch_spc ce FP pins tab it s f = true /\ bodyK ce s f = true) \/ Leaf fd s.
  Hypothesis HTab : forall fid s, ft_find fid tab = Some s -> forall b fd, Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> GoodK fd s.
  Hypothesis HIt : forall ty s, fit_find ty it = Some s -> forall vf fd, Genv.find_funct ge vf = Some fd -> type_of_fundef fd = ty ->
    exists se, GoodK fd se /\ ffits se s = true.
  Lemma goodK : forall fd s, GoodK fd s -> CamFlag.Good ge FP pins ch_spc tab it Leaf fd s.
  Proof. intros fd s [(f & ce & E & C & K & _) | L]; [ left; exists f, ce; auto | right; exact L ]. Qed.
  Lemma tabG : CamFlag.TabGood ge FP pins ch_spc tab it Leaf.
  Proof. intros fid s H b fd Hs Hf. exact (goodK _ _ (HTab _ _ H b fd Hs Hf)). Qed.
  Lemma itG : CamFlag.ItGood ge FP pins ch_spc tab it Leaf.
  Proof. intros ty s H vf fd Hf Ht. destruct (HIt _ _ H vf fd Hf Ht) as (se & G & F). exists se. exact (conj (goodK _ _ G) F). Qed.
  Let mut := sf_mutual ge FP pins cb co SZ nl HSZ HG HPfp HPcb XP Inv HInv ch_spc Hspc HInvS tab it Leaf HLeaf tabG itG.
  Lemma stm_old : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    forall ce lv tc rc, CEok ce -> KEIL m lv e ->
      SpawnBodies.sw_chk (fp_set ce FP pins lv tc) (fp_storeF ch_spc ce FP pins lv tc) (fp_call ce FP pins tab it lv tc) (fp_ret ce FP pins lv tc rc) s = true ->
      KTP m tc le -> St m -> KEIL m' lv e /\ St m' /\ KTP m' tc le'.
  Proof.
    intros e le m s t le' m' out X ce lv tc rc C K Ch P S. destruct (proj2 (proj1 mut _ _ _ _ _ _ _ _ X) ce lv tc rc C K Ch P S) as (F & S' & P' & _).
    exact (conj (KEIL_mono nl m m' lv e (proj1 (proj1 F)) K) (conj S' P')).
  Qed.

  Lemma HK_trans : forall a b c, HK a b -> HK b c -> HK a c.
  Proof.
    intros a b c (A & A' & A2) (B & B' & B2). split; [ exact (Mem.unchanged_on_trans _ _ _ _ A B) | split; [ | exact (Mem.unchanged_on_trans _ _ _ _ A2 B2) ] ]. intros bf f S L.
    destruct (A' bf f S L) as (f1 & L1 & I1). destruct (B' bf f1 S L1) as (f2 & L2 & I2). exists f2. auto.
  Qed.
  Lemma fkf_unch : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> (forall bf z, Genv.find_symbol ge FLGID = Some bf -> P bf z) -> FKF m m'.
  Proof. intros P m m' U H bf f S L. exists f. split; [ | auto ]. exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun i _ => H bf i S) L). Qed.
  Lemma fk_unch : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> (forall g bf z, Genv.find_symbol ge g = Some bf -> P bf z) -> FK m m'.
  Proof. intros P m m' U H. split; [ exact (fkf_unch P m m' U (H FLGID)) | ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (g & _ & S) _. exact (H _ _ _ S). Qed.
  Lemma fk_fr : forall XP0 m m', mem_idf FLGID XP0 = false -> CamFootSound.FR ge FP pins cb co SZ nl XP0 m m' -> FKF m m'.
  Proof.
    intros XP0 m m' N (_ & U). apply (fkf_unch _ _ _ U). intros bf z S. split; [ | split ].
    - intros [(g & Hg & Hsg) | [Hl | (E & _)]].
      + rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. pose proof (proj1 HflFP). congruence.
      + exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ S) Hl)).
      + exact (Hgcb _ _ S E).
    - intros (x & c & Hp & Hsx & _). rewrite (Genv.genv_vars_inj ge _ _ Hsx S) in Hp. destruct (Hspc FLGID (Pos.eqb_refl _)) as (_ & Np).
      rewrite (In_mem_idf _ _ (pin_of_in _ _ _ Hp)) in Np. discriminate Np.
    - intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. congruence.
  Qed.
  Lemma store_ne : forall ch m b z v m', Mem.store ch m b z v = Some m' -> (b = cb -> z + size_chunk ch <= co + 48 \/ co + 49 <= z) -> HB m m'.
  Proof. intros ch m b z v m' S N. eapply Mem.store_unchanged_on; [ exact S | ]. intros i Hi (E & Ei). specialize (N E). lia. Qed.

  (* a checked store whose left side is not gCamera by name *)
  Lemma gk_store : forall spc ce lv tc e l r le m t le' m' out, CEok ce -> KEIL m lv e -> KTP m tc le -> St m ->
    fp_storeF spc ce FP pins lv tc l r = true -> is_gc l = false -> exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out -> GK m m'.
  Proof.
    intros spc ce lv tc e l r le m t le' m' out Hce K P S Ok Ng X. inv X.
    match goal with A : eval_lvalue _ _ _ _ l ?loc ?ofs ?bf, B : assign_loc _ _ _ ?loc ?ofs ?bf _ _ |- _ => rename A into Hl; rename B into Ha end.
    assert (Hbv : MtxfBody.is_byval (typeof l) = true).
    { unfold fp_storeF, fp_store in Ok. apply orb_prop in Ok as [Ok | Ok]; [ apply andb_prop in Ok as (Ok & _); exact Ok | ]. destruct l; try discriminate Ok. apply andb_prop in Ok as (Ok & _). apply andb_prop in Ok as (Ok & _). exact Ok. }
    destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & _).
    eapply Mem.store_unchanged_on; [ exact Hst | ]. intros i _ (g0 & Ig & Sg).
    assert (Cv : (exists x ty, l = Evar x ty) \/ (forall x ty, l <> Evar x ty)) by (destruct l; try (right; intros; discriminate); left; eauto).
    destruct Cv as [(x & ty & ->) | Nv].
    - inv Hl.
      + match goal with H : e ! x = Some _ |- _ => destruct (proj1 K _ _ _ H) as (_ & N & _) end. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Sg) N)).
      + match goal with H : Genv.find_symbol _ x = Some _ |- _ => rewrite (Genv.genv_vars_inj ge _ _ H Sg) in Ng end. cbn [is_gc] in Ng. rewrite (In_mem_idf _ _ Ig) in Ng. discriminate Ng.
    - pose proof (cf_lv ge FP pins cb co SZ nl HSZ Inv ce Hce lv tc e _ _ l _ _ _ K P S Hl) as (Hpc & _).
      assert (Hs : fstorable (flv ce FP pins lv tc l) (chunk_size_of (typeof l)) = true).
      { unfold fp_storeF, fp_store in Ok. apply orb_prop in Ok as [Ok | Ok]; [ apply andb_prop in Ok as (_ & Ok) | ]; destruct l; first [ exact Ok | discriminate Ok | exfalso; exact (Nv _ _ eq_refl) ]. }
      assert (Nf : ~ FBn ge FP nl (Mem.nextblock m) loc).
      { intros [(g & Hg & Hsg) | (N & _)]; [ rewrite (Genv.genv_vars_inj ge _ _ Hsg Sg) in Hg; pose proof (proj1 (forallb_forall _ _) (proj2 HflFP) _ Ig) as Q; cbv beta in Q; rewrite Hg in Q; discriminate Q | exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Sg) N)) ]. }
      unfold pcm in Hpc. destruct (flv ce FP pins lv tc l); cbn [fpc] in Hpc; [ exact Hpc | exact (Nf Hpc) | exact (Hgcb _ _ Sg (proj1 Hpc)) | | discriminate Hs ].
      destruct Hpc as [Hpc | Hpc]; [ exact (Nf Hpc) | exact (Hgcb _ _ Sg (proj1 Hpc)) ].
  Qed.

  Lemma hk_store : forall ce lv tc e l r le m t le' m' out, CEok ce -> KEIL m lv e -> KTP m tc le -> St m ->
    fp_storeF ch_spc ce FP pins lv tc l r = true -> ch_store ce FP pins lv tc l = true -> is_flg l = false -> is_gc l = false ->
    exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out -> HK m m'.
  Proof.
    intros ce lv tc e l r le m t le' m' out Hce K P S Ok Hh Nf0 Ng X. pose proof (gk_store _ _ _ _ _ _ _ _ _ _ _ _ _ Hce K P S Ok Ng X) as Gk0.
    assert (Ok' : fp_store ce FP pins lv tc l r = true).
    { unfold fp_storeF in Ok. apply orb_prop in Ok as [Ok | Ok]; [ exact Ok | exfalso ]. destruct l; try discriminate Ok. cbn [is_flg] in Nf0. rewrite Nf0, andb_false_r in Ok. discriminate Ok. }
    clear Ok. rename Ok' into Ok. split; [ | exact (conj (fk_fr [] m m' eq_refl (proj1 (CamFootSound.cf_store ge FP pins cb co SZ nl HSZ HG HPfp HPcb [] Inv HInv ce Hce lv tc e l r le m t le' m' out Ok K P S X))) Gk0) ].
    inv X.
    match goal with A : eval_lvalue _ _ _ _ l ?loc ?ofs ?bf, B : assign_loc _ _ _ ?loc ?ofs ?bf _ _ |- _ => rename A into Hl; rename B into Ha end.
    unfold fp_store in Ok. apply andb_prop in Ok as (Hbv & Hcl).
    destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & Hfull).
    pose proof (cf_lv ge FP pins cb co SZ nl HSZ Inv ce Hce lv tc e le' m l loc ofs bf K P S Hl) as (Hpc & Hbf).
    apply (store_ne _ _ _ _ _ _ Hst). intros ->.
    assert (Nf : ~ FBn ge FP nl (Mem.nextblock m) cb).
    { intros [(g & _ & Hg) | (N & _)]; [ exact (Hgcb _ _ Hg eq_refl) | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Hcbnl N)) ]. }
    assert (Hv : forall x ty, l <> Evar x ty).
    { intros x ty ->. inv Hl.
      - match goal with H : e ! x = Some _ |- _ => destruct (proj1 K _ _ _ H) as (_ & N & _) end. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Hcbnl N)).
      - match goal with H : Genv.find_symbol _ x = Some _ |- _ => exact (Hgcb _ _ H eq_refl) end. }
    assert (Hs : fstorable (flv ce FP pins lv tc l) (chunk_size_of (typeof l)) = true).
    { destruct l; try exact Hcl. exfalso. exact (Hv _ _ eq_refl). }
    assert (Q : forall n, (flv ce FP pins lv tc l = fC n \/ flv ce FP pins lv tc l = fFC n) -> Ptrofs.unsigned ofs + n <= co + SZ /\ co <= Ptrofs.unsigned ofs /\ bf = Full).
    { intros n E. unfold pcm in Hpc. destruct E as [E | E]; rewrite E in Hpc, Hbf; cbn [fpc] in Hpc.
      - destruct Hbf as [Hb | Hb]; [ | discriminate Hb ]. destruct Hpc as (_ & A & B). auto.
      - destruct Hbf as [Hb | Hb]; [ | discriminate Hb ]. destruct Hpc as [N | (_ & A & B)]; [ contradiction | auto ]. }
    assert (R : forall n, (flv ce FP pins lv tc l = fC n \/ flv ce FP pins lv tc l = fFC n) ->
      (Z.leb (60 + chunk_size_of (typeof l)) n || match l with Efield a f _ => ch_whole ce FP pins lv tc a && Z.leb 49 (ch_off ce (typeof a) f) | _ => false end)%bool = true ->
      Ptrofs.unsigned ofs + size_chunk ch <= co + 48 \/ co + 49 <= Ptrofs.unsigned ofs).
    { intros n E H. destruct (Q n E) as (A & B & Eb). destruct (Hfull Eb) as (Es & _). apply orb_prop in H as [H | H].
      - left. apply Z.leb_le in H. unfold cf_SZ in A. lia.
      - right. destruct l as [ | | | | | | | | | | | a f ty | | ]; try discriminate H. apply andb_prop in H as (W & O). apply Z.leb_le in O.
        inv Hl; [ | match goal with T : typeof a = Tunion _ _ |- _ => rewrite T in O; cbn in O; lia end ].
        match goal with T : typeof a = Tstruct ?id _, C : (genv_cenv ge) ! ?id = Some ?c0, F : field_offset _ _ _ = OK _, V : eval_expr _ _ _ _ a _ |- _ =>
          rename T into Ht; rename C into Hc0; rename F into Hfo; rename V into Hva end.
        cbn [flv] in E. unfold ffield in E. rewrite Ht in E. unfold ch_off in O. rewrite Ht in O.
        destruct (ce ! id) as [c1|] eqn:Ec; [ | lia ]. rewrite (Hce _ _ Ec) in Hc0. injection Hc0 as <-.
        destruct (complete_members ce (co_members c1)) eqn:Hcm; [ | destruct E; discriminate ].
        rewrite (field_offset_stable ce (genv_cenv ge) Hce _ _ Hcm) in Hfo. rewrite Hfo in E, O.
        destruct (fx_flv_copy ce FP pins lv tc a ltac:(rewrite Ht; reflexivity)) as [Ef | Ef].
        { unfold ch_whole in W. rewrite Ef in W. discriminate W. }
        pose proof (cf_x ge FP pins cb co SZ nl HSZ Inv ce Hce lv tc e le' m a _ K P S Hva _ _ eq_refl) as Pa. rewrite Ef in Pa.
        assert (B0 : co <= Ptrofs.unsigned ofs0 /\ Ptrofs.unsigned ofs0 + SZ <= co + SZ /\ 0 <= delta <= SZ).
        { unfold ch_whole in W. destruct (flv ce FP pins lv tc a) as [ | | k | k | ]; try discriminate W; apply Z.eqb_eq in W; subst k; cbn [fpc] in Pa;
            (split; [ | split ]); try (destruct Pa as (_ & Pa1 & Pa2); lia);
            try (destruct Pa as [Pa | (_ & Pa1 & Pa2)]; [ contradiction | lia ]);
            unfold fshift in E; destruct ((0 <=? delta) && (delta <=? SZ)) eqn:Er; try (destruct E; discriminate);
            apply andb_prop in Er as (Er1 & Er2); apply Z.leb_le in Er1, Er2; lia. }
        rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr delta), Ptrofs.unsigned_repr by lia. lia. }
    unfold ch_store in Hh. destruct (flv ce FP pins lv tc l) as [ | | n | n | ] eqn:E.
    - contradiction Hpc.
    - exfalso. exact (Nf Hpc).
    - exact (R n (or_introl eq_refl) Hh).
    - exact (R n (or_intror eq_refl) Hh).
    - discriminate Hs.
  Qed.

  Lemma fl_pair_ok : forall lv e le m a b t1 le1 m1 o1 t2 le2 m2 o2, KEIL m lv e -> fl_pair lv a b = true ->
    exec_stmt function_entry2 ge e le m a t1 le1 m1 o1 -> exec_stmt function_entry2 ge e le1 m1 b t2 le2 m2 o2 -> HK m m2.
  Proof.
    intros lv e le m a b t1 le1 m1 o1 t2 le2 m2 o2 K H D1 D2. destruct a as [ | | t a | | | | | | | | | | | ]; try discriminate H. destruct a as [ | | | | x xt | | | | | | | | | ]; try discriminate H.
    destruct b as [ | l r | | | | | | | | | | | | ]; try discriminate H. destruct l as [ | | | | y yt | | | | | | | | | ]; try discriminate H.
    cbn [fl_pair] in H. repeat (apply andb_prop in H as [H ?]). unfold ch_spc in *. repeat match goal with X : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in X; subst end.
    match goal with X : negb _ = true |- _ => apply negb_true_iff in X; rename X into Nl end. match goal with X : fl_rhs _ _ = true |- _ => rename X into Hr end.
    destruct (type_eq xt tshort) as [-> | ]; [ | discriminate ]. destruct (type_eq yt tshort) as [-> | ]; [ | discriminate ].
    assert (En : e ! FLGID = None) by (destruct (e ! FLGID) as [[b0 ty0]|] eqn:E; [ destruct (proj1 K _ _ _ E) as (Q & _); congruence | reflexivity ]).
    inv D1. inv D2. match goal with X : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv X end.
    repeat match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv X; [ congruence | ] end.
    repeat match goal with A : Genv.find_symbol _ FLGID = Some ?p, B : Genv.find_symbol _ FLGID = Some ?q |- _ => assert (p = q) by congruence; subst; clear B end.
    match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inv X; try discriminate end. match goal with X : access_mode _ = _ |- _ => injection X as <- end.
    match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; try discriminate end. match goal with X : access_mode _ = _ |- _ => injection X as <- end.
    cbn [Mem.loadv Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
    match goal with X : Mem.store _ _ _ _ _ = Some _ |- _ => rename X into St0 end. match goal with X : Mem.load _ _ _ _ = Some _ |- _ => rename X into Ld0 end.
    split. { apply (store_ne _ _ _ _ _ _ St0). intros ->. match goal with X : Genv.find_symbol _ FLGID = Some _ |- _ => destruct (Hgcb _ _ X eq_refl) end. }
    split. 2: { eapply Mem.store_unchanged_on; [ exact St0 | ]. intros i _ (g0 & Ig & Sg). match goal with X : Genv.find_symbol _ FLGID = Some _ |- _ => rewrite <- (Genv.genv_vars_inj ge _ _ X Sg) in Ig end. cbn [GCS In] in Ig. destruct Ig as [E | [E | [E | []]]]; discriminate E. }
    intros bf f S L. match goal with X : Genv.find_symbol _ FLGID = Some _ |- _ => rewrite S in X; injection X as <- end. rewrite L in Ld0. injection Ld0 as <-.
    match goal with X : eval_expr _ _ _ _ r _, C : sem_cast _ _ _ _ = Some _ |- _ => destruct (fl_rhs_ok _ _ _ _ _ _ _ _ _ Hr (PTree.gss _ _ _) X C) as (f' & -> & I) end.
    exists (Int.sign_ext 16 f'). split; [ rewrite (Mem.load_store_same _ _ _ _ _ _ St0); cbn [Val.load_result]; rewrite Int.sign_ext_idem by lia; reflexivity | rewrite bit11; exact I ].
  Qed.

  Definition PsK (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
    forall ce lv tc rc, CEok ce -> KEIL m lv e ->
      SpawnBodies.sw_chk (fp_set ce FP pins lv tc) (fp_storeF ch_spc ce FP pins lv tc) (fp_call ce FP pins tab it lv tc) (fp_ret ce FP pins lv tc rc) s = true ->
      ch_stm ce FP pins lv tc s = true -> fl_stm lv s = true -> KTP m tc le -> St m -> HK m m'.
  Definition PfK (m : mem) (fd : Clight.fundef) (vargs : list val) (t : trace) (m' : mem) (vres : val) : Prop :=
    forall pcs rc, GoodK fd (pcs, rc) -> Forall2 (vokm m) pcs vargs -> St m -> HK m m'.

  Lemma hk_call : forall ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres, CEok ce -> KEIL m lv e ->
    fp_call ce FP pins tab it lv tc optid a al = true -> KTP m tc le -> St m -> classify_fun (typeof a) = fun_case_f targs tres cc ->
    eval_expr ge e le m a vf -> eval_exprlist ge e le m al targs vargs -> Genv.find_funct ge vf = Some fd ->
    type_of_fundef fd = Tfunction targs tres cc -> PfK m fd vargs t m' vres -> HK m m'.
  Proof.
    intros ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres Hce HK0 Hok HP Hs Hcf Hev Hel Hff Hty IH.
    unfold fp_call in Hok. apply andb_prop in Hok as [Hnl Hok].
    destruct (f_call_sig tab it a) as [[pcs rc]|] eqn:Hsig; [ | discriminate Hok ]. apply andb_prop in Hok as [Hal _].
    assert (C : exists se, GoodK fd se /\ ffits se (pcs, rc) = true).
    { unfold f_call_sig in Hsig. destruct (CameraModeBody.direct_fid a) as [fid|] eqn:Ed.
      - destruct (CameraModeBody.direct_fid_inv _ _ Ed) as (targs' & tres' & cc' & ->). apply negb_true_iff in Hnl.
        assert (Hnone : e ! fid = None).
        { destruct (e ! fid) as [[b ty]|] eqn:E; [ | reflexivity ]. destruct (proj1 HK0 _ _ _ E) as (Hm & _). congruence. }
        destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hev Hnone) as (lf & Hsy & ->).
        exists (pcs, rc). split; [ exact (HTab _ _ Hsig lf fd Hsy Hff) | ]. unfold ffits. rewrite fle_l_refl, fle_refl. reflexivity.
      - rewrite Hcf in Hsig. exact (HIt _ _ Hsig vf fd Hff Hty). }
    destruct C as ([pcs' rc'] & Hgood & Hfit). unfold ffits in Hfit. apply andb_prop in Hfit as [Hpl _].
    apply (IH pcs' rc' Hgood); [ | exact Hs ].
    refine (fle_l_forall2 (vokm m) _ _ _ _ Hpl (fargs_sound ge e le m ce FP pins lv tc cb co SZ nl Hce HSZ HP (proj1 HK0) (proj2 HK0) (proj1 (proj1 Hs)) _ _ _ Hel _ Hal)).
    intros c d v H Hv. exact (fle_vok _ _ _ _ _ _ _ H Hv).
  Qed.

  Lemma hk_body : forall f vargs m e le1 m1 t le2 m2 out m3 ce pcs rc, function_entry2 ge f vargs m e le1 m1 ->
    PsK e le1 m1 (fn_body f) t le2 m2 out -> Mem.free_list m2 (blocks_of_env ge e) = Some m3 ->
    CEok ce -> fchkF ch_spc ce FP pins tab it (pcs, rc) f = true -> bodyK ce (pcs, rc) f = true -> Forall2 (vokm m) pcs vargs -> St m -> HK m m3.
  Proof.
    intros f vargs m e le1 m1 t le2 m2 out m3 ce pcs rc Hentry IHb Hfree Hce Hchk Hk Hva (HP & Hnl).
    unfold bodyK in Hk. apply andb_prop in Hk as (Hk & Hf). unfold fchkF in Hchk. set (tc := ftc_of ce FP pins tab it pcs f) in Hchk.
    apply andb_prop in Hchk as [Hchk Hlen]. apply andb_prop in Hchk as [Hsw Hpar]. inv Hentry.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    set (lv := map fst (fn_vars f)) in *. destruct (av_old ge _ _ _ _ _ Hav) as (N1 & P1).
    pose proof (av_blocks ge _ _ _ _ _ (Mem.nextblock m) Hav ltac:(intros x b ty Hx; rewrite PTree.gempty in Hx; discriminate Hx) (Ple_refl _)) as Hblk.
    assert (K1 : KEIL m1 lv e).
    { split.
      - intros x b ty Hx. destruct (Hblk _ _ _ Hx) as (B1 & B2). split; [ | split; [ exact (Ple_trans _ _ _ Hnl B1) | exact B2 ] ].
        destruct (mem_idf x lv) eqn:E; [ reflexivity | exfalso ].
        rewrite (av_unbound ge _ _ _ _ _ Hav x (inl_id_notin _ _ E)) in Hx. rewrite PTree.gempty in Hx. discriminate Hx.
      - intros x Hx. destruct (LocalVarsSurface.alloc_variables_in_bound _ _ _ _ _ _ Hav x (inl_id_In _ _ Hx)) as (b & ty & E). congruence. }
    assert (HP1 : KTP m1 tc le1).
    { intros t0 v Hg. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hg) as [Hu | (i & Hi & Hvi)].
      - apply MtxfBody.create_undef_temps_get in Hu. subst v. apply fvok_undef.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (c & Hc).
        refine (fle_vok _ _ _ _ _ _ _ (fpar_ok_nth _ _ _ _ _ _ Hpar Hi Hc) _).
        exact (fvok_mono _ _ _ _ _ _ _ _ _ _ N1 (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hc Hvi)). }
    assert (Hs1 : St m1).
    { split; [ exact (pins_unch ge FP pins cb co SZ nl HG HPfp HPcb Inv HInv _ _ HP Hnl (av_unchanged_on _ _ _ _ _ _ _ Hav)) | exact (Ple_trans _ _ _ Hnl N1) ]. }
    apply (HK_trans m m1 m3); [ exact (conj (av_unchanged_on _ _ _ _ _ _ _ Hav) (fk_unch (fun _ _ => True) _ _ (av_unchanged_on _ _ _ _ _ _ _ Hav) (fun _ _ _ _ => I))) | ].
    apply (HK_trans m1 m2 m3); [ exact (IHb ce lv tc rc Hce K1 Hsw Hk Hf HP1 Hs1) | ].
    split. 2: { apply (fk_unch (fun b _ => Plt b nl) m2 m3); [ | intros g bf z S; exact (HG _ _ S) ].
      apply (free_list_unchanged_on _ _ _ _ Hfree). intros b lo hi i Hin _ Q. destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He). destruct (Hblk _ _ _ He) as (B1 & _).
      exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q (Ple_trans _ _ _ Hnl B1))). }
    apply (free_list_unchanged_on _ _ _ _ Hfree). intros b lo hi i Hin _ (-> & _).
    destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He). destruct (Hblk _ _ _ He) as (B1 & _).
    exact (Plt_strict _ (Plt_Ple_trans _ _ _ Hcbnl (Ple_trans _ _ _ Hnl B1))).
  Qed.

  Lemma ch_ls_select : forall ce lv tc n sl, ch_ls ce FP pins lv tc sl = true -> ch_stm ce FP pins lv tc (seq_of_labeled_statement (select_switch n sl)) = true.
  Proof.
    intros ce lv tc n sl H.
    assert (Sq : forall l, ch_ls ce FP pins lv tc l = true -> ch_stm ce FP pins lv tc (seq_of_labeled_statement l) = true).
    { induction l as [| o s l IH]; intros Q; [ reflexivity | ]. cbn [ch_ls ch_stm seq_of_labeled_statement] in Q. apply andb_prop in Q as (A & B). exact (andb_true_intro (conj A (IH B))). }
    apply Sq. unfold select_switch.
    assert (D : ch_ls ce FP pins lv tc (select_switch_default sl) = true).
    { induction sl as [| [k|] s l IH]; [ reflexivity | | exact H ]. cbn [ch_ls select_switch_default] in H |- *. apply andb_prop in H as (_ & B). exact (IH B). }
    assert (C : forall l, select_switch_case n sl = Some l -> ch_ls ce FP pins lv tc l = true).
    { clear D. induction sl as [| [k|] s l IH]; intros l0 E; [ discriminate E | | ].
      - cbn [select_switch_case] in E. destruct (zeq k n); [ injection E as <-; exact H | ]. cbn [ch_ls] in H. apply andb_prop in H as (_ & B). exact (IH B _ E).
      - cbn [ch_ls select_switch_case] in H, E. apply andb_prop in H as (_ & B). exact (IH B _ E). }
    destruct (select_switch_case n sl) as [l|]; [ exact (C l eq_refl) | exact D ].
  Qed.

  Lemma fl_ls_select : forall lv n sl, fl_ls lv sl = true -> fl_stm lv (seq_of_labeled_statement (select_switch n sl)) = true.
  Proof.
    intros lv n sl H.
    assert (Sq : forall l, fl_ls lv l = true -> fl_stm lv (seq_of_labeled_statement l) = true).
    { induction l as [| o s l IH]; intros Q; [ reflexivity | ]. cbn [fl_ls fl_stm seq_of_labeled_statement] in Q |- *. apply andb_prop in Q as (A & B). rewrite A, (IH B). apply orb_true_r. }
    apply Sq. unfold select_switch.
    assert (D : fl_ls lv (select_switch_default sl) = true).
    { induction sl as [| [k|] s l IH]; [ reflexivity | | exact H ]. cbn [fl_ls select_switch_default] in H |- *. apply andb_prop in H as (_ & B). exact (IH B). }
    assert (C : forall l, select_switch_case n sl = Some l -> fl_ls lv l = true).
    { clear D. induction sl as [| [k|] s l IH]; intros l0 E; [ discriminate E | | ].
      - cbn [select_switch_case] in E. destruct (zeq k n); [ injection E as <-; exact H | ]. cbn [fl_ls] in H. apply andb_prop in H as (_ & B). exact (IH B _ E).
      - cbn [fl_ls select_switch_case] in H, E. apply andb_prop in H as (_ & B). exact (IH B _ E). }
    destruct (select_switch_case n sl) as [l|]; [ exact (C l eq_refl) | exact D ].
  Qed.

  Lemma hk_mutual :
    (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> PsK e le m s t le' m' out) /\
    (forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> PfK m fd vargs t m' vres).
  Proof.
    assert (Rf : forall m, HK m m) by (intros m0; split; [ apply Mem.unchanged_on_refl | split; [ intros bf f S L; exists f; auto | apply Mem.unchanged_on_refl ] ]).
    apply (exec_stmt_funcall_ind function_entry2 ge PsK PfK); unfold PsK.
    - intros; apply Rf.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hr Hc Ha ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Hf as (Hf & Hg0).
      exact (hk_store ce lv tc e a1 a2 le m _ _ m' _ Hce K P S Ch Hh (proj1 (negb_true_iff _) Hf) (proj1 (negb_true_iff _) Hg0) (exec_Sassign _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hr Hc Ha)).
    - intros; apply Rf.
    - intros e le m optid a al targs tres cc vf vargs fd t m' vres Hcf Hev Hel Hff Hty _ IHf ce lv tc rc Hce K Ch Hh Hf P S.
      exact (hk_call ce lv tc e optid a al le m targs tres cc vf vargs fd t m' vres Hce K Ch P S Hcf Hev Hel Hff Hty IHf).
    - intros e le m optid ef al targs vargs t m' vres _ _ ce lv tc rc _ _ Ch. discriminate Ch.
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out D1 IH1 D2 IH2 ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & C2). apply andb_prop in Hh as (B1 & B2). apply orb_prop in Hf as [Hf | Hf]; [ exact (fl_pair_ok lv e le m s1 s2 _ _ _ _ _ _ _ _ K Hf D1 D2) | ]. apply andb_prop in Hf as (F1 & F2). destruct (stm_old _ _ _ _ _ _ _ _ D1 ce lv tc rc Hce K C1 P S) as (K1 & S1 & P1).
      exact (HK_trans _ _ _ (IH1 ce lv tc rc Hce K C1 B1 F1 P S) (IH2 ce lv tc rc Hce K1 C2 B2 F2 P1 S1)).
    - intros e le m s1 s2 t1 le1 m1 out D1 IH1 No ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & _). apply andb_prop in Hh as (B1 & _). apply orb_prop in Hf as [Hf | Hf]; [ destruct s1; try discriminate Hf; inv D1; congruence | ]. apply andb_prop in Hf as (F1 & _). exact (IH1 ce lv tc rc Hce K C1 B1 F1 P S).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ D IH ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & C2). apply andb_prop in Hh as (B1 & B2). apply andb_prop in Hf as (F1 & F2). apply (IH ce lv tc rc Hce K); [ destruct b; assumption | destruct b; assumption | destruct b; assumption | exact P | exact S ].
    - intros; apply Rf.
    - intros; apply Rf.
    - intros; apply Rf.
    - intros; apply Rf.
    - intros e le m s1 s2 t le' m' out' out D IH _ ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & _). apply andb_prop in Hh as (B1 & _). apply andb_prop in Hf as (F1 & _). exact (IH ce lv tc rc Hce K C1 B1 F1 P S).
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out D1 IH1 _ D2 IH2 _ ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & C2). apply andb_prop in Hh as (B1 & B2). apply andb_prop in Hf as (F1 & F2). destruct (stm_old _ _ _ _ _ _ _ _ D1 ce lv tc rc Hce K C1 P S) as (K1 & S1 & P1).
      exact (HK_trans _ _ _ (IH1 ce lv tc rc Hce K C1 B1 F1 P S) (IH2 ce lv tc rc Hce K1 C2 B2 F2 P1 S1)).
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out D1 IH1 _ D2 IH2 D3 IH3 ce lv tc rc Hce K Ch Hh Hf P S.
      pose proof Ch as Ch'. pose proof Hh as Hh'. pose proof Hf as Hf'. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      apply andb_prop in Ch as (C1 & C2). apply andb_prop in Hh as (B1 & B2). apply andb_prop in Hf as (F1 & F2). destruct (stm_old _ _ _ _ _ _ _ _ D1 ce lv tc rc Hce K C1 P S) as (K1 & S1 & P1).
      destruct (stm_old _ _ _ _ _ _ _ _ D2 ce lv tc rc Hce K1 C2 P1 S1) as (K2 & S2 & P2).
      exact (HK_trans _ _ _ (IH1 ce lv tc rc Hce K C1 B1 F1 P S) (HK_trans _ _ _ (IH2 ce lv tc rc Hce K1 C2 B2 F2 P1 S1) (IH3 ce lv tc rc Hce K2 Ch' Hh' Hf' P2 S2))).
    - intros e le m a t v n sl le1 m1 out _ _ D IH ce lv tc rc Hce K Ch Hh Hf P S. cbn [SpawnBodies.sw_chk ch_stm fl_stm] in Ch, Hh, Hf.
      exact (IH ce lv tc rc Hce K (SpawnBodies.sw_chk_select _ _ _ _ _ _ Ch) (ch_ls_select ce lv tc n sl Hh) (fl_ls_select lv n sl Hf) P S).
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hentry D IHb Hor Hfree pcs rc Hg Hva Hs.
      destruct Hg as [(f' & ce & Ef & Hce & Hchk & Hk) | Hlf].
      + injection Ef as <-. exact (hk_body f vargs m e le1 m1 t le2 m2 out m3 ce pcs rc Hentry IHb Hfree Hce Hchk Hk Hva Hs).
      + exact (HLeafK _ _ _ Hlf _ _ _ _ _ ltac:(eapply eval_funcall_internal; eassumption) Hva Hs).
    - intros m ef targs tres cc vargs t vres m' Hext pcs rc Hg Hva Hs. destruct Hg as [(f' & ce & Ef & _) | Hlf]; [ discriminate Ef | ].
      exact (HLeafK _ _ _ Hlf _ _ _ _ _ ltac:(eapply eval_funcall_external; exact Hext) Hva Hs).
  Qed.
  Theorem hk_spec : forall fd pcs rc, GoodK fd (pcs, rc) -> forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (vokm m) pcs vargs -> St m -> FR m m' /\ St m' /\ vokm m' rc vres /\ HK m m'.
  Proof.
    intros fd pcs rc Hg m vargs t m' vres X Hva Hs.
    destruct (sf_good_spec ge FP pins cb co SZ nl HSZ HG HPfp HPcb XP Inv HInv ch_spc Hspc HInvS tab it Leaf HLeaf tabG itG fd (pcs, rc) (goodK _ _ Hg) m vargs t m' vres X Hva Hs) as (A & B & C).
    exact (conj A (conj B (conj C (proj2 hk_mutual _ _ _ _ _ _ X pcs rc Hg Hva Hs)))).
  Qed.
End BYTE.

(* ---- 2. on the link ---- *)
Lemma ch_ent_inv : forall tab fid i s, ch_ent tab (fid, i, s) = true -> exists p f, nth_error lprogs i = Some p /\
  (prog_defmap p) ! fid = Some (Gfun (Internal f)) /\ fchkF ch_spc (prog_comp_env p) ch_FP ch_pins tab ch_it s f = true /\ bodyK ch_FP ch_pins tab ch_it (prog_comp_env p) s f = true.
Proof.
  intros tab fid i s H. unfold ch_ent in H. destruct (nth_error lprogs i) as [p|]; [ | discriminate H ].
  destruct ((prog_defmap p) ! fid) as [[[f|ef]|v]|] eqn:Edm; try discriminate H. apply andb_prop in H as (A & B).
  exists p, f. unfold ch_body in B. unfold bodyK. auto.
Qed.
Lemma ch_tab_find : forall fid s, ft_find fid ch_tab = Some s -> (exists i, In (fid, i, s) ch_walk) \/ ft_find fid ch_leaf = Some s.
Proof.
  unfold ch_tab, ch_tabof. generalize ch_walk, ch_leaf. intros w l fid s H.
  destruct (ft_find_app _ _ _ _ H) as [Hw | Hl]; [ left; exact (ft_find_walk _ _ _ Hw) | right; exact Hl ].
Qed.
Definition ch_XP : list ident := FLGID :: cf_XP.
Lemma ch_flg_chk : (mem_idf FLGID ch_FP = false /\ forallb (fun g => negb (mem_idf g ch_FP)) GCS = true) /\ mem_idf FLGID (map fst ch_pins) = false /\ mem_idf FLGID cf_XP = false /\ mem_idf FLGID LsContract.ls_ids = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma ch_gcs_pin : forall g, In g GCS -> exists c, pin_of g ch_pins = Some c.
Proof. intros g [<- | [<- | [<- | []]]]; eexists; vm_compute; reflexivity. Qed.
Lemma ch_aud_in : forallb (fun g => mem_idf g ch_FP || mem_idf g cf_XP) AudioWire.cam_aud_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ch_ls_off : forallb (fun g => negb (mem_idf g ch_FP) && negb (mem_idf g (map fst ch_pins))) LsContract.ls_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ch_pins_chk : forallb (fun x => negb (mem_idf x ch_FP) && negb (mem_idf x cf_XP)) (map fst ch_pins) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ch_cells_chk : forallb (fun x => negb (mem_idf x ch_FP) && negb (mem_idf x ch_XP) && negb (mem_idf x (map fst ch_pins))) ch_cells = true.
Proof. vm_compute. reflexivity. Qed.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
Local Open Scope Z_scope.

Section CH.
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

  Lemma ch_pin_off : forall x c, pin_of x ch_pins = Some c -> mem_idf x ch_FP = false /\ mem_idf x cf_XP = false.
  Proof.
    intros x c H. pose proof (proj1 (forallb_forall _ _) ch_pins_chk x (pin_of_in _ _ _ H)) as E. cbv beta in E.
    apply andb_prop in E as (A & B). apply negb_true_iff in A, B. auto.
  Qed.
  Lemma ch_HInv : forall SZ0 pins0, (pins0 = [] \/ pins0 = ch_pins) -> forall m m', Ple nl (Mem.nextblock m) ->
    Mem.unchanged_on (fun b z => ~ (FB0 ge ch_FP b \/ Ple nl b \/ (b = cb /\ co <= z < co + SZ0)) /\
                                  ~ (exists x c, pin_of x pins0 = Some c /\ Genv.find_symbol ge x = Some b /\ 0 <= z < 4))
      m m' -> AI m -> AI m'.
  Proof.
    intros SZ0 pins0 Hp0 m m' Hnl U. apply AudioInv.AudioInv_unch. intros b ch z (g & Hg & Hs).
    pose proof (proj1 (forallb_forall _ _) ch_ls_off g Hg) as N. cbv beta in N. apply andb_prop in N as (N1 & N2). apply negb_true_iff in N1, N2.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (HG _ _ Hs) Hnl) | ]. intros i _. split.
    - intros [(g' & Hg' & Hs') | [Hl | (E & _)]].
      + rewrite (Genv.genv_vars_inj ge _ _ Hs' Hs) in Hg'. congruence.
      + exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Hs) Hl)).
      + exact (Hgcb _ _ Hs E).
    - intros (x & c & Hp & Hs' & _). rewrite (Genv.genv_vars_inj ge _ _ Hs' Hs) in Hp.
      destruct Hp0 as [-> | ->]; [ discriminate Hp | ]. rewrite (In_mem_idf _ _ (pin_of_in _ _ _ Hp)) in N2. discriminate N2.
  Qed.

  (* the leaves, at a Camera of 48 bytes and no pin *)
  Section L48.
    Lemma P0fp : forall x c, pin_of x [] = Some c -> mem_idf x ch_FP = false. Proof. intros x c H. discriminate H. Qed.
    Lemma P0cb : forall x c b, pin_of x [] = Some c -> Genv.find_symbol ge x = Some b -> b <> cb. Proof. intros x c b H. discriminate H. Qed.
    Lemma HSZ48 : 0 <= co /\ co + 48 <= Ptrofs.max_unsigned. Proof. unfold cf_SZ in HSZ. lia. Qed.
    Notation fspecC := (fspec ge ch_FP [] cb co 48 nl cf_XP AI).
    Let shadow := shadow_leaf ge ch_FP [] cb co 48 nl HSZ48 HG P0fp P0cb cf_XP AI (ch_HInv 48 [] (or_introl eq_refl)) Hcbnl.
    Lemma aud_leaf : forall g b fd pcs,
        AudioWire.afi lp AudioWire.cam_aud_ids g ->
        Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
        fspecC fd (pcs, fA).
    Proof.
      intros g b fd pcs Ha Hs Hff m vargs t m' vres Hevf _ ((HPv & HI) & Hnl).
      rewrite Genv.find_funct_find_funct_ptr in Hff.
      destruct (Ha b fd Hs Hff m vargs t m' vres Hevf HI) as ((U & N & P & F) & HI').
      assert (Hk : forall b0, LsContract.gblk ge AudioWire.cam_aud_ids b0 -> FB0 ge ch_FP b0 \/ FB0 ge cf_XP b0).
      { intros b0 (g0 & Hg0 & Hs0).
        pose proof (proj1 (forallb_forall _ _) ch_aud_in g0 Hg0) as E. cbv beta in E.
        apply orb_true_iff in E as [E | E]; [ left | right ]; exists g0; split; assumption. }
      assert (Hpin : forall b0 z, PCell ge [] b0 z -> ~ LsContract.gblk ge AudioWire.cam_aud_ids b0).
      { intros b0 z (x & c & Hp & _) _. discriminate Hp. }
      split; [ split | split; [ split; [ split | ] | intros bb oo _; exact I ] ].
      - split; [ exact N | split ].
        + intros b0 o k p Hv. symmetry. exact (P b0 o k p Hv).
        + exact F.
      - eapply Mem.unchanged_on_implies; [ exact U | ].
        intros b0 z (N0 & _ & N2) _. unfold CapAudio.ak. intros Hb.
        destruct (Hk _ Hb) as [H0 | H0]; [ apply N0; left; exact H0 | exact (N2 H0) ].
      - refine (pinsV_unch ge ch_FP [] cb co 48 nl HG m m' HPv Hnl _).
        eapply Mem.unchanged_on_implies; [ exact U | ].
        intros b0 z Hc _. unfold CapAudio.ak. exact (Hpin _ _ Hc).
      - exact HI'.
      - exact (Ple_trans _ _ _ Hnl N).
    Qed.

    Ltac aud_case E fid Hf Hs Hff lem :=
      apply Pos.eqb_eq in E; subst fid; cbv beta iota in Hf; injection Hf as <-;
      eapply aud_leaf; [ apply lem; assumption | exact Hs | exact Hff ].

    Lemma lf48 : forall fid b fd s, ft_find fid cf_leaf = Some s -> (fid <> $"set_mario_npc_dialog" /\ fid <> $"save_file_do_save") ->
      Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fspecC fd s.
    Proof.
      intros fid b fd s Hf Hnpc Hs Hff.
      unfold ft_find, cf_leaf in Hf. cbn [find fst] in Hf.
      destruct (Pos.eqb $"sqrtf" fid) eqn:E1.
      { apply Pos.eqb_eq in E1. subst fid. cbv beta iota in Hf; injection Hf as <-.
        intros m vargs t m' vres Hevf _ Hst.
        pose proof (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hevf) as ->.
        split; [ apply FR_refl | split; [ exact Hst | intros bb oo _; exact I ] ]. }
      destruct (Pos.eqb $"load_sequence" fid) eqn:E2.
      { aud_case E2 fid Hf Hs Hff AudioWire.cai_ls. }
      destruct (Pos.eqb $"seq_player_fade_to_zero_volume" fid) eqn:Ea1.
      { aud_case Ea1 fid Hf Hs Hff AudioWire.cai_fade_to_zero. }
      destruct (Pos.eqb $"func_8031D690" fid) eqn:Ea2.
      { aud_case Ea2 fid Hf Hs Hff AudioWire.cai_8031D690. }
      destruct (Pos.eqb $"seq_player_play_sequence" fid) eqn:Ea3.
      { aud_case Ea3 fid Hf Hs Hff AudioWire.cai_play_seq. }
      destruct (Pos.eqb $"seq_player_fade_to_target_volume" fid) eqn:Ea4.
      { aud_case Ea4 fid Hf Hs Hff AudioWire.cai_fade_to_target. }
      destruct (Pos.eqb $"seq_player_fade_to_normal_volume" fid) eqn:Ea5.
      { aud_case Ea5 fid Hf Hs Hff AudioWire.cai_fade_to_normal. }
      destruct (Pos.eqb $"seq_player_fade_to_percentage_of_volume" fid) eqn:Ea6.
      { aud_case Ea6 fid Hf Hs Hff AudioWire.cai_fade_to_pct. }
      destruct (Pos.eqb $"begin_background_music_fade" fid) eqn:Ea7.
      { aud_case Ea7 fid Hf Hs Hff AudioWire.cai_bbmf. }
      destruct (Pos.eqb $"save_file_do_save" fid) eqn:E3.
      { apply Pos.eqb_eq in E3. exfalso. exact (proj2 Hnpc (eq_sym E3)). }
      destruct (Pos.eqb $"set_mario_npc_dialog" fid) eqn:E4.
      { apply Pos.eqb_eq in E4. exfalso. exact (proj1 Hnpc (eq_sym E4)). }
      destruct (Pos.eqb $"vec3f_copy" fid) eqn:E5.
      { apply Pos.eqb_eq in E5. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_copy" math_util.f_vec3f_copy b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_copy _ _ 12 (ptr_temps math_util.f_vec3f_copy) _ _
                  (match fn_body math_util.f_vec3f_copy with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3f_set" fid) eqn:E6.
      { apply Pos.eqb_eq in E6. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_set" math_util.f_vec3f_set b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_set _ _ 12 (ptr_temps math_util.f_vec3f_set) _ _
                  (match fn_body math_util.f_vec3f_set with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3f_add" fid) eqn:E7.
      { apply Pos.eqb_eq in E7. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_add" math_util.f_vec3f_add b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_add _ _ 12 (ptr_temps math_util.f_vec3f_add) _ _
                  (match fn_body math_util.f_vec3f_add with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3s_copy" fid) eqn:E8.
      { apply Pos.eqb_eq in E8. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3s_copy" math_util.f_vec3s_copy b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3s_copy _ _ 6 (ptr_temps math_util.f_vec3s_copy) _ _
                  (match fn_body math_util.f_vec3s_copy with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3s_set" fid) eqn:E9.
      { apply Pos.eqb_eq in E9. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3s_set" math_util.f_vec3s_set b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3s_set _ _ 6 (ptr_temps math_util.f_vec3s_set) _ _
                  (match fn_body math_util.f_vec3s_set with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      cbv beta iota in Hf; discriminate Hf.
    Qed.
  End L48.

  Definition chLeaf (fd : Clight.fundef) (s : fsig) : Prop :=
    exists fid b, ft_find fid ch_leaf = Some s /\ Genv.find_symbol ge fid = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.
  (* a leaf's entry is cf_leaf's, but for the first argument's 72 bytes *)
  Definition to72 (pcs : list fcls) : list fcls := match pcs with fFC _ :: r => fFC 72 :: r | _ => pcs end.
  Definition lf_shape (pcs : list fcls) : bool :=
    forallb (fun c => match c with fA => true | _ => false end) (match pcs with fFC k :: r => if Z.leb k 12 then r else pcs | _ => pcs end).
  Lemma lf_shapes : forallb (fun e => lf_shape (fst (snd e))) cf_leaf = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma ch_leaf_inv : forall fid s, ft_find fid ch_leaf = Some s -> (fid <> $"set_mario_npc_dialog" /\ fid <> $"save_file_do_save") /\
    exists pcs rc, ft_find fid cf_leaf = Some (pcs, rc) /\ s = (to72 pcs, rc) /\ lf_shape pcs = true.
  Proof.
    intros fid s. unfold ch_leaf. generalize lf_shapes. generalize cf_leaf. unfold ft_find. intros l. induction l as [| [g [pcs rc]] l IH]; intros Sh H; [ discriminate H | ].
    cbn [forallb fst snd] in Sh. apply andb_prop in Sh as (S1 & Sh). cbn [filter fst] in H. cbn [find fst].
    destruct (Pos.eqb_spec g ($"set_mario_npc_dialog")) as [E | E]; [ | destruct (Pos.eqb_spec g ($"save_file_do_save")) as [E2 | E2] ]; cbn [negb andb] in H.
    1, 2: destruct (IH Sh H) as (N & X); split; [ exact N | ]; destruct (Pos.eqb_spec g fid) as [Eg | Eg]; [ destruct N; congruence | exact X ].
    cbn [map find fst] in H. destruct (Pos.eqb_spec g fid) as [Eg | Eg]; [ | exact (IH Sh H) ].
    subst g. split; [ exact (conj E E2) | ]. injection H as <-. exists pcs, rc. auto.
  Qed.
  Lemma arg48 : forall m pcs vs, lf_shape pcs = true -> Forall2 (vokm ge ch_FP cb co cf_SZ nl m) (to72 pcs) vs -> Forall2 (vokm ge ch_FP cb co 48 nl m) pcs vs.
  Proof.
    intros m pcs vs Sh H.
    assert (A : forall l v, forallb (fun c => match c with fA => true | _ => false end) l = true -> Forall2 (vokm ge ch_FP cb co cf_SZ nl m) l v -> Forall2 (vokm ge ch_FP cb co 48 nl m) l v).
    { intros l v F X. induction X as [| c w l v X0 X IH]; [ constructor | ]. cbn [forallb] in F. apply andb_prop in F as (F1 & F2).
      constructor; [ destruct c; try discriminate F1; intros b o _; exact I | exact (IH F2) ]. }
    destruct pcs as [| c r]; [ inversion H; constructor | ].
    destruct c as [ | | n | k | ]; try (exact (A _ _ Sh H)). cbn [to72] in H. unfold lf_shape in Sh.
    destruct (Z.leb k 12) eqn:Ek; [ | discriminate Sh ]. apply Z.leb_le in Ek. inversion H as [| c0 v0 l0 vs0 X0 X]; subst. constructor; [ | exact (A _ _ Sh X) ].
    intros b o E. destruct (X0 b o E) as [F | (E1 & R1 & R2)]; [ left; exact F | right ]. unfold cf_SZ in R2. split; [ exact E1 | lia ].
  Qed.
  Lemma v108 : forall m c v, vokm ge ch_FP cb co 48 nl m c v -> vokm ge ch_FP cb co cf_SZ nl m c v.
  Proof. intros m c v H b o E. pose proof (H b o E) as X. unfold cf_SZ. destruct c; cbn [fpc] in *; intuition lia. Qed.
  Lemma lf_both : forall fd pcs rc, chLeaf fd (pcs, rc) -> forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (vokm ge ch_FP cb co cf_SZ nl m) pcs vargs -> St ge ch_FP ch_pins cb co cf_SZ nl AI m ->
    (FR ge ch_FP ch_pins cb co cf_SZ nl cf_XP m m' /\ St ge ch_FP ch_pins cb co cf_SZ nl AI m' /\ vokm ge ch_FP cb co cf_SZ nl m' rc vres) /\ HB cb co m m' /\ GK ge m m'.
  Proof.
    intros fd pcs rc (fid & b & Hf & Hs & Hff) m vargs t m' vres X Hva ((HP & HI) & Hnl).
    destruct (ch_leaf_inv _ _ Hf) as (Nn & p0 & r0 & Hf0 & E & Sh). injection E as -> ->.
    assert (S0 : St ge ch_FP [] cb co 48 nl AI m) by (split; [ split; [ intros x c b0 Q; discriminate Q | exact HI ] | exact Hnl ]).
    destruct (lf48 fid b fd (p0, r0) Hf0 Nn Hs Hff m vargs t m' vres X (arg48 m p0 vargs Sh Hva) S0) as ((PKm & U) & ((_ & HI') & Hnl') & Hr).
    assert (Q0 : forall b0 z, ~ PCell ge [] b0 z) by (intros b0 z (x & c & Q & _); discriminate Q).
    split; [ split; [ split; [ exact PKm | ] | split; [ split; [ split; [ | exact HI' ] | exact Hnl' ] | exact (v108 _ _ _ Hr) ] ] | ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b0 z (N0 & _ & N2) _. split; [ | exact (conj (Q0 b0 z) N2) ].
      intros [A | [A | (A & B)]]; apply N0; [ left; exact A | right; left; exact A | right; right ]. unfold cf_SZ. split; [ exact A | lia ].
    - refine (pinsV_unch ge ch_FP ch_pins cb co cf_SZ nl HG m m' HP Hnl _). eapply Mem.unchanged_on_implies; [ exact U | ].
      intros b0 z (x & c & Hp & Hsx & _) _. destruct (ch_pin_off _ _ Hp) as (O1 & O2). split; [ | split; [ exact (Q0 b0 z) | ] ].
      + intros [(g & Hg & Hsg) | [Hl | (Eb & _)]].
        * rewrite (Genv.genv_vars_inj ge _ _ Hsg Hsx) in Hg. congruence.
        * exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Hsx) Hl)).
        * exact (Hgcb _ _ Hsx Eb).
      + intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg Hsx) in Hg. congruence.
    - split; [ | eapply Mem.unchanged_on_implies; [ exact U | ]; intros b0 z (g0 & Ig & Hsx) _; destruct (ch_gcs_pin g0 Ig) as (c0 & Hp0); destruct (ch_pin_off g0 c0 Hp0) as (O1 & O2); split; [ | split; [ exact (Q0 _ _) | ] ] ].
      { eapply Mem.unchanged_on_implies; [ exact U | ]. intros b0 z (-> & ->) _. split; [ | split; [ exact (Q0 _ _) | ] ].
      + intros [(g & _ & Hsg) | [Hl | (_ & L)]]; [ exact (Hgcb _ _ Hsg eq_refl) | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Hcbnl Hl)) | lia ].
      + intros (g & _ & Hsg). exact (Hgcb _ _ Hsg eq_refl). }
      + intros [(g & Hg & Hsg) | [Hl | (Eb & _)]].
        * rewrite (Genv.genv_vars_inj ge _ _ Hsg Hsx) in Hg. congruence.
        * exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Hsx) Hl)).
        * exact (Hgcb _ _ Hsx Eb).
      + intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg Hsx) in Hg. congruence.
  Qed.

  Lemma ch_spc_ok : forall x, ch_spc x = true -> mem_idf x ch_XP = true /\ mem_idf x (map fst ch_pins) = false.
  Proof. intros x E. apply Pos.eqb_eq in E. subst x. exact (conj eq_refl (proj1 (proj2 ch_flg_chk))). Qed.
  Lemma ch_HInvS : forall x b, ch_spc x = true -> Genv.find_symbol ge x = Some b -> forall ch m z v m', Mem.store ch m b z v = Some m' -> AI m -> AI m'.
  Proof.
    intros x b E S ch m z v m' St0. apply Pos.eqb_eq in E. subst x. apply AudioInv.AudioInv_unch. intros b' ch' z' (g & Hg & Hs).
    apply (Mem.load_store_other _ _ _ _ _ _ St0). left. intros ->. rewrite (Genv.genv_vars_inj ge _ _ Hs S) in Hg.
    pose proof (proj2 (proj2 (proj2 ch_flg_chk))) as N. rewrite (In_mem_idf _ _ Hg) in N. discriminate N.
  Qed.
  Lemma fr_mono : forall XP XP' m m', (forall x, mem_idf x XP = true -> mem_idf x XP' = true) ->
    FR ge ch_FP ch_pins cb co cf_SZ nl XP m m' -> FR ge ch_FP ch_pins cb co cf_SZ nl XP' m m'.
  Proof.
    intros XP XP' m m' H (P & U). split; [ exact P | ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (A & B & C) _. split; [ exact A | split; [ exact B | ] ].
    intros (g & Hg & S). apply C. exists g. auto.
  Qed.
  Lemma lf_FK : forall m m', FR ge ch_FP ch_pins cb co cf_SZ nl cf_XP m m' -> GK ge m m' -> FK ge m m'.
  Proof. intros m m' F Gk. exact (conj (fk_fr ge ch_FP ch_pins cb co nl HG Hgcb ch_XP ch_spc_ok (proj1 ch_flg_chk) cf_XP m m' (proj1 (proj2 (proj2 ch_flg_chk))) F) Gk). Qed.

  Notation GoodC := (GoodK ge ch_FP ch_pins ch_tab ch_it chLeaf).
  Lemma ch_tab_good : forall fid s, ft_find fid ch_tab = Some s -> forall b fd, Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> GoodC fd s.
  Proof.
    intros fid s Hf b fd Hs Hff. destruct (ch_tab_find _ _ Hf) as [(i & Hin) | Hl]; [ | right; exists fid, b; auto ].
    destruct (ch_ent_inv _ _ _ _ (proj1 (forallb_forall _ _) (proj1 ch_walk_ok) _ Hin)) as (p & f & Hn & Edm & Hc & Hb).
    left. exists f, (prog_comp_env p). split; [ | split; [ | exact (conj Hc Hb) ] ].
    - destruct (linkorder_resolves_funct lp _ _ _ (cfLO lp H12 i p Hn) Edm) as (b' & Hs' & Hff'). unfold lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-.
      rewrite Hff' in Hff. injection Hff as <-. reflexivity.
    - intros id c Hc'. exact (linkorder_comp_env_extends lp p id c (cfLO lp H12 i p Hn) Hc').
  Qed.
  Lemma ch_it_good : forall ty s, fit_find ty ch_it = Some s -> forall vf fd, Genv.find_funct ge vf = Some fd -> type_of_fundef fd = ty ->
    exists se, GoodC fd se /\ ffits se s = true.
  Proof.
    intros ty s Hf vf fd Hff Hty. destruct (Genv.find_funct_inv _ _ Hff) as (b & ->).
    pose proof Hff as Hfp. rewrite Genv.find_funct_find_funct_ptr in Hfp. unfold fit_find, ch_it in Hf. cbn [find fst] in Hf.
    destruct (type_eq CameraModeBody.trans_ty ty) as [<- | N]; cbv beta iota delta [proj_sumbool] in Hf; [ | discriminate Hf ].
    injection Hf as <-. destruct (CameraModeBody.trans_fd_ids lp H12 b fd Hfp Hty) as (id & Hid & Hdm).
    destruct (proj1 (Genv.find_def_symbol _ _ _) Hdm) as (b' & Hs' & Hd').
    pose proof (proj1 (forallb_forall _ _) ch_trans_fit id (MtxfBody.mem_id_In _ _ Hid)) as Hfit. cbv beta in Hfit.
    destruct (ft_find id ch_tab) as [se|] eqn:Ese; [ | discriminate Hfit ]. exists se. split; [ | exact Hfit ].
    apply (ch_tab_good id se Ese b' fd Hs'). rewrite Genv.find_funct_find_funct_ptr. apply Genv.find_funct_ptr_iff. exact Hd'.
  Qed.

  (* THE RESULT *)
  Theorem ch_spec : forall fid pcs rc, ft_find fid ch_tab = Some (pcs, rc) -> forall b fd, Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (vokm ge ch_FP cb co cf_SZ nl m) pcs vargs -> St ge ch_FP ch_pins cb co cf_SZ nl AI m ->
    FR ge ch_FP ch_pins cb co cf_SZ nl ch_XP m m' /\ St ge ch_FP ch_pins cb co cf_SZ nl AI m' /\ vokm ge ch_FP cb co cf_SZ nl m' rc vres /\ HK ge cb co m m'.
  Proof.
    intros fid pcs rc Hf b fd Hs Hff m vargs t m' vres X.
    refine (hk_spec ge ch_FP ch_pins cb co nl HSZ HG Hgcb Hcbnl (fun x c H => proj1 (ch_pin_off x c H)) ch_XP AI (ch_HInv cf_SZ ch_pins (or_intror eq_refl))
      ch_tab ch_it chLeaf ch_spc_ok ch_HInvS (proj1 ch_flg_chk) _ _ ch_tab_good ch_it_good fd pcs rc (ch_tab_good fid _ Hf b fd Hs Hff) m vargs t m' vres X).
    - intros fd0 [p r] L m0 va t0 m0' vr X0 A S. destruct (proj1 (lf_both fd0 p r L m0 va t0 m0' vr X0 A S)) as (F & R). split; [ | exact R ].
      apply (fr_mono cf_XP); [ | exact F ]. intros x H. unfold ch_XP. cbn [mem_idf existsb]. unfold mem_idf in H. rewrite H. apply orb_true_r.
    - intros fd0 p r L m0 va t0 m0' vr X0 A S. destruct (lf_both fd0 p r L m0 va t0 m0' vr X0 A S) as ((F & _) & B & Gk). exact (conj B (lf_FK _ _ F Gk)).
  Qed.
  (* what clause H reads *)
  Lemma ch_cell_same : forall m m', FR ge ch_FP ch_pins cb co cf_SZ nl ch_XP m m' -> Ple nl (Mem.nextblock m) ->
    forall id b, In id ch_cells -> Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros m m' (_ & U) Hnl id b I S ch z. pose proof (proj1 (forallb_forall _ _) ch_cells_chk id I) as E. cbv beta in E.
    apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2). apply negb_true_iff in E1, E2, E3.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (HG _ _ S) Hnl) | ]. intros i _. split; [ | split ].
    - intros [(g & Hg & Hsg) | [Hl | (Eb & _)]].
      + rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. congruence.
      + exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ S) Hl)).
      + exact (Hgcb _ _ S Eb).
    - intros (x & c & Hp & Hsx & _). rewrite (Genv.genv_vars_inj ge _ _ Hsx S) in Hp. rewrite (In_mem_idf _ _ (pin_of_in _ _ _ Hp)) in E3. discriminate E3.
    - intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. congruence.
  Qed.
  Lemma gc_same : forall m m', FK ge m m' -> Ple nl (Mem.nextblock m) -> forall g b, In g GCS -> Genv.find_symbol ge g = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
  Proof. intros m m' (_ & U) Hnl g b I S ch z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (HG _ _ S) Hnl) | intros; exact (ex_intro _ g (conj I S)) ]. Qed.
  Lemma ch_cut_same : forall m m', HB cb co m m' -> Ple nl (Mem.nextblock m) -> Mem.load Mint8unsigned m' cb (co + 48) = Mem.load Mint8unsigned m cb (co + 48).
  Proof.
    intros m m' U Hnl. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ Hcbnl Hnl) | ].
    intros i Hi. cbn [size_chunk] in Hi. split; [ reflexivity | lia ].
  Qed.
End CH.
