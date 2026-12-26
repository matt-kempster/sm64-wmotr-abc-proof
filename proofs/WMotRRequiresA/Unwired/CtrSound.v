(* ===================================================================== *)
(* CtrSound (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): SOUNDNESS of     *)
(* CtrFoot's check.                                                         *)
(*   shd_body   the vec3 leaves (their destination is spilled to a local)   *)
(*   leaf_all   every leaf of CtrFoot.lfs                                   *)
(*   foot_body  a body passing foot_ok leaves gSurfacesAllocated's block    *)
(*              alone, for every load-closed S that holds the gs globals    *)
(*              and does not hold that block                                *)
(*   ctr_all    so does every function of CtrFoot.ctr_tab, as linked.       *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions surface_load surface_collision math_util audio_external.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint RealFrameLinked AGates CensusV2 SpawnInit
  LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface FpuFloor SaveDoSaveBody MathGeomBodies.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjFrame ObjTable SpawnNv ObjKit.
From SM64.Proofs.WMotRRequiresA Require Import NvTab.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.SurfXf Unwired.SurfVerts Unwired.CtrFoot Unwired.CtrWalk.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------------------------------------------------------------------- *)
(* 1. The vec3 leaves.                                                      *)
(* ---------------------------------------------------------------------- *)
Definition shd_rest (tl : list ident) (d : ident) (r : statement) : bool :=
  sw_chk (fun id a => negb (mem_id id tl) || match a with Evar x (Tpointer _ _) => Pos.eqb x d | _ => false end)
         (fun l _ => MtxfBody.is_byval (typeof l) && SpawnNv.np_ch (typeof l) && tg (a_s tl) l)
         (fun _ _ _ => false) (fun _ => true) r.
Definition shd (tl : list ident) (d : ident) (f : Clight.function) : Prop :=
  exists T ps r, fn_vars f = [(d, tptr T)] /\ fn_params f = (d, tptr T) :: ps
    /\ fn_body f = Ssequence (Sassign (Evar d (tptr T)) (Etempvar d (tptr T))) r
    /\ forallb (fun x : ident * type => negb (mem_id (fst x) tl)) (fn_params f) = true
    /\ mem_id d (map fst ps) = false /\ shd_rest tl d r = true.

Section SHD.
  Variables (ge : genv) (bsa : block).
  Hypothesis Ssa : Genv.find_symbol ge SA = Some bsa.
  Notation U := (fr (fun b _ => b <> bsa)).
  Notation Tv := (safev (fun b => b <> bsa)).
  Notation NIb := (SpawnNv.NI (fun b => b <> bsa)).

  Lemma nil_flags : forall tl (ps : list (ident * type)), forallb (fun x => negb (mem_id (fst x) tl)) ps = true ->
    forallb (fun x : ident * type * bool => negb (mem_id (fst (fst x)) tl) || snd x) (combine ps (repeat false (List.length ps))) = true.
  Proof.
    intros tl ps. induction ps as [| p ps IH]; intros H; [ reflexivity | ]. cbn in H |- *.
    apply andb_prop in H as [H1 H2]. rewrite H1. exact (IH H2).
  Qed.

  Theorem shd_body : forall tl d f, shd tl d f -> aU ge bsa [true] (Internal f).
  Proof.
    intros tl d f (T & ps & r & Hv & Hp & Hb & Hn & Hd & Hr) m vargs t m' vres Hev V Ha.
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => rename Hav into HA end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
    match goal with Hx : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hx into HB end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx into HX end.
    match type of HX with exec_stmt _ _ _ ?LE _ _ _ ?LE2 ?M2 _ => rename LE into le; rename M2 into m3 end.
    pose proof (env_ne _ _ _ _ _ _ HA V) as He. pose proof (av_U _ bsa _ _ _ _ _ HA) as U1.
    assert (HP1 : aP bsa tl le).
    { refine (a_bind bsa tl _ _ _ _ _ (nil_flags tl _ Hn) _ _ HB _).
      - rewrite repeat_length. lia.
      - intros i b o Hi _. apply nth_error_In, repeat_spec in Hi. discriminate Hi.
      - intros x v Hg _ b o ->. revert Hg. generalize (fn_temps f). intros l Hg. induction l as [| [i ty] l IH]; cbn [create_undef_temps] in Hg.
        + rewrite PTree.gempty in Hg. discriminate Hg.
        + rewrite PTree.gsspec in Hg. destruct (peq x i); [ discriminate Hg | exact (IH Hg) ]. }
    assert (HD : forall v, le ! d = Some v -> Tv v).
    { rewrite Hp in HB. destruct vargs as [| v0 vs]; [ discriminate HB | ].
      assert (Nd : ~ In d (var_names ps)).
      { intros Hi. unfold mem_id in Hd. apply not_true_iff_false in Hd. apply Hd. apply existsb_exists.
        exists d. split; [ exact Hi | apply Pos.eqb_refl ]. }
      pose proof (MathGeomBodies.bind_parameter_temps_head _ _ _ _ _ _ _ Nd HB) as Ed.
      intros v Hg b o ->. rewrite Ed in Hg.
      injection Hg as ->. exact (Ha 0%nat b o eq_refl eq_refl). }
    rewrite Hv in HA. inv HA. match goal with Hx : alloc_variables _ _ _ nil _ _ |- _ => inv Hx end.
    match goal with Hx : Mem.alloc m 0 _ = (?m2, ?b2) |- _ => rename Hx into AL; rename b2 into bb; rename m2 into me end.
    assert (Nb : bb <> bsa) by (apply (He d bb (tptr T)); apply PTree.gss).
    assert (Eb : forall x b ty, (PTree.set d (bb, tptr T) empty_env) ! x = Some (b, ty) -> x = d /\ b = bb).
    { intros x b ty Hg. rewrite PTree.gsspec in Hg. destruct (peq x d) as [-> | _]; [ injection Hg as <- _; split; reflexivity | ].
      rewrite PTree.gempty in Hg. discriminate Hg. }
    assert (W : U me m3).
    { rewrite Hb in HX.
      assert (S1 : forall t1 le1 m1 o1, exec_stmt function_entry2 ge (PTree.set d (bb, tptr T) empty_env) le me
                     (Sassign (Evar d (tptr T)) (Etempvar d (tptr T))) t1 le1 m1 o1 ->
                   le1 = le /\ U me m1 /\ Plt bb (Mem.nextblock m1) /\ forall v0, Mem.load Mint32 m1 bb 0 = Some v0 -> Tv v0).
      { intros t1 le1 m1 o1 X. inv X.
        match goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          inv Hx; [ | match goal with Hy : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hy end ] end.
        match goal with Hx : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          inv Hx; [ | match goal with Hy : (PTree.set _ _ _) ! _ = None |- _ => rewrite PTree.gss in Hy; discriminate Hy end ] end.
        match goal with Hy : (PTree.set _ _ _) ! _ = Some _ |- _ => destruct (Eb _ _ _ Hy) as (_ & ->) end.
        match goal with Hx : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hx into AS end.
        split; [ reflexivity | ]. split; [ exact (assign_U _ _ _ _ _ _ _ _ _ AS Nb) | ].
        cbn [typeof] in AS. inv AS; try (match goal with Hx : access_mode _ = _ |- _ => cbn in Hx; discriminate Hx end).
        match goal with Hx : access_mode _ = _ |- _ => cbn in Hx; injection Hx as <- end.
        match goal with Hx : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hx; rename Hx into ST end.
        change (Ptrofs.unsigned Ptrofs.zero) with 0 in ST. split.
        - rewrite (Mem.nextblock_store _ _ _ _ _ _ ST). exact (Mem.valid_new_block _ _ _ _ _ AL).
        - intros v0 L. change Mptr with Mint32 in ST. rewrite (Mem.load_store_same _ _ _ _ _ _ ST) in L. injection L as <-.
          intros b o E. match goal with Hx : sem_cast ?v1 _ _ _ = Some ?v2 |- _ => 
            assert (E2 : v2 = Vptr b o) by (destruct v2; try discriminate E; exact E); rewrite E2 in Hx;
            pose proof (sem_cast_vptr_inv _ _ _ _ _ _ Hx) as E3; subst v1 end.
          eapply HD; [ eassumption | reflexivity ]. }
      inv HX.
      - match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ ?mm _ |- _ => destruct (S1 _ _ _ _ Hx) as (-> & U2 & Pb & HC); rename mm into ms end.
        eapply fr_trans; [ exact U2 | ].
        match goal with Hx : exec_stmt _ _ _ _ _ r _ _ _ _ |- _ =>
          refine (proj2 (proj1 (sw_walk ge _ (fun mm => NIb ms mm /\ U ms mm) (aP bsa tl) (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl Hr HP1 (conj (SpawnNv.NI_refl _ _) (fr_refl _ _))))) end.
        + intros id a leA mm v C HP (NN & _) Ev x w Hg Hx. destruct (peq x id) as [-> | N].
          * rewrite PTree.gss in Hg. injection Hg as <-. rewrite Hx in C. cbn [negb orb] in C.
            destruct a as [ | | | | y yt | | | | | | | | | ]; try discriminate C. destruct yt; try discriminate C.
            apply Pos.eqb_eq in C. subst y. inv Ev.
            match goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
              inv Hy; [ | match goal with Hz : (PTree.set _ _ _) ! _ = None |- _ => rewrite PTree.gss in Hz; discriminate Hz end ] end.
            match goal with Hy : (PTree.set _ _ _) ! _ = Some _ |- _ => destruct (Eb _ _ _ Hy) as (_ & ->) end.
            match goal with Hy : deref_loc _ _ _ _ _ _ |- _ =>
              inv Hy; try (match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; discriminate Hz end) end.
            match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; injection Hz as <- end.
            match goal with Hz : Mem.loadv _ _ _ = Some _ |- _ => exact (SpawnNv.NI_cell _ _ _ _ _ _ NN Pb HC Hz) end.
          * rewrite PTree.gso in Hg by exact N. exact (HP _ _ Hg Hx).
        + intros l rr leA mm tA leB mm1 o1 C HP Hx (NN & U3). apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
          split.
          * refine (SpawnNv.NI_PK _ _ _ _ NN (SpawnNv.assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx C1 _ (proj1 NN)) _).
            -- intros loc ofs bf v2 v ch _ _ _ Hac. right. unfold SpawnNv.np_ch in C2. rewrite Hac in C2.
               destruct ch; try discriminate C2; exact I.
            -- inv Hx. eapply PW.PK_assign; eassumption.
          * eapply fr_trans; [ exact U3 | ].
            refine (store_U ge _ bsa Ssa He _ _ _ _ _ _ _ _ _ (fun a v => _) C3 Hx).
            intros Ht Hy b o ->. unfold a_s in Ht.
            destruct a; try exact (False_ind _ (SpawnNv.np_rhs_ok _ _ _ _ _ _ Hy Ht _ _ eq_refl)).
            inv Hy; [ | match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ].
            eapply HP; [ eassumption | exact Ht | reflexivity ].
        + intros; discriminate.
        + intros; exact I.
      - match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => exact (proj1 (proj2 (S1 _ _ _ _ Hx))) end. }
    eapply fr_trans; [ exact U1 | ]. eapply fr_trans; [ exact W | ]. eapply free_U; eassumption.
  Qed.
End SHD.

Lemma shd_cp : shd [math_util._t'1; math_util._t'3; math_util._t'5] math_util._dest math_util.f_vec3f_copy.
Proof. do 3 eexists. repeat (split; [ reflexivity | ]). vm_compute. reflexivity. Qed.
Lemma shd_cs : shd [math_util._t'1; math_util._t'3; math_util._t'5] math_util._dest math_util.f_vec3s_copy.
Proof. do 3 eexists. repeat (split; [ reflexivity | ]). vm_compute. reflexivity. Qed.
Lemma shd_st : shd [math_util._t'1; math_util._t'2; math_util._t'3] math_util._dest math_util.f_vec3f_set.
Proof. do 3 eexists. repeat (split; [ reflexivity | ]). vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The leaves, as linked.                                                *)
(* ---------------------------------------------------------------------- *)
Lemma np_cast : forall v t1 t2 m b o, sem_cast v t1 t2 m = Some (Vptr b o) -> SpawnNv.np_ch t2 = false.
Proof.
  intros v t1 t2 m b o H. destruct (SpawnNv.np_ch t2) eqn:E; [ exfalso | reflexivity ].
  unfold sem_cast in H. destruct t2 as [ | [] [] ? | ? ? | [] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ]; try discriminate E;
    destruct t1 as [ | [] [] ? | ? ? | [] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ]; cbn in H;
    destruct v; try discriminate H;
    try (destruct (Mem.weak_valid_pointer _ _ _); discriminate H);
    repeat match type of H with (match ?x with _ => _ end) = _ => destruct x; try discriminate H end.
  all: try (cbn in H; congruence).
  all: exact I.
Qed.

Lemma dm_ffl : (prog_defmap surface_collision.prog) ! SC._find_floor_from_list = Some (Gfun (Internal SC.f_find_floor_from_list)).
Proof. vm_compute. reflexivity. Qed.
Section LV.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bsa : block.
  Hypothesis Ssa : Genv.find_symbol G SA = Some bsa.

  Lemma aid_of : forall fid i f fl, option_map snd (ObjFrame.s_body fid i) = Some f -> aU G bsa fl (Internal f) -> aid G bsa fid fl.
  Proof.
    intros fid i f fl Hb H b fd Hs Hff. unfold ObjFrame.s_body in Hb.
    destruct (nth_error ObjTable.lprogs i) as [q|] eqn:Hn; [ | discriminate Hb ].
    destruct ((prog_defmap q) ! fid) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hb. injection Hb as <-.
    rewrite (SpawnNv.pin lp _ _ _ _ _ (ObjKit.oLO lp H12 i q Hn) Edm Hs Hff). exact H.
  Qed.
  Lemma leaf_all : forall fid fl, In (fid, fl) lfs -> aid G bsa fid fl.
  Proof.
    assert (N0 : forall g l, In (g, l) (@nil aent) -> aid G bsa g l) by (intros g l []).
    intros fid fl H. unfold lfs in H. cbn [In] in H.
    destruct H as [E | [E | [E | [E | [E | [E | [E | []]]]]]]]; injection E as <- <-.
    - eapply (aid_of _ 13%nat); [ vm_compute; reflexivity | exact (shd_body G bsa Ssa _ _ _ shd_cp) ].
    - eapply (aid_of _ 13%nat); [ vm_compute; reflexivity | exact (shd_body G bsa Ssa _ _ _ shd_st) ].
    - eapply (aid_of _ 13%nat); [ vm_compute; reflexivity | exact (shd_body G bsa Ssa _ _ _ shd_cs) ].
    - eapply (aid_of _ 39%nat); [ vm_compute; reflexivity | exact (a_body G bsa Ssa _ _ _ _ N0 a_fn) ].
    - eapply (aid_of _ 39%nat); [ vm_compute; reflexivity | exact (a_body G bsa Ssa _ _ _ _ N0 a_ft) ].
    - eapply (aid_of _ 13%nat); [ vm_compute; reflexivity | exact (a_body G bsa Ssa _ _ _ _ N0 a_mr) ].
    - intros b fd Hs Hff.
      rewrite (SpawnNv.pin lp _ _ _ _ _ (linked12_LO_surf lp H12) MtxfBody.surf_dm_ff2 Hs Hff).
      refine (a_body G bsa Ssa _ _ _ _ _ a_ff). intros g l [E | []]. injection E as <- <-. intros b1 fd1 Hs1 Hff1.
      rewrite (SpawnNv.pin lp _ _ _ _ _ (linked12_LO_surf lp H12) dm_ffl Hs1 Hff1).
      exact (a_body G bsa Ssa _ _ _ _ N0 a_ffl).
  Qed.
End LV.

(* ---------------------------------------------------------------------- *)
(* 3. foot_ok.                                                              *)
(* ---------------------------------------------------------------------- *)
Section TAB.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable S : block -> Prop.
  Variable gs : list ident.
  Hypothesis HS : forall x b, mem_id x gs = true -> Genv.find_symbol G x = Some b -> S b.
  Hypothesis Hgs : forallb (fun x => mem_id x gs) gsv = true.
  Variable bsa : block.
  Hypothesis Ssa : Genv.find_symbol G SA = Some bsa.
  Hypothesis NS : ~ S bsa.
  Notation NI := (SpawnNv.NI S).
  Notation U := (fr (fun b _ => b <> bsa)).

  Definition sfunU (r p : bool) (fd : Clight.fundef) : Prop :=
    forall m0 m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
      (p = false -> Forall (safev S) vargs) -> RC3 lp S m0 -> Mem.valid_block m0 bsa -> NI m0 m ->
      U m m' /\ NI m0 m' /\ (r = true -> safev S vres).
  Definition sresU (fid : ident) (r p : bool) : Prop :=
    forall b fd, Genv.find_symbol G fid = Some b ->
      Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> sfunU r p fd.
  Definition vt_U (vt : list vent) : Prop := forall fid r p, In (fid, r, p) vt -> sresU fid r p.

  Lemma safe_ne : forall v, safev S v -> safev (fun b => b <> bsa) v.
  Proof. intros v H b o E Eb. subst b. exact (NS (H _ _ E)). Qed.

  Lemma vtl_ok : vt_good lp S vtl.
  Proof.
    refine (tab_sound lp H12 S gsv _ leaf_tab vt0 (vt0_good lp H12 Hsq S) leaf_tab_ok).
    intros x b Hx Hs. refine (HS x b _ Hs). unfold mem_id in Hx. apply existsb_exists in Hx as (y & Hy & E).
    apply Pos.eqb_eq in E. subst y. exact (proj1 (forallb_forall _ _) Hgs x Hy).
  Qed.

  Section FN.
    Variables lv dt : list ident.
    Variable vt : list vent.
    Variable e : env.
    Variable m0 : mem.
    Hypothesis HLV : SpawnNv.LV lv (Mem.nextblock m0) e.
    Hypothesis Hvt : vt_U vt.
    Hypothesis R0 : RC3 lp S m0.
    Hypothesis V0 : Mem.valid_block m0 bsa.

    Lemma he_ne : forall x b ty, e ! x = Some (b, ty) -> b <> bsa.
    Proof. intros x b ty Hx ->. exact (proj1 (proj2 HLV) _ _ _ Hx V0). Qed.
    Lemma sy_ne : forall le m a v, TPd S dt le -> NI m0 m -> sy gs lv dt a = true -> eval_expr G e le m a v ->
      safev (fun b => b <> bsa) v.
    Proof.
      intros le m a v HP N Hc Hev. apply safe_ne. refine (nyv lp S gs HS lv dt e m0 HLV R0 a le m v _ HP N Hev).
      unfold ny. rewrite Hc. reflexivity.
    Qed.
    Lemma args_safe : forall al tyl vl le m, eval_exprlist G e le m al tyl vl -> TPd S dt le -> NI m0 m ->
      args_ok (ny gs lv dt) tyl al = true -> Forall (safev S) vl.
    Proof.
      intros al tyl vl le m Hel HP N. induction Hel; intros Hok; [ constructor | ].
      cbn [args_ok] in Hok. apply andb_prop in Hok as [H1 H2]. constructor; [ | exact (IHHel H2) ].
      intros bb oo ->. apply orb_true_iff in H1 as [H1 | H1].
      - match goal with Hc : sem_cast ?v1 _ _ _ = Some (Vptr bb oo), Hx : eval_expr _ _ _ _ ?a ?v1 |- _ =>
          exact (nyv lp S gs HS lv dt e m0 HLV R0 _ _ _ _ H1 HP N Hx _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)) end.
      - exfalso. match goal with Hc : sem_cast _ _ _ _ = Some (Vptr bb oo) |- _ => rewrite (np_cast _ _ _ _ _ _ Hc) in H1 end.
        discriminate H1.
    Qed.

    Lemma c_store_ok : forall l r le m t le' m' out, c_store gs lv dt l r = true -> TPd S dt le ->
      exec_stmt function_entry2 G e le m (Sassign l r) t le' m' out -> NI m0 m -> NI m0 m' /\ U m m'.
    Proof.
      intros l r le m t le' m' out Hok HP Hx N. apply andb_prop in Hok as [H1 H2]. split.
      - exact (y_store_ok lp S gs HS lv dt e m0 HLV R0 _ _ _ _ _ _ _ _ H1 HP Hx N).
      - exact (store_U G e bsa Ssa he_ne _ _ _ _ _ _ _ _ _ (fun a v => sy_ne le m a v HP N) H2 Hx).
    Qed.

    Lemma c_call_ok : forall optid a al le m t le' m' out, c_call gs lv dt vt optid a al = true -> TPd S dt le ->
      exec_stmt function_entry2 G e le m (Scall optid a al) t le' m' out ->
      NI m0 m -> (NI m0 m' /\ U m m') /\ TPd S dt le'.
    Proof.
      intros optid a al le m t le' m' out Hok HP Hx N.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hok.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hok.
      cbn [c_call] in Hok. apply andb_prop in Hok as [Hnl Hok]. apply negb_true_iff in Hnl.
      destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HLV Hnl Hx) as (b & fd & va & vr & S1 & S2 & Hel & S3 & El).
      apply orb_true_iff in Hok as [Hok | Hok].
      - subst le'. apply existsb_exists in Hok as ([[f r] p] & Hin & Hf).
        apply andb_prop in Hf as [Hf Hr]. apply andb_prop in Hf as [Hf Hal]. apply Pos.eqb_eq in Hf. subst f.
        assert (Hva : p = false -> Forall (safev S) va)
          by (intros ->; exact (args_safe _ _ _ _ _ Hel HP N Hal)).
        destruct (Hvt fid r p Hin b fd S1 S2 _ _ _ _ _ _ S3 Hva R0 V0 N) as (J0 & J1 & J2).
        split; [ exact (conj J1 J0) | ]. destruct optid as [i |]; [ | exact HP ]. cbn [set_opttemp].
        apply tpd_set; [ exact HP | ]. intros Hi. apply J2.
        rewrite Hi, orb_false_r in Hr. exact Hr.
      - apply andb_prop in Hok as [H1 H2].
        destruct (y_call_ok lp H12 S gs HS lv dt vtl e m0 HLV vtl_ok R0 _ _ _ _ _ _ _ _ _ H1 HP Hx N) as (J1 & J2).
        split; [ split; [ exact J1 | ] | exact J2 ].
        apply existsb_exists in H2 as ((g & fl) & Hin & H2). cbn [fst snd] in H2.
        apply andb_prop in H2 as [E H2]. apply Pos.eqb_eq in E. subst g.
        refine (leaf_all lp H12 bsa Ssa _ _ Hin b fd S1 S2 _ _ _ _ _ S3 (Plt_Ple_trans _ _ _ V0 (proj1 (proj1 N))) _).
        intros i b1 o1 Hi Hv.
        exact (a_args_nth G e bsa Ssa he_ne le m _ (fun a v => sy_ne le m a v HP N) _ _ _ Hel _ H2 i Hi b1 o1 Hv).
    Qed.
  End FN.

  Theorem foot_body : forall f vt r p, foot_ok gs vt r p f = true -> vt_U vt -> sfunU r p (Internal f).
  Proof.
    intros f vt r p Hchk Hvt m0 m vargs t m' vres Hevf Hva R0 V0 N. unfold foot_ok in Hchk. cbv zeta in Hchk.
    apply andb_prop in Hchk as [Hpd Hchk].
    revert Hpd Hchk. generalize (kirt 6 gs (map fst (fn_vars f)) vt (fn_body f) (if p then map fst (fn_params f) else [])).
    intros dt Hpd Hchk. inv Hevf.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => rename Hfl into Hfree end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hor end.
    pose proof (SpawnNv.LV_av _ _ _ _ _ _ _ Hav (proj1 N)) as HL.
    pose proof (SpawnNv.NI_av _ _ _ _ _ _ _ Hav N) as N1.
    pose proof (av_U _ bsa _ _ _ _ _ Hav) as U1.
    match type of Hbp with bind_parameter_temps _ _ _ = Some ?L => assert (HP1 : TPd S dt L) end.
    { destruct p.
      - exact (bind_tpd S _ _ _ _ _ Hpd Hbp (tpd_undef S _ _)).
      - intros t0 v0 Hg _. exact (bind_tp S _ _ _ _ Hbp (Hva eq_refl) t0 v0 Hg). }
    match goal with Hb : exec_stmt _ _ ?E ?LE ?M1 _ _ ?LE2 ?M2 ?O |- _ =>
      assert (W : (NI m0 M2 /\ U m M2) /\ TPd S dt LE2 /\ out_ok (fun v => r = true -> safev S v) O);
      [ refine (sw_walk G E (fun mm => NI m0 mm /\ U m mm) (TPd S dt) (fun v => r = true -> safev S v)
                (y_set gs (var_names (fn_vars f)) dt) (c_store gs (var_names (fn_vars f)) dt)
                (c_call gs (var_names (fn_vars f)) dt vt) (fun a => negb r || ny gs (var_names (fn_vars f)) dt a)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hchk HP1 (conj N1 U1)) | ] end.
    - intros id a leA mA v Y1 Y2 (Y3 & _) Y4. apply tpd_set; [ exact Y2 | ]. intros Hi.
      unfold y_set in Y1. rewrite Hi in Y1. cbn [orb] in Y1. eapply nyv; eassumption.
    - intros l rr leA mA tA leB mB outA Y1 Y2 Y3 (Y4 & Y5).
      destruct (c_store_ok _ _ _ _ HL R0 V0 _ _ _ _ _ _ _ _ Y1 Y2 Y3 Y4) as (Z1 & Z2).
      split; [ exact Z1 | eapply fr_trans; eassumption ].
    - intros optid a al leA mA tA leB mB outA Y1 Y2 Y3 (Y4 & Y5).
      destruct (c_call_ok _ _ _ _ _ HL Hvt R0 V0 _ _ _ _ _ _ _ _ _ Y1 Y2 Y3 Y4) as ((Z1 & Z2) & Z3).
      split; [ split; [ exact Z1 | eapply fr_trans; eassumption ] | exact Z3 ].
    - intros a leA mA v Y1 Y2 (Y3 & _) Y4 Er. rewrite Er in Y1. cbn [negb orb] in Y1. eapply nyv; eassumption.
    - destruct W as ((N2 & U2) & _ & Hout).
      split; [ eapply fr_trans; [ exact U2 | exact (free_U _ _ _ _ _ (he_ne _ _ _ HL V0) Hfree) ] | ].
      split; [ exact (SpawnNv.NI_free _ _ _ _ _ _ _ HL Hfree N2) | ].
      intros Er bb oo Ev. subst vres.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor.
      + contradiction Hor.
      + contradiction Hor.
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
      + destruct Hor as (_ & Hc). exact (Hout Er _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)).
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
  Qed.

  Lemma resU : forall fid i ce f r p, ObjFrame.s_body fid i = Some (ce, f) -> sfunU r p (Internal f) -> sresU fid r p.
  Proof.
    intros fid i ce f r p Hb H b fd Hs Hff. unfold ObjFrame.s_body in Hb.
    destruct (nth_error ObjTable.lprogs i) as [q|] eqn:Hn; [ | discriminate Hb ].
    destruct ((prog_defmap q) ! fid) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hb. injection Hb as _ <-.
    rewrite (SpawnNv.pin lp _ _ _ _ _ (ObjKit.oLO lp H12 i q Hn) Edm Hs Hff). exact H.
  Qed.
  Lemma vtU_cons : forall fid r p vt, sresU fid r p -> vt_U vt -> vt_U ((fid, r, p) :: vt).
  Proof.
    intros fid r p vt H1 H2 f' r' p' [E | H]; [ injection E as <- <- <-; exact H1 | exact (H2 f' r' p' H) ].
  Qed.
  Theorem ftab_sound : forall T vt, vt_U vt -> ftab_ok gs vt T = true -> vt_U (vt_of vt T).
  Proof.
    induction T as [| [[[f i] r] p] T IH]; intros vt Hv Hc; [ exact Hv | ].
    cbn [ftab_ok] in Hc. apply andb_prop in Hc as [H1 H2].
    destruct (ObjFrame.s_body f i) as [[ce fn] |] eqn:Eb; [ | discriminate H1 ].
    unfold vt_of. cbn [fold_left]. apply (IH ((f, r, p) :: vt)); [ | exact H2 ].
    exact (vtU_cons f r p vt (resU f i ce fn r p Eb (foot_body fn vt r p H1 Hv)) Hv).
  Qed.
  Lemma vt0_U : vt_U vt0.
  Proof.
    apply vtU_cons; [ | intros f r p [] ].
    intros b fd Hs Hff m0 m vargs t m' vres Hev _ _ _ N.
    rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev).
    split; [ apply fr_refl | split; [ exact N | discriminate ] ].
  Qed.
End TAB.

(* every function of the table: the box's actions 0, 1, 3, 4, 5, the lid's and the
   formation's natives, and all they call *)
Theorem ctr_all : forall lp, linked12 lp -> FpuFloor.sqrtf_spec -> forall S : block -> Prop,
  (forall x b, mem_id x gs3 = true -> Genv.find_symbol (lp_ge lp) x = Some b -> S b) ->
  forall bsa, Genv.find_symbol (lp_ge lp) SA = Some bsa -> ~ S bsa -> vt_U lp S bsa (vt_of vt0 ctr_tab).
Proof.
  intros lp H12 Hsq S HS bsa Ssa NS.
  exact (ftab_sound lp H12 Hsq S gs3 HS ltac:(vm_compute; reflexivity) bsa Ssa NS ctr_tab vt0 (vt0_U lp H12 Hsq S bsa) ctr_tab_ok).
Qed.
