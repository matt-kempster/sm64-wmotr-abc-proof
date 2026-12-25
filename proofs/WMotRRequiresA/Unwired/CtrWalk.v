(* ===================================================================== *)
(* CtrWalk (GOAL 2, toward ObjStep.ter_ctr_row; 2026-12-25; Unwired):       *)
(* soundness for CtrFoot's check.  store_U: a store whose target passes tg  *)
(* leaves gSurfacesAllocated's block alone.  a_body: so does a run of any   *)
(* body passing a_ok, given its callees do.                                 *)
(* STILL TO DO: the three vec3 leaves; foot_ok's theorem (NvTab.nyc_body    *)
(* with this frame beside NI); exclamation_box_act_2 and the action table.  *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions surface_load surface_collision math_util audio_external.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint RealFrameLinked AGates CensusV2 SpawnInit
  LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface FpuFloor SaveDoSaveBody.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjFrame ObjTable SpawnNv ObjKit.
From SM64.Proofs.WMotRRequiresA Require Import NvTab.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.SurfXf Unwired.SurfVerts Unwired.CtrFoot.
Import ListNotations.
Local Open Scope Z_scope.

Definition isu (t : type) : bool := match t with Tstruct _ _ | Tunion _ _ => true | _ => false end.

Lemma pi_add : forall cenv v1 t1 v2 t2 m b o, sem_add cenv v1 t1 v2 t2 m = Some (Vptr b o) -> pi_ty t1 t2 = true ->
  exists o1, v1 = Vptr b o1.
Proof.
  intros cenv v1 t1 v2 t2 m b o H E.
  assert (P : exists ty si, sem_add_ptr_int cenv ty si v1 v2 = Some (Vptr b o)).
  { destruct t1; try discriminate E; destruct t2 as [ | [] [] ? | | | | | | | ]; try discriminate E; cbn in H; eexists; eexists; exact H. }
  destruct P as (ty & si & P). unfold sem_add_ptr_int in P. change Archi.ptr64 with false in P. cbv iota in P.
  destruct v1; destruct v2; try discriminate P; destruct (complete_type cenv ty); try discriminate P.
  all: first [ discriminate P | injection P as <- _; eexists; reflexivity ].
Qed.

Section T.
  Variables (ge : genv) (e : env) (bsa : block).
  Hypothesis Ssa : Genv.find_symbol ge SA = Some bsa.
  Hypothesis He : forall x b ty, e ! x = Some (b, ty) -> b <> bsa.
  Notation U := (fr (fun b _ => b <> bsa)).
  Notation Tv := (safev (fun b => b <> bsa)).

  Lemma glob_ne : forall x b, negb (Pos.eqb x SA) = true -> Genv.find_symbol ge x = Some b -> b <> bsa.
  Proof.
    intros x b N S ->. apply negb_true_iff, Pos.eqb_neq in N. apply N. eapply Genv.genv_vars_inj; eassumption.
  Qed.

  Section EV.
  Variables (le : temp_env) (m : mem) (s : expr -> bool).
  Hypothesis Hs : forall a v, s a = true -> eval_expr ge e le m a v -> Tv v.

  Lemma tg_mut :
    (forall a v, eval_expr ge e le m a v -> (ta s a = true -> Tv v) /\ (isu (typeof a) = true -> tg s a = true -> Tv v)) /\
    (forall a b o bf, eval_lvalue ge e le m a b o bf -> tg s a = true -> b <> bsa).
  Proof.
    assert (Sf : forall a v, eval_expr ge e le m a v -> s a = true -> Tv v) by (intros a v H1 H2; exact (Hs a v H2 H1)).
    apply (eval_expr_lvalue_ind ge e le m
             (fun a v => (ta s a = true -> Tv v) /\ (isu (typeof a) = true -> tg s a = true -> Tv v))
             (fun a b o bf => tg s a = true -> b <> bsa)); intros;
      try (split; [ intros Hc bb oo E | intros _ Hc; cbn in Hc; discriminate Hc ]; first [ discriminate E | idtac ]).
    - (* temp *) cbn [ta] in Hc. rewrite orb_false_r in Hc. exact (Sf _ _ (eval_Etempvar _ _ _ _ _ _ _ H) Hc _ _ E).
    - (* addrof *) cbn [ta] in Hc. apply orb_true_iff in Hc as [Hc | Hc].
      + exact (Sf _ _ (eval_Eaddrof _ _ _ _ _ _ _ _ H) Hc _ _ E).
      + injection E as <- _. exact (H0 Hc).
    - (* unop *) subst. exfalso. eapply ActWriterSurface.sem_unop_nonptr; [ eassumption | reflexivity ].
    - (* binop *) cbn [ta] in Hc. apply orb_true_iff in Hc as [Hc | Hc].
      + refine (Sf _ _ _ Hc _ _ E). econstructor; eassumption.
      + destruct op; try discriminate Hc. apply andb_prop in Hc as [C1 C2]. subst. cbn [sem_binary_operation] in H3.
        apply orb_true_iff in C2 as [C2 | C2].
        * destruct (SaveDoSaveBody.sem_add_vptr_src _ _ _ _ _ _ _ _ H3) as [(o1 & E1) | (o2 & E2)].
          -- exact (proj1 H0 C1 _ _ E1).
          -- exact (proj1 H2 C2 _ _ E2).
        * destruct (pi_add _ _ _ _ _ _ _ _ H3 C2) as (o1 & E1). exact (proj1 H0 C1 _ _ E1).
    - (* cast *) cbn [ta] in Hc. subst. pose proof (sem_cast_vptr_inv _ _ _ _ _ _ H1) as E1. apply orb_true_iff in Hc as [Hc | Hc].
      + refine (Sf _ _ _ Hc _ _ eq_refl). econstructor; eassumption.
      + exact (proj1 H0 Hc _ _ E1).
    - (* lvalue *)
      assert (Ev : eval_expr ge e le m a v) by (econstructor; eassumption).
      split.
      + intros Hc bb oo E. 
        assert (Q : forall t n at_, typeof a = Tarray t n at_ -> tg s a = true -> bb <> bsa).
        { intros t n at_ Et Hg. rewrite Et in H1. inv H1; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
          all: try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end; fail).
          all: try (match goal with Hb : Vptr _ _ = Vptr _ _ |- _ => injection Hb as <- _ end); exact (H0 Hg). }
        destruct a; try (match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; fail);
          cbn [ta] in Hc; (apply orb_true_iff in Hc as [Hc | Hc]; [ exact (Sf _ _ Ev Hc _ _ E) | ]);
          (match type of Hc with (match ?t with _ => _ end = _) => destruct t eqn:Et; try discriminate Hc end);
          exact (Q _ _ _ eq_refl Hc).
      + intros Hi Hg bb oo E. destruct (typeof a) eqn:Et; try discriminate Hi;
          (inv H1; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end; fail); try (match goal with Hb : Vptr _ _ = Vptr _ _ |- _ => injection Hb as <- _ end); exact (H0 Hg)).
    - (* local *) exact (He _ _ _ H).
    - (* global *) cbn [tg] in H1. exact (glob_ne _ _ H1 H0).
    - (* deref *) cbn [tg] in H1. exact (proj1 H0 H1 _ _ eq_refl).
    - (* struct *) cbn [tg] in H4. refine (proj2 H0 _ H4 _ _ eq_refl). rewrite H1. reflexivity.
    - (* union *) cbn [tg] in H4. refine (proj2 H0 _ H4 _ _ eq_refl). rewrite H1. reflexivity.
  Qed.

  Lemma a_args_nth : forall al tyl vl, eval_exprlist ge e le m al tyl vl -> forall fl, a_args s fl al = true ->
    forall i, nth_error fl i = Some true -> forall b o, nth_error vl i = Some (Vptr b o) -> b <> bsa.
  Proof.
    intros al tyl vl H. induction H; intros fl Hf i Hi b0 o0 Hv.
    - destruct i; discriminate Hv.
    - destruct fl as [| f fl]; [ destruct i; discriminate Hi | ]. cbn [a_args] in Hf. apply andb_prop in Hf as [F1 F2].
      destruct i as [| i]; cbn in Hi, Hv; [ | exact (IHeval_exprlist fl F2 i Hi _ _ Hv) ].
      injection Hi as ->. injection Hv as ->. cbn in F1.
      refine (proj1 (proj1 tg_mut _ _ H) F1 _ _ (sem_cast_vptr_inv _ _ _ _ _ _ H0)).
  Qed.
  End EV.

  Lemma assign_U : forall ty m b o bf v m', assign_loc ge ty m b o bf v m' -> b <> bsa -> U m m'.
  Proof.
    intros ty m b o bf v m' H N. inv H.
    - eapply fr_store; [ eassumption | intros; exact N ].
    - split; [ rewrite (Mem.nextblock_storebytes _ _ _ _ _ H5); apply Ple_refl | ].
      eapply Mem.storebytes_unchanged_on; [ eassumption | ]. intros i _ (_ & K). exact (K N).
    - inv H0. eapply fr_store; [ eassumption | intros; exact N ].
  Qed.
  Lemma store_U : forall s le m l r t le' m' out, (forall a v, s a = true -> eval_expr ge e le m a v -> Tv v) ->
    tg s l = true -> exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out -> U m m'.
  Proof.
    intros s le m l r t le' m' out Hs Hg H. inversion H; subst.
    pose proof (proj2 (tg_mut _ m s Hs)) as Q. pose proof (Q _ _ _ _ ltac:(eassumption) Hg) as N.
    eapply assign_U; eassumption.
  Qed.
End T.

(* a body's locals: made after entry, freed at its end *)
Lemma av_U : forall ge bsa e0 m vars e m1, alloc_variables ge e0 m vars e m1 -> fr (fun b _ => b <> bsa) m m1.
Proof.
  intros ge bsa e0 m vars e m1 H. induction H; [ apply fr_refl | ].
  eapply fr_trans; [ eapply fr_alloc; eassumption | exact IHalloc_variables ].
Qed.
Lemma env_ne : forall ge m vars e m1 bsa, alloc_variables ge empty_env m vars e m1 -> Mem.valid_block m bsa ->
  forall x b ty, e ! x = Some (b, ty) -> b <> bsa.
Proof.
  intros ge m vars e m1 bsa H V x b ty Hx ->. destruct (PW.av_fresh ge _ _ _ _ _ H _ _ _ Hx) as [E | N].
  - rewrite PTree.gempty in E. discriminate E.
  - exact (N V).
Qed.
Lemma free_U : forall ge e bsa m m', (forall x b ty, e ! x = Some (b, ty) -> b <> bsa) ->
  Mem.free_list m (blocks_of_env ge e) = Some m' -> fr (fun b _ => b <> bsa) m m'.
Proof.
  intros ge e bsa m m' He F. apply fr_frees in F. eapply fr_impl; [ | exact F ].
  intros b z _ I. cbv beta in I. apply in_map_iff in I as (((b1 & lo) & hi) & E & I). cbn in E. subst b1.
  unfold blocks_of_env in I. apply in_map_iff in I as ((x & (b2 & ty)) & E & I). cbn in E. injection E as -> _ _.
  exact (He _ _ _ (PTree.elements_complete _ _ _ I)).
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The leaves.                                                           *)
(* ---------------------------------------------------------------------- *)
Section LEAF.
  Variables (ge : genv) (bsa : block).
  Hypothesis Ssa : Genv.find_symbol ge SA = Some bsa.
  Notation U := (fr (fun b _ => b <> bsa)).
  Notation Tv := (safev (fun b => b <> bsa)).
  Definition aargs (fl : list bool) (vs : list val) : Prop :=
    forall i b o, nth_error fl i = Some true -> nth_error vs i = Some (Vptr b o) -> b <> bsa.
  Definition aU (fl : list bool) (fd : Clight.fundef) : Prop :=
    forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> Mem.valid_block m bsa -> aargs fl vargs -> U m m'.
  Definition aid (fid : ident) (fl : list bool) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> aU fl fd.
  Definition aP (tl : list ident) (le : temp_env) : Prop := forall t v, le ! t = Some v -> mem_id t tl = true -> Tv v.

  Lemma a_bind : forall tl ps fl vs le le', forallb (fun x : ident * type * bool => negb (mem_id (fst (fst x)) tl) || snd x) (combine ps fl) = true ->
    (List.length ps <= List.length fl)%nat -> aargs fl vs -> bind_parameter_temps ps vs le = Some le' -> aP tl le -> aP tl le'.
  Proof.
    intros tl ps. induction ps as [| [i ty] ps IH]; intros fl vs le le' Hd Hl Ha Hb HP; destruct vs as [| v vs]; try discriminate Hb.
    - injection Hb as <-. exact HP.
    - destruct fl as [| f fl]; [ cbn in Hl; lia | ]. cbn [combine forallb fst snd] in Hd. apply andb_prop in Hd as [H1 H2].
      cbn [bind_parameter_temps] in Hb. refine (IH fl vs _ _ H2 _ _ Hb _).
      + cbn in Hl. lia.
      + intros j b o Hj Hv. exact (Ha (S j) b o Hj Hv).
      + intros t w Hg Ht. destruct (peq t i) as [-> | N].
        * rewrite PTree.gss in Hg. injection Hg as <-. rewrite Ht in H1. cbn in H1. subst f.
          intros b o ->. exact (Ha 0%nat b o eq_refl eq_refl).
        * rewrite PTree.gso in Hg by exact N. exact (HP _ _ Hg Ht).
  Qed.

  Theorem a_body : forall at_ fl tl f, (forall g l, In (g, l) at_ -> aid g l) -> a_ok at_ fl tl f = true -> aU fl (Internal f).
  Proof.
    intros at_ fl tl f Hat Hc m vargs t m' vres Hev V Ha. unfold a_ok in Hc. cbv zeta in Hc. apply andb_prop in Hc as [Hp Hc].
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => pose proof (env_ne _ _ _ _ _ _ Hav V) as He; pose proof (av_U _ bsa _ _ _ _ _ Hav) as U1;
      pose proof (SpawnNv.LV_av (fun _ => True) _ _ _ _ _ _ Hav (SpawnNv.CV_refl _ m)) as HL; clear Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ => assert (HP1 : aP tl L) end.
    { match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => refine (a_bind _ _ _ _ _ _ Hp _ _ Hb _) end.
      - rewrite app_length, repeat_length. lia.
      - intros i b o Hi Hv. destruct (lt_dec i (List.length fl)) as [L | L].
        + rewrite nth_error_app1 in Hi by exact L. exact (Ha i b o Hi Hv).
        + rewrite nth_error_app2 in Hi by lia. apply nth_error_In in Hi. apply repeat_spec in Hi. discriminate Hi.
      - intros x v Hg _ b o ->. revert Hg. generalize (fn_temps f). intros l Hg. induction l as [| [i ty] l IH]; cbn [create_undef_temps] in Hg.
        + rewrite PTree.gempty in Hg. discriminate Hg.
        + rewrite PTree.gsspec in Hg. destruct (peq x i); [ discriminate Hg | exact (IH Hg) ]. }
    match goal with Hb : exec_stmt _ _ ?E ?LE ?M1 _ _ ?LE2 ?M2 ?O |- _ => assert (W : U m M2) end.
    { assert (Hs : forall le mm a v, aP tl le -> a_s tl a = true -> eval_expr ge e le mm a v -> Tv v).
      { intros le mm a v HP Ht Hv b o ->. unfold a_s in Ht.
        destruct a; try exact (False_ind _ (SpawnNv.np_rhs_ok _ _ _ _ _ _ Hv Ht _ _ eq_refl)).
        inv Hv; [ | match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ].
        eapply HP; [ eassumption | exact Ht | reflexivity ]. }
      match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        refine (proj1 (sw_walk ge e (U m) (aP tl) (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hc HP1 U1)) end.
      - intros id a le mm v C HP _ Hv x w Hg Hx. destruct (peq x id) as [-> | N].
        + rewrite PTree.gss in Hg. injection Hg as <-. rewrite Hx in C. cbn in C.
          exact (proj1 (proj1 (tg_mut ge e bsa Ssa He le mm _ (fun a v => Hs le mm a v HP)) _ _ Hv) C).
        + rewrite PTree.gso in Hg by exact N. exact (HP _ _ Hg Hx).
      - intros l r leA mm tA leB mm1 out1 C HP Hx U2. apply andb_prop in C as [_ C]. eapply fr_trans; [ exact U2 | ].
        exact (store_U ge e bsa Ssa He _ _ _ _ _ _ _ _ _ (fun a v => Hs leA mm a v HP) C Hx).
      - intros optid a al leA mm tA leB mm1 out1 C HP Hx U2. apply andb_prop in C as [Co C].
        destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate C. destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate C.
        apply andb_prop in C as [Cn C]. apply negb_true_iff in Cn. apply existsb_exists in C as ((g & l) & Hin & C). cbn [fst snd] in C.
        apply andb_prop in C as [E C]. apply Pos.eqb_eq in E. subst g.
        destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL Cn Hx) as (b & fd & va & vr & S1 & S2 & Hel & S3 & ->).
        split.
        + eapply fr_trans; [ exact U2 | ]. refine (Hat _ _ Hin b fd S1 S2 _ _ _ _ _ S3 (fr_valid _ _ _ _ U2 V) _).
          intros i b1 o1 Hi Hv. exact (a_args_nth ge e bsa Ssa He leA mm _ (fun a v => Hs leA mm a v HP) _ _ _ Hel _ C i Hi b1 o1 Hv).
        + destruct optid as [i |]; [ | exact HP ]. cbn [set_opttemp]. apply negb_true_iff in Co. intros x w Hg Hx1.
          destruct (peq x i) as [-> | N]; [ congruence | ]. rewrite PTree.gso in Hg by exact N. exact (HP _ _ Hg Hx1).
      - intros; exact I. }
    eapply fr_trans; [ exact W | ]. eapply free_U; eassumption.
  Qed.
End LEAF.
