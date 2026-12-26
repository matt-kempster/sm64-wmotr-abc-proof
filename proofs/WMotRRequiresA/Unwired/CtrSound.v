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
