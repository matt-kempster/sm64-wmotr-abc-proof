(* ======================================================================= *)
(* CamStat.v -- CamStatTab's walk is sound: a walked statement stores        *)
(* nothing and leaves values of CLIST (or undefined) in the temporaries D.   *)
(*   open_val, dance_val   the two functions get_cutscene_from_mario_status  *)
(*                         calls return a value of CLIST or none             *)
(*   rest_val              so does its body after sObjectCutscene is read    *)
(* NOTE (decomp UB): open_door_cutscene returns an uninitialized s16 when    *)
(* Mario is neither pulling nor pushing a door; `undefined' above is that.   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamStatTab.
From SM64.Proofs Require MathGeomGated ObjHelpersBodies MtxfBody.
From SM64.Proofs.WMotRRequiresA Require TabDef Tabs.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition okv (v : val) : Prop := v = Vundef \/ exists n, v = Vint n /\ inl n = true.
Lemma inl_ext : forall n, inl n = true -> Int.zero_ext 8 n = n /\ Int.sign_ext 16 n = n.
Proof.
  intros n H. unfold inl in H. apply existsb_exists in H as (z & I & E). apply Z.eqb_eq in E. rewrite <- (Int.repr_unsigned n), E. clear E n.
  assert (A : forallb (fun z => Int.eq (Int.zero_ext 8 (Int.repr z)) (Int.repr z) && Int.eq (Int.sign_ext 16 (Int.repr z)) (Int.repr z)) CLIST = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) A z I) as B. cbv beta in B. apply andb_prop in B as (B1 & B2). split; apply Int.same_if_eq; assumption.
Qed.
Lemma ok_cast : forall v t ty m w, okv v -> ity t = true -> small ty = true -> sem_cast v t ty m = Some w -> okv w.
Proof.
  intros v t ty m w V T S C. destruct t; try discriminate T. unfold small in S.
  destruct (type_eq ty tuchar) as [-> | N]; [ | destruct (type_eq ty tshort) as [-> | ]; [ | destruct (type_eq ty tint) as [-> | ]; [ | discriminate S ] ] ];
    (destruct V as [-> | (n0 & -> & I)]; [ destruct i, s; cbn in C; discriminate C | ]); destruct (inl_ext n0 I) as (E1 & E2);
    (assert (Q : w = Vint n0) by (destruct i, s; cbn in C; first [ congruence | (assert (Q0 : Some (Vint n0) = Some w) by exact C; congruence) ])); right; exists n0; auto.
Qed.
Lemma dtab_read : forall (ge : genv) m b z v, TabDef.TABS ge m -> Genv.find_symbol ge DTAB = Some b -> Mem.load Mint8unsigned m b z = Some v -> okv v.
Proof.
  intros ge m b z v T S L. assert (Ht : In DTAB TabDef.tab_ids) by (vm_compute; tauto).
  destruct (proj2 (T DTAB b Ht S) _ _ _ L) as (A & B). change (size_chunk Mint8unsigned) with 1 in B.
  assert (Sz : init_data_list_size (TabDef.tini DTAB) = 10) by (vm_compute; reflexivity). rewrite Sz in B.
  assert (Q : exists d, nth_error (TabDef.tini DTAB) (Z.to_nat z) = Some d /\ In (z, d) (Tabs.cells 0 (TabDef.tini DTAB)) /\ exists n, d = Init_int8 n /\ inl (Int.zero_ext 8 n) = true).
  { assert (C : z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9) by lia.
    repeat (destruct C as [-> | C]; [ eexists; split; [ vm_compute; reflexivity | split; [ vm_compute; tauto | eexists; split; [ reflexivity | vm_compute; reflexivity ] ] ] | ]).
    subst z. eexists; split; [ vm_compute; reflexivity | split; [ vm_compute; tauto | eexists; split; [ reflexivity | vm_compute; reflexivity ] ] ]. }
  destruct Q as (d & _ & I & n & -> & In0). pose proof (Tabs.tabs_cell ge m DTAB b z _ T Ht S I) as C. cbn in C. right. exists (Int.zero_ext 8 n). split; [ congruence | exact In0 ].
Qed.

Section PURE.
  Variable ge : genv.
  Variable D : ident -> bool.
  Definition Dok (le : temp_env) : Prop := forall t v, D t = true -> le ! t = Some v -> okv v.
  Lemma aok_ok : forall e le m, e ! DTAB = None -> TabDef.TABS ge m -> Dok le -> forall a v, aok D a = true -> eval_expr ge e le m a v -> okv v.
  Proof.
    intros e le m Ne T K. induction a; intros v H X; try discriminate H; cbn [aok] in H.
    - inv X; [ right; eexists; split; [ reflexivity | exact H ] | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
    - inv X; [ eapply K; eassumption | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
    - clear IHa. destruct a as [ | | | | | | | | | op a1 a2 t1 | | | | ]; try discriminate H. destruct op; try discriminate H. destruct a1 as [ | | | | x tx | | | | | | | | | ]; try discriminate H.
      destruct tx as [ | | | | | ta sz at1 | | | ]; try discriminate H. destruct a2 as [ | | | | | y tb | | | | | | | | ]; try discriminate H.
      apply andb_prop in H as (H & H4). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply Pos.eqb_eq in H1. subst x.
      destruct (type_eq ta tuchar) as [-> | ]; [ | discriminate H2 ]. destruct (type_eq tb tuchar) as [-> | ]; [ | discriminate H3 ]. destruct (type_eq t tuchar) as [-> | ]; [ | discriminate H4 ].
      inv X. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      match goal with L : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv L; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with L : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv L end.
      match goal with L : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv L; [ congruence | ] end.
      cbn [typeof] in *. match goal with Q : deref_loc (Tarray _ _ _) _ _ _ _ _ |- _ => inv Q; try am_no end.
      match goal with B : sem_binary_operation _ _ _ _ ?w _ _ = Some _ |- _ => cbn in B; destruct w; try discriminate B end.
      match goal with B : Some (Vptr _ _) = Some (Vptr _ _) |- _ => injection B as <- <- end.
      match goal with Q : deref_loc _ _ _ _ _ _ |- _ => inv Q; try am_no end.
      match goal with E : access_mode _ = By_value _ |- _ => injection E as <- end; cbn [Mem.loadv] in *; eapply dtab_read; eassumption.
    - apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with A : eval_expr _ _ _ _ a _, C : sem_cast _ _ _ _ = Some _ |- _ => exact (ok_cast _ _ _ _ _ (IHa _ H1 A) H2 H3 C) end.
  Qed.
  (* what a call the walk accepts does *)
  Definition Calls : Prop := forall e le m a al vf fd targs tres cc vargs t m' vres, cok a al = true -> e ! camera._determine_dance_cutscene = None -> e ! camera._open_door_cutscene = None ->
    TabDef.TABS ge m -> classify_fun (typeof a) = fun_case_f targs tres cc -> eval_expr ge e le m a vf -> eval_exprlist ge e le m al targs vargs -> Genv.find_funct ge vf = Some fd ->
    type_of_fundef fd = Tfunction targs tres cc -> eval_funcall function_entry2 ge m fd vargs t m' vres -> m' = m /\ okv vres.
  Definition Rk (out : outcome) : Prop := match out with Out_return (Some (v, t)) => okv v /\ ity t = true | _ => True end.
  Definition loc_ok (e : env) : Prop := e ! DTAB = None /\ e ! camera._determine_dance_cutscene = None /\ e ! camera._open_door_cutscene = None.
  Theorem pw_ok : Calls -> forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    pw D s = true -> loc_ok e -> TabDef.TABS ge m -> Dok le -> m' = m /\ Dok le' /\ Rk out.
  Proof.
    intros HC e le m s t le' m' out X. induction X; intros Hw L T K; cbn [pw] in Hw; try discriminate Hw; try (split; [ reflexivity | split; [ exact K | exact I ] ]).
    - split; [ reflexivity | split; [ | exact I ] ]. intros x w Dx G. rewrite PTree.gsspec in G. destruct (peq x id) as [-> | N]; [ | exact (K _ _ Dx G) ].
      injection G as <-. rewrite Dx in Hw. cbn [negb orb] in Hw. destruct L as (L & _). eapply aok_ok; eassumption.
    - destruct L as (L1 & L2 & L3). match goal with Xf : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Xf into X end.
      match goal with A : classify_fun _ = _, B : eval_expr _ _ _ _ a _, C : eval_exprlist _ _ _ _ _ _ _, F : Genv.find_funct _ _ = _, Ty : type_of_fundef _ = _ |- _ =>
        destruct (HC _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw L2 L3 T A B C F Ty X) as (-> & V) end.
      split; [ reflexivity | split; [ | exact I ] ]. destruct optid as [x|]; [ | exact K ]. cbn [set_opttemp]. intros y w Dy G. rewrite PTree.gsspec in G. destruct (peq y x); [ injection G as <-; exact V | exact (K _ _ Dy G) ].
    - apply andb_prop in Hw as (Hw1 & Hw2). destruct (IHX1 Hw1 L T K) as (-> & K1 & _). exact (IHX2 Hw2 L T K1).
    - apply andb_prop in Hw as (Hw1 & _). exact (IHX Hw1 L T K).
    - apply andb_prop in Hw as (Hw1 & Hw2). destruct b; [ exact (IHX Hw1 L T K) | exact (IHX Hw2 L T K) ].
    - apply andb_prop in Hw as (Hw1 & Hw2). split; [ reflexivity | split; [ exact K | ] ]. cbn [Rk]. split; [ | exact Hw2 ]. destruct L as (L & _). eapply aok_ok; eassumption.
    - destruct (IHX (ls_seq (pw D) (pw_ls D) (fun _ _ => eq_refl) eq_refl (fun _ _ _ => eq_refl) _ _ Hw) L T K) as (E1 & E2 & E3). split; [ exact E1 | split; [ exact E2 | ] ]. destruct out; cbn in *; auto.
  Qed.
  (* the same without calls *)
  Fixpoint nocall (s : statement) : bool := match s with Scall _ _ _ => false | Ssequence a b | Sifthenelse _ a b => nocall a && nocall b | Sset _ _ | Sskip | Sreturn _ => true | _ => false end.
  Theorem pw_nc : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    nocall s = true -> pw D s = true -> loc_ok e -> TabDef.TABS ge m -> Dok le -> m' = m /\ Dok le' /\ Rk out.
  Proof.
    intros e le m s t le' m' out X. induction X; intros N Hw L T K; cbn [pw nocall] in Hw, N; try discriminate Hw; try discriminate N; try (split; [ reflexivity | split; [ exact K | exact I ] ]).
    - split; [ reflexivity | split; [ | exact I ] ]. intros x w Dx G. rewrite PTree.gsspec in G. destruct (peq x id) as [-> | Ne]; [ | exact (K _ _ Dx G) ].
      injection G as <-. rewrite Dx in Hw. cbn [negb orb] in Hw. destruct L as (L & _). eapply aok_ok; eassumption.
    - apply andb_prop in Hw as (Hw1 & Hw2). apply andb_prop in N as (N1 & N2). destruct (IHX1 N1 Hw1 L T K) as (-> & K1 & _). exact (IHX2 N2 Hw2 L T K1).
    - apply andb_prop in Hw as (Hw1 & _). apply andb_prop in N as (N1 & _). exact (IHX N1 Hw1 L T K).
    - apply andb_prop in Hw as (Hw1 & Hw2). apply andb_prop in N as (N1 & N2). destruct b; [ exact (IHX N1 Hw1 L T K) | exact (IHX N2 Hw2 L T K) ].
    - apply andb_prop in Hw as (Hw1 & Hw2). split; [ reflexivity | split; [ exact K | ] ]. cbn [Rk]. split; [ | exact Hw2 ]. destruct L as (L & _). eapply aok_ok; eassumption.
  Qed.
  Theorem fun_ok : forall f m vargs t m' vres, fn_vars f = [] -> small (fn_return f) = true -> nocall (fn_body f) = true -> pw D (fn_body f) = true -> TabDef.TABS ge m ->
    (forall i x v, nth_error (map fst (fn_params f)) i = Some x -> nth_error vargs i = Some v -> D x = true -> okv v) ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> m' = m /\ okv vres.
  Proof.
    intros f m vargs t m' vres Nv Rt N H T A X. inv X.
    match goal with C : function_entry2 _ _ _ _ _ _ _ |- _ => inv C end.
    match goal with C : alloc_variables _ _ _ _ _ _ |- _ => rewrite Nv in C; inv C end.
    match goal with C : Mem.free_list _ _ = Some _ |- _ => cbn in C; injection C as <- end.
    match goal with C : bind_parameter_temps _ _ _ = Some ?q |- _ => rename C into Hbp; rename q into le1 end.
    match goal with C : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename C into Xb end.
    assert (K : Dok le1).
    { intros x v Dx G. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp G) as [Hu | (i & Hi & Hvi)].
      - apply MtxfBody.create_undef_temps_get in Hu. left. exact Hu.
      - exact (A i x v Hi Hvi Dx). }
    destruct (pw_nc _ _ _ _ _ _ _ _ Xb N H (conj (PTree.gempty _ _) (conj (PTree.gempty _ _) (PTree.gempty _ _))) T K) as (-> & _ & R).
    split; [ reflexivity | ]. match goal with C : outcome_result_value ?o _ _ _ |- _ => rename C into O; destruct o as [ | | | [[v ty]|] ] end; cbn [outcome_result_value] in O;
      try contradiction; try (destruct (fn_return f); try contradiction; discriminate Rt).
    destruct O as (_ & O). destruct R as (R1 & R2). exact (ok_cast _ _ _ _ _ R1 R2 Rt O).
  Qed.
End PURE.

Section LINK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Lemma cam_i : forall g f b fd, (prog_defmap camera.prog) ! g = Some (Gfun (Internal f)) -> Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros g f b fd Q. exact (find_int lp H12 _ 34%nat g f b fd eq_refl Q). Qed.
  Lemma dance_val : forall b fd, Genv.find_symbol ge camera._determine_dance_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m vargs t m' vres, TabDef.TABS ge m -> eval_funcall function_entry2 ge m fd vargs t m' vres -> m' = m /\ okv vres.
  Proof.
    intros b fd S F m vargs t m' vres T X. rewrite (cam_i camera._determine_dance_cutscene camera.f_determine_dance_cutscene b fd ltac:(vm_compute; reflexivity) S F) in X.
    refine (fun_ok ge (mD D_dance) camera.f_determine_dance_cutscene m vargs t m' vres eq_refl ltac:(vm_compute; reflexivity) eq_refl pw_dance T _ X).
    intros i x v Hi _ Dx. exfalso. destruct i as [| [| i]]; cbn in Hi; try discriminate Hi. injection Hi as <-. vm_compute in Dx. discriminate Dx.
  Qed.
  Lemma open_val : forall b fd, Genv.find_symbol ge camera._open_door_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m vargs t m' vres, TabDef.TABS ge m -> Forall okv vargs -> eval_funcall function_entry2 ge m fd vargs t m' vres -> m' = m /\ okv vres.
  Proof.
    intros b fd S F m vargs t m' vres T A X. rewrite (cam_i camera._open_door_cutscene camera.f_open_door_cutscene b fd ltac:(vm_compute; reflexivity) S F) in X.
    refine (fun_ok ge (mD D_open) camera.f_open_door_cutscene m vargs t m' vres eq_refl ltac:(vm_compute; reflexivity) eq_refl pw_open T _ X).
    intros i x v _ Hv _. exact (proj1 (Forall_forall _ _) A v (nth_error_In _ _ Hv)).
  Qed.
  Lemma calls_ok : Calls ge.
  Proof.
    intros e le m a al vf fd targs tres cc vargs t m' vres H L2 L3 T Cl Ev El F Ty X. destruct a as [ | | | | g tg | | | | | | | | | ]; try discriminate H.
    destruct tg as [ | | | | | | ta tr c0 | | ]; try discriminate H. cbn [cok] in H. inv Cl. apply orb_prop in H as [H | H].
    - apply Pos.eqb_eq in H. subst g. destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev L2) as (bf & Sy & ->). exact (dance_val bf fd Sy F m vargs t m' vres T X).
    - apply andb_prop in H as (H & Ha). apply Pos.eqb_eq in H. subst g. destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev L3) as (bf & Sy & ->).
      refine (open_val bf fd Sy F m vargs t m' vres T _ X).
      assert (Q : fd = Internal camera.f_open_door_cutscene) by exact (cam_i camera._open_door_cutscene camera.f_open_door_cutscene bf fd ltac:(vm_compute; reflexivity) Sy F).
      subst fd. cbn in Ty. injection Ty as <- <- <-.
      assert (A1 : forall a v w, karg a = true -> eval_expr ge e le m a v -> sem_cast v (typeof a) tuchar m = Some w -> okv w).
      { intros a v w Ka Xa C. destruct a; try discriminate Ka. cbn [karg] in Ka. apply andb_prop in Ka as (K1 & K2). destruct (type_eq t0 tint) as [-> | ]; [ | discriminate K2 ].
        inv Xa; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. refine (ok_cast _ _ _ _ _ (or_intror (ex_intro _ _ (conj eq_refl K1))) _ _ C); vm_compute; reflexivity. }
      inv El. cbn [forallb] in Ha. apply andb_prop in Ha as (Ka1 & Ha). match goal with C : eval_exprlist _ _ _ _ _ _ _ |- _ => inv C end.
      cbn [forallb] in Ha. apply andb_prop in Ha as (Ka2 & Ha). match goal with C : eval_exprlist _ _ _ _ _ _ _ |- _ => inv C end.
      constructor; [ eapply (A1 _ _ _ Ka1); eassumption | constructor; [ eapply (A1 _ _ _ Ka2); eassumption | constructor ] ].
  Qed.
  Theorem rest_val : forall p c q z r w, g_parts = Some (p, c, q, z, r, w) -> forall e le m t le' m' out, exec_stmt function_entry2 ge e le m r t le' m' out ->
    loc_ok e -> TabDef.TABS ge m -> Dok (mD D_get) le -> m' = m /\ Dok (mD D_get) le'.
  Proof.
    intros p c q z r w E e le m t le' m' out X L T K. pose proof pw_get as P. rewrite E in P.
    destruct (pw_ok ge (mD D_get) calls_ok _ _ _ _ _ _ _ _ X P L T K) as (A & B & _). exact (conj A B).
  Qed.
End LINK.
