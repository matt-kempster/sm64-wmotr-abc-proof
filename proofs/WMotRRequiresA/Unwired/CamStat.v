(* ======================================================================= *)
(* CamStat.v -- CamStatTab's walk is sound: a walked statement stores        *)
(* nothing and leaves values of CLIST (or undefined) in the temporaries D.   *)
(*   open_val, dance_val   the two functions get_cutscene_from_mario_status  *)
(*                         calls return a value of CLIST or none             *)
(*   rest_val              so does its body after sObjectCutscene is read    *)
(*   get_val    so it returns Camera.cutscene if that is not 0, else a       *)
(*              value of CLIST or the one sObjectCutscene held (O)          *)
(* CAMERA UB (for tools/ub_sites.py): open_door_cutscene returns an           *)
(* uninitialized value (camera.c:5104, `s16 result'): Mario neither pulls     *)
(* nor pushes a door.  Clight is stuck there; `undefined' above is that.     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamStatTab CamLeft.
From SM64.Proofs Require MathGeomGated ObjHelpersBodies MtxfBody.
From SM64.Proofs.WMotRRequiresA Require TabDef Tabs.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Lemma inl_ext0 : forall n, inl n = true -> Int.zero_ext 8 n = n /\ Int.sign_ext 16 n = n.
Proof.
  intros n H. unfold inl in H. apply existsb_exists in H as (z & I & E). apply Z.eqb_eq in E. rewrite <- (Int.repr_unsigned n), E. clear E n.
  assert (A : forallb (fun z => Int.eq (Int.zero_ext 8 (Int.repr z)) (Int.repr z) && Int.eq (Int.sign_ext 16 (Int.repr z)) (Int.repr z)) CLIST = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) A z I) as B. cbv beta in B. apply andb_prop in B as (B1 & B2). split; apply Int.same_if_eq; assumption.
Qed.
Lemma ext_byte : forall n, Int.zero_ext 8 n = n -> Int.sign_ext 16 n = n.
Proof.
  intros n H. rewrite <- H at 1. apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_sign_ext by lia.
  rewrite <- H at 2. rewrite !Int.bits_zero_ext by (try destruct (zlt i 16); change Int.zwordsize with 32 in *; lia).
  destruct (zlt i 16); [ reflexivity | ]. rewrite !zlt_false by lia. reflexivity.
Qed.
(* ---- inversion of the statements read by hand ---- *)
Section KIT.
  Variable ge : genv.
  Notation X := (exec_stmt function_entry2 ge).
  Lemma sq_i : forall e le m a b t le' m' out, X e le m (Ssequence a b) t le' m' out ->
    (exists t1 le1 m1 t2, X e le m a t1 le1 m1 Out_normal /\ X e le1 m1 b t2 le' m' out) \/ (X e le m a t le' m' out /\ out <> Out_normal).
  Proof. intros e le m a b t le' m' out H. inv H; [ left; eauto 8 | right; auto ]. Qed.
  Lemma st_i : forall e le m x a t le' m' out, X e le m (Sset x a) t le' m' out -> exists v, eval_expr ge e le m a v /\ le' = PTree.set x v le /\ m' = m /\ out = Out_normal.
  Proof. intros e le m x a t le' m' out H. inv H. eauto. Qed.
  Lemma if_i : forall e le m c a b t le' m' out, X e le m (Sifthenelse c a b) t le' m' out ->
    exists v z, eval_expr ge e le m c v /\ bool_val v (typeof c) m = Some z /\ X e le m (if z then a else b) t le' m' out.
  Proof. intros e le m c a b t le' m' out H. inv H. eauto. Qed.
  Lemma sk_i : forall e le m t le' m' out, X e le m Sskip t le' m' out -> le' = le /\ m' = m /\ out = Out_normal.
  Proof. intros e le m t le' m' out H. inv H. auto. Qed.
  Lemma gv_i : forall e le m x ty ch v, eval_expr ge e le m (Evar x ty) v -> e ! x = None -> access_mode ty = By_value ch ->
    exists b, Genv.find_symbol ge x = Some b /\ Mem.load ch m b 0 = Some v.
  Proof.
    intros e le m x ty ch v H N A. inv H. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L; [ congruence | ] end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof] in *; try congruence end.
    match goal with E : access_mode ty = By_value _ |- _ => rewrite A in E; injection E as <- end. eauto.
  Qed.
  Lemma bin_i : forall e le m op a b ty v, eval_expr ge e le m (Ebinop op a b ty) v -> exists x y, eval_expr ge e le m a x /\ eval_expr ge e le m b y
    /\ sem_binary_operation (genv_cenv ge) op x (typeof a) y (typeof b) m = Some v.
  Proof. intros e le m op a b ty v H. inv H; [ eauto | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma ca_i : forall e le m a ty v, eval_expr ge e le m (Ecast a ty) v -> exists x, eval_expr ge e le m a x /\ sem_cast x (typeof a) ty m = Some v.
  Proof. intros e le m a ty v H. inv H; [ eauto | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma ci_i : forall e le m n ty v, eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
  Proof. intros e le m n ty v H. inv H; [ reflexivity | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
End KIT.
(* a load of a byte is a byte *)
Lemma byte_ext : forall m b z n, Mem.load Mint8unsigned m b z = Some (Vint n) -> Int.zero_ext 8 n = n.
Proof. intros m b z n L. pose proof (Mem.load_cast _ _ _ _ _ L) as Q. cbn in Q. injection Q as Q. symmetry. exact Q. Qed.
Lemma byte_int : forall m b z v, Mem.load Mint8unsigned m b z = Some v -> v = Vundef \/ exists n, v = Vint n /\ Int.zero_ext 8 n = n.
Proof.
  intros m b z v L. pose proof (Mem.load_cast _ _ _ _ _ L) as Q. pose proof (Mem.load_type _ _ _ _ _ L) as T. destruct v; cbn in Q, T; try discriminate Q; try contradiction; [ auto | right ].
  injection Q as Q. eauto.
Qed.
Lemma bbyte : forall n (H : Int.zero_ext 8 n = n) ce m m1 k v z, Int.zero_ext 8 k = k -> sem_binary_operation ce Oeq (Vint n) tuchar (Vint k) tint m = Some v -> bool_val v tint m1 = Some z -> z = Int.eq n k.
Proof.
  intros n _ ce m m1 k v z _ H B. change (Some (Val.of_bool (Int.eq n k)) = Some v) in H. injection H as <-. destruct (Int.eq n k); vm_compute in B; congruence.
Qed.

Definition g_rest : statement := match g_parts with Some (_, _, _, _, r, _) => r | None => Sskip end.
Notation CUTV := (Etempvar camera._cutscene tuchar).
Definition g_door : expr := Efield (Ederef (Etempvar camera._c (tptr (Tstruct camera._Camera noattr))) (Tstruct camera._Camera noattr)) camera._doorStatus tuchar.
Lemma g_eq : fn_body camera.f_get_cutscene_from_mario_status =
  Ssequence (Ssequence (Sset camera._t'40 (cutf camera._c)) (Sset camera._cutscene (Ecast (Etempvar camera._t'40 tuchar) tuchar)))
    (Ssequence (Sifthenelse (Ebinop Oeq CUTV (Econst_int (Int.repr 0) tint) tint)
       (Ssequence (Ssequence (Sset camera._t'39 (Evar OBJC tuchar)) (Sset camera._cutscene (Ecast (Etempvar camera._t'39 tuchar) tuchar)))
          (Ssequence (Sassign (Evar OBJC tuchar) (Econst_int (Int.repr 0) tint)) g_rest)) Sskip)
       (Ssequence (Sassign g_door (Econst_int (Int.repr 0) tint)) (Sreturn (Some CUTV)))).
Proof. vm_compute. reflexivity. Qed.
Lemma g_norm : noret g_rest = true /\ exists p c q z w, g_parts = Some (p, c, q, z, g_rest, w).
Proof. split; [ vm_compute; reflexivity | ]. unfold g_rest. destruct g_parts as [[[[[[p c] q] z] r] w]|] eqn:E; [ repeat eexists | vm_compute in E; discriminate E ]. Qed.
(* only _cutscene is set when the rest starts *)
Lemma g_temps : forallb (fun t => negb (mem_idf t (map fst (fn_params camera.f_get_cutscene_from_mario_status)))) D_get = true /\ mD D_get camera._t'40 = false /\ mD D_get camera._t'39 = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma obj_tab : ~ In OBJC TabDef.tab_ids.
Proof.
  intros H. assert (E : mem_idf OBJC TabDef.tab_ids = false) by (vm_compute; reflexivity). rewrite (In_mem_idf _ _ H) in E. discriminate E.
Qed.
(* O: the byte sObjectCutscene held, the one value outside CLIST *)
Section ANY.
Variable O : int.
Hypothesis HO : Int.zero_ext 8 O = O.
Definition okn (n : int) : Prop := inl n = true \/ n = O.
Definition okv (v : val) : Prop := v = Vundef \/ exists n, v = Vint n /\ okn n.
Lemma inl_ext : forall n, okn n -> Int.zero_ext 8 n = n /\ Int.sign_ext 16 n = n.
Proof. intros n [H | ->]; [ exact (inl_ext0 n H) | exact (conj HO (ext_byte O HO)) ]. Qed.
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
  destruct Q as (d & _ & I & n & -> & In0). pose proof (Tabs.tabs_cell ge m DTAB b z _ T Ht S I) as C. cbn in C. right. exists (Int.zero_ext 8 n). split; [ congruence | left; exact In0 ].
Qed.

Section PURE.
  Variable ge : genv.
  Variable D : ident -> bool.
  Definition Dok (le : temp_env) : Prop := forall t v, D t = true -> le ! t = Some v -> okv v.
  Lemma aok_ok : forall e le m, e ! DTAB = None -> TabDef.TABS ge m -> Dok le -> forall a v, aok D a = true -> eval_expr ge e le m a v -> okv v.
  Proof.
    intros e le m Ne T K. induction a; intros v H X; try discriminate H; cbn [aok] in H.
    - inv X; [ right; eexists; split; [ reflexivity | left; exact H ] | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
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
    split; [ reflexivity | ]. match goal with C : outcome_result_value ?o _ _ _ |- _ => rename C into Or; destruct o as [ | | | [[v ty]|] ] end; cbn [outcome_result_value] in Or;
      try contradiction; try (destruct (fn_return f); try contradiction; discriminate Rt).
    destruct Or as (_ & Or). destruct R as (R1 & R2). exact (ok_cast _ _ _ _ _ R1 R2 Rt Or).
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
        inv Xa; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. refine (ok_cast _ _ _ _ _ (or_intror (ex_intro _ _ (conj eq_refl (or_introl K1)))) _ _ C); vm_compute; reflexivity. }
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

  (* its body, cut (g_parts): c->cutscene is not 0 and comes back, or it is 0 and the object's or one of CLIST does *)
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + cf_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Notation cp := (Vptr cb (Ptrofs.repr co)).
  Theorem get_val : forall b fd, Genv.find_symbol ge camera._get_cutscene_from_mario_status = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vres c, eval_funcall function_entry2 ge m fd [cp] t m' vres -> TabDef.TABS ge m ->
    (forall g b, Genv.find_symbol ge g = Some b -> Plt b (Mem.nextblock m)) -> Plt cb (Mem.nextblock m) ->
    Mem.load Mint8unsigned m cb (co + 48) = Some (Vint c) -> (forall bo, Genv.find_symbol ge OBJC = Some bo -> Mem.load Mint8unsigned m bo 0 = Some (Vint O)) ->
    exists n, vres = Vint n /\ if Int.eq c Int.zero then okn n else n = c.
  Proof.
    intros b fd S F m t m' vres c X T Vg Vc Lc Lo.
    rewrite (cam_i camera._get_cutscene_from_mario_status camera.f_get_cutscene_from_mario_status b fd ltac:(vm_compute; reflexivity) S F) in X. inv X.
    match goal with C : function_entry2 _ _ _ _ _ _ _ |- _ => inv C end.
    match goal with Ha : alloc_variables _ _ ?a _ ?b ?c |- _ => rename Ha into Hav; rename b into e1; rename c into m1 end.
    match goal with C : bind_parameter_temps _ _ _ = Some ?q |- _ => rename C into Hbp; rename q into le1 end.
    match goal with C : exec_stmt _ _ _ _ _ _ _ ?l ?q ?o |- _ => rename C into Xb; rename l into lef; rename q into mf; rename o into outf end.
    match goal with C : outcome_result_value _ _ _ _ |- _ => rename C into O0 end.
    assert (Ka : forall b ch z, Plt b (Mem.nextblock m) -> Mem.load ch m1 b z = Mem.load ch m b z).
    { intros b0 ch z L. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (av_unchanged_on ge (fun _ _ => True) _ _ _ _ _ Hav)); [ exact L | intros; exact I ]. }
    assert (T1 : TabDef.TABS ge m1) by (revert T; apply TabDef.tabs_keep; intros b0 ch z (g & _ & Sg); exact (Ka _ _ _ (Vg _ _ Sg))).
    rewrite <- (Ka cb _ _ Vc) in Lc.
    assert (Lo1 : forall bo, Genv.find_symbol ge OBJC = Some bo -> Mem.load Mint8unsigned m1 bo 0 = Some (Vint O)) by (intros bo Sb; rewrite (Ka _ _ _ (Vg _ _ Sb)); exact (Lo bo Sb)).
    assert (Ne : forall g, mem_idf g (map fst (fn_vars camera.f_get_cutscene_from_mario_status)) = false -> e1 ! g = None).
    { intros g N. rewrite (av_unbound ge _ _ _ _ _ Hav g (inl_id_notin _ _ N)). apply PTree.gempty. }
    assert (Le : le1 ! camera._c = Some cp /\ forall x v, mD D_get x = true -> le1 ! x = Some v -> v = Vundef).
    { split; [ cbn in Hbp; injection Hbp as <-; reflexivity | ]. intros x v Dx G. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp G) as [Hu | (i & Hi & _)]; [ exact (MtxfBody.create_undef_temps_get _ _ _ Hu) | exfalso ].
      apply nth_error_In in Hi. apply In_mem_idf in Hi. unfold mD in Dx. apply existsb_exists in Dx as (y & Iy & Ey). apply Pos.eqb_eq in Ey. subst y.
      pose proof (proj1 (forallb_forall _ _) (proj1 g_temps) x Iy) as Q. cbv beta in Q. rewrite Hi in Q. discriminate Q. }
    destruct Le as (Lcp & Lu). clear Hbp Hav Ka S F Lo T.
    rewrite g_eq in Xb. remember g_rest as gr eqn:Egr.
    apply sq_i in Xb as [(ta & lea & ma & tb & Xa & Xb) | (Xa & N)].
    2: { exfalso. apply sq_i in Xa as [(? & ? & ? & ? & Xa & Xa') | (Xa & N')]; [ apply st_i in Xa' as (? & _ & _ & _ & ->) | apply st_i in Xa as (? & _ & _ & _ & ->) ]; congruence. }
    apply sq_i in Xa as [(? & ? & ? & ? & Xa & Xa') | (_ & N)]; [ | congruence ].
    apply st_i in Xa as (v0 & V0 & -> & -> & _). apply st_i in Xa' as (v1 & V1 & -> & -> & _).
    apply (cut_read lp H12 cb co HSZ Hgcb _ Vc) in V0; [ | exact Lcp ]. rewrite Lc in V0. injection V0 as <-.
    apply ca_i in V1 as (v2 & V2 & C2). apply (tv_inv _ _ _ _ _ _ _ (Vint c)) in V2; [ | apply PTree.gss ]. subst v2. cbn in C2. rewrite (byte_ext _ _ _ _ Lc) in C2. injection C2 as <-.
    set (lz2 := PTree.set camera._cutscene (Vint c) (PTree.set camera._t'40 (Vint c) le1)) in *.
    (* what the if leaves in _cutscene *)
    assert (Q : exists le3 m3 t3 out3 v, exec_stmt function_entry2 ge e1 le3 m3 (Ssequence (Sassign g_door (Econst_int (Int.repr 0) tint)) (Sreturn (Some CUTV))) t3 lef mf out3 /\ outf = out3
      /\ (forall w, le3 ! camera._cutscene = Some w -> v = w) /\ (if Int.eq c Int.zero then okv v else v = Vint c)).
    { apply sq_i in Xb as [(tc & lec & mc & td & Xi & Xw) | (Xi & N)].
      - exists lec, mc, td, outf. apply if_i in Xi as (vb & bz & Eb & Bb & Xi).
        apply bin_i in Eb as (xl & xr & Ex & Ey & Op). apply ci_i in Ey. apply (tv_inv _ _ _ _ _ _ _ (Vint c)) in Ex; [ | apply PTree.gss ]. subst xl xr. cbn [typeof] in Op.
        apply (bbyte c (byte_ext _ _ _ _ Lc) _ _ m1 _ _ bz eq_refl Op) in Bb. subst bz. change (Int.repr 0) with Int.zero in *. destruct (Int.eq c Int.zero).
        + apply sq_i in Xi as [(? & ? & ? & ? & X1 & Xi) | (_ & N)]; [ | congruence ]. apply sq_i in X1 as [(? & ? & ? & ? & X1 & X1') | (_ & N)]; [ | congruence ].
          apply st_i in X1 as (o1 & V1 & -> & -> & _). apply st_i in X1' as (o2 & V2 & -> & -> & _).
          apply (gv_i _ _ _ _ _ _ Mint8unsigned) in V1 as (bo & So & L1); [ | apply Ne; vm_compute; reflexivity | reflexivity ]. rewrite (Lo1 bo So) in L1. injection L1 as <-.
          apply ca_i in V2 as (o3 & V3 & C3). apply (tv_inv _ _ _ _ _ _ _ (Vint O)) in V3; [ | apply PTree.gss ]. subst o3. cbn in C3. rewrite HO in C3. injection C3 as <-.
          apply sq_i in Xi as [(? & lx & m4 & ? & X1 & Xi) | (_ & N)]; [ | congruence ].
          assert (St0 : exists w, Mem.store Mint8unsigned m1 bo 0 w = Some m4 /\ lx = PTree.set camera._cutscene (Vint O) (PTree.set camera._t'39 (Vint O) lz2)).
          { inv X1. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L; [ exfalso; rewrite Ne in *; [ discriminate | vm_compute; reflexivity ] | ] end.
            match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; try am_no end. match goal with E : access_mode _ = _ |- _ => injection E as <- end.
            match goal with A : Genv.find_symbol _ OBJC = Some ?q |- _ => assert (q = bo) by congruence; subst q end. cbn [Mem.storev] in *. eexists. split; [ eassumption | reflexivity ]. }
          destruct St0 as (w0 & St0 & ->). subst gr. destruct (proj2 g_norm) as (p & c0 & q & z & w & Eg).
          assert (Tm : TabDef.TABS ge m4).
          { refine (TabDef.tabs_store ge _ _ _ _ _ _ St0 _ T1). intros (g & Ig & Sg). rewrite (Genv.genv_vars_inj ge _ _ Sg So) in Ig. exact (obj_tab Ig). }
          assert (Dk : Dok (mD D_get) (PTree.set camera._cutscene (Vint O) (PTree.set camera._t'39 (Vint O) lz2))).
          { intros xx vv Dx G. rewrite PTree.gsspec in G. destruct (peq xx camera._cutscene); [ injection G as <-; right; eexists; split; [ reflexivity | right; reflexivity ] | ].
            rewrite PTree.gsspec in G. destruct (peq xx camera._t'39) as [-> | ]; [ rewrite (proj2 (proj2 g_temps)) in Dx; discriminate Dx | ]. unfold lz2 in G.
            rewrite PTree.gsspec in G. destruct (peq xx camera._cutscene); [ contradiction | ].
            rewrite PTree.gsspec in G. destruct (peq xx camera._t'40) as [-> | ]; [ rewrite (proj1 (proj2 g_temps)) in Dx; discriminate Dx | ]. left. exact (Lu _ _ Dx G). }
          assert (Lk : loc_ok e1) by (split; [ | split ]; apply Ne; vm_compute; reflexivity).
          destruct (rest_val _ _ _ _ _ _ Eg _ _ _ _ _ _ _ Xi Lk Tm Dk) as (_ & Dk').
          destruct (lec ! camera._cutscene) as [w1|] eqn:Ew; [ exists w1 | exists Vundef ]; (split; [ exact Xw | split; [ reflexivity | split; [ intros w2 Q; congruence | ] ] ]).
          * refine (Dk' camera._cutscene w1 _ Ew). vm_compute. reflexivity.
          * left. reflexivity.
        + apply sk_i in Xi as (-> & -> & _). exists (Vint c). split; [ exact Xw | split; [ reflexivity | split; [ | reflexivity ] ] ]. intros w Q. unfold lz2 in Q. rewrite PTree.gss in Q. congruence.
      - (* the if does not fall through: no such run *)
        exfalso. apply if_i in Xi as (? & bz & _ & _ & Xi). destruct bz; [ | apply sk_i in Xi as (_ & _ & ->); congruence ].
        assert (Nr : forall v, outf <> Out_return v).
        { apply (noret_ok _ _ _ _ _ _ _ _ _ Xi). subst gr. cbn [noret]. rewrite (proj1 g_norm). reflexivity. }
        destruct outf as [ | | | v ]; cbn [outcome_result_value] in O0; try contradiction; try congruence; exact (Nr _ eq_refl). }
    destruct Q as (le3 & m3 & t3 & out3 & v & Xw & -> & Vw & Kv).
    apply sq_i in Xw as [(? & le4 & ? & ? & Xw & Xr) | (Xw & N)]; [ | exfalso; inv Xw; congruence ].
    assert (le4 = le3) by (inv Xw; reflexivity). subst le4. inv Xr. cbn [outcome_result_value typeof] in O0. destruct O0 as (_ & O0).
    match goal with E : eval_expr _ _ _ _ CUTV ?u |- _ => assert (u = v) by (inv E; [ symmetry; apply Vw; assumption | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]); subst u end.
    destruct (Int.eq c Int.zero).
    - destruct Kv as [-> | (n & -> & On)]; [ cbn in O0; discriminate O0 | ]. cbn in O0. rewrite (proj1 (inl_ext n On)) in O0. injection O0 as <-. eauto.
    - subst v. cbn in O0. rewrite (byte_ext _ _ _ _ Lc) in O0. injection O0 as <-. eauto.
  Qed.
End LINK.
End ANY.
