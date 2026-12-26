(* ====================================================================== *)
(* LandSim (GOAL 2): from a memory with TABS, every run of the real         *)
(* act_freefall_land is a run of LandTab.fl_fn, the same generated bodies   *)
(* with the table's loads computed (fl_run).  The table stays as it is up   *)
(* to its last load: the only call before it is should_begin_sliding,       *)
(* which stores nothing (sbs_mem), and the stores go to gMarioStates.       *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_moving level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue MarioModel.LinkedTwelve Interp.SymJoin.
From SM64.Proofs Require NpcDialogBody MarioStepSurface.
From SM64.Proofs.WMotRRequiresA Require Import FrameSplit Tabs LandTab.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- expressions read only the temporaries they name ---- *)
Lemma ev_agree : forall (ge : genv) e (P : ident -> bool) le le' m,
  (forall x, P x = true -> le ! x = le' ! x) ->
  (forall a v, eval_expr ge e le m a v -> forallb P (etemps a) = true -> eval_expr ge e le' m a v)
  /\ (forall a b o bf, eval_lvalue ge e le m a b o bf -> forallb P (etemps a) = true -> eval_lvalue ge e le' m a b o bf).
Proof.
  intros ge e P le le' m A.
  apply (eval_expr_lvalue_ind ge e le m
    (fun a v => forallb P (etemps a) = true -> eval_expr ge e le' m a v)
    (fun a b o bf => forallb P (etemps a) = true -> eval_lvalue ge e le' m a b o bf));
    intros; cbn [etemps] in *; try (econstructor; eauto; fail).
  - match goal with H : forallb P [_] = true |- _ => cbn in H; apply andb_prop in H as [H _]; rewrite (A _ H) in * end.
    constructor; assumption.
  - match goal with H : forallb P (_ ++ _) = true |- _ => rewrite forallb_app in H; apply andb_prop in H as [? ?] end.
    econstructor; eauto.
Qed.
Lemma evl_agree : forall (ge : genv) e (P : ident -> bool) le le' m l tl vl,
  (forall x, P x = true -> le ! x = le' ! x) ->
  eval_exprlist ge e le m l tl vl -> forallb (fun a => forallb P (etemps a)) l = true ->
  eval_exprlist ge e le' m l tl vl.
Proof.
  intros ge e P le le' m l tl vl A H. induction H; intros F; [constructor |].
  cbn [forallb] in F. apply andb_prop in F as [F1 F2].
  econstructor; [exact (proj1 (ev_agree ge e P le le' m A) _ _ H F1) | eassumption | exact (IHeval_exprlist F2)].
Qed.

Lemma evar_fn : forall (ge : genv) le m f tl rt cc v,
  eval_expr ge empty_env le m (Evar f (Tfunction tl rt cc)) v ->
  exists b, Genv.find_symbol ge f = Some b /\ v = Vptr b Ptrofs.zero.
Proof.
  intros ge le m f tl rt cc v H. inv H.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
  - match goal with He : empty_env ! _ = Some _ |- _ => unfold empty_env in He; rewrite PTree.gempty in He; discriminate He end.
  - eexists; split; [eassumption |].
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try reflexivity end;
      match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end.
Qed.
Lemma evar_fn_ev : forall (ge : genv) le m f tl rt cc b, Genv.find_symbol ge f = Some b ->
  eval_expr ge empty_env le m (Evar f (Tfunction tl rt cc)) (Vptr b Ptrofs.zero).
Proof.
  intros. eapply eval_Elvalue; [apply eval_Evar_global; [apply PTree.gempty | eassumption] |].
  apply deref_loc_reference. reflexivity.
Qed.

Lemma agg_tmp : forall (ge : genv) e le m p tp sid att loc o0,
  eval_expr ge e le m (Ederef (Etempvar p tp) (Tstruct sid att)) (Vptr loc o0) -> le ! p = Some (Vptr loc o0).
Proof.
  intros ge e le m p tp sid att loc o0 H. inv H.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _, Hd : deref_loc _ _ _ _ _ _ |- _ =>
    apply deref_loc_aggregate_eq in Hd as [-> ->]; [| right; reflexivity];
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in Hl; exact Hl end.
Qed.

(* ---- statements that set nothing ---- *)
Fixpoint nset (s : statement) : bool :=
  match s with
  | Sskip | Sreturn _ => true
  | Scall None _ _ => true
  | Ssequence a b | Sifthenelse _ a b => nset a && nset b
  | _ => false end.
Lemma keep_exec : forall (ge : genv) e (P : ident -> bool) le' s le m t le1 m1 out,
  exec_stmt function_entry2 ge e le m s t le1 m1 out ->
  (forall x, P x = true -> le ! x = le' ! x) ->
  nset s = true -> forallb P (uses s) = true ->
  le1 = le /\ exec_stmt function_entry2 ge e le' m s t le' m1 out.
Proof.
  intros ge e P le' s le m t le1 m1 out H.
  induction H; intros A N U; cbn [nset uses] in N, U; try discriminate N.
  - split; [reflexivity | constructor].
  - destruct optid; [discriminate N |]. rewrite forallb_app in U. apply andb_prop in U as [U1 U2].
    split; [reflexivity |].
    eapply exec_Scall with (optid := None); try eassumption.
    + exact (proj1 (ev_agree ge e P le le' m A) _ _ ltac:(eassumption) U1).
    + apply (evl_agree ge e P le le' m _ _ _ A); [eassumption |].
      apply forallb_forall. intros a0 Ha. apply forallb_forall. intros x Hx.
      apply (proj1 (forallb_forall _ _) U2). apply in_flat_map. exists a0. split; assumption.
  - apply andb_prop in N as [N1 N2]. rewrite forallb_app in U. apply andb_prop in U as [U1 U2].
    destruct (IHexec_stmt1 A N1 U1) as (-> & X1). destruct (IHexec_stmt2 A N2 U2) as (-> & X2).
    split; [reflexivity | econstructor; eassumption].
  - apply andb_prop in N as [N1 N2]. rewrite forallb_app in U. apply andb_prop in U as [U1 U2].
    destruct (IHexec_stmt A N1 U1) as (-> & X1). split; [reflexivity | eapply exec_Sseq_2; eassumption].
  - apply andb_prop in N as [N1 N2]. rewrite !forallb_app in U. apply andb_prop in U as [U1 U2].
    apply andb_prop in U2 as [U2 U3].
    destruct (IHexec_stmt A ltac:(destruct b; assumption) ltac:(destruct b; assumption)) as (-> & X1).
    split; [reflexivity |]. econstructor; [exact (proj1 (ev_agree ge e P le le' m A) _ _ H U1) | eassumption | exact X1].
  - split; [reflexivity | constructor].
  - split; [reflexivity | constructor].
    exact (proj1 (ev_agree ge e P le le' m A) _ _ ltac:(eassumption) U).
Qed.

(* ---- should_begin_sliding stores nothing ---- *)
Fixpoint pcs (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sreturn _ => true
  | Scall _ (Evar f (Tfunction _ _ _)) _ => Pos.eqb f mario._mario_facing_downhill
  | Ssequence a b | Sifthenelse _ a b => pcs a && pcs b
  | _ => false end.
Lemma pcs_sbs : pcs (fn_body MVA.f_should_begin_sliding) = true. Proof. vm_compute. reflexivity. Qed.
Lemma down_pure : fn_vars mario.f_mario_facing_downhill = nil
  /\ MarioStepSurface.pure_chk (fn_body mario.f_mario_facing_downhill) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dm_down_ls : (prog_defmap mario.prog) ! mario._mario_facing_downhill
  = Some (Gfun (Internal mario.f_mario_facing_downhill)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_sbs : (prog_defmap MVA.prog) ! MVA._should_begin_sliding = Some (Gfun (Internal MVA.f_should_begin_sliding)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_clc : (prog_defmap MVA.prog) ! MVA._common_landing_cancels = Some (Gfun (Internal MVA.f_common_landing_cancels)).
Proof. vm_compute. reflexivity. Qed.

(* the table struct's layout *)
Lemma land_fo : forallb (fun x => match fo_of (prog_comp_env MVA.prog) MVA._LandingAction (fst x) with
  | Some (d, Full) => Z.eqb d (fst (snd x)) | _ => false end) land_cells = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gms_no_tab : existsb (Pos.eqb level_update._gMarioStates) tab_l = false.
Proof. vm_compute. reflexivity. Qed.

Definition okm (x : ident) : bool := Pos.eqb x MVA._m || Pos.eqb x MVA._t'1.

Section SIM.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables bt bj : block.
Hypothesis Hbt : Genv.find_symbol G MVA._sFreefallLandAction = Some bt.
Hypothesis Hbj : Genv.find_symbol G MVA._set_jumping_action = Some bj.
Local Notation X := (exec_stmt function_entry2 G empty_env).

Lemma res_fd : forall q f fK b fd, linkorder q lp -> (prog_defmap q) ! f = Some (Gfun (Internal fK)) ->
  Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> fd = Internal fK.
Proof.
  intros q f fK b fd LO Hd Hs Hf. destruct (linkorder_resolves_funct lp q f fK LO Hd) as (b' & Hs' & Hf').
  rewrite Hs in Hs'. injection Hs' as <-. rewrite Hf' in Hf. congruence.
Qed.

Lemma pcs_mem : forall s e le m t le1 m1 out, exec_stmt function_entry2 G e le m s t le1 m1 out ->
  e = empty_env -> pcs s = true -> m1 = m.
Proof.
  intros s e le m t le1 m1 out H. induction H; intros Ee P; cbn [pcs] in P; try discriminate P; try reflexivity.
  - subst e. destruct a as [ | | | | g ty | | | | | | | | | ]; try discriminate P.
    destruct ty; try discriminate P. apply Pos.eqb_eq in P. subst g.
    match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply evar_fn in Hv as (b & Hs & ->) end.
    match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
      pose proof (res_fd _ _ _ _ _ (linked12_LO_mario lp H12) dm_down_ls Hs Hf) as -> end.
    eapply NpcDialogBody.pure_funcall_memid; [exact (proj1 down_pure) | exact (proj2 down_pure) | eassumption].
  - apply andb_prop in P as [P1 P2]. rewrite (IHexec_stmt2 Ee P2). exact (IHexec_stmt1 Ee P1).
  - apply andb_prop in P as [P1 _]. exact (IHexec_stmt Ee P1).
  - apply andb_prop in P as [P1 P2]. apply (IHexec_stmt Ee). destruct b; assumption.
Qed.
Lemma sbs_mem : forall m args t m1 v,
  eval_funcall function_entry2 G m (Internal MVA.f_should_begin_sliding) args t m1 v -> m1 = m.
Proof.
  intros m args t m1 v H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MVA.f_should_begin_sliding] in Ha; inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (pcs_mem _ _ _ _ _ _ _ _ Hx eq_refl pcs_sbs) as -> end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end. reflexivity.
Qed.

(* ---- the table's cells ---- *)
Lemma cell_eval : forall le m a z i ty v, TABS G m -> le ! MVA._landingAction = Some (Vptr bt Ptrofs.zero) ->
  cell_of a = Some (z, i, ty) -> eval_expr G empty_env le m a v -> v = Vint i.
Proof.
  intros le m a z i ty v T HL C E.
  destruct a as [ | | | | | | b tb | | | | | b f ty0 | | ]; try discriminate C.
  destruct b as [ | | | | | | p ts | | | | | | | ]; try discriminate C.
  destruct p as [ | | | | | p tp | | | | | | | | ]; try discriminate C.
  cbn [cell_of] in C.
  destruct (Pos.eqb_spec p MVA._landingAction) as [-> |]; [| discriminate C].
  destruct (type_eq ts tyLA) as [-> |]; [| discriminate C].
  destruct ((if type_eq ty0 tuint then true else false) || (if type_eq ty0 tshort then true else false)) eqn:Ty; [| discriminate C].
  cbn [andb] in C. destruct (cellf f) as [[z0 i0] |] eqn:Cf; [| discriminate C].
  destruct (if type_eq ty0 tuint then Z.leb 4 z0 else Z.ltb z0 4) eqn:Tz; [| discriminate C].
  injection C as -> -> ->.
  unfold cellf in Cf. destruct (find (fun x => Pos.eqb (fst x) f) land_cells) as [[f1 zi] |] eqn:Ff; [| discriminate Cf]. injection Cf as ->.
  apply find_some in Ff as (Hin & Ef). apply Pos.eqb_eq in Ef. cbn [fst] in Ef. subst f1.
  pose proof (proj1 (forallb_forall _ _) land_fo _ Hin) as FO. cbn [fst snd] in FO.
  destruct (fo_of (prog_comp_env MVA.prog) MVA._LandingAction f) as [[d bf0] |] eqn:Fo; [| discriminate FO].
  destruct bf0; [| discriminate FO]. apply Z.eqb_eq in FO. subst d.
  apply eval_expr_Efield_load in E as (loc & ofs & bf & Lv & D).
  apply eval_lvalue_Efield_inv in Lv as (o0 & id & att & co & delta & Hb & Hco & Hofs & Hcase).
  destruct Hcase as [(Hty & Hfo) | (Hty & Hfo)]; [| discriminate Hty].
  cbn [typeof] in Hty. injection Hty as <- <-.
  rewrite (fo_of_ext (prog_comp_env MVA.prog) (genv_cenv G) _ _ _ _
             (fun id c H => linkorder_comp_env_extends lp MVA.prog id c (linked12_LO_mov lp H12) H) Fo Hco) in Hfo.
  injection Hfo as <- <-.
  assert (Q : loc = bt /\ o0 = Ptrofs.zero).
  { apply agg_tmp in Hb. rewrite HL in Hb. injection Hb as <- <-. split; reflexivity. }
  destruct Q as (-> & ->). subst ofs.
  destruct (read_freefall G m T bt Hbt) as (L0 & L2 & L4 & L8 & L12 & L16 & L20).
  assert (S0 : Mem.load Mint16signed m bt 0 = Some (Vint (Int.repr 4)))
    by (rewrite Mem.load_int16_signed_unsigned, L0; reflexivity).
  assert (S2 : Mem.load Mint16signed m bt 2 = Some (Vint (Int.repr 5)))
    by (rewrite Mem.load_int16_signed_unsigned, L2; reflexivity).
  destruct (type_eq ty tuint) as [-> | _].
  - unfold land_cells in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <- <-; try discriminate Tz; inv D;
      match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- | Ha : access_mode _ = _ |- _ => discriminate Ha end;
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbv [Mem.loadv] in Hl;
        rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hl by (vm_compute; split; discriminate); congruence end |]).
    destruct Hin.
  - destruct (type_eq ty tshort) as [-> | _]; [| discriminate Ty].
    unfold land_cells in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <- <-; try discriminate Tz; inv D;
      match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- | Ha : access_mode _ = _ |- _ => discriminate Ha end;
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbv [Mem.loadv] in Hl;
        rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hl by (vm_compute; split; discriminate); congruence end |]).
    destruct Hin.
Qed.

Lemma bm_no_tab : ~ tab_blk G bm.
Proof.
  intros (t & Ht & Hs). pose proof (Genv.genv_vars_inj _ _ _ Hs Hbm) as ->.
  apply tab_l_eq in Ht. pose proof gms_no_tab as N.
  assert (Q : existsb (Pos.eqb level_update._gMarioStates) tab_l = true)
    by (apply existsb_exists; eexists; split; [exact Ht | apply Pos.eqb_refl]).
  rewrite Q in N. discriminate N.
Qed.

(* ---- the simulation ---- *)
Definition st (le : temp_env) : Prop :=
  le ! MVA._landingAction = Some (Vptr bt Ptrofs.zero) /\ le ! MVA._setAPressAction = Some (Vptr bj Ptrofs.zero)
  /\ le ! MVA._m = Some (Vptr bm Ptrofs.zero).
Definition ag (le le' : temp_env) : Prop := forall x, okn x = true -> le ! x = le' ! x.

Lemma okn_ne : forall x, okn x = true -> x <> MVA._landingAction /\ x <> MVA._setAPressAction.
Proof.
  intros x H. unfold okn in H. apply andb_prop in H as [A B]. apply negb_true_iff in A, B.
  apply Pos.eqb_neq in A, B. exact (conj A B).
Qed.
Lemma okn_m : okn MVA._m = true. Proof. vm_compute. reflexivity. Qed.
Lemma st_set : forall x v le, okid (Some x) = true -> st le -> st (PTree.set x v le).
Proof.
  intros x v le O (A & B & C). cbn [okid] in O. apply andb_prop in O as [O1 O2].
  destruct (okn_ne _ O1) as (N1 & N2). apply negb_true_iff, Pos.eqb_neq in O2.
  unfold st. rewrite !PTree.gso by congruence. auto.
Qed.
Lemma ag_set : forall x v le le', ag le le' -> ag (PTree.set x v le) (PTree.set x v le').
Proof. intros x v le le' A y Hy. rewrite !PTree.gsspec. destruct (peq y x); [reflexivity | exact (A y Hy)]. Qed.

Lemma asg_tabs : forall le m a1 ty loc ofs bf v m1, le ! MVA._m = Some (Vptr bm Ptrofs.zero) -> m_lhs a1 = true ->
  typeof a1 = ty -> (exists ch, access_mode ty = By_value ch) ->
  eval_lvalue G empty_env le m a1 loc ofs bf -> assign_loc G ty m loc ofs bf v m1 -> TABS G m -> TABS G m1.
Proof.
  intros le m a1 ty loc ofs bf v m1 Hm L _ (ch & Hch) E A T.
  assert (Q : loc = bm).
  { destruct a1 as [ | | | | | | | | | | | b f ty0 | | ]; try discriminate L.
    destruct b as [ | | | | | | p ts | | | | | | | ]; try discriminate L.
    destruct p as [ | | | | | p tp | | | | | | | | ]; try discriminate L.
    destruct ts; try discriminate L. cbn [m_lhs] in L. apply andb_prop in L as [L _]. apply andb_prop in L as [L _].
    apply Pos.eqb_eq in L. subst p.
    apply eval_lvalue_Efield_inv in E as (o0 & id & att & co & delta & Hb & _).
    apply agg_tmp in Hb. rewrite Hm in Hb. injection Hb as <- _. reflexivity. }
  subst loc. inv A.
  - match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => exact (tabs_store _ _ _ _ _ _ _ Hs bm_no_tab T) end.
  - congruence.
  - match goal with Hs : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hs end.
    match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => exact (tabs_store _ _ _ _ _ _ _ Hs bm_no_tab T) end.
Qed.

Theorem inl_sim : forall e le m s t le1 m1 out, exec_stmt function_entry2 G e le m s t le1 m1 out ->
  e = empty_env -> forall s' le', inl s = Some s' -> st le -> ag le le' -> (notab s = true \/ TABS G m) ->
  (out = Out_normal /\ nn s = false /\ (nk s = true -> TABS G m -> TABS G m1) /\ st le1
   /\ exists le1', X le' m s' t le1' m1 Out_normal /\ ag le1 le1')
  \/ (exists v ty, out = Out_return (Some (v, ty)) /\ forall v', sem_cast v ty tint m1 = Some v' ->
        exists le1', X le' m s' t le1' m1 Out_break /\ le1' ! MVA._t'1 = Some v' /\ le1' ! MVA._m = Some (Vptr bm Ptrofs.zero)).
Proof.
  intros e le m s t le1 m1 out H.
  induction H; intros Ee s' lx I S A T; cbn [inl] in I; try discriminate I.
  - (* skip *) injection I as <-. left. split; [reflexivity |]. split; [reflexivity |]. split; [auto |]. split; [exact S |].
    exists lx. split; [constructor | exact A].
  - (* assign *) subst e. destruct (m_lhs a1 && noref a1 && noref a2) eqn:C; [| discriminate I]. injection I as <-.
    apply andb_prop in C as [C N2]. apply andb_prop in C as [L N1].
    left. split; [reflexivity |]. split; [reflexivity |]. split; [| split; [exact S |]].
    + intros _ T1. eapply (asg_tabs le m a1); [exact (proj2 (proj2 S)) | exact L | reflexivity | | eassumption | eassumption | exact T1].
      destruct a1 as [ | | | | | | | | | | | b f ty0 | | ]; try discriminate L.
      destruct b as [ | | | | | | p ts | | | | | | | ]; try discriminate L.
      destruct p as [ | | | | | p tp | | | | | | | | ]; try discriminate L.
      destruct ts; try discriminate L. cbn [m_lhs] in L. apply andb_prop in L as [_ L].
      cbn [typeof]. destruct (access_mode ty0) as [ch | | |] eqn:Am; try discriminate L. exists ch. reflexivity.
    + exists lx. split; [| exact A]. econstructor;
        [exact (proj2 (ev_agree G empty_env okn le lx m A) _ _ _ _ ltac:(eassumption) N1)
        | exact (proj1 (ev_agree G empty_env okn le lx m A) _ _ ltac:(eassumption) N2) | eassumption | eassumption].
  - (* set *) subst e. destruct (okid (Some id)) eqn:O; [| discriminate I].
    left. split; [reflexivity |]. split; [reflexivity |]. split; [auto |]. split; [exact (st_set _ _ _ O S) |].
    exists (PTree.set id v lx). split; [| exact (ag_set _ _ _ _ A)].
    destruct (cell_of a) as [[[z i] ty] |] eqn:C.
    + injection I as <-. destruct T as [T | T]; [cbn [notab] in T; rewrite C in T; discriminate T |].
      rewrite (cell_eval le m a z i ty v T (proj1 S) C ltac:(eassumption)). constructor. constructor.
    + destruct (noref a) eqn:N; [| discriminate I]. injection I as <-. constructor.
      exact (proj1 (ev_agree G empty_env okn le lx m A) _ _ ltac:(eassumption) N).
  - (* call *) subst e. destruct (okid optid && forallb noref al) eqn:C; [| discriminate I].
    apply andb_prop in C as [O N].
    left. split; [reflexivity |]. split; [reflexivity |].
    assert (AL : eval_exprlist G empty_env lx m al tyargs vargs)
      by exact (evl_agree G empty_env okn le lx m _ _ _ A ltac:(eassumption) N).
    split; [| split].
    + intros K T1. cbn [nk] in K. destruct a as [ | | | | g ty | | | | | | | | | ]; try discriminate K.
      cbn [sbs_call] in K. destruct ty; try discriminate K. apply Pos.eqb_eq in K. subst g.
      match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply evar_fn in Hv as (b & Hs & ->) end.
      match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
        pose proof (res_fd _ _ _ _ _ (linked12_LO_mov lp H12) dm_sbs Hs Hf) as -> end.
      match goal with Hc : eval_funcall _ _ _ _ _ _ _ _ |- _ => apply sbs_mem in Hc as -> end. exact T1.
    + destruct optid; [exact (st_set _ _ _ O S) | exact S].
    + exists (set_opttemp optid vres lx). split; [| destruct optid; [exact (ag_set _ _ _ _ A) | exact A]].
      assert (D : (exists p ty, a = Etempvar p ty) \/ (match a with Etempvar _ _ => False | _ => True end))
        by (destruct a; eauto).
      destruct D as [(p & ty & ->) | D].
      * destruct (Pos.eqb_spec p MVA._setAPressAction) as [-> |]; [| discriminate I].
        destruct (type_eq ty (tptr tyAP)) as [-> |]; [| discriminate I]. injection I as <-.
        match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in Hv;
          rewrite (proj1 (proj2 S)) in Hv; injection Hv as <- end.
        eapply exec_Scall; [ match goal with Hc : classify_fun _ = _ |- _ => exact Hc end | exact (evar_fn_ev G lx m _ _ _ _ _ Hbj) | exact AL | eassumption | eassumption | eassumption].
      * assert (I' : (if noref a then Some (Scall optid a al) else None) = Some s')
          by (destruct a; try exact I; destruct D).
        destruct (noref a) eqn:Na; [| discriminate I']. injection I' as <-.
        eapply exec_Scall; [ match goal with Hc : classify_fun _ = _ |- _ => exact Hc end | exact (proj1 (ev_agree G empty_env okn le lx m A) _ _ ltac:(eassumption) Na) | exact AL | eassumption | eassumption | eassumption].
  - (* seq, first normal *)
    destruct (notab s2 || nk s1) eqn:C; [| discriminate I].
    destruct (inl s1) as [a' |] eqn:I1; [| discriminate I]. destruct (inl s2) as [b' |] eqn:I2; [| discriminate I].
    injection I as <-. cbn [notab] in T.
    assert (Ta : notab s1 = true \/ TABS G m)
      by (destruct T as [T | T]; [left; apply andb_prop in T as [T _]; exact T | right; exact T]).
    destruct (IHexec_stmt1 Ee _ _ eq_refl S A Ta) as [(_ & Na & Ka & S1 & le1' & X1 & A1) | (v & ty & Q & _)]; [| discriminate Q].
    assert (Tb : notab s2 = true \/ TABS G m1).
    { apply orb_prop in C as [C | C]; [left; exact C |]. destruct T as [T | T]; [left; apply andb_prop in T as [_ T]; exact T |].
      right. exact (Ka C T). }
    destruct (IHexec_stmt2 Ee _ _ eq_refl S1 A1 Tb) as [(-> & Nb & Kb & S2 & le2' & X2 & A2) | (v & ty & -> & R)].
    + left. split; [reflexivity |]. cbn [nn nk]. rewrite Na, Nb. split; [reflexivity |].
      split; [| split; [exact S2 | exists le2'; split; [econstructor; eassumption | exact A2]]].
      rewrite !orb_false_r. intros K T1. apply andb_prop in K as [K1 K2]. exact (Kb K2 (Ka K1 T1)).
    + right. exists v, ty. split; [reflexivity |]. intros v' Cv. destruct (R v' Cv) as (le2' & X2 & Q).
      exists le2'. split; [econstructor; eassumption | exact Q].
  - (* seq, first exits *)
    destruct (notab s2 || nk s1) eqn:C; [| discriminate I].
    destruct (inl s1) as [a' |] eqn:I1; [| discriminate I]. destruct (inl s2) as [b' |] eqn:I2; [| discriminate I].
    injection I as <-. cbn [notab] in T.
    assert (Ta : notab s1 = true \/ TABS G m)
      by (destruct T as [T | T]; [left; apply andb_prop in T as [T _]; exact T | right; exact T]).
    destruct (IHexec_stmt Ee _ _ eq_refl S A Ta) as [(Q & _) | (v & ty & -> & R)]; [congruence |].
    right. exists v, ty. split; [reflexivity |]. intros v' Cv. destruct (R v' Cv) as (le1' & X1 & Q).
    exists le1'. split; [eapply exec_Sseq_2; [exact X1 | discriminate] | exact Q].
  - (* if *)
    destruct (noref a) eqn:C; [| discriminate I].
    destruct (inl s1) as [a' |] eqn:I1; [| discriminate I]. destruct (inl s2) as [b' |] eqn:I2; [| discriminate I].
    injection I as <-. cbn [notab] in T.
    assert (Ea : eval_expr G empty_env lx m a v1) by (subst e; exact (proj1 (ev_agree G empty_env okn le lx m A) _ _ ltac:(eassumption) C)).
    assert (IB : inl (if b then s1 else s2) = Some (if b then a' else b')) by (destruct b; assumption).
    assert (Tb : notab (if b then s1 else s2) = true \/ TABS G m)
      by (destruct T as [T | T]; [left; apply andb_prop in T as [T1 T2]; destruct b; assumption | right; exact T]).
    destruct (IHexec_stmt Ee _ _ IB S A Tb) as [(-> & Na & Ka & S1 & le1' & X1 & A1) | (v & ty & -> & R)].
    + left. split; [reflexivity |]. cbn [nn nk]. split; [destruct b; rewrite Na; [reflexivity | apply andb_false_r] |].
      split; [| split; [exact S1 | exists le1'; split; [econstructor; eassumption | exact A1]]].
      intros K T1. apply andb_prop in K as [K1 K2]. apply Ka; [| exact T1].
      destruct b; [rewrite Na, orb_false_r in K1; exact K1 | rewrite Na, orb_false_r in K2; exact K2].
    + right. exists v, ty. split; [reflexivity |]. intros v' Cv. destruct (R v' Cv) as (le1' & X1 & Q).
      exists le1'. split; [econstructor; eassumption | exact Q].
  - (* return *) subst e. destruct (noref a) eqn:C; [| discriminate I]. injection I as <-.
    right. exists v, (typeof a). split; [reflexivity |]. intros v' Cv.
    exists (PTree.set MVA._t'1 v' lx). split; [| split; [apply PTree.gss |]].
    + eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [| constructor]. constructor. econstructor; [| exact Cv].
      exact (proj1 (ev_agree G empty_env okn le lx m A) _ _ ltac:(eassumption) C).
    + rewrite PTree.gso by (vm_compute; discriminate). rewrite <- (A _ okn_m). exact (proj2 (proj2 S)).
Qed.

(* the parameters and the undefined temporaries at the call *)
Lemma t1_ne_m : MVA._t'1 <> MVA._m. Proof. vm_compute. discriminate. Qed.

Lemma m_no_temp : forall q, In q (var_names (fn_temps MVA.f_common_landing_cancels)) -> MVA._m <> q.
Proof.
  intros q H E. subst q.
  assert (N : existsb (Pos.eqb MVA._m) (var_names (fn_temps MVA.f_common_landing_cancels)) = false) by (vm_compute; reflexivity).
  assert (Q : existsb (Pos.eqb MVA._m) (var_names (fn_temps MVA.f_common_landing_cancels)) = true)
    by (apply existsb_exists; eexists; split; [exact H | apply Pos.eqb_refl]).
  rewrite Q in N. discriminate N.
Qed.
Lemma fun_inv : forall f m args t m' vr, fn_vars f = nil ->
  eval_funcall function_entry2 G m (Internal f) args t m' vr ->
  exists le le1 out, bind_parameter_temps (fn_params f) args (create_undef_temps (fn_temps f)) = Some le
    /\ X le m (fn_body f) t le1 m' out /\ outcome_result_value out (fn_return f) vr m'.
Proof.
  intros f m args t m' vr V H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite V in Ha; inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
  do 3 eexists. split; [eassumption | split; eassumption].
Qed.

Lemma st_init : forall U, st (PTree.set MVA._setAPressAction (Vptr bj Ptrofs.zero)
  (PTree.set MVA._landingAction (Vptr bt Ptrofs.zero) (PTree.set MVA._m (Vptr bm Ptrofs.zero) U))).
Proof.
  intros U. assert (N1 : MVA._landingAction <> MVA._setAPressAction) by (vm_compute; discriminate).
  destruct (okn_ne _ okn_m) as (N2 & N3).
  split; [| split]; [rewrite (PTree.gso _ _ N1); apply PTree.gss | apply PTree.gss
    | rewrite (PTree.gso _ _ N3), (PTree.gso _ _ N2); apply PTree.gss].
Qed.
Lemma ag_init : forall a b U, ag (PTree.set MVA._setAPressAction a (PTree.set MVA._landingAction b U)) U.
Proof.
  intros a b U x Hx. destruct (okn_ne _ Hx) as (N1 & N2).
  rewrite (PTree.gso _ _ N2), (PTree.gso _ _ N1). reflexivity.
Qed.

(* THE RUN *)
Theorem fl_run : forall m t m' vr, TABS G m ->
  eval_funcall function_entry2 G m (Internal MVA.f_act_freefall_land) [Vptr bm Ptrofs.zero] t m' vr ->
  eval_funcall function_entry2 G m (Internal fl_fn) [Vptr bm Ptrofs.zero] t m' vr.
Proof.
  intros m t m' vr T H.
  destruct fl_body as [bd |] eqn:FB; [| pose proof fl_body_ok as K; rewrite FB in K; discriminate K].
  unfold fl_body in FB. cbn [fn_body MVA.f_act_freefall_land] in FB.
  destruct (inl (fn_body MVA.f_common_landing_cancels)) as [lb |] eqn:IL; [| discriminate FB].
  cbn [option_map] in FB. injection FB as FB.
  apply fun_inv in H as (le0 & leE & out & Hb & EX & OR); [| reflexivity].
  assert (E0' : le0 = PTree.set MVA._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps MVA.f_act_freefall_land)))
    by (cbn [fn_params MVA.f_act_freefall_land bind_parameter_temps] in Hb; injection Hb as <-; reflexivity).
  assert (Hm0 : le0 ! MVA._m = Some (Vptr bm Ptrofs.zero)) by (rewrite E0'; apply PTree.gss).
  clear E0' Hb.
  set (leF := PTree.set MVA._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps MVA.f_common_landing_cancels))).
  cbn [fn_body MVA.f_act_freefall_land] in EX.
  (* the call, in line *)
  assert (CALL : forall t1 le1 m1 o1 a al, exec_stmt function_entry2 G empty_env le0 m (Scall (Some MVA._t'1) a al) t1 le1 m1 o1 ->
    Scall (Some MVA._t'1) a al = match fn_body MVA.f_act_freefall_land with Ssequence (Ssequence c _) _ => c | _ => Sskip end ->
    o1 = Out_normal /\ exists leL, X leF m (Sloop lb Sbreak) t1 leL m1 Out_normal
      /\ forall x, okm x = true -> le1 ! x = leL ! x).
  { intros t1 le1 m1 o1 a al Hc E. cbn [fn_body MVA.f_act_freefall_land] in E. injection E as -> ->.
    inv Hc. split; [reflexivity |].
    match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply evar_fn in Hv as (b & Hs & ->) end.
    match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
      pose proof (res_fd _ _ _ _ _ (linked12_LO_mov lp H12) dm_clc Hs Hf) as -> end.
    match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
    (* the arguments *)
    assert (AV : vargs = [Vptr bm Ptrofs.zero; Vptr bt Ptrofs.zero; Vptr bj Ptrofs.zero]).
    { repeat match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
      match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in Hv; rewrite Hm0 in Hv; injection Hv as <- end.
      match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply evar_fn in Hv as (b1 & Hs1 & ->); rewrite Hbj in Hs1; injection Hs1 as <- end.
      match goal with Hv : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Hv;
        [ | match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end ] end.
      match goal with Hv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv;
        [ match goal with He : empty_env ! _ = Some _ |- _ => unfold empty_env in He; rewrite PTree.gempty in He; discriminate He end | ] end.
      match goal with Hs1 : Genv.find_symbol _ MVA._sFreefallLandAction = Some _ |- _ => rewrite Hbt in Hs1; injection Hs1 as <- end.
      repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end. reflexivity. }
    subst vargs.
    match goal with Hc : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
      apply fun_inv in Hc as (lc & lcE & oc & Hbc & Hx & Ho); [| reflexivity] end.
    cbn [fn_params MVA.f_common_landing_cancels bind_parameter_temps] in Hbc. injection Hbc as <-.
    edestruct (inl_sim _ _ _ _ _ _ _ _ Hx eq_refl lb leF IL) as [(-> & _) | (v & ty & -> & R)].
    - apply st_init.
    - apply ag_init.
    - right. exact T.
    - cbn in Ho. destruct Ho as (Ho & _) || idtac. contradiction || discriminate Ho.
    - cbn [outcome_result_value] in Ho. destruct Ho as (_ & Cv).
      destruct (R _ Cv) as (leL & XL & Q1 & Q2). exists leL.
      split; [eapply exec_Sloop_stop1; [exact XL | constructor] |].
      intros x Hk. unfold okm in Hk. apply orb_prop in Hk as [Hk | Hk]; apply Pos.eqb_eq in Hk; subst x; cbn [set_opttemp].
      + rewrite PTree.gso by (exact (not_eq_sym t1_ne_m)). rewrite Hm0. symmetry. exact Q2.
      + rewrite PTree.gss. symmetry. exact Q1. }
  assert (ENT : function_entry2 G fl_fn [Vptr bm Ptrofs.zero] m empty_env leF m).
  { constructor; [constructor | | | constructor | reflexivity].
    - repeat constructor. intros [].
    - unfold fl_fn. cbn [fn_params fn_temps MVA.f_act_freefall_land].
      destruct (list_disjoint_dec Pos.eq_dec (var_names (fn_params MVA.f_act_freefall_land))
        (var_names (fn_temps MVA.f_common_landing_cancels))) as [D | D]; [exact D |].
      exfalso. apply D. intros p q [<- | []] Hq. exact (m_no_temp _ Hq). }
  assert (BD : exists leZ, X leF m bd t leZ m' out).
  { rewrite <- FB. inv EX.
    - (* the call ends normally *)
      match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Hx; [| exfalso;
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _, Hn : _ <> Out_normal |- _ => exact (Hn (proj1 (CALL _ _ _ _ _ _ Hc eq_refl))) end] end.
      match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _ |- _ => destruct (CALL _ _ _ _ _ _ Hc eq_refl) as (_ & leL & XL & AL) end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (keep_exec _ _ okm leL _ _ _ _ _ _ _ Hi AL ltac:(reflexivity) ltac:(vm_compute; reflexivity)) as (-> & XI) end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
        destruct (keep_exec _ _ okm leL _ _ _ _ _ _ _ Hr AL ltac:(reflexivity) ltac:(vm_compute; reflexivity)) as (_ & XR) end.
      exists leL. eapply exec_Sseq_1; [eapply exec_Sseq_1; [exact XL | exact XI] | exact XR].
    - match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Hx; [| exfalso;
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _, Hn : _ <> Out_normal |- _ => exact (Hn (proj1 (CALL _ _ _ _ _ _ Hc eq_refl))) end] end.
      match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _ |- _ => destruct (CALL _ _ _ _ _ _ Hc eq_refl) as (_ & leL & XL & AL) end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (keep_exec _ _ okm leL _ _ _ _ _ _ _ Hi AL ltac:(reflexivity) ltac:(vm_compute; reflexivity)) as (-> & XI) end.
      exists leL. eapply exec_Sseq_2; [eapply exec_Sseq_1; [exact XL | exact XI] | assumption]. }
  destruct BD as (leZ & XB).
  econstructor; [exact ENT | | eassumption | reflexivity].
  replace (fn_body fl_fn) with bd; [exact XB |].
  unfold fl_fn. cbn [fn_body]. unfold fl_body. cbn [fn_body MVA.f_act_freefall_land]. rewrite IL. cbn [option_map]. symmetry. exact FB.
Qed.
End SIM.
