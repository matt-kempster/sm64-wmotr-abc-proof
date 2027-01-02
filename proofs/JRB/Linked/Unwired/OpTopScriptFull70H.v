(* OpTopScriptFull70H.v -- Unconditional 70-TU ClightBigstep write-set framing
   for `game_init.f_init_rcp` and `game_init.f_end_master_display_list`.
   ZERO `spec_mem_no_blk`, ZERO callee hyps, ZERO `Admitted`, <= 250L. *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require game_init memory profiler.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopScriptFull70A OpTopScriptFull70B.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70.

(* 1. Static Pointer-Origin & Write-Set Checker (no `fn_vars`, no `Scontinue`, no calls outside `callees`) *)
Definition h70_in (x : ident) (xs : list ident) : bool := existsb (Pos.eqb x) xs.
Definition h70_is_int_ty (ty : type) : bool := match ty with Tint _ _ _ | Tlong _ _ => true | _ => false end.
Definition h70_is_ptr_ty (ty : type) : bool := match ty with Tpointer _ _ => true | _ => false end.
Definition h70_is_arr_ty (ty : type) : bool := match ty with Tarray _ _ _ => true | _ => false end.
Definition h70_pt_mem (ts : PTree.t unit) (id : ident) : bool := match ts ! id with Some _ => true | None => false end.
Definition h70_pt_inter (a b : PTree.t unit) : PTree.t unit := PTree.combine (fun x y => match x, y with Some _, Some _ => Some tt | _, _ => None end) a b.
Definition h70_pt_sub (sub sup : PTree.t unit) : bool := forallb (fun '(k, _) => h70_pt_mem sup k) (PTree.elements sub).
Fixpoint h70_expr_in_W (proots aroots : list ident) (ts : PTree.t unit) (e : expr) : bool :=
  match e with
  | Evar id ty => (h70_in id proots && h70_is_ptr_ty ty) || (h70_in id aroots && h70_is_arr_ty ty)
  | Etempvar id _ => h70_pt_mem ts id | Ecast x _ => h70_expr_in_W proots aroots ts x
  | Ebinop Oadd x y _ => (h70_expr_in_W proots aroots ts x && h70_is_int_ty (typeof y)) || (h70_is_int_ty (typeof x) && h70_expr_in_W proots aroots ts y)
  | Ebinop Osub x y _ => h70_expr_in_W proots aroots ts x && h70_is_int_ty (typeof y) | _ => false end.
Fixpoint h70_lval_in_W (proots aroots : list ident) (ts : PTree.t unit) (a : expr) : bool :=
  match a with Ederef x _ => h70_expr_in_W proots aroots ts x | Efield x _ _ => h70_lval_in_W proots aroots ts x | _ => false end.
Fixpoint h70_check (proots aroots writes callees : list ident) (tb ts : PTree.t unit) (s : statement) : option (PTree.t unit) :=
  match s with
  | Sskip => Some ts
  | Sbreak => if h70_pt_sub tb ts then Some ts else None
  | Sset id e => Some (if h70_expr_in_W proots aroots ts e then PTree.set id tt ts else PTree.remove id ts)
  | Sassign (Evar id ty) rhs =>
      if h70_in id writes && negb (h70_in id aroots) && (negb (h70_in id proots) || (h70_is_ptr_ty ty && h70_expr_in_W proots aroots ts rhs)) then Some ts else None
  | Sassign lhs _ => if h70_lval_in_W proots aroots ts lhs then Some ts else None
  | Scall None (Evar id (Tfunction _ _ _)) _ => if h70_in id callees then Some ts else None
  | Ssequence a b => match h70_check proots aroots writes callees tb ts a with Some ts1 => h70_check proots aroots writes callees tb ts1 b | None => None end
  | Sifthenelse _ a b => match h70_check proots aroots writes callees tb ts a, h70_check proots aroots writes callees tb ts b with Some t1, Some t2 => Some (h70_pt_inter t1 t2) | _, _ => None end
  | Sloop a b => match h70_check proots aroots writes callees ts ts a with Some t1 => match h70_check proots aroots writes callees ts t1 b with Some t2 => if h70_pt_sub ts t2 then Some ts else None | None => None end | None => None end
  | _ => None end.
Definition h70_fn_ok (proots aroots writes callees : list ident) (f : function) : bool :=
  match fn_vars f with [] => match h70_check proots aroots writes callees (PTree.empty unit) (PTree.empty unit) (fn_body f) with Some _ => true | None => false end | _ => false end.

(* 2. Exact Closed Call Graphs & 1-Shot `vm_compute` Audit *)
Definition h70_rcp_proots := [game_init._gDisplayListHead].
Definition h70_rcp_aroots : list ident := [].
Definition h70_rcp_writes := [game_init._gDisplayListHead].
Definition h70_rcp_callees := [game_init._init_rcp; memory._move_segment_table_to_dmem; game_init._init_rdp; game_init._init_rsp; game_init._init_z_buffer; game_init._select_framebuffer].
Definition h70_rcp_fns : list (ident * function) :=
  [(game_init._init_rcp, game_init.f_init_rcp); (memory._move_segment_table_to_dmem, memory.f_move_segment_table_to_dmem);
   (game_init._init_rdp, game_init.f_init_rdp); (game_init._init_rsp, game_init.f_init_rsp);
   (game_init._init_z_buffer, game_init.f_init_z_buffer); (game_init._select_framebuffer, game_init.f_select_framebuffer)].
Definition h70_end_proots := [game_init._gDisplayListHead; game_init._gGfxSPTask].
Definition h70_end_aroots := [profiler._gProfilerFrameData].
Definition h70_end_writes := [game_init._gDisplayListHead; profiler._gProfilerMode].
Definition h70_end_callees := [game_init._end_master_display_list; game_init._draw_screen_borders; game_init._create_gfx_task_structure; profiler._draw_profiler; profiler._draw_profiler_mode_0; profiler._draw_profiler_mode_1; profiler._draw_profiler_bar; profiler._draw_reference_profiler_bars].
Definition h70_end_fns : list (ident * function) :=
  [(game_init._end_master_display_list, game_init.f_end_master_display_list); (game_init._draw_screen_borders, game_init.f_draw_screen_borders);
   (game_init._create_gfx_task_structure, game_init.f_create_gfx_task_structure); (profiler._draw_profiler, profiler.f_draw_profiler);
   (profiler._draw_profiler_mode_0, profiler.f_draw_profiler_mode_0); (profiler._draw_profiler_mode_1, profiler.f_draw_profiler_mode_1);
   (profiler._draw_profiler_bar, profiler.f_draw_profiler_bar); (profiler._draw_reference_profiler_bars, profiler.f_draw_reference_profiler_bars)].

Theorem h70_static_audits :
  forallb (fun '(_, f) => h70_fn_ok h70_rcp_proots h70_rcp_aroots h70_rcp_writes h70_rcp_callees f) h70_rcp_fns = true /\
  forallb (fun '(_, f) => h70_fn_ok h70_end_proots h70_end_aroots h70_end_writes h70_end_callees f) h70_end_fns = true /\
  (prog_defmap game_init.prog) ! game_init._gDisplayListHead = Some (Gvar game_init.v_gDisplayListHead) /\
  (prog_defmap game_init.prog) ! game_init._gGfxSPTask = Some (Gvar game_init.v_gGfxSPTask) /\
  (prog_defmap profiler.prog) ! profiler._gProfilerMode = Some (Gvar profiler.v_gProfilerMode) /\
  (prog_defmap profiler.prog) ! profiler._gProfilerFrameData = Some (Gvar profiler.v_gProfilerFrameData) /\
  (prog_defmap game_init.prog) ! game_init._init_rcp = Some (Gfun (Internal game_init.f_init_rcp)) /\
  (prog_defmap memory.prog) ! memory._move_segment_table_to_dmem = Some (Gfun (Internal memory.f_move_segment_table_to_dmem)) /\
  (prog_defmap game_init.prog) ! game_init._init_rdp = Some (Gfun (Internal game_init.f_init_rdp)) /\
  (prog_defmap game_init.prog) ! game_init._init_rsp = Some (Gfun (Internal game_init.f_init_rsp)) /\
  (prog_defmap game_init.prog) ! game_init._init_z_buffer = Some (Gfun (Internal game_init.f_init_z_buffer)) /\
  (prog_defmap game_init.prog) ! game_init._select_framebuffer = Some (Gfun (Internal game_init.f_select_framebuffer)) /\
  (prog_defmap game_init.prog) ! game_init._end_master_display_list = Some (Gfun (Internal game_init.f_end_master_display_list)) /\
  (prog_defmap game_init.prog) ! game_init._draw_screen_borders = Some (Gfun (Internal game_init.f_draw_screen_borders)) /\
  (prog_defmap game_init.prog) ! game_init._create_gfx_task_structure = Some (Gfun (Internal game_init.f_create_gfx_task_structure)) /\
  (prog_defmap profiler.prog) ! profiler._draw_profiler = Some (Gfun (Internal profiler.f_draw_profiler)) /\
  (prog_defmap profiler.prog) ! profiler._draw_profiler_mode_0 = Some (Gfun (Internal profiler.f_draw_profiler_mode_0)) /\
  (prog_defmap profiler.prog) ! profiler._draw_profiler_mode_1 = Some (Gfun (Internal profiler.f_draw_profiler_mode_1)) /\
  (prog_defmap profiler.prog) ! profiler._draw_profiler_bar = Some (Gfun (Internal profiler.f_draw_profiler_bar)) /\
  (prog_defmap profiler.prog) ! profiler._draw_reference_profiler_bars = Some (Gfun (Internal profiler.f_draw_reference_profiler_bars)).
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.

(* 3. Soundness Engine *)
Definition h70_val_in (Wp : block -> Prop) (v : val) : Prop := match v with Vptr b _ => Wp b | _ => True end.
Definition h70_tenv_ok (Wp : block -> Prop) (ts : PTree.t unit) (le : temp_env) : Prop := forall id v, ts ! id = Some tt -> le ! id = Some v -> h70_val_in Wp v.
Definition h70_roots_ok (ge : genv) (proots aroots : list ident) (Wp : block -> Prop) (m : mem) : Prop :=
  (forall id b, In id aroots -> Genv.find_symbol ge id = Some b -> Wp b) /\
  (forall id b, In id proots -> Genv.find_symbol ge id = Some b -> forall v, Mem.load Mptr m b 0 = Some v -> h70_val_in Wp v).

Local Lemma h70_in_spec : forall x xs, h70_in x xs = true <-> In x xs.
Proof. intros x xs; unfold h70_in; rewrite existsb_exists; split; [intros (y & Hy & He); apply Pos.eqb_eq in He; subst; exact Hy | intros H; exists x; exact (conj H (Pos.eqb_refl x))]. Qed.
Local Lemma h70_pt_sub_sound : forall Wp sub sup le, h70_pt_sub sub sup = true -> h70_tenv_ok Wp sup le -> h70_tenv_ok Wp sub le.
Proof. intros Wp sub sup le Hsub Hok id v Hid Hv; eapply Hok; [| exact Hv]; pose proof (proj1 (forallb_forall _ _) Hsub (id, tt) (PTree.elements_correct _ _ Hid)) as Hm; cbn in Hm; unfold h70_pt_mem in Hm; destruct (sup ! id) as [[]|]; [reflexivity | discriminate Hm]. Qed.
Local Lemma h70_pt_inter_sound : forall Wp t1 t2 le, (h70_tenv_ok Wp t1 le \/ h70_tenv_ok Wp t2 le) -> h70_tenv_ok Wp (h70_pt_inter t1 t2) le.
Proof. intros Wp t1 t2 le H id v Hid Hv; unfold h70_pt_inter in Hid; rewrite PTree.gcombine in Hid by reflexivity; destruct (t1 ! id) as [[]|] eqn:E1, (t2 ! id) as [[]|] eqn:E2; cbn in Hid; try discriminate; destruct H as [H1 | H2]; [exact (H1 id v E1 Hv) | exact (H2 id v E2 Hv)]. Qed.
Local Lemma h70_bin_ptr_ok : forall ce op Wp v1 t1 v2 t2 m v,
  ((op = Oadd /\ ((h70_val_in Wp v1 /\ h70_is_int_ty t2 = true) \/ (h70_is_int_ty t1 = true /\ h70_val_in Wp v2))) \/ (op = Osub /\ h70_val_in Wp v1 /\ h70_is_int_ty t2 = true)) ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v -> h70_val_in Wp v.
Proof.
  intros ce op Wp v1 t1 v2 t2 m v Hh Hb.
  assert (Hpi : forall ty si a b, sem_add_ptr_int ce ty si a b = Some v -> h70_val_in Wp a -> h70_val_in Wp v) by (intros ty si a b Hs Ha; destruct a, b; cbn in Hs; try discriminate; inv Hs; exact Ha).
  assert (Hpl : forall ty a b, sem_add_ptr_long ce ty a b = Some v -> h70_val_in Wp a -> h70_val_in Wp v) by (intros ty a b Hs Ha; destruct a, b; cbn in Hs; try discriminate; inv Hs; exact Ha).
  assert (Hba : forall s1 s2 s3 s4, (forall a b c, h70_val_in Wp (match s1 a b c with Some x => x | None => Vundef end)) ->
    (forall a b c, h70_val_in Wp (match s2 a b c with Some x => x | None => Vundef end)) ->
    (forall a b, h70_val_in Wp (match s3 a b with Some x => x | None => Vundef end)) ->
    (forall a b, h70_val_in Wp (match s4 a b with Some x => x | None => Vundef end)) ->
    sem_binarith s1 s2 s3 s4 v1 t1 v2 t2 m = Some v -> h70_val_in Wp v)
    by (intros s1 s2 s3 s4 H1 H2 H3 H4 Hs; unfold sem_binarith in Hs;
        destruct (sem_cast _ _ _ _); [| discriminate]; destruct (sem_cast _ _ _ _); [| discriminate];
        destruct (classify_binarith t1 t2); destruct v0; destruct v3; cbn in Hs; try discriminate;
        [pose proof (H1 s i i0) as Q | pose proof (H2 s i i0) as Q | pose proof (H3 f f0) as Q | pose proof (H4 f f0) as Q]; rewrite Hs in Q; exact Q).
  assert (Hnc : forall a b, h70_is_int_ty b = true -> (forall s t, classify_add a b <> add_case_ip s t) /\ (forall t, classify_add a b <> add_case_lp t) /\ (forall t, classify_sub a b <> sub_case_pp t))
    by (intros a b Hb0; destruct b; cbn in Hb0; try discriminate; repeat split; intros; destruct a; unfold classify_add, classify_sub, typeconv, remove_attributes; repeat (match goal with x : intsize |- _ => destruct x end); cbn; discriminate).
  assert (Hnc2 : forall a b, h70_is_int_ty a = true -> (forall s t, classify_add a b <> add_case_pi t s) /\ (forall t, classify_add a b <> add_case_pl t))
    by (intros a b Ha0; destruct a; cbn in Ha0; try discriminate; repeat split; intros; destruct b; unfold classify_add, typeconv, remove_attributes; repeat (match goal with x : intsize |- _ => destruct x end); cbn; discriminate).
  destruct Hh as [[-> [[Hv1 Ht] | [Ht Hv2]]] | [-> [Hv1 Ht]]]; cbn [sem_binary_operation] in Hb;
    [unfold sem_add in Hb; destruct (classify_add t1 t2) eqn:Ec;
       [eapply Hpi; [exact Hb | exact Hv1] | eapply Hpl; [exact Hb | exact Hv1] | exfalso; exact (proj1 (Hnc t1 t2 Ht) _ _ Ec) | exfalso; exact (proj1 (proj2 (Hnc t1 t2 Ht)) _ Ec) | eapply Hba in Hb; [exact Hb | intros; exact I | intros; exact I | intros; exact I | intros; exact I]]
    | unfold sem_add in Hb; destruct (classify_add t1 t2) eqn:Ec;
       [exfalso; exact (proj1 (Hnc2 t1 t2 Ht) _ _ Ec) | exfalso; exact (proj2 (Hnc2 t1 t2 Ht) _ Ec) | eapply Hpi; [exact Hb | exact Hv2] | eapply Hpl; [exact Hb | exact Hv2] | eapply Hba in Hb; [exact Hb | intros; exact I | intros; exact I | intros; exact I | intros; exact I]]
    | unfold sem_sub in Hb; destruct (classify_sub t1 t2) eqn:Ec;
       [destruct v1, v2; cbn in Hb; try discriminate; inv Hb; exact Hv1 | exfalso; exact (proj2 (proj2 (Hnc t1 t2 Ht)) _ Ec) | destruct v1, v2; cbn in Hb; try discriminate; inv Hb; exact Hv1 | eapply Hba in Hb; [exact Hb | intros; exact I | intros; exact I | intros; exact I | intros; exact I]]].
Qed.
Local Lemma h70_expr_in_W_sound : forall ge proots aroots Wp ts le m e v,
  h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le -> eval_expr ge empty_env le m e v -> h70_expr_in_W proots aroots ts e = true -> h70_val_in Wp v.
Proof.
  intros ge proots aroots Wp ts le m e v Hr Ht He; revert v He; induction e; intros v He Hok; cbn [h70_expr_in_W] in Hok; try discriminate.
  - apply orb_prop in Hok as [Hp | Ha]; [apply andb_prop in Hp as [H1 H2] | apply andb_prop in Ha as [H1 H2]]; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
    destruct t; cbn in H2; try discriminate; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end;
    try solve [inv H; rewrite Ptrofs.unsigned_zero in H3; eapply (proj2 Hr); [exact (proj1 (h70_in_spec _ _) H1) | eassumption | exact H3]];
    try solve [match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end];
    exact (proj1 Hr _ _ (proj1 (h70_in_spec _ _) H1) H9).
  - unfold h70_pt_mem in Hok; destruct (ts ! i) as [[]|] eqn:E; [| discriminate]; inv He; [exact (Ht i v E ltac:(eassumption)) | inv H].
  - destruct b; try discriminate; inv He; try inv H;
    [apply orb_prop in Hok as [H1 | H2]; [apply andb_prop in H1 as [A B]; eapply h70_bin_ptr_ok; [left; exact (conj eq_refl (or_introl (conj (IHe1 _ ltac:(eassumption) A) B))) | eassumption] | apply andb_prop in H2 as [A B]; eapply h70_bin_ptr_ok; [left; exact (conj eq_refl (or_intror (conj A (IHe2 _ ltac:(eassumption) B)))) | eassumption]]
    | apply andb_prop in Hok as [H1 H2]; eapply h70_bin_ptr_ok; [right; exact (conj eq_refl (conj (IHe1 _ ltac:(eassumption) H1) H2)) | eassumption]].
  - inv He; [| inv H]; lazymatch goal with Hc : sem_cast ?x _ _ _ = Some v |- _ => pose proof (IHe _ ltac:(eassumption) Hok) as Hv0;
      destruct x; unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc;
      repeat match goal with H : match ?y with _ => _ end = Some _ |- _ => destruct y | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; inv Hc; cbn in Hv0 |- *; auto end.
Qed.
Local Lemma h70_lval_in_W_sound : forall ge proots aroots Wp ts le m a loc ofs bf,
  h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le -> eval_lvalue ge empty_env le m a loc ofs bf -> h70_lval_in_W proots aroots ts a = true -> Wp loc.
Proof.
  intros ge proots aroots Wp ts le m a loc ofs bf Hr Ht Hl; revert loc ofs bf Hl; induction a; intros loc ofs bf Hl Hok; cbn [h70_lval_in_W] in Hok; try discriminate;
    [inv Hl; exact (h70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht ltac:(eassumption) Hok)
    | inv Hl; lazymatch goal with He : eval_expr _ _ _ _ a (Vptr loc _), Hty : typeof a = _ |- _ => destruct a; cbn [h70_lval_in_W] in Hok; try discriminate; inv He; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; rewrite Hty in *; cbn in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end); exact (IHa _ _ _ ltac:(eassumption) Hok) end end].
Qed.

Local Lemma h70_nb {A : Prop} : Out_normal = Out_break -> A. Proof. discriminate. Qed.
Local Lemma h70_bn {A : Prop} : Out_break = Out_normal -> A. Proof. discriminate. Qed.
Theorem h70_closed_writes_only :
  forall (ge : genv) (proots aroots writes callees : list ident) (fds : list (ident * function)) (Wp Wg : block -> Prop),
    (forall id f, In (id, f) fds -> h70_fn_ok proots aroots writes callees f = true) ->
    (forall id, In id callees -> exists b f, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some (Internal f) /\ In (id, f) fds) ->
    (forall id b, In id writes -> Genv.find_symbol ge id = Some b -> Wg b) ->
    (forall id b, In id proots -> Genv.find_symbol ge id = Some b -> ~ Wp b) ->
    (forall id_r b_r id_w b_w, In id_r proots -> In id_w writes -> id_r <> id_w -> Genv.find_symbol ge id_r = Some b_r -> Genv.find_symbol ge id_w = Some b_w -> b_r <> b_w) ->
    forall id f m t m' vres, In (id, f) fds -> eval_funcall function_entry2 ge m (Internal f) nil t m' vres ->
      h70_roots_ok ge proots aroots Wp m ->
      t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ h70_roots_ok ge proots aroots Wp m'.
Proof.
  intros ge proots aroots writes callees fds Wp Wg Hfds Hcal Hw_in Hpn Hprw.
  set (P_st := fun e le m s t le' m' (out : outcome) => e = empty_env -> forall tb ts ts', h70_check proots aroots writes callees tb ts s = Some ts' ->
    h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ h70_roots_ok ge proots aroots Wp m' /\ (out = Out_normal \/ out = Out_break) /\ (out = Out_normal -> h70_tenv_ok Wp ts' le') /\ (out = Out_break -> h70_tenv_ok Wp tb le')).
  set (P_fc := fun m fd (_ : list val) t m' (_ : val) => (exists id f, fd = Internal f /\ In (id, f) fds) -> h70_roots_ok ge proots aroots Wp m ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ h70_roots_ok ge proots aroots Wp m').
  assert (Hst_loc : forall ty m loc ofs bf v m', Wp loc \/ Wg loc -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m').
  { intros ty m loc ofs bf v m' Hl Ha; inv Ha;
    [cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros b _ Hn; exact (Hn Hl)]
    | eapply Mem.storebytes_unchanged_on; [eassumption | intros b _ Hn; exact (Hn Hl)]
    | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; eapply Mem.store_unchanged_on; [eassumption | intros b _ Hn; exact (Hn Hl)]]. }
  assert (Hptr_keep : forall ty m loc ofs bf v m' b_r, b_r <> loc -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> forall v0, Mem.load Mptr m' b_r 0 = Some v0 -> Mem.load Mptr m b_r 0 = Some v0).
  { intros ty m loc ofs bf v m' b_r Hne Ha v0 Hl; inv Ha;
    [cbn in *; unfold Mem.storev in *; match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => erewrite Mem.load_store_other in Hl; [exact Hl | exact Hs | left; exact Hne] end
    | match goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ => erewrite Mem.load_storebytes_other in Hl; [exact Hl | exact Hs | left; exact Hne] end
    | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => erewrite Mem.load_store_other in Hl; [exact Hl | exact Hs | left; exact Hne] end]. }
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros e le m -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck; inv Hck; exact (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj Hr (conj (or_introl eq_refl) (conj (fun _ => Ht) h70_nb))))).
    - intros e le m a1 a2 loc ofs bf v2 v m' He1 He2 Hca Ha -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck.
      assert (Hcase : (exists i ty, a1 = Evar i ty /\ In i writes /\ (In i proots -> h70_is_ptr_ty ty = true /\ h70_expr_in_W proots aroots ts a2 = true)) \/ h70_lval_in_W proots aroots ts a1 = true).
      { destruct a1; try (right; destruct (h70_lval_in_W proots aroots ts _); [inv Hck; reflexivity | discriminate]); left; exists i, t; split; [reflexivity |];
        destruct (h70_in i writes && negb (h70_in i aroots) && (negb (h70_in i proots) || (h70_is_ptr_ty t && h70_expr_in_W proots aroots ts a2))) eqn:E; [| discriminate];
        apply andb_prop in E as [E1 E2]; apply andb_prop in E1 as [Ew _]; split; [exact (proj1 (h70_in_spec _ _) Ew) |];
        intro Hp; apply orb_prop in E2 as [Enp | Ok]; [apply negb_true_iff in Enp; pose proof (proj2 (h70_in_spec _ _) Hp); congruence | exact (andb_prop _ _ Ok)]. }
      destruct Hcase as [(i & ty & -> & Hiw & Hpr_ok) | Hlv].
      + cbn [h70_check] in Hck; destruct (h70_in i writes && negb (h70_in i aroots) && (negb (h70_in i proots) || h70_is_ptr_ty ty && h70_expr_in_W proots aroots ts a2)); [inv Hck | discriminate].
        inv He1; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
        refine (conj eq_refl (conj (Hst_loc _ _ _ _ _ _ _ (or_intror (Hw_in i loc Hiw ltac:(eassumption))) Ha) (conj _ (conj (or_introl eq_refl) (conj (fun _ => Ht) h70_nb))))).
        split; [exact (proj1 Hr) |].
        intros id_r b_r Hir Hsr v0 Hl; destruct (peq id_r i) as [-> | Hne];
          [assert (loc = b_r) by congruence; subst loc;
           destruct (Hpr_ok Hir) as [Hpt Hrw]; destruct ty; cbn in Hpt; try discriminate; inv Ha; cbn in *; try discriminate;
           unfold Mem.storev, Mptr in *; change Archi.ptr64 with false in *; cbn in *; match goal with E : By_value Mint32 = By_value _ |- _ => inv E end; pose proof (Mem.load_store_same _ _ _ _ _ _ H0) as Hls; rewrite Ptrofs.unsigned_zero in Hls; rewrite Hl in Hls; inv Hls;
           pose proof (h70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht He2 Hrw) as Hv2; destruct v2; unfold sem_cast, classify_cast in Hca; change Archi.ptr64 with false in Hca;
           repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; inv Hca; cbn in Hv2 |- *; auto
          | exact (proj2 Hr id_r b_r Hir Hsr v0 (Hptr_keep _ _ _ _ _ _ _ _ (Hprw id_r b_r i loc Hir Hiw Hne Hsr ltac:(eassumption)) Ha v0 Hl))].
      + assert (Hwl : Wp loc) by (exact (h70_lval_in_W_sound _ _ _ _ _ _ _ _ _ _ _ Hr Ht He1 Hlv)).
        assert (ts' = ts) as -> by (destruct a1; try discriminate Hlv; cbn [h70_check] in Hck; rewrite Hlv in Hck; inv Hck; reflexivity).
        refine (conj eq_refl (conj (Hst_loc _ _ _ _ _ _ _ (or_introl Hwl) Ha) (conj _ (conj (or_introl eq_refl) (conj (fun _ => Ht) h70_nb))))).
        split; [exact (proj1 Hr) |].
        intros id_r b_r Hir Hsr v0 Hl; assert (Hne : b_r <> loc) by (intro E; rewrite E in Hsr; exact (Hpn id_r loc Hir Hsr Hwl)); exact (proj2 Hr id_r b_r Hir Hsr v0 (Hptr_keep _ _ _ _ _ _ _ _ Hne Ha v0 Hl)).
    - intros e le m id a v He -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck; inv Hck.
      refine (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj Hr (conj (or_introl eq_refl) (conj (fun _ => _) h70_nb))))).
      intros k v0 Hk Hv0; destruct (h70_expr_in_W proots aroots ts a) eqn:Ea;
        [destruct (peq k id) as [-> | Hne]; [rewrite PTree.gss in Hv0; inv Hv0; exact (h70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht He Ea) | rewrite PTree.gso in Hv0 by exact Hne; rewrite PTree.gso in Hk by exact Hne; exact (Ht k v0 Hk Hv0)]
        | destruct (peq k id) as [-> | Hne]; [rewrite PTree.grs in Hk; discriminate | rewrite PTree.gro in Hk by exact Hne; rewrite PTree.gso in Hv0 by exact Hne; exact (Ht k v0 Hk Hv0)]].
    - intros e le m oid a al ta tr cc vf va f t m' vres _ He _ Hff _ _ IH -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck.
      destruct oid; [discriminate |]; destruct a; try discriminate; destruct t0; try discriminate; destruct (h70_in i callees) eqn:Ec; [| discriminate]; inv Hck.
      destruct (Hcal i (proj1 (h70_in_spec _ _) Ec)) as (bf & fi & Hsf & Hfp & Hin_f).
      inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end;
      try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn in Hff; discriminate end);
      rewrite Hsf in *; match goal with E : Some _ = Some _ |- _ => inv E end; unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]; rewrite Hfp in Hff; inv Hff;
      destruct (IH (ex_intro _ i (ex_intro _ fi (conj eq_refl Hin_f))) Hr) as (-> & Hu & Hr'); exact (conj eq_refl (conj Hu (conj Hr' (conj (or_introl eq_refl) (conj (fun _ => Ht) h70_nb))))).
    - intros; cbn in *; discriminate.
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck; destruct (h70_check proots aroots writes callees tb ts s1) as [ts1|] eqn:E1; [| discriminate].
      destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Hr1 & _ & Ht1 & _); destruct (IH2 eq_refl _ _ _ Hck Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Hr2 & Hob & Ht2 & Htb2); rewrite E0_left; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj Hr2 (conj Hob (conj Ht2 Htb2))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH Hne -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck; destruct (h70_check proots aroots writes callees tb ts s1) as [ts1|] eqn:E1; [| discriminate].
      destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Hr1 & Hob & _ & Htb1); exact (conj eq_refl (conj Hu1 (conj Hr1 (conj Hob (conj (fun Ho => False_ind _ (Hne Ho)) Htb1))))).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck;
      destruct (h70_check proots aroots writes callees tb ts s1) as [t1|] eqn:E1, (h70_check proots aroots writes callees tb ts s2) as [t2|] eqn:E2; try discriminate; inv Hck;
      destruct b; [destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu & Hr' & Hob & Ht' & Htb'); exact (conj eq_refl (conj Hu (conj Hr' (conj Hob (conj (fun Ho => h70_pt_inter_sound _ _ _ _ (or_introl (Ht' Ho))) Htb')))))
                 | destruct (IH eq_refl _ _ _ E2 Hr Ht) as (-> & Hu & Hr' & Hob & Ht' & Htb'); exact (conj eq_refl (conj Hu (conj Hr' (conj Hob (conj (fun Ho => h70_pt_inter_sound _ _ _ _ (or_intror (Ht' Ho))) Htb')))))].
    - intros; cbn in *; discriminate.
    - intros; cbn in *; discriminate.
    - intros e le m -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck; destruct (h70_pt_sub tb ts) eqn:Eb; [| discriminate]; inv Hck.
      exact (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj Hr (conj (or_intror eq_refl) (conj h70_bn (fun _ => h70_pt_sub_sound _ _ _ _ Eb Ht)))))).
    - intros; cbn in *; discriminate.
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck;
      destruct (h70_check proots aroots writes callees ts ts s1) as [t1|] eqn:E1; [| discriminate]; destruct (h70_check proots aroots writes callees ts t1 s2) as [t2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts t2) eqn:Es; [| discriminate]; inv Hck; destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu & Hr' & Hob & _ & Htb).
      destruct Hob as [-> | ->]; inv Hst; exact (conj eq_refl (conj Hu (conj Hr' (conj (or_introl eq_refl) (conj (fun _ => Htb eq_refl) h70_nb))))).
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 Ho1 _ IH2 Hst -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck;
      destruct (h70_check proots aroots writes callees ts ts s1) as [u1|] eqn:E1; [| discriminate]; destruct (h70_check proots aroots writes callees ts u1 s2) as [u2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts u2) eqn:Es; [| discriminate]; inv Hck; destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Hr1 & Hob1 & Ht1 & _).
      destruct Hob1 as [-> | ->]; [| inv Ho1].
      destruct (IH2 eq_refl _ _ _ E2 Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Hr2 & Hob2 & _ & Htb2); rewrite E0_left.
      destruct Hob2 as [-> | ->]; inv Hst; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj Hr2 (conj (or_introl eq_refl) (conj (fun _ => Htb2 eq_refl) h70_nb))))).
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 Ho1 _ IH2 _ IH3 -> tb ts ts' Hck Hr Ht; cbn [h70_check] in Hck;
      destruct (h70_check proots aroots writes callees ts ts s1) as [u1|] eqn:E1; [| discriminate]; destruct (h70_check proots aroots writes callees ts u1 s2) as [u2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts u2) eqn:Es; [| discriminate]; inv Hck; destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Hr1 & Hob1 & Ht1 & _).
      destruct Hob1 as [-> | ->]; [| inv Ho1].
      destruct (IH2 eq_refl _ _ _ E2 Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Hr2 & _ & Ht2 & _);
      destruct (IH3 eq_refl tb ts' ts' ltac:(cbn; rewrite E1, E2, Es; reflexivity) Hr2 (h70_pt_sub_sound _ _ _ _ Es (Ht2 eq_refl))) as (-> & Hu3 & Hr3 & Hob3 & Ht3 & Htb3);
      rewrite !E0_left; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)) (conj Hr3 (conj Hob3 (conj Ht3 Htb3))))).
    - intros; cbn in *; discriminate.
    - intros m f va t e l1 l2 m1 m2 out vres m3 Hfe _ IH _ Hfr (id & fi & Efi & Hin) Hr; inv Efi;
      pose proof (Hfds id fi Hin) as Hfo; unfold h70_fn_ok in Hfo; destruct (fn_vars fi) as [|? ?] eqn:Evars; [| discriminate];
      destruct (h70_check proots aroots writes callees (PTree.empty unit) (PTree.empty unit) (fn_body fi)) as [ts'|] eqn:Eok; [| discriminate];
      inv Hfe; rewrite Evars in *; match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end;
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr;
      destruct (IH eq_refl _ _ _ Eok Hr ltac:(intros ? ? Eg; rewrite PTree.gempty in Eg; discriminate)) as (-> & Hu & Hr' & _); exact (conj eq_refl (conj Hu Hr')).
    - intros m ef ta tr cc va t vr m' _ H _; destruct H as (? & ? & ? & _); discriminate. }
  intros id f m t m' vres Hin Hfc Hr; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ id (ex_intro _ f (conj eq_refl Hin))) Hr).
Qed.

(* 4. Concrete 70-TU Theorems for `game_init.f_init_rcp` & `game_init.f_end_master_display_list` *)
Local Ltac h70_res_fn lo dm := eapply linkorder_resolves_funct; [exact lo | exact dm].
Local Lemma h70_LO_gi : forall lp, jrb_linked_full_70 lp -> linkorder game_init.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_prefix lp H) as (l69 & H69 & Hlo); exact (linkorder_trans _ _ _ (jrb_full_LO_ng37_member l69 "game_init" game_init.prog H69 ltac:(cbn; tauto)) Hlo). Qed.
Local Lemma h70_LO_mem : forall lp, jrb_linked_full_70 lp -> linkorder memory.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_core_prefix lp H) as (lc & Hc & Hlo); exact (linkorder_trans _ _ _ (jrb_core_LO_memory lc Hc) Hlo). Qed.
Local Lemma h70_LO_prof : forall lp, jrb_linked_full_70 lp -> linkorder profiler.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_prefix lp H) as (l69 & H69 & Hlo); exact (linkorder_trans _ _ _ (jrb_full_LO_ng37_member l69 "profiler" profiler.prog H69 ltac:(cbn; tauto)) Hlo). Qed.

Theorem op_full70_init_rcp_writes_only :
  forall lp b_dlh Wp m t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) game_init._gDisplayListHead = Some b_dlh ->
    ~ Wp b_dlh -> (forall v, Mem.load Mptr m b_dlh 0 = Some v -> h70_val_in Wp v) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal game_init.f_init_rcp) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ b = b_dlh)) m m'.
Proof.
  intros lp b_dlh Wp m t m' vres H70 Sdlh Hnp Hld Hfc.
  destruct h70_static_audits as (Hrcp & _ & _ & _ & _ & _ & D1 & D2 & D3 & D4 & D5 & D6 & _).
  pose proof (h70_LO_gi lp H70) as Lgi; pose proof (h70_LO_mem lp H70) as Lm.
  assert (Hr0 : h70_roots_ok (globalenv lp) h70_rcp_proots h70_rcp_aroots Wp m)
    by (split; [intros ? ? Hi _; cbn in Hi; contradiction | intros id b Hi Hs; cbn in Hi; destruct Hi as [<- | []]; rewrite Sdlh in Hs; inv Hs; exact Hld]).
  destruct (h70_closed_writes_only (globalenv lp) h70_rcp_proots h70_rcp_aroots h70_rcp_writes h70_rcp_callees h70_rcp_fns Wp (fun b => b = b_dlh)
    (fun id f Hi => proj1 (forallb_forall _ _) Hrcp (id, f) Hi)
    ltac:(intros id Hi; cbn [h70_rcp_callees In] in Hi;
      let res lo D := destruct (linkorder_resolves_funct _ _ _ _ lo D) as (b & Hs & Hf); eexists _, _; refine (conj Hs (conj Hf _)); cbn [h70_rcp_fns In]; tauto in
      destruct Hi as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; [res Lgi D1 | res Lm D2 | res Lgi D3 | res Lgi D4 | res Lgi D5 | res Lgi D6])
    ltac:(intros id b Hi Hs; cbn [h70_rcp_writes In] in Hi; destruct Hi as [<- | []]; rewrite Sdlh in Hs; inv Hs; reflexivity)
    ltac:(intros id b Hi Hs; cbn [h70_rcp_proots In] in Hi; destruct Hi as [<- | []]; rewrite Sdlh in Hs; inv Hs; exact Hnp)
    ltac:(intros ir br iw bw Hr Hw Hne _ _; cbn in Hr, Hw; destruct Hr as [<- | []]; destruct Hw as [<- | []]; contradiction)
    game_init._init_rcp game_init.f_init_rcp m t m' vres ltac:(left; reflexivity) Hfc Hr0) as (Et & Hu & _); exact (conj Et Hu).
Qed.

Theorem op_full70_end_master_display_list_writes_only :
  forall lp b_dlh b_task_ptr b_pm b_pfd Wp m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) game_init._gDisplayListHead = Some b_dlh ->
    Genv.find_symbol (globalenv lp) game_init._gGfxSPTask = Some b_task_ptr ->
    Genv.find_symbol (globalenv lp) profiler._gProfilerMode = Some b_pm ->
    Genv.find_symbol (globalenv lp) profiler._gProfilerFrameData = Some b_pfd ->
    ~ Wp b_dlh -> ~ Wp b_task_ptr -> Wp b_pfd ->
    (forall v, Mem.load Mptr m b_dlh 0 = Some v -> h70_val_in Wp v) ->
    (forall v, Mem.load Mptr m b_task_ptr 0 = Some v -> h70_val_in Wp v) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal game_init.f_end_master_display_list) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ b = b_dlh \/ b = b_pm)) m m'.
Proof.
  intros lp b_dlh b_task_ptr b_pm b_pfd Wp m t m' vres H70 Sdlh Stsk Spm Spfd Hnd Hnt Hwp_pfd Hld_d Hld_t Hfc.
  destruct h70_static_audits as (_ & Hend & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  pose proof (h70_LO_gi lp H70) as Lgi; pose proof (h70_LO_prof lp H70) as Lp.
  assert (Hr0 : h70_roots_ok (globalenv lp) h70_end_proots h70_end_aroots Wp m)
    by (split; [intros id b Hi Hs; cbn in Hi; destruct Hi as [<- | []]; rewrite Spfd in Hs; inv Hs; exact Hwp_pfd
               | intros id b Hi Hs; cbn in Hi; destruct Hi as [<- | [<- | []]]; [rewrite Sdlh in Hs; inv Hs; exact Hld_d | rewrite Stsk in Hs; inv Hs; exact Hld_t]]).
  assert (Hcal : forall id, In id h70_end_callees -> exists b f, Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) /\ In (id, f) h70_end_fns)
    by (intros id Hi; cbn [h70_end_callees In] in Hi;
        let res lo D := destruct (linkorder_resolves_funct _ _ _ _ lo D) as (b & Hs & Hf); eexists _, _; refine (conj Hs (conj Hf _)); cbn [h70_end_fns In]; tauto in
        destruct Hi as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; [res Lgi E1 | res Lgi E2 | res Lgi E3 | res Lp E4 | res Lp E5 | res Lp E6 | res Lp E7 | res Lp E8]).
  destruct (h70_closed_writes_only (globalenv lp) h70_end_proots h70_end_aroots h70_end_writes h70_end_callees h70_end_fns Wp (fun b => b = b_dlh \/ b = b_pm)
    (fun id f Hi => proj1 (forallb_forall _ _) Hend (id, f) Hi) Hcal
    ltac:(intros id b Hi Hs; cbn [h70_end_writes In] in Hi; destruct Hi as [<- | [<- | []]]; [rewrite Sdlh in Hs; inv Hs; left; reflexivity | rewrite Spm in Hs; inv Hs; right; reflexivity])
    ltac:(intros id b Hi Hs; cbn [h70_end_proots In] in Hi; destruct Hi as [<- | [<- | []]]; [rewrite Sdlh in Hs; inv Hs; exact Hnd | rewrite Stsk in Hs; inv Hs; exact Hnt])
    ltac:(intros ir br iw bw Hr Hw Hne Sr Sw; cbn in Hr, Hw; destruct Hr as [<- | [<- | []]]; destruct Hw as [<- | [<- | []]]; try contradiction; (eapply Genv.global_addresses_distinct; [exact Hne | exact Sr | exact Sw]))
    game_init._end_master_display_list game_init.f_end_master_display_list m t m' vres ltac:(left; reflexivity) Hfc Hr0) as (Et & Hu & _); exact (conj Et Hu).
Qed.
