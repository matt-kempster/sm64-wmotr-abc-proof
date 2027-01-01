(* PartInfo.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- cur_obj_spawn_particles takes its model from a byte of a  *)
(* SpawnParticlesInfo; run on an info whose model byte no body writes, it and its callers keep SlotGfx.SG.                                       *)
(*   INFO_OK    the clause: what those bytes hold; info_keep: SpawnWalk's relation keeps it                                              *)
(*   csp_w      the body, for any info whose model byte is a loaded id that the walk's relation keeps                                    *)
(*   info_sg    gl, the bodies that call it on such an info, or call one of these; sMistParticles is written but for that byte (LinkWalk.mst) *)
(*   info_init  INFO_OK in the program's initial memory                                                                                    *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require object_list_processor area object_helpers behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs Require SpawnNv MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop RenderAnim WpKit Tabs.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx PrevNull SgWalk.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 20.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module OH := object_helpers.
Module BA := behavior_actions.
Module MI := ModelIds.
Module SX := SlotGfx.
Module SW := SgWalk.
Local Existing Instance SgWalk.sk_l | 0.
Definition CSP : ident := OH._cur_obj_spawn_particles.
Definition T17 : ident := OH._t'17.
Definition infos : list (ident * Z) := [(BA._sGlobalMistParticles, 142); (BA._sSandParticles, 159); (BA._sSnowParticles, 158); (BA._sMistParticles, 142)].
Definition model_of (v : globvar type) : option init_data := nth_error (gvar_init v) 2.
Lemma infos_init : map model_of [BA.v_sGlobalMistParticles; BA.v_sSandParticles; BA.v_sSnowParticles; BA.v_sMistParticles] = map (fun c : ident * Z => Some (Init_int8 (Int.repr (snd c)))) infos.
Proof. vm_compute. reflexivity. Qed.
Lemma infos_ok : forallb (fun c : ident * Z => (negb (mem_i (fst c) skipl) || Pos.eqb (fst c) MISTP) && nxi (fst c) && existsb (Z.eqb (snd c)) [142; 158; 159]) infos = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 1. the check ---- *)
Definition is_info (x : expr) : bool :=
  match x with
  | Efield (Ederef (Etempvar i _) (Tstruct s1 _)) f ty => Pos.eqb i OH._info && Pos.eqb s1 OH._SpawnParticlesInfo && Pos.eqb f OH._model && match access_mode ty with By_value Mint8unsigned => true | _ => false end
  | _ => false
  end.
Definition psets : list ident * list ident := Eval vm_compute in sets_of XA4 [proj any] OH.f_cur_obj_spawn_particles.
Definition pfr : list ident * list ident := Eval vm_compute in (fresh_of lrft (fst psets) [proj any] OH.f_cur_obj_spawn_particles, kind_params KCel [OH._info] [proj any]).
Definition wk (ce : composite_env) (kc : list (ident * int)) (s : statement) : bool :=
  w_chk [] bset ce (SW.tofS [] SW.T1) lrft (fst psets) (snd psets) pfr [] kc [] false s && ObjLoop.nosets OH._info s.
Section QC.
Variable ce : composite_env.
Variable z : Z.
Fixpoint q_chk (s : statement) : bool :=
  wk ce [] s ||
  match s with
  | Ssequence a b => match a with Sset t x => Pos.eqb t T17 && is_info x && wk ce [(T17, Int.repr z)] b | _ => false end || (q_chk a && q_chk b)
  | Sloop a b => q_chk a && q_chk b
  | _ => false
  end.
End QC.
Lemma q_body : (let ce := prog_comp_env OH.prog in forallb (fun z => q_chk ce z (fn_body OH.f_cur_obj_spawn_particles)) [142; 158; 159]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma p_entry : params_ok (fst psets) (snd psets) pfr [OH._info] [proj any] && l_params [] [] [OH._info] [any] && forallb (fun t => l_free [] [] (fst t)) (fn_temps OH.f_cur_obj_spawn_particles) = true.
Proof. vm_compute. reflexivity. Qed.

(* the callers: each body over those before it *)
Definition csp_call (g : ident) (s : statement) : bool :=
  match s with
  | Scall None (Evar f (Tfunction [Tpointer _ _] _ _)) [Eaddrof (Evar g1 _) (Tpointer _ _)] => Pos.eqb f CSP && Pos.eqb g1 g
  | _ => false
  end.
Definition d_call (D : list (ident * nat)) (s : statement) : bool :=
  match s with Scall None (Evar f (Tfunction tys _ _)) _ => existsb (fun c : ident * nat => Pos.eqb (fst c) f && Nat.eqb (snd c) (List.length tys)) D | _ => false end.
Fixpoint g_chk (D : list (ident * nat)) (ce : composite_env) (ss sn : list ident) (sf : list ident * list ident) (s : statement) : bool :=
  w_chk [] bset ce (SW.tofS [] SW.T1) lrft ss sn sf [] [] [] false s || existsb (fun c : ident * Z => csp_call (fst c) s) infos || d_call D s
  || match s with Ssequence a b => g_chk D ce ss sn sf a && g_chk D ce ss sn sf b | _ => false end.
Definition g_fun (D : list (ident * nat)) (ce : composite_env) (f : Clight.function) : bool :=
  let ks := map (fun _ => any) (fn_params f) in
  let sk := map proj ks in let ps := map fst (fn_params f) in
  let '(ss, sn) := sets_of XA4 sk f in
  let sf := (fresh_of lrft ss sk f, kind_params KCel ps sk) in
  g_chk D ce ss sn sf (fn_body f) && params_ok ss sn sf ps sk && l_params [] [] ps ks && forallb (fun t => l_free [] [] (fst t)) (fn_temps f)
  && match fn_vars f with [] => true | _ => false end.
Fixpoint g_lay (D : list (ident * nat)) (l : list (ident * nat)) : bool :=
  match l with [] => true | (f, i) :: r => match s_body f i with Some (ce, fn) => g_fun D ce fn && g_lay ((f, List.length (fn_params fn)) :: D) r | None => false end end.
Fixpoint g_done (D : list (ident * nat)) (l : list (ident * nat)) : list (ident * nat) :=
  match l with [] => D | (f, i) :: r => match s_body f i with Some (_, fn) => g_done ((f, List.length (fn_params fn)) :: D) r | None => D end end.
Definition gl : list (ident * nat) := [(BA._bhv_ground_sand_init, 9); (BA._bhv_ground_snow_init, 9); (BA._spawn_mist_from_global, 9); (BA._bhv_pound_white_puffs_init, 9);
  (BA._spawn_mist_particles_variable, 9); (OH._spawn_mist_particles, 21); (ident_of_string "bhv_star_key_collection_puff_spawner_loop", 43)]%nat%string.
Lemma gl_ok : g_lay [(CPF, 1%nat)] gl = true.
Proof. vm_compute. reflexivity. Qed.
Definition gdone : list (ident * nat) := Eval vm_compute in g_done [(CPF, 1%nat)] gl.
(* ---- 2. on the real program ---- *)
Lemma fld_ev : forall ge ce d i pt sn sa f ty ch le m b v, (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) -> WpKit.fo1 ce sn f d = true ->
  access_mode ty = By_value ch -> le ! i = Some (Vptr b Ptrofs.zero) -> eval_expr ge empty_env le m (Efield (Ederef (Etempvar i pt) (Tstruct sn sa)) f ty) v ->
  Mem.loadv ch m (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr d))) = Some v.
Proof.
  intros ge ce d i pt sn sa f ty ch le m b v Hce F Am E H. inv H.
  match goal with E : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv E end; cbn [typeof] in *;
    match goal with T : Tstruct _ _ = _ |- _ => first [ discriminate T | injection T as <- <- ] end.
  match goal with C : _ ! sn = Some _, X : field_offset _ _ _ = _ |- _ => rewrite (WpKit.fo1_lift _ _ _ _ _ _ F Hce C) in X; injection X as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end; try match goal with K : access_mode (Tstruct _ _) = _ |- _ => discriminate K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K end; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ].
  match goal with K : le ! i = Some _ |- _ => rewrite E in K; injection K as <- <- end.
  match goal with D : deref_loc ty _ _ _ _ _ |- _ => inv D; try congruence end.
Qed.
Section PI.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol ln tb : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Hypothesis Sn : Genv.find_symbol G SX.LGN = Some ln.
  Hypothesis St : Genv.find_symbol G SX.LGT = Some tb.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WON := (WInv lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation WOFF := (WInv (SK := None) lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation WSEM := (w_sem lp pool gB la fl gol k0 nb0 Q [] L9 L4).
  Notation WR := (WRel lp pool k0 nb0 Q []).
  Notation REL := (LRel0 lp pool k0 nb0).
  Definition INFO_OK (m : mem) : Prop := forall g z b, In (g, z) infos -> Genv.find_symbol G g = Some b -> Mem.load Mint8unsigned m b 2 = Some (Vint (Int.repr z)).
  Lemma info_ld : forall g z b m m', In (g, z) infos -> Genv.find_symbol G g = Some b -> WON m -> REL m m' -> Mem.load Mint8unsigned m' b 2 = Mem.load Mint8unsigned m b 2.
  Proof.
    intros g z b m m' I S H R. pose proof (proj1 (forallb_forall _ _) infos_ok _ I) as C. cbn [fst snd] in C. apply andb_prop in C as (C & _). apply andb_prop in C as (C1 & C2).
    apply orb_true_iff in C1 as [C1 | C1]; [ apply negb_true_iff in C1; exact (x_ld lp pool Hp k0 nb0 Hnb0 _ m m' g b 2 (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) R S C1 C2) | ].
    apply Pos.eqb_eq in C1. subst g. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ S) (w_nb _ _ _ _ _ _ _ _ _ _ _ m H))).
    intros i Hi. cbn [size_chunk] in Hi. assert (i = 2) by lia. subst i. split; [ left; exact (gk_mist lp nb0 Hnb0 b S) | split; [ exact (nx_ok G MISTP b 2 3 S (nxi_ok _ _ _ C2) 2 ltac:(lia)) | ] ].
    intros (-> & _). pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. discriminate E.
  Qed.
  Lemma info_keep : forall m m', WON m -> WR m m' -> INFO_OK m -> INFO_OK m'.
  Proof. intros m m' H (R & _) K g z b I S. rewrite (info_ld g z b m m' I S H R). exact (K g z b I S). Qed.

  Section BODY.
  Variables (bi : block) (z : Z).
  Hypothesis Hz : In z [142; 158; 159].
  Hypothesis Kb : forall m m', WON m -> REL m m' -> Mem.load Mint8unsigned m' bi 2 = Mem.load Mint8unsigned m bi 2.
  Notation TT kc := (Tw lp pool gB k0 nb0 Q [] (fst psets) (snd psets) pfr [] kc).
  Notation ex := (exec_stmt function_entry2 G empty_env).
  Definition KI (le : temp_env) (m : mem) : Prop := le ! OH._info = Some (Vptr bi Ptrofs.zero) /\ Mem.load Mint8unsigned m bi 2 = Some (Vint (Int.repr z)).
  Lemma fc_inv : forall f m va t m' vr, eval_funcall function_entry2 G m (Internal f) va t m' vr -> fn_vars f = [] ->
    exists le le' out, bind_parameter_temps (fn_params f) va (create_undef_temps (fn_temps f)) = Some le /\ exec_stmt function_entry2 G empty_env le m (fn_body f) t le' m' out.
  Proof.
    intros f m va t m' vr H V. inv H. match goal with Hx : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hx as [_ _ _ Hav Hbp]; subst; clear Hx end.
    rewrite V in Hav. inv Hav. match goal with Hx : Mem.free_list _ _ = Some _ |- _ => change (blocks_of_env G empty_env) with (@nil (block * Z * Z)) in Hx; injection Hx as <- end. eauto.
  Qed.
  Lemma Hce : cext G (prog_comp_env OH.prog).
  Proof. intros id co Hco. exact (linkorder_comp_env_extends lp OH.prog id co (oLO lp H12 21 OH.prog eq_refl) Hco). Qed.
  Lemma HE : EI XA4 G nb0 pool gB [] empty_env.
  Proof. split; [ intros x b ty E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]. Qed.
  Lemma wk_ok : forall kc s, wk (prog_comp_env OH.prog) kc s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WON m -> TT kc le -> KI le m -> WON m' /\ WR m m' /\ TT kc le' /\ KI le' m'.
  Proof.
    intros kc s C le m t le' m' out X I T (E & L). unfold wk in C. apply andb_prop in C as (C & N).
    destruct (w_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl (SW.tofS [] SW.T1) lrft
      (SW.tofS_good lp H12 Hsq pool gB la fl bpg gol ln tb Hp HgB Hl Hf Hb Hgl Sn St k0 Hk0 nb0 Hnb0 Q L9 L4 HQ [] eq_refl SW.T1 SW.T1_ok)
      _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ false Hce C T HE I) as (I' & R & T').
    split; [ exact I' | split; [ exact R | split; [ exact T' | split ] ] ].
    - rewrite (ObjLoop.nosets_keep G empty_env _ _ _ _ _ _ _ X _ N). exact E.
    - rewrite (Kb m m' I (proj1 R)). exact L.
  Qed.
  Lemma info_ev : forall x le m v, is_info x = true -> KI le m -> eval_expr G empty_env le m x v -> v = Vint (Int.repr z).
  Proof.
    intros x le m v C (E & L) H. destruct x as [| | | | | | | | | | | x0 f ty | |]; try discriminate C. destruct x0 as [| | | | | | x1 ty1 | | | | | | |]; try discriminate C. destruct x1; try discriminate C. destruct ty1 as [| | | | | | | s1 a1 |]; try discriminate C.
    cbn [is_info] in C. apply andb_prop in C as (C & A). apply andb_prop in C as (C & F). apply andb_prop in C as (C1 & C2).
    apply Pos.eqb_eq in C1, C2, F. subst i s1 f. destruct (access_mode ty) as [ch | | |] eqn:Am; try discriminate A. destruct ch; try discriminate A.
    assert (Fo : WpKit.fo1 (prog_comp_env OH.prog) OH._SpawnParticlesInfo OH._model 2 = true) by (vm_compute; reflexivity).
    pose proof (fld_ev G (prog_comp_env OH.prog) 2 OH._info _ _ _ OH._model ty Mint8unsigned le m bi v Hce Fo Am E H) as W. change (Mem.load Mint8unsigned m bi 2 = Some v) in W. rewrite L in W. injection W as <-. reflexivity.
  Qed.
  Lemma tt_up : forall le, TT [] le -> TT [(T17, Int.repr z)] (PTree.set T17 (Vint (Int.repr z)) le).
  Proof.
    intros le T.
    pose proof (tm_set lp pool gB k0 nb0 Q [] (fst psets) (snd psets) pfr [] [] le T T17 (Vint (Int.repr z)) eq_refl ltac:(intros _ b0 o0 E0; discriminate E0) ltac:(intros _ b0 o0 E0; discriminate E0) ltac:(intros _ b0 o0 E0; discriminate E0) ltac:(intros _ b0 o0 E0; discriminate E0)) as [A B C D _].
    constructor; try assumption. intros t v n E K. unfold kc_find in K. cbn [find fst] in K. destruct (Pos.eqb T17 t) eqn:X; [ | discriminate K ].
    apply Pos.eqb_eq in X. subst t. cbn [option_map snd] in K. injection K as <-. rewrite PTree.gss in E. injection E as <-. reflexivity.
  Qed.
  Lemma tt_dn : forall kc le, TT kc le -> TT [] le.
  Proof. intros kc le [A B C D _]. constructor; try assumption. intros t v n _ K. discriminate K. Qed.
  Lemma q_ok : forall s, q_chk (prog_comp_env OH.prog) z s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WON m -> TT [] le -> KI le m -> WON m' /\ WR m m' /\ TT [] le' /\ KI le' m'.
  Proof.
    induction s; intros C le m t le' m' out X I T K; cbn [q_chk] in C; (apply orb_true_iff in C as [C | C]; [ exact (wk_ok _ _ C _ _ _ _ _ _ X I T K) | ]); try discriminate C.
    - apply orb_true_iff in C as [C | C].
      + destruct s1; try discriminate C. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C1. subst i.
        apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | inv X1; congruence ].
        apply RenderAnim.set_inv in X1 as (v & Ev & -> & -> & _). rewrite (info_ev _ _ _ _ C2 K Ev) in X2.
        destruct (wk_ok _ _ C3 _ _ _ _ _ _ X2 I (tt_up _ T) ltac:(split; [ rewrite PTree.gso by (vm_compute; discriminate); exact (proj1 K) | exact (proj2 K) ])) as (I' & R & T' & K').
        exact (conj I' (conj R (conj (tt_dn _ _ T') K'))).
      + apply andb_prop in C as (C1 & C2). apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | exact (IHs1 C1 _ _ _ _ _ _ X1 I T K) ].
        destruct (IHs1 C1 _ _ _ _ _ _ X1 I T K) as (I1 & R1 & T1 & K1). destruct (IHs2 C2 _ _ _ _ _ _ X2 I1 T1 K1) as (I2 & R2 & T2 & K2).
        exact (conj I2 (conj (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2) (conj T2 K2))).
    - apply andb_prop in C as (C1 & C2). specialize (IHs1 C1). specialize (IHs2 C2). clear C1 C2.
      remember (Sloop s1 s2) as s eqn:Es. induction X; try discriminate Es; injection Es as -> ->.
      + exact (IHs1 _ _ _ _ _ _ X I T K).
      + destruct (IHs1 _ _ _ _ _ _ X1 I T K) as (I1 & R1 & T1 & K1). destruct (IHs2 _ _ _ _ _ _ X2 I1 T1 K1) as (I2 & R2 & T2 & K2).
        exact (conj I2 (conj (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2) (conj T2 K2))).
      + destruct (IHs1 _ _ _ _ _ _ X1 I T K) as (I1 & R1 & T1 & K1). destruct (IHs2 _ _ _ _ _ _ X2 I1 T1 K1) as (I2 & R2 & T2 & K2).
        destruct (IHX3 ltac:(assumption) ltac:(assumption) eq_refl I2 T2 K2) as (I3 & R3 & T3 & K3).
        exact (conj I3 (conj (wrel_trans _ _ _ _ _ _ _ _ _ (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2) R3) (conj T3 K3))).
  Qed.
  Theorem csp_w : forall b fd, Genv.find_symbol G CSP = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [Vptr bi Ptrofs.zero] t m' vr -> Mem.load Mint8unsigned m bi 2 = Some (Vint (Int.repr z)) -> WON m -> WON m' /\ WR m m'.
  Proof.
    intros b fd Hs Hff m t m' vr Ev L I.
    assert (Efd : fd = Internal OH.f_cur_obj_spawn_particles) by (refine (is_fn lp H12 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity). subst fd.
    destruct (fc_inv _ _ _ _ _ _ Ev eq_refl) as (le & le' & out & Hbp & X). clear Ev.
    pose proof p_entry as PE. apply andb_prop in PE as (PE & P3). apply andb_prop in PE as (P1 & P2).
    pose proof (w_entry lp pool gB k0 nb0 Q [] (fst psets) (snd psets) pfr [] [] (fn_params OH.f_cur_obj_spawn_particles) [any] (fn_temps OH.f_cur_obj_spawn_particles) _ _ P1 P2 P3 ltac:(constructor; [ exact Logic.I | constructor ]) Hbp) as T.
    cbn [fn_params OH.f_cur_obj_spawn_particles bind_parameter_temps] in Hbp. injection Hbp as <-.
    destruct (q_ok _ (proj1 (forallb_forall _ _) q_body z Hz) _ _ _ _ _ _ X I T ltac:(split; [ apply PTree.gss | exact L ])) as (I2 & R2 & _).
    exact (conj I2 R2).
  Qed.
  End BODY.

  (* ---- 3. the callers ---- *)
  Notation ex0 := (exec_stmt function_entry2 G empty_env).
  Lemma csp_call_ok : forall g z s, In (g, z) infos -> csp_call g s = true -> forall le m t le' m' out, ex0 le m s t le' m' out -> WON m -> INFO_OK m -> WON m' /\ WR m m' /\ le' = le.
  Proof.
    intros g z s Ig C le m t le' m' out X I K.
    destruct s as [| | | [|] a al | | | | | | | | | |]; try discriminate C. destruct a as [| | | | f ty | | | | | | | | |]; try discriminate C. destruct ty as [| | | | | | tys tr cc | |]; try discriminate C.
    destruct tys as [| [| | | | q qa | | | |] [|]]; try discriminate C. destruct al as [| e1 [|]]; try discriminate C.
    2:{ destruct e1; try discriminate C. destruct e1; try discriminate C. destruct t0; discriminate C. }
    destruct e1 as [| | | | | | | e1 ty1 | | | | | |]; try discriminate C. destruct e1 as [| | | | g1 tg | | | | | | | | |]; try discriminate C. destruct ty1 as [| | | | w wa | | | |]; try discriminate C.
    cbn [csp_call] in C. apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C1, C2. subst f g1.
    inv X. match goal with Hc : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hc; injection Hc as <- <- <- end.
    match goal with Hx : eval_expr _ _ _ _ (Evar CSP _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _)) as (bf & Sf & ->) end.
    match goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inversion Hx as [| ? ? ? ? v1 v2 vl E1 Cs El]; subst; clear Hx end. inv El.
    inv E1; [ | match goal with K : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv K end ].
    match goal with K : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv K end; [ match goal with K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K end | ].
    cbn [typeof] in Cs. assert (v2 = Vptr loc Ptrofs.zero) by (cbn in Cs; congruence). subst v2.
    pose proof (proj1 (forallb_forall _ _) infos_ok _ Ig) as Z0. cbn [fst snd] in Z0. apply andb_prop in Z0 as (_ & Z0).
    apply existsb_exists in Z0 as (y & Iy & Ey). apply Z.eqb_eq in Ey. subst y.
    match goal with S : Genv.find_symbol _ g = Some _ |- _ => rename S into Sg end.
    match goal with Ev : eval_funcall _ _ _ _ _ _ _ _, Ff : Genv.find_funct _ _ = Some _ |- _ =>
      destruct (csp_w loc z Iy (fun m1 m2 I1 R1 => info_ld g z loc m1 m2 Ig Sg I1 R1) bf _ Sf Ff _ _ _ _ Ev (K g z loc Ig Sg) I) as (I' & R') end.
    auto.
  Qed.
  (* bodies made of steps the walk takes, calls of cur_obj_spawn_particles on a listed info, and calls of bodies already done *)
  Definition SEM (f : ident) (n : nat) : Prop := forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m va t m' vr, eval_funcall function_entry2 G m fd va t m' vr -> List.length va = n -> WON m -> INFO_OK m -> WON m' /\ WR m m'.
  Lemma exl_len : forall le m al tys vl, eval_exprlist G empty_env le m al tys vl -> List.length vl = List.length tys.
  Proof. induction 1; cbn [List.length]; congruence. Qed.
  Lemma d_call_ok : forall D s, (forall f n, In (f, n) D -> SEM f n) -> d_call D s = true -> forall le m t le' m' out, ex0 le m s t le' m' out -> WON m -> INFO_OK m -> WON m' /\ WR m m' /\ le' = le.
  Proof.
    intros D s HD C le m t le' m' out X I K. destruct s as [| | | [|] a al | | | | | | | | | |]; try discriminate C. destruct a as [| | | | f ty | | | | | | | | |]; try discriminate C.
    destruct ty as [| | | | | | tys tr cc | |]; try discriminate C. cbn [d_call] in C. apply existsb_exists in C as ((g & n) & Ig & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2).
    apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. subst g n. inv X.
    match goal with Hc : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hc; injection Hc as <- <- <- end.
    match goal with Hx : eval_expr _ _ _ _ (Evar f _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _)) as (bf & Sf & ->) end.
    match goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => apply exl_len in Hx; rename Hx into Ln end.
    match goal with Ev : eval_funcall _ _ _ _ _ _ _ _, Ff : Genv.find_funct _ _ = Some _ |- _ => destruct (HD _ _ Ig bf _ Sf Ff _ _ _ _ _ Ev Ln I K) as (I' & R) end.
    auto.
  Qed.
  Lemma g_chk_ok : forall D ce ss sn sf, (forall f n, In (f, n) D -> SEM f n) -> cext G ce -> forall s, g_chk D ce ss sn sf s = true -> forall le m t le' m' out, ex0 le m s t le' m' out ->
    WON m -> INFO_OK m -> Tw lp pool gB k0 nb0 Q [] ss sn sf [] [] le -> WON m' /\ WR m m' /\ Tw lp pool gB k0 nb0 Q [] ss sn sf [] [] le'.
  Proof.
    intros D ce ss sn sf HD Hc. induction s; intros C le m t0 le' m' out X I K T; cbn [g_chk] in C; (apply orb_true_iff in C as [C | C]; [ apply orb_true_iff in C as [C | C]; [ apply orb_true_iff in C as [C | C] | ] | ]);
      try discriminate C;
      try (match type of C with w_chk _ _ _ _ _ _ _ _ _ _ _ _ _ = true => idtac end;
           destruct (w_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl (SW.tofS [] SW.T1) lrft
             (SW.tofS_good lp H12 Hsq pool gB la fl bpg gol ln tb Hp HgB Hl Hf Hb Hgl Sn St k0 Hk0 nb0 Hnb0 Q L9 L4 HQ [] eq_refl SW.T1 SW.T1_ok)
             _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ false Hc C T HE I) as (I' & R & T'); exact (conj I' (conj R T')));
      try (match type of C with existsb _ _ = true => idtac end; apply existsb_exists in C as ((g & z) & Ig & C); cbn [fst] in C;
           destruct (csp_call_ok g z _ Ig C _ _ _ _ _ _ X I K) as (I' & R & ->); exact (conj I' (conj R T)));
      try (match type of C with d_call _ _ = true => idtac end; destruct (d_call_ok D _ HD C _ _ _ _ _ _ X I K) as (I' & R & ->); exact (conj I' (conj R T))).
    apply andb_prop in C as (C1 & C2). apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | exact (IHs1 C1 _ _ _ _ _ _ X1 I K T) ].
    destruct (IHs1 C1 _ _ _ _ _ _ X1 I K T) as (I1 & R1 & Te1). destruct (IHs2 C2 _ _ _ _ _ _ X2 I1 (info_keep _ _ I R1 K) Te1) as (I2 & R2 & Te2).
    exact (conj I2 (conj (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2) Te2)).
  Qed.
  Lemma g_fun_ok : forall D f i ce fn, (forall f n, In (f, n) D -> SEM f n) -> s_body f i = Some (ce, fn) -> g_fun D ce fn = true -> SEM f (List.length (fn_params fn)).
  Proof.
    intros D f i ce fn HD B C b fd Hs Hff m va t m' vr Ev Ln I K. destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & Hc). unfold g_fun in C.
    destruct (sets_of XA4 _ fn) as (ss, sn). apply andb_prop in C as (C & V). apply andb_prop in C as (C & P3). apply andb_prop in C as (C & P2). apply andb_prop in C as (C & P1).
    destruct (fn_vars fn) eqn:Vf; [ | discriminate V ]. destruct (fc_inv _ _ _ _ _ _ Ev Vf) as (le & le' & out & Hbp & X). clear Ev.
    assert (Va : Forall2 (akw lp pool gB k0 nb0 Q []) (map (fun _ => any) (fn_params fn)) va).
    { clear -Ln. revert va Ln. induction (fn_params fn) as [| p ps IH]; intros [| v va] Ln; try discriminate Ln; constructor; [ exact Logic.I | apply IH; injection Ln as Ln; exact Ln ]. }
    pose proof (w_entry lp pool gB k0 nb0 Q [] ss sn _ [] [] (fn_params fn) _ (fn_temps fn) _ _ P1 P2 P3 Va Hbp) as T.
    destruct (g_chk_ok D ce ss sn _ HD Hc _ C _ _ _ _ _ _ X I K T) as (I' & R & _). exact (conj I' R).
  Qed.
  Lemma cpf_sem : SEM CPF 1.
  Proof.
    intros b fd Hs Hff m va t m' vr Ev Ln I _. destruct va as [| v [|]]; try discriminate Ln.
    destruct (SW.tab2S_sem lp H12 Hsq pool gB la fl bpg gol ln tb Hp HgB Hl Hf Hb Hgl Sn St k0 Hk0 nb0 Hnb0 Q L9 L4 HQ SW.T1 SW.T1_ok CPF [any] eq_refl b fd Hs Hff _ _ _ _ _ Ev
      ltac:(constructor; [ exact Logic.I | constructor ]) I) as (I' & R' & _). auto.
  Qed.
  Lemma g_lay_ok : forall l D, (forall f n, In (f, n) D -> SEM f n) -> g_lay D l = true -> forall f n, In (f, n) (g_done D l) -> SEM f n.
  Proof.
    induction l as [| (g & i) r IH]; intros D HD C f n I; cbn [g_lay g_done] in *; [ exact (HD f n I) | ].
    destruct (s_body g i) as [(ce, fn) |] eqn:B; [ | discriminate C ]. apply andb_prop in C as (C1 & C2).
    refine (IH _ _ C2 f n I). intros f1 n1 [E | I1]; [ injection E as <- <-; exact (g_fun_ok D g i ce fn HD B C1) | exact (HD f1 n1 I1) ].
  Qed.
  Theorem info_w : forall f n, In (f, n) gdone -> SEM f n.
  Proof. apply (g_lay_ok gl [(CPF, 1%nat)]); [ | exact gl_ok ]. intros f n [E | []]. injection E as <- <-. exact cpf_sem. Qed.
  Theorem info_sg : forall f n, In (f, n) gdone -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m va t m' vr, eval_funcall function_entry2 G m fd va t m' vr -> List.length va = n -> WOFF m -> SW.mar_in lp pool k0 Q [] m -> INFO_OK m -> SX.SG G m -> WOFF m' /\ WR m m' /\ INFO_OK m' /\ SX.SG G m'.
  Proof.
    intros f n If b fd Hs Hff m va t m' vr Ev Ln I MQ K S0.
    pose proof (SW.woff_on lp pool gB la fl gol k0 nb0 Q L9 L4 m I (SW.sgl_of lp pool ln tb Hp Sn St m S0)) as I0.
    destruct (info_w f n If b fd Hs Hff _ _ _ _ _ Ev Ln I0 K) as (I' & R).
    split; [ exact (SW.won_off _ _ _ _ _ _ _ _ _ _ _ m' I') | split; [ exact R | split; [ exact (info_keep m m' I0 R K) | ] ] ].
    exact (SW.sg_of lp pool Hp m' (SW.won_sgl _ _ _ _ _ _ _ _ _ _ _ m' I') (SW.prev_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q L9 L4 [] m m' I R MQ (SX.sg_prv G m S0))).
  Qed.
End PI.

(* ---- 4. the start: what the initializers put there ---- *)
Definition ivar (c : ident * Z) : bool :=
  match (prog_defmap BA.prog) ! (fst c) with
  | Some (Gvar v) => negb (gvar_volatile v) && Nat.ltb 1 (List.length (gvar_init v)) && existsb (fun d => match d with (2, Init_int8 n) => Int.eq (Int.zero_ext 8 n) (Int.repr (snd c)) | _ => false end) (Tabs.cells 0 (gvar_init v))
  | _ => false
  end.
Lemma infos_ivar : forallb ivar infos = true.
Proof. vm_compute. reflexivity. Qed.
Section INIT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Theorem info_init : forall m0, Genv.init_mem lp = Some m0 -> INFO_OK lp m0.
Proof.
  intros m0 Hi g z b Ig Hs. pose proof (proj1 (forallb_forall _ _) infos_ivar _ Ig) as C. unfold ivar in C. cbn [fst snd] in C.
  destruct ((prog_defmap BA.prog) ! g) as [[fd | v] |] eqn:Hd; try discriminate C. apply andb_prop in C as (C & Cx). apply andb_prop in C as (Cv & Cl). apply negb_true_iff in Cv. apply Nat.ltb_lt in Cl.
  pose proof (linked12_LO_beh lp H12) as LO. Local Transparent Linker_program. unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as (LOast & _).
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hd) as (gd' & Hgd' & Hlo). inversion Hlo as [| v1 v2 Lv]; subst; clear Hlo.
  apply Genv.find_def_symbol in Hgd' as (b' & Hfs & Hfd). change (Genv.find_symbol (Genv.globalenv lp) g = Some b) in Hs. rewrite Hs in Hfs. injection Hfs as <-.
  assert (GI : Genv.globals_initialized (Genv.globalenv lp) (Genv.globalenv lp) m0) by (apply Genv.init_mem_characterization_gen; exact Hi).
  specialize (GI b _ Hfd). cbv beta iota in GI. destruct GI as (_ & _ & Hli & _).
  inversion Lv as [info1 info2 i1 i2 ro vo Lt Li]; subst. cbn [gvar_init gvar_volatile] in *. specialize (Hli Cv).
  assert (E : i2 = i1) by (inversion Li; subst; cbn [List.length] in Cl; [ reflexivity | lia | lia ]). subst i2.
  apply existsb_exists in Cx as ((k & d) & Ic & Ed). destruct k as [| [p | [p | p |] |] | p]; try discriminate Ed. destruct d as [n | | | | | | |]; try discriminate Ed.
  apply Int.same_if_eq in Ed. pose proof (Tabs.lsi_cell (lp_ge lp) m0 b _ 0 _ _ Hli Ic) as L. cbn [Tabs.cell_val] in L. rewrite Ed in L. exact L.
Qed.
End INIT.
