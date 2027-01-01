(* PartInfo.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- cur_obj_spawn_particles takes its model from a byte of a  *)
(* SpawnParticlesInfo; run on one of the three no body writes, it and its callers keep SlotGfx.SG.                                       *)
(*   INFO_OK    the clause: what those bytes hold; info_keep: SpawnWalk's relation keeps it                                              *)
(*   csp_w      the body, for any info whose model byte is a loaded id that the walk's relation keeps                                    *)
(*   info_sg    bhv_ground_sand_init, bhv_ground_snow_init, spawn_mist_from_global, bhv_pound_white_puffs_init                           *)
(* Not here: sMistParticles (LinkWalk.al4 has it whole, so the relation says nothing of it).                                             *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require object_list_processor area object_helpers behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs Require SpawnNv MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop RenderAnim WpKit.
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
Definition infos : list (ident * Z) := [(BA._sGlobalMistParticles, 142); (BA._sSandParticles, 159); (BA._sSnowParticles, 158)].
Definition model_of (v : globvar type) : option init_data := nth_error (gvar_init v) 2.
Lemma infos_init : map model_of [BA.v_sGlobalMistParticles; BA.v_sSandParticles; BA.v_sSnowParticles] = map (fun c : ident * Z => Some (Init_int8 (Int.repr (snd c)))) infos.
Proof. vm_compute. reflexivity. Qed.
Lemma infos_ok : forallb (fun c : ident * Z => negb (mem_i (fst c) skipl) && nxi (fst c) && existsb (Z.eqb (snd c)) [142; 158; 159]) infos = true.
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
    apply negb_true_iff in C1. exact (x_ld lp pool Hp k0 nb0 Hnb0 _ m m' g b 2 (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) R S C1 C2).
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
  Definition csp_call (g : ident) (s : statement) : bool :=
    match s with
    | Scall None (Evar f (Tfunction [Tpointer _ _] _ _)) [Eaddrof (Evar g1 _) (Tpointer _ _)] => Pos.eqb f CSP && Pos.eqb g1 g
    | _ => false
    end.
  Lemma csp_call_ok : forall g z s, In (g, z) infos -> csp_call g s = true -> forall le m t le' m' out, ex0 le m s t le' m' out -> WON m -> INFO_OK m -> WON m' /\ WR m m' /\ out = Out_normal.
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
  Definition cpf_call (s : statement) : bool :=
    match s with Scall None (Evar f (Tfunction [_] _ _)) [_] => Pos.eqb f CPF | _ => false end.
  Lemma cpf_call_ok : forall s, cpf_call s = true -> forall le m t le' m' out, ex0 le m s t le' m' out -> WON m -> WON m' /\ WR m m' /\ out = Out_normal.
  Proof.
    intros s C le m t le' m' out X I. destruct s as [| | | [|] a al | | | | | | | | | |]; try discriminate C. destruct a as [| | | | f ty | | | | | | | | |]; try discriminate C. destruct ty as [| | | | | | tys tr cc | |]; try discriminate C.
    destruct tys as [| ? [|]]; try discriminate C. destruct al as [| e1 [|]]; try discriminate C. cbn [cpf_call] in C. apply Pos.eqb_eq in C. subst f.
    inv X. match goal with Hc : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hc; injection Hc as <- <- <- end.
    match goal with Hx : eval_expr _ _ _ _ (Evar CPF _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _)) as (bf & Sf & ->) end.
    match goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inversion Hx as [| ? ? ? ? v1 v2 vl E1 Cs El]; subst; clear Hx end. inv El.
    match goal with Ev : eval_funcall _ _ _ _ _ _ _ _, Ff : Genv.find_funct _ _ = Some _ |- _ =>
      destruct (SW.tab2S_sem lp H12 Hsq pool gB la fl bpg gol ln tb Hp HgB Hl Hf Hb Hgl Sn St k0 Hk0 nb0 Hnb0 Q L9 L4 HQ SW.T1 SW.T1_ok CPF [any] eq_refl bf _ Sf Ff _ _ _ _ _ Ev
        ltac:(constructor; [ exact Logic.I | constructor ]) I) as (I' & R' & _) end.
    auto.
  Qed.
  Definition body_of (g f : ident) : bool :=
    match s_body f 9 with
    | Some (_, fn) => match fn_params fn, fn_vars fn, fn_body fn with
                      | [], [], Ssequence a b => cpf_call a && csp_call g b
                      | [], [], s => csp_call g s
                      | _, _, _ => false end
    | None => false
    end.
  Definition callers : list (ident * ident * Z) := [(BA._bhv_ground_sand_init, BA._sSandParticles, 159); (BA._bhv_ground_snow_init, BA._sSnowParticles, 158); (BA._spawn_mist_from_global, BA._sGlobalMistParticles, 142)].
  Lemma callers_ok : forallb (fun c : ident * ident * Z => let '(f, g, z) := c in body_of g f && existsb (fun d : ident * Z => Pos.eqb (fst d) g && Z.eqb (snd d) z) infos) callers = true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem caller_w : forall f g z, In (f, g, z) callers -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [] t m' vr -> WON m -> INFO_OK m -> WON m' /\ WR m m'.
  Proof.
    intros f g z If b fd Hs Hff m t m' vr Ev I K. pose proof (proj1 (forallb_forall _ _) callers_ok _ If) as C. cbv beta iota in C. apply andb_prop in C as (C & J).
    apply existsb_exists in J as ((g1 & z1) & Ig & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. apply Z.eqb_eq in E2. subst g1 z1.
    unfold body_of in C. destruct (s_body f 9) as [(ce, fn) |] eqn:B; [ | discriminate C ]. destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & _).
    destruct (fn_params fn) eqn:Pf; [ | discriminate C ]. destruct (fn_vars fn) eqn:Vf; [ | discriminate C ].
    destruct (fc_inv _ _ _ _ _ _ Ev Vf) as (le & le' & out & _ & X). clear Ev.
    destruct (fn_body fn) as [| | | | | a c | | | | | | | |]; try discriminate C.
    - destruct (csp_call_ok g z _ Ig C _ _ _ _ _ _ X I K) as (I' & R & _). auto.
    - apply andb_prop in C as (C1 & C2). apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
      + destruct (cpf_call_ok _ C1 _ _ _ _ _ _ X1 I) as (I1 & R1 & _). destruct (csp_call_ok g z _ Ig C2 _ _ _ _ _ _ X2 I1 (info_keep _ _ I R1 K)) as (I2 & R2 & _).
        exact (conj I2 (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2)).
      + destruct (cpf_call_ok _ C1 _ _ _ _ _ _ X1 I) as (_ & _ & E). congruence.
  Qed.
  (* and bhv_pound_white_puffs_init, which calls the third *)
  Definition SMG : ident := BA._spawn_mist_from_global.
  Definition PUFF : ident := BA._bhv_pound_white_puffs_init.
  Lemma puff_body : match s_body PUFF 9 with
    | Some (_, fn) => match fn_params fn, fn_vars fn, fn_body fn with
                      | [], [], Ssequence a (Scall None (Evar f (Tfunction [] _ _)) []) => cpf_call a && Pos.eqb f SMG
                      | _, _, _ => false end
    | None => false end = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma puff_w : forall b fd, Genv.find_symbol G PUFF = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [] t m' vr -> WON m -> INFO_OK m -> WON m' /\ WR m m'.
  Proof.
    intros b fd Hs Hff m t m' vr Ev I K. pose proof puff_body as C. destruct (s_body PUFF 9) as [(ce, fn) |] eqn:B; [ | discriminate C ]. destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & _). clear B.
    destruct (fn_params fn) eqn:Pf; [ | discriminate C ]. destruct (fn_vars fn) eqn:Vf; [ | discriminate C ].
    destruct (fc_inv _ _ _ _ _ _ Ev Vf) as (le & le' & out & _ & X). clear Ev.
    destruct (fn_body fn) as [| | | | | a c | | | | | | | |]; try discriminate C. destruct c as [| | | [|] h al | | | | | | | | | |]; try discriminate C.
    destruct h as [| | | | f ty | | | | | | | | |]; try discriminate C. destruct ty as [| | | | | | tys tr cc | |]; try discriminate C. destruct tys; try discriminate C. destruct al; try discriminate C.
    apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C2. subst f.
    apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | destruct (cpf_call_ok _ C1 _ _ _ _ _ _ X1 I) as (_ & _ & E); congruence ].
    destruct (cpf_call_ok _ C1 _ _ _ _ _ _ X1 I) as (I1 & R1 & _). pose proof (info_keep _ _ I R1 K) as K1.
    inv X2. match goal with Hc : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hc; injection Hc as <- <- <- end.
    match goal with Hx : eval_expr _ _ _ _ (Evar SMG _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _)) as (bf & Sf & ->) end.
    match goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    match goal with Ev : eval_funcall _ _ _ _ _ _ _ _, Ff : Genv.find_funct _ _ = Some _ |- _ =>
      destruct (caller_w SMG BA._sGlobalMistParticles 142 (or_intror (or_intror (or_introl eq_refl))) bf _ Sf Ff _ _ _ _ Ev I1 K1) as (I2 & R2) end.
    exact (conj I2 (wrel_trans _ _ _ _ _ _ _ _ _ R1 R2)).
  Qed.
  Theorem info_sg : forall f, In f (PUFF :: map (fun c => fst (fst c)) callers) -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [] t m' vr -> WOFF m -> SW.mar_in lp pool k0 Q [] m -> INFO_OK m -> SX.SG G m -> WOFF m' /\ WR m m' /\ INFO_OK m' /\ SX.SG G m'.
  Proof.
    intros f If b fd Hs Hff m t m' vr Ev I MQ K S0.
    pose proof (SW.woff_on lp pool gB la fl gol k0 nb0 Q L9 L4 m I (SW.sgl_of lp pool ln tb Hp Sn St m S0)) as I0.
    assert (X : WON m' /\ WR m m').
    { destruct If as [<- | If]; [ exact (puff_w b fd Hs Hff m t m' vr Ev I0 K) | ].
      apply in_map_iff in If as (((f1 & g) & z) & <- & If). exact (caller_w f1 g z If b fd Hs Hff m t m' vr Ev I0 K). }
    destruct X as (I' & R).
    split; [ exact (SW.won_off _ _ _ _ _ _ _ _ _ _ _ m' I') | split; [ exact R | split; [ exact (info_keep m m' I0 R K) | ] ] ].
    exact (SW.sg_of lp pool Hp m' (SW.won_sgl _ _ _ _ _ _ _ _ _ _ _ m' I') (SW.prev_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q L9 L4 [] m m' I R MQ (SX.sg_prv G m S0))).
  Qed.
End PI.
