(* ====================================================================== *)
(* MvXc (GOAL 2): contracts for the moving group's helpers that write at  *)
(* most vel[0] / vel[2], proved from their REAL bodies.                   *)
(*                                                                        *)
(* Walking them inline splits the ground walks on every floor type (and   *)
(* reads tables the walks have no region for), so each is answered by its *)
(* footprint instead: the listed cells of m may hold anything afterwards, *)
(* every other cell is unchanged, the result is a fresh integer.          *)
(*                                                                        *)
(*   mario_get_floor_class, mario_floor_is_slope,                         *)
(*   mario_get_terrain_sound_addend          write nothing               *)
(*   mario_update_moving_sand, mario_update_windy_ground                  *)
(*                                           vel[0], vel[2]              *)
(*                                                                        *)
(* The walker (fn_walk) is FpWalk's with switches, results (np: never a   *)
(* pointer, which a 32-bit int cast would let through) and more than one  *)
(* parameter.  The bodies are checked by vm_compute.                      *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_step.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.SymExec2 Interp.LinkGenv
  MarioModel.MathGeomGated MarioModel.RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import AirXc WallExec FpWalk AirWr FfRun WithGe.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- values that are not pointers ---- *)
Definition np (v : val) : Prop := forall b o, v <> Vptr b o.

Definition npop (op : binary_operation) : bool :=
  match op with Oshl | Oshr | Oeq | One | Olt | Ogt | Ole | Oge => true | _ => false end.

Lemma np_of_bool : forall b, np (Val.of_bool b).
Proof. intros b b0 o. destruct b; discriminate. Qed.

Ltac opt_inv H :=
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => destruct x eqn:?; try discriminate H
  | option_map _ ?x = Some _ => destruct x eqn:?; cbn [option_map] in H; try discriminate H
  end.

Lemma sem_cmp_np : forall c v1 t1 v2 t2 m v, sem_cmp c v1 t1 v2 t2 m = Some v -> np v.
Proof.
  intros c v1 t1 v2 t2 m v H. unfold sem_cmp in H.
  destruct (classify_cmp t1 t2); unfold cmp_ptr, sem_binarith in H; cbn zeta in H;
    opt_inv H; injection H as <-; apply np_of_bool.
Qed.

Lemma npop_np : forall ce op v1 t1 v2 t2 m v, npop op = true ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v -> np v.
Proof.
  intros ce op v1 t1 v2 t2 m v Ho H. destruct op; try discriminate Ho; cbn [sem_binary_operation] in H;
    try exact (sem_cmp_np _ _ _ _ _ _ _ H);
    unfold sem_shl, sem_shr, sem_shift in H; opt_inv H; injection H as <-; intros b o; discriminate.
Qed.

Lemma sem_cast_np : forall v t1 t2 m v', sem_cast v t1 t2 m = Some v' -> np v -> np v'.
Proof.
  intros v t1 t2 m v' H N. unfold sem_cast in H.
  destruct (classify_cast t1 t2); opt_inv H; try (inversion H; subst; clear H);
    first [ exact N | apply np_of_bool | intros b o; discriminate
          | intros b0 o0 E; subst; exact (N _ _ eq_refl) ].
Qed.

Section FN.
Variable ge : genv.
Variable g : ident.
Variables (bm : block) (om : ptrofs).
Variable cells : list (Z * Z).
Variable e : env.
Variable NP : list ident.    (* temps that never hold a pointer *)
Definition isnp (x : ident) : bool := existsb (Pos.eqb x) NP.

Fixpoint npx (a : expr) : bool :=
  match a with
  | Econst_int _ _ => true
  | Etempvar x _ => isnp x
  | Ebinop op _ _ _ => npop op
  | Ecast a' _ => npx a'
  | _ => false
  end.

Definition NPle (le : temp_env) : Prop := forall x v, isnp x = true -> le ! x = Some v -> np v.

Lemma npx_sound : forall le m a v, npx a = true -> NPle le -> eval_expr ge e le m a v -> np v.
Proof.
  intros le m a. induction a; intros v H N Hx; try discriminate H; cbn [npx] in H.
  - inv Hx; [intros b o; discriminate |]. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end.
  - inv Hx; [eapply N; eassumption |]. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end.
  - inv Hx; [eapply npop_np; eassumption |]. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end.
  - inv Hx; [| match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
    eapply sem_cast_np; [eassumption | apply IHa; assumption].
Qed.

Variable call_ok : expr -> list expr -> bool.
Hypothesis Hcall : forall optid a al le m t le' m' out,
  call_ok a al = true -> le ! g = Some (Vptr bm om) ->
  exec_stmt function_entry2 ge e le m (Scall optid a al) t le' m' out -> fp bm om cells m m'.

Fixpoint fn_chk (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None => true
  | Sreturn (Some a) => npx a
  | Sset id a => negb (Pos.eqb id g) && (negb (isnp id) || npx a)
  | Sassign lv _ => store_ok ge g cells lv
  | Scall optid a al =>
      call_ok a al && match optid with Some ti => negb (Pos.eqb ti g) && negb (isnp ti) | None => true end
  | Ssequence s1 s2 => fn_chk s1 && fn_chk s2
  | Sifthenelse _ s1 s2 => fn_chk s1 && fn_chk s2
  | Sloop s1 s2 => fn_chk s1 && fn_chk s2
  | Sswitch _ ls => ls_chk ls
  | _ => false
  end
with ls_chk (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s r => fn_chk s && ls_chk r end.

Lemma ls_seq : forall ls, ls_chk ls = true -> fn_chk (seq_of_labeled_statement ls) = true.
Proof.
  induction ls as [| o s r IH]; intros H; [reflexivity |].
  cbn [ls_chk] in H. apply andb_true_iff in H as [H1 H2].
  cbn [seq_of_labeled_statement fn_chk]. rewrite H1, (IH H2). reflexivity.
Qed.

Lemma ls_sel : forall n ls, ls_chk ls = true -> ls_chk (select_switch n ls) = true.
Proof.
  intros n ls H. unfold select_switch.
  assert (A : forall l r, ls_chk l = true -> select_switch_case n l = Some r -> ls_chk r = true).
  { induction l as [| o s r0 IH]; intros r Hl Hs; [discriminate Hs |].
    pose proof Hl as Hl0. cbn [ls_chk] in Hl. apply andb_true_iff in Hl as [_ Hl2].
    cbn [select_switch_case] in Hs. destruct o as [c |]; [| exact (IH _ Hl2 Hs)].
    destruct (zeq c n); [injection Hs as <-; exact Hl0 | exact (IH _ Hl2 Hs)]. }
  destruct (select_switch_case n ls) as [r |] eqn:E; [exact (A _ _ H E) |].
  clear E A. induction ls as [| o s r IH]; [reflexivity |].
  pose proof H as H0. cbn [ls_chk] in H. apply andb_true_iff in H as [_ H2].
  cbn [select_switch_default]. destruct o; [exact (IH H2) | exact H0].
Qed.

Definition ret_np (out : outcome) : Prop :=
  forall v ty, out = Out_return (Some (v, ty)) -> np v.

Lemma npset : forall le id v, NPle le -> (isnp id = true -> np v) -> NPle (PTree.set id v le).
Proof.
  intros le id v N H x w Hx Hg. rewrite PTree.gsspec in Hg.
  destruct (peq x id) as [-> |]; [injection Hg as <-; exact (H Hx) | exact (N _ _ Hx Hg)].
Qed.

Ltac noret := let v := fresh in let ty := fresh in let X := fresh in intros v ty X; discriminate X.

Lemma fn_walk : forall e0 le m s t le' m' out,
  exec_stmt function_entry2 ge e0 le m s t le' m' out -> e0 = e ->
  fn_chk s = true -> le ! g = Some (Vptr bm om) -> NPle le ->
  fp bm om cells m m' /\ le' ! g = Some (Vptr bm om) /\ NPle le' /\ ret_np out.
Proof.
  intros e0 le m s t le' m' out Hexec.
  induction Hexec; intros He Hchk Hg HN; subst; cbn [fn_chk] in Hchk; try discriminate Hchk.
  - split; [apply fp_refl | split; [exact Hg | split; [exact HN | noret]]].
  - split; [| split; [exact Hg | split; [exact HN | noret]]].
    eapply store_fp; [exact Hchk | exact Hg | eapply exec_Sassign; eassumption].
  - apply andb_prop in Hchk as [H1 H2]. split; [apply fp_refl | split; [| split; [| noret]]].
    + rewrite PTree.gso; [exact Hg |]. intros E. subst. rewrite Pos.eqb_refl in H1. discriminate H1.
    + apply npset; [exact HN |]. intros X. rewrite X in H2. cbn in H2.
      eapply npx_sound; [exact H2 | exact HN | eassumption].
  - apply andb_prop in Hchk as [Hc Ho].
    split; [eapply (Hcall optid); [exact Hc | exact Hg | eapply exec_Scall; eassumption] |].
    destruct optid as [ti |]; cbn [set_opttemp]; [| split; [exact Hg | split; [exact HN | noret]]].
    apply andb_prop in Ho as [O1 O2]. split; [| split; [| noret]].
    + rewrite PTree.gso; [exact Hg |]. intros E. subst. rewrite Pos.eqb_refl in O1. discriminate O1.
    + apply npset; [exact HN |]. intros X. rewrite X in O2. discriminate O2.
  - apply andb_prop in Hchk as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hg HN) as (F1 & G1 & N1 & _).
    destruct (IHHexec2 eq_refl H2 G1 N1) as (F2 & G2 & N2 & R2).
    split; [exact (fp_trans _ _ _ _ _ _ F1 F2) | auto].
  - apply andb_prop in Hchk as [H1 _]. exact (IHHexec eq_refl H1 Hg HN).
  - apply andb_prop in Hchk as [H1 H2].
    apply IHHexec; [reflexivity | destruct b; assumption | exact Hg | exact HN].
  - split; [apply fp_refl | split; [exact Hg | split; [exact HN | noret]]].
  - split; [apply fp_refl | split; [exact Hg | split; [exact HN |]]].
    intros v0 ty X. injection X as <- <-. eapply npx_sound; [exact Hchk | exact HN | eassumption].
  - split; [apply fp_refl | split; [exact Hg | split; [exact HN | noret]]].
  - split; [apply fp_refl | split; [exact Hg | split; [exact HN | noret]]].
  - apply andb_prop in Hchk as [H1 _].
    destruct (IHHexec eq_refl H1 Hg HN) as (F1 & G1 & N1 & R1).
    split; [exact F1 | split; [exact G1 | split; [exact N1 |]]].
    match goal with X : out_break_or_return _ _ |- _ => inv X end; [noret | exact R1].
  - apply andb_prop in Hchk as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hg HN) as (F1 & G1 & N1 & _).
    destruct (IHHexec2 eq_refl H2 G1 N1) as (F2 & G2 & N2 & R2).
    split; [exact (fp_trans _ _ _ _ _ _ F1 F2) | split; [exact G2 | split; [exact N2 |]]].
    match goal with X : out_break_or_return _ _ |- _ => inv X end; [noret | exact R2].
  - pose proof Hchk as Hchk0. apply andb_prop in Hchk as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hg HN) as (F1 & G1 & N1 & _).
    destruct (IHHexec2 eq_refl H2 G1 N1) as (F2 & G2 & N2 & _).
    destruct (IHHexec3 eq_refl Hchk0 G2 N2) as (F3 & G3 & N3 & R3).
    split; [exact (fp_trans _ _ _ _ _ _ F1 (fp_trans _ _ _ _ _ _ F2 F3)) | auto].
  - destruct (IHHexec eq_refl (ls_seq _ (ls_sel _ _ Hchk)) Hg HN) as (F1 & G1 & N1 & R1).
    split; [exact F1 | split; [exact G1 | split; [exact N1 |]]].
    intros v0 ty X. destruct out; cbn [outcome_switch] in X; try discriminate X. exact (R1 _ _ X).
Qed.
End FN.

(* ---- the entry's temporaries ---- *)
Lemma undef_temps_v : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof.
  induction l as [| [i ty] l IH]; intros x v H; cbn [create_undef_temps] in H.
  - rewrite PTree.gempty in H. discriminate H.
  - rewrite PTree.gsspec in H. destruct (peq x i); [injection H as <-; reflexivity | exact (IH _ _ H)].
Qed.

Lemma bind_other : forall ps vs le le' x, bind_parameter_temps ps vs le = Some le' ->
  existsb (Pos.eqb x) (map fst ps) = false -> le' ! x = le ! x.
Proof.
  induction ps as [| [i ty] ps IH]; intros vs le le' x H N; destruct vs as [| v vs]; cbn in H; try discriminate H.
  - injection H as <-. reflexivity.
  - cbn [map fst existsb] in N. apply orb_false_iff in N as [N1 N2].
    rewrite (IH _ _ _ _ H N2). apply PTree.gso. intros ->. rewrite Pos.eqb_refl in N1. discriminate N1.
Qed.

Definition fn_ok (ge : genv) (g : ident) (cells : list (Z * Z)) (NP : list ident)
    (call_ok : expr -> list expr -> bool) (f : function) : bool :=
  match fn_vars f, fn_params f with
  | nil, (x, _) :: ps =>
      Pos.eqb x g && negb (existsb (Pos.eqb g) (map fst ps))
      && forallb (fun y => negb (existsb (Pos.eqb y) (map fst (fn_params f)))) NP
      && fn_chk ge g cells NP call_ok (fn_body f)
  | _, _ => false
  end.

(* a call of f with its first argument the pointer: the footprint, and a
   result that is no pointer *)
Definition fn_spec (ge : genv) (cells : list (Z * Z)) (f : function) : Prop :=
  forall bm om rest m t m' vres,
  eval_funcall function_entry2 ge m (Internal f) (Vptr bm om :: rest) t m' vres ->
  fp bm om cells m m' /\ np vres.

Lemma fn_funcall : forall ge g cells NP call_ok f,
  (forall bm om optid a al le m t le' m' out,
     call_ok a al = true -> le ! g = Some (Vptr bm om) ->
     exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t le' m' out ->
     fp bm om cells m m') ->
  fn_ok ge g cells NP call_ok f = true -> fn_spec ge cells f.
Proof.
  intros ge g cells NP call_ok f Hc Hok bm om rest m t m' vres Hev.
  unfold fn_ok in Hok. destruct (fn_vars f) eqn:Ev; [| discriminate Hok].
  destruct (fn_params f) as [| [x ty] ps] eqn:Ep; [discriminate Hok |].
  apply andb_prop in Hok as [Hok Hchk]. apply andb_prop in Hok as [Hok Hnp]. apply andb_prop in Hok as [Hx Hg].
  apply Pos.eqb_eq in Hx. subst x. apply negb_true_iff in Hg.
  inv Hev.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  rewrite Ev in *. rewrite Ep in *.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => rename H into Hb end.
  match type of Hb with _ = Some ?l => rename l into le0 end.
  assert (Hle : le0 ! g = Some (Vptr bm om)).
  { cbn [bind_parameter_temps] in Hb. rewrite (bind_other _ _ _ _ _ Hb Hg). apply PTree.gss. }
  assert (HN : NPle NP le0).
  { intros y v Hy Hv. unfold isnp in Hy. apply existsb_exists in Hy as (z & Iz & Ez).
    apply Pos.eqb_eq in Ez. subst z.
    pose proof (proj1 (forallb_forall _ _) Hnp y Iz) as X. cbn beta in X. apply negb_true_iff in X.
    rewrite (bind_other _ _ _ _ _ Hb X) in Hv. rewrite (undef_temps_v _ _ _ Hv).
    intros b o; discriminate. }
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (fn_walk ge g bm om cells empty_env NP call_ok (Hc bm om) _ _ _ _ _ _ _ _ H eq_refl Hchk Hle HN)
      as (F & _ & _ & R) end.
  match goal with H : Mem.free_list _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  split; [exact F |].
  match goal with H : outcome_result_value _ _ _ _ |- _ => rename H into Ho end.
  destruct out as [| | | [[v ty'] |]]; cbn in Ho; try contradiction;
    try (subst; intros b o; discriminate).
  - destruct (fn_return f); try contradiction; subst; intros b o; discriminate.
  - destruct Ho as (_ & Ho). eapply sem_cast_np; [exact Ho | exact (R _ _ eq_refl)].
  - destruct (fn_return f); try contradiction; subst; intros b o; discriminate.
Qed.

(* ---- calls to functions already summarized ---- *)
Definition first_g (g : ident) (a : expr) (al : list expr) : bool :=
  match a, al with
  | Evar _ (Tfunction (Tpointer (Tstruct s1 _) _ :: _) _ _), Etempvar x (Tpointer (Tstruct s2 _) _) :: _ =>
      Pos.eqb x g && Pos.eqb s1 s2
  | _, _ => false
  end.
Definition mvcall_ok (g : ident) (ids : list ident) (a : expr) (al : list expr) : bool :=
  is_call ids a && first_g g a al.

Lemma mvcall_fp : forall ge g ids cells,
  (forall fid, In fid ids -> exists f, resolves_to ge fid f /\ fn_spec ge cells f) ->
  forall bm om optid a al le m t le' m' out,
  mvcall_ok g ids a al = true -> le ! g = Some (Vptr bm om) ->
  exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t le' m' out ->
  fp bm om cells m m'.
Proof.
  intros ge g ids cells HT bm om optid a al le m t le' m' out Hok Hg Hx.
  unfold mvcall_ok in Hok. apply andb_prop in Hok as [Hc Ha].
  destruct (is_call_inv _ _ Hc) as (fid & targs & tres & cc & -> & I).
  destruct (HT fid I) as (f & Rf & Sf).
  destruct targs as [| ta targs]; [discriminate Ha |].
  destruct al as [| a1 al]; [cbn in Ha; destruct ta; try discriminate Ha; destruct ta; discriminate Ha |].
  destruct ta; try discriminate Ha. destruct ta; try discriminate Ha.
  destruct a1; try discriminate Ha.
  match type of Ha with first_g _ _ (Etempvar _ ?tt :: _) = _ => destruct tt; try discriminate Ha end.
  match type of Ha with first_g _ _ (Etempvar _ (Tpointer ?tt _) :: _) = _ => destruct tt; try discriminate Ha end.
  cbn [first_g] in Ha. apply andb_prop in Ha as [Hx1 _]. apply Pos.eqb_eq in Hx1. subst.
  destruct (scall_evar_inv2 _ _ _ _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _) eq_refl)
    as (b & fd & tyargs & tyres & cc' & vargs & vres & Hs & Hf & Hcl & Hel & Hev).
  rewrite (find_funct_res _ _ _ _ _ Rf Hs Hf) in Hev.
  cbn in Hcl. injection Hcl as <- <- <-.
  inv Hel.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H end;
    [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end].
  rewrite Hg in *. match goal with H : Some _ = Some _ |- _ => injection H as <- end.
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  exact (proj1 (Sf _ _ _ _ _ _ _ Hev)).
Qed.

(* ====================================================================== *)
(* The contract                                                           *)
(* ====================================================================== *)

(* AirWr.c_wr with a fresh result *)
Definition c_wri (nbase : positive) (R0 : list (positive * Z)) (ws : wset) : xcontract :=
  fun args g =>
  match c_wr nbase R0 ws args g with
  | Some [(g', _)] => Some [(gfresh g', Sfresh (g_nx g'))]
  | _ => None
  end.

Section WRI.
Variables (ge : genv) (nbase : positive) (R0 : list (positive * Z)) (gtab : list (ident * positive))
  (kv : list (positive * Z * memory_chunk * sval)) (m0 : mem)
  (uf : positive -> list (option val) -> Prop) (gp : meminj).
Hypothesis gp_old : forall b x, gp b = Some x -> Plt b (Mem.nextblock m0).

Theorem c_wri_sound : forall ws f args g cps E m vargs t m' vres,
  znodup (map fst ws) = true -> fn_spec ge (wsizes ws) f ->
  c_wri nbase R0 ws args g = Some cps -> MMg ge nbase R0 gtab kv m0 uf gp E m g ->
  Forall2 (fun a v => den ge m0 E a = Some v /\ sok nbase (g_nx g) a) args vargs ->
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
  exists c, In c cps /\ CM ge nbase R0 gtab kv m0 uf gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros ws f args g cps E m vargs t m' vres ND SP Hc MMh HF Hev. unfold c_wri in Hc.
  destruct (c_wr nbase R0 ws args g) as [[| [g' r] [|]] |] eqn:Ec; try discriminate Hc.
  injection Hc as <-.
  destruct (c_wr_sound ge nbase R0 gtab kv m0 uf gp gp_old ws args g _ E m vargs m' Vundef Ec
              (znodup_ok _ ND) MMh HF) as (c & Ic & Cc).
  { intros bm om rest ->. exact (proj1 (SP _ _ _ _ _ _ _ Hev)). }
  { reflexivity. }
  destruct Ic as [<- | []]. destruct Cc as (E2 & X2 & M2 & _ & _ & L2 & G2).
  assert (VO : val_old gp vres).
  { pose proof Ec as Ec'. unfold c_wr in Ec'.
    destruct args as [| a1 rest]; [discriminate Ec' |]. destruct a1; try discriminate Ec'.
    inversion HF as [| a v rest' vrest [Dp _] HF']; subst. cbn [SymExec2.den] in Dp. injection Dp as <-.
    pose proof (proj2 (SP _ _ _ _ _ _ _ Hev)) as N. destruct vres; try exact I. exfalso. exact (N _ _ eq_refl). }
  destruct (fresh_cm ge nbase R0 gtab kv (fun _ => None) (fun _ => false) m0 uf gp E2 m' g' vres M2 VO)
    as (E3 & X3 & M3 & D3 & SK3 & PL3 & LC3).
  exists (gfresh g', Sfresh (g_nx g')). split; [left; reflexivity |].
  exists E3. split; [exact (Ext_trans _ _ _ _ _ X2 X3 L2) |]. split; [exact M3 |]. split; [exact D3 |].
  split; [exact SK3 |]. split; [exact (Ple_trans _ _ _ L2 PL3) | rewrite LC3; exact G2].
Qed.
End WRI.

(* ====================================================================== *)
(* The five functions                                                     *)
(* ====================================================================== *)
Definition nocall (a : expr) (al : list expr) : bool := false.

Definition vxz_ws (ge : genv) : wset :=
  [(fo ge mario._MarioState mario._vel, Mfloat32); (fo ge mario._MarioState mario._vel + 8, Mfloat32)].

(* every body's check, and the written cells' offsets are distinct.  One
   lemma: computing ge12 (the link) takes minutes, the checks nothing *)
Definition mvx_chk (ge : genv) : bool :=
  fn_ok ge mario._m [] [mario._floorClass] nocall mario.f_mario_get_floor_class
  && fn_ok ge mario._m [] [] (mvcall_ok mario._m [mario._mario_get_floor_class]) mario.f_mario_floor_is_slope
  && fn_ok ge mario._m [] [mario._ret] nocall mario.f_mario_get_terrain_sound_addend
  && fn_ok ge mario._m (wsizes (vxz_ws ge)) [] nocall mario_step.f_mario_update_moving_sand
  && fn_ok ge mario._m (wsizes (vxz_ws ge)) [] nocall mario_step.f_mario_update_windy_ground
  && znodup (map fst (vxz_ws ge)).

Lemma mvx_chk12 : with_ge ge12 false mvx_chk = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma dm_gfc : (prog_defmap mario.prog) ! mario._mario_get_floor_class
  = Some (Gfun (Internal mario.f_mario_get_floor_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_fis : (prog_defmap mario.prog) ! mario._mario_floor_is_slope
  = Some (Gfun (Internal mario.f_mario_floor_is_slope)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_tsa : (prog_defmap mario.prog) ! mario._mario_get_terrain_sound_addend
  = Some (Gfun (Internal mario.f_mario_get_terrain_sound_addend)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ums : (prog_defmap mario_step.prog) ! mario_step._mario_update_moving_sand
  = Some (Gfun (Internal mario_step.f_mario_update_moving_sand)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_uwg : (prog_defmap mario_step.prog) ! mario_step._mario_update_windy_ground
  = Some (Gfun (Internal mario_step.f_mario_update_windy_ground)).
Proof. vm_compute. reflexivity. Qed.

(* the table: name, body, the cells it may write *)
Definition mvtab (ge : genv) : list (ident * wset) :=
  [(mario._mario_get_floor_class, []); (mario._mario_floor_is_slope, []);
   (mario._mario_get_terrain_sound_addend, []);
   (mario_step._mario_update_moving_sand, vxz_ws ge);
   (mario_step._mario_update_windy_ground, vxz_ws ge)].

Definition mvfind (ge : genv) (id : ident) : option wset :=
  option_map snd (find (fun p => Pos.eqb (fst p) id) (mvtab ge)).

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).

Lemma nocall_fp : forall (cells : list (Z * Z)) bm om (g : ident) optid a al le m t le' m' out,
  nocall a al = true -> le ! g = Some (Vptr bm om) ->
  exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
  fp bm om cells m m'.
Proof. intros. discriminate. Qed.

Lemma mvx_lp :
  fn_ok G mario._m [] [mario._floorClass] nocall mario.f_mario_get_floor_class = true
  /\ fn_ok G mario._m [] [] (mvcall_ok mario._m [mario._mario_get_floor_class]) mario.f_mario_floor_is_slope = true
  /\ fn_ok G mario._m [] [mario._ret] nocall mario.f_mario_get_terrain_sound_addend = true
  /\ fn_ok G mario._m (wsizes (vxz_ws G)) [] nocall mario_step.f_mario_update_moving_sand = true
  /\ fn_ok G mario._m (wsizes (vxz_ws G)) [] nocall mario_step.f_mario_update_windy_ground = true
  /\ znodup (map fst (vxz_ws G)) = true.
Proof.
  pose proof mvx_chk12 as W. unfold with_ge in W. rewrite (ge12_ok lp H12) in W.
  unfold mvx_chk in W. repeat rewrite andb_true_iff in W. tauto.
Qed.

Lemma gfc_spec : fn_spec G [] mario.f_mario_get_floor_class.
Proof.
  pose proof (proj1 mvx_lp) as W.
  eapply fn_funcall; [| exact W]. intros bm om. exact (nocall_fp [] bm om mario._m).
Qed.
Lemma fis_spec : fn_spec G [] mario.f_mario_floor_is_slope.
Proof.
  pose proof (proj1 (proj2 mvx_lp)) as W.
  eapply fn_funcall; [| exact W]. apply mvcall_fp. intros fid [<- | []].
  exists mario.f_mario_get_floor_class.
  split; [exact (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_gfc) | exact gfc_spec].
Qed.
Lemma tsa_spec : fn_spec G [] mario.f_mario_get_terrain_sound_addend.
Proof.
  pose proof (proj1 (proj2 (proj2 mvx_lp))) as W.
  eapply fn_funcall; [| exact W]. intros bm om. exact (nocall_fp [] bm om mario._m).
Qed.
Lemma ums_spec : fn_spec G (wsizes (vxz_ws G)) mario_step.f_mario_update_moving_sand.
Proof.
  pose proof (proj1 (proj2 (proj2 (proj2 mvx_lp)))) as W.
  eapply fn_funcall; [| exact W]. intros bm om. exact (nocall_fp _ bm om mario._m).
Qed.
Lemma uwg_spec : fn_spec G (wsizes (vxz_ws G)) mario_step.f_mario_update_windy_ground.
Proof.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 mvx_lp))))) as W.
  eapply fn_funcall; [| exact W]. intros bm om. exact (nocall_fp _ bm om mario._m).
Qed.

Lemma mvfind_spec : forall id ws fd, mvfind G id = Some ws -> sfun_lookup G id = Some fd ->
  exists f, fd = Internal f /\ fn_spec G (wsizes ws) f /\ znodup (map fst ws) = true.
Proof.
  intros id ws fd H Hl. pose proof (proj2 (proj2 (proj2 (proj2 (proj2 mvx_lp))))) as ND.
  pose proof (linked12_LO_mario lp H12) as LM. pose proof (linked12_LO_stp lp H12) as LS.
  unfold mvfind, mvtab in H. cbn [find fst] in H.
  repeat match type of H with
  | option_map snd (if Pos.eqb ?a id then _ else _) = _ =>
      destruct (Pos.eqb_spec a id) as [<- | _]; [cbn [option_map snd] in H; injection H as <- |]
  end; [ | | | | | discriminate H ].
  - exists mario.f_mario_get_floor_class. split; [exact (sfun_res _ _ _ _ (res_link lp _ _ _ LM dm_gfc) Hl) |].
    split; [exact gfc_spec | reflexivity].
  - exists mario.f_mario_floor_is_slope. split; [exact (sfun_res _ _ _ _ (res_link lp _ _ _ LM dm_fis) Hl) |].
    split; [exact fis_spec | reflexivity].
  - exists mario.f_mario_get_terrain_sound_addend. split; [exact (sfun_res _ _ _ _ (res_link lp _ _ _ LM dm_tsa) Hl) |].
    split; [exact tsa_spec | reflexivity].
  - exists mario_step.f_mario_update_moving_sand. split; [exact (sfun_res _ _ _ _ (res_link lp _ _ _ LS dm_ums) Hl) |].
    split; [exact ums_spec | exact ND].
  - exists mario_step.f_mario_update_windy_ground. split; [exact (sfun_res _ _ _ _ (res_link lp _ _ _ LS dm_uwg) Hl) |].
    split; [exact uwg_spec | exact ND].
Qed.
End LP.
