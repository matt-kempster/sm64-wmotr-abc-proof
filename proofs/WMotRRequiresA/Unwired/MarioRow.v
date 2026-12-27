(* ======================================================================= *)
(* MarioRow.v -- the rows of sParticleTypes read out of memory (TabDef.TABS) *)
(* for MarioTurn's loop.                                                    *)
(*   flag_lt   a row whose flag is not zero is one of the first 18: Hflag    *)
(*   row_of    the arguments of a spawn from such a row: its script is one   *)
(*             of ParticleBits.TAB's                                         *)
(* 16 of the 18 are in LinkWalk.bset (MarioPart.ROWA), the two of ObjLists.   *)
(* waves are not: ParticleBits.wave_rows.                                   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
From SM64.Proofs.WMotRRequiresA Require Tabs RenderAnim LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjLists ParticleBits MarioTurn.
Import ListNotations.
Local Open Scope Z_scope.
Module OLP := object_list_processor.
Module RA := RenderAnim.
Module MT := MarioTurn.

Definition PP : type := Tstruct OLP._ParticleProperties noattr.
Definition fldE (f : ident) (ty : type) : expr := Efield (Ederef (Ebinop Oadd (Evar OLP._sParticleTypes (tarray PP 19)) (Etempvar OLP._i tint) (tptr PP)) PP) f ty.
Lemma e6 : MT.E6 = fldE OLP._particleFlag tuint. Proof. reflexivity. Qed.
Lemma e5 : MT.E5 = fldE OLP._behavior (tptr tuint). Proof. reflexivity. Qed.

(* the table's cells, by computation *)
Lemma pt_in : In OLP._sParticleTypes tab_ids /\ tini OLP._sParticleTypes = gvar_init OLP.v_sParticleTypes.
Proof.
  apply Tabs.tini_in. apply (nth_error_In _ (match find (fun i => match nth_error tab_ids i with Some x => Pos.eqb x OLP._sParticleTypes | None => false end) (seq 0 60) with Some i => i | None => 0%nat end)).
  vm_compute. reflexivity.
Qed.
Definition row_b (i : nat) : bool :=
  match nth_error (gvar_init OLP.v_sParticleTypes) (5 * i + 4) with
  | Some (Init_addrof s o) => ObjLists.mem_i s (map snd ParticleBits.TAB) && Ptrofs.eq o Ptrofs.zero
      && existsb (fun c => (fst c =? 16 * Z.of_nat i + 12) && match snd c with Init_addrof s' o' => Pos.eqb s s' && Ptrofs.eq o' Ptrofs.zero | _ => false end) (Tabs.cells 0 (gvar_init OLP.v_sParticleTypes))
  | _ => false end.
Lemma rows_b : forallb row_b (seq 0 18) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma row_cell : forall i, 0 <= i < 18 -> exists s, In s (map snd ParticleBits.TAB) /\ In (16 * i + 12, Init_addrof s Ptrofs.zero) (Tabs.cells 0 (tini OLP._sParticleTypes)).
Proof.
  intros i Hi. rewrite (proj2 pt_in). pose proof (proj1 (forallb_forall _ _) rows_b (Z.to_nat i) ltac:(apply in_seq; lia)) as Q. unfold row_b in Q.
  destruct (nth_error _ _) as [[ | | | | | | | s o ]|]; try discriminate Q. apply andb_prop in Q as (Q & R). apply andb_prop in Q as (Q & _). exists s.
  split; [ exact (proj1 (ObjLists.mem_i_in _ _) Q) | ]. apply existsb_exists in R as ((k & d) & I & R). cbn [fst snd] in R. apply andb_prop in R as (R1 & R2). apply Z.eqb_eq in R1.
  destruct d; try discriminate R2. apply andb_prop in R2 as (R2 & R3). apply Pos.eqb_eq in R2. pose proof (Ptrofs.eq_spec i1 Ptrofs.zero) as E. rewrite R3 in E. subst. rewrite Z2Nat.id in I by lia. exact I.
Qed.
Lemma last_cell : In (288, Init_int32 Int.zero) (Tabs.cells 0 (tini OLP._sParticleTypes)).
Proof. rewrite (proj2 pt_in). apply (nth_error_In _ 90). vm_compute. reflexivity. Qed.

Lemma pp_val : option_map (fun co => (co_sizeof co, co_members co)) ((prog_comp_env OLP.prog) ! OLP._ParticleProperties) = Some (16, [Member_plain OLP._particleFlag tuint; Member_plain OLP._activeParticleFlag tuint; Member_plain OLP._model tuchar; Member_plain OLP._behavior (tptr tuint)]).
Proof. vm_compute. reflexivity. Qed.
Lemma co_gen : forall (o o' : option composite) z ms, (forall co, o = Some co -> o' = Some co) -> option_map (fun co => (co_sizeof co, co_members co)) o = Some (z, ms) ->
  exists co, o' = Some co /\ co_sizeof co = z /\ co_members co = ms.
Proof. intros o o' z ms H E. destruct o as [co|]; [ | discriminate E ]. injection E as <- <-. exists co. split; [ exact (H co eq_refl) | split; reflexivity ]. Qed.

Section ROWS.
Variable ge : genv.
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Lemma pp_co : exists co, (genv_cenv ge) ! OLP._ParticleProperties = Some co /\ co_sizeof co = 16
  /\ co_members co = [Member_plain OLP._particleFlag tuint; Member_plain OLP._activeParticleFlag tuint; Member_plain OLP._model tuchar; Member_plain OLP._behavior (tptr tuint)].
Proof. exact (co_gen _ _ _ _ (Hcm _) pp_val). Qed.
Lemma fld_ev : forall le m i f ty v ch d, (forall ms, ms = [Member_plain OLP._particleFlag tuint; Member_plain OLP._activeParticleFlag tuint; Member_plain OLP._model tuchar; Member_plain OLP._behavior (tptr tuint)] -> field_offset ge f ms = Errors.OK (d, Full)) ->
  access_mode ty = By_value ch -> 0 <= i <= 18 -> 0 <= d <= 12 -> le ! OLP._i = Some (Vint (Int.repr i)) -> eval_expr ge empty_env le m (fldE f ty) v ->
  exists b, Genv.find_symbol ge OLP._sParticleTypes = Some b /\ Mem.load ch m b (16 * i + d) = Some v.
Proof.
  intros le m i f ty v ch d Fo Am Hi Hd I H. destruct pp_co as (co & Co & Sz & Ms). unfold fldE, PP in H.
  inv H. match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end.
  2:{ match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; discriminate Ht end. }
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
  match goal with Hc : (genv_cenv ge) ! _ = Some ?c, Hf : field_offset _ _ _ = Errors.OK _ |- _ => rewrite Co in Hc; injection Hc as <-; rewrite (Fo _ Ms) in Hf; injection Hf; intros; subst end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *.
  match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D end; try match goal with A : access_mode (Tstruct _ _) = _ |- _ => cbn in A; discriminate A end.
  match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in He as (v1 & v2 & A & B & C) end.
  apply RA.ev_temp in B. rewrite I in B. injection B as <-.
  apply RA.ev_fun in A as (b1 & Sb & ->); [ | apply PTree.gempty | reflexivity ].
  unfold sem_binary_operation, sem_add in C. cbn [typeof classify_add typeconv remove_attributes change_attributes tarray] in C. cbn in C. rewrite Co, Sz in C. injection C as <- <-.
  exists b1. split; [ exact Sb | ]. match goal with D : deref_loc ty _ _ _ _ _ |- _ => inv D end; try congruence.
  match goal with A1 : access_mode ty = By_value ?c, L : Mem.loadv ?c _ _ = _ |- _ => rewrite Am in A1; injection A1 as <-; cbn [Mem.loadv] in L; rename L into L0 end.
  rewrite <- L0. f_equal. unfold Ptrofs.of_ints. rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (U : forall x, 0 <= x <= 400 -> Ptrofs.unsigned (Ptrofs.repr x) = x) by (intros x Hx; apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite Ptrofs.add_zero_l. unfold Ptrofs.add, Ptrofs.mul. rewrite (U 16), (U i), (U (16 * i)) by lia.
  match goal with |- 16 * i + ?x = _ => rewrite (U x), U by lia | |- _ = 16 * i + ?x => rewrite (U x), U by lia end. reflexivity.
Qed.
Theorem flag_lt : forall le m i v, TABS ge m -> 0 <= i <= MT.NI -> le ! OLP._i = Some (Vint (Int.repr i)) -> eval_expr ge empty_env le m MT.E6 v -> v <> Vint Int.zero -> i < MT.NI.
Proof.
  intros le m i v T Hi I E N. unfold MT.NI in *. destruct (Z.eq_dec i 18) as [-> | Q]; [ exfalso | lia ]. rewrite e6 in E.
  apply (fld_ev le m 18 _ _ v Mint32 0) in E as (b & Sb & L); [ | intros ms ->; reflexivity | reflexivity | lia | lia | exact I ].
  destruct (Tabs.tabs_cell ge m _ b _ _ T (proj1 pt_in) Sb last_cell) as (w & Lw & Vw). unfold MWFReal.idata_val in Vw. change (16 * 18 + 0) with 288 in L. rewrite Lw in L. injection L as ->. exact (N Vw).
Qed.
Theorem row_of : forall m vs, TABS ge m -> MT.ROW ge m vs -> exists a b s bs, vs = [a; b; Vptr bs Ptrofs.zero] /\ In s (map snd ParticleBits.TAB) /\ Genv.find_symbol ge s = Some bs.
Proof.
  intros m vs T (le & i & v3 & v4 & v5 & Hi & I & _ & _ & E5 & Ea). unfold MT.NI in Hi. rewrite e5 in E5.
  apply (fld_ev _ m i _ _ v5 Mint32 12) in E5 as (b & Sb & L); [ | intros ms ->; reflexivity | reflexivity | lia | lia | rewrite !PTree.gso by RA.neq; exact I ].
  destruct (row_cell i Hi) as (s & Is & Ic). destruct (Tabs.tabs_cell ge m _ b _ _ T (proj1 pt_in) Sb Ic) as (w & Lw & Vw). unfold MWFReal.idata_val in Vw. destruct Vw as (bs & Ss & ->).
  rewrite Lw in L. injection L as <-.
  unfold MT.ARGS, MT.ATYS in Ea. cbn in Ea. inv Ea. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with Q : eval_expr _ _ _ _ (Etempvar OLP._t'5 _) _ |- _ => apply RA.ev_temp in Q; rewrite PTree.gss in Q; injection Q as <- end.
  match goal with Q : sem_cast (Vptr bs _) _ _ _ = Some _ |- _ => cbn in Q; injection Q as <- end.
  do 2 eexists. exists s, bs. split; [ reflexivity | exact (conj Is Ss) ].
Qed.
End ROWS.
