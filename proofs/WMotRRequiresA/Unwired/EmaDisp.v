(* ======================================================================= *)
(* EmaDisp.v -- the real mario_execute_cutscene_action for the three actions  *)
(* in which Mario must stay put (4874, 536875782, 6450).                     *)
(*   ret0_run    a body whose every return is `return 0;` returns 0          *)
(*   disp_wp     quicksand check (bit 17 of the action is clear: nothing),   *)
(*               switch, handler, and at most one store to particleFlags     *)
(*   disp_run    of the linked program: the handler ran, the result is 0     *)
(* So the action loop of execute_mario_action makes one pass.                *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_collision mario mario_actions_cutscene level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require ObjKit AirXc InteractFoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CopyHold StepCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require TalkText.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require Import MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld.
From SM64.Proofs.WMotRRequiresA Require FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls EmaHand.
Import ListNotations.
Module CUT := mario_actions_cutscene.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

(* ---- 1. every return is `return 0;` ---- *)
Fixpoint rz (s : statement) : bool :=
  match s with
  | Sreturn (Some (Econst_int i (Tint I32 Signed _))) => Int.eq i Int.zero
  | Sreturn _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => rz a && rz b
  | Sswitch _ ls => rzl ls
  | Slabel _ a => rz a
  | _ => true
  end
with rzl (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s r => rz s && rzl r end.
Lemma rzl_seq : forall ls, rzl ls = true -> rz (seq_of_labeled_statement ls) = true.
Proof. induction ls; intros H; cbn in *; [ reflexivity | ]. apply andb_prop in H as (A & B). rewrite A, (IHls B). reflexivity. Qed.
Lemma rzl_def : forall ls, rzl ls = true -> rzl (select_switch_default ls) = true.
Proof. induction ls as [ | [z|] s r IH ]; intros H; cbn in *; [ reflexivity | apply andb_prop in H as (A & B); exact (IH B) | exact H ]. Qed.
Lemma rzl_case : forall n ls r, rzl ls = true -> select_switch_case n ls = Some r -> rzl r = true.
Proof.
  induction ls as [ | [z|] s r IH ]; intros q H E; cbn in *; [ discriminate E | | ]; pose proof H as H0; apply andb_prop in H0 as (A & B).
  - destruct (zeq z n); [ injection E as <-; exact H | exact (IH _ B E) ].
  - exact (IH _ B E).
Qed.
Lemma rzl_sel : forall n ls, rzl ls = true -> rzl (select_switch n ls) = true.
Proof. intros n ls H. unfold select_switch. destruct (select_switch_case n ls) eqn:E; [ exact (rzl_case _ _ _ H E) | exact (rzl_def _ H) ]. Qed.
Definition oz (o : outcome) : Prop := match o with Out_return r => exists a, r = Some (Vint Int.zero, Tint I32 Signed a) | _ => True end.
Lemma rz_run : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> rz s = true -> oz out.
Proof.
  intros ge e le m s t le' m' out X. induction X; intros R; cbn [rz] in R; try exact I; try discriminate R;
    try (apply andb_prop in R as (A & B)).
  - exact (IHX2 B).
  - exact (IHX A).
  - apply IHX. destruct b; assumption.
  - destruct a as [i ty | | | | | | | | | | | | |]; try discriminate R. destruct ty as [| [] [] ? | | | | | | |]; try discriminate R.
    pose proof (Int.eq_spec i Int.zero) as Q. rewrite R in Q. subst i. cbn [typeof].
    match goal with K : eval_expr _ _ _ _ _ _ |- _ => inv K; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
    eexists. reflexivity.
  - pose proof (IHX A) as Z. match goal with K : out_break_or_return _ _ |- _ => inv K end; [ exact I | exact Z ].
  - pose proof (IHX2 B) as Z. match goal with K : out_break_or_return _ _ |- _ => inv K end; [ exact I | exact Z ].
  - apply IHX3. cbn [rz]. rewrite A, B. reflexivity.
  - pose proof (IHX (rzl_seq _ (rzl_sel _ _ R))) as Z. destruct out; cbn in *; auto.
Qed.
Lemma ret0_run : forall ge f m va t m' vr, rz (fn_body f) = true -> fn_return f = tint ->
  eval_funcall function_entry2 ge m (Internal f) va t m' vr -> vr = Vint (Int.repr 0).
Proof.
  intros ge f m va t m' vr R T H. inv H.
  match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (rz_run _ _ _ _ _ _ _ _ _ X R) as Z end.
  match goal with K : outcome_result_value _ _ _ _ |- _ => rewrite T in K; rename K into O end.
  destruct out as [ | | | r]; cbn in Z, O; try contradiction. destruct Z as (a & ->). destruct O as (_ & C). cbn in C. injection C as <-. reflexivity.
Qed.

(* the case a closed switch value picks, by Z.eqb *)
Fixpoint pick (n : Z) (ls d : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => d
  | LScons (Some k) _ r => if Z.eqb k n then ls else pick n r d
  | LScons None _ r => pick n r d end.
Lemma pick_eq : forall n ls, select_switch n ls = pick n ls (select_switch_default ls).
Proof.
  intros n ls. unfold select_switch. generalize (select_switch_default ls) as d. induction ls as [ | [z|] s r IH ]; intros d; cbn; [ reflexivity | | apply IH ].
  destruct (zeq z n) as [-> | N]; [ rewrite Z.eqb_refl; reflexivity | ]. apply Z.eqb_neq in N. rewrite N. apply IH.
Qed.

(* ---- 2. the dispatcher ---- *)
Section W.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rq : resolves_to ge CUT._check_for_instant_quicksand CUT.f_check_for_instant_quicksand.
Variable bm : block.
Notation evf := (eval_funcall function_entry2 ge).
Lemma res_i : forall g f, resolves_to ge g f -> forall b fd, Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof. intros g f R b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (R _ _ S F). Qed.
Definition stay_act (a : Z) : Prop := a = 4874 \/ a = 536875782 \/ a = 6450.
Definition hand (a : Z) : ident * function :=
  if a =? 4874 then (CUT._act_waiting_for_dialog, CUT.f_act_waiting_for_dialog)
  else if a =? 536875782 then (CUT._act_reading_npc_dialog, CUT.f_act_reading_npc_dialog)
  else (CUT._act_spawn_no_spin_airborne, CUT.f_act_spawn_no_spin_airborne).
Lemma hand_rz : forall a, rz (fn_body (snd (hand a))) = true /\ fn_return (snd (hand a)) = tint.
Proof. intros a. unfold hand. destruct (a =? 4874); [ | destruct (a =? 536875782) ]; split; vm_compute; reflexivity. Qed.

Lemma cifq_run : forall m a t m' vr, stay_act a -> Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) ->
  evf m (Internal CUT.f_check_for_instant_quicksand) [Vptr bm (Ptrofs.repr 0)] t m' vr -> m' = m /\ vr = Vint (Int.repr 0).
Proof using Hcenv Hcm.
  intros m a t m' vr A La H. fstart CUT.f_check_for_instant_quicksand.
  destruct A as [-> | [-> | ->]].
  all: stp; stp; stp; stp; apply wp_seta; intros ?; evs; stp; apply wp_seta; intros ?; evs; apply TalkText.wp_if_any; evs.
  1, 3, 5: stp; fgt ge Hcm bm CUT._m 12; gkn; stp.
  1-3: any1; unfold bop; any1; unfold cst; any1.
  all: repeat first [ stp | unfold cond; bv; evs | unfold bop, cst; any1 ].
  all: try (unfold Post; evs; repeat any1; auto).

Qed.

Variable a : Z.
Hypothesis A : stay_act a.
Hypothesis Rh : resolves_to ge (fst (hand a)) (snd (hand a)).
Ltac sw := let n := fresh "n" in let E := fresh "E" in intros n E;
  match type of E with sem_switch_arg (Vint ?i) _ = _ => change (Some (Int.unsigned i) = Some n) in E;
    let r := eval vm_compute in (Int.unsigned i) in change (Int.unsigned i) with r in E end; injection E as <-;
  rewrite pick_eq; lazy beta iota zeta delta [pick select_switch_default Z.eqb Pos.eqb];
  cbn [seq_of_labeled_statement].
Theorem disp_wp : forall m t m' vr, Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) ->
  evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm (Ptrofs.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ exists t1 m1, evf m (Internal (snd (hand a))) [Vptr bm (Ptrofs.repr 0)] t1 m1 (Vint (Int.repr 0))
    /\ (m' = m1 \/ exists w, Mem.store Mint32 m1 bm 8 w = Some m').
Proof using All.
  intros m t m' vr La H. fstart CUT.f_mario_execute_cutscene_action.
  stp. stp. stp. callee (res_i _ _ Rq) m1 EV. apply (cifq_run _ a _ _ _ A La) in EV as (-> & ->). evs.
  stp. stp. stp. stp. fgt ge Hcm bm CUT._m 12; gkn.
  destruct A as [-> | [-> | ->]]; cbn [hand fst snd Z.eqb Pos.eqb] in *.
  all: apply wp_switch; [ exact Hcenv | ]; evs; sw.
  all: stp; stp; stp; stp; intros v2 m2 (b2 & fd2 & t2 & F1 & F2 & EV); rewrite (res_i _ _ Rh _ _ F1 F2) in EV; clear F1 F2;
    match type of EV with eval_funcall _ _ _ (Internal ?f) _ _ _ _ => let R := fresh "R" in
      assert (R : rz (fn_body f) = true) by (vm_compute; reflexivity); pose proof (ret0_run ge f _ _ _ _ _ R eq_refl EV); clear R end; subst v2; evs.
  all: stp; stp; unfold outcome_switch; evs.
  all: stp; stp; apply TalkText.wp_if_any; evs; [ stp; apply wp_seta; intros ?; evs; apply wp_seta; intros ?; evs | apply wp_seta; intros ?; evs ].
  all: apply TalkText.wp_if_any; evs; [ stp; apply wp_seta; intros ?; evs; fpt ge Hcenv Hcm bm CUT._m 8; evs | stp ].
  1, 3, 5, 7, 9, 11: any1; any1; any1; intros m3 S.
  all: stp.
  all: unfold Post; evs; (split; [ reflexivity | ]);
    exists t2, m2; (split; [ exact EV | ]).
  all: first [ left; reflexivity | right; eexists; match goal with S : Mem.store _ _ _ _ _ = Some _ |- _ => exact S end ].
Qed.
End W.

(* ---- 3. the linked program, for the two talking actions ---- *)
Section LINK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Lemma store8 : forall m m' w pool mo, Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
  Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> Mem.store Mint32 m bm 8 w = Some m' -> STAY G bm m m'.
Proof using Hbm.
  intros m m' w pool mo Sp Lo S.
  assert (N : forall id b, In id (object_list_processor._gObjectPool :: stay_ids) -> Genv.find_symbol G id = Some b -> b <> bm).
  { intros id b I Sb ->. pose proof (Genv.genv_vars_inj _ _ _ Hbm Sb) as E. subst id. unfold stay_ids in I. cbn [In] in I.
    destruct I as [I | [I | [I | []]]]; vm_compute in I; discriminate I. }
  pose proof (N _ pool (or_introl eq_refl) Sp) as Np. split.
  - intros z ch I. apply (Mem.load_store_other _ _ _ _ _ _ S). right. unfold bm_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
  - intros id b ch z I Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (N id b (or_intror I) Sb).
  - intros p o d L _. rewrite Lo in L. injection L as <- <-. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact Np.
  - intros p o k L _ _. rewrite Lo in L. injection L as <- <-. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact Np.
Qed.
Lemma cenv_ma : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof using H12. intros id co Hc. exact (linkorder_comp_env_extends lp _ id co (linked12_LO_mario lp H12) Hc). Qed.
Lemma res_cut : forall id f, (prog_defmap CUT.prog) ! id = Some (Gfun (Internal f)) -> resolves_to G id f.
Proof using H12. intros id f D. exact (AirXc.res_link lp _ _ _ (linked12_LO_cut lp H12) D). Qed.
Theorem disp_run : forall a m t m' vr, stay_act a -> Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 G m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t m' vr ->
  vr = Vint Int.zero /\ exists t1 m1, eval_funcall function_entry2 G m (Internal (snd (hand a))) [Vptr bm Ptrofs.zero] t1 m1 (Vint Int.zero)
    /\ (m' = m1 \/ exists w, Mem.store Mint32 m1 bm 8 w = Some m').
Proof using H12.
  intros a m t m' vr A La H.
  assert (Rq : resolves_to G CUT._check_for_instant_quicksand CUT.f_check_for_instant_quicksand) by (apply res_cut; vm_compute; reflexivity).
  refine (disp_wp G (TalkText.cenv_sl lp H12) cenv_ma Rq bm a A _ m t m' vr La H).
  apply res_cut. unfold hand. destruct (a =? 4874); [ | destruct (a =? 536875782) ]; vm_compute; reflexivity.
Qed.

Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.
(* READ's actionState s goes to s + 1, 8 stays *)
Theorem disp_talk : forall a m t m' vr c s, a = 4874 \/ a = 536875782 -> Plt bm (Mem.nextblock m) -> fworld lp bm m ->
  read_cells bm m c -> budget_ok c -> Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) -> fresh bm m ->
  (a = 536875782 -> Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) /\ 0 <= s <= 22) ->
  eval_funcall function_entry2 G m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t m' vr ->
  vr = Vint Int.zero /\ STAYX G bm m m' /\ (a = 536875782 -> Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr (if s =? 8 then 8 else s + 1)))).
Proof using All.
  intros a m t m' vr c s A V FW RC Hb La Hf Hs H.
  destruct (disp_run a m t m' vr ltac:(unfold stay_act; tauto) La H) as (-> & t1 & m1 & EV & T). split; [ reflexivity | ].
  assert (X : STAYX G bm m m1 /\ (a = 536875782 -> Mem.load Mint16unsigned m1 bm 24 = Some (Vint (Int.repr (if s =? 8 then 8 else s + 1))))).
  { destruct A as [-> | ->]; cbn [hand snd Z.eqb Pos.eqb] in EV.
    - destruct (wait_stay lp H12 Hdma Hsq Hsqf bm Hbm m t1 m1 _ c V FW RC Hb La Hf EV) as (X & _). split; [ exact X | discriminate ].
    - destruct (Hs eq_refl) as (Ls & Rs). destruct (read_stay lp H12 Hdma Hsq Hsqf bm Hbm m t1 m1 _ c s V FW RC Hb La Hf Ls Rs EV) as (X & Y).
      exact (conj X (fun _ => Y)). }
  destruct T as [-> | (w & S)]; [ exact X | ]. destruct X as (X & Y).
  assert (O : exists pool mo, Genv.find_symbol G object_list_processor._gObjectPool = Some pool /\ Mem.load Mint32 m1 bm 136 = Some (Vptr pool mo)).
  { destruct FW as (_ & _ & _ & _ & (_ & (d & F) & _) & _). exists (FfWorld.fw_bo d), (FfWorld.fw_oo d). split; [ exact (FfWorld.ff_Spool _ _ _ _ F) | ].
    rewrite (sx_bm _ _ _ _ X 136 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12) ltac:(lia)). exact (FfWorld.ff_Lo _ _ _ _ F). }
  destruct O as (pool & mo & Sp & Lo). pose proof (store8 _ _ _ _ _ Sp Lo S) as Z. split; [ exact (STAYX_trans _ _ _ _ _ X (stay_x _ _ _ _ Z)) | ].
  intros E. rewrite (sy_bm _ _ _ _ Z 24 Mint16unsigned ltac:(unfold bm_cells; cbn [In]; auto 12)). exact (Y E).
Qed.
End LINK.
