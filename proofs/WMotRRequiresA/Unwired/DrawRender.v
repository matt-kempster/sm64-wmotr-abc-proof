(* ======================================================================= *)
(* DrawRender.v (unwired: waits for the drawing calls in the frame,          *)
(* docs/drawing-plan.md) -- render_text_labels keeps the drawing walk's       *)
(* invariant with JX, the labels' state.  The loop over the labels is by      *)
(* hand: at label k the chunks of labels k .. are still handed out; what it   *)
(* does between the frees is DrawWalk.run_ok's.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Permutation.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit DrawPool DrawFmt DrawWalk DrawHud DrawLabels DrawText.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* the temps a statement sets; no return in it; it ends normally *)
Fixpoint stp_ (s : statement) : list ident :=
  match s with Sset x _ | Scall (Some x) _ _ | Sbuiltin (Some x) _ _ _ => [x] | Ssequence a b | Sloop a b | Sifthenelse _ a b => stp_ a ++ stp_ b
  | Sswitch _ ls => sls_ ls | Slabel _ a => stp_ a | _ => [] end
with sls_ (ls : labeled_statements) : list ident := match ls with LSnil => [] | LScons _ s r => stp_ s ++ sls_ r end.
Fixpoint nrt (s : statement) : bool :=
  match s with Sreturn _ | Sswitch _ _ | Slabel _ _ | Sgoto _ => false | Ssequence a b | Sloop a b | Sifthenelse _ a b => nrt a && nrt b | _ => true end.
Fixpoint nb (s : statement) : bool :=
  match s with Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true | Ssequence a b | Sifthenelse _ a b => nb a && nb b | Sloop a b => nrt a && nrt b | _ => false end.
Lemma out_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
  (nrt s = true -> forall v, out <> Out_return v) /\ (nb s = true -> out = Out_normal).
Proof.
  induction 1; cbn [nrt nb]; split; intros Hs; try discriminate Hs; try (intros; discriminate); try reflexivity;
    try (apply andb_prop in Hs as (A & B)); repeat match goal with H : _ /\ _ |- _ => destruct H end; auto.
  - destruct (H2 A). congruence.
  - destruct b; auto.
  - destruct b; auto.
  - intros w ->. match goal with O : out_break_or_return _ _ |- _ => inv O end. eapply H1; eauto.
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ reflexivity | edestruct H1; eauto ].
  - intros w ->. match goal with O : out_break_or_return _ _ |- _ => inv O end. eapply H4; eauto.
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ reflexivity | edestruct H4; eauto ].
  - apply H6. cbn. rewrite A, B. reflexivity.
  - apply H7. cbn. rewrite A, B. reflexivity.
Qed.
Lemma tmp_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> forall x, ~ In x (stp_ s) -> le' ! x = le ! x.
Proof.
  assert (Sq : forall ls, stp_ (seq_of_labeled_statement ls) = sls_ ls) by (induction ls as [ | c s r IH ]; [ reflexivity | cbn; rewrite IH; reflexivity ]).
  assert (Sd : forall ls x, In x (sls_ (select_switch_default ls)) -> In x (sls_ ls)).
  { induction ls as [ | c s r IH ]; intros x H; [ exact H | ]. destruct c; [ cbn in *; apply in_or_app; right; exact (IH _ H) | exact H ]. }
  assert (Sc : forall n ls r x, select_switch_case n ls = Some r -> In x (sls_ r) -> In x (sls_ ls)).
  { induction ls as [ | c s q IH ]; intros r x E H; [ discriminate E | ]. cbn in E. destruct c as [ c | ]; [ destruct (zeq c n); [ injection E as <-; exact H | ] | ]; cbn; apply in_or_app; right; exact (IH _ _ E H). }
  induction 1; intros x N; cbn [stp_] in N; try reflexivity; try (rewrite in_app_iff in N).
  - apply PTree.gso. intros ->. apply N. left. reflexivity.
  - destruct optid; [ | reflexivity ]. apply PTree.gso. intros ->. apply N. left. reflexivity.
  - destruct optid; [ | reflexivity ]. apply PTree.gso. intros ->. apply N. left. reflexivity.
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - apply IHexec_stmt. tauto.
  - apply IHexec_stmt. destruct b; tauto.
  - apply IHexec_stmt. tauto.
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - rewrite IHexec_stmt3, IHexec_stmt2, IHexec_stmt1 by (cbn [stp_]; rewrite ?in_app_iff; tauto). reflexivity.
  - apply IHexec_stmt. rewrite Sq. intros I. apply N. unfold select_switch in I. destruct (select_switch_case n sl) eqn:E; [ exact (Sc _ _ _ _ E I) | exact (Sd _ _ I) ].
Qed.

Fixpoint tl8 (n : nat) (s : statement) : statement := match n, s with S k, Ssequence _ b => tl8 k b | _, _ => s end.
Definition hd8 (s : statement) : statement := match s with Ssequence a _ => a | _ => s end.
Definition part (n : nat) : statement := hd8 (tl8 n (fn_body PR.f_render_text_labels)).
Definition FOR : statement := Eval cbv in part 7.
Definition JL : statement := Eval cbv in match FOR with Ssequence _ (Sloop (Ssequence _ (Ssequence j _)) _) => j | _ => Sskip end.
Eval cbv in (part 4).
Definition T1 : tab := filter (fun p => mem_id (fst p) [PR._char_to_glyph_index; PR._add_glyph_texture; PR._render_textrect; PR._clip_to_bounds; PR._alloc_display_list; PR._segmented_to_virtual]) T.
Lemma T1_len : length T1 = 6%nat. Proof. vm_compute. reflexivity. Qed.
Definition SP1 : list (ident * list acls) := filter (fun p => Pos.eqb (fst p) PR._guOrtho) SP.
Lemma T1_chk : tab_chk WG PG NG [] T1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma T1_chk1 : tab_chk WG PG NG SP1 T1 = true. Proof. vm_compute. reflexivity. Qed.
Definition ALLT : list ident := map fst (fn_temps PR.f_render_text_labels).
Lemma JL_chk : chk WG PG NG [] T1 [] ALLT [] [] false JL = true. Proof. vm_compute. reflexivity. Qed.
Definition RR : row := r0 PR.f_render_text_labels.
Definition FLr : list ident := fl_of WG PG T1 RR.
Definition SLr : list ident := sl_of PG RR.
Definition FL4 : list ident := filter (fun x => negb (Pos.eqb x PR.__g__3 || Pos.eqb x PR._t'6)) ALLT.
Eval vm_compute in (map (fun n => chk WG PG NG SP1 T1 [] FLr [] SLr false (part n)) [0;1;2;3;4;5;6;7;8]%nat, map (fun n => nb (part n)) [0;1;2;3;4;5;6;7;8]%nat,
  chk WG PG NG [] T1 [] FL4 [] [PR._t'6] false (part 8), mem_id PR.__g__3 FLr, mem_id PR._t'6 FLr, length SLr).
