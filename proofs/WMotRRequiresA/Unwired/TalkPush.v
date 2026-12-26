(* ======================================================================= *)
(* TalkPush.v -- pieces of case (d) of MarioHold's plan, Mario starts        *)
(* talking to the buddy (MarioEma.Htalk_start).                             *)
(*   near_fin    a point within 150 of the buddy is in the strip (`near`)    *)
(*   push_near   push_mario_out_of_object's new point, buddy + d * (s, c)    *)
(*               with |d| <= 140 and |s|, |c| <= 1, is in the strip.  So the *)
(*               push needs no exact length (no sqrtf value): pushed or not, *)
(*               he is in the strip                                         *)
(*   near_unl    beside the buddy and not talking: no lid of an unlocked     *)
(*               level is there (keep_start's no_unl)                       *)
(*   wait_sma    set_mario_action(m, 4874, 0), run for real: the action is   *)
(*               4874, actionState 0, bytes 4..8 and 12..32 of his state only *)
(* The run of push_mario_out_of_object is TalkRun.push_run; H after the talk *)
(* starts is HoldKeep.start_more.                                           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore MarioHold CopyHold SpawnStay StepCalls.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. the strip ---- *)
Lemma fin_btw : forall lo hi a b f, Z.abs lo <= 20000 -> Z.abs hi <= 20000 -> lo <= a -> b <= hi -> fin a b f -> btw lo hi f = true.
Proof.
  intros lo hi a b f L H La Hb (F & R1 & R2). destruct (fi_v lo L) as ((Fl & _) & Vl). destruct (fi_v hi H) as ((Fh & _) & Vh).
  apply IZR_le in La, Hb. unfold btw. apply andb_true_intro.
  split; (apply (cmp_R Cle); [ assumption | assumption | cbn; rewrite ?Vl, ?Vh; lra ]).
Qed.
Lemma near_fin : forall x z, fin 3534 3834 x -> fin 4510 4810 z -> near x z = true.
Proof.
  intros x z X Z. unfold near. apply andb_true_intro. split; eapply fin_btw; try eassumption; lia.
Qed.
Lemma feq_fin : forall f z, Z.abs z <= 20000 -> feq f z = true -> fin z z f.
Proof.
  intros f z Hz H. apply feq_btw in H. unfold btw in H. apply andb_prop in H as (A & B). destruct (fi_v z Hz) as ((Fz & _) & Vz).
  assert (F : F32 f = true).
  { destruct f as [s | s | s pl e | s m e Hb]; try reflexivity; destruct (fi z) as [s0 | s0 | s0 pl0 e0 | s0 m0 e0 Hb0]; try discriminate Fz;
      destruct s; try destruct s0; first [ discriminate A | discriminate B ]. }
  apply (cmp_R Cle) in A; [ | assumption .. ]. apply (cmp_R Cle) in B; [ | assumption .. ]. cbn in A, B. rewrite Vz in A, B.
  split; [ exact F | split; assumption ].
Qed.
Theorem push_near : forall b bz d s c, feq b 3684 = true -> feq bz 4660 = true -> fb 140 d -> fb 1 s -> fb 1 c ->
  near (Float32.add b (Float32.mul d s)) (Float32.add bz (Float32.mul d c)) = true.
Proof.
  intros b bz d s c B Z D S C. apply feq_fin in B; [ | lia ]. apply feq_fin in Z; [ | lia ].
  pose proof (mul_fb 140 1 d s ltac:(lia) D S) as P. pose proof (mul_fb 140 1 d c ltac:(lia) D C) as Q. apply fb_fin in P, Q.
  change (- (140 * 1)) with (-140) in P, Q. change (140 * 1) with 140 in P, Q.
  pose proof (add_fin 3684 3684 (-140) 140 _ _ ltac:(lia) ltac:(lia) B P) as X. pose proof (add_fin 4660 4660 (-140) 140 _ _ ltac:(lia) ltac:(lia) Z Q) as Y.
  unfold near. apply andb_true_intro. split; (eapply fin_btw; [ | | | | eassumption ]; lia).
Qed.

(* ---- 2. no lid is on its way ---- *)
Lemma near_unl : forall v, holdv v = true -> talk v = false -> near (v_ox v) (v_oz v) = true -> no_unl v.
Proof.
  intros v H T N U. destruct (v_lids v) as [ | l ls] eqn:L; [ reflexivity | exfalso ].
  pose proof (lid_box v l H ltac:(rewrite L; left; reflexivity) U (held_no v T)) as B.
  unfold box in B. apply andb_prop in B as (_ & B). unfold near in N. apply andb_prop in N as (N & _). exact (far_near _ B N).
Qed.

(* ---- 3. set_mario_action(m, 4874, 0) ---- *)
Section SMA.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rcu : resolves_to ge mario._set_mario_action_cutscene mario.f_set_mario_action_cutscene.
Variable bm : block.
Notation evf := (eval_funcall function_entry2 ge).
Ltac icast := let v := fresh "v" in let E := fresh "E" in intros v E; match type of E with sem_cast (Vint ?i) _ _ _ = _ => change (Some (Vint i) = Some v) in E end; injection E as <-; evs.
Ltac pt d := fpt ge Hcenv Hcm bm mario._m d.
Ltac sw := let n := fresh "n" in let E := fresh "E" in intros n E;
  match type of E with sem_switch_arg (Vint ?i) _ = _ => change (Some (Int.unsigned i) = Some n) in E;
    let r := eval vm_compute in (Int.unsigned i) in change (Int.unsigned i) with r in E end; injection E as <-;
  unfold select_switch; cbn [select_switch_case select_switch_default];
  repeat match goal with |- context [zeq ?a ?b] => let Hz := fresh "Hz" in destruct (zeq a b) as [Hz | Hz]; [ try discriminate Hz | try (exfalso; exact (Hz eq_refl)) ]; clear Hz end;
  cbn [select_switch_default seq_of_labeled_statement].
Theorem wait_cut : forall m va t m' vr, evf m (Internal mario.f_set_mario_action_cutscene) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4874); va] t m' vr ->
  m' = m /\ vr = Vint (Int.repr 4874).
Proof using Hcenv.
  intros m va t m' vr H. fstart mario.f_set_mario_action_cutscene.
  stp. apply wp_switch; [ exact Hcenv | ]. evs. sw.
  stps. cbn [outcome_switch]. stp. unfold Post. evs. icast. auto.
Qed.
Definition FSw : reg := fun b i => b = bm /\ (4 <= i < 8 \/ 12 <= i < 32).
Lemma Rcu' : forall b fd, Genv.find_symbol ge mario._set_mario_action_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal mario.f_set_mario_action_cutscene.
Proof using Rcu. intros b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (Rcu _ _ S F). Qed.
Ltac s1 := lazymatch goal with
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign (Efield _ mario._flags _) _) _ _ _ => pt 4; evs
  | |- wp _ _ (Sassign (Efield _ mario._action _) _) _ _ _ => pt 12; evs
  | |- wp _ _ (Sassign (Efield _ mario._prevAction _) _) _ _ _ => pt 16; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionState _) _) _ _ _ => pt 24; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionTimer _) _) _ _ _ => pt 26; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionArg _) _) _ _ _ => pt 28; evs
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- forall v, sem_cast (Vint _) _ _ _ = Some v -> _ => first [ icast | intros ? ? ]
  | |- forall v, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- fr _ _ _ /\ _ => fail
  | |- _ => any1
  end.
(* a load through the stores after it *)
Ltac ldst := repeat lazymatch goal with |- Mem.load _ ?m' ?b ?z = _ =>
  match goal with S : Mem.store _ _ b ?z2 _ = Some m' |- _ =>
    first [ constr_eq z z2; rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity
          | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia) ] end end.
Theorem wait_sma : forall m t m' vr, evf m (Internal mario.f_set_mario_action) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4874); Vint (Int.repr 0)] t m' vr ->
  fr FSw m m' /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 4874)) /\ Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr 0)).
Proof using All.
  intros m t m' vr H. fstart mario.f_set_mario_action.
  stp. apply wp_switch; [ exact Hcenv | ]. evs. any1. sw.
  stp. stp. stp. stp. icast. icast. callee Rcu' m1 EV. apply wait_cut in EV as (-> & ->). evs.
  stps. cbn [outcome_switch].
  repeat s1; unfold Post; evs; repeat any1.
  all: repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
  all: lazymatch goal with
    | |- _ /\ _ => split; [ frs; (split; [ reflexivity | cbn [size_chunk] in *; lia ]) | split; ldst ]
    | |- fr _ _ _ => frs; (split; [ reflexivity | cbn [size_chunk] in *; lia ])
    | |- Mem.load _ _ _ _ = _ => ldst end.
Qed.
End SMA.
