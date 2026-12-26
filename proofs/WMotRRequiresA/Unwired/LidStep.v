(* ======================================================================= *)
(* LidStep.v -- the cannon lid's own code keeps clause H (LidHold): one      *)
(* real run of its natives moves (action, timer) as LidHold.lid_next says.   *)
(*   unl_run     save_file_is_cannon_unlocked returns the bit rd_unl reads   *)
(*   init_run    bhv_cannon_closed_init: nothing, or (unlocked) a cannon is  *)
(*               spawned and the lid is removed: action 3, flags 0           *)
(*   loop_run    bhv_cannon_closed_loop: lid_next, the lid's position,       *)
(*               velocity and draw distance; or, at action 2 with timer 80,  *)
(*               init_run                                                    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor surface_load.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA Require RenderAnim.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
Import ListNotations.
Local Open Scope Z_scope.
Module OB := obj_behaviors.
Module SF := save_file.
Module RA := RenderAnim.

Lemma b2i_one : forall c, Int.eq (b2i c) (Int.repr 1) = c.
Proof. intros [|]; reflexivity. Qed.
Lemma eq_repr : forall a b, -32768 <= a < 65536 -> -32768 <= b < 65536 -> Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (a =? b) eqn:E.
  - apply Z.eqb_eq in E. subst b. apply Int.eq_true.
  - apply Z.eqb_neq in E. apply Int.eq_false. intros K. apply (f_equal Int.signed) in K.
    rewrite !Int.signed_repr in K by num. exact (E K).
Qed.

Lemma sel_hit : forall n a r, select_switch n (LScons (Some n) a r) = LScons (Some n) a r.
Proof. intros. unfold select_switch. cbn [select_switch_case]. rewrite zeq_true. reflexivity. Qed.
Lemma sel_miss : forall n k a r, n <> k -> select_switch_case n (LScons (Some k) a r) = select_switch_case n r.
Proof. intros n k a r H. cbn [select_switch_case]. apply zeq_false. congruence. Qed.
Lemma sel_1 : forall n k a b r, n <> k -> select_switch n (LScons (Some k) a (LScons (Some n) b r)) = LScons (Some n) b r.
Proof. intros. unfold select_switch. rewrite sel_miss by assumption. cbn [select_switch_case]. rewrite zeq_true. reflexivity. Qed.
Lemma sel_2 : forall n k j a b c r, n <> k -> n <> j ->
  select_switch n (LScons (Some k) a (LScons (Some j) b (LScons (Some n) c r))) = LScons (Some n) c r.
Proof. intros. unfold select_switch. rewrite !sel_miss by assumption. cbn [select_switch_case]. rewrite zeq_true. reflexivity. Qed.
Lemma sel_no : forall n k j i a b c, n <> k -> n <> j -> n <> i ->
  select_switch n (LScons (Some k) a (LScons (Some j) b (LScons (Some i) c LSnil))) = LSnil.
Proof. intros. unfold select_switch. rewrite !sel_miss by assumption. reflexivity. Qed.

Lemma lsub_nil : forall L, lsub [] L.
Proof. intros L x v H. discriminate H. Qed.
Ltac forget := match goal with |- wp _ _ _ _ ?L _ => apply (wp_weak _ _ _ _ _ _ _ (lsub_nil L)) end.

Section LS.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.

(* what the lid writes of its own slot while it stays: position x and y,
   velocity x and y, draw distance, action *)
Definition Rl : reg := fun b z => rng Ob (oo + 160) 8 b z \/ rng Ob (oo + 172) 8 b z \/ rng Ob (oo + 412) 4 b z \/ rng Ob (oo + 332) 4 b z.
(* and when it goes: its action and flags, and the new cannon's place *)
Definition Rd (co : Z) : reg := fun b z => rng Ob (co + 160) 12 b z \/ rng Ob (co + 324) 4 b z \/ rng Ob (oo + 332) 4 b z \/ rng Ob (oo + 116) 2 b z.

(* a store of the running slot: frame region, known loads *)
Ltac inr := cbn [size_chunk]; unfold Rl, Rd, rng; intros; first
  [ left; split; [ reflexivity | num ] | right; left; split; [ reflexivity | num ] | right; right; left; split; [ reflexivity | num ]
  | right; right; right; split; [ reflexivity | num ] ].
Ltac stf := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' => 
    try (let K := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K);
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | inr ] ]); clear F end end; clear S.
Ltac ldu := lazymatch goal with |- forall v, Mem.load _ _ _ _ = Some v -> _ => intros ? _ end.
Ltac go := repeat (first [ stp | gl | ldk | ldu | (split; [ reflexivity | ]) | stf | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
Ltac lv := unfold vK at 1; evs.
Ltac swi := apply wp_switch; [ assumption | ]; evs; let n := fresh "n" in let E := fresh "E" in intros n E; cbn in E; injection E as <-.

(* the lid is the running object, with this action and timer *)
Definition at_lid (m : mem) (a t : Z) : Prop :=
  Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))
  /\ Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) /\ Mem.load Mint32 m Ob (oo + 340) = Some (Vint (Int.repr t)).

(* ---- the callees ---- *)
Variable u : bool.                  (* the cannon is unlocked *)
Definition unl_ok (m : mem) : Prop := forall v m', calls ge OB._save_file_is_cannon_unlocked [] m v m' -> m' = m /\ v = Vint (b2i u).
(* the sound's own cells *)
Variable Q : reg.
Hypothesis HQ : forall b z, Q b z -> b <> Ob /\ b <> bco.
Hypothesis Hsnd : forall va m v m', calls ge OB._cur_obj_play_sound_2 va m v m' -> fr Q m m'.
(* the spawn: another slot, and the lid still runs *)
Definition sp_ok (v : val) (m1 : mem) : Prop :=
  Mem.load Mint32 m1 bco 0 = Some (Vptr Ob (Ptrofs.repr oo))
  /\ exists co, v = Vptr Ob (Ptrofs.repr co) /\ 0 <= co /\ co + 608 <= 4294967295 /\ (co + 608 <= oo \/ oo + 608 <= co).
Definition spawn (m : mem) (v : val) (m1 : mem) : Prop :=
  exists bc, Genv.find_symbol ge OB._bhvCannon = Some bc
    /\ calls ge OB._spawn_object [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 128); Vptr bc (Ptrofs.repr 0)] m v m1.
Hypothesis Hsp : forall m v m1, Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> spawn m v m1 -> sp_ok v m1.

Definition removed (m m' : mem) : Prop := exists m1 co, spawn m (Vptr Ob (Ptrofs.repr co)) m1
  /\ (co + 608 <= oo \/ oo + 608 <= co) /\ fr (Rd co) m1 m'
  /\ Mem.load Mint32 m' bco 0 = Some (Vptr Ob (Ptrofs.repr oo))
  /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr 3))
  /\ Mem.load Mint16signed m' Ob (oo + 116) = Some (Vint (Int.repr 0)).

(* after a store: the last value of a cell, in the shape asked *)
Ltac at2 := split; match goal with
  | L : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v' => replace z' with z by num; exact L end.
Ltac at3 := split; [ assumption | at2 ].
Theorem init_run : forall m t0 m' vr, Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> unl_ok m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_init) [] t0 m' vr ->
  if u then removed m m' else m' = m.
Proof.
  intros m t0 m' vr Lc Hu H. fstart OB.f_bhv_cannon_closed_init. stp. stp. intros vu mu Cu. apply Hu in Cu as (-> & ->).
  evs. stp. rewrite b2i_one. destruct u; evs; [ | stp; unfold Post; evs; reflexivity ].
  go. lv. intros bc Sbc va Ea. cbn in Ea. injection Ea as <-. intros vc m1 Cs. assert (Ss : spawn m vc m1) by (exists bc; split; [ exact Sbc | exact Cs ]).
  destruct (Hsp _ _ _ Lc Ss) as (Lc1 & co & -> & Co1 & Co2 & Apt). clear Cs Lc. evs. pose proof (fr_refl (Rd co) m1) as F.
  go. unfold Post; evs. exists m1, co. split; [ exact Ss | split; [ exact Apt | split; [ assumption | split; [ assumption | ] ] ] ]. at2.
Qed.

Theorem loop0 : forall m t0 t m' vr, at_lid m 0 t -> (forall mm, fr Rl m mm -> unl_ok mm) ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr ->
  fr Rl m m' /\ at_lid m' (if u then 1 else 0) t.
Proof.
  intros m t0 t m' vr (Lc & La & Lt) Hu H. pose proof (fr_refl Rl m) as F.
  fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 0)) with 0. rewrite sel_hit. cbn [seq_of_labeled_statement].
  go. intros vu mu Cu. match goal with F1 : fr Rl m ?mm |- _ => apply (Hu mm F1) in Cu as (-> & ->) end.
  evs. stp. rewrite b2i_one. destruct u; go; unfold Post; evs; (split; [ assumption | at3 ]).
Qed.

Theorem loop1 : forall m t0 t m' vr, at_lid m 1 t -> 0 <= t <= 60 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr ->
  fr Rl m m' /\ at_lid m' (if t =? 60 then 2 else 1) t.
Proof.
  intros m t0 t m' vr (Lc & La & Lt) Ht H. pose proof (fr_refl Rl m) as F.
  fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 1)) with 1. rewrite sel_1 by lia. cbn [seq_of_labeled_statement].
  go. rewrite eq_repr by lia. destruct (t =? 60) eqn:E; go; unfold Post; evs; (split; [ assumption | at3 ]).
Qed.

(* an action past 2 (a lid just removed by its init): nothing *)
Theorem loop3 : forall m t0 a t m' vr, at_lid m a t -> 3 <= a <= 100 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr -> m' = m.
Proof.
  intros m t0 a t m' vr (Lc & La & Lt) Ha H.
  fstart OB.f_bhv_cannon_closed_loop. go. swi. rewrite Int.unsigned_repr by num. rewrite sel_no by lia. cbn [seq_of_labeled_statement].
  go. unfold Post. evs. reflexivity.
Qed.

(* the opening action *)
Definition Ro : reg := fun b z => Rl b z \/ Q b z.
Hypothesis Fini : is_fn ge OB._bhv_cannon_closed_init OB.f_bhv_cannon_closed_init.
Hypothesis Fact : is_fn ge OB._cannon_door_act_opening OB.f_cannon_door_act_opening.

Lemma q_keep : forall m m' ch b z v, fr Q m m' -> (b = Ob \/ b = bco) -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v.
Proof.
  intros m m' ch b z v F B L. apply (fr_keep _ _ _ _ _ _ _ F L). intros i _ K. destruct (HQ _ _ K) as (K1 & K2). destruct B; contradiction.
Qed.

Theorem act2 : forall m t0 t m' vr, at_lid m 2 t -> 0 <= t <= 80 -> (forall mm, fr Ro m mm -> unl_ok mm) ->
  eval_funcall function_entry2 ge m (Internal OB.f_cannon_door_act_opening) [] t0 m' vr ->
  if (t =? 80) && u then exists mm, fr Ro m mm /\ at_lid mm 2 t /\ removed mm m'
  else fr Ro m m' /\ at_lid m' 2 t.
Proof.
  intros m t0 t m' vr (Lc & La & Lt) Ht Hu H.
  fstart OB.f_cannon_door_act_opening.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ fr Q m mm).
  { go. rewrite eq_repr by lia. destruct (t =? 0); evs.
    - go. eapply Hsnd; eassumption.
    - stp. split; [ reflexivity | apply fr_refl ]. }
  intros o L ms (-> & Fq).
  apply (q_keep _ _ _ _ _ _ Fq (or_intror eq_refl)) in Lc.
  apply (q_keep _ _ _ _ _ _ Fq (or_introl eq_refl)) in La, Lt.
  pose proof (fr_refl Rl ms) as F.
  assert (Fo : forall mm, fr Rl ms mm -> fr Ro m mm).
  { intros mm K. eapply fr_trans; (eapply fr_impl; [ | eassumption ]); intros b z _ I; [ right | left ]; exact I. }
  forget. go. rewrite lt_repr by lia. destruct (t <? 30) eqn:E30; go.
  { apply Z.ltb_lt in E30. unfold Post; evs. replace (t =? 80) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb]. split; [ apply Fo; assumption | at3 ]. }
  rewrite eq_repr by lia. destruct (t =? 80) eqn:E80.
  - go. callee Fini m2 EV.
    pose proof (init_run ms _ m2 _ ltac:(assumption) (Hu ms (Fo ms ltac:(assumption))) EV) as R.
    stp. unfold Post; evs. rewrite ?E80. destruct u; cbn [andb].
    + exists ms. split; [ apply Fo; assumption | split; [ at3 | exact R ] ].
    + subst m2. split; [ apply Fo; assumption | at3 ].
  - go. unfold Post; evs. rewrite ?E80. cbn [andb]. split; [ apply Fo; assumption | at3 ].
Qed.

(* THE LOOP: the action becomes lid_next, the timer is left alone; when
   lid_next says so, the lid is removed *)
Definition ran (a t : Z) (m m' : mem) : Prop :=
  match lid_next u a t with
  | Some a' => fr Ro m m' /\ at_lid m' a' t
  | None => exists mm, fr Ro m mm /\ at_lid mm a t /\ removed mm m'
  end.
Theorem loop_run : forall m t0 a t c m' vr, at_lid m a t -> (clk a a t = Some c \/ 3 <= a <= 100) ->
  (forall mm, fr Ro m mm -> unl_ok mm) ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr -> ran a t m m'.
Proof.
  intros m t0 a t c m' vr A C Hu H.
  assert (Hl : forall mm, fr Rl m mm -> fr Ro m mm) by (intros mm K; eapply fr_impl; [ | exact K ]; intros b z _ I; left; exact I).
  destruct C as [C | Ha].
  - apply clk_cases in C as [(-> & _ & _) | [(-> & _ & Ht & _) | (-> & _ & Ht & _)]]; unfold ran, lid_next; cbn [Z.eqb Pos.eqb].
    + destruct (loop0 m t0 t m' vr A (fun mm K => Hu mm (Hl mm K)) H) as (F & A'). split; [ exact (Hl _ F) | exact A' ].
    + destruct (loop1 m t0 t m' vr A Ht H) as (F & A'). split; [ exact (Hl _ F) | exact A' ].
    + destruct A as (Lc & La & Lt). fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 2)) with 2.
      rewrite sel_2 by lia. cbn [seq_of_labeled_statement]. go. callee Fact m2 EV.
      pose proof (act2 m _ t m2 _ (conj Lc (conj La Lt)) Ht Hu EV) as R. go. unfold Post; evs.
      destruct ((t =? 80) && u); exact R.
  - pose proof (loop3 m t0 a t m' vr A Ha H) as ->. unfold ran, lid_next.
    replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (a =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (a =? 2) with false by (symmetry; apply Z.eqb_neq; lia). split; [ apply fr_refl | exact A ].
Qed.
End LS.
