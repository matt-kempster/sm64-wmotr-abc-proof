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
From SM64.Generated Require obj_behaviors save_file object_list_processor surface_load behavior_script.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjAlloc.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlat.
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

(* what the lid writes of its own slot while it stays: position x and y,
   velocity x and y, draw distance, action *)
Definition Rl (Ob : block) (oo : Z) : reg := fun b z => rng Ob (oo + 160) 8 b z \/ rng Ob (oo + 172) 8 b z \/ rng Ob (oo + 412) 4 b z \/ rng Ob (oo + 332) 4 b z.
(* and when it goes: its action and flags, and the new cannon's place *)
Definition Rd (Ob : block) (oo co : Z) : reg := fun b z => rng Ob (co + 160) 12 b z \/ rng Ob (co + 324) 4 b z \/ rng Ob (oo + 332) 4 b z \/ rng Ob (oo + 116) 2 b z.
(* the end of the update: timer, sub-action, previous action *)
Definition Rt (Ob : block) (oo : Z) : reg := fun b z => rng Ob (oo + 340) 4 b z \/ rng Ob (oo + 336) 4 b z \/ rng Ob (oo + 396) 4 b z \/ False.

(* a store of the running slot: frame region, known loads *)
Ltac inr := cbn [size_chunk]; unfold Rl, Rd, Rt, rng; intros; first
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
(* after a store: the last value of a cell, in the shape asked *)
Ltac at2 := split; match goal with
  | L : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v' => replace z' with z by num; exact L end.
Ltac at3 := split; [ assumption | at2 ].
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

Notation RL := (Rl Ob oo).
Notation RD := (Rd Ob oo).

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
  /\ (co + 608 <= oo \/ oo + 608 <= co) /\ fr (RD co) m1 m'
  /\ Mem.load Mint32 m' bco 0 = Some (Vptr Ob (Ptrofs.repr oo))
  /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr 3))
  /\ Mem.load Mint16signed m' Ob (oo + 116) = Some (Vint (Int.repr 0)).

Theorem init_run : forall m t0 m' vr, Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> unl_ok m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_init) [] t0 m' vr ->
  if u then removed m m' else m' = m.
Proof.
  intros m t0 m' vr Lc Hu H. fstart OB.f_bhv_cannon_closed_init. stp. stp. intros vu mu Cu. apply Hu in Cu as (-> & ->).
  evs. stp. rewrite b2i_one. destruct u; evs; [ | stp; unfold Post; evs; reflexivity ].
  go. lv. intros bc Sbc va Ea. cbn in Ea. injection Ea as <-. intros vc m1 Cs. assert (Ss : spawn m vc m1) by (exists bc; split; [ exact Sbc | exact Cs ]).
  destruct (Hsp _ _ _ Lc Ss) as (Lc1 & co & -> & Co1 & Co2 & Apt). clear Cs Lc. evs. pose proof (fr_refl (RD co) m1) as F.
  go. unfold Post; evs. exists m1, co. split; [ exact Ss | split; [ exact Apt | split; [ assumption | split; [ assumption | ] ] ] ]. at2.
Qed.

Theorem loop0 : forall m t0 t m' vr, at_lid m 0 t -> (forall mm, fr RL m mm -> unl_ok mm) ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr ->
  fr RL m m' /\ at_lid m' (if u then 1 else 0) t.
Proof.
  intros m t0 t m' vr (Lc & La & Lt) Hu H. pose proof (fr_refl RL m) as F.
  fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 0)) with 0. rewrite sel_hit. cbn [seq_of_labeled_statement].
  go. intros vu mu Cu. match goal with F1 : fr RL m ?mm |- _ => apply (Hu mm F1) in Cu as (-> & ->) end.
  evs. stp. rewrite b2i_one. destruct u; go; unfold Post; evs; (split; [ assumption | at3 ]).
Qed.

Theorem loop1 : forall m t0 t m' vr, at_lid m 1 t -> 0 <= t <= 60 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr ->
  fr RL m m' /\ at_lid m' (if t =? 60 then 2 else 1) t.
Proof.
  intros m t0 t m' vr (Lc & La & Lt) Ht H. pose proof (fr_refl RL m) as F.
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
Definition Ro : reg := fun b z => RL b z \/ Q b z.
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
  pose proof (fr_refl RL ms) as F.
  assert (Fo : forall mm, fr RL ms mm -> fr Ro m mm).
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
  assert (Hl : forall mm, fr RL m mm -> fr Ro m mm) by (intros mm K; eapply fr_impl; [ | exact K ]; intros b z _ I; left; exact I).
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

(* ======================================================================= *)
(* The clause: one update of one lid keeps holdv.                           *)
(* ======================================================================= *)
(* cur_obj_update after the script, with its cap on the timer *)
Definition tailc (a p t : Z) : Z * Z * Z := if a =? p then (a, p, if t <? 1073741823 then t + 1 else t) else (a, a, 0).
(* the lid's whole update: the script from its first word (l_off = 0) also
   runs init_run, which removes the lid when the cannon is unlocked *)
Definition upd1 (u : bool) (l l' : lid) : Prop :=
  l_k l' = l_k l /\
  match (if (l_off l =? 0) && u then None else lid_next u (l_a l) (l_t l)) with
  | Some a' => live l' = live l /\ (l_a l', l_p l', l_t l') = tailc a' (l_p l) (l_t l)
  | None => live l' = false /\ l_a l' = 3
  end.
Definition put (v : view) (l' : lid) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := v_time v; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := v_obj v; v_rec := v_rec v;
     v_lids := map (fun x => if l_k x =? l_k l' then l' else x) (v_lids v); v_buds := v_buds v |}.

Lemma d0_held : forall v l, d0 v l = true -> held v = false.
Proof.
  intros v l H. destruct (held v) eqn:E; [ exfalso | reflexivity ].
  unfold d0 in H. apply andb_prop in H as (_ & H). unfold held in E. repeat (apply andb_prop in E as (E & ?)).
  match goal with K : near (v_ox v) _ = true |- _ => unfold near in K; apply andb_prop in K as (K & _) end.
  destruct (LidPlat.btw_cast (-2000) 2000 _ ltac:(lia) ltac:(lia) H) as (i & Ei & Ri).
  match goal with K : btw 3500 3870 _ = true |- _ => destruct (LidPlat.btw_cast 3500 3870 _ ltac:(lia) ltac:(lia) K) as (j & Ej & Rj) end.
  rewrite Ei in Ej. injection Ej as <-. lia.
Qed.
Lemma gone3 : forall l, live l = false -> l_a l = 3 -> gone l = true.
Proof. intros l H E. unfold gone. rewrite H, E. reflexivity. Qed.
Lemma tailc_tail : forall a p t, t <= 80 -> tailc a p t = tail a p t.
Proof. intros a p t H. unfold tailc, tail. replace (t <? 1073741823) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. Qed.

Theorem lid_step_ok : forall v l l', lid_ok v l = true -> live l = true -> upd1 (v_unl v) l l' -> lid_ok v l' = true.
Proof.
  intros v l l' H Lv (_ & U). unfold lid_ok in *. destruct (v_unl v) eqn:Un.
  - (* unlocked *)
    apply orb_prop in H as [H | H]; [ apply orb_prop in H as [H | H] | ].
    + pose proof (d0_held v l H) as Hh. unfold d0 in H. repeat (apply andb_prop in H as (H & ?)).
      rewrite H in U. cbn [andb] in U. destruct U as (Lv' & A). rewrite (gone3 _ Lv' A), Hh. rewrite orb_true_r. reflexivity.
    + apply andb_prop in H as (H & _). apply gone_live in H. congruence.
    + unfold d2, lclk in H. rewrite Lv in H. apply andb_prop in H as (Hh & H).
      destruct (clk (l_a l) (l_p l) (l_t l)) as [c|] eqn:C; [ | discriminate H ].
      assert (R : exists c', lclk l' = Some c' /\ c <= c').
      { pose proof (clk_le _ _ _ _ C) as Hc. pose proof (clk_step _ _ _ _ C) as S. pose proof (clk_cases _ _ _ _ C) as Cs.
        assert (G : live l' = false /\ l_a l' = 3 -> exists c', lclk l' = Some c' /\ c <= c').
        { intros (Lv' & A). exists 143. unfold lclk. rewrite Lv', (gone3 _ Lv' A). split; [ reflexivity | lia ]. }
        destruct ((l_off l =? 0) && true); [ exact (G U) | ].
        destruct (lid_next true (l_a l) (l_t l)) as [a'|] eqn:Nx; [ | exact (G U) ].
        destruct U as (Lv' & T). exists (c + 1). split; [ | lia ]. unfold lclk. rewrite Lv', Lv.
        destruct Cs as [(E1 & E2 & _) | Cs].
        - rewrite E1 in Nx. injection Nx as <-. rewrite E2 in T. cbn in T. injection T as -> -> ->.
          rewrite E1, E2 in C. injection C as <-. reflexivity.
        - rewrite tailc_tail in T by lia. rewrite <- T in S. exact S. }
      destruct R as (c' & R & Hc). unfold d2. rewrite Hh, R, (cam_mono v c c' Hc H). rewrite orb_true_r. reflexivity.
  - (* locked *)
    repeat (apply andb_prop in H as (H & ?)). rewrite andb_false_r in U.
    repeat match goal with K : (_ =? _) = true |- _ => apply Z.eqb_eq in K end.
    replace (l_a l) with 0 in U by congruence. replace (l_p l) with 0 in U by congruence. cbn -[live] in U. destruct U as (Lv' & T).
    injection T as -> -> _. rewrite Lv', Lv. reflexivity.
Qed.

(* THE LID'S CLAUSE *)
Theorem holdv_step : forall v l l', holdv v = true -> In l (v_lids v) -> live l = true -> upd1 (v_unl v) l l' ->
  holdv (put v l') = true.
Proof.
  intros v l l' H Hin Lv U. pose proof (lid_step_ok v l l' (holdv_lid v l H Hin) Lv U) as K.
  unfold holdv in *. apply andb_prop in H as (H & Hl). apply andb_true_intro. split; [ exact H | ].
  cbn [put v_lids]. rewrite forallb_forall in *. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
  destruct (l_k y =? l_k l'); [ exact K | exact (Hl y Hy) ].
Qed.

(* ======================================================================= *)
(* The end of the update: cur_obj_update's timer and previous action.       *)
(* ======================================================================= *)
(* the two statements after `gCurrentObject->curBhvCommand = gCurBhvCommand`:
   the timer steps up to a cap; a changed action resets it *)
Fixpoint spine (s : statement) : list statement := match s with Ssequence a b => a :: spine b | _ => [s] end.
Definition ut1 : statement := nth 7 (spine (fn_body behavior_script.f_cur_obj_update)) Sskip.
Definition ut2 : statement := nth 8 (spine (fn_body behavior_script.f_cur_obj_update)) Sskip.
Section TAIL.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge behavior_script._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation RT := (Rt Ob oo).
Theorem tail_run : forall m a p t (Q : post), at_lid Ob bco oo m a t -> -32768 <= a < 65536 -> -32768 <= p < 65536 -> 0 <= t < 2147483647 ->
  Mem.load Mint32 m Ob (oo + 396) = Some (Vint (Int.repr p)) ->
  (forall L m', let '(a', p', t') := tailc a p t in fr RT m m' -> at_lid Ob bco oo m' a' t' ->
     Mem.load Mint32 m' Ob (oo + 396) = Some (Vint (Int.repr p')) -> Q Out_normal L m') ->
  forall bf ty L, wp ge (PTree.set behavior_script._filler (bf, ty) empty_env) (Ssequence ut1 ut2) Q L m.
Proof.
  intros m a p t Q (Lc & La & Lt) Ha Hp Ht Lp HQ bf ty L. pose proof (fr_refl RT m) as F. forget.
  assert (Lt' : Int.lt (Int.repr t) (Int.repr 1073741823) = (t <? 1073741823)).
  { unfold Int.lt. rewrite !Int.signed_repr by num. destruct (zlt t 1073741823) as [K | K]; symmetry; [ apply Z.ltb_lt | apply Z.ltb_ge ]; lia. }
  assert (Hne : forall a b, -32768 <= a < 65536 -> -32768 <= b < 65536 -> Int.eq (Int.repr a) (Int.repr b) = (a =? b)) by exact eq_repr.
  cbv [ut1 ut2 spine nth fn_body behavior_script.f_cur_obj_update].
  go. rewrite Lt'. unfold tailc in HQ. destruct (t <? 1073741823) eqn:Et; go; rewrite Hne by assumption; rewrite negb_involutive; destruct (a =? p) eqn:Ep; go; apply HQ.
  all: try assumption.
  all: lazymatch goal with
    | |- at_lid _ _ _ _ _ _ => at3
    | L : Mem.load ?ch ?m ?b (_ + 4 * 65) = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v => replace z' with (oo + 136 + 0 + 4 * 65) by num; exact L
    | |- _ => idtac end.
Qed.
End TAIL.

(* ======================================================================= *)
(* The callees: the save file's bit, the sound.                             *)
(* ======================================================================= *)
Lemma bit7 : forall x, Int.eq (Int.and x (Int.shl (Int.repr 1) (Int.repr 7))) (Int.repr 0) = negb (Z.testbit (Int.unsigned x) 7).
Proof.
  intros x. change (Int.shl (Int.repr 1) (Int.repr 7)) with (Int.repr (two_p 7)).
  destruct (Z.testbit (Int.unsigned x) 7) eqn:B; cbn [negb].
  - apply Int.eq_false. intros E. assert (K : Int.testbit (Int.and x (Int.repr (two_p 7))) 7 = Int.testbit (Int.repr 0) 7) by (rewrite E; reflexivity).
    rewrite Int.bits_and in K by (change Int.zwordsize with 32; lia). unfold Int.testbit at 1 in K. rewrite B in K. vm_compute in K. discriminate K.
  - replace (Int.and x (Int.repr (two_p 7))) with (Int.repr 0); [ apply Int.eq_true | ].
    apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and by exact Hi.
    destruct (Z.eq_dec i 7) as [-> | N]; [ unfold Int.testbit at 2; rewrite B; reflexivity | ].
    change (Int.repr 0) with Int.zero. rewrite Int.bits_zero.
    assert (K : Int.testbit (Int.repr (two_p 7)) i = false).
    { rewrite Int.testbit_repr by exact Hi. rewrite two_p_equiv. rewrite Z.pow2_bits_eqb by lia. apply Z.eqb_neq. congruence. }
    rewrite K, andb_false_r. reflexivity.
Qed.

Section SAVE.
Variable ge : genv.
Hypothesis Hsv : forall id co, (prog_comp_env SF.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Lemma fo_files : forall co, (genv_cenv ge) ! SF._SaveBuffer = Some co -> field_offset ge SF._files (co_members co) = OK (0, Full).
Proof. apply (RA.fo_ok_lift (prog_comp_env SF.prog)); [ vm_compute; reflexivity | exact Hsv ]. Qed.
Lemma fo_stars : forall co, (genv_cenv ge) ! SF._SaveFile = Some co -> field_offset ge SF._courseStars (co_members co) = OK (12, Full).
Proof. apply (RA.fo_ok_lift (prog_comp_env SF.prog)); [ vm_compute; reflexivity | exact Hsv ]. Qed.
Lemma sz_file0 : sz1 (prog_comp_env SF.prog) SF._SaveFile 56 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sz_file : sizeof ge (Tstruct SF._SaveFile noattr) = 56.
Proof. exact (sz1_lift (prog_comp_env SF.prog) (genv_cenv ge) SF._SaveFile 56 sz_file0 Hsv). Qed.

Theorem unl_run : forall m t m' vr u, eval_funcall function_entry2 ge m (Internal SF.f_save_file_is_cannon_unlocked) [] t m' vr ->
  rd_unl ge m = Some u ->
  (forall f, zs (gl ge m Mint16signed SF._gCurrSaveFileNum 0) = Some f -> 1 <= f <= 4) ->
  (forall c, zs (gl ge m Mint16signed SF._gCurrCourseNum 0) = Some c -> 0 <= c <= 24) ->
  m' = m /\ vr = Vint (b2i u).
Proof.
  intros m t m' vr u H R Hf Hc.
  destruct (ObjAlloc.fcall_inv0 ge _ _ _ _ _ _ eq_refl H) as (le & le' & out & _ & X & Ov). clear H.
  cbn [fn_body SF.f_save_file_is_cannon_unlocked] in X.
  assert (S1 : forall x a s le0 m0 t0 le1 m1 o, exec_stmt function_entry2 ge empty_env le0 m0 (Ssequence (Sset x a) s) t0 le1 m1 o ->
     exists v t2, eval_expr ge empty_env le0 m0 a v /\ exec_stmt function_entry2 ge empty_env (PTree.set x v le0) m0 s t2 le1 m1 o).
  { intros x a s le0 m0 t0 le1 m1 o K. inv K; [ | exfalso ];
      match goal with K1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv K1 end; [ eauto | congruence ]. }
  apply S1 in X as (v1 & t1 & E1 & X). apply S1 in X as (v2 & t2 & E2 & X). apply S1 in X as (v3 & t3 & E3 & X). clear S1.
  inv X. match goal with K : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => rename K into E4 end.
  apply (RA.ev_gvar ge empty_env m' _ _ _ _ Mint16signed eq_refl eq_refl) in E1 as (b1 & Y1 & L1).
  apply (RA.ev_gvar ge empty_env m' _ _ _ _ Mint16signed eq_refl eq_refl) in E2 as (b2 & Y2 & L2).
  cbn [Mem.loadv] in L1, L2. change (Ptrofs.unsigned Ptrofs.zero) with 0 in L1, L2.
  unfold rd_unl, gl in R. unfold gl in Hf, Hc. rewrite Y1, Y2 in R. rewrite Y1 in Hf. rewrite Y2 in Hc.
  rewrite CM.load_eq, L1 in Hf. rewrite CM.load_eq, L2 in Hc. rewrite !CM.load_eq, L1, L2 in R.
  destruct v1 as [ | f | | | | ]; try discriminate R. destruct v2 as [ | c | | | | ]; try discriminate R.
  cbn [zs] in R, Hf, Hc. pose proof (Hf _ eq_refl) as Rf. pose proof (Hc _ eq_refl) as Rc. clear Hf Hc.
  destruct (Genv.find_symbol ge SF._gSaveBuffer) as [bs|] eqn:Y3; [ | discriminate R ].
  Show.
Abort.
End SAVE.
