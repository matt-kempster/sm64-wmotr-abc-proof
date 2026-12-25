(* ===================================================================== *)
(* SurfAdd (GOAL 2): the generated add_surface links one node per cell of *)
(* the surface's bounding square, into the dynamic partition              *)
(* (2026-12-25).  ncells is the C code's own count of cells, wraparound   *)
(* included; ncells_4 bounds it by 4 for a surface under 924 units wide   *)
(* that stays inside +-24000.                                             *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
Import ListNotations.
Local Open Scope Z_scope.

Definition s16 (z : Z) : Prop := -32768 <= z < 32768.

(* lower_cell_index / upper_cell_index *)
Definition cpos (x : Z) : Z := Z.max 0 (w16 (x + 8192)).
Definition lci (x : Z) : Z := Z.max 0 (if cpos x mod 1024 <? 50 then cpos x / 1024 - 1 else cpos x / 1024).
Definition uci (x : Z) : Z := Z.min 15 (if 974 <? cpos x mod 1024 then cpos x / 1024 + 1 else cpos x / 1024).
Definition min3 (a b c : Z) : Z := Z.min (Z.min a b) c.
Definition max3 (a b c : Z) : Z := Z.max (Z.max a b) c.
Definition wid (a b c : Z) : Z := Z.max 0 (uci (max3 a b c) - lci (min3 a b c) + 1).
Definition ncells (x1 x2 x3 z1 z2 z3 : Z) : Z := wid z1 z2 z3 * wid x1 x2 x3.

Lemma cpos_rng : forall x, 0 <= cpos x < 32768.
Proof. intros x. unfold cpos. pose proof (w16_rng (x + 8192)). lia. Qed.
Lemma cdiv_rng : forall x, 0 <= cpos x / 1024 < 32.
Proof. intros x. pose proof (cpos_rng x). split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. Qed.
Lemma lci_rng : forall x, 0 <= lci x < 32.
Proof. intros x. unfold lci. pose proof (cdiv_rng x). destruct (_ <? _); lia. Qed.
Lemma uci_rng : forall x, 0 <= uci x <= 15.
Proof. intros x. unfold uci. pose proof (cdiv_rng x). destruct (_ <? _); lia. Qed.
Lemma ncells_256 : forall x1 x2 x3 z1 z2 z3, 0 <= ncells x1 x2 x3 z1 z2 z3 <= 256.
Proof.
  assert (W : forall a b c, 0 <= wid a b c <= 16).
  { intros a b c. unfold wid. pose proof (uci_rng (max3 a b c)). pose proof (lci_rng (min3 a b c)). lia. }
  intros. unfold ncells. pose proof (W z1 z2 z3). pose proof (W x1 x2 x3). nia.
Qed.
(* under 924 wide, away from the s16 wrap: at most two cells an axis *)
Lemma wid_2 : forall a b c, -24000 <= min3 a b c -> max3 a b c <= 24000 -> max3 a b c - min3 a b c <= 923 -> wid a b c <= 2.
Proof.
  intros a b c H1 H2 H3. unfold wid. assert (O : min3 a b c <= max3 a b c) by (unfold min3, max3; lia).
  set (lo := min3 a b c) in *. set (hi := max3 a b c) in *. clearbody lo hi.
  unfold uci, lci, cpos. rewrite !w16_id by lia.
  set (l := Z.max 0 (lo + 8192)). set (h := Z.max 0 (hi + 8192)).
  assert (0 <= l <= h /\ h - l <= 923) by lia. clearbody l h.
  pose proof (Z_div_mod_eq_full l 1024). pose proof (Z_div_mod_eq_full h 1024).
  pose proof (Z.mod_pos_bound l 1024 eq_refl). pose proof (Z.mod_pos_bound h 1024 eq_refl).
  destruct (l mod 1024 <? 50) eqn:E1; destruct (974 <? h mod 1024) eqn:E2;
    rewrite ?Z.ltb_lt, ?Z.ltb_ge in E1, E2; lia.
Qed.
Lemma ncells_4 : forall x1 x2 x3 z1 z2 z3,
  -24000 <= min3 x1 x2 x3 -> max3 x1 x2 x3 <= 24000 -> max3 x1 x2 x3 - min3 x1 x2 x3 <= 923 ->
  -24000 <= min3 z1 z2 z3 -> max3 z1 z2 z3 <= 24000 -> max3 z1 z2 z3 - min3 z1 z2 z3 <= 923 -> ncells x1 x2 x3 z1 z2 z3 <= 4.
Proof.
  intros. unfold ncells. pose proof (wid_2 x1 x2 x3 ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  pose proof (wid_2 z1 z2 z3 ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  assert (0 <= wid x1 x2 x3) by (unfold wid; lia). assert (0 <= wid z1 z2 z3) by (unfold wid; lia). nia.
Qed.

Ltac sx := repeat match goal with |- context [Int.sign_ext 16 (Int.repr ?k)] => rewrite (sext_small k) by lia end.

Section ADD.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

Theorem min_3_run : forall m t m' vr a b c, s16 a -> s16 b -> s16 c ->
  eval_funcall function_entry2 ge m (Internal SL.f_min_3) [Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c)] t m' vr ->
  vr = Vint (Int.repr (min3 a b c)) /\ m' = m.
Proof.
  unfold s16. intros m t m' vr a b c Ha Hb Hc H. unfold min3. fstart SL.f_min_3.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec b a); cbn [negb]; stp; sx;
  stp; stp; rewrite lt_repr by lia;
    match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end; cbn [negb]; stp; sx;
    stp; unfold Post; evs; sx; (split; [ do 2 f_equal; lia | reflexivity ]).
Qed.
Theorem max_3_run : forall m t m' vr a b c, s16 a -> s16 b -> s16 c ->
  eval_funcall function_entry2 ge m (Internal SL.f_max_3) [Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c)] t m' vr ->
  vr = Vint (Int.repr (max3 a b c)) /\ m' = m.
Proof.
  unfold s16. intros m t m' vr a b c Ha Hb Hc H. unfold max3. fstart SL.f_max_3.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec a b); cbn [negb]; stp; sx;
  stp; stp; rewrite lt_repr by lia;
    match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end; cbn [negb]; stp; sx;
    stp; unfold Post; evs; sx; (split; [ do 2 f_equal; lia | reflexivity ]).
Qed.

Lemma shl_ev : forall m, sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint m = Some (Vint (Int.repr 1024)).
Proof. intros. reflexivity. Qed.
Ltac shl := let v := fresh in let E := fresh in intros v E; rewrite shl_ev in E; injection E as <-; evs.
Ltac dv := let v := fresh in let E := fresh in let Q := fresh in let R := fresh in intros v E;
  match type of E with sem_binary_operation ?ce _ (Vint (Int.repr ?c)) ?t (Vint (Int.repr ?d)) _ ?m = _ =>
    destruct (div_ev ce m t c d eq_refl ltac:(lia) ltac:(lia)) as (Q & R); first [ rewrite Q in E | rewrite R in E ] end;
  injection E as <-; clear Q R; evs.

Theorem lower_run : forall m t m' vr x, s16 x ->
  eval_funcall function_entry2 ge m (Internal SL.f_lower_cell_index) [Vint (Int.repr x)] t m' vr ->
  vr = Vint (Int.repr (lci x)) /\ m' = m.
Proof.
  intros m t m' vr x Hx H. fstart SL.f_lower_cell_index.
  pose proof (cpos_rng x) as C. pose proof (cdiv_rng x) as D. pose proof (Z.mod_pos_bound (cpos x) 1024 eq_refl) as M.
  pose proof (w16_rng (x + 8192)) as W.
  stp. stp. rewrite add_repr, sext_w16.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub [(SL._coord, Vint (Int.repr (cpos x)))] L).
  { stp. rewrite lt_repr by lia. unfold cpos.
    destruct (Z.ltb_spec (w16 (x + 8192)) 0); cbn [negb]; stp; sx.
    - rewrite Z.max_l by lia. split; [ reflexivity | split; [ reflexivity | known ] ].
    - rewrite Z.max_r by lia. split; [ reflexivity | split; [ reflexivity | known ] ]. }
  intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  stp. stp. shl. dv. sx.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub [(SL._index, Vint (Int.repr
     (if cpos x mod 1024 <? 50 then cpos x / 1024 - 1 else cpos x / 1024)))] L).
  { stp. shl. dv. rewrite lt_repr by lia. destruct (Z.ltb_spec (cpos x mod 1024) 50); cbn [negb]; stp; rewrite ?sub_repr; sx;
      (split; [ reflexivity | split; [ reflexivity | known ] ]). }
  intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  remember (if cpos x mod 1024 <? 50 then cpos x / 1024 - 1 else cpos x / 1024) as q eqn:Eq.
  assert (Q : -1 <= q < 32) by (rewrite Eq; match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) end; lia).
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec q 0); cbn [negb]; stp; sx; stp; unfold Post; evs; sx;
    (split; [ unfold lci; rewrite <- Eq; do 2 f_equal; lia | reflexivity ]).
Qed.

Theorem upper_run : forall m t m' vr x, s16 x ->
  eval_funcall function_entry2 ge m (Internal SL.f_upper_cell_index) [Vint (Int.repr x)] t m' vr ->
  vr = Vint (Int.repr (uci x)) /\ m' = m.
Proof.
  intros m t m' vr x Hx H. fstart SL.f_upper_cell_index.
  pose proof (cpos_rng x) as C. pose proof (cdiv_rng x) as D. pose proof (Z.mod_pos_bound (cpos x) 1024 eq_refl) as M.
  pose proof (w16_rng (x + 8192)) as W.
  stp. stp. rewrite add_repr, sext_w16.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub [(SL._coord, Vint (Int.repr (cpos x)))] L).
  { stp. rewrite lt_repr by lia. unfold cpos.
    destruct (Z.ltb_spec (w16 (x + 8192)) 0); cbn [negb]; stp; sx.
    - rewrite Z.max_l by lia. split; [ reflexivity | split; [ reflexivity | known ] ].
    - rewrite Z.max_r by lia. split; [ reflexivity | split; [ reflexivity | known ] ]. }
  intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  stp. stp. shl. dv. sx.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub [(SL._index, Vint (Int.repr
     (if 974 <? cpos x mod 1024 then cpos x / 1024 + 1 else cpos x / 1024)))] L).
  { stp. shl. dv. shl. rewrite sub_repr. change (1024 - 50) with 974. rewrite lt_repr by lia.
    destruct (Z.ltb_spec 974 (cpos x mod 1024)); cbn [negb]; stp; rewrite ?add_repr; sx;
      (split; [ reflexivity | split; [ reflexivity | known ] ]). }
  intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  remember (if 974 <? cpos x mod 1024 then cpos x / 1024 + 1 else cpos x / 1024) as q eqn:Eq.
  assert (Q : 0 <= q < 33) by (rewrite Eq; match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) end; lia).
  assert (E15 : Int.sub (Int.repr 16) (Int.repr 1) = Int.repr 15) by reflexivity.
  assert (E16 : Int.mul (Int.repr 2) (Int.repr 8192) = Int.repr 16384) by reflexivity.
  stp. stp. rewrite E16. shl. dv. change (16384 / 1024) with 16. rewrite E15.
  rewrite lt_repr by lia. destruct (Z.ltb_spec 15 q); cbn [negb]; stp.
  - rewrite E16. shl. dv. change (16384 / 1024) with 16. rewrite E15. sx. stp. unfold Post; evs. sx.
    split; [ unfold uci; rewrite <- Eq; do 2 f_equal; lia | reflexivity ].
  - stp. unfold Post; evs. sx. split; [ unfold uci; rewrite <- Eq; do 2 f_equal; lia | reflexivity ].
Qed.
End ADD.
