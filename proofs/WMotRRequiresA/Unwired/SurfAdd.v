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

(* ---------------------------------------------------------------------- *)
(* add_surface.                                                             *)
(* ---------------------------------------------------------------------- *)
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis Fnode : is_fn ge SL._alloc_surface_node SL.f_alloc_surface_node.
Hypothesis Fcell : is_fn ge SL._add_surface_to_cell SL.f_add_surface_to_cell.
Hypothesis Fmin : is_fn ge SL._min_3 SL.f_min_3.
Hypothesis Fmax : is_fn ge SL._max_3 SL.f_max_3.
Hypothesis Flow : is_fn ge SL._lower_cell_index SL.f_lower_cell_index.
Hypothesis Fupp : is_fn ge SL._upper_cell_index SL.f_upper_cell_index.

Notation WLd := (WL P no so bna bsa bdp lo).

(* what holds between the entry memory m (n0 nodes) and a later mm (n nodes)
   while surfaces a0 .. a1-1, all in W, are being linked *)
Record grown (m mm : mem) (n0 n a0 a1 : Z) (W : val -> Prop) : Prop := {
  gr_le : n0 <= n;
  gr_np : Mem.load Mint32 mm bnp 0 = Some (Vptr P no);
  gr_na : Mem.load Mint32 mm bna 0 = Some (Vint (Int.repr n));
  gr_ok : part_ok ge P no so mm n OW.SP_CAP;
  gr_lo : dyn_lo P no bdp mm lo;
  gr_ch : chain (WLd n0 n a0 a1) m mm;
  gr_pg : pgrow ge P no m mm n0 n W }.

Lemma np_ne : bnp <> P /\ bnp <> bna /\ bnp <> bsa /\ bnp <> bdp.
Proof.
  split; [ exact (Gl _ _ Snp) | ].
  split; [ exact (ne_sym ge _ _ _ _ Snp Sna eq_refl) | split; [ exact (ne_sym ge _ _ _ _ Snp Ssa eq_refl) | exact (ne_sym ge _ _ _ _ Snp Sdp eq_refl) ] ].
Qed.
Lemma WL_np : forall n n' a a' ch b z v, WLd n n' a a' ch b z v -> b <> bnp.
Proof.
  destruct np_ne as (A & B & C & D). intros n n' a a' ch b z v [([-> | ->] & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]; congruence.
Qed.

(* one more surface-to-cell call *)
Lemma grown_cell : forall m mm m' n0 n i a0 a1 cx cz t vr (W : val -> Prop), 0 <= n0 -> lo <= n0 -> n < OW.NP_CAP -> 0 <= a0 <= i -> i < a1 -> a1 <= OW.SP_CAP ->
  0 <= cx < 16 -> 0 <= cz < 16 -> W (Vptr P (Ptrofs.repr (S0 + 48 * i))) -> grown m mm n0 n a0 a1 W ->
  eval_funcall function_entry2 ge mm (Internal SL.f_add_surface_to_cell)
    [Vint (Int.repr 1); Vint (Int.repr cx); Vint (Int.repr cz); Vptr P (Ptrofs.repr (S0 + 48 * i))] t m' vr ->
  (forall s, W s -> srf P so OW.SP_CAP s) ->
  grown m m' n0 (n + 1) a0 a1 W.
Proof.
  intros m mm m' n0 n i a0 a1 cx cz t vr W H0 Hl Hn Ha Hi Ha1 Hx Hz HW G EV WS. destruct G as [Le Np Na Ok Lo Ch Pg].
  destruct (cell_run ge Hcenv P no so LY bnp bna bsa Snp Sna Ssa bdp Sdp Gl lo Hlo Fnode mm t m' vr n i cx cz
              ltac:(lia) ltac:(lia) ltac:(lia) Hx Hz Np Na Ok Lo EV) as (Na' & Ch' & Pg').
  assert (Pg2 : pgrow ge P no mm m' n (n + 1) W).
  { apply (pgrow_W _ _ _ _ _ _ _ _ W) in Pg'; [ exact Pg' | intros s <-; exact HW ]. }
  constructor.
  - lia.
  - rewrite (chain_load _ _ _ _ _ _ (fun ch b z v w => or_introl (WL_np _ _ _ _ _ _ _ _ w)) Ch'). exact Np.
  - exact Na'.
  - exact (pgrow_ok ge P no so mm m' n (n + 1) OW.SP_CAP OW.SP_CAP W ltac:(lia) ltac:(lia) WS Ok Pg2).
  - exact (pgrow_lo ge P no bdp Sdp mm m' n (n + 1) W lo ltac:(lia) Lo Pg2).
  - eapply chain_app.
    + eapply chain_impl; [ | exact Ch ]. intros ch b z v w. exact (WL_mono P no so bna bsa bdp lo n0 n a0 a1 n0 (n + 1) a0 a1 ch b z v ltac:(lia) Hl ltac:(lia) ltac:(lia) ltac:(lia) Le w).
    + eapply chain_impl; [ | exact Ch' ]. intros ch b z v w. exact (WL_mono P no so bna bsa bdp lo n (n + 1) i (i + 1) n0 (n + 1) a0 a1 ch b z v ltac:(lia) Hl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) w).
  - exact (pgrow_trans ge P no m mm m' n0 n (n + 1) W ltac:(lia) Pg Pg2).
Qed.

Definition KZ (i lx ux uz cz : Z) : lenv :=
  [ (SL._surface, Vptr P (Ptrofs.repr (S0 + 48 * i))); (SL._dynamic, Vint (Int.repr 1));
    (SL._minCellX, Vint (Int.repr lx)); (SL._maxCellX, Vint (Int.repr ux)); (SL._maxCellZ, Vint (Int.repr uz));
    (SL._cellZ, Vint (Int.repr cz)) ].
Definition KX (i lx ux uz cz cx : Z) : lenv := KZ i lx ux uz cz ++ [ (SL._cellX, Vint (Int.repr cx)) ].

(* add_surface(surface i, TRUE): ncells more nodes, each holding surface i *)
Theorem add_surface_run : forall m mm t m' vr n0 n i a0 a1 (W : val -> Prop) x1 x2 x3 z1 z2 z3,
  0 <= n0 -> lo <= n0 -> 0 <= a0 <= i -> i < a1 -> a1 <= OW.SP_CAP ->
  s16 x1 -> s16 x2 -> s16 x3 -> s16 z1 -> s16 z2 -> s16 z3 ->
  n + ncells x1 x2 x3 z1 z2 z3 <= OW.NP_CAP ->
  W (Vptr P (Ptrofs.repr (S0 + 48 * i))) -> (forall s, W s -> srf P so OW.SP_CAP s) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 10) = Some (Vint (Int.repr x1)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 16) = Some (Vint (Int.repr x2)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 22) = Some (Vint (Int.repr x3)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 14) = Some (Vint (Int.repr z1)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 20) = Some (Vint (Int.repr z2)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 26) = Some (Vint (Int.repr z3)) ->
  grown m mm n0 n a0 a1 W ->
  eval_funcall function_entry2 ge mm (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * i)); Vint (Int.repr 1)] t m' vr ->
  grown m m' n0 (n + ncells x1 x2 x3 z1 z2 z3) a0 a1 W.
Proof.
  intros m mm t m' vr n0 n i a0 a1 W x1 x2 x3 z1 z2 z3 H0 Hl0 Ha Hi Ha1 X1 X2 X3 Z1 Z2 Z3 Cap HW WS Lx1 Lx2 Lx3 Lz1 Lz2 Lz3 G H.
  pose proof (lay no so LY) as Hl. pose proof (gr_le _ _ _ _ _ _ _ G) as Le.
  fstart SL.f_add_surface. unfold OW.SP_CAP, OW.NP_CAP, s16 in *.
  assert (M1 : s16 (min3 x1 x2 x3)) by (unfold s16, min3; lia). assert (M2 : s16 (min3 z1 z2 z3)) by (unfold s16, min3; lia).
  assert (M3 : s16 (max3 x1 x2 x3)) by (unfold s16, max3; lia). assert (M4 : s16 (max3 z1 z2 z3)) by (unfold s16, max3; lia).
  unfold ncells in *. unfold wid in *.
  pose proof (lci_rng (min3 x1 x2 x3)) as C1. pose proof (uci_rng (max3 x1 x2 x3)) as C2.
  pose proof (lci_rng (min3 z1 z2 z3)) as C3. pose proof (uci_rng (max3 z1 z2 z3)) as C4.
  repeat auto1. sx. callee Fmin m2 EV. apply min_3_run in EV as (-> & ->); [ | assumption .. ].
  unfold s16 in M1, M2, M3, M4.
  stp. sx. repeat auto1. sx. callee Fmin m2 EV. apply min_3_run in EV as (-> & ->); [ | assumption .. ].
  stp. sx. repeat auto1. sx. callee Fmax m2 EV. apply max_3_run in EV as (-> & ->); [ | assumption .. ].
  stp. sx. repeat auto1. sx. callee Fmax m2 EV. apply max_3_run in EV as (-> & ->); [ | assumption .. ].
  stp. sx. stp. stp. stp. sx. callee Flow m2 EV. apply lower_run in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Fupp m2 EV. apply upper_run in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Flow m2 EV. apply lower_run in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Fupp m2 EV. apply upper_run in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. sx.
  set (lx := lci (min3 x1 x2 x3)) in *. set (ux := uci (max3 x1 x2 x3)) in *.
  set (lz := lci (min3 z1 z2 z3)) in *. set (uz := uci (max3 z1 z2 z3)) in *.
  set (wx := Z.max 0 (ux - lx + 1)) in *. set (wz := Z.max 0 (uz - lz + 1)) in *.
  assert (Ewx : wx = Z.max 0 (ux - lx + 1)) by reflexivity. assert (Ewz : wz = Z.max 0 (uz - lz + 1)) by reflexivity.
  clearbody lx ux lz uz wx wz. clear M1 M2 M3 M4 Lx1 Lx2 Lx3 Lz1 Lz2 Lz3 X1 X2 X3 Z1 Z2 Z3.
  apply wp_loop with (I := fun L mm => exists cz, lz <= cz <= Z.max lz (uz + 1) /\ lsub (KZ i lx ux uz cz) L
     /\ grown m mm n0 (n + (cz - lz) * wx) a0 a1 W).
  { exists lz. split; [ lia | split; [ unfold KZ; known | ] ]. replace (n + (lz - lz) * wx) with n by lia. exact G. }
  clear G mm. intros L mm (cz & Rz & Sb & G). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KZ.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec uz cz) as [Ez | Ez]; cbn [negb]; stp.
  { unfold Post; evs. replace (n + wz * wx) with (n + (cz - lz) * wx) by (f_equal; f_equal; lia). exact G. }
  stp. stp. sx.
  apply wp_loop with (I := fun L mm => exists cx, lx <= cx <= Z.max lx (ux + 1) /\ lsub (KX i lx ux uz cz cx) L
     /\ grown m mm n0 (n + (cz - lz) * wx + (cx - lx)) a0 a1 W).
  { exists lx. split; [ lia | split; [ unfold KX, KZ; cbn [app]; known | ] ].
    replace (n + (cz - lz) * wx + (lx - lx)) with (n + (cz - lz) * wx) by lia. exact G. }
  clear G mm. intros L mm (cx & Rx & Sb & G). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KX, KZ; cbn [app].
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec ux cx) as [Ex | Ex]; cbn [negb]; stp.
  { stp. rewrite add_repr. sx. exists (cz + 1). split; [ lia | split; [ unfold KZ; known | ] ].
    replace (n + (cz + 1 - lz) * wx) with (n + (cz - lz) * wx + (cx - lx)) by (replace (cx - lx) with wx by lia; ring). exact G. }
  stp. sx. callee Fcell m2 EV.
  assert (Cn : n + (cz - lz) * wx + (cx - lx) < 7000).
  { assert ((cz - lz) * wx + (cx - lx) < wz * wx); [ | lia ].
    assert (cz - lz + 1 <= wz) by lia. assert (cx - lx < wx) by lia. nia. }
  pose proof (grown_cell m mm m2 n0 _ i a0 a1 cx cz _ _ W H0 Hl0 Cn Ha Hi Ha1 ltac:(lia) ltac:(lia) HW G EV WS) as G2.
  stp. rewrite add_repr. sx. exists (cx + 1). split; [ lia | split; [ unfold KX, KZ; cbn [app]; known | ] ].
  replace (n + (cz - lz) * wx + (cx + 1 - lx)) with (n + (cz - lz) * wx + (cx - lx) + 1) by lia. exact G2.
Qed.
End ADD.
