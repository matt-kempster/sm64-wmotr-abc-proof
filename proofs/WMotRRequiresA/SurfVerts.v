(* ===================================================================== *)
(* SurfVerts (GOAL 2): transform_object_vertices leaves every vertex      *)
(* within 448 units of the object's position (2026-12-25), from the       *)
(* generated bodies.  xf_ok is the hypothesis on the object's transform:  *)
(* either throwMatrix is NULL (it is then built here, from the position), *)
(* or `transform` already is such a matrix (it was built by an earlier    *)
(* load: a frame that did not render leaves throwMatrix set).             *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From Coq Require Rdefinitions.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfTurn SurfXf.
Import ListNotations.
Local Open Scope Z_scope.

(* halfwords sh 0 .. sh (len-1) at B+O *)
Definition dat (m : mem) (B : block) (O len : Z) (sh : Z -> Z) : Prop := forall i, 0 <= i < len ->
  Mem.load Mint16signed m B (O + 2 * i) = Some (Vint (Int.repr (sh i))) /\ s16 (sh i).
Lemma dat_keep : forall F m m' B O len sh, fr F m m' -> (forall z, O <= z < O + 2 * len -> ~ F B z) -> dat m B O len sh -> dat m' B O len sh.
Proof.
  intros F m m' B O len sh H N D i Hi. destruct (D i Hi) as (L & S). split; [ | exact S ].
  apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros z Hz. apply N. lia.
Qed.
(* nv vertices at V, each within K of c *)
(* a float word cast to s16 *)
Definition YY (f : float32) : option val := match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end.
(* a flat mesh under a matrix with no tilt: every vertex has one y *)
Definition flat (sh : Z -> Z) (nv : Z) : Prop := forall i, 0 <= i < nv -> sh (3 + 3 * i) = 0.
Definition one_y (m : mem) (V : block) (nv Y : Z) : Prop := forall i, 0 <= i < nv -> Mem.load Mint16signed m V (6 * i + 2 * 1) = Some (Vint (Int.repr Y)).
Definition verts (m : mem) (V : block) (nv : Z) (c : Z -> Z) (K : Z) : Prop := forall i j, 0 <= i < nv -> 0 <= j < 3 ->
  exists z, Mem.load Mint16signed m V (6 * i + 2 * j) = Some (Vint (Int.repr z)) /\ c j - K <= z <= c j + 1 + K.
Lemma verts_keep : forall F m m' V nv c K, fr F m m' -> (forall z, 0 <= z < 6 * nv -> ~ F V z) -> verts m V nv c K -> verts m' V nv c K.
Proof.
  intros F m m' V nv c K H N D i j Hi Hj. destruct (D i j Hi Hj) as (z & L & S). exists z. split; [ | exact S ].
  apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros y Hy. apply N. lia.
Qed.

Lemma eq_repr0 : forall k, 0 <= k < 65536 -> Int.eq (Int.repr k) Int.zero = (k =? 0).
Proof.
  intros k H. destruct (Z.eqb_spec k 0) as [-> | N]; [ reflexivity | ]. apply Int.eq_false. intros E.
  apply (f_equal Int.unsigned) in E. rewrite Int.unsigned_repr in E by num. apply N. exact E.
Qed.
Lemma oeq_00 : forall ce t t' a a' m v, sem_binary_operation ce Oeq (Vint (Int.repr 0)) (Tpointer t a) (Vint (Int.repr 0)) (Tpointer t' a') m = Some v -> v = Vint Int.one.
Proof. intros ce t t' a a' m v E. change (Some (Vint Int.one) = Some v) in E. injection E as <-. reflexivity. Qed.
Lemma oeq_p0 : forall ce t t' a a' b o m v, sem_binary_operation ce Oeq (Vptr b o) (Tpointer t a) (Vint (Int.repr 0)) (Tpointer t' a') m = Some v -> v = Vint Int.zero.
Proof.
  intros ce t t' a a' b o m v H.
  change (option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) Ceq (Vptr b o) (Vint (Int.repr 0))) = Some v) in H.
  unfold Val.cmpu_bool in H. change Archi.ptr64 with false in H. change (Int.eq (Int.repr 0) Int.zero) with true in H. cbn [andb] in H.
  match type of H with context [if ?c then _ else _] => destruct c; [ | discriminate H ] end. injection H as <-. reflexivity.
Qed.
Ltac pcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vptr ?b ?o) _ _ _ = _ => change (Some (Vptr b o) = Some v) in E end; injection E as <-; evs.
(* a function with one local: its body, from the allocated memory *)
Ltac fstartv f := match goal with H : eval_funcall _ ?ge ?m (Internal f) ?va ?t ?m' ?vr |- _ =>
  pattern vr, m'; match goal with |- ?Q vr m' =>
  refine (fn_wpv ge f va m t m' vr Q H _); clear H;
  let e := fresh "e" in let m0 := fresh "m0" in let AL := fresh "AL" in intros e m0 AL;
  let vs := eval cbn [fn_vars f] in (fn_vars f) in change (fn_vars f) with vs in AL;
  repeat match goal with X : alloc_variables _ _ _ _ _ _ |- _ => inv X end;
  let rt := eval cbn [fn_return f] in (fn_return f) in change (fn_return f) with rt;
  let q := fresh "Post" in
  match goal with |- wp _ _ _ (retQ rt ?R) _ _ => set (q := retQ rt R) end; unfold f; cbn [fn_body fn_params]; evs end end.

(* locals: made, used, freed *)
Lemma fr_alloc : forall F m sz m1 b, Mem.alloc m 0 sz = (m1, b) -> fr F m m1.
Proof.
  intros F m sz m1 b A. split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | eapply Mem.alloc_unchanged_on; exact A ].
Qed.
Lemma fr_frees : forall l m m', Mem.free_list m l = Some m' -> fr (fun b _ => In b (map (fun x => fst (fst x)) l)) m m'.
Proof.
  induction l as [| ((b, lo), hi) l IH]; intros m m' H; cbn [Mem.free_list] in H.
  - injection H as <-. apply fr_refl.
  - destruct (Mem.free m b lo hi) as [m1|] eqn:E; [ | discriminate H ]. eapply fr_trans; [ | eapply fr_impl; [ | exact (IH _ _ H) ] ].
    + split; [ rewrite (Mem.nextblock_free _ _ _ _ _ E); apply Ple_refl | ]. eapply Mem.free_unchanged_on; [ exact E | ].
      intros i _ (_ & N). apply N. left. reflexivity.
    + intros b' z _ I. right. exact I.
Qed.
Lemma fr_new : forall F m m', fr (fun b z => F b z \/ ~ Mem.valid_block m b) m m' -> fr F m m'.
Proof. intros F m m' H. eapply fr_impl; [ | exact H ]. intros b z V [K | K]; [ exact K | contradiction ]. Qed.
(* the stores of this function, in order, are inside F *)
Ltac frs := repeat (eapply fr_trans; [ eapply fr_store; [ eassumption | cbn [size_chunk]; unfold rng; intros ? ? ] | ]); [ .. | apply fr_refl ].
(* the blocks of a small environment *)
Ltac inb I := vm_compute in I; repeat match type of I with _ \/ _ => destruct I as [I | I] | False => destruct I end.
Ltac cpos := evs; repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
Ltac go := fauto; cpos; fauto.
(* a store of an unknown value *)
Ltac stou := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S; evs.

Section V.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.

(* the position words: whole-unit c j <= pos j <= c j + 1, and the y also within c 4 .. c 5 *)
Definition pos_ok (m : mem) (c : Z -> Z) : Prop :=
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m Ob (oo + 160 + 4 * j) = Some (Vsingle f) /\ fin (c j) (c j + 1) f /\ (j = 1 -> fin (c 4) (c 5) f).

(* c 3 bounds the entries of the rotation: 2 always, 1 when pitch and roll are 0 *)
Definition ang_ok (m : mem) (c : Z -> Z) : Prop :=
  c 3 = 2 \/ c 3 = 1 /\ forall i, i = 0 \/ i = 2 -> Mem.load Mint32 m Ob (oo + 208 + 4 * i) = Some (Vint Int.zero).

Theorem build_run2 : forall m t m' vr c, c 3 = 2 -> sine_ok ge m -> pos_ok m c ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle)
    [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 18)] t m' vr ->
  fr (rng Ob (oo + 540) 64) m m' /\ mat m' Ob (oo + 540) 2 c.
Proof.
  intros m t m' vr c C3 Sn PO H.
  destruct (PO 0 ltac:(lia)) as (f0 & L0 & B0 & _). destruct (PO 1 ltac:(lia)) as (f1 & L1 & B1 & B1'). specialize (B1' eq_refl). destruct (PO 2 ltac:(lia)) as (f2 & L2 & B2 & _).
  pose proof (load_valid _ _ _ _ _ L0) as VO.
  fstartv OH.f_obj_build_transform_from_pos_and_angle.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b') |- _ => rename b into bt; rename b' into br; rename A1 into Al1; rename A2 into Al2; rename x into ma; rename y into mb end.
  assert (Nt : ~ Mem.valid_block m bt) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Nr : ~ Mem.valid_block ma br) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Vt : Mem.valid_block ma bt) by (eapply Mem.valid_new_block; eassumption).
  assert (Nr0 : ~ Mem.valid_block m br) by (intros K; apply Nr; eapply Mem.valid_block_alloc; eassumption).
  assert (E1 : bt <> Ob) by congruence. assert (E2 : br <> Ob) by congruence. assert (E3 : br <> bt) by congruence.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L0)) as M0.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L1)) as M1.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L2)) as M2.
  assert (Sb : sine_ok ge mb) by (eapply sine_alloc; [ exact Al2 | eapply sine_alloc; [ exact Al1 | exact Sn ] ]).
  clear L0 L1 L2 PO.
  go. stof. go. stof. go. stof.
  do 3 (go; intros ? _; go; apply cst_any; intro; stou).
  go. pcast. pcast. pcast. rewrite padd_repr. callee Frot m5 EV.
  assert (F1 : fr (fun b z => rng Ob (oo + 540) 64 b z \/ ~ Mem.valid_block m b) mb mm4).
  { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; right; assumption. }
  apply (rotate_run ge Hcenv mm4 _ m5 _ Ob (oo + 540) bt br (Ptrofs.repr 0) c f0 f1 f2) in EV as (F2 & MA);
    [ | lia | lia | congruence | | kept | kept | kept | assumption | exact (conj B1 B1') | assumption | exact C3 ].
  2: { eapply sine_keep; [ exact F1 | | exact Sb ]. intros b z Es [(-> & _) | N]; [ exact (SinOb _ Es eq_refl) | exact (N (proj1 (Sn b Es))) ]. }
  unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  split.
  - apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al1 | ]. eapply fr_trans; [ eapply fr_alloc; exact Al2 | ].
    eapply fr_trans; [ exact F1 | ]. eapply fr_trans; [ eapply fr_impl; [ | exact F2 ]; intros b z _ I; left; exact I | ].
    eapply fr_impl; [ | exact Hf ]. intros b z _ I. right. inb I; subst b; assumption.
  - eapply mat_keep; [ exact Hf | exact MA | ]. intros z _ I. inb I; congruence.
Qed.

(* a store of the angle 0 *)
Ltac stoz := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S;
  let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K;
  lazymatch type of K with _ = Some ?w => change w with (Vint Int.zero) in K end; evs.
Theorem build_run0 : forall m t m' vr c, c 3 = 1 -> sine_ok ge m -> pos_ok m c -> (forall i, i = 0 \/ i = 2 -> Mem.load Mint32 m Ob (oo + 208 + 4 * i) = Some (Vint Int.zero)) ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle)
    [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 18)] t m' vr ->
  fr (rng Ob (oo + 540) 64) m m' /\ mat m' Ob (oo + 540) 1 c.
Proof.
  intros m t m' vr c C3 Sn PO AZ H.
  pose proof (AZ 0 ltac:(lia)) as A0. pose proof (AZ 2 ltac:(lia)) as A2. clear AZ.
  destruct (PO 0 ltac:(lia)) as (f0 & L0 & B0 & _). destruct (PO 1 ltac:(lia)) as (f1 & L1 & B1 & B1'). specialize (B1' eq_refl). destruct (PO 2 ltac:(lia)) as (f2 & L2 & B2 & _).
  pose proof (load_valid _ _ _ _ _ L0) as VO.
  fstartv OH.f_obj_build_transform_from_pos_and_angle.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b') |- _ => rename b into bt; rename b' into br; rename A1 into Al1; rename A2 into Al2; rename x into ma; rename y into mb end.
  assert (Nt : ~ Mem.valid_block m bt) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Nr : ~ Mem.valid_block ma br) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Vt : Mem.valid_block ma bt) by (eapply Mem.valid_new_block; eassumption).
  assert (Nr0 : ~ Mem.valid_block m br) by (intros K; apply Nr; eapply Mem.valid_block_alloc; eassumption).
  assert (E1 : bt <> Ob) by congruence. assert (E2 : br <> Ob) by congruence. assert (E3 : br <> bt) by congruence.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L0)) as M0.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L1)) as M1.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 L2)) as M2.
  assert (Sb : sine_ok ge mb) by (eapply sine_alloc; [ exact Al2 | eapply sine_alloc; [ exact Al1 | exact Sn ] ]).
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 A0)) as N0.
  pose proof (alloc_keep _ _ _ _ _ _ _ _ Al2 (alloc_keep _ _ _ _ _ _ _ _ Al1 A2)) as N2.
  clear L0 L1 L2 PO A0 A2.
  go. stof. go. stof. go. stof.
  go; stoz. go; intros ? _; go; apply cst_any; intro; stou. go; stoz.
  go. pcast. pcast. pcast. rewrite padd_repr. callee Frot m5 EV.
  assert (F1 : fr (fun b z => rng Ob (oo + 540) 64 b z \/ ~ Mem.valid_block m b) mb mm4).
  { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; right; assumption. }
  apply (rotate_run0 ge Hcenv mm4 _ m5 _ Ob (oo + 540) bt br c f0 f1 f2) in EV as (F2 & MA);
    [ | lia | lia | congruence | | kept | kept | kept | kept | kept | assumption | exact (conj B1 B1') | assumption | exact C3 ].
  2: { eapply sine_keep; [ exact F1 | | exact Sb ]. intros b z Es [(-> & _) | N]; [ exact (SinOb _ Es eq_refl) | exact (N (proj1 (Sn b Es))) ]. }
  unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  split.
  - apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al1 | ]. eapply fr_trans; [ eapply fr_alloc; exact Al2 | ].
    eapply fr_trans; [ exact F1 | ]. eapply fr_trans; [ eapply fr_impl; [ | exact F2 ]; intros b z _ I; left; exact I | ].
    eapply fr_impl; [ | exact Hf ]. intros b z _ I. right. inb I; subst b; assumption.
  - eapply mat_keep; [ exact Hf | exact MA | ]. intros z _ I. inb I; congruence.
Qed.

Theorem build_run : forall m t m' vr c, sine_ok ge m -> pos_ok m c -> ang_ok m c ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle)
    [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 18)] t m' vr ->
  fr (rng Ob (oo + 540) 64) m m' /\ mat m' Ob (oo + 540) (c 3) c.
Proof.
  intros m t m' vr c Sn PO [E | (E & AZ)] H; rewrite E; [ exact (build_run2 _ _ _ _ _ E Sn PO H) | exact (build_run0 _ _ _ _ _ E Sn PO AZ H) ].
Qed.

(* the hypothesis on the object's transform *)
Definition xf_ok (m : mem) (c : Z -> Z) : Prop :=
  (Mem.load Mint32 m Ob (oo + 80) = Some (Vint (Int.repr 0)) /\ pos_ok m c /\ ang_ok m c)
  \/ (exists tb to, Mem.load Mint32 m Ob (oo + 80) = Some (Vptr tb to) /\ mat m Ob (oo + 540) (c 3) c /\ 1 <= c 3 <= 2).
Lemma xf_r : forall m c, xf_ok m c -> 1 <= c 3 <= 2.
Proof. intros m c [(_ & _ & [E | (E & _)]) | (tb & to & _ & _ & R)]; [ lia | lia | exact R ]. Qed.
Lemma ang_impl : forall m m' c, (forall z, oo + 208 <= z <= oo + 216 -> Mem.load Mint32 m Ob z = Some (Vint Int.zero) -> Mem.load Mint32 m' Ob z = Some (Vint Int.zero)) -> ang_ok m c -> ang_ok m' c.
Proof. intros m m' c H [E | (E & A)]; [ left; exact E | right; split; [ exact E | ] ]. intros i Hi. apply H; [ lia | exact (A i Hi) ]. Qed.

(* m := transform, its rotation part scaled *)
Theorem scale_run : forall m t m' vr c s Db sf0 sf1 sf2, 0 <= s <= 8 -> 1 <= c 3 <= 2 -> Db <> Ob -> mat m Ob (oo + 540) (c 3) c ->
  Mem.load Mfloat32 m Ob (oo + 44) = Some (Vsingle sf0) -> Mem.load Mfloat32 m Ob (oo + 48) = Some (Vsingle sf1) ->
  Mem.load Mfloat32 m Ob (oo + 52) = Some (Vsingle sf2) -> fin s s sf0 -> fin s s sf1 -> fin s s sf2 ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_apply_scale_to_matrix)
    [Vptr Ob (Ptrofs.repr oo); Vptr Db (Ptrofs.repr 0); Vptr Ob (Ptrofs.repr (oo + 540))] t m' vr ->
  fr (rng Db 0 64) m m' /\ mat m' Db 0 (c 3 * s) c.
Proof.
  intros m t m' vr c s Db sf0 sf1 sf2 Hs Hr Ne (A & T & A0) L0 L1 L2 E0 E1 E2 H.
  pose proof (fin_fb _ _ E0 (proj1 Hs)) as S0. pose proof (fin_fb _ _ E1 (proj1 Hs)) as S1. pose proof (fin_fb _ _ E2 (proj1 Hs)) as S2.
  Ltac ent A i j := let f := fresh "q" in let L := fresh "L" in let B := fresh "B" in destruct (A i j ltac:(lia) ltac:(lia)) as (f & L & B).
  ent A 0 0. ent A 0 1. ent A 0 2. ent A 1 0. ent A 1 1. ent A 1 2. ent A 2 0. ent A 2 1. ent A 2 2.
  destruct (T 0 ltac:(lia)) as (t0 & T0 & Bt0). destruct (T 1 ltac:(lia)) as (t1 & T1 & Bt1). destruct (T 2 ltac:(lia)) as (t2 & T2 & Bt2). clear A T.
  assert (Q0 : c 3 <= 1 -> (fb 0 (Float32.mul q0 sf0) /\ fb 0 (Float32.mul q6 sf2)) /\ (fb 0 (Float32.mul q2 sf1) /\ fb 0 (Float32.mul q4 sf1)) /\ fin (c 3 * s) (c 3 * s) (Float32.mul q3 sf1)).
  { intros Q. assert (E3 : c 3 = 1) by lia. destruct (A0 Q) as ((U1 & U2 & (g & G & Z)) & _). clear A0.
    destruct (U1 0 (or_introl eq_refl)) as (g0 & G0 & Z0). destruct (U1 2 (or_intror eq_refl)) as (g2 & G2 & Z2).
    destruct (U2 0 (or_introl eq_refl)) as (h0 & H0 & Y0). destruct (U2 2 (or_intror eq_refl)) as (h2 & H2 & Y2). clear U1 U2.
    replace (oo + 540 + 16 * 0 + 4) with (oo + 540 + 16 * 0 + 4 * 1) in G0 by lia. replace (oo + 540 + 16 * 2 + 4) with (oo + 540 + 16 * 2 + 4 * 1) in G2 by lia.
    replace (oo + 540 + 16 + 4 * 0) with (oo + 540 + 16 * 1 + 4 * 0) in H0 by lia. replace (oo + 540 + 16 + 4 * 2) with (oo + 540 + 16 * 1 + 4 * 2) in H2 by lia.
    replace (oo + 540 + 20) with (oo + 540 + 16 * 1 + 4 * 1) in G by lia.
    assert (Eg0 : g0 = q0) by congruence. assert (Eg2 : g2 = q6) by congruence. assert (Eh0 : h0 = q2) by congruence. assert (Eh2 : h2 = q4) by congruence. assert (Eg : g = q3) by congruence.
    subst g0 g2 h0 h2 g. split; [ | split ].
    - split; (apply (fb_le (0 * s) 0); [ lia | ]); [ exact (mul_fb 0 s _ _ ltac:(lia) Z0 S0) | exact (mul_fb 0 s _ _ ltac:(lia) Z2 S2) ].
    - split; (apply (fb_le (0 * s) 0); [ lia | ]); [ exact (mul_fb 0 s _ _ ltac:(lia) Y0 S1) | exact (mul_fb 0 s _ _ ltac:(lia) Y2 S1) ].
    - apply mul_fin; [ nia | exact Z | exact E1 ]. }
  assert (Q1 : c 3 <= 1 -> exists C S, (ev C (Float32.mul q sf0) /\ ev (Rdefinitions.Ropp S) (Float32.mul q1 sf0) /\ ev S (Float32.mul q5 sf2) /\ ev C (Float32.mul q7 sf2)) /\ (big C (c 3 * s) \/ big S (c 3 * s))).
  { intros Q. destruct (A0 Q) as (_ & (C & S & g0 & g2 & h0 & h2 & G0 & G2 & H0 & H2 & V)).
    assert (Eg0 : g0 = q) by congruence. assert (Eg2 : g2 = q1) by congruence. assert (Eh0 : h0 = q5) by congruence. assert (Eh2 : h2 = q7) by congruence. subst g0 g2 h0 h2.
    apply (turn_scale C S); try assumption; [ lia | lia | nia ]. }
  clear A0. fstart OH.f_obj_apply_scale_to_matrix.
  fauto. do 11 (stof; fauto). stof.
  do 4 (fauto; intros ? _; fauto; apply cst_any; intro; stou).
  unfold Post; evs. clear Post. split.
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]).
  - split.
    + intros i j Hi Hj. revert i Hi. apply cases3; revert j Hj; apply cases3; eexists; (split; [ kept | apply mul_fb; [ nia | assumption | assumption ] ]).
    + split; [ apply cases3; eexists; (split; [ kept | assumption ]) | ].
      intros Q. split; [ | destruct (Q1 Q) as (Cx & Sx & V); exists Cx, Sx; do 4 eexists; do 4 (split; [ kept | ]); exact V ]. destruct (Q0 Q) as ((X1 & X2) & (X3 & X4) & X5). split; [ intros i [-> | ->]; eexists; (split; [ kept | assumption ]) | split; [ intros i [-> | ->]; eexists; (split; [ kept | assumption ]) | ] ].
      eexists; split; [ kept | assumption ].
Qed.
End V.
