(* ===================================================================== *)
(* SurfVerts (GOAL 2): transform_object_vertices leaves every vertex      *)
(* within 448 units of the object's position (2026-12-25), from the       *)
(* generated bodies.  xf_ok is the hypothesis on the object's transform:  *)
(* either throwMatrix is NULL (it is then built here, from the position), *)
(* or `transform` already is such a matrix (it was built by an earlier    *)
(* load: a frame that did not render leaves throwMatrix set).             *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf.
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
  refine (fn_wpv ge _ f va m t m' vr Q H _); [ assumption | ]; clear H;
  let e := fresh "e" in let m0 := fresh "m0" in let AL := fresh "AL" in intros e m0 AL;
  let vs := eval cbn [fn_vars f] in (fn_vars f) in change (fn_vars f) with vs in AL;
  repeat match goal with X : alloc_variables _ _ _ _ _ _ |- _ => inv X end;
  let rt := eval cbn [fn_return f] in (fn_return f) in change (fn_return f) with rt;
  let q := fresh "Post" in
  match goal with |- wp _ _ _ (retQ rt ?R) _ _ => set (q := retQ rt R) end; unfold f; cbn [fn_body fn_params]; evs end end.

Section V.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.

(* the position words: whole-unit c j <= pos j <= c j + 1 *)
Definition pos_ok (m : mem) (c : Z -> Z) : Prop :=
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m Ob (oo + 160 + 4 * j) = Some (Vsingle f) /\ fin (c j) (c j + 1) f.

Theorem build_run : forall m t m' vr c, sine_ok ge m -> pos_ok m c ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle)
    [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 18)] t m' vr ->
  fr (rng Ob (oo + 540) 64) m m' /\ mat m' Ob (oo + 540) 2 c.
Proof.
  intros m t m' vr c Sn PO H.
  destruct (PO 0 ltac:(lia)) as (f0 & L0 & B0). destruct (PO 1 ltac:(lia)) as (f1 & L1 & B1). destruct (PO 2 ltac:(lia)) as (f2 & L2 & B2).
  pose proof (load_valid _ _ _ _ _ L0) as VO.
  fstartv OH.f_obj_build_transform_from_pos_and_angle. Show.
Abort.
End V.
