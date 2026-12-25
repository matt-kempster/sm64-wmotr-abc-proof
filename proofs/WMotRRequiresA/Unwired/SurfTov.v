(* ===================================================================== *)
(* SurfTov (GOAL 2): transform_object_vertices, from its generated body   *)
(* (2026-12-25): every vertex written to vertexData is within 448 units   *)
(* of the object's position; stores go to vertexData, the data pointer    *)
(* and the object's throwMatrix / transform.                              *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts.
Import ListNotations.
Local Open Scope Z_scope.

Section T.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
Hypothesis Fbld : is_fn ge SL._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
Hypothesis Fscl : is_fn ge SL._obj_apply_scale_to_matrix OH.f_obj_apply_scale_to_matrix.
Variable bco : block.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis NcO : bco <> Ob.

(* where transform_object_vertices writes *)
Definition Fxf : reg := fun b z => rng Ob (oo + 80) 4 b z \/ rng Ob (oo + 540) 64 b z.
Definition Ftov (V C : block) (nv : Z) : reg := fun b z => rng V 0 (6 * nv) b z \/ rng C 0 4 b z \/ Fxf b z.
Definition scales (m : mem) (s : Z) : Prop :=
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m Ob (oo + 44 + 4 * j) = Some (Vsingle f) /\ fb s f.
(* nv vertices, each within 448 of the origin once scaled by s and turned by
   any matrix with entries of at most 2 *)
Definition vsmall (sh : Z -> Z) (nv s : Z) : Prop := forall i, 0 <= i < nv ->
  2 * s * (Z.abs (sh (2 + 3 * i)) + Z.abs (sh (3 + 3 * i)) + Z.abs (sh (4 + 3 * i))) <= 448.

Theorem transform_run : forall m t m' vr V C B O len sh nv s c,
  0 <= s <= 8 -> 0 <= nv <= 200 -> (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) ->
  2 + 3 * nv <= len -> sh 1 = nv -> 0 <= O -> O + 2 * len <= 4294967295 -> vsmall sh nv s ->
  V <> Ob -> C <> Ob -> B <> Ob -> B <> V -> B <> C -> V <> C -> bco <> V -> bco <> C ->
  (forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> V /\ b <> C) ->
  dat m B O len sh -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr (O + 2))) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> scales m s -> xf_ok Ob oo m c -> sine_ok ge m -> Mem.valid_block m V ->
  eval_funcall function_entry2 ge m (Internal SL.f_transform_object_vertices) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  fr (Ftov V C nv) m m' /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (O + 2 * (2 + 3 * nv)))) /\ verts m' V nv c 448.
Proof.
  intros m t m' vr V C B O len sh nv s c Hs Hnv Hc Hlen Snv HO1 HO2 VS N1 N2 N3 N4 N5 N6 N7 N8 SinL DT LC LO SC XF Sn VV H.
  destruct (SC 0 ltac:(lia)) as (s0 & S0 & Bs0). destruct (SC 1 ltac:(lia)) as (s1 & S1 & Bs1). destruct (SC 2 ltac:(lia)) as (s2 & S2 & Bs2).
  destruct (DT 1 ltac:(lia)) as (LN & _). rewrite Snv in LN.
  pose proof (load_valid _ _ _ _ _ S0) as VO. pose proof (load_valid _ _ _ _ _ LC) as VC. pose proof (load_valid _ _ _ _ _ LO) as Vco.
  pose proof (load_valid _ _ _ _ _ LN) as VB.
  fstartv SL.f_transform_object_vertices.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b) |- _ => rename b into bm; rename A1 into Al1; rename x into ma end.
  assert (Nm : ~ Mem.valid_block m bm) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (M1 : bm <> Ob /\ bm <> V /\ bm <> C /\ bm <> B /\ bm <> bco) by (repeat split; congruence). destruct M1 as (M1 & M2 & M3 & M4 & M5).
  pose proof (fr_alloc (fun _ _ => False) _ _ _ _ Al1) as F0.
  apply (alloc_keep _ _ _ _ _ _ _ _ Al1) in LC, LO, LN.
  go. rewrite ?padd_repr in *. stou. go. Show.
Abort.
End T.
