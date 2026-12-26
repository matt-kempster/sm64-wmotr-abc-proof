(* ===================================================================== *)
(* TabsSine (GOAL 2, 2026-12-25; Unwired): the surface loader's sine fact   *)
(* (SurfXf.sine_ok) from TabDef.TABS: gSineTable's cells are in [-1, 1].    *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool Reals Lra.
From Flocq Require Import Core Binary Bits.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require math_util.
From SM64.Proofs.WMotRRequiresA Require Import ObjKit Tabs.
From SM64.Proofs.WMotRRequiresA Require Unwired.SurfFloat Unwired.SurfXf.
Import ListNotations.
Local Open Scope Z_scope.

Section READ.
  Variables (ge : genv) (m : mem).
  Hypothesis T : TABS ge m.

  (* the loader's sine fact *)
  Lemma sine_cells : forallb (fun d => match d with Init_float32 f => SurfFloat.sb1 f | _ => false end)
    (gvar_init math_util.v_gSineTable) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma sine_two : nth_error (gvar_init math_util.v_gSineTable) 0 = Some (Init_float32 Float32.zero)
    /\ nth_error (gvar_init math_util.v_gSineTable) 1024 = Some (Init_float32 (Float32.of_bits (Int.repr 1065353216))).
  Proof. split; vm_compute; reflexivity. Qed.
  Lemma read_sine : SurfXf.sine_ok ge m.
  Proof.
    intros b Hs. destruct (tini_in math_util._gSineTable _ ltac:(unfold tini_tab; do 10 right; left; reflexivity)) as (Ht & E).
    pose proof sine_cells as SC. rewrite <- E in SC.
    assert (S4 : forallb (fun d => Z.eqb (init_data_size d) 4) (tini math_util._gSineTable) = true)
      by (rewrite E; vm_compute; reflexivity).
    split; [ | split ].
    - destruct (cells4 _ 0 0%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
      pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C.
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d; try discriminate D. cbn in C.
      apply Mem.load_valid_access in C.
      exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ C (perm_any_N _))).
    - intros z v L. destruct (tabs_load4 ge m _ b Mfloat32 z v T Ht Hs S4 eq_refl L) as (n & d & _ & En & C).
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d as [ | | | | f | | | ]; try discriminate D. cbn in C. rewrite L in C. injection C as ->.
      exists f. split; [ reflexivity | exact (SurfFloat.sb1_fb f D) ].
    - pose proof sine_two as (Q0 & Q1). rewrite <- E in Q0, Q1. split.
      + destruct (cells4 _ 0 0%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
        pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C. rewrite Q0 in En. injection En as <-. exact C.
      + destruct (cells4 _ 0 1024%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
        pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C. rewrite Q1 in En. injection En as <-. exact C.
  Qed.
End READ.
