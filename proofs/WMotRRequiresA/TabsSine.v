(* ===================================================================== *)
(* TabsSine (GOAL 2, 2026-12-25; Unwired): the surface loader's sine fact   *)
(* (SurfXf.sine_ok) from TabDef.TABS: gSineTable's cells are in [-1, 1].    *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool Reals Lra.
From Flocq Require Import Core Binary Bits.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require math_util.
From SM64.Proofs.WMotRRequiresA Require Import ObjKit Tabs.
From SM64.Proofs.WMotRRequiresA Require SurfFloat SurfTurn SurfXf.
Import ListNotations.
Local Open Scope Z_scope.

(* the first n pairs of two lists of singles: one of the two is far from 0 *)
Fixpoint farp (n : nat) (l r : list init_data) : bool := match n, l, r with
  | O, _, _ => true
  | S n', Init_float32 f :: l', Init_float32 g :: r' => (SurfTurn.far g || SurfTurn.far f) && farp n' l' r'
  | _, _, _ => false end.
Lemma farp_nth : forall n l r k, farp n l r = true -> (k < n)%nat ->
  exists f g, nth_error l k = Some (Init_float32 f) /\ nth_error r k = Some (Init_float32 g) /\ SurfTurn.far g || SurfTurn.far f = true.
Proof.
  induction n as [| n IH]; intros l r k H Hk; [ lia | ]. cbn [farp] in H. destruct l as [| [] l]; try discriminate H. destruct r as [| [] r]; try discriminate H.
  apply andb_prop in H as (A & B). destruct k as [| k]; [ do 2 eexists; exact (conj eq_refl (conj eq_refl A)) | ]. exact (IH l r k B ltac:(lia)).
Qed.
Lemma nth_skip : forall (A : Type) a (l : list A) k, nth_error (skipn a l) k = nth_error l (a + k).
Proof. induction a as [| a IH]; intros l k; [ reflexivity | ]. destruct l as [| x l]; [ destruct k; reflexivity | exact (IH l k) ]. Qed.
Lemma sine_far : farp 4096 (gvar_init math_util.v_gSineTable) (skipn 1024 (gvar_init math_util.v_gSineTable)) = true.
Proof. vm_compute. reflexivity. Qed.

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
    - pose proof sine_two as (Q0 & Q1). rewrite <- E in Q0, Q1. split; [ | split ].
      + destruct (cells4 _ 0 0%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
        pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C. rewrite Q0 in En. injection En as <-. exact C.
      + destruct (cells4 _ 0 1024%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
        pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C. rewrite Q1 in En. injection En as <-. exact C.
      + intros i f g Hi K1 K2. pose proof sine_far as SF. rewrite <- E in SF.
        destruct (farp_nth _ _ _ (Z.to_nat i) SF ltac:(lia)) as (f' & g' & N1 & N2 & F). rewrite nth_skip in N2.
        assert (Ln : Z.of_nat (length (tini math_util._gSineTable)) = 5120) by (rewrite E; vm_compute; reflexivity).
        destruct (cells4 _ 0 (Z.to_nat i) S4 ltac:(lia)) as (d & En & Hin). pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C1. rewrite N1 in En. injection En as <-.
        destruct (cells4 _ 0 (1024 + Z.to_nat i)%nat S4 ltac:(lia)) as (d & En & Hin2). pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin2) as C2. rewrite N2 in En. injection En as <-.
        assert (D1 : Mem.load Mfloat32 m b (4 * i) = Some (Vsingle f')) by (replace (4 * i) with (0 + 4 * Z.of_nat (Z.to_nat i)) by lia; exact C1).
        assert (D2 : Mem.load Mfloat32 m b (4096 + 4 * i) = Some (Vsingle g')) by (replace (4096 + 4 * i) with (0 + 4 * Z.of_nat (1024 + Z.to_nat i)) by lia; exact C2).
        rewrite K1 in D1. rewrite K2 in D2. injection D1 as ->. injection D2 as ->.
        apply orb_prop in F as [F | F]; [ left | right ]; exact (SurfTurn.far_big _ F).
  Qed.
End READ.
