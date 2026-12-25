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
  Definition sb1 (f : float32) : bool :=
    match f with
    | Binary.B754_zero _ _ _ => true
    | Binary.B754_finite _ _ _ x e _ => (e <=? 0) && (Zpos x <=? 2 ^ (- e))
    | _ => false
    end.
  Lemma sb1_fb : forall f, sb1 f = true -> SurfFloat.fb 1 f.
  Proof.
    intros f H. destruct f as [s | s | s pl H0 | s x e H0]; try discriminate H.
    - split; [ reflexivity | ]. cbn. rewrite Rabs_R0. lra.
    - apply andb_prop in H as [He Hx]. apply Z.leb_le in He, Hx.
      split; [ reflexivity | ]. cbn [Binary.B2R]. rewrite <- Float_prop.F2R_Zabs.
      unfold Defs.F2R. cbn [Defs.Fnum Defs.Fexp]. rewrite Zaux.abs_cond_Zopp. cbn [Z.abs].
      replace e with (- (- e)) at 1 by lia. rewrite Raux.bpow_opp.
      rewrite <- (Raux.IZR_Zpower Zaux.radix2 (- e)) by lia.
      assert (P : (0 < IZR (2 ^ (- e)))%R) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
      change (Zaux.radix_val Zaux.radix2) with 2.
      apply (Rmult_le_reg_r (IZR (2 ^ (- e)))); [ exact P | ].
      rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r, Rmult_1_l. apply IZR_le. exact Hx.
  Qed.
  Lemma sine_cells : forallb (fun d => match d with Init_float32 f => sb1 f | _ => false end)
    (gvar_init math_util.v_gSineTable) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma read_sine : SurfXf.sine_ok ge m.
  Proof.
    intros b Hs. destruct (tini_in math_util._gSineTable _ ltac:(unfold tini_tab; do 10 right; left; reflexivity)) as (Ht & E).
    pose proof sine_cells as SC. rewrite <- E in SC.
    assert (S4 : forallb (fun d => Z.eqb (init_data_size d) 4) (tini math_util._gSineTable) = true)
      by (rewrite E; vm_compute; reflexivity).
    split.
    - destruct (cells4 _ 0 0%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
      pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C.
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d; try discriminate D. cbn in C.
      apply Mem.load_valid_access in C.
      exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ C (perm_any_N _))).
    - intros z v L. destruct (tabs_load4 ge m _ b Mfloat32 z v T Ht Hs S4 eq_refl L) as (n & d & _ & En & C).
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d as [ | | | | f | | | ]; try discriminate D. cbn in C. rewrite L in C. injection C as ->.
      exists f. split; [ reflexivity | exact (sb1_fb f D) ].
  Qed.
End READ.
