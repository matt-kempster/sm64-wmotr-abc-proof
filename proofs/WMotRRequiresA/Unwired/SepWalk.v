(* ======================================================================= *)
(* SepWalk.v -- two facts of the terrain walk, from LoadAdds.               *)
(*   sep_empty  SurfWhich.sep1 when the dynamic lists hold nothing: no       *)
(*              handed-out node is dynamic (lst's own two clauses with       *)
(*              lo = n, which is what SurfStage.clear_lst gives)             *)
(*              (through a load: LoadAdds.load_adds, SurfPut.ad_sep; when   *)
(*              nothing is loaded, SurfAdds.quiet_adds on SurfLocm.Sq)       *)
(*   high_miss  a triangle near c passes by every point more than            *)
(*              6 + 224 c3 above c: the height test alone (the wing cap box   *)
(*              at y 1960 and points with y >= 2500, whatever its angles).    *)
(*              The entry's point is at y 2669 (WMotREntry.entry_y_val)       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SurfWhich SurfFull SurfPut SurfAdds LoadAdds.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallOff.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Lemma sep_empty : forall ge P no so bdp m n a, phead ge SL._gDynamicSurfacePartition bdp -> part_ok ge P no so m n a -> dyn_lo P no bdp m n -> sep1 ge P no bdp m.
Proof.
  intros ge P no so bdp m n a Hd PO DL id bp z hd ns ss id' bp' z' hd' ns' ss' y _ _ _ Hp' -> L' K' _ I'. exfalso.
  destruct (PO _ _ _ _ Hp' L') as (n1 & s1 & A & B & _). destruct (nl_det _ _ _ _ _ _ A _ _ K') as (-> & ->).
  pose proof (B y I'). pose proof (DL _ _ _ _ L' K' y I'). lia.
Qed.

(* the height test alone, for a triangle near c *)
Lemma high_miss : forall P so m i t b c y x z r, 0 <= i < OW.SP_CAP -> 0 <= Ptrofs.unsigned so /\ Ptrofs.unsigned so + 110400 <= 4294967295 ->
  tri P so m i t (fl8 b) -> nears c t -> -20000 <= c 1 <= 20000 -> 1 <= c 3 <= 2 ->
  F32 y = true -> (IZR (c 1 + 6 + 224 * c 3)%Z < R2 y)%R -> WallOff.smiss m (Vptr P (Ptrofs.repr (Ptrofs.unsigned so + 48 * i))) x y z r.
Proof.
  intros P so m i t b c y x z r Hi Hs T N C1 C3 Fy Hy. unfold OW.SP_CAP in Hi.
  assert (EU : Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned so + 48 * i)) = Ptrofs.unsigned so + 48 * i) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  revert EU. generalize (Ptrofs.repr (Ptrofs.unsigned so + 48 * i)) as p. intros p EU b0 o E. inversion E; subst b0 o. clear E. rewrite EU.
  split; [ change Ptrofs.max_unsigned with 4294967295; lia | ].
  destruct T as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 _ (l & h & Q1 & Q2 & Ql & Qh & Q3) Q4 (oo & Q5)]. unfold wd in *.
  unfold WallOff.rd_wf. rewrite !CM.load_eq. rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, Q1, Q2, Q4, Q5. unfold fl8.
  eexists. split; [ reflexivity | ]. unfold WallOff.rej. cbn [WallOff.w_hi WallOff.w_lo].
  assert (Hh : -20000 - 460 <= h + 5 <= c 1 + 6 + 224 * c 3) by (unfold nears, near in N; lia).
  assert (K : Float32.cmp Cgt y (WallOff.f32i (Int.repr (h + 5))) = true).
  { destruct (of_int_val (Int.repr (h + 5))) as (Rf & Ff).
    { rewrite Int.signed_repr by (cbn; lia). rewrite <- abs_IZR. apply IZR_le. lia. }
    rewrite Int.signed_repr in Rf by (cbn; lia). unfold WallOff.f32i. apply (WMotRWorld.PoleContact.cmp_gt_true _ _ Fy Ff). refine (eq_rect_r (fun q => (q < R2 y)%R) _ Rf).
    eapply Rle_lt_trans; [ | exact Hy ]. apply IZR_le. lia. }
  rewrite K, orb_true_r. reflexivity.
Qed.
