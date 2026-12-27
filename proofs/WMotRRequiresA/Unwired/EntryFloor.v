(* ======================================================================= *)
(* EntryFloor.v -- the floor under Mario's entry point (-67, -16) is at 1669 *)
(* or higher, for a search from y >= 1640 (BuddyGeo.etop; FloorTop.ff_low).  *)
(*   etop_same  a step that keeps the nodes and the surfaces keeps etop      *)
(*   floor_lo   find_floor there returns 1669 or more, and a floor          *)
(* A lid may be the floor: it is then over 1669.                            *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorComplete FloorBound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff StepCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FloorTop BuddyGeo.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).
Definition lo (y : float32) : Prop := Float32.cmp Cle (fi 1669) y = true.

(* ---- 1. floats ---- *)
Lemma cle_tr : forall a b g, F32 a = true -> F32 b = true -> Float32.cmp Cle a b = true -> Float32.cmp Cle b g = true -> Float32.cmp Cle a g = true.
Proof.
  intros a b g Fa Fb L C. destruct (F32 g) eqn:Fg.
  - apply (cmp_R Cle) in C; [ | assumption .. ]. apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle); [ assumption .. | ]. lra.
  - destruct g as [s | [|] | s pl e | s mm e Hb]; try discriminate Fg; destruct b; try discriminate Fb; try discriminate C; destruct a; try discriminate Fa; reflexivity.
Qed.
Lemma f1669 : F32 (fi 1669) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lo_up : forall y g, F32 y = true -> lo y -> Float32.cmp Cle y g = true -> lo g.
Proof. intros y g F L C. exact (cle_tr _ _ _ f1669 F L C). Qed.
(* he is over the floor he found *)
Lemma lo_over : forall y h, F32 y = true -> lo h -> Float32.cmp Cle y h = false -> lo y.
Proof.
  intros y h F L C. unfold lo in *. pose proof f1669 as Fs. destruct (F32 h) eqn:Fh.
  - apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle); [ assumption .. | ].
    destruct (Rle_or_lt (R2 y) (R2 h)) as [K | K]; [ | lra ]. apply (cmp_R Cle) in K; [ congruence | assumption .. ].
  - exfalso. destruct h as [s | [|] | s pl e | s mm e Hb]; try discriminate Fh; destruct y; try discriminate F; try discriminate C; vm_compute in L; discriminate L.
Qed.
Lemma cgt_cle : forall r f, Float32.cmp Cgt r f = true -> Float32.cmp Cle f r = true.
Proof. intros r f H. rewrite <- Float32.cmp_swap in H. cbn [swap_comparison] in H. rewrite Float32.cmp_le_lt_eq, H. reflexivity. Qed.

(* ---- 2. the clause at every y of his fall ---- *)
Definition y_ok (Y : int) : bool := negb (Float32.cmp Clt (Float32.sub (Float32.of_int Y) (Float32.add (fi 1669) (Float32.neg c78))) Float32.zero).
Lemma y_all : forallb (fun n => y_ok (Int.repr (1630 + Z.of_nat n))) (seq 0 (Z.to_nat 6600)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma y_in : forall Y, 1630 <= Int.signed Y < 8230 -> y_ok Y = true.
Proof.
  intros Y H. pose proof (proj1 (forallb_forall _ _) y_all (Z.to_nat (Int.signed Y - 1630)) ltac:(apply in_seq; lia)) as K. cbv beta in K.
  replace (1630 + Z.of_nat (Z.to_nat (Int.signed Y - 1630))) with (Int.signed Y) in K by lia. rewrite Int.repr_signed in K. exact K.
Qed.
Lemma pass_up : forall m s X Z Y0 Y, only X Z (fi 1669) m s -> pass m s X Y0 Z -> y_ok Y = true -> pass m s X Y Z.
Proof.
  intros m s X Z Y0 Y (O & _) (b & o & ty & fl & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & -> & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12
    & E1 & E2 & E3 & T & Fl & N & _) K.
  assert (H : plane_h X Z nx ny nz oo = fi 1669).
  { apply O. exists b, o, X, Z, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. repeat (split; [ first [ reflexivity | assumption ] | ]). reflexivity. }
  exists b, o, ty, fl, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. repeat (split; [ first [ reflexivity | assumption ] | ]).
  rewrite H. unfold y_ok in K. apply negb_true_iff in K. exact K.
Qed.
Lemma topl_up : forall X Z Y0 Y m hd, topl X Z (fi 1669) [Y0] m hd -> y_ok Y = true -> topl X Z (fi 1669) [Y] m hd.
Proof.
  intros X Z Y0 Y m hd T K. induction T as [bn on s Ls O Ps | bn on s nx Ls Ln O T IH].
  - apply tl_here with s; [ exact Ls | exact O | ]. intros Y' [<- | []]. exact (pass_up _ _ _ _ _ _ O (Ps Y0 (or_introl eq_refl)) K).
  - exact (tl_next _ _ _ _ _ _ _ _ _ Ls Ln O IH).
Qed.

(* ---- 3. what keeps it ---- *)
Section SAME.
Variables (m m' : mem) (Nd : val -> block -> ptrofs -> Prop).
Hypothesis Nh : forall b o, Nd (Vptr b o) b o.
Hypothesis Nn : forall b o nx b' o', Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx -> Nd nx b' o' -> Nd (Vptr b o) b' o'.
Lemma topl_same : forall X Z f Ys hd, topl X Z f Ys m hd ->
  (forall b o d, Nd hd b o -> d = SN_NEXT \/ d = SN_SURF -> Mem.load Mint32 m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr d)))) ->
  (forall b o ch d, on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    Mem.load ch m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load ch m b (u (Ptrofs.add o (Ptrofs.repr d)))) -> topl X Z f Ys m' hd.
Proof using Nh Nn.
  intros X Z f Ys hd T.
  assert (Ss : forall s, only X Z f m s -> (forall b o, s = Vptr b o -> forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
     Mem.load ch m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load ch m b (u (Ptrofs.add o (Ptrofs.repr d)))) -> exists P, same_s P m m' s).
  { intros s (_ & ty & L & _) H. destruct s as [| | | | | b o]; try discriminate L. exists b, o. split; [ reflexivity | ]. exact (H b o eq_refl). }
  induction T as [bn on s Ls O Ps | bn on s nx Ls Ln O T IH]; intros N S.
  - destruct (Ss s O (fun b o E ch d D1 D2 => S b o ch d (ol_here _ _ _ _ (eq_trans Ls (f_equal Some E))) D1 D2)) as (P & Sm).
    apply tl_here with s; [ cbn [Mem.loadv] in *; rewrite (N _ _ SN_SURF (Nh _ _) (or_intror eq_refl)); exact Ls | exact (only_keep _ _ _ _ _ _ _ Sm O) | intros Y I; exact (pass_keep _ _ _ _ _ _ _ Sm (Ps Y I)) ].
  - destruct (Ss s O (fun b o E ch d D1 D2 => S b o ch d (ol_here _ _ _ _ (eq_trans Ls (f_equal Some E))) D1 D2)) as (P & Sm).
    apply tl_next with s nx; [ cbn [Mem.loadv] in *; rewrite (N _ _ SN_SURF (Nh _ _) (or_intror eq_refl)); exact Ls
      | cbn [Mem.loadv] in *; rewrite (N _ _ SN_NEXT (Nh _ _) (or_introl eq_refl)); exact Ln | exact (only_keep _ _ _ _ _ _ _ Sm O) | ].
    apply IH; [ intros b o d Q; exact (N b o d (Nn _ _ _ _ _ Ln Q)) | intros b o ch d Q; exact (S b o ch d (ol_next _ _ _ _ _ Ln Q)) ].
Qed.
End SAME.
Theorem etop_same : forall (ge : genv) m m' (Nd : val -> block -> ptrofs -> Prop), (forall b o, Nd (Vptr b o) b o) ->
  (forall b o nx b' o', Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx -> Nd nx b' o' -> Nd (Vptr b o) b' o') ->
  (forall bp z, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp -> Mem.load Mint32 m' bp z = Mem.load Mint32 m bp z) ->
  (forall hd b o d, part_head ge m hd -> Nd hd b o -> d = SN_NEXT \/ d = SN_SURF ->
    Mem.load Mint32 m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr d)))) ->
  (forall hd b o ch d, part_head ge m hd -> on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    Mem.load ch m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load ch m b (u (Ptrofs.add o (Ptrofs.repr d)))) -> etop ge m -> etop ge m'.
Proof.
  intros ge m m' Nd Nh Nn Kp Kn Ks (bp & hd & S & L & T). exists bp, hd. split; [ exact S | split; [ rewrite (Kp bp _ S); exact L | ] ].
  assert (P : part_head ge m hd).
  { exists surface_collision._gStaticSurfacePartition, bp, (Ptrofs.repr (384 * 7 + 24 * 7)). split; [ left; reflexivity | split; [ exact S | exact L ] ]. }
  exact (topl_same m m' Nd Nh Nn _ _ _ _ hd T (fun b o d => Kn hd b o d P) (fun b o ch d => Ks hd b o ch d P)).
Qed.

(* ---- 4. the search ---- *)
Section FIND.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hffl : ffl_pinned ge.
Variables (bm : block) (m0 mm : mem) (bp : block).
Hypothesis WO : world ge bm m0.
Hypothesis Fr : fr (fun b _ => W ge bm b) m0 mm.
Lemma etop_fr : etop ge m0 -> etop ge mm.
Proof using WO Fr.
  intros (b & hd & S & L & T). assert (P : part_head ge m0 hd).
  { exists surface_collision._gStaticSurfacePartition, b, (Ptrofs.repr (384 * 7 + 24 * 7)). split; [ left; reflexivity | split; [ exact S | exact L ] ]. }
  destruct (w_pt _ _ _ WO surface_collision._gStaticSurfacePartition b (or_introl eq_refl) S) as (Vb & Nb).
  assert (K : forall ch b z, Mem.valid_block m0 b -> ~ W ge bm b -> Mem.load ch mm b z = Mem.load ch m0 b z).
  { intros ch b1 z V N. eapply Mem.load_unchanged_on_1; [ exact (proj2 Fr) | exact V | ]. intros i _. split; assumption. }
  exists b, hd. split; [ exact S | split; [ rewrite (K _ _ _ Vb Nb); exact L | ] ].
  exact (topl_off _ _ _ _ m0 mm (W ge bm) K hd T (w_ls _ _ _ WO _ P) (fun b1 o1 O => w_sf _ _ _ WO _ _ _ P O)).
Qed.
Hypothesis Np : ~ Mem.valid_block m0 bp.
Hypothesis Vp : Mem.valid_block mm bp.
Theorem floor_lo : forall y t m' vr, etop ge m0 -> btw 1640 8200 y = true ->
  eval_funcall function_entry2 ge mm (Internal surface_collision.f_find_floor) [Vsingle (fi (-67)); Vsingle y; Vsingle (fi (-16)); Vptr bp (Ptrofs.repr 0)] t m' vr ->
  exists h, vr = Vsingle h /\ lo h /\ exists b o, Mem.load Mint32 m' bp 0 = Some (Vptr b o).
Proof using All.
  intros y t m' vr T By H. apply etop_fr in T. destruct T as (b & hd & S & L & T).
  destruct (btw_v 1640 8200 y ltac:(lia) ltac:(lia) By) as (Fy & Y1 & Y2).
  destruct (ycast_val y Fy ltac:(apply Rabs_le; lra)) as (Y & Cy & Z1 & Z2).
  assert (RY : 1630 <= Int.signed Y < 8230) by (split; [ apply le_IZR | apply lt_IZR ]; lra).
  assert (Vv : forall b1, Mem.valid_block m0 b1 -> Mem.valid_block mm b1 /\ b1 <> bp) by (intros b1 V; split; [ exact (fr_valid _ _ _ _ Fr V) | intros ->; exact (Np V) ]).
  assert (T' : ctop (Int.repr (-67)) (Int.repr (-16)) (fi 1669) [Y] (384 * 7 + 24 * 7) ge mm)
    by (exists b, hd; exact (conj S (conj L (topl_up _ _ _ _ _ _ T (y_in Y RY))))).
  destruct (ff_low ge HC Hffl mm (Vsingle (fi (-67))) (Vsingle y) (Vsingle (fi (-16))) bp (Ptrofs.repr 0) t m' vr (Int.repr (-67)) Y (Int.repr (-16)) (fi 1669) [Y] 7 7) with (19 := H) as (r & -> & Ov & b1 & o1 & Lb);
    [ vm_compute; reflexivity | exact Cy | vm_compute; reflexivity | vm_compute; split; reflexivity | vm_compute; split; reflexivity | left; reflexivity
    | vm_compute; reflexivity | vm_compute; reflexivity | lia | lia | exact Vp
    | intros id b1 I S1; apply Vv; apply (w_st _ _ _ WO); exists id; auto | exact T'
    | intros b1 S1; apply Vv; exact (proj1 (w_pt _ _ _ WO _ _ (or_introl eq_refl) S1)) | | | | vm_compute; reflexivity | ].
  - intros h P. apply floor_head_part in P. refine (tr_wf0 _ _ _ _ Fr (fun b1 => b1 = bp) h _ (w_ls _ _ _ WO _ (tr_ph _ _ _ _ WO Fr _ P))). intros b1 V _. exact (proj2 (Vv b1 V)).
  - intros b1 S1. apply Vv. exact (proj1 (w_pt _ _ _ WO _ _ (or_intror (or_introl eq_refl)) S1)).
  - intros h b1 o1 P O. apply floor_head_part in P. apply Vv. exact (proj1 (w_sf _ _ _ WO _ _ _ (tr_ph _ _ _ _ WO Fr _ P) (tr_ol _ _ _ _ WO Fr _ _ P O))).
  - exists r. split; [ reflexivity | split; [ | exists b1, o1; exact Lb ] ]. destruct Ov as [-> | (G & _)]; [ vm_compute; reflexivity | exact (cgt_cle _ _ G) ].
Qed.
End FIND.
