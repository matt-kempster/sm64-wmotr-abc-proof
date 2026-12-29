(* ======================================================================= *)
(* MarioSplice.v -- two facts for MarioCopyOw.v:                            *)
(*   y_ok      a budget_ok state's y is in the bounds of the slot table's   *)
(*             row 4 (ObjWorld.my_chk)                                      *)
(*   splice    a memory with some bytes of one block taken from another:    *)
(*             no permission is asked (Mem.mkmem), so the ghost of Mario's  *)
(*             script cells needs none                                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Memory Maps.
From Flocq Require Import Binary.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfXf BhvStep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Set Default Timeout 120.
Definition Yok (f : float32) : Prop := is_finite 24 128 f = true /\ Float32.cmp Cle f OW.MY_HI = true /\ Float32.cmp Cle OW.MY_LO f = true.

(* ---- 1. his state's y is in the slot table's bounds ---- *)
Local Transparent Float32.cmp Float32.compare.
Lemma real_cle : forall x y, is_finite 24 128 x = true -> is_finite 24 128 y = true -> (B2R 24 128 x <= B2R 24 128 y)%R -> Float32.cmp Cle x y = true.
Proof.
  intros x y Fx Fy H. unfold Float32.cmp, Float32.compare. rewrite Bcompare_correct by assumption.
  destruct (Raux.Rcompare_spec (B2R 24 128 x) (B2R 24 128 y)) as [L | L | L]; cbn; try reflexivity. exfalso. lra.
Qed.
Lemma y_ok : forall c, budget_ok c -> Yok (c_posy c).
Proof.
  intros c Hc. pose proof (budget_ok_y c Hc) as Hi. destruct Hc as ((F & _ & _ & Lo & _) & _). unfold PHI_YMAX, PHI_K, PHI_A in Hi.
  destruct OW.my_bounds_real as (Hh & Fh & Hl & Fl). split; [ exact F | split; apply real_cle; try assumption ].
  - rewrite Hh. lra.
  - rewrite Hl. exact Lo.
Qed.

(* ---- 2. splice: m, but the n bytes of block b from z on are g's ---- *)
Program Definition splice (m g : mem) (b : block) (z : Z) (n : nat) : mem :=
  Mem.mkmem (PMap.set b (Mem.setN (Mem.getN n z ((Mem.mem_contents g) !! b)) z ((Mem.mem_contents m) !! b)) (Mem.mem_contents m))
    (Mem.mem_access m) (Mem.nextblock m) _ _ _.
Next Obligation. exact (Mem.access_max m b0 ofs). Qed.
Next Obligation. exact (Mem.nextblock_noaccess m b0 ofs k H). Qed.
Next Obligation.
  rewrite PMap.gsspec. destruct (peq b0 b) as [-> | N]; [ rewrite Mem.setN_default | ]; exact (Mem.contents_default m _).
Qed.
Lemma getN_pt : forall n z c1 c2, Mem.getN n z c1 = Mem.getN n z c2 -> forall q, z <= q < z + Z.of_nat n -> ZMap.get q c1 = ZMap.get q c2.
Proof.
  induction n as [| n IH]; intros z c1 c2 H q Hq; [ lia | ]. cbn [Mem.getN] in H. injection H as H0 H1.
  destruct (Z.eq_dec q z) as [-> | N]; [ exact H0 | exact (IH (z + 1) c1 c2 H1 q ltac:(lia)) ].
Qed.
Section SPL.
Variables (m g : mem) (b : block) (z : Z) (n : nat).
Notation x := (splice m g b z n).
Lemma spl_in : forall q, z <= q < z + Z.of_nat n -> ZMap.get q ((Mem.mem_contents x) !! b) = ZMap.get q ((Mem.mem_contents g) !! b).
Proof.
  intros q Hq. cbn [splice Mem.mem_contents]. rewrite PMap.gss. apply (getN_pt n z); [ | exact Hq ].
  pose proof (Mem.getN_setN_same (Mem.getN n z ((Mem.mem_contents g) !! b)) z ((Mem.mem_contents m) !! b)) as X. rewrite Mem.getN_length in X. exact X.
Qed.
Lemma spl_fr : SurfXf.fr (fun b1 q => b1 = b /\ z <= q < z + Z.of_nat n) m x.
Proof.
  split; [ apply Ple_refl | ]. constructor.
  - apply Ple_refl.
  - intros b1 q k p _ _. reflexivity.
  - intros b1 q (_ & N) _. cbn [splice Mem.mem_contents]. rewrite PMap.gsspec. destruct (peq b1 b) as [-> | Ne]; [ | reflexivity ].
    apply Mem.setN_outside. rewrite Mem.getN_length. destruct (Z_lt_dec q z) as [L | L]; [ left; exact L | right ]. destruct (Z_lt_dec q (z + Z.of_nat n)); [ | lia ]. exfalso. apply N. split; [ reflexivity | lia ].
Qed.
Lemma spl_ld : forall ch q v, z <= q -> q + size_chunk ch <= z + Z.of_nat n -> Mem.load ch g b q = Some v -> (exists w, Mem.load ch m b q = Some w) -> Mem.load ch x b q = Some v.
Proof.
  intros ch q v Q0 Q1 L (w & Lw). assert (Va : Mem.valid_access x ch b q Readable) by exact (Mem.load_valid_access _ _ _ _ _ Lw).
  destruct (Mem.valid_access_load _ _ _ _ Va) as (v1 & L1). rewrite L1. f_equal. rewrite (Mem.load_result _ _ _ _ _ L1), (Mem.load_result _ _ _ _ _ L). f_equal.
  apply Mem.getN_exten. intros i Hi. apply spl_in. rewrite <- size_chunk_conv in Hi. lia.
Qed.
End SPL.
Lemma of_words : forall m m' b z, Mem.load Mint32 m' b z = Mem.load Mint32 m b z -> forall g, (forall k p, forall i, z <= i < z + 4 -> Mem.perm m b i k p <-> Mem.perm g b i k p) ->
  forall v, Mem.load Mint32 g b z = Some v -> exists w, Mem.load Mint32 m' b z = Some w.
Proof.
  intros m m' b z E g Pm v L. rewrite E. apply Mem.valid_access_load. destruct (Mem.load_valid_access _ _ _ _ _ L) as (Hr & Al).
  split; [ | exact Al ]. intros i Hi. apply Pm; [ exact Hi | exact (Hr i Hi) ].
Qed.


(* the bytes of a word that loads as a number or an allowed pointer *)
Lemma dv_bytes : forall P a b c d v, decode_val Mint32 [a; b; c; d] = v -> v <> Vundef -> BhvStep.pvok P v -> forall mv, In mv [a; b; c; d] -> BhvStep.pmvok P mv.
Proof.
  intros P a b c d v E N O mv I. destruct mv as [ | y | w q n ]; [ exact Logic.I | exact Logic.I | ]. destruct w as [ | | | | | b0 i0 ]; try exact Logic.I. cbn [BhvStep.pmvok].
  assert (Pb : proj_bytes [a; b; c; d] = None).
  { cbn [In] in I. destruct a, b, c, d; try reflexivity. repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I. }
  unfold decode_val in E. rewrite Pb in E. change Archi.ptr64 with false in E. cbv iota in E.
  unfold proj_value in E. destruct a as [ | y | w q1 n1 ]; try (exfalso; apply N; symmetry; exact E).
  destruct (check_value (size_quantity_nat Q32) w Q32 (Fragment w q1 n1 :: [b; c; d])) eqn:C; [ | exfalso; apply N; symmetry; exact E ].
  assert (A : forall k l, check_value k w Q32 l = true -> forall x, In x l -> exists n0, x = Fragment w Q32 n0).
  { clear. induction k as [| k IH]; intros [| x l] C z J; try discriminate C; [ destruct J | ]. cbn [check_value] in C. destruct x as [ | | w1 q1 n1 ]; try discriminate C.
    apply andb_prop in C as [C C3]. apply andb_prop in C as [C C2]. apply andb_prop in C as [C1 Cq].
    destruct (Val.eq w w1) as [<- | ]; [ | discriminate C1 ]. destruct (quantity_eq Q32 q1) as [<- | ]; [ | discriminate Cq ].
    destruct J as [<- | J]; [ eexists; reflexivity | exact (IH l C3 z J) ]. }
  destruct (A _ _ C _ I) as (n0 & Ew). injection Ew as Ew _ _. subst w. rewrite <- E in O. exact O.
Qed.
Lemma word_bytes : forall P m b z v, Mem.load Mint32 m b z = Some v -> v <> Vundef -> BhvStep.pvok P v ->
  forall q, z <= q < z + 4 -> BhvStep.pmvok P (ZMap.get q ((Mem.mem_contents m) !! b)).
Proof.
  intros P m b z v L N O q Hq. pose proof (Mem.load_result _ _ _ _ _ L) as E. symmetry in E. change (size_chunk_nat Mint32) with 4%nat in E. cbn [Mem.getN] in E.
  apply (dv_bytes P _ _ _ _ _ E N O). assert (D : q = z \/ q = z + 1 \/ q = z + 1 + 1 \/ q = z + 1 + 1 + 1) by lia. cbn [In].
  destruct D as [-> | [-> | [-> | ->]]]; tauto.
Qed.
(* the splice against what it is spliced into, both ways *)
Lemma spl_nv : forall P m g b z n, (forall q, z <= q < z + Z.of_nat n -> BhvStep.pmvok P (ZMap.get q ((Mem.mem_contents g) !! b))) ->
  BhvStep.nvB P m (splice m g b z n).
Proof.
  intros P m g b z n H. split; [ intros b0 q k p _; apply iff_refl | ]. intros b0 q _ Pr Ne.
  destruct (eq_block b0 b) as [-> | Nb]; [ destruct (Z_le_dec z q); [ destruct (Z_lt_dec q (z + Z.of_nat n)) | ] | ].
  - rewrite (spl_in m g b z n q) by lia. apply H. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_outside. rewrite Mem.getN_length. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_outside. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gso by exact Nb. reflexivity.
Qed.
Lemma spl_nv' : forall P m g b z n, (forall q, z <= q < z + Z.of_nat n -> BhvStep.pmvok P (ZMap.get q ((Mem.mem_contents m) !! b))) ->
  BhvStep.nvB P (splice m g b z n) m.
Proof.
  intros P m g b z n H. split; [ intros b0 q k p _; apply iff_refl | ]. intros b0 q _ Pr Ne.
  destruct (eq_block b0 b) as [-> | Nb]; [ destruct (Z_le_dec z q); [ destruct (Z_lt_dec q (z + Z.of_nat n)) | ] | ].
  - apply H. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gss. symmetry. apply Mem.setN_outside. rewrite Mem.getN_length. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gss. symmetry. apply Mem.setN_outside. lia.
  - exfalso. apply Ne. cbn [splice Mem.mem_contents]. rewrite PMap.gso by exact Nb. reflexivity.
Qed.
