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
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfXf.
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

