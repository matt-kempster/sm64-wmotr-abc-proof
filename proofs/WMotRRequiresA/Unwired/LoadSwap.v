(* LoadSwap.v -- a load's facts (lst, grew, adds) read at two other memories that agree with its own on the pools and the loader's  *)
(* globals.  The frame between the two is a premise: agreement on loads does not give it (LidLoop.sw_fr does).                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList SurfLists SurfLeaves SurfAdd SurfXf SurfRead SurfObj SurfFull SurfWhich SurfPut.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadTy.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module SL := surface_load.

Section S.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Variable lo : Z.
Notation S0 := (Ptrofs.unsigned so).
Notation lstP := (lst ge P no so bnp bsp bna bsa bdp lo).

Definition AG (m m' : mem) : Prop := (forall g b ch z, In g ldr -> Genv.find_symbol ge g = Some b -> Mem.load ch m' b z = Mem.load ch m b z)
  /\ (forall ch z, Mem.load ch m' P z = Mem.load ch m P z).
Definition VA (m : mem) : Prop := Mem.valid_block m P /\ forall id bp, phead ge id bp -> Mem.valid_block m bp.

Section ONE.
Variables m m' : mem.
Hypothesis A : AG m m'.
Lemma ag_ph : forall id bp z, phead ge id bp -> Mem.load Mint32 m' bp z = Mem.load Mint32 m bp z.
Proof using A. intros id bp z (I & S). exact (proj1 A id bp _ z (ldr_part id I) S). Qed.
Lemma ag_nl : forall hd ns ss, nl P no m hd ns ss -> nl P no m' hd ns ss.
Proof using A. intros hd ns ss K. apply (nl_ext P no m m' hd ns ss K). intros y I. split; apply (proj2 A). Qed.
Lemma ag_lst : forall n a, VA m' -> lstP m n a -> lstP m' n a.
Proof using A Snp Ssp Sna Ssa Sdp.
  intros n a (V1 & V2) [L1 L2 L3 L4 L5 L6 L7 L8]. destruct A as (Kg & _).
  constructor; try assumption.
  - rewrite (Kg SL._sSurfaceNodePool _ _ _ ltac:(unfold ldr; cbn [app In]; tauto) Snp). exact L1.
  - rewrite (Kg SL._sSurfacePool _ _ _ ltac:(unfold ldr; cbn [app In]; tauto) Ssp). exact L2.
  - rewrite (Kg SL._gSurfaceNodesAllocated _ _ _ ltac:(unfold ldr; cbn [app In]; tauto) Sna). exact L3.
  - rewrite (Kg SL._gSurfacesAllocated _ _ _ ltac:(unfold ldr; cbn [app In]; tauto) Ssa). exact L4.
  - intros id bp z hd Ph L. rewrite (ag_ph id bp z Ph) in L. destruct (L5 id bp z hd Ph L) as (ns & ss & K & B). exists ns, ss. exact (conj (ag_nl _ _ _ K) B).
  - assert (Ph : phead ge SL._gDynamicSurfacePartition bdp) by (split; [ cbn; tauto | exact Sdp ]).
    intros z hd ns ss L K. rewrite (ag_ph _ bdp z Ph) in L. destruct (L5 _ bdp z hd Ph L) as (ns1 & ss1 & K1 & _).
    destruct (nl_det _ _ _ _ _ _ (ag_nl _ _ _ K1) _ _ K) as (-> & ->). exact (L6 z hd ns1 ss1 L K1).
Qed.
End ONE.

(* the load ran from m to m1; g and h agree with them *)
Variables m m1 g h : mem.
Hypothesis A : AG m g.
Hypothesis A' : AG g m.
Hypothesis B : AG m1 h.
Hypothesis B' : AG h m1.
Hypothesis Vh : VA h.
Theorem ag_grew : forall X n n' a a' obj c, fr (fun b z => Fld P no so bna bsa bdp lo n n' a a' b z \/ X b z) g h ->
  grew ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' obj c -> grew ge P no so bnp bsp bna bsa bdp lo X g h n n' a a' obj c.
Proof using All.
  intros X n n' a a' obj c F [G1 G2 _ G4 G5 G6 G7]. constructor; try assumption.
  - intros id bp z hd' Ph L. rewrite (ag_ph m1 h B id bp z Ph) in L. destruct (G4 id bp z hd' Ph L) as (hd & ns & ss & ns' & ss' & L0 & K & K' & R).
    exists hd, ns, ss, ns', ss'. rewrite (ag_ph m g A id bp z Ph). exact (conj L0 (conj (ag_nl m g A _ _ _ K) (conj (ag_nl m1 h B _ _ _ K') R))).
  - exact (ag_lst m1 h B _ _ Vh G5).
  - intros i Hi. rewrite (proj2 B). exact (G6 i Hi).
  - intros i Hi. destruct (G7 i Hi) as (x1 & x2 & x3 & z1 & z2 & z3 & Q). exists x1, x2, x3, z1, z2, z3. rewrite !(proj2 B).
    destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & ny & Q13 & Q14). repeat (split; [ assumption | ]). exists ny. exact (conj Q13 Q14).
Qed.
Lemma ag_onl : forall u u', AG u u' -> AG u' u -> forall id bp z s, phead ge id bp -> onl P no u bp z s -> onl P no u' bp z s.
Proof using Type.
  intros u u' C C' id bp z s Ph (hd & ns & ss & L & K & I). exists hd, ns, ss. rewrite (ag_ph u u' C id bp z Ph). exact (conj L (conj (ag_nl u u' C _ _ _ K) I)).
Qed.
Theorem ag_adds : forall Tv a a', LoadTy.addsT ge P no so bdp Tv m m1 a a' -> LoadTy.addsT ge P no so bdp Tv g h a a'.
Proof using All.
  intros Tv a a' ([S O] & T). split; [ constructor | intros i Hi; rewrite (proj2 B); exact (T i Hi) ].
  - intros id bp z hd ns ss id' bp' z' hd' ns' ss' y Ph L K Ph' E L' K' I I'. rewrite (ag_ph m1 h B id bp z Ph) in L. rewrite (ag_ph m1 h B id' bp' z' Ph') in L'.
    exact (S id bp z hd ns ss id' bp' z' hd' ns' ss' y Ph L (ag_nl h m1 B' _ _ _ K) Ph' E L' (ag_nl h m1 B' _ _ _ K') I I').
  - intros id bp z s Ph Q. destruct (O id bp z s Ph (ag_onl h m1 B' B id bp z s Ph Q)) as [Q1 | (E & i & t & cx & cz & Hi & Es & Tr & R)].
    + left. exact (ag_onl m g A A' id bp z s Ph Q1).
    + right. split; [ exact E | ]. exists i, t, cx, cz. split; [ exact Hi | split; [ exact Es | split; [ | exact R ] ] ].
      apply (tri_same P so m1 h); [ intros; apply (proj2 B) | exact Tr ].
Qed.
End S.
