(* ======================================================================= *)
(* SurfRel.v -- what one step of the terrain walk does to the surface lists, *)
(* as a relation that composes (SurfMore.SM carries it).                     *)
(*   SEP   SurfWhich.sep1 at the real pool: a node of a dynamic list is on   *)
(*         no other list                                                     *)
(*   GEO   where a loaded triangle may lie: near a box, or near a lid and level *)
(*   WR    a surface on a list afterwards was on it with the same 48 bytes,  *)
(*         or is a triangle of GEO, on a dynamic list of its class and of a  *)
(*         cell it spans                                                     *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfAdd SurfXf SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidSurf SurfWhich SurfFull SurfPut SurfAdds.
From SM64.Proofs.WMotRRequiresA Require WpKit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition GEO (t : vx) : Prop := exists x y z c, nears c t /\ c 3 = 1 /\ c 2 = z
  /\ (In (x, y, z) OW.box_xyz /\ c 0 = x /\ y - 64 <= c 1 <= y + 240
      \/ In (x, y, z) OW.cannon_lid_xyz /\ x <= c 0 <= x + 200 /\ -20000 <= c 1 <= 20000 /\ ty1 t = ty2 t /\ ty2 t = ty3 t).
Definition SEP (ge : genv) (m : mem) : Prop := forall bnp bdp P no, Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp ->
  Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> sep1 ge P no bdp m.
Definition slot (P : block) (so : ptrofs) (i : Z) : val := Vptr P (Ptrofs.repr (Ptrofs.unsigned so + 48 * i)).
Definition fresh (P : block) (so : ptrofs) (m : mem) (z : Z) (s : val) : Prop := exists i t cx cz, 0 <= i < 2300 /\ s = slot P so i
  /\ tri P so m i t (fl8 (twfl t)) /\ spans t cx cz /\ z = 8 * (48 * cz + 3 * cx + tcls t) /\ GEO t
  /\ exists b o, Mem.load Mint32 m P (Ptrofs.unsigned so + 48 * i + 44) = Some (Vptr b o).
Definition WR (ge : genv) (m m' : mem) : Prop := forall bnp bsp bdp P no so, OW.pool_lay no so ->
  Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp -> Genv.find_symbol ge SL._sSurfacePool = Some bsp ->
  Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bsp 0 = Some (Vptr P so) ->
  Mem.load Mint32 m' bnp 0 = Some (Vptr P no) /\ Mem.load Mint32 m' bsp 0 = Some (Vptr P so)
  /\ forall id bp z s, phead ge id bp -> onl P no m' bp z s ->
     (onl P no m bp z s /\ forall i, 0 <= i < 2300 -> s = slot P so i -> same_slot P so m m' i) \/ (bp = bdp /\ fresh P so m' z s).

Lemma slot_inj : forall P no so i j, OW.pool_lay no so -> 0 <= i < 2300 -> 0 <= j < 2300 -> slot P so i = slot P so j -> i = j.
Proof.
  intros P no so i j LY Hi Hj E. pose proof (lay no so LY) as Hl. unfold slot in E.
  apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E. cbv beta iota in E.
  rewrite !Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.
Lemma tri_slot : forall P no so m m' i t f, OW.pool_lay no so -> 0 <= i < 2300 -> same_slot P so m m' i -> tri P so m i t f -> tri P so m' i t f.
Proof.
  intros P no so m m' i t f LY Hi K T. pose proof (lay no so LY) as Hl. apply (tri_same P so m m' i t f); [ | exact T ]. intros ch d D0 D1.
  pose proof (size_chunk_pos ch) as Hc. pose proof (K ch d ltac:(lia) ltac:(lia)) as E. cbn [Mem.loadv] in E.
  rewrite Ptrofs.add_unsigned in E. rewrite !(Ptrofs.unsigned_repr) in E by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia).
  exact E.
Qed.
Lemma ob_slot : forall P no so m m' i, OW.pool_lay no so -> 0 <= i < 2300 -> same_slot P so m m' i ->
  Mem.load Mint32 m' P (Ptrofs.unsigned so + 48 * i + 44) = Mem.load Mint32 m P (Ptrofs.unsigned so + 48 * i + 44).
Proof.
  intros P no so m m' i LY Hi K. pose proof (lay no so LY) as Hl. pose proof (K Mint32 44 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as E. cbn [Mem.loadv] in E.
  rewrite Ptrofs.add_unsigned in E. rewrite !(Ptrofs.unsigned_repr) in E by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia).
  exact E.
Qed.
Lemma wr_t : forall ge a b c, WR ge a b -> WR ge b c -> WR ge a c.
Proof.
  intros ge a b c A B bnp bsp bdp P no so LY S1 S2 S3 L1 L2. destruct (A _ _ _ _ _ _ LY S1 S2 S3 L1 L2) as (M1 & M2 & A').
  destruct (B _ _ _ _ _ _ LY S1 S2 S3 M1 M2) as (N1 & N2 & B'). split; [ exact N1 | split; [ exact N2 | ] ]. intros id bp z s Hp O.
  destruct (B' id bp z s Hp O) as [(O1 & K) | N]; [ | right; exact N ].
  destruct (A' id bp z _ Hp O1) as [(O0 & K0) | (E & j & t & cx & cz & Hj & Ej & T & R1 & R2 & R3 & bo & oo & R4)].
  - left. split; [ exact O0 | ]. intros i Hi Ei ch d D0 D1. rewrite (K i Hi Ei ch d D0 D1). exact (K0 i Hi Ei ch d D0 D1).
  - right. split; [ exact E | ]. exists j, t, cx, cz.
    split; [ exact Hj | split; [ exact Ej | split; [ exact (tri_slot P no so b c j t _ LY Hj (K j Hj Ej) T) | split; [ exact R1 | split; [ exact R2 | split; [ exact R3 | ] ] ] ] ] ].
    exists bo, oo. rewrite (ob_slot P no so b c j LY Hj (K j Hj Ej)). exact R4.
Qed.
Lemma wr_r : forall ge m, WR ge m m.
Proof. intros ge m bnp bsp bdp P no so LY S1 S2 S3 L1 L2. split; [ exact L1 | split; [ exact L2 | ] ]. intros id bp z s Hp O. left. split; [ exact O | intros i _ _ ch d _ _; reflexivity ]. Qed.

(* one step of the loader, or a step that stores nowhere it looks *)
Section ONE.
Variable ge : genv.
Variables (P : block) (no so : ptrofs).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Variables (X : reg) (m m' : mem) (n n' a a' a1 : Z) (obj : val) (c : Z -> Z).
Hypothesis AX : apart ge P X.
Hypothesis Rn : 0 <= lo <= n /\ n' <= 7000.
Hypothesis Ra : 0 <= a /\ a' <= 2300 /\ a1 <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c.
Lemma old_slot : forall i, 0 <= i < a -> same_slot P so m m' i.
Proof.
  intros i Hi ch d D0 D1. pose proof (lay no so LY) as Hl. pose proof (size_chunk_pos ch) as Hc.
  pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
  cbn [Mem.loadv]. rewrite Ptrofs.add_unsigned.
  rewrite !(Ptrofs.unsigned_repr) by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia).
  apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
  intros y Hy [[(E & _) | [(E & _) | [(_ & Q) | [(j & Hj & (_ & Q)) | [(_ & Q) | (E & _)]]]]] | F];
    [ exact (Gl _ _ Sna (eq_sym E)) | exact (Gl _ _ Ssa (eq_sym E)) | lia | lia | lia | exact (Gl _ _ Sdp (eq_sym E)) | exact (proj1 (AX _ _ F) eq_refl) ].
Qed.
Lemma wr_adds : forall Tv, adds ge P no so bdp Tv m m' a a1 -> (forall t, Tv t -> GEO t) ->
  (forall i, a <= i < a1 -> exists b o, Mem.load Mint32 m' P (Ptrofs.unsigned so + 48 * i + 44) = Some (Vptr b o)) -> SEP ge m' /\ WR ge m m'.
Proof.
  intros Tv [Sp On] HT HO. pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as L'.
  pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. split.
  - intros b1 b2 P1 no1 S1 S2 L1. rewrite Snp in S1. injection S1 as <-. rewrite Sdp in S2. injection S2 as <-.
    rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L') in L1. injection L1 as <- <-. exact Sp.
  - intros b1 b3 b2 P1 no1 so1 _ S1 S3 S2 L1 L3. rewrite Snp in S1. injection S1 as <-. rewrite Sdp in S2. injection S2 as <-. rewrite Ssp in S3. injection S3 as <-.
    rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) in L1. injection L1 as <- <-. rewrite (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) in L3. injection L3 as <-.
    split; [ exact (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L') | split; [ exact (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L') | ] ]. intros id bp z s Hp O.
    destruct (On id bp z s Hp O) as [O0 | (E & i & t & cx & cz & Hi & Es & T & Sn & Ez & Ht)].
    + left. split; [ exact O0 | ]. intros i Hi Ei. apply old_slot. destruct O0 as (hd & ns & ss & Lh & K & I).
      destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ _ _ Hp Lh) as (ns1 & ss1 & K1 & _ & J). destruct (nl_det _ _ _ _ _ _ K1 _ _ K) as (-> & ->).
      destruct (J s I) as (j & Hj & Ej). rewrite Ej in Ei. pose proof (slot_inj P no so j i LY ltac:(lia) Hi Ei) as <-. exact Hj.
    + right. split; [ exact E | ]. exists i, t, cx, cz. split; [ lia | split; [ exact Es | split; [ exact T | split; [ exact Sn | split; [ exact Ez | split; [ exact (HT t Ht) | exact (HO i Hi) ] ] ] ] ] ].
Qed.
End ONE.
