(* ===================================================================== *)
(* SurfLeaves (GOAL 2): what the leaves of the object surface loader do, *)
(* from the generated bodies of surface_load.c (2026-12-25).              *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
Import ListNotations.
Local Open Scope Z_scope.


Section LEAF.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

(* the symbol g names the function f *)
Definition is_fn (g : ident) (f : function) : Prop := forall b fd,
  Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.

(* the pools' block P, the node pool at no, the surface pool at so *)
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.

Lemma lay : 0 <= N0 /\ N0 + 56000 <= S0 /\ S0 + 110400 <= 4294967295.
Proof.
  destruct LY as (A & B). pose proof (Ptrofs.unsigned_range no).
  change (N0 + 56000 <= S0) in A. change (S0 + 110400 <= 4294967295) in B. lia.
Qed.

(* alloc_surface_node: the counter up by one, slot n's next NULL *)
Theorem alloc_node_run : forall m t m' vr n, 0 <= n < OW.NP_CAP ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface_node) [] t m' vr ->
  vr = Vptr P (Ptrofs.repr (N0 + 8 * n))
  /\ exists m1, Mem.store Mint32 m bna 0 (Vint (Int.add (Int.repr n) (Int.repr 1))) = Some m1
       /\ Mem.store Mint32 m1 P (N0 + 8 * n) (Vint Int.zero) = Some m'.
Proof.
  intros m t m' vr n Hn L1 L2 H. pose proof lay as Hl. unfold OW.NP_CAP in Hn.
  fstart SL.f_alloc_surface_node.
  repeat auto1. sto m1 S1. repeat auto1. sto m2 S2. repeat auto1. unfold Post; evs.
  assert (E : padd no (8 * Int.signed (Int.repr n)) = Ptrofs.repr (N0 + 8 * n)) by (unfold padd; f_equal; ofsg; reflexivity).
  rewrite E. split; [ reflexivity | ]. exists m1. split; [ exact S1 | ]. rewrite Z.add_0_r in S2. exact S2.
Qed.

(* alloc_surface: the counter up by one, slot a cleared (type, force,
   flags, room, object) *)
Definition in_srf (a : Z) : wr := fun ch b z v => b = P /\ S0 + 48 * a <= z /\ z + size_chunk ch <= S0 + 48 * a + 48.
Theorem alloc_surface_run : forall m t m' vr a, 0 <= a < OW.SP_CAP ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface) [] t m' vr ->
  vr = Vptr P (Ptrofs.repr (S0 + 48 * a))
  /\ exists m1, Mem.store Mint32 m bsa 0 (Vint (Int.add (Int.repr a) (Int.repr 1))) = Some m1
       /\ chain (in_srf a) m1 m'
       /\ Mem.load Mint32 m' P (S0 + 48 * a + 44) = Some (Vint Int.zero).
Proof.
  intros m t m' vr a Ha L1 L2 H. pose proof lay as Hl. unfold OW.SP_CAP in Ha.
  fstart SL.f_alloc_surface.
  repeat auto1. sto m1 S1. repeat auto1. sto m2 S2. repeat auto1. sto m3 S3. repeat auto1. sto m4 S4.
  repeat auto1. sto m5 S5. repeat auto1. sto m6 S6. repeat auto1. unfold Post; evs.
  assert (E : padd so (48 * Int.signed (Int.repr a)) = Ptrofs.repr (S0 + 48 * a)) by (unfold padd; f_equal; ofsg; reflexivity).
  rewrite E. split; [ reflexivity | ]. exists m1. split; [ exact S1 | split ].
  - repeat (eapply ch_cons; [ | eassumption | ]); [ .. | apply ch_nil ]; (split; [ reflexivity | cbn [size_chunk]; lia ]).
  - rewrite (Mem.load_store_same _ _ _ _ _ _ S6). reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* The partitions.                                                          *)
(* ---------------------------------------------------------------------- *)
Variable bdp : block.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
(* the globals the loader touches are not the pools' block *)
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.

Lemma ne_sym : forall x y b c, Genv.find_symbol ge x = Some b -> Genv.find_symbol ge y = Some c ->
  Pos.eqb x y = false -> b <> c.
Proof. intros x y b c A B E. apply Pos.eqb_neq in E. exact (Genv.global_addresses_distinct ge E A B). Qed.

Notation nlP := (nl P no).
(* a pool surface among the first a *)
Definition srf (a : Z) (s : val) : Prop := exists i, 0 <= i < a /\ s = Vptr P (Ptrofs.repr (S0 + 48 * i)).
Definition phead (id : ident) (bp : block) : Prop := In id FloorList.part_ids /\ Genv.find_symbol ge id = Some bp.

(* every list of the two partitions ends, over nodes and surfaces handed
   out so far (n nodes, a surfaces) *)
Definition part_ok (m : mem) (n a : Z) : Prop := forall id bp z hd, phead id bp ->
  Mem.load Mint32 m bp z = Some hd ->
  exists ns ss, nlP m hd ns ss /\ (forall y, In y ns -> y < N0 + 8 * n) /\ (forall s, In s ss -> srf a s).
(* the dynamic lists use no node below lo *)
Definition dyn_lo (m : mem) (lo : Z) : Prop := forall z hd ns ss, Mem.load Mint32 m bdp z = Some hd -> nlP m hd ns ss ->
  forall y, In y ns -> N0 + 8 * lo <= y.

(* m' has m's lists plus nodes n .. n'-1 and surfaces of W *)
Definition pgrow (m m' : mem) (n n' : Z) (W : val -> Prop) : Prop := forall id bp z hd', phead id bp ->
  Mem.load Mint32 m' bp z = Some hd' ->
  exists hd ns ss ns' ss', Mem.load Mint32 m bp z = Some hd /\ nlP m hd ns ss /\ nlP m' hd' ns' ss'
    /\ (forall y, In y ns' -> In y ns \/ N0 + 8 * n <= y < N0 + 8 * n')
    /\ (forall s, In s ss' -> In s ss \/ W s) /\ incl ns ns' /\ incl ss ss'.

(* the stores the loader makes, with n0 .. n1-1 the new nodes and
   a0 .. a1-1 the new surfaces (only their flags byte).  NOTE the third case: a new node is linked
   behind an OLD node of the same (dynamic) list *)
Definition WL (lo n0 n1 a0 a1 : Z) : wr := fun ch b z v =>
  (b = bna /\ ch = Mint32 /\ z = 0 /\ exists i, v = Vint i)
  \/ (b = P /\ N0 + 8 * n0 <= z /\ z + size_chunk ch <= N0 + 8 * n1)
  \/ (b = P /\ ch = Mint32 /\ (exists k, lo <= k < n0 /\ 0 <= k /\ z = N0 + 8 * k)
      /\ exists k', n0 <= k' < n1 /\ v = Vptr P (Ptrofs.repr (N0 + 8 * k')))
  \/ (b = P /\ ch = Mint8signed /\ exists i, a0 <= i < a1 /\ z = S0 + 48 * i + 4)
  \/ (b = bdp /\ ch = Mint32 /\ (exists j, 0 <= j < 768 /\ z = 8 * j)
      /\ exists k', n0 <= k' < n1 /\ v = Vptr P (Ptrofs.repr (N0 + 8 * k'))).

Lemma pgrow_refl : forall m n a W, part_ok m n a -> pgrow m m n n W.
Proof.
  intros m n a W H id bp z hd Hp L. destruct (H id bp z hd Hp L) as (ns & ss & K & _).
  exists hd, ns, ss, ns, ss. repeat (split; [ first [ assumption | intros; left; assumption ] | ]). split; apply incl_refl.
Qed.
Lemma pgrow_trans : forall m1 m2 m3 n1 n2 n3 W, n1 <= n2 <= n3 -> pgrow m1 m2 n1 n2 W -> pgrow m2 m3 n2 n3 W -> pgrow m1 m3 n1 n3 W.
Proof.
  intros m1 m2 m3 n1 n2 n3 W Hn A B id bp z hd3 Hp L3.
  destruct (B _ _ _ _ Hp L3) as (hd2 & ns2 & ss2 & ns3 & ss3 & L2 & K2 & K3 & I1 & I2 & I3 & I4).
  destruct (A _ _ _ _ Hp L2) as (hd1 & ns1 & ss1 & ns2' & ss2' & L1 & K1 & K2' & J1 & J2 & J3 & J4).
  destruct (nl_det _ _ _ _ _ _ K2 _ _ K2') as (-> & ->).
  exists hd1, ns1, ss1, ns3, ss3. split; [ exact L1 | split; [ exact K1 | split; [ exact K3 | ] ] ].
  split; [ | split; [ | split; eapply incl_tran; eassumption ] ].
  - intros y I. destruct (I1 y I) as [I' | R]; [ destruct (J1 y I') as [I'' | R]; [ left; exact I'' | right; lia ] | right; lia ].
  - intros s I. destruct (I2 s I) as [I' | R]; [ exact (J2 s I') | right; exact R ].
Qed.
Lemma pgrow_ok : forall m m' n n' a a' W, n <= n' -> a <= a' -> (forall s, W s -> srf a' s) ->
  part_ok m n a -> pgrow m m' n n' W -> part_ok m' n' a'.
Proof.
  intros m m' n n' a a' W Hn Ha HW A B id bp z hd' Hp L'.
  destruct (B _ _ _ _ Hp L') as (hd & ns & ss & ns' & ss' & L & K & K' & I1 & I2 & _).
  destruct (A _ _ _ _ Hp L) as (ns0 & ss0 & K0 & J1 & J2). destruct (nl_det _ _ _ _ _ _ K _ _ K0) as (-> & ->).
  exists ns', ss'. split; [ exact K' | split ].
  - intros y I. destruct (I1 y I) as [I' | R]; [ specialize (J1 y I') | ]; lia.
  - intros s I. destruct (I2 s I) as [I' | R]; [ | exact (HW s R) ].
    destruct (J2 s I') as (i & Hi & E). exists i. split; [ lia | exact E ].
Qed.
Lemma pgrow_lo : forall m m' n n' W lo, lo <= n -> dyn_lo m lo -> pgrow m m' n n' W -> dyn_lo m' lo.
Proof.
  intros m m' n n' W lo Hl A B z hd' ns' ss' L' K' y I.
  destruct (B SL._gDynamicSurfacePartition bdp z hd') as (hd & ns & ss & ns2 & ss2 & L & K & K2 & I1 & _);
    [ split; [ cbn; auto | exact Sdp ] | exact L' | ].
  destruct (nl_det _ _ _ _ _ _ K' _ _ K2) as (<- & <-).
  destruct (I1 y I) as [I' | R]; [ exact (A _ _ _ _ L K y I') | lia ].
Qed.
Lemma pgrow_W : forall m m' n n' (W W' : val -> Prop), (forall s, W s -> W' s) -> pgrow m m' n n' W -> pgrow m m' n n' W'.
Proof.
  intros m m' n n' W W' I H id bp z hd' Hp L.
  destruct (H _ _ _ _ Hp L) as (hd & ns & ss & ns' & ss' & A & B & C & D & E & F).
  exists hd, ns, ss, ns', ss'. repeat (split; [ assumption | ]). split; [ | exact F ].
  intros s J. destruct (E s J); auto.
Qed.
Lemma WL_mono : forall lo n0 n1 a0 a1 n0' n1' a0' a1' ch b z v, 0 <= n0' <= n0 -> lo <= n0' -> n1 <= n1' -> a0' <= a0 -> a1 <= a1' ->
  n0 <= n1 -> WL lo n0 n1 a0 a1 ch b z v -> WL lo n0' n1' a0' a1' ch b z v.
Proof.
  intros lo n0 n1 a0 a1 n0' n1' a0' a1' ch b z v H1 Hlo H2 H3 H4 H5 [A | [A | [A | [A | A]]]].
  - left. exact A.
  - right; left. destruct A as (-> & A1 & A2). split; [ reflexivity | lia ].
  - destruct A as (-> & -> & (k & K1 & K2 & ->) & (k' & K' & ->)). destruct (Z_lt_dec k n0').
    + right; right; left. repeat (split; [ reflexivity | ]). split; [ exists k; lia | exists k'; split; [ lia | reflexivity ] ].
    + right; left. split; [ reflexivity | cbn [size_chunk]; lia ].
  - do 3 right; left. destruct A as (-> & -> & i & A1 & ->). split; [ reflexivity | split; [ reflexivity | exists i; lia ] ].
  - do 4 right. destruct A as (-> & -> & A1 & (k' & K' & ->)). repeat (split; [ reflexivity | ]). split; [ exact A1 | ].
    exists k'. split; [ lia | reflexivity ].
Qed.

(* add_surface_to_cell, for the dynamic partition *)
Section CELL.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis Fnode : is_fn SL._alloc_surface_node SL.f_alloc_surface_node.

(* where the walk can stand in m: at the head cell c, or at a node of its list *)
Definition place (m : mem) (c : Z) (B : block) (o : ptrofs) : Prop :=
  (B = bdp /\ Ptrofs.unsigned o = c)
  \/ (B = P /\ exists hd ns ss, Mem.load Mint32 m bdp c = Some hd /\ nlP m hd ns ss /\ In (Ptrofs.unsigned o) ns).

Lemma lay0 : N0 + 56000 <= 4294967295.
Proof. pose proof lay. lia. Qed.

Lemma dyn_ph : phead SL._gDynamicSurfacePartition bdp.
Proof. split; [ cbn; auto | exact Sdp ]. Qed.
Lemma ph_ne : forall id bp, phead id bp -> bp <> P /\ bp <> bna /\ bp <> bsa.
Proof.
  intros id bp (I & E). split; [ exact (Gl _ _ E) | ]. cbn in I.
  destruct I as [<- | [<- | []]]; split; first [ exact (ne_sym _ _ _ _ E Sna eq_refl) | exact (ne_sym _ _ _ _ E Ssa eq_refl) ].
Qed.

Lemma place_next : forall m n a c B o v, part_ok m n a -> place m c B o -> Mem.load Mint32 m B (Ptrofs.unsigned o) = Some v ->
  v = Vint Int.zero \/ exists o1, v = Vptr P o1 /\ place m c P o1 /\ Ptrofs.unsigned o1 < N0 + 8 * n
     /\ OW.in_np no (Ptrofs.unsigned o1) = true.
Proof.
  intros m n a c B o v PO [(-> & Eo) | (-> & hd & ns & ss & Lh & K & I)] L.
  - rewrite Eo in L. destruct (PO _ _ _ _ dyn_ph L) as (ns & ss & K & J & _).
    inversion K; subst; [ left; reflexivity | right ]. eexists. split; [ reflexivity | ].
    split; [ right; split; [ reflexivity | do 3 eexists; split; [ exact L | split; [ exact K | left; reflexivity ] ] ] | ].
    split; [ apply J; left; reflexivity | assumption ].
  - destruct (nl_sub P no _ _ _ _ K _ I) as (o2 & n2 & s2 & E & K2 & _ & Ic). apply ptr_eq in E. subst o2.
    destruct (PO _ _ _ _ dyn_ph Lh) as (ns' & ss' & K' & J & _). destruct (nl_det _ _ _ _ _ _ K _ _ K') as (-> & ->).
    inversion K2 as [| ? ns3 s3 ss3 nx N A Bn C]; subst. assert (nx = v) by congruence. subst nx.
    inversion C; subst; [ left; reflexivity | right ]. eexists. split; [ reflexivity | ].
    split; [ right; split; [ reflexivity | do 3 eexists; split; [ exact Lh | split; [ exact K | apply Ic; right; left; reflexivity ] ] ] | ].
    split; [ apply J, Ic; right; left; reflexivity | assumption ].
Qed.

Lemma m4_low : forall m m1 m2 mf m4 n i s, 0 <= n < 7000 -> 0 <= i < 2300 ->
  Mem.store Mint32 m bna 0 (Vint (Int.add (Int.repr n) (Int.repr 1))) = Some m1 ->
  Mem.store Mint32 m1 P (N0 + 8 * n) (Vint Int.zero) = Some m2 ->
  (mf = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mf) ->
  Mem.store Mint32 mf P (N0 + 8 * n + 4) s = Some m4 ->
  forall ch b z, b <> bna -> (b <> P \/ z + size_chunk ch <= N0 + 8 * n) -> Mem.load ch m4 b z = Mem.load ch m b z.
Proof.
  intros m m1 m2 mf m4 n i s Hn Hi S1 S2 SF S4 ch b z Nb Hz. pose proof lay as Hl. pose proof (size_chunk_pos ch) as Sc.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S4) by (destruct Hz; [ left; assumption | right; left; lia ]).
    assert (Ef : Mem.load ch mf b z = Mem.load ch m2 b z).
    { destruct SF as [-> | (w & SF)]; [ reflexivity | ].
      apply (Mem.load_store_other _ _ _ _ _ _ SF). destruct Hz; [ left; assumption | right; left; lia ]. }
    rewrite Ef, (Mem.load_store_other _ _ _ _ _ _ S2) by (destruct Hz; [ left; assumption | right; left; lia ]).
    apply (Mem.load_store_other _ _ _ _ _ _ S1). left. exact Nb.
Qed.
Lemma m4_place : forall m m1 m2 mf m4 n i s c B o, 0 <= n < 7000 -> 0 <= i < 2300 -> part_ok m n 2300 ->
  Mem.store Mint32 m bna 0 (Vint (Int.add (Int.repr n) (Int.repr 1))) = Some m1 ->
  Mem.store Mint32 m1 P (N0 + 8 * n) (Vint Int.zero) = Some m2 ->
  (mf = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mf) ->
  Mem.store Mint32 mf P (N0 + 8 * n + 4) s = Some m4 -> place m c B o ->
  Mem.load Mint32 m4 B (Ptrofs.unsigned o) = Mem.load Mint32 m B (Ptrofs.unsigned o).
Proof.
  intros m m1 m2 mf m4 n i s c B o Hn Hi PO S1 S2 SF S4 PL. pose proof lay0 as Hl0.
  destruct (ph_ne _ _ dyn_ph) as (D1 & D2 & D3). pose proof (Gl _ _ Sna) as NaP.
  apply (m4_low m m1 m2 mf m4 n i s Hn Hi S1 S2 SF S4); [ destruct PL as [(-> & _) | (-> & _)]; congruence | ].
  destruct PL as [(-> & _) | (-> & hd & ns & ss & Lh & K & I)]; [ left; exact D1 | right ].
  destruct (PO _ _ _ _ dyn_ph Lh) as (ns' & ss' & K' & J & _). destruct (nl_det _ _ _ _ _ _ K _ _ K') as (-> & ->).
  specialize (J _ I). destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K' _ I)) as (k & Kk & Ek). cbn [size_chunk]. lia.
Qed.

(* the memory side: the node slot n filled and linked at the place *)
Lemma cell_mem : forall m m1 m2 mf m4 m5 m6 n i j B o q, 0 <= n < 7000 -> lo <= n -> 0 <= i < 2300 -> 0 <= j < 768 ->
  let s := Vptr P (Ptrofs.repr (S0 + 48 * i)) in
  part_ok m n 2300 -> dyn_lo m lo ->
  Mem.store Mint32 m bna 0 (Vint (Int.add (Int.repr n) (Int.repr 1))) = Some m1 ->
  Mem.store Mint32 m1 P (N0 + 8 * n) (Vint Int.zero) = Some m2 ->
  (mf = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mf) ->
  Mem.store Mint32 mf P (N0 + 8 * n + 4) s = Some m4 ->
  Mem.load Mint32 m4 B (Ptrofs.unsigned o) = Some q ->
  Mem.store Mint32 m4 P (N0 + 8 * n) q = Some m5 ->
  Mem.store Mint32 m5 B (Ptrofs.unsigned o) (Vptr P (Ptrofs.repr (N0 + 8 * n))) = Some m6 ->
  place m (8 * j) B o ->
  Mem.load Mint32 m6 bna 0 = Some (Vint (Int.repr (n + 1)))
  /\ chain (WL lo n (n + 1) i (i + 1)) m m6
  /\ pgrow m m6 n (n + 1) (eq s).
Proof.
  intros m m1 m2 mf m4 m5 m6 n i j B o q Hn Hln Hi Hj s PO DL S1 S2 SF S4 Lq S5 S6 PL.
  pose proof lay as Hl. pose proof lay0 as Hl0. destruct (ph_ne _ _ dyn_ph) as (D1 & D2 & D3).
  pose proof (Gl _ _ Sna) as NaP.
  pose proof (m4_low m m1 m2 mf m4 n i s Hn Hi S1 S2 SF S4) as K4.
  assert (Bn : B <> bna) by (destruct PL as [(-> & _) | (-> & _)]; congruence).
  assert (Lq0 : Mem.load Mint32 m B (Ptrofs.unsigned o) = Some q).
  { rewrite <- Lq. symmetry. apply K4; [ exact Bn | ]. destruct PL as [(-> & _) | (-> & hd & ns & ss & Lh & K & I)]; [ left; exact D1 | right ].
    destruct (PO _ _ _ _ dyn_ph Lh) as (ns' & ss' & K' & J & _). destruct (nl_det _ _ _ _ _ _ K _ _ K') as (-> & ->).
    specialize (J _ I). destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K' _ I)) as (k & Kk & Ek). cbn [size_chunk]. lia. }
  assert (Qp : Val.load_result Mint32 q = q).
  { destruct (place_next _ _ _ _ _ _ _ PO PL Lq0) as [-> | (o1 & -> & _)]; reflexivity. }
  assert (Nn : OW.in_np no (N0 + 8 * n) = true) by (apply (in_np_iff no Hl0); exists n; lia).
  (* the new node, in m6 *)
  assert (Pd : B <> P \/ (B = P /\ exists k, lo <= k < n /\ Ptrofs.unsigned o = N0 + 8 * k)).
  { destruct PL as [(-> & _) | (-> & hd & ns & ss & Lh & K & I)]; [ left; exact D1 | right; split; [ reflexivity | ] ].
    pose proof (DL _ _ _ _ Lh K _ I) as Lk.
    destruct (PO _ _ _ _ dyn_ph Lh) as (ns' & ss' & K' & J & _). destruct (nl_det _ _ _ _ _ _ K _ _ K') as (-> & ->).
    specialize (J _ I). destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K' _ I)) as (k & Kk & Ek). exists k. lia. }
  assert (Ln : Mem.load Mint32 m6 P (N0 + 8 * n) = Some q).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (destruct Pd as [Q | (_ & k & Kk & Ek)]; [ left; congruence | right; right; cbn [size_chunk]; lia ]).
    rewrite (Mem.load_store_same _ _ _ _ _ _ S5), Qp. reflexivity. }
  assert (Ls : Mem.load Mint32 m6 P (N0 + 8 * n + 4) = Some s).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (destruct Pd as [Q | (_ & k & Kk & Ek)]; [ left; congruence | right; right; cbn [size_chunk]; lia ]).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; right; cbn [size_chunk]; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ S4). reflexivity. }
  (* an old node, away from the place *)
  assert (Ko : forall y, y + 4 <= N0 + 8 * n -> (B <> P \/ y + 4 <= Ptrofs.unsigned o \/ Ptrofs.unsigned o + 4 <= y) ->
             Mem.load Mint32 m6 P y = Mem.load Mint32 m P y).
  { intros y Hy Hb. rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (destruct Hb; [ left; congruence | right; exact H ]).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; left; cbn [size_chunk]; lia).
    apply K4; [ congruence | right; cbn [size_chunk]; lia ]. }
  split; [ | split ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (left; congruence).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (left; congruence).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S4) by (left; congruence).
    assert (Ef : Mem.load Mint32 mf bna 0 = Mem.load Mint32 m2 bna 0).
    { destruct SF as [-> | (w & SF)]; [ reflexivity | ]. apply (Mem.load_store_other _ _ _ _ _ _ SF). left. congruence. }
    rewrite Ef, (Mem.load_store_other _ _ _ _ _ _ S2) by (left; congruence).
    rewrite (Mem.load_store_same _ _ _ _ _ _ S1). cbn [Val.load_result]. do 2 f_equal.
    unfold Int.add. rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity.
  - eapply ch_cons; [ | exact S1 | eapply ch_cons; [ | exact S2 | ] ].
    { left. repeat (split; [ reflexivity | ]). eexists; reflexivity. }
    { right; left. cbn [size_chunk]. split; [ reflexivity | lia ]. }
    apply (chain_app _ _ mf).
    { destruct SF as [-> | (w & SF)]; [ apply ch_nil | eapply chain_one; [ | exact SF ] ].
      do 3 right; left. split; [ reflexivity | split; [ reflexivity | exists i; lia ] ]. }
    eapply ch_cons; [ | exact S4 | eapply ch_cons; [ | exact S5 | eapply ch_cons; [ | exact S6 | apply ch_nil ] ] ].
    { right; left. cbn [size_chunk]. split; [ reflexivity | lia ]. }
    { right; left. cbn [size_chunk]. split; [ reflexivity | lia ]. }
    destruct PL as [(-> & Eo) | (-> & _)].
    { do 4 right. repeat (split; [ reflexivity | ]). split; [ exists j; lia | exists n; split; [ lia | reflexivity ] ]. }
    { destruct Pd as [Q | (_ & k & Kk & Ek)]; [ congruence | ].
      right; right; left. repeat (split; [ reflexivity | ]). split; [ exists k; lia | exists n; split; [ lia | reflexivity ] ]. }
  - intros id bp z hd' Hp L6. destruct (ph_ne _ _ Hp) as (E1 & E2 & E3).
    assert (L5 : forall z, Mem.load Mint32 m5 bp z = Mem.load Mint32 m bp z).
    { intros z0. rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (left; exact E1). apply K4; [ exact E2 | left; exact E1 ]. }
    destruct PL as [(-> & Eo) | (-> & hd & ns & ss & Lh & K & I)].
    + (* linked at the head cell *)
      assert (T : forall v ns ss, nlP m v ns ss -> (forall y, In y ns -> y < N0 + 8 * n) -> nlP m6 v ns ss).
      { intros v ns ss Kv J. apply (nl_ext P no m); [ exact Kv | ]. intros y I.
        destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ Kv _ I)) as (k & Kk & Ek). specialize (J _ I).
        split; apply Ko; first [ lia | left; exact D1 ]. }
      destruct (eq_block bp bdp) as [-> | Nbp]; [ destruct (Z.eq_dec z (8 * j)) as [-> | Nz] | ].
      * rewrite Eo in *. rewrite (Mem.load_store_same _ _ _ _ _ _ S6) in L6. injection L6 as <-.
        destruct (PO _ _ _ _ dyn_ph Lq0) as (ns & ss & K & J & _).
        exists q, ns, ss, (N0 + 8 * n :: ns), (s :: ss). split; [ exact Lq0 | split; [ exact K | split ] ].
        { change (Val.load_result Mint32 (Vptr P (Ptrofs.repr (N0 + 8 * n)))) with (Vptr P (Ptrofs.repr (N0 + 8 * n))).
          assert (U : Ptrofs.unsigned (Ptrofs.repr (N0 + 8 * n)) = N0 + 8 * n) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
          pose proof (nl_cons P no m6 (Ptrofs.repr (N0 + 8 * n)) ns s ss q) as C. rewrite U in C.
          exact (C Nn Ls Ln (T _ _ _ K J)). }
        split; [ intros y [<- | I]; [ right; lia | left; exact I ] | ].
        split; [ intros y [<- | I]; [ right; reflexivity | left; exact I ] | split; intros y I; right; exact I ].
      * assert (Al : (4 | z)) by (exact (proj2 (Mem.load_valid_access _ _ _ _ _ L6))).
        rewrite (Mem.load_store_other _ _ _ _ _ _ S6), L5 in L6 by (right; rewrite Eo; destruct Al as (q0 & ->); cbn [size_chunk]; lia).
        destruct (PO _ _ _ _ Hp L6) as (ns & ss & K & J & _). exists hd', ns, ss, ns, ss.
        split; [ exact L6 | split; [ exact K | split; [ exact (T _ _ _ K J) | ] ] ].
        split; [ auto | split; [ auto | split; apply incl_refl ] ].
      * rewrite (Mem.load_store_other _ _ _ _ _ _ S6), L5 in L6 by (left; exact Nbp).
        destruct (PO _ _ _ _ Hp L6) as (ns & ss & K & J & _). exists hd', ns, ss, ns, ss.
        split; [ exact L6 | split; [ exact K | split; [ exact (T _ _ _ K J) | ] ] ].
        split; [ auto | split; [ auto | split; apply incl_refl ] ].
    + (* linked behind a node *)
      rewrite (Mem.load_store_other _ _ _ _ _ _ S6), L5 in L6 by (left; exact E1).
      destruct (PO _ _ _ _ Hp L6) as (ns1 & ss1 & K1 & J1 & _).
      destruct Pd as [Q | (_ & p & Kp & Ep)]; [ congruence | ].
      assert (Id : forall y, In y ns1 -> exists k, 0 <= k < n /\ y = N0 + 8 * k).
      { intros y Iy. destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K1 _ Iy)) as (k & Kk & Ek). exists k. specialize (J1 _ Iy). lia. }
      destruct (nl_insert P no Hl0 m m6 _ _ _ K1 (N0 + 8 * n) s (Ptrofs.unsigned o) q Nn) as (ns' & ss' & K' & I1 & I2 & I3 & I4).
      * intros Iy. specialize (J1 _ Iy). lia.
      * intros y Iy. destruct (Id y Iy) as (k & Kk & ->). apply Ko; [ lia | right; lia ].
      * intros y Iy Ny. destruct (Id y Iy) as (k & Kk & ->). apply Ko; [ lia | right; lia ].
      * intros _. split; [ exact Lq0 | ]. rewrite (Mem.load_store_same _ _ _ _ _ _ S6). reflexivity.
      * exact Ln.
      * exact Ls.
      * exists hd', ns1, ss1, ns', ss'. split; [ exact L6 | split; [ exact K1 | split; [ exact K' | ] ] ].
        split; [ intros y Iy; destruct (I1 y Iy) as [Iy' | ->]; [ left; exact Iy' | right; lia ] | ].
        split; [ intros y Iy; destruct (I2 y Iy) as [Iy' | ->]; [ left; exact Iy' | right; reflexivity ] | exact (conj I3 I4) ].
Qed.

(* the known temps after the list is chosen *)
Definition KL (n i cx cz : Z) (sd : int) (li : Z) : lenv :=
  [ (SL._dynamic, Vint (Int.repr 1)); (SL._cellX, Vint (Int.repr cx)); (SL._cellZ, Vint (Int.repr cz));
    (SL._surface, Vptr P (Ptrofs.repr (S0 + 48 * i))); (SL._newNode, Vptr P (Ptrofs.repr (N0 + 8 * n)));
    (SL._sortDir, Vint sd); (SL._listIndex, Vint (Int.repr li)) ].
Definition KW (n i : Z) (sd pr : int) (B : block) (o : ptrofs) : lenv :=
  [ (SL._surface, Vptr P (Ptrofs.repr (S0 + 48 * i))); (SL._newNode, Vptr P (Ptrofs.repr (N0 + 8 * n)));
    (SL._sortDir, Vint sd); (SL._surfacePriority, Vint pr); (SL._list, Vptr B o) ].

Theorem cell_run : forall m t m' vr n i cx cz, 0 <= n < OW.NP_CAP -> lo <= n -> 0 <= i < OW.SP_CAP -> 0 <= cx < 16 -> 0 <= cz < 16 ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n)) ->
  part_ok m n OW.SP_CAP -> dyn_lo m lo ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface_to_cell)
    [Vint (Int.repr 1); Vint (Int.repr cx); Vint (Int.repr cz); Vptr P (Ptrofs.repr (S0 + 48 * i))] t m' vr ->
  Mem.load Mint32 m' bna 0 = Some (Vint (Int.repr (n + 1)))
  /\ chain (WL lo n (n + 1) i (i + 1)) m m'
  /\ pgrow m m' n (n + 1) (eq (Vptr P (Ptrofs.repr (S0 + 48 * i)))).
Proof.
  intros m t m' vr n i cx cz Hn Hln Hi Hx Hz L1 L2 PO DL H. pose proof lay as Hl. unfold OW.NP_CAP in Hn. unfold OW.SP_CAP in *.
  destruct (ph_ne _ _ dyn_ph) as (D1 & D2 & D3).
  fstart SL.f_add_surface_to_cell.
  stp. stp. stp. intros vres m2 (b & fd & t1 & F1 & F2 & EV). rewrite (Fnode _ _ F1 F2) in EV. clear F1 F2 b fd.
  apply (alloc_node_run _ _ _ _ n Hn L1 L2) in EV as (-> & m1 & S1 & S2).
  stp.
  (* the list index and the sort direction *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ exists sd li, 0 <= li < 3
    /\ lsub (KL n i cx cz sd li) L
    /\ (mm = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mm)).
  { stp. stp. intros v _. stp. apply bop_any; intros r. apply cond_any.
    - repeat stp. rewrite !sext_small by lia. unfold KL. split; [ reflexivity | ]. exists (Int.repr 1), 0. split; [ lia | split; [ known | left; reflexivity ] ].
    - stp. stp. intros v0 _. stp. intros r0 _. apply bop_any; intros r1. apply cond_any.
      + repeat stp. rewrite !sext_small by lia. intros v1 E1.
        change (Some (Vint (Int.neg (Int.repr 1))) = Some v1) in E1. injection E1 as <-. evs.
        unfold KL. split; [ reflexivity | ]. eexists _, 1. split; [ lia | split; [ known | left; reflexivity ] ].
      + stp. stp. stp. stp. rewrite !sext_small by lia.
        (* the x-projection test: whatever it says *)
        apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m2 /\ lsub (KL n i cx cz (Int.repr 0) 2) L).
        { stp. stp. intros v1 _. stp. intros r2 _. apply bop_any; intros r3. apply cond_any.
          - stp. unfold KL. split; [ reflexivity | split; [ reflexivity | known ] ].
          - stp. stp. intros v2 _. stp. apply bop_any; intros r4. apply cst_any; intros r5.
            unfold KL. split; [ reflexivity | split; [ reflexivity | known ] ]. }
        intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). unfold KL.
        stp. intros r2. apply cond_any.
        * stp. stp. intros v2 _. stp. split; [ reflexivity | ]. evs. intros rs _. apply bop_any; intros r3. apply cst_any; intros r4.
          intros w S3. ofs S3. unfold KL. split; [ reflexivity | ].
          exists (Int.repr 0), 2. split; [ lia | split; [ known | right; exists r4; exact S3 ] ].
        * stp. unfold KL. split; [ reflexivity | ]. exists (Int.repr 0), 2. split; [ lia | split; [ known | left; reflexivity ] ]. }
  intros o L mf (-> & sd & li & Hli & Sb & SF). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KL.
  (* the priority, and the node's surface *)
  stp. stp. stp. intros v Lv. apply load_s16 in Lv. stp.
  destruct Lv as [-> | (iv & -> & _)]; [ evs; intros v Ev; discriminate Ev | ]. evs.
  stp. stp. split; [ reflexivity | ]. evs. intros m4 S4. ofs S4.
  (* the head cell *)
  stp. stp. stp. intros b Eb. rewrite Sdp in Eb. injection Eb as <-.
  set (j := 48 * cz + 3 * cx + li).
  evs. match goal with |- context [Vptr bdp ?x] => assert (Ec : x = Ptrofs.repr (8 * j)) by (unfold padd; f_equal; ofsg; unfold j; lia); rewrite Ec; clear Ec end.
  (* the walk *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m4 /\ exists B o, place m (8 * j) B o /\
    lsub (KW n i sd (Int.sign_ext 16 (Int.mul iv sd)) B o) L).
  { apply wp_loop with (I := fun L mm => mm = m4 /\ exists B o, place m (8 * j) B o /\
      lsub (KW n i sd (Int.sign_ext 16 (Int.mul iv sd)) B o) L).
    { split; [ reflexivity | ]. exists bdp, (Ptrofs.repr (8 * j)). split; [ | unfold KW; known ].
      left. split; [ reflexivity | apply Ptrofs.unsigned_repr; unfold j; num ]. }
    intros L mm (-> & B & o & PL & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KW.
    stp. stp. stp. intros v Lv. stp.
    pose proof (Ptrofs.unsigned_range o) as Ro. change Ptrofs.modulus with 4294967296 in Ro.
    ofs Lv. rewrite Z.add_0_r in Lv. pose proof Lv as Lv0.
    rewrite (m4_place m m1 m2 mf m4 n i _ (8 * j) B o Hn Hi PO S1 S2 SF S4 PL) in Lv0.
    destruct (place_next _ _ _ _ _ _ _ PO PL Lv0) as [-> | (o1 & -> & PL1 & Ho1 & _)]; evs.
    - stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists B, o. split; [ exact PL | known ].
    - stp. stp. stp. stp. intros v1 Lv1. ofs Lv1. rewrite Z.add_0_r, Lv in Lv1. injection Lv1 as <-.
      stp. stp. intros v2 _. stp. stp. destruct v2 as [ | | | | | b2 o2 ]; evs; try exact I.
      intros v3 Lv3. apply load_s16 in Lv3. stp. destruct Lv3 as [-> | (iw & -> & _)]; [ evs; intros w Ew; discriminate Ew | ]. evs.
      stp. stp. match goal with |- context [if negb ?c then _ else _] => destruct c end; cbn [negb]; stp.
      + split; [ reflexivity | split; [ reflexivity | ] ]. exists B, o. split; [ exact PL | known ].
      + stp. intros v4 Lv4. ofs Lv4. rewrite Z.add_0_r, Lv in Lv4. injection Lv4 as <-.
        stp. split; [ reflexivity | ]. exists P, o1. split; [ exact PL1 | known ]. }
  intros o0 L mm (-> & -> & B & o & PL & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KW.
  pose proof (Ptrofs.unsigned_range o) as Ro. change Ptrofs.modulus with 4294967296 in Ro.
  stp. stp. stp. intros q Lq. ofs Lq. rewrite Z.add_0_r in Lq. stp.
  pose proof Lq as Lq0. rewrite (m4_place m m1 m2 mf m4 n i _ (8 * j) B o Hn Hi PO S1 S2 SF S4 PL) in Lq0.
  split; [ reflexivity | ].
  assert (Cq : forall K : val -> Prop, K q -> cst m4 q (tptr (Tstruct SL._SurfaceNode noattr)) (tptr (Tstruct SL._SurfaceNode noattr)) K).
  { intros K HK. destruct (place_next _ _ _ _ _ _ _ PO PL Lq0) as [-> | (o1 & -> & _)]; exact HK. }
  evs. apply Cq. intros m5 S5. ofs S5. rewrite Z.add_0_r in S5.
  stp. split; [ reflexivity | ]. evs. intros m6 S6. ofs S6. rewrite Z.add_0_r in S6. unfold Post; evs.
  exact (cell_mem m m1 m2 mf m4 m5 m6 n i j B o q Hn Hln Hi ltac:(unfold j; lia) PO DL S1 S2 SF S4 Lq S5 S6 PL).
Qed.
End CELL.
End LEAF.
