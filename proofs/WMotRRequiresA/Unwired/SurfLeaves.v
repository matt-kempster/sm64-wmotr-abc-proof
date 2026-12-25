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
   a0 .. a1-1 the new surfaces.  NOTE the third case: a new node is linked
   behind an OLD node of the same (dynamic) list *)
Definition WL (lo n0 n1 a0 a1 : Z) : wr := fun ch b z v =>
  ((b = bna \/ b = bsa) /\ ch = Mint32 /\ z = 0 /\ exists i, v = Vint i)
  \/ (b = P /\ N0 + 8 * n0 <= z /\ z + size_chunk ch <= N0 + 8 * n1)
  \/ (b = P /\ ch = Mint32 /\ (exists k, lo <= k < n0 /\ 0 <= k /\ z = N0 + 8 * k)
      /\ exists k', n0 <= k' < n1 /\ v = Vptr P (Ptrofs.repr (N0 + 8 * k')))
  \/ (b = P /\ S0 + 48 * a0 <= z /\ z + size_chunk ch <= S0 + 48 * a1)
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
  - do 3 right; left. destruct A as (-> & A1 & A2). split; [ reflexivity | lia ].
  - do 4 right. destruct A as (-> & -> & A1 & (k' & K' & ->)). repeat (split; [ reflexivity | ]). split; [ exact A1 | ].
    exists k'. split; [ lia | reflexivity ].
Qed.

(* add_surface_to_cell, for the dynamic partition *)
Section CELL.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis Fnode : is_fn SL._alloc_surface_node SL.f_alloc_surface_node.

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
  fstart SL.f_add_surface_to_cell.
  stp. stp. stp. intros vres m2 (b & fd & t1 & F1 & F2 & EV). rewrite (Fnode _ _ F1 F2) in EV. clear F1 F2 b fd.
  apply (alloc_node_run _ _ _ _ n Hn L1 L2) in EV as (-> & m1 & S1 & S2).
  repeat auto1.
  Show.
Abort.
End CELL.
End LEAF.
