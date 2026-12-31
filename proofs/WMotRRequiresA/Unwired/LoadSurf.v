(* LoadSurf.v -- ObjWorld's surface clauses (surf_obj_ok, cls_surf_at, ctr_s_ok) after a load of any mesh by slot k0.              *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.
Module SL := surface_load.

Section S.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Notation sf i := (Vptr P (Ptrofs.repr (S0 + 48 * i))).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis PG : Ple (Genv.genv_next ge) P.
Variable lo : Z.
Variables (X : reg) (m m1 : mem) (n n' a a' : Z) (pool : block) (k0 : Z) (c : Z -> Z).
Hypothesis Rk : 0 <= k0 < OW.NSLOT.
Hypothesis NX : forall z, ~ X P z.
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' (OW.slot_v pool k0) c.

Lemma GlP : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Proof using PG. intros x b S ->. pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. Qed.
Notation st1 := (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr).
Lemma sf_u0 : forall i, 0 <= i < 2300 -> Ptrofs.unsigned (Ptrofs.repr (S0 + 48 * i)) = S0 + 48 * i.
Proof using LY. intros i Hi. pose proof (lay no so LY) as Hl. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma sf_in : forall i, 0 <= i < 2300 -> OW.in_sp so (S0 + 48 * i) = true.
Proof using LY.
  intros i Hi. pose proof (lay no so LY) as Hl. unfold OW.in_sp, OW.in_slot, OW.SP_SPAN, OW.SP_CAP, OW.SURF_SZ.
  replace (S0 + 48 * i - S0) with (i * 48) by lia. rewrite Z.mod_mul by lia. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq. change Ptrofs.max_unsigned with 4294967295. lia.
Qed.
Lemma old_obj : forall i, 0 <= i < a -> Mem.load Mint32 m1 P (S0 + 48 * i + OW.S_OBJ) = Mem.load Mint32 m P (S0 + 48 * i + OW.S_OBJ).
Proof using All.
  intros i Hi. pose proof (old_ld ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp GlP lo X m m1 n n' a a' _ c NX Hn Ha L Gr i Mint32 OW.S_OBJ Hi ltac:(unfold OW.S_OBJ; lia) ltac:(unfold OW.S_OBJ; cbn [size_chunk]; lia)) as E.
  pose proof (Ga ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' _ c Gr) as (G1 & _). pose proof (lay no so LY) as Hl.
  cbn [Mem.loadv] in E. rewrite Ptrofs.add_unsigned, (sf_u0 i ltac:(lia)) in E. change (Ptrofs.unsigned (Ptrofs.repr OW.S_OBJ)) with OW.S_OBJ in E.
  rewrite Ptrofs.unsigned_repr in E by (unfold OW.S_OBJ; change Ptrofs.max_unsigned with 4294967295; lia). exact E.
Qed.
(* every list after the load: an old surface unchanged, or a new one naming the slot *)
Lemma cases1 : forall id bp z hd', In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp -> Mem.load Mint32 m1 bp z = Some hd' ->
  exists hd l l', Mem.load Mint32 m bp z = Some hd /\ OW.swalk P no m OW.SFUEL hd = Some l /\ OW.swalk P no m1 OW.SFUEL hd' = Some l'
    /\ forall s, In s l' -> (In s l /\ exists i, 0 <= i < a /\ s = sf i) \/ (a < a' /\ exists i, a <= i < a' /\ s = sf i).
Proof using LY Gr L.
  intros id bp z hd' Hi Hs L1. destruct (g_pg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr id bp z hd' (conj Hi Hs) L1) as (hd & ns & ss & ns' & ss' & L0 & K & K' & _ & J & _).
  exists hd, ss, ss'. split; [ exact L0 | split; [ exact (nl_sfuel P no (lay0 no so LY) _ _ _ _ K) | split; [ exact (nl_sfuel P no (lay0 no so LY) _ _ _ _ K') | ] ] ].
  intros s I. destruct (J s I) as [I0 | (i & Hr & E)]; [ left | right; split; [ lia | exists i; exact (conj Hr E) ] ].
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L id bp z hd (conj Hi Hs) L0) as (ns0 & ss0 & K0 & _ & R). destruct (nl_det _ _ _ _ _ _ K _ _ K0) as (_ & <-). exact (conj I0 (R s I0)).
Qed.
Lemma gc_eq : forall mm nn aa Q nq sq, lst ge P no so bnp bsp bna bsa bdp lo mm nn aa -> OW.gcell ge SL._sSurfacePool Mint32 (Vptr Q sq) mm ->
  OW.gcell ge SL._sSurfaceNodePool Mint32 (Vptr Q nq) mm -> Q = P /\ sq = so /\ nq = no.
Proof using Snp Ssp.
  intros mm nn aa Q nq sq LL (b & S & E) (b' & S' & E'). rewrite Ssp in S. injection S as <-. rewrite Snp in S'. injection S' as <-.
  rewrite (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ LL) in E. rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ LL) in E'. split; [ | split ]; congruence.
Qed.

Theorem surf_obj_load :
  (forall k j, 0 <= k < OW.NSLOT -> In j OW.ANGV -> Mem.load Mint32 m1 pool (k * OW.OSZ + RAW_OFF + 4 * j) = Mem.load Mint32 m pool (k * OW.OSZ + RAW_OFF + 4 * j)) ->
  (a < a' -> forall j, In j OW.ANGV -> Mem.load Mint32 m pool (k0 * OW.OSZ + RAW_OFF + 4 * j) = Some (Vint Int.zero)) ->
  OW.surf_obj_ok ge pool m -> OW.surf_obj_ok ge pool m1.
Proof using All.
  intros KA AZ (Q & nq & sq & _ & G1 & G2 & _ & W). destruct (gc_eq _ _ _ _ _ _ L G1 G2) as (-> & -> & ->). clear G1 G2.
  exists P, no, so. split; [ exact PG | split; [ exists bsp; exact (conj Ssp (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ st1)) | ] ].
  split; [ exists bnp; exact (conj Snp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ st1)) | split; [ exact LY | ] ].
  intros id bp z hd' Hi Hs L1. destruct (cases1 id bp z hd' Hi Hs L1) as (hd & l & l' & L0 & S & S' & J). exists l'. split; [ exact S' | ].
  destruct (W id bp z hd Hi Hs L0) as (l2 & S2 & A). rewrite S in S2. injection S2 as <-. rewrite Forall_forall in A |- *.
  intros s I. destruct (J s I) as [(I0 & i & Hr & E) | (Lt & i & Hr & E)].
  - destruct (A s I0) as (o & Eo & Io & D). exists o. split; [ exact Eo | split; [ exact Io | ] ].
    pose proof (Ga ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' _ c Gr) as (G1 & _).
    assert (Ou : Ptrofs.unsigned o = S0 + 48 * i) by (rewrite E in Eo; injection Eo as <-; apply sf_u0; lia).
    rewrite Ou in *. rewrite (old_obj i Hr). destruct D as [D | (k & Rk' & D & Z0)]; [ left; exact D | right; exists k ].
    split; [ exact Rk' | split; [ exact D | intros j Ij; rewrite (KA k j Rk' Ij); exact (Z0 j Ij) ] ].
  - exists (Ptrofs.repr (S0 + 48 * i)). rewrite (sf_u0 i ltac:(lia)). split; [ exact E | split; [ apply sf_in; lia | right; exists k0 ] ].
    split; [ exact Rk | split; [ exact (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr i Hr) | intros j Ij; rewrite (KA k0 j Rk Ij); exact (AZ Lt j Ij) ] ].
Qed.

Theorem cls_surf_load : forall mv, (a < a' -> OW.sp_vm ge pool mv k0) -> OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m1 mv.
Proof using All.
  intros mv SP (B & C). split.
  { intros id bp z Hi Hs N. destruct (Mem.load Mint32 m1 bp z) as [hd' |] eqn:L1; [ | destruct (N eq_refl) ].
    destruct (cases1 id bp z hd' Hi Hs L1) as (hd & _ & _ & L0 & _). apply (B id bp z Hi Hs). rewrite L0. discriminate. }
  intros Q nq sq id bp z hd' l1 o k HP G1 G2 Hi Hs L1 S1 I Io Rk' D. destruct (gc_eq _ _ _ _ _ _ st1 G1 G2) as (-> & -> & ->).
  destruct (cases1 id bp z hd' Hi Hs L1) as (hd & l & l' & L0 & S & S' & J). rewrite S1 in S'. injection S' as <-.
  pose proof (Ga ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' _ c Gr) as (Gq & _).
  destruct (J _ I) as [(I0 & i & Hr & E) | (Lt & i & Hr & E)]; (assert (Eo : o = Ptrofs.repr (S0 + 48 * i)) by congruence); subst o; clear E; rewrite (sf_u0 i ltac:(lia)) in D.
  - rewrite (old_obj i Hr) in D.
    apply (C P no so id bp z hd l (Ptrofs.repr (S0 + 48 * i)) k PG (ex_intro _ bsp (conj Ssp (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L))) (ex_intro _ bnp (conj Snp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L))) Hi Hs L0 S I0 Io Rk').
    rewrite (sf_u0 i ltac:(lia)). exact D.
  - change OW.S_OBJ with 44 in D. rewrite (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr i Hr) in D. assert (D' : Ptrofs.repr (k0 * OW.OSZ) = Ptrofs.repr (k * OW.OSZ)) by (unfold OW.slot_v in D; congruence). clear D. rename D' into D.
    assert (E : k0 = k).
    { apply (f_equal Ptrofs.unsigned) in D. unfold OW.NSLOT, OW.OSZ in *. rewrite !Ptrofs.unsigned_repr in D by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
    subst k. exact (SP Lt).
Qed.

Theorem ctr_load : OW.NS <= a -> a' <= OW.NS + OW.DS -> OW.ctr_s_ok ge m1.
Proof using All.
  intros A1 A2. pose proof (Ga ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' _ c Gr) as (Gq & _).
  exists (Int.repr a'). split; [ exists bsa; exact (conj Ssa (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ st1)) | ].
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia.
Qed.
End S.
