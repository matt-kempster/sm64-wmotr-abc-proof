(* ======================================================================= *)
(* SurfMore.v -- what else a step of the terrain walk keeps of the surface   *)
(* lists, for HoldFrame's S1 and stat0 (LidSurf has ds and off_box).         *)
(*   SM obj m m'   (n) a fact of all named objects that obj has too is kept: *)
(*                 the step adds only surfaces that name obj                 *)
(*                 (0) st0 and sns: static surfaces name NULL and are below  *)
(*                 1352, static nodes are below 2908, a dynamic word that is no head starts no  *)
(*                 list                                                     *)
(*                 (b) nbd: the nodes handed out are at most 4 a - 2500 (at  *)
(*                 most four per surface over the 1352 static ones)          *)
(*   grew_sm     the loader's step (SurfObj.grew) is an SM                   *)
(*   quiet_sm    so is a step that stores nowhere the loader looks, for any  *)
(*               obj: it names nothing new (quiet_nm)                        *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require surface_load surface_collision.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfAdd SurfXf SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require SurfWhich SurfPut SurfAdds SurfRel FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Module SC := surface_collision.

Definition names (ge : genv) (m : mem) (Q : val -> Prop) : Prop := forall s x, on_part ge m s -> sobj m s = Some x -> Q x.
Definition hd_cell (z : Z) : Prop := z mod 8 = 0 /\ 0 <= z < 6144.
Definition st0 (ge : genv) (m : mem) : Prop := (forall b o hd s, Genv.find_symbol ge SC._gStaticSurfacePartition = Some b ->
  Mem.loadv Mint32 m (Vptr b o) = Some hd -> on_list m hd s -> sobj m s = Some (Vint Int.zero))
  /\ (forall b z hd s, Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b ->
  Mem.load Mint32 m b z = Some hd -> on_list m hd s -> hd_cell z).
(* 2026-12-26: and static surfaces below 1352 (what SurfStage.stat_ok asks) *)
Definition sns (ge : genv) (m : mem) : Prop := forall bst bnp bsp P no so z hd ns ss, Genv.find_symbol ge SC._gStaticSurfacePartition = Some bst ->
  Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp -> Genv.find_symbol ge SL._sSurfacePool = Some bsp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bsp 0 = Some (Vptr P so) ->
  Mem.load Mint32 m bst z = Some hd -> nl P no m hd ns ss ->
  (forall y, In y ns -> y < Ptrofs.unsigned no + 8 * 2908) /\ (forall s, In s ss -> srf P so 1352 s).
Definition nbd (ge : genv) (m : mem) : Prop := forall bna bsa n a, Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna ->
  Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa -> 0 <= n <= 7000 -> 0 <= a <= 2300 ->
  Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n)) -> Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) -> n <= 4 * a - 2500.
(* the lists right after the clear, outside a time stop: the static level's
   counts, and no dynamic node *)
Definition LST (ge : genv) (m : mem) : Prop := exists P no so bnp bsp bna bsa bdp, OW.pool_lay no so /\ Ple (Genv.genv_next ge) P
  /\ Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp /\ Genv.find_symbol ge SL._sSurfacePool = Some bsp
  /\ Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna /\ Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa
  /\ Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp
  /\ lst ge P no so bnp bsp bna bsa bdp OW.NN m OW.NN OW.NS.
Record SM (ge : genv) (obj : val) (m m' : mem) : Prop := {
  sm_n : forall Q : val -> Prop, Q obj -> names ge m Q -> names ge m' Q;
  sm_0 : st0 ge m /\ sns ge m -> st0 ge m' /\ sns ge m';
  sm_b : nbd ge m -> nbd ge m';
  (* 2026-12-27: and where each new surface lies, and on which list *)
  sm_w : SurfRel.SEP ge m -> SurfRel.SEP ge m' /\ SurfRel.WR ge m m';
  (* and a static list keeps its order *)
  sm_c : st0 ge m /\ sns ge m -> forall X Z f Ys z, FloorTop.ctop X Z f Ys z ge m -> FloorTop.ctop X Z f Ys z ge m' }.
Lemma sm_r : forall ge obj m, SM ge obj m m.
Proof. intros. constructor; auto. intros S. exact (conj S (SurfRel.wr_r ge m)). Qed.
Lemma sm_t : forall ge obj a b c, SM ge obj a b -> SM ge obj b c -> SM ge obj a c.
Proof.
  intros ge obj a b c [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. constructor; auto. intros S. destruct (A4 S) as (Sb & W1). destruct (B4 Sb) as (Sc & W2).
  exact (conj Sc (SurfRel.wr_t ge a b c W1 W2)).
Qed.

Lemma irep : forall x y lim, 0 <= x <= lim -> 0 <= y <= lim -> lim <= 7000 -> Int.repr x = Int.repr y -> x = y.
Proof.
  intros x y lim Hx Hy L E. apply (f_equal Int.unsigned) in E. rewrite !Int.unsigned_repr in E by (change Int.max_unsigned with 4294967295; lia). exact E.
Qed.
Lemma on_nul : forall m s, on_list m (Vint Int.zero) s -> False.
Proof. intros m s H. inversion H. Qed.

(* what LST gives: a listed surface is static, so it names NULL; and nbd *)
Lemma LST_nil : forall (ge : genv) (m : mem), LST ge m -> st0 ge m -> names ge m (fun x => x = Vint Int.zero).
Proof.
  intros ge m (P & no & so & bnp & bsp & bna & bsa & bdp & LY & Np & Snp & Ssp & Sna & Ssa & Sdp & L) (T1 & _) s x (hd & (id & b & o & I & Sb & Lh) & O) X.
  destruct I as [<- | [<- | []]].
  - rewrite (T1 b o hd s Sb Lh O) in X. injection X as <-. reflexivity.
  - exfalso. assert (b = bdp) by (change (Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b) in Sb; congruence). subst b. cbn [Mem.loadv] in Lh.
    assert (Ph : phead ge SL._gDynamicSurfacePartition bdp) by (split; [ cbn; auto | exact Sdp ]).
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bdp _ hd Ph Lh) as (ns & ss & K & Hn & _).
    pose proof (on_nl _ _ (lay0 no so LY) _ _ _ _ K s O) as Is. pose proof (l_lo _ _ _ _ _ _ _ _ _ _ _ _ _ L _ hd ns ss Lh K) as Lo.
    destruct K as [| o1 ns s1 ss nx N A B K]; [ destruct Is | ]. pose proof (Hn _ (or_introl eq_refl)). pose proof (Lo _ (or_introl eq_refl)). lia.
Qed.
Lemma LST_nbd : forall (ge : genv) (m : mem), LST ge m -> nbd ge m.
Proof.
  intros ge m (P & no & so & bnp & bsp & bna & bsa & bdp & LY & Np & Snp & Ssp & Sna & Ssa & Sdp & L) bna1 bsa1 n1 a1 S1 S2 R1 R2 L1 L2.
  rewrite Sna in S1. injection S1 as <-. rewrite Ssa in S2. injection S2 as <-.
  rewrite (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) in L1. rewrite (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L) in L2. change OW.NN with 2908 in L1. change OW.NS with 1352 in L2.
  assert (E1 : 2908 = n1) by (apply (irep 2908 n1 7000); [ lia | lia | lia | congruence ]). assert (E2 : 1352 = a1) by (apply (irep 1352 a1 2300); [ lia | lia | lia | congruence ]). lia.
Qed.
(* LST reads the counters, the pointers, the partitions and the pool's block *)
Definition lst_ids : list ident := SL._gSurfaceNodesAllocated :: SL._gSurfacesAllocated :: SL._sSurfaceNodePool :: SL._sSurfacePool :: FloorList.part_ids.
Lemma LST_same : forall (ge : genv) (m m' : mem), Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall id b z, In id lst_ids -> Genv.find_symbol ge id = Some b -> Mem.load Mint32 m' b z = Mem.load Mint32 m b z) ->
  (forall b no bnp, Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr b no) -> forall z, Mem.load Mint32 m' b z = Mem.load Mint32 m b z) ->
  LST ge m -> LST ge m'.
Proof.
  intros ge m m' N Kg Kp (P & no & so & bnp & bsp & bna & bsa & bdp & LY & Np & Snp & Ssp & Sna & Ssa & Sdp & [L1 L2 L3 L4 L5 L6 L7 L8]).
  exists P, no, so, bnp, bsp, bna, bsa, bdp. repeat (split; [ assumption | ]). pose proof (Kp P no bnp Snp L1) as KP.
  assert (KH : forall id bp z, phead ge id bp -> Mem.load Mint32 m' bp z = Mem.load Mint32 m bp z) by (intros id bp z (I & S); apply (Kg id bp z); [ right; right; right; right; exact I | exact S ]).
  assert (Up : forall hd ns ss, nl P no m hd ns ss -> nl P no m' hd ns ss) by (intros hd ns ss K; apply (nl_ext P no m m' hd ns ss K); intros; split; apply KP).
  constructor.
  - rewrite (Kg _ _ _ (or_intror (or_intror (or_introl eq_refl))) Snp). exact L1.
  - rewrite (Kg _ _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) Ssp). exact L2.
  - rewrite (Kg _ _ _ (or_introl eq_refl) Sna). exact L3.
  - rewrite (Kg _ _ _ (or_intror (or_introl eq_refl)) Ssa). exact L4.
  - intros id bp z hd Ph L. rewrite (KH id bp z Ph) in L. destruct (L5 id bp z hd Ph L) as (ns & ss & K & A). exists ns, ss. exact (conj (Up _ _ _ K) A).
  - intros z hd ns ss L K. rewrite (KH SL._gDynamicSurfacePartition bdp z (conj (or_intror (or_introl eq_refl)) Sdp)) in L.
    destruct (L5 SL._gDynamicSurfacePartition bdp z hd (conj (or_intror (or_introl eq_refl)) Sdp) L) as (ns1 & ss1 & K1 & _).
    destruct (nl_det _ _ _ _ _ _ (Up _ _ _ K1) _ _ K) as (-> & ->). exact (L6 z hd ns1 ss1 L K1).
  - exact (Plt_Ple_trans _ _ _ L7 N).
  - intros id bp Ph. exact (Plt_Ple_trans _ _ _ (L8 id bp Ph) N).
Qed.

Section G.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 2908 <= lo.

Lemma sobj_at : forall m i, 0 <= i < 2300 -> sobj m (srf_at P so i) = Mem.load Mint32 m P (S0 + 48 * i + 44).
Proof.
  intros m i Hi. pose proof (lay no so LY) as Hl. unfold srf_at, sobj. cbn [Mem.loadv]. f_equal.
  rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
    rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia.
Qed.
Lemma slot_sobj : forall m m' i, same_slot P so m m' i -> sobj m' (srf_at P so i) = sobj m (srf_at P so i).
Proof. intros m m' i KE. unfold srf_at, sobj. apply KE; cbn [size_chunk]; lia. Qed.

Section ONE.
Variables (X : reg) (m m' : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z).
Hypothesis AX : apart ge P X.
Hypothesis Rn : lo <= n /\ n' <= 7000.
Hypothesis Ra : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m' n n' a a' obj c.

Lemma nx : forall z, ~ X P z.
Proof. intros z I. exact (proj1 (AX _ _ I) eq_refl). Qed.
Lemma gr_nm : forall Q : val -> Prop, (a < a' -> Q obj) -> names ge m Q -> names ge m' Q.
Proof.
  intros Q Ho Old s x O E.
  refine (grew_per ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo (fun m s => forall x, sobj m s = Some x -> Q x) X m m' n n' a a' obj c
    nx (proj2 Rn) (proj1 Ra) (proj2 Ra) L Gr _ _ (fun s O x => Old s x O) s O x E).
  - intros i Hi KE K y Ey. rewrite (slot_sobj m m' i KE) in Ey. exact (K y Ey).
  - intros i Hi _ y Ey. rewrite sobj_at in Ey by lia. rewrite (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr i Hi) in Ey. injection Ey as <-. apply Ho. lia.
Qed.
Lemma cell_same : forall g b z, Genv.find_symbol ge g = Some b -> In g ldr -> b <> bna -> b <> bsa -> b <> bdp -> Mem.valid_block m b ->
  Mem.load Mint32 m' b z = Mem.load Mint32 m b z.
Proof.
  intros g b z S I N1 N2 N3 V. apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) V).
  intros i _ [F | F]; [ exact (far_Fld P no so bna bsa bdp lo _ _ _ _ _ _ (conj (Gl _ _ S) (conj N1 (conj N2 N3))) F) | exact (proj2 (AX _ _ F) g I S) ].
Qed.
Lemma ne2 : forall g h b1 b2, Genv.find_symbol ge g = Some b1 -> Genv.find_symbol ge h = Some b2 -> Pos.eqb g h = false -> b1 <> b2.
Proof. intros g h b1 b2 A B N ->. pose proof (Genv.genv_vars_inj ge _ _ A B) as E. subst h. rewrite Pos.eqb_refl in N. discriminate N. Qed.

(* a static list is as it was *)
Lemma stat_same : forall bst z hd', sns ge m -> Genv.find_symbol ge SC._gStaticSurfacePartition = Some bst -> Mem.load Mint32 m' bst z = Some hd' ->
  Mem.load Mint32 m bst z = Some hd' /\ exists ns ss, nl P no m hd' ns ss /\ nl P no m' hd' ns ss
    /\ (forall y, In y ns -> y < N0 + 8 * 2908) /\ (forall s, In s ss -> srf P so a s) /\ (forall s, In s ss -> srf P so 1352 s).
Proof.
  intros bst z hd' SN Sst Lz.
  assert (Ph : phead ge SC._gStaticSurfacePartition bst) by (split; [ cbn; auto | exact Sst ]).
  rewrite (cell_same SC._gStaticSurfacePartition bst z Sst) in Lz;
    [ | apply ldr_part; cbn; auto | exact (ne2 _ _ _ _ Sst Sna eq_refl) | exact (ne2 _ _ _ _ Sst Ssa eq_refl) | exact (ne2 _ _ _ _ Sst Sdp eq_refl)
      | exact (l_vp _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ Ph) ].
  split; [ exact Lz | ]. destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bst z hd' Ph Lz) as (ns & ss & K & _ & J).
  destruct (SN bst bnp bsp P no so z hd' ns ss Sst Snp Ssp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) Lz K) as (B & B2).
  exists ns, ss. split; [ exact K | split; [ | split; [ exact B | exact (conj J B2) ] ] ].
  apply (nl_ext P no m m' hd' ns ss K). intros y Iy. pose proof (B y Iy) as By.
  destruct (proj1 (in_np_iff no (lay0 no so LY) y) (nl_np P no m hd' ns ss K y Iy)) as (k & Hk & Ey).
  pose proof (lay no so LY) as Hl.
  split; apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)); cbn [size_chunk];
    (intros i Hi [[(E & _) | [(E & _) | [(_ & Q) | [(j & Hj & (_ & Q)) | [(_ & Q) | (E & _)]]]]] | F];
      [ exact (Gl _ _ Sna (eq_sym E)) | exact (Gl _ _ Ssa (eq_sym E)) | lia | lia | lia | exact (Gl _ _ Sdp (eq_sym E)) | exact (nx _ F) ]).
Qed.
Lemma old_slot : forall s, srf P so a s -> sobj m' s = sobj m s.
Proof.
  intros s (i & Hi & ->). pose proof (lay no so LY) as Hl. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
  change (Vptr P (Ptrofs.repr (S0 + 48 * i))) with (srf_at P so i). rewrite !sobj_at by lia.
  apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)); cbn [size_chunk].
  intros y Hy [[(E & _) | [(E & _) | [(_ & Q) | [(j & Hj & (_ & Q)) | [(_ & Q) | (E & _)]]]]] | F];
    [ exact (Gl _ _ Sna (eq_sym E)) | exact (Gl _ _ Ssa (eq_sym E)) | lia | lia | lia | exact (Gl _ _ Sdp (eq_sym E)) | exact (nx _ F) ].
Qed.
Lemma gr_st0 : st0 ge m /\ sns ge m -> st0 ge m' /\ sns ge m'.
Proof.
  intros ((A & B) & SN). split; [ split | ].
  - intros b o hd s Sb Lh O. cbn [Mem.loadv] in Lh. destruct (stat_same b _ hd SN Sb Lh) as (Lh0 & ns & ss & K & K' & _ & J & _).
    pose proof (on_nl _ _ (lay0 no so LY) _ _ _ _ K' s O) as Is. rewrite (old_slot s (J s Is)).
    exact (A b o hd s Sb Lh0 (nl_on _ _ (lay0 no so LY) _ _ _ _ K s Is)).
  - intros b o hd s Sb Lh O. assert (E : b = bdp) by (change (Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b) in Sb; congruence). subst b.
    assert (D : hd_cell o \/ ~ hd_cell o).
    { unfold hd_cell. destruct (Z.eq_dec (o mod 8) 0); destruct (Z_lt_dec o 6144); destruct (Z_le_dec 0 o); tauto. }
    destruct D as [D | D]; [ exact D | ].
    assert (Ph : phead ge SL._gDynamicSurfacePartition bdp) by (split; [ cbn; auto | exact Sdp ]).
    assert (Al : (4 | o)) by (apply Mem.load_valid_access in Lh; exact (proj2 Lh)).
    assert (Lh0 : Mem.load Mint32 m bdp o = Some hd).
    { rewrite <- Lh. symmetry. apply (fr_load _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) (l_vp _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ Ph)).
      cbn [size_chunk]. intros i Hi [[(E & _) | [(E & _) | [(E & _) | [(j & _ & (E & _)) | [(E & _) | (_ & j & Hj & Q)]]]]] | F].
      - exact (ne2 _ _ _ _ Sdp Sna eq_refl E).
      - exact (ne2 _ _ _ _ Sdp Ssa eq_refl E).
      - exact (Gl _ _ Sdp E).
      - exact (Gl _ _ Sdp E).
      - exact (Gl _ _ Sdp E).
      - destruct Al as (q & Eq). apply D. unfold hd_cell. rewrite Eq in *. assert (q = 2 * j) by lia. subst q.
        split; [ | lia ]. replace (2 * j * 4) with (j * 8) by lia. apply Z.mod_mul. lia.
      - exact (proj2 (AX _ _ F) _ (ldr_part _ (proj1 Ph)) Sdp). }
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bdp _ hd Ph Lh0) as (ns & ss & K & _ & _).
    destruct K as [| o1 ns s1 ss nx1 N1 L1 L2 K]; [ exfalso; exact (on_nul _ _ O) | ].
    refine (B bdp o _ s1 Sb Lh0 (nl_on _ _ (lay0 no so LY) _ _ _ _ (nl_cons P no m o1 ns s1 ss nx1 N1 L1 L2 K) s1 (or_introl eq_refl))).
  - intros bst bnp1 bsp1 P1 no1 so1 z hd ns ss Sst Snp1 Ssp1 Lnp Lsp Lz K.
    rewrite Snp in Snp1. injection Snp1 as <-. rewrite Ssp in Ssp1. injection Ssp1 as <-.
    rewrite (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) in Lsp. injection Lsp as _ <-.
    rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) in Lnp. injection Lnp as <- <-.
    destruct (stat_same bst z hd SN Sst Lz) as (_ & ns1 & ss1 & _ & K1 & B1 & _ & B2). destruct (nl_det _ _ _ _ _ _ K1 _ _ K) as (-> & ->). exact (conj B1 B2).
Qed.
Lemma gr_nbd : nbd ge m -> nbd ge m'.
Proof.
  intros B bna1 bsa1 n1 a1 S1 S2 R1 R2 L1 L2. rewrite Sna in S1. injection S1 as <-. rewrite Ssa in S2. injection S2 as <-.
  pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
  pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as L'.
  rewrite (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L') in L1. rewrite (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L') in L2.
  assert (E1 : n' = n1) by (apply (irep n' n1 7000); [ lia | lia | lia | congruence ]). assert (E2 : a' = a1) by (apply (irep a' a1 2300); [ lia | lia | lia | congruence ]).
  pose proof (B bna bsa n a Sna Ssa ltac:(lia) ltac:(lia) (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L)). lia.
Qed.
Lemma nl_hd : forall v ns ss, nl P no m v ns ss -> forall v' ss', nl P no m' v' ns ss' -> v = v'.
Proof.
  intros v ns ss K v' ss' K'. destruct K as [| o ns1 s1 ss1 nx1 N1 L1 L2 K1]; [ inversion K'; reflexivity | ]. inversion K' as [| o' ns1' s1' ss1' nx1' N1' L1' L2' K1' E1 E2 E3]. subst.
  match goal with H : Ptrofs.unsigned _ = Ptrofs.unsigned _ |- _ => apply (f_equal Ptrofs.repr) in H; rewrite !Ptrofs.repr_unsigned in H; rewrite H; reflexivity end.
Qed.
Lemma nl_bk : forall m0 b o ns ss, nl P no m0 (Vptr b o) ns ss -> b = P.
Proof. intros m0 b o ns ss K. inversion K. congruence. Qed.
Lemma topl_nl : forall X0 Z f Ys hd, FloorTop.topl X0 Z f Ys m hd -> forall ns ss, nl P no m hd ns ss -> nl P no m' hd ns ss ->
  (forall s, In s ss -> FloorTop.same_s P m m' s) -> FloorTop.topl X0 Z f Ys m' hd.
Proof.
  assert (AD : forall on d, OW.in_np no (Ptrofs.unsigned on) = true -> d = 0 \/ d = 4 -> Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d)) = Ptrofs.unsigned on + d).
  { intros on d N Hd. pose proof (OW.in_np_lim _ _ N) as Sm. destruct (OW.in_np_spec _ _ N) as (_ & N2). pose proof (Ptrofs.unsigned_range on). apply OW.uadd_small; unfold OW.SNODE_SZ in *; lia. }
  intros X0 Z f Ys hd T. induction T as [bn on s Ls O Ps | bn on s nx Ls Ln O T IH]; intros ns ss K K' Sm; pose proof (nl_bk _ _ _ _ _ K) as EB; subst bn; inversion K as [| o ns1 s1 ss1 nx1 N1 L1 L2 K1]; subst; inversion K' as [| o' ns1' s1' ss1' nx1' N1' L1' L2' K1']; subst;
    cbn [Mem.loadv] in Ls; change SN_SURF with 4 in *; change SN_NEXT with 0 in *; rewrite (AD on 4 N1 (or_intror eq_refl)) in Ls; rewrite Ls in L1; injection L1 as <-;
    pose proof (Sm s (or_introl eq_refl)) as Q.
  - apply FloorTop.tl_here with s; [ cbn [Mem.loadv]; change SN_SURF with 4; rewrite (AD on 4 N1 (or_intror eq_refl)); exact L1'
      | exact (FloorTop.only_keep _ _ _ _ _ _ _ Q O) | intros Y I; exact (FloorTop.pass_keep _ _ _ _ _ _ _ Q (Ps Y I)) ].
  - cbn [Mem.loadv] in Ln. rewrite (AD on 0 N1 (or_introl eq_refl)), Z.add_0_r, L2 in Ln. injection Ln as ->.
    assert (E : nx1' = nx) by (symmetry; exact (nl_hd _ _ _ K1 _ _ K1')).
    apply FloorTop.tl_next with s nx1'; [ cbn [Mem.loadv]; change SN_SURF with 4; rewrite (AD on 4 N1 (or_intror eq_refl)); exact L1'
      | cbn [Mem.loadv]; change SN_NEXT with 0; rewrite (AD on 0 N1 (or_introl eq_refl)), Z.add_0_r; exact L2' | exact (FloorTop.only_keep _ _ _ _ _ _ _ Q O) | ].
    subst nx1'. exact (IH ns1 ss1 K1 K1' (fun s0 I => Sm s0 (or_intror I))).
Qed.
Lemma gr_ctop : st0 ge m /\ sns ge m -> forall X Z f Ys z, FloorTop.ctop X Z f Ys z ge m -> FloorTop.ctop X Z f Ys z ge m'.
Proof.
  intros (_ & SN) X0 Z f Ys z (bp & hd & Sb & Lh & T).
  assert (Ph : phead ge SC._gStaticSurfacePartition bp) by (split; [ cbn; auto | exact Sb ]).
  assert (Lh' : Mem.load Mint32 m' bp z = Some hd).
  { rewrite (cell_same SC._gStaticSurfacePartition bp z Sb); [ exact Lh | apply ldr_part; cbn; auto | exact (ne2 _ _ _ _ Sb Sna eq_refl) | exact (ne2 _ _ _ _ Sb Ssa eq_refl) | exact (ne2 _ _ _ _ Sb Sdp eq_refl)
      | exact (l_vp _ _ _ _ _ _ _ _ _ _ _ _ _ L _ _ Ph) ]. }
  destruct (stat_same bp z hd SN Sb Lh') as (_ & ns & ss & K & K' & _ & J & _). exists bp, hd. split; [ exact Sb | split; [ exact Lh' | ] ].
  apply (topl_nl X0 Z f Ys hd T ns ss K K'). intros s I. destruct (J s I) as (i & Hi & ->).
  exists (Ptrofs.repr (S0 + 48 * i)). split; [ reflexivity | ].
  exact (SurfRel.old_slot ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo X m m' n n' a a' a' obj c AX ltac:(lia) ltac:(lia) L Gr i Hi).
Qed.
Theorem grew_sm : (SurfRel.SEP ge m -> SurfRel.SEP ge m' /\ SurfRel.WR ge m m') -> SM ge obj m m'.
Proof. intros W. constructor; [ intros Q Ho; exact (gr_nm Q (fun _ => Ho)) | exact gr_st0 | exact gr_nbd | exact W | exact gr_ctop ]. Qed.
End ONE.

Section QUIET.
Variables (F : reg) (m m' : mem) (n a : Z).
Hypothesis Hn : lo <= n <= 7000.
Hypothesis Ha : 0 <= a <= 2300.
Hypothesis AX : apart ge P F.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis H : fr F m m'.
Theorem quiet_sm : forall obj, SM ge obj m m'.
Proof.
  intros obj. pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo F m m' n a obj (fun _ => 0) (proj1 Hn) AX L H) as Gr.
  apply (grew_sm F m m' n n a a obj (fun _ => 0) AX Hn Ha L Gr). intros S.
  apply (SurfRel.wr_adds ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo F m m' n n a a a obj (fun _ => 0) AX ltac:(lia) ltac:(lia) L Gr (fun _ => False)); [ | intros t [] | intros; lia ].
  apply (SurfAdds.quiet_adds ge P no so LY bnp bsp bna bsa bdp lo (fun _ => False) F m m' n a AX L H). exact (S bnp bdp P no Snp Sdp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
Qed.
Theorem quiet_nm : forall Q : val -> Prop, names ge m Q -> names ge m' Q.
Proof.
  intros Q. pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo F m m' n a (Vint Int.zero) (fun _ => 0) (proj1 Hn) AX L H) as Gr.
  apply (gr_nm F m m' n n a a (Vint Int.zero) (fun _ => 0) AX Hn Ha L Gr). intros. lia.
Qed.
End QUIET.
End G.
