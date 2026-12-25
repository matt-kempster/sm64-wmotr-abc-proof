(* ===================================================================== *)
(* SurfStage (GOAL 2): the loader's stage fact, right after the real      *)
(* clear_dynamic_surfaces (2026-12-25).  Outside a time stop the clear    *)
(* leaves SurfObj.lst with the static counts: every list of the two       *)
(* partitions is over the static nodes and surfaces, and the dynamic      *)
(* lists are empty, so they name no node below NN.  Used by nothing yet:  *)
(* the design is in SurfLocm's header.                                    *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList ClearRun.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfXf Unwired.SurfObj.
Import ListNotations.
Local Open Scope Z_scope.

Section S.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp bst : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sst : Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bst.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Hypothesis Fcl : is_fn ge SL._clear_spatial_partition SL.f_clear_spatial_partition.

(* what the static level load leaves, and nothing writes afterwards *)
Record stat_ok (m : mem) : Prop := {
  st_l : forall z hd, Mem.load Mint32 m bst z = Some hd ->
    exists ns ss, nl P no m hd ns ss /\ (forall y, In y ns -> y < N0 + 8 * OW.NN) /\ (forall s, In s ss -> srf P so OW.NS s);
  (* a head cell's second word (`surface`) is never written *)
  st_d : forall z hd, Mem.load Mint32 m bdp z = Some hd -> (exists j, 0 <= j < 768 /\ z = 8 * j) \/ hd = Vint Int.zero }.

Theorem clear_lst : forall m t m' vr, OW.tsa ge m = false -> OW.spool_ok ge m -> stat_ok m ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) ->
  Mem.valid_block m P -> (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) ->
  eval_funcall function_entry2 ge m (Internal SL.f_clear_dynamic_surfaces) [] t m' vr ->
  lst ge P no so bnp bsp bna bsa bdp OW.NN m' OW.NN OW.NS.
Proof.
  intros m t m' vr TS (P' & no' & so' & _ & _ & _ & _ & (b1 & S1 & L1) & (b2 & S2 & L2)) [Stl Std] Lsp Lnp VP GV H.
  apply (ClearRun.cds_run ge Hcenv Fcl) in H as [(_ & bts & x & Sts & Lts & Ex)
    | (bns & bsa' & v1 & w1 & m1 & bnn & bna' & v2 & w2 & m2 & bdp' & Sns & Ssa' & Lv1 & C1 & St1 & Snn & Sna' & Lv2 & C2 & St2 & Sdp' & Cl)].
  { exfalso. unfold OW.tsa in TS. change surface_load._gTimeStopState with ClearRun.SL._gTimeStopState in TS. rewrite Sts, Lts, Ex in TS. discriminate TS. }
  assert (bsa' = bsa) by (change ClearRun.SL._gSurfacesAllocated with SL._gSurfacesAllocated in Ssa'; congruence). subst bsa'.
  assert (bna' = bna) by (change ClearRun.SL._gSurfaceNodesAllocated with SL._gSurfaceNodesAllocated in Sna'; congruence). subst bna'.
  assert (bdp' = bdp) by (change ClearRun.SL._gDynamicSurfacePartition with SL._gDynamicSurfacePartition in Sdp'; congruence). subst bdp'.
  change surface_load._gNumStaticSurfaces with ClearRun.SL._gNumStaticSurfaces in S1.
  change surface_load._gNumStaticSurfaceNodes with ClearRun.SL._gNumStaticSurfaceNodes in S2.
  rewrite Sns in S1. injection S1 as <-. rewrite Snn in S2. injection S2 as <-.
  rewrite L1 in Lv1. injection Lv1 as <-. change (Some (Vint (Int.repr OW.NS)) = Some w1) in C1. injection C1 as <-.
  assert (D0 : bnn <> bsa) by exact (ne_sym ge _ _ _ _ Snn Ssa eq_refl).
  rewrite (Mem.load_store_other _ _ _ _ _ _ St1) in Lv2 by (left; exact D0).
  rewrite L2 in Lv2. injection Lv2 as <-. change (Some (Vint (Int.repr OW.NN)) = Some w2) in C2. injection C2 as <-.
  destruct Cl as (Nb & _ & U & Hz & _).
  pose proof (ne_sym ge _ _ _ _ Snp Ssa eq_refl) as D1. pose proof (ne_sym ge _ _ _ _ Ssp Ssa eq_refl) as D2. pose proof (ne_sym ge _ _ _ _ Sna Ssa eq_refl) as D3.
  pose proof (ne_sym ge _ _ _ _ Snp Sna eq_refl) as D4. pose proof (ne_sym ge _ _ _ _ Ssp Sna eq_refl) as D5. pose proof (ne_sym ge _ _ _ _ Snp Sdp eq_refl) as D6.
  pose proof (ne_sym ge _ _ _ _ Ssp Sdp eq_refl) as D7. pose proof (ne_sym ge _ _ _ _ Ssa Sdp eq_refl) as D8. pose proof (ne_sym ge _ _ _ _ Sna Sdp eq_refl) as D9.
  pose proof (ne_sym ge _ _ _ _ Sst Ssa eq_refl) as D10. pose proof (ne_sym ge _ _ _ _ Sst Sna eq_refl) as D11. pose proof (ne_sym ge _ _ _ _ Sst Sdp eq_refl) as D12.
  assert (V2 : forall b, Mem.valid_block m b -> Mem.valid_block m2 b)
    by (intros b V; eapply Mem.store_valid_block_1; [ exact St2 | ]; eapply Mem.store_valid_block_1; [ exact St1 | exact V ]).
  assert (K2 : forall ch b z, Mem.valid_block m b -> b <> bdp -> Mem.load ch m' b z = Mem.load ch m2 b z).
  { intros ch b z V N. eapply Mem.load_unchanged_on_1; [ exact U | exact (V2 b V) | ]. intros i _. left. exact N. }
  assert (K : forall ch b z, Mem.valid_block m b -> b <> bsa -> b <> bna -> b <> bdp -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros ch b z V N1 N2 N3. rewrite (K2 ch b z V N3).
    rewrite (Mem.load_store_other _ _ _ _ _ _ St2) by (left; exact N2). exact (Mem.load_store_other _ _ _ _ _ _ St1 _ _ _ (or_introl N1)). }
  assert (KP : forall ch z, Mem.load ch m' P z = Mem.load ch m P z)
    by (intros ch z; apply (K ch P z VP); intros E; [ exact (Gl _ _ Ssa (eq_sym E)) | exact (Gl _ _ Sna (eq_sym E)) | exact (Gl _ _ Sdp (eq_sym E)) ]).
  (* the dynamic partition's words are NULL *)
  assert (DZ : forall z hd, Mem.load Mint32 m' bdp z = Some hd -> hd = Vint Int.zero).
  { intros z hd L. pose proof (Mem.load_valid_access _ _ _ _ _ L) as (_ & Al). cbn [align_chunk] in Al. destruct Al as (q & ->).
    destruct (Z_lt_dec (q * 4) 0) as [O | O]; [ | destruct (Z_lt_dec (q * 4) 6144) as [O2 | O2]; [ destruct (Z.eq_dec ((q * 4) mod 8) 0) as [E | E] | ] ].
    2: { assert (Eq : q * 4 = 8 * (q * 4 / 8)) by (pose proof (Z_div_mod_eq_full (q * 4) 8); lia). rewrite Eq in L.
         rewrite Hz in L by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]). injection L as <-. reflexivity. }
    all: assert (Kq : Mem.load Mint32 m' bdp (q * 4) = Mem.load Mint32 m bdp (q * 4));
      [ rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V2 _ (GV _ _ Sdp)));
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ St2) by (left; congruence); exact (Mem.load_store_other _ _ _ _ _ _ St1 _ _ _ (or_introl (not_eq_sym D8)))
        | intros i Hi; right; cbn [size_chunk] in Hi; intros (A & B) ]
      | rewrite Kq in L; destruct (Std _ _ L) as [(j & Hj & Ej) | Ez]; [ exfalso | exact Ez ] ].
    - lia.
    - lia.
    - assert (q mod 2 = 1) by (pose proof (Z.mod_pos_bound q 2 eq_refl); pose proof (Z_div_mod_eq_full q 2);
        destruct (Z.eq_dec (q mod 2) 0); [ exfalso; apply E; replace (q * 4) with (q / 2 * 8) by lia; apply Z_mod_mult | lia ]).
      pose proof (Z_div_mod_eq_full q 2). assert (i mod 8 = i - 8 * (q / 2)) by (symmetry; apply Z.mod_unique with (q := q / 2); lia). lia.
    - apply E. rewrite Ej, Z.mul_comm. apply Z_mod_mult.
    - lia.
    - lia. }
  constructor.
  - rewrite (K Mint32 bnp 0 (GV _ _ Snp) D1 D4 D6). exact Lnp.
  - rewrite (K Mint32 bsp 0 (GV _ _ Ssp) D2 D5 D7). exact Lsp.
  - rewrite (K2 Mint32 bna 0 (GV _ _ Sna) D9), (Mem.load_store_same _ _ _ _ _ _ St2). reflexivity.
  - rewrite (K2 Mint32 bsa 0 (GV _ _ Ssa) D8), (Mem.load_store_other _ _ _ _ _ _ St2) by (left; congruence).
    rewrite (Mem.load_store_same _ _ _ _ _ _ St1). reflexivity.
  - intros id bp z hd (Hid & Hb) L. destruct Hid as [<- | [<- | []]].
    + rewrite Sst in Hb. injection Hb as <-. rewrite (K Mint32 bst z (GV _ _ Sst) D10 D11 D12) in L.
      destruct (Stl z hd L) as (ns & ss & N & A & B). exists ns, ss. split; [ | exact (conj A B) ].
      apply (nl_ext P no m); [ exact N | ]. intros y _. split; apply KP.
    + assert (bp = bdp) by (change surface_collision._gDynamicSurfacePartition with SL._gDynamicSurfacePartition in Hb; congruence). subst bp.
      rewrite (DZ _ _ L). exists [], []. split; [ apply nl_nil | split; intros ? [] ].
  - intros z hd ns ss L N y I. rewrite (DZ _ _ L) in N. inversion N; subst. destruct I.
  - unfold Mem.valid_block. rewrite Nb. exact (V2 _ VP).
  - intros id bp (_ & Hb). unfold Mem.valid_block. rewrite Nb. exact (V2 _ (GV _ _ Hb)).
Qed.
End S.
