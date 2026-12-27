(* ======================================================================= *)
(* HoldClear.v -- clear_dynamic_surfaces and two debug calls keep clause H   *)
(* (HoldFrame's Hclear, two thirds of Hdebug).  Not used by a capstone.      *)
(*   h_clear   time stop on: nothing changes and S1 is already there; off:   *)
(*             every dynamic list is empty after it, so a listed surface is  *)
(*             static and names no slot (stat0)                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load debug.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep ClearRun DebugKeep CollWalk RenderAnim FrameCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require SurfLists SurfLeaves SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require SurfStage LidSurf SurfMore.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.
Module SL := surface_load.

Section CL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation Pj f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Notation fblk := (HF.fblk lp SafeB).

Lemma no_list0 : forall m s, ~ on_list m (Vint Int.zero) s.
Proof. intros m s H. inversion H. Qed.
Lemma S1_of_empty : forall m, HF.stat0 lp m ->
  (forall b o hd, Genv.find_symbol G SL._gDynamicSurfacePartition = Some b -> HF.hd_cell o -> Mem.load Mint32 m b o = Some hd -> hd = Vint Int.zero) ->
  HF.S1 lp pool la m.
Proof.
  intros m ((T1 & T2) & _) E s x (hd & (id & b & o & I & Sb & L) & O) X. left. destruct I as [<- | [<- | []]].
  all: first [ rewrite (T1 b o hd s Sb L O) in X; injection X as <-; reflexivity
             | exfalso; pose proof (E b _ hd Sb (T2 b _ hd s Sb L O) L) as ->; exact (no_list0 m s O) ].
Qed.

(* what SurfStage.clear_lst asks, from the pools' row and stat0 *)
Lemma stat_of : forall m P no so bst bdp bsp bnp, OW.pool_lay no so -> HF.stat0 lp m ->
  (forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd -> exists l, OW.swalk P no m OW.SFUEL hd = Some l) ->
  Genv.find_symbol G HF.SC._gStaticSurfacePartition = Some bst -> Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp ->
  Genv.find_symbol G SL._sSurfacePool = Some bsp -> Genv.find_symbol G SL._sSurfaceNodePool = Some bnp ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> SurfStage.stat_ok P no so bdp bst m.
Proof.
  intros m P no so bst bdp bsp bnp LY ((_ & T2) & Sn) W Sst Sdp Ssp Snp Lsp Lnp. pose proof (SurfLeaves.lay0 no so LY) as Y0.
  constructor; intros z hd L.
  - destruct (W _ bst z hd (or_introl eq_refl) Sst L) as (l & Wl). destruct (SurfLists.swalk_nl P no Y0 m _ hd l Wl) as (ns & K).
    destruct (Sn bst bnp bsp P no so z hd ns l Sst Snp Ssp Lnp Lsp L K) as (A & B). exists ns, l. exact (conj K (conj A B)).
  - destruct (W _ bdp z hd (or_intror (or_introl eq_refl)) Sdp L) as (l & Wl). destruct (SurfLists.swalk_nl P no Y0 m _ hd l Wl) as (ns & K).
    destruct K as [| o ns s ss nx I A B K]; [ right; reflexivity | left ].
    destruct (T2 bdp z _ s Sdp L (LidSurf.nl_on P no Y0 _ _ _ _ (SurfLists.nl_cons P no m o ns s ss nx I A B K) s (or_introl eq_refl))) as (M8 & R).
    exists (z / 8). pose proof (Z.div_mod z 8 ltac:(lia)). lia.
Qed.
Lemma clear_LST : forall m t m' vr, RenderKeep.phiw lp bm m -> OW.obj_w G bm m -> HF.stat0 lp m -> OW.tsa G m = false ->
  eval_funcall function_entry2 G m (Internal SL.f_clear_dynamic_surfaces) [] t m' vr -> SurfMore.LST G m'.
Proof.
  intros m t m' vr Ph O St0 Ts Ev. pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & (bsp & Ssp & Lsp) & (bnp & Snp & Lnp) & LY & W).
  destruct Ph as (_ & _ & _ & (Gn & (d & FWF) & _) & _).
  pose proof (ClosedFrame.cf_reach _ m (FfWorld.ff_HC _ _ _ _ FWF) _ _ _ _ _ (FfWorld.ff_HS _ _ _ _ FWF _ _ Snp) Lnp) as RP.
  assert (VP : Mem.valid_block m P).
  { destruct (plt P (Mem.nextblock m)) as [V | V]; [ exact V | exfalso; apply RP; exact (Mem.mi_freeblocks _ _ _ (proj2 (FfWorld.ff_HC _ _ _ _ FWF)) P V) ]. }
  assert (GV : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b).
  { intros g b Sb. pose proof (Genv.genv_symb_range _ _ Sb) as R. unfold Mem.valid_block, Plt, Ple in *. lia. }
  assert (Gl : forall x b, Genv.find_symbol G x = Some b -> b <> P).
  { intros x b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as R. unfold Plt, Ple in *. lia. }
  pose proof (linked12_LO_surface_load lp H12) as LO.
  destruct (linkorder_resolves_symbol lp SL.prog SL._gSurfaceNodesAllocated _ LO eq_refl) as (bna & Sna).
  destruct (linkorder_resolves_symbol lp SL.prog SL._gSurfacesAllocated _ LO eq_refl) as (bsa & Ssa).
  destruct (linkorder_resolves_symbol lp SL.prog SL._gDynamicSurfacePartition _ LO eq_refl) as (bdp & Sdp).
  destruct (linkorder_resolves_symbol lp SL.prog SL._gStaticSurfacePartition _ LO eq_refl) as (bst & Sst).
  exists P, no, so, bnp, bsp, bna, bsa, bdp. repeat (split; [ assumption | ]).
  apply (SurfStage.clear_lst G (ClearKeep.cenv_G lp H12) P no so bnp bsp bna bsa bdp bst Snp Ssp Sna Ssa Sdp Sst Gl (ClearKeep.csp_G lp H12) m t m' vr Ts); try assumption.
  - exact (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C).
  - apply (stat_of m P no so bst bdp bsp bnp LY St0); try assumption.
    intros id bp z hd I Sb L. destruct (W id bp z hd I Sb L) as (l & Wl & _). exists l. exact Wl.
Qed.

(* and what the step leaves alone, for the facts beside clause H (HoldEx) *)
Definition clr3 : list ident := [SL._gSurfacesAllocated; SL._gSurfaceNodesAllocated; SL._gDynamicSurfacePartition].
Definition clr_same (m m' : mem) : Prop := HoldSame.SV lp pool m m' /\ HoldSame.SF lp m m'
  /\ forall id b, existsb (Pos.eqb id) clr3 = false -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Theorem h_clear2 : forall bf fd m vargs t m' vr, Genv.find_symbol G OLP._clear_dynamic_surfaces = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  HF.AA lp bm bc oc0 SafeB Sb m /\ HH Sb m -> eval_funcall function_entry2 G m fd vargs t m' vr -> HH Sc m' /\ (m' = m \/ clr_same m m').
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & H) Ev. cbn [HF.AA] in HA.
  rewrite (OP.fun_of lp _ _ _ (linked12_LO_surface_load lp H12) ClearKeep.dm_cds bf fd Sf Ff) in Ev.
  pose proof (OP.funcall_nil_args G m SL.f_clear_dynamic_surfaces vargs t m' vr eq_refl Ev) as Va. subst vargs.
  assert (Cv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co) by exact (ClearKeep.cenv_G lp H12).
  assert (Up : HH Sb m' -> HF.S1 lp pool la m' -> (OW.tsa G m' = false -> SurfMore.LST G m') -> HH Sc m') by (intros (C & B & T & _) S Y; exact (conj C (conj B (conj T (conj S Y))))).
  assert (Ls : OW.tsa G m = false -> SurfMore.LST G m') by (intros Ts; exact (clear_LST m t m' vr (pj_ph lp bm bc oc0 SafeB _ m HA) (pj_ow lp bm bc oc0 SafeB _ m HA) (proj1 (proj2 (proj1 H))) Ts Ev)).
  destruct (ClearRun.cds_run G Cv (ClearKeep.csp_G lp H12) m t m' vr Ev) as [(-> & bts & x & Sb & L & N) | (bns & bsa & v1 & w1 & m1 & bnn & bna & v2 & w2 & m2 & bdp & S1a & S2 & L1 & C1 & St1 & S3 & S4 & L2 & C2 & St2 & S5 & D)].
  - split; [ | left; reflexivity ]. apply Up; [ exact H | | exact Ls ]. destruct H as (_ & _ & _ & [X | X]); [ exact X | exfalso ].
    unfold OW.tsa in X. rewrite Sb, L, N in X. discriminate X.
  - destruct D as (Nb & _ & U & Z0 & _). pose proof (pj_ow lp bm bc oc0 SafeB _ m HA) as O. pose proof (pj_ph lp bm bc oc0 SafeB _ m HA) as Ph.
    set (W := fun b => b = bsa \/ b = bna \/ b = bdp).
    assert (Gb : forall b, W b -> Plt b (Genv.genv_next G)) by (intros b [-> | [-> | ->]]; eapply Genv.genv_symb_range; eassumption).
    assert (K2 : forall ch b z, b <> bsa -> b <> bna -> Mem.load ch m2 b z = Mem.load ch m b z).
    { intros ch b z N1 N2. rewrite (Mem.load_store_other _ _ _ _ _ _ St2) by (left; exact N2). apply (Mem.load_store_other _ _ _ _ _ _ St1). left. exact N1. }
    assert (Gm2 : Ple (Genv.genv_next G) (Mem.nextblock m2)).
    { rewrite (Mem.nextblock_store _ _ _ _ _ _ St2), (Mem.nextblock_store _ _ _ _ _ _ St1). exact (proj1 (proj1 (proj2 (proj2 (proj2 Ph))))). }
    (* the clear's own stores: a load the cleared cells do not meet *)
    assert (Kc : forall ch b z v, Mem.load ch m' b z = Some v -> (forall i, z <= i < z + size_chunk ch -> ClearRun.cl_keep bdp 768 b i) -> Mem.load ch m2 b z = Some v).
    { intros ch b z v L Q. rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact Q ].
      apply Mem.load_valid_access in L. unfold Mem.valid_block. rewrite <- Nb. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ exact L | constructor ]. }
    assert (K : forall ch b z, ~ W b -> Mem.load ch m' b z = Mem.load ch m b z).
    { intros ch b z N. assert (N3 : b <> bdp) by (intros ->; apply N; right; right; reflexivity).
      rewrite <- (K2 ch b z) by (intros ->; apply N; unfold W; auto).
      destruct (plt b (Mem.nextblock m2)) as [V | V].
      - apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. left. exact N3.
      - assert (Bad : forall mx, Mem.nextblock mx = Mem.nextblock m2 -> Mem.load ch mx b z = None).
        { intros mx E. destruct (Mem.load ch mx b z) eqn:L; [ exfalso; apply V | reflexivity ]. rewrite <- E.
          apply Mem.load_valid_access in L. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ exact L | constructor ]. }
        rewrite (Bad m' Nb), (Bad m2 eq_refl). reflexivity. }
    assert (Dy : forall b, Ple (Genv.genv_next G) b -> ~ W b) by (intros b N X; pose proof (Gb b X); unfold Ple, Plt in *; lia).
    assert (Ne : forall id b, existsb (Pos.eqb id) [SL._gSurfacesAllocated; SL._gSurfaceNodesAllocated; SL._gDynamicSurfacePartition] = false -> Genv.find_symbol G id = Some b -> ~ W b).
    { intros id b E Sb. assert (Q : forall j bj, In j [SL._gSurfacesAllocated; SL._gSurfaceNodesAllocated; SL._gDynamicSurfacePartition] -> Genv.find_symbol G j = Some bj -> b <> bj).
      { intros j bj Ij Sj ->. pose proof (Genv.genv_vars_inj G _ _ Sb Sj) as X. subst j.
        assert (X : existsb (Pos.eqb id) [SL._gSurfacesAllocated; SL._gSurfaceNodesAllocated; SL._gDynamicSurfacePartition] = true) by (apply existsb_exists; exists id; split; [ exact Ij | apply Pos.eqb_refl ]).
        rewrite X in E. discriminate E. }
      intros [X | [X | X]]; revert X; [ apply (Q _ _ (or_introl eq_refl) S2) | apply (Q _ _ (or_intror (or_introl eq_refl)) S4) | apply (Q _ _ (or_intror (or_intror (or_introl eq_refl))) S5) ]. }
    (* a head cell reads NULL *)
    assert (Hz : forall o hd, HF.hd_cell o -> Mem.load Mint32 m' bdp o = Some hd -> hd = Vint Int.zero).
    { intros o hd (M8 & Lt) L. pose proof (Z.div_mod o 8 ltac:(lia)) as DM.
      rewrite M8 in DM. replace o with (8 * (o / 8)) in L by lia. rewrite Z0 in L by lia. injection L as <-. reflexivity. }
    destruct (off_sv lp bm Hbm_sym pool Hp W m m' K) as (S & Gp & Gm).
    { intros id b I Sb. apply (Ne id b); [ | exact Sb ]. pose proof (proj1 (forallb_forall (fun j => negb (existsb (Pos.eqb j) [SL._gSurfacesAllocated; SL._gSurfaceNodesAllocated; SL._gDynamicSurfacePartition])) hid0) ltac:(vm_compute; reflexivity) id I) as Q.
      cbv beta in Q. apply negb_true_iff in Q. exact Q. }
    { exact (Ne MS bm ltac:(vm_compute; reflexivity) Hbm_sym). }
    { intros bg b o Sg L. exact (Dy b (cam_dyn lp bm m Ph bg b o Sg L)). }
    assert (F : SF lp m m').
    { apply (sf_mk lp bm m m' O).
      - intros id b z I Sb. apply K. apply (Ne id b); [ | exact Sb ]. destruct I as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
      - intros P no (bg & Sg & L) ch z _. exact (K ch P z (Dy P (pool_dyn lp bm m O bg P no Sg L))).
      - intros id b o hd I Sb L. destruct I as [<- | [<- | []]].
        all: first [ left; rewrite <- (K _ _ _ (Ne HF.SC._gStaticSurfacePartition b ltac:(vm_compute; reflexivity) Sb)); exact L | idtac ].
        assert (b = bdp) by (change (Genv.find_symbol G SL._gDynamicSurfacePartition = Some b) in Sb; congruence). subst b.
        destruct (Z.eq_dec (o mod 8) 0) as [M8 | M8]; [ destruct (zlt o 6144) as [Lt | Ge]; [ destruct (zle 0 o) as [Ge | Lt0] | ] | ].
        + right. intros s Ol. rewrite (Hz o hd (conj M8 (conj Ge Lt)) L) in Ol. exact (no_list0 m' s Ol).
        + left. rewrite <- (K2 Mint32 bdp) by (first [ intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S2) as X; vm_compute in X; discriminate X | intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S4) as X; vm_compute in X; discriminate X ]).
          apply (Kc _ _ _ _ L). intros i Hi. right. cbn [size_chunk] in Hi. pose proof (Z.div_mod o 8 ltac:(lia)). lia.
        + left. rewrite <- (K2 Mint32 bdp) by (first [ intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S2) as X; vm_compute in X; discriminate X | intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S4) as X; vm_compute in X; discriminate X ]).
          apply (Kc _ _ _ _ L). intros i Hi. right. cbn [size_chunk] in Hi. lia.
        + left. rewrite <- (K2 Mint32 bdp) by (first [ intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S2) as X; vm_compute in X; discriminate X | intros X; subst; pose proof (Genv.genv_vars_inj G _ _ S5 S4) as X; vm_compute in X; discriminate X ]).
          apply (Kc _ _ _ _ L). intros i Hi. right. cbn [size_chunk] in Hi. intros (_ & J).
          pose proof (Mem.load_valid_access _ _ _ _ _ L) as (_ & Al). cbn [align_chunk] in Al. destruct Al as (q & Al). rewrite Al in *.
          pose proof (Z.div_mod (q * 4) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (q * 4) 8 ltac:(lia)). pose proof (Z.div_mod i 8 ltac:(lia)). pose proof (Z.mod_pos_bound i 8 ltac:(lia)). lia. }
    destruct (hh_view lp bm bc oc0 SafeB pool la Sb m H) as (v & V & _). destruct (view_t lp pool la Hp Hl m v V) as (T0 & _).
    assert (H' : HH Sb m').
    { apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl Sb m m' (v_time v) O S F Gp); [ intros; apply Gm | | | intros [X | X]; discriminate X | exact H ].
      - rewrite <- T0. unfold gl. destruct (Genv.find_symbol G TS) as [bt|] eqn:Sg; [ | reflexivity ]. rewrite !CM.load_eq, K; [ reflexivity | exact (Ne TS bt ltac:(vm_compute; reflexivity) Sg) ].
      - intros w0 V1. rewrite V in V1. injection V1 as <-. split; reflexivity. }
    assert (Tm : OW.tsa G m' = OW.tsa G m).
    { unfold OW.tsa. change surface_load._gTimeStopState with TS. destruct (Genv.find_symbol G TS) as [bt|] eqn:Sg; [ | reflexivity ]. rewrite K; [ reflexivity | exact (Ne TS bt ltac:(vm_compute; reflexivity) Sg) ]. }
    split; [ | right; exact (conj S (conj F (fun id b E Sb0 ch z => K ch b z (Ne id b E Sb0)))) ]. apply Up; [ exact H' | | rewrite Tm; exact Ls ]. apply S1_of_empty; [ exact (proj1 (proj2 (proj1 H'))) | ]. intros b o hd Sb Hc L. rewrite S5 in Sb. injection Sb as <-. exact (Hz o hd Hc L).
Qed.

Theorem h_clear : HF.step lp bm bc oc0 SafeB pool la Sb Sc OLP._clear_dynamic_surfaces.
Proof. intros bf fd m vargs t m' vr Sf Ff H Ev. exact (proj1 (h_clear2 bf fd m vargs t m' vr Sf Ff H Ev)). Qed.

(* ---- the debug calls that store nothing ---- *)
Theorem h_debug2 : HF.step lp bm bc oc0 SafeB pool la Sb Sb OLP._stub_debug_5 /\ HF.step lp bm bc oc0 SafeB pool la Sp Sp OLP._try_print_debug_mario_object_info.
Proof.
  split; intros bf fd m vargs t m' vr Hs Hf (HA & H) Hev.
  - rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_stub5 bf fd Hs Hf) in Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & X). cbn [debug.f_stub_debug_5 fn_body] in X. inv X. exact H.
  - rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_tp bf fd Hs Hf) in Hev.
    rewrite (DebugKeep.tp_id lp H12 _ _ _ _ _ (DebugKeep.pins_of lp bm bc oc0 SafeB m (pj_pc lp bm bc oc0 SafeB _ m HA)) Hev). exact H.
Qed.

End CL.
