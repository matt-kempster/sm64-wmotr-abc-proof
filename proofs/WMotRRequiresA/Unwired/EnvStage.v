(* ======================================================================= *)
(* EnvStage.v -- three clauses of BuddyEnv.buddy_env through the stages of   *)
(* HoldFrame's update_objects that are not object walks.                     *)
(*   env3      be_ptr, be_flr, be_gfx, be_rcs.  (be_file is one statement with       *)
(*             lid-t1's SavePin.sav_pin: env_mk takes it by name.)           *)
(*   KE        what a stage leaves alone: the surfaces (HoldSame.SF) and the *)
(*             words of EnvUnl.two's globals                                 *)
(*   ke_env    KE keeps env3                                                *)
(*   e_blind, e_counter, e_stores, e_tsend, e_debug2, e_mplat, e_platform,   *)
(*   e_clear, e_unload (with EnvUnl.unl_two)   the stages                   *)
(* LEFT: detect_object_collisions and reset_debug_objectinfo, whose half of  *)
(* clause H is open too: CollWalk and DebugKeep state no footprint.          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load surface_collision memory debug behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.Generic Require ClosedFrame.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop ClearRun RenderAnim RenderKeep ClearKeep MplatKeep PlatformKeep DebugKeep CollWalk FfWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldClear HoldUnl.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidUnl BuddyGeo BuddyEnv EnvUnl.
From SM64.Proofs.WMotRRequiresA.Unwired Require FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module BE := BuddyEnv.
Module BG := BuddyGeo.
Set Default Timeout 60.

Notation two := EnvUnl.two.

Section ENV.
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
Notation Pj f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Notation fblk := (HF.fblk lp SafeB).

(* ---- 1. the clauses ---- *)
Record env3 (m : mem) : Prop := {
  e3_ptr : forall bp bs, Genv.find_symbol G mario._gMarioState = Some bp -> Genv.find_symbol G level_update._gMarioStates = Some bs ->
    Mem.load Mint32 m bp 0 = Some (Vptr bs Ptrofs.zero);
  e3_flr : BE.flr1 G m;
  e3_gfx : BG.gfx_ok G m;
  e3_rcs : forall b, Genv.find_symbol G behavior_data._bhvBowserCourseRedCoinStar = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)) }.
Lemma env_of3 : forall m, BE.buddy_env G m -> env3 m.
Proof. intros m E. constructor; [ exact (BE.be_ptr _ _ E) | exact (BE.be_flr _ _ E) | exact (BE.be_gfx _ _ E) | exact (BE.be_rcs _ _ E) ]. Qed.
Lemma env_mk : forall m, env3 m -> (exists f, gl G m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4) -> BE.buddy_env G m.
Proof. intros m [A B C D] F. constructor; assumption. Qed.

Record KE (m0 m : mem) : Prop := {
  ke_sf : SF lp m0 m;
  ke_g : forall id b, In id two -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b 0 = Mem.load Mint32 m0 b 0 }.
Lemma ke_level : forall m0 m s, (exists P o, s = Vptr P o /\ (forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
    Mem.loadv ch m (Vptr P (Ptrofs.add o (Ptrofs.repr d))) = Mem.loadv ch m0 (Vptr P (Ptrofs.add o (Ptrofs.repr d))))) -> BG.level m0 s -> BG.level m s.
Proof.
  intros m0 m s (P & o & -> & L) V h Hh. destruct (V h) as (b & o' & nx & nz & Eq & D).
  - unfold ffl_hit in *. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
    destruct Hh as (Eh & Hh). injection Eh as <- <-. rewrite !L in Hh by (cbn [size_chunk]; lia).
    repeat (match goal with |- exists _, _ => eexists end). split; [ reflexivity | exact Hh ].
  - exists b, o', nx, nz. split; [ exact Eq | ]. injection Eq as <- <-. rewrite !L by (cbn [size_chunk]; lia). exact D.
Qed.
Lemma sf_flr : forall m0 m, SF lp m0 m -> BE.flr1 G m0 -> BE.flr1 G m.
Proof.
  intros m0 m F (B & Tp & Te). split; [ | exact (conj (sf_c _ _ _ F _ _ _ _ _ Tp) (sf_c _ _ _ F _ _ _ _ _ Te)) ]. intros hd s Fh O So. pose proof Fh as (id & bp & zz & xx & I & Sb & Rz & Rx & Ld). destruct (sf_t _ _ _ F id bp _ hd s I Sb Ld O) as (L0 & O0).
  assert (Op : on_part G m s) by (exists hd; exact (conj (floor_head_part _ _ _ Fh) O)).
  destruct (sf_sobj lp m0 m s F Op) as (_ & Es). rewrite Es in So.
  apply (ke_level m0 m s (proj2 (sf_s _ _ _ F s Op))). refine (B hd s _ O0 So). exists id, bp, zz, xx. auto 8.
Qed.
Lemma ke_env : forall m0 m, KE m0 m -> env3 m0 -> env3 m.
Proof.
  intros m0 m [F K] [A B (bpe & bg & o & S1 & S2 & L) Rc]. constructor.
  - intros bp bs Sb Ss. rewrite (K _ bp (or_introl eq_refl) Sb). exact (A bp bs Sb Ss).
  - exact (sf_flr m0 m F B).
  - exists bpe, bg, o. split; [ exact S1 | split; [ exact S2 | ] ]. rewrite (K _ bpe (or_intror (or_introl eq_refl)) S1). exact L.
  - intros b Sb. rewrite (K _ b (or_intror (or_intror (or_introl eq_refl))) Sb). exact (Rc b Sb).
Qed.

(* ---- 2. the private frame block, the counter, the body's own stores ---- *)
Theorem e_blind : forall f b m m', Pj f m -> env3 m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> env3 m'.
Proof.
  intros f b m m' HA E (g & Hc & Hs & Hgb) U.
  assert (K : forall ch b' z, ~ g b' = None -> Mem.load ch m' b' z = Mem.load ch m b' z).
  { intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    - destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    - intros j _ ->. exact (M Hgb). }
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b' => g b' = None) m m' (pj_ow lp bm bc oc0 SafeB f m HA) (Mem.unchanged_on_nextblock _ _ _ U) K
    (fun id b' _ Sb => Hs id b' Sb) (Hs _ bm Hbm_sym)) as (S & F & _).
  { intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L). }
  apply (ke_env m m'); [ | exact E ]. constructor; [ exact F | ]. intros id b' _ Sb. exact (K Mint32 b' 0 (Hs id b' Sb)).
Qed.
Lemma e_store : forall f id bg ch z x m0 m, Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) (MS :: two ++ hids) = false ->
  Mem.store ch m0 bg z x = Some m -> Pj f m0 -> env3 m0 -> env3 m.
Proof.
  intros f id bg ch z x m0 m Sg Q St HA E. pose proof (pj_ow lp bm bc oc0 SafeB f m0 HA) as O. pose proof (pj_ph lp bm bc oc0 SafeB f m0 HA) as Ph.
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> b <> bg).
  { intros b N ->. pose proof (Genv.genv_symb_range G _ Sg) as R. unfold Ple, Plt in *. lia. }
  assert (Ne : forall id' b, In id' (MS :: two ++ hids) -> Genv.find_symbol G id' = Some b -> b <> bg).
  { intros id' b Hi Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as X. subst id'.
    assert (Y : existsb (Pos.eqb id) (MS :: two ++ hids) = true) by (apply existsb_exists; exists id; split; [ exact Hi | apply Pos.eqb_refl ]). congruence. }
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b => b = bg) m0 m O) as (S & F & _).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch' b z' N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
  - intros id' b Hi Sb. exact (Ne id' b (or_intror (in_or_app two hids id' (or_intror Hi))) Sb).
  - exact (Ne MS bm (or_introl eq_refl) Hbm_sym).
  - intros id' bg' b o [-> | ->] Sg' L; apply Dy; [ exact (cam_dyn lp bm m0 Ph bg' b o Sg' L) | exact (pool_dyn lp bm m0 O bg' b o Sg' L) ].
  - apply (ke_env m0 m); [ | exact E ]. constructor; [ exact F | ]. intros id' b Hi Sb. apply (Mem.load_store_other _ _ _ _ _ _ St). left.
    exact (Ne id' b (or_intror (in_or_app two hids id' (or_introl Hi))) Sb).
Qed.
Theorem e_counter : forall le m t le' m' out, Pj ClearKeep.pf_on m -> env3 m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> env3 m'.
Proof.
  intros le m t le' m' out HA E X. destruct (ClearKeep.auo_counter_store lp le m t le' m' out X) as (bg & x & Sg & St).
  exact (e_store _ area._gAreaUpdateCounter bg _ 0 _ m m' Sg ltac:(vm_compute; reflexivity) St HA E).
Qed.
Definition gl2 (s : statement) : bool := match s with Sassign (Evar g _) _ => negb (existsb (Pos.eqb g) two) | _ => false end.
Lemma small_two : forallb (fun n => negb (gls (nth n HF.cps Sskip)) || gl2 (nth n HF.cps Sskip)) HF.small = true.
Proof. vm_compute. reflexivity. Qed.
Lemma e_gls : forall f b s, gls s = true -> gl2 s = true -> OP.srel G (OP.uo_env b) (fun m => Pj f m /\ env3 m) env3 s.
Proof.
  intros f b s C C0 le m t le' m' out (HA & E) X. destruct s; try discriminate C. destruct e; try discriminate C. cbn [gls] in C. cbn [gl2] in C0. apply negb_true_iff in C0.
  apply andb_prop in C as (C & A). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1, C2. destruct (access_mode t0) as [ch| | |] eqn:Am; try discriminate A.
  assert (N : (OP.uo_env b) ! i = None) by (unfold OP.uo_env; rewrite PTree.gso; [ apply PTree.gempty | intros ->; rewrite Pos.eqb_refl in C2; discriminate C2 ]).
  destruct (asg_glob _ _ _ _ _ _ _ _ _ _ _ ch N Am X) as (bg & v0 & v & Sg & _ & _ & St).
  refine (e_store f i bg _ 0 _ m m' Sg _ St HA E). cbn [existsb] in C1. apply orb_false_iff in C1 as (_ & C1). apply orb_false_iff in C1 as (C1 & C3).
  change (Pos.eqb i MS || existsb (Pos.eqb i) (two ++ hids) = false). rewrite existsb_app. apply orb_false_iff. split; [ exact C1 | apply orb_false_iff; split; [ exact C0 | exact C3 ] ].
Qed.
(* a read, then one store into the time word *)
Lemma set_id : forall (ge : genv) e le m x a t le' m' out, exec_stmt function_entry2 ge e le m (Sset x a) t le' m' out -> m' = m /\ out = Out_normal.
Proof. intros ge e le m x a t le' m' out X. inv X. auto. Qed.
Lemma e_tset : forall f b x a, OP.srel G (OP.uo_env b) (fun m => Pj f m /\ env3 m) env3 (tset x a).
Proof.
  intros f b x a le m t le' m' out (HA & E) X. unfold tset in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj2 (set_id _ _ _ _ _ _ _ _ _ _ X1))) ].
  destruct (set_id _ _ _ _ _ _ _ _ _ _ X1) as (-> & _).
  destruct (asg_glob G (OP.uo_env b) _ _ OLP._gTimeStopState tuint _ _ _ _ _ Mint32 eq_refl eq_refl X2) as (bg & v0 & v1 & Sb & _ & _ & St).
  exact (e_store f OLP._gTimeStopState bg _ 0 _ m m' Sb ltac:(vm_compute; reflexivity) St HA E).
Qed.
Theorem e_stores : forall b n, fblk b -> In n HF.small ->
  OP.srel G (OP.uo_env b) (fun m => (HF.AA lp bm bc oc0 SafeB (HF.fro n) m /\ OP.nrv G b m) /\ env3 m) env3 (nth n HF.cps Sskip).
Proof.
  intros b n Fb I le m t le' m' out ((HA & (_ & Hn)) & H) X. apply (aa_off lp bm bc oc0 SafeB) in HA.
  pose proof (proj1 (forallb_forall _ _) small_ok n I) as K. cbv beta in K. apply orb_true_iff in K as [K | K].
  - apply Nat.eqb_eq in K. subst n. rewrite c1_eq in X. exact (e_tset _ b _ _ _ _ _ _ _ _ (conj HA H) X).
  - apply orb_true_iff in K as [K | K]; [ | ].
    2: { pose proof (proj1 (forallb_forall _ _) small_two n I) as K2. cbv beta in K2. rewrite K in K2. exact (e_gls _ b _ K K2 _ _ _ _ _ _ (conj HA H) X). }
    refine (proj2 (proj1 (ccs_safe lp H12 b (fun m0 => Pj ClearKeep.pf_off m0 /\ env3 m0) _ _ K _ _ _ _ _ _ (conj (conj HA H) Hn) X))).
    intros m0 m2 (A0 & H0) N0 U. exact (conj (pc_blind lp bm Hbm_sym bc oc0 SafeB Hbc_sym _ b m0 m2 Fb A0 N0 U) (e_blind _ b m0 m2 A0 H0 N0 U)).
Qed.
Theorem e_tsend : forall b le m t le' m' out, Pj ClearKeep.pf_on m -> env3 m ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (nth 24 HF.cps Sskip) t le' m' out -> env3 m'.
Proof.
  intros b le m t le' m' out HA H X. rewrite c24_eq in X. unfold c24 in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj2 (set_id _ _ _ _ _ _ _ _ _ _ X1))) ].
  destruct (set_id _ _ _ _ _ _ _ _ _ _ X1) as (-> & _). apply RenderAnim.if_inv in X2 as (v & c & _ & _ & X2).
  destruct c; exact (e_tset _ b _ _ _ _ _ _ _ _ (conj HA H) X2).
Qed.

(* ---- 3. the calls ---- *)
Theorem e_debug2 : OP.call_rel G env3 env3 OLP._stub_debug_5
  /\ OP.call_rel G (fun m => Pj ClearKeep.pf_on m /\ env3 m) env3 OLP._try_print_debug_mario_object_info.
Proof.
  split.
  - intros bf fd m vargs t m' vr Hs Hf H Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_stub5 bf fd Hs Hf) in Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & X). cbn [debug.f_stub_debug_5 fn_body] in X. inv X. exact H.
  - intros bf fd m vargs t m' vr Hs Hf (HA & H) Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_tp bf fd Hs Hf) in Hev.
    rewrite (DebugKeep.tp_id lp H12 _ _ _ _ _ (DebugKeep.pins_of lp bm bc oc0 SafeB m (pj_pc lp bm bc oc0 SafeB _ m HA)) Hev). exact H.
Qed.
Theorem e_unload_flr : OP.call_rel G (fun m => Pj ClearKeep.pf_off m /\ BE.flr1 G m) (BE.flr1 G) OLP._unload_deactivated_objects.
Proof.
  intros bf fd m0 vargs t m vr S F (HA & H) E. pose proof (HF.an_pc lp bm bc oc0 SafeB m0 HA) as HP. pose proof (HF.an_ow lp bm bc oc0 SafeB m0 HA) as O.
  assert (R : exists rs0, OW.rings m0 pool la = Some rs0).
  { pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & S1' & S2 & _ & _ & _ & _ & _ & C). rewrite Hp in S1'. injection S1' as <-. rewrite Hl in S2. injection S2 as <-.
    exists rs. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C). }
  destruct R as (rs0 & R0).
  destruct (@outer_inv lp ClearKeep.pf_off H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool la Hp Hl m0 rs0 R0 bf fd vargs t m vr S F HP E) as (rs & HI).
  exact (sf_flr m0 m (fk_sf lp bm pool m0 m O (proj1 (proj2 HI))) H).
Qed.

Theorem e_unload : OP.call_rel G (fun m => Pj ClearKeep.pf_off m /\ env3 m) env3 OLP._unload_deactivated_objects.
Proof.
  intros bf fd m0 vargs t m vr S F (HA & [A B (bpe & bg & o & S1 & S2 & L) Rc]) E.
  pose proof (EnvUnl.unl_two lp (pf := ClearKeep.pf_off) H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool Hp bf fd m0 vargs t m vr S F (HF.an_pc lp bm bc oc0 SafeB m0 HA) E) as K.
  constructor.
  - intros bp bs Sb Ss. rewrite (K _ bp (or_introl eq_refl) Sb). exact (A bp bs Sb Ss).
  - exact (e_unload_flr bf fd m0 vargs t m vr S F (conj HA B) E).
  - exists bpe, bg, o. split; [ exact S1 | split; [ exact S2 | ] ]. rewrite (K _ bpe (or_intror (or_introl eq_refl)) S1). exact L.
  - intros b Sb. rewrite (K _ b (or_intror (or_intror (or_introl eq_refl))) Sb). exact (Rc b Sb).
Qed.

(* a step that writes only the globals W, and no block that is no global's *)
Lemma ke_loads : forall W m0 m, OW.obj_w G bm m0 ->
  (forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) W = false -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z) ->
  (forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z) ->
  forallb (fun j => negb (existsb (Pos.eqb j) W)) (two ++ surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: part_ids) = true -> KE m0 m.
Proof.
  intros W m0 m O Kg Kd Q. assert (N : forall id, In id (two ++ surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: part_ids) -> existsb (Pos.eqb id) W = false).
  { intros id I. pose proof (proj1 (forallb_forall _ _) Q id I) as X. cbv beta in X. apply negb_true_iff in X. exact X. }
  constructor.
  - apply (sc_sf lp bm m0 m O). intros ch b z [(id & Hi & Sb) | (no & (bg & Sn & Ln) & _)].
    + exact (Kg id b Sb (N id (in_or_app two _ _ (or_intror Hi))) ch z).
    + exact (Kd b (pool_dyn lp bm m0 O bg b no Sn Ln) ch z).
  - intros id b I Sb. exact (Kg id b Sb (N id (in_or_app _ _ _ (or_introl I))) Mint32 0).
Qed.
Theorem e_mplat : OP.call_rel G (fun m => Pj ClearKeep.pf_off m /\ env3 m) env3 OLP._update_mario_platform.
Proof.
  intros bf fd m vargs t m' vr S F (HA & H) E. pose proof (HF.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (proj1 HA) as Mk.
  rewrite (HF.mp_fun lp H12 bf fd S F) in E.
  pose proof (OP.funcall_nil_args G m PDg.f_update_mario_platform vargs t m' vr eq_refl E) as Va. subst vargs.
  destruct (MplatKeep.mplat_eff lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 m t m' vr E Mk O) as (_ & _ & pool' & k & Sp' & Hk & _ & Eff).
  change (Genv.find_symbol G OLP._gObjectPool = Some pool') in Sp'. rewrite Hp in Sp'. injection Sp' as <-.
  destruct (linkorder_resolves_symbol lp PDg.prog PDg._gMarioPlatform (Gvar PDg.v_gMarioPlatform) (linked12_LO_platform_displacement lp H12) eq_refl) as (bgp & Sg).
  destruct (Eff bgp Sg) as (L & _). refine (ke_env m m' _ H).
  apply (ke_loads (ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool]) m m' O); [ | | vm_compute; reflexivity ].
  - intros id b Sb Q ch z. rewrite existsb_app in Q. apply orb_false_iff in Q as [Q1 Q2]. cbn [existsb] in Q2. apply orb_false_iff in Q2 as [Q2 Q3]. apply orb_false_iff in Q3 as [Q3 _].
    apply L; [ exact (MplatKeep.not_static lp id b Sb Q1) | | left ]; intros ->.
    + pose proof (Genv.genv_vars_inj G _ _ Sb Sg) as X. rewrite X, Pos.eqb_refl in Q2. discriminate Q2.
    + pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as X. rewrite X, Pos.eqb_refl in Q3. discriminate Q3.
  - intros b N ch z. assert (Z : forall id, Genv.find_symbol G id = Some b -> False) by (intros id Hs; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) N))).
    apply L; [ intros (id & _ & Hs); exact (Z id Hs) | intros ->; exact (Z _ Sg) | left; intros ->; exact (Z _ Hp) ].
Qed.
Lemma dm_apmd : (prog_defmap PDg.prog) ! OLP._apply_mario_platform_displacement = Some (Gfun (Internal PDg.f_apply_mario_platform_displacement)).
Proof. vm_compute. reflexivity. Qed.
Theorem e_platform : OP.call_rel G (fun m => Pj ClearKeep.pf_on m /\ env3 m) env3 OLP._apply_mario_platform_displacement.
Proof.
  intros bf fd m vargs t m' vr S F (HA & H) E. pose proof (pj_ow lp bm bc oc0 SafeB _ m HA) as O. pose proof HA as (Mk & _ & _ & St & _).
  rewrite (OP.fun_of lp _ _ _ (linked12_LO_platform_displacement lp H12) dm_apmd bf fd S F) in E.
  pose proof (OP.funcall_nil_args G m PDg.f_apply_mario_platform_displacement vargs t m' vr eq_refl E) as Va. subst vargs.
  destruct (PlatformKeep.plat_loads lp H12 bm Hbm_sym bc oc0 SafeB m m' Mk (ex_intro _ t (ex_intro _ vr E)) St) as (LG & _ & LN).
  refine (ke_env m m' _ H). apply (ke_loads [PDg._D_8032FEC0; level_update._gMarioStates] m m' O); [ | exact LN | vm_compute; reflexivity ].
  intros id b Sb Q. cbn [existsb] in Q. apply orb_false_iff in Q as [Q1 Q2]. apply orb_false_iff in Q2 as [Q2 _]. apply Pos.eqb_neq in Q1, Q2. exact (LG id b Sb Q1 Q2).
Qed.

(* ---- 4. the clear ---- *)
Lemma no_list0 : forall m s, ~ on_list m (Vint Int.zero) s.
Proof. intros m s H. inversion H. Qed.
(* the static heads and the pools' block as they were, the dynamic heads NULL *)
Lemma clr_flr : forall m0 m, OW.obj_w G bm m0 ->
  (forall b, Genv.find_symbol G surface_collision._gStaticSurfacePartition = Some b -> forall z, Mem.load Mint32 m b z = Mem.load Mint32 m0 b z) ->
  (forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z) ->
  (forall b, Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some b -> forall j, 0 <= j < 768 -> Mem.load Mint32 m b (8 * j) = Some (Vint Int.zero)) ->
  BE.flr1 G m0 -> BE.flr1 G m.
Proof.
  intros m0 m O Ks Kd Kz (B & Tp & Te). split.
  2:{ assert (KT : forall X Z f Ys z, FloorTop.ctop X Z f Ys z G m0 -> FloorTop.ctop X Z f Ys z G m); [ | exact (conj (KT _ _ _ _ _ Tp) (KT _ _ _ _ _ Te)) ].
    clear Tp Te. intros X Z f Ys z Tp. destruct Tp as (bp & hd & Sb & L & T). exists bp, hd. split; [ exact Sb | split; [ rewrite (Ks bp Sb); exact L | ] ].
    destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & _ & _ & W). destruct (W _ bp _ hd (or_introl eq_refl) Sb L) as (l & Wl & Fl).
    refine (FloorTop.topl_keep _ _ _ _ m0 m P no (fun ch z _ => Kd P Np ch z) hd T _ l Wl _). refine (Forall_impl _ _ Fl). intros s (o' & -> & _). exists o'. split; [ reflexivity | ].
    intros ch d _ _. cbn [Mem.loadv]. exact (Kd P Np ch _). }
  clear Tp Te. intros hd s (id & bp & zz & xx & I & Sb & Rz & Rx & Ld) Ol So. pose proof Ld as Ld0. cbn [Mem.loadv] in Ld. rewrite Ptrofs.unsigned_repr in Ld by (rewrite ObjLoop.maxu; lia).
  destruct (Pos.eqb_spec id surface_load._gDynamicSurfacePartition) as [-> | Nd].
  { exfalso. replace (384 * zz + 24 * xx) with (8 * (48 * zz + 3 * xx)) in Ld by lia. rewrite (Kz bp Sb (48 * zz + 3 * xx)) in Ld by lia. injection Ld as <-. exact (no_list0 m s Ol). }
  assert (Es : id = surface_collision._gStaticSurfacePartition) by (destruct I as [<- | [<- | []]]; [ reflexivity | destruct Nd; reflexivity ]). subst id.
  rewrite (Ks bp Sb) in Ld. destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & _ & _ & W). destruct (W _ bp _ hd I Sb Ld) as (l & Wl & Fl).
  pose proof (HoldSame.ol_back m0 m P no (fun ch z _ => Kd P Np ch z) hd s Ol _ l Wl) as O0. pose proof (OW.swalk_on_list P no m0 hd s O0 _ l Wl) as Is.
  destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & _ & _). refine (ke_level m0 m _ _ (B hd _ _ O0 _)).
  - exists P, o'. split; [ reflexivity | ]. intros ch d _ _. cbn [Mem.loadv]. exact (Kd P Np ch _).
  - exists surface_collision._gStaticSurfacePartition, bp, zz, xx. repeat (split; [ assumption | ]). cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (rewrite ObjLoop.maxu; lia). exact Ld.
  - cbn [sobj Mem.loadv] in *. rewrite <- (Kd P Np). exact So.
Qed.
Theorem e_clear : OP.call_rel G (fun m => Pj ClearKeep.pf_on m /\ env3 m) env3 OLP._clear_dynamic_surfaces.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & [A B C Rc]) Ev. pose proof (pj_ow lp bm bc oc0 SafeB _ m HA) as O. pose proof (pj_ph lp bm bc oc0 SafeB _ m HA) as Ph.
  rewrite (OP.fun_of lp _ _ _ (linked12_LO_surface_load lp H12) ClearKeep.dm_cds bf fd Sf Ff) in Ev.
  pose proof (OP.funcall_nil_args G m surface_load.f_clear_dynamic_surfaces vargs t m' vr eq_refl Ev) as Va. subst vargs.
  destruct (ClearRun.cds_run G (ClearKeep.cenv_G lp H12) (ClearKeep.csp_G lp H12) m t m' vr Ev) as [(-> & _) | (bns & bsa & v1 & w1 & m1 & bnn & bna & v2 & w2 & m2 & bdp & _ & S2 & _ & _ & St1 & _ & S4 & _ & _ & St2 & S5 & D)];
    [ constructor; assumption | ].
  destruct D as (Nb & _ & U & Z0 & _).
  set (W := [surface_load._gSurfacesAllocated; surface_load._gSurfaceNodesAllocated; surface_load._gDynamicSurfacePartition]).
  assert (Gm2 : Ple (Genv.genv_next G) (Mem.nextblock m2)).
  { rewrite (Mem.nextblock_store _ _ _ _ _ _ St2), (Mem.nextblock_store _ _ _ _ _ _ St1). exact (proj1 (proj1 (proj2 (proj2 (proj2 Ph))))). }
  assert (K : forall ch b z, b <> bsa -> b <> bna -> b <> bdp -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros ch b z N1 N2 N3. rewrite <- (Mem.load_store_other _ _ _ _ _ _ St1 ch b z) by (left; exact N1). rewrite <- (Mem.load_store_other _ _ _ _ _ _ St2 ch b z) by (left; exact N2).
    destruct (plt b (Mem.nextblock m2)) as [V | V]; [ apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V); intros i _; left; exact N3 | ].
    assert (Bad : forall mx, Mem.nextblock mx = Mem.nextblock m2 -> Mem.load ch mx b z = None).
    { intros mx E. destruct (Mem.load ch mx b z) eqn:L; [ exfalso; apply V | reflexivity ]. rewrite <- E.
      apply Mem.load_valid_access in L. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ exact L | constructor ]. }
    rewrite (Bad m' Nb), (Bad m2 eq_refl). reflexivity. }
  assert (Kg : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) W = false -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b Sb Q ch z. unfold W in Q. cbn [existsb] in Q. apply orb_false_iff in Q as (Q1 & Q). apply orb_false_iff in Q as (Q2 & Q). apply orb_false_iff in Q as (Q3 & _).
    apply Pos.eqb_neq in Q1, Q2, Q3. apply K; intros ->; [ apply Q1 | apply Q2 | apply Q3 ]; eapply Genv.genv_vars_inj; eassumption. }
  assert (Kd : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros b N ch z. pose proof (Genv.genv_symb_range G _ S2). pose proof (Genv.genv_symb_range G _ S4). pose proof (Genv.genv_symb_range G _ S5). apply K; intros ->; unfold Ple, Plt in *; lia. }
  constructor.
  - intros bp bs Sb Ss. rewrite (Kg _ bp Sb eq_refl). exact (A bp bs Sb Ss).
  - apply (clr_flr m m' O); [ intros b Sb z; exact (Kg _ b Sb eq_refl _ z) | exact Kd | | exact B ].
    intros b Sb j Hj. change (Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp) in S5. rewrite S5 in Sb. injection Sb as <-. exact (Z0 j Hj).
  - destruct C as (bpe & bg & o & E1 & E2 & L). exists bpe, bg, o. split; [ exact E1 | split; [ exact E2 | ] ]. rewrite (Kg _ bpe E1 eq_refl). exact L.
  - intros b Sb. rewrite (Kg _ b Sb eq_refl). exact (Rc b Sb).
Qed.
End ENV.
