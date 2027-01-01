(* ======================================================================= *)
(* HoldEx.v -- NonTerWalk.EXm (more, bplace, buddy_env, lists_ok, mflg, and *)
(* with wm the play mode) thru                                               *)
(* pieces of update_objects that are not object walks.                      *)
(*   ex_off    THE ONE LEMMA: a step whose changed blocks are none that EX    *)
(*             or the view reads keeps EX                                   *)
(*   ex_view   the same from HoldSame's SV and SF, the view may change       *)
(*   ex_blind  update_objects' private frame block                          *)
(*   ex_glob   a store to a global nobody reads                             *)
(*   ex_counter, ex_debug2, ex_reset, ex_stores, ex_tsend, ex_clear,        *)
(*   ex_coll, ex_mplat, ex_plat, ex_unload   the pieces, by name            *)
(*   ex_pieces all of them but the terrain walk (11) and the other (16)     *)
(* FOUND: detect_object_collisions writes a cell EX reads, raw word 66       *)
(* (oInteractionSubtype, bud_type): one bit of it (CollWalk.w66).           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor area level_update mario camera surface_load debug platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.Generic Require ClosedFrame.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld ObjWorld ObjPhase ObjLoop RenderAnim RenderKeep ClearKeep DebugKeep CollWalk PlatformKeep PlatformWalk PlatformEff.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require ObjRing ListRel HoldMore BuddyEnv BuddyPlace ObjLists EnvUnl EnvStage NonTerWalk SavePin HoldClear HoldSteps HoldUnl LidUnl LidPlace.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HM := HoldMore.
Module BP := BuddyPlace.
Module BE := BuddyEnv.
Local Opaque CM.load.
Set Default Timeout 120.

(* the unload's cells, on numerals.  By a boolean: a failing `discriminate'
   tries every hypothesis, and ran for minutes on the unload's *)
Definition sdb (d n : Z) : bool := (16 <=? d) && (d + n <=? 96) || (104 <=? d) && (d + n <=? 608).
Lemma sdb_ok : forall d n, sdb d n = true -> HoldUnl.sd d n.
Proof. intros d n H. unfold sdb in H. unfold HoldUnl.sd. apply orb_true_iff in H as [H | H]; apply andb_prop in H as (A & B); apply Z.leb_le in A, B; [ left | right ]; split; assumption. Qed.
Ltac sdk := apply sdb_ok; vm_compute; reflexivity.
Ltac lek := apply Z.leb_le; vm_compute; reflexivity.
Section EX.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation Pj f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
(* true: with the play mode *)
Variable wm : bool.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation X5 := (HF.X5 lp bm bc oc0 SafeB pool la (NW.EXm lp wm)).
Notation SV := (HoldSame.SV lp pool).
Notation SF := (HoldSame.SF lp).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation fblk := (HF.fblk lp SafeB).
Notation EX := (NW.EXm lp wm).

(* ---- 1. the footprint lemma ---- *)
Theorem ex_off : forall {si : HF.stg}, forall (W : block -> Prop) m m', OW.obj_w G bm m -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall ch b z, ~ W b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall id b, In id (NW.kids ++ hids) -> Genv.find_symbol G id = Some b -> ~ W b) ->
  (forall id bg b o, id = camera._gCamera \/ id = surface_load._sSurfaceNodePool -> Genv.find_symbol G id = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) -> ~ W b) ->
  (EX si) m -> (EX si) m'.
Proof.
  intros si W m m' O N K I R H.
  destruct (off_hs lp bm Hbm_sym pool Hp W m m' O N K (fun id b Hi => I id b (in_or_app _ _ _ (or_intror Hi)))) as (S & F & _).
  - apply (I HoldSame.MS bm); [ apply in_or_app; left; unfold NW.kids; cbn; tauto | exact Hbm_sym ].
  - exact R.
  - refine (NW.k_exm lp bm SafeB pool la Hp Hl wm m m' O S F _ _ si H).
    + intros id b ch z Hi Sb. exact (K ch b z (I id b (in_or_app _ _ _ (or_introl Hi)) Sb)).
    + intros k _ x L. exists x. split; [ | reflexivity ]. rewrite K; [ exact L | ]. apply (I OLP._gObjectPool pool); [ | exact Hp ]. apply in_or_app. right. unfold hids, hid0. cbn. tauto.
Qed.

(* ---- 2. the frame block; a store to a global ---- *)
Lemma dyn_ne : forall id bg, Genv.find_symbol G id = Some bg -> forall b, Ple (Genv.genv_next G) b -> b <> bg.
Proof. intros id bg Sg b N ->. pose proof (Genv.genv_symb_range G _ Sg) as R. unfold Ple, Plt in *. lia. Qed.
Theorem ex_blind : forall {si : HF.stg}, forall f b m m', Pj f m -> (EX si) m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> (EX si) m'.
Proof.
  intros si f b m m' HA H (g & Hc & Hs & Hgb) U. apply (ex_off (fun b' => g b' = None) m m'); [ exact (pj_ow lp bm bc oc0 SafeB f m HA) | exact (Mem.unchanged_on_nextblock _ _ _ U) | | | | exact H ].
  - intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    + destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    + intros j _ ->. exact (M Hgb).
  - intros id b' _ Sb. exact (Hs id b' Sb).
  - intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L).
Qed.
Lemma ex_glob0 : forall {si : HF.stg}, forall id bg ch z x m m', Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) (NW.kids ++ hids) = false ->
  Mem.store ch m bg z x = Some m' -> OW.obj_w G bm m -> RenderKeep.phiw lp bm m -> (EX si) m -> (EX si) m'.
Proof.
  intros si id bg ch z x m m' Sg Q St O Ph H.
  apply (ex_off (fun b => b = bg) m m' O); [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl | | | | exact H ].
  - intros ch' b z' N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
  - intros id' b I Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as X. subst id'.
    assert (Y : existsb (Pos.eqb id) (NW.kids ++ hids) = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
  - intros id' bg' b o [-> | ->] Sg' L; apply (dyn_ne id bg Sg);
      [ exact (cam_dyn lp bm m Ph bg' b o Sg' L) | exact (pool_dyn lp bm m O bg' b o Sg' L) ].
Qed.
Lemma ex_glob : forall {si : HF.stg}, forall f id bg ch z x m m', Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) (NW.kids ++ hids) = false ->
  Mem.store ch m bg z x = Some m' -> Pj f m -> (EX si) m -> (EX si) m'.
Proof. intros si f id bg ch z x m m' Sg Q St HA. exact (ex_glob0 id bg ch z x m m' Sg Q St (pj_ow lp bm bc oc0 SafeB f m HA) (pj_ph lp bm bc oc0 SafeB f m HA)). Qed.
Theorem ex_counter : forall {si : HF.stg}, forall le m t le' m' out, Pj ClearKeep.pf_on m -> (EX si) m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> (EX si) m'.
Proof.
  intros si le m t le' m' out HA E X. destruct (ClearKeep.auo_counter_store lp le m t le' m' out X) as (bg & x & Sg & St).
  exact (ex_glob _ area._gAreaUpdateCounter bg _ 0 _ m m' Sg ltac:(vm_compute; reflexivity) St HA E).
Qed.
Theorem ex_debug2 : forall {si : HF.stg}, OP.call_rel G (EX si) (EX si) OLP._stub_debug_5
  /\ OP.call_rel G (fun m => Pj ClearKeep.pf_on m /\ (EX si) m) (EX si) OLP._try_print_debug_mario_object_info.
Proof.
  intros si. split.
  - intros bf fd m vargs t m' vr Hs Hf H Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_stub5 bf fd Hs Hf) in Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & X). cbn [debug.f_stub_debug_5 fn_body] in X. inv X. exact H.
  - intros bf fd m vargs t m' vr Hs Hf (HA & H) Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_tp bf fd Hs Hf) in Hev.
    rewrite (DebugKeep.tp_id lp H12 _ _ _ _ _ (DebugKeep.pins_of lp bm bc oc0 SafeB m (pj_pc lp bm bc oc0 SafeB _ m HA)) Hev). exact H.
Qed.

(* ---- 3. from SV and SF; the view may change ---- *)
Lemma ex_view : forall {si : HF.stg}, forall m m', OW.obj_w G bm m -> HoldSame.SV0 lp pool m m' -> SF m m' ->
  (forall b ch z, Genv.find_symbol G OLP._gMarioObject = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (BE.buddy_env G m -> BE.buddy_env G m') ->
  (forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k) ->
  (forall v, rd_view G m = Some v -> exists w, rd_view G m' = Some w /\ v_unl w = v_unl v /\ v_lids w = v_lids v /\ entry w = entry v
    /\ (HM.at_y w -> HM.at_y v /\ forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY)
    /\ v_act w = v_act v /\ (HM.is_dlg (v_act v) -> near (v_ox v) (v_oz v) = true -> HM.dlgv w = HM.dlgv v /\ forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY)) ->
  (wm = true -> MarioStill.mode0 G m -> MarioStill.mode0 G m') ->
  (EX si) m -> (EX si) m'.
Proof.
  intros si m m' O S F Ko Ke Kb Kv Km ((B & C & D & E & Ef & Rl) & Md). split; [ | exact (fun W => Km W (Md W)) ]. split; [ | split; [ | split ] ].
  - exact (NW.k_more_v lp bm pool la Hp Hl m m' O S F Kb Ko Kv B).
  - exact (NW.k_place lp bm pool la Hp Hl m m' O S C).
  - exact (Ke D).
  - exact (conj (NW.k_lists lp pool la Hp Hl m m' S Ko E) (conj (NW.k_mf lp pool Hp m m' S Ko Ef) (NW.k_rls lp pool la Hp Hl m m' S si Rl))).
Qed.
(* a store to the time word, at a state whose view is still read after it *)
Lemma ex_time : forall {si : HF.stg}, forall f bt x m m', Genv.find_symbol G TS = Some bt -> Mem.store Mint32 m bt 0 x = Some m' -> Pj f m ->
  (exists w, rd_view G m' = Some w) -> (EX si) m -> (EX si) m'.
Proof.
  intros si f bt x m m' Sg St HA (w & Vw) H. pose proof (pj_ow lp bm bc oc0 SafeB f m HA) as O.
  assert (Ne : forall id b, In id (NW.kidn ++ hids ++ [MS]) -> Genv.find_symbol G id = Some b -> b <> bt).
  { intros id b I Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as X. subst id.
    assert (Y : existsb (Pos.eqb TS) (NW.kidn ++ hids ++ [MS]) = true) by (apply existsb_exists; exists TS; split; [ exact I | apply Pos.eqb_refl ]). vm_compute in Y. discriminate Y. }
  assert (K : forall ch b z, b <> bt -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  assert (Nm : bm <> bt) by (apply (Ne MS bm); [ apply in_or_app; right; apply in_or_app; right; left; reflexivity | exact Hbm_sym ]).
  assert (Np : pool <> bt) by (apply (Ne OLP._gObjectPool pool); [ apply in_or_app; right; apply in_or_app; left; unfold hids, hid0; cbn; tauto | exact Hp ]).
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b => b = bt) m m' O) as (S & F & _ & _ & Gm).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - exact K.
  - intros id b I. apply Ne. apply in_or_app. right. apply in_or_app. left. exact I.
  - exact Nm.
  - intros id bg b o [-> | ->] Sg' L; apply (dyn_ne TS bt Sg);
      [ exact (cam_dyn lp bm m (pj_ph lp bm bc oc0 SafeB f m HA) bg b o Sg' L) | exact (pool_dyn lp bm m O bg b o Sg' L) ].
  - assert (K1 : forall id b ch z, In id NW.kidn -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z)
      by (intros id b ch z I Sb; apply K; apply (Ne id b); [ apply in_or_app; left; exact I | exact Sb ]).
    assert (Ky : forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY)
      by (intros b Sb; apply K; rewrite Hbm_sym in Sb; injection Sb as <-; exact Nm).
    apply (ex_view m m' O S F); [ | | | | intros _; exact (NW.k_md lp m m' K1) | exact H ].
    + intros b ch z. exact (K1 OLP._gMarioObject b ch z (or_introl eq_refl)).
    + intros D. exact (NW.k_env lp m m' F K1 D (HoldSame.sv_sav0 lp pool m m' S (BE.be_file _ _ D))).
    + intros k _ y L. exists y. split; [ rewrite (K _ _ _ Np); exact L | reflexivity ].
    + intros v V. destruct (view_t lp pool la Hp Hl m v V) as (_ & X0 & Z0). destruct (view_t lp pool la Hp Hl m' w Vw) as (Tw & _).
      rewrite <- Gm in X0. rewrite <- Gm in Z0. pose proof (sv_view lp bm SafeB pool la Hp Hl m m' v _ _ _ O S V Tw X0 Z0) as Vm.
      eexists. split; [ exact Vm | ]. do 3 (split; [ reflexivity | ]). split; [ intros T; exact (conj T Ky) | ].
      split; [ reflexivity | intros _ _; exact (conj eq_refl Ky) ].
Qed.
Lemma hh_v : forall i m, HH i m -> exists w, rd_view G m = Some w.
Proof. intros i m H. destruct (hh_view lp bm bc oc0 SafeB pool la i m H) as (v & V & _). exists v. exact V. Qed.

(* ---- 4. the body's own stores ---- *)
Definition gl3 (s : statement) : bool := match s with Sassign (Evar g ty) _ => negb (existsb (Pos.eqb g) (NW.kids ++ hids)) && negb (Pos.eqb g OLP._cycleCounts)
  && match access_mode ty with By_value _ => true | _ => false end | _ => false end.
Lemma small_gl3 : forallb (fun n => Nat.eqb n 1 || (ccs (nth n HF.cps Sskip) || gl3 (nth n HF.cps Sskip))) HF.small = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ex_gl3 : forall {si : HF.stg}, forall f b s, gl3 s = true -> OP.srel G (OP.uo_env b) (fun m => Pj f m /\ (EX si) m) (EX si) s.
Proof.
  intros si f b s C le m t le' m' out (HA & H) X. destruct s; try discriminate C. destruct e; try discriminate C. cbn [gl3] in C.
  apply andb_prop in C as (C & A). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1, C2. destruct (access_mode t0) as [ch| | |] eqn:Am; try discriminate A.
  assert (E : (OP.uo_env b) ! i = None) by (unfold OP.uo_env; rewrite PTree.gso; [ apply PTree.gempty | intros ->; rewrite Pos.eqb_refl in C2; discriminate C2 ]).
  destruct (asg_glob _ _ _ _ _ _ _ _ _ _ _ ch E Am X) as (bg & v0 & v & Sg & _ & _ & St). exact (ex_glob f i bg ch 0 v m m' Sg C1 St HA H).
Qed.
Lemma ex_tset : forall {si : HF.stg}, forall f i b x a le m t le' m' out, Pj f m -> (EX si) m -> exec_stmt function_entry2 G (OP.uo_env b) le m (tset x a) t le' m' out -> HH i m' -> (EX si) m'.
Proof.
  intros si f i b x a le m t le' m' out HA H X Hh. unfold tset in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj2 (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X1))) ].
  destruct (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X1) as (-> & _).
  destruct (asg_glob G (OP.uo_env b) _ _ OLP._gTimeStopState tuint _ _ _ _ _ Mint32 eq_refl eq_refl X2) as (bg & v0 & v1 & Sb & _ & _ & St).
  exact (ex_time f bg v1 m m' Sb St HA (hh_v i m' Hh) H).
Qed.
Theorem ex_stores : forall b n, fblk b -> In n HF.small ->
  OP.srel G (OP.uo_env b) (fun m => (AA (HF.fro n) m /\ OP.nrv G b m) /\ X5 (HF.fro n) m) (EX (HF.fro n)) (nth n HF.cps Sskip).
Proof.
  intros b n Fb I le m t le' m' out ((HA0 & Hn0) & (Hh & H)) X.
  pose proof (h_stores lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym pool la Hp Hl b n Fb I _ _ _ _ _ _ (conj (conj HA0 Hn0) Hh) X) as Hh'.
  pose proof (aa_off lp bm bc oc0 SafeB _ _ HA0) as HA. destruct Hn0 as (_ & Hn).
  pose proof (proj1 (forallb_forall _ _) small_gl3 n I) as K. cbv beta in K. apply orb_true_iff in K as [K | K].
  - apply Nat.eqb_eq in K. subst n. rewrite c1_eq in X. exact (ex_tset _ _ b _ _ _ _ _ _ _ _ HA H X Hh').
  - apply orb_true_iff in K as [K | K]; [ | exact (ex_gl3 _ b _ K _ _ _ _ _ _ (conj HA H) X) ].
    refine (proj2 (proj1 (ccs_safe lp H12 b (fun m0 => Pj ClearKeep.pf_off m0 /\ EX (HF.fro n) m0) _ _ K _ _ _ _ _ _ (conj (conj HA H) Hn) X))).
    intros m0 m2 (A0 & H0) N0 U. exact (conj (pc_blind lp bm Hbm_sym bc oc0 SafeB Hbc_sym _ b m0 m2 Fb A0 N0 U) (ex_blind _ b m0 m2 A0 H0 N0 U)).
Qed.
Theorem ex_tsend : forall b le m t le' m' out, fblk b -> Pj ClearKeep.pf_on m -> HH Sp m -> EX Sp m ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (nth 24 HF.cps Sskip) t le' m' out -> EX Sp m'.
Proof.
  intros b le m t le' m' out Fb HA Hh H X. destruct (hh_v Sp m Hh) as (v & V).
  pose proof (proj1 (h_tsend lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl b le m t le' m' out v Fb HA Hh V X)) as V'.
  rewrite c24_eq in X. unfold c24 in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj2 (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X1))) ].
  destruct (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X1) as (-> & _). apply RenderAnim.if_inv in X2 as (y & c & _ & _ & X2).
  assert (Q : forall x a, exec_stmt function_entry2 G (OP.uo_env b) le1 m (tset x a) t2 le' m' out -> EX Sp m').
  { intros x a X3. unfold tset in X3. apply RenderAnim.seq_inv in X3 as [(t3 & le3 & m3 & t4 & X4 & X5') | (X4 & N)]; [ | destruct (N (proj2 (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X4))) ].
    destruct (EnvStage.set_id _ _ _ _ _ _ _ _ _ _ X4) as (-> & _).
    destruct (asg_glob G (OP.uo_env b) _ _ OLP._gTimeStopState tuint _ _ _ _ _ Mint32 eq_refl eq_refl X5') as (bg & v0 & v1 & Sb & _ & _ & St).
    exact (ex_time _ bg v1 m m' Sb St HA (ex_intro _ _ V') H). }
  destruct c; exact (Q _ _ X2).
Qed.

(* ---- 5. the calls ---- *)
Notation step5 i f := (OP.call_rel G (fun m => AA i m /\ X5 i m) (EX i) f).
Theorem ex_reset : step5 Sb OLP._reset_debug_objectinfo.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & (_ & H)) Ev. cbn [HF.AA] in HA.
  rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_reset bf fd Sf Ff) in Ev.
  set (P := @ClearKeep.Pc lp bm bc oc0 SafeB ClearKeep.pf_on).
  refine (proj2 (DebugKeep.reset_ok lp H12 (fun x => P x /\ EX Sb x) _ m vargs t m' vr Ev (conj (pj_pc lp bm bc oc0 SafeB _ m HA) H))).
  intros id bg ch z i m1 m2 Sg Hi St (P1 & H1).
  split; [ exact (@DebugKeep.dbg_pc lp ClearKeep.pf_on H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id bg ch z i m1 m2 Sg Hi St P1) | ].
  apply existsb_exists in Hi as (id' & Hi & E). apply Pos.eqb_eq in E. subst id'.
  assert (Q : forallb (fun j => negb (existsb (Pos.eqb j) (NW.kids ++ hids))) DebugKeep.dbg_ids = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Q id Hi) as N. cbv beta in N. apply negb_true_iff in N.
  destruct P1 as (_ & Ph & _ & _ & O). exact (ex_glob0 id bg ch z (Vint i) m1 m2 Sg N St O Ph H1).
Qed.
Theorem ex_clear : step5 Sb OLP._clear_dynamic_surfaces.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & (Hh & H)) Ev.
  destruct (HoldClear.h_clear2 lp H12 bm Hbm_sym bc oc0 SafeB Hoc0 pool la Hp Hl bf fd m vargs t m' vr Sf Ff (conj HA Hh) Ev) as (_ & [-> | (S & F & K)]); [ exact H | ].
  pose proof (pj_ow lp bm bc oc0 SafeB _ m HA) as O. refine (NW.k_exm lp bm SafeB pool la Hp Hl wm m m' O S F _ _ _ H).
  - intros id b ch z I Sb. apply (K id b); [ | exact Sb ].
    assert (Q : forallb (fun j => negb (existsb (Pos.eqb j) HoldClear.clr3)) NW.kids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Q id I) as N. cbv beta in N. apply negb_true_iff in N. exact N.
  - intros k _ x L. exists x. split; [ rewrite (K OLP._gObjectPool pool ltac:(vm_compute; reflexivity) Hp); exact L | reflexivity ].
Qed.
Theorem ex_coll : step5 Sn0 OLP._detect_object_collisions.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & (_ & H)) Ev. cbn [HF.AA] in HA.
  pose proof (CollWalk.detect_foot lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq bf fd pool m vargs t m' vr Sf Ff Hp (pj_pc lp bm bc oc0 SafeB _ m HA) Ev) as Ft.
  destruct (HoldSteps.coll_kc lp bm Hbm_sym pool Hp m m' Ft) as (K & _).
  pose proof (pj_ow lp bm bc oc0 SafeB _ m HA) as O. pose proof (pj_ph lp bm bc oc0 SafeB _ m HA) as Ph.
  refine (NW.k_exm lp bm SafeB pool la Hp Hl wm m m' O (HoldSteps.kc_sv lp bm Hbm_sym pool m m' Ph K) (HoldSteps.kc_sf lp bm pool m m' O K) _ (proj2 (proj2 Ft)) _ H).
  intros id b ch z I Sb. apply (CollWalk.cf_load pool m m' ch b z Ft). intros i _ E. subst b. exfalso.
  pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as X. subst id.
  assert (Q : existsb (Pos.eqb OLP._gObjectPool) NW.kids = true) by (apply existsb_exists; exists OLP._gObjectPool; split; [ exact I | apply Pos.eqb_refl ]). vm_compute in Q. discriminate Q.
Qed.
Theorem ex_mplat : step5 Su OLP._update_mario_platform.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & (Hh & H)) Ev. cbn [HF.AA] in HA. destruct (hh_v Su m Hh) as (v & V).
  destruct (HoldUnl.h_mplat2 lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool la Hp Hl bf fd m vargs t m' vr v Sf Ff HA (proj1 Hh) V Ev) as (_ & S & F & K & K4).
  refine (NW.k_exm lp bm SafeB pool la Hp Hl wm m m' (pj_ow lp bm bc oc0 SafeB _ m HA) S F _ _ _ H).
  - intros id b ch z I Sb. apply (K id b Sb).
    assert (Q : forallb (fun j => negb (existsb (Pos.eqb j) HoldUnl.mpl_ids)) NW.kids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Q id I) as N. cbv beta in N. apply negb_true_iff in N. exact N.
  - intros k _ x L. exists x. split; [ rewrite K4; exact L | reflexivity ].
Qed.

(* the platform's push: his y moves only away from the gate, and there the
   clause on it asks nothing (HM.at_y) *)
Lemma at_gate : forall v, holdv v = true -> HM.at_y v -> HF.gate v = true.
Proof.
  intros v Hv [T | (U & N & E)]; unfold HF.gate; apply orb_true_iff.
  - left. unfold talk in T. apply andb_prop in T as (_ & T). exact T.
  - right. rewrite E, U. cbn [andb]. destruct (v_lids v) as [| l r] eqn:Ls; [ destruct (N eq_refl) | ].
    unfold holdv in Hv. apply andb_prop in Hv as (_ & Hv). rewrite Ls in Hv. cbn [forallb] in Hv. apply andb_prop in Hv as (Hv & _).
    assert (Hd : held v = false) by (unfold held; unfold entry in E; apply andb_prop in E as (E & _); apply andb_prop in E as (E & _); apply Z.eqb_eq in E; rewrite E; reflexivity).
    unfold lid_ok, d2 in Hv. rewrite U, Hd in Hv. cbn [andb] in Hv. rewrite orb_false_r in Hv. cbn [existsb]. apply orb_true_iff. left.
    apply orb_true_iff in Hv as [Hv | Hv]; apply orb_true_iff; [ left; exact Hv | right; apply andb_prop in Hv as (Hv & _); exact Hv ].
Qed.
Theorem ex_plat : step5 St OLP._apply_mario_platform_displacement.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & (Hh & H)) Ev0. pose proof Ev0 as Ev. pose proof HA as HA0. cbn [HF.AA] in HA.
  pose proof (HoldSteps.h_platform lp H12 bm Hbm_sym bc oc0 SafeB pool la Hp Hl bf fd m vargs t m' vr Sf Ff (conj HA0 Hh) Ev0) as Hh'.
  rewrite (OP.fun_of lp platform_displacement.prog platform_displacement._apply_mario_platform_displacement _
    (linked12_LO_platform_displacement lp H12) eq_refl bf fd Sf Ff) in Ev.
  pose proof (OP.funcall_nil_args G m platform_displacement.f_apply_mario_platform_displacement vargs t m' vr eq_refl Ev) as Va. subst vargs.
  pose proof HA as (_ & Ph & _ & Pst & _ & O). change (PlatformKeep.plat_still lp m) in Pst.
  destruct Hh as (Hc & (v & V & W) & _). apply andb_prop in W as [W _]. apply andb_prop in W as [W _]. apply andb_prop in W as [W _]. apply andb_prop in W as [Pv _].
  destruct (HF.gate v) eqn:Ga.
  - unfold HF.platv in Pv. rewrite Ga in Pv. cbn [implb] in Pv.
    destruct (PlatformKeep.plat_p_sym lp H12) as (bp & Sb). unfold gplat, gl in Pv. rewrite Sb, CM.load_eq in Pv.
    destruct (Mem.load Mint32 m bp 0) as [[| x | | | |]|] eqn:L; try discriminate Pv. cbn [HF.is0] in Pv. apply Int.same_if_eq in Pv. subst x.
    rewrite (PlatformWalk.ampd_null G bp Sb m t m' vr L Ev). exact H.
  - destruct (PlatformKeep.plat_D_sym lp H12) as (bD & SD).
    pose proof (PlatformKeep.plat_step_eff lp H12 bm Hbm_sym bD m m' SD (proj1 (proj1 (proj2 (proj2 (proj2 Ph))))) (ex_intro _ t (ex_intro _ vr Ev)) Pst) as Ef.
    pose proof (HoldSteps.eff_kc lp bm Hbm_sym pool Hp bD m m' SD Ef) as K. destruct Ef as (_ & _ & _ & LD & _).
    assert (Kg : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id PlatformWalk.PD._D_8032FEC0 = false -> Pos.eqb id MS = false ->
      forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b S N1 N2 ch z. apply LD; [ exact (HoldSteps.sym_ne lp _ _ _ _ S SD N1) | exact (HoldSteps.sym_ne lp _ _ _ _ S Hbm_sym N2) ]. }
    pose proof (HoldSteps.kc_sv lp bm Hbm_sym pool m m' Ph K) as Sv.
    pose proof (HoldSteps.kc_sf lp bm pool m m' O K) as Sff.
    assert (K1 : forall id b ch z, In id NW.kidn -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b ch z I Sb. assert (Q : forallb (fun j => negb (Pos.eqb j PlatformWalk.PD._D_8032FEC0) && negb (Pos.eqb j MS)) NW.kidn = true) by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) Q id I) as N. cbv beta in N. apply andb_prop in N as (N1 & N2). apply negb_true_iff in N1, N2. exact (Kg id b Sb N1 N2 ch z). }
    apply (ex_view m m' O Sv Sff); [ | | | | intros _; exact (NW.k_md lp m m' K1) | exact H ].
    + intros b ch z. exact (K1 OLP._gMarioObject b ch z (or_introl eq_refl)).
    + intros D. exact (NW.k_env lp m m' Sff K1 D (HoldSame.sv_sav0 lp pool m m' Sv (BE.be_file _ _ D))).
    + intros k _ x L. exists x. split; [ rewrite (Kg OLP._gObjectPool pool Hp eq_refl eq_refl); exact L | reflexivity ].
    + intros v1 V1. rewrite V in V1. injection V1 as <-. destruct (hh_v Sn0 m' Hh') as (w & Vw). destruct (view_t lp pool la Hp Hl m' w Vw) as (_ & Xw & Zw).
      assert (Tw : zu (gl G m' Mint32 TS 0) = Some (v_time v)) by (rewrite (HoldSteps.kc_gl lp bm pool m m' TS K ltac:(inl)); exact (proj1 (view_t lp pool la Hp Hl m v V))).
      pose proof (sv_view lp bm SafeB pool la Hp Hl m m' v _ _ _ O Sv V Tw Xw Zw) as Vm. rewrite Vw in Vm. injection Vm as Ew. exists w. split; [ exact Vw | ].
      assert (Hw : holdv w = true) by (pose proof (proj1 Hh') as (((_ & v2 & p2 & V2 & _ & Hv & _) & _) & _); rewrite Vw in V2; injection V2 as <-; exact Hv).
      split; [ rewrite Ew; reflexivity | split; [ rewrite Ew; reflexivity | split; [ rewrite Ew; reflexivity | split; [ | split; [ rewrite Ew; reflexivity | ] ] ] ] ].
      * intros T. exfalso. pose proof (at_gate w Hw T) as X. rewrite Ew in X. change (HF.gate v = true) in X. rewrite Ga in X. discriminate X.
      * (* a dialog beside the buddy is held by the gate *)
        intros _ X. exfalso. unfold HF.gate in Ga. rewrite X in Ga. discriminate Ga.
Qed.

(* ---- 6. the unload: rings filtered by the active flag, kept slots kept ---- *)
Section UNLOAD.
Variables (m0 m : mem) (rs0 rs : list (list Z)).
Hypothesis R0 : OW.rings m0 pool la = Some rs0.
Notation act := (HoldUnl.act pool m0).
Hypothesis HI : @HoldUnl.Inv lp ClearKeep.pf_off bm bc oc0 SafeB pool la m0 rs0 (HoldUnl.Done 10) m rs.
Hypothesis O : OW.obj_w G bm m0.
Hypothesis F : SF m0 m.
Lemma u_out : forall L, In L ObjLists.nt_rings -> exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat L.
Proof.
  intros L I. assert (Q : forallb (fun L => existsb (fun j => nth j OW.upd_order 0 =? Z.of_nat L) (seq 0 10)) ObjLists.nt_rings = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Q L I) as X. cbv beta in X. apply existsb_exists in X as (j & Ij & E). apply in_seq in Ij. apply Z.eqb_eq in E. exists j. split; [ lia | exact E ].
Qed.
Lemma u_rr : forall i id l, (i < OW.NLIST)%nat -> (exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat i) -> ring_runs G m0 pool la i id = Some l ->
  ring_runs G m pool la i id = Some (filter act l) /\ forall k, In k (filter act l) -> HoldUnl.KS pool m0 m k.
Proof. exact (@HoldUnl.rr_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI). Qed.
Lemma u_gl : forall ch id b z, In id LidUnl.fk_ids -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros ch id b z I Sb. apply (proj2 (proj1 (proj2 HI))). left. exists id. exact (conj I Sb). Qed.
Lemma u_slot : forall ch k d, 0 <= k < OW.NSLOT -> 136 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d).
Proof.
  intros ch k d Hk D1 D2. apply (proj2 (proj1 (proj2 HI))). right. right. left. split; [ reflexivity | exists k; split; [ exact Hk | unfold OW.OSZ; lia ] ].
Qed.
Lemma u_more : HM.more G m0 -> (forall v, rd_view G m0 = Some v -> exists t bs, rd_view G m = Some (HF.drop v t bs)) -> HM.more G m.
Proof.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh) & Hd) Vd.
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-. destruct (Vd v Rv) as (t0 & bs0 & V').
  destruct (u_rr 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) HoldUnl.d4 Rb) as (Rb' & Kb).
  assert (Nl : v_lids (HF.drop v t0 bs0) <> [] -> v_lids v <> []) by (intros N E; apply N; cbn [HF.drop v_lids]; rewrite E; reflexivity).
  exists (HF.drop v t0 bs0), pool, la, (filter act bk). split; [ exact V' | split; [ exact Hp | split; [ exact Hl | split; [ exact Rb' | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. assert (S : forall ch d, HoldUnl.sd d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d)) by exact (Kb k I). apply filter_In in I as (I & _). destruct (Bt k I) as ((t & Lt & D) & Dn). split; [ | rewrite (S Mfloat32 WMotRWorld.HITBOX_DOWN_OFF ltac:(sdk)); exact Dn ]. exists t.
    split; [ rewrite (S Mint32 WMotRWorld.O_INTERACT_TYPE ltac:(sdk)); exact Lt | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
    rewrite (S Mint32 HM.O_SUBT ltac:(sdk)). exact Ls.
  - assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m0 c at_ -> HM.off_at G m c at_).
    { intros c at_ Hc H hd s x y z q W Ol A1 A2 A3 A4. pose proof (NW.wcell_part lp m c hd s Hc W Ol) as Op. destruct (NW.k_wall lp m0 m F c hd s W Ol Op) as (W0 & O0).
      exact (NW.k_miss lp m0 m F s x y z q Op (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ intros U N E; exact (Off _ _ (or_intror eq_refl) (W2 U (Nl N) E)) | ] ].
    intros hd s x y z q W Ol A1 A2 A3 A4. pose proof (NW.wcell_part lp m _ hd s (or_introl eq_refl) W Ol) as Op. destruct (NW.k_wall lp m0 m F _ hd s W Ol Op) as (W0 & O0).
    exact (NW.k_miss lp m0 m F s x y z q Op (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. assert (T0 : HM.at_y v) by (destruct T as [T | (U & N & E)]; [ left; exact T | right; exact (conj U (conj (Nl N) E)) ]).
    destruct (Hy T0) as (bs & y & Sb & Ly & By). exists bs, y. split; [ exact Sb | split; [ | exact By ] ]. rewrite (u_gl Mfloat32 MS bs HM.M_PY ltac:(inl) Sb). exact Ly.
  - destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & E5 & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & I1 & Lm & _). rewrite E5 in Sg. injection Sg as <-. rewrite Lm in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) I1) as Hk.
    exists gmo, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact E5 | split; [ rewrite (u_gl Mint32 OLP._gMarioObject gmo 0 ltac:(inl) E5); exact Lm | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ rewrite u_slot; [ exact Lr | exact Hk | lek | lek ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    rewrite u_slot; [ exact Lh | exact Hk | lek | lek ].
  - refine (HM.dlg_mv G m0 m v _ eq_refl _ Hd). intros bs Sb x Lx. rewrite (u_gl Mfloat32 MS bs HM.M_PY ltac:(inl) Sb). exact Lx.
Qed.
Lemma u_place : BP.bplace G m0 -> BP.bplace G m.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & A & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  destruct (u_rr 9%nat _ lk ltac:(unfold OW.NLIST; lia) HoldUnl.d9 R9) as (R9' & K9). destruct (u_rr 4%nat _ bk ltac:(unfold OW.NLIST; lia) HoldUnl.d4 R4) as (R4' & K4).
  exists pool, la, (filter act lk), (filter act bk). split; [ exact Hp | split; [ exact Hl | split; [ exact R9' | split; [ exact R4' | split ] ] ] ].
  - intros k I. assert (S : forall ch d, HoldUnl.sd d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d)) by exact (K9 k I). apply filter_In in I as (I & _). destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | rewrite S; [ exact L | sdk ] ].
  - intros k I. assert (S : forall ch d, HoldUnl.sd d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d)) by exact (K4 k I). apply filter_In in I as (I & _).
    assert (Kf : forall d f, HoldUnl.sd d 4 -> BP.ldfl m0 pool (k * OW.OSZ + d) f -> BP.ldfl m pool (k * OW.OSZ + d) f) by (intros d f D1 H; unfold BP.ldfl; rewrite (S Mfloat32 d D1); exact H).
    assert (Ks : LidPlace.bstill m0 pool (k * OW.OSZ) -> LidPlace.bstill m pool (k * OW.OSZ)) by (intros (f & L & Z); exists f; split; [ rewrite S by sdk; exact L | exact Z ]).
    destruct (B k I) as (b & w & L & D). exists b, w. split; [ rewrite S; [ exact L | sdk ] | ].
    destruct D as [(E & X1 & X2 & Xr & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & Xr & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ sdk | exact X1 ] | split; [ apply Kf; [ sdk | exact X2 ] | split; [ apply Kf; [ sdk | exact Xr ] | exact (Ks X3) ] ] ].
    + split; [ exists y, v; split; [ apply Kf; [ sdk | exact Y1 ] | split; [ apply Kf; [ sdk | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ sdk | exact X1 ] | split; [ apply Kf; [ sdk | exact X2 ] | split; [ apply Kf; [ sdk | exact X3 ] | split; [ apply Kf; [ sdk | exact Xr ] | exact (Ks X4) ] ] ] ].
Qed.
(* over a list variable, as ObjLists.lists_g_same *)
Lemma u_lists : forall lv, OW.obj_w G bm m -> ObjLists.lists_g lv G m0 -> ObjLists.lists_g lv G m.
Proof.
  intros lv O' (p1 & l1 & gmo & rsx & S1 & S2 & S3 & R & (k0 & E0 & L0) & W). rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  rewrite R0 in R. injection R as <-. pose proof HI as ((_ & R') & _).
  assert (Dr : forall L, In L ObjLists.nt_rings -> nth L rs [] = filter act (nth L rs0 [])) by (intros L I; exact (@HoldUnl.done_ring lp ClearKeep.pf_off bm bc oc0 SafeB pool la m0 rs0 m rs HI L (u_out L I))).
  assert (I0 : In 0%nat ObjLists.nt_rings) by (unfold ObjLists.nt_rings; cbn; tauto).
  exists pool, la, gmo, rs. split; [ exact Hp | split; [ exact Hl | split; [ exact S3 | split; [ exact R' | split ] ] ] ].
  - exists k0. split; [ | rewrite (u_gl Mint32 OLP._gMarioObject gmo 0 ltac:(inl) S3); exact L0 ].
    destruct O' as (p1 & l1 & fl & gol & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & E5 & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R' in R1. injection R1 as <-. destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & I1 & _).
    rewrite (Dr 0%nat I0), E0 in I1 |- *. cbn [filter] in I1 |- *. destruct (act k0); [ reflexivity | destruct I1 ].
  - intros L k HL Hk. pose proof Hk as Hk0. rewrite (Dr L HL) in Hk0. apply filter_In in Hk0 as (Hk0 & _). destruct (W L k HL Hk0) as (id & b & o & A & B & C & D). exists id, b, o.
    assert (Ln : (L < OW.NLIST)%nat) by (unfold ObjLists.nt_rings in HL; cbn [In] in HL; unfold OW.NLIST; lia).
    rewrite (u_slot Mint32 k OW.O_CMD (ObjLoop.ring_k _ _ _ _ _ _ R0 Ln Hk0)) by lek. exact (conj A (conj B (conj C D))).
Qed.
Lemma u_mf : MarioStill.mflg G m0 -> MarioStill.mflg G m.
Proof.
  apply MarioStill.mf_same.
  - intros g S. pose proof (HoldUnl.fk_gl lp pool m0 m (proj1 (proj2 HI)) Mint32 OLP._gMarioObject 0 ltac:(inl)) as X. unfold gl in X. rewrite S, !CM.load_eq in X. exact X.
  - intros p1 g k f E1 _ Hk _ Lf. rewrite Hp in E1. injection E1 as <-. rewrite (u_slot Mint32 k 140 Hk) by lek. exact Lf.
Qed.
(* a finished coin is out: what the unload leaves on list 6 is active *)
Lemma u_red : OW.obj_w G bm m -> ListRel.red_live G m.
Proof.
  intros O'. pose proof HI as ((_ & R') & _ & KK & _).
  destruct O' as (p1 & l1 & fl & gol & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R' in R1. injection R1 as <-.
  exists pool, la, rs. do 3 (split; [ assumption | ]). intros k I _.
  destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C k (ObjRing.nth_in_concat _ _ _ I)) as (id & b & o & _ & _ & L). exists b, o. split; [ exact L | ]. intros _ p1 S1.
  rewrite Hp in S1. injection S1 as <-.
  destruct (HoldUnl.in_ring lp pool la Hp Hl m rs 6%nat k R' ltac:(unfold OW.NLIST; lia) I) as (Ic & Hk).
  pose proof (@HoldUnl.done_ring lp ClearKeep.pf_off bm bc oc0 SafeB pool la m0 rs0 m rs HI 6%nat (u_out 6%nat ltac:(unfold ObjLists.nt_rings; cbn; tauto))) as Dr.
  rewrite Dr in I. apply filter_In in I as (_ & Ac). unfold HoldUnl.act in Ac. rewrite (KK k Ic Hk Mint16signed OW.O_FLAGS ltac:(HoldUnl.sds)).
  destruct (Mem.load Mint16signed m0 pool (k * OW.OSZ + OW.O_FLAGS)) as [[| g | | | |]|]; try discriminate Ac. exists g. exact (conj eq_refl Ac).
Qed.
End UNLOAD.
(* at the unload every red coin left is active again *)
Theorem ex_unload : OP.call_rel G (fun m => AA Sn1 m /\ X5 Sn1 m) (EX Su) OLP._unload_deactivated_objects.
Proof.
  intros bf fd m0 vargs t m vr Sf Ff (HA & (Hh & ((B & C & D & E & Mf & _) & Md))) Ev. cbn [HF.AA] in HA.
  pose proof (HF.an_pc lp bm bc oc0 SafeB m0 HA) as HP. pose proof (HF.an_ow lp bm bc oc0 SafeB m0 HA) as O. destruct (hh_v Sn1 m0 Hh) as (v & V).
  assert (R : exists rs0, OW.rings m0 pool la = Some rs0).
  { pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & S1' & S2 & _ & _ & _ & _ & _ & W). rewrite Hp in S1'. injection S1' as <-. rewrite Hl in S2. injection S2 as <-.
    exists rs. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W). }
  destruct R as (rs0 & R0).
  destruct (@HoldUnl.outer_inv lp ClearKeep.pf_off H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool la Hp Hl m0 rs0 R0 bf fd vargs t m vr Sf Ff HP Ev) as (rs & HI).
  pose proof (HoldUnl.fk_sf lp bm pool m0 m O (proj1 (proj2 HI))) as F.
  split.
  2: { intros W b Sb. rewrite (EnvUnl.unl_two lp (pf := ClearKeep.pf_off) H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool Hp bf fd m0 vargs t m vr Sf Ff HP Ev level_update._sCurrPlayMode b ltac:(vm_compute; tauto) Sb). exact (Md W b Sb). }
  split; [ | split; [ | split ] ].
  - apply (u_more m0 m rs0 rs R0 HI O F B). intros v1 V1.
    destruct (@HoldUnl.view_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI HP v1 V1) as (t1 & bs & _ & Vd). exists t1, bs. exact Vd.
  - exact (u_place m0 m rs0 rs R0 HI C).
  - apply (EnvStage.env_mk lp).
    + eapply EnvStage.e_unload; [ eassumption .. | exact (conj HA (EnvStage.env_of3 lp m0 D)) | exact Ev ].
    + destruct (BE.be_file _ _ D) as (f & L & Bf). exists f. split; [ rewrite (HoldUnl.fk_gl lp pool m0 m (proj1 (proj2 HI))) by inl; exact L | exact Bf ].
  - exact (conj (u_lists m0 m rs0 rs R0 HI _ (LidUnl.pc_ow lp bm bc oc0 SafeB m (proj1 (proj1 HI))) E) (conj (u_mf m0 m rs0 rs HI Mf) (u_red m0 m rs0 rs HI (LidUnl.pc_ow lp bm bc oc0 SafeB m (proj1 (proj1 HI)))))).
Qed.

(* the body's own stores change no stage but from one with rls to another *)
Lemma ex_next : forall j, In j HF.small -> EX (HF.fro j) = EX (nth j HF.ends Se).
Proof. intros j I. unfold HF.small in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ reflexivity | ]). destruct I. Qed.

(* ---- 7. HoldFrame's pieces, all but the two object walks ---- *)
Theorem ex_pieces : forall b j, fblk b -> (j < 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (HF.fro j) m /\ OP.nrv G b m) /\ X5 (HF.fro j) m) (EX (nth j HF.ends Se)) (nth j HF.cps Sskip).
Proof.
  intros b j Fb Hj N11 N16. destruct (ex_debug2 (si := Sb)) as (D1 & _). destruct (ex_debug2 (si := Sp)) as (_ & D2).
  assert (C : forall i n f a c, nth_error [5; 6; 9; 11; 12; 14; 16; 18; 20; 23]%nat i = Some n ->
    nth_error [OLP._reset_debug_objectinfo; OLP._stub_debug_5; OLP._clear_dynamic_surfaces; OLP._update_terrain_objects;
      OLP._apply_mario_platform_displacement; OLP._detect_object_collisions; OLP._update_non_terrain_objects;
      OLP._unload_deactivated_objects; OLP._update_mario_platform; OLP._try_print_debug_mario_object_info] i = Some f ->
    existsb (Pos.eqb f) OP.uo_callees = true -> OP.call_rel G (fun m => AA a m /\ X5 a m) (EX c) f -> OP.srel G (OP.uo_env b) (fun m => (AA a m /\ OP.nrv G b m) /\ X5 a m) (EX c) (nth n HF.cps Sskip)).
  { intros i n f a c N F Uf S. rewrite (HF.cnth i n f N F). apply OP.srel_call; [ reflexivity | | ].
    - unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros ->.
      pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees _ (OP.existsb_in _ _ Uf)) as Q. cbv beta in Q. rewrite Pos.eqb_refl in Q. discriminate Q.
    - intros bf fd m vargs t m' vr Sf Ff ((Ha & _) & Hh) E. exact (S bf fd m vargs t m' vr Sf Ff (conj Ha Hh) E). }
  destruct (in_dec Nat.eq_dec j HF.small) as [I | I]; [ exact (eq_rect _ (fun f => OP.srel G (OP.uo_env b) _ f _) (ex_stores b j Fb I) _ (ex_next j I)) | ].
  assert (Hc : In j [5; 6; 9; 12; 14; 18; 20; 23; 24]%nat).
  { assert (Q : forallb (fun n => existsb (Nat.eqb n) (11 :: 16 :: HF.small)%nat || existsb (Nat.eqb n) [5; 6; 9; 12; 14; 18; 20; 23; 24]%nat) (seq 0 27) = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Q j ltac:(apply in_seq; lia)) as X. cbv beta in X. apply orb_true_iff in X as [X | X]; apply existsb_exists in X as (x & Ix & Ex); apply Nat.eqb_eq in Ex; subst x; [ | exact Ix ].
    destruct Ix as [Ix | [Ix | Ix]]; [ destruct (N11 (eq_sym Ix)) | destruct (N16 (eq_sym Ix)) | destruct (I Ix) ]. }
  destruct Hc as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]].
  - exact (C 0%nat _ _ Sb Sb eq_refl eq_refl eq_refl ex_reset).
  - refine (C 1%nat _ _ Sb Sb eq_refl eq_refl eq_refl _). intros bf fd m vargs t m' vr S F (_ & (_ & H)). exact (D1 bf fd m vargs t m' vr S F H).
  - exact (C 2%nat _ _ Sb Sb eq_refl eq_refl eq_refl ex_clear).
  - exact (C 4%nat _ _ St Sn0 eq_refl eq_refl eq_refl ex_plat).
  - exact (C 5%nat _ _ Sn0 Sn0 eq_refl eq_refl eq_refl ex_coll).
  - exact (C 7%nat _ _ Sn1 Su eq_refl eq_refl eq_refl ex_unload).
  - exact (C 8%nat _ _ Su Sp eq_refl eq_refl eq_refl ex_mplat).
  - refine (C 9%nat _ _ Sp Sp eq_refl eq_refl eq_refl _). intros bf fd m vargs t m' vr S F (HA & (_ & H)). exact (D2 bf fd m vargs t m' vr S F (conj HA H)).
  - intros le m t le' m' out ((Ha & _) & (Hh & H)) E. exact (ex_tsend b le m t le' m' out Fb Ha Hh H E).
Qed.
End EX.
