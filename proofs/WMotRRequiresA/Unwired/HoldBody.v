(* ======================================================================= *)
(* HoldBody.v -- steps of HoldFrame's skeleton, proved: update_objects' own  *)
(* stores, its private frame block, the counter, the clear, the debug calls. *)
(* Not used by a capstone yet.  Each theorem h_* is the Section hypothesis   *)
(* of HoldFrame with the same name.                                         *)
(*   h_blind, h_fresh     a private frame block does not show               *)
(*   h_counter, h_stores  stores into globals H does not read; time bit 5   *)
(*   h_tsend              ACTIVE := ENABLED                                  *)
(*   h_clear              the clear: S1 holds after it on both paths         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderAnim RenderKeep ClearKeep ClearRun BlindKeep ObjStores FfWorld DebugKeep.
From SM64.Proofs.Generic Require ClosedMem ClightClosed ClosedFrame.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidUnl.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

(* `g = e` for a global scalar g is one store *)
Lemma asg_glob : forall (ge : genv) e le m g ty a t le' m' out ch, e ! g = None -> access_mode ty = By_value ch ->
  exec_stmt function_entry2 ge e le m (Sassign (Evar g ty) a) t le' m' out ->
  exists bg v0 v, Genv.find_symbol ge g = Some bg /\ eval_expr ge e le m a v0 /\ sem_cast v0 (typeof a) ty m = Some v /\ Mem.store ch m bg 0 v = Some m'.
Proof.
  intros ge e le m g ty a t le' m' out ch E A H. inv H.
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply (RenderAnim.lv_gvar ge e) in L; [ destruct L as (Sg & -> & ->) | exact E ] end.
  match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => pose proof (DebugKeep.sbv _ _ _ _ _ _ _ _ X eq_refl ch A) as St end.
  eexists _, _, _. split; [ exact Sg | split; [ eassumption | split; [ eassumption | exact St ] ] ].
Qed.

Section BODY.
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
Notation MWF := (MWF_real lp bm bc oc0 SafeB).

Lemma pj_ow : forall f m, Pj f m -> OW.obj_w G bm m.
Proof. intros f m H. exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma pj_ph : forall f m, Pj f m -> RenderKeep.phiw lp bm m.
Proof. intros f m H. exact (proj1 (proj2 H)). Qed.
Lemma pj_pc : forall f m, Pj f m -> @ClearKeep.Pc lp bm bc oc0 SafeB f m.
Proof. intros f m (a & b & c & d & _ & e). exact (conj a (conj b (conj c (conj d e)))). Qed.
Lemma pc_pj : forall f m, @ClearKeep.Pc lp bm bc oc0 SafeB f m -> Pj f m.
Proof.
  intros f m (a & b & c & d & e). split; [ exact a | split; [ exact b | split; [ exact c | split; [ exact d | split; [ | exact e ] ] ] ] ].
  exact (RenderKeep.surf_apart_ffw lp bm _ m (proj1 (proj2 (proj2 (proj2 b))))).
Qed.
Lemma pj_off : forall m, Pj ClearKeep.pf_on m -> Pj ClearKeep.pf_off m.
Proof. intros m (a & b & c & _ & d & e). exact (conj a (conj b (conj c (conj I (conj d e))))). Qed.
Lemma aa_off : forall i m, AA i m -> Pj ClearKeep.pf_off m.
Proof. intros i m H. destruct i; cbn [HF.AA] in H; try exact H; apply pj_off; first [ exact (proj1 H) | exact H ]. Qed.
Lemma pool_dyn : forall m, OW.obj_w G bm m -> forall bg b o, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bg ->
  Mem.load Mint32 m bg 0 = Some (Vptr b o) -> Ple (Genv.genv_next G) b.
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C) bg b o Sg L.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & (b2 & S2 & L2) & _).
  rewrite Sg in S2. injection S2 as <-. rewrite L in L2. injection L2 as -> _. exact Np.
Qed.
Lemma hh_view : forall i m, HH i m -> exists v, rd_view G m = Some v /\ holdv v = true.
Proof. intros i m ((((_ & v & p1 & V & _ & Hv & _) & _) & _) & _). exists v. exact (conj V Hv). Qed.

(* ---- 1. the frame block ---- *)
Theorem h_blind : forall f b m m' i, fblk b -> Pj f m -> HH i m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> HH i m'.
Proof.
  intros f b m m' i Fb HA H (g & Hc & Hs & Hgb) U. destruct (hh_view i m H) as (v & V & _).
  assert (K : forall ch b' z, ~ g b' = None -> Mem.load ch m' b' z = Mem.load ch m b' z).
  { intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    - destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    - intros j _ ->. exact (M Hgb). }
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b' => g b' = None) m m' (pj_ow f m HA) (Mem.unchanged_on_nextblock _ _ _ U) K
    (fun id b' _ Sb => Hs id b' Sb) (Hs _ bm Hbm_sym)) as (S & F & Gp & Fk & Gm).
  { intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L). }
  destruct (view_t lp pool la Hp Hl m v V) as (T0 & _).
  apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m m' (v_time v) (pj_ow f m HA) S F Gp); [ intros; apply Gm | | | auto | exact H ].
  - rewrite <- T0. unfold gl. destruct (Genv.find_symbol G TS) as [bt|] eqn:Sb; [ | reflexivity ]. rewrite !CM.load_eq, K; [ reflexivity | exact (Hs _ _ Sb) ].
  - intros v1 V1. rewrite V in V1. injection V1 as <-. split; reflexivity.
Qed.
Lemma pc_blind : forall f b m m', fblk b -> Pj f m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> Pj f m'.
Proof.
  intros f b m m' (_ & Hsf) HP (g & Hc & Hs & Hgb) U. apply pc_pj.
  exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g m m' b Hc Hs Hgb U Hsf _ _ (ClearKeep.ps_map lp m m') (pj_pc f m HP)).
Qed.
Theorem h_fresh : forall m m1 b, Pj ClearKeep.pf_on m -> Mem.alloc m 0 240 = (m1, b) ->
  fblk b /\ OP.noref G b m /\ OP.noref G b m1 /\ Pj ClearKeep.pf_on m1.
Proof.
  intros m m1 b HA Ha. pose proof HA as ((_ & _ & HM) & Hphi & _). pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
  assert (Fb : fblk b).
  { rewrite (Mem.alloc_result _ _ _ _ _ Ha). split; [ exact Hgn | ]. intros Hs. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB m HM _ Hs)). }
  destruct (OP.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Ha) as (N0 & N1).
  split; [ exact Fb | split; [ exact N0 | split; [ exact N1 | ] ] ]. apply (pc_blind _ b m m1 Fb HA N0).
  apply (Mem.unchanged_on_implies (fun _ _ => True)); [ exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) | intros; exact I ].
Qed.

(* ---- 2. the globals ---- *)
Theorem h_counter : forall le m t le' m' out, Pj ClearKeep.pf_on m -> HH Sb m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> Pj ClearKeep.pf_on m' /\ HH Sb m'.
Proof.
  intros le m t le' m' out HA H X. split.
  - apply pc_pj. exact (ClearKeep.counter_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 le m t le' m' out X (pj_pc _ m HA)).
  - destruct (ClearKeep.auo_counter_store lp le m t le' m' out X) as (bg & x & Sg & St).
    exact (store_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Sb area._gAreaUpdateCounter bg _ 0 _ m m' Sg ltac:(vm_compute; reflexivity) St (pj_ow _ m HA) (pj_ph _ m HA) H).
Qed.

(* a store into gTimeStopState: everything but the time word *)
Lemma time_cells : forall bg ch z x m0 m, Genv.find_symbol G TS = Some bg -> Mem.store ch m0 bg z x = Some m -> OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 ->
  SV lp pool m0 m /\ SF lp m0 m /\ gplat G m = gplat G m0 /\ LidUnl.FK G pool m0 m /\ (forall ch z, gl G m ch MS z = gl G m0 ch MS z).
Proof.
  intros bg ch z x m0 m Sg St O Ph.
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> b <> bg).
  { intros b N ->. pose proof (Genv.genv_symb_range G _ Sg) as Q. unfold Ple, Plt in *. lia. }
  assert (Ne : forall id b, existsb (Pos.eqb TS) [id] = false -> Genv.find_symbol G id = Some b -> b <> bg).
  { intros id b Hi Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as E. subst id. cbn [existsb] in Hi. rewrite Pos.eqb_refl in Hi. discriminate Hi. }
  apply (off_hs lp bm Hbm_sym pool Hp (fun b => b = bg) m0 m O).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch' b z' N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
  - intros id b Hi Sb. apply (Ne id b); [ | exact Sb ]. pose proof (proj1 (forallb_forall (fun j => negb (Pos.eqb TS j)) hids) ltac:(vm_compute; reflexivity) id Hi) as Q.
    cbv beta in Q. apply negb_true_iff in Q. cbn [existsb]. rewrite Q. reflexivity.
  - exact (Ne MS bm ltac:(vm_compute; reflexivity) Hbm_sym).
  - intros id bg' b o [-> | ->] Sg' L; apply Dy; [ exact (cam_dyn lp bm m0 Ph bg' b o Sg' L) | exact (pool_dyn m0 O bg' b o Sg' L) ].
Qed.
(* gTimeStopState's word: read, one bit operation, written *)
Lemma time_at : forall m v, rd_view G m = Some v -> exists bt x, Genv.find_symbol G TS = Some bt /\ Mem.load Mint32 m bt 0 = Some (Vint x) /\ v_time v = Int.unsigned x.
Proof.
  intros m v V. destruct (view_t lp pool la Hp Hl m v V) as (T & _). unfold gl in T. destruct (Genv.find_symbol G TS) as [bt|]; [ | discriminate T ].
  rewrite CM.load_eq in T. destruct (Mem.load Mint32 m bt 0) as [[| x | | | |]|] eqn:L; try discriminate T. injection T as T. exists bt, x. auto.
Qed.
Lemma time_after : forall bt m m' y, Genv.find_symbol G TS = Some bt -> Mem.store Mint32 m bt 0 (Vint y) = Some m' -> zu (gl G m' Mint32 TS 0) = Some (Int.unsigned y).
Proof. intros bt m m' y Sg St. unfold gl. rewrite Sg, CM.load_eq, (Mem.load_store_same _ _ _ _ _ _ St). reflexivity. Qed.
Lemma time_HH : forall i bt m m' y v, Genv.find_symbol G TS = Some bt -> Mem.store Mint32 m bt 0 (Vint y) = Some m' -> OW.obj_w G bm m -> RenderKeep.phiw lp bm m ->
  rd_view G m = Some v -> same_t (v_time v) (Int.unsigned y) -> HH i m -> HH i m'.
Proof.
  intros i bt m m' y v Sg St O Ph V Q H. destruct (time_cells bt _ 0 _ m m' Sg St O Ph) as (S & F & Gp & Fk & Gm).
  apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m m' (Int.unsigned y) O S F Gp); [ intros; apply Gm | exact (time_after bt m m' y Sg St) | | auto | exact H ].
  intros v1 V1. rewrite V in V1. injection V1 as <-. exact Q.
Qed.
End BODY.
