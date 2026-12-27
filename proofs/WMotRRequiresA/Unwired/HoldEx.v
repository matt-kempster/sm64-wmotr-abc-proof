(* ======================================================================= *)
(* HoldEx.v -- NonTerWalk.EX (more, bplace, buddy_env, lists_ok) through the *)
(* pieces of update_objects that are not object walks.                      *)
(*   ex_off    THE ONE LEMMA: a step whose changed blocks are none that EX    *)
(*             or the view reads keeps EX                                   *)
(*   ex_blind  update_objects' private frame block (was HoldAll.Hexb)       *)
(*   ex_glob   a store to a global nobody reads                             *)
(*   ex_counter, ex_debug2   gAreaUpdateCounter; two debug calls            *)
(* OPEN: the time word (NonTerWalk.k_more_v allows it), the other calls.    *)
(* The collision walk writes pool offsets 112..120, which k_ex's premise    *)
(* on the pool forbids though EX does not read them: weaken it first.       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor area level_update mario camera surface_load debug.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.Generic Require ClosedFrame.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderAnim RenderKeep ClearKeep DebugKeep CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldMore BuddyEnv BuddyPlace ObjLists EnvUnl EnvStage NonTerWalk SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Local Opaque CM.load.
Set Default Timeout 120.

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
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation fblk := (HF.fblk lp SafeB).
Notation EX := (NW.EX lp).

(* ---- 1. the footprint lemma ---- *)
Theorem ex_off : forall (W : block -> Prop) m m', OW.obj_w G bm m -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall ch b z, ~ W b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall id b, In id (NW.kids ++ hids) -> Genv.find_symbol G id = Some b -> ~ W b) ->
  (forall id bg b o, id = camera._gCamera \/ id = surface_load._sSurfaceNodePool -> Genv.find_symbol G id = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) -> ~ W b) ->
  EX m -> EX m'.
Proof.
  intros W m m' O N K I R H.
  destruct (off_hs lp bm Hbm_sym pool Hp W m m' O N K (fun id b Hi => I id b (in_or_app _ _ _ (or_intror Hi)))) as (S & F & _).
  - apply (I HoldSame.MS bm); [ apply in_or_app; left; unfold NW.kids; cbn; tauto | exact Hbm_sym ].
  - exact R.
  - refine (NW.k_ex lp bm SafeB pool la Hp Hl m m' O S F _ _ H).
    + intros id b ch z Hi Sb. exact (K ch b z (I id b (in_or_app _ _ _ (or_introl Hi)) Sb)).
    + intros ch k d _ _. apply K. apply (I OLP._gObjectPool pool); [ | exact Hp ]. apply in_or_app. right. unfold hids, hid0. cbn. tauto.
Qed.

(* ---- 2. the frame block; a store to a global ---- *)
Lemma dyn_ne : forall id bg, Genv.find_symbol G id = Some bg -> forall b, Ple (Genv.genv_next G) b -> b <> bg.
Proof. intros id bg Sg b N ->. pose proof (Genv.genv_symb_range G _ Sg) as R. unfold Ple, Plt in *. lia. Qed.
Theorem ex_blind : forall f b m m', Pj f m -> EX m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> EX m'.
Proof.
  intros f b m m' HA H (g & Hc & Hs & Hgb) U. apply (ex_off (fun b' => g b' = None) m m'); [ exact (pj_ow lp bm bc oc0 SafeB f m HA) | exact (Mem.unchanged_on_nextblock _ _ _ U) | | | | exact H ].
  - intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    + destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    + intros j _ ->. exact (M Hgb).
  - intros id b' _ Sb. exact (Hs id b' Sb).
  - intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L).
Qed.
Lemma ex_glob : forall f id bg ch z x m m', Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) (NW.kids ++ hids) = false ->
  Mem.store ch m bg z x = Some m' -> Pj f m -> EX m -> EX m'.
Proof.
  intros f id bg ch z x m m' Sg Q St HA H. pose proof (pj_ow lp bm bc oc0 SafeB f m HA) as O.
  apply (ex_off (fun b => b = bg) m m' O); [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl | | | | exact H ].
  - intros ch' b z' N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
  - intros id' b I Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as X. subst id'.
    assert (Y : existsb (Pos.eqb id) (NW.kids ++ hids) = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
  - intros id' bg' b o [-> | ->] Sg' L; apply (dyn_ne id bg Sg);
      [ exact (cam_dyn lp bm m (pj_ph lp bm bc oc0 SafeB f m HA) bg' b o Sg' L) | exact (pool_dyn lp bm m O bg' b o Sg' L) ].
Qed.
Theorem ex_counter : forall le m t le' m' out, Pj ClearKeep.pf_on m -> EX m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> EX m'.
Proof.
  intros le m t le' m' out HA E X. destruct (ClearKeep.auo_counter_store lp le m t le' m' out X) as (bg & x & Sg & St).
  exact (ex_glob _ area._gAreaUpdateCounter bg _ 0 _ m m' Sg ltac:(vm_compute; reflexivity) St HA E).
Qed.
Theorem ex_debug2 : OP.call_rel G EX EX OLP._stub_debug_5
  /\ OP.call_rel G (fun m => Pj ClearKeep.pf_on m /\ EX m) EX OLP._try_print_debug_mario_object_info.
Proof.
  split.
  - intros bf fd m vargs t m' vr Hs Hf H Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_stub5 bf fd Hs Hf) in Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & X). cbn [debug.f_stub_debug_5 fn_body] in X. inv X. exact H.
  - intros bf fd m vargs t m' vr Hs Hf (HA & H) Hev. rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_tp bf fd Hs Hf) in Hev.
    rewrite (DebugKeep.tp_id lp H12 _ _ _ _ _ (DebugKeep.pins_of lp bm bc oc0 SafeB m (pj_pc lp bm bc oc0 SafeB _ m HA)) Hev). exact H.
Qed.
End EX.
