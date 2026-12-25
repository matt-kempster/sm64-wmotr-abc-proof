(* ===================================================================== *)
(* TabDef (GOAL 2, 2026-12-25): TABS, the writable global tables that open  *)
(* rows read and the game never writes.  A conjunct of FfWorld.lvl_w        *)
(* (accessor lvl_w_tabs).  The C declares them without const, so without    *)
(* it a row about code that reads one ranges over states with any contents  *)
(* (FOUND: act_freefall_land and Hobj_ter_ctr were false that way).         *)
(* TABS ge m: every initializer cell of a tab_ids table loads as the        *)
(* generated initializer says, and no load reaches past the table.          *)
(* The reading lemmas, boot and the store census are in Tabs.v; the real    *)
(* start and the first real frame in TabsStart.v.                           *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Memdata
  Globalenvs Ctypes Clight.
From SM64.Generated Require behavior_actions obj_behaviors object_list_processor
  mario_actions_moving math_util.
From SM64.Proofs Require Import LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable.
Import ListNotations.
Local Open Scope Z_scope.

Module BA := behavior_actions.
Module OB := obj_behaviors.

Local Open Scope string_scope.
Definition tab_rows : list (ident * string) :=
  [ (mario_actions_moving._sFreefallLandAction, "MvRow.mov_rest_rows: act_freefall_land");
    (BA._sExclamationBoxActions, "Hobj_ter_ctr; native_res_on bhvExclamationBox@8");
    (BA._sOpenedCannonActions, "native_res_on bhvCannon@12");
    (BA._sExclamationBoxContents, "native_res_on bhvExclamationBox@8");
    (BA._sExclamationBoxHitbox, "native_res_on bhvExclamationBox@8");
    (OB._sRedCoinHitbox, "native_res_on bhvRedCoin@7");
    (BA._sYellowCoinHitbox, "native_res_on bhvYellowCoin@3, bhvCoinFormationSpawn@4");
    (OB._sCapHitbox, "native_res_on bhvNormalCap@6, bhvWingCap@5");
    (object_list_processor._sParticleTypes, "native_res_on bhvMario@9");
    (BA._sWaterSplashDropletParams, "native_res_on bhvWaterSplash@6, @9");
    (math_util._gSineTable, "the surface loader: native_res_on bhvCannonClosed@10, bhvExclamationBox@8") ].
Local Close Scope string_scope.
Definition tab_ids : list ident := map fst tab_rows.
(* ... spelled out, for case analysis (tab_ids is opaque below) *)
Definition tab_l : list ident :=
  [mario_actions_moving._sFreefallLandAction; BA._sExclamationBoxActions; BA._sOpenedCannonActions;
   BA._sExclamationBoxContents; BA._sExclamationBoxHitbox; OB._sRedCoinHitbox; BA._sYellowCoinHitbox;
   OB._sCapHitbox; object_list_processor._sParticleTypes; BA._sWaterSplashDropletParams; math_util._gSineTable].
Lemma tab_l_eq : forall t, In t tab_ids -> In t tab_l.
Proof. intros t H. exact H. Qed.

(* ---------------------------------------------------------------------- *)
(* 1. The initializers: the one TU that gives the table data (the others    *)
(*    declare it extern).                                                   *)
(* ---------------------------------------------------------------------- *)
Definition no_data (l : list init_data) : bool :=
  match l with [] => true | [Init_space _] => true | _ => false end.
Definition has_tab (t : ident) (p : Clight.program) : bool :=
  match (prog_defmap p) ! t with
  | Some (Gvar v) => negb (no_data (gvar_init v)) && negb (gvar_volatile v) | _ => false end.
Definition tini (t : ident) : list init_data :=
  match find (has_tab t) lprogs with
  | Some p => match (prog_defmap p) ! t with Some (Gvar v) => gvar_init v | _ => [] end
  | None => []
  end.

(* tini, computed once *)
Definition tini_tab : list (ident * list init_data) :=
  [ (mario_actions_moving._sFreefallLandAction, gvar_init mario_actions_moving.v_sFreefallLandAction);
    (BA._sExclamationBoxActions, gvar_init BA.v_sExclamationBoxActions);
    (BA._sOpenedCannonActions, gvar_init BA.v_sOpenedCannonActions);
    (BA._sExclamationBoxContents, gvar_init BA.v_sExclamationBoxContents);
    (BA._sExclamationBoxHitbox, gvar_init BA.v_sExclamationBoxHitbox);
    (OB._sRedCoinHitbox, gvar_init OB.v_sRedCoinHitbox);
    (BA._sYellowCoinHitbox, gvar_init BA.v_sYellowCoinHitbox);
    (OB._sCapHitbox, gvar_init OB.v_sCapHitbox);
    (object_list_processor._sParticleTypes, gvar_init object_list_processor.v_sParticleTypes);
    (BA._sWaterSplashDropletParams, gvar_init BA.v_sWaterSplashDropletParams);
    (math_util._gSineTable, gvar_init math_util.v_gSineTable) ].

Lemma tini_value : map (fun t => (t, tini t)) tab_ids = tini_tab.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_defd : forallb (fun t => existsb (has_tab t) lprogs) tab_ids = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tini_def : forall t, In t tab_ids -> exists i p v, nth_error lprogs i = Some p
    /\ (prog_defmap p) ! t = Some (Gvar v) /\ gvar_init v = tini t
    /\ no_data (tini t) = false /\ gvar_volatile v = false.
Proof.
  intros t Ht. pose proof (proj1 (forallb_forall _ _) tab_defd t Ht) as Hx. cbv beta in Hx.
  unfold tini. destruct (find (has_tab t) lprogs) as [p|] eqn:Ef.
  - pose proof (find_some _ _ Ef) as (Hin & HP). unfold has_tab in HP.
    destruct ((prog_defmap p) ! t) as [[f|v]|] eqn:Ed; try discriminate HP.
    apply andb_prop in HP as [H1 H2]. apply negb_true_iff in H1, H2.
    destruct (In_nth_error _ _ Hin) as (i & Hi).
    exists i, p, v. repeat split; assumption.
  - exfalso. apply existsb_exists in Hx as (p & Hin & Hp).
    rewrite (find_none _ _ Ef p Hin) in Hp. discriminate Hp.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. TABS.                                                                 *)
(* ---------------------------------------------------------------------- *)
(* (no tactic may compute an initializer or walk the TU list) *)
Global Opaque tini tab_ids.
Definition tab_at (ge : genv) (m : mem) (b : block) (l : list init_data) : Prop :=
  Genv.load_store_init_data ge m b 0 l
  /\ forall ch z v, Mem.load ch m b z = Some v -> 0 <= z /\ z + size_chunk ch <= init_data_list_size l.

Definition TABS (ge : genv) (m : mem) : Prop :=
  forall t b, In t tab_ids -> Genv.find_symbol ge t = Some b -> tab_at ge m b (tini t).

Definition tab_blk (ge : genv) (b : block) : Prop := exists t, In t tab_ids /\ Genv.find_symbol ge t = Some b.

(* THE KEEPER *)
Lemma tabs_keep : forall (ge : genv) m m',
  (forall b ch z, tab_blk ge b -> Mem.load ch m' b z = Mem.load ch m b z) -> TABS ge m -> TABS ge m'.
Proof.
  intros ge m m' U T t b Ht Hs. destruct (T t b Ht Hs) as (P & R).
  assert (K : forall ch z, Mem.load ch m' b z = Mem.load ch m b z) by (intros ch z; exact (U b ch z (ex_intro _ t (conj Ht Hs)))).
  split; [ exact (Genv.load_store_init_data_invariant _ _ _ _ K _ _ P) | ].
  intros ch z v L. rewrite K in L. exact (R ch z v L).
Qed.

(* the same from a footprint, given the blocks are valid (every invariant
   here has "globals lie below nextblock") *)
Lemma tabs_unch : forall (ge : genv) (F : block -> Z -> Prop) m m', Mem.unchanged_on F m m' ->
  (forall b, tab_blk ge b -> Mem.valid_block m b) ->
  (forall b o, tab_blk ge b -> F b o) -> TABS ge m -> TABS ge m'.
Proof.
  intros ge F m m' U V H. apply tabs_keep. intros b ch z Hb.
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V b Hb)). intros i _. exact (H b i Hb).
Qed.

(* ... and from one store / a free elsewhere *)
Lemma tabs_store : forall (ge : genv) ch m b z v m', Mem.store ch m b z v = Some m' -> ~ tab_blk ge b ->
  TABS ge m -> TABS ge m'.
Proof.
  intros ge ch m b z v m' S N. apply tabs_keep. intros b' ch' z' Hb.
  apply (Mem.load_store_other _ _ _ _ _ _ S). left. intros ->. exact (N Hb).
Qed.

