(* ======================================================================= *)
(* StarLink.v -- THE RED-COIN STAR, read off the object world (GOAL 2,     *)
(* docs/TRUST.md row 0.3).                                                 *)
(*                                                                         *)
(* star_out ge bm m: in memory m                                           *)
(*   (coin)  red coin #2 is in an object list, runs bhvRedCoin at its     *)
(*           level position (2735, 3140, -3085), is active, and its        *)
(*           INTERACTED bit is clear: it has not been collected;          *)
(*   (count) the hidden red-coin star is in the object lists, and every    *)
(*           one there is at action 0 with a count < 8: it has not         *)
(*           started the star's spawn (its loop does at count 8);          *)
(*   (star)  no object in any object list runs a star script (star_cut),  *)
(*           is a bhvStarSpawnCoordinates, or -- Mario aside -- has the    *)
(*           interact type INTERACT_STAR_OR_KEY: there is no star to      *)
(*           touch, the red-coin one or any other.                         *)
(* HeightFrame.wmotr_noA_star_linked12 states it at every reached state.   *)
(*                                                                         *)
(* WHERE THE CONTENT IS.  star_out FOLLOWS from ObjWorld.obj_w (this       *)
(* file), and obj_w is part of the run invariant, so the corollary is     *)
(* CONDITIONAL in a strong sense: that obj_w survives a frame is what the  *)
(* capstone's open objects rows ask, and coin #2 is carried by them:       *)
(*   native_res_on at bhvMario@9 (bhv_mario_update: Mario's interactions   *)
(*     do not set coin #2's INTERACTED bit -- the contact argument),       *)
(*     bhvRedCoin@10 (bhv_red_coin_loop), bhvHiddenRedCoinStar@2 / @5;     *)
(*   pre_keep and post_keep (cur_obj_update around its dispatch loop).     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require object_list_processor behavior_data.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld ObjWorld ObjLoop BhvKeep BehaviorScripts.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.
Module OLP := object_list_processor.

(* interaction.h's INTERACT_STAR_OR_KEY: the type both star hitbox tables
   hold (BehaviorScripts.closure_itypes, from the generated initializers) *)
Definition INTERACT_STAR_OR_KEY : Z := 4096.

Lemma star_type_pinned :
  map snd (filter (fun p => Pos.eqb (fst p) (Ctypesdefs.ident_of_string "sCollectStarHitbox")
                            || Pos.eqb (fst p) (Ctypesdefs.ident_of_string "sSparkleSpawnStarHitbox"))
             BehaviorScripts.closure_itypes)
  = [Some INTERACT_STAR_OR_KEY; Some INTERACT_STAR_OR_KEY].
Proof. vm_compute. reflexivity. Qed.

(* slot k is red coin #2, not collected *)
Definition coin2_uncollected (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  OW.runs ge pool m k OW.REDS = true
  /\ OW.is_bhv ge pool m k OW.REDS
  /\ OW.can_pos m pool (k * OW.OSZ) 2735 3140 (-3085)
  /\ (exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f)
        /\ Int.and f Int.one = Int.one)
  /\ (exists s, Mem.load Mint32 m pool (k * OW.OSZ + OW.O_INTSTAT) = Some (Vint s)
        /\ Int.and s (Int.repr 32768) = Int.zero).

(* slot j, if it runs bhvHiddenRedCoinStar, still waits for coins *)
Definition hidden_star_waits (ge : genv) (pool : block) (m : mem) (j : Z) : Prop :=
  OW.runs ge pool m j OW.HSTARS = true ->
  Mem.load Mint32 m pool (j * OW.OSZ + OW.O_ACTION) = Some (Vint Int.zero)
  /\ exists c, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8.

(* slot k is no star *)
Definition not_a_star (ge : genv) (pool bm : block) (m : mem) (k : Z) : Prop :=
  (forall s, In s OW.star_cut -> OW.runs ge pool m k s = false)
  /\ ~ OW.is_bhv ge pool m k behavior_data._bhvStarSpawnCoordinates
  /\ (Mem.load Mint32 m bm WMotRWorld.MARIOOBJ_OFF = Some (OW.slot_v pool k)
      \/ exists t, Mem.load Mint32 m pool (k * OW.OSZ + WMotRWorld.O_INTERACT_TYPE) = Some (Vint t)
           /\ Int.unsigned t <> INTERACT_STAR_OR_KEY).

Definition star_out (ge : genv) (bm : block) (m : mem) : Prop :=
  exists pool la rs,
    Genv.find_symbol ge OLP._gObjectPool = Some pool
    /\ Genv.find_symbol ge OLP._gObjectListArray = Some la
    /\ OW.rings m pool la = Some rs
    /\ (exists k, In k (concat rs) /\ coin2_uncollected ge pool m k)
    /\ (exists j, In j (concat rs) /\ OW.runs ge pool m j OW.HSTARS = true)
    /\ (forall k, In k (concat rs) -> hidden_star_waits ge pool m k /\ not_a_star ge pool bm m k).

Lemma no_star_type : forall z, In z WMotRWorld.wmotr_interact_types -> z <> INTERACT_STAR_OR_KEY.
Proof.
  intros z H E. subst z.
  assert (A : existsb (Z.eqb INTERACT_STAR_OR_KEY) WMotRWorld.wmotr_interact_types = false) by (vm_compute; reflexivity).
  assert (B : existsb (Z.eqb INTERACT_STAR_OR_KEY) WMotRWorld.wmotr_interact_types = true)
    by (apply existsb_exists; exists INTERACT_STAR_OR_KEY; split; [ exact H | apply Z.eqb_refl ]).
  rewrite B in A. discriminate A.
Qed.

(* generic over the two lists, so nothing unfolds the live-script closure *)
Lemma cut_ne : forall l1 l2 : list ident, forallb (fun x => negb (existsb (Pos.eqb x) l2)) l1 = true ->
  forall x y, In x l1 -> In y l2 -> x <> y.
Proof.
  intros l1 l2 H x y Hx Hy ->. pose proof (proj1 (forallb_forall _ _) H y Hx) as A. cbv beta in A.
  assert (B : existsb (Pos.eqb y) l2 = true) by (apply existsb_exists; exists y; split; [ exact Hy | apply Pos.eqb_refl ]).
  rewrite B in A. discriminate A.
Qed.

Lemma runs_ld : forall ge pool m k id, OW.runs ge pool m k id = true ->
  exists b o, Genv.find_symbol ge id = Some b /\ OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros ge pool m k id H. unfold OW.runs in H.
  destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b o]|]; try discriminate H.
  exists b, o. exact (conj (OW.sym_is_sound _ _ _ H) eq_refl).
Qed.

Theorem star_out_of_ow : forall ge bm m, OW.obj_w ge bm m -> star_out ge bm m.
Proof.
  intros ge bm m (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C).
  exists pool, la, rs. split; [ exact S1 | split; [ exact S2 | split; [ exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) | ] ] ].
  destruct (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ C) as ((k & Hk & (R & B & P & F & I & _)) & _ & _ & ((j & Hj & (Rj & _)) & _)).
  split; [ exists k; exact (conj Hk (conj R (conj B (conj P (conj F I))))) | ].
  split; [ exists j; split; [ apply in_concat; exists (nth OW.HS_LIST rs []); split; [ | exact Hj ] | exact Rj ] | ].
  { destruct (Nat.lt_ge_cases OW.HS_LIST (List.length rs)) as [L | L]; [ exact (nth_In _ _ L) | ].
    rewrite (nth_overflow _ _ L) in Hj. destruct Hj. }
  intros i Hi. split; [ | split; [ | split ] ].
  - intros Ri. destruct (runs_ld _ _ _ _ _ Ri) as (b & o & Hs & L).
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C i Hi) as (_ & _ & _ & _ & T).
    exact (OW.hstar_at ge pool m i b o T Hs L).
  - intros s Hs. destruct (OW.runs ge pool m i s) eqn:Rs; [ exfalso | reflexivity ].
    destruct (runs_ld _ _ _ _ _ Rs) as (b & o & Hsb & L).
    destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C i Hi) as (id & b' & o' & Hin & Hid & L').
    unfold OW.ld32 in L. rewrite OW.CM.load_eq, L' in L. injection L as -> _.
    exact (cut_ne _ _ OW.star_cut_not_live s id Hs Hin (Genv.genv_vars_inj ge _ _ Hsb Hid)).
  - exact (proj1 (OW.ow_red _ _ _ _ _ _ _ _ _ _ _ _ C i Hi)).
  - destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & _ & _ & Lb & Kd).
    destruct (Z.eq_dec i km) as [-> | Ne]; [ left; exact Lb | right ].
    destruct (Kd i Hi Ne) as (t & Lt & Ht & _). exists t. exact (conj Lt (no_star_type _ Ht)).
Qed.
