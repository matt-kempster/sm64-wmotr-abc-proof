(* ======================================================================= *)
(* BuddyStep.v -- the cannon buddy's loop code (bhv_bobomb_buddy_loop of     *)
(* bhvBobombBuddyOpensCannon) keeps clause H (LidHold.holdv), and leaves     *)
(* H's surface half asking nothing new.                                     *)
(*                                                                          *)
(* The branches.  a = oAction, s = oBobombBuddyCannonStatus, i =             *)
(* oInteractStatus, act / st = Mario's action and state, cut = the camera's *)
(* cutscene, ob = sObjectCutscene, rc = gRecentCutscene.  Every branch ends *)
(* with i := 0.  A busy buddy (a = 2, 3 or bit 15 of i) has Mario waiting or *)
(* reading beside him, so (busy_lids) an unlocked lid is there only if held. *)
(*                                                                          *)
(*  branch            H's cells written        why H survives               *)
(*  a = 0 idle        a := 2 if i = 0x8000;    bit 15 already made him busy  *)
(*                    x, z, speed (step)       object_step must keep `placed`*)
(*  a = 2 turn        a := 3 or nothing        busy before and after        *)
(*  a = 3, waiting    act := reading, st := 0  not held, so no unlocked lid *)
(*  a = 3, st < 8     nothing                                                *)
(*  a = 3, st = 8:                                                           *)
(*   role 0 (advice)  ob, rc; at the reply     role 0 is not held           *)
(*                    st := 9, a := 0                                        *)
(*   s = 0 dialog     ob := 162, rc := 0       not held, lids locked        *)
(*         reply      UNLOCK, s := 1           cut = 0 here, so hv_stop says *)
(*                                             no stop is requested; rc = 0; *)
(*                                             lids at clock 0: D2 starts   *)
(*         reply      UNLOCK, s := 3 when no   needs: no live lid is left   *)
(*                    lid is found             (Hnear)                      *)
(*   s = 1 camera     ob := 150, rc := 0       still held, cam holds        *)
(*         done       s := 2 (rc = 150)        cam is false for every lid   *)
(*                                             clock, so no lid is left     *)
(*   s = 2 dialog     ob, rc; s := 3           no unlocked lid is left      *)
(*   s = 3 let go     st := 9, a := 0, s := 2  no unlocked lid is left      *)
(* Verdict: H survives every branch.  Two of them rest on what `sqrtf`       *)
(* returns (TRUST 3.5, value), which no capstone assumes today:             *)
(*  - Hstep: on flat ground the speed is sqrtf(0) times the friction, so an *)
(*    arbitrary result would make the buddy walk away;                      *)
(*  - Hnear: cur_obj_nearest_object_with_behavior finds the lid only if     *)
(*    sqrtf(d2) < 131072.  A NaN gives NULL, s := 3, and the buddy would    *)
(*    let Mario go while the unlocked lids are still there: H would break.  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidStep LidPlat.
Import ListNotations.
Local Open Scope Z_scope.
Module OB := obj_behaviors.

(* ======================================================================= *)
(* 1. The clause: what each branch does to the view.                         *)
(* ======================================================================= *)
(* the view v0 with the cells the buddy's code may change *)
Definition vw (v0 : view) (u : bool) (act st ob rc : Z) (b : bud) : view :=
  {| v_unl := u; v_act := act; v_st := st; v_sx := v_sx v0; v_sz := v_sz v0; v_ox := v_ox v0; v_oz := v_oz v0;
     v_time := v_time v0; v_cut := v_cut v0; v_ctm := v_ctm v0; v_shot := v_shot v0; v_obj := ob; v_rec := rc;
     v_lids := v_lids v0; v_buds := [b] |}.
Definition bb (b : bud) (a s i : Z) : bud :=
  {| b_a := a; b_s := s; b_i := i; b_r := b_r b; b_x := b_x b; b_z := b_z b; b_v := b_v b; b_h := b_h b |}.
Lemma vw_eta : forall v b, v_buds v = [b] -> v = vw v (v_unl v) (v_act v) (v_st v) (v_obj v) (v_rec v) b.
Proof. intros [] b H. cbn in H. subst. reflexivity. Qed.
Lemma bb_eta : forall b, bb b (b_a b) (b_s b) (b_i b) = b.
Proof. intros []. reflexivity. Qed.

Lemma apart : forall x, btw 3500 3870 x = true -> btw (-2000) 2000 x = true -> False.
Proof.
  intros x A B. destruct (LidPlat.btw_cast 3500 3870 x ltac:(lia) ltac:(lia) A) as (X & Ex & Rx).
  destruct (LidPlat.btw_cast (-2000) 2000 x ltac:(lia) ltac:(lia) B) as (Y & Ey & Ry).
  rewrite Ex in Ey. injection Ey as Ey. lia.
Qed.
Lemma ib : forall a b : bool, implb a b = true <-> (a = true -> b = true).
Proof. intros [] []; cbn; intuition congruence. Qed.
Ltac sb := repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as (? & ?) end.

Section PURE.
Variables (v0 : view) (b0 : bud).
Hypothesis H : holdv v0 = true.
Hypothesis B : v_buds v0 = [b0].

Definition locked (l : lid) : bool := live l && (l_a l =? 0) && (l_p l =? 0).

Lemma prt : implb (v_cut v0 =? 0) ((v_ctm v0 =? 0) && (v_shot v0 =? 0)) = true
  /\ implb (Z.testbit (v_time v0) T_REQ) (isin (v_act v0) STOPA || isin (v_cut v0) STOPC) = true
  /\ placed b0 = true /\ implb (busy b0) (talk v0) = true /\ isin (b_a b0) [0; 2; 3] = true
  /\ forallb at_start (v_lids v0) = true.
Proof.
  pose proof H as K. unfold holdv in K. rewrite B in K. cbn [forallb] in K. sb. repeat (split; [ assumption | ]). assumption.
Qed.

(* what the buddy's run must leave *)
Definition Fin (u : bool) (act st ob rc : Z) (b : bud) : Prop :=
  holdv (vw v0 u act st ob rc b) = true
  /\ (forall l, In l (v_lids v0) -> u = true -> held (vw v0 u act st ob rc b) = false -> v_unl v0 = true /\ held v0 = false).

Lemma mkH : forall u act st ob rc b,
  implb (Z.testbit (v_time v0) T_REQ) (isin act STOPA || isin (v_cut v0) STOPC) = true ->
  placed b = true -> implb (busy b) (talk (vw v0 u act st ob rc b)) = true -> isin (b_a b) [0; 2; 3] = true ->
  (forall l, In l (v_lids v0) -> lid_ok (vw v0 u act st ob rc b) l = true) -> holdv (vw v0 u act st ob rc b) = true.
Proof.
  intros u act st ob rc b K1 K2 K3 K4 K5. destruct prt as (P1 & _ & _ & _ & _ & P6). unfold holdv.
  cbn [vw v_cut v_ctm v_shot v_time v_act v_buds v_lids length forallb]. rewrite P1, K1, K2, K3, K4, P6. cbn [andb].
  apply forallb_forall. exact K5.
Qed.

(* a lid beside a busy buddy: locked, or held *)
Lemma busy_lids : busy b0 = true -> forall l, In l (v_lids v0) ->
  if v_unl v0 then held v0 = true /\ d2 v0 l = true else locked l = true.
Proof.
  intros Hb l I. destruct prt as (_ & _ & _ & P4 & _). pose proof (proj1 (ib _ _) P4 Hb) as T. clear P4.
  pose proof (holdv_lid v0 l H I) as K. unfold lid_ok in K. destruct (v_unl v0); [ | exact K ].
  assert (Nb : box v0 = false).
  { destruct (box v0) eqn:E; [ exfalso | reflexivity ]. unfold box in E. unfold talk, near in T. sb. eapply apart; eassumption. }
  unfold d0 in K. rewrite Nb, !andb_false_r in K. cbn [orb] in K. split; [ | exact K ]. unfold d2 in K. sb. assumption.
Qed.
(* busy and not held: no lid is unlocked *)
Lemma busy_free : busy b0 = true -> held v0 = false -> forall l, In l (v_lids v0) -> v_unl v0 = false /\ locked l = true.
Proof. intros Hb Hh l I. pose proof (busy_lids Hb l I) as K. destruct (v_unl v0); [ destruct K; congruence | split; [ reflexivity | exact K ] ]. Qed.

Lemma held3 : held v0 = true -> b_a b0 = 3 /\ b_s b0 = 1 /\ b_r b0 = 1 /\ v_act v0 = A_READ.
Proof.
  intros K. unfold held in K. rewrite B in K. cbn [forallb] in K. sb.
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end. repeat split; assumption.
Qed.
Lemma nheld : b_a b0 <> 3 \/ b_s b0 <> 1 \/ b_r b0 <> 1 \/ v_act v0 <> A_READ -> held v0 = false.
Proof. intros K. destruct (held v0) eqn:E; [ apply held3 in E; intuition congruence | reflexivity ]. Qed.

(* ---- idle and turning ---- *)
Lemma fin_calm : forall b, b_a b0 <> 3 -> placed b = true -> isin (b_a b) [0; 2; 3] = true -> (busy b = true -> busy b0 = true) ->
  Fin (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b.
Proof.
  intros b N3 Pb Ab Bb. pose proof (nheld (or_introl N3)) as Nh. destruct prt as (_ & P2 & _ & P4 & _ & _). split.
  - apply mkH; [ exact P2 | exact Pb | | exact Ab | ].
    + apply ib. intros K. exact (proj1 (ib _ _) P4 (Bb K)).
    + intros l I. pose proof (holdv_lid v0 l H I) as K. unfold lid_ok in K |- *. cbn [vw v_unl]. destruct (v_unl v0); [ | exact K ].
      unfold d2 in K. rewrite Nh in K. cbn [andb] in K. rewrite orb_false_r in K. apply orb_true_intro. left. exact K.
  - intros l _ U _. split; assumption.
Qed.

(* ---- talking ---- *)
Hypothesis A3 : b_a b0 = 3.
Lemma bz : busy b0 = true.
Proof. unfold busy. rewrite A3. reflexivity. Qed.
Lemma tk : talk v0 = true.
Proof. destruct prt as (_ & _ & _ & P4 & _). exact (proj1 (ib _ _) P4 bz). Qed.
Lemma tk_act : v_act v0 = A_WAIT \/ v_act v0 = A_READ /\ v_st v0 <= 8.
Proof.
  pose proof tk as T. unfold talk in T. sb. match goal with K : (_ || _) = true |- _ => apply orb_prop in K as [K | K] end; sb.
  - left. apply Z.eqb_eq. assumption.
  - right. split; [ apply Z.eqb_eq | apply Z.leb_le ]; assumption.
Qed.
Lemma req : implb (Z.testbit (v_time v0) T_REQ) (isin A_READ STOPA || isin (v_cut v0) STOPC) = true.
Proof.
  destruct prt as (_ & P2 & _). apply ib. intros K. pose proof (proj1 (ib _ _) P2 K) as Q.
  destruct tk_act as [E | (E & _)]; rewrite E in Q; exact Q.
Qed.

Lemma fin_talk : forall u st ob rc a s, a = 3 /\ st <= 8 \/ a = 0 ->
  (forall l, In l (v_lids v0) -> lid_ok (vw v0 u A_READ st ob rc (bb b0 a s 0)) l = true
     /\ (u = true -> held (vw v0 u A_READ st ob rc (bb b0 a s 0)) = true)) ->
  Fin u A_READ st ob rc (bb b0 a s 0).
Proof.
  intros u st ob rc a s HA HL. split.
  - apply mkH; [ exact req | exact (proj1 (proj2 (proj2 prt))) | | | intros l I; exact (proj1 (HL l I)) ].
    + destruct HA as [(-> & Hs) | ->]; [ | reflexivity ]. pose proof tk as T. unfold talk in T |- *. sb.
      cbn [vw v_act v_st v_sx v_sz v_ox v_oz]. rewrite (proj2 (Z.leb_le _ _) Hs).
      repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K end. reflexivity.
    + destruct HA as [(-> & _) | ->]; reflexivity.
  - intros l I U K. rewrite (proj2 (HL l I) U) in K. discriminate K.
Qed.
(* no lid is unlocked, and none is unlocked now *)
Definition none_unl : Prop := forall l, In l (v_lids v0) -> v_unl v0 = false.
Lemma nu_held : held v0 = false -> none_unl.
Proof. intros Nh l I. exact (proj1 (busy_free bz Nh l I)). Qed.
Lemma fin_free : none_unl -> forall st ob rc a s, a = 3 /\ st <= 8 \/ a = 0 ->
  Fin (v_unl v0) A_READ st ob rc (bb b0 a s 0).
Proof.
  intros Nu st ob rc a s HA. apply fin_talk; [ exact HA | ]. intros l I. pose proof (busy_lids bz l I) as K.
  rewrite (Nu l I) in K |- *. split; [ exact K | discriminate ].
Qed.
(* the camera's shot is over: no lid is left *)
Lemma nu_done : v_cut v0 = 0 -> v_rec v0 = PREP -> none_unl.
Proof.
  intros C R l I. pose proof (busy_lids bz l I) as K. destruct (v_unl v0); [ exfalso | reflexivity ]. destruct K as (_ & K).
  unfold d2 in K. apply andb_prop in K as (_ & K). destruct (lclk l); [ | discriminate K ]. unfold cam in K. rewrite C, R in K. discriminate K.
Qed.

Section READ8.
Hypothesis Ar : v_act v0 = A_READ.
Hypothesis S8 : v_st v0 = 8.
(* s = 1: only the camera's requests change *)
Lemma fin_cam : forall ob rc, ob = v_obj v0 \/ isin ob STOPC = false -> v_cut v0 = 0 /\ rc <> PREP \/ rc = v_rec v0 ->
  Fin (v_unl v0) A_READ 8 ob rc (bb b0 3 (b_s b0) 0).
Proof.
  intros ob rc O R. destruct (held v0) eqn:Hh; [ | apply fin_free; [ exact (nu_held Hh) | left; lia ] ].
  assert (Hh' : held (vw v0 (v_unl v0) A_READ 8 ob rc (bb b0 3 (b_s b0) 0)) = true).
  { pose proof (held3 Hh) as (_ & Es & Er & _). unfold held in Hh |- *. rewrite B in Hh. cbn [forallb] in Hh. sb.
    cbn [vw bb v_act v_st v_sx v_sz v_ox v_oz v_time v_cut v_obj v_buds b_a b_s b_r forallb]. rewrite Es, Er.
    assert (Oc : isin ob STOPC = false) by (destruct O as [-> | O]; [ apply negb_true_iff; assumption | exact O ]). rewrite Oc.
    repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K | K : bitoff _ _ = true |- _ => rewrite K; clear K
      | K : (0 <=? _) = true |- _ => rewrite K; clear K | K : negb (isin (v_cut v0) _) = true |- _ => rewrite K; clear K end. reflexivity. }
  apply fin_talk; [ left; lia | ]. intros l I. split; [ | intros _; exact Hh' ].
  pose proof (busy_lids bz l I) as K. unfold lid_ok. cbn [vw v_unl]. destruct (v_unl v0) eqn:U; [ | exact K ].
  destruct K as (_ & K). apply orb_true_intro. right. unfold d2 in K |- *. rewrite Hh'. apply andb_prop in K as (_ & K). cbn [andb].
  destruct (lclk l) as [c|]; [ | discriminate K ]. unfold cam in K |- *. cbn [vw v_cut v_shot v_ctm v_rec].
  destruct (v_cut v0 =? PREP) eqn:Ec; [ exact K | ]. destruct R as [R | ->]; [ | exact K ].
  apply negb_true_iff, Z.eqb_neq. exact (proj2 R).
Qed.
(* THE UNLOCK: s = 0 and the first dialog is answered *)
Lemma fin_unl : v_cut v0 = 0 -> b_s b0 = 0 -> b_r b0 = 1 -> forall ob, isin ob STOPC = false -> Fin true A_READ 8 ob 0 (bb b0 3 1 0).
Proof.
  intros C S0 R1 ob O. pose proof (nheld (or_intror (or_introl ltac:(rewrite S0; discriminate)))) as Nh.
  assert (Hh : held (vw v0 true A_READ 8 ob 0 (bb b0 3 1 0)) = true).
  { pose proof tk as T. pose proof req as Q. rewrite C in Q. unfold talk in T. sb. unfold held.
    cbn [vw bb v_act v_st v_sx v_sz v_ox v_oz v_time v_cut v_obj v_buds b_a b_s b_r forallb]. rewrite R1, O, C.
    assert (Qb : bitoff (v_time v0) T_REQ = true) by (unfold bitoff; destruct (Z.testbit (v_time v0) T_REQ); [ discriminate Q | reflexivity ]).
    rewrite Qb. repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K end. reflexivity. }
  apply fin_talk; [ left; lia | ]. intros l I. split; [ | intros _; exact Hh ].
  destruct (busy_free bz Nh l I) as (_ & K). unfold locked in K. sb.
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
  unfold lid_ok. cbn [vw v_unl]. apply orb_true_intro. right. unfold d2, lclk. rewrite Hh.
  match goal with L : live l = true, E1 : l_a l = 0, E2 : l_p l = 0 |- _ => rewrite L, E1, E2 end.
  cbn [clk Z.eqb andb]. unfold cam. cbn [vw v_cut v_rec]. rewrite C. reflexivity.
Qed.
(* the unlock when no live lid was found: there is no lid at all *)
Lemma fin_unl0 : b_s b0 <> 1 -> forallb (fun l => negb (live l)) (v_lids v0) = true -> forall ob rc s, Fin true A_READ 8 ob rc (bb b0 3 s 0).
Proof.
  intros S0 D ob rc s. apply fin_talk; [ left; lia | ]. intros l I. exfalso.
  destruct (busy_free bz (nheld (or_intror (or_introl S0))) l I) as (_ & K). unfold locked in K. sb.
  pose proof (proj1 (forallb_forall _ _) D l I) as K. cbv beta in K. rewrite negb_true_iff in K. congruence.
Qed.
End READ8.
End PURE.
