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
(*                                                                          *)
(* PROVED here, from the generated code: every branch (idle_run, turn_run,   *)
(* talk_run, cannon_run), the whole loop (loop_run).                       *)
(* All of it is over an abstract state St, whose hypotheses are Section      *)
(* hypotheses here.  BuddyReal gives St and proves every St_ hypothesis;    *)
(* BuddyCalls proves Hquiet, Hnpc1, Hnpc0, Hcod, Hco and Hsave of the real   *)
(* callees (BuddyCalls.buddy_run).                                          *)
(* Hnear (the search returns NULL only if no lid is live) is proved in       *)
(* BuddyNear, given what sqrtf returns.                                     *)
(* OPEN, still a premise of buddy_run:                                      *)
(*  - Hstep: object_step keeps `placed` and the buddy's a, s, i, role.      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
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
  rewrite Ex in Ey. injection Ey as Ey. subst Y. lia.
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
  /\ implb (Z.testbit (v_time v0) T_REQ) (isin (v_act v0) STOPA || isin (v_cut v0) STOPC && msg0 v0) = true
  /\ placed b0 = true /\ implb (busy b0) (talk v0) = true /\ isin (b_a b0) [0; 2; 3] = true
  /\ forallb at_start (v_lids v0) = true.
Proof.
  pose proof H as K. unfold holdv in K. rewrite B in K. cbn [forallb] in K. sb. repeat (split; [ assumption | ]). assumption.
Qed.

Lemma prt_mt : msgt v0 = true.
Proof. pose proof H as K. unfold holdv in K. sb. assumption. Qed.

(* sObjectCutscene: kept, or one of his three requests (never the cap
   switch's 161, SavePin.cut_no) *)
Definition obk (ob : Z) : Prop := ob = v_obj v0 \/ isin ob [0; 150; 162] = true.
(* what the buddy's run must leave *)
Definition Fin (u : bool) (act st ob rc : Z) (b : bud) : Prop :=
  holdv (vw v0 u act st ob rc b) = true
  /\ (forall l, In l (v_lids v0) -> u = true -> held (vw v0 u act st ob rc b) = false -> v_unl v0 = true /\ held v0 = false)
  /\ (act = v_act v0 /\ st = v_st v0 \/ act = A_READ /\ talk v0 = true /\ st <= 23) /\ obk ob
  (* he unlocks only with no cutscene on: the shot's clock is not on yet (HoldFrame.lead) *)
  /\ (forall l, In l (v_lids v0) -> u = true -> v_unl v0 = true \/ v_cut v0 = 0).

Lemma mkH : forall u act st ob rc b,
  implb (Z.testbit (v_time v0) T_REQ) (isin act STOPA || isin (v_cut v0) STOPC && msg0 v0) = true ->
  placed b = true -> implb (busy b) (talk (vw v0 u act st ob rc b)) = true -> isin (b_a b) [0; 2; 3] = true ->
  (forall l, In l (v_lids v0) -> lid_ok (vw v0 u act st ob rc b) l = true) -> holdv (vw v0 u act st ob rc b) = true.
Proof.
  intros u act st ob rc b K1 K2 K3 K4 K5. destruct prt as (P1 & _ & _ & _ & _ & P6). unfold holdv.
  change (msgt (vw v0 u act st ob rc b)) with (msgt v0). change (msg0 (vw v0 u act st ob rc b)) with (msg0 v0). rewrite prt_mt.
  cbn [vw v_cut v_ctm v_shot v_time v_act v_buds v_lids length forallb]. rewrite P1, K2, K3, K4, P6. cbn [andb]. rewrite K1. cbn [andb].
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
  - split; [ intros l _ U _; split; assumption | split; [ left; split; reflexivity | split; [ left; reflexivity | intros l _ U; left; exact U ] ] ].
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
Lemma req : implb (Z.testbit (v_time v0) T_REQ) (isin A_READ STOPA || isin (v_cut v0) STOPC && msg0 v0) = true.
Proof.
  destruct prt as (_ & P2 & _). apply ib. intros K. pose proof (proj1 (ib _ _) P2 K) as Q.
  destruct tk_act as [E | (E & _)]; rewrite E in Q; exact Q.
Qed.

Lemma fin_talk : forall u st ob rc a s, obk ob -> a = 3 /\ st <= 8 \/ a = 0 /\ st <= 23 ->
  (forall l, In l (v_lids v0) -> lid_ok (vw v0 u A_READ st ob rc (bb b0 a s 0)) l = true
     /\ (u = true -> held (vw v0 u A_READ st ob rc (bb b0 a s 0)) = true /\ (v_unl v0 = true \/ v_cut v0 = 0))) ->
  Fin u A_READ st ob rc (bb b0 a s 0).
Proof.
  intros u st ob rc a s Ob HA HL. split.
  - apply mkH; [ exact req | exact (proj1 (proj2 (proj2 prt))) | | | intros l I; exact (proj1 (HL l I)) ].
    + destruct HA as [(-> & Hs) | (-> & _)]; [ | reflexivity ]. pose proof tk as T. unfold talk in T |- *. sb.
      cbn [vw v_act v_st v_sx v_sz v_ox v_oz]. rewrite (proj2 (Z.leb_le _ _) Hs).
      repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K end. reflexivity.
    + destruct HA as [(-> & _) | (-> & _)]; reflexivity.
  - split; [ | split; [ right; split; [ reflexivity | split; [ exact tk | lia ] ] | split; [ exact Ob | intros l I U; exact (proj2 (proj2 (HL l I) U)) ] ] ]. intros l I U K. rewrite (proj1 (proj2 (HL l I) U)) in K. discriminate K.
Qed.
(* no lid is unlocked, and none is unlocked now *)
Definition none_unl : Prop := forall l, In l (v_lids v0) -> v_unl v0 = false.
Lemma nu_held : held v0 = false -> none_unl.
Proof. intros Nh l I. exact (proj1 (busy_free bz Nh l I)). Qed.
Lemma fin_free : none_unl -> forall st ob rc a s, obk ob -> a = 3 /\ st <= 8 \/ a = 0 /\ st <= 23 ->
  Fin (v_unl v0) A_READ st ob rc (bb b0 a s 0).
Proof.
  intros Nu st ob rc a s Ob HA. apply fin_talk; [ exact Ob | exact HA | ]. intros l I. pose proof (busy_lids bz l I) as K.
  rewrite (Nu l I) in K |- *. split; [ exact K | discriminate ].
Qed.
(* the camera's shot is over: no lid is left *)
Lemma nu_done : v_cut v0 = 0 -> v_rec v0 = PREP -> none_unl.
Proof.
  intros C R l I. pose proof (busy_lids bz l I) as K. destruct (v_unl v0); [ exfalso | reflexivity ]. destruct K as (_ & K).
  unfold d2 in K. apply andb_prop in K as (_ & K). destruct (lclk l); [ | discriminate K ]. unfold cam in K. rewrite C, R in K. discriminate K.
Qed.

Section READ8.
(* s = 1: only the camera's requests change *)
Lemma fin_cam : forall ob rc, obk ob -> ob = v_obj v0 \/ isin ob STOPC = false -> v_cut v0 = 0 /\ rc <> PREP \/ rc = v_rec v0 ->
  Fin (v_unl v0) A_READ 8 ob rc (bb b0 3 (b_s b0) 0).
Proof.
  intros ob rc Ob O R. destruct (held v0) eqn:Hh; [ | apply fin_free; [ exact (nu_held Hh) | exact Ob | left; lia ] ].
  assert (Hh' : held (vw v0 (v_unl v0) A_READ 8 ob rc (bb b0 3 (b_s b0) 0)) = true).
  { pose proof (held3 Hh) as (_ & Es & Er & _). unfold held in Hh |- *. rewrite B in Hh. cbn [forallb] in Hh. sb.
    cbn [vw bb v_act v_st v_sx v_sz v_ox v_oz v_time v_cut v_obj v_buds b_a b_s b_r forallb]. rewrite Es, Er.
    assert (Oc : isin ob STOPC = false) by (destruct O as [-> | O]; [ apply negb_true_iff; assumption | exact O ]). rewrite Oc.
    repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K | K : bitoff _ _ = true |- _ => rewrite K; clear K
      | K : (0 <=? _) = true |- _ => rewrite K; clear K | K : negb (isin (v_cut v0) _) = true |- _ => rewrite K; clear K end. reflexivity. }
  apply fin_talk; [ exact Ob | left; lia | ]. intros l I. split; [ | intros U; split; [ exact Hh' | left; exact U ] ].
  pose proof (busy_lids bz l I) as K. unfold lid_ok. cbn [vw v_unl]. destruct (v_unl v0) eqn:U; [ | exact K ].
  destruct K as (_ & K). apply orb_true_intro. right. unfold d2 in K |- *. rewrite Hh'. apply andb_prop in K as (_ & K). cbn [andb].
  destruct (lclk l) as [c|]; [ | discriminate K ]. unfold cam in K |- *. cbn [vw v_cut v_shot v_ctm v_rec].
  destruct (v_cut v0 =? PREP) eqn:Ec; [ exact K | ]. destruct R as [R | ->]; [ | exact K ].
  apply negb_true_iff, Z.eqb_neq. exact (proj2 R).
Qed.
(* nothing moved *)
Lemma fin_cam_st : v_act v0 = A_READ -> Fin (v_unl v0) A_READ (v_st v0) (v_obj v0) (v_rec v0) (bb b0 3 (b_s b0) 0).
Proof.
  intros Ar. destruct tk_act as [E | (_ & S)]; [ rewrite Ar in E; discriminate E | ]. destruct (held v0) eqn:Hh.
  - assert (S8 : v_st v0 = 8) by (unfold held in Hh; sb; apply Z.eqb_eq; assumption).
    rewrite S8. apply fin_cam; [ left | left | right ]; reflexivity.
  - apply fin_free; [ exact (nu_held Hh) | left; reflexivity | left; lia ].
Qed.
(* THE UNLOCK: s = 0 and the first dialog is answered *)
Lemma fin_unl : v_cut v0 = 0 -> b_s b0 = 0 -> b_r b0 = 1 -> forall ob, obk ob -> isin ob STOPC = false -> Fin true A_READ 8 ob 0 (bb b0 3 1 0).
Proof.
  intros C S0 R1 ob Ob O. assert (N1 : b_s b0 <> 1) by lia. pose proof (nheld (or_intror (or_introl N1))) as Nh.
  assert (Hh : held (vw v0 true A_READ 8 ob 0 (bb b0 3 1 0)) = true).
  { pose proof tk as T. pose proof req as Q. rewrite C in Q. unfold talk in T. sb. unfold held.
    cbn [vw bb v_act v_st v_sx v_sz v_ox v_oz v_time v_cut v_obj v_buds b_a b_s b_r forallb]. rewrite R1, O, C.
    assert (Qb : bitoff (v_time v0) T_REQ = true) by (unfold bitoff; destruct (Z.testbit (v_time v0) T_REQ); [ discriminate Q | reflexivity ]).
    rewrite Qb. repeat match goal with K : near _ _ = true |- _ => rewrite K; clear K end. reflexivity. }
  apply fin_talk; [ exact Ob | left; lia | ]. intros l I. split; [ | intros _; split; [ exact Hh | right; exact C ] ].
  destruct (busy_free bz Nh l I) as (_ & K). unfold locked in K. sb.
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
  unfold lid_ok. cbn [vw v_unl]. apply orb_true_intro. right. unfold d2, lclk. rewrite Hh.
  match goal with L : live l = true, E1 : l_a l = 0, E2 : l_p l = 0 |- _ => rewrite L, E1, E2 end.
  cbn [clk Z.eqb andb]. unfold cam. cbn [vw v_cut v_rec]. rewrite C. reflexivity.
Qed.
(* the unlock when no live lid was found: there is no lid at all *)
Lemma fin_unl0 : b_s b0 <> 1 -> forallb (fun l => negb (live l)) (v_lids v0) = true -> forall ob rc s, obk ob -> Fin true A_READ 8 ob rc (bb b0 3 s 0).
Proof.
  intros S0 D ob rc s Ob. apply fin_talk; [ exact Ob | left; lia | ]. intros l I. exfalso.
  destruct (busy_free bz (nheld (or_intror (or_introl S0))) l I) as (_ & K). unfold locked in K. sb.
  pose proof (proj1 (forallb_forall _ _) D l I) as K. cbv beta in K. rewrite negb_true_iff in K. congruence.
Qed.
End READ8.
End PURE.

(* ======================================================================= *)
(* 2. The run.  St m u act st ob rc b: m's view is vw v0 u act st ob rc b,   *)
(* the buddy is the running object, and the rest of the game's state is one  *)
(* the callees can run from.  Section 3 gives it its meaning.                *)
(* ======================================================================= *)
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Notation self := (Vptr Ob (Ptrofs.repr oo)).
Definition cel (j : Z) : Z := oo + 136 + 4 * j.

Variable lids : list lid.
Variable St : mem -> bool -> Z -> Z -> Z -> Z -> bud -> Prop.
(* what St reads *)
Hypothesis St_rd : forall m u act st ob rc b, St m u act st ob rc b ->
  Mem.load Mint32 m bco 0 = Some self /\ Mem.load Mint32 m Ob (cel 49) = Some (Vint (Int.repr (b_a b)))
  /\ Mem.load Mint32 m Ob (cel 30) = Some (Vint (Int.repr (b_s b))) /\ Mem.load Mint32 m Ob (cel 43) = Some (Vint (Int.repr (b_i b)))
  /\ Mem.load Mint32 m Ob (cel 29) = Some (Vint (Int.repr (b_r b))).
Hypothesis St_rng : forall m u act st ob rc b, St m u act st ob rc b ->
  -2147483648 <= b_s b <= 2147483647 /\ 0 <= b_i b <= 4294967295 /\ -2147483648 <= b_r b <= 2147483647.
(* the buddy's own stores: the action, the status, the interaction, others *)
Hypothesis St_a : forall m u act st ob rc b x m', St m u act st ob rc b -> 0 <= x <= 3 ->
  Mem.store Mint32 m Ob (cel 49) (Vint (Int.repr x)) = Some m' -> St m' u act st ob rc (bb b x (b_s b) (b_i b)).
Hypothesis St_s : forall m u act st ob rc b x m', St m u act st ob rc b -> 0 <= x <= 3 ->
  Mem.store Mint32 m Ob (cel 30) (Vint (Int.repr x)) = Some m' -> St m' u act st ob rc (bb b (b_a b) x (b_i b)).
Hypothesis St_i : forall m u act st ob rc b m', St m u act st ob rc b ->
  Mem.store Mint32 m Ob (cel 43) (Vint (Int.repr 0)) = Some m' -> St m' u act st ob rc (bb b (b_a b) (b_s b) 0).
Hypothesis St_o : forall m u act st ob rc b ch j v m', St m u act st ob rc b -> In j [16; 28; 32; 33; 34] -> size_chunk ch = 4 ->
  Mem.store ch m Ob (cel j) v = Some m' -> St m' u act st ob rc b.
Hypothesis St_f : forall m u act st ob rc b v m', St m u act st ob rc b ->
  Mem.store Mint16signed m Ob (oo + 116) v = Some m' -> St m' u act st ob rc b.
(* a local variable *)
Hypothesis St_l : forall m m1 lb u act st ob rc b, St m u act st ob rc b -> Mem.alloc m 0 4 = (m1, lb) ->
  St m1 u act st ob rc b /\ forall m2 mf u act st ob rc b, St m2 u act st ob rc b -> Mem.free m2 lb 0 4 = Some mf -> St mf u act st ob rc b.

(* ---- the callees ---- *)
(* their arguments here: any write through a pointer lands in the buddy *)
Definition qarg (g : ident) (va : list val) : Prop :=
  g = OB._cur_obj_play_sound_2 \/ g = OB._approach_s16_symmetric \/ (g = OB._set_object_visibility /\ exists d, va = [self; d])
  \/ (g = OB._curr_obj_random_blink /\ va = [Vptr Ob (Ptrofs.repr (cel 27))]).
Hypothesis Hquiet : forall g va, qarg g va ->
  forall m u act st ob rc b v m', St m u act st ob rc b -> calls ge g va m v m' -> St m' u act st ob rc b.
Hypothesis Hstep : forall m u act st ob rc b v m', St m u act st ob rc b -> placed b = true -> calls ge OB._object_step [] m v m' ->
  exists b', St m' u act st ob rc b' /\ placed b' = true /\ b_a b' = b_a b /\ b_s b' = b_s b /\ b_i b' = b_i b /\ b_r b' = b_r b.
Hypothesis Hnpc1 : forall m u act st ob rc b v m', St m u act st ob rc b -> act = A_WAIT \/ act = A_READ /\ st <= 8 ->
  calls ge OB._set_mario_npc_dialog [Vint (Int.repr 1)] m v m' ->
  act = A_READ /\ st = 8 /\ v = Vint (Int.repr 2) /\ St m' u act st ob rc b
  \/ v = Vint (Int.repr 1) /\ (act = A_READ /\ St m' u act st ob rc b \/ act = A_WAIT /\ St m' u A_READ 0 ob rc b).
Hypothesis Hnpc0 : forall m u ob rc b v m', St m u A_READ 8 ob rc b ->
  calls ge OB._set_mario_npc_dialog [Vint (Int.repr 0)] m v m' -> St m' u A_READ 9 ob rc b.
Variable cut : Z.
(* the camera's request c with a dialog: sent, answered (r), or not now *)
Hypothesis Hcod : forall m u act st ob rc b o d v m', St m u act st ob rc b ->
  calls ge OB._cutscene_object_with_dialog [Vint (Int.repr 162); o; d] m v m' ->
  exists r, v = Vint (Int.repr r) /\ 0 <= r < 256
    /\ (r = 0 /\ St m' u act st ob rc b \/ r = 0 /\ St m' u act st 162 0 b \/ cut = 0 /\ ob = 0 /\ St m' u act st 0 0 b).
Hypothesis Hco : forall m u act st ob rc b o v m', St m u act st ob rc b ->
  calls ge OB._cutscene_object [Vint (Int.repr 150); o] m v m' ->
  v = Vint (Int.repr 0) /\ St m' u act st ob rc b \/ v = Vint (Int.repr 1) /\ cut = 0 /\ St m' u act st 150 0 b
  \/ v = Vint (Int.repr (-1)) /\ cut = 0 /\ rc = 150 /\ St m' u act st ob rc b.
Hypothesis Hsave : forall m u act st ob rc b v m', St m u act st ob rc b ->
  calls ge OB._save_file_set_cannon_unlocked [] m v m' -> St m' true act st ob rc b.
Hypothesis Hnear : forall m u act st ob rc b bl v m', St m u act st ob rc b -> placed b = true -> Genv.find_symbol ge OB._bhvCannonClosed = Some bl ->
  calls ge OB._cur_obj_nearest_object_with_behavior [Vptr bl (Ptrofs.repr 0)] m v m' ->
  St m' u act st ob rc b /\ (v = Vint (Int.repr 0) /\ forallb (fun l => negb (live l)) lids = true \/ exists o, v = Vptr Ob o).

Ltac qar := unfold qarg; first [ left; reflexivity | right; left; reflexivity
  | right; right; left; split; [ reflexivity | eexists; reflexivity ]
  | right; right; right; split; [ reflexivity | unfold cel; ofsg; apply (f_equal (fun z => [Vptr Ob (Ptrofs.repr z)])); num ] ].

(* the known loads of the current memory, from T *)
Ltac lds T := let K := fresh "K" in pose proof (St_rd _ _ _ _ _ _ _ T) as K; unfold cel in K; cbn [bb b_a b_s b_i b_r] in K;
  destruct K as (? & ? & ? & ? & ?).
Ltac drop := repeat match goal with K : Mem.load _ _ _ _ = Some _ |- _ => clear K end.
Ltac ldx := lazymatch goal with |- forall _ : val, Mem.load _ _ _ _ = _ -> _ => first [ ldk | intros ? _ ] end.
Ltac fld := lazymatch goal with |- forall (_ : ptrofs) (_ : bitfield), _ => let o := fresh "o" in let bf := fresh "bf" in intros o bf; destruct bf; unfold drf; evs end.
Ltac hav := match goal with
  | |- forall (v : val) (m1 : mem), calls _ _ _ _ _ _ -> _ => fail 1
  | |- forall _ : val, Mem.load _ _ _ _ = _ -> _ => fail 1
  | |- forall v : val, sem_binary_operation ?g Oshl (Vint (Int.repr ?a)) ?t1 (Vint (Int.repr ?b)) ?t2 ?m = Some v -> _ =>
      let E := fresh "E" in intros ? E;
      change (sem_binary_operation g Oshl (Vint (Int.repr a)) t1 (Vint (Int.repr b)) t2 m) with (Some (Vint (Int.shl (Int.repr a) (Int.repr b)))) in E; injection E as <-
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation Oneg (Vint (Int.repr ?a)) ?t ?m = Some v -> _ =>
      let E := fresh "E" in intros ? E; change (sem_unary_operation Oneg (Vint (Int.repr a)) t m) with (Some (Vint (Int.repr (- a)))) in E; cbn [Z.opp] in E; injection E as <-
  | |- forall v : val, sem_cast (Vptr ?b ?o) ?t1 ?t2 ?m = Some v -> _ =>
      let E := fresh "E" in intros ? E; change (sem_cast (Vptr b o) t1 t2 m) with (Some (Vptr b o)) in E; injection E as <-
  | |- forall v : val, sem_cast (Vint (Int.repr ?a)) ?t1 ?t2 ?m = Some v -> _ =>
      lazymatch a with 162 => idtac | 150 => idtac end;
      let E := fresh "E" in intros ? E; change (sem_cast (Vint (Int.repr a)) t1 t2 m) with (Some (Vint (Int.repr a))) in E; injection E as <-
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- forall _ : val, _ => let w := fresh "w" in intros w
  | |- vK _ _ _ => unfold vK at 1
  | |- vK _ _ _ _ => unfold vK at 1
  | |- vK _ _ _ _ _ => unfold vK at 1
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => let bg := fresh "bg" in let Sg := fresh "Sg" in intros bg Sg
  | |- fK _ _ ?w _ => is_var w; destruct w; try exact I end.
Ltac sg := repeat (first [ stp | gl | fld | ldx | hav | lazymatch goal with |- _ /\ _ => split; [ reflexivity | ] end | progress anyv ]; evs).
(* a store: the new state by the lemma L *)
Ltac sts L T := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; rewrite ?add_repr in S; cbn [Z.add Pos.add Pos.succ] in S; ofs S; drop;
  match type of S with Mem.store ?ch ?m ?b ?z ?v = _ =>
    let T' := fresh "T" in
    lazymatch L with
    | St_a => match v with Vint (Int.repr ?x) => assert (T' := St_a _ _ _ _ _ _ _ x _ T ltac:(lia) ltac:(unfold cel; replace z with (oo + 136 + 4 * 49) in S by num; exact S)) end
    | St_s => match v with Vint (Int.repr ?x) => assert (T' := St_s _ _ _ _ _ _ _ x _ T ltac:(lia) ltac:(unfold cel; replace z with (oo + 136 + 4 * 30) in S by num; exact S)) end
    | St_i => assert (T' := L _ _ _ _ _ _ _ _ T ltac:(unfold cel; replace z with (oo + 136 + 4 * 43) in S by num; exact S))
    | St_f => assert (T' := L _ _ _ _ _ _ _ _ _ T ltac:(replace z with (oo + 116) in S by num; exact S))
    end; clear S; clear T; rename T' into T; lds T end.
Ltac sto_o j T := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; rewrite ?add_repr in S; cbn [Z.add Pos.add Pos.succ] in S; ofs S; drop;
  match type of S with Mem.store ?ch ?m ?b ?z ?v = _ =>
    let T' := fresh "T" in assert (T' := St_o _ _ _ _ _ _ _ ch j _ _ T ltac:(cbn; tauto) eq_refl ltac:(unfold cel; replace z with (oo + 136 + 4 * j) in S by num; exact S));
    clear S; clear T; rename T' into T; lds T end.
Ltac quiet T := let v := fresh "vq" in let m1 := fresh "mm" in let C := fresh "C" in intros v m1 C; drop;
  let Q := fresh "Q" in match type of C with calls _ ?g ?va _ _ _ => assert (Q : qarg g va) by qar end;
  let T' := fresh "T" in pose proof (Hquiet _ _ Q _ _ _ _ _ _ _ _ _ T C) as T'; clear Q C; clear T; rename T' into T; lds T.

Variables (v0 : view) (b0 : bud).
Hypothesis H0 : holdv v0 = true.
Hypothesis B0 : v_buds v0 = [b0].
Hypothesis L0 : v_lids v0 = lids.
Hypothesis C0 : v_cut v0 = cut.
Notation S0 m := (St m (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b0).
Definition Ok (m : mem) : Prop := exists u act st ob rc b, St m u act st ob rc b /\ Fin v0 u act st ob rc (bb b (b_a b) (b_s b) 0).

Theorem turn_run : forall m t0 m' vr, S0 m -> b_a b0 = 2 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bobomb_buddy_act_turn_to_talk) [] t0 m' vr -> Ok m'.
Proof.
  intros m t0 m' vr T A H. fstart OB.f_bobomb_buddy_act_turn_to_talk. lds T.
  assert (Pl : placed b0 = true) by exact (proj1 (proj2 (proj2 (prt v0 b0 H0 B0)))).
  assert (Bz : busy b0 = true) by (unfold busy; rewrite A; reflexivity).
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ mm = m). { sg; try (split; reflexivity). all: match goal with |- ?G => idtac G end. }
  intros o L1 m1 (-> & ->). LidStep.forget.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ S0 mm).
  { apply wp_mid with (R := fun o _ mm => o = Out_normal /\ mm = m).
    { stp. anyv. apply cond_any; sg; split; reflexivity. }
    intros o L2 m2 (-> & ->). LidStep.forget. sg. apply cond_any; sg; [ quiet T | ]; try (split; [ reflexivity | ]); exact T. }
  intros o L2 m2 (-> & T2). LidStep.forget. clear T. rename T2 into T. drop. lds T.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ S0 mm).
  { sg. quiet T. sg. sto_o 16 T. split; [ reflexivity | exact T ]. }
  intros o L3 m3 (-> & T2). LidStep.forget. clear T. rename T2 into T. drop. lds T.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ exists a, (a = 2 \/ a = 3) /\ St mm (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) (bb b0 a (b_s b0) (b_i b0))).
  { sg. apply cond_any; sg.
    - sts St_a T. split; [ reflexivity | exists 3; split; [ right; reflexivity | exact T ] ].
    - exists 2; split; [ left; reflexivity | rewrite <- A, bb_eta; exact T ]. }
  intros o L4 m4 (-> & a & Ha & T2). LidStep.forget. clear T. rename T2 into T. drop. lds T.
  sg. quiet T. unfold Post; evs. do 6 eexists. split; [ exact T | ].
  apply (fin_calm v0 b0 H0 B0); [ rewrite A; discriminate | exact Pl | destruct Ha as [-> | ->]; reflexivity | intros _; exact Bz ].
Qed.

Ltac sgi := repeat (lazymatch goal with |- wp _ _ (Ssequence (Ssequence (Sifthenelse _ _ _) _) _) _ _ _ => fail | _ => idtac end;
  first [ stp | gl | fld | ldx | hav | lazymatch goal with |- _ /\ _ => split; [ reflexivity | ] end | progress anyv ]; evs).
Lemma b15 : forall z, 0 <= z <= 4294967295 -> Int.eq (Int.repr z) (Int.shl (Int.repr 1) (Int.repr 15)) = true -> z = 32768.
Proof.
  intros z Hz E. pose proof (Int.eq_spec (Int.repr z) (Int.shl (Int.repr 1) (Int.repr 15))) as K. rewrite E in K.
  apply (f_equal Int.unsigned) in K. rewrite Int.unsigned_repr in K by num. exact K.
Qed.
Ltac out T := do 6 eexists; split; [ exact T | ].

Theorem idle_run : forall m t0 m' vr, S0 m -> b_a b0 = 0 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bobomb_buddy_act_idle) [] t0 m' vr -> Ok m'.
Proof.
  intros m t0 m' vr T A H.
  assert (Pl : placed b0 = true) by exact (proj1 (proj2 (proj2 (prt v0 b0 H0 B0)))).
  refine (fn_wpv ge _ _ m _ m' vr (fun _ m2 => Ok m2) H _). clear H. intros e m1 AL. cbn [fn_vars OB.f_bobomb_buddy_act_idle] in AL.
  inv AL. match goal with K : alloc_variables _ _ _ [] _ _ |- _ => inv K end.
  match goal with K : Mem.alloc m 0 _ = _ |- _ => change (sizeof ge (tarray tuchar 4)) with 4 in K; destruct (St_l _ _ _ _ _ _ _ _ _ T K) as (T1 & Fr); clear K end.
  match goal with |- context [PTree.set OB._filler (?lb, _) empty_env] =>
    set (Pf := fun mm => forall mf, Mem.free mm lb 0 4 = Some mf -> Ok mf);
    assert (EF : forall mm mf, Pf mm -> Mem.free_list mm (blocks_of_env ge (PTree.set OB._filler (lb, tarray tuchar 4) empty_env)) = Some mf -> Ok mf)
      by (intros mm mf K F; change (blocks_of_env ge (PTree.set OB._filler (lb, tarray tuchar 4) empty_env)) with [(lb, 0, 4)] in F;
          cbn [Mem.free_list] in F; destruct (Mem.free mm lb 0 4) eqn:E; [ | discriminate F ]; injection F as <-; exact (K _ E)) end.
  assert (EO : forall mm u act st ob rc b, St mm u act st ob rc b -> Fin v0 u act st ob rc (bb b (b_a b) (b_s b) 0) -> Pf mm)
    by (intros mm u act st ob rc b K1 K2 mf F; out (Fr _ _ _ _ _ _ _ _ K1 F); exact K2).
  apply (wp_impl _ _ _ (fun _ _ mm => Pf mm)).
  2:{ intros o L mm K. unfold retQ. destruct o as [ | | | [(w, ty)|] ]; try exact I; try (intros mf; exact (EF mm mf K)).
      cbn [fn_return OB.f_bobomb_buddy_act_idle]. unfold cst, tvoid. destruct w; cbv iota beta; intros; eapply (EF _ _ K); eassumption. }
  clear EF Fr T. rename T1 into T. clearbody Pf. LidStep.forget. cbn [fn_body OB.f_bobomb_buddy_act_idle]. lds T.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ mm = m1). { sg; split; reflexivity. }
  intros o L1 mx (-> & ->). LidStep.forget.
  sgi. sto_o 32 T. sgi. sto_o 33 T. sgi. sto_o 34 T. sgi.
  intros vs m2 Cs. drop. destruct (Hstep _ _ _ _ _ _ _ _ _ T Pl Cs) as (b' & T2 & Pb & Ea & Es & Ei & Er). clear T Cs. rename T2 into T. lds T.
  assert (FN : forall a, a = 0 \/ a = 2 /\ b_i b' = 32768 -> Fin v0 (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) (bb b' a (b_s b') 0)).
  { intros a Ha. apply (fin_calm v0 b0 H0 B0); [ rewrite A; discriminate | exact Pb | destruct Ha as [-> | (-> & _)]; reflexivity | ].
    intros K. destruct Ha as [-> | (-> & E)]; [ discriminate K | ]. unfold busy. rewrite <- Ei, E. rewrite orb_true_r. reflexivity. }
  sgi. LidStep.forget.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ St mm (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b').
  { apply wp_mid with (R := fun o _ mm => o = Out_normal /\ mm = m2).
    { stp. anyv. apply cond_any; sg; split; reflexivity. }
    intros o L2 m3 (-> & ->). LidStep.forget. sg. apply cond_any; sg; [ quiet T | ]; try (split; [ reflexivity | ]); exact T. }
  intros o L2 m3 (-> & T2). LidStep.forget. clear T. rename T2 into T. drop. lds T.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ St mm (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b').
  { sg. apply cond_any; sg; [ quiet T; sg; sto_o 16 T | ]; try (split; [ reflexivity | ]); exact T. }
  intros o L3 m4 (-> & T2). LidStep.forget. clear T. rename T2 into T. drop. lds T.
  sg. destruct (Int.eq (Int.repr (b_i b')) (Int.shl (Int.repr 1) (Int.repr 15))) eqn:E; sg.
  - sts St_a T. refine (EO _ _ _ _ _ _ _ T _). cbn [bb b_a b_s]. apply (FN 2). right. split; [ reflexivity | ].
    apply b15; [ exact (proj1 (proj2 (St_rng _ _ _ _ _ _ _ T))) | exact E ].
  - refine (EO _ _ _ _ _ _ _ T _). rewrite Ea, A. apply (FN 0). left. reflexivity.
Qed.

(* ---- talking ---- *)
Ltac fin := try match goal with |- ?q _ _ _ => unfold q end; evs.
Ltac ieq := repeat match goal with
  | |- context [Int.sign_ext 16 (Int.repr ?a)] => lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      rewrite (sext_small a) by lia
  | |- context [Int.eq (Int.repr ?a) (Int.repr ?b)] =>
  lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; lazymatch b with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
  let r := eval vm_compute in (Int.eq (Int.repr a) (Int.repr b)) in change (Int.eq (Int.repr a) (Int.repr b)) with r end.
Ltac sq := repeat (progress (sg; ieq; evs)).
Ltac miss := unfold select_switch; rewrite ?LidStep.sel_miss by lia; cbn [select_switch_case select_switch_default].
Ltac hit := miss; rewrite zeq_true; cbn [seq_of_labeled_statement].
Lemma un_s : forall s k, -2147483648 <= s <= 2147483647 -> 0 <= k <= 3 -> s <> k -> Int.unsigned (Int.repr s) <> k.
Proof.
  intros s k Hs Hk N E. apply N. rewrite <- (Int.signed_repr s) by num. rewrite <- (Int.repr_unsigned (Int.repr s)), E. apply Int.signed_repr. num.
Qed.
Ltac sx16 := rewrite ?sext_small by lia.

Ltac okb := first [ left; reflexivity | right; reflexivity ].
Section TALK.
Hypothesis A3 : b_a b0 = 3.
Notation S8b m := (St m (v_unl v0) A_READ 8 (v_obj v0) (v_rec v0) b0).
Lemma nuS : b_s b0 <> 1 \/ b_r b0 <> 1 -> none_unl v0.
Proof. intros K. apply (nu_held v0 b0 H0 B0 A3). apply (nheld v0 b0 B0). tauto. Qed.
(* nothing but the requests moved, and the lids do not care *)
Lemma fin_req : forall ob rc, obk v0 ob -> ob = v_obj v0 /\ rc = v_rec v0 \/ none_unl v0 -> Fin v0 (v_unl v0) A_READ 8 ob rc (bb b0 (b_a b0) (b_s b0) 0).
Proof.
  intros ob rc Hob K. rewrite A3. destruct K as [(-> & ->) | K].
  - apply (fin_cam v0 b0 H0 B0 A3); [ left; reflexivity | left; reflexivity | right; reflexivity ].
  - apply (fin_free v0 b0 H0 B0 A3 K); [ exact Hob | left; lia ].
Qed.
Lemma fin_go : none_unl v0 -> forall ob rc s, obk v0 ob -> Fin v0 (v_unl v0) A_READ 9 ob rc (bb b0 0 s 0).
Proof. intros K ob rc s Hob. apply (fin_free v0 b0 H0 B0 A3 K); [ exact Hob | right; split; [ reflexivity | lia ] ]. Qed.

Theorem cannon_run : forall m d1 d2 t0 m' vr, S8b m -> b_r b0 = 1 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bobomb_buddy_cannon_dialog) [d1; d2] t0 m' vr -> Ok m'.
Proof.
  intros m d1 d2 t0 m' vr T R1 H. pose proof (proj1 (St_rng _ _ _ _ _ _ _ T)) as Rs.
  fstart OB.f_bobomb_buddy_cannon_dialog. lds T. sg. LidStep.swi.
  destruct (Z.eq_dec (b_s b0) 0) as [Es | N0]; [ | destruct (Z.eq_dec (b_s b0) 1) as [Es | N1]; [ | destruct (Z.eq_dec (b_s b0) 2) as [Es | N2]; [ | destruct (Z.eq_dec (b_s b0) 3) as [Es | N3] ] ] ].
  - (* the first dialog *)
    assert (Nu : none_unl v0) by (apply nuS; left; lia).
    replace (Int.unsigned (Int.repr (b_s b0))) with 0 by (rewrite Es; reflexivity). hit. LidStep.forget. sq.
    intros vq m1 C. drop. destruct (Hcod _ _ _ _ _ _ _ _ _ _ _ T C) as (r & -> & Rr & K). clear C T.
    sq. sx16. rewrite LidStep.eq_repr by lia. destruct (r =? 0) eqn:Er; sq.
    + fin. destruct K as [(_ & T) | [(_ & T) | (_ & _ & T)]]; out T; apply fin_req; [ okb | right; exact Nu | okb | right; exact Nu | okb | right; exact Nu ].
    + apply Z.eqb_neq in Er. destruct K as [(E & _) | [(E & _) | (Ec & Eo & T)]]; [ contradiction | contradiction | ].
      intros vs m2 C. pose proof (Hsave _ _ _ _ _ _ _ _ _ T C) as T2. clear C T. rename T2 into T. lds T. sg.
      intros vn m3 C. drop. destruct (Hnear _ _ _ _ _ _ _ _ _ _ T (proj1 (proj2 (proj2 (prt v0 b0 H0 B0)))) Sg C) as (T2 & K).
      clear C T. rename T2 into T. lds T. destruct K as [(-> & D) | (o & ->)]; sq.
      * sts St_s T. sq. fin. out T. cbn [bb b_a b_s b_i]. rewrite A3. apply (fin_unl0 v0 b0 H0 B0 A3); [ lia | rewrite L0; exact D | okb ].
      * sts St_s T. sq. fin. out T. cbn [bb b_a b_s b_i]. rewrite A3. apply (fin_unl v0 b0 H0 B0 A3); [ congruence | exact Es | exact R1 | okb | reflexivity ].
  - (* the camera's shot *)
    replace (Int.unsigned (Int.repr (b_s b0))) with 1 by (rewrite Es; reflexivity). hit. LidStep.forget. sg.
    intros vn m1 C. drop. destruct (Hnear _ _ _ _ _ _ _ _ _ _ T (proj1 (proj2 (proj2 (prt v0 b0 H0 B0)))) Sg C) as (T2 & _).
    clear C T. rename T2 into T. sg. intros vc m2 C. apply (Hco _ _ _ _ _ _ _ _ _ _ T) in C. clear T.
    destruct C as [(-> & T) | [(-> & Ec & T) | (-> & Ec & Erc & T)]]; lds T; sq.
    + fin. out T. apply fin_req; [ okb | left; split; reflexivity ].
    + fin. out T. rewrite A3. apply (fin_cam v0 b0 H0 B0 A3); [ okb | right; reflexivity | left; split; [ congruence | discriminate ] ].
    + sts St_s T. sq. fin. out T. cbn [bb b_a b_s b_i]. rewrite A3.
      apply (fin_free v0 b0 H0 B0 A3); [ apply (nu_done v0 b0 H0 B0 A3); [ congruence | exact Erc ] | okb | left; lia ].
  - (* the second dialog *)
    assert (Nu : none_unl v0) by (apply nuS; left; lia).
    replace (Int.unsigned (Int.repr (b_s b0))) with 2 by (rewrite Es; reflexivity). hit. LidStep.forget. sq.
    intros vq m1 C. drop. destruct (Hcod _ _ _ _ _ _ _ _ _ _ _ T C) as (r & -> & Rr & K). clear C T.
    sq. sx16. rewrite LidStep.eq_repr by lia.
    assert (T : exists ob rc, obk v0 ob /\ St m1 (v_unl v0) A_READ 8 ob rc b0) by (destruct K as [(_ & T) | [(_ & T) | (_ & _ & T)]]; do 2 eexists; (split; [ | exact T ]); okb).
    destruct T as (ob & rc & Hob & T). lds T. destruct (r =? 0); sq.
    + fin. out T. apply fin_req; [ exact Hob | right; exact Nu ].
    + sts St_s T. sq. fin. out T. cbn [bb b_a b_s b_i]. rewrite A3. apply (fin_free v0 b0 H0 B0 A3 Nu); [ exact Hob | left; lia ].
  - (* let go *)
    assert (Nu : none_unl v0) by (apply nuS; left; lia).
    replace (Int.unsigned (Int.repr (b_s b0))) with 3 by (rewrite Es; reflexivity). hit. LidStep.forget. sq.
    intros vq m1 C. drop. pose proof (Hnpc0 _ _ _ _ _ _ _ T C) as T2. clear C T. rename T2 into T. lds T. sg.
    sts St_f T. sg. sto_o 28 T. sg. sts St_i T. sg. sts St_a T. sg. sts St_s T. sq. fin. out T. cbn [bb b_a b_s b_i]. apply fin_go; [ exact Nu | okb ].
  - pose proof (un_s _ 0 Rs ltac:(lia) N0). pose proof (un_s _ 1 Rs ltac:(lia) N1). pose proof (un_s _ 2 Rs ltac:(lia) N2). pose proof (un_s _ 3 Rs ltac:(lia) N3).
    miss. cbn [seq_of_labeled_statement]. sq. fin. out T. apply fin_req; [ okb | left; split; reflexivity ].
Qed.
End TALK.

Hypothesis Fcan : is_fn ge OB._bobomb_buddy_cannon_dialog OB.f_bobomb_buddy_cannon_dialog.
Hypothesis Fidle : is_fn ge OB._bobomb_buddy_act_idle OB.f_bobomb_buddy_act_idle.
Hypothesis Fturn : is_fn ge OB._bobomb_buddy_act_turn_to_talk OB.f_bobomb_buddy_act_turn_to_talk.
Hypothesis Ftalk : is_fn ge OB._bobomb_buddy_act_talk OB.f_bobomb_buddy_act_talk.
Hypothesis Facts : is_fn ge OB._bobomb_buddy_actions OB.f_bobomb_buddy_actions.

Theorem talk_run : forall m t0 m' vr, S0 m -> b_a b0 = 3 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bobomb_buddy_act_talk) [] t0 m' vr -> Ok m'.
Proof.
  intros m t0 m' vr T A H. pose proof (proj2 (proj2 (St_rng _ _ _ _ _ _ _ T))) as Rr.
  pose proof (tk_act v0 b0 H0 B0 A) as TA. fstart OB.f_bobomb_buddy_act_talk. lds T. sg.
  intros vq m1 C. drop. apply (Hnpc1 _ _ _ _ _ _ _ _ _ T TA) in C. clear T.
  destruct C as [(Ar & S8 & -> & T) | (-> & [(Ar & T) | (Aw & T)])]; lds T; sq.
  - rewrite Ar, S8 in T. sts St_f T. sg. LidStep.swi.
    destruct (Z.eq_dec (b_r b0) 0) as [Es | N0]; [ | destruct (Z.eq_dec (b_r b0) 1) as [Es | N1] ].
    + (* advice *)
      assert (Nu : none_unl v0) by (apply (nuS A); right; lia).
      replace (Int.unsigned (Int.repr (b_r b0))) with 0 by (rewrite Es; reflexivity). hit. LidStep.forget. sq.
      intros vc m2 C. drop. destruct (Hcod _ _ _ _ _ _ _ _ _ _ _ T C) as (r & -> & Rr' & K). clear C T.
      assert (T : exists ob rc, obk v0 ob /\ St m2 (v_unl v0) A_READ 8 ob rc b0) by (destruct K as [(_ & T) | [(_ & T) | (_ & _ & T)]]; do 2 eexists; (split; [ | exact T ]); okb).
      destruct T as (ob & rc & Hob & T). lds T. sq. rewrite LidStep.eq_repr by lia. destruct (r =? 0); sq.
      * fin. out T. apply (fin_req A); [ exact Hob | right; exact Nu ].
      * intros vd m3 C. drop. pose proof (Hnpc0 _ _ _ _ _ _ _ T C) as T2. clear C T. rename T2 into T. lds T. sg.
        sts St_f T. sg. sto_o 28 T. sg. sts St_i T. sg. sts St_a T. sq. fin. out T. cbn [bb b_a b_s b_i]. apply (fin_go A); [ exact Nu | exact Hob ].
    + (* the cannon *)
      replace (Int.unsigned (Int.repr (b_r b0))) with 1 by (rewrite Es; reflexivity). hit. LidStep.forget. sq.
      apply cond_any; sq; callee Fcan m2 EV; pose proof (cannon_run A _ _ _ _ _ _ T Es EV) as R; sq; fin; exact R.
    + pose proof (un_s _ 0 Rr ltac:(lia) N0). pose proof (un_s _ 1 Rr ltac:(lia) N1).
      miss. cbn [seq_of_labeled_statement]. sq. fin. out T. apply (fin_req A); [ okb | left; split; reflexivity ].
  - fin. out T. rewrite A, Ar. apply (fin_cam_st v0 b0 H0 B0 A Ar).
  - fin. out T. rewrite A. apply (fin_free v0 b0 H0 B0 A); [ | okb | left; lia ].
    apply (nu_held v0 b0 H0 B0 A). apply (nheld v0 b0 B0). right. right. right. rewrite Aw. discriminate.
Qed.

Theorem actions_run : forall m t0 m' vr, S0 m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bobomb_buddy_actions) [] t0 m' vr -> Ok m'.
Proof.
  intros m t0 m' vr T H. assert (IA : b_a b0 = 0 \/ b_a b0 = 2 \/ b_a b0 = 3).
  { pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (prt v0 b0 H0 B0)))))) as K. unfold isin in K. cbn [existsb] in K.
    repeat (apply orb_prop in K as [K | K]); try discriminate K; apply Z.eqb_eq in K; auto. }
  fstart OB.f_bobomb_buddy_actions.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ Ok mm).
  { lds T. sg. LidStep.swi. destruct IA as [A | [A | A]].
    - replace (Int.unsigned (Int.repr (b_a b0))) with 0 by (rewrite A; reflexivity). hit. sg. callee Fidle m1 EV.
      pose proof (idle_run _ _ _ _ T A EV) as R. sg. exact R.
    - replace (Int.unsigned (Int.repr (b_a b0))) with 2 by (rewrite A; reflexivity). hit. sg. callee Fturn m1 EV.
      pose proof (turn_run _ _ _ _ T A EV) as R. sg. exact R.
    - replace (Int.unsigned (Int.repr (b_a b0))) with 3 by (rewrite A; reflexivity). hit. sg. callee Ftalk m1 EV.
      pose proof (talk_run _ _ _ _ T A EV) as R. sg. exact R. }
  intros o L1 m1 (-> & R). LidStep.forget. destruct R as (u & act & st & ob & rc & b & T1 & F). drop. clear T. rename T1 into T. lds T.
  sg. quiet T. fin. out T. exact F.
Qed.

(* THE LOOP: what the view is afterwards, and that it still satisfies H's
   clause and asks nothing new about the lids' surfaces *)
Theorem loop_run : forall m t0 m' vr, S0 m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_bobomb_buddy_loop) [] t0 m' vr ->
  exists u act st ob rc b, St m' u act st ob rc b /\ Fin v0 u act st ob rc b.
Proof.
  intros m t0 m' vr T H. fstart OB.f_bhv_bobomb_buddy_loop. sg. callee Facts m1 EV.
  destruct (actions_run _ _ _ _ T EV) as (u & act & st & ob & rc & b & T1 & F). clear T EV. rename T1 into T. lds T.
  sg. quiet T. sg. sts St_i T. fin. do 6 eexists. split; [ exact T | exact F ].
Qed.

End RUN.
