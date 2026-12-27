(* ======================================================================= *)
(* MarioEma.v -- the dispatch of MarioHold's plan over one whole             *)
(* execute_mario_action, m to m': H (LidHold.hold) and HoldMore.more before  *)
(* give them after.  MarioFoot.MF m m' is what HeightFrame.Hframe_keeps_MF   *)
(* proves of every such call.                                               *)
(*   ema_quiet   (c) nobody talks, no lid of an unlocked level is there      *)
(*   ema_entry   (b) the lids of an unlocked level are removed               *)
(*   ema_talk    (a) he talks                                               *)
(*   ema_hold    all of them                                                *)
(* FOUND: MF alone is not enough, even for (c).  It says who may request a   *)
(* time stop and start a dialog (mf_time, mf_dlg), not that gTimeStopState   *)
(* is kept, nor that a dialog under way stays where it is.  What it leaves   *)
(* open is said by four records, all true in the game, not proved in this    *)
(* file.  Who closes each:                                                  *)
(*   run_talk    PROVED: EmaTalk.talk_closed                                 *)
(*   run_entry   PROVED: EmaEntry.entry_closed, from the stage facts gent,  *)
(*               nod0, weq (HoldFrame, Sn0) and ONE premise left: his y is  *)
(*               over -7900 before the call (EmaEntry.over_low).  his_y     *)
(*               says -8000 only, one step may take 100, so re_y does not   *)
(*               follow from it.  In the game he is at 2669; HoldFrame's    *)
(*               stages would carry his y as they carry gent                *)
(*   run_quiet   EmaQuiet.quiet_run: rq_time PROVED (MarioFoot.mf_time);     *)
(*               rq_talk from mf_dlg and two arguments: text_bud (an         *)
(*               INTERACT_TEXT slot is the buddy) and on_dlg (a dialog under *)
(*               way outside `talk` does not come back into it: needs his    *)
(*               place and actionState <= 23 carried by HoldMore.more, and   *)
(*               READ's walk from actionState 9)                             *)
(*   Htalk_start PROVED but for stage facts: TalkStart.talk_start, its       *)
(*               run_start by TalkTouch.touch_start.  Arguments left:        *)
(*               contact_near, bud_rad, bud_y, weq, text_bud, on_dlg.  near  *)
(*               of his STATE comes from contact_near and weq, whose gate    *)
(*               opens beside the buddy (TalkTouch.weq_near)                 *)
(* What they say:                                                           *)
(*   run_quiet   a time-stop request after the call has an owner, and he     *)
(*               does not start talking if he touches no buddy              *)
(*   run_entry   the time-stop word and his object's x, z are kept           *)
(*   run_talk    he goes on talking; sObjectCutscene and the buddy's status  *)
(*               are kept (MF lets both move)                               *)
(*   Htalk_start case (d): he touches the buddy and does not talk yet        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update camera.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList RegRange FloorExec FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld CollSlots MarioFoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore MarioHold HoldKeep.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Section EMA.
Variable ge : genv.
Variables (bm : block) (m m' : mem) (km : Z) (v : view).
(* before the call *)
Hypothesis H : hold ge m.
Hypothesis M : more ge m.
Hypothesis R : rd_view ge m = Some v.
Hypothesis A : apart ge m.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Rk : 0 <= km < OW.NSLOT.
Hypothesis G : gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis Mo : forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ).
(* the call: Hframe_keeps_MF, Hframe_keeps_world *)
Hypothesis F : MarioFoot.MFw ge bm m m'.
Hypothesis W : ffw ge bm m'.
(* what it leaves in his cells *)
Variables (a st : Z) (sx sz ox oz : float32) (tm : Z).
Hypothesis S : his ge m' a st sx sz ox oz tm.

Definition next : view := mput v a st sx sz ox oz tm (v_buds v).

Lemma hgt_after : hgt ge m'.
Proof using G F W.
  destruct W as (_ & (d & D) & _). destruct (ff_HH _ _ _ _ D) as (h & Lh & Eh).
  exists (fw_bo d), (fw_oo d), h. split.
  - pose proof (ff_Lo _ _ _ _ D) as Lo. change FFW_OBJ with MARIOOBJ_OFF in Lo.
    pose proof (MarioFoot.mf_mo _ _ _ _ F) as E. unfold MarioFoot.same in E. rewrite E, <- G in Lo.
    unfold gl in Lo |- *. destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|] eqn:Sg; [ | discriminate Lo ].
    rewrite CM.load_eq in Lo |- *.
    rewrite (MarioFoot.mf_gl _ _ _ _ F OLP._gMarioObject g Mint32 0 ltac:(unfold MarioFoot.mf_ids; cbn [In app]; auto 20) Sg). exact Lo.
  - split; [ exact Lh | ]. destruct Eh as [-> | ->]; vm_compute; reflexivity.
Qed.

(* a view after that differs from `next` in sObjectCutscene alone *)
Lemma more_after : forall ob, HK ge m m' -> rd_view ge m' = Some (mput (with_obj ob v) a st sx sz ox oz tm (v_buds v)) ->
  his_y ge m' next -> dlg_ok ge m' next -> (v_unl v = true -> v_lids v <> [] -> entry next = true -> entry v = true) -> more ge m'.
Proof using All.
  intros ob K R' Y D E.
  exact (hk_more ge m m' K A v _ M R R' eq_refl eq_refl Y D hgt_after E).
Qed.

(* ---- (c) ---- *)
Record run_quiet : Prop := {
  rq_time : Z.testbit tm T_REQ = true -> isin a STOPA = true \/ isin (v_cut v) STOPC = true;
  rq_talk : talk next = false;
  rq_dlg : dlg_ok ge m' next }.
Theorem ema_quietK : HK ge m m' -> talk v = false -> no_unl v -> run_quiet -> hold ge m' /\ more ge m'.
Proof using All.
  intros K T N [Q1 Q2 Q3].
  destruct (quiet_hold ge m m' K A v a st sx sz ox oz tm H R S T N Q1) as (H' & ob & _ & R').
  split; [ exact H' | ]. apply (more_after ob K R').
  - unfold his_y. rewrite Q2. intros [X | (X & Y & _)]; [ discriminate X | destruct (Y (N X)) ].
  - exact Q3.
  - intros X Y. destruct (Y (N X)).
Qed.

Theorem ema_quiet : talk v = false -> no_unl v -> bud_free ge m -> run_quiet -> hold ge m' /\ more ge m'.
Proof using All. intros T N B Q. exact (ema_quietK (free_hk ge bm m m' km F U Rk G Mo B) T N Q). Qed.

(* ---- (b) ---- *)
Record run_entry : Prop := {
  re_gone : forall l, In l (v_lids v) -> gone l = true;
  re_box : box v = true;
  re_time : tm = v_time v;
  re_ox : ox = v_ox v;
  re_oz : oz = v_oz v;
  re_act : a = 6450 -> v_act v = 6450;
  re_dlg : ~ is_dlg a;
  re_y : his_y ge m' next }.
Theorem ema_entry : talk v = false -> v_unl v = true -> bud_free ge m -> run_entry -> hold ge m' /\ more ge m'.
Proof using All.
  intros T N B [Q1 Q2 Q3 Q4 Q5 Q6 Q6d Q7]. pose proof (free_hk ge bm m m' km F U Rk G Mo B) as K.
  assert (X : btw (-2000) 2000 ox = true) by (rewrite Q4; unfold box in Q2; apply andb_prop in Q2 as (_ & Q2); exact Q2).
  pose proof S as S0. rewrite Q3 in S0.
  destruct (box_hold ge m m' K A v a st sx sz ox oz H R S0 T N Q1 Q2 X) as (H' & ob & _ & R').
  split; [ exact H' | ]. rewrite <- Q3 in R'. apply (more_after ob K R' Q7 (fun D => False_ind _ (Q6d D))).
  intros _ _ E. unfold entry in E |- *. cbn [next mput v_act v_ox v_oz] in E. rewrite <- Q4, <- Q5.
  apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2). apply Z.eqb_eq in E1. rewrite (Q6 E1), E2, E3. reflexivity.
Qed.

(* ---- (a) ---- *)
Record run_talk : Prop := {
  rt_act : a = v_act v;
  rt_st : v_act v = A_READ -> st = if v_st v =? 8 then 8 else v_st v + 1;
  rt_s : near sx sz = true;
  rt_o : near ox oz = true;
  rt_time : tm = v_time v;
  rt_cut : cut_same ge m m';
  rt_ist : forall pool mo k, mslot ge m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> OW.runs ge pool m k BUDS = true ->
    same m m' Mint32 pool (k * OW.OSZ + O_INTST);
  rt_y : his_y ge m' next }.
Theorem ema_talk : talk v = true -> run_talk -> hold ge m' /\ more ge m'.
Proof using All.
  intros T [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8]. pose proof (mf_hk ge bm m m' km F U Rk G Mo Q7) as K.
  pose proof S as S0. rewrite Q1, Q5 in S0.
  destruct (talk_hold ge m m' K A v st sx sz ox oz Q6 H R S0 T Q3 Q4 Q2) as (H' & R').
  split; [ exact H' | ]. rewrite <- Q1, <- Q5 in R'.
  assert (T' : talk next = true).
  { unfold talk in T |- *. cbn [next mput v_act v_st v_sx v_sz v_ox v_oz]. rewrite Q1, Q3, Q4, !andb_true_r. apply andb_prop in T as (T & _). apply andb_prop in T as (T & _).
    apply orb_true_iff in T as [T | T]; [ rewrite T; reflexivity | ]. apply andb_prop in T as (T & T8). rewrite T. rewrite (Q2 (proj1 (Z.eqb_eq _ _) T)).
    apply orb_true_iff. right. cbn [andb]. apply Z.leb_le in T8. apply Z.leb_le. destruct (Z.eqb_spec (v_st v) 8); lia. }
  assert (DO : dlg_ok ge m' next).
  { intros _. split; [ exact Q3 | split; [ | exact (Q8 (or_introl T')) ] ]. intros Er. unfold talk in T'. apply andb_prop in T' as (T' & _). apply andb_prop in T' as (T' & _).
    rewrite Er in T'. cbn [orb] in T'. change (A_READ =? A_WAIT) with false in T'. rewrite Z.eqb_refl in T'. cbn [orb andb] in T'. apply Z.leb_le in T'. lia. }
  apply (hk_more ge m m' K A v next M R R' eq_refl eq_refl Q8 DO hgt_after).
  intros _ _ E. exfalso. unfold entry in E. cbn [next mput v_act] in E. rewrite Q1 in E.
  apply andb_prop in E as (E & _). apply andb_prop in E as (E & _). apply Z.eqb_eq in E.
  unfold talk in T. rewrite E in T. discriminate T.
Qed.

(* ---- all ---- *)
Theorem ema_hold :
  (* case (d) *)
  forall (Htalk_start : talk v = false -> bud_free ge m \/ (hold ge m' /\ more ge m')),
  (talk v = false -> no_unl v -> bud_free ge m -> run_quiet) ->
  (talk v = false -> v_unl v = true -> v_lids v <> [] -> bud_free ge m -> run_entry) ->
  (talk v = true -> run_talk) ->
  hold ge m' /\ more ge m'.
Proof using All.
  intros D Q E T0. destruct (talk v) eqn:T; [ exact (ema_talk T (T0 eq_refl)) | ].
  destruct (D eq_refl) as [B | X]; [ | exact X ].
  destruct (v_unl v) eqn:N.
  - destruct (v_lids v) as [ | l ls] eqn:L.
    + assert (NU : no_unl v) by (intros _; exact L). exact (ema_quiet T NU B (Q eq_refl NU B)).
    + apply (ema_entry T N B). apply (E eq_refl eq_refl); [ discriminate | exact B ].
  - assert (NU : no_unl v) by (intros X; congruence). exact (ema_quiet T NU B (Q eq_refl NU B)).
Qed.
End EMA.
