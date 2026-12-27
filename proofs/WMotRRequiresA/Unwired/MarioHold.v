(* ======================================================================= *)
(* MarioHold.v -- Mario's own code keeps clause H (LidHold.holdv).  THE PLAN  *)
(* first, then what is proved of it.  Not used by a capstone yet.           *)
(*                                                                          *)
(* QUESTION.  One real execute_mario_action (ema) on a no-A run, from a     *)
(* memory with H and ffw: does H hold after it?                             *)
(* ANSWER (BY READING, vendor C against generated/): in the game yes.  Over *)
(* H AS WRITTEN no: four facts are missing (GAPS), all true in the game.    *)
(*                                                                          *)
(* 1. CELLS H READS AND MARIO'S CODE WRITES                                 *)
(*   cell              written by (R_noA actions only)     bounded today by *)
(*   action            the handlers; interactions          fkT_action,      *)
(*                                                         mpi_action       *)
(*   actionState       the handlers                        nothing          *)
(*   state pos x, z    update_mario_geometry_inputs,       UmiRow's UW: may *)
(*                     push_mario_out_of_object, steps     change, no value *)
(*   object pos x, z   not ema: copy_mario_state_to_object nothing (new)    *)
(*                     after it sets them to the state's                    *)
(*   gTimeStopState    act_putting_on_cap; act_reading_    StCut (row only) *)
(*                     sign (never entered, GAP 1)                          *)
(*   sObjectCutscene   act_reading_sign only               HoleX.safe_ids   *)
(*   oInteractStatus   the handlers, of the collided       InteractFoot     *)
(*                     object only; text sets bit 15       (footprint)      *)
(*   NOT written: camera's cutscene, gCutsceneTimer, sCutsceneShot,         *)
(*     gRecentCutscene, the save bit, rings 4 and 9, every other pool cell  *)
(*     of the lids and the buddy, the partition.  (R_noA has no star dance, *)
(*     no dialog, no save menu: of STOPA only 4872 and 4925 are in it.)     *)
(*                                                                          *)
(* 2. THE CHEAPEST SHAPE: a footprint, not a proof per action.  Every walk  *)
(*   (MvKeep.kfinalV) ends in MMg, which already says that a load off the   *)
(*   walk's regions is unchanged; KbRow.kb_rowR proves it as                *)
(*     OFF : keepR (ff_rl_of bm d) m m'     (d the ffw witness)             *)
(*   and drops it.  Export HoldKeep.HK m m' (reflexive, transitive; its     *)
(*   header lists the cells): one more conjunct of FrameSplit.seg_okR.      *)
(*   HoldKeep.off_hk gets it from OFF, from kb_rowR's OBJ too (OFF alone    *)
(*   says nothing of the pool: Mario's object is in that block), and from   *)
(*   two facts no row has: his hitbox radius kept, cam_off.  The state      *)
(*   FS carries it from ema's start.  Then every action but WAIT, READ,     *)
(*   4925 and 6450 is done at once by keep_quiet below: H asks nothing of   *)
(*   their action, position or state.                                       *)
(*   Producers to touch: KbRow (all but some 12 cases), StCut, LedgeRow,    *)
(*   PoleRowT, CannonRow, FfRow, AhwRow, HoleX users, UmiRow, MpiKeep.  All *)
(*   have the fact in their proofs.  No open row is asked anything new      *)
(*   except st_rest_rows and sta_cancel_row.                                *)
(*   A predicate inside lvl_w would be less work but is not enough: it      *)
(*   cannot say that the case (a, b, c) before ema is the one after it.     *)
(*                                                                          *)
(* 3. THE CASES                                                             *)
(*   (a) talk or held.  WAIT, READ are intangible and of the cutscene       *)
(*       group: special floors and handlers are skipped; check_kick_or_     *)
(*       punch_wall changes an action only from ACT_PUNCHING.  The handler  *)
(*       keeps action, x and z; state s goes to s + 1 below 8 and 8 stays:  *)
(*       keep_talk (view) + a walk of the two bodies.  Wall pushes: NEW,    *)
(*       needs GAPS 2 and 3.  Static walls: none within 130                 *)
(*       (LidHold.ground_value).                                            *)
(*   (b) unlocked, not held.  At Mario's update the lids have run, so only  *)
(*       D1 is left (keep_box).  From `entry` (stage fact): 6450 is         *)
(*       intangible, sets forward speed 0 and does one air step, so x and z *)
(*       change only by walls: none static within 50 of (-67, -16) (level   *)
(*       data, by a script); the nearest box (-400, -120) ends 281 away.    *)
(*   (c) no unlocked lid, no talk: keep_quiet, from HK alone.  4925 sets    *)
(*       the request while it lasts and drops it when it ends (keep_stop).  *)
(*   (d) talking starts (keep_start): interact_text, GAPS 1-3 and two facts *)
(*       of the stage: the buddy is in Mario's collision list, so his       *)
(*       object is within 137 (x, z) and level with him; state x, z = the   *)
(*       object's.  The push then puts him 127 away; both are in `near`.    *)
(*                                                                          *)
(* 4. GAPS: clauses H needs (none reaches an open row that H does not)      *)
(*   CLOSED as clauses: HoldMore.more, true at the real start and after     *)
(*   frame 1 (HoldMoreStart).  2 is said by what the wall tests need        *)
(*   (radius up to 50): a loaded box is 52, not over 60, from the entry.    *)
(*   1 the buddy's oInteractType is 0 (not yet updated) or INTERACT_TEXT,   *)
(*     and then his subtype has the NPC bit and not the SIGN bit.  FALSE    *)
(*     without it: a coin-typed buddy gets bit 15 from interact_coin while  *)
(*     Mario walks, so busy without talk; a sign-typed one starts 4872.     *)
(*     obj_w pins types of poles and cannons only.                          *)
(*   2 walls: `ds` bounds a dynamic surface's vertices, but the wall test   *)
(*     reads the stored normal and originOffset (|n . p + oo| <= 50), which *)
(*     nothing ties to them.  Clause: a surface with |ny| <= 0.01 has       *)
(*     |n . p + oo| > 60 for p in the strip and at the entry point.  The    *)
(*     lid's mesh is two flat triangles (no wall); a box is 548 from the    *)
(*     strip.  Say it of static walls too (no carried fact names them).     *)
(*   3 height: find_floor must hit, or pos becomes gfx.pos.  The death      *)
(*     plane is under every point with y >= -8269, but fl_slack only gives  *)
(*     y >= -8331.  Clause: in talk and at entry, Mario's y >= -8000 (he    *)
(*     stands at -2738, enters at 2669); it is not changed there.  Then     *)
(*     FloorComplete gives the hit.  For (d) the buddy's y is needed too.   *)
(*   4 Mario's hitboxRadius (37) is not pinned: for the 127 of (d).         *)
(*                                                                          *)
(* 5. WORK LEFT, cheapest first (lines are guesses)                         *)
(*   keep_* on the view         here                                        *)
(*   WAIT / READ bodies         PROVED: MarioTalk.wait_run, read_run        *)
(*   HK m m' gives H again      PROVED: HoldKeep (quiet, stop, box, talk)   *)
(*   HK through the rows        about 12 files, full rebuild         ~600   *)
(*   the wall test misses       WallStay: both callers PROVED from the      *)
(*                              list walk (WallMiss, buddy branch)          *)
(*   GAP 2 for the box's load   needs sqrtf_value (LidUpd has it)    ~250   *)
(*   talking starts             push value (sine table), text walk   ~500   *)
(*   6450 keeps x, z            PROVED: SpawnRun.spawn_run, from the list   *)
(*                              walk (FWC) and set_mario_animation's HK    *)
(*   copy_mario_state_to_object PROVED: CopyHold.copy_hold                  *)
(*   the dispatch               PROVED: MarioEma.ema_hold, up to four named  *)
(*                              facts of the call (run_quiet, run_entry,    *)
(*                              run_talk, Htalk_start)                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats.
From SM64.Proofs.WMotRRequiresA Require NoAActions.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 1. the view after Mario's update ---- *)
(* only his cells, the time-stop word and the buddy's status differ *)
Definition mput (v : view) (a st : Z) (sx sz ox oz : float32) (tm : Z) (bs : list bud) : view :=
  {| v_unl := v_unl v; v_act := a; v_st := st; v_sx := sx; v_sz := sz; v_ox := ox; v_oz := oz;
     v_time := tm; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := v_obj v; v_rec := v_rec v;
     v_lids := v_lids v; v_buds := bs |}.

(* of STOPA, R_noA has only ACT_READING_SIGN and ACT_PUTTING_ON_CAP *)
Lemma stopa_noA : filter (fun a => isin a NoAActions.R_noA_list) STOPA = [4872; 4925].
Proof. vm_compute. reflexivity. Qed.

(* holdv, one field per clause *)
Definition h_cam v := implb (v_cut v =? 0) ((v_ctm v =? 0) && (v_shot v =? 0)) && msgt v.
Definition h_stop v := implb (Z.testbit (v_time v) T_REQ) (isin (v_act v) STOPA || isin (v_cut v) STOPC && msg0 v).
Definition h_bud v := forallb (fun b => placed b && implb (busy b) (talk v) && isin (b_a b) [0; 2; 3]) (v_buds v).
Lemma holdv_eq : forall v, holdv v = h_cam v && h_stop v && (Z.of_nat (length (v_buds v)) <=? 1) && h_bud v
  && forallb at_start (v_lids v) && forallb (lid_ok v) (v_lids v).
Proof. reflexivity. Qed.

Lemma fa_imp : forall (A : Type) (p q : A -> bool) l, (forall x, In x l -> p x = true -> q x = true) ->
  forallb p l = true -> forallb q l = true.
Proof.
  intros A p q l I H. apply forallb_forall. intros x Hx. exact (I x Hx (proj1 (forallb_forall _ _) H x Hx)).
Qed.

(* nobody talks and no lid is on its way: Mario may do anything that does
   not leave a request without its owner *)
Definition no_unl (v : view) : Prop := v_unl v = true -> v_lids v = [].
Lemma forallb_map : forall (A B : Type) (f : A -> B) (p : B -> bool) l, forallb p (map f l) = forallb (fun x => p (f x)) l.
Proof. intros A B f p l. induction l as [ | x l IH ]; [ reflexivity | cbn [map forallb]; rewrite IH; reflexivity ]. Qed.
Theorem keep_quiet : forall v a st sx sz ox oz tm, holdv v = true -> talk v = false -> no_unl v ->
  (Z.testbit tm T_REQ = true -> isin a STOPA = true \/ isin (v_cut v) STOPC && msg0 v = true) ->
  holdv (mput v a st sx sz ox oz tm (v_buds v)) = true.
Proof.
  intros v a st sx sz ox oz tm H T N S. rewrite holdv_eq in H |- *. unfold h_cam, h_stop, h_bud in *.
  repeat (apply andb_prop in H as (H & ?)). cbn [mput v_cut v_ctm v_shot v_time v_act v_buds v_lids].
  repeat (apply andb_true_intro; split); try assumption.
  - destruct (Z.testbit tm T_REQ); [ | reflexivity ]. cbn [implb]. apply orb_true_iff. exact (S eq_refl).
  - eapply fa_imp; [ | eassumption ]. intros b _ K. cbv beta in K |- *. rewrite T in K.
    apply andb_prop in K as (K & K3). apply andb_prop in K as (K1 & K2).
    destruct (busy b); [ discriminate K2 | ]. rewrite K1, K3. reflexivity.
  - eapply fa_imp; [ | eassumption ]. intros l Hl K. unfold lid_ok in *. cbn [mput v_unl].
    destruct (v_unl v) eqn:U; [ rewrite (N U) in Hl; destruct Hl | exact K ].
Qed.

(* an action that neither requests a stop nor is one of STOPA *)
Corollary keep_move : forall v a st sx sz ox oz, holdv v = true -> talk v = false -> no_unl v ->
  isin (v_act v) STOPA = false -> holdv (mput v a st sx sz ox oz (v_time v) (v_buds v)) = true.
Proof.
  intros v a st sx sz ox oz H T N A. apply keep_quiet; try assumption. intros B. right.
  rewrite holdv_eq in H. repeat (apply andb_prop in H as (H & ?)).
  match goal with K : h_stop v = true |- _ => unfold h_stop in K; rewrite B, A in K; exact K end.
Qed.
(* ACT_PUTTING_ON_CAP: it goes on, or it has dropped the request *)
Corollary keep_stop : forall v a st sx sz ox oz tm, holdv v = true -> talk v = false -> no_unl v ->
  a = 4925 \/ Z.testbit tm T_REQ = false -> holdv (mput v a st sx sz ox oz tm (v_buds v)) = true.
Proof.
  intros v a st sx sz ox oz tm H T N A. apply keep_quiet; try assumption. intros B. left.
  destruct A as [-> | A]; [ reflexivity | congruence ].
Qed.

Lemma far_near : forall x, btw (-2000) 2000 x = true -> btw 3500 3870 x = true -> False.
Proof.
  intros x B N. destruct (btw_cast (-2000) 2000 x ltac:(lia) ltac:(lia) B) as (X & E & R).
  destruct (btw_cast 3500 3870 x ltac:(lia) ltac:(lia) N) as (X' & E' & R'). rewrite E in E'.
  injection E' as <-. lia.
Qed.

(* he talks: action kept, still beside the buddy, and in the dialog the state
   moves to 8 and stays there *)
Theorem keep_talk : forall v st sx sz ox oz, holdv v = true -> talk v = true ->
  near sx sz = true -> near ox oz = true ->
  (v_act v = A_READ -> st = if v_st v =? 8 then 8 else v_st v + 1) ->
  holdv (mput v (v_act v) st sx sz ox oz (v_time v) (v_buds v)) = true.
Proof.
  intros v st sx sz ox oz H T N1 N2 S. rewrite holdv_eq in H |- *.
  repeat (apply andb_prop in H as (H & ?)).
  assert (T' : talk (mput v (v_act v) st sx sz ox oz (v_time v) (v_buds v)) = true).
  { unfold talk in *. cbn [mput v_act v_st v_sx v_sz v_ox v_oz]. rewrite N1, N2, !andb_true_r.
    apply andb_prop in T as (T & _). apply andb_prop in T as (T & _).
    apply orb_prop in T as [T | T]; [ rewrite T; reflexivity | ]. apply andb_prop in T as (T1 & T2).
    rewrite T1. apply Z.eqb_eq in T1. apply Z.leb_le in T2. rewrite (S T1).
    apply orb_true_iff. right. apply Z.leb_le. destruct (Z.eqb_spec (v_st v) 8); lia. }
  repeat (apply andb_true_intro; split); try assumption.
  - unfold h_bud in *. cbn [mput v_buds]. eapply fa_imp; [ | eassumption ]. intros b _ K. cbv beta in K |- *.
    rewrite T'. rewrite T in K. exact K.
  - cbn [mput v_lids]. eapply fa_imp; [ | eassumption ]. intros l _ K. unfold lid_ok in *. cbn [mput v_unl].
    destruct (v_unl v); [ | exact K ].
    apply andb_prop in T as (T & No). apply andb_prop in T as (TA & Ns).
    apply orb_prop in K as [K | K].
    + (* D0, D1: his object would be in the box and beside the buddy *)
      exfalso. assert (B : box v = true)
        by (apply orb_prop in K as [K | K]; apply andb_prop in K as (_ & K); exact K).
      unfold box in B. apply andb_prop in B as (_ & B). unfold near in No. apply andb_prop in No as (No & _).
      exact (far_near _ B No).
    + unfold d2 in *. apply andb_prop in K as (Hh & K). apply orb_true_iff. right.
      apply andb_true_intro. split; [ | exact K ].
      unfold held in *. cbn [mput v_act v_st v_sx v_sz v_ox v_oz v_time v_buds v_cut v_obj].
      repeat (apply andb_prop in Hh as (Hh & ?)). rewrite N1, N2, S by (apply Z.eqb_eq; assumption).
      repeat match goal with E : (_ =? _) = true |- _ => rewrite E end.
      repeat (apply andb_true_intro; split); try assumption; reflexivity.
Qed.

(* the first frame of an unlocked level: the lids are removed but still in
   the ring; his step stays in the box (from `entry`, a fact of the stage) *)
Theorem keep_box : forall v a st sx sz ox oz, holdv v = true -> talk v = false -> v_unl v = true ->
  (forall l, In l (v_lids v) -> gone l = true) -> box v = true -> btw (-2000) 2000 ox = true ->
  holdv (mput v a st sx sz ox oz (v_time v) (v_buds v)) = true.
Proof.
  intros v a st sx sz ox oz H T U L B X. rewrite holdv_eq in H |- *. unfold h_cam, h_stop, h_bud in *.
  unfold box in B. apply andb_prop in B as (B & _). pose proof B as B0. apply andb_prop in B0 as (B0 & _).
  apply bitoff_f in B0.
  repeat (apply andb_prop in H as (H & ?)). cbn [mput v_cut v_ctm v_shot v_time v_act v_buds v_lids].
  repeat (apply andb_true_intro; split); try assumption.
  - rewrite B0. reflexivity.
  - eapply fa_imp; [ | eassumption ]. intros b _ K. cbv beta in K |- *. rewrite T in K.
    apply andb_prop in K as (K & K3). apply andb_prop in K as (K1 & K2).
    destruct (busy b); [ discriminate K2 | ]. rewrite K1, K3. reflexivity.
  - apply forallb_forall. intros l Hl. unfold lid_ok. cbn [mput v_unl]. rewrite U, (L l Hl).
    unfold box. cbn [mput v_time v_ox]. rewrite B, X. cbn [andb]. rewrite orb_true_r. reflexivity.
Qed.

(* interact_text: the buddy's status is set, Mario waits beside him *)
Definition set_i (i : Z) (b : bud) : bud :=
  {| b_a := b_a b; b_s := b_s b; b_i := i; b_r := b_r b; b_x := b_x b; b_z := b_z b; b_v := b_v b; b_h := b_h b |}.
Theorem keep_start : forall v st sx sz ox oz i, holdv v = true -> talk v = false -> no_unl v ->
  isin (v_act v) STOPA = false -> near sx sz = true -> near ox oz = true ->
  holdv (mput v A_WAIT st sx sz ox oz (v_time v) (map (set_i i) (v_buds v))) = true.
Proof.
  intros v st sx sz ox oz i H T N A N1 N2.
  pose proof (keep_move v A_WAIT st sx sz ox oz H T N A) as K. rewrite holdv_eq in K |- *.
  repeat (apply andb_prop in K as (K & ?)).
  repeat (apply andb_true_intro; split); try assumption.
  - cbn [mput v_buds] in *. rewrite map_length. assumption.
  - assert (T' : talk (mput v A_WAIT st sx sz ox oz (v_time v) (map (set_i i) (v_buds v))) = true)
      by (unfold talk; cbn [mput v_act v_sx v_sz v_ox v_oz]; rewrite N1, N2; reflexivity).
    unfold h_bud in *. rewrite T'. cbn [mput v_buds] in *. rewrite forallb_map.
    eapply fa_imp; [ | eassumption ]. intros b _ Q. cbv beta in Q |- *.
    apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & _).
    change (placed (set_i i b)) with (placed b). change (b_a (set_i i b)) with (b_a b).
    rewrite Q1, Q3. destruct (busy (set_i i b)); reflexivity.
Qed.

(* ---- sObjectCutscene: only `held` reads it ---- *)
Definition with_obj (ob : Z) (v : view) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := v_time v; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := ob; v_rec := v_rec v;
     v_lids := v_lids v; v_buds := v_buds v |}.
Lemma held_talk : forall v, held v = true -> talk v = true.
Proof.
  intros v H. unfold held in H. repeat (apply andb_prop in H as (H & ?)). apply Z.eqb_eq in H.
  unfold talk. rewrite H. apply andb_true_intro. split; [ apply andb_true_intro; split | ]; try assumption.
  match goal with E : (v_st v =? 8) = true |- _ => apply Z.eqb_eq in E; rewrite E end. reflexivity.
Qed.
Lemma held_no : forall v, talk v = false -> held v = false.
Proof. intros v T. destruct (held v) eqn:E; [ | reflexivity ]. rewrite (held_talk v E) in T. discriminate T. Qed.
Lemma holdv_obj : forall ob v, talk v = false -> holdv v = true -> holdv (with_obj ob v) = true.
Proof.
  intros ob v T H. rewrite holdv_eq in H |- *. repeat (apply andb_prop in H as (H & ?)).
  repeat (apply andb_true_intro; split); try assumption. cbn [with_obj v_lids]. eapply fa_imp; [ | eassumption ].
  intros l _ Q. unfold lid_ok in *. change (v_unl (with_obj ob v)) with (v_unl v). destruct (v_unl v); [ | exact Q ].
  unfold d2 in *. rewrite (held_no v T) in Q. cbn [andb] in Q. rewrite orb_false_r in Q.
  change (d0 (with_obj ob v) l) with (d0 v l). change (box (with_obj ob v)) with (box v). rewrite Q. reflexivity.
Qed.
