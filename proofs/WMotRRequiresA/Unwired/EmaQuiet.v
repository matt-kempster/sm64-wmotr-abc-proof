(* ======================================================================= *)
(* EmaQuiet.v -- MarioEma.run_quiet: a frame in which nobody talks and he    *)
(* touches no buddy.                                                         *)
(*   quiet_time   rq_time, from MarioFoot.mf_time and H's own h_stop         *)
(*   quiet_start  no dialog action starts, from MarioFoot.mf_dlg             *)
(*   quiet_run    both.  Two arguments are left:                             *)
(*     text_bud   a stage fact: an INTERACT_TEXT slot runs the buddy's       *)
(*                script (BehaviorScripts.closure_itypes_value lists no      *)
(*                other giver of that type)                                  *)
(*     on_dlg     he is ALREADY in WAIT or READ, and nobody `talk`s (READ    *)
(*                past actionState 8): he does not come back into `talk`.    *)
(*                PROVED: EmaDlg.dlg_closed                                  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld CollSlots MarioFoot FfKeepCheck CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat HoldMore MarioHold HoldKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioEma EmaTalk.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

Section QUIET.
Variable ge : genv.
Variables (bm : block) (m m' : mem) (km : Z) (v : view).
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis H : hold ge m.
Hypothesis R : rd_view ge m = Some v.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Rk : 0 <= km < OW.NSLOT.
Hypothesis G : gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis Mo : forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ).
Hypothesis F : MarioFoot.MFw ge bm m m'.
Hypothesis W : ffw ge bm m'.
Variables (a st : Z) (sx sz ox oz : float32) (tm : Z).
Hypothesis S : his ge m' a st sx sz ox oz tm.

Lemma q_isin : forall x l, In x l -> isin x l = true.
Proof using Type. intros x l I. apply existsb_exists. exists x. split; [ exact I | apply Z.eqb_refl ]. Qed.
Lemma q_act : forall m0 n, zu (gl ge m0 Mint32 level_update._gMarioStates M_ACT) = Some n ->
  exists i, Mem.load Mint32 m0 bm 12 = Some (Vint i) /\ Int.unsigned i = n.
Proof using Hbm.
  intros m0 n E. unfold gl in E. rewrite Hbm, CM.load_eq in E. change M_ACT with 12 in E.
  destruct (Mem.load Mint32 m0 bm 12) as [[| i | | | |] |]; try discriminate E. injection E as <-. eauto.
Qed.
Lemma q_tm : forall m0 n, zu (gl ge m0 Mint32 OLP._gTimeStopState 0) = Some n ->
  exists b i, Genv.find_symbol ge MarioFoot.TSS = Some b /\ Mem.load Mint32 m0 b 0 = Some (Vint i) /\ Int.unsigned i = n.
Proof using Type.
  intros m0 n E. unfold gl in E. change OLP._gTimeStopState with MarioFoot.TSS in E.
  destruct (Genv.find_symbol ge MarioFoot.TSS) as [b|]; [ | discriminate E ]. rewrite CM.load_eq in E.
  destruct (Mem.load Mint32 m0 b 0) as [[| i | | | |] |] eqn:L; try discriminate E. injection E as <-. eauto.
Qed.

Theorem quiet_time : Z.testbit tm T_REQ = true -> isin a STOPA = true \/ isin (v_cut v) STOPC && msg0 v = true.
Proof using Hbm H R F S.
  intros T. destruct (q_tm m' tm (h_tm _ _ _ _ _ _ _ _ _ S)) as (b & i & Sb & Lb & Ei).
  assert (TR : MarioFoot.treq ge m') by (exists b, i; rewrite Ei; auto).
  destruct (MarioFoot.mf_time _ _ _ _ F TR) as [(x & Lx & I) | (Ts & Ns)].
  - left. destruct (q_act m' a (h_a _ _ _ _ _ _ _ _ _ S)) as (j & Lj & <-). rewrite Lx in Lj. injection Lj as <-. exact (q_isin _ _ I).
  - right. pose proof (view_cells _ _ _ R) as C.
    destruct (q_tm m (v_time v) (co_tm _ _ _ C)) as (b' & i' & Sb' & Lb' & Ei').
    rewrite Sb in Sb'. injection Sb' as <-. rewrite (Ts b Sb), Lb' in Lb. injection Lb as ->.
    pose proof (hold_v ge m v H R) as HV. rewrite holdv_eq in HV. repeat (apply andb_prop in HV as (HV & ?)).
    match goal with K : h_stop v = true |- _ => unfold h_stop in K; rewrite <- Ei', Ei, T in K; cbn [implb] in K;
      apply orb_prop in K as [K | K]; [ exfalso | exact K ] end.
    apply Ns. destruct (q_act m (v_act v) (co_a _ _ _ C)) as (j & Lj & Ej). exists j. split; [ exact Lj | ].
    match goal with K : isin _ STOPA = true |- _ => apply existsb_exists in K as (x & Ix & Ex); apply Z.eqb_eq in Ex; rewrite Ej, Ex; exact Ix end.
Qed.

(* only of a slot he collided with: ObjWorld.pin_ok speaks of live slots, so it could never give it of a freed one *)
Definition text_bud : Prop := forall pool mo k, mslot ge m pool mo -> 0 <= k < OW.NSLOT -> MarioFoot.in_coll m pool mo k ->
  Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr INTERACT_TEXT)) -> OW.runs ge pool m k BUDS = true.

(* it is ObjWorld.pin_at's text tie, for a list whose entries are on a ring (CollWalk.detect_live says so after the
   real detect_object_collisions) *)
Theorem text_live : OW.obj_w ge bm m -> CollWalk.coll_live ge bm m -> text_bud.
Proof using Hbm G Mo Rk.
  intros (pool0 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C) CLv pool mo k M Rk' (n & i & Ln & Ri & _ & Lc) Lt.
  pose proof (proj1 M) as Sp. rewrite S1 in Sp. injection Sp as ->.
  assert (Lm : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo)).
  { destruct M as (_ & g & Sg & Lg). rewrite <- G. unfold gl. rewrite Sg, CM.load_eq. exact Lg. }
  destruct (CLv pool la rs mo n i S1 S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) Lm Ln Ri) as (j & Rj & Ij & Lj).
  assert (k = j) as ->.
  { rewrite Lc in Lj. unfold OW.slot_v in Lj. unfold OW.NSLOT, OW.OSZ in *.
    assert (E : Ptrofs.unsigned (Ptrofs.repr (k * 608)) = Ptrofs.unsigned (Ptrofs.repr (j * 608))) by congruence. clear Lj. rewrite !Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
  destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C j Ij) as (T & _). exact (proj2 (proj2 (proj2 (T _ Lt))) eq_refl).
Qed.

Theorem quiet_start : bud_free ge m -> text_bud -> is_dlg a -> v_act v = a.
Proof using Hbm R U Rk G Mo F W S.
  intros B TB D. destruct (q_act m' a (h_a _ _ _ _ _ _ _ _ _ S)) as (j & Lj & Ej).
  destruct (q_act m (v_act v) (co_a _ _ _ (view_cells _ _ _ R))) as (i & Li & Ei).
  assert (I : In (Int.unsigned j) FfKeepCheck.dlg_acts).
  { rewrite Ej. unfold FfKeepCheck.dlg_acts. cbn [In]. destruct D as [-> | ->]; auto. }
  destruct (MarioFoot.mf_dlg _ _ _ _ F U j Lj I) as [E | (_ & pool & mo & k & L & Rk' & Ap & C & Ty)].
  - rewrite E in Li. injection Li as <-. congruence.
  - exfalso. assert (M : mslot ge m pool mo).
    { destruct W as (_ & (d & FD) & _). pose proof (ff_Lo _ _ _ _ FD) as Lo. change FFW_OBJ with MARIOOBJ_OFF in Lo.
      pose proof (MarioFoot.mf_mo _ _ _ _ F) as E. unfold MarioFoot.same in E. rewrite E, L in Lo. injection Lo as -> ->.
      split; [ exact (ff_Spool _ _ _ _ FD) | ]. rewrite L in G. unfold gl in G.
      destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|] eqn:Sg; [ | discriminate G ]. rewrite CM.load_eq in G. eauto. }
    refine (B pool mo k M Rk' _ (TB pool mo k M Rk' C Ty) (or_introl C)).
    unfold MarioFoot.apart_mo in Ap. unfold OW.OSZ. lia.
Qed.

(* a dialog under way that is not `talk` does not come back into it, and keeps HoldMore's dlg_ok *)
Definition on_dlg : Prop := is_dlg (v_act v) -> a = v_act v ->
  talk (next v a st sx sz ox oz tm) = false /\ dlg_ok ge m' (next v a st sx sz ox oz tm).
Theorem quiet_run : bud_free ge m -> text_bud -> on_dlg -> run_quiet ge m' v a st sx sz ox oz tm.
Proof using All.
  intros B TB O. split; [ exact quiet_time | | ]; cycle 1.
  { intros D. pose proof (quiet_start B TB D) as E. exact (proj2 (O ltac:(rewrite E; exact D) (eq_sym E)) D). }
  destruct (talk (next v a st sx sz ox oz tm)) eqn:T; [ exfalso | reflexivity ].
  assert (D : is_dlg a).
  { unfold talk, next, mput in T. cbn [v_act] in T. apply andb_prop in T as (T & _). apply andb_prop in T as (T & _).
    apply orb_prop in T as [T | T]; [ left | right; apply andb_prop in T as (T & _) ]; apply Z.eqb_eq in T; exact T. }
  pose proof (quiet_start B TB D) as E. specialize (O ltac:(rewrite E; exact D) (eq_sym E)). destruct O. congruence.
Qed.
End QUIET.
