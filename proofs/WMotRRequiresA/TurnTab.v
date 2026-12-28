(* ======================================================================= *)
(* TurnTab.v -- the scripts whose WHOLE UPDATE the open row is about, and   *)
(* the native call sites that stay native rows (GOAL 2 objects).            *)
(*   turn_scripts   a native of theirs needs a fact that holds only where   *)
(*                  the object's update starts (a box and a lid at home, the *)
(*                  surface counters, the display-list pool's end: P1, P3,   *)
(*                  P4), so TurnRow.turns asks the whole update from there   *)
(*   never_scripts  no listed slot runs them (ObjLists.lists_ok), so their   *)
(*                  updates never happen: no row (P10)                       *)
(*   row_sites      what is left of NativeSweep.open_sites                   *)
(* An update that starts outside both lists never enters one (Qout_closed,   *)
(* a vm check over the whole script table), so it meets no open site but     *)
(* row_sites (native_res_of_row).                                           *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjFamily BhvStep NativeSweep.
From SM64.Generated Require behavior_data.
Import ListNotations.
Module OW := ObjWorld.

Definition turn_scripts : list ident :=
  [ OW.BOXS; OW.LIDS; behavior_data._bhv1UpWalking; behavior_data._bhvHidden1UpInPole; behavior_data._bhvWingCap; OW.TEXTS;
    behavior_data._bhvMario; OW.H1SP; OW.WSPL ].
Definition never_scripts : list ident :=
  [ behavior_data._bhvNormalCap ].
Definition tn_list : list ident := turn_scripts ++ never_scripts.
Definition tn (s : ident) : bool := existsb (Pos.eqb s) tn_list.

Definition site_out (x : NativeSweep.site) : bool := negb (tn (fst (fst x))).
Definition row_sites : list NativeSweep.site := filter site_out NativeSweep.open_sites.

Lemma tn_in : forall s, tn s = true <-> In s tn_list.
Proof.
  intros s. unfold tn. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy.
  - intros H. exists s. split; [ exact H | apply Pos.eqb_refl ].
Qed.

(* the scripts whose height obj_w pins (ObjWorld.sink_at, P14, P15) are turn
   scripts: the keeper of a walked update never meets one *)
Lemma tn_nsink : forall s, tn s = false -> ~ In s OW.sink_ids.
Proof.
  intros s N H. assert (T : tn s = true); [ | rewrite T in N; discriminate N ].
  apply tn_in. unfold tn_list. apply in_or_app. left. destruct H as [<- | [<- | [<- | [<- | [<- | []]]]]].
  - do 2 right. left. reflexivity.
  - do 4 right. left. reflexivity.
  - do 3 right. left. reflexivity.
  - do 7 right. left. reflexivity.
  - do 8 right. left. reflexivity.
Qed.

(* no command of a live script outside the two lists goes into one inside
   (generic in the lists: a Qed on the computed ones unfolds them) *)
Definition out_chk (lv : list ident) (tab : list vst) : bool :=
  forallb (fun st => negb (existsb (Pos.eqb (v_s st)) lv) || tn (v_s st)
     || match succs st with Some l => forallb (fun x => negb (tn (v_s x))) l | None => true end) tab.
Lemma out_step : forall lv tab, out_chk lv tab = true -> forall st l st', In st tab -> In (v_s st) lv -> tn (v_s st) = false ->
  succs st = Some l -> In st' l -> tn (v_s st') = false.
Proof.
  intros lv tab C st l st' Hst Hl N Hs Hin. pose proof (proj1 (forallb_forall _ _) C st Hst) as D. cbv beta in D.
  assert (T : existsb (Pos.eqb (v_s st)) lv = true) by (apply existsb_exists; exists (v_s st); split; [ exact Hl | apply Pos.eqb_refl ]).
  rewrite T, N, Hs in D. cbn [negb orb] in D.
  apply negb_true_iff. exact (proj1 (forallb_forall _ _) D st' Hin).
Qed.
Lemma out_chk_vm : out_chk OW.live_bhvs vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* THE STATES an update that starts outside the two lists goes through:
   ObjFamily's family alone is too coarse (it does not tell the walking 1-Up
   from the 1-Up) *)
Definition Qout (s0 : ident) (st : vst) : Prop := ObjFamily.Qfam s0 st /\ tn (v_s st) = false.
Lemma Qout_fam : forall s0 st, Qout s0 st -> ObjFamily.Qfam s0 st.
Proof. intros s0 st H. exact (proj1 H). Qed.
Theorem Qout_closed : forall s0 st l st', In st vm_tab -> Qout s0 st -> succs st = Some l -> In st' l -> Qout s0 st'.
Proof.
  intros s0 st l st' Hst (HQ & N) Hs Hin. split; [ exact (ObjFamily.Qfam_closed s0 st l st' Hst HQ Hs Hin) | ].
  exact (out_step OW.live_bhvs vm_tab out_chk_vm st l st' Hst (ObjFamily.Qfam_live _ _ HQ) N Hs Hin).
Qed.

Lemma res_on_weak : forall lp pool oc bcc INV (Q Q' : vst -> Prop) l, (forall st, Q' st -> Q st) ->
  BhvStep.native_res_on lp pool oc bcc INV Q l -> BhvStep.native_res_on lp pool oc bcc INV Q' l.
Proof. intros lp pool oc bcc INV Q Q' l W H m st w fid bfn fd t m1 vres Hn HI HV Hst HQ. exact (H m st w fid bfn fd t m1 vres Hn HI HV Hst (W st HQ)). Qed.

(* so the native calls of such an update are the row's and the proved ones *)
Theorem native_res_of_row : forall lp pool oc bcc INV s0,
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) row_sites ->
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) NativeSweep.done_sites ->
  BhvStep.native_res lp pool oc bcc INV (Qout s0).
Proof.
  intros lp pool oc bcc INV s0 Hr Hd.
  assert (Ho : BhvStep.native_res_on lp pool oc bcc INV (Qout s0) NativeSweep.open_sites).
  { apply (BhvStep.native_res_on_split lp pool oc bcc INV (Qout s0) NativeSweep.open_sites row_sites
             (filter (fun x => tn (fst (fst x))) NativeSweep.open_sites)); [ | exact (res_on_weak _ _ _ _ _ _ _ _ (Qout_fam s0) Hr) | ].
    - unfold row_sites. generalize NativeSweep.open_sites. intros l s i f Hn. pose proof (NativeSweep.nsite_in_ex _ _ _ _ Hn) as Hi.
      destruct (tn s) eqn:T; [ right | left ]; apply NativeSweep.nsite_in_of, filter_In;
        (split; [ exact Hi | unfold site_out; cbn [fst]; rewrite T; reflexivity ]).
    - intros m st w fid bfn fd t m1 vres Hn _ _ _ (_ & HQ). exfalso.
      pose proof (proj2 (proj1 (filter_In _ _ _) (NativeSweep.nsite_in_ex _ _ _ _ Hn))) as T. cbv beta in T. cbn [fst] in T.
      rewrite HQ in T. discriminate T. }
  apply (BhvStep.native_res_of_on lp pool oc bcc INV (Qout s0) NativeSweep.res_sites).
  { intros st w fid Hst Hw Hop Ha Hsp. apply NativeSweep.nsite_in_of. exact (NativeSweep.res_cover st w fid Hst Hw Hop Ha Hsp). }
  apply (BhvStep.native_res_on_split lp pool oc bcc INV (Qout s0) NativeSweep.res_sites NativeSweep.dead_sites
           (NativeSweep.open_sites ++ NativeSweep.done_sites));
    [ | exact (res_on_weak _ _ _ _ _ _ _ _ (Qout_fam s0) (NativeSweep.dead_keep lp pool oc bcc INV s0)) | ].
  - intros s i f H. rewrite NativeSweep.nsite_in_app.
    pose proof (proj1 (forallb_forall _ _) NativeSweep.res_split _ (NativeSweep.nsite_in_ex _ _ _ _ H)) as Hs. cbv beta iota in Hs.
    apply orb_true_iff in Hs as [Hs | Hs]; [ apply orb_true_iff in Hs as [Hs | Hs] | ].
    + left. exact Hs.
    + right. rewrite Hs. reflexivity.
    + right. rewrite Hs. apply orb_true_r.
  - apply (BhvStep.native_res_on_split lp pool oc bcc INV (Qout s0) (NativeSweep.open_sites ++ NativeSweep.done_sites)
             NativeSweep.open_sites NativeSweep.done_sites); [ | exact Ho | exact (res_on_weak _ _ _ _ _ _ _ _ (Qout_fam s0) Hd) ].
    intros s i f H. rewrite NativeSweep.nsite_in_app in H. apply orb_true_iff in H. exact H.
Qed.
