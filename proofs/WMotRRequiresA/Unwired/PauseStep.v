(* ======================================================================= *)
(* PauseStep.v -- HeightFrame's step with the real pause code in it, so that *)
(* a run goes on after an unpause.  To merge into HeightFrame.v.             *)
(* The Section hypotheses are HeightFrame's own facts under their names      *)
(* there, and PauseKeep / PauseTail.  OPEN is one: Hobj_mode.                *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require level_update.
From SM64.Proofs Require Import RealFrameLinked AGates NoAImpliesNoFlyLinked.
From SM64.Proofs Require ReachableRun.
From SM64.Proofs.WMotRRequiresA Require Import HeightFrame.
From SM64.Proofs.WMotRRequiresA Require PollFlank RenderFlank RenderKeep PlatformKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require PauseCall PauseKeep.
Import ListNotations.
Local Open Scope Z_scope.

Section PauseStep.
  Variable lp : Clight.program.
  Variable bm : block.
  Variables MWF Phi OW Lb Ls Le : mem -> Prop.
  Notation mem_ok := (mem_ok_lp bm MWF).
  Notation fb_ok := (fb_ok lp bm MWF Phi OW Lb).
  Notation at_cut := (at_cut bm MWF Phi OW).
  Notation pause_w := (PauseCall.pause_w lp).
  Notation mode_is := (PauseCall.mode_is lp).

  (* ---- 1. the step ---- *)
  (* drawing also leaves sCurrPlayMode and sWarpDest *)
  Definition rest2_spec (m m' : mem) : Prop := seg_rest_spec lp bm MWF Phi OW m m' /\ PauseKeep.rest_mode lp m m'.
  Definition draw_spec (m m' : mem) : Prop :=
    exists m5 m6, rest2_spec m m5 /\ seg_render_spec lp bm m5 m6 /\ rest2_spec m6 m'.
  Definition play_step2 (i m m' : mem) : Prop :=
    exists m0 ma m3 m4, seg_input_spec lp m i m0 /\ seg_level_pre_spec lp m0 ma /\ seg_objects_spec lp ma m3
      /\ seg_level_post_spec lp m3 m4 /\ draw_spec m4 m' /\ in_wmotr lp m'.
  (* poll; the real play_mode_paused; draw.  A frame that leaves the course (mode CHANGE_LEVEL) ends the visit. *)
  Definition paused_step (i m m' : mem) : Prop :=
    exists m0 m1, seg_input_spec lp m i m0 /\ PauseCall.pause_call lp m0 m1 /\ (mode_is 2 m1 \/ mode_is 0 m1)
      /\ draw_spec m1 m' /\ in_wmotr lp m'.
  Definition frame_step2 (i m m' : mem) : Prop := play_step2 i m m' \/ paused_step i m m'.

  (* ---- 2. what HeightFrame has ---- *)
  Hypothesis Hinput : forall i m m0, PollFlank.pif_a_real (lp_ge lp) i = false -> fb_ok m -> seg_input_spec lp m i m0 ->
    fb_ok m0 /\ a_down_real bm m0 = false.
  Hypothesis Hpre_ok : forall m0 ma, fb_ok m0 -> a_down_real bm m0 = false -> seg_level_pre_spec lp m0 ma ->
    (mem_ok ma /\ Phi ma /\ PlatformKeep.plat_still lp ma /\ OW ma /\ Ls ma) /\ a_down_real bm ma = false.
  Hypothesis Hobj_ok : forall ma m3, mem_ok ma /\ Phi ma /\ PlatformKeep.plat_still lp ma /\ OW ma /\ Ls ma ->
    a_down_real bm ma = false -> seg_objects_spec lp ma m3 -> mem_ok m3 /\ Phi m3 /\ PlatformKeep.plat_still lp m3 /\ OW m3 /\ Le m3.
  Hypothesis Hpost_cut : forall m3 m4, at_cut m3 -> Le m3 -> seg_level_post_spec lp m3 m4 -> at_cut m4 /\ Lb m4.
  Hypothesis Hrender_cut : forall m m', at_cut m -> Lb m -> seg_render_spec lp bm m m' -> at_cut m' /\ Lb m'.
  Hypothesis Hh_rest : forall m m', at_cut m -> Lb m -> seg_rest_spec lp bm MWF Phi OW m m' -> Lb m'.
  (* ---- 3. the pause (PauseKeep.poll_pause, pause_keeps, draw_pause; PauseTail.post_pause) ---- *)
  Hypothesis Hpoll_pause : forall i m m0, PollFlank.pif_a_real (lp_ge lp) i = false -> fb_ok m -> seg_input_spec lp m i m0 ->
    pause_w m -> pause_w m0.
  Hypothesis Hpause : forall m m', PauseCall.pause_call lp m m' -> fb_ok m -> pause_w m ->
    mode_is 4 m' \/ (fb_ok m' /\ pause_w m' /\ (mode_is 2 m' \/ mode_is 0 m')).
  Hypothesis Hdraw_pause : forall m m', at_cut m -> seg_render_spec lp bm m m' -> pause_w m -> pause_w m'.
  Hypothesis Hpost_pause : forall m m', seg_level_post_spec lp m m' -> at_cut m -> mode_is 0 m -> pause_w m'.
  (* the timer statement writes gHudDisplay only *)
  Hypothesis Hpre_mode : forall m m', at_cut m -> seg_level_pre_spec lp m m' -> mode_is 0 m'.
  (* OPEN: area_update_objects leaves sCurrPlayMode *)
  Hypothesis Hobj_mode : forall m m', at_cut m -> seg_objects_spec lp m m' -> mode_is 0 m -> mode_is 0 m'.

  Lemma mode_24 : forall m, (exists b, Genv.find_symbol (lp_ge lp) level_update._sCurrPlayMode = Some b) ->
    mode_is 4 m -> ~ (mode_is 2 m \/ mode_is 0 m).
  Proof.
    intros m (b & S) M [N | N]; specialize (M b S); specialize (N b S); rewrite M in N; vm_compute in N; discriminate N.
  Qed.
  Hypothesis Hmode_sym : exists b, Genv.find_symbol (lp_ge lp) level_update._sCurrPlayMode = Some b.

  Lemma rest2_ok : forall m m', rest2_spec m m' -> at_cut m -> Lb m -> pause_w m -> fb_ok m' /\ pause_w m'.
  Proof.
    intros m m' (R & K) (Ok & Ph & O) L P. pose proof R as (_ & _ & _ & (_ & Rp) & Rs & Ro & _).
    split; [ | exact (PauseKeep.rest_pause lp m m' K P) ].
    exact (conj (rest_ok lp bm MWF Phi OW m m' R Ok) (conj (Rp Ph) (conj Rs (conj (Ro O) (Hh_rest m m' (conj Ok (conj Ph O)) L R))))).
  Qed.
  Lemma fb_cut : forall m, fb_ok m -> at_cut m /\ Lb m.
  Proof. intros m (A & B & _ & C & D). exact (conj (conj A (conj B C)) D). Qed.
  Lemma draw_ok : forall m m', draw_spec m m' -> at_cut m -> Lb m -> pause_w m -> fb_ok m' /\ pause_w m'.
  Proof.
    intros m m' (m5 & m6 & R1 & Rn & R2) C L P. destruct (rest2_ok m m5 R1 C L P) as (F5 & P5).
    destruct (fb_cut m5 F5) as (C5 & L5). destruct (Hrender_cut m5 m6 C5 L5 Rn) as (C6 & L6).
    exact (rest2_ok m6 m' R2 C6 L6 (Hdraw_pause m5 m6 C5 Rn P5)).
  Qed.

  Theorem frame_step2_ok : forall i m m', PollFlank.pif_a_real (lp_ge lp) i = false ->
    fb_ok m /\ pause_w m -> frame_step2 i m m' -> fb_ok m' /\ pause_w m'.
  Proof.
    intros i m m' HA (F & P) [(m0 & ma & m3 & m4 & I & Pr & Ob & Po & D & _) | (m0 & m1 & I & C & M & D & _)];
      destruct (Hinput i m m0 HA F I) as (F0 & A0).
    - destruct (Hpre_ok m0 ma F0 A0 Pr) as (Fa & Aa). destruct (Hobj_ok ma m3 Fa Aa Ob) as (K3 & H3 & _ & O3 & L3).
      pose proof Fa as (Ka & Ha & _ & Oa & _).
      pose proof (Hobj_mode ma m3 (conj Ka (conj Ha Oa)) Ob (Hpre_mode m0 ma (proj1 (fb_cut m0 F0)) Pr)) as M3.
      destruct (Hpost_cut m3 m4 (conj K3 (conj H3 O3)) L3 Po) as (C4 & L4).
      exact (draw_ok m4 m' D C4 L4 (Hpost_pause m3 m4 Po (conj K3 (conj H3 O3)) M3)).
    - destruct (Hpause m0 m1 C F0 (Hpoll_pause i m m0 HA F I P)) as [E | (F1 & P1 & _)].
      + destruct (mode_24 m1 Hmode_sym E M).
      + destruct (fb_cut m1 F1) as (C1 & L1). exact (draw_ok m1 m' D C1 L1 P1).
  Qed.
End PauseStep.
