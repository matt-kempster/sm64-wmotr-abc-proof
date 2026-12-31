(* PoleLoop.v -- bhv_1up_hidden_in_pole_loop over any W kept by the slot's stores and by its callees; pole_1up_move_towards_mario is run here.
   Its two speeds are 30 times a table value, so they are finite whatever Mario's and the 1-Up's positions are. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require WalkLoop MoveStep BuddyCalls CoinRun LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module AX := SM64.Generated.audio_external.
Local Notation F32 := (Binary.is_finite 24 128).
Notation cs ge id va m v m' := (calls ge id va m v m').
Lemma cst_ret : forall m v, cst m v tshort tshort (fun w => exists i, w = Vint i).
Proof. intros m v. destruct v; try (intros w H; discriminate H). cbn. eexists. reflexivity. Qed.
(* approach_s16_symmetric returns a number *)
Lemma apr_ret : forall ge (Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) m va t m' v,
  eval_funcall function_entry2 ge m (Internal OH.f_approach_s16_symmetric) va t m' v -> exists i, v = Vint i.
Proof.
  intros ge Hcenv m va t m' v H. pose proof (BuddyCalls.arity _ _ _ _ _ _ _ H) as Ar. destruct va as [| v1 [| v2 [| v3 [| v4 va]]]]; try discriminate Ar. clear Ar.
  fstart OH.f_approach_s16_symmetric.
  repeat first [ apply cst_ret | lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
Qed.
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco bs : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hbs : Genv.find_symbol ge mario._gSineTable = Some bs.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Variable W : mem -> Prop.
Hypothesis Wcu : forall m, W m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Hypothesis Wsin : forall m, W m -> forall z v, Mem.load Mfloat32 m bs z = Some v -> exists f, v = Vsingle f /\ fb 1 f.
Hypothesis Wi : forall m a i m', W m -> In a [156; 196; 276; 332] -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m' -> W m'.
Hypothesis Wf : forall m a f m', W m -> In a [176; 184; 228; 368; 372] -> F32 f = true -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> W m'.
(* the node's flags and activeFlags *)
Hypothesis Wh : forall m a v m', W m -> a = 2 \/ a = 116 -> Mem.store Mint16signed m pool (oo + a) v = Some m' -> W m'.
Hypothesis Fstep : is_fn ge OB._object_step OB.f_object_step.
Hypothesis Fspw : is_fn ge OB._spawn_object OH.f_spawn_object.
Hypothesis Fsnd : is_fn ge OB._play_sound AX.f_play_sound.
Hypothesis Fint : is_fn ge OB._bhv_1up_interact OB.f_bhv_1up_interact.
Hypothesis Fair : is_fn ge OB._one_up_loop_in_air OB.f_one_up_loop_in_air.
Hypothesis Ftan : is_fn ge OB._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Rstep : forall m t m' vr, W m -> evf m (Internal OB.f_object_step) [] t m' vr -> W m'.
Hypothesis Rspw : forall m b t m' vr, W m -> Genv.find_symbol ge OB._bhvSparkleSpawn = Some b ->
  evf m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint (Int.repr 0); Vptr b Ptrofs.zero] t m' vr -> W m'.
Hypothesis Rsnd : forall m i b t m' vr, W m -> Genv.find_symbol ge OB._gGlobalSoundSource = Some b -> evf m (Internal AX.f_play_sound) [Vint i; Vptr b Ptrofs.zero] t m' vr -> W m'.
Hypothesis Rint : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_1up_interact) [] t m' vr -> W m'.
Hypothesis Fpol : is_fn ge OB._pole_1up_move_towards_mario OB.f_pole_1up_move_towards_mario.
Hypothesis Fapr : is_fn ge OB._approach_s16_symmetric OH.f_approach_s16_symmetric.
Hypothesis Ftrn : is_fn ge OB._obj_turn_toward_object OH.f_obj_turn_toward_object.
Hypothesis Rair : forall m t m' vr, W m -> evf m (Internal OB.f_one_up_loop_in_air) [] t m' vr -> W m'.
Hypothesis Rtan : forall m t m' vr, W m -> evf m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> W m'.
(* four callees that write nothing, but for the turn's own cell *)
Hypothesis Rsqr : forall va m v m', calls ge OB._sqrtf va m v m' -> m' = m.
Hypothesis Rata : forall va m v m', calls ge OB._atan2s va m v m' -> m' = m.
Hypothesis Rapr : forall va m v m', calls ge OB._approach_s16_symmetric va m v m' -> m' = m.
Hypothesis Rtrn : forall m w x t m' vr, W m -> evf m (Internal OH.f_obj_turn_toward_object) [Vptr pool (Ptrofs.repr oo); w; Vint (Int.repr 16); x] t m' vr -> W m'.
Ltac sq := repeat (apply wp_seq; evs).
Ltac cu H := let Lc := fresh "Lc" in pose proof (Wcu _ H) as Lc; sq; stp; vk; gl; evs; ldk; evs; clear Lc; sq.
Ltac put := stp; cpos; ofsg; stm.
Ltac val1 := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-; evs.
Ltac at_ a S := match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.
(* forget the temps *)
Ltac wk := apply (wp_weak _ _ _ _ _ [] _ (CoinRun.lsub_nil _)).

Notation NW := (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ W m1).

Theorem pol_run : forall m t m' vr, W m -> evf m (Internal OB.f_pole_1up_move_towards_mario) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_pole_1up_move_towards_mario.
  Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
  ua. intros r1 m1 C. apply Rsqr in C. subst m1. ua. intros r2 m1 C. apply Rata in C. subst m1. evs. sany. sq.
  cu H0. stp. intros bg Sg v21 _. evs. stp. apply cst_any; intros w1. evs. callee Ftrn m1 EV. change (Int.sign_ext 16 (Int.repr 16)) with (Int.repr 16) in EV. pose proof (Rtrn _ _ _ _ _ _ H0 EV) as H1. clear EV H0. evs.
  wk. sq. cu H1. sany. stp. apply cst_any; intros w2. evs. intros w3. apply cst_any; intros w4. evs. intros r3 m2 C. pose proof (Rapr _ _ _ _ C) as E. subst m2. destruct C as (bf & fd & t1 & S1 & S2 & EV). rewrite (Fapr _ _ S1 S2) in EV.
  pose proof (apr_ret ge Hcenv _ _ _ _ _ EV) as Rs. clear EV S1 S2 bf fd t1. evs.
  cu H1. put. destruct Rs as (i3 & ->). evs. intros m2 S. at_ 196 S. apply Wi in S; [ | exact H1 | cbn [In]; auto ]. rename S into H2. evs.
  wk. sq. cu H2. cu H2. sany. sq. eapply sin_get; [ exact Hbs | left; reflexivity | reflexivity | ]. intros vs1 k2 E2. destruct (Wsin _ H2 _ _ E2) as (f2 & -> & B2). clear E2 k2. evs.
  put. val1. val1. intros m3 S. at_ 176 S. apply Wf in S; [ | exact H2 | cbn [In]; auto | exact (proj1 (mul_fb 1 30 _ _ ltac:(lia) B2 WalkLoop.c30)) ]. rename S into H3. evs.
  cu H3. cu H3. sany. sq. eapply sin_get; [ exact Hbs | right; eexists; reflexivity | reflexivity | ]. intros vs2 k3 E3. destruct (Wsin _ H3 _ _ E3) as (f3 & -> & B3). clear E3 k3. evs.
  put. val1. val1. intros m4 S. at_ 184 S. apply Wf in S; [ | exact H3 | cbn [In]; auto | exact (proj1 (mul_fb 1 30 _ _ ltac:(lia) B3 WalkLoop.c30)) ]. rename S into H4. evs.
  stp. callee Fint m5 EV. unfold Post. evs. exact (Rint _ _ _ _ H4 EV).
Qed.
Theorem loop_run : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_1up_hidden_in_pole_loop) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_bhv_1up_hidden_in_pole_loop.
  cu H0. sany. apply wp_switch; [ exact Hcenv | ]; evs. intros n _.
  unfold select_switch. cbn [select_switch_case select_switch_default].
  destruct (zeq 0 n); [ | destruct (zeq 1 n); [ | destruct (zeq 3 n) ] ]; cbn [seq_of_labeled_statement].
  - wk. sq. cu H0. cu H0. sany. put. anyv. intros m1 S. at_ 2 S. apply Wh in S; [ | exact H0 | left; reflexivity ]. rename S into H1. evs.
    refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H1. sany. cu H1. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H1) ].
      wk. sq. cu H1. put. val1. intros m2 S. at_ 176 S. apply Wf in S; [ | exact H1 | cbn [In]; auto | reflexivity ]. rename S into H2. evs.
      cu H2. put. intros m3 S. at_ 332 S. apply Wi in S; [ | exact H2 | cbn [In]; auto ]. rename S into H3. evs.
      cu H3. cu H3. sany. put. anyv. intros m4 S. at_ 2 S. apply Wh in S; [ | exact H3 | left; reflexivity ]. rename S into H4. evs.
      stp. do 2 (intros ? _). apply bop_any; intros ?. intros ? _. do 2 (apply bop_any; intros ?). apply WalkLoop.bop_or_i. intros cb. evs.
      intros v' Ec. assert (v' = Vint cb) as -> by (cbn in Ec; injection Ec as <-; reflexivity). clear Ec. evs. intros bg Sg. evs.
      val1. callee Fsnd m5 EV. exact (conj eq_refl (Rsnd _ _ _ _ _ _ H4 Sg EV)). }
    intros o L1 m2 (-> & H2). wk. stp. cbn [outcome_switch]. unfold Post. evs. exact H2.
  - wk. stp. stp. stp. callee Fpol m1 EV. pose proof (pol_run _ _ _ _ H0 EV) as H1. clear EV H0. evs.
    stp. stp. stp. callee Fstep m2 EV. pose proof (Rstep _ _ _ _ H1 EV) as H2. clear EV. evs. sany. stp. cbn [outcome_switch]. unfold Post. evs. exact H2.
  - wk. stp. stp. stp. stp. callee Fstep m1 EV. pose proof (Rstep _ _ _ _ H0 EV) as H1. clear EV H0. evs. sany.
    refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H1. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H1) ].
      cu H1. stp. intros b Sb. evs. val1. callee Fspw m2 EV. evs. exact (conj eq_refl (Rspw _ _ _ _ _ H1 Sb EV)). }
    intros o L1 m2 (-> & H2). wk. stp. stp. callee Fair m4 EV. pose proof (Rair _ _ _ _ H2 EV) as H4. clear EV. evs.
    refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H4. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H4) ].
      sq. stp. callee Ftan m5 EV. pose proof (Rtan _ _ _ _ H4 EV) as H5. clear EV. evs.
      cu H5. put. intros m6 S. at_ 332 S. apply Wi in S; [ | exact H5 | cbn [In]; auto ]. rename S into H6. evs.
      cu H6. put. val1. intros m7 S. at_ 184 S. apply Wf in S; [ | exact H6 | cbn [In]; auto | reflexivity ]. exact (conj eq_refl S). }
    intros o5 L5 m5 (-> & H5). wk. stp. cbn [outcome_switch]. unfold Post. evs. exact H5.
  - stp. cbn [outcome_switch]. unfold Post. evs. exact H0.
Qed.
End RUN.
