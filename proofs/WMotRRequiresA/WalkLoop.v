(* WalkLoop.v -- bhv_1up_walking_loop over any W kept by the slot's stores and by five callees (object_step, spawn_object of the sparkle,
   play_sound, bhv_1up_interact, set_object_visibility); its other three callees are run here. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require MoveStep BuddyCalls CoinRun LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module AX := SM64.Generated.audio_external.
Local Notation F32 := (Binary.is_finite 24 128).
Lemma bop_add_i : forall ge m v w (K : val -> Prop), (forall i, K (Vint i)) -> bop ge m Oadd tint tint v w K.
Proof.
  intros ge m v w K H. destruct v, w; try (intros x E; cbn in E; discriminate E). exact (H _).
Qed.
Lemma bop_or_i : forall ge m v w (K : val -> Prop), (forall i, K (Vint i)) -> bop ge m Oor tuint tint v w K.
Proof.
  intros ge m v w K H. destruct v, w; intros x E; cbn in E; try discriminate E; injection E as <-; exact (H _).
Qed.
Lemma c30 : fb 30 (Float32.of_bits (Int.repr 1106247680)).
Proof. assert (E : Float32.of_bits (Int.repr 1106247680) = Float32.of_int (Int.repr 30)) by (apply SpawnStay.bits_inj; vm_compute; reflexivity). rewrite E. exact (int_fb 30 ltac:(lia)). Qed.
Lemma c2 : fb 2 (Float32.of_bits (Int.repr 1073741824)).
Proof. assert (E : Float32.of_bits (Int.repr 1073741824) = Float32.of_int (Int.repr 2)) by (apply SpawnStay.bits_inj; vm_compute; reflexivity). rewrite E. exact (int_fb 2 ltac:(lia)). Qed.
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
Hypothesis Fvis : is_fn ge OB._set_object_visibility OB.f_set_object_visibility.
Hypothesis Fair : is_fn ge OB._one_up_loop_in_air OB.f_one_up_loop_in_air.
Hypothesis Ftan : is_fn ge OB._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Ffli : is_fn ge OB._obj_flicker_and_disappear OB.f_obj_flicker_and_disappear.
Hypothesis Rstep : forall m t m' vr, W m -> evf m (Internal OB.f_object_step) [] t m' vr -> W m'.
Hypothesis Rspw : forall m b t m' vr, W m -> Genv.find_symbol ge OB._bhvSparkleSpawn = Some b ->
  evf m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint (Int.repr 0); Vptr b Ptrofs.zero] t m' vr -> W m'.
Hypothesis Rsnd : forall m i b t m' vr, W m -> Genv.find_symbol ge OB._gGlobalSoundSource = Some b -> evf m (Internal AX.f_play_sound) [Vint i; Vptr b Ptrofs.zero] t m' vr -> W m'.
Hypothesis Rint : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_1up_interact) [] t m' vr -> W m'.
Hypothesis Rvis : forall m d t m' vr, W m -> evf m (Internal OB.f_set_object_visibility) [Vptr pool (Ptrofs.repr oo); d] t m' vr -> W m'.
Ltac sq := repeat (apply wp_seq; evs).
Ltac cu H := let Lc := fresh "Lc" in pose proof (Wcu _ H) as Lc; sq; stp; vk; gl; evs; ldk; evs; clear Lc; sq.
Ltac put := stp; cpos; ofsg; stm.
Ltac val1 := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-; evs.
Ltac at_ a S := match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.
(* forget the temps *)
Ltac wk := apply (wp_weak _ _ _ _ _ [] _ (CoinRun.lsub_nil _)).

Notation NW := (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ W m1).
Theorem tan_run : forall m t m' vr, W m -> evf m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> W m'.
Proof using All.
  intros m t0 m' vr H0 H. fstart OH.f_cur_obj_become_tangible.
  assert (Hco' : Genv.find_symbol ge OH._gCurrentObject = Some bco) by exact Hco.
  cu H0. put. intros m1 S. at_ 156 S. unfold Post. evs. exact (Wi _ _ _ _ H0 (or_introl eq_refl) S).
Qed.
Theorem fli_run : forall m d t m' vr, W m -> evf m (Internal OB.f_obj_flicker_and_disappear) [Vptr pool (Ptrofs.repr oo); d] t m' vr -> W m'.
Proof using All.
  intros m d t m' vr HJ H. fstart OB.f_obj_flicker_and_disappear.
  Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
  ua.
  all: try (unfold Post; evs; anyv; exact HJ).
  - intros m1 S. ofs S. at_ 2 S. pose proof (Wh _ _ _ _ HJ (or_introl eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
  - intros m1 S. ofs S. at_ 2 S. pose proof (Wh _ _ _ _ HJ (or_introl eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
  - intros m1 S. ofs S. at_ 116 S. pose proof (Wh _ _ _ _ HJ (or_intror eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
Qed.
Theorem air_run : forall m t m' vr, W m -> evf m (Internal OB.f_one_up_loop_in_air) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_one_up_loop_in_air.
  cu H0. sany. apply BuddyCalls.wp_if_any; evs.
  - cu H0. put. val1. intros m1 S. at_ 176 S. apply Wf in S; [ | exact H0 | cbn [In]; auto | reflexivity ]. unfold Post. evs. exact S.
  - cu H0. put. val1. intros m1 S. at_ 276 S. apply Wi in S; [ | exact H0 | cbn [In]; auto ]. rename S into H1. evs.
    cu H1. cu H1. sany. sq. cu H1. sany. put. apply bop_add_i. intros i. evs. intros m2 S. at_ 196 S. apply Wi in S; [ | exact H1 | cbn [In]; auto ]. rename S into H2. evs.
    cu H2. cu H2. sany. sq. eapply sin_get; [ exact Hbs | right; eexists; reflexivity | reflexivity | ]. intros vs1 k2 E2. destruct (Wsin _ H2 _ _ E2) as (f2 & -> & B2). clear E2 k2. evs.
    put. val1. val1. val1. intros m3 S. at_ 176 S.
    apply Wf in S; [ | exact H2 | cbn [In]; auto | exact (proj1 (add_fb (1 * 30) 2 _ _ ltac:(lia) (mul_fb 1 30 _ _ ltac:(lia) B2 c30) c2)) ]. rename S into H3. evs.
    cu H3. cu H3. sany. sq. eapply sin_get; [ exact Hbs | left; reflexivity | reflexivity | ]. intros vs2 k3 E3. destruct (Wsin _ H3 _ _ E3) as (f3 & -> & B3). clear E3 k3. evs.
    put. val1. val1. val1. intros m4 S. at_ 184 S. unfold Post. evs.
    exact (Wf _ _ _ _ H3 (or_intror (or_introl eq_refl)) (proj1 (mul_fb 1 30 _ _ ltac:(lia) (neg_fb _ _ B3) c30)) S).
Qed.
Theorem loop_run : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_1up_walking_loop) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_bhv_1up_walking_loop.
  stp. stp. callee Fstep m1 EV. pose proof (Rstep _ _ _ _ H0 EV) as H1. clear EV H0. evs.
  refine (wp_mid _ _ _ _ NW _ _ _ _ _).
  2: { intros o L1 m2 (-> & H2). wk. cu H2. stp. callee Fvis m3 EV. unfold Post. evs. exact (Rvis _ _ _ _ _ H2 EV). }
  cu H1. sany. apply wp_switch; [ exact Hcenv | ]; evs. intros n _.
  unfold select_switch. cbn [select_switch_case select_switch_default].
  destruct (zeq 0 n); [ | destruct (zeq 1 n); [ | destruct (zeq 2 n) ] ]; cbn [seq_of_labeled_statement].
  - stp. refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H1. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H1) ].
      cu H1. stp. intros b Sb. evs. val1. callee Fspw m2 EV. evs. exact (conj eq_refl (Rspw _ _ _ _ _ H1 Sb EV)). }
    intros o L1 m2 (-> & H2). wk. refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H2. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H2) ].
      stp. do 2 (intros ? _). apply bop_any; intros ?. intros ? _. do 2 (apply bop_any; intros ?). apply bop_or_i. intros cb. evs.
      intros v' Ec. assert (v' = Vint cb) as -> by (cbn in Ec; injection Ec as <-; reflexivity). clear Ec. evs. intros bg Sg. evs.
      val1. callee Fsnd m3 EV. exact (conj eq_refl (Rsnd _ _ _ _ _ _ H2 Sg EV)). }
    intros o3 L3 m3 (-> & H3). wk. stp. stp. callee Fair m4 EV. pose proof (air_run _ _ _ _ H3 EV) as H4. clear EV. evs.
    refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H4. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H4) ].
      sq. stp. callee Ftan m5 EV. pose proof (tan_run _ _ _ _ H4 EV) as H5. clear EV. evs.
      cu H5. put. intros m6 S. at_ 332 S. apply Wi in S; [ | exact H5 | cbn [In]; auto ]. rename S into H6. evs.
      cu H6. put. val1. intros m7 S. at_ 184 S. apply Wf in S; [ | exact H6 | cbn [In]; auto | reflexivity ]. exact (conj eq_refl S). }
    intros o5 L5 m5 (-> & H5). wk. stp. cbn [outcome_switch]. exact (conj eq_refl H5).
  - stp. refine (wp_mid _ _ _ _ NW _ _ _ _ _).
    { cu H1. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; exact (conj eq_refl H1) ].
      cu H1. put. intros m2 S. at_ 332 S. apply Wi in S; [ | exact H1 | cbn [In]; auto ]. exact (conj eq_refl S). }
    intros o L1 m2 (-> & H2). wk. stp. stp. callee Fint m3 EV. evs. stp. cbn [outcome_switch]. exact (conj eq_refl (Rint _ _ _ _ H2 EV)).
  - stp. stp. cu H1. stp. callee Ffli m2 EV. pose proof (fli_run _ _ _ _ _ H1 EV) as H2. clear EV. evs.
    stp. stp. callee Fint m3 EV. evs. stp. cbn [outcome_switch]. exact (conj eq_refl (Rint _ _ _ _ H2 EV)).
  - stp. cbn [outcome_switch]. exact (conj eq_refl H1).
Qed.
End RUN.
