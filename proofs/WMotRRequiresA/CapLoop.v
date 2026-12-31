(* CapLoop.v -- bhv_wing_cap_init and bhv_wing_vanish_cap_loop over any W kept by the slot's stores, by object_step and by cap_set_hitbox. *)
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
Lemma bop_shl_i : forall ge m v w (K : val -> Prop), (forall i, K (Vint i)) -> bop ge m Oshl tint tint v w K.
Proof. intros ge m v w K H. destruct v, w; try (intros x E; cbn in E; discriminate E). cbn. intros x E. destruct (Int.ltu _ _); [ injection E as <-; exact (H _) | discriminate E ]. Qed.
Lemma cst_fi : forall m v (K : val -> Prop), (forall i, K (Vint i)) -> cst m v tfloat tint K.
Proof. intros m v K H. destruct v; try (intros w E; discriminate E). intros w E.
  change (match Float32.to_int f with Some n => Some (Vint n) | None => None end = Some w) in E. destruct (Float32.to_int f); [ injection E as <-; exact (H _) | discriminate E ]. Qed.
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Variable W : mem -> Prop.
Hypothesis Wcu : forall m, W m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Definition icell (a : Z) : bool := existsb (Z.eqb a) [156; 196; 200; 208; 212; 244; 248; 276; 308; 332; 380].
Definition fcell (a : Z) : bool := existsb (Z.eqb a) [48; 184; 220; 368; 372].
Hypothesis Wi : forall m a i m', W m -> icell a = true -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m' -> W m'.
Hypothesis Wa : forall m a v m', W m -> fcell a = true -> Mem.store Mfloat32 m pool (oo + a) v = Some m' -> W m'.
Hypothesis Wf : forall m a f m', W m -> a = 176 \/ a = 228 -> F32 f = true -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> W m'.
(* the node's flags and activeFlags *)
Hypothesis Wh : forall m a v m', W m -> a = 2 \/ a = 116 -> Mem.store Mint16signed m pool (oo + a) v = Some m' -> W m'.
Hypothesis Fstep : is_fn ge OB._object_step OB.f_object_step.
Hypothesis Ftan : is_fn ge OB._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Ffli : is_fn ge OB._obj_flicker_and_disappear OB.f_obj_flicker_and_disappear.
Hypothesis Fqs : is_fn ge OB._cap_check_quicksand OB.f_cap_check_quicksand.
Hypothesis Fsk : is_fn ge OB._cap_sink_quicksand OB.f_cap_sink_quicksand.
Hypothesis Fsc : is_fn ge OB._cap_scale_vertically OB.f_cap_scale_vertically.
Hypothesis Fact : is_fn ge OB._wing_vanish_cap_act_0 OB.f_wing_vanish_cap_act_0.
Hypothesis Fdes : is_fn ge OB._cap_despawn OB.f_cap_despawn.
Hypothesis Fset : is_fn ge OB._cap_set_hitbox OB.f_cap_set_hitbox.
Hypothesis Rstep : forall m t m' vr, W m -> evf m (Internal OB.f_object_step) [] t m' vr -> W m'.
Hypothesis Rtan : forall m t m' vr, W m -> evf m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> W m'.
Hypothesis Rfli : forall m d t m' vr, W m -> evf m (Internal OB.f_obj_flicker_and_disappear) [Vptr pool (Ptrofs.repr oo); d] t m' vr -> W m'.
Hypothesis Rset : forall m t m' vr, W m -> evf m (Internal OB.f_cap_set_hitbox) [] t m' vr -> W m'.
Ltac sq := repeat (apply wp_seq; evs).
Ltac cu H := let Lc := fresh "Lc" in pose proof (Wcu _ H) as Lc; sq; stp; vk; gl; evs; ldk; evs; clear Lc; sq.
Ltac put := stp; cpos; ofsg; stm.
Ltac val1 := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-; evs.
(* forget the temps *)
Ltac wk := apply (wp_weak _ _ _ _ _ [] _ (CoinRun.lsub_nil _)).

Notation NW := (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ W m1).


Ltac un1 := lazymatch goal with
  | |- forall v, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _; evs
  | |- forall v, sem_cast (Vsingle _) _ (Tfloat _ _) _ = Some v -> _ => val1
  | |- forall v, sem_cast _ _ _ _ = Some v -> _ => intros ? _; evs
  | |- forall v, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _; evs end.
(* store S into the slot: W afterwards *)
Ltac wst H S := let m := type of H in lazymatch type of S with Mem.store ?ch _ _ ?z ?v = _ =>
  let go a := (replace z with (oo + a) in S by lia) in
  lazymatch ch with
  | Mint16signed => first [ go 2; apply Wh in S; [ | exact H | left; reflexivity ] | go 116; apply Wh in S; [ | exact H | right; reflexivity ] ]
  | Mfloat32 => first [ go 176; apply Wf in S; [ | exact H | left; reflexivity | reflexivity ] | go 228; apply Wf in S; [ | exact H | right; reflexivity | reflexivity ]
      | go 48; apply Wa in S; [ | exact H | reflexivity ] | go 184; apply Wa in S; [ | exact H | reflexivity ] | go 220; apply Wa in S; [ | exact H | reflexivity ]
      | go 368; apply Wa in S; [ | exact H | reflexivity ] | go 372; apply Wa in S; [ | exact H | reflexivity ] ]
  | Mint32 => first [ go 200; apply Wi in S; [ | exact H | reflexivity ] | go 208; apply Wi in S; [ | exact H | reflexivity ] | go 212; apply Wi in S; [ | exact H | reflexivity ]
      | go 244; apply Wi in S; [ | exact H | reflexivity ] | go 248; apply Wi in S; [ | exact H | reflexivity ] | go 332; apply Wi in S; [ | exact H | reflexivity ]
      | go 380; apply Wi in S; [ | exact H | reflexivity ] ] end end.
Ltac s1 := lazymatch goal with
  | |- forall v, sem_cast (Vsingle _) _ (Tfloat _ _) _ = Some v -> _ => val1
  | |- wp _ _ (Ssequence _ _) _ _ _ => apply wp_seq; evs
  | |- wp _ _ (Sset _ (Evar OB._gCurrentObject _)) _ _ ?m => match goal with H : W m |- _ => cu H end
  | |- wp _ _ (Sset _ _) _ _ _ => sany
  | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => put
  | |- bop _ _ Oshl tint tint _ _ _ => apply bop_shl_i; intros ?; evs
  | |- bop _ _ Oadd tint tint _ _ _ => apply WalkLoop.bop_add_i; intros ?; evs
  | |- cst _ (Vsingle _) _ (Tfloat _ _) _ => val1
  | |- cst _ _ tfloat tint _ => apply cst_fi; intros ?; evs
  | |- forall m1 : mem, Mem.store _ ?m _ _ _ = Some m1 -> _ => let m1 := fresh "m" in let S := fresh "S" in intros m1 S; match goal with H : W m |- _ => wst H S end; evs
  | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros ?; evs
  | |- cst _ _ _ _ _ => apply cst_any; intros ?; evs
  | |- forall v : val, bop _ _ _ _ _ _ _ _ => intros ?
  | |- forall v : val, cst _ _ _ _ _ => intros ?
  | |- _ => first [ stp; evs | un1 ] end.
Ltac sw := apply wp_switch; [ exact Hcenv | ]; evs; intros n _; unfold select_switch; cbn [select_switch_case select_switch_default];
  repeat match goal with |- context [zeq ?a n] => destruct (zeq a n) end; cbn [seq_of_labeled_statement].
Ltac fin := cbn [outcome_switch]; match goal with q := retQ _ _ |- _ => unfold q end; evs; try assumption.
Theorem ini_run : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_wing_cap_init) [] t m' vr -> W m'.
Proof using Hcenv Hco O1 O2 Wcu Wi Wa Wf Wh. intros m t m' vr H0 H. fstart OB.f_bhv_wing_cap_init. repeat s1. all: fin. Qed.
Theorem sc_run : forall m t m' vr, W m -> evf m (Internal OB.f_cap_scale_vertically) [] t m' vr -> W m'.
Proof using All. intros m t m' vr H0 H. fstart OB.f_cap_scale_vertically. repeat s1. all: fin. Qed.
Theorem qs_run : forall m t m' vr, W m -> evf m (Internal OB.f_cap_check_quicksand) [] t m' vr -> W m'.
Proof using All. intros m t m' vr H0 H. fstart OB.f_cap_check_quicksand. repeat s1. all: try (fin; fail). sw. all: repeat s1. all: fin. Qed.
Theorem sk_run : forall m t m' vr, W m -> evf m (Internal OB.f_cap_sink_quicksand) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_cap_sink_quicksand.
  refine (wp_mid _ _ _ _ NW _ _ _ _ _).
  2: { intros o L m1 (-> & H1). wk. stp. callee Fqs m2 EV. unfold Post. evs. exact (qs_run _ _ _ _ H1 EV). }
  repeat s1. sw. all: repeat s1. all: cbn [outcome_switch]; split; [ reflexivity | assumption ].
Qed.
Theorem des_run : forall m t m' vr, W m -> evf m (Internal OB.f_cap_despawn) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_cap_despawn. cu H0. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; fin ].
  sq. cu H0. stp. callee Ffli m2 EV. fin. exact (Rfli _ _ _ _ _ H0 EV).
Qed.
Theorem act_run : forall m t m' vr, W m -> evf m (Internal OB.f_wing_vanish_cap_act_0) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_wing_vanish_cap_act_0.
  refine (wp_mid _ _ _ _ NW _ _ _ _ _). { repeat s1. all: split; [ reflexivity | assumption ]. }
  intros o L m1 (-> & H1). wk. stp. stp. stp. callee Fstep m2 EV. pose proof (Rstep _ _ _ _ H1 EV) as H2. clear EV H0 H1. evs. sany.
  refine (wp_mid _ _ _ _ NW _ _ _ _ _).
  { apply BuddyCalls.wp_if_any; evs; [ | stp; split; [ reflexivity | assumption ] ].
    stp. stp. callee Fqs m3 EV. pose proof (qs_run _ _ _ _ H2 EV) as H3. clear EV H2. evs. repeat s1. all: split; [ reflexivity | assumption ]. }
  intros o3 L3 m5 (-> & H3). wk. cu H3. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; fin ].
  stp. callee Fsc m6 EV. fin. exact (sc_run _ _ _ _ H3 EV).
Qed.
Theorem loop_run : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_wing_vanish_cap_loop) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_bhv_wing_vanish_cap_loop.
  refine (wp_mid _ _ _ _ NW _ _ _ _ _).
  { cu H0. sany. sw.
    - stp. stp. stp. callee Fact m1 EV. evs. stp. cbn [outcome_switch]. split; [ reflexivity | exact (act_run _ _ _ _ H0 EV) ].
    - stp. stp. stp. callee Fstep m1 EV. pose proof (Rstep _ _ _ _ H0 EV) as H1. clear EV H0. evs.
      stp. stp. callee Fsk m2 EV. evs. stp. cbn [outcome_switch]. split; [ reflexivity | exact (sk_run _ _ _ _ H1 EV) ]. }
  intros o L m1 (-> & H1). wk. refine (wp_mid _ _ _ _ NW _ _ _ _ _).
  { cu H1. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; split; [ reflexivity | assumption ] ].
    stp. callee Ftan m2 EV. split; [ reflexivity | exact (Rtan _ _ _ _ H1 EV) ]. }
  intros o2 L2 m2 (-> & H2). wk. stp. stp. callee Fdes m3 EV. pose proof (des_run _ _ _ _ H2 EV) as H3. clear EV. evs.
  stp. callee Fset m4 EV. fin. exact (Rset _ _ _ _ H3 EV).
Qed.
Ltac at_ a S := match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.
Theorem tan_run : forall m t m' vr, W m -> evf m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> W m'.
Proof using Hcenv Hco O1 O2 Wcu Wi.
  intros m t0 m' vr H0 H. fstart OH.f_cur_obj_become_tangible.
  assert (Hco' : Genv.find_symbol ge OH._gCurrentObject = Some bco) by exact Hco.
  cu H0. put. intros m1 S. at_ 156 S. unfold Post. evs. exact (Wi _ 156 _ _ H0 eq_refl S).
Qed.
Theorem fli_run : forall m d t m' vr, W m -> evf m (Internal OB.f_obj_flicker_and_disappear) [Vptr pool (Ptrofs.repr oo); d] t m' vr -> W m'.
Proof using Hcenv O1 O2 Wh.
  intros m d t m' vr HJ H. fstart OB.f_obj_flicker_and_disappear.
  Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
  ua.
  all: try (unfold Post; evs; anyv; exact HJ).
  - intros m1 S. ofs S. at_ 2 S. pose proof (Wh _ _ _ _ HJ (or_introl eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
  - intros m1 S. ofs S. at_ 2 S. pose proof (Wh _ _ _ _ HJ (or_introl eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
  - intros m1 S. ofs S. at_ 116 S. pose proof (Wh _ _ _ _ HJ (or_intror eq_refl) S) as J1. stp. unfold Post. evs. anyv. exact J1.
Qed.
End RUN.
