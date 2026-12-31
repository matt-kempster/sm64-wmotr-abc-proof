(* CapHit.v -- obj_set_hitbox from sCapHitbox and cap_set_hitbox, over an abstract invariant W. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require BoxAct2 WalkLoop MoveStep BuddyCalls CoinRun LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Local Notation F32 := (Binary.is_finite 24 128).
Definition np (v : val) : Prop := forall b o, v <> Vptr b o.
Lemma wp_sc : forall ge e x a f (Q : post) L m, (forall v, np v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x (Efield a f tschar)) Q L m.
Proof.
  intros ge e x a f Q L m H le t le' m' out A X. inv X. eexists. split; [ eapply agree_up; exact A | apply H ].
  match goal with K : eval_expr _ _ _ _ _ _ |- _ => inv K end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end; try discriminate.
  - match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end.
    match goal with K : Mem.loadv _ _ _ = Some _ |- _ => pose proof (Mem.load_cast _ _ _ _ _ K) as T end. intros b o ->. discriminate T.
  - match goal with K : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv K end. intros b o E. discriminate E.
Qed.
Lemma cst_np : forall m v (K : val -> Prop), np v -> (forall w, np w -> K w) -> cst m v tschar tint K.
Proof. intros m v K N H. destruct v; try (intros w E; discriminate E); [ apply H; intros b o E; discriminate E | destruct (N _ _ eq_refl) ]. Qed.
Lemma cst_ff : forall m v (K : val -> Prop), (forall f, K (Vsingle f)) -> cst m v tfloat tfloat K.
Proof. intros m v K H. destruct v; try (intros w E; discriminate E). intros w E. injection E as <-. apply H. Qed.
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco bh : block) (oo : Z) (ty : int).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hbh : Genv.find_symbol ge OB._sCapHitbox = Some bh.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Variable W : mem -> Prop.
Hypothesis Wcu : forall m, W m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Hypothesis Wty : forall m, W m -> Mem.load Mint32 m bh 0 = Some (Vint ty).
Hypothesis Wfl : forall m, W m -> exists f, Mem.load Mint32 m pool (oo + 140) = Some (Vint f).
Hypothesis Wor : forall m f m', W m -> Mem.load Mint32 m pool (oo + 140) = Some (Vint f) ->
  Mem.store Mint32 m pool (oo + 140) (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))) = Some m' -> W m'.
Hypothesis Wst : forall m m', W m -> Mem.store Mint32 m pool (oo + 304) (Vint ty) = Some m' -> W m'.
Hypothesis Wn : forall m a v m', W m -> a = 384 \/ a = 388 \/ a = 408 -> np v -> Mem.store Mint32 m pool (oo + a) v = Some m' -> W m'.
Hypothesis Wh : forall m a f m', W m -> a = 504 \/ a = 508 \/ a = 512 \/ a = 516 \/ a = 520 -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> W m'.
Hypothesis Wac : forall m v m', W m -> Mem.store Mint16signed m pool (oo + 116) v = Some m' -> W m'.
Hypothesis Wis : forall m i m', W m -> Mem.store Mint32 m pool (oo + 308) (Vint i) = Some m' -> W m'.
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fhit : is_fn ge OB._obj_set_hitbox OH.f_obj_set_hitbox.
Hypothesis Rtan : forall m t m' vr, W m -> evf m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> W m'.
Notation NW := (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ W m1).
Ltac at_ a S := match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.
Ltac now_ := match goal with H : W _ |- _ => exact H end.
Ltac adr := stp; cpos; ofsg; stm.
Notation TL := [(OH._obj, Vptr pool (Ptrofs.repr oo)); (OH._hitbox, Vptr bh Ptrofs.zero)].
Ltac flt a H :=
  apply wp_seq; evs; sany; apply wp_seq; evs; sany; adr;
  apply bop_any; intros ?; apply cst_ff; intros ?; evs; let m1 := fresh "m" in let S := fresh "S" in intros m1 S; at_ a S; eapply (Wh _ a) in S; [ | exact H | lia ].
Theorem hit_run : forall m t m' vr, W m -> evf m (Internal OH.f_obj_set_hitbox) [Vptr pool (Ptrofs.repr oo); Vptr bh Ptrofs.zero] t m' vr -> W m'.
Proof using Hcenv Hcoh Ftan Rtan Wty Wfl Wor Wst Wn Wh O1 O2.
  intros m t m' vr H0 H. fstart OH.f_obj_set_hitbox.
  refine (wp_mid _ _ _ _ (fun o L m1 => o = Out_normal /\ lsub TL L /\ W m1) _ _ _ _ _).
  { destruct (Wfl _ H0) as (f & Lf). stp. stp. cpos. ldk. evs. apply BuddyCalls.wp_if_any; evs; [ | stp; split; [ reflexivity | split; [ known | exact H0 ] ] ].
    stp. stp. stp. cpos. ldk. evs. adr. repeat (BoxAct2.orr; evs). intros m1 S. at_ 140 S. pose proof (Wor _ _ _ H0 Lf S) as H1. clear S Lf H0.
    stp. stp. eapply (BoxAct2.wp_hit ge Hcoh); [ reflexivity | exact (Wty _ H1) | evs ]. adr. repeat (BoxAct2.orr; evs). intros m2 S. at_ 304 S. pose proof (Wst _ _ H1 S) as H2. clear S H1.
    stp. stp. apply wp_sc. intros v1 N1. evs. adr. apply cst_np; [ exact N1 | intros w1 M1 ]. intros m3 S. at_ 384 S. pose proof (Wn _ 384 _ _ H2 ltac:(lia) M1 S) as H3. clear S H2.
    stp. stp. apply wp_sc. intros v2 N2. evs. adr. apply cst_np; [ exact N2 | intros w2 M2 ]. intros m4 S. at_ 388 S. pose proof (Wn _ 388 _ _ H3 ltac:(lia) M2 S) as H4. clear S H3.
    stp. stp. apply wp_sc. intros v3 N3. evs. adr. apply cst_np; [ exact N3 | intros w3 M3 ]. intros m5 S. at_ 408 S. pose proof (Wn _ 408 _ _ H4 ltac:(lia) M3 S) as H5. clear S H4.
    stp. callee Ftan m6 EV. evs. split; [ reflexivity | split; [ known | exact (Rtan _ _ _ _ H5 EV) ] ]. }
  intros o L m1 (-> & HL & H1). apply (wp_weak _ _ _ _ _ TL _ HL).
  apply wp_seq; evs. flt 504 H1. apply wp_seq; evs. flt 508 S. apply wp_seq; evs. flt 512 S0. apply wp_seq; evs. flt 516 S1. flt 520 S2. unfold Post. evs. assumption.
Qed.
Theorem set_run : forall m t m' vr, W m -> evf m (Internal OB.f_cap_set_hitbox) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_cap_set_hitbox.
  pose proof (Wcu _ H0) as Lc. stp. stp. stp. vk. gl. evs. ldk. evs. stp. vk. gl. evs. callee Fhit m1 EV. pose proof (hit_run _ _ _ _ H0 EV) as H1. clear EV H0 Lc. evs.
  pose proof (Wcu _ H1) as Lc. stp. stp. stp. vk. gl. evs. ldk. evs. stp. sany. apply BuddyCalls.wp_if_any; evs; [ | stp; stp; unfold Post; evs; exact H1 ].
  stp. stp. stp. vk. gl. evs. ldk. evs. adr. intros m2 S. at_ 116 S. pose proof (Wac _ _ _ H1 S) as H2. clear S H1 Lc.
  pose proof (Wcu _ H2) as Lc. stp. stp. stp. vk. gl. evs. ldk. evs. adr. intros m3 S. at_ 308 S. pose proof (Wis _ _ _ H2 S) as H3. stp. unfold Post. evs. exact H3.
Qed.
End RUN.
