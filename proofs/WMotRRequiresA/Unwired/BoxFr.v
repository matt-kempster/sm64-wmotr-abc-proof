(* BoxFr.v -- BoxPi.PI with one more fact: up to the native, the box's update wrote its own slot and the command cursor only.        *)
(* Without it the surface counter and the animation buffer's cells at the native's entry are not tied to the update's start.          *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require surface_load area behavior_actions.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld ObjRing LidHold LidView.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf SurfObj OtherKeep SlotUpd BoxLoad BoxHold BoxNat.
From SM64.Proofs.WMotRRequiresA Require BhvStep LidPlace LidUpd SurfTov FpuFloor FpuValue SpawnWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxPi.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module OLP := LidReal.OLP.
Module OB := LidStep.OB.
Module BS := BhvStep.BS.
Module SL := surface_load.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Section C.
Variables pool la bco bcc PB BB fl bpg gol : block.
Variables (no so : ptrofs) (bnp bsp bna bsa bdp : block) (k0 : Z) (rs : list (list Z)) (x y z : Z) (m0 : mem) (a0 t0 : Z).
Notation oo := (k0 * OSZ).
Notation GL := (BoxNat.GLs lp pool la bco PB fl gol no so bnp bsp bna bsa bdp k0 rs).
Notation GX := (BoxNat.BZG lp PB no so bnp bsp bna bsa bdp).
Notation PI := (BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0).
Notation PX := (BoxPi.PX lp pool la bco PB no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0).
Hypothesis CT : BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0.
Notation OWR := (BoxHold.Ow pool bcc k0).
Definition GF (m : mem) : Prop := GL m /\ fr OWR m0 m.
Definition PF (i : nat) (m : mem) : Prop := PI i m /\ ((i <= 8)%nat -> fr OWR m0 m).
Notation PRE G0 := (BoxHold.PRE lp pool la bco PB no so k0 rs x y z m0 G0).
Lemma pre_add : forall H a t m, PRE GL H a t m -> fr OWR m0 m -> PRE GF H a t m.
Proof. intros H a t m [P1 P2 P3 P4 P5 P6 P7] F. constructor; try assumption. exact (conj P5 F). Qed.
Lemma pre_drop : forall H a t m, PRE GF H a t m -> PRE GL H a t m /\ fr OWR m0 m.
Proof. intros H a t m [P1 P2 P3 P4 (P5 & F) P6 P7]. split; [ constructor; assumption | exact F ]. Qed.
Notation IS := (BoxHold.IST lp pool la bco PB BB no so k0 rs x y z m0 GF GX a0 t0).
Lemma ist_add : forall i m, PF i m -> IS i m.
Proof.
  intros i m (P & F). unfold BoxPi.PI in P.
  do 11 (destruct i as [|i]; [ cbn [BoxHold.IST] in P |- *; try exact P; specialize (F ltac:(lia)); intuition (eauto using pre_add) | ]). exact P.
Qed.
Lemma ist_drop : forall i m, IS i m -> PF i m.
Proof.
  intros i m P. unfold PF, BoxPi.PI.
  do 11 (destruct i as [|i]; [ cbn [BoxHold.IST] in P |- *; first [ contradiction P | split; [ exact P | intros; lia ]
    | repeat match goal with K : _ /\ _ |- _ => destruct K end; match goal with K : BoxHold.PRE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => apply pre_drop in K as (K & F) end; split; [ auto | intros _; exact F ] ] | ]). destruct P.
Qed.
Lemma gsF : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr OWR m m' -> GF m -> GF m' /\ BoxHold.SQk lp pool k0 m m'.
Proof.
  intros m m' N F (Q & F0). destruct (BoxPi.gs lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT m m' N F Q) as (Q' & S).
  exact (conj (conj Q' (fr_trans _ _ _ _ F0 F)) S).
Qed.
Ltac ct := destruct CT as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 (Q22 & Q23)].
Lemma pf_cu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> PF i m -> PF i m'.
Proof.
  intros i m m' R P. apply ist_drop. apply ist_add in P. revert P. pose proof gsF as A. pose proof (BoxPi.gx lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) as B.
  ct. eapply BoxHold.ist_cu; try eassumption. exact (SlotUpd.ks_cu lp pool bcc k0 m m' R).
Qed.
Lemma pf_step : forall st w m m1 l st', In st vm_tab -> v_s st = BOXS -> word_at BOXS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 BOXS (v_i st) w m m1 -> PF (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else PF (v_i st') m1.
Proof.
  pose proof gsF as A.
  assert (B : forall m t m' vr a t1, 0 <= a <= 5 -> 0 <= t1 <= Int.max_signed -> PRE GF True a t1 m -> BoxHold.MS pool BB k0 m ->
    eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m' vr -> BoxHold.NP lp pool la bco bcc PB no so k0 rs x y z GX a t1 m m').
  { intros m2 t m' vr a t1 Ha Ht P. exact (BoxPi.nat_np lp H12 Hsq Hsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT m2 t m' vr a t1 Ha Ht (proj1 (pre_drop _ _ _ _ P))). }
  assert (C : forall st w m m1 l st', In st vm_tab -> v_s st = BOXS -> word_at BOXS (v_i st) = Some w -> succs st = Some l -> In st' l ->
    EFF lp pool k0 BOXS (v_i st) w m m1 -> IS (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else IS (v_i st') m1).
  { ct. unfold BoxPi.PX. eapply BoxHold.box_step; eassumption. }
  intros st w m m1 l st' I E W S I' Ef P. apply ist_add in P.
  pose proof (C st w m m1 l st' I E W S I' Ef P) as Q. destruct (Z.shiftr w 24 =? 9); [ exact Q | exact (ist_drop _ _ Q) ].
Qed.
Lemma pf_ini : forall l i, rd_lid m0 pool k0 = Some l -> l_a l = a0 -> l_t l = t0 -> (l_off l = 32 -> BoxHold.MS pool BB k0 m0) ->
  LidPlace.placed m0 pool oo (LidPlace.boxW x y z) (LidPlace.boxT x y z) -> (l_a l = 2 -> l_t l <> 0 -> SurfTov.scales pool oo m0 2) -> LidPlace.boxs m0 pool oo y l ->
  BW lp pool bco k0 m0 -> GL m0 -> (i = 8%nat /\ l_off l = 32 \/ i = 0%nat /\ l_off l = 0) ->
  forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> PF i m.
Proof.
  intros l i A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 m R K. split; [ exact (BoxPi.pi_ini lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT l i A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 m R K) | intros _ ].
  refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). right. split; [ exact E | lia ].
Qed.
End C.
End S.
