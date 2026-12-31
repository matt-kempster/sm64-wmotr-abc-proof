(* LidStay.v -- LidRow.nat_row's two lid natives, up to the removal: the init of a locked lid changes nothing, the loop keeps JT     *)
(* (LidLoop.stay) or removes the lid (one run of the init, LidOpen.ini: unlocked).                                                                 *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA Require SlotUpd BhvStep LidPlace LidMove FpuFloor FpuValue.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPi LidEnt LidOpen.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module LP := LidPlace.
Module LM := LidMove.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (pool la fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid) (BL : block).
Hypothesis CT : LidEnt.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL.
Notation PI := (LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL).
Notation oo := (k0 * OSZ).
Notation RO := (Ro pool oo (Qs lp)).
Notation Am := (LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l).
Notation Rst := (LidUpd.Rst lp pool la bco PB no so k0 m0 rs).

Lemma lid_l : lid_ok v l = true.
Proof using All.
  destruct CT. refine (holdv_lid v l c_hh _). eapply LidUpd.in_lids; eassumption.
Qed.
Lemma locked : v_unl v = false -> l_a l = 0.
Proof using All. intros E. pose proof lid_l as Q. unfold lid_ok in Q. rewrite E in Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (_ & Q). apply Z.eqb_eq in Q. exact Q. Qed.

Lemma init_keep : forall m t m1 vr, PI 5%nat m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_init) [] t m1 vr ->
  (v_unl v = false /\ m1 = m) \/ (Am m /\ v_unl v = true /\ LidOpen.ini G m m1).
Proof using All.
  intros m t m1 vr ((_ & HA & _) & _) H. pose proof H as H0. destruct CT.
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (eapply LidUpd.Hoo; eassumption).
  assert (Un : forall mm, fr RO m mm -> unl_ok G (v_unl v) mm) by (eapply LidUpd.am_unl; eassumption).
  pose proof (init_run G (Hcs lp H12) pool bco oo c_co Hoo (Npc lp pool bco c_p c_co) (v_unl v) (fun x => x = m) ltac:(eapply LidUpd.am_sp; eassumption) m t m1 vr eq_refl
    (proj1 ltac:(eapply LidUpd.r_at; exact (proj2 HA))) (Un m (fr_refl _ _)) H) as R.
  destruct (v_unl v); [ right; exact (conj HA (conj eq_refl (ex_intro _ t (ex_intro _ vr H0)))) | left; exact (conj eq_refl R) ].
Qed.

(* the loop's call: it stays in Ro, or the lid is removed *)
Lemma loop_keep : forall m t m1 vr, PI 8%nat m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t m1 vr ->
  (LidUpd.rm v l = true /\ m1 = m)
  \/ (LidUpd.rm v l = false /\ Am m /\ v_unl v = true /\ LidOpen.ini G m m1)
  \/ (LidUpd.rm v l = false /\ fr RO m m1 /\ BhvStep.cur bco pool oo m1 /\ (exists a, Mem.load Mint32 m1 pool (oo + 332) = Some (Vint a) /\ 0 <= Int.signed a < 6) /\ (l_off l = 0 -> (forall d, d = 160 \/ d = 164 \/ d = 168 -> Mem.load Mfloat32 m1 pool (oo + d) = Mem.load Mfloat32 m pool (oo + d)))).
Proof using All.
  intros m t m1 vr ((HA & K & M) & Np & P) H. pose proof lid_l as Ok. pose proof locked as Lk. destruct CT. cbn [v_i LidUpd.Cst] in HA, P.
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (eapply LidUpd.Hoo; eassumption).
  assert (Hc : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co) by exact (Hcs lp H12).
  assert (Np' : bco <> pool) by exact (Npc lp pool bco c_p c_co).
  destruct (LidUpd.rm v l) eqn:Erm.
  { left. split; [ reflexivity | ]. refine (loop3 G Hc pool bco oo c_co Hoo Np' m t 3 (l_t l) m1 vr _ ltac:(lia) H). eapply LidUpd.r_at; exact HA. }
  right.
  assert (C : exists c, clk (l_a l) (l_p l) (l_t l) = Some c) by (eapply LidUpd.clk0; eassumption). destruct C as (c & C).
  assert (Ap : l_a l = l_p l /\ 0 <= l_a l <= 2 /\ 0 <= l_p l <= 2 /\ Int.min_signed <= l_t l <= Int.max_signed) by (eapply LidUpd.apt0; eassumption).
  destruct Ap as (Eap & Ba & _). rewrite <- Eap in C.
  assert (At : at_lid pool bco oo m (l_a l) (l_t l)) by (eapply LidUpd.r_at; exact (proj2 HA)).
  assert (Un : forall mm, fr RO m mm -> unl_ok G (v_unl v) mm) by (eapply LidUpd.am_unl; eassumption).
  pose proof (loop_run G Hc pool bco oo c_co Hoo Np' (v_unl v) (Qs lp) (q_off lp pool bco c_p c_co)
    (snd_real lp H12 pool bco c_co oo Hoo) (fun x => x = m) ltac:(eapply LidUpd.am_sp; eassumption)
    (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
    m t (l_a l) (l_t l) c m1 vr eq_refl At (or_introl C) Un H) as R.
  unfold ran in R. destruct (lid_next (v_unl v) (l_a l) (l_t l)) as [a'|] eqn:Nx.
  - right. destruct R as (F & (Lc & La & _)). split; [ reflexivity | split; [ exact F | split; [ exact Lc | split ] ] ].
    + exists (Int.repr a'). split; [ exact La | ]. assert (B : 0 <= a' <= 2).
      { unfold lid_next in Nx. destruct (l_a l =? 0); [ destruct (v_unl v); injection Nx as <-; lia | ]. destruct (l_a l =? 1); [ destruct (l_t l =? 60); injection Nx as <-; lia | ].
        destruct (l_a l =? 2); [ destruct ((l_t l =? 80) && v_unl v); [ discriminate Nx | injection Nx as <-; lia ] | injection Nx as <-; lia ]. }
      rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia.
    + intros O. assert (U : v_unl v = false) by (unfold LidUpd.rm in Erm; rewrite O in Erm; exact Erm). pose proof (Lk U) as A0.
      destruct c_9 as (x & y & z & E). destruct (P x y z E) as (_ & _ & _ & PG). cbv beta iota delta [LidUpd.Cs] in PG. pose proof PG as ((f0 & L0 & _) & (f1 & L1 & _)).
      assert (XY : LM.at_xy pool oo m f0 f1).
      { split; [ replace (oo + 160) with (oo + 160 + 4 * 0) by lia; exact L0 | replace (oo + 164) with (oo + 160 + 4 * 1) by lia; exact L1 ]. }
      pose proof (LM.loop_xy G Hc pool bco oo c_co Hoo Np' (v_unl v) (Qs lp) (q_off lp pool bco c_p c_co)
        (snd_real lp H12 pool bco c_co oo Hoo) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
        m t (l_a l) (l_t l) m1 vr f0 f1 At Ba ltac:(lia) ltac:(lia) (fun mm F1 => Un mm (fr_impl _ _ _ _ (fun b z _ Q => or_introl Q) F1)) XY H) as (X1 & Y1).
      rewrite A0 in X1, Y1. destruct XY as (X0 & Y0).
      intros d [-> | [-> | ->]]; [ exact (eq_trans X1 (eq_sym X0)) | exact (eq_trans Y1 (eq_sym Y0)) | ].
      assert (Vp : Mem.valid_block m pool) by (destruct At as (_ & La0 & _); exact (Mem.perm_valid_block _ _ _ _ _ (proj1 (Mem.load_valid_access _ _ _ _ _ La0) (oo + 332) ltac:(cbn [size_chunk]; lia)))).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) Vp). cbn [size_chunk]. intros i Hi. split; [ exact Vp | ].
      intros [Q | Q]; [ unfold Rl, rng in Q; lia | exact (pool_ps lp pool c_p Q) ].
  - left. split; [ reflexivity | split; [ exact HA | ] ]. clear R.
    assert (Q : l_a l = 2 /\ l_t l = 80 /\ v_unl v = true).
    { unfold lid_next in Nx. destruct (l_a l =? 0); [ discriminate Nx | ]. destruct (l_a l =? 1); [ discriminate Nx | ]. destruct (l_a l =? 2) eqn:E2; [ | discriminate Nx ].
      destruct (l_t l =? 80) eqn:E8; [ | discriminate Nx ]. destruct (v_unl v); [ split; [ lia | split; [ lia | reflexivity ] ] | discriminate Nx ]. }
    destruct Q as (Q1 & Q2 & Q3). split; [ exact Q3 | ]. rewrite Q1, Q2 in At.
    exact (LidOpen.loop_ini G Hc pool bco oo c_co Hoo Np' (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act) m t m1 vr At H).
Qed.
End S.
