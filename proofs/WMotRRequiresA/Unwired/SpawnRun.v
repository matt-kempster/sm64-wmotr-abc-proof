(* ======================================================================= *)
(* SpawnRun.v -- act_spawn_no_spin_airborne (6450), run for real from the    *)
(* entry point: Mario's x and z are what they were.                         *)
(*   sma_run    set_mario_action(m, 4915, 0): bytes 4..8 and 12..32 of his   *)
(*              state only                                                  *)
(*   hk_world, hk_quiet   the wall searches' world through HoldKeep.HK0      *)
(*   spawn_run  the handler: x z kept, y over -8000 if it was over 2600,    *)
(*              and every byte of KC kept (KC: any bytes off its writes)     *)
(* EmaEntry closes the section hypotheses: SMA (set_mario_animation, from    *)
(* SmaFoot.sma_foot) and the facts of the memory at the call.               *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario mario_step mario_actions_cutscene level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore HoldKeep CopyHold WallStay SpawnStay StepCalls BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EntryFloor QStep GravStep AirStay.
Import ListNotations.
Module MS := mario_step.
Module SC := surface_collision.
Module CUT := mario_actions_cutscene.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation x := (fi (-67)).
Local Notation z := (fi (-16)).

(* ---- 1. the world through HK ---- *)
Section HKW.
Variables (ge : genv) (bm : block) (m m' : mem).
Hypothesis K : HK0 ge m m'.
Hypothesis N : Ple (Mem.nextblock m) (Mem.nextblock m').
Hypothesis WO : world ge bm m.
Lemma vb_up : forall b, Mem.valid_block m b -> Mem.valid_block m' b.
Proof using N. intros b V. unfold Mem.valid_block in *. eapply Plt_Ple_trans; eassumption. Qed.
Lemma hk_wh : forall c hd, wall_hd ge m' c hd -> wall_hd ge m c hd.
Proof using K. exact (whd_eq ge m m' K). Qed.
Lemma hk_wf : forall hd, part_head ge m hd -> wf_list m (W ge bm) hd -> wf_list m' (W ge bm) hd.
Proof using All.
  intros hd P H. pose proof (fun b o d => hk_node _ _ _ K hd b o d P) as C. clear P.
  induction H as [ | bn on nx V Nw L _ IH ]; [ constructor | ].
  apply wf_cons with nx; [ exact (vb_up _ V) | exact Nw | | ].
  - cbn [Mem.loadv] in *. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
  - apply IH. intros b o d Nd D. exact (C b o d (nd_next _ _ _ _ _ _ L Nd) D).
Qed.
Theorem hk_world : world ge bm m'.
Proof using All.
  split.
  - intros b S. exact (vb_up _ (w_st _ _ _ WO _ S)).
  - intros id bp I S. destruct (w_pt _ _ _ WO _ _ I S) as (V & Nw). exact (conj (vb_up _ V) Nw).
  - intros hd P. apply (part_iff ge m m' K) in P. exact (hk_wf hd P (w_ls _ _ _ WO _ P)).
  - intros hd b o P O. apply (part_iff ge m m' K) in P. apply (on_iff ge m m' K _ _ P) in O.
    destruct (w_sf _ _ _ WO _ _ _ P O) as (V & Nw). exact (conj (vb_up _ V) Nw).
Qed.
Theorem hk_etop : etop ge m -> etop ge m'.
Proof using K.
  apply (etop_same ge m m' (node m)).
  - intros b o. exact (nd_here _ _ _).
  - intros b o nx b' o' L Nd. exact (nd_next _ _ _ _ _ _ L Nd).
  - intros bp z S. exact (hk_gl _ _ _ K surface_collision._gStaticSurfacePartition bp Mint32 z ltac:(vm_compute; auto 20) S).
  - intros hd b o d P Nd D. exact (hk_node _ _ _ K hd b o d P Nd D).
  - intros hd b o ch d P O D1 D2. exact (hk_surf _ _ _ K hd b o ch d P O D1 D2).
Qed.
Theorem hk_quiet : forall X lb Z, quiet ge m X lb Z -> quiet ge m' X lb Z.
Proof using All.
  intros X lb Z (Gr & c & Ec & Q). split; [ exact Gr | ]. exists c. split; [ exact Ec | ]. intros hd s y r H O Hb Fy Fr Hr.
  pose proof (hk_wh _ _ H) as H0. pose proof (wh_ph ge _ _ _ H0 (cell_rg _ _ _ Gr Ec)) as P. apply (on_iff ge m m' K _ _ P) in O.
  intros b o ->. destruct (Q hd _ y r H0 O Hb Fy Fr Hr b o eq_refl) as (R & w & Wf & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  assert (E : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m' b (u o + d) = CM.load ch m b (u o + d)).
  { intros ch d D1 D2. rewrite !CM.load_eq. pose proof (hk_surf _ _ _ K hd b o ch d P O D1 D2) as S. unfold samev, same, Ptrofs.add in S.
    pose proof (Ptrofs.unsigned_range o). pose proof (size_chunk_pos ch).
    rewrite (Ptrofs.unsigned_repr d) in S by num. rewrite Ptrofs.unsigned_repr in S by num. exact S. }
  unfold rd_wf in *. rewrite !E by (cbn [size_chunk]; lia). exact Wf.
Qed.
End HKW.

Section R.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rfl : resolves_to ge surface_collision._find_wall_collisions_from_list surface_collision.f_find_wall_collisions_from_list.
Hypothesis Hnc : exists bn, Genv.find_symbol ge surface_collision._gNumCalls = Some bn.
Notation evf := (eval_funcall function_entry2 ge).
Variables (bm : block).

(* ---- 2. set_mario_action(m, 4915, 0) ---- *)
Hypothesis Rcu : resolves_to ge mario._set_mario_action_cutscene mario.f_set_mario_action_cutscene.
Ltac icast := let v := fresh "v" in let E := fresh "E" in intros v E; match type of E with sem_cast (Vint ?i) _ _ _ = _ => change (Some (Vint i) = Some v) in E end; injection E as <-; evs.
Ltac pt d := fpt ge Hcenv Hcm bm mario._m d.
Ltac sw := let n := fresh "n" in let E := fresh "E" in intros n E;
  match type of E with sem_switch_arg (Vint ?i) _ = _ => change (Some (Int.unsigned i) = Some n) in E;
    let r := eval vm_compute in (Int.unsigned i) in change (Int.unsigned i) with r in E end; injection E as <-;
  unfold select_switch; cbn [select_switch_case select_switch_default];
  repeat match goal with |- context [zeq ?a ?b] => let Hz := fresh "Hz" in destruct (zeq a b) as [Hz | Hz]; [ try discriminate Hz | try (exfalso; exact (Hz eq_refl)) ]; clear Hz end;
  cbn [select_switch_default seq_of_labeled_statement].
Theorem cut_same : forall m va t m' vr, evf m (Internal mario.f_set_mario_action_cutscene) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4915); va] t m' vr ->
  m' = m /\ vr = Vint (Int.repr 4915).
Proof using All.
  intros m va t m' vr H. fstart mario.f_set_mario_action_cutscene.
  stp. apply wp_switch; [ exact Hcenv | ]. evs. sw. 
stps. cbn [outcome_switch]. stp. unfold Post. evs. icast. auto.
Qed.
Definition FS : reg := fun b i => b = bm /\ (4 <= i < 8 \/ 12 <= i < 32).
Lemma Rcu' : forall b fd, Genv.find_symbol ge mario._set_mario_action_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal mario.f_set_mario_action_cutscene.
Proof using Rcu. intros b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (Rcu _ _ S F). Qed.
Ltac s1 := lazymatch goal with
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign (Efield _ mario._flags _) _) _ _ _ => pt 4; evs
  | |- wp _ _ (Sassign (Efield _ mario._action _) _) _ _ _ => pt 12; evs
  | |- wp _ _ (Sassign (Efield _ mario._prevAction _) _) _ _ _ => pt 16; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionState _) _) _ _ _ => pt 24; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionTimer _) _) _ _ _ => pt 26; evs
  | |- wp _ _ (Sassign (Efield _ mario._actionArg _) _) _ _ _ => pt 28; evs
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- forall v, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- fr _ _ _ => fail
  | |- _ => any1
  end.
Theorem sma_run : forall m t m' vr, evf m (Internal mario.f_set_mario_action) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4915); Vint (Int.repr 0)] t m' vr -> fr FS m m'.
Proof using All.
  intros m t m' vr H. fstart mario.f_set_mario_action.
  stp. apply wp_switch; [ exact Hcenv | ]. evs. any1. sw.
  stp. stp. stp. stp. icast. icast. callee Rcu' m1 EV. apply cut_same in EV as (-> & ->). evs.
  stps. cbn [outcome_switch].
  repeat s1; unfold Post; evs; repeat any1.
  all: repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end; frs; (split; [ reflexivity | cbn [size_chunk] in *; lia ]).
Qed.

(* ---- 3. the handler ---- *)
Record s_pins : Prop := {
  p_a : a_pins ge;
  p_fv : resolves_to ge CUT._mario_set_forward_vel mario.f_mario_set_forward_vel;
  p_an : resolves_to ge CUT._set_mario_animation mario.f_set_mario_animation;
  p_as : resolves_to ge CUT._perform_air_step MS.f_perform_air_step;
  p_ac : resolves_to ge CUT._set_mario_action mario.f_set_mario_action;
  p_la : resolves_to ge CUT._launch_mario_until_land CUT.f_launch_mario_until_land }.
Hypothesis PS : s_pins.
Variables (bb bo bs : block) (ob : ptrofs) (oo : Z).
Hypothesis Nst : ~ is_static ge bm.
Hypothesis Nbb : bb <> bm.
Hypothesis Nbo : bo <> bm.
Hypothesis Sbo : ~ is_static ge bo.
Hypothesis Ro : 0 <= oo <= 900000.
Hypothesis Hbs : Genv.find_symbol ge mario._gSineTable = Some bs.
Hypothesis Nbs : bs <> bm.
Variable m : mem.
Variables (y v : float32).
Hypothesis WO : world ge bm m.
Hypothesis QU : quiet ge m x (fi 2500) z.
Hypothesis SO : sine_ok ge m.
Hypothesis Lx : Mem.load Mfloat32 m bm 60 = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bm 64 = Some (Vsingle y).
Hypothesis Lz : Mem.load Mfloat32 m bm 68 = Some (Vsingle z).
Hypothesis Lv : Mem.load Mfloat32 m bm 76 = Some (Vsingle v).
Hypothesis La : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)).
Hypothesis Lo : Mem.load Mint32 m bm 136 = Some (Vptr bo (Ptrofs.repr oo)).
Hypothesis Lb : Mem.load Mint32 m bm 152 = Some (Vptr bb ob).
Hypothesis Lw : Mem.load Mint16signed m bm 118 = Some (Vint (Int.repr (-11000))).
Hypothesis Vo : Mem.valid_block m bo.
Hypothesis Hy : btw 2600 8000 y = true.
Hypothesis Hv : btw (-100) 100 v = true.
(* bytes the handler does not write *)
Variable KC : reg.
Hypothesis KV : forall b i, KC b i -> Mem.valid_block m b.
Hypothesis KF : forall b i, KC b i -> ~ Fv bm b i /\ ~ FA ge bm bb bo oo b i /\ ~ FS b i.
Lemma kc_fr : forall (F : reg) m1 m2, fr F m1 m2 -> Ple (Mem.nextblock m) (Mem.nextblock m1) -> (forall b i, KC b i -> ~ F b i) -> Mem.unchanged_on KC m1 m2.
Proof using KV.
  intros F m1 m2 (_ & U) N H. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i K _. split; [ | exact (H b i K) ].
  unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (KV b i K) | exact N ].
Qed.
(* the animation load, from the memory after the velocity is set *)
Hypothesis SMA : forall m1 t m2 vr, fr (Fv bm) m m1 ->
  evf m1 (Internal mario.f_set_mario_animation) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 86)] t m2 vr ->
  HK0 ge m m2 /\ Ple (Mem.nextblock m1) (Mem.nextblock m2) /\ (forall ch d, Mem.load ch m2 bm d = Mem.load ch m1 bm d)
  /\ Mem.unchanged_on KC m1 m2.

(* x and z kept, y above -8000, the water level kept *)
Definition S_ok (mk : mem) : Prop := Mem.load Mfloat32 mk bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 mk bm 68 = Some (Vsingle z)
  /\ Mem.load Mint16signed mk bm 118 = Some (Vint (Int.repr (-11000)))
  /\ exists yy, Mem.load Mfloat32 mk bm 64 = Some (Vsingle yy) /\ Float32.cmp Cle (fi (-8000)) yy = true /\ (LO0 ge m y -> lo yy).
Lemma launch_run : forall t m' vr, evf m (Internal CUT.f_launch_mario_until_land)
  [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4915); Vint (Int.repr 86); Vsingle (Float32.of_bits (Int.repr 0))] t m' vr -> S_ok m' /\ Mem.unchanged_on KC m m'.
Proof using All.
  intros t m' vr H. fstart CUT.f_launch_mario_until_land.
  stp. stp. fcast. callee (res_f ge _ _ (p_fv PS)) m1 EV.
  apply (fwd0_run ge Hcenv Hcm bm bs Hbs Nbs m _ _ _ SO) in EV as (F1 & vx & vz & Wx & Zx & Wz & Zz).
  assert (K1 : forall ch d w, Mem.load ch m bm d = Some w -> d + size_chunk ch <= 72 \/ 76 <= d /\ d + size_chunk ch <= 80 \/ 96 <= d -> Mem.load ch m1 bm d = Some w).
  { intros ch d w L R. eapply fr_keep; [ exact F1 | exact L | ]. intros i Hi (_ & Q). lia. }
  stp. stp. callee (res_f ge _ _ (p_an PS)) m2 EV. apply (SMA _ _ _ _ F1) in EV as (HK2 & N2 & E2 & U2).
  assert (N12 : Ple (Mem.nextblock m) (Mem.nextblock m2)) by exact (Ple_trans _ _ _ (proj1 F1) N2).
  pose proof (hk_world ge bm m m2 HK2 N12 WO) as W2. pose proof (hk_quiet ge bm m m2 HK2 N12 WO _ _ _ QU) as Q2.
  assert (K2 : forall ch d w, Mem.load ch m bm d = Some w -> d + size_chunk ch <= 72 \/ 76 <= d /\ d + size_chunk ch <= 80 \/ 96 <= d -> Mem.load ch m2 bm d = Some w)
    by (intros ch d w L R; rewrite E2; exact (K1 _ _ _ L R)).
  assert (V2 : Mem.valid_block m2 bo) by (pose proof (fr_valid _ _ _ _ F1 Vo) as V; unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  rewrite <- E2 in Wx, Wz.
  stp. stp. stp. callee (res_f ge _ _ (p_as PS)) m3 EV.
  apply (as_run ge HC Hcenv Hcm Rfl Hnc (p_a PS) bm bb bo ob oo Nst Nbb Nbo Sbo Ro m2 y v vx vz W2 Q2) in EV; try assumption;
    try (apply K2; [ assumption | cbn [size_chunk]; lia ]).
  destruct EV as (F3 & X3 & Z3 & y3 & Y3 & C3 & L3).
  assert (Lo3 : LO0 ge m y -> lo y3) by (intros (T & Ly0); apply L3; exact (conj (hk_etop ge m m2 HK2 T) Ly0)). clear L3.
  assert (W3 : Mem.load Mint16signed m3 bm 118 = Some (Vint (Int.repr (-11000)))).
  { eapply fr_keep; [ exact F3 | apply K2; [ exact Lw | cbn [size_chunk]; lia ] | ]. cbn [size_chunk].
    intros i Hi [(_ & Q) | [Q | [Q | (Q & _)]]]; [ lia | exact (Nst Q) | congruence | congruence ]. }
  assert (U3 : Mem.unchanged_on KC m m3).
  { apply Mem.unchanged_on_trans with m1; [ exact (kc_fr _ _ _ F1 (Ple_refl _) (fun b i K => proj1 (KF b i K))) | ].
    apply Mem.unchanged_on_trans with m2; [ exact U2 | exact (kc_fr _ _ _ F3 N12 (fun b i K => proj1 (proj2 (KF b i K)))) ]. }
  assert (N13 : Ple (Mem.nextblock m) (Mem.nextblock m3)) by exact (Ple_trans _ _ _ N12 (proj1 F3)).
  assert (R3 : S_ok m3) by (unfold S_ok; eauto 10).
  assert (KS : forall mk, fr FS m3 mk -> S_ok mk /\ Mem.unchanged_on KC m mk).
  { intros mk F. split; [ | exact (Mem.unchanged_on_trans _ _ _ _ U3 (kc_fr _ _ _ F N13 (fun b i K => proj2 (proj2 (KF b i K))))) ]. destruct R3 as (A & B & C & yy & D & E).
    assert (KK : forall ch d w, Mem.load ch m3 bm d = Some w -> 60 <= d -> Mem.load ch mk bm d = Some w)
      by (intros ch d w L R; eapply fr_keep; [ exact F | exact L | intros i Hi (_ & Q); lia ]).
    unfold S_ok. repeat split; [ apply KK; [ exact A | lia ] | apply KK; [ exact B | lia ] | apply KK; [ exact C | lia ] | ].
    exists yy. split; [ apply KK; [ exact D | lia ] | exact E ]. }
  apply wp_seta. intros ?. evs. stp. stp. apply cond_any.
  - stp. callee (res_f ge _ _ (p_ac PS)) m4 EV. apply sma_run in EV.
    stp. unfold Post. evs. apply cst_any. intros ?. exact (KS _ EV).
  - stp. stp. unfold Post. evs. apply cst_any. intros ?. exact (conj R3 U3).
Qed.

Lemma no_plunge : forall mk yy w, Float32.cmp Cle (fi (-8000)) yy = true ->
  sem_binary_operation ge Olt (Vsingle yy) tfloat (Vint (Int.sub (Int.repr (-11000)) (Int.repr 100))) tint mk = Some w -> w = Vint (Int.repr 0).
Proof using All.
  intros mk yy w L E. change (Some (Val.of_bool (Float32.cmp Clt yy (fi (-11100)))) = Some w) in E.
  assert (N : Float32.cmp Clt yy (fi (-11100)) = false).
  { destruct (Float32.cmp Clt yy (fi (-11100))) eqn:C; [ exfalso | reflexivity ].
    destruct (fi_v (-8000) ltac:(lia)) as ((Fa & _) & Va). destruct (fi_v (-11100) ltac:(lia)) as ((Fb & _) & Vb).
    destruct (F32 yy) eqn:Fy.
    - apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Clt) in C; [ | assumption .. ]. rewrite Va in L. rewrite Vb in C. lra.
    - destruct yy as [s | [|] | s pl e | s mm e Hb]; try discriminate Fy; [ vm_compute in L; discriminate L | vm_compute in C; discriminate C | ].
      vm_compute in L; discriminate L. }
  rewrite N in E. injection E as <-. reflexivity.
Qed.
Theorem spawn_run : forall t m' vr, evf m (Internal CUT.f_act_spawn_no_spin_airborne) [Vptr bm (Ptrofs.repr 0)] t m' vr -> S_ok m' /\ Mem.unchanged_on KC m m'.
Proof using All.
  intros t m' vr H. fstart CUT.f_act_spawn_no_spin_airborne.
  stp. stp. fcast. callee (res_f ge _ _ (p_la PS)) m1 EV. apply launch_run in EV. pose proof EV as ((_ & _ & W1 & yy & Y1 & C1 & _) & _).
  stp. stp. fgte ge Hcm bm CUT._m 60 1; gkn. stp. fgt ge Hcm bm CUT._m 118; gkn. stp.
  intros w E. apply (no_plunge _ _ _ C1) in E. subst w. evs. ck.
  stp. stp. unfold Post. evs. exact EV.
Qed.
End R.
