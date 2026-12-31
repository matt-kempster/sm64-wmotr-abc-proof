(* DryRow.v -- MarioDryRow.mario_dry from one statement per call of execute_mario_action, by DryTop.ema_dry.  Open: r_act, the action dispatchers. *)
(* dry (PfDry): particleFlags (bm, 8) has no bit of WAT and terrainSoundAddend (bm, 20) is not the water sound. *)
(* Until the dispatch (nd) the sound cell counts only if he has a floor: update_mario_inputs stores it only then. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant FrameCalls FrameSplit.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuFloor ExtInert FfWorld.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent MarioFoot MarioEnd EmaCall EmaTurn EmaRow FrameRun MarioDryRow ProRows CollSlots RenderKeep.
From SM64.Proofs.WMotRRequiresA Require Unwired.PfDry Unwired.DryTop Unwired.DrySound Unwired.DryInt Unwired.DryRestIn Unwired.DryRestPost.
Import ListNotations.
Local Open Scope Z_scope.
Module T := DryTop.
Set Default Timeout 300.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).
Notation dry := (PfDry.dry bm).
Definition nd (m : mem) : Prop := (exists p, Mem.load Mint32 m bm 8 = Some (Vint p) /\ Int.and p (Int.repr PfDry.WAT) = Int.zero) /\
  (floor_null bm m \/ exists i, Mem.load Mint32 m bm 20 = Some (Vint i) /\ i <> PfDry.WSND).
Notation kcall := (T.kcall lp bm MWF).

Record dry_rows : Prop := {
  r_act : forall f, In f disps -> kcall dry dry f }.

Lemma r_in : kcall (fun _ => True) nd mario._update_mario_inputs.
Proof using H12 Hbm.
  intros fd v m t m' vr c R Ok Hw Pre Ok' Hw' _ Rc Bc Ev _. destruct Pre as (Pre & _).
  destruct (DryRestIn.in_row lp H12 bm Hbm MWF ltac:(intros m0 (_ & _ & _ & _ & _ & R5 & _); exact R5) fd v m t m' vr c R Ok Hw Pre Hw' Rc Bc Ev) as (L & K).
  split; [ exists Int.zero; split; [ exact L | reflexivity ] | exact K ].
Qed.
Lemma nd_in : forall m, nd m -> DrySound.dry8 bm m /\ DryInt.K0 bm m.
Proof using. intros m ((p & L & Z0) & K0). split; [ exists (Vint p); split; [ exact L | exists p; split; [ reflexivity | exact Z0 ] ] | exact K0 ]. Qed.
Lemma nd_out : forall m, DrySound.dry8 bm m /\ DryInt.K0 bm m -> nd m.
Proof using. intros m ((w & L & p & -> & Z0) & K0). split; [ exists p; split; [ exact L | exact Z0 ] | exact K0 ]. Qed.
Lemma r_int : kcall nd nd mario._mario_process_interactions.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros fd v m t m' vr c R (_ & _ & HM) _ ((Gv & _) & _) _ _ _ _ _ Ev D. destruct (nd_in m D) as (D0 & K0).
  exact (nd_out m' (DryInt.mpi_dry lp H12 bm bc oc0 SafeB Hsyms Hls Hsq fd v m t m' vr (DryRestPost.gms_v lp bm bc oc0 SafeB v m HM Gv) Hbm R HM Ev D0 K0)).
Qed.
Lemma r_fl : kcall nd nd mario._mario_handle_special_floors.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros fd v m t m' vr c R (_ & _ & HM) _ ((Gv & _) & _) _ _ _ _ _ Ev D. destruct (nd_in m D) as (D0 & K0).
  exact (nd_out m' (DryRestPost.fl_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq fd v m t m' vr R HM Gv Ev D0 K0)).
Qed.
Lemma r_post : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> kcall dry dry f.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros f If fd v m t m' vr c R Ok Hw ((Gv & _) & _) _ _ _ _ _ Ev D. exact (DryRestPost.post_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq f If fd v m t m' vr R Ok Hw Gv Ev D).
Qed.

Lemma nd_dry : forall m, nd m -> fresh bm m -> dry m.
Proof. intros m (P & [ N | D ]) F; [ | exact (conj P D) ]. destruct (fresh_floor_nn bm m F) as (b & o & L). unfold floor_null in N. rewrite L in N. discriminate N. Qed.

Theorem mario_dry_of : dry_rows -> MarioDryRow.mario_dry lp bm bc oc0 SafeB.
Proof.
  intros R pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hco Hcc Snp PB no so k0 rs m0 m vs t m' vr (HA & H50 & Gl & Q & E & Pt) Ev.
  destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  destruct (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc (EmaRow.scr lp SafeB Hsyms) pool bcc k0 Hp Hcc st0 m0 Es0 m Gh) as (Ok & Ph & Ad & Cs).
  pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  destruct (FrameRun.call_facts lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) as (_ & Hcall & Hgms & Hchase & Hstore).
  refine (T.ema_dry lp H12 bm SafeB MWF Hcall Hgms (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) Hchase Hstore
    (FrameRun.ns_bm lp bm SafeB Hsyms Hbm) (FrameRun.ns_ab lp SafeB Hsyms) (FrameRun.ns_bc lp bm bc oc0 SafeB Hsyms Hbc)
    (FrameRun.Hseg_call lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf)
    (FrameRun.Hslot_rows lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) (ProRows.seg_any_rows_proved lp H12 bm MWF)
    nd dry (Int.repr MarioDryRow.WAT) r_in r_fl r_int nd_dry (r_act R) r_post
    (DryRestPost.any_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq) (DryRestPost.blk_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq) (fun m0 D => proj1 D)
    (MarioFoot.Frame_start c m) Bc Logic.I m vs t m' vr S0 Cs Ev).
Qed.
End S.
