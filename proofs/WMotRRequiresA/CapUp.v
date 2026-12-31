(* CapUp.v -- bhvWingCap's turn from y_fin and one callee's statement (set_all: cap_set_hitbox keeps the turn's invariant). *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external object_list_processor behavior_script level_update behavior_data memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal MarioModel.MathGeomGated.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLists ObjLoop ObjPhase ClearKeep FpuFloor FpWalk BuddyFit BuddyCalls LidReal CoinRun NativeRun NativeBulk TrigNat ObjAlloc NonTerWalk TurnRow UpNat WalkLoop UpTurn UpKit CapLoop.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module MU := SM64.Generated.math_util.
Module AX := SM64.Generated.audio_external.
Notation dmo id f := ((prog_defmap (Ctypes.program_of_program OB.prog)) ! id = Some (Gfun (Ctypes.Internal f))) (only parsing).
Lemma dm_step : dmo OB._object_step OB.f_object_step. Proof. vm_compute. reflexivity. Qed.
Lemma dm_fli : dmo OB._obj_flicker_and_disappear OB.f_obj_flicker_and_disappear. Proof. vm_compute. reflexivity. Qed.
Lemma dm_qs : dmo OB._cap_check_quicksand OB.f_cap_check_quicksand. Proof. vm_compute. reflexivity. Qed.
Lemma dm_sk : dmo OB._cap_sink_quicksand OB.f_cap_sink_quicksand. Proof. vm_compute. reflexivity. Qed.
Lemma dm_sc : dmo OB._cap_scale_vertically OB.f_cap_scale_vertically. Proof. vm_compute. reflexivity. Qed.
Lemma dm_act : dmo OB._wing_vanish_cap_act_0 OB.f_wing_vanish_cap_act_0. Proof. vm_compute. reflexivity. Qed.
Lemma dm_des : dmo OB._cap_despawn OB.f_cap_despawn. Proof. vm_compute. reflexivity. Qed.
Lemma dm_set : dmo OB._cap_set_hitbox OB.f_cap_set_hitbox. Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap (Ctypes.program_of_program OH.prog)) ! OB._cur_obj_become_tangible = Some (Gfun (Ctypes.Internal OH.f_cur_obj_become_tangible)). Proof. vm_compute. reflexivity. Qed.
Notation WK := behavior_data._bhvWingCap.
Notation NT := [(OB._bhv_wing_cap_init, OB.f_bhv_wing_cap_init); (OB._bhv_wing_vanish_cap_loop, OB.f_bhv_wing_vanish_cap_loop)].
Lemma cap_in : In (WK, NT) UpTurn.SCRS. Proof. right. left. reflexivity. Qed.
Section W.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Section SLOT.
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (ls : list nat) (hd : val).
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Variables bmp bpe bg : block.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hpe : Genv.find_symbol G memory._gGfxPoolEnd = Some bpe.
Hypothesis Hgp : Genv.find_symbol G buffers._gGfxPools = Some bg.
Notation WI := (UpTurn.WI WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).
Notation nat_ok := (UpTurn.nat_ok WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).
Notation K X := (X WK NT cap_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk0 bmp bpe bg Hmp Hpe Hgp).
Notation evf := (eval_funcall function_entry2 G).
Let O1 : 0 <= oo := UpKit.o1 k0 Hk0.
Let O2 : oo + 608 <= 4294967295 := UpKit.o2 k0 Hk0.
Notation CI := CapLoop.icell. Notation CF := CapLoop.fcell.
Lemma c_i : forall st, In st vm_tab -> forall m a i m1, WI st m -> CI a = true -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m1 -> WI st m1.
Proof using All.
  intros st It m a i m1 I Ia S. refine (K UpKit.wi_c st m Mint32 a (Vint i) m1 It I _ (fun P => Logic.I) S).
  unfold CapLoop.icell in Ia. apply existsb_exists in Ia as (x & Ix & Ex). apply Z.eqb_eq in Ex. subst x. cbn [In] in Ix. repeat (destruct Ix as [<- | Ix]; [ reflexivity | ]). destruct Ix.
Qed.
Lemma c_a : forall st, In st vm_tab -> forall m a v m1, WI st m -> CF a = true -> Mem.store Mfloat32 m pool (oo + a) v = Some m1 -> WI st m1.
Proof using All.
  intros st It m a v m1 I Ia S. refine (K UpKit.wi_c st m Mfloat32 a v m1 It I _ (fun P => Logic.I) S).
  unfold CapLoop.fcell in Ia. apply existsb_exists in Ia as (x & Ix & Ex). apply Z.eqb_eq in Ex. subst x. cbn [In] in Ix. repeat (destruct Ix as [<- | Ix]; [ reflexivity | ]). destruct Ix.
Qed.
Lemma c_f : forall st, In st vm_tab -> forall m a f m1, WI st m -> a = 176 \/ a = 228 -> Binary.is_finite 24 128 f = true -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m1 -> WI st m1.
Proof using All. intros st It m a f m1 I Ia Ff S. exact (K UpKit.wi_f st m a f m1 It I Ia Ff S). Qed.
Notation Wcu st := (UpKit.wi_cu WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd Hk0 bmp bpe bg st).
Theorem ini_ok : nat_ok OB.f_bhv_wing_cap_init.
Proof using All.
  intros st m t m1 vr It I Ev.
  exact (CapLoop.ini_run G (LidReal.Hcs lp H12) pool bco oo Hco O1 O2 (WI st) (Wcu st) (c_i st It) (c_a st It) (c_f st It) (K UpKit.wi_h st It) m t m1 vr I Ev).
Qed.
Hypothesis N_set : nat_ok OB.f_cap_set_hitbox.
Theorem lop_ok : nat_ok OB.f_bhv_wing_vanish_cap_loop.
Proof using All.
  intros st m t m1 vr It I Ev. pose proof (linked12_LO_obj_behaviors lp H12) as LO. pose proof (linked12_LO_object_helpers lp H12) as LH. pose proof (LidReal.Hcs lp H12) as Hce.
  pose proof (LidReal.is_fn_of lp _ _ _ LO dm_step) as Fstep. pose proof (LidReal.is_fn_of lp _ _ _ LH dm_tan) as Ftan. pose proof (LidReal.is_fn_of lp _ _ _ LO dm_fli) as Ffli.
  pose proof (CapLoop.loop_run G Hce pool bco oo Hco O1 O2 (WI st) (Wcu st) (c_i st It) (c_a st It) (c_f st It) (K UpKit.wi_h st It) Fstep Ftan Ffli
    (LidReal.is_fn_of lp _ _ _ LO dm_qs) (LidReal.is_fn_of lp _ _ _ LO dm_sk) (LidReal.is_fn_of lp _ _ _ LO dm_sc) (LidReal.is_fn_of lp _ _ _ LO dm_act) (LidReal.is_fn_of lp _ _ _ LO dm_des)
    (LidReal.is_fn_of lp _ _ _ LO dm_set) (fun m t m1 vr => K UpKit.step_run st m t m1 vr It)) as Q.
  refine (Q _ _ (fun m t m1 vr J E => N_set st m t m1 vr It J E) m t m1 vr I Ev).
  - intros m2 t2 m3 v2 J E. exact (CapLoop.tan_run G Hce pool bco oo Hco O1 O2 (WI st) (Wcu st) (c_i st It) m2 t2 m3 v2 J E).
  - intros m2 d t2 m3 v2 J E. exact (CapLoop.fli_run G Hce pool oo O1 O2 (WI st) (K UpKit.wi_h st It) m2 d t2 m3 v2 J E).
Qed.
End SLOT.
Theorem cap_turn : UpTurn.nat_all WK lp bm bc oc0 SafeB OB.f_cap_set_hitbox -> UpTurn.y_fin WK lp bm bc oc0 SafeB ->
  TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros Ns. refine (UpTurn.up_turn_nt WK NT cap_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq _).
  intros id f If pool bco bcc k0 ls hd bmp bpe bg Hp Hco Hcc Hk Hmp Hpe Hgp. destruct (UpKit.la_ex lp H12) as (la & Hl).
  destruct If as [E | [E | []]]; injection E as <- <-.
  - exact (ini_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
  - exact (lop_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp (Ns _ _ _ _ _ _ _ _ _ Hp Hco Hcc Hk Hmp Hpe Hgp)).
Qed.
End W.
