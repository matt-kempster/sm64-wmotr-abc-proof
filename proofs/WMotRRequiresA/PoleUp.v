(* PoleUp.v -- bhvHidden1UpInPole's turn from y_fin alone (UpTurn.up_turn_nt with both natives' statements). *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external object_list_processor behavior_script level_update behavior_data memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal MarioModel.MathGeomGated.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLists ObjLoop ObjPhase ClearKeep FpuFloor FpWalk BuddyFit BuddyCalls LidReal CoinRun NativeRun NativeBulk TrigNat ObjAlloc NonTerWalk TurnRow UpNat WalkLoop UpTurn UpKit PoleLoop UpLeaf.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module MU := SM64.Generated.math_util.
Module AX := SM64.Generated.audio_external.
Lemma dm_pol : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._pole_1up_move_towards_mario = Some (Gfun (Ctypes.Internal OB.f_pole_1up_move_towards_mario)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_step : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._object_step = Some (Gfun (Ctypes.Internal OB.f_object_step)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_fli : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._obj_flicker_and_disappear = Some (Gfun (Ctypes.Internal OB.f_obj_flicker_and_disappear)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_air : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._one_up_loop_in_air = Some (Gfun (Ctypes.Internal OB.f_one_up_loop_in_air)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap (Ctypes.program_of_program OH.prog)) ! OB._cur_obj_become_tangible = Some (Gfun (Ctypes.Internal OH.f_cur_obj_become_tangible)). Proof. vm_compute. reflexivity. Qed.
Notation WK := behavior_data._bhvHidden1UpInPole.
Notation NT := [(OB._bhv_1up_common_init, OB.f_bhv_1up_common_init); (OB._bhv_1up_hidden_in_pole_loop, OB.f_bhv_1up_hidden_in_pole_loop)].
Lemma pole_in : In (WK, NT) UpTurn.SCRS. Proof. left. reflexivity. Qed.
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
Notation K X := (X WK NT pole_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk0 bmp bpe bg Hmp Hpe Hgp).
Notation evf := (eval_funcall function_entry2 G).
Let O1 : 0 <= oo := UpKit.o1 k0 Hk0.
Let O2 : oo + 608 <= 4294967295 := UpKit.o2 k0 Hk0.
Lemma trn_kp : forall st, In st vm_tab -> forall m w x t m1 vr, WI st m ->
  evf m (Ctypes.Internal OH.f_obj_turn_toward_object) [Vptr pool (Ptrofs.repr oo); w; Vint (Int.repr 16); x] t m1 vr -> WI st m1.
Proof using All.
  intros st It m w x t m1 vr I Ev. destruct (K UpKit.wi_j st m I) as (nb & Jm). apply (K UpKit.j_wi st nb m1).
  exact (UpLeaf.trn_run lp H12 bco pool oo Hco O1 O2 (UpKit.J WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg st nb) (fun b => Ple nb b)
    (UpKit.j_cu WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg st nb)
    (fun m i m1 Jm S => K UpKit.j_cell st (UpKit.tst st It) nb m Mint32 200 (Vint i) m1 Jm eq_refl eq_refl (fun P => Logic.I) S)
    (K UpKit.j_al st (UpKit.tst st It) nb) (K UpKit.j_fr st (UpKit.tst st It) nb) m w x t m1 vr Jm Ev).
Qed.
Theorem lop_ok : nat_ok OB.f_bhv_1up_hidden_in_pole_loop.
Proof using All.
  intros st m t m1 vr It I Ev.
  destruct (BuddyFit.sym_ex lp mario.prog mario._gSineTable (linked12_LO_mario lp H12) ltac:(vm_compute; reflexivity)) as (bs & Sb).
  pose proof (linked12_LO_obj_behaviors lp H12) as LO. pose proof (linked12_LO_object_helpers lp H12) as LH.
  pose proof (LidReal.Hcs lp H12) as Hce. pose proof (fun m => fun J => K UpKit.sin_w st m bs J Sb) as Wsin.
  pose proof (LidReal.is_fn_of lp _ _ _ LO dm_step) as Fstep. pose proof (LidReal.is_fn_of lp _ _ _ LH LidReal.dm_so) as Fspw.
  pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_audio_external lp H12) CoinRun.dm_ps) as Fsnd. pose proof (LidReal.is_fn_of lp _ _ _ LO UpNat.dm_upi) as Fint.
  pose proof (LidReal.is_fn_of lp _ _ _ LO UpNat.dm_vis) as Fvis. pose proof (LidReal.is_fn_of lp _ _ _ LO dm_air) as Fair.
  pose proof (LidReal.is_fn_of lp _ _ _ LH dm_tan) as Ftan. pose proof (LidReal.is_fn_of lp _ _ _ LO dm_fli) as Ffli.
  pose proof (fun m t m1 vr => K UpKit.step_run st m t m1 vr It) as Rstep. pose proof (fun m b t m1 vr => K UpKit.spark_run st m b t m1 vr It) as Rspw.
  pose proof (fun m i b t m1 vr => K UpKit.snd_kp st m i b t m1 vr It) as Rsnd. pose proof (fun m t m1 vr => K UpKit.int_kp st m t m1 vr It) as Rint.
  pose proof (fun m d t m1 vr => K UpKit.vis_kp st m d t m1 vr It) as Rvis.
  pose proof (UpKit.wi_cu WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd Hk0 bmp bpe bg st) as Wcu.
  pose proof (K UpKit.wi_i st It) as Wi. pose proof (K UpKit.wi_fl st It) as Wf. pose proof (K UpKit.wi_h st It) as Wh.
  pose proof (WalkLoop.air_run G Hce pool bco bs oo Hco Sb O1 O2 (WI st) Wcu Wsin Wi Wf Wh Fstep Fspw Fsnd Fint Fvis Fair Ftan Ffli Rstep Rspw Rsnd Rint Rvis) as Rair.
  pose proof (WalkLoop.tan_run G Hce pool bco bs oo Hco Sb O1 O2 (WI st) Wcu Wsin Wi Wf Wh Fstep Fspw Fsnd Fint Fvis Fair Ftan Ffli Rstep Rspw Rsnd Rint Rvis) as Rtan.
  exact (PoleLoop.loop_run G Hce pool bco bs oo Hco Sb O1 O2 (WI st) Wcu Wsin Wi Wf Wh Fstep Fspw Fsnd Fint Fair Ftan Rstep Rspw Rsnd Rint
    (LidReal.is_fn_of lp _ _ _ LO dm_pol) (LidReal.is_fn_of lp _ _ _ LH BuddyCalls.dm_apr) (LidReal.is_fn_of lp _ _ _ LH UpLeaf.dm_trn) Rair Rtan
    (UpLeaf.sqr_same lp H12 Hsq) (UpLeaf.ata_same lp H12) (UpLeaf.apr_same lp H12) (trn_kp st It) m t m1 vr I Ev).
Qed.
End SLOT.
Theorem pole_all : forall id f, In (id, f) NT -> UpTurn.nat_all WK lp bm bc oc0 SafeB f.
Proof using All.
  intros id f If pool bco bcc k0 ls hd bmp bpe bg Hp Hco Hcc Hk Hmp Hpe Hgp. destruct (UpKit.la_ex lp H12) as (la & Hl).
  destruct If as [E | [E | []]]; injection E as <- <-.
  - exact (UpKit.ini_ok WK NT pole_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
  - exact (lop_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
Qed.
Theorem pole_turn : UpTurn.y_fin WK lp bm bc oc0 SafeB -> TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All. exact (UpTurn.up_turn_nt WK NT pole_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pole_all). Qed.
End W.
