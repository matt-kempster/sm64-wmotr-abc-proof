(* UpLeaf.v -- callees of the 1-Up in the pole and of the caps: sqrtf, atan2s, approach_s16_symmetric write nothing; obj_turn_toward_object on
   the slot's own yaw writes that cell only. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external object_list_processor behavior_script level_update behavior_data memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require PoleLoop FpuFloor BuddyCalls LidReal TrigNat ObjAlloc.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module MU := SM64.Generated.math_util.
Module AX := SM64.Generated.audio_external.
Lemma dm_atan : (prog_defmap (Ctypes.program_of_program MU.prog)) ! MU._atan2s = Some (Gfun (Ctypes.Internal MU.f_atan2s)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_lku : (prog_defmap (Ctypes.program_of_program MU.prog)) ! MU._atan2_lookup = Some (Gfun (Ctypes.Internal MU.f_atan2_lookup)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_trn : (prog_defmap (Ctypes.program_of_program OH.prog)) ! OB._obj_turn_toward_object = Some (Gfun (Ctypes.Internal OH.f_obj_turn_toward_object)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_pol : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._pole_1up_move_towards_mario = Some (Gfun (Ctypes.Internal OB.f_pole_1up_move_towards_mario)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_step : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._object_step = Some (Gfun (Ctypes.Internal OB.f_object_step)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_air : (prog_defmap (Ctypes.program_of_program OB.prog)) ! OB._one_up_loop_in_air = Some (Gfun (Ctypes.Internal OB.f_one_up_loop_in_air)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap (Ctypes.program_of_program OH.prog)) ! OB._cur_obj_become_tangible = Some (Gfun (Ctypes.Internal OH.f_cur_obj_become_tangible)). Proof. vm_compute. reflexivity. Qed.
Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.

(* ---- 1. callees that write nothing ---- *)
Section LEAF.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Lemma sqr_same : FpuFloor.sqrtf_spec -> forall va m v m', calls G OB._sqrtf va m v m' -> m' = m.
Proof using H12.
  intros Hsq va m v m' (b & fd & t & S & F & H). rewrite (BuddyCalls.sqrtf_res lp b fd H12 S F) in H. inv H.
  match goal with K : external_call _ _ _ _ _ _ _ |- _ => exact (Hsq _ _ _ _ _ _ _ K) end.
Qed.
Lemma apr_same : forall va m v m', calls G OB._approach_s16_symmetric va m v m' -> m' = m.
Proof using H12.
  intros va m v m' (b & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) BuddyCalls.dm_apr _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (TrigNat.quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.
Lemma lku_same : forall va m v m', calls G MU._atan2_lookup va m v m' -> m' = m.
Proof using H12.
  intros va m v m' (b & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) dm_lku _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (TrigNat.quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.
Lemma ata_same : forall va m v m', calls G OB._atan2s va m v m' -> m' = m.
Proof using H12.
  intros va m v m' (b & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) dm_atan _ _ S F) in H.
  pose proof (BuddyCalls.arity _ _ _ _ _ _ _ H) as Ar. destruct va as [| v1 [| v2 [| v3 va]]]; try discriminate Ar. clear Ar S F b fd.
  fstart MU.f_atan2s.
  repeat (ua; try (let C := fresh "C" in intros ? ? C; apply lku_same in C; subst)). all: unfold Post; evs; ua; try reflexivity.
Qed.
End LEAF.

(* ---- 2. obj_turn_toward_object on the slot's own yaw ---- *)
Section TRN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Variables (go pool : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some go.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Variables (J : mem -> Prop) (NEW : block -> Prop).
Hypothesis Jcu : forall m, J m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oo)).
Hypothesis Jy : forall m i m1, J m -> Mem.store Mint32 m pool (oo + 200) (Vint i) = Some m1 -> J m1.
Hypothesis Jal : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ NEW b.
Hypothesis Jfr : forall m b lo hi m1, J m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1.
Let Hco' : Genv.find_symbol G OH._gCurrentObject = Some go := Hco.
Let Fapr : is_fn G OB._approach_s16_symmetric OH.f_approach_s16_symmetric := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) BuddyCalls.dm_apr.
Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
  let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hco) as Q; injection Q as ->; clear Hb;
  pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.
Theorem trn_run : forall m w x t m' vr, J m -> eval_funcall function_entry2 G m (Internal OH.f_obj_turn_toward_object) [Vptr pool (Ptrofs.repr oo); w; Vint (Int.repr 16); x] t m' vr -> J m'.
Proof using All.
  intros m w x t m' vr HJ H.
  refine (fn_wpv G OH.f_obj_turn_toward_object _ m t m' vr (fun _ m2 => J m2) H _). clear H.
  intros e m1 AL. cbn [fn_vars OH.f_obj_turn_toward_object] in AL. inv AL.
  match goal with A : Mem.alloc _ _ _ = (?m2, ?b), AL : alloc_variables _ _ _ _ _ _ |- _ => inv AL; destruct (Jal _ _ _ _ _ HJ A) as (J1 & N1); clear A HJ; rename b into bp end.
  set (Post := retQ _ _).
  assert (PJ : forall o L m2, J m2 -> Post o L m2).
  { intros o L m2 J2. unfold Post, retQ. cbn [fn_return OH.f_obj_turn_toward_object].
    destruct o as [ | | | [ [ro rt] | ] ]; try exact I; [ | apply cst_any; intros _ | ]; intros mf F; change (blocks_of_env G (PTree.set OH._filler (bp, tarray tuchar 4) empty_env)) with [(bp, 0, 4)] in F; cbn [Mem.free_list] in F;
      (destruct (Mem.free m2 bp 0 4) as [m3 |] eqn:Fr; [ injection F as <-; exact (Jfr _ _ _ _ _ J2 N1 Fr) | discriminate F ]). }
  clearbody Post. unfold OH.f_obj_turn_toward_object. cbn [fn_body fn_params]. evs.
  stp. apply wp_switch; [ exact Hcenv | ]; evs. intros n En. assert (n = 16) as -> by (vm_compute in En; injection En as <-; reflexivity). clear En.
  unfold select_switch. cbn [select_switch_case select_switch_default].
  destruct (zeq 15 16) as [E | _]; [ discriminate E | ]. destruct (zeq 18 16) as [E | _]; [ discriminate E | ]. destruct (zeq 16 16) as [_ | E]; [ | destruct (E eq_refl) ]. cbn [seq_of_labeled_statement].
  ua. intros r1 m3 C. apply (ata_same lp H12) in C. subst m3. evs. sany. repeat stp. cbn [outcome_switch]. evs. pose proof (Jcu _ J1) as Lc.
  repeat stp. cur Lc. repeat (apply wp_seq; evs). sany. sany. repeat first [ stp | apply cst_any; intros ?; evs ].
  intros r3 m3 C. pose proof (apr_same lp H12 _ _ _ _ C) as E. subst m3. destruct C as (bf & fd & t1 & S1 & S2 & EV). rewrite (Fapr _ _ S1 S2) in EV.
  pose proof (PoleLoop.apr_ret G Hcenv _ _ _ _ _ EV) as (i3 & ->). clear EV S1 S2 bf fd t1. evs.
  repeat stp. cur Lc. repeat stp. split; [ reflexivity | ]. intros m3 S. change (Int.signed (Int.repr 16)) with 16 in S. ofs S.
  match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + 200) in S by lia end. pose proof (Jy _ _ _ J1 S) as J2. repeat stp. exact (PJ _ _ _ J2).
Qed.
End TRN.
