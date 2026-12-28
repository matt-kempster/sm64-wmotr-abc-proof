(* ======================================================================= *)
(* NativeRunTab.v -- the table NativeRun's checker is run on, and the sites  *)
(* it clears (GOAL 2 objects).                                               *)
(*   so_par     spawn_object runs only with a pointer as parent              *)
(*   good_so    spawn_object's contract, from NativeSpawn.spawn_step         *)
(*   ENTS       the bodies, callees first; ents_ok: all accepted (computed)  *)
(*   run_keep   native_res_on at NativeSweep.spawn_sites                     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily NvTab
  ObjInv ObjCensus SpawnRow StepFree NativeSweep NativeSpawn NativeRun.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Import NativeRun.

(* ---- spawn_object's parent is a pointer ---- *)
Section PAR.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Ltac go := repeat first [ exact I | stp | progress evs | (let E := fresh "E" in intros E; discriminate E) | (apply cst_any; intro) | lazymatch goal with |- forall (_ : val) (_ : mem), _ => fail | |- forall _ : val, _ => intro end ].
  Lemma cp_np : forall m vd i t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos) [vd; Vint i] t m' vr -> False.
  Proof using Hcenv. intros m vd i t m' vr H. fstart OH.f_obj_copy_pos. go. all: match goal with |- ?g => idtac "LEFT" g end. Qed.
  Lemma cpa_np : forall m vd i t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos_and_angle) [vd; Vint i] t m' vr -> False.
  Proof using H12 Hcenv.
    intros m vd i t m' vr H. pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cp) as F.
    fstart OH.f_obj_copy_pos_and_angle. go. callee F m1 E1. destruct (cp_np _ _ _ _ _ _ E1).
  Qed.
  Lemma so_np : forall m vp mdl vs t m' vr, eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [vp; mdl; vs] t m' vr ->
    (forall b o, vp <> Vptr b o) -> False.
  Proof using H12 Hcenv.
    intros m vp mdl vs t m' vr H N.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as F1.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa) as F2.
    destruct vp as [ | i | i | f | f | b o ]; [ .. | exact (N b o eq_refl) ];
      (fstart OH.f_spawn_object; go; callee F1 m1 E1; go; callee F2 m2 E2; destruct (cpa_np _ _ _ _ _ _ E2)).
  Qed.
End PAR.

(* ---- the table: callees first ---- *)
Definition ENT := (ident * function * (list kd * kd))%type.
Definition ENTS1 : list ENT :=
  [ (BS._random_u16, BS.f_random_u16, ([], KI));
    (BS._random_float, BS.f_random_float, ([], KI));
    (SCO._find_water_level, SCO.f_find_water_level, ([KA; KA], KI));
    (OH._obj_mark_for_deletion, OH.f_obj_mark_for_deletion, ([KO], KA));
    (OH._obj_scale_xyz, OH.f_obj_scale_xyz, ([KO; KA; KA; KA], KA));
    (OH._obj_scale, OH.f_obj_scale, ([KO; KA], KA));
    (OH._cur_obj_scale, OH.f_cur_obj_scale, ([KA], KA));
    (OH._obj_set_parent_relative_pos, OH.f_obj_set_parent_relative_pos, ([KO; KA; KA; KA], KA));
    (OH._obj_translate_xyz_random, OH.f_obj_translate_xyz_random, ([KO; KA], KA));
    (OH._obj_translate_xz_random, OH.f_obj_translate_xz_random, ([KO; KA], KA));
    (OH._obj_scale_random, OH.f_obj_scale_random, ([KO; KA; KA], KA));
    (BA._scale_bubble_sin, BA.f_scale_bubble_sin, ([], KA));
    (OH._cur_obj_has_model, OH.f_cur_obj_has_model, ([KA], KI));
    (OH._try_to_spawn_object, OH.f_try_to_spawn_object, ([KA; KA; KO; KM; KS], KO));
    (OH._cur_obj_spawn_particles, OH.f_cur_obj_spawn_particles, ([KA], KA));
    (BA._spawn_mist_particles_variable, BA.f_spawn_mist_particles_variable, ([KA; KA; KA], KA));
    (BA._bhv_coin_sparkles_init, BA.f_bhv_coin_sparkles_init, ([], KI)) ].
(* the natives: site, body *)
Definition NATS : list (ident * nat * ident * function) :=
  [ (behavior_data._bhvLeafParticleSpawner, 2%nat, BA._bhv_snow_leaf_particle_spawn_init, BA.f_bhv_snow_leaf_particle_spawn_init);
    (behavior_data._bhvTriangleParticleSpawner, 5%nat, BA._bhv_punch_tiny_triangle_init, BA.f_bhv_punch_tiny_triangle_init);
    (behavior_data._bhvHorStarParticleSpawner, 5%nat, BA._bhv_pound_tiny_star_particle_init, BA.f_bhv_pound_tiny_star_particle_init);
    (behavior_data._bhvVertStarParticleSpawner, 5%nat, BA._bhv_tiny_star_particles_init, BA.f_bhv_tiny_star_particles_init);
    (behavior_data._bhvPlungeBubble, 4%nat, BA._bhv_water_waves_init, BA.f_bhv_water_waves_init);
    (behavior_data._bhvFireParticleSpawner, 7%nat, BA._bhv_flame_mario_loop, BA.f_bhv_flame_mario_loop);
    (behavior_data._bhvSmallWaterWave, 20%nat, BA._bhv_small_water_wave_loop, BA.f_bhv_small_water_wave_loop);
    (behavior_data._bhvGoldenCoinSparkles, 4%nat, BA._bhv_golden_coin_sparkles_loop, BA.f_bhv_golden_coin_sparkles_loop);
    (behavior_data._bhvOrangeNumber, 7%nat, OB._bhv_orange_number_loop, OB.f_bhv_orange_number_loop);
    (behavior_data._bhvYellowCoin, 6%nat, BA._bhv_yellow_coin_loop, BA.f_bhv_yellow_coin_loop);
    (behavior_data._bhvStarKeyCollectionPuffSpawner, 5%nat, OB._bhv_star_key_collection_puff_spawner_loop, OB.f_bhv_star_key_collection_puff_spawner_loop);
    (behavior_data._bhvSparkleSpawn, 3%nat, BA._bhv_sparkle_spawn_loop, BA.f_bhv_sparkle_spawn_loop);
    (behavior_data._bhvSmallParticle, 6%nat, BA._bhv_particle_loop, BA.f_bhv_particle_loop);
    (behavior_data._bhvWaterDroplet, 4%nat, BA._bhv_water_droplet_loop, BA.f_bhv_water_droplet_loop) ].
Definition CE := prog_comp_env BA.prog.
Definition T0 : ctab := [(OH._spawn_object, ([KO; KM; KS], KO))].
Fixpoint tab_run (T : ctab) (l : list ENT) : list bool * ctab :=
  match l with
  | [] => ([], T)
  | (f, fn, (ks, rk)) :: l' => let b := chk_fun CE T fn ks rk in
      let '(bs, T') := tab_run (if b then (f, (ks, rk)) :: T else T) l' in (b :: bs, T')
  end.
(* the site's script: no ring 12 script, no terrain-stage script, none that obj_w pins *)
Definition fam_ok (s : ident) : bool :=
  negb (existsb (Pos.eqb s) BhvStep.sp_scripts) && negb (mem_i s ObjCensus.live12) && negb (mem_i s [OW.BOXS; OW.LIDS; OW.COINF]).
Definition T1 : ctab := Eval vm_compute in snd (tab_run T0 ENTS1).
Goal True.
  let x := eval vm_compute in (fst (tab_run T0 ENTS1)) in idtac "ENTS1" x.
  let x := eval vm_compute in (map (fun n => let '(s, i, f, fn) := n in (chk_fun CE T1 fn [] KA, fam_ok s)) NATS) in idtac "NATS" x.
  let x := eval vm_compute in (flat_map (fun e => let '(f, fn, (ks, rk)) := e in if chk_fun CE T1 fn ks rk then [] else
     let '(so, si) := all_sorts T1 fn ks in (f, map fst (fn_vars fn), length ks, so, si) :: nil) ENTS1) in idtac "BAD" x.
  exact I.
Qed.
