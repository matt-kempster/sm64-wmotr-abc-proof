(* StepNv.v -- object_step's callees store into old blocks only pointers that aim into every load-closed set (step_nv):    *)
(* CouNv's grades for them, without the script cursor and gMarioObject.                                                   *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs ClightBigstep Memory Maps Globalenvs Events Linking.
From SM64.Generated Require memory object_helpers obj_behaviors mario math_util level_update surface_collision.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require BhvStep FpuFloor NvTab SpawnNv NvWalk CouPerm CouNv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition IDS : list (ident * nat) := [(obj_behaviors._obj_find_wall, 5%nat); (memory._alloc_display_list, 1%nat); (math_util._mtxf_align_terrain_normal, 4%nat);
  (obj_behaviors._turn_obj_away_from_steep_floor, 4%nat); (obj_behaviors._obj_update_pos_vel_xz, 0%nat)].
Definition NEED : list ident := surface_collision._find_wall_collisions_from_list :: surface_collision._find_wall_collisions :: obj_behaviors._turn_obj_away_from_surface
  :: math_util._atan2s :: math_util._atan2_lookup :: math_util._vec3f_set :: math_util._vec3f_normalize :: math_util._vec3f_cross :: map fst IDS.
Definition ENTS : list CouNv.ent := Eval vm_compute in filter (fun e : CouNv.ent => mem_id (snd (fst (fst e))) NEED) CouNv.ENTS.
Definition T : list NvWalk.nent := map (fun e : CouNv.ent => let '(n, i, r, gl) := e in (CouNv.prg n, i, r, gl)) ENTS.
Lemma t_ok : NvWalk.tab_ok NvTab.gsv [] NvWalk.vt0 T = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ids_in : forallb (fun x => existsb (fun e : NvWalk.went => Pos.eqb (fst (fst e)) (fst x) && forallb (Nat.eqb 1) (snd e) && Nat.eqb (List.length (snd e)) (snd x)) (NvWalk.vt_of NvWalk.vt0 T)) IDS = true.
Proof. vm_compute. reflexivity. Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables bms bmp : block.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Definition EN (m : mem) : Prop := Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero) /\ exists n, Mem.load Mint32 m bms 12 = Some (Vint n).
Lemma ga1 : forall S gl vs, forallb (Nat.eqb 1) gl = true -> (List.length vs <= List.length gl)%nat -> NvWalk.GA S bms gl vs.
Proof.
  intros S gl. induction gl as [| g gl IH]; intros [| v vs] H L; cbn in L; try exact I; [ lia | ].
  cbn [forallb] in H. apply andb_prop in H as (E & H). apply Nat.eqb_eq in E. subst g. split; [ exact I | exact (IH vs H ltac:(lia)) ].
Qed.
Theorem step_nv : forall id b fd m vs t m' v S0, In (id, List.length vs) IDS -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd vs t m' v -> NvTab.LC lp m S0 -> EN m -> BhvStep.nvB (NvTab.PVr lp m) m m'.
Proof.
  intros id b fd m vs t m' v S0 I S F H L0 (E1 & n & E2).
  assert (Vp : forall b0 z w, Mem.load Mint32 m b0 z = Some w -> Plt b0 (Mem.nextblock m)) by (intros b0 z w L; exact (BhvStep.valid_of_load _ _ _ _ _ L)).
  apply (NvTab.nvB_all lp m m' S0 L0). intros Q L. apply SpawnNv.NI_nvB.
  pose proof (proj1 (forallb_forall _ _) ids_in _ I) as X. cbv beta in X. apply existsb_exists in X as ([[f r] gl] & Hin & X). apply andb_prop in X as (X & Gl). apply andb_prop in X as (X & G1). apply Nat.eqb_eq in Gl.
  apply Pos.eqb_eq in X. cbn [fst snd] in X, Gl, G1. subst f.
  assert (Gd : NvWalk.vt_good lp Q [] bmp bms (NvWalk.vt_of NvWalk.vt0 T)).
  { refine (NvWalk.tab_sound lp H12 Q NvTab.gsv [] (proj1 L) bmp bms Hmp T NvWalk.vt0 _ (NvWalk.vt0_good lp H12 Hsq Q [] bmp bms) t_ok).
    apply Forall_forall. intros e He. unfold T in He. apply in_map_iff in He as ([[[k i] r0] gl0] & <- & _). cbn [fst]. unfold CouNv.prg.
    destruct (nth_error CouPerm.TB k) as [p |] eqn:E; [ exact (proj1 (Forall_forall _ _) (CouPerm.tb_lo lp H12) p (nth_error_In _ _ E)) | exact (linked12_LO_memory lp H12) ]. }
  destruct L as (_ & _ & L3 & L4).
  refine (proj1 (Gd id r gl Hin b fd S F m m vs t m' v H _ _ (SpawnNv.NI_refl Q m))).
  - exact (ga1 Q gl vs G1 ltac:(lia)).
  - split; [ exact (conj L3 L4) | split; [ intros x b0 X1; discriminate X1 | split; [ exact (conj (Vp _ _ _ E1) E1) | split; [ exact (Vp _ _ _ E2) | ] ] ] ].
    intros w Lw b' o' ->. congruence.
Qed.
End S.
