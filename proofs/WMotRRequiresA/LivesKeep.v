(* LivesKeep.v -- gMarioStates[0].numLives (byte 173): no clause of the object phase's invariant reads it *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Maps Clight.
From SM64.Generated Require object_list_processor level_update mario platform_displacement surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal Generic.ClosedMem AGates.
From SM64.Proofs Require NoAImpliesNoFlyTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjWorld LevelWalk LevelKeep PollKeep ClearKeep RenderKeep StepFree.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Section LIVES.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_syms : SpawnInit.SafeB_syms_ok lp SafeB.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  Theorem lives_keep : forall g g1 i, Pobjc g -> Mem.store Mint8signed g bm 173 (Vint i) = Some g1 -> Pobjc g1 /\ StepFree.sfr G g g1.
  Proof.
    intros g g1 i (Ok & Hphi & HD & Hpl & _ & How) S.
    assert (Hi : forall x, 173 <= x < 173 + size_chunk Mint8signed -> 168 <= x < 170 \/ x = 173) by (cbn [size_chunk]; intros x Hx; lia).
    destruct (LevelWalk.bm_cell_store lp bm bc0 oc0 SafeB HSafeB_syms (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc0 oc0 Hbm_sym Hbc_sym Hoc0)
                [] g Mint8signed 173 (Vint i) g1 g S Hi eq_refl (conj Ok (LevelWalk.fx_refl lp bm [] g))) as (Ok1 & Fx).
    assert (Cl : LevelWalk.cl_rel G g g1).
    { intros f (F & I) Sy. exists f. split; [ intros x b' d E; exact E | split; [ | exact Sy ] ]. destruct (f bm) as [[b' d] |] eqn:Ed; [ | destruct (Sy _ _ Hbm_sym Ed) ].
      destruct (closed_flat f g bm _ d (conj F I) Ed) as (-> & ->). exact (store_mapped_closed f g _ bm 173 _ g1 (conj F I) Ed (Val.inject_int f i) S). }
    pose proof Hphi as (_ & _ & _ & _ & _ & _ & Hl).
    assert (P1 : RenderKeep.phiw lp bm g1).
    { apply (LevelKeep.lvl_keeps_core lp bm Hbm_sym [] (fun _ H => False_ind _ H) eq_refl g g1 Hphi Fx Cl (RenderKeep.phiw_surf_apart lp bm [] g Hphi)).
      exact (PollKeep.lvl_w_fx0 lp bm Hbm_sym [] g g1 (fun _ H => False_ind _ H) Fx Hl). }
    split.
    - split; [ exact Ok1 | split; [ exact P1 | split; [ | split; [ | split; [ exact (RenderKeep.phiw_surf_apart lp bm _ g1 P1) | ] ] ] ] ].
      + rewrite <- HD. unfold a_down_real. rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; left; change (size_chunk Mptr) with 4; lia).
        destruct (Mem.load Mptr g bm 156) as [v |] eqn:E; [ | reflexivity ]. destruct v; try reflexivity.
        destruct Ok as (_ & _ & (_ & _ & R2 & _)). destruct (R2 _ _ E) as (-> & _).
        rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ reflexivity | left ]. intros ->. refine (Genv.global_addresses_distinct G _ Hbc_sym Hbm_sym eq_refl). vm_compute. discriminate.
      + refine (ClearKeep.ps_map lp _ _ Hpl _). exact (LevelKeep.fx_plat_still lp bm Hbm_sym [] g g1 eq_refl eq_refl Fx).
      + exact (PollKeep.fx_obj_w lp bm Hbm_sym [] g g1 (fun _ _ => eq_refl) eq_refl (fun _ _ => eq_refl) Fx How).
    - exact (StepFree.sfr_store lp bm g g1 _ _ bm _ _ Hphi Hbm_sym ltac:(vm_compute; reflexivity) S).
  Qed.
End LIVES.
