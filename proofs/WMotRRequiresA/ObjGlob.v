(* ObjGlob.v -- the globals object_step writes besides ObjFrame.allow_n (sObjFloor, gGfxPoolEnd, the gfx pool): no clause of the
   object phase's invariant reads them; what is stored there may be floats and pointers of NvTab.PVr. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Maps Clight.
From SM64.Generated Require object_list_processor level_update mario platform_displacement surface_load surface_collision obj_behaviors memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal Generic.ClosedMem AGates.
From SM64.Proofs Require NoAImpliesNoFlyTwelve SpawnInit NoAImpliesNoFlyLinked MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FfWorld ObjWorld LevelWalk LevelKeep PollKeep ClearKeep RenderKeep StepFree BhvStep BhvVM NvTab SpawnPc ObjExit ObjRows.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Definition xg : list ident :=
  [obj_behaviors._sObjFloor; memory._gGfxPoolEnd; buffers._gGfxPools; surface_collision._gFindFloorIncludeSurfaceIntangible;
   surface_collision._gNumFindFloorMisses; surface_collision._gNumCalls].
Definition off (l : list ident) : bool := forallb (fun x => negb (existsb (Pos.eqb x) l)) xg.
Lemma off_in : forall l, off l = true -> forall id, In id l -> existsb (Pos.eqb id) xg = false.
Proof.
  intros l H id I. destruct (existsb (Pos.eqb id) xg) eqn:E; [ exfalso | reflexivity ]. apply existsb_exists in E as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
  pose proof (proj1 (forallb_forall _ _) H id Ix) as K. cbv beta in K. apply negb_true_iff in K.
  assert (T : existsb (Pos.eqb id) l = true) by (apply existsb_exists; exists id; exact (conj I (Pos.eqb_refl id))). congruence.
Qed.
Lemma off_x : forall l, off l = true -> forall id, In id xg -> existsb (Pos.eqb id) l = false.
Proof. intros l H id I. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) H id I)). Qed.
Lemma o_ow : off PollKeep.ow_ids = true. Proof. vm_compute. reflexivity. Qed.
Lemma o_scr : off (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) = true. Proof. vm_compute. reflexivity. Qed.
Lemma o_core : off RenderKeep.core_ids = true. Proof. vm_compute. reflexivity. Qed.
Lemma o_lvl : off FfWorld.lvl_rd_ids = true. Proof. vm_compute. reflexivity. Qed.
Lemma o_misc : off SpawnPc.misc_ids = true. Proof. vm_compute. reflexivity. Qed.
Lemma o_sfr : off StepFree.sfr_ids = true. Proof. vm_compute. reflexivity. Qed.
Section GL.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_syms : SpawnInit.SafeB_syms_ok lp SafeB.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation Xb := (fun b => exists id, In id xg /\ Genv.find_symbol G id = Some b).
  Variables g g1 : mem.
  Hypothesis HP : Pobjc g.
  Hypothesis U : Mem.unchanged_on (fun b _ => Mem.valid_block g b /\ ~ Xb b) g g1.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.

  Lemma LG : forall b, ~ Xb b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b N ch z. destruct (plt b (Mem.nextblock g)) as [V | V].
    - exact (Mem.load_unchanged_on_1 _ g g1 ch b z U V (fun _ _ => conj V N)).
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E. exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.
  Lemma nX : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) xg = false -> ~ Xb b.
  Proof.
    intros id b S E (x & I & Sx). pose proof (Genv.genv_vars_inj _ _ _ S Sx) as <-.
    assert (T : existsb (Pos.eqb id) xg = true) by (apply existsb_exists; exists id; exact (conj I (Pos.eqb_refl id))). congruence.
  Qed.
  Lemma LM : forall id b, Genv.find_symbol G id = Some b -> In id SpawnPc.misc_ids -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof. intros id b S I. exact (LG b (nX id b S (off_in _ o_misc id I))). Qed.
  Lemma gl_lc : NvTab.LC lp g SafeB.
  Proof.
    destruct HP as ((_ & _ & M) & _). split; [ exact (NvTab.gsv_safe lp SafeB HSafeB_syms) | split; [ exact HSafeB_scr | split ] ].
    - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g M).
    - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' M Hb L).
  Qed.
  Lemma gl_fx : LevelWalk.fx lp bm xg g g1.
  Proof.
    split; [ | split ].
    - refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z N V. split; [ exact V | ]. intros X. apply N. left. exact X.
    - intros b o k p V. split; intros H; [ exact (proj2 (proj1 NV b o k p V) H) | exact (proj1 (proj1 NV b o k p V) H) ].
    - intros b o k p V H. apply V. apply Mem.perm_valid_block in H. unfold Mem.valid_block in *. rewrite NB in H. exact H.
  Qed.
  Lemma gl_cl : LevelWalk.cl_rel G g g1.
  Proof.
    intros f Hcl Hsy. exists f. split; [ intros x b' d E; exact E | split; [ | exact Hsy ] ].
    pose (S := fun b : block => f b <> None).
    assert (HS : NvTab.LC lp g S).
    { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
      - intros b Hb'. unfold S in Hb'. destruct (f b) as [[b1 d] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ Hcl E).
      - intros b ofs b' o' Hb' L. exact (closed_load f g Mptr b _ _ Hcl Hb' L). }
    exact (ObjExit.nvB_closed S f g g1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) NV) NB (fun b H => H)).
  Qed.
  Lemma gl_lvl : FfWorld.lvl_w G g1.
  Proof. destruct HP as (_ & (_ & _ & _ & _ & _ & _ & Hl) & _). exact (PollKeep.lvl_w_fx0 lp bm Hbm_sym xg g g1 (off_x _ o_lvl) gl_fx Hl). Qed.
  Lemma gl_ok : NoAImpliesNoFlyLinked.mem_ok_lp bm (MWF_real lp bm bc0 oc0 SafeB) g1.
  Proof.
    destruct HP as ((Hv & Hnt & M) & _). pose proof (LM _ _ Hbm_sym ltac:(cbn; tauto)) as LBM.
    assert (Hbc_bm : bc0 <> bm) by (refine (Genv.global_addresses_distinct G _ Hbc_sym Hbm_sym); vm_compute; discriminate).
    split; [ unfold Mem.valid_block; rewrite NB; exact Hv | split ].
    - intros v L. rewrite LBM in L. exact (Hnt v L).
    - apply (MWF_real_transfer lp bm bc0 oc0 SafeB Hbc_bm g g1); [ | | | | | exact M ].
      + intros b H. unfold Mem.valid_block. rewrite NB. exact H.
      + intros v L. rewrite LBM in L. exact (mwf_real_inp lp bm bc0 oc0 SafeB g M v L).
      + intros ch x ofs v Hx L.
        destruct Hx as [ (-> & _) | [ -> | [ H | [ H | [ H | [ (gid & Hkt & H) | H ] ] ] ] ] ].
        * rewrite LBM in L. exact L.
        * rewrite (LM _ _ Hbc_sym) in L by (cbn; tauto). exact L.
        * rewrite (LM _ _ H) in L by (cbn; tauto). exact L.
        * rewrite (LM _ _ H) in L by (cbn; tauto). exact L.
        * rewrite (LM _ _ H) in L by (cbn; tauto). exact L.
        * rewrite (LM _ _ H) in L; [ exact L | ]. unfold SpawnPc.misc_ids. apply in_or_app. right. exact (MtxfBody.mem_id_In _ _ Hkt).
        * rewrite (LM _ _ H) in L by (cbn; tauto). exact L.
      + apply (BhvStep.closed_nvB SafeB SafeB g g1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB gl_lc) NV) (fun b H => H)).
        * exact (proj1 (proj2 (proj2 gl_lc))).
        * exact (proj2 (proj2 (proj2 gl_lc))).
      + intros _. exact (FfWorld.lvl_w_aud G g1 gl_lvl).
  Qed.
  Theorem gl_keep : Pobjc g1 /\ StepFree.sfr G g g1.
  Proof.
    pose proof HP as (Ok & Hphi & HD & Hpl & _ & How).
    assert (P1 : RenderKeep.phiw lp bm g1)
      by exact (LevelKeep.lvl_keeps_core lp bm Hbm_sym xg (off_x _ o_core) eq_refl g g1 Hphi gl_fx gl_cl (RenderKeep.phiw_surf_apart lp bm xg g Hphi) gl_lvl).
    split.
    - split; [ exact gl_ok | split; [ exact P1 | split; [ | split; [ | split; [ exact (RenderKeep.phiw_surf_apart lp bm _ g1 P1) | ] ] ] ] ].
      + rewrite <- HD. unfold a_down_real. rewrite (LM _ _ Hbm_sym) by (cbn; tauto).
        destruct (Mem.load Mptr g bm 156) as [v |] eqn:E; [ | reflexivity ]. destruct v; try reflexivity.
        destruct Ok as (_ & _ & (_ & _ & R2 & _)). destruct (R2 _ _ E) as (-> & _). rewrite (LM _ _ Hbc_sym) by (cbn; tauto). reflexivity.
      + refine (ClearKeep.ps_map lp _ _ Hpl _). exact (LevelKeep.fx_plat_still lp bm Hbm_sym xg g g1 eq_refl eq_refl gl_fx).
      + exact (PollKeep.fx_obj_w lp bm Hbm_sym xg g g1 (off_in _ o_ow) eq_refl (off_in _ o_scr) gl_fx How).
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K. apply LG. intros (id & I & S).
      exact (StepFree.kb_ne G id b S (off_x _ o_sfr id I) b K eq_refl).
  Qed.
End GL.
