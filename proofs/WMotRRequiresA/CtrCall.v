(* ===================================================================== *)
(* CtrCall (GOAL 2): one cur_obj_update of a listed terrain slot, from the  *)
(* objects-phase invariant.                                                 *)
(*   pool_valid  the surface pools' block is valid                          *)
(*   call_ctr    the counter grows by at most the slot's budget, and a box  *)
(*               or lid slot ends with collisionData = its own mesh         *)
(* Used by ObjStep.cou_step_g (coll_set at the update's exit) and CtrRow.   *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script behavior_actions surface_load object_list_processor area wmotr_level_data mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus PreKeep ClearKeep FfComplete FloorExec FloorList ObjKit BhvStep BhvVM TerCtrCensus ObjLoop ObjAlloc TabDef FfWorld SpawnNv EnvSwap PostWalk WMotRLevel RenderAnim PollKeep.
From SM64.Proofs.WMotRRequiresA Require SurfXf LinkWalk LinkBox CtrObj CtrLocm CtrCell CtrBox CtrLid
  CtrCou CtrLoop CtrClosed.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Import CtrLoop.
Module OW := ObjWorld.
Module BO := behavior_actions.
Module BS := behavior_script.
Module OLP := object_list_processor.
Module SL := surface_load.
Module LW := LinkWalk.
Module LB := LinkBox.
Module CB := CtrBox.
Module CL := CtrLid.
Module BV := BhvStep.
Module RA := RenderAnim.
Import BhvVM.
Local Opaque vm_tab TerCtrCensus.ter_states.


(* one call: helpers ObjStep shares (its Notations) *)
Lemma dm_bcc : exists gd, (prog_defmap BS.prog) ! BS._gCurBhvCommand = Some gd.
Proof.
  destruct ((prog_defmap BS.prog) ! BS._gCurBhvCommand) as [gd|] eqn:E;
    [ exists gd; reflexivity | vm_compute in E; discriminate E ].
Qed.
Lemma dm_sb : exists gd, (prog_defmap BS.prog) ! BS._gRandomSeed16 = Some gd.
Proof.
  destruct ((prog_defmap BS.prog) ! BS._gRandomSeed16) as [gd|] eqn:E;
    [ exists gd; reflexivity | vm_compute in E; discriminate E ].
Qed.
(* slot k runs x exactly when its VM state's script is x *)
Lemma runs_Vo : forall lp pool k m st x, BhvStep.Vo lp pool (k * OW.OSZ) m st ->
  (OW.runs (lp_ge lp) pool m k x = true <-> v_s st = x).
Proof.
  intros lp pool k m st x ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite SM64.Proofs.Interp.CMem.load_eq, L. unfold OW.sym_is.
  split.
  - destruct (Genv.find_symbol (lp_ge lp) x) as [b'|] eqn:E; [ | discriminate ].
    intros Eb. apply Pos.eqb_eq in Eb. subst b'. eapply Genv.genv_vars_inj; eassumption.
  - intros <-. rewrite Hb. exact (Pos.eqb_refl b).
Qed.
(* END_LOOP comes after LOAD_COLLISION_DATA in all three scripts *)
Lemma op9_4 : forallb (fun st => implb (op_of st =? 9) (Nat.leb 4 (v_i st))) TS = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. The pool block is valid.                                              *)
(* The death plane is on every static cell (FloorExec.Wff's dp_lists), so   *)
(* a static head is a pointer; surf_obj_ok makes it a node of the pool, and *)
(* on_list loads from it.                                                   *)
(* ---------------------------------------------------------------------- *)
Lemma pool_valid : forall (ge : genv) pool m P so, OW.surf_obj_ok ge pool m -> FfComplete.dp_lists ge m ->
  OW.gcell ge SL._sSurfacePool Mint32 (Vptr P so) m -> Mem.valid_block m P.
Proof.
  intros ge pool m P so (P1 & n1 & s1 & _ & (b1 & S1 & L1) & _ & _ & Wk) DP (b2 & S2 & L2).
  rewrite S1 in S2. injection S2 as <-. rewrite L1 in L2. injection L2 as E _. subst P1.
  destruct (DP 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Sp & Lh & (s & Os & _) & _). cbn [Mem.loadv] in Lh.
  destruct (Wk _ bp _ hd (or_introl eq_refl) Sp Lh) as (l & Hw & _).
  assert (X : exists o z v, hd = Vptr P o /\ Mem.load Mint32 m P z = Some v).
  { inversion Os as [bn on s2 L E1 E2 | bn on nx s2 L _ E1 E2]; subst;
      (destruct OW.SFUEL as [| f]; [ discriminate Hw | ]; cbn [OW.swalk] in Hw; destruct (Pos.eqb bn P) eqn:Eb; [ | discriminate Hw ];
       apply Pos.eqb_eq in Eb; subst bn; cbn [Mem.loadv] in L; eexists _, _, _; split; [ reflexivity | exact L ]). }
  destruct X as (_ & z & v & _ & L). exact (BV.valid_of_load _ _ _ _ _ L).
Qed.

Definition has_def (q : Clight.program) (g : ident) : bool := match (prog_defmap q) ! g with Some _ => true | None => false end.
Lemma dm_syms : has_def SL.prog SL._gSurfaceNodesAllocated = true /\ has_def SL.prog SL._gSurfacesAllocated = true
  /\ has_def SL.prog SL._gDynamicSurfacePartition = true /\ has_def BO.prog BO._sExclamationBoxContents = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc oc0 SafeB).

  Lemma sym_ex : forall q g, linkorder q lp -> has_def q g = true -> exists b, Genv.find_symbol G g = Some b.
  Proof.
    intros q g LO E. unfold has_def in E. destruct ((prog_defmap q) ! g) as [gd|] eqn:D; [ | discriminate E ]. exact (linkorder_resolves_symbol lp q _ _ LO D).
  Qed.

  (* one call of cur_obj_update on a listed terrain slot *)
  Theorem call_ctr : forall go Ob k m t m' vr, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob ->
    0 <= k < OW.NSLOT -> Pobjl m ->
    (exists la rs i, Genv.find_symbol G OLP._gObjectListArray = Some la /\ OW.rings m Ob la = Some rs /\ (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])) ->
    BV.cur go Ob (k * OW.OSZ) m ->
    eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr ->
    OW.ctrv G m' <= OW.ctrv G m + OW.dyn G Ob m k
    /\ (forall s mesh, (s = OW.BOXS /\ mesh = OW.BOXM) \/ (s = OW.LIDS /\ mesh = OW.LIDM) -> OW.runs G Ob m k s = true ->
         exists mb, Genv.find_symbol G mesh = Some mb /\ Mem.load Mint32 m' Ob (k * OW.OSZ + OW.O_COLL) = Some (Vptr mb Ptrofs.zero)).
  Proof.
    intros go Ob k m t m' vr Sgo Sob Hk HP (la & rs & i & Sla & Lr & Hi & Hin) Hc Hev.
    pose proof HP as (_ & Hphi & _ & _ & _ & How). destruct Hphi as (_ & _ & _ & (_ & (d & FD) & _) & _ & _ & LV).
    assert (GV : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b).
    { intros id b Sb. pose proof HP as ((_ & _ & HM) & _). pose proof HM as ((_ & _ & _ & _ & _ & _ & _ & Hgn) & _).
      pose proof (Genv.genv_symb_range _ _ Sb) as R0. unfold Mem.valid_block, Plt, Ple in *. lia. }
    destruct How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2 & Sfl & Sgl & _ & _ & _ & C).
    rewrite Sob in S1. injection S1 as <-. rewrite Sla in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Lr'. rewrite Lr in Lr'. injection Lr' as <-.
    pose proof (LW.in_cat rs i k Hin) as Hcat.
    destruct (BV.sc_syms lp H12) as (la2 & fl2 & bpg & gol2 & _ & _ & Sbp & _).
    destruct dm_bcc as (gd1 & D1). destruct dm_sb as (gd2 & D2).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D1) as (bcc & Sbc).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D2) as (sb & Ssb).
    pose proof (ObjKit.oLO lp H12 31 SL.prog eq_refl) as LS. pose proof (ObjKit.oLO lp H12 9 BO.prog eq_refl) as LBo.
    destruct dm_syms as (Da & Db & Dc & Dd).
    destruct (sym_ex _ _ LS Da) as (bna & Sna). destruct (sym_ex _ _ LS Db) as (bsa & Ssa).
    destruct (sym_ex _ _ LS Dc) as (bdp & Sdp). destruct (sym_ex _ _ LBo Dd) as (tb & Stb). clear Da Db Dc Dd.
    pose proof (OW.ow_n24 _ _ _ _ _ _ _ _ _ _ _ _ C k Hk) as L16.
    pose proof (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as SO.
    assert (Ro : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ).
    { apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. pose proof (hoo k Hk). lia. }
    destruct (CtrClosed.cl_of G Ob m bdp (Ptrofs.repr (k * OW.OSZ)) SO Sdp) as (P & no & so & HPg & _ & C1 & C2 & CLx).
    { intros b o L. rewrite Ro in L. exact (CB.half_np _ _ _ _ _ L16 L b o eq_refl). }
    pose proof (pool_valid G Ob m P so SO (FloorExec.Wff_dp _ _ _ _ _ (FfWorld.ff_W _ _ _ _ FD)) C1) as VP.
    destruct C1 as (bsp & Ssp & Lsp). destruct C2 as (bnp & Snp & Lnp).
    destruct (OW.ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ C) as (a & (b0 & Sb0 & La) & Ra). rewrite Ssa in Sb0. injection Sb0 as <-.
    destruct (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & T2 & _ & T4 & MB & ML). pose proof (T4 k Hcat) as CS.
    destruct (BV.vm_ok_Vo lp Ob (k * OW.OSZ) m k eq_refl (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k Hcat)) as (st & Hst & HV).
    assert (Hs0 : In (v_s st) sc3).
    { destruct (T2 i k Hi Hin) as [R | [R | R]]; apply (runs_Vo lp Ob k m st _ HV) in R; rewrite R; cbn [In sc3]; [ left | right; left | right; right; left ]; reflexivity. }
    assert (Ed : OW.sdyn G Ob m k = if Pos.eqb (v_s st) OW.BOXS then OW.D_BOX else if Pos.eqb (v_s st) OW.LIDS then OW.D_LID else 0).
    { assert (E : forall x, OW.runs G Ob m k x = Pos.eqb (v_s st) x)
        by (intros x; apply eq_true_iff_eq; rewrite (runs_Vo lp Ob k m st x HV); symmetry; apply Pos.eqb_eq).
      unfold OW.sdyn. rewrite !E. reflexivity. }
    pose proof (GV _ _ Sob) as VO. pose proof (GV _ _ Sdp) as Vd.
    assert (Hf : F lp P no so bnp bsp bsa bdp go Ob la fl gol k (Mem.nextblock m) (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) m).
    { constructor; [ | exact GV | reflexivity | | exists (Int.repr 24); exact L16 | exact MB | exact ML | exact (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C)
        | exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ C) ].
      - refine (LB.linv_of lp Ob go la fl gol k (Mem.nextblock m) m rs fs (Ple_refl _) Hc (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C) Lr (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)
          (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) _ (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hcat) (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C)
          (FfWorld.lvl_w_aud _ _ LV) (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) (FfWorld.lvl_w_tabs _ _ LV)).
        exists i. split; [ (unfold LinkWalk.rl12; lia) | exact Hin ].
      - constructor; [ exact CLx | exact Lnp | exact Lsp | rewrite Int.repr_signed; exact La | exact Hc | exact VP | exact Vd | exact VO ]. }
    assert (HCO : (4 <= v_i st)%nat -> CO lp Ob k (v_s st) m).
    { intros L4. pose proof HV as ((b & Sb & Lc) & _). destruct CS as (CSb & CSl).
      assert (Lo : OW.COLL_OFF <= Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i st)))).
      { pose proof (proj1 (forallb_forall _ _) edges st (in_ts st Hst Hs0)) as Eb. unfold st_b in Eb. rewrite !andb_true_iff in Eb.
        destruct Eb as ((((_ & Eb) & _) & _) & _). apply Nat.leb_le in Eb. unfold OW.COLL_OFF.
        rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
      split; intros Es; rewrite Es in Sb; [ exact (CSb b _ Sb Lc Lo) | exact (CSl b _ Sb Lc Lo) ]. }
    assert (HIs : I lp P no so bnp bsp bsa bdp go Ob la fl gol k (Mem.nextblock m) (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) (v_s st) st m).
    { unfold I. destruct (op_of st =? 9) eqn:E9.
      - split; [ exact Hc | split; [ exact (f_scr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | split; [ exact (f_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | split; [ split; [ exact (f_cd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | ] | exact GV ] ] ] ].
        apply HCO. pose proof (proj1 (forallb_forall _ _) op9_4 st (in_ts st Hst Hs0)) as X. cbv beta in X. rewrite E9 in X.
        exact (proj1 (Nat.leb_le _ _) X).
      - split; [ exact Hf | split; [ | exact HCO ] ].
        intros _. destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) as (B1 & B2). exact (conj (B1 k Hcat) B2). }
    destruct (cou_ctr lp H12 Hsq P no so bnp bsp bna bsa bdp go bcc sb Snp Ssp Sna Ssa Sdp Sgo Sbc Ssb Ob la fl bpg gol k Sob Sla Sfl Sbp Sgl Hk tb Stb HPg
      (Mem.nextblock m) VP (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) (v_s st) Hs0 m t m' vr st Hst eq_refl HV HIs Hev) as ((a' & Ra' & La') & CO').
    split.
    2: { intros s mesh Hsm R. apply (runs_Vo lp Ob k m st s HV) in R.
         destruct Hsm as [(-> & ->) | (-> & ->)]; [ exact (proj1 CO' R) | exact (proj2 CO' R) ]. }
    unfold OW.ctrv. rewrite Ssa, La, La'. unfold OW.dyn. rewrite Ed. unfold bud in Ra'.
    destruct OW.ctr_fits as (_ & F1 & _). unfold OW.SP_CAP in F1.
    rewrite Int.signed_repr; [ lia | ]. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
    assert (0 <= OW.NS) by (vm_compute; discriminate). unfold OW.D_BOX, OW.D_LID in Ra'.
    destruct (OW.tsa G m), (Pos.eqb (v_s st) OW.BOXS), (Pos.eqb (v_s st) OW.LIDS); lia.
  Qed.
End STEP.
