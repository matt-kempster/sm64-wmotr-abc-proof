(* ===================================================================== *)
(* CtrRow (GOAL 2, Unwired): the counter row for both object loops.         *)
(*   pool_valid    the surface pools' block is valid: no new clause         *)
(*   slot_wrap     FOUND: ObjStep.ter_ctr_row as stated is false (k is not  *)
(*                 bounded); ter_ctr_row_r bounds it                        *)
(*   call_ctr      one cur_obj_update, from Pobjl, node24 and coll_set      *)
(*   ctr_sa / ctr_ts   the two loop bodies                                  *)
(*   hobj_ter_ctr  HeightFrame.Hobj_ter_ctr's form, k bounded               *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script behavior_actions surface_load object_list_processor area wmotr_level_data mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjStep PreKeep ClearKeep FfComplete FloorExec FloorList ObjKit BhvStep BhvVM TerCtrCensus ObjLoop ObjAlloc TabDef FfWorld SpawnNv EnvSwap PostWalk WMotRLevel RenderAnim PollKeep.
From SM64.Proofs.WMotRRequiresA Require Unwired.SurfXf Unwired.LinkWalk Unwired.LinkBox Unwired.CtrObj Unwired.CtrLocm Unwired.CtrCell Unwired.CtrBox Unwired.CtrLid
  Unwired.CtrCou Unwired.CtrLoop Unwired.CtrClosed Unwired.NodeTy Unwired.CollPin.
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

(* the two clauses not in obj_w yet *)
Definition node24_w (G : genv) (m : mem) : Prop := forall pool, Genv.find_symbol G OLP._gObjectPool = Some pool -> NodeTy.node24 pool m.
Definition coll_w (G : genv) (m : mem) : Prop := forall pool la rs k, Genv.find_symbol G OLP._gObjectPool = Some pool ->
  Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k (concat rs) -> CollPin.coll_set G pool m k.

Definition has_def (q : Clight.program) (g : ident) : bool := match (prog_defmap q) ! g with Some _ => true | None => false end.
Lemma dm_syms : has_def SL.prog SL._gSurfaceNodesAllocated = true /\ has_def SL.prog SL._gSurfacesAllocated = true
  /\ has_def SL.prog SL._gDynamicSurfacePartition = true /\ has_def BO.prog BO._sExclamationBoxContents = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* FOUND (2026-12-26): ObjStep.ter_ctr_row (and ObjLoop.ter_post (c)) is
   FALSE at real states: its last quantifier takes ANY integer k with
   v = slot_v pool k, and slot_v wraps (slot_wrap), so k + 2^27 names the same
   slot; dyn at that k reads past the pool and is 0, while a box's load adds
   12.  The row with k in range is what the loop uses and what is proved. *)
Lemma slot_wrap : forall pool k, OW.slot_v pool (k + 134217728) = OW.slot_v pool k.
Proof.
  intros pool k. unfold OW.slot_v. f_equal. apply Ptrofs.eqm_samerepr. exists 19. change Ptrofs.modulus with 4294967296. change OW.OSZ with 608. lia.
Qed.
Definition ter_ctr_row_r (G : genv) (bm : block) (P : mem -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd v -> ObjLoop.vbud G m v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    ActionValueFrame.action_sat Taint.not_tainted m' bm ->
    forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> v = OW.slot_v pool k ->
      OW.ctrv G m' <= OW.ctrv G m + OW.dyn G pool m k.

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
    BV.cur go Ob (k * OW.OSZ) m -> NodeTy.node24 Ob m -> CollPin.coll_set G Ob m k ->
    eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr ->
    OW.ctrv G m' <= OW.ctrv G m + OW.dyn G Ob m k.
  Proof.
    intros go Ob k m t m' vr Sgo Sob Hk HP (la & rs & i & Sla & Lr & Hi & Hin) Hc N24 CS Hev.
    pose proof HP as (_ & Hphi & _ & _ & _ & How). destruct Hphi as (_ & _ & _ & (_ & (d & FD) & _) & _ & _ & LV).
    pose proof (fun id b => ObjStep.sym_valid_P lp bm bc oc0 SafeB m id b HP) as GV.
    destruct How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2 & Sfl & Sgl & _ & _ & _ & C).
    rewrite Sob in S1. injection S1 as <-. rewrite Sla in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Lr'. rewrite Lr in Lr'. injection Lr' as <-.
    pose proof (LW.in_cat rs i k Hin) as Hcat.
    destruct (BV.sc_syms lp H12) as (la2 & fl2 & bpg & gol2 & _ & _ & Sbp & _).
    destruct ObjStep.dm_bcc as (gd1 & D1). destruct ObjStep.dm_sb as (gd2 & D2).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D1) as (bcc & Sbc).
    destruct (linkorder_resolves_symbol lp BS.prog _ _ (linked12_LO_behavior_script lp H12) D2) as (sb & Ssb).
    pose proof (ObjKit.oLO lp H12 31 SL.prog eq_refl) as LS. pose proof (ObjKit.oLO lp H12 9 BO.prog eq_refl) as LBo.
    destruct dm_syms as (Da & Db & Dc & Dd).
    destruct (sym_ex _ _ LS Da) as (bna & Sna). destruct (sym_ex _ _ LS Db) as (bsa & Ssa).
    destruct (sym_ex _ _ LS Dc) as (bdp & Sdp). destruct (sym_ex _ _ LBo Dd) as (tb & Stb). clear Da Db Dc Dd.
    pose proof (N24 k Hk) as L16.
    pose proof (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as SO.
    assert (Ro : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ).
    { apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. pose proof (hoo k Hk). lia. }
    destruct (CtrClosed.cl_of G Ob m bdp (Ptrofs.repr (k * OW.OSZ)) SO Sdp) as (P & no & so & HPg & _ & C1 & C2 & CLx).
    { intros b o L. rewrite Ro in L. exact (CB.half_np _ _ _ _ _ L16 L b o eq_refl). }
    pose proof (pool_valid G Ob m P so SO (FloorExec.Wff_dp _ _ _ _ _ (FfWorld.ff_W _ _ _ _ FD)) C1) as VP.
    destruct C1 as (bsp & Ssp & Lsp). destruct C2 as (bnp & Snp & Lnp).
    destruct (OW.ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ C) as (a & (b0 & Sb0 & La) & Ra). rewrite Ssa in Sb0. injection Sb0 as <-.
    destruct (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & T2 & _ & _ & MB & ML).
    destruct (BV.vm_ok_Vo lp Ob (k * OW.OSZ) m k eq_refl (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k Hcat)) as (st & Hst & HV).
    assert (Hs0 : In (v_s st) sc3).
    { destruct (T2 i k Hi Hin) as [R | [R | R]]; apply (ObjStep.runs_Vo lp Ob k m st _ HV) in R; rewrite R; cbn [In sc3]; [ left | right; left | right; right; left ]; reflexivity. }
    assert (Ed : OW.sdyn G Ob m k = if Pos.eqb (v_s st) OW.BOXS then OW.D_BOX else if Pos.eqb (v_s st) OW.LIDS then OW.D_LID else 0).
    { assert (E : forall x, OW.runs G Ob m k x = Pos.eqb (v_s st) x)
        by (intros x; apply eq_true_iff_eq; rewrite (ObjStep.runs_Vo lp Ob k m st x HV); symmetry; apply Pos.eqb_eq).
      unfold OW.sdyn. rewrite !E. reflexivity. }
    pose proof (GV _ _ Sob) as VO. pose proof (GV _ _ Sdp) as Vd.
    assert (Hf : F lp P no so bnp bsp bsa bdp go Ob la fl gol k (Mem.nextblock m) (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) m).
    { constructor; [ | exact GV | reflexivity | | exists (Int.repr 24); exact L16 | exact MB | exact ML | exact (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C)
        | exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ C) ].
      - refine (LB.linv_of lp Ob go la fl gol k (Mem.nextblock m) m rs fs (Ple_refl _) Hc (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C) Lr (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)
          (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) _ (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hcat) (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C)
          (FfWorld.lvl_w_aud _ _ LV) (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) (FfWorld.lvl_w_tabs _ _ LV)).
        exists i. split; [ lia | exact Hin ].
      - constructor; [ exact CLx | exact Lnp | exact Lsp | rewrite Int.repr_signed; exact La | exact Hc | exact VP | exact Vd | exact VO ]. }
    assert (HIs : I lp P no so bnp bsp bsa bdp go Ob la fl gol k (Mem.nextblock m) (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) (v_s st) st m).
    { unfold I. destruct (op_of st =? 9).
      - split; [ exact Hc | split; [ exact (f_scr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | split; [ exact (f_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | split; [ exact (f_cd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) | exact GV ] ] ] ].
      - split; [ exact Hf | split ].
        + intros _. destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) as (B1 & B2). exact (conj (B1 k Hcat) B2).
        + intros L4. destruct HV as ((b & Sb & Lc) & _). destruct CS as (CSb & CSl).
          assert (Lo : CollPin.COLL_OFF <= Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i st)))).
          { pose proof (proj1 (forallb_forall _ _) edges st (in_ts st Hst Hs0)) as Eb. unfold st_b in Eb. rewrite !andb_true_iff in Eb.
            destruct Eb as ((((_ & Eb) & _) & _) & _). apply Nat.leb_le in Eb. unfold CollPin.COLL_OFF.
            rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
          split; intros Es; rewrite Es in Sb; [ exact (CSb b _ Sb Lc Lo) | exact (CSl b _ Sb Lc Lo) ]. }
    destruct (cou_ctr lp H12 Hsq P no so bnp bsp bna bsa bdp go bcc sb Snp Ssp Sna Ssa Sdp Sgo Sbc Ssb Ob la fl bpg gol k Sob Sla Sfl Sbp Sgl Hk tb Stb HPg
      (Mem.nextblock m) VP (CtrClosed.walked P no m) (Int.signed a) (OW.tsa G m) (v_s st) Hs0 m t m' vr st Hst eq_refl HV HIs Hev) as (a' & Ra' & La').
    unfold OW.ctrv. rewrite Ssa, La, La'. unfold OW.dyn. rewrite Ed. unfold bud in Ra'.
    destruct OW.ctr_fits as (_ & F1 & _). unfold OW.SP_CAP in F1.
    rewrite Int.signed_repr; [ lia | ]. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
    assert (0 <= OW.NS) by (vm_compute; discriminate). unfold OW.D_BOX, OW.D_LID in Ra'.
    destruct (OW.tsa G m), (Pos.eqb (v_s st) OW.BOXS), (Pos.eqb (v_s st) OW.LIDS); lia.
  Qed.

  (* ---- the loop's own stores: gCurrentObject, then the slot's gfx flags ---- *)
  Record SF (Ob go : block) (k : Z) (m0 m : mem) : Prop := {
    sf_p : Pobjl m; sf_c : BV.cur go Ob (k * OW.OSZ) m;
    sf_r : exists la rs i, Genv.find_symbol G OLP._gObjectListArray = Some la /\ OW.rings m Ob la = Some rs /\ (i = 9 \/ i = 11)%nat /\ In k (nth i rs []);
    sf_n : NodeTy.node24 Ob m; sf_l : CollPin.coll_set G Ob m k;
    sf_v : OW.ctrv G m = OW.ctrv G m0; sf_d : OW.dyn G Ob m k = OW.dyn G Ob m0 k }.

  Lemma dyn_eq : forall Ob k m m', (forall j, OW.ld32 m' Ob (j * OW.OSZ + OW.O_CMD) = OW.ld32 m Ob (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G m' = OW.tsa G m -> OW.dyn G Ob m' k = OW.dyn G Ob m k.
  Proof. intros Ob k m m' E T. unfold OW.dyn, OW.sdyn, OW.runs. rewrite T, !E. reflexivity. Qed.
  Lemma ctrv_eq : forall m m', (forall b, Genv.find_symbol G SL._gSurfacesAllocated = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) -> OW.ctrv G m' = OW.ctrv G m.
  Proof. intros m m' E. unfold OW.ctrv. destruct (Genv.find_symbol G SL._gSurfacesAllocated) as [b|]; [ rewrite (E b eq_refl) | ]; reflexivity. Qed.
  Lemma coll_eq : forall Ob k m m', Mem.load Mint32 m' Ob (k * OW.OSZ + OW.O_CMD) = Mem.load Mint32 m Ob (k * OW.OSZ + OW.O_CMD) ->
    Mem.load Mint32 m' Ob (k * OW.OSZ + OW.O_COLL) = Mem.load Mint32 m Ob (k * OW.OSZ + OW.O_COLL) -> CollPin.coll_set G Ob m k -> CollPin.coll_set G Ob m' k.
  Proof. intros Ob k m m' E1 E2 H. unfold CollPin.coll_set, CollPin.coll_set1. rewrite E1, E2. exact H. Qed.

  Lemma sf_gco : forall Ob go k m hd m1, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob -> 0 <= k < OW.NSLOT ->
    Pobjl m -> node24_w G m -> coll_w G m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd (OW.slot_v Ob k) ->
    Mem.store Mint32 m go 0 (OW.slot_v Ob k) = Some m1 -> SF Ob go k m m1.
  Proof.
    intros Ob go k m hd m1 Sgo Sob Hk HP HN HC ((pool & la & rs & i & k' & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & _ & _ & _ & _ & _ & C)) & Hi & Eh & Hin & Ev)
      & (la' & i' & Sl' & Hi' & Eh')) S.
    rewrite Sob in Sp. injection Sp as <-. rewrite Sl in Sl'. injection Sl' as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Lr.
    pose proof (OW.slot_v_inj Ob k k' Hk (ObjLoop.ring_k m Ob la rs i k' Lr Hi Hin) Ev) as Ek. subst k'.
    assert (I2 : (i' = 9 \/ i' = 11)%nat) by (destruct Hi' as [<- | [<- | []]]; [ right | left ]; reflexivity).
    assert (Ei : i = i').
    { rewrite Eh in Eh'. apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Eh'. unfold ObjLoop.head_v in Eh'.
      unfold OW.NLIST in Hi. unfold OW.NODESZ in Eh'.
      rewrite !Ptrofs.unsigned_repr in Eh' by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
    subst i'. destruct (ObjStep.gco_step lp H12 bm Hbm bc oc0 SafeB Hbc Hoc0 go Ob k m m1 Sgo Sob S HP) as (P1 & C1 & R1).
    destruct (ObjStep.gco_side lp go Ob m m1 _ Sgo Sob S) as (E1 & T1).
    assert (Lo : forall ch z, Mem.load ch m1 Ob z = Mem.load ch m Ob z)
      by (intros ch z; apply (Mem.load_store_other _ _ _ _ _ _ S); left; exact (sne lp _ _ _ _ Sob Sgo eq_refl)).
    constructor; [ exact P1 | exact C1 | | | | | exact (dyn_eq Ob k m m1 E1 T1) ].
    - exists la, rs, i. split; [ exact Sl | split; [ rewrite (R1 la Sl); exact Lr | exact (conj I2 Hin) ] ].
    - intros j Hj. rewrite Lo. exact (HN Ob Sob j Hj).
    - refine (coll_eq Ob k m m1 (Lo _ _) (Lo _ _) (HC Ob la rs k Sob Sl Lr (LW.in_cat rs i k Hin))).
    - apply ctrv_eq. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (sne lp _ _ _ _ Sb Sgo eq_refl).
  Qed.
  Lemma sf_flg : forall Ob go k m0 m i m1, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob ->
    SF Ob go k m0 m -> Mem.store Mint16signed m Ob (k * OW.OSZ + 2) (Vint i) = Some m1 -> SF Ob go k m0 m1.
  Proof.
    intros Ob go k m0 m i m1 Sgo Sob [HP Hc (la & rs & j & Sl & Lr & Hj & Hin) HN HL HV HD] S.
    destruct (ObjStep.flg_step lp bm Hbm bc oc0 SafeB Hbc go Ob k m m1 i Sob (sne lp _ _ _ _ Sob Sgo eq_refl) S HP Hc) as (P1 & C1 & R1).
    destruct (ObjStep.flg_side lp Ob k m m1 i Sob S) as (E1 & T1).
    assert (Lo : forall z, k * OW.OSZ + 4 <= z -> Mem.load Mint32 m1 Ob z = Mem.load Mint32 m Ob z)
      by (intros z Hz; apply (Mem.load_store_other _ _ _ _ _ _ S); right; right; cbn [size_chunk]; lia).
    constructor; [ exact P1 | exact C1 | | | | | rewrite (dyn_eq Ob k m m1 E1 T1); exact HD ].
    - exists la, rs, j. split; [ exact Sl | split; [ rewrite (R1 la Sl); exact Lr | exact (conj Hj Hin) ] ].
    - intros x Hx. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (HN x Hx) | right; cbn [size_chunk]; change OW.OSZ with 608; lia ].
    - refine (coll_eq Ob k m m1 (Lo _ _) (Lo _ _) HL); unfold OW.O_CMD, OW.O_COLL; lia.
    - rewrite <- HV. apply ctrv_eq. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (sne lp _ _ _ _ Sb Sob eq_refl).
  Qed.
  Lemma dyn_pos : forall Ob m k, 0 <= OW.dyn G Ob m k.
  Proof. intros Ob m k. unfold OW.dyn, OW.sdyn, OW.D_BOX, OW.D_LID. destruct (OW.tsa G m), (OW.runs G Ob m k OW.BOXS), (OW.runs G Ob m k OW.LIDS); lia. Qed.

  (* the flag store and the call *)
  Lemma upd_ctr : forall Ob go k m0 ta tb tc le m t1 le1 m1 t2 le2 m2 out, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob ->
    0 <= k < OW.NSLOT -> tc <> ta -> SF Ob go k m0 m ->
    exec_stmt function_entry2 G empty_env le m (ObjStep.FLG ta tb tc (ObjStep.OR5 tc)) t1 le1 m1 Out_normal ->
    exec_stmt function_entry2 G empty_env le1 m1 ObjStep.CALL t2 le2 m2 out -> OW.ctrv G m2 <= OW.ctrv G m0 + OW.dyn G Ob m0 k.
  Proof.
    intros Ob go k m0 ta tb tc le m t1 le1 m1 t2 le2 m2 out Sgo Sob Hk Ne H X1 X2.
    destruct (ObjStep.x_flg lp H12 go Ob _ ta tb tc (ObjStep.OR5 tc) le m t1 le1 m1 _ Sgo (hoc k Hk) (sne lp _ _ _ _ Sob Sgo eq_refl) Ne eq_refl (sf_c _ _ _ _ _ H) X1) as (i & S & _).
    pose proof (sf_flg Ob go k m0 m i m1 Sgo Sob H S) as H1. destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X2) as ((vr & Hev) & _).
    rewrite <- (sf_v _ _ _ _ _ H1), <- (sf_d _ _ _ _ _ H1).
    exact (call_ctr go Ob k m1 t2 m2 vr Sgo Sob Hk (sf_p _ _ _ _ _ H1) (sf_r _ _ _ _ _ H1) (sf_c _ _ _ _ _ H1) (sf_n _ _ _ _ _ H1) (sf_l _ _ _ _ _ H1) Hev).
  Qed.

  Notation PW := (fun m => Pobjl m /\ node24_w G m /\ coll_w G m).
  Theorem ctr_sa : ter_ctr_row_r G bm PW OLP.f_update_objects_starting_at.
  Proof.
    intros hd v le m t le' m' out (HP & HN & HC) Hin _ Hv _ Hx _ Ob k' Sob Hk' ->.
    rewrite ObjStep.sa_shape in Hx.
    assert (Hpt : exists b o, OW.slot_v Ob k' = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & S1 & -> & _).
    pose proof (sf_gco Ob go k' m hd m1 Sgo Sob Hk' HP HN HC Hin S1) as H1.
    assert (Hne : OLP._t'3 <> OLP._t'1) by (vm_compute; discriminate).
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; destruct (ObjStep.x_flg lp H12 go Ob _ _ _ _ (ObjStep.OR5 OLP._t'3) _ _ _ _ _ _ Sgo (hoc k' Hk') (sne lp _ _ _ _ Sob Sgo eq_refl) Hne eq_refl (sf_c _ _ _ _ _ H1) X3) as (_ & _ & E);
          exact (Xn E) ].
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X5) as (_ & E); exact (Xn E) ].
    inv X6. exact (upd_ctr Ob go k' m _ _ _ _ _ _ _ _ _ _ _ _ Sgo Sob Hk' Hne H1 X3 X5).
  Qed.

  Theorem ctr_ts : ter_ctr_row_r G bm PW OLP.f_update_objects_during_time_stop.
  Proof.
    intros hd v le m t le' m' out (HP & HN & HC) Hin _ Hv _ Hx _ Ob k' Sob Hk' ->.
    change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with ObjStep.TSL in Hx.
    rewrite ObjStep.ts_shape in Hx. destruct ObjStep.ts_pure as (P1 & P2).
    assert (Hpt : exists b o, OW.slot_v Ob k' = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & S1 & -> & _).
    pose proof (sf_gco Ob go k' m hd m1 Sgo Sob Hk' HP HN HC Hin S1) as H1.
    pose proof (hoc k' Hk') as Hoc. pose proof (sne lp _ _ _ _ Sob Sgo eq_refl) as Hpg. pose proof (sf_c _ _ _ _ _ H1) as Hc1.
    assert (Hne8 : OLP._t'8 <> OLP._t'6) by (vm_compute; discriminate).
    assert (Hne5 : OLP._t'5 <> OLP._t'3) by (vm_compute; discriminate).
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3))) ].
    destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3) as (-> & _).
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5))) ].
    destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5) as (-> & _).
    assert (X7 : exists le7 t7 o7, exec_stmt function_entry2 G empty_env le5 m1 (Sifthenelse (Etempvar OLP._unfrozen tint)
                   (Ssequence (ObjStep.FLG OLP._t'6 OLP._t'7 OLP._t'8 (ObjStep.OR5 OLP._t'8)) ObjStep.CALL)
                   (ObjStep.FLG OLP._t'3 OLP._t'4 OLP._t'5 (ObjStep.AND5 OLP._t'5))) t7 le7 m' o7).
    { apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & _)]; [ inv X8 | ]; eexists _, _, _; exact X7. }
    destruct X7 as (le7 & t7 & o7 & X7). clear X6. inv X7.
    match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename H into XX; destruct b end.
    - apply RA.seq_inv in XX as [(ta & lea & ma & tb & XA & XB) | (XA & Xn)].
      + exact (upd_ctr Ob go k' m _ _ _ _ _ _ _ _ _ _ _ _ Sgo Sob Hk' Hne8 H1 XA XB).
      + exfalso. destruct (ObjStep.x_flg lp H12 go Ob _ _ _ _ (ObjStep.OR5 OLP._t'8) _ _ _ _ _ _ Sgo Hoc Hpg Hne8 eq_refl Hc1 XA) as (_ & _ & E). exact (Xn E).
    - destruct (ObjStep.x_flg lp H12 go Ob _ _ _ _ (ObjStep.AND5 OLP._t'5) _ _ _ _ _ _ Sgo Hoc Hpg Hne5 eq_refl Hc1 XX) as (i & S & _).
      pose proof (sf_flg Ob go k' m m1 i m' Sgo Sob H1 S) as H2. rewrite (sf_v _ _ _ _ _ H2). pose proof (dyn_pos Ob m k'). lia.
  Qed.

  (* HeightFrame.Hobj_ter_ctr's form, k in range: what is left is that Pobjl gives the
     two clauses (node24 in obj_w, coll_set in ter_ok beside coll_pin) *)
  Theorem hobj_ter_ctr : (forall m, Pobjl m -> node24_w G m) -> (forall m, Pobjl m -> coll_w G m) ->
    ter_ctr_row_r G bm Pobjl OLP.f_update_objects_starting_at /\ ter_ctr_row_r G bm Pobjl OLP.f_update_objects_during_time_stop.
  Proof.
    intros N C. split.
    - intros hd v le m t le' m' out HP. exact (ctr_sa hd v le m t le' m' out (conj HP (conj (N m HP) (C m HP)))).
    - intros hd v le m t le' m' out HP. exact (ctr_ts hd v le m t le' m' out (conj HP (conj (N m HP) (C m HP)))).
  Qed.
End STEP.
