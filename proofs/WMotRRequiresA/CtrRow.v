(* ===================================================================== *)
(* CtrRow (GOAL 2): the counter row for both object loops.                  *)
(*   ctr_sa / ctr_ts   the two loop bodies (one call: CtrCall.call_ctr)     *)
(*   hobj_ter_ctr      ObjStep.ter_ctr_row for both, from the invariant     *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script behavior_actions surface_load object_list_processor area wmotr_level_data mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjStep PreKeep ClearKeep FfComplete FloorExec FloorList ObjKit BhvStep BhvVM TerCtrCensus ObjLoop ObjAlloc TabDef FfWorld SpawnNv EnvSwap PostWalk WMotRLevel RenderAnim PollKeep.
From SM64.Proofs.WMotRRequiresA Require SurfXf LinkWalk LinkBox CtrObj CtrLocm CtrCell CtrBox CtrLid
  CtrCou CtrLoop CtrClosed CtrCall.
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

  (* ---- the loop's own stores: gCurrentObject, then the slot's gfx flags ---- *)
  Record SF (Ob go : block) (k : Z) (m0 m : mem) : Prop := {
    sf_p : Pobjl m; sf_c : BV.cur go Ob (k * OW.OSZ) m;
    sf_r : exists la rs i, Genv.find_symbol G OLP._gObjectListArray = Some la /\ OW.rings m Ob la = Some rs /\ (i = 9 \/ i = 11)%nat /\ In k (nth i rs []);
    sf_v : OW.ctrv G m = OW.ctrv G m0; sf_d : OW.dyn G Ob m k = OW.dyn G Ob m0 k }.

  Lemma dyn_eq : forall Ob k m m', (forall j, OW.ld32 m' Ob (j * OW.OSZ + OW.O_CMD) = OW.ld32 m Ob (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G m' = OW.tsa G m -> OW.dyn G Ob m' k = OW.dyn G Ob m k.
  Proof. intros Ob k m m' E T. unfold OW.dyn, OW.sdyn, OW.runs. rewrite T, !E. reflexivity. Qed.
  Lemma ctrv_eq : forall m m', (forall b, Genv.find_symbol G SL._gSurfacesAllocated = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) -> OW.ctrv G m' = OW.ctrv G m.
  Proof. intros m m' E. unfold OW.ctrv. destruct (Genv.find_symbol G SL._gSurfacesAllocated) as [b|]; [ rewrite (E b eq_refl) | ]; reflexivity. Qed.
  Lemma sf_gco : forall Ob go k m hd m1, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob -> 0 <= k < OW.NSLOT ->
    Pobjl m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd (OW.slot_v Ob k) ->
    Mem.store Mint32 m go 0 (OW.slot_v Ob k) = Some m1 -> SF Ob go k m m1.
  Proof.
    intros Ob go k m hd m1 Sgo Sob Hk HP ((pool & la & rs & i & k' & (Sp & Sl & (fl & gol & gmo & sdp & gdi & fs & _ & _ & _ & _ & _ & C)) & Hi & Eh & Hin & Ev)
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
    constructor; [ exact P1 | exact C1 | | | exact (dyn_eq Ob k m m1 E1 T1) ].
    - exists la, rs, i. split; [ exact Sl | split; [ rewrite (R1 la Sl); exact Lr | exact (conj I2 Hin) ] ].
    - apply ctrv_eq. intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (sne lp _ _ _ _ Sb Sgo eq_refl).
  Qed.
  Lemma sf_flg : forall Ob go k m0 m i m1, Genv.find_symbol G BS._gCurrentObject = Some go -> Genv.find_symbol G OLP._gObjectPool = Some Ob ->
    SF Ob go k m0 m -> Mem.store Mint16signed m Ob (k * OW.OSZ + 2) (Vint i) = Some m1 -> SF Ob go k m0 m1.
  Proof.
    intros Ob go k m0 m i m1 Sgo Sob [HP Hc (la & rs & j & Sl & Lr & Hj & Hin) HV HD] S.
    destruct (ObjStep.flg_step lp bm Hbm bc oc0 SafeB Hbc go Ob k m m1 i Sob (sne lp _ _ _ _ Sob Sgo eq_refl) S HP Hc) as (P1 & C1 & R1).
    destruct (ObjStep.flg_side lp Ob k m m1 i Sob S) as (E1 & T1).
    constructor; [ exact P1 | exact C1 | | | rewrite (dyn_eq Ob k m m1 E1 T1); exact HD ].
    - exists la, rs, j. split; [ exact Sl | split; [ rewrite (R1 la Sl); exact Lr | exact (conj Hj Hin) ] ].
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
    exact (proj1 (CtrCall.call_ctr lp H12 Hsq bm bc oc0 SafeB go Ob k m1 t2 m2 vr Sgo Sob Hk (sf_p _ _ _ _ _ H1) (sf_r _ _ _ _ _ H1) (sf_c _ _ _ _ _ H1) Hev)).
  Qed.

  Theorem ctr_sa : ObjStep.ter_ctr_row G bm Pobjl OLP.f_update_objects_starting_at.
  Proof.
    intros hd v le m t le' m' out HP Hin _ Hv _ Hx _ Ob k' Sob Hk' ->.
    rewrite ObjStep.sa_shape in Hx.
    assert (Hpt : exists b o, OW.slot_v Ob k' = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & S1 & -> & _).
    pose proof (sf_gco Ob go k' m hd m1 Sgo Sob Hk' HP Hin S1) as H1.
    assert (Hne : OLP._t'3 <> OLP._t'1) by (vm_compute; discriminate).
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
      [ | exfalso; destruct (ObjStep.x_flg lp H12 go Ob _ _ _ _ (ObjStep.OR5 OLP._t'3) _ _ _ _ _ _ Sgo (hoc k' Hk') (sne lp _ _ _ _ Sob Sgo eq_refl) Hne eq_refl (sf_c _ _ _ _ _ H1) X3) as (_ & _ & E);
          exact (Xn E) ].
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
      [ | exfalso; destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X5) as (_ & E); exact (Xn E) ].
    inv X6. exact (upd_ctr Ob go k' m _ _ _ _ _ _ _ _ _ _ _ _ Sgo Sob Hk' Hne H1 X3 X5).
  Qed.

  Theorem ctr_ts : ObjStep.ter_ctr_row G bm Pobjl OLP.f_update_objects_during_time_stop.
  Proof.
    intros hd v le m t le' m' out HP Hin _ Hv _ Hx _ Ob k' Sob Hk' ->.
    change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with ObjStep.TSL in Hx.
    rewrite ObjStep.ts_shape in Hx. destruct ObjStep.ts_pure as (P1 & P2).
    assert (Hpt : exists b o, OW.slot_v Ob k' = Vptr b o) by (eexists; eexists; reflexivity).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & S1 & -> & _).
    pose proof (sf_gco Ob go k' m hd m1 Sgo Sob Hk' HP Hin S1) as H1.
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

  Theorem hobj_ter_ctr : ObjStep.ter_ctr_row G bm Pobjl OLP.f_update_objects_starting_at
    /\ ObjStep.ter_ctr_row G bm Pobjl OLP.f_update_objects_during_time_stop.
  Proof. exact (conj ctr_sa ctr_ts). Qed.
End STEP.
