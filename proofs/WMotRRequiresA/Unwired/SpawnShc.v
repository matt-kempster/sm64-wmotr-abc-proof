(* SpawnShc.v (unwired: SlotGfx.SG through a spawn) -- the slot spawn_object_at_origin returns has, as its sharedChild, the entry *)
(* gLoadedGraphNodes holds for the model id it was given (ModelIds.sites_ok: a loaded one).                                        *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs Require UpdateCameraBody.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjAlloc ObjCreate ObjMake ObjGeo ObjOrigin.
From SM64.Proofs.WMotRRequiresA Require ObjSelf RenderAnim ObjLoop GeoFoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require GeoShc.
From SM64.Generated Require object_list_processor area.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Lemma keep_model : forallb (GeoFoot.nset OH._model) [S0; S1; S2; S3; S4] = true. Proof. vm_compute. reflexivity. Qed.
Lemma ld_entry : forall (ge : genv) le m tb z v, le ! OH._t'3 = Some (Vptr tb Ptrofs.zero) -> le ! OH._model = Some (Vint z) -> 0 <= Int.unsigned z < 256 ->
  eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Etempvar OH._t'3 PPG) (Etempvar OH._model tuint) PPG) (tptr GNH)) v ->
  Mem.load Mint32 m tb (4 * Int.unsigned z) = Some v.
Proof.
  intros ge le m tb z v T M R H. inv H.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in Hb as (v1 & v2 & E1 & E2 & B) end.
  apply RA.ev_temp in E1. apply RA.ev_temp in E2. rewrite T in E1. rewrite M in E2. injection E1 as <-. injection E2 as <-.
  cbn -[Ptrofs.add Ptrofs.mul Ptrofs.repr] in B. injection B as <- <-.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try discriminate.
  match goal with A : access_mode _ = By_value _ |- _ => cbn in A; injection A as <- end.
  match goal with L : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in L; rename L into L0 end.
  assert (Eo : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Unsigned z))) = 4 * Int.unsigned z).
  { rewrite Ptrofs.add_zero_l. unfold ptrofs_of_int, Ptrofs.of_intu, Ptrofs.of_int, Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr (Int.unsigned z)), Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia. }
  rewrite <- Eo. exact L0.
Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Theorem origin_shc : forall pool ln tb k m pv ua z bv t m', Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol G area._gLoadedGraphNodes = Some ln -> Genv.find_symbol G area._D_8033A160 = Some tb ->
  (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) -> 0 <= k < NSLOT -> 0 <= Int.unsigned z < 256 ->
  eval_funcall function_entry2 G m (Internal OH.f_spawn_object_at_origin) [pv; ua; Vint z; bv] t m' (slot_v pool k) ->
  Mem.load Mint32 m' ln 0 = Some (Vptr tb Ptrofs.zero) ->
  exists v, Mem.load Mint32 m' pool (k * OSZ + 20) = Some v /\ Mem.load Mint32 m' tb (4 * Int.unsigned z) = Some v.
Proof.
  intros pool ln tb k m pv ua z bv t m' Sp Sn St Vg Hk Hz H Lt.
  destruct dm_gco as (gd & Hdm).
  destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (gB & HgB).
  assert (Hceh : ObjSelf.cext G CEH) by exact (cenv_of lp _ (linked12_LO_object_helpers lp H12)).
  assert (Hceg : ObjSelf.cext G CEG) by exact (cenv_of lp _ (linked12_LO_graph_node lp H12)).
  destruct (fcall_inv0 G OH.f_spawn_object_at_origin m _ t m' _ eq_refl H) as (le & le' & out & Hbd & Hx & Hov).
  cbn [fn_params OH.f_spawn_object_at_origin bind_parameter_temps] in Hbd. injection Hbd as Hle.
  assert (Hm : le ! OH._model = Some (Vint z)) by (rewrite <- Hle; rewrite PTree.gso by RA.neq; apply PTree.gss).
  pose proof keep_model as KM. cbn [forallb] in KM. repeat (apply andb_prop in KM as (? & KM)). clear KM.
  rewrite OB_eq in Hx.
  sq Hx t0 le0 m0 tr X0 Y0. sq Y0 t1 le1 m1 tr1 X1 Y1. sq Y1 t2 le2 m2 tr2 X2 Y2. sq Y2 t3 le3 m3 tr3 X3 Y3. sq Y3 t4 le4 m4 tr4 X4 Y4.
  assert (Hm4 : le4 ! OH._model = Some (Vint z)).
  { rewrite (GeoFoot.nset_ok _ _ _ _ _ _ _ _ _ _ X4), (GeoFoot.nset_ok _ _ _ _ _ _ _ _ _ _ X3), (GeoFoot.nset_ok _ _ _ _ _ _ _ _ _ _ X2),
      (GeoFoot.nset_ok _ _ _ _ _ _ _ _ _ _ X1), (GeoFoot.nset_ok _ _ _ _ _ _ _ _ _ _ X0) by assumption. exact Hm. }
  assert (V4 : forall b, Mem.valid_block m b -> Mem.valid_block m4 b).
  { pose proof (proj1 (UpdateCameraBody.funcall_nextblock G)) as NB. intros b Vb. unfold Mem.valid_block in *.
    pose proof (NB _ _ _ _ _ _ _ _ X0). pose proof (NB _ _ _ _ _ _ _ _ X1). pose proof (NB _ _ _ _ _ _ _ _ X2). pose proof (NB _ _ _ _ _ _ _ _ X3). pose proof (NB _ _ _ _ _ _ _ _ X4).
    unfold Ple, Plt in *. lia. }
  clear X0 X1 X2 X3 X4.
  sq Y4 t5 le5 m5 tr5 X5 X6.
  unfold S6 in X6. apply RA.ret_inv in X6 as (-> & v9 & Ev9 & ->). apply RA.ev_temp in Ev9.
  cbn [outcome_result_value fn_return OH.f_spawn_object_at_origin typeof] in Hov. destruct Hov as (_ & Hov).
  apply RA.cast_ptr_id in Hov. subst v9.
  unfold S5 in X5.
  apply RA.seq_inv in X5 as [(ti & lei & mi & tj & Si & X5) | (Si & Hne)].
  2:{ apply RA.set_inv in Si as (_ & _ & _ & _ & E'). contradiction. }
  apply RA.set_inv in Si as (v3 & Ev3 & -> & -> & _).
  apply RA.seq_inv in X5 as [(tk & lek & mk & tl & Sk & Cg) | (Sk & Hne)].
  2:{ apply RA.set_inv in Sk as (_ & _ & _ & _ & E'). contradiction. }
  apply RA.set_inv in Sk as (v4 & Ev4 & -> & -> & _).
  destruct (RA.ev_gvar _ _ _ _ _ PPG _ Mint32 (PTree.gempty _ _) eq_refl Ev3) as (bn & Sn' & L3).
  change OH._gLoadedGraphNodes with area._gLoadedGraphNodes in Sn'. rewrite Sn in Sn'. injection Sn' as <-.
  unfold GEOC in Cg.
  apply RA.call_inv in Cg as (tyargs3 & tyres3 & cc3 & vf3 & vargs3 & fd3 & vres3 & Hcf3 & Evf3 & Eal3 & Hff3 & _ & Hc & E5 & _).
  cbn [set_opttemp] in E5. subst le5.
  cbn in Hcf3. injection Hcf3 as <- <- <-.
  match type of Evf3 with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
    destruct (RA.ev_fun G empty_env _ _ _ ty vf3 (PTree.gempty _ _) eq_refl Evf3) as (bf3 & Hsf3 & ->) end.
  rewrite (fun_res lp _ _ _ (linked12_LO_graph_node lp H12) dm_goi bf3 fd3 Hsf3 Hff3) in Hc.
  inv Eal3. match goal with A : eval_exprlist _ _ _ _ (Etempvar _ _ :: _) _ _ |- _ => inv A end.
  repeat match goal with A : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv A | A : eval_exprlist _ _ _ _ [] _ _ |- _ => inv A end.
  match goal with A : eval_expr _ _ _ _ (Etempvar OH._t'4 _) ?v, C : sem_cast ?v _ _ _ = Some ?w |- _ => apply RA.ev_temp in A; rewrite PTree.gss in A; injection A as <-; rename C into C4; rename w into sc end.
  match goal with A : eval_expr _ _ _ _ (Ecast _ _) ?v, C : sem_cast ?v _ _ _ = Some ?w |- _ => rename A into Ev1; rename C into Cv1; rename w into w1 end.
  assert (Ew1 : w1 = slot_v pool k).
  { destruct (ev_cast_addr _ _ _ _ _ _ _ _ Ev1) as (b1 & o1 & bf1 & Hl1 & Hc1).
    apply RA.cast_ptr_id in Hc1. subst.
    destruct (lad_at G pool gB Sp HgB CEH Hceh OH._obj k _ _ _ _ _ _ 0 Ev9 Hl1 lad_gfx) as (-> & -> & ->).
    cbn [typeof] in Cv1. apply RA.cast_ptr_id in Cv1. subst w1.
    unfold slot_v. change (Ptrofs.repr 0) with Ptrofs.zero. rewrite Ptrofs.add_zero. reflexivity. }
  subst w1.
  assert (Nsc : ((exists i, sc = Vint i) \/ (exists b o, sc = Vptr b o)) /\ sc = v4).
  { clear - C4. destruct v4; cbn in C4; try discriminate C4; injection C4 as <-; eauto 6. }
  destruct Nsc as (Nsc & ->).
  destruct (GeoShc.geo_shc G pool gB Sp HgB Hceg (fun b fd => fun_res lp _ _ _ (linked12_LO_math lp H12) dm_vset b fd)
     (fun b fd => fun_res lp _ _ _ (linked12_LO_math lp H12) dm_vfc b fd) (fun b fd => fun_res lp _ _ _ (linked12_LO_math lp H12) dm_vsc b fd)
     k Hk _ _ _ _ _ _ _ Hc (V4 _ (Vg _ _ Sp)) Nsc) as (L20 & U).
  exists v4. split; [ exact L20 | ].
  assert (Kb : forall id b o, id <> object_list_processor._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m5 b o = Mem.load Mint32 m4 b o).
  { intros id b o N S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V4 _ (Vg _ _ S))). intros i _. left. exact (Genv.global_addresses_distinct G N S Sp). }
  assert (N1 : area._gLoadedGraphNodes <> object_list_processor._gObjectPool) by (vm_compute; discriminate).
  assert (N2 : area._D_8033A160 <> object_list_processor._gObjectPool) by (vm_compute; discriminate).
  pose proof (Kb _ ln 0 N1 Sn) as Q1. rewrite Lt in Q1. cbn [Mem.loadv] in L3. change (Ptrofs.unsigned Ptrofs.zero) with 0 in L3. rewrite <- Q1 in L3. injection L3 as <-.
  pose proof (Kb _ tb (4 * Int.unsigned z) N2 St) as Q2. refine (eq_trans Q2 _).
  refine (ld_entry G _ m4 tb z v4 _ _ Hz Ev4); [ apply PTree.gss | rewrite PTree.gso by RA.neq; exact Hm4 ].
Qed.
End S.
