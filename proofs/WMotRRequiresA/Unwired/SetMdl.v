(* SetMdl.v (unwired: for the drawing walk) -- cur_obj_set_model with a loaded model id keeps SlotGfx.SG (ModelIds.sites_ok: its callers' ids are). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjAlloc ObjCreate ObjMake ObjGeo ObjOrigin.
From SM64.Proofs.WMotRRequiresA Require ObjSelf RenderAnim.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx.
From SM64.Generated Require object_list_processor area.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Definition SHL : expr := Efield (GFX (Ederef (Etempvar OH._t'1 (tptr OTH)) OTH)) OH._sharedChild (tptr GNH).
Lemma body_eq : fn_body OH.f_cur_obj_set_model = Ssequence (Sset OH._t'1 (Evar OH._gCurrentObject (tptr OTH)))
  (Ssequence (Sset OH._t'2 (Evar OH._gLoadedGraphNodes PPG)) (Ssequence (Sset OH._t'3 (Ederef (Ebinop Oadd (Etempvar OH._t'2 PPG) (Etempvar OH._modelID tint) PPG) (tptr GNH)))
    (Sassign SHL (Etempvar OH._t'3 (tptr GNH))))).
Proof. reflexivity. Qed.
Lemma lad_sh : ObjSelf.lad CEH [OH._t'1] SHL = Some 20. Proof. vm_compute. reflexivity. Qed.
Lemma loaded_rng : forall z, In z ModelIds.LOADED -> 0 <= z < 256.
Proof. intros z I. assert (F : forallb (fun z => (0 <=? z) && (z <? 256)) ModelIds.LOADED = true) by reflexivity. rewrite forallb_forall in F. specialize (F z I). apply andb_prop in F as (A & B). lia. Qed.
Lemma ld_entry : forall (ge : genv) le m tb z v, le ! OH._t'2 = Some (Vptr tb Ptrofs.zero) -> le ! OH._modelID = Some (Vint (Int.repr z)) -> 0 <= z < 256 ->
  eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Etempvar OH._t'2 PPG) (Etempvar OH._modelID tint) PPG) (tptr GNH)) v -> Mem.load Mint32 m tb (4 * z) = Some v.
Proof.
  intros ge le m tb z v T M R H. inv H.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in Hb as (v1 & v2 & E1 & E2 & B) end.
  apply RA.ev_temp in E1. apply RA.ev_temp in E2. rewrite T in E1. rewrite M in E2. injection E1 as <-. injection E2 as <-.
  cbn -[Ptrofs.add Ptrofs.mul Ptrofs.repr Int.repr] in B. injection B as <- <-.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try discriminate.
  match goal with A : access_mode _ = By_value _ |- _ => cbn in A; injection A as <- end.
  match goal with L : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in L; rename L into L0 end.
  assert (Eo : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed (Int.repr z)))) = 4 * z).
  { rewrite Ptrofs.add_zero_l. unfold ptrofs_of_int, Ptrofs.of_ints, Ptrofs.mul. rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr z), Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia. }
  rewrite <- Eo. exact L0.
Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
(* its one store *)
Theorem set_store : forall pool go tb k z m t m' vr, Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_helpers._gCurrentObject = Some go ->
  Genv.find_symbol G area._D_8033A160 = Some tb -> (forall ln, Genv.find_symbol G area._gLoadedGraphNodes = Some ln -> Mem.load Mint32 m ln 0 = Some (Vptr tb Ptrofs.zero)) ->
  0 <= k < NSLOT -> Mem.load Mint32 m go 0 = Some (slot_v pool k) -> 0 <= z < 256 ->
  eval_funcall function_entry2 G m (Internal OH.f_cur_obj_set_model) [Vint (Int.repr z)] t m' vr ->
  exists v, Mem.load Mint32 m tb (4 * z) = Some v /\ Mem.store Mint32 m pool (k * OSZ + 20) v = Some m'.
Proof.
  intros pool go tb k z m t m' vr Sp Sg St LT Hk Lg Rz H.
  destruct dm_gco as (gd & Hdm).
  destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (gB & HgB).
  assert (Hceh : ObjSelf.cext G CEH) by exact (cenv_of lp _ (linked12_LO_object_helpers lp H12)).
  destruct (fcall_inv0 G OH.f_cur_obj_set_model m _ t m' _ eq_refl H) as (le & le' & out & Hbd & Hx & _).
  cbn [fn_params OH.f_cur_obj_set_model bind_parameter_temps] in Hbd. injection Hbd as Hle.
  assert (Hm : le ! OH._modelID = Some (Vint (Int.repr z))) by (rewrite <- Hle; apply PTree.gss). clear Hle.
  rewrite body_eq in Hx.
  sq Hx t0 le0 m0 tr X0 Y0. sq Y0 t1 le1 m1 tr1 X1 Y1. sq Y1 t2 le2 m2 tr2 X2 X3.
  apply RA.set_inv in X0 as (v0 & Ev0 & -> & -> & _). apply RA.set_inv in X1 as (v1 & Ev1 & -> & -> & _). apply RA.set_inv in X2 as (v2 & Ev2 & -> & -> & _).
  destruct (RA.ev_gvar _ _ _ _ _ (tptr OTH) _ Mint32 (PTree.gempty _ _) eq_refl Ev0) as (b0 & S0' & L0). rewrite Sg in S0'. injection S0' as <-.
  cbn [Mem.loadv] in L0. change (Ptrofs.unsigned Ptrofs.zero) with 0 in L0. rewrite Lg in L0. injection L0 as <-.
  destruct (RA.ev_gvar _ _ _ _ _ PPG _ Mint32 (PTree.gempty _ _) eq_refl Ev1) as (ln & Sn & L1). cbn [Mem.loadv] in L1. change (Ptrofs.unsigned Ptrofs.zero) with 0 in L1.
  pose proof (LT ln Sn) as Lt. rewrite Lt in L1. injection L1 as <-.
  assert (Le : Mem.load Mint32 m tb (4 * z) = Some v2).
  { refine (ld_entry G _ m tb z v2 _ _ Rz Ev2); [ apply PTree.gss | rewrite !PTree.gso by RA.neq; exact Hm ]. }
  apply RA.assign_inv in X3 as (b & o & bf & w2 & w & Hl & He & Hc & Has & _ & _).
  match type of Hl with eval_lvalue _ _ ?L _ _ _ _ _ => assert (T1 : L ! OH._t'1 = Some (slot_v pool k)) by (rewrite PTree.gso by RA.neq; rewrite PTree.gso by RA.neq; apply PTree.gss) end.
  destruct (lad_at G pool gB Sp HgB CEH Hceh OH._t'1 k _ _ _ b o bf 20 T1 Hl lad_sh) as (-> & -> & ->).
  apply RA.ev_temp in He. rewrite PTree.gss in He. injection He as <-. cbn [typeof SHL] in Hc. apply RA.cast_ptr_id in Hc. subst w.
  pose proof (RA.store_by_value G (typeof SHL) m pool _ Full v2 m' Mint32 eq_refl eq_refl Has) as Hs.
  rewrite (slot_fld k 20 Hk) in Hs by (unfold OSZ; lia).
  exists v2. split; [ exact Le | exact Hs ].
Qed.
Theorem sg_set_model : forall pool go k z m t m' vr, Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_helpers._gCurrentObject = Some go ->
  (exists tb, Genv.find_symbol G area._D_8033A160 = Some tb) -> 0 <= k < NSLOT -> Mem.load Mint32 m go 0 = Some (slot_v pool k) -> In z ModelIds.LOADED ->
  eval_funcall function_entry2 G m (Internal OH.f_cur_obj_set_model) [Vint (Int.repr z)] t m' vr -> SlotGfx.SG G m -> SlotGfx.SG G m'.
Proof.
  intros pool go k z m t m' vr Sp Sg (tb & St) Hk Lg Iz H S0.
  destruct (set_store pool go tb k z m t m' vr Sp Sg St (fun ln Sn => SlotGfx.sg_tab G m S0 ln tb Sn St) Hk Lg (loaded_rng z Iz) H) as (v & Le & Hs).
  refine (SlotGfx.sg_mdl G m m' pool k v Sp Hk _ Hs S0). right. exists tb, z. split; [ exact St | split; [ exact Iz | exact Le ] ].
Qed.
End S.
