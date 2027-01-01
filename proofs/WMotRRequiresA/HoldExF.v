(* ======================================================================= *)
(* HoldExF.v -- EX (NonTerWalk.EX: more, bplace, buddy_env, lists_ok) through *)
(* the slices of the real frame outside update_objects: HoldFrame's Hexs,   *)
(* Hexpre, Hexpost and Hend, all but the frame's rest (RST).                *)
(*   ex_kc      a step that is HoldSteps.KC, and keeps gMarioState, the      *)
(*              coin star's script and "gGfxPoolEnd points into gGfxPools"   *)
(*   ex_fx      a step that writes listed globals only                      *)
(*   sgp_gfx    FOUND: select_gfx_pool (every frame) writes gGfxPoolEnd, a   *)
(*              word EX reads (BuddyGeo.gfx_ok); from its real body the new  *)
(*              value is again an address in gGfxPools                      *)
(*   ex_srd ex_mid ex_rci ex_rnd ex_pre    the poll, the draw, the level's   *)
(*              first slice                                                 *)
(*   ex_cam ex_post   the camera and the level's second slice: only the      *)
(*              view's camera cells change, and EX reads none of them; or    *)
(*              the level ends                                              *)
(*   end_srd end_mid end_rci end_rnd   an ending level stays ending          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor area level_update mario camera save_file surface_load game_init memory buffers behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs Require FpuFloor NoAImpliesNoFlyTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep RenderFlank RenderAnim ClearKeep CollWalk LevelWalk LevelFlank LevelKeep PollFlank PollKeep MidKeep AudioInv CamRows CamFootKit CamFootTable.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require HoldSteps HoldMore BuddyGeo BuddyEnv BuddyPlace ObjLists EnvUnl EnvStage NonTerWalk SavePin HoldEx HoldRend CamStep CamEnd LvlSave.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HM := HoldMore.
Module BE := BuddyEnv.
Module RA := RenderAnim.
Module GI := game_init.
Local Opaque CM.load.
Set Default Timeout 120.
Ltac vmr := vm_compute; reflexivity.

(* ---- 1. select_gfx_pool leaves gGfxPoolEnd in gGfxPools ---- *)
Section SGP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation xs := (exec_stmt function_entry2 G empty_env).
Lemma lv_g : forall le m id ty b o bf, eval_lvalue G empty_env le m (Evar id ty) b o bf -> Genv.find_symbol G id = Some b /\ o = Ptrofs.zero /\ bf = Full.
Proof. intros le m id ty b o bf H. inv H; [ rewrite PTree.gempty in *; discriminate | auto ]. Qed.
Lemma arr_g : forall le m id t n a v, eval_expr G empty_env le m (Evar id (Tarray t n a)) v -> exists b, Genv.find_symbol G id = Some b /\ v = Vptr b Ptrofs.zero.
Proof.
  intros le m id t n a v H. inv H. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply lv_g in L as (S & -> & ->) end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try (match goal with A : access_mode _ = _ |- _ => discriminate A end). eexists. split; [ exact S | reflexivity ].
Qed.
Lemma ptr_add : forall w b o x tb ty m r, (exists t a, ty = tptr t \/ ty = Tarray t a noattr) -> (tb = tuint \/ tb = tint) -> w = Vptr b o ->
  sem_binary_operation G Oadd w ty x tb m = Some r -> exists o', r = Vptr b o'.
Proof.
  intros w b o x tb ty m r (t & a & Ht) Hb -> H. destruct Ht as [-> | ->]; destruct Hb as [-> | ->]; cbn in H; unfold sem_add in H; cbn in H; unfold sem_add_ptr_int in H;
    destruct x; try discriminate H; cbn in H; injection H as <-; eexists; reflexivity.
Qed.
(* gGfxPool->buffer, the pool read to temp x *)
Lemma buf_ptr : forall le m x b o v, le ! x = Some (Vptr b o) ->
  eval_expr G empty_env le m (Efield (Ederef (Etempvar x (tptr (Tstruct GI._GfxPool noattr))) (Tstruct GI._GfxPool noattr)) GI._buffer (tarray (Tunion GI.__549 noattr) 6400)) v ->
  exists o', v = Vptr b o'.
Proof.
  intros le m x b o v Hx H. inv H. match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv L end.
  all: try (match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; discriminate Ht end).
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with L : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv L end. cbn [typeof] in *.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in E; rewrite Hx in E; injection E as <- <- end.
  match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D end; try (match goal with A : access_mode _ = _ |- _ => discriminate A end).
  match goal with D : deref_loc _ _ _ _ _ v |- _ => inv D end; try (match goal with A : access_mode _ = _ |- _ => discriminate A end).
  all: try (match goal with L : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv L end).
  all: eexists; reflexivity.
Qed.
Lemma asg_sc : forall ty m b o v m', access_mode ty = By_value Mint32 -> assign_loc G ty m b o Full v m' -> Mem.store Mint32 m b (Ptrofs.unsigned o) v = Some m'.
Proof. intros ty m b o v m' A H. inv H; [ | congruence ]. match goal with S : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in S end. congruence. Qed.
Lemma ssb_ld : forall m vargs t m' vr, eval_funcall function_entry2 G m (Internal memory.f_set_segment_base_addr) vargs t m' vr ->
  forall b, Genv.find_symbol G memory._sSegmentTable <> Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros m vargs t m' vr Ev b N ch z. destruct (CollWalk.fentry _ _ _ _ _ _ _ Ev eq_refl) as (le & le' & out & _ & X). cbn [memory.f_set_segment_base_addr fn_body] in X.
  assert (S1 : forall le0 m0 t0 le1 m1 o0, xs le0 m0 (Ssequence (Sset memory._t'1 (Ederef (Ebinop Oadd (Evar memory._sSegmentTable (tarray tuint 32)) (Etempvar memory._segment tint) (tptr tuint)) tuint))
     (Sreturn (Some (Etempvar memory._t'1 tuint)))) t0 le1 m1 o0 -> m1 = m0).
  { intros le0 m0 t0 le1 m1 o0 Y. apply RA.seq_inv in Y as [(t1 & le2 & m2 & t2 & Y1 & Y2) | (Y1 & _)].
    - apply RA.set_inv in Y1 as (? & _ & _ & -> & _). inv Y2. reflexivity.
    - apply RA.set_inv in Y1 as (? & _ & _ & -> & _). reflexivity. }
  apply RA.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
    apply RA.assign_inv in X1 as (b1 & o1 & bf & v2 & v & L & _ & _ & A & _ & E); [ | contradiction ].
  apply S1 in X2. subst m1.
  inv L. match goal with E : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in E as (w1 & w2 & E1 & _ & Op) end.
  apply arr_g in E1 as (bt & Sb & ->). cbn [typeof] in Op. destruct (ptr_add _ bt Ptrofs.zero _ _ _ _ _ (ex_intro _ tuint (ex_intro _ 32 (or_intror eq_refl))) (or_intror eq_refl) eq_refl Op) as (o' & Eo). injection Eo as -> _.
  apply asg_sc in A; [ | reflexivity ]. apply (Mem.load_store_other _ _ _ _ _ _ A). left. intros ->. exact (N Sb).
Qed.
Ltac sq H t1 le1 m1 t2 X1 X2 :=
  let Xn := fresh "Xn" in
  apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
    [ | exfalso; refine (Xn (ObjPhase.falls_out _ _ _ _ _ _ _ _ _ _ X1)); vm_compute; reflexivity ].
Ltac glb Sa Sb := let X := fresh in intros ->; pose proof (Genv.genv_vars_inj G _ _ Sa Sb) as X; vm_compute in X; discriminate X.

Theorem sgp_gfx : forall m m', MidKeep.sgp_call lp m m' -> BuddyGeo.gfx_ok G m'.
Proof.
  intros m m' (t & vr & Ev). destruct (CollWalk.fentry _ _ _ _ _ _ _ Ev eq_refl) as (le & le' & out & _ & X). clear Ev. cbn [GI.f_select_gfx_pool fn_body] in X.
  sq X t1 le1 m1 t2 XA X. sq X t3 le3 m3 t4 XB X. sq X t5 le5 m5 t6 XC X. sq X t7 le7 m7 t8 XD XE.
  (* gGfxPool = &gGfxPools[..] *)
  sq XA s1 l1 n1 s2 A1 A2. apply RA.set_inv in A1 as (x0 & _ & -> & -> & _).
  apply RA.assign_inv in A2 as (bp & op & bf & v2 & v & L & E & C & A & -> & _). apply lv_g in L as (Sp & -> & ->).
  apply RA.ev_binop in E as (w1 & w2 & E1 & _ & Op). apply arr_g in E1 as (bg & Sg & ->). cbn [typeof] in Op, C.
  destruct (ptr_add _ bg Ptrofs.zero _ _ _ _ _ (ex_intro _ (Tstruct GI._GfxPool noattr) (ex_intro _ 2 (or_intror eq_refl))) (or_introl eq_refl) eq_refl Op) as (o1 & ->).
  cbn in C. injection C as <-. apply asg_sc in A; [ | reflexivity ].
  pose proof (Mem.load_store_same _ _ _ _ _ _ A) as L1. cbn [Val.load_result] in L1. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *. clear A.
  assert (Rd : forall k n x v0, Mem.load Mint32 n bp 0 = Some (Vptr bg o1) -> eval_expr G empty_env k n (Evar GI._gGfxPool (tptr (Tstruct GI._GfxPool noattr))) v0 ->
    (PTree.set x v0 k) ! x = Some (Vptr bg o1)).
  { intros k n x v0 Ln R. destruct (CollWalk.evg G n k _ _ v0 Mint32 R eq_refl) as (b2 & S2 & L2). rewrite Sp in S2. injection S2 as <-. cbn [Mem.loadv] in L2.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in L2. rewrite Ln in L2. injection L2 as <-. apply PTree.gss. }
  (* set_segment_base_addr *)
  assert (L3 : Mem.load Mint32 m3 bp 0 = Some (Vptr bg o1)).
  { sq XB s3 l3 n3 s4 B1 B2. apply RA.set_inv in B1 as (x1 & _ & -> & -> & _).
    apply RA.call_inv in B2 as (ta & tr & cc & vf & va & fd & vres & _ & Ef & _ & Ff & _ & Evc & _).
    inv Ef. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply lv_g in L as (Sf & -> & ->) end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try (match goal with A : access_mode _ = _ |- _ => discriminate A end).
    rewrite (ObjPhase.fun_of lp memory.prog memory._set_segment_base_addr _ (linked12_LO_memory lp H12) eq_refl _ fd Sf Ff) in Evc.
    rewrite (ssb_ld _ _ _ _ _ Evc bp); [ exact L1 | ]. intros S2. pose proof (Genv.genv_vars_inj G _ _ Sp S2) as X0. vm_compute in X0. discriminate X0. }
  assert (St : forall k n x id ty rhs tt k' n' oo,
    xs k n (Ssequence (Sset x (Evar GI._gGfxPool (tptr (Tstruct GI._GfxPool noattr)))) (Sassign (Evar id ty) rhs)) tt k' n' oo ->
    Pos.eqb id GI._gGfxPool = false -> access_mode ty = By_value Mint32 -> Mem.load Mint32 n bp 0 = Some (Vptr bg o1) ->
    Mem.load Mint32 n' bp 0 = Some (Vptr bg o1)).
  { intros k n x id ty rhs tt k' n' oo Y Ne Am Ln. apply RA.seq_inv in Y as [(s5 & l5 & n5 & s6 & Y1 & Y2) | (Y1 & Yn)];
      apply RA.set_inv in Y1 as (x2 & _ & _ & -> & Eo); [ | contradiction ].
    apply RA.assign_inv in Y2 as (b2 & o2 & bf2 & v3 & v4 & L & _ & _ & A & _). apply lv_g in L as (S2 & -> & ->). apply asg_sc in A; [ | exact Am ].
    rewrite <- Ln. apply (Mem.load_store_other _ _ _ _ _ _ A). left. intros <-. rewrite (Genv.genv_vars_inj G _ _ S2 Sp), Pos.eqb_refl in Ne. discriminate Ne. }
  pose proof (St _ _ _ _ _ _ _ _ _ _ XC eq_refl eq_refl L3) as L5. pose proof (St _ _ _ _ _ _ _ _ _ _ XD eq_refl eq_refl L5) as L7.
  (* gGfxPoolEnd *)
  sq XE s7 l7 n7 s8 E1 E2. apply RA.set_inv in E1 as (x3 & R & -> & -> & _). pose proof (Rd _ _ GI._t'1 _ L7 R) as Hx.
  apply RA.assign_inv in E2 as (be & oe & bfe & v5 & v6 & L & E & C & A & _). apply lv_g in L as (Se & -> & ->). apply asg_sc in A; [ | reflexivity ].
  apply RA.ev_cast in E as (v7 & E & C1). apply RA.ev_binop in E as (w3 & w4 & E3 & _ & Op2). destruct (buf_ptr _ _ _ _ _ _ Hx E3) as (o3 & ->). cbn [typeof] in Op2, C1, C.
  destruct (ptr_add _ bg o3 _ _ _ _ _ (ex_intro _ (Tunion GI.__549 noattr) (ex_intro _ 6400 (or_intror eq_refl))) (or_intror eq_refl) eq_refl Op2) as (o4 & ->).
  cbn in C1. injection C1 as <-. cbn in C. injection C as <-.
  exists be, bg, o4. split; [ exact Se | split; [ exact Sg | ] ]. exact (Mem.load_store_same _ _ _ _ _ _ A).
Qed.
End SGP.

(* ---- 2. EX through the slices ---- *)
Section EXF.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation EX := (NW.EX lp).
Notation endg := (HF.endg lp).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation phiw := (RenderKeep.phiw lp bm).
Notation KC := (HoldSteps.KC lp bm pool).

(* buddy_env's own words, but gGfxPoolEnd *)
Definition GMS : list ident := [mario._gMarioState; behavior_data._bhvBowserCourseRedCoinStar].
Lemma env_st : forall m m', HoldSame.SF lp m m' -> HoldSame.SV0 lp pool m m' ->
  (forall id b, In id GMS -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m') -> BE.buddy_env G m -> BE.buddy_env G m'.
Proof.
  intros m m' F S K Gx E. apply (EnvStage.env_mk lp); [ constructor | exact (HoldSame.sv_sav0 lp pool m m' S (BE.be_file _ _ E)) ].
  - intros bp bs Sb Ss. rewrite (K _ bp (or_introl eq_refl) Sb). exact (BE.be_ptr _ _ E bp bs Sb Ss).
  - exact (EnvStage.sf_flr lp m m' F (BE.be_flr _ _ E)).
  - exact (Gx (BE.be_gfx _ _ E)).
  - intros b Sb. rewrite (K _ b (or_intror (or_introl eq_refl)) Sb). exact (BE.be_rcs _ _ E b Sb).
Qed.
Lemma gfx_kp : forall m m', (forall b, Genv.find_symbol G memory._gGfxPoolEnd = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m'.
Proof. intros m m' K (b & bg & o & S1 & S2 & L). exists b, bg, o. split; [ exact S1 | split; [ exact S2 | ] ]. rewrite (K b S1). exact L. Qed.

(* the view kept, a footprint of any shape *)
Lemma ex_same : forall {si : HF.stg}, forall m m', OW.obj_w G bm m -> HoldSame.SV0 lp pool m m' -> HoldSame.SF lp m m' ->
  (forall id b, In id (OLP._gMarioObject :: GMS) -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m') ->
  (forall k, Mem.load Mint32 m' pool (k * OW.OSZ + 400) = Mem.load Mint32 m pool (k * OW.OSZ + 400)) ->
  Mem.load Mfloat32 m' bm HM.M_PY = Mem.load Mfloat32 m bm HM.M_PY ->
  (forall v, rd_view G m = Some v -> rd_view G m' = Some v) -> (EX si) m -> (EX si) m'.
Proof.
  intros si m m' O S F K Gx Kw Ky Vw H.
  assert (Ky' : forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY).
  { intros b Sb. rewrite Hbm_sym in Sb. injection Sb as <-. exact Ky. }
  refine (proj1 (HoldEx.ex_view lp bm pool la Hp Hl false m m' O S F _ _ _ _ (fun W => False_ind _ (Bool.diff_false_true W)) (conj H (fun W => False_ind _ (Bool.diff_false_true W))))).
  - intros b ch z Sb. exact (K _ b (or_introl eq_refl) Sb ch z).
  - exact (env_st m m' F S (fun id b I => K id b (or_intror I)) Gx).
  - intros k _ x L. exists x. split; [ rewrite Kw; exact L | reflexivity ].
  - intros v V. exists v. split; [ exact (Vw v V) | ]. do 3 (split; [ reflexivity | ]). split; [ intros T; exact (conj T Ky') | ].
    split; [ reflexivity | intros _ _; exact (conj eq_refl Ky') ].
Qed.
Lemma ex_kc : forall {si : HF.stg}, forall m m', OW.obj_w G bm m -> phiw m -> KC m m' ->
  (forall z, z = M_PX \/ z = M_PZ \/ z = HM.M_PY -> Mem.load Mfloat32 m' bm z = Mem.load Mfloat32 m bm z) ->
  (forall id b, In id GMS -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m') ->
  (forall k, Mem.load Mint32 m' pool (k * OW.OSZ + 400) = Mem.load Mint32 m pool (k * OW.OSZ + 400)) -> (EX si) m -> (EX si) m'.
Proof.
  intros si m m' O Ph K Px Kg Gx Kw H. pose proof (HoldSteps.kc_sv lp bm Hbm_sym pool m m' Ph K) as S. pose proof (HoldSteps.kc_sf lp bm pool m m' O K) as F.
  apply (ex_same m m' O S F); [ | exact Gx | exact Kw | exact (Px _ (or_intror (or_intror eq_refl))) | | exact H ].
  - intros id b [<- | I] Sb; [ | exact (Kg id b I Sb) ]. apply (HoldSteps.kc_g _ _ _ _ _ K OLP._gMarioObject b); [ inl | exact Sb ].
  - intros v V. destruct (view_t lp pool la Hp Hl m v V) as (T0 & X0 & Z0).
    rewrite (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O S V); [ destruct v; reflexivity | | | ].
    + rewrite (HoldSteps.kc_gl lp bm pool m m' TS K ltac:(inl)). exact T0.
    + rewrite (HoldSteps.kc_ms lp bm Hbm_sym m m' _ _ (Px _ (or_introl eq_refl))). exact X0.
    + rewrite (HoldSteps.kc_ms lp bm Hbm_sym m m' _ _ (Px _ (or_intror (or_introl eq_refl)))). exact Z0.
Qed.

(* ---- a step that writes only listed globals ---- *)
Definition xoff (Xs : list ident) : bool := forallb (fun id => negb (existsb (Pos.eqb id) (MS :: Xs))) (OLP._gObjectPool :: GMS).
Lemma xoff_in : forall Xs id, xoff Xs = true -> In id (OLP._gObjectPool :: GMS) -> existsb (Pos.eqb id) (MS :: Xs) = false.
Proof. intros Xs id Q I. pose proof (proj1 (forallb_forall _ _) Q id I) as R. cbv beta in R. apply negb_true_iff in R. exact R. Qed.
Lemma ex_fx0 : forall {si : HF.stg}, forall Xs m m', HoldSteps.fx_off Xs = true -> xoff Xs = true -> LevelWalk.fx lp bm Xs m m' -> OW.obj_w G bm m -> phiw m ->
  (BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m') -> (EX si) m -> (EX si) m'.
Proof.
  intros si Xs m m' Q Q2 F O Ph Gx H. destruct (HoldSteps.fx_kc lp bm Hbm_sym pool Hp Xs m m' Q F) as (K & Kb & Kg).
  apply (ex_kc m m' O Ph K); [ | | exact Gx | | exact H ].
  - intros z Z. apply Kb. unfold M_PX, M_PZ, HM.M_PY in Z. cbn [size_chunk]. lia.
  - intros id b I. apply Kg. exact (xoff_in Xs id Q2 (or_intror I)).
  - intros k. apply (Kg OLP._gObjectPool pool); [ exact (xoff_in Xs _ Q2 (or_introl eq_refl)) | exact Hp ].
Qed.
Lemma fx_gfx : forall Xs m m', HoldSteps.fx_off Xs = true -> existsb (Pos.eqb memory._gGfxPoolEnd) (MS :: Xs) = false -> LevelWalk.fx lp bm Xs m m' ->
  BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m'.
Proof.
  intros Xs m m' Q N F. destruct (HoldSteps.fx_kc lp bm Hbm_sym pool Hp Xs m m' Q F) as (_ & _ & Kg). apply gfx_kp. intros b Sb. exact (Kg _ b N Sb).
Qed.
Lemma ex_fx : forall {si : HF.stg}, forall Xs m m', HoldSteps.fx_off Xs = true -> xoff Xs = true -> existsb (Pos.eqb memory._gGfxPoolEnd) (MS :: Xs) = false ->
  LevelWalk.fx lp bm Xs m m' -> OW.obj_w G bm m -> phiw m -> (EX si) m -> (EX si) m'.
Proof. intros si Xs m m' Q Q2 N F O Ph. exact (ex_fx0 Xs m m' Q Q2 F O Ph (fx_gfx Xs m m' Q N F)). Qed.
Lemma fx_end : forall Xs m m', HoldSteps.fx_off Xs = true -> existsb (Pos.eqb level_update._sCurrPlayMode) (MS :: Xs) = false -> LevelWalk.fx lp bm Xs m m' -> endg m -> endg m'.
Proof.
  intros Xs m m' Q N F (b & S & L). destruct (HoldSteps.fx_kc lp bm Hbm_sym pool Hp Xs m m' Q F) as (_ & _ & Kg).
  exists b. split; [ exact S | ]. rewrite (Kg _ b N S). exact L.
Qed.

(* ---- the poll ---- *)
Lemma mid_fx : forall m m', MidKeep.mid_call lp m m' -> Fw m -> exists i, LevelWalk.fx lp bm MidKeep.agt_gvars m i /\ LevelWalk.fx lp bm MidKeep.sgp_gvars i m'
  /\ MidKeep.sgp_call lp i m' /\ phiw i /\ OW.obj_w G bm i.
Proof.
  intros m m' (i & C1 & C2) (Ok & Ph & O).
  destruct (MidKeep.agt_keeps lp H12 Hfloor bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 m i C1 Ok Ph) as (_ & Ph1 & _ & O1).
  exists i. split; [ | split; [ | split; [ exact C2 | exact (conj Ph1 (O1 O)) ] ] ].
  - destruct C1 as (t & v & E). exact (proj2 (MidKeep.call_fx lp bm MidKeep.agt_gvars _ [] m i t v (MidKeep.fw_agt lp H12 Hfloor m) (MidKeep.PS_agt lp H12) E eq_refl)).
  - destruct C2 as (t & v & E). exact (proj2 (MidKeep.call_fx lp bm MidKeep.sgp_gvars _ MidKeep.fl_sgp i m' t v (MidKeep.fw_sgp lp H12 Hfloor i) (MidKeep.PS_sgp lp H12) E eq_refl)).
Qed.
Lemma rci_fxs : forall m m', Fw m -> PollFlank.pif_a_real G m = false -> PollFlank.rci_call lp m m' -> LevelWalk.fx lp bm PollFlank.rci_gvars m m'.
Proof.
  intros m m' (Ok & Ph & O) Na C.
  pose proof (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) as Hsp.
  pose proof Ph as (_ & _ & _ & Hf & _ & _ & (_ & _ & _ & Hcw & _)).
  apply (PollKeep.rci_fx lp H12 Hfloor Hsq bm m m' C).
  exact (proj2 (PollFlank.poll_ok_foot lp H12 Hfloor Hsq bm bc oc0 SafeB HSafeB_syms Hsp m m' Ok Hf Hcw Na C)).
Qed.
Theorem ex_srd : forall {si : HF.stg}, forall m m', Fw m -> (EX si) m -> PollFlank.srd_call lp m m' -> (EX si) m'.
Proof. intros si m m' (_ & Ph & O) H C. exact (ex_fx PollKeep.srd_gvars m m' ltac:(vmr) ltac:(vmr) ltac:(vmr) (PollKeep.srd_fx lp H12 Hfloor bm m m' C) O Ph H). Qed.
Theorem ex_mid : forall {si : HF.stg}, forall m m', Fw m -> (EX si) m -> MidKeep.mid_call lp m m' -> (EX si) m'.
Proof.
  intros si m m' F H C. destruct (mid_fx m m' C F) as (i & F1 & F2 & C2 & Phi & Oi). destruct F as (_ & Ph & O).
  apply (ex_fx0 MidKeep.sgp_gvars i m' ltac:(vmr) ltac:(vmr) F2 Oi Phi (fun _ => sgp_gfx lp H12 i m' C2)).
  exact (ex_fx MidKeep.agt_gvars m i ltac:(vmr) ltac:(vmr) ltac:(vmr) F1 O Ph H).
Qed.
Theorem ex_rci : forall {si : HF.stg}, forall m m', Fw m -> PollFlank.pif_a_real G m = false -> (EX si) m -> PollFlank.rci_call lp m m' -> (EX si) m'.
Proof. intros si m m' F Na H C. exact (ex_fx PollFlank.rci_gvars m m' ltac:(vmr) ltac:(vmr) ltac:(vmr) (rci_fxs m m' F Na C) (proj2 (proj2 F)) (proj1 (proj2 F)) H). Qed.
Theorem end_srd : forall m m', endg m -> PollFlank.srd_call lp m m' -> endg m'.
Proof. intros m m' H C. exact (fx_end PollKeep.srd_gvars m m' ltac:(vmr) ltac:(vmr) (PollKeep.srd_fx lp H12 Hfloor bm m m' C) H). Qed.
Theorem end_mid : forall m m', Fw m -> endg m -> MidKeep.mid_call lp m m' -> endg m'.
Proof.
  intros m m' F H C. destruct (mid_fx m m' C F) as (i & F1 & F2 & _).
  exact (fx_end MidKeep.sgp_gvars i m' ltac:(vmr) ltac:(vmr) F2 (fx_end MidKeep.agt_gvars m i ltac:(vmr) ltac:(vmr) F1 H)).
Qed.
Theorem end_rci : forall m m', Fw m -> PollFlank.pif_a_real G m = false -> endg m -> PollFlank.rci_call lp m m' -> endg m'.
Proof. intros m m' F Na H C. exact (fx_end PollFlank.rci_gvars m m' ltac:(vmr) ltac:(vmr) (rci_fxs m m' F Na C) H). Qed.

(* ---- the draw ---- *)
Theorem ex_rnd : forall {si : HF.stg}, forall m m', Fw m -> (EX si) m -> RenderFlank.render_call lp bm m m' -> (EX si) m'.
Proof.
  intros si m m' (_ & Ph & O) H C. destruct (HoldRend.rnd_kc lp H12 bm Hbm_sym pool Hp m m' Ph O C) as (K & Kb & Kg).
  apply (ex_kc m m' O Ph K); [ intros z _; apply Kb | | | | exact H ].
  - intros id b I Sb. apply (Kg id b Sb). destruct I as [<- | [<- | []]]; vmr.
  - apply gfx_kp. intros b Sb. exact (Kg memory._gGfxPoolEnd b Sb ltac:(vmr)).
  - intros k. destruct (HoldRend.rnd_eff lp H12 bm pool Hp m m' Ph O C) as (km & _ & _ & R).
    apply R; [ exact (HoldRend.rg_ne lp _ pool Hp ltac:(vmr)) | right ]. cbn [size_chunk]. unfold OW.OSZ. lia.
Qed.
Theorem end_rnd : forall m m', Fw m -> endg m -> RenderFlank.render_call lp bm m m' -> endg m'.
Proof.
  intros m m' (_ & Ph & O) (b & S & L) C. destruct (HoldRend.rnd_kc lp H12 bm Hbm_sym pool Hp m m' Ph O C) as (_ & _ & Kg).
  exists b. split; [ exact S | ]. rewrite (Kg _ b S ltac:(vmr)). exact L.
Qed.

(* ---- the level phase's first slice: gHudDisplay.timer ---- *)
(* play_mode_normal ran, so the mode is NORMAL here: the objects phase carries it (NonTerWalk.EXm) *)
Theorem ex_pre : forall {si : HF.stg}, forall m m', Fw m -> (EX si) m -> LevelFlank.level_pre_call lp m m' -> NonTerWalk.EXm lp true si m'.
Proof.
  intros si m m' (Ok & Ph & O) H0 C.
  assert (H : NonTerWalk.EXm lp true si m) by (split; [ exact H0 | intros _ b Sb; exact (proj1 C b Sb) ]). clear H0.
  destruct (LevelKeep.pre_timer lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 m m' C Ph Ok) as (le & t & le' & out & X).
  destruct (HoldSteps.timer_store lp _ _ _ _ _ _ X) as [-> | (b & ch & z & v & S & St)]; [ exact H | ].
  exact (HoldEx.ex_glob0 lp bm SafeB Hbm_sym pool la Hp Hl true level_update._gHudDisplay b ch z v m m' S ltac:(vmr) St O Ph H).
Qed.

(* ---- the camera, and the level phase's second slice ---- *)
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Lemma gms_cam : forallb (fun g => negb (CamFootKit.mem_idf g CamFootTable.cf_FP) && negb (CamFootKit.mem_idf g CamFootTable.cf_XP)
  && negb (CamFootKit.mem_idf g (map fst CamFootTable.cf_pins))) [memory._gGfxPoolEnd; behavior_data._bhvBowserCourseRedCoinStar] = true.
Proof. vmr. Qed.
Theorem ex_cam : forall {si : HF.stg}, forall m m', Fw m -> HH Se m -> LevelFlank.cam_step lp m m' -> (EX si) m -> (EX si) m'.
Proof.
  intros si m m' F H C E. pose proof F as (Ok & Ph & O). destruct (HoldEx.hh_v lp bm bc oc0 SafeB pool la Se m H) as (v & V).
  assert (R : exists w, CamStep.camr lp m m' v w) by (eapply CamEnd.cam_ok; eassumption). destruct R as (w & R).
  assert (Fp : CamRows.cam_fp lp m m') by (eapply CamStep.cam_foot; eassumption).
  assert (Nx : Ple (Genv.genv_next G) (Mem.nextblock m)) by (eapply CamStep.phiw_next; exact Ph).
  pose proof (CamRows.cam_globals_of lp _ CamStep.camk_off m m' Fp Nx) as K. pose proof (CamRows.cam_globals_of lp _ gms_cam m m' Fp Nx) as Kg.
  assert (S : HoldSame.SV0 lp pool m m') by (eapply CamStep.fp_sv0; eassumption). assert (Sf : HoldSame.SF lp m m') by (eapply CamStep.fp_sf; eassumption).
  pose proof (CamStep.r_cam _ _ _ _ _ R) as Cm.
  assert (Ky : forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY).
  { intros b Sb. pose proof (CamStep.r_xz _ _ _ _ _ R SavePin.M_PY (or_intror (or_intror eq_refl))) as X. unfold gl, HoldSame.MS in X. rewrite Sb, !CM.load_eq in X. exact X. }
  refine (proj1 (HoldEx.ex_view lp bm pool la Hp Hl false m m' O S Sf _ _ _ _ (fun W => False_ind _ (Bool.diff_false_true W)) (conj E (fun W => False_ind _ (Bool.diff_false_true W))))).
  - intros b ch z Sb. exact (K OLP._gMarioObject b ltac:(inl) Sb ch z).
  - apply (env_st m m' Sf S).
    { intros id b [<- | [<- | []]] Sb ch z; [ | exact (Kg _ b (or_intror (or_introl eq_refl)) Sb ch z) ].
      (* no assignment to gMarioState in the camera's code *)
      pose proof (CamStep.r_gms _ _ _ _ _ R ch z) as X. unfold gl in X. rewrite Sb, !CM.load_eq in X. exact X. }
    apply gfx_kp. intros b Sb. exact (Kg _ b (or_introl eq_refl) Sb).
  - intros k _ x L. exists x. split; [ rewrite (K OLP._gObjectPool pool ltac:(inl) Hp); exact L | reflexivity ].
  - intros v1 V1. rewrite V in V1. injection V1 as <-. exists w.
    assert (W : rd_view G m' = Some w).
    { destruct (view_t lp pool la Hp Hl m v V) as (_ & X0 & Z0). rewrite (CamStep.c_mk _ _ Cm).
      apply (sv_view0 lp bm SafeB pool la Hp Hl m m' v _ _ _ _ _ _ O S V (CamStep.r_unl _ _ _ _ _ R) (CamStep.r_t _ _ _ _ _ R)); try apply R;
        [ rewrite (CamStep.r_xz _ _ _ _ _ R) by auto; exact X0 | rewrite (CamStep.r_xz _ _ _ _ _ R) by auto; exact Z0 ]. }
    split; [ exact W | ]. rewrite (CamStep.c_mk _ _ Cm). do 3 (split; [ reflexivity | ]). split; [ intros T; exact (conj T Ky) | ].
    split; [ reflexivity | intros _ _; exact (conj eq_refl Ky) ].
Qed.
Hypothesis Huc : LevelKeep.uc_keeps lp bm MWF SafeB.
Hypothesis Hphi_row : forall m m', LevelFlank.cam_step lp m m' -> HH Se m -> RenderKeep.phiw lp bm m -> RenderKeep.phiw lp bm m'.
Hypothesis Hcow : forall m m', LevelFlank.cam_step lp m m' -> HH Se m -> mem_ok_lp bm MWF m -> phiw m -> OW.obj_w G bm m -> OW.obj_w G bm m'.
Theorem ex_post : forall {si : HF.stg}, forall m m', Fw m -> HH Se m -> (EX si) m -> LevelFlank.level_post_call lp m m' -> (EX si) m' \/ endg m'.
Proof.
  intros si m m' (Ok & Ph & O) H He C.
  destruct (linkorder_resolves_symbol lp level_update.prog level_update._sCurrPlayMode _ (linked12_LO_lvl lp H12) ltac:(vmr)) as (bp & Hbp).
  destruct (LvlSave.post_save lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hfloor bp Hbp (fun a => HH Se a /\ (EX si) a) m m' Huc
              (fun a b Cs Q => Hphi_row a b Cs (proj1 Q)) ltac:(intros m1 N1 _; split; [ eapply CamStep.hud_HH; try eassumption; exact (conj Ok (conj Ph O)) | exact (ex_fx LvlSave.NY m m1 CamStep.ny_off ltac:(vmr) ltac:(vmr) N1 O Ph He) ]) C Ok Ph)
    as (m1 & m2 & S1' & (H1 & E1) & Ok1 & Ph1 & Cs & Ok2 & Ph2 & E & _).
  assert (O1 : OW.obj_w G bm m1) by (eapply CamStep.nx_ow; eassumption). pose proof (Hcow m1 m2 Cs H1 Ok1 Ph1 O1) as O2.
  pose proof (ex_cam m1 m2 (conj Ok1 (conj Ph1 O1)) H1 Cs E1) as E2.
  destruct E as [N2 | E]; [ left | right; exists bp; exact (conj Hbp E) ].
  edestruct CamStep.fxf_sv as (Kb & Kg & _ & _ & S & Sf & Vw); [ exact Hbm_sym | exact SafeB | exact Hp | exact Hl | exact N2 | exact O2 | exact Ph2 | ].
  apply (ex_same m2 m' O2 S Sf); [ | | | | exact Vw | exact E2 ].
  - intros id b I Sb. apply (Kg id b); [ | exact Sb ]. destruct I as [<- | [<- | [<- | []]]]; vmr.
  - apply gfx_kp. intros b Sb. exact (Kg memory._gGfxPoolEnd b ltac:(vmr) Sb).
  - intros k. exact (Kg OLP._gObjectPool pool ltac:(vmr) Hp _ _).
  - pose proof (Kb Mfloat32 HM.M_PY ltac:(vm_compute; discriminate)) as X. unfold gl, HoldSame.MS in X. rewrite Hbm_sym, !CM.load_eq in X. exact X.
Qed.
End EXF.
