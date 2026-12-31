(* BoxLoadRow.v -- the exclamation box's load keeps BoxTurn.JT: LidLoadRow over BoxPi's context, 12 triangles at scale 2.          *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor behavior_script level_update mario platform_displacement.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require BoxLoad BoxUpd BoxHold LidHold LidUpd LidReal LidPlace WMotRLevel SurfRel SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjLoop BhvStep ClearKeep StepFree SpawnNv NvTab TurnRow HoldTer CtrCall FpuFloor FpuValue SurfRel CannonKeep PollKeep LidView FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf LoadAdds.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadData LidLoad.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidNat LidLoop GhostSwap LoadNv LoadSwap LoadTy LoadKeep BoxPi BoxTurn BoxSlab.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module GS := GhostSwap.
Module SL := surface_load.

Notation BOX := (shf (WMotRLevel.shorts WMotRLevel.box_init)).
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Lemma scrS : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof using Hsyms. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Lemma gsvS : forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
Proof using Hsyms. exact (NvTab.gsv_safe lp SafeB Hsyms). Qed.
Hypothesis HM : LoadKeep.holeM.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT bco bcc k0 m0 st0 := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

Lemma box_sp : In OW.BOXS OW.sp_scripts.
Proof using Type.
  assert (Q : existsb (Pos.eqb OW.BOXS) OW.sp_scripts = true) by (vm_compute; reflexivity).
  revert Q. generalize OW.sp_scripts. intros s Q. apply existsb_exists in Q as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I.
Qed.


Section C.
Variables (bco bcc PB BB : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block) (k0 : Z) (rs : list (list Z)) (x9 y9 z9 : Z) (m0 : mem).
Hypothesis H_co : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis H_cc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis H_bb : Genv.find_symbol G OW.BOXM = Some BB.
Hypothesis H_Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis H_np : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis H_sp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis H_na : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis H_sa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis H_dp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Hypothesis H_k : 0 <= k0 < OW.NSLOT.
Hypothesis Hr0 : OW.rings m0 pool la = Some rs.
Hypothesis Hi0 : In k0 (nth 9 rs []).
Hypothesis Hv0 : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Hypothesis Hvp : Mem.valid_block m0 PB.
Hypothesis Ixyz : In (x9, y9, z9) OW.box_xyz.
Hypothesis LY : OW.pool_lay no so.
Notation oo := (k0 * OW.OSZ).
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation cur := (GS.cur pool bcc oo).
Notation swap := (GS.swap pool bcc oo).
Notation lstP := (lst G PB no so bnp bsp bna bsa bdp).
Notation AG := (LoadSwap.AG G PB).
(* what the update may have written before the load *)
Definition FQ : reg := fun b q => b = bcc \/ BoxUpd.Rg pool oo (fun d => 2 <= d < 608) b q.

Lemma ne : forall x y b b', Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some b' -> Pos.eqb x y = false -> b <> b'.
Proof using Type. intros x1 y1 b b' S S' N <-. rewrite (Genv.genv_vars_inj _ _ _ S S'), Pos.eqb_refl in N. discriminate N. Qed.
Lemma sl_pool : forall b z, Sl pool oo b z -> b = pool /\ (oo + 2 <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604).
Proof using Type. intros b z1 [[(E & D) | (E & D)] | [(E & D) | (E & D)]]; (split; [ exact E | unfold rng in *; lia ]). Qed.
Lemma fq_ld : forall m id b ch q, fr FQ m0 m -> Genv.find_symbol G id = Some b -> Pos.eqb id behavior_script._gCurBhvCommand = false -> Pos.eqb id object_list_processor._gObjectPool = false ->
  Mem.load ch m b q = Mem.load ch m0 b q.
Proof using All.
  intros m id b ch q F S N1 N2. apply (fr_load _ _ _ _ _ _ F (Hv0 _ _ S)). intros i _ [E | (E & _)]; [ exact (ne _ _ _ _ S H_cc N1 E) | exact (ne _ _ _ _ S Hp N2 E) ].
Qed.
Lemma fq_pb : forall m ch q, fr FQ m0 m -> Mem.load ch m PB q = Mem.load ch m0 PB q.
Proof using All. intros m ch q F. apply (fr_load _ _ _ _ _ _ F Hvp). intros i _ [E | (E & _)]; [ exact (H_Gl _ _ H_cc (eq_sym E)) | exact (H_Gl _ _ Hp (eq_sym E)) ]. Qed.
Lemma fq_ag : forall m, fr FQ m0 m -> AG m0 m.
Proof using All.
  intros m F. split; [ | intros; apply fq_pb; exact F ]. intros g b ch q I S. apply (fq_ld m g b ch q F S);
    cbn [ldr app FloorList.part_ids In] in I; repeat (destruct I as [<- | I]; [ reflexivity | ]); destruct I.
Qed.
Lemma buf_at : forall g m, fr FQ m0 m -> Mem.unchanged_on Pfr g m -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) -> buf_pool G m0 -> buf_pool G g.
Proof using All.
  intros g m F U Vs. 
  assert (Q : forall id b ch q, Genv.find_symbol G id = Some b -> Pos.eqb id behavior_script._gCurBhvCommand = false -> Pos.eqb id object_list_processor._gObjectPool = false -> Mem.load ch g b q = Mem.load ch m0 b q).
  { intros id b ch q S N1 N2. rewrite <- (fq_ld m id b ch q F S N1 N2). symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vs _ _ S)). intros i _.
    split; [ exact (ne _ _ _ _ S H_cc N1) | intros (E & _); exact (ne _ _ _ _ S Hp N2 E) ]. }
  apply buf_pool_same.
  - intros ab S q _. exact (Q _ _ _ _ S eq_refl eq_refl).
  - intros id k bs J S. apply (Q id); [ exact S | | ]; destruct J as [J | [J | []]]; injection J as <- <-; reflexivity.
Qed.
(* the loader's footprint *)
Definition FR (lo n n' a a' : Z) : reg := fun b z => Fld PB no so bna bsa bdp lo n n' a a' b z \/ Sl pool oo b z.

Lemma fr_sym : forall lo n n' a a' id b z, Genv.find_symbol G id = Some b ->
  forallb (fun y => negb (Pos.eqb id y)) [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool] = true -> ~ FR lo n n' a a' b z.
Proof using All.
  intros lo n n' a a' id b z S N. cbn [forallb] in N. rewrite !andb_true_iff, !negb_true_iff in N. destruct N as (N1 & N2 & N3 & N4 & _).
  pose proof (ne _ _ _ _ S H_na N1) as D1. pose proof (ne _ _ _ _ S H_sa N2) as D2.
  pose proof (ne _ _ _ _ S H_dp N3) as D3. pose proof (ne _ _ _ _ S Hp N4) as D4. pose proof (H_Gl _ _ S) as D5.
  intros [F | F]; [ | exact (D4 (proj1 (sl_pool b z F))) ]. unfold Fld, rng in F. destruct F as [(E & _) | [(E & _) | [(E & _) | [(k & _ & E & _) | [(E & _) | (E & _)]]]]]; contradiction.
Qed.
Lemma fr_pool : forall lo n n' a a' z, FR lo n n' a a' pool z -> oo + 2 <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604.
Proof using All.
  intros lo n n' a a' z [F | F]; [ exfalso | exact (proj2 (sl_pool _ _ F)) ].
  pose proof (ne _ _ _ _ Hp H_na eq_refl) as D1. pose proof (ne _ _ _ _ Hp H_sa eq_refl) as D2.
  pose proof (ne _ _ _ _ Hp H_dp eq_refl) as D3. pose proof (H_Gl _ _ Hp) as D5.
  unfold Fld, rng in F. destruct F as [(E & _) | [(E & _) | [(E & _) | [(k & _ & E & _) | [(E & _) | (E & _)]]]]]; contradiction.
Qed.

(* ---- a memory that agrees off the cursor cells agrees on the pools and the loader's globals ---- *)
Lemma ag_un : forall m m', (forall x b, Genv.find_symbol G x = Some b -> Mem.valid_block m b) -> Mem.valid_block m PB -> Mem.unchanged_on Pfr m m' -> AG m m'.
Proof using All.
  intros m m' V VP U. split.
  - intros x b ch z I S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ S)). intros i _.
    assert (N : b <> bcc /\ b <> pool).
    { split; [ refine (ne _ _ _ _ S H_cc _) | refine (ne _ _ _ _ S Hp _) ];
        cbn [ldr app FloorList.part_ids In] in I; repeat (destruct I as [<- | I]; [ reflexivity | ]); destruct I. }
    split; [ exact (proj1 N) | intros (E & _); exact (proj2 N E) ].
  - intros ch z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U VP). intros i _. pose proof H_Gl as N.
    split; [ intros E; exact (N _ _ H_cc (eq_sym E)) | intros (E & _); exact (N _ _ Hp (eq_sym E)) ].
Qed.
Lemma ag_s : forall m m', AG m m' -> AG m' m.
Proof using All. intros m m' (X & Y). split; [ intros x b ch z I S; symmetry; exact (X x b ch z I S) | intros ch z; symmetry; exact (Y ch z) ]. Qed.

(* ---- the walk's facts after the load ---- *)
Lemma x_load : forall lo n n' a a' g h, OW.tsa G m0 = false -> A g -> A h -> fr (FR lo n n' a a') g h ->
  (forall k, 0 <= k < OW.NSLOT -> StepFree.names G h pool k -> StepFree.names G g pool k \/ k = k0) -> XK k0 m0 g -> XK k0 m0 h.
Proof using All.
  intros lo n n' a a' g h T0 Pg Ph F Nm Xg. pose proof H_k as Hk0.
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  destruct (TurnRow.ow_ring lp bm pool la Hp Hl g (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB g Pg))) as (rs1 & R).
  destruct Xg as ((HX & Y) & N9 & P9).
  assert (I9 : In k0 (nth 9 rs1 [])).
  { destruct (proj1 (proj2 Y pool la rs rs1 Hp Hl Hr0 R) 9%nat ltac:(cbn; auto)) as (ext & E9 & _).
    rewrite E9. apply in_or_app. left. exact Hi0. }
  assert (Rh : OW.rings h pool la = Some rs1).
  { refine (LidView.rings_fr lp pool la Hp Hl (FR lo n n' a a') g _ rs1 k0 I9 F _ _ R).
    - intros j i Hj Hi Q. apply fr_pool in Q. unfold ObjWorld.NSLOT, ObjWorld.OSZ in *. lia.
    - intros i. exact (fr_sym _ _ _ _ _ _ la i Hl eq_refl). }
  assert (Re : forall la', Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings h pool la' = OW.rings g pool la').
  { intros la' S. rewrite Hl in S. injection S as <-. rewrite Rh, R. reflexivity. }
  assert (Ls : forall id b z, Genv.find_symbol G id = Some b ->
    forallb (fun y => negb (Pos.eqb id y)) [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool] = true -> Mem.load Mint32 h b z = Mem.load Mint32 g b z).
  { intros id b z S N. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) (Vs _ _ S)). intros i _. split; [ exact (Vs _ _ S) | exact (fr_sym _ _ _ _ _ id b i S N) ]. }
  split; [ split | split ].
  - exact (ObjStep.xr_tr lp bm bc oc0 SafeB _ _ pool k0 g h HX Ph Re Hp).
  - apply (ObjStep.ter_abd_tr G m0 g h Y).
    + apply ObjStep.ter_abd_same.
      * apply ObjStep.tsa_ld. intros b S. exact (Ls _ _ _ S eq_refl).
      * intros p l1 S1 S2. rewrite Hp in S1. injection S1 as <-. exact (Re l1 S2).
      * intros p k S1. rewrite Hp in S1. injection S1 as <-. apply ObjStep.sdyn_runs. intros x. apply ObjStep.runs_ld. unfold OW.ld32. rewrite !Interp.CMem.load_eq.
        apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) (Vs _ _ Hp)). intros i Hi. split; [ exact (Vs _ _ Hp) | ]. intros Q. apply fr_pool in Q. unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk] in Hi. lia.
    + intros p l1 S1 S2. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. exists rs1. exact R.
  - intros p l1 rs2 k S1 S2 R2 Hk Nk Q. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Rh in R2. injection R2 as <-.
    destruct (Nm k Hk Q) as [Q' | ->]; [ exact (N9 pool la rs1 k Hp Hl R Hk Nk Q') | exact (Nk I9) ].
  - intros Pf b w S Lw. rewrite (Ls _ _ _ S eq_refl) in Lw. destruct (P9 Pf b w S Lw) as [Z | (p & l1 & rs2 & k & S1 & S2 & R2 & Hk & Ev & I)]; [ left; exact Z | right ].
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite R in R2. injection R2 as <-.
    exists pool, la, rs1, k. exact (conj Hp (conj Hl (conj Rh (conj Hk (conj Ev I))))).
Qed.

(* the pools' block is older than the ghost: the static partition's first list lies in it *)
Lemma vp : forall g m lo n a, A g -> Mem.unchanged_on Pfr g m -> lstP lo m n a -> Mem.valid_block g PB.
Proof using All.
  intros g m lo n a Pg U L. pose proof Pg as (_ & (_ & _ & _ & (_ & (d & Fd) & _) & _) & _).
  pose proof (FfWorld.ff_W _ _ _ _ Fd) as (_ & _ & _ & _ & _ & _ & _ & D).
  destruct (D 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Sb & Lh & (s & On & _) & _). unfold Mem.loadv in Lh.
  assert (Vb : Mem.valid_block g bp) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ bp Pg Sb).
  assert (Lm : Mem.load Mint32 m bp (Ptrofs.unsigned (Ptrofs.repr (384 * 0 + 24 * 0))) = Some hd).
  { rewrite <- Lh. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vb). intros i _.
    split; [ exact (ne _ _ _ _ Sb H_cc eq_refl) | intros (E & _); exact (ne _ _ _ _ Sb Hp eq_refl E) ]. }
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp _ hd (conj (or_introl eq_refl) Sb) Lm) as (ns & ss & K & _).
  assert (V : forall z w, Mem.load Mint32 g PB z = Some w -> Mem.valid_block g PB).
  { intros z w L0. apply Mem.load_valid_access in L0. apply (Mem.valid_access_valid_block g Mint32 PB z).
    apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact L0 | constructor ]. }
  inversion K as [E1 E2 E3 | o ns1 s1 ss1 nx I1 I2 I3 I4 E1 E2 E3]; subst; [ inversion On | ].
  inversion On; subst; match goal with Q : Mem.loadv _ g _ = Some _ |- _ => exact (V _ _ Q) end.
Qed.

(* ---- the ghost after the load ---- *)
Lemma ghost : forall bfn fd m t m1 vr lo n n' a a' c Tv g, OW.tsa G m0 = false -> A m0 -> buf_pool G m0 -> OW.ctrv G m0 = a -> a' <= a + 12 -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS ->
  Genv.find_symbol G SL._load_object_collision_model = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr ->
  fr FQ m0 m ->
  2908 <= lo -> lo <= n -> n' <= OW.NP_CAP -> 0 <= a -> a' <= OW.SP_CAP -> floor_in_slab Tv -> ceil_in_slab Tv ->
  lstP lo m n a -> grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) m m1 n n' a a' (OW.slot_v pool k0) c -> LoadTy.addsT G PB no so bdp Tv m m1 a a' ->
  Mem.unchanged_on Pfr g m -> BhvStep.nvB (BhvStep.scr_b lp) g m -> Mem.unchanged_on cur m m1 -> BhvStep.pback m m1 -> Mem.unchanged_on Pfr (swap g m1) m1 ->
  A g -> OW.runs G pool g k0 OW.BOXS = true -> OW.sp_vm G pool g k0 -> XK k0 m0 g -> A (swap g m1) /\ XK k0 m0 (swap g m1).
Proof using All.
  intros bfn fd m t m1 vr lo n n' a a' c Tv g T0 P0 Bf Cv A2 Bd Sf Ff Ev HPI B1 B2 B3 B4 B5 Fs Cs L Gr Ad U NVs Uc B U1 Pg Rl Vk Xg.
  pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as F.
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  pose proof (LidNat.ncp lp pool bcc Hp H_cc) as Ncp. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Nb.
  destruct (LidLoop.sw_fr pool bcc oo Ncp _ _ g m m1 U NVs Uc B (Vs _ _ Hp) (Vs _ _ H_cc) F) as (F1 & Pb1).
  pose proof (vp g m lo n a Pg U L) as Vp.
  assert (Vh : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block (swap g m1) b) by (intros id b S; exact (Plt_Ple_trans _ _ _ (Vs _ _ S) (proj1 F1))).
  assert (Vph : Mem.valid_block (swap g m1) PB) by exact (Plt_Ple_trans _ _ _ Vp (proj1 F1)).
  pose proof scrS as scrS0. pose proof gsvS as gsvS0. pose proof (ag_un g m Vs Vp U) as AG1. pose proof (ag_un (swap g m1) m1 Vh Vph U1) as AG2.
  assert (Lg : lstP lo g n a) by exact (LoadSwap.ag_lst G PB no so bnp bsp bna bsa bdp H_np H_sp H_na H_sa H_dp lo m g (ag_s _ _ AG1) n a (conj Vp (fun id bp Q => Vs id bp (proj2 Q))) L).
  assert (VA : LoadSwap.VA G PB (swap g m1)) by exact (conj Vph (fun id bp Q => Vh id bp (proj2 Q))).
  assert (Gg : grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) g (swap g m1) n n' a a' (OW.slot_v pool k0) c).
  { eapply LoadSwap.ag_grew with (m := m) (m1 := m1); first [ eassumption | exact (ag_s _ _ AG1) | exact (ag_s _ _ AG2) ]. }
  assert (Adg : LoadTy.addsT G PB no so bdp Tv g (swap g m1) a a').
  { eapply LoadSwap.ag_adds with (m := m) (m1 := m1); first [ eassumption | exact (ag_s _ _ AG1) | exact (ag_s _ _ AG2) ]. }
  assert (BP : buf_pool G g) by exact (buf_at g m HPI U Vs Bf).
  assert (PG : Ple (Genv.genv_next G) PB).
  { destruct (HoldTer.a_ow lp bm bc oc0 SafeB g Pg) as (OWg & _).
    destruct OWg as (p1 & l1 & f1 & gol1 & gmo1 & sdp & gdi & rs1 & fs1 & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (Q & nq & sq & Pq & _ & (b & Sb & Lb) & _).
    change surface_load._sSurfaceNodePool with SL._sSurfaceNodePool in Sb. rewrite H_np in Sb. injection Sb as <-. rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Lg) in Lb. injection Lb as -> _. exact Pq. }
  assert (NS1 : OW.NS <= a).
  { destruct (HoldTer.a_ow lp bm bc oc0 SafeB m0 P0) as (OWg & _).
    destruct OWg as (p1 & l1 & f1 & gol1 & gmo1 & sdp & gdi & rs1 & fs1 & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ C) as (w & (b & Sb & Lb) & Rw). unfold OW.ctrv in Cv. rewrite Sb, Lb in Cv. lia. }
  assert (Rg : forall la0 rs0, Genv.find_symbol G object_list_processor._gObjectListArray = Some la0 -> OW.rings g pool la0 = Some rs0 -> In k0 (concat rs0)).
  { intros la0 rs0 S R. exact (LidLoop.x_ring lp bm pool la Hp Hl k0 m0 H_k g la0 rs0 Xg S R). }
  assert (NV : forall S : block -> Prop, (forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> S b) -> (forall b, BhvStep.scr_b lp b -> S b) ->
    SpawnNv.R7 S g -> S PB -> BhvStep.nvC S g (swap g m1)).
  { intros S GS1 SC1 (R1 & R2) SP.
    destruct (NvTab.lc_step lp g m S Nb NVs (conj GS1 (conj SC1 (conj R1 R2)))) as (_ & _ & R3 & R4).
    assert (HC : forall x b, mem_id x LoadNv.CS = true -> Genv.find_symbol G x = Some b -> Plt b (Mem.nextblock m) /\ forall w, Mem.load Mint32 m b 0 = Some w -> SpawnBodies.safev S w).
    { intros x b I Sx. split; [ exact (Plt_Ple_trans _ _ _ (Vs _ _ Sx) Nb) | intros w Lw q o ->].
      unfold LoadNv.CS in I. cbn [mem_id existsb] in I. rewrite !orb_true_iff in I.
      destruct I as [I | [I | [I | [I | I]]]]; [ apply Pos.eqb_eq in I; subst x .. | discriminate I ].
      - rewrite H_np in Sx. injection Sx as <-. rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. injection Lw as <- _. exact SP.
      - rewrite H_sp in Sx. injection Sx as <-. rewrite (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. injection Lw as <- _. exact SP.
      - rewrite H_na in Sx. injection Sx as <-. rewrite (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. discriminate Lw.
      - rewrite H_sa in Sx. injection Sx as <-. rewrite (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. discriminate Lw. }
    pose proof (LoadNv.load_nv lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev S GS1 (conj R3 R4) HC) as N.
    exact (LidLoop.sw_nv pool bcc oo Ncp S _ g m m1 U NVs B (proj2 (SpawnNv.NI_nvB _ _ _ N))). }
  assert (Ph : A (swap g m1)).
  { eapply LoadKeep.keep_load with (P := PB) (Ob := pool) (k0 := k0) (g := g) (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c) (Tv := Tv); try eassumption; unfold OW.NP_CAP, OW.SP_CAP in *; first [ lia | left; exact Rl ]. }
  split; [ exact Ph | ]. refine (x_load lo n n' a a' g _ T0 Pg Ph F1 _ Xg).
  eapply LoadKeep.names_load with (P := PB) (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c); try eassumption; unfold OW.NP_CAP, OW.SP_CAP in *; first [ lia | left; exact Rl ].
Qed.

(* the state where the load starts *)
Record LS (m : mem) : Prop := {
  s_fr : fr FQ m0 m;
  s_bld : BoxLoad.BLD lp PB no so bnp bsp bna bsa bdp m;
  s_mesh : OW.mesh_ok G OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) m;
  s_co : Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k0);
  s_ms : Mem.load Mint32 m pool (oo + 536) = Some (Vptr BB (Ptrofs.repr 0));
  s_pl : LidPlace.placed m pool oo (LidPlace.boxT x9 y9 z9) (LidPlace.boxT x9 y9 z9);
  s_sc : SurfTov.scales pool oo m 2 }.
Notation Tb c Y := (TU c (YU BOX 8 2 c Y) 12 (fun i => BOX (2 + 3 * 8 + i))).
Definition loaded (m m1 : mem) : Prop := exists lo n n' a a' c Y, 2908 <= lo /\ lo <= n /\ n' <= OW.NP_CAP /\ 0 <= a /\ a' <= OW.SP_CAP /\ a' <= a + 12 /\ OW.ctrv G m0 = a
  /\ LidPlace.boxT x9 y9 z9 c /\ lstP lo m n a /\ grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) m m1 n n' a a' (OW.slot_v pool k0) c /\ LoadTy.addsT G PB no so bdp (Tb c Y) m m1 a a'.
Theorem box_loaded : OW.tsa G m0 = false -> SurfRel.SEP G m0 -> forall m t m1 vr, LS m ->
  eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr -> loaded m m1.
Proof using All.
  intros T0 Sep m t m1 vr [FX (_ & lo & n & a & (B1 & B1') & B2 & B3 & Ls & Rm) Mm Lc M PL SC] H.
  destruct (LidPlace.placed_xf _ _ _ _ (LidPlace.boxT_r x9 y9 z9) PL) as (c & Wc & XF).
  assert (TS : OW.tsa G m = false).
  { rewrite <- T0. unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:St; [ | reflexivity ]. rewrite (fq_ld m _ _ _ _ FX St eq_refl eq_refl). reflexivity. }
  destruct (Rm TS) as (Sn & R1 & R2). clear Rm. pose proof (fq_ag m FX) as AG0. pose proof (ag_s _ _ AG0) as AG1.
  assert (GV : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) by (intros g b S; exact (Plt_Ple_trans _ _ _ (Hv0 g b S) (proj1 FX))).
  assert (L0 : lstP lo m0 n a) by exact (LoadSwap.ag_lst G PB no so bnp bsp bna bsa bdp H_np H_sp H_na H_sa H_dp lo m m0 AG1 n a (conj Hvp (fun id bp Q => Hv0 id bp (proj2 Q))) Ls).
  assert (Sep1 : SurfWhich.sep1 G PB no bdp m).
  { pose proof (Sep bnp bdp PB no H_np H_dp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L0)) as Q. intros id bp z1 hd ns ss id' bp' z' hd' ns' ss' w Ph La K Ph' E La' K' I I'.
    rewrite (LoadSwap.ag_ph G PB m0 m AG0 id bp z1 Ph) in La. rewrite (LoadSwap.ag_ph G PB m0 m AG0 id' bp' z' Ph') in La'.
    exact (Q id bp z1 hd ns ss id' bp' z' hd' ns' ss' w Ph La (LoadSwap.ag_nl G PB no m m0 AG1 _ _ _ K) Ph' E La' (LoadSwap.ag_nl G PB no m m0 AG1 _ _ _ K') I I'). }
  assert (Cv : OW.ctrv G m0 = a).
  { unfold OW.ctrv. change surface_load._gSurfacesAllocated with SL._gSurfacesAllocated. rewrite H_sa, (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L0). apply Int.signed_repr. unfold OW.SP_CAP in *. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia. }
  destruct (BoxLoad.box_rng _ _ _ Ixyz) as (Rx & Ry & Rz).
  assert (EN : ent G PB no so bnp bsp bna bsa bdp bco lo pool oo BB (WMotRLevel.shorts WMotRLevel.box_init) OW.D_BOX 2 m n a c).
  { change OW.D_BOX with 12. unfold LidPlace.boxT in Wc. constructor.
    - exact GV.
    - exact Lc.
    - exact M.
    - exact (mesh_dat _ _ _ _ _ Mm H_bb (proj1 meshes_s16)).
    - lia.
    - lia.
    - split; [ apply cases3; lia | lia ].
    - intros _. exact (conj Ls (conj SC (conj XF Sn))). }
  destruct meshes_side as (G1 & _ & M1 & _ & Z1 & _).
  destruct (LoadTy.load_ty G (LidReal.Hcs lp H12) (LidUpd.sq_real lp H12 Hsq) (LidUpd.sqv_real lp H12 Hsv) PB no so LY bnp bsp bna bsa bdp bco H_np H_sp H_na H_sa H_dp H_co H_Gl lo ltac:(lia)
    (LidUpd.fns_real lp H12) (LidUpd.fns2_real lp H12) pool oo Hp (BoxLoad.bHoo k0 H_k) BB OW.BOXM _ 8 12 2 H_bb G1 M1 ltac:(rewrite Z1; lia) ltac:(lia) m t m1 vr n a c EN (fun _ => Sep1) H)
    as [F | (_ & n' & a' & Y & Ha' & Gr & _ & Ad)].
  { assert (APl : apart G PB (Sl pool oo)).
    { intros b q I. destruct (sl_pool b q I) as (-> & _). split; [ exact (H_Gl _ _ Hp) | ]. intros g Ig Sg. pose proof (Genv.genv_vars_inj G _ _ Hp Sg) as Q.
      cbn [ldr app FloorList.part_ids In] in Ig. repeat (destruct Ig as [<- | Ig]; [ vm_compute in Q; discriminate Q | ]). destruct Ig. }
    assert (F' : fr (Sl pool oo) m m1) by (apply (fr_impl _ _ _ _) with (2 := F); intros b q _ Q; left; exact Q).
    exists lo, n, n, a, a, c, (0, SurfWind.Trn Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0). unfold OW.NP_CAP, OW.SP_CAP in *. repeat (split; [ first [ lia | assumption ] | ]). split.
    - exact (grew_quiet G PB no so LY bnp bsp bna bsa bdp H_np H_sp H_na H_sa H_dp lo (Sl pool oo) m m1 n a (OW.slot_v pool k0) c ltac:(lia) APl Ls F').
    - split; [ exact (SurfAdds.quiet_adds G PB no so LY bnp bsp bna bsa bdp lo _ _ m m1 n a APl Ls F' Sep1) | intros i Hi; lia ]. }
  pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga.
  exists lo, n, n', a, a', c, Y. unfold OW.NP_CAP, OW.SP_CAP in *. repeat (split; [ first [ lia | assumption ] | ]). exact Ad.
Qed.
Theorem load_jt : forall st0, In st0 vm_tab -> v_s st0 = OW.BOXS -> SurfRel.SEP G m0 -> buf_pool G m0 -> A m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS ->
  forall bfn fd m t m1 vr, Genv.find_symbol G SL._load_object_collision_model = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  LS m -> JT bco bcc k0 m0 st0 m -> eval_funcall function_entry2 G m fd [] t m1 vr -> JT bco bcc k0 m0 st0 m1.
Proof using All.
  intros st0 I0 E0 Sep Bf P0 T0 Bd bfn fd m t m1 vr Sf Ff HL J Ev.
  pose proof (LoadNv.load_pb lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev) as B.
  pose proof Ev as Ev'. rewrite (LoadNv.fd_eq lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev) in Ev'.
  destruct (box_loaded T0 Sep m t m1 vr HL Ev') as (lo & n & n' & a & a' & c & Y & B1 & B2 & B3 & B4 & B5 & B6 & Cv & Wc & L & Gr & Ad).
  pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as F. fold (FR lo n n' a a') in F.
  pose proof J as (L0 & Cu & g0 & (Pg0 & _ & _) & U0 & _).
  assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b)
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g0 id b Pg0 S) (Mem.unchanged_on_nextblock _ _ _ U0))).
  assert (Vm : Mem.valid_block m pool) by exact (VS _ _ Hp).
  pose proof (LidNat.ncp lp pool bcc Hp H_cc) as Ncp.
  assert (Uc : Mem.unchanged_on cur m m1).
  { apply (Mem.unchanged_on_implies _ _ _ _ (proj2 F)). intros b q K V. split; [ exact V | ].
    destruct K as [-> | (-> & K)]; [ eapply fr_sym; [ exact H_cc | reflexivity ] | ].
    intros Q. eapply fr_pool in Q. unfold OW.O_CMD in K. lia. }
  assert (Hst : (List.length (v_k st0) <= 8)%nat) by (exact (PollKeep.vm_depth st0 I0)).
  assert (Cu1 : BhvStep.cur bco pool oo m1).
  { unfold BhvStep.cur in *. rewrite <- Cu. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) (VS _ _ H_co)). intros i _. split; [ exact (VS _ _ H_co) | ].
    eapply fr_sym; [ exact H_co | reflexivity ]. }
  refine (LidNat.jt_nat lp bm bc oc0 SafeB bco pool bcc Hp H_cc k0 m0 st0 (XK k0 m0) Hst m m1 J Uc B Cu1 _).
  intros g (Pg & Vg & Xg) U NVs U2 U1.
  assert (Vk : OW.sp_vm G pool g k0) by (exists st0; split; [ exact I0 | split; [ rewrite E0; exact box_sp | exact Vg ] ]).
  assert (Rl : OW.runs G pool g k0 OW.BOXS = true) by exact (proj2 (CtrCall.runs_Vo lp pool k0 g st0 OW.BOXS Vg) E0).
  clear I0 Vg. eapply ghost with (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c) (Tv := Tb c Y); try eassumption.
  - exact (s_fr _ HL).
  - exact (BoxSlab.box_floor x9 y9 z9 c Y Ixyz Wc).
  - exact (BoxSlab.box_ceil x9 y9 z9 c Y Ixyz Wc).
Qed.
End C.
End S.
