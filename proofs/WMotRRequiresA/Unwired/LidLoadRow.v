(* LidLoadRow.v -- LidRow.nat_row at word 10: load_object_collision_model run by a live lid keeps LidTurn.JT and the lid's home.  *)
(* The ghost g before the call and h = GhostSwap.swap g m1 after it differ by the loader's cells only (ghosts), so LoadKeep applies. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor behavior_script level_update mario platform_displacement.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjLoop BhvStep ClearKeep StepFree SpawnNv NvTab TurnRow HoldTer CtrCall FpuFloor FpuValue SurfRel CannonKeep PollKeep LidView FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf LoadAdds.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadData LidLoad.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidTurn LidNat LidPi LidEnt LidRun LidLoop GhostSwap LoadNv LoadSwap LoadTy LoadKeep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module GS := GhostSwap.
Module SL := surface_load.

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
Notation JT bco bcc k0 m0 st0 := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

Section C.
Variables (fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : LidHold.view) (l : LidHold.lid) (BL : block) (st0 : vst).
Hypothesis CT : LidEnt.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL.
Hypothesis LY : OW.pool_lay no so.
Notation oo := (k0 * OW.OSZ).
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation cur := (GS.cur pool bcc oo).
Notation swap := (GS.swap pool bcc oo).
Notation lstP := (lst G PB no so bnp bsp bna bsa bdp).
Notation AG := (LoadSwap.AG G PB).
(* the loader's footprint *)
Definition FR (lo n n' a a' : Z) : reg := fun b z => Fld PB no so bna bsa bdp lo n n' a a' b z \/ Sl pool oo b z.

Lemma ne : forall x y b b', Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some b' -> Pos.eqb x y = false -> b <> b'.
Proof using Type. intros x y b b' S S' N <-. rewrite (Genv.genv_vars_inj _ _ _ S S'), Pos.eqb_refl in N. discriminate N. Qed.
Lemma sl_pool : forall b z, Sl pool oo b z -> b = pool /\ (oo + 2 <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604).
Proof using Type. intros b z [[(E & D) | (E & D)] | [(E & D) | (E & D)]]; (split; [ exact E | unfold rng in *; lia ]). Qed.
Lemma fr_sym : forall lo n n' a a' id b z, Genv.find_symbol G id = Some b ->
  forallb (fun y => negb (Pos.eqb id y)) [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool] = true -> ~ FR lo n n' a a' b z.
Proof using CT Hp.
  intros lo n n' a a' id b z S N. cbn [forallb] in N. rewrite !andb_true_iff, !negb_true_iff in N. destruct N as (N1 & N2 & N3 & N4 & _).
  pose proof (ne _ _ _ _ S (LidEnt.c_na _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) N1) as D1. pose proof (ne _ _ _ _ S (LidEnt.c_sa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) N2) as D2.
  pose proof (ne _ _ _ _ S (LidEnt.c_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) N3) as D3. pose proof (ne _ _ _ _ S Hp N4) as D4. pose proof (LidEnt.c_Gl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT _ _ S) as D5.
  intros [F | F]; [ | exact (D4 (proj1 (sl_pool b z F))) ]. unfold Fld, rng in F. destruct F as [(E & _) | [(E & _) | [(E & _) | [(k & _ & E & _) | [(E & _) | (E & _)]]]]]; contradiction.
Qed.
Lemma fr_pool : forall lo n n' a a' z, FR lo n n' a a' pool z -> oo + 2 <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604.
Proof using CT Hp.
  intros lo n n' a a' z [F | F]; [ exfalso | exact (proj2 (sl_pool _ _ F)) ].
  pose proof (ne _ _ _ _ Hp (LidEnt.c_na _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) eq_refl) as D1. pose proof (ne _ _ _ _ Hp (LidEnt.c_sa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) eq_refl) as D2.
  pose proof (ne _ _ _ _ Hp (LidEnt.c_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) eq_refl) as D3. pose proof (LidEnt.c_Gl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT _ _ Hp) as D5.
  unfold Fld, rng in F. destruct F as [(E & _) | [(E & _) | [(E & _) | [(k & _ & E & _) | [(E & _) | (E & _)]]]]]; contradiction.
Qed.

(* ---- a memory that agrees off the cursor cells agrees on the pools and the loader's globals ---- *)
Lemma ag_un : forall m m', (forall x b, Genv.find_symbol G x = Some b -> Mem.valid_block m b) -> Mem.valid_block m PB -> Mem.unchanged_on Pfr m m' -> AG m m'.
Proof using CT Hp.
  intros m m' V VP U. split.
  - intros x b ch z I S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ S)). intros i _.
    assert (N : b <> bcc /\ b <> pool).
    { split; [ refine (ne _ _ _ _ S (LidEnt.c_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) _) | refine (ne _ _ _ _ S Hp _) ];
        cbn [ldr app FloorList.part_ids In] in I; repeat (destruct I as [<- | I]; [ reflexivity | ]); destruct I. }
    split; [ exact (proj1 N) | intros (E & _); exact (proj2 N E) ].
  - intros ch z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U VP). intros i _. pose proof (LidEnt.c_Gl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) as N.
    split; [ intros E; exact (N _ _ (LidEnt.c_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) (eq_sym E)) | intros (E & _); exact (N _ _ Hp (eq_sym E)) ].
Qed.
Lemma ag_s : forall m m', AG m m' -> AG m' m.
Proof using Type. intros m m' (X & Y). split; [ intros x b ch z I S; symmetry; exact (X x b ch z I S) | intros ch z; symmetry; exact (Y ch z) ]. Qed.

(* ---- the walk's facts after the load ---- *)
Lemma x_load : forall lo n n' a a' g h, OW.tsa G m0 = false -> A g -> A h -> fr (FR lo n n' a a') g h ->
  (forall k, 0 <= k < OW.NSLOT -> StepFree.names G h pool k -> StepFree.names G g pool k \/ k = k0) -> XK k0 m0 g -> XK k0 m0 h.
Proof using All.
  intros lo n n' a a' g h T0 Pg Ph F Nm Xg. pose proof (LidEnt.c_v0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) as V0. pose proof (LidEnt.c_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) as Hk0.
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  destruct (TurnRow.ow_ring lp bm pool la Hp Hl g (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB g Pg))) as (rs1 & R).
  destruct Xg as ((HX & Y) & N9 & P9).
  assert (I9 : In k0 (nth 9 rs1 [])).
  { destruct (proj1 (proj2 Y pool la rs rs1 Hp Hl (LidView.vs_rings _ _ _ _ _ _ _ _ _ _ V0) R) 9%nat ltac:(cbn; auto)) as (ext & E9 & _).
    rewrite E9. apply in_or_app. left. exact (LidView.vs_in _ _ _ _ _ _ _ _ _ _ V0). }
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
Proof using CT Hp.
  intros g m lo n a Pg U L. pose proof Pg as (_ & (_ & _ & _ & (_ & (d & Fd) & _) & _) & _).
  pose proof (FfWorld.ff_W _ _ _ _ Fd) as (_ & _ & _ & _ & _ & _ & _ & D).
  destruct (D 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Sb & Lh & (s & On & _) & _). unfold Mem.loadv in Lh.
  assert (Vb : Mem.valid_block g bp) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ bp Pg Sb).
  assert (Lm : Mem.load Mint32 m bp (Ptrofs.unsigned (Ptrofs.repr (384 * 0 + 24 * 0))) = Some hd).
  { rewrite <- Lh. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vb). intros i _.
    split; [ exact (ne _ _ _ _ Sb (LidEnt.c_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT) eq_refl) | intros (E & _); exact (ne _ _ _ _ Sb Hp eq_refl E) ]. }
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp _ hd (conj (or_introl eq_refl) Sb) Lm) as (ns & ss & K & _).
  assert (V : forall z w, Mem.load Mint32 g PB z = Some w -> Mem.valid_block g PB).
  { intros z w L0. apply Mem.load_valid_access in L0. apply (Mem.valid_access_valid_block g Mint32 PB z).
    apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact L0 | constructor ]. }
  inversion K as [E1 E2 E3 | o ns1 s1 ss1 nx I1 I2 I3 I4 E1 E2 E3]; subst; [ inversion On | ].
  inversion On; subst; match goal with Q : Mem.loadv _ g _ = Some _ |- _ => exact (V _ _ Q) end.
Qed.

(* ---- the ghost after the load ---- *)
Lemma ghost : forall bfn fd m t m1 vr lo n n' a a' c Tv g, OW.tsa G m0 = false -> A m0 -> buf_pool G m0 -> OW.ctrv G m0 = a -> a' <= a + 2 -> OW.ctrv G m0 + 2 <= OW.NS + OW.DS ->
  Genv.find_symbol G SL._load_object_collision_model = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr ->
  LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL 10 m ->
  2908 <= lo -> lo <= n -> n' <= OW.NP_CAP -> 0 <= a -> a' <= OW.SP_CAP -> floor_in_slab Tv -> ceil_in_slab Tv ->
  lstP lo m n a -> grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) m m1 n n' a a' (OW.slot_v pool k0) c -> LoadTy.addsT G PB no so bdp Tv m m1 a a' ->
  Mem.unchanged_on Pfr g m -> BhvStep.nvB (BhvStep.scr_b lp) g m -> Mem.unchanged_on cur m m1 -> BhvStep.pback m m1 -> Mem.unchanged_on Pfr (swap g m1) m1 ->
  A g -> OW.runs G pool g k0 OW.LIDS = true -> OW.sp_vm G pool g k0 -> XK k0 m0 g -> A (swap g m1) /\ XK k0 m0 (swap g m1).
Proof using All.
  intros bfn fd m t m1 vr lo n n' a a' c Tv g T0 P0 Bf Cv A2 Bd Sf Ff Ev HPI B1 B2 B3 B4 B5 Fs Cs L Gr Ad U NVs Uc B U1 Pg Rl Vk Xg.
  pose proof CT as [c_p c_l c_f c_b c_gl c_co c_Gl c_cc c_np c_sp c_na c_sa c_dp c_k c_v0 c_e0 c_sv c_lc c_rv c_hh c_rl c_lv c_bl c_mh c_9 c_kk c_vk c_ms].
  pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as F.
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  pose proof (LidNat.ncp lp pool bcc Hp c_cc) as Ncp. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Nb.
  destruct (LidLoop.sw_fr pool bcc oo Ncp _ _ g m m1 U NVs Uc B (Vs _ _ Hp) (Vs _ _ c_cc) F) as (F1 & Pb1).
  pose proof (vp g m lo n a Pg U L) as Vp.
  assert (Vh : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block (swap g m1) b) by (intros id b S; exact (Plt_Ple_trans _ _ _ (Vs _ _ S) (proj1 F1))).
  assert (Vph : Mem.valid_block (swap g m1) PB) by exact (Plt_Ple_trans _ _ _ Vp (proj1 F1)).
  pose proof scrS as scrS0. pose proof gsvS as gsvS0. pose proof (ag_un g m Vs Vp U) as AG1. pose proof (ag_un (swap g m1) m1 Vh Vph U1) as AG2.
  assert (Lg : lstP lo g n a) by exact (LoadSwap.ag_lst G PB no so bnp bsp bna bsa bdp c_np c_sp c_na c_sa c_dp lo m g (ag_s _ _ AG1) n a (conj Vp (fun id bp Q => Vs id bp (proj2 Q))) L).
  assert (VA : LoadSwap.VA G PB (swap g m1)) by exact (conj Vph (fun id bp Q => Vh id bp (proj2 Q))).
  assert (Gg : grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) g (swap g m1) n n' a a' (OW.slot_v pool k0) c).
  { eapply LoadSwap.ag_grew with (m := m) (m1 := m1); first [ eassumption | exact (ag_s _ _ AG1) | exact (ag_s _ _ AG2) ]. }
  assert (Adg : LoadTy.addsT G PB no so bdp Tv g (swap g m1) a a').
  { eapply LoadSwap.ag_adds with (m := m) (m1 := m1); first [ eassumption | exact (ag_s _ _ AG1) | exact (ag_s _ _ AG2) ]. }
  assert (BP : buf_pool G g).
  { refine (LidRun.buf_at lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT bm bc oc0 SafeB _ g m P0 Bf HPI _ (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Lg) (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ Lg)).
    intros b S z. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vs _ _ S)). intros i _.
    split; [ exact (ne _ _ _ _ S c_cc eq_refl) | intros (E & _); exact (ne _ _ _ _ S Hp eq_refl E) ]. }
  assert (PG : Ple (Genv.genv_next G) PB).
  { destruct (HoldTer.a_ow lp bm bc oc0 SafeB g Pg) as (OWg & _).
    destruct OWg as (p1 & l1 & f1 & gol1 & gmo1 & sdp & gdi & rs1 & fs1 & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (Q & nq & sq & Pq & _ & (b & Sb & Lb) & _).
    change surface_load._sSurfaceNodePool with SL._sSurfaceNodePool in Sb. rewrite c_np in Sb. injection Sb as <-. rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Lg) in Lb. injection Lb as -> _. exact Pq. }
  assert (NS1 : OW.NS <= a).
  { destruct (HoldTer.a_ow lp bm bc oc0 SafeB m0 P0) as (OWg & _).
    destruct OWg as (p1 & l1 & f1 & gol1 & gmo1 & sdp & gdi & rs1 & fs1 & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ C) as (w & (b & Sb & Lb) & Rw). unfold OW.ctrv in Cv. rewrite Sb, Lb in Cv. lia. }
  assert (Rg : forall la0 rs0, Genv.find_symbol G object_list_processor._gObjectListArray = Some la0 -> OW.rings g pool la0 = Some rs0 -> In k0 (concat rs0)).
  { intros la0 rs0 S R. exact (LidLoop.x_ring lp bm pool la Hp Hl k0 m0 c_k g la0 rs0 Xg S R). }
  assert (NV : forall S : block -> Prop, (forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> S b) -> (forall b, BhvStep.scr_b lp b -> S b) ->
    SpawnNv.R7 S g -> S PB -> BhvStep.nvC S g (swap g m1)).
  { intros S GS1 SC1 (R1 & R2) SP.
    destruct (NvTab.lc_step lp g m S Nb NVs (conj GS1 (conj SC1 (conj R1 R2)))) as (_ & _ & R3 & R4).
    assert (HC : forall x b, mem_id x LoadNv.CS = true -> Genv.find_symbol G x = Some b -> Plt b (Mem.nextblock m) /\ forall w, Mem.load Mint32 m b 0 = Some w -> SpawnBodies.safev S w).
    { intros x b I Sx. split; [ exact (Plt_Ple_trans _ _ _ (Vs _ _ Sx) Nb) | intros w Lw q o ->].
      unfold LoadNv.CS in I. cbn [mem_id existsb] in I. rewrite !orb_true_iff in I.
      destruct I as [I | [I | [I | [I | I]]]]; [ apply Pos.eqb_eq in I; subst x .. | discriminate I ].
      - rewrite c_np in Sx. injection Sx as <-. rewrite (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. injection Lw as <- _. exact SP.
      - rewrite c_sp in Sx. injection Sx as <-. rewrite (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. injection Lw as <- _. exact SP.
      - rewrite c_na in Sx. injection Sx as <-. rewrite (l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. discriminate Lw.
      - rewrite c_sa in Sx. injection Sx as <-. rewrite (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L) in Lw. discriminate Lw. }
    pose proof (LoadNv.load_nv lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev S GS1 (conj R3 R4) HC) as N.
    exact (LidLoop.sw_nv pool bcc oo Ncp S _ g m m1 U NVs B (proj2 (SpawnNv.NI_nvB _ _ _ N))). }
  assert (Ph : A (swap g m1)).
  { eapply LoadKeep.keep_load with (P := PB) (Ob := pool) (k0 := k0) (g := g) (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c) (Tv := Tv); try eassumption; unfold OW.NP_CAP, OW.SP_CAP in *; first [ lia | right; exact Rl ]. }
  split; [ exact Ph | ]. refine (x_load lo n n' a a' g _ T0 Pg Ph F1 _ Xg).
  eapply LoadKeep.names_load with (P := PB) (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c); try eassumption; unfold OW.NP_CAP, OW.SP_CAP in *; first [ lia | right; exact Rl ].
Qed.
End C.
Lemma lid_sp : In OW.LIDS OW.sp_scripts.
Proof using Type.
  assert (Q : existsb (Pos.eqb OW.LIDS) OW.sp_scripts = true) by (vm_compute; reflexivity).
  revert Q. generalize OW.sp_scripts. intros s Q. apply existsb_exists in Q as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I.
Qed.

(* LidRow.nat_row 10 load_object_collision_model.  SEP and buf_pool at the update's start are what the core batch adds to PW and to the invariant. *)
Theorem nat_10 : forall fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0,
  LidEnt.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL ->
  SurfRel.SEP G m0 -> buf_pool G m0 ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 2 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.LIDS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall bfn fd m t m1 vr, Genv.find_symbol G SL._load_object_collision_model = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL 10 m -> JT bco bcc k0 m0 st0 m ->
  ((v_i st0 <= 4)%nat -> OW.lid_home m pool (k0 * OW.OSZ)) ->
  eval_funcall function_entry2 G m fd [] t m1 vr ->
  JT bco bcc k0 m0 st0 m1 /\ (OW.lid_home m pool (k0 * OW.OSZ) -> OW.lid_home m1 pool (k0 * OW.OSZ)).
Proof using All.
  intros fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT Sep Bf P0 _ T0 Bd I0 E0 _ _ bfn fd m t m1 vr Sf Ff HPI J _ Ev.
  pose proof (LoadNv.load_pb lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev) as B.
  pose proof Ev as Ev'. rewrite (LoadNv.fd_eq lp H12 Hsq bfn fd m m1 t vr Sf Ff Ev) in Ev'.
  destruct (LidRun.lid_run lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT T0 Sep m t m1 vr HPI Ev')
    as (LY & lo & n & n' & a & a' & c & x & y & z & Y & B1 & B2 & B3 & B4 & B5 & B6 & Cv & Ixyz & Wc & L & Gr & Ad).
  pose proof CT as [c_p c_l c_f c_b c_gl c_co c_Gl c_cc c_np c_sp c_na c_sa c_dp c_k c_v0 c_e0 c_sv c_lc c_rv c_hh c_rl c_lv c_bl c_mh c_9 c_kk c_vk c_ms].
  pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as F. fold (FR PB no so bna bsa bdp k0 lo n n' a a') in F.
  pose proof J as (L0 & Cu & g0 & (Pg0 & _ & _) & U0 & _).
  assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b)
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g0 id b Pg0 S) (Mem.unchanged_on_nextblock _ _ _ U0))).
  assert (Vm : Mem.valid_block m pool) by exact (VS _ _ Hp).
  assert (PlP : forall ch d, 0 <= d -> (460 <= d /\ d + size_chunk ch <= 540 \/ 104 <= d /\ d + size_chunk ch <= 412) -> Mem.load ch m1 pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d)).
  { intros ch d D0 D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) Vm). intros i Hi. split; [ exact Vm | intros Q ].
    eapply fr_pool in Q; [ lia | exact CT ]. }
  split.
  2: { intros (hx & hy & hz & I & H1 & H2 & H3). exists hx, hy, hz. split; [ exact I | ].
    split; [ | split ]; rewrite <- ?Z.add_assoc in *; [ rewrite <- H1 | rewrite <- H2 | rewrite <- H3 ]; apply PlP; unfold OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF; cbn [size_chunk]; lia. }
  pose proof (LidNat.ncp lp pool bcc Hp c_cc) as Ncp.
  assert (Uc : Mem.unchanged_on (GS.cur pool bcc (k0 * OW.OSZ)) m m1).
  { apply (Mem.unchanged_on_implies _ _ _ _ (proj2 F)). intros b q K V. split; [ exact V | ].
    destruct K as [-> | (-> & K)]; [ eapply fr_sym; [ exact CT | exact c_cc | reflexivity ] | ].
    intros Q. eapply fr_pool in Q; [ unfold OW.O_CMD in K; lia | exact CT ]. }
  assert (Hst : (List.length (v_k st0) <= 8)%nat) by (exact (PollKeep.vm_depth st0 I0)).
  assert (Cu1 : BhvStep.cur bco pool (k0 * OW.OSZ) m1).
  { unfold BhvStep.cur in *. rewrite <- Cu. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) (VS _ _ c_co)). intros i _. split; [ exact (VS _ _ c_co) | ].
    eapply fr_sym; [ exact CT | exact c_co | reflexivity ]. }
  refine (LidNat.jt_nat lp bm bc oc0 SafeB bco pool bcc Hp c_cc k0 m0 st0 (XK k0 m0) Hst m m1 J Uc B Cu1 _).
  intros g (Pg & Vg & Xg) U NVs U2 U1.
  assert (Vk : OW.sp_vm G pool g k0) by (exists st0; split; [ exact I0 | split; [ rewrite E0; exact lid_sp | exact Vg ] ]).
  assert (Rl : OW.runs G pool g k0 OW.LIDS = true) by exact (proj2 (CtrCall.runs_Vo lp pool k0 g st0 OW.LIDS Vg) E0).
  clear I0 Vg. eapply ghost with (lo := lo) (n := n) (n' := n') (a := a) (a' := a') (c := c) (Tv := TU c (YU LidRun.LID 4 1 c Y) 2 (fun i => LidRun.LID (2 + 3 * 4 + i))); try eassumption.
  - exact (LoadData.lid_floor x y z c Y Ixyz Wc).
  - exact (LoadData.lid_ceil x y z c Y Ixyz Wc).
Qed.
End S.
