(* BoxSpawnRow.v -- BoxKeep.act_row 1 and 4 (the box's two spawning actions) from one row per call (BoxRows).                          *)
From Coq Require Import ZArith Lia List Bool RIneq.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require SpawnBodies CensusV2.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfTov SurfObj SurfRel BoxLoad BoxHold BoxNat HoldTer TurnRow.
From SM64.Proofs.WMotRRequiresA Require WpKit SurfLeaves LidHold LidStep LidUpd LidPlace NativeVals SpawnNv BoxUpd BoxAct2 BoxLoop RedRoom NvTab.
From SM64.Proofs.WMotRRequiresA Require TurnWalk BoxTurn BoxPi BoxSplit BoxKeep BoxHole BoxOwn BoxHit BoxSpawnNv BoxRows BoxModel.
From SM64.Generated Require spawn_sound save_file.
From SM64.Proofs.WMotRRequiresA Require ChildLow StoreKeeps PostKeep CannonKeep StepFree BoxSpawn ObjKit ObjRows PollKeep.
From SM64.Proofs Require Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module OH := object_helpers.
Import SurfXf.
(* every box of the course stands above -6000 *)
Lemma box_y8 : forall x y z, In (x, y, z) OW.box_xyz -> -6000 <= y.
Proof. intros x y z I. vm_compute in I. repeat (destruct I as [E | I]; [ injection E as <- <- <-; lia | ]). destruct I. Qed.
Lemma box_low : forall x y z a t m pool oo, a <> 3 -> In (x, y, z) OW.box_xyz -> LidPlace.cl m pool (oo + 164) (y - 8 * LidPlace.by_n a t) (y + 30 * LidPlace.by_n a t) ->
  exists f, Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle f) /\ OW.low_ok OW.H1SP f = true.
Proof.
  intros x y z a t m pool oo N I (f & L & F & Lo & _). exists f. split; [ exact L | ]. pose proof (box_y8 _ _ _ I) as Y.
  assert (B : LidPlace.by_n a t <= 8) by (unfold LidPlace.by_n; rewrite (proj2 (Z.eqb_neq a 3) N); destruct ((a <=? 1) || (a =? 2) && negb (t =? 0)); lia).
  unfold OW.low_ok, OW.sink_lo. rewrite Pos.eqb_refl. apply andb_true_intro. split; [ exact F | ]. apply ChildLow.ge_low; [ exact F | lia | ].
  apply (Rle_trans _ _ _ (IZR_le (-7000) (y - 8 * LidPlace.by_n a t) ltac:(lia)) Lo).
Qed.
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
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la).
Notation a5_ := (BoxRows.a5_ pool).
Notation Kb := (BoxRows.Kb pool).
Notation BX := (BoxRows.BX lp bm bc oc0 SafeB pool la).
Notation row_of := (BoxRows.row_of lp bm bc oc0 SafeB pool la).
Notation sy_ne := (BoxRows.sy_ne lp).
Notation vmc_fr := (BoxRows.vmc_fr lp bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl).
(* a call keeps the action in range, since it keeps the box's cells *)
Lemma up : forall f P, row_of f P -> forall bco bcc k0 m0 st0 rs, BX bco bcc k0 m0 st0 rs -> forall m va t m' vr, P bco k0 m va -> J_ bco bcc k0 m0 st0 m /\ a5_ k0 m ->
  eval_funcall function_entry2 G m (Internal f) va t m' vr -> (J_ bco bcc k0 m0 st0 m' /\ a5_ k0 m') /\ Kb bco k0 m m'.
Proof using Type.
  intros f P R bco bcc k0 m0 st0 rs B m va t m' vr HP (J & A5) Ev. destruct (R bco bcc k0 m0 st0 rs B m va t m' vr HP J A5 Ev) as (J' & K).
  split; [ split; [ exact J' | ] | exact K ]. destruct A5 as (a & L & Ra). exists a. split; [ | exact Ra ]. apply (proj2 K Mint32 332); [ cbn [size_chunk]; lia | exact L ].
Qed.
Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs : list (list Z)).
Hypothesis B : BX bco bcc k0 m0 st0 rs.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 XK).
Let Hco := BoxRows.b_co B.
Let Hcc := BoxRows.b_cc B.
Let Hk0 := BoxRows.b_k B.
Let E0 := BoxRows.b_E B.
Notation Hst := (BoxRows.Hst lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs B).
Notation sy_v := (BoxRows.sy_v lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0).

Lemma no_run : forall g s, BhvStep.Vo lp pool oo g st0 -> Pos.eqb s OW.BOXS = false -> OW.runs G pool g k0 s = false.
Proof using E0.
  intros g s V N. destruct (OW.runs G pool g k0 s) eqn:R; [ | reflexivity ].
  rewrite <- (proj1 (ObjStep.runs_Vo lp pool k0 g st0 s V) R), E0, Pos.eqb_refl in N. discriminate N.
Qed.
Lemma deact : forall m m', JT m -> Mem.store Mint16signed m pool (oo + OW.O_FLAGS) (Vint Int.zero) = Some m' -> JT m'.
Proof using All.
  intros m m1 (L & C & g & HG & HR) S. pose proof HG as (Pg & Vg & Xg).
  destruct (ObjRows.gr_st lp pool oo bcc (Mem.nextblock g) g m Mint16signed (oo + OW.O_FLAGS) (Vint Int.zero) m1 (conj (Ple_refl _) HR) (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ Pg Hp) S) as (g1 & Sg & HR1 & _).
  assert (O : forall ch b z, b <> pool \/ z + size_chunk ch <= oo + 116 \/ oo + 118 <= z -> Mem.load ch g1 b z = Mem.load ch g b z)
    by (intros ch b z H; apply (Mem.load_store_other _ _ _ _ _ _ Sg); unfold OW.O_FLAGS; cbn [size_chunk]; lia).
  assert (P1 : A g1).
  { apply (ObjStep.P_of_pc lp bm bc oc0 SafeB g1).
    apply (StoreKeeps.deact_pc lp bm Hbm bc oc0 SafeB Hbc pool k0 Hp g g1 Sg (ObjStep.pc_of_P lp bm bc oc0 SafeB g Pg)); apply (no_run g _ Vg); vm_compute; reflexivity. }
  split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (sy_ne _ _ _ _ Hco Hp eq_refl) ].
  - exists g1. split; [ | exact (proj2 HR1) ]. split; [ exact P1 | split ].
    + refine (PostKeep.vo_un lp pool oo g g1 st0 Hst _ Vg). apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (_ & D). unfold OW.O_FLAGS, OW.O_CMD in *. cbn [size_chunk] in Hi. lia.
    + refine (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xt_st lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool _ k0 g g1 Hp Pg P1 _ _ _ _ Xg).
      * intros la' Sl. apply CannonKeep.rings_eq'.
        { intros j off Hoff. unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply O. right. unfold OW.OSZ, OW.O_PREV, OW.O_NEXT in *. cbn [In size_chunk] in *. lia. }
        { intros z. unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply O. left. exact (sy_ne _ _ _ _ Sl Hp eq_refl). }
      * intros j. unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply O. right. unfold OW.OSZ, OW.O_CMD in *. cbn [size_chunk]. lia.
      * apply ObjStep.tsa_ld. intros b Sb. apply O. left. exact (sy_ne _ _ _ _ Sb Hp eq_refl).
      * exact (StepFree.sfr_store lp bm g g1 _ _ pool _ _ (proj1 (proj2 Pg)) Hp eq_refl Sg).
Qed.

Lemma own_j : forall a b, fr (BoxUpd.Rg pool oo BoxSpawn.Pow) a b -> BoxHit.NVf a b -> BoxKeep.act5 pool b oo -> J_ bco bcc k0 m0 st0 a -> J_ bco bcc k0 m0 st0 b.
Proof using All.
  intros a b F (N & _) Ac (Ja & st & I & V). split; [ | exists st; split; [ exact I | apply (vmc_fr bco bcc k0 m0 st0 rs B _ _ _ _ (sy_v a _ _ Ja Hp) F); [ unfold BoxSpawn.Pow; intros; lia | exact I | exact V ] ] ].
  pose proof Ja as (_ & C & _). destruct (BoxRows.b_I B) as (s0 & Es0 & Is0). rewrite Es0 in Is0.
  refine (BoxOwn.own_w lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs Hco Hcc Hk0 (BoxRows.b_r B) (BoxRows.b_i B) Is0 E0 a b Ja _
    (BhvStep.nvB_mono _ _ _ _ (fun _ (H : False) => False_ind _ H) N) (BoxUpd.cur_fr pool bco oo (sy_ne _ _ _ _ Hco Hp eq_refl) _ _ _ F C) Ac _).
  - refine (fr_impl _ _ _ _ _ F). intros x q _ (E & D). split; [ exact E | unfold BoxSpawn.Pow, BoxHole.Hole in *; lia ].
  - assert (K : forall d, d = 304 \/ d = 140 -> Mem.load Mint32 b pool (oo + d) = Mem.load Mint32 a pool (oo + d)).
    { intros d Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) (sy_v a _ _ Ja Hp)). intros i Hi. split; [ exact (sy_v a _ _ Ja Hp) | ].
      intros (_ & D). unfold BoxSpawn.Pow in D. cbn [size_chunk] in Hi. lia. }
    split; left; apply K; [ left | right ]; reflexivity.
Qed.
Lemma del_j : forall a b, Mem.store Mint16signed a pool (oo + 116) (Vint Int.zero) = Some b -> J_ bco bcc k0 m0 st0 a -> J_ bco bcc k0 m0 st0 b.
Proof using All.
  intros a b S (Ja & st & I & V). split; [ exact (deact a b Ja S) | exists st; split; [ exact I | ] ].
  apply (vmc_fr bco bcc k0 m0 st0 rs B (fun d => 116 <= d < 118) a b st (sy_v a _ _ Ja Hp)); [ | intros; lia | exact I | exact V ].
  eapply fr_store; [ exact S | cbn [size_chunk]; unfold BoxUpd.Rg; intros; split; [ reflexivity | lia ] ].
Qed.
End D.

(* outside act_j: eassumption must not see In _ vm_tab *)
Lemma fa_ : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error BoxLoop.acts n = Some fn -> SurfLeaves.is_fn G f fn.
Proof using H12. intros n f fn; eapply BoxNat.act_fn; eassumption. Qed.
Lemma oh_ : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> SurfLeaves.is_fn G id f.
Proof using H12. intros id f; eapply BoxNat.Oh; eassumption. Qed.
Notation JT bco bcc k0 m0 st0 := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).
Notation RW r := (r lp bm bc oc0 SafeB pool la).
Theorem act_j : RW BoxRows.mark_row -> RW BoxRows.con_row -> RW BoxRows.mist_row -> RW BoxRows.tri_row -> RW BoxRows.snd_row -> forall a, a = 1 \/ a = 4 -> BoxKeep.act_row lp bm bc oc0 SafeB pool la a.
Proof using All.
  intros R1 R3 R4 R5 R6 a Ca bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0 CT P0 _ T0 _ I0 E0 _ _ m t m1 vr HPI J0 (st & Ist & Vst) Ev.
  set (oo := k0 * OW.OSZ). pose proof CT as CT'. destruct CT' as [c_p c_l c_co c_cc c_f c_b c_gl c_bb c_Gl c_np c_sp c_na c_sa c_dp c_ly c_k c_r c_i c_v c_pv c_xyz (_ & c_t)].
  assert (BXx : BX bco bcc k0 m0 st0 rs) by (clear R1 R3 R4 R5 R6; constructor; first [ assumption | exact (ex_intro _ st0 (conj eq_refl I0)) ]).
  assert (Ha5 : 0 <= a <= 5) by lia. pose proof J0 as J.
  pose proof HPI as (P & _). destruct P as [Q1 _ _ Q4 (_ & _ & TB & _ & _) [A1 A2 A3 A4 _] [_ _ _ _ Cy _ _ _]].
  assert (Yb : exists fy, Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle fy) /\ OW.low_ok OW.H1SP fy = true) by exact (box_low x y z a t0 m pool oo ltac:(lia) c_xyz Cy).
  pose proof (SlotUpd.bw_o _ _ _ _ _ Q4) as Lc.
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold oo, OW.OSZ, OW.NSLOT in *; lia).
  assert (Nbp : bco <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp c_co) as Q; vm_compute in Q; discriminate Q).
  assert (Hcs : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv G) ! id = Some co) by exact (LidReal.Hcs lp H12).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog _ (Gvar BA.v_sExclamationBoxActions) (linked12_LO_beh lp H12) BoxNat.dm_acts) as (bt & Sbt).
  assert (Nbt : bt <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sbt) as Q; vm_compute in Q; discriminate Q).
  assert (Vbt : Mem.valid_block m bt) by exact (Plt_Ple_trans _ _ _ (c_v _ _ Sbt) Q1).
  pose proof fa_ as Fa. pose proof oh_ as Oh.
  destruct (BoxSplit.split_ev G Hcs pool bco bt oo c_co Sbt Hoo Nbp Nbt Fa ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m a t m1 vr Lc A1 Ha5 TB Vbt Ev) as (ms & fn & t2 & vr2 & t1 & vr1 & Es & R & SC & An & Er).
  assert (Js : JT bco bcc k0 m0 st0 ms).
  { destruct (SymbolicLinking.linkorder_resolves_funct lp object_helpers.prog object_helpers._cur_obj_scale object_helpers.f_cur_obj_scale (linked12_LO_object_helpers lp H12) ltac:(vm_compute; reflexivity)) as (bn & Sn & Fn).
    pose proof (BoxKeep.nat_nv lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 c_co c_cc c_k E0 m object_helpers._cur_obj_scale bn _ _ t2 ms vr2 J ltac:(vm_compute; reflexivity) Sn Fn Es) as NV.
    refine (BoxOwn.own_row lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs c_co c_cc c_k c_r c_i I0 E0 m ms J _ NV (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) _).
    - refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). split; [ exact E | unfold BoxAct2.Psc, BoxKeep.Po in *; lia ].
    - exists a. split; [ | lia ]. refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ A1). cbn [size_chunk]. unfold BoxAct2.Psc. intros. lia. }
  assert (Vp : Mem.valid_block m pool) by exact (Plt_Ple_trans _ _ _ (c_v _ _ Hp) Q1).
  assert (JJ : J_ bco bcc k0 m0 st0 ms).
  { split; [ exact Js | exists st; split; [ exact Ist | ] ]. apply (vmc_fr bco bcc k0 m0 st0 rs BXx _ m ms st Vp R); [ unfold BoxAct2.Psc; intros; lia | exact Ist | exact Vst ]. }
  assert (A5s : a5_ k0 ms).
  { exists a. split; [ | lia ]. refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ A1). cbn [size_chunk]. unfold BoxAct2.Psc. intros. lia. }
  pose proof (conj JJ A5s) as JA. clear JJ A5s. rename JA into JJ.
  assert (AT : LidStep.at_lid pool bco oo ms a t0).
  { split; [ exact (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) | split ]; (refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ _); [ | eassumption ]; cbn [size_chunk]; unfold BoxAct2.Psc; intros; lia). }
  assert (Bh : forall id f, (prog_defmap BA.prog) ! id = Some (Gfun (Internal f)) -> SurfLeaves.is_fn G id f) by (intros id f D; exact (LidReal.is_fn_of lp BA.prog id f (linked12_LO_beh lp H12) D)).
  assert (L6 : exists g6, Mem.load Mint16signed ms pool (oo + 116) = Some g6).
  { destruct A4 as (g6 & L6 & _). exists (Vint g6). refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ L6). cbn [size_chunk]. unfold BoxAct2.Psc. intros. lia. }
  destruct L6 as (g6 & L6). clear P0 T0 I0 HPI J J0 Js Ist Vst.
  set (II := fun mx => J_ bco bcc k0 m0 st0 mx /\ a5_ k0 mx). change (II ms) in JJ. set (KK := Kb bco k0). set (RR := fun _ _ : mem => True).
  assert (Rr : forall a, RR a a) by exact (fun _ => Logic.I). assert (Rt : forall a b c, RR a b -> RR b c -> RR a c) by exact (fun _ _ _ _ _ => Logic.I).
  assert (Rk : forall a b, KK a b -> RR a b) by exact (fun _ _ _ => Logic.I).
  assert (Row : forall a b, fr (BoxUpd.Rg pool oo BoxSpawn.Pow) a b -> BoxHit.NVf a b -> (exists a1, Mem.load Mint32 b pool (oo + 332) = Some (Vint (Int.repr a1)) /\ 0 <= a1 <= 5) -> II a -> II b /\ RR a b)
    by (intros u b F N Q Ja; exact (conj (conj (own_j bco bcc k0 m0 st0 rs BXx u b F N Q (proj1 Ja)) Q) Logic.I)).
  assert (Rdl : forall a b, Mem.store Mint16signed a pool (oo + 116) (Vint Int.zero) = Some b -> II a -> II b /\ RR a b)
    by (intros u b S (Ja & (a1 & L1 & Ra1)); refine (conj (conj (del_j bco bcc k0 m0 st0 rs BXx u b S Ja) (ex_intro _ a1 (conj _ Ra1))) Logic.I);
        rewrite <- L1; apply (Mem.load_store_other _ _ _ _ _ _ S); right; cbn [size_chunk]; unfold oo; lia).
  assert (Kc : forall a b, KK a b -> Mem.load Mint32 a bco 0 = Some (Vptr pool (Ptrofs.repr oo)) -> Mem.load Mint32 b bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (intros u b Q; exact (proj1 Q)).
  assert (Kl : forall a b ch d v, KK a b -> 116 <= d /\ d + size_chunk ch <= 140 \/ 144 <= d /\ d + size_chunk ch <= 392 -> Mem.load ch a pool (oo + d) = Some v -> Mem.load ch b pool (oo + d) = Some v)
    by (intros u b ch d v Q; exact (proj2 Q ch d v)).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp behavior_data.prog behavior_data._bhvRotatingExclamationMark (Gvar behavior_data.v_bhvRotatingExclamationMark) (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)) as (rb & Srb).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog BA._sExclamationBoxContents (Gvar BA.v_sExclamationBoxContents) (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (tb & Stb).
  assert (Fsf : SurfLeaves.is_fn G BA._save_file_get_flags save_file.f_save_file_get_flags) by (eapply BoxNat.sf_fn; exact H12).
  destruct Ca as [-> | ->]; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add BoxLoop.acts nth_error] in An; injection An as <-.
  - unshelve epose proof (BoxSpawnNv.act1_run G Hcs pool bco oo c_co Hoo Nbp (Oh OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible _) Fsf (BoxNat.sfg_run G)
      OH.f_cur_obj_set_model OH.f_spawn_object (Oh OH._cur_obj_set_model OH.f_cur_obj_set_model _) (Oh OH._spawn_object OH.f_spawn_object _) II KK RR Rr Rt Rk Row Kc Kl rb Srb _ _ ms t1 t0 m1 vr1 g6 AT JJ L6 Er) as Q.
    1-3: vm_compute; reflexivity.
    + intros ma i t3 mb vr3 Ja E3. refine (up _ _ R1 _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists i, rb. exact (conj eq_refl Srb).
    + intros ma v1 t3 mb vr3 Ja E3. refine (up _ _ (BoxModel.model_ok lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl) _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists v1. reflexivity.
    + exact (proj1 (proj1 (proj1 Q))).
  - set (YL := fun mx => exists y0, Mem.load Mfloat32 mx pool (oo + 164) = Some (Vsingle y0) /\ OW.low_ok OW.H1SP y0 = true).
    assert (Yms : YL ms).
    { destruct Yb as (fy & Ly & Fy). exists fy. split; [ | exact Fy ]. refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ Ly). cbn [size_chunk]. unfold BoxAct2.Psc. intros. lia. }
    unshelve epose proof (BoxSpawnNv.act4_run G Hcs pool bco oo c_co Hoo Nbp (Oh OH._cur_obj_hide OH.f_cur_obj_hide _) (Oh OH._obj_mark_for_deletion OH.f_obj_mark_for_deletion _)
      BA.f_exclamation_box_spawn_contents BA.f_spawn_mist_particles_variable BA.f_spawn_triangle_break_particles spawn_sound.f_create_sound_spawner
      (Bh _ BA.f_exclamation_box_spawn_contents _) (Bh _ BA.f_spawn_mist_particles_variable _) (Bh _ BA.f_spawn_triangle_break_particles _)
      (LidReal.is_fn_of lp spawn_sound.prog spawn_sound._create_sound_spawner spawn_sound.f_create_sound_spawner (ObjKit.oLO lp H12 46 spawn_sound.prog eq_refl) _)
      II KK RR Rr Rt Rk Row Rdl Kc Kl tb Stb YL _ _ _ _ ms t1 t0 m1 vr1 g6 AT JJ Yms L6 Er) as Q.
    1-6: vm_compute; reflexivity.
    + intros ma v t3 mb vr3 Ja Ya (p & Lp & Cp) E3. refine (up _ _ R3 _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists tb, p, v. exact (conj eq_refl (conj Stb (conj Ya (conj Lp Cp)))).
    + intros ma v1 v2 v3 t3 mb vr3 Ja E3. refine (up _ _ R4 _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists v1, v2, v3. reflexivity.
    + intros ma v1 i v3 v4 t3 mb vr3 N4 Ja E3. refine (up _ _ R5 _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists v1, i, v3, v4. exact (conj eq_refl N4).
    + intros ma i t3 mb vr3 Ja E3. refine (up _ _ R6 _ _ _ _ _ rs BXx ma _ t3 mb vr3 _ Ja E3). exists i. reflexivity.
    + exact (proj1 (proj1 (proj1 Q))).
Qed.
End S.
