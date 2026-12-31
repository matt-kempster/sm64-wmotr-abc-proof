(* BoxRow.v -- TurnRow.turn_ter at bhvExclamationBox from what its loop native does (nat_row).                                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ObjPhase ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfObj BoxLoad BoxHold BoxNat BoxEntry SpawnHold CollWalk.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidUpd LidPlace TabDef TabsSine HoldTer HoldRow HoldWalk NonTerWalk TurnRow.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk BoxTurn BoxPi BoxFr LidRow.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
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
Notation JT bco bcc k0 m0 st0 := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

(* OPEN: the loop native (word 8), called at the update's action a0 and timer t0, keeps the ghost. *)
Definition nat_row : Prop :=
  forall bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0 st0,
  BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0 ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.BOXS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall m t m1 vr, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0 8 m -> SurfXf.fr (BoxHold.Ow pool bcc k0) m0 m -> JT bco bcc k0 m0 st0 m ->
  (exists st, In st vm_tab /\ BhvStep.vmc G bcc pool (k0 * OW.OSZ) m st) ->
  eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m1 vr -> JT bco bcc k0 m0 st0 m1.

Lemma x_out : forall k0 m0 st0 bcc st' g m', 0 <= k0 < OW.NSLOT -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> v_s st0 = OW.BOXS -> v_s st' = OW.BOXS ->
  ObjRows.GP lp bm bc oc0 SafeB pool (k0 * OW.OSZ) st0 (XK k0 m0) g -> Mem.unchanged_on (BhvStep.Pfr pool (k0 * OW.OSZ) bcc) g m' -> A m' ->
  BhvStep.Vo lp pool (k0 * OW.OSZ) m' st' -> ObjStep.ter_abd G m0 m'.
Proof using Hp.
  intros k0 m0 st0 bcc st' g m' Hk0 Hcc E E' (Pg & Vg & Xg) U P' V'.
  exact (proj2 (ObjStep.xn_cou lp bm bc oc0 SafeB _ _ (ObjStep.xt_cou lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool bcc (ObjLoop.head_v la 9) k0 st0 st' g m' Hp Hcc Hk0 (BoxTurn.fam st0 E st' E') Pg Vg U P' V' Xg)).
Qed.
Theorem box_turn : nat_row ->
  forall k rs m m', A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.BOXS = true ->
  OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
  LidHold.gl G m Mint32 behavior_script._gCurrentObject 0 = Some (OW.slot_v pool k) -> NonTerWalk.cou lp m m' ->
  A m' /\ ObjStep.ter_abd G m m'.
Proof using All.
  intros Hnat k rs m0 m' HA HP Ts Rg Ik Rk Bd _ Cu (t & vr & Ev).
  unfold LidHold.gl in Cu. destruct (Genv.find_symbol G behavior_script._gCurrentObject) as [bco|] eqn:Hco; [ | discriminate Cu ]. rewrite Interp.CMem.load_eq in Cu.
  assert (Bd2 : OW.ctrv G m0 + 12 <= OW.NS + OW.DS) by (unfold OW.sdyn in Bd; rewrite Rk in Bd; exact Bd).
  destruct (HoldTer.a_ow lp bm bc oc0 SafeB m0 HA) as (O & Ph).
  destruct (HoldRow.ow_c lp bm pool la Hp Hl m0 O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (HoldRow.ph_facts lp bm m0 Ph) as (Cam & Au & Ta & Nb & Cr & VP).
  pose proof HP as (((Hh & Pl) & St & Sp) & _ & _ & _ & Ls & Pn). specialize (Ls Ts).
  pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  pose proof (LidView.ring_rng pool la m0 rs 9 k Rg ltac:(unfold OW.NLIST; lia) Ik) as Hk.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  assert (Sy : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  destruct (Sy behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (Sy area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  pose proof (proj1 Ls) as (_ & _ & _ & _ & _ & bna & bsa & bdp & _ & _ & _ & _ & _ & _ & _ & S3 & S4 & S5 & _).
  destruct (HoldRow.room lp m0 12 Ls ltac:(lia) Bd2 PB no so bnp bsp bna bsa bdp Snp Ssp S3 S4 S5 L2 L1) as (LY & lo & n & a & B1 & B2 & B3 & L & N1 & N2).
  destruct (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & _ & _ & Co & MB & _). destruct MB as (BB & SBB & MB).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  assert (Gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) Nb)).
  assert (Pv : Mem.valid_block m0 PB) by exact (SurfObj.l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L).
  destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) as (Bh & B3').
  assert (Bw : SlotUpd.BW lp pool bco k m0).
  { constructor; [ exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ C) | exact Cu | exact (Bh k Ic) | exact B3' ]. }
  assert (Gs : BoxNat.GLs lp pool la bco PB fl gol no so bnp bsp bna bsa bdp k rs m0).
  { split; [ | split; [ exists BB; auto | split; [ exact Ta | split; [ exact (TabsSine.read_sine G m0 Ta) | ] ] ] ].
    { split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]). intros _. split; [ exact (TabsSine.read_sine G m0 Ta) | lia ]. }
    apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k rs m0 fs); try assumption.
    + exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C).
    + exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C).
    + exists 9%nat. split; [ (unfold LinkWalk.rl12; lia) | exact Ik ].
    + exact (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Ic).
    + exact (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C).
    + exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C).
    + eapply SpawnHold.opt_of; eassumption.
    + intros j I6. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6. }
  (* the box's place *)
  pose proof Pl as (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB). rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  assert (Ib : In k bk).
  { unfold LidHold.ring_runs in RB. rewrite (ObjLoop.rings_nth _ _ _ _ Rg 9 ltac:(unfold OW.NLIST; lia)) in RB. injection RB as <-. apply filter_In. exact (conj Ik Rk). }
  destruct (HB k Ib) as (x & y & z & l & Ix & Rl & PL & SC & BX0). pose proof BX0 as [_ Ba Bt _ _ _ _ _ _ _ _ _].
  destruct (LidView.rd_lid_inv _ _ _ _ Rl) as (_ & _ & _ & _ & _ & (_ & Bt2)).
  assert (Ms : LidHold.l_off l = 32 -> BoxHold.MS pool BB k m0).
  { intros E. unfold OW.runs in Rk. destruct (OW.ld32 m0 pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | |b w]|] eqn:Lk; try discriminate Rk.
    apply OW.sym_is_sound in Rk. unfold LidHold.rd_lid in Rl. cbv zeta in Rl. rewrite Lk in Rl.
    assert (Ew : Ptrofs.unsigned w = 32).
    { repeat match type of Rl with context [LidHold.zs ?x] => destruct (LidHold.zs x); cbn in Rl; [ | discriminate Rl ] end. injection Rl as <-. exact E. }
    unfold OW.ld32 in Lk. rewrite Interp.CMem.load_eq in Lk.
    destruct (proj1 (Co k Ic) b w Rk Lk ltac:(unfold OW.COLL_OFF; lia)) as (mb & Sm & Lm). rewrite SBB in Sm. injection Sm as <-. exact Lm. }
  assert (CT : BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k rs x y z m0 (LidHold.l_a l) (LidHold.l_t l)) by (constructor; try assumption; repeat split; first [ apply Ba | apply Bt | exact Bt2 ]).
  pose proof (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k Ic) as Vk.
  assert (Ho : LidHold.l_off l = 32 \/ LidHold.l_off l = 0) by (destruct BX0; tauto).
  destruct (BoxHold.box_st lp pool k m0 l Vk Rk Rl Ho) as (st0 & I0 & E & V & Hi).
  assert (X1 : ObjLoop.in_ring_l G bm ObjLoop.ter_ls m0 (ObjLoop.head_v la 9) (OW.slot_v pool k)).
  { refine (TurnRow.inr_of lp bm pool la Hp Hl ObjLoop.ter_ls m0 9 k rs O Rg _ _ Ik); [ unfold OW.NLIST; lia | right; left; reflexivity ]. }
  assert (X0 : XK k m0 m0) by exact (conj (conj X1 (ObjStep.ter_abd_refl G m0)) (ObjStep.nxq_on lp m0 (HoldWalk.pw_qt lp pool la Hp Hl m0 HP))).
  refine (BoxTurn.box_run lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc la Hco Hp Hl Hcc k Hk m0 st0 E (ex_intro _ st0 (conj eq_refl I0)) (XK k m0)
    _ (fun g g1 => TurnWalk.xs lp bm bc oc0 SafeB m0 pool (ObjLoop.head_v la 9) k g g1 Hp) (TurnWalk.scr_s lp SafeB Hsyms)
    (TurnWalk.jt_pfr lp bm bc oc0 SafeB bco pool bcc Hco Hp Hcc k m0 (ObjLoop.head_v la 9) st0 OW.BOXS (or_intror eq_refl) E)
    (TurnWalk.jt_eff lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc Hco Hp Hcc k Hk m0 (ObjLoop.head_v la 9) st0 OW.BOXS (or_intror eq_refl) E I0)
    (BoxFr.PF lp pool la bco bcc PB BB fl gol no so bnp bsp bna bsa bdp k rs x y z m0 (LidHold.l_a l) (LidHold.l_t l))
    (BoxPi.PX lp pool la bco PB no so bnp bsp bna bsa bdp k rs x y z m0 (LidHold.l_a l) (LidHold.l_t l))
    _ _ _ _ _ (ObjStep.ter_abd G m0) _ _ _ t m' vr Ev HA V Cu X0 (ex_intro _ rs (conj Rg Ik)) _).
  - intros g la' rs'. exact (LidRow.x_ring lp bm pool la Hp Hl k m0 g la' rs' Hk).
  - exact (BoxFr.pf_cu lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT).
  - exact (BoxPi.px_pf lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT).
  - exact (BoxFr.pf_step lp H12 Hsq Hsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT).
  - intros s0 w m fid bfn fd t1 m1 vr1 I1 I2 I3 I4 (HI & _). revert s0 w m fid bfn fd t1 m1 vr1 I1 I2 I3 I4 HI.
    exact (BoxPi.pi_nat lp H12 Hsq Hsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT).
  - intros st w fid bfn fd m t1 m1 vr1 I Es Wd Op Hn Hfs Hff HI J Vc Ev1.
    pose proof (proj1 (forallb_forall _ _) BoxHold.box_12 st I) as Q. cbv beta in Q. rewrite Es, Pos.eqb_refl, Wd, Op in Q. cbn [negb orb Z.eqb Pos.eqb] in Q. apply Nat.eqb_eq in Q.
    rewrite Q in Hn, HI. pose proof BoxHold.box_adr as Q2. apply andb_prop in Q2 as (_ & Q2). destruct (BoxHold.adb_of 9 _ _ _ Q2 Hn) as (-> & _).
    rewrite (LidReal.is_fn_of lp _ _ _ (LinkedTwelve.linked12_LO_beh lp H12) BoxHold.dm_bx _ _ Hfs Hff) in Ev1.
    exact (Hnat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st0 CT HA HP Ts Bd2 I0 E V X0 m t1 m1 vr1 (proj1 HI) (proj2 HI (le_n 8)) J (ex_intro _ st (conj I Vc)) Ev1).
  - intros st' g m1 b1 b2 b3 b4 b5. exact (x_out k m0 st0 bcc st' g m1 Hk Hcc E b1 b2 b3 b4 b5).
  - intros a1 b c b1 b2 b3 b4 b5. exact (LidRow.x_free lp bm bc oc0 SafeB pool la Hp Hl m0 a1 b c Gv b1 b2 b3 b4 b5).
  - exact (LidRow.p_free lp bm bc oc0 SafeB Hbm Hbc).
  - exact (BoxFr.pf_ini lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CT l (v_i st0) Rl eq_refl eq_refl Ms PL SC BX0 Bw Gs Hi).
Qed.
End S.
