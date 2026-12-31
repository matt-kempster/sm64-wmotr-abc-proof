(* BoxKeep.v -- BoxRow.nat_row from four open rows: own_row (any own write of actions 0, 3 and 5) and act_row at 1, 2 and 4.          *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ObjPhase ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfObj BoxLoad BoxHold BoxNat BoxEntry SpawnHold CollWalk.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidUpd LidPlace TabDef TabsSine HoldTer HoldRow HoldWalk NonTerWalk TurnRow.
From SM64.Proofs.WMotRRequiresA Require TurnWalk.
From SM64.Proofs.WMotRRequiresA Require BoxTurn BoxPi BoxRow BoxSplit.
From SM64.Generated Require save_file.
From SM64.Proofs.WMotRRequiresA Require WpKit SurfLeaves LidStep LidUpd BoxUpd BoxAct2 BoxLoop RedRoom NvTab ObjRows NativeVals SpawnNv.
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

Notation CTXx := (BoxPi.CTX lp pool la).
Definition Po (d : Z) : Prop := 44 <= d < 56 \/ 160 <= d < 184 \/ 220 <= d < 256 \/ 332 <= d < 336.
Definition act5 (m : mem) (o : Z) : Prop := exists a, Mem.load Mint32 m pool (o + 332) = Some (Vint (Int.repr a)) /\ 0 <= a <= 5.

(* OPEN: a store into the box's own scale, place, speed, gravity, animation state and action keeps the ghost *)
Definition own_row : Prop :=
  forall bco bcc k0 m0 st0 rs, Genv.find_symbol G behavior_script._gCurrentObject = Some bco -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc ->
  0 <= k0 < OW.NSLOT -> OW.rings m0 pool la = Some rs -> In k0 (nth 9 rs []) -> In st0 vm_tab -> v_s st0 = OW.BOXS ->
  forall m m1, JT bco bcc k0 m0 st0 m -> SurfXf.fr (BoxUpd.Rg pool (k0 * OW.OSZ) Po) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> BhvStep.cur bco pool (k0 * OW.OSZ) m1 ->
  act5 m1 (k0 * OW.OSZ) -> JT bco bcc k0 m0 st0 m1.
(* OPEN at 1 (the mark), 2 (the load), 4 (the contents, mist, triangles, sound): nat_row begun in action a *)
Definition act_row (a : Z) : Prop :=
  forall bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0,
  CTXx bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a t0 ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.BOXS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall m t m1 vr, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a t0 8 m -> JT bco bcc k0 m0 st0 m ->
  (exists st, In st vm_tab /\ BhvStep.vmc G bcc pool (k0 * OW.OSZ) m st) ->
  eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m1 vr -> JT bco bcc k0 m0 st0 m1.
(* act_row, told that the update has written only its own slot and the cursor so far (BoxFr) *)
Definition act_rowF (a : Z) : Prop :=
  forall bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0,
  CTXx bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a t0 ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.BOXS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall m t m1 vr, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a t0 8 m -> SurfXf.fr (BoxHold.Ow pool bcc k0) m0 m -> JT bco bcc k0 m0 st0 m ->
  (exists st, In st vm_tab /\ BhvStep.vmc G bcc pool (k0 * OW.OSZ) m st) ->
  eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m1 vr -> JT bco bcc k0 m0 st0 m1.

Lemma x_ring : forall k0 m0 g la' rs, 0 <= k0 < OW.NSLOT -> XK k0 m0 g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs -> In k0 (concat rs).
Proof using Hp Hl.
  intros k0 m0 g la' rs1 Hk0 ((HX & _) & _) S' R'. rewrite Hl in S'. injection S' as <-.
  destruct (TurnRow.of_inr lp bm pool la Hp Hl _ g _ _ TurnRow.ter_lt HX) as (L & rs2 & j & R2 & HL & IL & _ & Ij & Ev'). rewrite R' in R2. injection R2 as <-.
  pose proof (TurnRow.slot_rng pool la g rs1 L j R' HL Ij) as Hj. pose proof (CollWalk.slot_inj pool k0 j Hk0 Hj Ev') as <-.
  exact (ObjRing.nth_in_concat _ _ _ Ij).
Qed.
Section R.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Hypothesis E0 : v_s st0 = OW.BOXS.
Notation oo := (k0 * OW.OSZ).
Theorem nat_nv : forall m fid bfn fd va t m1 vr, JT bco bcc k0 m0 st0 m -> RedRoom.vt_has fid = true -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd va t m1 vr -> BhvStep.nvB (NvTab.PVr lp m) m m1.
Proof using All.
  intros m fid bfn fd va t m1 vr (L & C & g & HG & U & N) Hn Hs Hff Hev.
  set (sg := {| v_s := behavior_data._bhvSparkle; v_i := v_i st0; v_k := nil |}).
  assert (Gn : existsb (Pos.eqb (v_s sg)) BhvStep.sp_scripts = false) by (vm_compute; reflexivity).
  assert (HI : ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc st0 (Mem.nextblock g) (XK k0 m0) sg m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ | split ] ] ].
    - intros (E & _). vm_compute in E. discriminate E.
    - intros _. split; [ exact (fun H => H) | intros A B; exfalso; exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ A B)) ].
    - exists g. split; [ left; split; [ intros E; rewrite E0 in E; discriminate E | exact HG ] | exact (conj (Ple_refl _) (conj U N)) ]. }
  destruct (RedRoom.vt_in fid Hn) as (r & Hin).
  apply (NvTab.nvB_all lp m m1 SafeB (proj1 (NativeVals.inv_lc lp bm bc oc0 SafeB (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) bco pool oo bcc st0 _ (XK k0 m0) Hco Hp Hcc m sg HI Gn))).
  intros S HS. pose proof (NvTab.tab_sound lp H12 S NvTab.gsv (proj1 HS) NativeVals.nat_tab NvTab.vt0 (NvTab.vt0_good lp H12 Hsq S) NativeVals.nat_tab_ok) as T.
  apply SpawnNv.NI_nvB. refine (proj1 (T fid r true Hin bfn fd Hs Hff m m va t m1 vr Hev (fun E => ltac:(discriminate E)) _ (SpawnNv.NI_refl S m))).
  exact (proj2 (NativeVals.inv_lc lp bm bc oc0 SafeB (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) bco pool oo bcc st0 _ (XK k0 m0) Hco Hp Hcc m sg HI Gn) S HS).
Qed.
(* the native from actions 0, 3 and 5 is own stores *)
Variables (PB BB fl bpg gol : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block) (rs : list (list Z)) (x y z a0 t0 : Z).
Hypothesis I0 : exists s, s = st0 /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Ho : own_row.
Hypothesis CT : CTXx bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0.
Theorem own_keep : a0 = 0 \/ a0 = 3 \/ a0 = 5 ->
  forall m t m1 vr, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0 8 m -> JT bco bcc k0 m0 st0 m ->
  eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m1 vr -> JT bco bcc k0 m0 st0 m1.
Proof using All.
  intros Ca m t m1 vr (P & _) J Ev. destruct CT. destruct P as [Q1 Q2 Q3 Q4 (_ & _ & TB & Sn & _) [A1 A2 A3 _ _] [C1 C2 C3 C4 C5 C6 C7 C8]].
  pose proof (SlotUpd.bw_o _ _ _ _ _ Q4) as Lc.
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Nbp : bco <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Hco) as Q; vm_compute in Q; discriminate Q).
  assert (Hcs : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv G) ! id = Some co) by exact (LidReal.Hcs lp H12).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp behavior_actions.prog _ (Gvar behavior_actions.v_sExclamationBoxActions) (linked12_LO_beh lp H12) BoxNat.dm_acts) as (bt & Sbt).
  assert (Nbt : bt <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sbt) as Q; vm_compute in Q; discriminate Q).
  assert (Vbt : Mem.valid_block m bt) by exact (Plt_Ple_trans _ _ _ (c_v _ _ Sbt) Q1).
  assert (Fa : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error BoxLoop.acts n = Some fn -> SurfLeaves.is_fn G f fn) by (intros n f fn; eapply BoxNat.act_fn; eassumption).
  assert (Oh : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> SurfLeaves.is_fn G id f) by (intros id f; eapply BoxNat.Oh; eassumption).
  destruct (BoxSplit.split_ev G Hcs pool bco bt oo Hco Sbt Hoo Nbp Nbt Fa ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m a0 t m1 vr Lc A1 ltac:(lia) TB Vbt Ev) as (mm & fn & t2 & vr2 & t1 & vr1 & Es & R & _ & An & Er).
  assert (AT : LidStep.at_lid pool bco oo mm a0 t0).
  { split; [ exact (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) | split ]; (refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ _); [ | eassumption ]; cbn [size_chunk]; unfold BoxAct2.Psc; intros; lia). }
  assert (St : forall ma mb P fid f va t3 vr3 a (q : Clight.program), JT bco bcc k0 m0 st0 ma -> Linking.linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) -> RedRoom.vt_has fid = true ->
    eval_funcall function_entry2 G ma (Internal f) va t3 mb vr3 -> SurfXf.fr (BoxUpd.Rg pool oo P) ma mb -> (forall d, P d -> Po d) ->
    Mem.load Mint32 mb pool (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 5 -> JT bco bcc k0 m0 st0 mb).
  { intros ma mb P fid f va t3 vr3 a q Ja LO D Vt Ev3 F HP La Ha. pose proof Ja as (_ & Ca0 & _).
    destruct (SymbolicLinking.linkorder_resolves_funct lp q fid f LO D) as (bf & Sf & Ff).
    pose proof (nat_nv ma fid bf _ va t3 mb vr3 Ja Vt Sf Ff Ev3) as NV.
    destruct I0 as (s & Es0 & Is). rewrite Es0 in Is.
    refine (Ho bco bcc k0 m0 st0 rs Hco Hcc Hk0 c_r c_i Is E0 ma mb Ja _ NV (BoxUpd.cur_fr pool bco oo Nbp _ _ _ F Ca0) (ex_intro _ a (conj La Ha))).
    refine (SurfXf.fr_impl _ _ _ _ _ F). intros b q0 _ (E & Q). exact (conj E (HP _ Q)). }
  pose proof (St m mm BoxAct2.Psc object_helpers._cur_obj_scale object_helpers.f_cur_obj_scale _ _ _ a0 object_helpers.prog J (LinkedTwelve.linked12_LO_object_helpers lp H12) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Es R
    ltac:(unfold BoxAct2.Psc, Po; intros; lia) (proj1 (proj2 AT)) ltac:(lia)) as Jm.
  assert (Fin : forall P fid f a, (prog_defmap behavior_actions.prog) ! fid = Some (Gfun (Internal f)) -> RedRoom.vt_has fid = true -> eval_funcall function_entry2 G mm (Internal f) [] t1 m1 vr1 ->
    SurfXf.fr (BoxUpd.Rg pool oo P) mm m1 -> (forall d, P d -> Po d) -> Mem.load Mint32 m1 pool (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 5 -> JT bco bcc k0 m0 st0 m1).
  { intros P fid f a D Vt Ev3 F HP La Ha. exact (St mm m1 P fid f [] t1 vr1 a _ Jm (linked12_LO_beh lp H12) D Vt Ev3 F HP La Ha). }
  destruct Ca as [-> | [-> | ->]]; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add BoxLoop.acts nth_error] in An; injection An as <-.
  - destruct (BoxNat.act0_run G Hcs pool bco oo Hco Hoo Nbp ltac:(eapply BoxNat.sf_fn; eassumption) mm t1 t0 m1 vr1 AT Er) as (R1 & a' & Ha & L).
    apply (Fin (fun d : Z => 240 <= d < 244 \/ 332 <= d < 336) behavior_actions._exclamation_box_act_0 behavior_actions.f_exclamation_box_act_0 a' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Er R1); [ unfold Po; intros; cbv beta in *; lia | exact L | lia ].
  - destruct (C7 eq_refl) as (T7 & V & Gv). change (LidPlace.by_n 3 t0) with t0 in C5. destruct (BoxLoad.box_rng _ _ _ c_xyz) as (Rx & Ry & Rz).
    destruct C1 as [(c & Wc & PO & _) _]. pose proof Wc as (W0 & _ & W2 & _).
    assert (X0 : BoxUpd.cel m pool (oo + 160) x (x + 1)) by (pose proof (LidUpd.pos_f _ _ 0 PO ltac:(lia)) as Q; unfold LidPlace.posf in Q; rewrite W0 in Q; replace (oo + 160 + 4 * 0) with (oo + 160) in Q by lia; exact Q).
    assert (Z0 : BoxUpd.cel m pool (oo + 168) z (z + 1)) by (pose proof (LidUpd.pos_f _ _ 2 PO ltac:(lia)) as Q; unfold LidPlace.posf in Q; rewrite W2 in Q; replace (oo + 160 + 4 * 2) with (oo + 168) in Q by lia; exact Q).
    assert (CK : forall q lo hi, 160 <= q -> BoxUpd.cel m pool (oo + q) lo hi -> BoxUpd.cel mm pool (oo + q) lo hi)
      by (intros q lo hi Hq; apply (BoxUpd.cel_fr pool oo _ _ _ _ _ _ R); unfold BoxAct2.Psc; intros; lia).
    destruct (BoxUpd.act3_run G Hcs pool bco oo Hco Hoo Nbp ltac:(intros b Sb ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sb) as Q; vm_compute in Q; discriminate Q)
      ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
      mm t1 m1 vr1 x (y - 8 * t0) (y + 30 * t0) z t0 Rx ltac:(lia) ltac:(lia) Rz AT ltac:(lia)
      ltac:(refine (BoxUpd.sin_fr G pool oo _ _ _ _ R Sn); intros b Sb ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sb) as Q; vm_compute in Q; discriminate Q)
      (CK 160 _ _ ltac:(lia) X0) (CK 164 _ _ ltac:(lia) C5) (CK 168 _ _ ltac:(lia) Z0) (CK 184 _ _ ltac:(lia) C4) (CK 176 _ _ ltac:(lia) V) (CK 228 _ _ ltac:(lia) Gv) Er) as (R1 & (_ & La & _) & _).
    apply (Fin BoxUpd.P3 behavior_actions._exclamation_box_act_3 behavior_actions.f_exclamation_box_act_3 (if t0 =? 7 then 4 else 3) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Er R1); [ unfold BoxUpd.P3, Po; intros; lia | exact La | destruct (t0 =? 7); lia ].
  - destruct (BoxNat.act5_run G Hcs pool bco oo Hco Hoo Nbp mm t1 t0 m1 vr1 AT Er) as (R1 & a' & Ha & L).
    apply (Fin (fun d : Z => 240 <= d < 244 \/ 332 <= d < 336) behavior_actions._exclamation_box_act_5 behavior_actions.f_exclamation_box_act_5 a' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Er R1); [ unfold Po; intros; cbv beta in *; lia | exact L | lia ].
Qed.
End R.

Theorem nat_row_of : own_row -> act_row 1 -> act_rowF 2 -> act_row 4 -> BoxRow.nat_row lp bm bc oc0 SafeB pool la.
Proof using All.
  intros Ho H1 H2 H4 bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 a0 t0 st0 CT.
  assert (Ca : (a0 = 0 \/ a0 = 3 \/ a0 = 5) \/ a0 = 1 \/ a0 = 2 \/ a0 = 4) by (pose proof CT as CT0; destruct CT0; cbv beta in *; lia).
  intros HA HP Ts Bd I0 E0 V X0 m t m1 vr HI Fr J Vc Ev.
  destruct Ca as [Ca | [-> | [-> | ->]]]; [ | eapply H1 with (1 := CT) (m := m); [ exact HA | exact HP | exact Ts | exact Bd | exact I0 | exact E0 | exact V | exact X0 | exact HI | exact J | exact Vc | exact Ev ] | eapply H2 with (1 := CT) (m := m); [ exact HA | exact HP | exact Ts | exact Bd | exact I0 | exact E0 | exact V | exact X0 | exact HI | exact Fr | exact J | exact Vc | exact Ev ] | eapply H4 with (1 := CT) (m := m); [ exact HA | exact HP | exact Ts | exact Bd | exact I0 | exact E0 | exact V | exact X0 | exact HI | exact J | exact Vc | exact Ev ] ].
  pose proof CT as CT'. destruct CT' as [_ _ Q1 Q2 _ _ _ _ _ _ _ _ _ _ _ Q3 _ _ _ _ _ _].
  eapply own_keep with (m := m); [ exact Q1 | exact Q2 | exact Q3 | exact E0 | exact (ex_intro _ st0 (conj eq_refl I0)) | exact Ho | exact CT | exact Ca | exact HI | exact J | exact Ev ].
Qed.
End S.
