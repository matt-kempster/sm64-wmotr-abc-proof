(* OpenRow.v -- the init of an unlocked lid keeps LidTurn.JT: CanPin.can_step up to the child's stores (memory mm), then the    *)
(* lid's action 3 (LidLoop.stay) and its flags 0.                                                                                *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script level_update mario obj_behaviors area spawn_object object_helpers.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal CensusV2 SpawnInit.
From SM64.Proofs Require SpawnBodies WMotRWorld Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjLoop ObjMake ObjCreate ObjCopy ObjOrigin ObjCensus ClearKeep BhvStep FpuFloor NvTab SurfXf SpawnNv SpawnerRun StoreKeeps
  StepFree CannonKeep PostKeep PollKeep UnloadRows NativeSpawn ObjRows LidStep LidReal LidUpd LidHold BuddyFit.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk LidTurn LidNat LidLoop LidOpen LidSpawn LidCan CanPin.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module OB := obj_behaviors.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (m0 : mem) (st0 : vst).
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Variable rs0 : list (list Z).
Hypothesis Hr0 : OW.rings m0 pool la = Some rs0.
Hypothesis Hi0 : In k0 (nth 9 rs0 nil).
Hypothesis Hst : (List.length (v_k st0) <= 8)%nat.
Hypothesis E0 : v_s st0 = OW.LIDS.
Hypothesis Is0 : exists s, s = st0 /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 XK).

Let scrS : forall b, BhvStep.scr_b lp b -> SafeB b := TurnWalk.scr_s lp SafeB Hsyms.
Let gsvS := NvTab.gsv_safe lp SafeB Hsyms.
Lemma sy_ne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using. intros i j x y P Q N ->. rewrite (Genv.genv_vars_inj _ _ _ P Q), Pos.eqb_refl in N. discriminate N. Qed.
Lemma sy_v : forall m id b, JT m -> Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Proof using.
  intros m id b (_ & _ & g & (Pg & _) & U & _) S. exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S) (Mem.unchanged_on_nextblock _ _ _ U)).
Qed.

(* ---- the flags: the live bit of a slot running bhvCannonClosed ---- *)
Lemma no_run : forall g s, BhvStep.Vo lp pool oo g st0 -> Pos.eqb s OW.LIDS = false -> OW.runs G pool g k0 s = false.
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

(* ---- the home, from the ghost where its word is past the SET_HOME ---- *)
Lemma home_of : forall m, JT m -> ((v_i st0 <= 4)%nat -> OW.lid_home m pool oo) -> OW.lid_home m pool oo.
Proof using All.
  intros m (_ & _ & g & (Pg & Vg & Xg) & U & _) H. destruct (Nat.le_gt_cases (v_i st0) 4) as [L | L]; [ exact (H L) | ].
  apply (ObjInv.lid_home_unch (BhvStep.Pfr pool oo bcc) g m pool oo U).
  { intros i Hi. split; [ exact (sy_ne _ _ _ _ Hp Hcc eq_refl) | intros (_ & D); unfold ObjInv.OW.O_HOMEX, ObjInv.OW.O_HOMEZ, OW.O_CMD, WMotRWorld.RAW_OFF in *; lia ]. }
  pose proof Pg as (_ & _ & _ & _ & _ & (pool' & la' & fl & gol & gmo' & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & W)).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 (LidLoop.x_ring lp bm pool la Hp Hl k0 m0 Hk0 g la rs Xg Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W))) as (_ & _ & _ & _ & TB).
  pose proof (OW.tab_lid G pool g k0 TB) as T. destruct Vg as ((b & S & Lc) & _). rewrite E0 in S.
  assert (Sm : (v_i st0 < 4096)%nat) by (eapply LidLoop.st_small; eassumption).
  refine (proj2 (OW.lid_at_off G pool g k0 b (Ptrofs.repr (4 * Z.of_nat (v_i st0))) T S _) _).
  - unfold OW.ld32. rewrite Interp.CMem.load_eq. exact Lc.
  - rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). unfold OW.LID_OFF. lia.
Qed.

(* ---- the cannon ---- *)
Lemma in_can : In OW.CANS (map v_s vm_tab).
Proof using. destruct LidCan.cn_in as (s & E & I). apply (in_map v_s) in I. rewrite E in I. exact I. Qed.
Lemma spawned : forall m st bsc mdl t ms vr, JT m -> In st vm_tab -> BhvStep.vmc G bcc pool oo m st -> Genv.find_symbol G OW.CANS = Some bsc ->
  eval_funcall function_entry2 G m (Internal object_helpers.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
  exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ k <> k0
    /\ ObjCreate.facts ms pool (k * OW.OSZ) (OW.slot_v pool k) (ObjCopy.cpa_facts (ObjOrigin.origin_facts 6 (Vptr bsc Ptrofs.zero) (OW.slot_v pool k0)))
    /\ (forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oo + d) = Mem.load ch m pool (oo + d))
    /\ Ple (Mem.nextblock m) (Mem.nextblock ms)
    /\ forall m', SurfXf.fr (SpawnerRun.chr pool (k * OW.OSZ)) ms m' -> SpawnerRun.NIA lp m m' -> LidCan.fresh_can pool m' k bsc -> JT m'.
Proof using All.
  intros m st bsc mdl t ms vr J I V Sb Ev. pose proof J as (L & C & g & HG & U & N).
  assert (J1 : NativeSpawn.JS lp bm bc oc0 SafeB bco pool bcc k0 st0 (Mem.nextblock g) XK st m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ exact V | exists g; exact (conj HG (conj (Ple_refl _) (conj U N))) ] ] ]. }
  destruct (BuddyFit.sym_ex lp behavior_data.prog CanPin.SD (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)) as (sdb & Ssd).
  assert (Gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b)
    by (intros x b Hx Hs; exact (gsvS x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs)).
  assert (Bw : 0 <= ObjMake.bhv_list CanPin.W0 < 13 /\ ObjMake.bhv_list CanPin.W0 <> 4 /\ ObjMake.bhv_list CanPin.W0 <> 5 /\ ObjMake.bhv_list CanPin.W0 <> 10)
    by (rewrite (proj2 CanPin.sd_w); lia).
  assert (W6 : Z.to_nat (ObjMake.bhv_list CanPin.W0) = 6%nat) by (rewrite (proj2 CanPin.sd_w); reflexivity).
  assert (Xt : forall g1 g2, A g1 -> A g2 -> (forall la1, Genv.find_symbol G object_list_processor._gObjectListArray = Some la1 -> OW.rings g2 pool la1 = OW.rings g1 pool la1) ->
    OW.tsa G g2 = OW.tsa G g1 -> (forall j, OW.sdyn G pool g2 j = OW.sdyn G pool g1 j) -> StepFree.sfr G g1 g2 -> XK g1 -> XK g2).
  { intros g1 g2 P1 P2 R T D F ((X1 & X2) & X3). split; [ split | ].
    - exact (ObjStep.xr_tr lp bm bc oc0 SafeB ObjLoop.ter_ls (ObjLoop.head_v la 9) pool k0 g1 g2 X1 P2 R Hp).
    - apply (ObjStep.ter_abd_tr G m0 g1 g2 X2); [ | intros pool2 la2 Sp2 Sl2; exact (ObjStep.rings_some lp bm bc oc0 SafeB g1 pool2 la2 P1 Sp2 Sl2) ].
      apply ObjStep.ter_abd_same; [ exact T | | ].
      + intros pool2 la2 Sp2 Sl2. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la2 Sl2).
      + intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-. exact (D j).
    - exact (ObjStep.nxq_tr lp bm bc oc0 SafeB g1 g2 P2 F (ObjStep.r9_same lp pool g1 g2 Hp R) X3). }
  assert (N12 : ~ In (v_s st0) ObjCensus.live12) by (rewrite E0; apply CanPin.nmemb; vm_compute; reflexivity).
  destruct (CanPin.can_step lp H12 bm Hbm bc oc0 SafeB Hbc scrS Gs gsvS bco pool bcc k0 Hco Hp Hcc Hk0 st0 (Mem.nextblock g) XK st (ex_intro _ st (conj eq_refl I))
    (ObjStep.xn_spawn lp bm bc oc0 SafeB _ (ObjStep.xt_spawn lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool (ObjLoop.head_v la 9) k0 Hp Hk0)
    (fun g1 la1 rs1 => LidLoop.x_ring lp bm pool la Hp Hl k0 m0 Hk0 g1 la1 rs1)
    (fun g1 g2 Ug Vg => PostKeep.vo_un lp pool oo g1 g2 st0 Hst Ug Vg)
    (fun g1 Xg => proj1 (proj2 Xg))
    Xt N12 CanPin.SD CanPin.W0 bsc LidCan.cn_in Sb (proj1 CanPin.sd_w) Bw (ex_intro _ sdb Ssd) CanPin.sd_cls W6 (proj1 CanPin.sd_nm) (proj2 CanPin.sd_nm)
    m mdl t ms vr J1 Ev) as (k & Er & Hk & Nk & Fa & Ow & _ & Le & Js).
  destruct UnloadRows.dm_bpg as (gd & Hdm). destruct (linkorder_resolves_symbol lp spawn_object.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
  specialize (Fa bpg Hb). rewrite (proj2 CanPin.sd_w) in Fa.
  exists k. split; [ exact Er | split; [ exact Hk | split; [ exact Nk | split; [ exact Fa | split; [ exact Ow | split; [ exact Le | ] ] ] ] ] ].
  intros m' Fr Ni Fc. destruct (Js m' Fr Ni Fc) as (_ & C' & _ & g' & HG' & _ & U' & N').
  split; [ exact (Ple_trans _ _ _ L (Ple_trans _ _ _ Le (proj1 Fr))) | split; [ exact C' | exists g'; exact (conj HG' (conj U' N')) ] ].
Qed.

(* ---- the init of an unlocked lid ---- *)
Theorem open_ok : forall m m1 st, JT m -> ((v_i st0 <= 4)%nat -> OW.lid_home m pool oo) -> In st vm_tab -> BhvStep.vmc G bcc pool oo m st ->
  LidStep.unl_ok G true m ->
  (forall mx v ms, mx = m -> Mem.load Mint32 mx bco 0 = Some (Vptr pool (Ptrofs.repr oo)) -> LidStep.spawn G pool oo mx v ms -> LidStep.sp_ok pool bco oo v ms) ->
  LidOpen.ini G m m1 -> JT m1 /\ OW.lid_home m1 pool oo.
Proof using All.
  intros m m1 st J H I V Un Sp (t & vr & Ev). pose proof (home_of m J H) as (x & y & z & Ih & H1 & H2 & H3). pose proof J as (_ & Lc & _).
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Nco : bco <> pool) by exact (sy_ne _ _ _ _ Hco Hp eq_refl).
  assert (SPW : forall v ms, LidStep.spawn G pool oo m v ms -> exists bsc t', Genv.find_symbol G OW.CANS = Some bsc /\
    eval_funcall function_entry2 G m (Internal object_helpers.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint (Int.repr 128); Vptr bsc Ptrofs.zero] t' ms v).
  { intros v ms (bsc & Sb & (b & fd & t' & Sf & Ff & Ev')). exists bsc, t'. split; [ exact Sb | ].
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so _ _ Sf Ff) in Ev'. exact Ev'. }
  destruct (LidSpawn.init_vals G (LidReal.Hcs lp H12) pool bco oo Hco Hoo Nco (fun mx => mx = m) (Float32.of_int (Int.repr x)) (Float32.of_int (Int.repr y)) (Float32.of_int (Int.repr z)))
    with (m := m) (t0 := t) (m' := m1) (vr := vr) as (ms & co & vb & a & b & c & mm & n & Ss & Co & Apt & Lb & S1 & S2 & S3 & S4 & S5 & S6); [ | reflexivity | exact Lc | exact Un | exact Ev | ].
  { intros mx v ms -> L Ss. split; [ exact (Sp m v ms eq_refl L Ss) | ]. destruct (SPW v ms Ss) as (bsc & t' & Sb & Es).
    destruct (spawned m st bsc _ t' ms v J I V Sb Es) as (k & _ & _ & _ & _ & Ow & _).
    unfold LidSpawn.home. change 356 with OW.O_HOMEX. change 360 with OW.O_HOMEY. change 364 with OW.O_HOMEZ.
    split; [ | split ]; rewrite Ow by (unfold OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, WMotRWorld.RAW_OFF, OW.OSZ; cbn [size_chunk]; lia); assumption. }
  destruct (SPW _ _ Ss) as (bsc & t' & Sb & Es).
  destruct (spawned m st bsc _ t' ms _ J I V Sb Es) as (k & Ek & Hk & Nk & Fa & Ow & Le & Js).
  assert (E : co = k * OW.OSZ).
  { unfold OW.slot_v in Ek. apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ek. unfold OW.OSZ, OW.NSLOT in *.
    rewrite !Ptrofs.unsigned_repr in Ek by (change Ptrofs.max_unsigned with 4294967295; lia). exact Ek. }
  subst co. clear Ek.
  assert (Fr : SurfXf.fr (SpawnerRun.chr pool (k * OW.OSZ)) ms mm).
  { refine (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S1 _) (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S2 _)
      (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S3 _) (SurfXf.fr_store _ _ _ _ _ _ _ S4 _)))); cbn [size_chunk]; intros i Hi; (split; [ reflexivity | lia ]). }
  assert (Fr2 : SurfXf.fr (LidStep.Rd pool oo (k * OW.OSZ)) ms mm).
  { refine (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S1 _) (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S2 _)
      (SurfXf.fr_trans _ _ _ _ (SurfXf.fr_store _ _ _ _ _ _ _ S3 _) (SurfXf.fr_store _ _ _ _ _ _ _ S4 _)))); cbn [size_chunk]; intros i Hi; unfold LidStep.Rd, SurfXf.rng;
      first [ left; split; [ reflexivity | lia ] | right; left; split; [ reflexivity | lia ] ]. }
  assert (Ni : SpawnerRun.NIA lp m mm).
  { intros S HS HSs HRC. pose proof (SpawnerRun.nia_so lp H12 bco pool oo Hco m _ bsc t' ms _ Lc (ex_intro _ OW.CANS (conj (in_can) Sb)) Es S HS HSs HRC) as N0.
    assert (Vb : BhvStep.cvok S Mint32 vb).
    { destruct vb as [| | | | | b' o']; try exact Logic.I. cbn [BhvStep.cvok BhvStep.pvok].
      rewrite (Ow Mint32 324 ltac:(lia) ltac:(unfold OW.OSZ; cbn [size_chunk]; lia)) in Lb.
      assert (Sp0 : S pool) by (apply (proj2 (proj1 HRC) bco Ptrofs.zero pool (Ptrofs.repr oo)); [ exact (HS behavior_script._gCurrentObject bco ltac:(vm_compute; reflexivity) Hco) | exact Lc ]).
      apply (proj2 (proj1 HRC) pool (Ptrofs.repr (oo + 324)) b' o' Sp0). cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). exact Lb. }
    pose proof (SpawnerRun.ni_st m S ms _ _ _ _ _ N0 (or_intror Vb) S1) as N1.
    pose proof (SpawnerRun.ni_st m S a _ _ _ _ _ N1 (or_intror (Logic.I : BhvStep.cvok S Mfloat32 _)) S2) as N2.
    pose proof (SpawnerRun.ni_st m S b _ _ _ _ _ N2 (or_intror (Logic.I : BhvStep.cvok S Mfloat32 _)) S3) as N3.
    exact (SpawnerRun.ni_st m S c _ _ _ _ _ N3 (or_intror (Logic.I : BhvStep.cvok S Mfloat32 _)) S4). }
  assert (Pc : OW.can_pos mm pool (k * OW.OSZ) x y z).
  { unfold OW.can_pos. change WMotRWorld.O_POSX with 160. change WMotRWorld.O_POSY with 164. change WMotRWorld.O_POSZ with 168. split; [ | split ].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S4) by (right; cbn [size_chunk]; lia). rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; cbn [size_chunk]; lia). exact (Mem.load_store_same _ _ _ _ _ _ S2).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S4) by (right; cbn [size_chunk]; lia). exact (Mem.load_store_same _ _ _ _ _ _ S3).
    - exact (Mem.load_store_same _ _ _ _ _ _ S4). }
  pose proof (Js mm Fr Ni (LidCan.fresh_of pool ms mm k oo bsc _ x y z Hk Apt Fa Fr2 Ih Pc)) as Jm.
  assert (Hm : OW.lid_home mm pool oo).
  { assert (Vs : Mem.valid_block ms pool) by exact (Plt_Ple_trans _ _ _ (sy_v m _ _ J Hp) Le).
    exists x, y, z. split; [ exact Ih | ].
    assert (K : forall d, 356 <= d <= 364 -> Mem.load Mfloat32 mm pool (oo + d) = Mem.load Mfloat32 m pool (oo + d)).
    { intros d Hd. rewrite <- (Ow Mfloat32 d) by (unfold OW.OSZ; cbn [size_chunk]; lia). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 Fr) Vs).
      intros i Hi. split; [ exact Vs | ]. unfold SpawnerRun.chr. cbn [size_chunk] in Hi. lia. }
    unfold OW.can_home, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, WMotRWorld.RAW_OFF in *. rewrite !K by lia. exact (conj H1 (conj H2 H3)). }
  assert (Jn : JT n /\ (OW.lid_home mm pool oo -> OW.lid_home n pool oo)).
  { refine (LidLoop.stay lp H12 bm bc oc0 SafeB Hbm Hbc pool la bco bcc Hp Hl Hco Hcc k0 m0 st0 Hk0 rs0 Hr0 Hi0 Hst E0 Is0 Hsq scrS gsvS mm n Jm _ _ _ _ _ _).
    - apply (SurfXf.fr_store _ _ _ _ _ _ _ S5). cbn [size_chunk]. intros i Hi. left. unfold LidStep.Rl, SurfXf.rng. right. right. right. split; [ reflexivity | lia ].
    - exact (proj1 (BhvStep.nvB_store_c (fun _ => True) _ _ _ _ _ _ S5 Logic.I)).
    - unfold BhvStep.cur. rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (left; exact Nco). exact (proj1 (proj2 Jm)).
    - exact (proj2 (BhvStep.nvB_store_c _ _ _ _ _ _ _ S5 Logic.I)).
    - exists (Int.repr 3). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S5) | change (Int.signed (Int.repr 3)) with 3; lia ].
    - intros _ d D. apply (Mem.load_store_other _ _ _ _ _ _ S5). right. cbn [size_chunk]. lia. }
  destruct Jn as (Jn & Hn). split; [ exact (deact n m1 Jn S6) | ].
  refine (ObjInv.lid_home_unch _ n m1 pool oo (Mem.store_unchanged_on (fun _ i => oo + 356 <= i) _ _ _ _ _ _ S6 _) _ (Hn Hm)); [ cbn [size_chunk]; intros i Hi D; lia | ].
  intros i D. unfold ObjInv.OW.O_HOMEX, WMotRWorld.RAW_OFF in D. lia.
Qed.
End S.
