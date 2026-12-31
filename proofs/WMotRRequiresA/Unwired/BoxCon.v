(* BoxCon.v -- exclamation_box_spawn_contents keeps the box's ghost (BoxRows.con_row): the box's byte is 0 or 7 (ObjWorld.box_at),   *)
(* so the child is the wing cap or the walking 1-Up, whose height and speeds the invariant pins (BoxPin.pin_step_w).                  *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario area spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WpKit SurfLeaves SurfRead.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjAlloc ObjKit LidReal ObjDroplet BuddyCalls ObjStep ObjLoop ClearKeep BhvStep FpuFloor FpuValue NativeSpawn NativeRun Tabs TabDef
  HoldTer HoldRow SpawnOw SpawnNv SpawnRow ObjCreate ObjCopy ObjOrigin ObjMake ObjChild UnloadRows FreshFlt KidPin SpawnerRun SpawnerTurn ChildLow ObjFamily ObjCensus PostKeep NvTab SurfXf SinkSwap SinkPick BuddyFit StepFree
  BoxUpd TurnRow PollKeep LidView LidHold NativeVals.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxRows BoxKid BoxPin BoxPart BoxOwn BoxHole.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module OH := object_helpers.
Module BS := behavior_script.
Module BD := behavior_data.
Module OLP := object_list_processor.
Module NS := NativeSpawn.
Module NR := NativeRun.
Notation np := BoxPart.np.

(* ---- 1. the two children ---- *)
Definition KIDS : list ident := [BD._bhvWingCap; BD._bhv1UpWalking].
Definition SC : ident := BD._bhvOrangeNumber.
Lemma kid_w : forall c, In c KIDS -> nth_error (words c) 0 = Some (Init_int32 SpawnerTurn.W0).
Proof. intros c [<- | [<- | []]]; vm_compute; reflexivity. Qed.
Lemma kids_ok : forallb (fun c => SpawnerTurn.kb c SC) KIDS = true.
Proof. vm_compute. reflexivity. Qed.
Lemma w0_list : ObjMake.bhv_list SpawnerTurn.W0 = 6. Proof. vm_compute. reflexivity. Qed.
Lemma kid_vel : forall c, In c KIDS -> In c OW.vel_ids.
Proof. intros c [<- | [<- | []]]; apply ObjFamily.memi_in; vm_compute; reflexivity. Qed.
Lemma kid_ne : forall c, In c KIDS -> c <> OW.WSPL.
Proof. intros c [<- | [<- | []]] E; vm_compute in E; discriminate E. Qed.
Lemma kid_cls : forall c, In c KIDS -> (exists s, s = {| v_s := c; v_i := 0%nat; v_k := [] |} /\ In s vm_tab) /\ SpawnOw.child_cls SC (Z.to_nat (ObjMake.bhv_list SpawnerTurn.W0))
  /\ (In c OW.bhv_ids /\ ~ In c SpawnOw.pins9) /\ SinkSwap.SF.Qfam SC {| v_s := c; v_i := 0%nat; v_k := [] |}.
Proof.
  intros c I. destruct (SpawnerTurn.kid_get _ _ _ _ _ _ _ _ _ _ _ (SinkPick.fb_at _ _ _ kids_ok I)) as ((Pc & Ps) & (Lc & Ls) & (I12 & Ipb) & (Bc & N9 & Bs & Np) & Tc & (st & Est & Ist)).
  split; [ exact Tc | split; [ | split; [ exact (conj Bc N9) | exact (conj Ps (conj Pc (conj Lc (conj I12 Ipb)))) ] ] ].
  assert (El : Z.to_nat (ObjMake.bhv_list SpawnerTurn.W0) = 6%nat) by (vm_compute; reflexivity). rewrite El.
  split; [ exact Ls | split; [ exact Bs | split; [ | split; [ exact Np | split; [ intros Q; discriminate Q | split; intros Q; discriminate Q ] ] ] ] ].
  exists st. split; [ exact Ist | ]. clear Ist. subst st. exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

(* the child's cells the caller stores: oVelY, oForwardVel, oMoveAngleYaw *)
Definition chc (pool : block) (ko : Z) : SurfXf.reg := fun b z => b = pool /\ (ko + 176 <= z < ko + 180 \/ ko + 184 <= z < ko + 188 \/ ko + 200 <= z < ko + 204).

Ltac lkn := match goal with S : lsub ?L0 ?L |- wp _ _ _ _ ?L _ => apply (wp_weak _ _ _ _ _ _ _ S); clear S end.
(* ---- 2. the contents table ---- *)
Definition CL : list init_data := gvar_init BA.v_sExclamationBoxContents.
Lemma cl_id : forall n, 0 <= n <= 7 -> exists i, nth_error (Tabs.cells 0 CL) (5 * Z.to_nat n) = Some (8 * n, Init_int8 i) /\ Int.zero_ext 8 i = Int.repr n.
Proof.
  intros n H. assert (C : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia.
  repeat (destruct C as [-> | C]; [ eexists; split; [ vm_compute; reflexivity | apply Int.same_if_eq; vm_compute; reflexivity ] | ]). subst n. eexists; split; [ vm_compute; reflexivity | apply Int.same_if_eq; vm_compute; reflexivity ].
Qed.
Lemma cl_kid : forall n, n = 0 \/ n = 7 -> (exists i, nth_error (Tabs.cells 0 CL) (5 * Z.to_nat n + 3) = Some (8 * n + 3, Init_int8 i) /\ Int.eq (Int.zero_ext 8 i) (Int.repr 122) = false)
  /\ exists c, In c KIDS /\ nth_error (Tabs.cells 0 CL) (5 * Z.to_nat n + 4) = Some (8 * n + 4, Init_addrof c Ptrofs.zero).
Proof.
  intros n [-> | ->]; (split; [ eexists; split; vm_compute; reflexivity | ]).
  - exists BD._bhvWingCap. split; [ left; reflexivity | vm_compute; reflexivity ].
  - exists BD._bhv1UpWalking. split; [ right; left; reflexivity | vm_compute; reflexivity ].
Qed.
(* a field of the table's record, whose temp points at a known place *)
Lemma wp_set_at : forall ge ce d x p pt sn sa f ty ch (Q : post) L m b o v0, (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 ce sn f d = true -> access_mode ty = By_value ch -> fnd L p = Some (Vptr b o) -> Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) = Some v0 -> Q Out_normal (up x v0 L) m ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar p pt) (Tstruct sn sa)) f ty)) Q L m.
Proof.
  intros ge ce d x p pt sn sa f ty ch Q L m b o v0 Hce F Am Fp Lv H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (v = v0); [ | subst v; exists (up x v0 L); exact (conj (agree_up _ _ _ _ A) H) ]; inv E end.
  match goal with E : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv E end; cbn [typeof] in *;
    match goal with T : Tstruct _ _ = _ |- _ => first [ discriminate T | injection T as <- <- ] end.
  match goal with C : _ ! sn = Some _, X : field_offset _ _ _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F Hce C) in X; injection X as <- <- end.
  match goal with E : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv E end.
  match goal with E : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv E end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; try (match goal with E1 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv E1 end) end.
  pose proof (A _ _ Fp) as Q1.
  repeat match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D; try match goal with M : access_mode (Tstruct _ _) = _ |- _ => discriminate M end end;
    try match goal with X : load_bitfield (Tstruct _ _) _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
  match goal with A1 : access_mode ty = By_value ?c, L1 : Mem.loadv ?c _ _ = Some _ |- _ => assert (c = ch) by congruence; subst c; cbn [Mem.loadv] in L1 end. congruence.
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
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation NIA := (SpawnerRun.NIA lp).

Lemma nia_np : forall m a ch b z v a1, NIA m a -> np v -> Mem.store ch a b z v = Some a1 -> NIA m a1.
Proof using Type.
  intros m a ch b z v a1 N Nv S P H1 H2 H3. destruct (N P H1 H2 H3) as (C & Q). split.
  - refine (SpawnNv.CV_store _ _ _ _ _ _ _ _ S (or_intror _) C). destruct ch; try exact I; destruct v; try exact I; destruct (Nv _ _ eq_refl).
  - intros b0 o k p Hb. rewrite <- (Q b0 o k p Hb). split; [ apply (Mem.perm_store_2 _ _ _ _ _ _ S) | apply (Mem.perm_store_1 _ _ _ _ _ _ S) ].
Qed.

Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs0 : list (list Z)).
Hypothesis B : BoxRows.BX lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0).
Notation Kb := (BoxRows.Kb pool bco k0).
Notation cur m := (BhvStep.cur bco pool oo m).
Let Hco := BoxRows.b_co B.
Let Hcc := BoxRows.b_cc B.
Let Hk0 := BoxRows.b_k B.
Let E0 := BoxRows.b_E B.
Notation Hst := (BoxRows.Hst lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0 B).
Notation ne := (BoxRows.sy_ne lp).
Definition Yh (m : mem) (y : float32) : Prop := Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) /\ OW.low_ok OW.H1SP y = true.

Lemma xk_tr : forall g1 g2, A g1 -> A g2 -> (forall la', Genv.find_symbol G OLP._gObjectListArray = Some la' -> OW.rings g2 pool la' = OW.rings g1 pool la') ->
  OW.tsa G g2 = OW.tsa G g1 -> (forall j, OW.sdyn G pool g2 j = OW.sdyn G pool g1 j) -> StepFree.sfr G g1 g2 -> XK g1 -> XK g2.
Proof using Hp.
  intros g1 g2 P1 P2 R T C F ((X1 & X2) & X3). split; [ split | ].
  - exact (ObjStep.xr_tr lp bm bc oc0 SafeB ObjLoop.ter_ls (ObjLoop.head_v la 9) pool k0 g1 g2 X1 P2 R Hp).
  - apply (ObjStep.ter_abd_tr G m0 g1 g2 X2); [ | intros pool2 la2 Sp2 Sl2; exact (ObjStep.rings_some lp bm bc oc0 SafeB g1 pool2 la2 P1 Sp2 Sl2) ].
    apply ObjStep.ter_abd_same; [ exact T | | ].
    + intros pool2 la2 Sp2 Sl2. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la2 Sl2).
    + intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-. exact (C j).
  - exact (ObjStep.nxq_tr lp bm bc oc0 SafeB g1 g2 P2 F (ObjStep.r9_same lp pool g1 g2 Hp R) X3).
Qed.

(* the spawn, and the ghost once the caller has stored the child's speeds *)
Theorem kid_step : forall c bsc m mdl t ms vr y, J_ m -> In c KIDS -> Genv.find_symbol G c = Some bsc -> Yh m y ->
  eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
  exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ k <> k0 /\ NIA m ms /\ (forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
    /\ (forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oo + d) = Mem.load ch m pool (oo + d))
    /\ forall m', SurfXf.fr (chc pool (k * OW.OSZ)) ms m' -> NIA m m' -> OW.fin_at pool m' (k * OW.OSZ + 176) -> J_ m' /\ Kb m m'.
Proof using All.
  intros c bsc m mdl t ms vr y (J & st & I & V) Ic Sb (Ly & By) Ev. pose proof J as (L & C & g & HG & U & N).
  assert (J1 : NS.JS lp bm bc oc0 SafeB bco pool bcc k0 st0 (Mem.nextblock g) XK st m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ exact V | exists g; exact (conj HG (conj (Ple_refl _) (conj U N))) ] ] ]. }
  assert (Gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b)
    by (intros x b Hx Hs; exact (NvTab.gsv_safe lp SafeB Hsyms x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs)).
  destruct (kid_cls c Ic) as (Tc & Cl & Bc & Qc). pose proof (kid_w c Ic) as Kw.
  assert (Bw : 0 <= ObjMake.bhv_list SpawnerTurn.W0 < 13 /\ ObjMake.bhv_list SpawnerTurn.W0 <> 4 /\ ObjMake.bhv_list SpawnerTurn.W0 <> 5 /\ ObjMake.bhv_list SpawnerTurn.W0 <> 10) by (rewrite w0_list; lia).
  assert (Es : exists b, Genv.find_symbol G SC = Some b) by exact (BuddyFit.sym_ex lp BD.prog BD._bhvOrangeNumber (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)).
  assert (Scr : BhvStep.scr_b lp bsc) by (destruct Tc as (s & Es' & It); exists c; split; [ apply (in_map v_s) in It; rewrite Es' in It; exact It | exact Sb ]).
  assert (Hoc : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  destruct (BoxPin.pin_step_w lp H12 bm Hbm bc oc0 SafeB Hbc (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) Gs bco pool bcc k0 Hco Hp Hcc Hk0 st0 (Mem.nextblock g) XK st (ex_intro _ st (conj eq_refl I))
    (ObjStep.xn_spawn lp bm bc oc0 SafeB _ (ObjStep.xt_spawn lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool (ObjLoop.head_v la 9) k0 Hp Hk0)
    (BoxKid.xk_ring lp bm bc oc0 SafeB pool la Hp Hl bco bcc k0 m0 st0 rs0 B) (fun g1 g2 Ug Vg => PostKeep.vo_un lp pool oo g1 g2 st0 Hst Ug Vg) (fun g1 Xg => proj1 (proj2 Xg)) xk_tr
    (BoxKid.n12 lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0 B)
    c SC SpawnerTurn.W0 bsc Tc Sb Kw Bw Es Cl Bc Qc m mdl t ms vr J1 Ev) as (k & -> & Hk & Nk & Fc & Ow & Va & Nx & Js).
  pose proof (SpawnerRun.nia_so lp H12 bco pool oo Hco _ _ _ _ _ _ C Scr Ev) as N1.
  exists k. do 6 (split; [ first [ reflexivity | assumption ] | ]). intros m' Fr N' F1.
  assert (Kc : k * OW.OSZ + 608 <= oo \/ oo + 608 <= k * OW.OSZ) by (unfold OW.OSZ; lia).
  destruct UnloadRows.dm_bpg as (gd & Hdm). destruct (linkorder_resolves_symbol lp spawn_object.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb). pose proof (Fc bpg Hb) as Fa. clear Fc.
  destruct (SpawnerTurn.zeros (ObjMake.bhv_list SpawnerTurn.W0) (Vptr bsc Ptrofs.zero) (OW.slot_v pool k0)) as (Z1 & _ & Z3). apply Fa in Z1, Z3. cbn [ObjCreate.ival] in Z1, Z3.
  pose proof (Fa _ _ _ (proj1 (SpawnRow.sc_cells _ _ _))) as Lc. cbn [ObjCreate.ival] in Lc.
  pose proof (FreshFlt.f_spawn lp H12 pool Hp _ _ _ _ _ Ev k Hk eq_refl) as Gb.
  assert (Lf : Mem.load Mfloat32 ms pool (k * OW.OSZ + 228) = Some (Vsingle Float32.zero)).
  { apply FreshFlt.gb_zero; [ | exact Z3 ]. destruct Gb as (Vb & Bz). split; [ exact Vb | intros o Ho; apply Bz; lia ]. }
  assert (Lys : Mem.load Mfloat32 ms pool (k * OW.OSZ + 164) = Some (Vsingle y)).
  { pose proof (linked12_LO_object_helpers lp H12) as LO.
    refine (SpawnerRun.so_y G (LidReal.Hcs lp H12) pool oo (k * OW.OSZ) Hoc ltac:(unfold OW.OSZ, OW.NSLOT in *; lia) Kc
      (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_cp) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_ca) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_soo) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_cpa) _ _ _ _ _ _ Ev _).
    rewrite (Ow Mfloat32 164 ltac:(lia) ltac:(cbn [size_chunk]; unfold OW.OSZ; lia)). exact Ly. }
  assert (Kx : forall ch d v, d + size_chunk ch <= 176 \/ 204 <= d -> Mem.load ch ms pool (k * OW.OSZ + d) = Some v -> Mem.load ch m' pool (k * OW.OSZ + d) = Some v).
  { intros ch d v Hd Lx. apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fr Lx). intros i Hi (_ & R). lia. }
  assert (Rx : forall s, OW.runs G pool m' k s = true -> s = c).
  { intros s R. destruct (Pos.eq_dec s c) as [E | Ne]; [ exact E | exfalso ].
    rewrite (SpawnOw.runs_child G pool m' k c bsc s Sb (Kx Mint32 OW.O_CMD _ ltac:(right; unfold OW.O_CMD; lia) Lc) Ne) in R. discriminate R. }
  assert (Sk : OW.sink_at G pool m' k).
  { split.
    - intros s Hs _ R. rewrite (Rx s R). exists y. split; [ exact (Kx Mfloat32 164 _ ltac:(cbn [size_chunk]; lia) Lys) | exact (ChildLow.low_sub y c By) ].
    - intros R. exfalso. exact (kid_ne c Ic (eq_sym (Rx _ R))). }
  assert (Fl : OW.flg_at G pool m' k).
  { intros s Hs R. split.
    - exists Int.zero. split; [ exact (Kx Mint32 140 _ ltac:(cbn [size_chunk]; lia) Z1) | apply Int.and_zero_l ].
    - intros _. split; [ exact F1 | exists Float32.zero; split; [ exact (Kx Mfloat32 228 _ ltac:(lia) Lf) | reflexivity ] ]. }
  assert (Fw : SurfXf.fr (KidPin.chw pool (k * OW.OSZ)) ms m') by (refine (SurfXf.fr_impl _ _ _ _ _ Fr); intros b z _ (E & R); split; [ exact E | lia ]).
  destruct (Js m' Fw N' Sk Fl) as (_ & C' & V' & g' & HG' & _ & U' & NV').
  assert (Own : forall ch d v, 104 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (oo + d) = Some v -> Mem.load ch m' pool (oo + d) = Some v).
  { intros ch d v D1 D2 Lx. rewrite <- (Ow ch d D1 D2) in Lx. apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fr Lx). intros i Hi (_ & R). lia. }
  split; [ split | split ].
  - split; [ exact (Ple_trans _ _ _ L (Ple_trans _ _ _ Nx (proj1 Fr))) | split; [ exact C' | exists g'; exact (conj HG' (conj U' NV')) ] ].
  - exists st. exact (conj I V').
  - intros _. exact C'.
  - intros ch d v Hd Lx. apply Own; [ lia | lia | exact Lx ].
Qed.

(* what the ghost says of the byte, the table and gMarioObject *)
Lemma facts : forall m, J_ m -> (exists p, Mem.load Mint32 m pool (oo + 324) = Some (Vint (Int.repr p)) /\ (p = 0 \/ p = 7))
  /\ (exists gmo kM, 0 <= kM < OW.NSLOT /\ Genv.find_symbol G OLP._gMarioObject = Some gmo /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool kM))
  /\ (forall tb, Genv.find_symbol G BA._sExclamationBoxContents = Some tb -> (forall n, 0 <= n <= 7 -> Mem.load Mint8unsigned m tb (8 * n) = Some (Vint (Int.repr n)))
      /\ forall n, n = 0 \/ n = 7 -> (exists i, Mem.load Mint8unsigned m tb (8 * n + 3) = Some (Vint i) /\ Int.eq i (Int.repr 122) = false)
           /\ exists c bsc, In c KIDS /\ Genv.find_symbol G c = Some bsc /\ Mem.load Mint32 m tb (8 * n + 4) = Some (Vptr bsc Ptrofs.zero)).
Proof using All.
  intros m (J & _). pose proof J as (L & Cu & g & (HP & HV & HX) & U & NV).
  pose proof (HoldTer.a_ow lp bm bc oc0 SafeB g HP) as (O & Ph).
  destruct (HoldRow.ph_facts lp bm g Ph) as (_ & _ & Ta & _).
  destruct O as (pool' & la' & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & S5 & _ & _ & C).
  rewrite Hp in S1. injection S1 as <-.
  assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x) by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id x HP Hs)).
  assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false -> Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
  { intros id x ch z v Hs E1 E2 Lx. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lx ]. intros i _.
    split; [ exact (ne _ _ _ _ Hs Hcc E1) | intros (E & _); exact (ne _ _ _ _ Hs Hp E2 E) ]. }
  split; [ | split ].
  - pose proof (BoxKid.xk_ring lp bm bc oc0 SafeB pool la Hp Hl bco bcc k0 m0 st0 rs0 B g la' rs HX S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Ic.
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Ic) as (_ & _ & _ & _ & TB).
    destruct HV as ((b' & Hb' & Lc) & _). rewrite E0 in Hb'.
    destruct (OW.box_at G pool g k0 b' _ TB Hb' ltac:(unfold OW.ld32; rewrite Interp.CMem.load_eq; exact Lc)) as (p & Lp & Cp).
    assert (Lm : Mem.load Mint32 m pool (oo + 324) = Some (Vint p)).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lp ]. intros i Hi. split; [ exact (ne _ _ _ _ Hp Hcc eq_refl) | ].
      intros (_ & D). cbn [size_chunk] in Hi. unfold OW.O_BP2, WMotRWorld.RAW_OFF, OW.O_CMD, OW.O_SIDX, OW.O_STK in *. lia. }
    destruct Cp as [-> | ->]; [ exists 0 | exists 7 ]; (split; [ exact Lm | auto ]).
  - destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (kM & Ik & Lg & _). exists gmo, kM.
    split; [ exact (LidView.ring_rng pool la' g rs 0 kM (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) Ik) | split; [ exact S5 | ] ].
    exact (LB _ _ _ _ _ S5 eq_refl eq_refl Lg).
  - intros tb Stb.
    assert (Cell : forall n k d, nth_error (Tabs.cells 0 CL) n = Some (k, d) -> Tabs.cell_val G g tb k d)
      by (intros n k d Hn; exact (Tabs.read_cell G g Ta BA._sExclamationBoxContents CL tb k d ltac:(right; right; right; left; reflexivity) Stb (nth_error_In _ _ Hn))).
    split.
    + intros n Hn. destruct (cl_id n Hn) as (i & Hc & Ei). apply Cell in Hc. cbn [Tabs.cell_val] in Hc. rewrite Ei in Hc. exact (LB _ _ _ _ _ Stb eq_refl eq_refl Hc).
    + intros n Hn. destruct (cl_kid n Hn) as ((i & Hi & Ni) & c & Ic & Hc). apply Cell in Hi, Hc. cbn [Tabs.cell_val] in Hi, Hc. split.
      * eexists. split; [ exact (LB _ _ _ _ _ Stb eq_refl eq_refl Hi) | exact Ni ].
      * destruct Hc as (v & Lv & (bsc & Sb & ->)). exists c, bsc. exact (conj Ic (conj Sb (LB _ _ _ _ _ Stb eq_refl eq_refl Lv))).
Qed.

(* what is read in the pool may be stored: it is a value the old memory held *)
Lemma nia_ang : forall m a ch b z q v a1, J_ m -> NIA m a -> 0 <= q <= 4294967295 -> Mem.load Mint32 a pool q = Some v -> Mem.store ch a b z v = Some a1 -> NIA m a1.
Proof using All.
  intros m a ch b z q v a1 J N Rq Lv S P H1 H2 H3. destruct (N P H1 H2 H3) as (C & Q). split.
  - refine (SpawnNv.CV_store _ _ _ _ _ _ _ _ S (or_intror _) C). destruct ch; try exact I; destruct v as [ | | | | | b1 o1 ]; try exact I; cbn [BhvStep.cvok BhvStep.pvok];
      (destruct H3 as (R7 & Cu); destruct (Cu bco Hco) as (_ & Pc); destruct J as ((_ & Lc & _) & _);
       pose proof (Pc _ Lc _ _ eq_refl) as Pp; refine (proj2 (SpawnNv.NI_R7 P m a (conj C Q) R7) _ (Ptrofs.repr q) _ _ Pp _); cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by exact Rq; exact Lv).
  - intros b0 o0 k p Hb. rewrite <- (Q b0 o0 k p Hb). split; [ apply (Mem.perm_store_2 _ _ _ _ _ _ S) | apply (Mem.perm_store_1 _ _ _ _ _ _ S) ].
Qed.

(* the box's own oBhvParams *)
Lemma own_put : forall m v m1, J_ m -> BoxKeep.act5 pool m oo -> np v -> Mem.store Mint32 m pool (oo + 392) v = Some m1 -> J_ m1 /\ Kb m m1.
Proof using All.
  intros m v m1 (J & st & Is & V) Ac Nv S. pose proof J as (_ & C & _). pose proof (BoxRows.sy_v lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 m _ _ J Hp) as Vp.
  assert (F : SurfXf.fr (BoxUpd.Rg pool oo (fun d => 392 <= d < 396)) m m1) by (eapply SurfXf.fr_store; [ exact S | cbn [size_chunk]; unfold BoxUpd.Rg; intros; split; [ reflexivity | lia ] ]).
  assert (K : forall ch d, d + size_chunk ch <= 392 -> Mem.load ch m1 pool (oo + d) = Mem.load ch m pool (oo + d)) by (intros ch d D; apply (Mem.load_store_other _ _ _ _ _ _ S); right; left; lia).
  assert (C1 : cur m1) by exact (BoxUpd.cur_fr pool bco oo (ne _ _ _ _ Hco Hp eq_refl) _ _ _ F C).
  destruct (BoxRows.b_I B) as (s0 & Es0 & Is0). rewrite Es0 in Is0. split; [ split | split ].
  - refine (BoxOwn.own_w lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 Hco Hcc Hk0 (BoxRows.b_r B) (BoxRows.b_i B) Is0 E0 m m1 J _ _ C1 _ _).
    + refine (SurfXf.fr_impl _ _ _ _ _ F). intros b q _ (E & D). split; [ exact E | unfold BoxHole.Hole; lia ].
    + apply (BhvStep.nvB_store_c _ _ _ _ _ _ _ S). destruct v; try exact I. destruct (Nv _ _ eq_refl).
    + destruct Ac as (a & La & Ra). exists a. split; [ rewrite K by (cbn [size_chunk]; lia); exact La | exact Ra ].
    + split; left; apply K; cbn [size_chunk]; unfold O_INTERACT_TYPE, OW.O_OFLAGS, WMotRWorld.RAW_OFF; lia.
  - exists st. split; [ exact Is | ]. apply (BoxRows.vmc_fr lp bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B _ _ _ _ Vp F); [ intros; lia | exact Is | exact V ].
  - intros _. exact C1.
  - intros ch d w Hd Lw. rewrite K by lia. exact Lw.
Qed.

Lemma ce_ba : forall id co, (prog_comp_env BA.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof using H12. exact (ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12)). Qed.
Lemma f_id : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._id 0 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_mdl : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._model 3 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_beh : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._behavior 4 = true. Proof using. vm_compute. reflexivity. Qed.
Lemma f_par : fo1 (prog_comp_env BA.prog) BA._ExclamationBoxContents BA._bhvParams1stByte 2 = true. Proof using. vm_compute. reflexivity. Qed.
Notation cty := (Tstruct BA._ExclamationBoxContents noattr).
Lemma wp_inc : forall x b n (Q : post) L m, 0 <= n <= 7 -> fnd L x = Some (Vptr b (Ptrofs.repr (8 * n))) -> Q Out_normal (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L) m ->
  wp G empty_env (Sset x (Ebinop Oadd (Etempvar x (tptr cty)) (Econst_int (Int.repr 1) tint) (tptr cty))) Q L m.
Proof using H12.
  intros x b n Q L m Hn F H le t le' m' out Ag X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (v = Vptr b (Ptrofs.repr (8 * (n + 1)))); [ | subst v; exists (up x (Vptr b (Ptrofs.repr (8 * (n + 1)))) L); exact (conj (agree_up _ _ _ _ Ag) H) ]; inv E end;
    [ | match goal with E : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv E end ].
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv E1 end ] end.
  match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv E1 end ] end.
  pose proof (Ag _ _ F) as F'. match goal with E1 : le ! x = Some ?w |- _ => rewrite F' in E1; injection E1 as <- end.
  match goal with U3 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [sem_binary_operation typeof] in U3; unfold sem_add, classify_add in U3; cbn [typeconv remove_attributes change_attributes tptr tint] in U3;
    unfold sem_add_ptr_int in U3; apply (f_equal (fun o => match o with Some x => x | None => Vundef end)) in U3; cbv beta iota in U3; rewrite <- U3 end.
  rewrite (sizeof_stable (prog_comp_env BA.prog) G ce_ba cty) by (vm_compute; reflexivity).
  change (sizeof (prog_comp_env BA.prog) cty) with 8. change (ptrofs_of_int Signed (Int.repr 1)) with (Ptrofs.repr 1). rewrite ptrofs_mul_repr, ptrofs_add_repr. f_equal. f_equal. lia.
Qed.
Lemma tb_at : forall n d, 0 <= n <= 7 -> 0 <= d < 8 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * n)) (Ptrofs.repr d)) = 8 * n + d.
Proof using. intros n d Hn Hd. rewrite ptrofs_add_repr. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.

Theorem con_ok : forall m tb N y t m' vr, J_ m -> BoxKeep.act5 pool m oo -> Yh m y -> Genv.find_symbol G BA._sExclamationBoxContents = Some tb -> N = 0 \/ N = 7 ->
  eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_spawn_contents) [Vptr tb Ptrofs.zero; Vint (Int.repr N)] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m tb N y t m' vr J Ac HY Stb HN H. destruct (facts m J) as (_ & _ & Tb). destruct (Tb tb Stb) as (Tid & Tkid). clear Tb.
  destruct (Tkid N HN) as ((im & Lim & _) & c & bsc & Ic & Sbc & Lb).
  pose proof (LidReal.Hcs lp H12) as Hcenv. assert (Sco : Genv.find_symbol G BA._gCurrentObject = Some bco) by exact Hco.
  pose proof (LidReal.is_fn_of lp OH.prog OH._spawn_object OH.f_spawn_object (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as Fso.
  assert (Lc : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (proj1 (proj2 (proj1 J))).
  fstart BA.f_exclamation_box_spawn_contents. stp. stp.
  apply wp_loop with (I := fun L mx => mx = m /\ exists n, 0 <= n <= N /\ lsub [(BA._contents, Vptr tb (Ptrofs.repr (8 * n))); (BA._targetContentsID, Vint (Int.repr N))] L).
  { split; [ reflexivity | exists 0; split; [ lia | known ] ]. }
  intros L mx (-> & n & Hn & Hs). lkn. idtac.
Qed.
End D.
End S.
