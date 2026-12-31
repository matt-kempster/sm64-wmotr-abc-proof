(* LidLoop.v -- for LidRow.nat_row at bhv_cannon_closed_init and bhv_cannon_closed_loop: a call after which the lid stays       *)
(* (LidStep.Ro: its own cells and the sound's) keeps LidTurn.JT.                                                                   *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script obj_behaviors.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs Require WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf.
From SM64.Proofs.WMotRRequiresA Require TurnRow ObjWorld ObjInv ObjRows ObjStep ObjLoop BhvStep ClearKeep StepFree CouPerm HoldTer.
From SM64.Proofs.WMotRRequiresA Require SndXc LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidTurn GhostSwap LidNat LidHole.
From SM64.Proofs.WMotRRequiresA Require CollWalk ObjRing NativeVals NvTab RedRoom FpuFloor.
Local Open Scope Z_scope.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module GS := GhostSwap.

(* ---- a footprint of the native is a footprint between the ghosts ---- *)
Section SW.
Variables (pool bcc : block) (oo : Z).
Hypothesis Ncp : bcc <> pool.
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation swap := (GS.swap pool bcc oo).
Theorem sw_fr : forall F P g m m1, Mem.unchanged_on Pfr g m -> BhvStep.nvB P g m -> Mem.unchanged_on (GS.cur pool bcc oo) m m1 -> BhvStep.pback m m1 ->
  Mem.valid_block g pool -> Mem.valid_block g bcc -> fr F m m1 -> fr F g (swap g m1) /\ BhvStep.pback g (swap g m1).
Proof using Ncp.
  intros F P g m m1 U N Uc B V1 V2 (L1 & UF). destruct (GS.swap_ok pool bcc oo Ncp P g m m1 U N Uc B V1 V2) as (_ & _ & U2 & Nx).
  pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L.
  assert (Pb : BhvStep.pback g (swap g m1)).
  { intros b z k p V. rewrite GS.sw_perm, (B b z k p (Plt_Ple_trans _ _ _ V L)). exact (proj1 N b z k p V). }
  split; [ | exact Pb ]. split; [ rewrite Nx; exact (Ple_trans _ _ _ L L1) | ]. constructor.
  - rewrite Nx. exact (Ple_trans _ _ _ L L1).
  - intros b z k p _ V. symmetry. exact (Pb b z k p V).
  - intros b z (V & NF) R. destruct (GS.cur_dec pool bcc oo Ncp b z) as [K | K]; [ exact (Mem.unchanged_on_contents _ _ _ U2 b z K R) | ].
    rewrite (GS.sw_get pool bcc oo Ncp). destruct (GS.cur_dec pool bcc oo Ncp b z) as [K' | _]; [ destruct (K K') | ].
    pose proof (proj2 (GS.pfr_cur pool bcc oo Ncp b z) K) as Q.
    rewrite (Mem.unchanged_on_contents _ _ _ UF b z (conj (Plt_Ple_trans _ _ _ V L) NF) (proj1 (Mem.unchanged_on_perm _ _ _ U b z Cur Readable Q V) R)).
    exact (Mem.unchanged_on_contents _ _ _ U b z Q R).
Qed.
Theorem sw_nv : forall Q P g m m1, Mem.unchanged_on Pfr g m -> BhvStep.nvB P g m -> BhvStep.pback m m1 -> BhvStep.nvC Q m m1 -> BhvStep.nvC Q g (swap g m1).
Proof using Ncp.
  intros Q P g m m1 U (B0 & _) B N b z V R D. change (Mem.perm m1 b z Cur Readable) in R. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L.
  rewrite (GS.sw_get pool bcc oo Ncp) in D |- *. destruct (GS.cur_dec pool bcc oo Ncp b z) as [K | K]; [ destruct (D eq_refl) | ].
  pose proof (proj2 (GS.pfr_cur pool bcc oo Ncp b z) K) as Q1. pose proof (proj1 (B b z Cur Readable (Plt_Ple_trans _ _ _ V L)) R) as Rm. pose proof (proj1 (B0 b z Cur Readable V) Rm) as Rg.
  pose proof (Mem.unchanged_on_contents _ _ _ U b z Q1 Rg) as E. rewrite <- E in D.
  exact (N b z (Plt_Ple_trans _ _ _ V L) R D).
Qed.
End SW.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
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
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis scrS : forall b, BhvStep.scr_b lp b -> SafeB b.
Hypothesis gsvS : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 XK).
Notation RO := (LidStep.Ro pool oo (LidReal.Qs lp)).
Definition posk (m m1 : mem) : Prop := forall d, d = 160 \/ d = 164 \/ d = 168 -> Mem.load Mfloat32 m1 pool (oo + d) = Mem.load Mfloat32 m pool (oo + d).

Lemma st_small : (v_i st0 < 4096)%nat.
Proof using All.
  destruct Is0 as (s & <- & I). assert (A : forallb (fun st => Nat.ltb (v_i st) 4096) vm_tab = true) by (vm_compute; reflexivity).
  exact (proj1 (Nat.ltb_lt _ _) (proj1 (forallb_forall _ _) A s I)).
Qed.
Lemma x_ring : forall g la' rs, XK g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs -> In k0 (concat rs).
Proof using Hp Hl Hk0.
  intros g la' rs1 ((HX & _) & _) S' R'. rewrite Hl in S'. injection S' as <-.
  destruct (TurnRow.of_inr lp bm pool la Hp Hl _ g _ _ TurnRow.ter_lt HX) as (L & rs2 & j & R2 & HL & IL & _ & Ij & Ev'). rewrite R' in R2. injection R2 as <-.
  pose proof (TurnRow.slot_rng pool la g rs1 L j R' HL Ij) as Hj. pose proof (CollWalk.slot_inj pool k0 j Hk0 Hj Ev') as <-.
  exact (ObjRing.nth_in_concat _ _ _ Ij).
Qed.
(* a native of NativeVals' table: permissions kept, and only pointers into every closed set stored *)
Theorem nat_nv : forall m fid bfn fd t m1 vr, JT m -> RedRoom.vt_has fid = true -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd nil t m1 vr -> BhvStep.nvB (NvTab.PVr lp m) m m1.
Proof using All.
  intros m fid bfn fd t m1 vr (L & C & g & HG & U & N) Hn Hs Hff Hev.
  set (sg := {| v_s := behavior_data._bhvSparkle; v_i := v_i st0; v_k := nil |}).
  assert (Gn : existsb (Pos.eqb (v_s sg)) BhvStep.sp_scripts = false) by (vm_compute; reflexivity).
  assert (HI : ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc st0 (Mem.nextblock g) XK sg m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ | split ] ] ].
    - intros (E & _). vm_compute in E. discriminate E.
    - intros _. split; [ exact (fun H => H) | intros A B; exfalso; exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ A B)) ].
    - exists g. split; [ left; split; [ intros E; rewrite E0 in E; discriminate E | exact HG ] | exact (conj (Ple_refl _) (conj U N)) ]. }
  destruct (RedRoom.vt_in fid Hn) as (r & Hin).
  apply (NvTab.nvB_all lp m m1 SafeB (proj1 (NativeVals.inv_lc lp bm bc oc0 SafeB scrS gsvS bco pool oo bcc st0 _ XK Hco Hp Hcc m sg HI Gn))).
  intros S HS. exact (NativeVals.tab_vals lp H12 Hsq bm bc oc0 SafeB scrS gsvS bco pool oo bcc st0 _ XK Hco Hp Hcc m sg fid r bfn fd t m1 vr HI Gn S HS Hin Hs Hff Hev).
Qed.
Lemma init_vt : RedRoom.vt_has obj_behaviors._bhv_cannon_closed_init = true. Proof. vm_compute. reflexivity. Qed.
Lemma loop_vt : RedRoom.vt_has obj_behaviors._bhv_cannon_closed_loop = true. Proof. vm_compute. reflexivity. Qed.
Definition act6 (m : mem) : Prop := exists a, Mem.load Mint32 m pool (oo + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 6.
(* The ghost's cursor is st0: at word 0 the row slot_tab asks lid_pos of it, so there the place must be kept (LidHold.lid_ok: a lid that stays from word 0 is locked). *)
Theorem own_pc : forall g h, A g -> BhvStep.Vo lp pool oo g st0 -> XK g -> fr RO g h -> BhvStep.pback g h ->
  BhvStep.nvC (NvTab.PVr lp g) g h -> act6 h -> ((v_i st0 <= 4)%nat -> posk g h) -> A h.
Proof using All.
  intros g h Pg Vg Xg F B N Ac PK.
  refine (LidHole.lid_own lp H12 bm bc oc0 SafeB Hbm Hbc scrS gsvS pool bcc k0 st0 Hp Hcc Hk0 E0 st_small RO _ g h Pg Vg _ F B N Ac PK).
  - intros b z [[Q | [Q | [Q | Q]]] | (id & I & S)]; unfold SurfXf.rng in *; [ left; unfold LidHole.Hole; lia .. | right ].
    split; [ | exists id; split; [ | exact S ] ].
    + intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp S) as E. destruct I as [I | [I | []]]; rewrite <- I in E; vm_compute in E; discriminate E.
    + destruct I as [<- | [<- | []]]; cbn; auto.
  - intros la' rs1 S R. exact (x_ring g la' rs1 Xg S R).
Qed.

Lemma ro_pool : forall z, RO pool z -> oo + 160 <= z < oo + 416.
Proof using All.
  intros z [Q | Q]; [ unfold LidStep.Rl, SurfXf.rng in Q; lia | destruct (LidView.pool_ps lp pool Hp Q) ].
Qed.
(* a global other than the sound's *)
Lemma ro_sym : forall id b z, Genv.find_symbol G id = Some b -> b <> pool -> existsb (Pos.eqb id) SndXc.ps_globals = false -> ~ RO b z.
Proof using All.
  intros id b z Sy N E [Q | (g & I & Sg)]; [ unfold LidStep.Rl, SurfXf.rng in Q; tauto | ].
  pose proof (Genv.genv_vars_inj G _ _ Sy Sg) as ->. assert (E1 : existsb (Pos.eqb g) SndXc.ps_globals = true) by (apply existsb_exists; exists g; exact (conj I (Pos.eqb_refl g))). rewrite E1 in E. discriminate E.
Qed.
Lemma ro_cur : forall m m1, fr RO m m1 -> Mem.valid_block m pool -> Mem.valid_block m bcc -> Mem.unchanged_on (GS.cur pool bcc oo) m m1.
Proof using All.
  intros m m1 (L & U) V1 V2. apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z K V. split; [ exact V | ].
  destruct K as [-> | (-> & K)]; [ apply (ro_sym _ bcc z Hcc); [ exact (LidNat.ncp lp pool bcc Hp Hcc) | reflexivity ] | ].
  intros Q. apply ro_pool in Q. unfold OW.O_CMD in K. lia.
Qed.
Theorem stay : forall m m1, JT m -> fr RO m m1 -> BhvStep.pback m m1 -> BhvStep.cur bco pool oo m1 -> BhvStep.nvC (NvTab.PVr lp m) m m1 -> act6 m1 ->
  ((v_i st0 <= 4)%nat -> posk m m1) -> JT m1 /\ (OW.lid_home m pool oo -> OW.lid_home m1 pool oo).
Proof using All.
  intros m m1 J F B C N Ac PK. pose proof J as (L0 & _ & g0 & (Pg0 & _ & _) & U0 & _).
  assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b)
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g0 id b Pg0 S) (Mem.unchanged_on_nextblock _ _ _ U0))).
  pose proof (LidNat.ncp lp pool bcc Hp Hcc) as Ncp.
  assert (Uc : Mem.unchanged_on (GS.cur pool bcc oo) m m1) by exact (ro_cur m m1 F (VS _ _ Hp) (VS _ _ Hcc)).
  split.
  - refine (LidNat.jt_nat lp bm bc oc0 SafeB bco pool bcc Hp Hcc k0 m0 st0 XK Hst m m1 J Uc B C _).
    intros g (Pg & Vg & Xg) U NV U2 U1.
    assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
    destruct (sw_fr pool bcc oo Ncp RO _ g m m1 U NV Uc B (Vs _ _ Hp) (Vs _ _ Hcc) F) as (F1 & B1).
    assert (N' : BhvStep.nvC (NvTab.PVr lp g) m m1).
    { apply (NvTab.nvB_mono _ _ m m1) with (2 := conj B N). intros b H S HS. exact (H S (NvTab.lc_step lp g m S (Mem.unchanged_on_nextblock _ _ _ U) NV HS)). }
    assert (P1 : A (GS.swap pool bcc oo g m1)).
    { apply (own_pc g _ Pg Vg Xg F1 B1 (sw_nv pool bcc oo Ncp _ _ g m m1 U NV B N')).
      { destruct Ac as (a & La & Ra). exists a. split; [ | exact Ra ]. rewrite <- La. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (Plt_Ple_trans _ _ _ (Vs _ _ Hp) (proj1 F1))).
        intros i D. apply (GS.pfr_cur pool bcc oo Ncp). intros [E | (_ & D1)]; [ exact (Ncp (eq_sym E)) | unfold OW.O_CMD, OW.O_ACTION, WMotRWorld.RAW_OFF in *; cbn [size_chunk] in D; lia ]. }
      intros I d Hd.
      assert (Q : forall z', oo + 160 <= z' < oo + 172 -> BhvStep.Pfr pool oo bcc pool z') by (intros z' D; apply (GS.pfr_cur pool bcc oo Ncp); intros [E | (_ & D1)]; [ exact (Ncp (eq_sym E)) | unfold OW.O_CMD in D1; lia ]).
      rewrite <- (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (Plt_Ple_trans _ _ _ (Vs _ _ Hp) (proj1 F1))) by (cbn [size_chunk]; intros i D; apply Q; lia).
      rewrite (PK I d Hd). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vs _ _ Hp)). cbn [size_chunk]. intros i D. apply Q. lia. }
    split; [ exact P1 | ].
    assert (KP : forall z, (forall i, z <= i < z + 4 -> ~ oo + 160 <= i < oo + 416) -> Mem.load Mint32 (GS.swap pool bcc oo g m1) pool z = Mem.load Mint32 g pool z).
    { intros z D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) (Vs _ _ Hp)). intros i Hi. split; [ exact (Vs _ _ Hp) | intros Q; exact (D i Hi (ro_pool i Q)) ]. }
    assert (KS : forall id b z, Genv.find_symbol G id = Some b -> b <> pool -> existsb (Pos.eqb id) SndXc.ps_globals = false -> Mem.load Mint32 (GS.swap pool bcc oo g m1) b z = Mem.load Mint32 g b z).
    { intros id b z S N1 E. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) (Vs _ _ S)). intros i _. split; [ exact (Vs _ _ S) | exact (ro_sym id b i S N1 E) ]. }
    refine (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xt_st lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool _ k0 g _ Hp Pg P1 _ _ _ _ Xg).
    + intros la' Sl. rewrite Hl in Sl. injection Sl as <-. destruct (TurnRow.ow_ring lp bm pool la Hp Hl g (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB g Pg))) as (rs & R). rewrite R.
      destruct Xg as ((_ & (_ & Y)) & _). destruct (proj1 (Y pool la rs0 rs Hp Hl Hr0 R) 9%nat ltac:(cbn; auto)) as (ext & E9 & _).
      assert (Nl : la <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Hl) as Q; vm_compute in Q; discriminate Q).
      refine (LidView.rings_fr lp pool la Hp Hl RO g _ rs k0 _ F1 _ _ R).
      * rewrite E9. apply in_or_app. left. exact Hi0.
      * intros j i Hj Hi Q. apply ro_pool in Q. unfold ObjWorld.NSLOT, ObjWorld.OSZ in *. lia.
      * intros i. exact (ro_sym _ la i Hl Nl eq_refl).
    + intros j. unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply KP. intros i Hi. unfold OW.OSZ, OW.O_CMD in *. lia.
    + apply ObjStep.tsa_ld. intros b S. apply (KS _ _ _ S); [ | reflexivity ]. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp S) as Q. vm_compute in Q. discriminate Q.
    + apply (StepFree.sfr_ld lp bm g _ (proj1 (proj2 Pg))). intros b z V K. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) V). intros i _. split; [ exact V | ].
      intros [Q | (id & I & S)].
      * apply (StepFree.kb_ne G _ pool Hp eq_refl b K). unfold LidStep.Rl, SurfXf.rng in Q. tauto.
      * apply (StepFree.kb_ne G id b S) with (x := b); [ | exact K | reflexivity ]. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
  - intros (x & y & z & I & H). exists x, y, z. split; [ exact I | ].
    destruct H as (H1 & H2 & H3). split; [ | split ]; match goal with |- Mem.load ?ch m1 pool ?a = Some ?w => refine (Mem.load_unchanged_on _ m m1 ch pool a w (proj2 F) _ ltac:(assumption)) end;
      intros i Hi; (split; [ exact (VS _ _ Hp) | ]); (intros [Q | Q]; [ unfold LidStep.Rl, SurfXf.rng, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, WMotRWorld.RAW_OFF in *; cbn [size_chunk] in Hi; lia | exact (LidView.pool_ps lp pool Hp Q) ]).
Qed.
End S.
