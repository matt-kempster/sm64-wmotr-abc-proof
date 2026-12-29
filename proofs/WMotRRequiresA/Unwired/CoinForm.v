(* CoinForm.v -- bhvCoinFormationSpawn@4 (bhv_coin_formation_spawn_loop): native_res_on.  RR m: m is reached from a ghost state by
   CoinInit.St, i.e. by changes of the coin's own free cells; the store to the parent's word 27 is moved in front of them (st_par) *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script object_helpers behavior_data behavior_actions obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require FpuFloor SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals NativeBulk NativeSpawn ObjAlloc ObjLoop
  ObjInv ObjRows ObjCensus StepFree NativeSweep TurnTab LidReal SpawnNv SpawnRow PreKeep PostKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require StarKeep FreeHole CoinStep CoinMid CoinInit CoinYellow CoinRun TrigNat.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module BA := SM64.Generated.behavior_actions.
Module SK := StarKeep.
Module FR := FreeHole.
Module CS := CoinStep.
Module CI := CoinInit.
Module NS := NativeSpawn.
Lemma dm_frm : (prog_defmap BA.prog) ! BA._bhv_coin_formation_spawn_loop = Some (Gfun (Internal BA.f_bhv_coin_formation_spawn_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_spk : (prog_defmap BA.prog) ! BA._bhv_coin_sparkles_init = Some (Gfun (Internal BA.f_bhv_coin_sparkles_init)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_bsl : (prog_defmap OH.prog) ! OH._bit_shift_left = Some (Gfun (Internal OH.f_bit_shift_left)).
Proof. vm_compute. reflexivity. Qed.
Lemma bsl_same : forall lp, linked12 lp -> forall va m v m', calls (lp_ge lp) BA._bit_shift_left va m v m' -> m' = m.
Proof.
  intros lp H12 va m v m' (b & fd & t & S & F & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_bsl _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (TrigNat.quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.
Lemma cf_free : FR.free_s OW.COINFS = true. Proof. vm_compute. reflexivity. Qed.
Lemma cf_plain : SK.plain OW.COINFS = true. Proof. vm_compute. reflexivity. Qed.
Lemma cf_n12 : existsb (Pos.eqb OW.COINFS) ObjCensus.live12 = false. Proof. vm_compute. reflexivity. Qed.
Lemma cf_gen : existsb (Pos.eqb OW.COINFS) BhvStep.sp_scripts = false. Proof. vm_compute. reflexivity. Qed.

(* ---- a store to word 27 of any slot moves in front of the coin's own changes ---- *)
Lemma st_par : forall lp pool k m ty mx j i c my S1, CI.St lp pool k m ty mx -> NvTab.LC lp m S1 -> Mem.valid_block m pool ->
  Mem.load Mint32 m pool (j * OW.OSZ + 244) = Some (Vint c) -> Mem.store Mint32 mx pool (j * OW.OSZ + 244) (Vint i) = Some my ->
  exists m3, Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint i) = Some m3 /\ CI.St lp pool k m3 ty my.
Proof.
  intros lp pool k m ty mx j i c my S1 H LC1 Vp Lc S. pose proof (CI.s_nv _ _ _ _ _ _ H S1 LC1) as (_ & Pk).
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ S) as (PA & AA).
  assert (HO : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 244 \/ 248 <= d ->
    k * OW.OSZ + d + size_chunk ch <= j * OW.OSZ + 244 \/ j * OW.OSZ + 244 + 4 <= k * OW.OSZ + d).
  { intros ch d A B C. unfold OW.OSZ. pose proof (size_chunk_pos ch). destruct (Z.lt_trichotomy k j) as [L | [L | L]]; lia. }
  set (z := j * OW.OSZ + 244) in *.
  destruct (Mem.valid_access_store m Mint32 pool z (Vint i)) as (m3 & S3).
  { split; [ intros o Ho; apply (Pk pool o Cur Writable Vp); exact (PA o Ho) | exact AA ]. }
  exists m3. split; [ exact S3 | ].
  assert (NB3 : Mem.nextblock m3 = Mem.nextblock m) by exact (Mem.nextblock_store _ _ _ _ _ _ S3).
  assert (NBy : Mem.nextblock my = Mem.nextblock mx) by exact (Mem.nextblock_store _ _ _ _ _ _ S).
  assert (CT : forall b o, (ZMap.get o ((Mem.mem_contents my) !! b) = ZMap.get o ((Mem.mem_contents m3) !! b)
              \/ (ZMap.get o ((Mem.mem_contents my) !! b) = ZMap.get o ((Mem.mem_contents mx) !! b)
                  /\ ZMap.get o ((Mem.mem_contents m3) !! b) = ZMap.get o ((Mem.mem_contents m) !! b)))).
  { intros b o. destruct (CS.st_dec b pool o z 4) as [(-> & R) | N].
    - left. exact (CS.st_in _ _ _ _ _ _ _ _ o S S3 R).
    - right. split; [ exact (CS.st_get _ _ _ _ _ _ b o S N) | exact (CS.st_get _ _ _ _ _ _ b o S3 N) ]. }
  constructor.
  - pose proof (CI.s_ka _ _ _ _ _ _ H) as U. constructor.
    + rewrite NB3, NBy. exact (Mem.unchanged_on_nextblock _ _ _ U).
    + intros b o kd p Pb Vb. unfold Mem.valid_block in Vb. rewrite NB3 in Vb. rewrite (CS.st_perm _ _ _ _ _ _ S3 b o kd p), (CS.st_perm _ _ _ _ _ _ S b o kd p).
      exact (Mem.unchanged_on_perm _ _ _ U b o kd p Pb Vb).
    + intros b o Pb Pe. apply (proj1 (CS.st_perm _ _ _ _ _ _ S3 b o Cur Readable)) in Pe.
      destruct (CT b o) as [E | (E1 & E2)]; [ exact E | rewrite E1, E2; exact (Mem.unchanged_on_contents _ _ _ U b o Pb Pe) ].
  - intros S0 (A1 & A2 & A3 & A4).
    assert (LC0 : NvTab.LC lp m S0).
    { split; [ exact A1 | split; [ exact A2 | split; [ intros b Hb; rewrite <- NB3; exact (A3 b Hb) | ] ] ].
      intros b o b' o' Hb L. apply (A4 b o b' o' Hb). cbn [Mem.loadv] in *. rewrite <- L.
      destruct (peq b pool) as [-> | Nb]; [ | exact (Mem.load_store_other _ _ _ _ _ _ S3 _ _ _ (or_introl Nb)) ].
      apply (Mem.load_store_other _ _ _ _ _ _ S3). right.
      pose proof (proj2 (Mem.load_valid_access _ _ _ _ _ L)) as AL. change (align_chunk Mptr) with 4 in AL. change (align_chunk Mint32) with 4 in AA.
      change (size_chunk Mptr) with 4. cbn [size_chunk].
      destruct (zeq (Ptrofs.unsigned o) z) as [E | N]; [ exfalso; rewrite E in L; change Mptr with Mint32 in L; rewrite Lc in L; discriminate L | ].
      destruct AL as (x & Ex). destruct AA as (y & Ey). lia. }
    destruct (CI.s_nv _ _ _ _ _ _ H S0 LC0) as ((L & C) & P). split; [ split | ].
    + rewrite NB3, NBy. exact L.
    + intros b o Vb Pe Ne. rewrite NB3 in Vb. apply (proj1 (CS.st_perm _ _ _ _ _ _ S b o Cur Readable)) in Pe.
      destruct (CT b o) as [E | (E1 & E2)]; [ destruct (Ne E) | rewrite E1, E2 in Ne; rewrite E1; exact (C b o Vb Pe Ne) ].
    + intros b o kd p Vb. rewrite NB3 in Vb. rewrite (CS.st_perm _ _ _ _ _ _ S3 b o kd p), (CS.st_perm _ _ _ _ _ _ S b o kd p). exact (P b o kd p Vb).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (CI.s_ty _ _ _ _ _ _ H) | right; exact (HO Mint32 304 ltac:(lia) ltac:(cbn; lia) ltac:(lia)) ].
  - assert (E1 : Mem.load Mint32 my pool (k * OW.OSZ + 524) = Mem.load Mint32 mx pool (k * OW.OSZ + 524))
      by (apply (Mem.load_store_other _ _ _ _ _ _ S); right; exact (HO Mint32 524 ltac:(lia) ltac:(cbn; lia) ltac:(lia))).
    assert (E2 : Mem.load Mint32 m3 pool (k * OW.OSZ + 524) = Mem.load Mint32 m pool (k * OW.OSZ + 524))
      by (apply (Mem.load_store_other _ _ _ _ _ _ S3); right; exact (HO Mint32 524 ltac:(lia) ltac:(cbn; lia) ltac:(lia))).
    rewrite E1, E2. destruct (CI.s_bh _ _ _ _ _ _ H) as [E | (b0 & S0 & L0)]; [ left; exact E | right; exists b0; split; [ exact S0 | unfold OW.O_BHV in *; rewrite E1; exact L0 ] ].
Qed.

Section COIN.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).

  Hypothesis HXs : SpawnRow.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  (* F-b: the parent of a listed formation coin is not Mario's slot *)
  Hypothesis HPM : forall g la rs i j, Pobjc g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In i (concat rs) ->
    OW.runs G pool g i OW.COINFS = true -> 0 <= j < OW.NSLOT -> Mem.load Mint32 g pool (i * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs G pool g j OW.MARIOS = false.

  Section CORE.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis Es : v_s st = OW.COINFS.
  Hypothesis E0 : v_s st0 = OW.COINFS.
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Variable bh : block.
  Hypothesis Sbh : Genv.find_symbol G BA._sYellowCoinHitbox = Some bh.
  Definition HB (m : mem) (d0 h0 l0 : int) : Prop := Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 16)) /\ Mem.load Mint8signed m bh 5 = Some (Vint d0)
    /\ Mem.load Mint8signed m bh 6 = Some (Vint h0) /\ Mem.load Mint8signed m bh 7 = Some (Vint l0).
  Definition BF (m : mem) (ty : int) : Prop := Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)) /\ Mem.valid_block m pool
    /\ (forall S, NvTab.LC lp m S -> NvTab.RC3 lp S m) /\ (exists d0 h0 l0, HB m d0 h0 l0) /\ Mem.load Mint32 m pool (oc + 304) = Some (Vint ty) /\ NvTab.LC lp m SafeB.
  Lemma npg : go <> pool. Proof using Hgo Hp. exact (not_eq_sym (SK.Npg lp go pool Hgo Hp)). Qed.
  Lemma bf : forall g m, JSg g m -> exists ty, BF m ty.
  Proof using All.
    intros g m HJ. pose proof HJ as (Hnb & Hc & HV & HG & Hgr).
    assert (Fs : FR.free_s (v_s st0) = true) by (rewrite E0; exact cf_free).
    assert (P0 : SK.plain (v_s st0) = true) by (rewrite E0; exact cf_plain).
    assert (Pl : SK.plain (v_s st) = true) by (rewrite Es; exact cf_plain).
    destruct (CoinYellow.coin_cells lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt Hsq Fs g m HG Hgr)
      as (Vp & (ty & Lt) & bh' & d0 & h0 & l0 & Sb & Lb).
    rewrite Sbh in Sb. injection Sb as <-.
    destruct (NativeVals.inv_lc lp bm bc0 oc0 SafeB HSafeB_scr HSafeB_gsv go pool oc bcc st0 nb0 X Hgo Hp Hbcc m st
      (TrigNat.jsg_inv lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m g P0 Pl HJ) ltac:(rewrite Es; exact cf_gen)) as (LCS & HRC).
    exists ty. split; [ exact Hc | split; [ exact (BhvStep.valid_of_load _ _ _ _ _ (proj1 (proj2 HV))) | split; [ exact HRC | split; [ exists d0, h0, l0; exact Lb | exact (conj Lt LCS) ] ] ] ].
  Qed.
  Definition RR (mx : mem) : Prop := exists g m0 ty, JSg g m0 /\ BF m0 ty /\ CI.St lp pool k m0 ty mx.
  Definition RS (mx : mem) : Prop := exists g m0 ty, JSg g m0 /\ BF m0 ty /\ CI.St lp pool k m0 ty mx
    /\ forall j, Mem.load Mint32 mx pool (j * OW.OSZ + 244) = Mem.load Mint32 m0 pool (j * OW.OSZ + 244).
  Lemma rs_rr : forall m, RS m -> RR m. Proof using Type. intros m (g & m0 & ty & A & B & C & _). exists g, m0, ty. exact (conj A (conj B C)). Qed.
  Lemma rs_0 : forall g m, JSg g m -> RS m.
  Proof using All.
    intros g m HJ. destruct (bf g m HJ) as (ty & B). exists g, m, ty. split; [ exact HJ | split; [ exact B | split; [ | reflexivity ] ] ].
    apply CI.st0. exact (proj1 (proj2 (proj2 (proj2 (proj2 B))))).
  Qed.
  Lemma rr_cur : forall mx, RR mx -> Mem.load Mint32 mx go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Proof using All.
    intros mx (g & m0 & ty & _ & (B1 & B2 & B3 & (d0 & h0 & l0 & B4) & B5 & B6) & H). pose proof npg as N. eapply CI.st_cur; eassumption.
  Qed.
  Ltac rc := let g := fresh "g" in let m0 := fresh "m0" in let ty := fresh "ty" in
    intros mx v m' (g & m0 & ty & HJ & HB' & H) C; pose proof HB' as (B1 & B2 & B3 & (d0 & h0 & l0 & B4) & B5 & B6); pose proof npg as N;
    exists g, m0, ty; split; [ exact HJ | split; [ exact HB' | ] ].
  Lemma r_room : forall mx v m', RR mx -> calls G OH._bhv_init_room [] mx v m' -> RR m'.
  Proof using All. rc. eapply CI.room_call; eassumption. Qed.
  Lemma r_flh : forall mx v m', RR mx -> calls G OH._cur_obj_update_floor_height [] mx v m' -> RR m'.
  Proof using All. rc. eapply CI.flh_call; eassumption. Qed.
  Lemma r_model : forall i mx v m', RR mx -> calls G OH._cur_obj_set_model [Vint i] mx v m' -> RR m'.
  Proof using All. intros i. rc. eapply CI.model_call; eassumption. Qed.
  Lemma r_mark : forall mx v m', RR mx -> calls G OH._obj_mark_for_deletion [Vptr pool (Ptrofs.repr oc)] mx v m' -> RR m'.
  Proof using All. rc. eapply CI.mark_call; eassumption. Qed.
  Lemma r_hit : forall mx v m', RR mx -> calls G OH._obj_set_hitbox [Vptr pool (Ptrofs.repr oc); Vptr bh (Ptrofs.repr 0)] mx v m' -> RR m'.
  Proof using All. rc. eapply CI.hit_call; eassumption. Qed.
  Lemma r_sbh : forall yb mx v m', RR mx -> Genv.find_symbol G FR.YC = Some yb -> calls G OH._cur_obj_set_behavior [Vptr yb Ptrofs.zero] mx v m' -> RR m'.
  Proof using All. intros yb mx v m' H0 Sy C0. revert mx v m' H0 C0. rc. eapply CI.sbh_call; eassumption. Qed.
  Lemma r_abs : forall x mx v m', RR mx -> calls G OH._absf [x] mx v m' -> RR m'.
  Proof using All. intros x. rc. eapply CI.abs_call; eassumption. Qed.
  Lemma st_own : forall m0 ty mx ch d v m', BF m0 ty -> CI.St lp pool k m0 ty mx -> Mem.store ch mx pool (oc + d) v = Some m' -> NativeBulk.nptr ch v ->
    (20 <= d /\ d + size_chunk ch <= 96 \/ 108 <= d /\ d + size_chunk ch <= 118 \/ 120 <= d /\ d + size_chunk ch <= 276 \/ 308 <= d /\ d + size_chunk ch <= 460) ->
    CI.St lp pool k m0 ty m'.
  Proof using All.
    intros m0 ty mx ch d v m' HB' H S Nv Hd. pose proof HB' as (B1 & B2 & B3 & _ & B5 & B6). pose proof npg as N. pose proof (size_chunk_pos ch).
    refine (CI.st_step lp pool go k N m0 B2 ty (fun i => d <= i < d + size_chunk ch) mx m' H _ _ _ _).
    - split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); apply Ple_refl | ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi (_ & Q). apply Q. unfold Rg. split; [ reflexivity | lia ].
    - intros i Hi. unfold FR.FH. lia.
    - intros S0 _. exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv S0)).
    - left. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
  Qed.
  Lemma r_own : forall mx ch z d v m', RR mx -> Mem.store ch mx pool z v = Some m' -> z = oc + d -> NativeBulk.nptr ch v ->
    (20 <= d /\ d + size_chunk ch <= 96 \/ 108 <= d /\ d + size_chunk ch <= 118 \/ 120 <= d /\ d + size_chunk ch <= 276 \/ 308 <= d /\ d + size_chunk ch <= 460) -> RR m'.
  Proof using All.
    intros mx ch z d v m' (g & m0 & ty & HJ & B & H) S -> Nv Hd. exists g, m0, ty. split; [ exact HJ | split; [ exact B | exact (st_own m0 ty mx ch d v m' B H S Nv Hd) ] ].
  Qed.
  Lemma r_pv : forall mx, RR mx -> exists pv, Mem.load Mint32 mx pool (oc + 104) = Some pv /\ (pv = Vint Int.zero \/ exists j, 0 <= j < OW.NSLOT /\ pv = OW.slot_v pool j).
  Proof using All.
    intros mx (g & m0 & ty & HJ & B & H). pose proof HJ as (_ & _ & _ & (HP & _) & _).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & _ & _ & _ & _ & _ & _ & C)).
    rewrite Hp in X1. injection X1 as <-. pose proof (proj1 (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) k Hk) as Q. change OW.O_PARENT with 104 in Q.
    rewrite <- (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m0 Mint32 k 104 HJ) in Q by (cbn [size_chunk]; lia).
    assert (K : forall w, Mem.load Mint32 m0 pool (oc + 104) = Some w -> Mem.load Mint32 mx pool (oc + 104) = Some w).
    { intros w L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ (CI.s_ka _ _ _ _ _ _ H)); [ | exact L ]. intros i Hi. left. split; [ reflexivity | ].
      unfold FR.Hz, FR.FH. cbn [size_chunk] in Hi. lia. }
    destruct Q as [Q | (j & Hj & Q)]; [ exists (Vint Int.zero); split; [ exact (K _ Q) | left; reflexivity ] | exists (OW.slot_v pool j); split; [ exact (K _ Q) | right; exists j; exact (conj Hj eq_refl) ] ].
  Qed.
  (* the store to the parent's word 27 *)
  Lemma r_par : forall mx j i c my, RS mx -> 0 <= j < OW.NSLOT -> Mem.load Mint32 mx pool (oc + 104) = Some (OW.slot_v pool j) ->
    Mem.load Mint32 mx pool (j * OW.OSZ + 244) = Some (Vint c) -> Mem.store Mint32 mx pool (j * OW.OSZ + 244) (Vint i) = Some my -> RR my.
  Proof using All.
    intros mx j i c my (g & m0 & ty & HJ & B & H & K4) Hj Lp Lc S. pose proof B as (B1 & B2 & B3 & _ & B5 & B6).
    rewrite K4 in Lc. destruct (st_par lp pool k m0 ty mx j i c my SafeB H B6 B2 Lc S) as (m3 & S3 & H3).
    pose proof HJ as (_ & _ & _ & (HP & HVg & HX) & _).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl & _ & _ & _ & _ & _ & C)).
    rewrite Hp in X1. injection X1 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rg0.
    pose proof (proj1 (HXr g la rs HX Sl Rg0)) as Hin. pose proof (SK.run_S1 lp pool k st0 OW.COINFS E0 g HVg) as Rk.
    assert (Lp0 : exists w, Mem.load Mint32 m0 pool (oc + 104) = Some w).
    { pose proof (proj1 (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) k Hk) as Q. change OW.O_PARENT with 104 in Q.
      rewrite <- (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m0 Mint32 k 104 HJ) in Q by (cbn [size_chunk]; lia).
      destruct Q as [Q | (j' & _ & Q)]; eexists; exact Q. }
    destruct Lp0 as (w & Lw).
    assert (K : Mem.load Mint32 mx pool (oc + 104) = Some w).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ (CI.s_ka _ _ _ _ _ _ H)); [ | exact Lw ]. intros i' Hi. left. split; [ reflexivity | ].
      unfold FR.Hz, FR.FH. cbn [size_chunk] in Hi. lia. }
    rewrite Lp in K. injection K as <-.
    assert (Lg : Mem.load Mint32 g pool (oc + OW.O_PARENT) = Some (OW.slot_v pool j)).
    { rewrite <- Lw. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m0 Mint32 k 104 HJ); cbn [size_chunk]; lia. }
    pose proof (HPM g la rs k j HP Sl Rg0 Hin Rk Hj Lg) as NM.
    pose proof (proj1 (proj2 (proj2 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C k Hin))) Rk j Hj Lg) as NH.
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m0 Mint32 pool (j * OW.OSZ + 244) (Vint i) m3 HJ)
      as (g3 & _ & J3 & _); [ | | exact S3 | ].
    - left. split; [ reflexivity | exists j, 244 ]. cbn [size_chunk]. repeat split; lia.
    - intros g1 Sg. exact (CoinMid.par_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g g1 j 244 Mint32 i Hj
        (or_intror (conj (or_introl eq_refl) eq_refl)) Sg HP eq_refl eq_refl NM NH).
    - destruct (bf g3 m3 J3) as (ty3 & B3'). exists g3, m3, ty3. split; [ exact J3 | split; [ exact B3' | ] ].
      assert (ty3 = ty) as ->; [ | exact H3 ].
      destruct B3' as (_ & _ & _ & _ & L3 & _). rewrite (Mem.load_store_other _ _ _ _ _ _ S3) in L3; [ rewrite B5 in L3; injection L3 as <-; reflexivity | ].
      right. cbn [size_chunk]. unfold OW.OSZ. destruct (Z.lt_trichotomy k j) as [L | [L | L]]; lia.
  Qed.
  Lemma r_spawn : forall g m mdl b t m' vr, JSg g m -> Genv.find_symbol G OB._bhvGoldenCoinSparkles = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr -> exists g', JSg g' m'.
  Proof using All.
    intros g m mdl b t m' vr HJ Hb Ev.
    assert (N12 : ~ In (v_s st0) ObjCensus.live12).
    { rewrite E0. intros I. pose proof cf_n12 as Q. assert (existsb (Pos.eqb OW.COINFS) ObjCensus.live12 = true) by (apply existsb_exists; exists OW.COINFS; exact (conj I (Pos.eqb_refl _))). congruence. }
    assert (HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 -> BhvStep.Vo lp pool oc g st0 -> BhvStep.Vo lp pool oc g1 st0).
    { intros g' g1' U' V'. refine (PostKeep.vo_un lp pool oc g' g1' st0 _ U' V'). destruct Hst0 as (s & <- & I). exact (PollKeep.vm_depth s I). }
    pose proof (fun g' la' rs' HX' Sl' R' => proj1 (HXr g' la' rs' HX' Sl' R')) as HXr'.
    destruct (NS.spawn_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs HXr' HVo N12 HXn
                m k mdl OB._bhvGoldenCoinSparkles b t m' vr (proj2 (CS.js_g lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m) (ex_intro _ g HJ)) Hk Hb CoinRun.kid_g Ev) as (J' & _).
    exact (proj1 (CS.js_g lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m') J').
  Qed.
  Lemma ro : 0 <= oc /\ oc + 608 <= 4294967295. Proof using Hk. clear - Hk. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
  Lemma rs_own : forall mx ch z d v m', RS mx -> Mem.store ch mx pool z v = Some m' -> z = oc + d -> NativeBulk.nptr ch v ->
    (20 <= d /\ d + size_chunk ch <= 96 \/ 108 <= d /\ d + size_chunk ch <= 118 \/ 120 <= d /\ d + size_chunk ch <= 244 \/ 308 <= d /\ d + size_chunk ch <= 460) -> RS m'.
  Proof using All.
    intros mx ch z d v m' (g & m0 & ty & HJ & B & H & K4) S -> Nv Hd. pose proof (size_chunk_pos ch). exists g, m0, ty.
    split; [ exact HJ | split; [ exact B | split; [ exact (st_own m0 ty mx ch d v m' B H S Nv ltac:(lia)) | ] ] ].
    intros j. rewrite <- K4. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. unfold OW.OSZ. destruct (Z.lt_trichotomy k j) as [L | [L | L]]; lia.
  Qed.
  Ltac cas := let w := fresh "w" in let E := fresh "E" in intros w E; match type of E with sem_cast (Vptr _ _) (tarray _ _) _ _ = _ => cbn in E; injection E as <-; evs end.
  Ltac gls := let b := fresh "bs" in let S := fresh "Sb" in intros b S; match type of S with Genv.find_symbol _ _ = Some _ => idtac end.
  Ltac sid := first [ reflexivity | lia | (intros ?; exact I) | (cbn [size_chunk]; lia) ].
  Ltac ost := match goal with
    | H : RS ?mx |- forall m', Mem.store ?ch ?mx pool ?z ?v = Some m' -> _ => let mz := fresh "mz" in let S := fresh "S" in let H1 := fresh "H" in
        intros mz S; ofs S; match type of S with Mem.store _ _ _ ?z' _ = _ => assert (H1 : RS mz) by (refine (rs_own mx ch z' (z' - oc) v mz H S _ _ _); sid) end;
        pose proof (rr_cur _ (rs_rr _ H1)); clear S; evs
    | H : RR ?mx |- forall m', Mem.store ?ch ?mx pool ?z ?v = Some m' -> _ => let mz := fresh "mz" in let S := fresh "S" in let H1 := fresh "H" in
        intros mz S; ofs S; match type of S with Mem.store _ _ _ ?z' _ = _ => assert (H1 : RR mz) by (refine (r_own mx ch z' (z' - oc) v mz H S _ _ _); sid) end;
        pose proof (rr_cur _ H1); clear S; evs end.
  Ltac cal := match goal with
    | H : RR ?mx |- forall v m', calls _ _ _ ?mx v m' -> _ => let v := fresh "v" in let m1 := fresh "mc" in let C := fresh "C" in let H1 := fresh "H" in
        intros v m1 C;
        assert (H1 : RR m1) by (first [ exact (r_room _ _ _ H C) | exact (r_flh _ _ _ H C) | exact (r_model _ _ _ _ H C) | exact (r_mark _ _ _ H C)
          | exact (r_hit _ _ _ H C) | exact (r_abs _ _ _ _ H C) | eapply (r_sbh _ _ _ _ H); [ | exact C ]; eassumption ]);
        pose proof (rr_cur _ H1); clear C; clear H end.
  Ltac gn := repeat (first [ cal | stp | progress (unfold vK at 1; evs) | gl | ldk | ldu | (split; [ reflexivity | ]) | gls | cas | ost | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
  Lemma dm_mrk : (prog_defmap OH.prog) ! OH._obj_mark_for_deletion = Some (Gfun (Internal OH.f_obj_mark_for_deletion)).
  Proof using Type. vm_compute. reflexivity. Qed.
  Lemma mark_rs : forall mx v m', RS mx -> calls G OH._obj_mark_for_deletion [Vptr pool (Ptrofs.repr oc)] mx v m' -> RS m'.
  Proof using All.
    intros mx v m' H (bf0 & fd & t & S & Ff & Hev). pose proof ro as Ro.
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_mrk _ _ S Ff) in Hev. clear S Ff.
    fstart OH.f_obj_mark_for_deletion. gn. all: unfold Post; evs; assumption.
  Qed.
  Lemma spk_run : forall g m t m' vr, JSg g m -> eval_funcall function_entry2 G m (Internal BA.f_bhv_coin_sparkles_init) [] t m' vr -> RS m'.
  Proof using All.
    intros g m t m' vr HJ Hev. pose proof (rs_0 g m HJ) as H. pose proof (rr_cur _ (rs_rr _ H)) as Lc. pose proof ro as Ro.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) LidReal.dm_so) as Fso.
    assert (Sco : Genv.find_symbol G BA._gCurrentObject = Some go) by exact Hgo.
    fstart BA.f_bhv_coin_sparkles_init. gn.
    all: try (unfold Post; evs; assumption).
    all: idtac.
  Admitted.
  End CORE.
End COIN.
