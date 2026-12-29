(* FormNat.v -- bhvCoinFormation@5 (bhv_coin_formation_loop): native_res_on, from FormRun.form5_run *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers behavior_data behavior_actions area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjFrame NvTab NativeBulk NativeSpawn NativeRun ObjLoop
  RenderKeep ObjInv ObjCensus StepFree NativeSweep LidReal SpawnRow PostKeep UnloadLoop UnloadRows UnloadSi FloorList.
From SM64.Proofs.WMotRRequiresA Require StarKeep FreeHole CoinStep CoinRun TrigNat FormRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Module SK := StarKeep.
Module FR := FreeHole.
Module CS := CoinStep.
Module NS := NativeSpawn.
Lemma dm_f5 : (prog_defmap BA.prog) ! BA._bhv_coin_formation_loop = Some (Gfun (Internal BA.f_bhv_coin_formation_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma coinf_in : In OW.COINF [OW.BOXS; OW.LIDS; OW.COINF]. Proof. right; right; left; reflexivity. Qed.
Lemma dm_fs : (prog_defmap SM64.Generated.behavior_data.prog) ! OW.COINFS = Some (Gvar behavior_data.v_bhvCoinFormationSpawn). Proof. vm_compute. reflexivity. Qed.
Lemma ff_free : FR.free_s OW.COINF = true. Proof. vm_compute. reflexivity. Qed.
Lemma fs_free : FR.free_s OW.COINFS = true. Proof. vm_compute. reflexivity. Qed.
Lemma ff_plain : SK.plain OW.COINF = true. Proof. vm_compute. reflexivity. Qed.
Lemma ff_n12 : existsb (Pos.eqb OW.COINF) ObjCensus.live12 = false. Proof. vm_compute. reflexivity. Qed.
Lemma ff_no : OW.COINF <> OW.HSTARS /\ OW.COINF <> OW.MARIOS. Proof. split; apply Pos.eqb_neq; vm_compute; reflexivity. Qed.
Lemma fs_kid : NS.kidf OW.COINFS = true. Proof. vm_compute. reflexivity. Qed.

Lemma okf_FH : forall d n, 0 < n -> CoinRun.okf d n = true -> forall i, d <= i < d + n -> FR.FH i.
Proof.
  intros d n Hn H i Hi. unfold CoinRun.okf in H. apply andb_prop in H as [H H2]. destruct (NativeRun.okd_ok _ _ H) as (A & B & C & D).
  apply orb_true_iff in H2. rewrite !Z.leb_le in H2.
  pose proof (C _ (or_introl eq_refl)) as C0. pose proof (C _ (or_intror (or_introl eq_refl))) as C1.
  do 2 (apply (fun f => f) in C). 
  assert (Q : forall a b, In (a, b) ObjFrame.XBn -> d + n <= a \/ b <= d) by (intros a b I; exact (C (a, b) I)).
  pose proof (Q 304 308 ltac:(vm_compute; tauto)). pose proof (Q 460 500 ltac:(vm_compute; tauto)). pose proof (Q 536 540 ltac:(vm_compute; tauto)).
  pose proof (Q 604 608 ltac:(vm_compute; tauto)). pose proof (Q 118 120 ltac:(vm_compute; tauto)). pose proof (Q 0 2 ltac:(vm_compute; tauto)).
  cbn [fst snd] in C0, C1. unfold FR.FH. lia.
Qed.
Lemma okf_ty : forall d n, CoinRun.okf d n = true -> (d + n <= 304 \/ 308 <= d) /\ (d + n <= 524 \/ 528 <= d).
Proof.
  intros d n H. unfold CoinRun.okf in H. apply andb_prop in H as [H _]. destruct (NativeRun.okd_ok _ _ H) as (_ & _ & C & _).
  split; [ exact (C (304, 308) ltac:(vm_compute; tauto)) | exact (C (524, 528) ltac:(vm_compute; tauto)) ].
Qed.

(* the respawn word below the node pool: no partition list, no surface *)
Section SFR.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Lemma sfr_si : forall m bP no o i m2, OW.obj_w G bm m -> OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr bP no) m ->
    4 <= Ptrofs.unsigned no - Ptrofs.unsigned o <= OW.SI_SPAN ->
    Mem.store Mint32 m bP (Ptrofs.unsigned o) (Vint i) = Some m2 -> StepFree.sfr G m m2.
  Proof.
    intros m bP no o i m2 (pool & la & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & _ & _ & _ & _ & _ & _ & C) Gnp Ho St.
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P' & no' & so & HP & _ & G1 & HLY & W).
    assert (E : P' = bP /\ no' = no).
    { destruct G1 as (b1 & Hs1 & L1). destruct Gnp as (b2 & Hs2 & L2).
      rewrite Hs1 in Hs2. injection Hs2 as <-. rewrite L1 in L2. injection L2 as E2 E3. exact (conj E2 E3). }
    destruct E as (-> & ->).
    assert (L : forall b z, b <> bP \/ Ptrofs.unsigned no <= z -> Mem.load Mint32 m2 b z = Mem.load Mint32 m b z).
    { intros b z H. apply (Mem.load_store_other _ _ _ _ _ _ St). cbn [size_chunk]. destruct H as [N | H]; [ left; exact N | right; right; lia ]. }
    assert (Ns : forall id b, Genv.find_symbol G id = Some b -> b <> bP).
    { intros id b Hs ->. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia. }
    split; [ | intros b Hb; exact (L b 0 (or_introl (Ns _ b Hb))) ].
    assert (Wk : forall hd s, FloorList.on_list m2 hd s -> forall f l, OW.swalk bP no m f hd = Some l -> FloorList.on_list m hd s).
    { intros hd s O. induction O as [bn on s Hl | bn on nx s Hl O IH]; intros f l Hw; (destruct f as [| f]; [ discriminate Hw | ]); cbn [OW.swalk] in Hw;
        (destruct (Pos.eqb bn bP && OW.in_np no (Ptrofs.unsigned on)) eqn:E; [ | discriminate Hw ]); apply andb_prop in E as [_ N]; cbn [Mem.loadv] in Hl;
        (rewrite L in Hl by (right; apply UnloadSi.hi_np; [ exact N | unfold FloorList.SN_NEXT, FloorList.SN_SURF; lia ])).
      - exact (FloorList.ol_here _ _ _ _ Hl).
      - rewrite !OW.CM.load_eq in Hw. rewrite Hl in Hw. destruct (Mem.load Mint32 m bn _) in Hw; [ | discriminate Hw ].
        destruct (OW.swalk bP no m f nx) as [l' |] eqn:Hw'; [ | discriminate Hw ].
        exact (FloorList.ol_next _ _ _ _ _ Hl (IH f l' Hw')). }
    intros pool1 k (hd & P & x & (id & bp & z & Hi & Hs & Hl) & O & Hw). cbn [Mem.loadv] in Hl, Hw. rewrite (L bp _ (or_introl (Ns _ _ Hs))) in Hl.
    destruct (W id bp _ hd Hi Hs Hl) as (l & Sw & Fa). pose proof (Wk _ _ O _ _ Sw) as O0.
    exists hd, P, x. split; [ exists id, bp, z; exact (conj Hi (conj Hs Hl)) | split; [ exact O0 | ] ]. cbn [Mem.loadv]. rewrite <- L; [ exact Hw | right ].
    destruct (proj1 (Forall_forall _ _) Fa _ (OW.swalk_on_list bP no m hd _ O0 _ _ Sw)) as (o' & Eo & N & _). injection Eo as _ <-.
    assert (D : 0 <= OW.S_OBJ <= 48) by (vm_compute; split; discriminate). exact (UnloadSi.hi_sp _ _ _ _ HLY N D).
  Qed.
End SFR.

Section FORM.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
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
  Hypothesis HXs : SpawnRow.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation mid_ok := (SK.mid_ok lp bm bc0 oc0 SafeB pool).

  (* a number, or no pointer at all, into a free cell of a listed slot whose script passes free_s *)
  Lemma slot_mid : forall g g1 j d ch v s bs o, 0 <= j < OW.NSLOT -> FR.free_s s = true -> Genv.find_symbol G s = Some bs ->
    Mem.load Mint32 g pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr bs o) ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    CoinRun.okf d (size_chunk ch) = true -> NativeBulk.nptr ch v -> Mem.store ch g pool (j * OW.OSZ + d) v = Some g1 -> Pobjc g -> mid_ok g g1.
  Proof using All.
    intros g g1 j d ch v s bs o Hj Fs Hs Lc Ln Ok Nv S HP. pose proof (okf_FH d (size_chunk ch) (Z.gt_lt _ _ (size_chunk_pos ch)) Ok) as F. destruct (okf_ty _ _ Ok) as (T1 & T2).
    assert (R : forall x, x <> s -> OW.runs G pool g j x = false).
    { intros x N. refine (NativeSweep.LidSpawn.runs_other G pool g j s bs o x Hs _ N). unfold OW.ld32. rewrite OW.CM.load_eq. exact Lc. }
    pose proof Fs as F0. unfold FR.free_s in F0. apply andb_prop in F0 as [F1 F3]. apply andb_prop in F1 as [F1 F2]. apply negb_true_iff in F1, F2, F3.
    assert (I : forall l x, existsb (Pos.eqb s) l = false -> In x l -> x <> s).
    { intros l x E Hx ->. assert (T : existsb (Pos.eqb s) l = true) by (apply existsb_exists; exists s; exact (conj Hx (Pos.eqb_refl _))). congruence. }
    refine (FR.free_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv ObjFrame.allow_n FR.aw_good pool j Hp Hj g g1 HP Ln _ _ _ _ _ _ (or_introl _) (or_introl _)).
    - apply R. intros E. subst s. rewrite Pos.eqb_refl in F1. discriminate F1.
    - intros x Hx. exact (R x (I _ x F2 Hx)).
    - intros x Hx. exact (R x (I _ x F3 Hx)).
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi [(_ & N) | (N & _)]; [ | exact (N eq_refl) ]. apply N. unfold FR.Hz. apply F. lia.
    - exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv _)).
    - exact (Mem.nextblock_store _ _ _ _ _ _ S).
    - apply (Mem.load_store_other _ _ _ _ _ _ S). right. unfold O_INTERACT_TYPE, RAW_OFF. cbn [size_chunk]. lia.
    - apply (Mem.load_store_other _ _ _ _ _ _ S). right. unfold OW.O_BHV. cbn [size_chunk]. lia.
  Qed.

  Lemma pc_of : forall g, Pobjc g -> ClearKeep.Pc lp bm bc0 oc0 SafeB g.
  Proof using Type. intros g (A & B & C & D & _ & F). exact (conj A (conj B (conj C (conj D F)))). Qed.
  Lemma po_of : forall g, ClearKeep.Pc lp bm bc0 oc0 SafeB g -> Pobjc g.
  Proof using Type. intros g (A & B & C & D & F). exact (conj A (conj B (conj C (conj D (conj (RenderKeep.phiw_surf_apart lp bm _ g B) F))))). Qed.
  (* a store into a block none of the walk's own facts is read from *)
  Lemma off_mid : forall g g1 b, (forall ch' b' z, b' <> b -> Mem.load ch' g1 b' z = Mem.load ch' g b' z) -> Pobjc g1 -> StepFree.sfr G g g1 ->
    (forall id x, Genv.find_symbol G id = Some x -> In id [OLP._gObjectPool; OLP._gObjectListArray; surface_load._gTimeStopState] -> x <> b) -> mid_ok g g1.
  Proof using Hp.
    clear Hk. intros g g1 b LO P1 Sf N. pose proof (N _ _ Hp ltac:(cbn [In]; tauto)) as Np. split; [ exact P1 | split; [ | split; [ | split; [ | exact Sf ] ] ] ].
    - intros la' Hl'. refine (UnloadRows.rings_off pool la' g g1 b LO _ _); apply not_eq_sym; [ exact Np | exact (N _ _ Hl' ltac:(cbn [In]; tauto)) ].
    - intros j. unfold OW.ld32. rewrite !OW.CM.load_eq. exact (LO _ _ _ Np).
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt |] eqn:Hb; [ | reflexivity ].
      rewrite (LO _ _ _ (N _ _ Hb ltac:(cbn [In]; tauto))). reflexivity.
  Qed.
  (* the three targets of the respawn OR *)
  Lemma resp_mid : forall g g1 b o ch i t, Pobjc g ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k (concat rs)) ->
    Mem.load Mint16signed g pool (oc + OW.O_RTYPE) = Some (Vint t) -> ((Int.unsigned t = 1 /\ ch = Mint32) \/ (Int.unsigned t = 2 /\ ch = Mint16unsigned)) ->
    Mem.load Mint32 g pool (oc + OW.O_RINFO) = Some (Vptr b o) -> Mem.store ch g b (Ptrofs.unsigned o) (Vint i) = Some g1 -> mid_ok g g1.
  Proof using All.
    intros g g1 b o ch i t HP Hin Lt Hch Li St. pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl & _ & _ & _ & _ & _ & C).
    rewrite Hp in X1. injection X1 as <-. specialize (Hin la rs Sl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    destruct (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) as (t0 & Lt0 & T1 & T2). rewrite Lt in Lt0. injection Lt0 as <-.
    assert (LO : forall ch' b' z, b' <> b -> Mem.load ch' g1 b' z = Mem.load ch' g b' z)
      by (intros ch' b' z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
    pose proof (off_mid g g1 b LO) as FIN.
    assert (GL : forall id, Genv.find_symbol G id = Some b -> ClearKeep.gs_ok id = true -> existsb (Pos.eqb id) PollKeep.ow_ids = false ->
      existsb (Pos.eqb id) (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) = false -> existsb (Pos.eqb id) StepFree.sfr_ids = false ->
      existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; surface_load._gTimeStopState] = false -> mid_ok g g1).
    { intros id Hs A1 A2 A3 A4 A5. apply FIN.
      - apply po_of. exact (UnloadRows.int_gstore lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 id b ch _ i g g1 Hs A1 A2 A3 St (pc_of g HP)).
      - exact (StepFree.sfr_store lp bm g g1 ch id b _ _ Hphi Hs A4 St).
      - intros id' x Hx Hi ->. pose proof (Genv.genv_vars_inj _ _ _ Hs Hx) as ->.
        assert (T : existsb (Pos.eqb id') [OLP._gObjectPool; OLP._gObjectListArray; surface_load._gTimeStopState] = true) by (apply existsb_exists; exists id'; exact (conj Hi (Pos.eqb_refl _))). congruence. }
    destruct Hch as [(E1 & ->) | (E2 & ->)].
    - destruct (T1 E1) as (b1 & o1 & Li1 & [(Sps & _) | (no1 & Gc & Ino)]); rewrite Li in Li1; injection Li1 as <- <-.
      + apply (GL _ Sps); vm_compute; reflexivity.
      + apply FIN.
        * apply po_of. exact (UnloadSi.si_row_proved lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 g b no1 o i g1 (pc_of g HP) Gc Ino St).
        * exact (sfr_si lp bm g b no1 o i g1 How Gc Ino St).
        * intros id x Hx _ ->. destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & Gc' & _).
          assert (EP : b = P).
          { destruct Gc as (bs & Hs1 & L1). destruct Gc' as (bs' & Hs2 & L2). rewrite Hs1 in Hs2. injection Hs2 as <-. rewrite L1 in L2. injection L2 as E. exact E. }
          subst P. pose proof (Genv.genv_symb_range _ _ Hx) as R. unfold Plt, Ple in *. lia.
    - destruct (T2 E2) as (b1 & o1 & Li1 & Smo & _). rewrite Li in Li1. injection Li1 as <- <-. apply (GL _ Smo); vm_compute; reflexivity.
  Qed.

  Section CORE.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis E0 : v_s st0 = OW.COINF.
  Variable bf : block.
  Hypothesis Sbf : Genv.find_symbol G OW.COINFS = Some bf.
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation CH := (NS.CH lp pool k).
  Definition J (m : mem) : Prop := exists g, JSg g m.
  Definition K (i : Z) (m : mem) : Prop := CH i m /\ Mem.load Mint32 m pool (i * OW.OSZ + OW.O_CMD) = Some (Vptr bf Ptrofs.zero).

  Lemma n12 : ~ In (v_s st0) ObjCensus.live12.
  Proof using E0.
    rewrite E0. intros I. pose proof ff_n12 as Q.
    assert (existsb (Pos.eqb OW.COINF) ObjCensus.live12 = true) by (apply existsb_exists; exists OW.COINF; exact (conj I (Pos.eqb_refl _))). congruence.
  Qed.
  Lemma j_spawn : forall m mdl c b t m' vr, J m -> c = OW.COINFS -> Genv.find_symbol G c = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr ->
    J m' /\ exists i, vr = OW.slot_v pool i /\ 0 <= i < OW.NSLOT /\ K i m'.
  Proof using All.
    intros m mdl c b t m' vr HJ -> Hb Ev. assert (b = bf) as -> by congruence.
    assert (HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 -> BhvStep.Vo lp pool oc g st0 -> BhvStep.Vo lp pool oc g1 st0).
    { intros g' g1' U' V'. refine (PostKeep.vo_un lp pool oc g' g1' st0 _ U' V'). destruct Hst0 as (s & <- & I). exact (PollKeep.vm_depth s I). }
    pose proof (fun g' la' rs' HX' Sl' R' => proj1 (HXr g' la' rs' HX' Sl' R')) as HXr'.
    assert (Q1 : v_s st0 <> OW.HSTARS) by (rewrite E0; exact (proj1 ff_no)). assert (Q2 : v_s st0 <> OW.MARIOS) by (rewrite E0; exact (proj2 ff_no)).
    destruct (NS.spawn_step_g lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs HXr' HVo HXn
                m k mdl OW.COINFS bf t m' vr (or_introl n12) (proj2 (CS.js_g lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m) HJ) Hk Sbf fs_kid
                (fun _ => conj eq_refl (conj Q1 Q2)) Ev) as (J' & i & Ei & Ci & _ & Lc).
    split; [ exact (proj1 (CS.js_g lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m') J') | exists i ].
    exact (conj Ei (conj (proj1 Ci) (conj Ci Lc))).
  Qed.
  Lemma j_kid : forall m i d ch v m1, J m -> K i m -> CoinRun.okf d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
    Mem.store ch m pool (i * OW.OSZ + d) v = Some m1 -> J m1 /\ K i m1.
  Proof using All.
    intros m i d ch v m1 (g & HJ) (Ci & Lc) Ok Nv S. pose proof Ci as (Ri & Ni & _ & Ln). pose proof HJ as (_ & _ & _ & (HP & _) & _).
    destruct (NativeRun.okd_ok _ _ (CoinRun.okf_okd _ _ Ok)) as (D1 & D2 & D3 & D4).
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m ch pool (i * OW.OSZ + d) v m1 HJ) as (g1 & _ & J1 & M); [ | | exact S | ].
    - left. split; [ reflexivity | exists i, d ]. exact (conj Ri (conj eq_refl (conj D1 (conj D2 D4)))).
    - intros g1 Sg. refine (slot_mid g g1 i d ch v OW.COINFS bf Ptrofs.zero Ri fs_free Sbf _ _ Ok Nv Sg HP).
      + rewrite <- Lc. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 i OW.O_CMD HJ); [ unfold OW.O_CMD; cbn [size_chunk]; lia .. | left; exact Ni ].
      + intros la rs Sl R. apply (Ln la rs Sl). rewrite <- R. exact (CS.gl_rings lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m la HJ Sl).
    - split; [ exists g1; exact J1 | split; [ exact (M i Ci) | ] ]. rewrite <- Lc. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
      pose proof (D3 (460, 500) ltac:(vm_compute; tauto)) as Q. cbn [fst snd] in Q. unfold OW.O_CMD. cbn [size_chunk]. lia.
  Qed.
  Lemma j_act : forall m i m1, J m -> Mem.store Mint32 m pool (oc + 332) (Vint i) = Some m1 -> J m1.
  Proof using All.
    intros m i m1 (g & HJ) S. pose proof HJ as (_ & _ & _ & (HP & ((b0 & Hb & L) & _) & HX) & _). rewrite E0 in Hb.
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m Mint32 pool (oc + 332) (Vint i) m1 HJ) as (g1 & _ & J1 & _); [ | | exact S | exists g1; exact J1 ].
    - left. split; [ reflexivity | exists k, 332 ]. cbn [size_chunk]. repeat split; lia.
    - intros g1 Sg. exact (slot_mid g g1 k 332 Mint32 (Vint i) OW.COINF b0 _ Hk ff_free Hb L (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) eq_refl (fun P => Logic.I) Sg HP).
  Qed.
  Lemma j_resp : forall m i t m' vr, J m ->
    eval_funcall function_entry2 G m (Internal OLP.f_set_object_respawn_info_bits) [Vptr pool (Ptrofs.repr oc); Vint i] t m' vr -> J m'.
  Proof using All.
    intros m i t m' vr (g & HJ) Ev. pose proof HJ as (_ & _ & _ & (HP & _ & HX) & _).
    destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m k i t m' vr Hk Ev) as [-> | (tt & b & o & ch & ii & Lt & Hch & Li & St)]; [ exists g; exact HJ | ].
    rewrite (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint16signed k OW.O_RTYPE HJ) in Lt by (unfold OW.O_RTYPE; cbn [size_chunk]; lia).
    rewrite (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 k OW.O_RINFO HJ) in Li by (unfold OW.O_RINFO; cbn [size_chunk]; lia).
    pose proof (UnloadRows.pool_safe lp bm bc0 oc0 SafeB g pool (proj1 HP) (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) Hp) as Sp.
    pose proof (mwf_real_safe_valid lp bm bc0 oc0 SafeB g (proj2 (proj2 (proj1 HP)))) as Sv.
    pose proof (fun b ofs b' o' Hb L => mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' (proj2 (proj2 (proj1 HP))) Hb L) as Sc.
    assert (Vb : Mem.valid_block g b).
    { apply Sv. refine (Sc pool (Ptrofs.repr (oc + OW.O_RINFO)) b o Sp _). cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr; [ exact Li | ].
      unfold OW.O_RINFO, OW.OSZ, OW.NSLOT in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    assert (Nb : forall id x, Genv.find_symbol G id = Some x -> In id [OLP._gObjectPool; BS._gCurrentObject; BS._gCurBhvCommand] -> b <> x).
    { intros id x Hx Hi ->. pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl & _ & _ & _ & _ & _ & C)).
      rewrite Hp in X1. injection X1 as <-. pose proof (proj1 (HXr g la rs HX Sl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))) as Hin.
      destruct (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) as (t0 & Lt0 & T1 & T2). rewrite Lt in Lt0. injection Lt0 as <-.
      assert (N : forall id', Genv.find_symbol G id' = Some x -> existsb (Pos.eqb id') [OLP._gObjectPool; BS._gCurrentObject; BS._gCurBhvCommand] = false -> False).
      { intros id' Hx' E. pose proof (Genv.genv_vars_inj _ _ _ Hx Hx') as <-.
        assert (T : existsb (Pos.eqb id) [OLP._gObjectPool; BS._gCurrentObject; BS._gCurBhvCommand] = true) by (apply existsb_exists; exists id; exact (conj Hi (Pos.eqb_refl _))). congruence. }
      destruct Hch as [(E1 & _) | (E2 & _)].
      - destruct (T1 E1) as (b1 & o1 & Li1 & [(Sps & _) | (no1 & Gc & _)]); rewrite Li in Li1; injection Li1 as <- <-.
        + refine (N _ Sps _). vm_compute. reflexivity.
        + destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & Gc' & _).
          assert (EP : x = P).
          { destruct Gc as (bs & Hs1 & L1). destruct Gc' as (bs' & Hs2 & L2). rewrite Hs1 in Hs2. injection Hs2 as <-. rewrite L1 in L2. injection L2 as E. exact E. }
          subst P. pose proof (Genv.genv_symb_range _ _ Hx) as R. unfold Plt, Ple in *. lia.
      - destruct (T2 E2) as (b1 & o1 & Li1 & Smo & _). rewrite Li in Li1. injection Li1 as <- <-. refine (N _ Smo _). vm_compute. reflexivity. }
    destruct (CS.jsg_putv lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m ch b (Ptrofs.unsigned o) (Vint ii) m' HJ) as (g1 & _ & J1 & _); [ | | exact St | exists g1; exact J1 ].
    - right. exact (conj (Nb _ _ Hp ltac:(cbn [In]; tauto)) (conj (Nb _ _ Hgo ltac:(cbn [In]; tauto)) (conj (Nb _ _ Hbcc ltac:(cbn [In]; tauto)) Vb))).
    - intros g1 Sg. exact (resp_mid g g1 b o ch ii tt HP (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) Lt Hch Li Sg).
  Qed.
  Lemma j_low : forall m m1, J m -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1 -> J m1 /\ forall i, K i m -> K i m1.
  Proof using All.
    intros m m1 (g & HJ) U. destruct (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g m m1 HJ U) as (J1 & M).
    split; [ exists g; exact J1 | ]. intros i (Ci & Lc). split; [ exact (M i Ci) | ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lc ].
    intros _ _. pose proof HJ as (_ & _ & _ & _ & Hgn & _). exact (Plt_Ple_trans _ _ _ (CS.vsg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st g m _ _ HJ Hp) Hgn).
  Qed.
  Lemma u_st : forall m ch b z v m1, Ple nb0 b -> Mem.store ch m b z v = Some m1 -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1.
  Proof using Type. clear E0. intros m ch b z v m1 Hb S. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros o _ H. unfold Plt, Ple in *. lia. Qed.
  Lemma u_fr : forall m b lo hi m1, Ple nb0 b -> Mem.free m b lo hi = Some m1 -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1.
  Proof using Type. clear E0. intros m b lo hi m1 Hb F. apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros o _ H. unfold Plt, Ple in *. lia. Qed.
  Lemma nb_al : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> Ple nb0 b.
  Proof using Type. intros m lo hi m1 b (g & Hn & _) A. rewrite (Mem.alloc_result _ _ _ _ _ A). exact Hn. Qed.
  Lemma rng : 0 <= oc /\ oc + 608 <= 4294967295. Proof using Hk. clear - Hk. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
  Lemma form_run : forall m t m1 vr, J m -> eval_funcall function_entry2 G m (Internal BA.f_bhv_coin_formation_loop) [] t m1 vr -> J m1.
  Proof using All.
    refine (FormRun.form5_run lp H12 go pool oc Hgo rng J K (fun b => Ple nb0 b) _ j_spawn j_kid j_act j_resp _ _ _ _ _ _).
    - intros m (g & _ & Hc & _). exact Hc.
    - intros i m ch b z v m1 HJ HK Hb S. destruct (j_low m m1 HJ (u_st _ _ _ _ _ _ Hb S)) as (J1 & M). exact (conj J1 (M i HK)).
    - intros i m lo hi m1 b HJ HK A. destruct (j_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A)) as (J1 & M). exact (conj (conj J1 (M i HK)) (nb_al _ _ _ _ _ HJ A)).
    - intros i m b lo hi m1 HJ HK Hb F. destruct (j_low m m1 HJ (u_fr _ _ _ _ _ Hb F)) as (J1 & M). exact (conj J1 (M i HK)).
    - intros m ch b z v m1 HJ Hb S. exact (proj1 (j_low m m1 HJ (u_st _ _ _ _ _ _ Hb S))).
    - intros m lo hi m1 b HJ A. exact (conj (proj1 (j_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A))) (nb_al _ _ _ _ _ HJ A)).
    - intros m b lo hi m1 HJ Hb F. exact (proj1 (j_low m m1 HJ (u_fr _ _ _ _ _ Hb F))).
  Qed.
  End CORE.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Definition f5_sites : list NativeSweep.site := [(OW.COINF, 5%nat, BA._bhv_coin_formation_loop)].
  Theorem f5_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) f5_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (Fs' : FR.free_s (v_s st0) = true) by (refine (FR.free_fam (v_s st0) st HQ _); rewrite Es; exact ff_free).
    assert (E0 : v_s st0 = OW.COINF) by exact (proj1 (ObjFamily.Qfam_id (v_s st0) st OW.COINF coinf_in HQ) Es).
    assert (P0 : SK.plain (v_s st0) = true) by (rewrite E0; exact ff_plain).
    assert (Pl : SK.plain (v_s st) = true) by (rewrite Es; exact ff_plain).
    pose proof (ex_intro (fun s => s = st /\ In s vm_tab) st (conj eq_refl Hst)) as Hst'.
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_f5 _ _ Hs Hff) in Hev.
    destruct (SymbolicLinking.linkorder_resolves_symbol lp SM64.Generated.behavior_data.prog OW.COINFS (Gvar behavior_data.v_bhvCoinFormationSpawn) (linked12_LO_behavior_data lp H12) dm_fs) as (bf & Sbf).
    destruct (form_run st Hst' E0 bf Sbf m t m1 vres (TrigNat.inv_jsg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m Pl HI HV) Hev) as (g1 & J1).
    refine (FR.free_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv ObjFrame.allow_n FR.aw_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt
              (v_s st0) eq_refl Fs' st m1 m1 Pl Hst (TrigNat.jsg_inv lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m1 g1 P0 Pl J1) (proj1 (proj2 (proj2 J1))) _ _ (or_introl eq_refl) (or_introl eq_refl)).
    - apply Mem.unchanged_on_refl.
    - apply BhvStep.nvB_refl.
  Qed.
End FORM.
