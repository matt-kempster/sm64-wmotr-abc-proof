(* StarInit.v -- bhvHiddenRedCoinStar@2, bhv_hidden_red_coin_star_init (GOAL 2 objects): it spawns the marker (NativeSpawn.spawn_step),
   then stores 8 - count, count >= the red coins of ring 6 >= the pending ones (rc_tie), and >= 1 by red coin #2. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows ObjExit SpawnPc SpawnRow UnloadRows StepFree GsfrKeep PreKeep SlotHole PostKeep NativeSweep FloorList ObjLoop ObjCensus TurnTab FfWorld.
Import FfWorld.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require StarNat LidReal.
From SM64.Proofs.WMotRRequiresA.Unwired Require RedRoom StarKeep StarOw StarCount.
From SM64.Proofs.WMotRRequiresA Require NativeSpawn SpawnRow.
From SM64.Generated Require spawn_object.
Module CM := SM64.Proofs.Interp.CMem.
Module RR := RedRoom.
Module SK := StarKeep.
Module SO := StarOw.
Module NS := NativeSpawn.
Module SR := SpawnRow.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SCO := SM64.Generated.surface_collision.

Module OB := SM64.Generated.obj_behaviors.

Definition init_sites : list NativeSweep.site := [(OW.HSTARS, 2%nat, OB._bhv_hidden_red_coin_star_init)].
Lemma mk_kid : NS.kidc OB._bhvRedCoinStarMarker = true. Proof. vm_compute. reflexivity. Qed.
Lemma nil_good : SK.ws_good [] = true. Proof. vm_compute. reflexivity. Qed.
Lemma hs_n12 : existsb (Pos.eqb OW.HSTARS) ObjCensus.live12 = false. Proof. vm_compute. reflexivity. Qed.
Lemma red_scr : existsb (Pos.eqb OW.REDS) (map v_s vm_tab) = true. Proof. vm_compute. reflexivity. Qed.
Lemma red_w0 : nth_error (BhvVM.words OW.REDS) 0 = Some (Init_int32 (Int.repr 393216)). Proof. vm_compute. reflexivity. Qed.

Section INIT.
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
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).

  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).

  Lemma og : forall id b, Genv.find_symbol G id = Some b -> forall g m, GPo g -> GR g m -> Pos.eqb id BS._gCurBhvCommand = false ->
    Pos.eqb id OLP._gObjectPool = false -> forall ch z, Mem.load ch m b z = Mem.load ch g b z.
  Proof using Hbcc Hp.
    intros id b Hs g m (HP & _) (_ & U & _) N1 N2 ch z.
    apply (Mem.load_unchanged_on_1 _ g m ch b z U (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hs)). intros i _.
    apply Pos.eqb_neq in N1, N2. split.
    - intros ->. exact (N1 (Genv.genv_vars_inj _ _ _ Hs Hbcc)).
    - intros (-> & _). exact (N2 (Genv.genv_vars_inj _ _ _ Hs Hp)).
  Qed.
  Lemma op : forall g m ch off j, GPo g -> GR g m -> 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (j <> k \/ off + size_chunk ch <= 460 \/ 502 <= off) ->
    Mem.load ch m pool (j * OW.OSZ + off) = Mem.load ch g pool (j * OW.OSZ + off).
  Proof using Hbcc Hp.
    intros g m ch off j (HP & _) (_ & U & _) A B C.
    apply (Mem.load_unchanged_on_1 _ g m ch pool _ U (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp)). intros i Hi.
    split; [ exact (SK.Npb lp pool bcc Hp Hbcc) | ]. intros (_ & H). unfold OW.O_CMD, OW.O_STK, OW.OSZ in *.
    destruct C as [C | C]; [ | lia ]. destruct (Z.lt_trichotomy j k) as [L | [L | L]]; [ lia | exact (C L) | lia ].
  Qed.
  (* the red coins but the running slot, in memory and in a ghost of it *)
  Definition PP (m : mem) (j : Z) : bool := negb (Z.eqb j k) && OW.runs G pool m j OW.REDS.
  Lemma reds_same : v_s st0 = OW.HSTARS -> forall g m, GPo g -> GR g m -> forall j, PP m j = OW.runs G pool g j OW.REDS.
  Proof using Hbcc Hp.
    intros E0 g m HG Hgr j. unfold PP. destruct (Z.eqb_spec j k) as [-> | N]; cbn [negb andb].
    - destruct HG as (_ & HVg & _). destruct (OW.runs G pool g k OW.REDS) eqn:R; [ exfalso | reflexivity ].
      pose proof (SK.run_S lp pool k st0 OW.HSTARS E0 g _ HVg R) as Q. vm_compute in Q. discriminate Q.
    - unfold OW.runs, OW.ld32. rewrite !CM.load_eq.
      rewrite (op g m Mint32 OW.O_CMD j HG Hgr); [ reflexivity | .. ]; unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
  Qed.

  (* ring 6 of a state with a ghost: the red coins there, coin #2 among them *)
  Lemma ring6 : v_s st0 = OW.HSTARS -> forall g m la bl, GPo g -> GR g m -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    Genv.find_symbol G OW.REDS = Some bl ->
    (forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero))
    /\ Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 393216))
    /\ exists rs, OW.rings g pool la = Some rs /\ OW.ring_i m pool la 6 = Some (nth 6 rs [])
         /\ 1 <= Z.of_nat (List.length (filter (PP m) (nth 6 rs [])))
         /\ forall j, In j (nth 6 rs []) -> PP m j = true -> Mem.load Mint32 m pool (j * OW.OSZ + 524) = Some (Vptr bl Ptrofs.zero).
  Proof using Hbcc Hp Hk.
    intros E0 g m la bl HG Hgr Sl Sb. pose proof HG as (HP & _). pose proof Hgr as (_ & U & _).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hx; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hx)).
    pose proof (SR.t_rings lp pool bcc la k Hp Hbcc Sl g m U VS) as Rm. rewrite R in Rm.
    split; [ | split ].
    - intros b Hb. change (Genv.find_symbol G OLP._gObjectLists = Some b) in Hb. rewrite S4 in Hb. injection Hb as <-.
      rewrite (og _ _ S4 g m HG Hgr eq_refl eq_refl). exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C).
    - rewrite (og _ _ Sb g m HG Hgr eq_refl eq_refl).
      assert (I : In OW.REDS (map v_s vm_tab)).
      { pose proof red_scr as E. apply existsb_exists in E as (x & Hx & Q). apply Pos.eqb_eq in Q. rewrite Q. exact Hx. }
      destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C OW.REDS bl 0%nat _ Sb I red_w0) as (v & L & V).
      change (4 * Z.of_nat 0) with 0 in L. rewrite L. cbn [OW.init_val] in V. rewrite V. reflexivity.
    - exists rs. split; [ exact R | split; [ exact (ObjLoop.rings_nth _ _ _ _ Rm 6%nat ltac:(unfold OW.NLIST; lia)) | ] ].
      pose proof (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ C) as ((k2 & Hk2 & (Rk2 & _)) & _ & Tie & _).
      split.
      + assert (Hi : In k2 (filter (PP m) (nth 6 rs []))).
        { apply filter_In. split; [ exact (proj2 (Tie k2 Hk2 Rk2)) | ]. rewrite (reds_same E0 g m HG Hgr k2). exact Rk2. }
        destruct (filter (PP m) (nth 6 rs [])) as [| a l]; [ destruct Hi | cbn [List.length]; lia ].
      + intros j Hj E. rewrite (reds_same E0 g m HG Hgr j) in E.
        assert (Hc : In j (concat rs)).
        { apply in_concat. exists (nth 6 rs []). split; [ | exact Hj ]. apply nth_In.
          destruct (Nat.lt_ge_cases 6 (List.length rs)) as [L | L]; [ exact L | rewrite nth_overflow in Hj by exact L; destruct Hj ]. }
        destruct (Tie j Hc E) as ((b & Hb & Lb) & _). rewrite Sb in Hb. injection Hb as <-.
        change 524 with OW.O_BHV. rewrite (op g m Mint32 OW.O_BHV j HG Hgr); [ exact Lb | .. ]; unfold OW.O_BHV, OW.OSZ; cbn [size_chunk]; lia.
  Qed.

  Definition CZ (z : Z) : Prop := oc + 244 <= z < oc + 248.
  (* the ghost across the counter's store *)
  Lemma cnt_mid : v_s st0 = OW.HSTARS -> forall c m g g1, GPo g -> GR g m ->
    Z.of_nat (List.length (filter (PP m) (match Genv.find_symbol G OLP._gObjectListArray with
      | Some la => match OW.ring_i m pool la 6 with Some r => r | None => [] end | None => [] end))) <= c <= 300 -> 1 <= c ->
    Mem.unchanged_on (SK.KA lp [] pool CZ) g g1 -> BhvStep.nvB (NvTab.PVr lp g) g g1 -> Mem.nextblock g1 = Mem.nextblock g ->
    Mem.load Mint32 g1 pool (oc + 244) = Some (Vint (Int.repr (8 - c))) ->
    SK.mid_ok lp bm bc0 oc0 SafeB pool g g1.
  Proof using All.
    intros E0 c m g g1 HG Hgr Bc C1 U NV NB Lc. pose proof HG as (HP & HVg & HX).
    assert (LG : forall ch b z, (b = pool -> z + size_chunk ch <= oc + 244 \/ oc + 248 <= z) -> Mem.load ch g1 b z = Mem.load ch g b z).
    { intros ch b z H. destruct (plt b (Mem.nextblock g)) as [V | V].
      - apply (Mem.load_unchanged_on_1 _ g g1 ch b z U V). intros i Hi. unfold SK.KA. destruct (peq b pool) as [E | N].
        + left. split; [ exact E | ]. unfold CZ. specialize (H E). lia.
        + right. split; [ exact N | ]. intros (x & [] & _).
      - assert (A : forall mm, Mem.nextblock mm = Mem.nextblock g -> Mem.load ch mm b z = None).
        { intros mm E. destruct (Mem.load ch mm b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
          exact (BhvStep.valid_of_load _ _ _ _ _ L). }
        rewrite (A g1 NB), (A g eq_refl). reflexivity. }
    assert (LP : forall ch j off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
              (j <> k \/ off + size_chunk ch <= OW.O_HSCOUNT \/ OW.O_HSCOUNT + 4 <= off) ->
              Mem.load ch g1 pool (j * OW.OSZ + off) = Mem.load ch g pool (j * OW.OSZ + off)).
    { intros ch j off A B D. apply LG. intros _. change OW.O_HSCOUNT with 244 in D. unfold OW.OSZ in *.
      destruct D as [D | D]; [ | lia ]. destruct (Z.lt_trichotomy j k) as [L | [L | L]]; [ lia | destruct (D L) | lia ]. }
    assert (LO : forall b ch z, b <> pool -> Mem.load ch g1 b z = Mem.load ch g b z) by (intros b ch z N; apply LG; intros E; destruct (N E)).
    assert (LS : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id OLP._gObjectPool = false -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z).
    { intros id b Hs N ch z. apply LO. intros ->. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ Hs Hp)). }
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (proj1 (HXr g la rs HX S2 Hr)) as Hin.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hx; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hx)).
    rewrite S2 in Bc. pose proof (SR.t_rings lp pool bcc la k Hp Hbcc S2 g m (proj1 (proj2 Hgr)) VS) as Rm. rewrite Hr in Rm.
    rewrite (ObjLoop.rings_nth _ _ _ _ Rm 6%nat ltac:(unfold OW.NLIST; lia)) in Bc.
    rewrite (filter_ext _ _ (reds_same E0 g m HG Hgr)) in Bc.
    assert (Rx0 : forall s, In s SK.mpc -> OW.runs G pool g k s = false) by exact (SK.rx_S lp pool k st0 OW.HSTARS E0 SK.hs_nsp g HVg).
    assert (Cmd : forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD)).
    { intros i. unfold OW.ld32. rewrite !CM.load_eq. apply LP; unfold OW.O_CMD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia. }
    assert (How1 : OW.obj_w G bm g1).
    { refine (SO.obj_w_star g g1 G pool k LP _ Hp bm _ _ _ _ _ _ How).
      - exists (Int.repr (8 - c)). split; [ exact Lc | ]. rewrite Int.signed_repr; [ lia | ].
        change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
      - intros id b _ Hn Hs. apply (LS id b Hs). destruct (Pos.eqb_spec id OLP._gObjectPool) as [-> | N]; [ vm_compute in Hn; discriminate Hn | reflexivity ].
      - assert (KG' : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z).
        { intros id b I Hs. apply (LS id b Hs). unfold OW.surf_gids, FloorList.part_ids in I. cbn [In] in I.
          destruct I as [<- | [<- | [<- | [<- | []]]]]; vm_compute; reflexivity. }
        assert (KPn : forall Q, Ple (Genv.genv_next G) Q -> forall ch z, Mem.load ch g1 Q z = Mem.load ch g Q z).
        { intros Q HQ ch z. apply LO. intros ->. pose proof (Genv.genv_symb_range _ _ Hp). unfold Plt, Ple in *. lia. }
        intros pool' Sp. rewrite Hp in Sp. injection Sp as <-. split.
        + intros Cso. apply (OW.surf_obj_ok_ext G pool g g1); [ exact KG' | | | exact Cso ].
          * intros Q ? ? HQ _ _ ch z _. exact (KPn Q HQ ch z).
          * intros i j _ Hj.
            assert (Hj' : 35 <= j <= 37)
              by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
            rewrite <- Z.add_assoc. apply LP; unfold OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; cbn [size_chunk]; lia.
        + intros mv. apply (OW.cls_surf_ext G pool g g1 mv KG'). intros Q ? ? HQ _ _ ch z _. exact (KPn Q HQ ch z).
      - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ]. apply (PK.gcell_K g g1); [ | exact Hgc ].
        intros b Hs ch z. apply (LS _ b Hs). vm_compute. reflexivity.
      - intros z _. apply (LS _ bm Hbm_sym). vm_compute. reflexivity.
      - intros s b I Hs. destruct (ObjExit.scr_ids_ne3 s I) as (_ & N2). apply (LS s b Hs). apply Pos.eqb_neq. exact N2.
      - intros la' rs' S2' Hr' ND RC Tie. rewrite S2 in S2'. injection S2' as <-. rewrite Hr in Hr'. injection Hr' as <-.
        refine (SO.rcount_new G pool g g1 k rs c _ _ _ Lc Bc ND RC Tie).
        + intros j id. unfold OW.runs. rewrite Cmd. reflexivity.
        + intros j N. apply LP; [ .. | left; exact N ]; unfold OW.OSZ, OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia.
        + intros j i. apply OW.rc_pend_ext; [ unfold OW.runs; rewrite Cmd; reflexivity | .. ];
            apply LP; unfold OW.O_PARENT, OW.O_FLAGS, OW.O_INTSTAT, OW.OSZ, OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia. }
    split; [ | split; [ | split; [ exact Cmd | split ] ] ].
    - refine (SK.slot_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv [] nil_good pool k Hp Hk g g1 HP
                (fun la' rs' Sl R => proj1 (HXr g la' rs' HX Sl R)) Rx0 _ NV NB _ _ How1).
      + refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (HK & _) _. unfold SK.KA. destruct (peq b pool) as [-> | N]; [ left | right ].
        * split; [ reflexivity | ]. unfold CZ. intros Hz. unfold ObjCreate.KP in HK. unfold OW.OSZ in *.
          destruct HK as [HK | HK]; [ exact (HK eq_refl) | lia ].
        * split; [ exact N | ]. intros (x & [] & _).
      + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        assert (Nk : k <> km).
        { intros <-. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk Lg) as (sm & _ & Es & ((b & Sb & Lb) & _)).
          pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R.
          unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lb in R. unfold OW.sym_is, OW.MARIOS in R.
          rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
        destruct (Kd0 k Hin Nk) as (t & Lt & It & _). exists t.
        split; [ rewrite LP; [ exact Lt | .. ]; unfold O_INTERACT_TYPE, OW.OSZ, OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia | split; [ exact It | ] ].
        destruct (proj1 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) t Lt) as (P1 & P2 & _).
        split; intros E; [ pose proof (P1 E) as R; rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in R
                         | pose proof (P2 E) as R; rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in R ]; discriminate R.
      + intros _ a Ha. assert (Ha' : 35 <= a <= 37) by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        apply LP; unfold OW.OSZ, OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia.
    - intros la' Sl. apply (SO.rings_d g g1 pool k LP). apply PK.ld32_eq. exact (LS _ la' Sl eq_refl).
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
      rewrite (LS _ b Hs eq_refl). reflexivity.
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K. apply LO. exact (StepFree.kb_ne G _ pool Hp eq_refl b K).
  Qed.

  Theorem init_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) init_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (E0 : v_s st0 = OW.HSTARS) by exact (proj1 (ObjFamily.Qfam_tab (v_s st0) st OW.HSTARS ltac:(left; reflexivity) HQ) Es).
    destruct (SK.s_open lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X OW.HSTARS E0 SK.hs_plain st m Es HI) as (Hnb & Hc & g & HG & Hgr).
    assert (Ff : fd = Internal OB.f_bhv_hidden_red_coin_star_init)
      by exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) StarNat.dm_ini bfn fd Hs Hff). subst fd.
    set (J := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
    assert (Jm : J m) by exact (conj Hnb (conj Hc (conj HV (ex_intro _ g (conj HG Hgr))))).
    pose proof HG as (HP & _).
    pose proof HP as (_ & _ & _ & _ & _ & (pool1 & la & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs1 & fs1 & _ & Sl & _ & _ & _ & _ & _ & CC)).
    destruct (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ CC) as ((k2 & _ & (_ & (bl & Sb & _) & _)) & _). clear CC pool1 fl1 gol1 gmo1 sdp1 gdi1 rs1 fs1.
    assert (Npl : pool <> la) by exact (ClearKeep.symne_b _ _ _ _ _ Sl Hp ltac:(vm_compute; reflexivity)).
    assert (Z0 : 0 <= oc) by (unfold OW.OSZ; lia).
    assert (Z1 : oc + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    assert (N12 : ~ In (v_s st0) ObjCensus.live12).
    { rewrite E0. intros I. pose proof hs_n12 as N. assert (E : existsb (Pos.eqb OW.HSTARS) ObjCensus.live12 = true)
        by (apply existsb_exists; exists OW.HSTARS; exact (conj I (Pos.eqb_refl _))). rewrite E in N. discriminate N. }
    destruct (StarCount.init_run lp H12 J go pool oc la bl PP m t m1 vres Hgo Sb Z0 Z1 Npl Jm) as (mA & c & R6 & JA & Rg & Bc & C3 & St).
    { intros bk v mA Sk (bf & fd & t1 & Sf & Fd & Ev).
      rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) LidReal.dm_so bf fd Sf Fd) in Ev.
      refine (proj1 (NS.spawn_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st
                       (ex_intro _ st (conj eq_refl Hst)) HXs (fun g' la' rs' HX' Sl' R' => proj1 (HXr g' la' rs' HX' Sl' R')) _ N12 HXn
                       m k (Int.repr 121) _ bk t1 mA v Jm Hk Sk mk_kid Ev)).
      intros g' g1' U' V'. exact (PostKeep.vo_un lp pool oc g' g1' st0 (RR.Dst0 st0 Hst0) U' V'). }
    { intros mA (_ & HcA & _ & gA & HGA & HgrA).
      destruct (ring6 E0 gA mA la bl HGA HgrA Sl Sb) as (A1 & A2 & rs & _ & A3 & A4 & A5).
      split; [ exact HcA | split; [ exact A1 | split; [ exact A2 | exists (nth 6 rs []); exact (conj A3 (conj A4 A5)) ] ] ]. }
    { exact Hev. }
    destruct JA as (HnA & HcA & HVA & gA & HGA & HgrA).
    assert (NIP : ~ ObjInv.inP st) by (intros (E & _); rewrite Es in E; vm_compute in E; discriminate E).
    pose proof (SK.s_close lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X OW.HSTARS E0 SK.hs_plain st mA gA NIP HnA HcA HGA HgrA) as HIA.
    refine (SK.gen_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv [] nil_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt
              OW.HSTARS E0 SK.hs_plain CZ _ st mA m1 Es Hst HIA HVA _ _ _).
    - unfold CZ. intros; lia.
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St). cbn [size_chunk]. intros i Hi [(_ & N) | (N & _)]; [ apply N; unfold CZ; lia | exact (N eq_refl) ].
    - exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ St I).
    - intros g' g1 HG' Hgr' U' NV' NB' Hgr1. apply (cnt_mid E0 c mA g' g1 HG' Hgr'); [ | lia | exact U' | exact NV' | exact NB' | ].
      + rewrite Sl, Rg. lia.
      + assert (V1 : Mem.valid_block g1 pool) by (unfold Mem.valid_block; rewrite NB'; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g' _ _ (proj1 HG') Hp)).
        pose proof Hgr1 as (_ & Ug & _). rewrite <- (Mem.load_unchanged_on_1 _ g1 m1 Mint32 pool (oc + 244) Ug V1).
        * exact (Mem.load_store_same _ _ _ _ _ _ St).
        * cbn [size_chunk]. intros i Hi. split; [ exact (SK.Npb lp pool bcc Hp Hbcc) | ]. intros (_ & H). unfold OW.O_CMD, OW.O_STK in H. lia.
  Qed.
End INIT.
