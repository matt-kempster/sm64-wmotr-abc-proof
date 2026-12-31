(* StarOw.v -- obj_w across a new oHiddenStarTriggerCounter below 8 in ANY slot k0, the hidden star included: HsKeep.obj_w_hs with
   "k0 is no hidden star" replaced by what obj_w asks of the counter.  bhvHiddenRedCoinStar@2. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area platform_displacement behavior_script interaction debug behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit FieldWin ObjVmSwap HsKeep.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

(* HsKeep.tab_at_hs, with a new counter below 8 *)
Lemma tab_at_star : forall ge pool m m' k,
  (forall id, In id OW.tab_scripts -> OW.runs ge pool m' k id = OW.runs ge pool m k id) ->
  (forall c, In c OW.tab_cells -> c <> (Mint32, OW.O_HSCOUNT) ->
     Mem.load (fst c) m' pool (k * OW.OSZ + snd c) = Mem.load (fst c) m pool (k * OW.OSZ + snd c)) ->
  Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_HSCOUNT)
    \/ (exists c, Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8) ->
  (OW.lid_at ge pool m k -> OW.lid_at ge pool m' k) ->
  OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
Proof.
  intros ge pool m m' k R L [LY | (c & Lc & Rc)] LL H; [ exact (HsKeep.tab_at_hs ge pool m m' k R L (fun _ => LY) LL H) | ].
  unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
  destruct (OW.tab_rows r Hr) as [-> | (Hsr & Hcr & Hfr)]; [ exact (LL H) | ].
  pose proof (R (OW.tr_s r) Hsr) as Rr.
  unfold OW.row_b in *. unfold OW.runs, OW.sym_is in Rr.
  destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |]; [ | reflexivity ].
  destruct (OW.ld32 m' pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H. cbn [negb orb] in H.
  assert (D : r = nth 0 OW.slot_tab OW.LID_ROW \/ ~ In (Mint32, OW.O_HSCOUNT) (OW.tr_cells r)).
  { unfold OW.slot_tab in Hr. destruct Hr as [<- | Hr]; [ left; reflexivity | right ].
    repeat (destruct Hr as [<- | Hr]; [ intros Hc; cbn [OW.tr_cells OW.LID_ROW OW.my_cells In] in Hc;
      repeat (destruct Hc as [E | Hc]; [ vm_compute in E; discriminate E | ]); exact Hc | ]). destruct Hr. }
  destruct D as [-> | N].
  - cbn [nth OW.slot_tab OW.tr_chk OW.tr_cells OW.rd_cells map fst snd OW.hstar_chk] in H |- *. rewrite !CM.load_eq in *.
    pose proof (L (Mint32, OW.O_ACTION) ltac:(left; reflexivity) ltac:(discriminate)) as La. cbn [fst snd] in La. rewrite La, Lc.
    destruct (Mem.load Mint32 m pool (k * OW.OSZ + OW.O_ACTION)) as [[| a | | | |] |]; try discriminate H.
    destruct (Mem.load Mint32 m pool (k * OW.OSZ + OW.O_HSCOUNT)) as [[| c0 | | | |] |]; try discriminate H.
    apply andb_prop in H as [H _]. rewrite H. cbn [andb]. apply Z.ltb_lt. exact Rc.
  - assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
    { unfold OW.rd_cells. apply map_ext_in. intros c0 Hc. rewrite !CM.load_eq. apply (L c0 (Hcr c0 Hc)). intros ->. exact (N Hc). }
    rewrite Ec, (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact H.
Qed.

Section DH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's [244, 248) *)
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ off + size_chunk ch <= OW.O_HSCOUNT \/ OW.O_HSCOUNT + 4 <= off) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* the new counter, below 8 *)
  Hypothesis Nc : exists c, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8.

  Ltac sd := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ off + 4 <= OW.O_HSCOUNT \/ OW.O_HSCOUNT + 4 <= off) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  Lemma hsc_d : forall j, Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT)
    \/ exists c, Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8.
  Proof. intros j. destruct (Z.eq_dec j k0) as [-> | N]; [ right; exact Nc | left; apply Kd; sd ]. Qed.

  Lemma ring_from_d : forall hb, (forall z, OW.ld32 m' hb z = OW.ld32 m hb z) ->
    forall n ho prev cur, OW.ring_from m' pool hb ho prev cur n = OW.ring_from m pool hb ho prev cur n.
  Proof.
    intros hb Kh n. induction n as [| n IH]; intros ho prev cur; cbn [OW.ring_from]; [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho); [ rewrite Kh; reflexivity | ].
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite !ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    destruct (OW.veqb v prev); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma rings_d : forall la, (forall z, OW.ld32 m' la z = OW.ld32 m la z) ->
    OW.rings m' pool la = OW.rings m pool la.
  Proof.
    intros la Kl. unfold OW.rings.
    assert (E : map (OW.ring_i m' pool la) (seq 0 OW.NLIST) = map (OW.ring_i m pool la) (seq 0 OW.NLIST)).
    { apply map_ext. intros i. unfold OW.ring_i. rewrite Kl.
      destruct (OW.ld32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT)); [ | reflexivity ].
      apply ring_from_d; assumption. }
    rewrite E. reflexivity.
  Qed.

  Lemma free_from_d : forall n cur, OW.free_from m' pool cur n = OW.free_from m pool cur n.
  Proof.
    intros n. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
    destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma is_bhv_d' : forall k id, OW.is_bhv ge pool m' k id -> OW.is_bhv ge pool m k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kd in L by sd. exact (conj Hs L). Qed.

  Lemma is_bhv_b_d : forall id k, OW.is_bhv_b ge pool m' id k = OW.is_bhv_b ge pool m id k.
  Proof. intros id k. unfold OW.is_bhv_b. rewrite ld32_d by sd. reflexivity. Qed.

  Lemma script_d : forall k, OW.script_ok ge pool m k -> OW.script_ok ge pool m' k.
  Proof.
    intros k (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)).
  Qed.

  Lemma script12_d : forall k, OW.script12_ok ge pool m k -> OW.script12_ok ge pool m' k.
  Proof.
    intros k (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)).
  Qed.

  Lemma vm_d : forall k, OW.vm_ok ge pool m k -> OW.vm_ok ge pool m' k.
  Proof.
    intros k (st & Hin & (b & Hs & L1) & L2 & F). exists st.
    pose proof (PK.vm_depth st Hin) as Dp.
    split; [ exact Hin | split; [ exists b; rewrite Kd by sd; exact (conj Hs L1) | split ] ].
    - rewrite Kd by sd. exact L2.
    - intros n f Hn. pose proof (F n f Hn) as Fn.
      assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
      rewrite Kd by sd. exact Fn.
  Qed.

  Lemma vm_at_d : forall k st, In st BhvVM.vm_tab -> OW.vm_at ge pool m k st -> OW.vm_at ge pool m' k st.
  Proof.
    intros k st Hin ((b & Hs & L1) & L2 & F).
    pose proof (PK.vm_depth st Hin) as Dp.
    split; [ exists b; rewrite Kd by sd; exact (conj Hs L1) | split ].
    - rewrite Kd by sd. exact L2.
    - intros n f Hn. pose proof (F n f Hn) as Fn.
      assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
      rewrite Kd by sd. exact Fn.
  Qed.

  Lemma sp_vm_d : forall k, OW.sp_vm ge pool m k -> OW.sp_vm ge pool m' k.
  Proof. intros k (st & Hin & Hsp & V). exists st. exact (conj Hin (conj Hsp (vm_at_d k st Hin V))). Qed.

  Lemma act_d : forall k, OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k H bh t Hin Hb. destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma kind_d : forall k, OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
    exists t.
    split; [ rewrite Kd by sd; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
    - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
      exists base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite Kd by sd. exact (conj Hy L).
    - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite !Kd by sd. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.

  (* the hidden star's counter: a slot with oBehavior = the star runs it
     (hs_tie), so it is not k0 *)
  Lemma red_d : forall k, (OW.is_bhv ge pool m k OW.HSTARS -> OW.runs ge pool m k OW.HSTARS = true) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k T (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb. pose proof (is_bhv_d' k _ Hb) as Hb0. destruct (R Hb0) as (c & Lc & Rc).
      destruct (hsc_d k) as [E | E]; [ exists c; rewrite E; exact (conj Lc Rc) | exact E ].
  Qed.

  Lemma sdyn_d : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof. intros k. unfold OW.sdyn. rewrite !runs_d. reflexivity. Qed.

  Lemma coll_set_d : forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros k. apply (OW.coll_set_ext ge pool m m' k); apply Kd; sd.
  Qed.

  Lemma can_traj_d : forall k, OW.can_traj ge pool m k -> OW.can_traj ge pool m' k.
  Proof.
    intros k. apply (OW.can_traj_eq ge pool m m' k).
    - intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
      unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
      apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; sd.
    - apply ld32_d; sd.
  Qed.

  Lemma lid_at_d : forall k, OW.lid_at ge pool m k -> OW.lid_at ge pool m' k.
  Proof.
    intros k. apply (OW.lid_at_eq ge pool m m' k).
    - apply ld32_d; sd.
    - intros c Hc. unfold OW.lid_cells in Hc. cbn [In] in Hc.
      repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd]; apply Kd; sd | ]). destruct Hc.
  Qed.

  (* coin #2: its cells are off the hole; its parent's counter is a
     hidden-star slot's *)
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S).
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ rewrite Kd by sd; exact F | rewrite Kd by sd; exact S ].
  Qed.

  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  (* THE KEEPER: DK's (StoreKeeps.obj_w_deact) with the hole at the counter *)
  Theorem obj_w_star : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    PK.surf_keep m m' ge ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> NoDup (concat rs) ->
       OW.rcount_ok ge pool m rs -> OW.rc_tie ge pool m rs -> OW.rcount_ok ge pool m' rs) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KC Kbm KSc HRC
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    assert (Kl := K object_list_processor._gObjectListArray la ltac:(iow) ltac:(vm_compute; reflexivity) S2).
    assert (Kf := K object_list_processor._gFreeObjectList fl ltac:(iow) ltac:(vm_compute; reflexivity) S3).
    assert (Kg := K object_list_processor._gObjectLists gol ltac:(iow) ltac:(vm_compute; reflexivity) S4).
    assert (Km := K object_list_processor._gMarioObject gmo ltac:(iow) ltac:(vm_compute; reflexivity) S5).
    assert (Ks := K debug._sDebugPage sdp ltac:(iow) ltac:(vm_compute; reflexivity) S6).
    assert (Kdg := K debug._gDebugInfo gdi ltac:(iow) ltac:(vm_compute; reflexivity) S7).
    exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
    refine (conj Hpool (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 _))))))).
    destruct C as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
    pose proof Cc2 as (_ & _ & _ & _ & Tie).
    assert (KG : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
               forall b, Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
      by (intros id Hin Hn b Hs; exact (K id b Hin Hn Hs)).
    constructor.
    - rewrite Kg. exact Cg.
    - rewrite (rings_d la (PK.ld32_eq m m' la Kl)). exact Cr.
    - unfold OW.free_list in *. rewrite (PK.ld32_eq m m' fl Kf).
      destruct (OW.ld32 m fl OW.O_NEXT); [ | discriminate Cf ].
      rewrite free_from_d. exact Cf.
    - exact Cp.
    - intros k Hk. rewrite Kd by sd. exact (Cfo k Hk).
    - destruct Cm as (k & Hk & Lg & Lb & Kd').
      exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split ] ].
      + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
      + intros j Hj Ne. exact (kind_d j (Kd' j Hj Ne)).
    - intros k Hk. exact (script_d k (Cs k Hk)).
    - intros k Hk. exact (act_d k (Ca k Hk)).
    - intros k Hk. exact (red_d k (Tie k Hk) (Crd k Hk)).
    - destruct Cdb as (Cd1 & Cd2). split; [ rewrite Ks; exact Cd1 | ].
      apply (OW.dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb.
      exact (K debug._gDebugInfoFlags b PK.dflags_in_ow ltac:(vm_compute; reflexivity) Sb _ _).
    - intros z Hz. assert (Hz' := ObjVmSwap.in4_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')). exact (Cst z Hz).
    - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j Hj. rewrite (K object_list_processor._sObjectListUpdateOrder b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j Hj).
    - intros k Hk. exact (script12_d k (Cd12 k Hk)).
    - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j id Hj. rewrite (K behavior_script._BehaviorCmdTable b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j id Hj).
    - intros k Hk. exact (vm_d k (Cvm k Hk)).
    - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
      assert (Kc : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 forall ch v, OW.gcell ge id ch v m -> OW.gcell ge id ch v m')
        by (intros id Hin Hn ch v; apply (PK.gcell_K m m'); exact (KG id Hin Hn)).
      split; [ | split; [ | split; [ | split ] ] ];
        (apply Kc; [ iow | vm_compute; reflexivity | assumption ]).
    - exact (proj1 (KS pool Hpool) Cso).
    - destruct Cco as (C1 & C2).
      assert (Ef : forall id, filter (OW.is_bhv_b ge pool m' id) (concat rs) = filter (OW.is_bhv_b ge pool m id) (concat rs))
        by (intros id; apply filter_ext; intros k; exact (is_bhv_b_d id k)).
      split; [ rewrite Ef; exact C1 | rewrite Ef; exact C2 ].
    - exact (KC Cctr).
    - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
      assert (Kme : forall id l, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
      { intros id l Hin Hn (b & Hs & L). exists b. split; [ exact Hs | ].
        intros j x Hj. rewrite (KG id Hin Hn b Hs). exact (L j x Hj). }
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros i k Hk. rewrite sdyn_d. exact (T1 i k Hk).
      + intros i k Hi Hk. rewrite !runs_d. exact (T2 i k Hi Hk).
      + rewrite (map_ext _ _ sdyn_d). exact T3.
      + intros k Hk. exact (coll_set_d k (T4 k Hk)).
      + apply Kme; [ iow | vm_compute; reflexivity | exact T5 ].
      + apply Kme; [ iow | vm_compute; reflexivity | exact T6 ].
    - exact (OW.scr_ok_ext ge m m' (fun s b H => KSc s b (in_or_app _ _ _ (or_introl H))) Cscr).
    - (* Mario's flags, command and stack: off the hole *)
      intros k Hk Lg. rewrite Km in Lg.
      destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
      split; [ exists f; rewrite Kd by sd; exact (conj Lf Ef) | exists b; split; [ exact Sb | split ] ].
      + exists o. rewrite Kd by sd. exact Lc.
      + intros d n Ld Hn. rewrite Kd in Ld by sd.
        pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *.
        rewrite !Kd by sd. exact Hs.
    - intros j Hj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t.
      split; [ rewrite Kd by sd; exact Lt | split ].
      + intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o.
        split; [ rewrite Kd by sd; exact Lr | ].
        destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ | exact Hin ] ].
        apply (PK.gcell_K m m'); [ | exact Hg ].
        apply (KG surface_load._sSurfaceNodePool); [ iow | vm_compute; reflexivity ].
      + intros Et. destruct (R2 Et) as (b & o & Lr & Hor). exists b, o.
        rewrite Kd by sd. exact (conj Lr Hor).
    - intros bpg Hbpg. destruct (Cgfx bpg Hbpg) as (G1 & G2).
      assert (Kb := KG area._gObjParentGraphNode ltac:(iow) ltac:(vm_compute; reflexivity) bpg Hbpg).
      split.
      + intros k Hk. destruct (G1 k Hk) as (P1 & P2 & P3).
        unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT in *. rewrite !Kd by sd. exact (conj P1 (conj P2 P3)).
      + rewrite !Kb. exact G2.
    - intros z v Hz L. assert (Hz' := ObjVmSwap.msurf_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')) in L.
      destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
      exists b, o. split; [ exact E | ]. intros P so (s & Ss & Ls). apply (Hs P so). exists s. split; [ exact Ss | ].
      rewrite <- Ls. symmetry.
      apply (KG surface_load._sSurfacePool); [ iow | vm_compute; reflexivity | exact Ss ].
    - destruct Cpar as (P1 & P2). split.
      + intros k Hk. unfold OW.O_PARENT in *. rewrite Kd by sd. exact (P1 k Hk).
      + intros k id Hk Hid Hr. rewrite runs_d in Hr. unfold OW.O_PARENT in *. rewrite Kd by sd.
        exact (P2 k id Hk Hid Hr).
    - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      exists st. exact (conj Hin (conj Hs (vm_at_d k st Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (H1 & H2). exact (KG t H1 H2 b Hs).
    - destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. rewrite Kd in L by sd. exact (sp_vm_d k (T1 k t Hk L Ht)).
      + apply (ObjVmSwap.cls_surf_mv ge pool m' m m' sp_vm_d). exact (proj2 (KS pool Hpool) m T2).
    - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
      intros p b Hp Hs.
      assert (A : forallb (fun t => existsb (Pos.eqb t) PK.ow_ids && negb (existsb (Pos.eqb t) PK.ow_xc)) OW.dparams = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
      apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
    - intros k Hk. destruct (Cnco k Hk) as (n0 & Ln & Rn). exists n0.
      rewrite Kd by sd. exact (conj Ln Rn).
    - intros k Hk Lg i Hi. rewrite Km in Lg. destruct (Cmco k Hk Lg i Hi) as (v1 & Lv & Sv).
      exists v1. rewrite <- !Z.add_assoc in Lv |- *. rewrite Kd by sd. exact (conj Lv Sv).
    - destruct Ctie as (T1 & T3). split.
      + intros k bh Hk Hb Hi. exact (sp_vm_d k (T1 k bh Hk Hb (is_bhv_d' k bh Hi))).
      + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_vm_d k Sk).
        * exact (OW.pc_run_ext ge pool m m' k (fun id _ => runs_d k id) Pk).
    - intros k Hk.
      apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id)); [ | | exact (can_traj_d k) | | exact (Cpin k Hk) ].
      3: { apply (tab_at_star ge pool m m' k (fun id _ => runs_d k id)).
           - intros c Hc Nq. unfold OW.tab_cells in Hc. cbn [In] in Hc.
             repeat (destruct Hc as [<- | Hc]; [ first [ exfalso; exact (Nq eq_refl) | cbn [fst snd]; apply Kd; sd ] | ]).
             destruct Hc.
           - exact (hsc_d k).
           - exact (lid_at_d k). }
      + intros ch off Hoff Hch.
        assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
        unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
        apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
      + apply (OW.can_pin_eq ge pool m m' k); [ apply ld32_d; sd | apply Kd; sd ].
    - (* coin #2 (its parent's counter: a hidden-star slot), the count (hidden-star
         slots), the tie, the hidden star (off the hole) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             apply (OW.hsl_at_ext ge pool m m' j); [ apply runs_d | apply Kd; sd .. | exact Cj ].
           - apply (OW.hs_tie_same ge pool m m' rs).
             + intros j. apply runs_d.
             + intros j _. apply Kd; sd. }
      3: { apply (OW.rc_tie_ext ge pool m m' rs rs). intros j Hj.
           split; [ exact Hj | split; [ apply runs_d | split; [ apply Kd; sd | exact (fun H => H) ] ] ]. }
      2: { intros RC0. assert (ND : NoDup (concat rs)) by (destruct Cp as (ND & _); exact (NoDup_app_remove_r _ _ ND)). exact (HRC la rs S2 Cr ND RC0 (proj1 (proj2 (proj2 Cc2)))). }
      intros c Hc Cc. exact (conj Hc (coin2_at_d c Cc)).
    - (* BHV (2026-12-24): oBehavior, field 524 *)
      apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kd; sd ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - (* MC2 (2026-12-24): the list cells, the scripts and a red coin's position *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + apply OW.lst_same; [ intros k i _ Hi; rewrite <- !Z.add_assoc; apply Kd; sd | intros k _; unfold OW.O_NCOLL; apply Kd; sd ].
      + intros j s0 _ _ R. rewrite (runs_d j s0) in R. split; [ exact R | apply Kd; sd ].
      + apply OW.pty_same; intros j; apply Kd; sd.
    - (* FLG (2026-12-25): oFlags, field 1 *)
      intros k Hk. apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; split; apply Kd; sd | exact (Cfl k Hk) ].
      intros s _ R. rewrite (runs_d k s) in R. exact R.
    - (* NODE24 (2026-12-26): bytes 0-1 *)
      apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    - (* PCA (2026-12-27): the scripts and the activeFlags cell *)
      apply (OW.pca_ok_ext ge pool m m' rs rs); [ | exact Cpca ]. intros k Hk P.
      split; [ exact Hk | split; [ exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_d k id)) P) | apply Kd; sd ] ].
    - (* FIX (2026-12-28): the scripts, the angle velocities, oBehavior, the parent, the scale *)
      apply (OW.fix_ext ge pool m m' rs); [ | | | | | | exact Cfix ].
      + intros k id _. apply runs_d.
      + intros k _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + intros k. apply Kd; sd.
      + intros k. apply Kd; sd.
      + intros k _. unfold OW.O_SCALEY. apply Kd; sd.
      + intros k _. apply (OW.sink_at_ext ge pool m m' k); [ intros s _; apply runs_d | intros s _ _; split; [ | split ]; apply Kd; sd ].
  Qed.
End DH.

(* ---- the count after the init: 8 minus at least the pending coins ---- *)
Lemma filter_nth_concat : forall (P : Z -> bool) (rs : list (list Z)) i, (forall k, In k (concat rs) -> P k = true -> In k (nth i rs [])) ->
  NoDup (concat rs) -> (List.length (filter P (concat rs)) <= List.length (filter P (nth i rs [])))%nat.
Proof.
  intros P rs i H ND. apply NoDup_incl_length; [ apply NoDup_filter; exact ND | ].
  intros k Hk. apply filter_In in Hk as (Hk & E). apply filter_In. exact (conj (H k Hk E) E).
Qed.
Lemma rcount_new : forall ge pool m m' k0 rs c,
  (forall j id, OW.runs ge pool m' j id = OW.runs ge pool m j id) ->
  (forall j, j <> k0 -> Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT)) ->
  (forall j k, OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k) ->
  Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_HSCOUNT) = Some (Vint (Int.repr (8 - c))) ->
  Z.of_nat (List.length (filter (fun k => OW.runs ge pool m k OW.REDS) (nth 6 rs []))) <= c <= 300 ->
  NoDup (concat rs) -> OW.rcount_ok ge pool m rs -> OW.rc_tie ge pool m rs -> OW.rcount_ok ge pool m' rs.
Proof.
  intros ge pool m m' k0 rs c R L P Lc Bc ND C T j c1 Hj Rj Lj. rewrite R in Rj.
  assert (E : OW.rc_cnt ge pool m' rs j = OW.rc_cnt ge pool m rs j).
  { unfold OW.rc_cnt. f_equal. f_equal. apply filter_ext. intros k. apply P. }
  rewrite E. destruct (Z.eq_dec j k0) as [-> | N]; [ | rewrite (L j N) in Lj; exact (C j c1 Hj Rj Lj) ].
  assert (C0 : 0 <= c <= 300) by (destruct Bc as (Bc1 & Bc2); split; [ exact (Z.le_trans _ _ _ (Nat2Z.is_nonneg _) Bc1) | exact Bc2 ]).
  assert (Lj' : c1 = Int.repr (8 - c)) by congruence. subst c1.
  assert (Sg : Int.signed (Int.repr (8 - c)) = 8 - c).
  { apply Int.signed_repr. clear - C0. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia. }
  rewrite Sg.
  assert (A : (List.length (filter (OW.rc_pend ge pool m k0) (concat rs)) <= List.length (filter (fun k => OW.runs ge pool m k OW.REDS) (concat rs)))%nat).
  { apply OW.filter_len_mono. intros k _ E1. unfold OW.rc_pend in E1. apply andb_prop in E1 as [E1 _]. exact E1. }
  pose proof (filter_nth_concat (fun k => OW.runs ge pool m k OW.REDS) rs 6%nat (fun k Hk E1 => proj2 (T k Hk E1)) ND) as B.
  unfold OW.rc_cnt. lia.
Qed.
