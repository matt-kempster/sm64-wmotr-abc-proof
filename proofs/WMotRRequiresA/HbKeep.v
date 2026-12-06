(* ======================================================================= *)
(* HbKeep.v -- a store into an object's hitbox radius / height keeps the   *)
(* objects phase's invariant (GOAL 2 objects, 2026-12-06, M20).            *)
(*                                                                         *)
(* THE STORE: one non-pointer 4-byte value into slot k0's [504, 512)       *)
(* (hitboxRadius @504, hitboxHeight @508).  Its script writer is           *)
(* SET_HITBOX (BhvStep.hb_keep): two stores, radius then height, of the    *)
(* script's s16 halves.  Its reachable words (section 4, vm): bhvMario     *)
(* word 4 (37, 160), bhvCannon word 8 (150, 150), bhvHidden1UpInPole-      *)
(* Trigger word 2 (100, 100), bhvBobombBuddyOpensCannon word 7 (100, 60),  *)
(* and bhvPoleGrabbing word 3 (80, 1500, in the pole window ObjInv.Wp,     *)
(* PROVED in ObjRows.t_hb).  This file covers every slot NOT running        *)
(* bhvMario (whose own slot PhiW frames whole: ObjRows.hbm_keep).          *)
(*                                                                         *)
(* What reads [504, 512):                                                  *)
(*   - obj_w: kind_ok's pole clause (hitboxHeight = top - base, when the   *)
(*     slot's interact type is INTERACT_POLE) and the slot table's row 4   *)
(*     (a bhvMario slot's hitboxHeight).  k0 runs neither bhvPoleGrabbing  *)
(*     (so pin_at makes its type not POLE, Ht) nor bhvMario (Rm).          *)
(*   - PhiW: a collided object's pole cells (not k0: type not POLE), the   *)
(*     used pole's (low_pole_obj; k0 is no used pole: a bhvCannon slot's   *)
(*     oPosY is a cannon seat, can_not_low; any other k0 runs no special   *)
(*     script, and usedObj does, ObjWorld.tie_ok) and Mario's slot (not    *)
(*     k0, Rm).                                                            *)
(* obj_w_hb: obj_w across any change confined to k0's [504, 512).          *)
(* hb_pc: ClearKeep.Pc across one such store.                              *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area platform_displacement behavior_script interaction debug behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit FieldWin ObjVmSwap ObjInv.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

(* the slot table with the hitbox-height cell kept only at a bhvMario slot
   (ObjWorld.tab_at_scr_my's shape, row 4's height cell instead of oPosY) *)
Lemma tab_at_hb : forall ge pool m m' k,
  (forall id, In id OW.tab_scripts -> OW.runs ge pool m' k id = OW.runs ge pool m k id) ->
  (forall c, In c OW.tab_cells -> c <> (Mfloat32, HITBOX_H_OFF) ->
     Mem.load (fst c) m' pool (k * OW.OSZ + snd c) = Mem.load (fst c) m pool (k * OW.OSZ + snd c)) ->
  (OW.runs ge pool m k OW.MARIOS = true ->
     Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_H_OFF)) ->
  (OW.lid_at ge pool m k -> OW.lid_at ge pool m' k) ->
  OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
Proof.
  intros ge pool m m' k R L LY LL H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr.
  specialize (H r Hr). destruct (OW.tab_rows r Hr) as [-> | (Hsr & Hcr & Hfr)]; [ exact (LL H) | ].
  assert (Ec : OW.runs ge pool m k (OW.tr_s r) = true ->
            OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
  { intros Rm. unfold OW.rd_cells. apply map_ext_in. intros [ch off] Hc. rewrite !CM.load_eq.
    destruct (chunk_eq ch Mfloat32) as [-> | N1];
      [ destruct (Z.eq_dec off HITBOX_H_OFF) as [-> | N2] | ].
    2: exact (L _ (Hcr _ Hc) (fun E => N2 (f_equal snd E))).
    2: exact (L _ (Hcr _ Hc) (fun E => N1 (f_equal fst E))).
    cbn [fst snd]. apply LY. unfold OW.slot_tab in Hr.
    destruct Hr as [<- | [<- | [<- | [<- | []]]]].
    - exfalso. cbn [OW.tr_cells In] in Hc.
      repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. cbn [OW.tr_cells In] in Hc.
      repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. unfold OW.tab_scripts in Hsr. cbn [OW.tr_s OW.LID_ROW In] in Hsr.
      repeat (destruct Hsr as [E | Hsr]; [ vm_compute in E; discriminate E | ]). exact Hsr.
    - exact Rm. }
  pose proof (R (OW.tr_s r) Hsr) as Rr.
  unfold OW.row_b in *. unfold OW.runs, OW.sym_is in Rr, Ec.
  destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |]; [ | reflexivity ].
  destruct (OW.ld32 m' pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H, Ec. cbn [negb orb] in H.
  rewrite (Ec eq_refl), (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact H.
Qed.

(* ---------------------------------------------------------------------- *)
(* 1. obj_w across a change of slot k0's [504, 512)                       *)
(* ---------------------------------------------------------------------- *)
Section DB.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's [504, 512) *)
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ off + size_chunk ch <= 504 \/ 512 <= off) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* k0 runs no bhvMario (row 4), and its interact type is not POLE *)
  Hypothesis Rm : OW.runs ge pool m k0 OW.MARIOS = false.
  Hypothesis Htp : forall t, Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.

  Ltac sd := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ off + 4 <= 504 \/ 512 <= off) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  (* the counter: off the hole *)
  Lemma hsc_d : forall j,
    Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT).
  Proof. intros j. apply Kd; sd. Qed.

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
    - intros E. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exfalso; exact (Htp t Lt E) | ].
      destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
      exists base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite Kd by sd. exact (conj Hy L).
    - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite !Kd by sd. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.

  Lemma red_d : forall k, OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb. pose proof (is_bhv_d' k _ Hb) as Hb0. destruct (R Hb0) as (c & Lc & Rc). exists c.
      rewrite (hsc_d k). exact (conj Lc Rc).
  Qed.

  Lemma sdyn_d : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof. intros k. unfold OW.sdyn. rewrite !runs_d. reflexivity. Qed.

  Lemma coll_pin_d : forall k, OW.coll_pin ge pool m k -> OW.coll_pin ge pool m' k.
  Proof.
    intros k (C1 & C2). unfold OW.coll_pin. rewrite !runs_d.
    rewrite (Kd Mint32 k OW.O_COLL) by sd. exact (conj C1 C2).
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
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S & P).
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ rewrite Kd by sd; exact F | split; [ rewrite Kd by sd; exact S | ] ].
    unfold OW.coin2_par in *. rewrite (Kd Mint32 k OW.O_PARENT) by sd.
    destruct P as [P | (j & c & Hj & Lj & Rj & Cj & Hc)]; [ left; exact P | right ].
    exists j, c. rewrite runs_d, (hsc_d j). exact (conj Hj (conj Lj (conj Rj (conj Cj Hc)))).
  Qed.

  (* the count: read at hidden-star slots only *)
  Lemma rcount_d : forall rs, OW.rcount_ok ge pool m rs -> OW.rcount_ok ge pool m' rs.
  Proof.
    intros rs C j c Hj Rj Lj. rewrite runs_d in Rj. rewrite (hsc_d j) in Lj.
    pose proof (C j c Hj Rj Lj) as Hc. unfold OW.rc_cnt in *.
    assert (L : (List.length (filter (OW.rc_pend ge pool m' j) (concat rs))
                 <= List.length (filter (OW.rc_pend ge pool m j) (concat rs)))%nat).
    { apply OW.filter_len_mono. intros k _ E.
      rewrite (OW.rc_pend_ext ge pool m m' j k (runs_d k OW.REDS)) in E by (apply Kd; sd). exact E. }
    lia.
  Qed.

  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  (* THE KEEPER: DK's (StoreKeeps.obj_w_deact) with the hole at the hitbox *)
  Theorem obj_w_hb : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    PK.surf_keep m m' ge ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KC Kbm KSc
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
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2].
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
    - intros k Hk. exact (red_d k (Crd k Hk)).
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
    - destruct Csp as (P & HP & G1 & G2 & G3 & G4 & G5). exists P. split; [ exact HP | ].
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
      + intros k Hk. exact (coll_pin_d k (T4 k Hk)).
      + apply Kme; [ iow | vm_compute; reflexivity | exact T5 ].
      + apply Kme; [ iow | vm_compute; reflexivity | exact T6 ].
    - exact (OW.scr_ok_ext ge m m' KSc Cscr).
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
        destruct Hor as [Hor | (Hg & Hin)]; [ left; exact Hor | right; split; [ | exact Hin ] ].
        apply (PK.gcell_K m m'); [ | exact Hg ].
        apply (KG surface_load._sSurfacePool); [ iow | vm_compute; reflexivity ].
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
      exists b, o. split; [ exact E | ]. intros P (s & Ss & Ls). apply Hs. exists s. split; [ exact Ss | ].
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
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk). exists k. split; [ exact Rk | split ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_vm_d k Sk).
    - intros k Hk.
      apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id)); [ | | exact (can_traj_d k) | | exact (Cpin k Hk) ].
      3: { apply (tab_at_hb ge pool m m' k (fun id _ => runs_d k id)).
           - intros c Hc Nc. unfold OW.tab_cells in Hc. cbn [In] in Hc.
             repeat (destruct Hc as [<- | Hc]; [ first [ exfalso; exact (Nc eq_refl) | cbn [fst snd]; apply Kd; sd ] | ]).
             destruct Hc.
           - intros R. assert (Nk : k <> k0) by (intros ->; rewrite Rm in R; discriminate R). apply Kd; sd.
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
      2: exact (rcount_d rs).
      intros c Hc Cc. exact (conj Hc (coin2_at_d c Cc)).
  Qed.
End DB.

(* ---------------------------------------------------------------------- *)
(* 2. A cannon seat is no low pole (vm over the level data)               *)
(* ---------------------------------------------------------------------- *)
Lemma can_low_b :
  forallb (fun y => forallb (fun bt => negb (Z.leb (snd bt + 160) 2424)
                                       || negb (OW.veqb (f32z (y - CANNON_SEAT)) (f32z (fst bt))))
                     wmotr_pole_list) wmotr_cannon_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma can_not_low : forall m b o, cannon_obj_ok m b o -> low_pole_obj m b o -> False.
Proof.
  intros m b o (y & Hy & L) (base & top & Hin & Ht & L1 & _).
  rewrite L in L1. assert (E : f32z (y - CANNON_SEAT) = f32z base) by congruence.
  pose proof can_low_b as A. rewrite forallb_forall in A. specialize (A y Hy).
  rewrite forallb_forall in A. specialize (A (base, top) Hin). cbn [fst snd] in A.
  assert (E1 : Z.leb (top + 160) 2424 = true) by (apply Z.leb_le; exact Ht).
  rewrite E1, E in A. unfold OW.veqb in A. destruct (Val.eq (f32z base) (f32z base)) as [_ | N].
  - cbn in A. discriminate A.
  - exact (N eq_refl).
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. ClearKeep.Pc across the store                                       *)
(* ---------------------------------------------------------------------- *)
Section HB.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation u := Ptrofs.unsigned.
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).

  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variables (g m1 : mem) (ch : memory_chunk) (v : val).
  Hypothesis Hch : size_chunk ch = 4.
  Hypothesis Hv : BhvStep.cvok (fun _ => False) ch v.
  Variable z0 : Z.
  Hypothesis Hz0 : k0 * OW.OSZ + 504 <= z0 /\ z0 + 4 <= k0 * OW.OSZ + 512.
  Hypothesis S : Mem.store ch g pool z0 v = Some m1.

  Lemma LO : forall ch' b z, b <> pool -> Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros ch' b z N. exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl N)). Qed.

  Lemma LOs : forall id b ch' z, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros id b ch' z Hs N. apply LO. exact (ObjExit.SNE lp _ _ _ _ Hs Hpool N). Qed.

  (* a cell of slot j, off k0's [504, 512) *)
  Lemma LPw : forall ch' z j, j * OW.OSZ <= z -> z + size_chunk ch' <= j * OW.OSZ + OW.OSZ ->
    (j <> k0 \/ z + size_chunk ch' <= k0 * OW.OSZ + 504 \/ k0 * OW.OSZ + 512 <= z) ->
    Mem.load ch' m1 pool z = Mem.load ch' g pool z.
  Proof.
    intros ch' z j A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
    pose proof (size_chunk_pos ch'). pose proof Hz0. unfold OW.OSZ in *.
    destruct (Z.lt_trichotomy j k0) as [L | [<- | L]]; [ left; nia | | right; nia ].
    destruct C as [C | [C | C]]; [ exfalso; exact (C eq_refl) | left; lia | right; lia ].
  Qed.

  Lemma LPs : forall ch' k off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (k <> k0 \/ off + size_chunk ch' <= 504 \/ 512 <= off) ->
    Mem.load ch' m1 pool (k * OW.OSZ + off) = Mem.load ch' g pool (k * OW.OSZ + off).
  Proof.
    intros ch' k off A B C. apply (LPw ch' _ k); [ lia | lia | ].
    destruct (Z.eq_dec k k0) as [-> | Nk]; [ right | left; exact Nk ].
    destruct C as [C | C]; [ exfalso; exact (C eq_refl) | lia ].
  Qed.

  Lemma NV : BhvStep.nvB (fun _ => False) g m1.
  Proof. exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S Hv). Qed.

  Lemma NB : Mem.nextblock m1 = Mem.nextblock g.
  Proof. exact (Mem.nextblock_store _ _ _ _ _ _ S). Qed.

  Lemma Hbc_bm : bc <> bm.
  Proof. apply (ObjExit.SNE lp _ _ _ _ Hbc_sym Hbm_sym). vm_compute. discriminate. Qed.

  Lemma LObm : forall ch' z, Mem.load ch' m1 bm z = Mem.load ch' g bm z.
  Proof. intros ch' z. apply (LOs _ _ ch' z Hbm_sym). vm_compute. discriminate. Qed.

  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof.
    intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.OSZ, OW.NSLOT in *.
    change Ptrofs.max_unsigned with 4294967295; lia.
  Qed.

  (* k0's cells PhiW reads of a collided / used object, but the height:
     off the store *)
  Ltac lk := apply LPs; unfold O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, OW.OSZ, RAW_OFF;
    cbn [size_chunk]; lia.

  Lemma can1 : cannon_obj_ok g pool (k0 * OW.OSZ) -> cannon_obj_ok m1 pool (k0 * OW.OSZ).
  Proof.
    intros (y & Hy & L). exists y. split; [ exact Hy | ].
    assert (E1 : Mem.load Mfloat32 m1 pool (k0 * OW.OSZ + O_POSY) = Mem.load Mfloat32 g pool (k0 * OW.OSZ + O_POSY)) by lk.
    rewrite E1. exact L.
  Qed.

  (* a collided k0: its type is not POLE (the caller's Ht), so only its
     interact type and, for a cannon base, oPosY are read *)
  Lemma coll1 : forall co, u co = k0 * OW.OSZ ->
    (forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
       Int.unsigned t <> INTERACT_POLE) ->
    coll_obj_ok g (Vptr pool co) -> coll_obj_ok m1 (Vptr pool co).
  Proof.
    intros co Eq Ht (b & o & t & E & Lt & Hin & Hp & Hc). injection E as <- <-.
    exists pool, co, t. split; [ reflexivity | ]. rewrite Eq in *.
    assert (E1 : Mem.load Mint32 m1 pool (k0 * OW.OSZ + O_INTERACT_TYPE)
                 = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)) by lk.
    split; [ rewrite E1; exact Lt | ].
    split; [ exact Hin | split ].
    - intros Et. exfalso. exact (Ht t Lt Et).
    - intros Et. exact (can1 (Hc Et)).
  Qed.

  Section PC.
    Hypothesis Hg : Pc g.

  Lemma ok1 : mem_ok_lp bm MWF m1.
  Proof.
    destruct Hg as ((Hv0 & Hnt & M) & _).
    split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ Hv0) | split ].
    - intros v1 L. rewrite LObm in L. exact (Hnt v1 L).
    - apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm g m1 (fun b H => Mem.store_valid_block_1 _ _ _ _ _ _ S b H));
        [ | | | exact M ].
      + intros v1 L. rewrite LObm in L. exact (mwf_real_inp lp bm bc oc0 SafeB g M v1 L).
      + intros ch1 x ofs v1 Hx L.
        destruct Hx as [ (-> & _) | [ -> | [ H | [ H | [ H | [ (gid & Hk & H) | H ] ] ] ] ] ].
        * rewrite LObm in L. exact L.
        * rewrite (LOs _ _ _ _ Hbc_sym) in L by (vm_compute; discriminate). exact L.
        * rewrite (LOs _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
        * rewrite (LOs _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
        * rewrite (LOs _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
        * assert (A2 : gid <> OLP._gObjectPool) by (intros ->; vm_compute in Hk; discriminate Hk).
          rewrite (LOs _ _ _ _ H A2) in L. exact L.
        * rewrite (LOs _ _ _ _ H) in L by (vm_compute; discriminate). exact L.
      + apply (BhvStep.closed_nvB SafeB (fun _ => False) g m1 NV (fun b F => False_ind _ F)).
        * intros b Hb. exact (mwf_real_safe_valid lp bm bc oc0 SafeB g M b Hb).
        * intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' M Hb L).
  Qed.

  Lemma ad1 : a_down_real bm m1 = false.
  Proof.
    destruct Hg as (Ok & _ & HD & _). pose proof Ok as (_ & _ & HM). pose proof HM as (_ & _ & R2 & _).
    rewrite <- HD. unfold a_down_real. rewrite (LObm Mptr 156).
    destruct (Mem.load Mptr g bm 156) as [v1 |] eqn:E; [ | reflexivity ].
    destruct v1; try reflexivity.
    destruct (R2 _ _ eq_refl) as (-> & _).
    rewrite (LOs _ _ _ _ Hbc_sym); [ reflexivity | vm_compute; discriminate ].
  Qed.

  (* the angle velocities (276..288) are off the store *)
  Lemma ps1 : PlatformKeep.plat_still lp m1.
  Proof.
    destruct Hg as (_ & _ & _ & Hst & _).
    intros bp v1 Hbp Hl0.
    rewrite LO in Hl0 by exact (ObjExit.SNE lp _ _ _ _ Hbp Hpool ltac:(vm_compute; discriminate)).
    destruct (Hst bp v1 Hbp Hl0) as [Hzz | (pb & po & -> & Hpb0 & Hk0' & Hal)]; [ left; exact Hzz | right ].
    rewrite Hpool in Hpb0. injection Hpb0 as <-.
    exists pool, po. split; [ reflexivity | split; [ exact Hpool | split; [ | exact Hal ] ] ].
    intros kk Hkk. destruct Hal as (j & Hj & Ej).
    assert (Hkr : 35 <= kk <= 37) by (cbn in Hkk; lia).
    specialize (Hk0' kk Hkk). cbn [Mem.loadv] in Hk0' |- *.
    assert (Eu : u (Ptrofs.add po (Ptrofs.repr (136 + 4 * kk))) = j * OW.OSZ + (136 + 4 * kk)).
    { rewrite Ptrofs.add_unsigned, Ej, (Ptrofs.unsigned_repr (136 + 4 * kk))
        by (change Ptrofs.max_unsigned with 4294967295; lia).
      unfold OW.OSZ. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT in Hj; lia. }
    rewrite Eu in Hk0' |- *.
    rewrite LPs; [ exact Hk0' | lia | unfold OW.OSZ; cbn [size_chunk]; lia
                 | right; left; cbn [size_chunk]; lia ].
  Qed.

  Lemma CLm : forall gp, closed_by gp g -> closed_by gp m1.
  Proof. intros gp Hc. exact (ObjExit.nvB_closed _ gp g m1 Hc NV NB (fun b F => False_ind _ F)). Qed.

  Section RUNS.
    (* k0 runs neither bhvMario nor bhvPoleGrabbing, sits in a list, and
       either runs bhvCannon or no special script (ObjWorld.sp_scripts) *)
    Hypothesis Rm : OW.runs G pool g k0 OW.MARIOS = false.
    Hypothesis Rp : OW.runs G pool g k0 OW.POLES = false.
    Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
      OW.rings g pool la = Some rs -> In k0 (concat rs).
    Hypothesis Hcase : OW.runs G pool g k0 OW.CANS = true
      \/ (forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false).

  Lemma pin_k0 : OW.pin_at G pool g k0.
  Proof.
    destruct Hg as (_ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    exact (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 (Hring la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))).
  Qed.

  (* k0's type is not POLE: pin_at ties POLE to bhvPoleGrabbing *)
  Lemma Ht_g : forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.
  Proof.
    intros t Lt E. destruct pin_k0 as (T & _). destruct (T t Lt) as (T1 & _).
    pose proof (T1 E) as R. rewrite Rp in R. discriminate R.
  Qed.

  (* k0 is not Mario's slot (that one runs bhvMario), so obj_w's kind_ok holds at it *)
  Lemma kind_k0 : OW.kind_ok pool g k0.
  Proof.
    destruct Hg as (_ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (Hring la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hk.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & KO).
    apply (KO k0 Hk). intros E. subst km.
    destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 Lg) as (stM & _ & EM & (b & Hb & Lc) & _).
    assert (R : OW.runs G pool g k0 OW.MARIOS = true).
    { unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite <- EM, Hb. apply Pos.eqb_refl. }
    rewrite Rm in R. discriminate R.
  Qed.

  (* a bhvCannon k0 sits at a cannon seat height, so it is no low pole *)
  Lemma nlp_can : OW.runs G pool g k0 OW.CANS = true -> low_pole_obj g pool (k0 * OW.OSZ) -> False.
  Proof.
    intros Rc Hl. apply (can_not_low g pool (k0 * OW.OSZ)); [ | exact Hl ].
    destruct kind_k0 as (t & Lt & _ & _ & Hc & _ & _).
    destruct (Z.eq_dec (Int.unsigned t) INTERACT_CANNON_BASE) as [E | N]; [ exact (Hc E) | ].
    destruct pin_k0 as (T & _). destruct (T t Lt) as (_ & _ & T3).
    destruct (cannon_xz_seat _ _ _ (T3 Rc N)) as (x & z & y & Hy & _ & _ & Ly & _).
    exists y. exact (conj Hy Ly).
  Qed.

  Lemma cans_sp : In OW.CANS OW.sp_scripts.
  Proof.
    assert (A : existsb (Pos.eqb OW.CANS) OW.sp_scripts = true) by (vm_compute; reflexivity).
    apply existsb_exists in A as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x. exact Hx.
  Qed.

  (* a k0 running no special script is not a cannon base either *)
  Lemma Htc_sp : (forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false) ->
    forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_CANNON_BASE.
  Proof.
    intros Hs t Lt E. destruct pin_k0 as (T & _). destruct (T t Lt) as (_ & T2 & _).
    pose proof (T2 E) as R. rewrite (Hs _ cans_sp) in R. discriminate R.
  Qed.

  (* ... and not usedObj: in a pole / cannon action usedObj runs a special
     state (ObjWorld.tie_ok) *)
  Lemma nouse_sp : (forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false) ->
    forall a uo, Mem.load Mint32 g bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
      Mem.load Mint32 g bm USED_OFF = Some (Vptr pool uo) -> u uo = k0 * OW.OSZ -> False.
  Proof.
    intros Hs a uo La Ha Lu Eu.
    destruct Hg as (_ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) as (_ & T3).
    destruct (T3 a La Ha) as (j & Hj & Lu' & (st' & _ & Hsp & ((b & Hb & Lc) & _))).
    rewrite Lu in Lu'. unfold OW.slot_v in Lu'. injection Lu' as Eo.
    rewrite Eo, (Uj j Hj) in Eu. assert (Ej : j = k0) by (unfold OW.OSZ in Eu; lia). subst j.
    assert (R : OW.runs G pool g k0 (v_s st') = true).
    { unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is. rewrite Hb. apply Pos.eqb_refl. }
    rewrite (Hs _ Hsp) in R. discriminate R.
  Qed.

  (* PhiW: Mario's slot runs bhvMario, so it is not k0; the other slots are
     kept whole (Q); k0 is RE-PINNED (Qy: a cannon base, no low pole) or
     TYPE-ONLY (Qt: no special script, so neither pole nor cannon base, and
     never usedObj) *)
  Lemma phi1 : phiw lp bm m1.
  Proof.
    destruct Hg as (Ok & Hphi & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & KO).
    assert (Hpl : pool <> la) by (apply (ObjExit.SNE lp _ _ _ _ Hpool S2); vm_compute; discriminate).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { pose proof (proj1 (ObjRing.rings_iff pool g la rs Hpl) (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as (_ & Henc).
      destruct (Henc 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hc0 & _).
      exact (ObjRing.chain_range pool g _ _ _ Hc0 km Hkm). }
    assert (Nk : km <> k0).
    { intros ->. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Rkm Lg) as (stM & _ & EM & (b & Hb & Lc) & _).
      assert (R : OW.runs G pool g k0 OW.MARIOS = true).
      { unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite <- EM, Hb. apply Pos.eqb_refl. }
      rewrite Rm in R. discriminate R. }
    assert (Ukm : u (Ptrofs.repr (km * OW.OSZ)) = km * OW.OSZ) by exact (Uj km Rkm).
    assert (Bpl : bm <> pool) by (apply (ObjExit.SNE lp _ _ _ _ Hbm_sym Hpool); vm_compute; discriminate).
    set (Q := fun co : ptrofs => exists j, 0 <= j < OW.NSLOT /\ j <> k0 /\ u co = j * OW.OSZ).
    set (Q0 := fun co : ptrofs => u co = k0 * OW.OSZ).
    assert (SQ : forall v1 co, OW.slot_ptr pool v1 -> v1 = Vptr pool co -> Q co \/ Q0 co).
    { intros v1 co [-> | (j & Hj & ->)] E; [ discriminate E | ].
      unfold OW.slot_v in E. injection E as <-.
      destruct (Z.eq_dec j k0) as [-> | Nj]; [ right; exact (Uj k0 Hk0) | left ].
      exists j. exact (conj Hj (conj Nj (Uj j Hj))). }
    assert (HXs : forall id, In id (@nil ident) -> existsb (Pos.eqb id) core_ids = false) by (intros id []).
    assert (HXl : forall id, In id (@nil ident) -> existsb (Pos.eqb id) lvl_rd_ids = false) by (intros id []).
    assert (Nbm : ~ rgb lp (@nil ident) bm) by (intros (id & [] & _)).
    assert (RGa : forall b, rgb lp (@nil ident) b -> b <> pool /\ AnimWorld.tab_apart G g b) by (intros b (id & [] & _)).
    assert (NB' : Ple (Mem.nextblock g) (Mem.nextblock m1)) by (rewrite NB; apply Ple_refl).
    assert (PM : forall b o k p, Plt b (Mem.nextblock g) -> Mem.perm g b o k p -> Mem.perm m1 b o k p).
    { intros b o k p _ Hp. exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ Hp). }
    assert (LD : forall ch' b z', ~ rgb lp (@nil ident) b -> b <> bm ->
              (b <> pool \/ owinc Q (Ptrofs.repr (km * OW.OSZ)) ch' z') -> Mem.load ch' m1 b z' = Mem.load ch' g b z').
    { intros ch' b z' _ _ Hw.
      destruct (eq_block b pool) as [-> | Np]; [ | exact (LO _ _ _ Np) ].
      destruct Hw as [Nb | Hw]; [ congruence | ].
      unfold owinc in Hw. rewrite Ukm in Hw. pose proof (size_chunk_pos ch').
      destruct Hw as [Hw | [Hw | [Hw | [Hw | (co & (j & Hj & Nj & Ec) & _ & Hw)]]]].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | left; exact Nk ].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | left; exact Nk ].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | left; exact Nk ].
      - destruct Hw as (Hw1 & Hw2 & _).
        apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | left; exact Nk ].
      - rewrite Ec in Hw. destruct Hw as (Hw1 & Hw2 & _).
        apply (LPw ch' z' j); unfold OW.OSZ in *; [ lia | lia | left; exact Nj ]. }
    assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
              (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1).
    { intros gp HC _ _. exists gp. split; [ intros b H; exact H | exact (CLm gp HC) ]. }
    assert (LPk : forall ch' off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
              Mem.load ch' m1 pool (km * OW.OSZ + off) = Mem.load ch' g pool (km * OW.OSZ + off)).
    { intros ch' off A B. apply LPs; [ exact A | exact B | left; exact Nk ]. }
    assert (FR : forall bt0 ot0 kk, In kk hs_ids ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 60) = Some (Vptr bt0 ot0) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 72) = Some (Vint Int.zero) ->
              (exists f, -1 <= f <= hs_le kk
                 /\ Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))) ->
              buf_ok g bt0 ot0 kk -> u ot0 + BUFSZ < Ptrofs.modulus ->
              exists f, -1 <= f <= hs_le kk
                /\ Mem.load Mint16signed m1 pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))).
    { intros bt0 ot0 kk _ _ _ (f & Rf & L64) _ _. exists f. split; [ exact Rf | ]. rewrite Ukm in *.
      rewrite LPk; [ exact L64 | lia | unfold OW.OSZ; cbn [size_chunk]; lia ]. }
    assert (CKo : forall i cb co, 0 <= i < 4 ->
              Mem.load Mint32 m1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some (Vptr cb co)
              \/ (cb = pool /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros i cb co Hi Hl. left. rewrite Ukm in *. unfold COLL_OFF in *. rewrite <- Z.add_assoc in Hl |- *.
      rewrite LPk in Hl; [ exact Hl | lia | unfold OW.OSZ; cbn [size_chunk]; lia ]. }
    assert (CKn : forall n0, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n0) ->
              exists n', Mem.load Mint16signed m1 pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n')
              /\ (n' = n0 \/ 0 <= Int.signed n' <= 4)
              /\ forall i v1, 0 <= i < Int.signed n' -> i < 4 ->
                   Mem.load Mint32 m1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some v1 ->
                   (exists n1, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n1)
                      /\ i < Int.signed n1
                      /\ Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some v1)
                   \/ (exists co, v1 = Vptr pool co /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros n0 Ln. rewrite Ukm in *. unfold NUMCOLL_OFF, COLL_OFF in *. exists n0.
      split; [ rewrite LPk; [ exact Ln | lia | unfold OW.OSZ; cbn [size_chunk]; lia ] | ].
      split; [ left; reflexivity | ].
      intros i v1 Hi Hi4 Hl. left. exists n0. split; [ exact Ln | split; [ lia | ] ].
      rewrite <- Z.add_assoc in Hl |- *.
      rewrite LPk in Hl; [ exact Hl | lia | unfold OW.OSZ; cbn [size_chunk]; lia ]. }
    destruct Hcase as [Rc | Hs].
    - (* a cannon: re-pinned *)
      set (Qy := Q0).
      assert (QC : forall i1 co, 0 <= i1 < 4 ->
                Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i1) = Some (Vptr pool co) ->
                Q co \/ (fun _ : ptrofs => False) co \/ Qy co).
      { intros i1 co Hi1 Lc. rewrite Ukm in Lc.
        destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg i1 Hi1) as (v1 & Lv & Sv).
        unfold OW.O_COLLS, COLL_OFF in *. rewrite Lc in Lv. injection Lv as <-.
        destruct (SQ _ co Sv eq_refl) as [H | H]; [ left; exact H | right; right; exact H ]. }
      assert (QU : forall a uo, Mem.load Mint32 g bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
                Mem.load Mint32 g bm USED_OFF = Some (Vptr pool uo) -> Q uo \/ Qy uo).
      { intros a uo _ _ Lu. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v1 & Lv & Sv).
        unfold USED_OFF in Lu. rewrite Lu in Lv. injection Lv as <-. exact (SQ _ uo Sv eq_refl). }
      assert (QyK : forall co, Qy co ->
                (pool <> pool \/ co = Ptrofs.repr (km * OW.OSZ) \/ u co + OBJ_SIZE <= u (Ptrofs.repr (km * OW.OSZ))
                 \/ u (Ptrofs.repr (km * OW.OSZ)) + OBJ_SIZE <= u co) ->
                coll_obj_ok g (Vptr pool co) -> coll_obj_ok m1 (Vptr pool co))
        by (intros co Eq _; exact (coll1 co Eq Ht_g)).
      assert (QyP : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                low_pole_obj g pool (u co) -> low_pole_obj m1 pool (u co)).
      { intros co Eq _ Hl. unfold Qy, Q0 in Eq. rewrite Eq in Hl. exfalso. exact (nlp_can Rc Hl). }
      assert (QyN : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                cannon_obj_ok g pool (u co) -> cannon_obj_ok m1 pool (u co)).
      { intros co Eq _. unfold Qy, Q0 in Eq. rewrite Eq. exact can1. }
      eapply k_all_wc with (lp := lp) (bm := bm) (Xs := @nil ident) (Qt := fun _ : ptrofs => False) (Qy := Qy);
        first [ exact HXs | exact HXl | exact Lb | exact NB' | exact PM | exact LD
              | exact (fun ch' z' (_ : bmk ch' z') => LObm ch' z') | exact Hbm_sym
              | exact Nbm | exact Bpl | exact RGa | exact CL | exact FR
              | exact QC | exact QU | exact QyK | exact QyP | exact QyN
              | solve [ intros ? [] ] | solve [ intros ? ? [] ]
              | exact CKo | exact CKn | exact Hphi | exact (phiw_surf_apart lp bm _ g Hphi) ].
    - (* no special script: type-only *)
      set (Qt := Q0).
      assert (QC : forall i1 co, 0 <= i1 < 4 ->
                Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i1) = Some (Vptr pool co) ->
                Q co \/ Qt co \/ (fun _ : ptrofs => False) co).
      { intros i1 co Hi1 Lc. rewrite Ukm in Lc.
        destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg i1 Hi1) as (v1 & Lv & Sv).
        unfold OW.O_COLLS, COLL_OFF in *. rewrite Lc in Lv. injection Lv as <-.
        destruct (SQ _ co Sv eq_refl) as [H | H]; [ left; exact H | right; left; exact H ]. }
      assert (QU : forall a uo, Mem.load Mint32 g bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
                Mem.load Mint32 g bm USED_OFF = Some (Vptr pool uo) -> Q uo \/ (fun _ : ptrofs => False) uo).
      { intros a uo La Ha Lu. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v1 & Lv & Sv).
        unfold USED_OFF in Lu. rewrite Lu in Lv. injection Lv as <-.
        destruct (SQ _ uo Sv eq_refl) as [H | H]; [ left; exact H | ].
        exfalso. exact (nouse_sp Hs a uo La Ha Lu H). }
      assert (LDt : forall co, Qt co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                Mem.load Mint32 m1 pool (u co + O_INTERACT_TYPE) = Mem.load Mint32 g pool (u co + O_INTERACT_TYPE)).
      { intros co Eq _. unfold Qt, Q0 in Eq. rewrite Eq. lk. }
      assert (QtT : forall co t, Qt co -> Mem.load Mint32 g pool (u co + O_INTERACT_TYPE) = Some (Vint t) ->
                Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE).
      { intros co t Eq Lt. unfold Qt, Q0 in Eq. rewrite Eq in Lt. exact (conj (Ht_g t Lt) (Htc_sp Hs t Lt)). }
      eapply k_all_wc with (lp := lp) (bm := bm) (Xs := @nil ident) (Qt := Qt) (Qy := fun _ : ptrofs => False);
        first [ exact HXs | exact HXl | exact Lb | exact NB' | exact PM | exact LD
              | exact (fun ch' z' (_ : bmk ch' z') => LObm ch' z') | exact Hbm_sym
              | exact Nbm | exact Bpl | exact RGa | exact CL | exact FR
              | exact QC | exact QU | exact LDt | exact QtT
              | solve [ intros ? [] ] | solve [ intros ? ? [] ]
              | exact CKo | exact CKn | exact Hphi | exact (phiw_surf_apart lp bm _ g Hphi) ].
  Qed.

  Lemma ow1 : OW.obj_w G bm m1.
  Proof.
    destruct Hg as (_ & _ & _ & _ & How).
    assert (K : forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol G id = Some b ->
              forall ch' z, Mem.load ch' m1 b z = Mem.load ch' g b z).
    { intros id b Hin Hn Hs ch' z. apply (LOs id b ch' z Hs).
      intros ->. vm_compute in Hn. discriminate Hn. }
    assert (KG' : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b ->
              forall ch' z, Mem.load ch' m1 b z = Mem.load ch' g b z).
    { intros id b Hin Hs ch' z. apply (LOs id b ch' z Hs);
        unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin;
        destruct Hin as [<- | [<- | [<- | [<- | []]]]]; vm_compute; discriminate. }
    assert (KPn : forall P, Ple (Genv.genv_next G) P -> forall ch' z, Mem.load ch' m1 P z = Mem.load ch' g P z).
    { intros P HP ch' z. apply LO.
      intros ->. pose proof (Genv.genv_symb_range _ _ Hpool). unfold Plt, Ple in *. lia. }
    assert (KS : PK.surf_keep g m1 G).
    { intros pool' Sp. rewrite Hpool in Sp. injection Sp as <-. split.
      - intros Cso. apply (OW.surf_obj_ok_ext G pool g m1); [ exact KG' | | | exact Cso ].
        + intros P HP _ _ ch' z _. exact (KPn P HP ch' z).
        + intros k j _ Hj.
          assert (Hj' : 35 <= j <= 37)
            by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply LPs;
            unfold OW.OSZ, RAW_OFF in *; cbn [size_chunk]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g m1 mv KG'). intros P HP _ _ ch' z _. exact (KPn P HP ch' z). }
    assert (KC : OW.ctr_s_ok G g -> OW.ctr_s_ok G m1).
    { intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g m1); [ | exact Hgc ].
      intros b Hs ch' z. apply (LOs _ b ch' z Hs); vm_compute; discriminate. }
    assert (Kbm : forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
              Mem.load Mint32 m1 bm z = Mem.load Mint32 g bm z) by (intros z _; apply LObm).
    assert (KSc : forall s b, In s (map v_s vm_tab) -> Genv.find_symbol G s = Some b ->
              forall ch' z, Mem.load ch' m1 b z = Mem.load ch' g b z).
    { intros s b Hin Hs ch' z. destruct (ObjExit.scr_ids_ne s Hin) as (_ & N2). exact (LOs s b ch' z Hs N2). }
    exact (obj_w_hb g m1 G pool k0 LPs Rm Ht_g Hpool bm K KS KC Kbm KSc How).
  Qed.

  Theorem hb_pc : Pc m1.
  Proof. exact (conj ok1 (conj phi1 (conj ad1 (conj ps1 ow1)))). Qed.
  End RUNS.
  End PC.

End HB.

(* ---------------------------------------------------------------------- *)
(* 4. The writers (computed over every reachable VM state): a SET_HITBOX   *)
(*    word outside the pole window is bhvMario's (37, 160), bhvCannon's,   *)
(*    or one of a script running no special state                          *)
(* ---------------------------------------------------------------------- *)
Definition hb_cls_b (st : vst) : bool :=
  implb (opc st =? 35)
    (ObjInv.Wpb st || (negb (Pos.eqb (v_s st) OW.POLES)
       && (Pos.eqb (v_s st) OW.MARIOS || Pos.eqb (v_s st) OW.CANS
           || negb (existsb (Pos.eqb (v_s st)) OW.sp_scripts)))).

Lemma hb_cls_ok : forallb hb_cls_b vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hb_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 35 ->
  ~ ObjInv.Wp st ->
  v_s st <> OW.POLES /\ (v_s st = OW.MARIOS \/ v_s st = OW.CANS \/ ~ In (v_s st) OW.sp_scripts).
Proof.
  intros st w Hst Hw Ho Hnw. pose proof (proj1 (forallb_forall _ _) hb_cls_ok st Hst) as H.
  unfold hb_cls_b, opc, w0 in H. rewrite Hw, Ho in H. change (35 =? 35) with true in H. cbn [implb] in H.
  destruct (ObjInv.Wpb st) eqn:Ew; [ exfalso; apply Hnw; apply ObjInv.Wp_b; exact Ew | ].
  cbn [orb] in H. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H1.
  split; [ intros E; rewrite E, Pos.eqb_refl in H1; discriminate H1 | ].
  apply orb_true_iff in H2 as [H2 | H2]; [ apply orb_true_iff in H2 as [H2 | H2] | ].
  - left. apply Pos.eqb_eq. exact H2.
  - right; left. apply Pos.eqb_eq. exact H2.
  - right; right. intros Hin. apply negb_true_iff in H2.
    assert (E : existsb (Pos.eqb (v_s st)) OW.sp_scripts = true)
      by (apply existsb_exists; exists (v_s st); split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite E in H2. discriminate H2.
Qed.

(* bhvMario's SET_HITBOX: radius 37, height 160 *)
Lemma mario_hb_ok :
  forallb (fun st => implb (Pos.eqb (v_s st) OW.MARIOS && (opc st =? 35))
                       (match word_at (v_s st) (v_i st + 1) with
                        | Some z => Int.eq (BhvStep.rngi_of z) (Int.repr 37) && Int.eq (BhvStep.s16_of z) (Int.repr 160)
                        | None => false
                        end)) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mario_hb_val : forall st w z, In st vm_tab -> v_s st = OW.MARIOS ->
  word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 35 -> word_at (v_s st) (v_i st + 1) = Some z ->
  BhvStep.rngi_of z = Int.repr 37 /\ BhvStep.s16_of z = Int.repr 160.
Proof.
  intros st w z Hst Es Hw Ho Hz. pose proof (proj1 (forallb_forall _ _) mario_hb_ok st Hst) as H.
  cbn beta in H. unfold opc, w0 in H. rewrite Hw, Ho, Hz, Es, Pos.eqb_refl in H. change (35 =? 35) with true in H. cbn [andb implb] in H.
  apply andb_prop in H as [H1 H2].
  exact (conj (Int.same_if_eq _ _ H1) (Int.same_if_eq _ _ H2)).
Qed.
