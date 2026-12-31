(* ======================================================================= *)
(* TyPosKeep.v -- a store into an object's interact type, or into its      *)
(* position, keeps the objects phase's invariant (GOAL 2 objects, M24).    *)
(*                                                                         *)
(* THE STORE: one non-pointer 4-byte value into slot k0's oInteractType    *)
(* (@304) or its oPosX / Y / Z ([160, 172)).  Script writers: SET_INT at   *)
(* field 42 (ObjRows.set42_keep), SET_INTERACT_TYPE (BhvStep.sit_keep),    *)
(* ADD_FLOAT (addf_keep) and SUM_FLOAT (sumf_keep).                        *)
(*                                                                         *)
(* What reads @304: kind_ok, pin_at's type tie T, cls_ok; PhiW: a collided *)
(* object's type (coll_obj_ok).  What reads [160, 172): the pole / cannon  *)
(* / lid / bhvMario pins, coin #2 (a bhvRedCoin slot), the hidden star;    *)
(* PhiW: a collided or used pole / cannon, and Mario's own object.         *)
(*   caseT (the type): the new type tv is a WMotR type, not POLE, and is   *)
(*     CANNON_BASE exactly when k0 runs bhvCannon -- pin C (or kind_ok)    *)
(*     then puts k0 at a level-data cannon seat, so kind_ok holds after.   *)
(*   caseP (the position): k0 runs no special script (ObjWorld.sp_scripts: *)
(*     pole, cannon, lid, star, bhvMario) and no bhvRedCoin: no            *)
(*     clause reads its position.                                          *)
(* obj_w_tp: obj_w across any change confined to those cells of k0.        *)
(* tp_pc: ClearKeep.Pc across one such store.                              *)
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
From SM64.Proofs.WMotRRequiresA Require Import NoAActions FloorList FloorExec FfWorld AnimData AnimWorld RenderKeep BhvVM WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require AnimKeep.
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

(* the scripts whose slots' position a clause reads *)
Definition pos_scripts : list ident := [OW.POLES; OW.CANS; OW.LIDS; OW.MARIOS; OW.REDS; OW.HSTARS].

Lemma ps_pole : In OW.POLES pos_scripts.
Proof. left; reflexivity. Qed.
Lemma ps_can : In OW.CANS pos_scripts.
Proof. right; left; reflexivity. Qed.
Lemma ps_lid : In OW.LIDS pos_scripts.
Proof. right; right; left; reflexivity. Qed.
Lemma ps_mario : In OW.MARIOS pos_scripts.
Proof. right; right; right; left; reflexivity. Qed.
Lemma ps_red : In OW.REDS pos_scripts.
Proof. right; right; right; right; left; reflexivity. Qed.
Lemma ps_hstar : In OW.HSTARS pos_scripts.
Proof. right; right; right; right; right; left; reflexivity. Qed.

Lemma cans_sp : In OW.CANS OW.sp_scripts.
Proof.
  assert (A : existsb (Pos.eqb OW.CANS) OW.sp_scripts = true) by (vm_compute; reflexivity).
  apply existsb_exists in A as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x. exact Hx.
Qed.

(* every such script but bhvRedCoin is special *)
Lemma ps_sp : forall x, In x pos_scripts -> x = OW.REDS \/ In x OW.sp_scripts.
Proof.
  assert (A : forallb (fun x => Pos.eqb x OW.REDS || existsb (Pos.eqb x) OW.sp_scripts) pos_scripts = true)
    by (vm_compute; reflexivity).
  intros x Hx. rewrite forallb_forall in A. specialize (A x Hx). apply orb_prop in A as [A | A].
  - left. apply Pos.eqb_eq. exact A.
  - right. apply existsb_exists in A as (y & Hy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Hy.
Qed.

Lemma mario_sp : In OW.MARIOS OW.sp_scripts.
Proof. destruct (ps_sp _ ps_mario) as [X | X]; [ vm_compute in X; discriminate X | exact X ]. Qed.

(* ---------------------------------------------------------------------- *)
(* 1. obj_w across a change of slot k0's [160,172), [236,240), [304,308)   *)
(* ---------------------------------------------------------------------- *)
Section TPB.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's [160, 172), [236, 240) and [304, 308) *)
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ ((off + size_chunk ch <= 160 \/ 172 <= off) /\ (off + size_chunk ch <= 304 \/ 308 <= off)
                 /\ (off + size_chunk ch <= 236 \/ 240 <= off))) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* the position is kept at a slot running a script whose clauses read it *)
  Hypothesis HPOS : forall k x ch off, In x pos_scripts -> OW.runs ge pool m k x = true ->
    size_chunk ch = 4 -> In off [O_POSX; O_POSY; O_POSZ] ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* k0 runs none of the scripts whose height is pinned (2026-12-28) *)
  Hypothesis Hns : forall s, In s OW.sink_ids -> OW.runs ge pool m k0 s = false.
  (* the type: kept, or k0's new one is a WMotR type tied to its script *)
  Hypothesis HTY : forall k,
    Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE)
    \/ exists tv, Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint tv)
         /\ In (Int.unsigned tv) wmotr_interact_types /\ Int.unsigned tv <> INTERACT_POLE
         /\ (Int.unsigned tv = INTERACT_CANNON_BASE <-> OW.runs ge pool m k OW.CANS = true)
         /\ (Int.unsigned tv = INTERACT_TEXT -> OW.runs ge pool m k OW.TEXTS = true)
         /\ (forall la rs, Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
               In k (concat rs)).

  Ltac sd := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ ((off + 4 <= 160 \/ 172 <= off) /\ (off + 4 <= 304 \/ 308 <= off) /\ (off + 4 <= 236 \/ 240 <= off))) ->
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

  Lemma pos3 : In O_POSX [O_POSX; O_POSY; O_POSZ] /\ In O_POSY [O_POSX; O_POSY; O_POSZ]
    /\ In O_POSZ [O_POSX; O_POSY; O_POSZ].
  Proof. split; [ | split ]; cbn [In]; auto. Qed.

  Lemma kind_d : forall k, OW.pin_at ge pool m k -> OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k (T & _) (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
    destruct (T t Lt) as (T1 & T2 & T3 & _). destruct pos3 as (I1 & I2 & I3).
    assert (CB : OW.runs ge pool m k OW.CANS = true -> cannon_obj_ok m' pool (k * OW.OSZ) /\ cannon_xz_ok m' pool (k * OW.OSZ)).
    { intros R.
      assert (X : cannon_xz_ok m pool (k * OW.OSZ))
        by (destruct (Z.eq_dec (Int.unsigned t) INTERACT_CANNON_BASE) as [E | N]; [ exact (Hcx E) | exact (T3 R N) ]).
      pose proof (fun off => HPOS k OW.CANS Mfloat32 off ps_can R eq_refl) as K.
      split.
      - destruct (cannon_xz_seat _ _ _ X) as (x & z & y & Hy & _ & _ & Ly & _).
        exists y. rewrite (K _ I2). exact (conj Hy Ly).
      - destruct X as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
        exists x, z, y, dj. rewrite (K _ I1), (K _ I2), (K _ I3). exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))). }
    destruct (HTY k) as [E0 | (tv & Lv & Hv & Np & Ec & _)].
    - exists t. rewrite E0. split; [ exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
      + intros E. pose proof (fun off => HPOS k OW.POLES Mfloat32 off ps_pole (T1 E) eq_refl) as K.
        destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
        exists base, top. rewrite (K _ I2), !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
      + intros E. exact (proj1 (CB (T2 E))).
      + intros E. pose proof (fun off => HPOS k OW.POLES Mfloat32 off ps_pole (T1 E) eq_refl) as K.
        destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
        exists x, z, base, top. rewrite (K _ I1), (K _ I2), (K _ I3). exact (conj Hb (conj L1 (conj L2 L3))).
      + intros E. exact (proj2 (CB (T2 E))).
    - exists tv. split; [ exact Lv | split; [ exact Hv | split; [ | split; [ | split ] ] ] ].
      + intros E. exfalso. exact (Np E).
      + intros E. exact (proj1 (CB (proj1 Ec E))).
      + intros E. exfalso. exact (Np E).
      + intros E. exact (proj2 (CB (proj1 Ec E))).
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

  Lemma coll_set_d : forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros k. apply (OW.coll_set_ext ge pool m m' k); apply Kd; sd.
  Qed.

  Lemma runs_of : forall k id b o, Genv.find_symbol ge id = Some b ->
    OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> OW.runs ge pool m k id = true.
  Proof. intros k id b o Hs L. unfold OW.runs. rewrite L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. Qed.

  (* the cannon's pins read a bhvCannon slot only *)
  Lemma can_traj_d : forall k, OW.can_traj ge pool m k -> OW.can_traj ge pool m' k.
  Proof.
    intros k D b o Hb L. rewrite ld32_d in L by sd.
    pose proof (fun ch off H4 => HPOS k OW.CANS ch off ps_can (runs_of k OW.CANS b o Hb L) H4) as K.
    destruct pos3 as (I1 & I2 & I3).
    refine (OW.can_cl_eq _ m m' pool _ _ (D b o Hb L)).
    intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
    destruct Hoff as [<- | [<- | [<- | Hoff]]].
    1-3: first [ exact (K _ _ Hs I1) | exact (K _ _ Hs I2) | exact (K _ _ Hs I3) ].
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
  Qed.

  Lemma can_pin_d : forall k, OW.can_pin ge pool m k -> OW.can_pin ge pool m' k.
  Proof.
    intros k D b o Hb L. rewrite ld32_d in L by sd. destruct pos3 as (_ & I2 & _).
    rewrite (HPOS k OW.CANS Mfloat32 _ ps_can (runs_of k OW.CANS b o Hb L) eq_refl I2). exact (D b o Hb L).
  Qed.

  (* the lid's row reads a bhvCannonClosed slot only *)
  Lemma lid_at_d : forall k, OW.lid_at ge pool m k -> OW.lid_at ge pool m' k.
  Proof.
    intros k H. destruct (OW.runs ge pool m k OW.LIDS) eqn:R;
      [ | apply OW.lid_at_nr; rewrite runs_d; exact R ].
    destruct pos3 as (I1 & I2 & I3). revert H. apply (OW.lid_at_eq ge pool m m' k).
    - apply ld32_d; sd.
    - intros c Hc. unfold OW.lid_cells in Hc. cbn [In] in Hc.
      destruct Hc as [<- | [<- | [<- | Hc]]];
        [ exact (HPOS k OW.LIDS Mfloat32 _ ps_lid R eq_refl I1) | exact (HPOS k OW.LIDS Mfloat32 _ ps_lid R eq_refl I2)
        | exact (HPOS k OW.LIDS Mfloat32 _ ps_lid R eq_refl I3) | ].
      repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd]; apply Kd; sd | ]). destruct Hc.
  Qed.

  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k. apply (OW.tab_at_scr_my ge pool m m' k (fun id _ => runs_d k id)).
    - intros c Hc Nc. unfold OW.tab_cells in Hc. cbn [In] in Hc.
      repeat (destruct Hc as [<- | Hc]; [ first [ exfalso; exact (Nc eq_refl) | cbn [fst snd]; apply Kd; sd ] | ]).
      destruct Hc.
    - intros R. exact (HPOS k OW.MARIOS Mfloat32 _ ps_mario R eq_refl (proj1 (proj2 pos3))).
    - exact (lid_at_d k).
  Qed.

  Lemma pin_d : forall k, OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k (T & P & D & Tr & Tb). destruct pos3 as (I1 & I2 & I3).
    split; [ | split; [ | split; [ exact (can_pin_d k D) | split; [ exact (can_traj_d k Tr) | exact (tab_d k Tb) ] ] ] ].
    - intros t Lt. rewrite !runs_d. destruct (HTY k) as [E0 | (tv & Lv & _ & Np & Ec & Tx & _)].
      + rewrite E0 in Lt. destruct (T t Lt) as (T1 & T2 & T3 & T4). split; [ exact T1 | split; [ exact T2 | split; [ | exact T4 ] ] ].
        intros R Ht. destruct (T3 R Ht) as (x & z & y & dj & Hin & Hdj & L1 & L2 & L3).
        pose proof (fun off => HPOS k OW.CANS Mfloat32 off ps_can R eq_refl) as K.
        exists x, z, y, dj. rewrite (K _ I1), (K _ I2), (K _ I3). exact (conj Hin (conj Hdj (conj L1 (conj L2 L3)))).
      + rewrite Lv in Lt. injection Lt as <-.
        split; [ intros E; exfalso; exact (Np E) | split; [ exact (proj1 Ec) | split; [ | exact Tx ] ] ].
        intros R N. exfalso. exact (N (proj2 Ec R)).
    - intros Hp. rewrite runs_d in Hp. destruct (P Hp) as (x & z & base & top & p & Hin & Lx & Ly & Lz & Ld & Lp & Ep).
      pose proof (fun off => HPOS k OW.POLES Mfloat32 off ps_pole Hp eq_refl) as K.
      exists x, z, base, top, p. rewrite (K _ I1), (K _ I2), (K _ I3), !Kd by sd.
      exact (conj Hin (conj Lx (conj Ly (conj Lz (conj Ld (conj Lp Ep)))))).
  Qed.

  (* a slot whose new type is POLE / CANNON_BASE runs a special state *)
  Lemma cls_d : forall k t, OW.vm_ok ge pool m k ->
    (forall t0, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t0) ->
       Int.unsigned t0 = INTERACT_POLE \/ Int.unsigned t0 = INTERACT_CANNON_BASE -> OW.sp_vm ge pool m k) ->
    Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> OW.sp_vm ge pool m k.
  Proof.
    intros k t (st & Hin & (b & Hs & L1) & L2 & F) T1 L Ht.
    destruct (HTY k) as [E0 | (tv & Lv & _ & Np & Ec & _)]; [ rewrite E0 in L; exact (T1 t L Ht) | ].
    rewrite Lv in L. injection L as <-.
    destruct Ht as [E | E]; [ exfalso; exact (Np E) | ]. pose proof (proj1 Ec E) as R.
    exists st. split; [ exact Hin | split; [ | exact (conj (ex_intro _ b (conj Hs L1)) (conj L2 F)) ] ].
    assert (Es : v_s st = OW.CANS).
    { unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, L1 in R. unfold OW.sym_is in R.
      destruct (Genv.find_symbol ge OW.CANS) as [b' |] eqn:E1; [ | discriminate R ].
      apply Pos.eqb_eq in R. subst b'. eapply Genv.genv_vars_inj; eassumption. }
    rewrite Es. exact cans_sp.
  Qed.

  (* coin #2: a bhvRedCoin slot's position *)
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S). destruct pos3 as (I1 & I2 & I3).
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split.
    { unfold OW.can_pos. pose proof (fun off => HPOS k OW.REDS Mfloat32 off ps_red R eq_refl) as K.
      rewrite (K _ I1), (K _ I2), (K _ I3). exact (conj Px (conj Py Pz)). }
    split; [ rewrite Kd by sd; exact F | rewrite Kd by sd; exact S ].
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

  (* THE KEEPER: HbKeep's (obj_w_hb) with the hole at the type / position *)
  Theorem obj_w_tp : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    PK.surf_keep m m' ge ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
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
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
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
      + intros j Hj Ne. exact (kind_d j (Cpin j Hj) (Kd' j Hj Ne)).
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
      + intros k t Hk L Ht. exact (sp_vm_d k (cls_d k t (Cvm k Hk) (fun t0 => T1 k t0 Hk) L Ht)).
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
    - intros k Hk. exact (pin_d k (Cpin k Hk)).
    - (* coin #2 (its parent's counter: a hidden-star slot), the count (hidden-star
         slots), the tie, the hidden star (off the hole) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             pose proof (fun off => HPOS j OW.HSTARS Mfloat32 off ps_hstar (proj1 Cj) eq_refl) as KH.
             destruct pos3 as (I1 & I2 & I3).
             apply (OW.hsl_at_ext ge pool m m' j);
               [ apply runs_d | apply Kd; sd | exact (KH _ I1) | exact (KH _ I2) | exact (KH _ I3) | apply Kd; sd | exact Cj ].
           - apply (OW.hs_tie_same ge pool m m' rs).
             + intros j. apply runs_d.
             + intros j _. apply Kd; sd. }
      3: { apply (OW.rc_tie_ext ge pool m m' rs rs). intros j Hj.
           split; [ exact Hj | split; [ apply runs_d | split; [ apply Kd; sd | exact (fun H => H) ] ] ]. }
      2: exact (rcount_d rs).
      intros c Hc Cc. exact (conj Hc (coin2_at_d c Cc)).
    - (* BHV (2026-12-24): oBehavior, @524, off both holes *)
      apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kd; sd ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - (* MC2 (2026-12-24): the list cells, the scripts and a red coin's position *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + apply OW.lst_same; [ intros k i _ Hi; rewrite <- !Z.add_assoc; apply Kd; sd | intros k _; unfold OW.O_NCOLL; apply Kd; sd ].
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R.
        split; [ exact R | exact (HPOS j s0 Mfloat32 _ ltac:(destruct Es as [-> | ->]; [ exact ps_red | exact ps_pole ]) R eq_refl (proj1 (proj2 pos3))) ].
      + (* a slot whose type is new is listed and not a pole; if the new type is the
           cannon's it runs bhvCannonBarrel's script, so PCA has it active *)
        intros j Hj T F.
        assert (F0 : OW.off0 pool m j) by (unfold OW.off0 in *; rewrite Kd in F by sd; exact F).
        split; [ | exact F0 ].
        destruct (HTY j) as [E0 | (tv & Lv & _ & Np & Ec & _ & Hl)]; [ exact (OW.pty_eq pool m m' j E0 T) | exfalso ].
        destruct T as (t & Lt & Ht). rewrite Lv in Lt. injection Lt as <-.
        destruct Ht as [E | E]; [ exact (Np E) | ].
        destruct (Cpca j (Hl la rs S2 Cr) (or_intror (proj1 Ec E))) as (f1 & L1 & A1).
        destruct F0 as (f0 & L0 & A0). rewrite L1 in L0. injection L0 as <-.
        rewrite A1 in A0. discriminate A0.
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
      + intros k _. apply (OW.sink_at_ext ge pool m m' k); [ intros s _; apply runs_d | intros s Hs R ].
        assert (Nk : k <> k0) by (intros ->; rewrite (Hns s Hs) in R; discriminate R). split; [ | split ]; apply Kd; sd.
  Qed.
End TPB.
(* ---------------------------------------------------------------------- *)
(* 2. The invariant across the store                                      *)
(* ---------------------------------------------------------------------- *)
Section TP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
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
  (* the type's cell, one of the three position cells, or oMoveFlags (@236,
     field 25: DROP_TO_FLOOR; no clause names it, but PhiW frames Mario's and
     his objects' bytes there) *)
  Hypothesis Hz0 : z0 = k0 * OW.OSZ + 304 \/ ((k0 * OW.OSZ + 160 <= z0 /\ z0 + 4 <= k0 * OW.OSZ + 172) \/ z0 = k0 * OW.OSZ + 236).
  Hypothesis S : Mem.store ch g pool z0 v = Some m1.

  Lemma LO : forall ch' b z, b <> pool -> Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros ch' b z N. exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl N)). Qed.

  Lemma LOs : forall id b ch' z, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros id b ch' z Hs N. apply LO. exact (ObjExit.SNE lp _ _ _ _ Hs Hpool N). Qed.

  (* a cell of slot j, off k0's holes *)
  Lemma LPw : forall ch' z j, j * OW.OSZ <= z -> z + size_chunk ch' <= j * OW.OSZ + OW.OSZ ->
    (j <> k0 \/ ((z + size_chunk ch' <= k0 * OW.OSZ + 160 \/ k0 * OW.OSZ + 172 <= z)
                 /\ (z + size_chunk ch' <= k0 * OW.OSZ + 304 \/ k0 * OW.OSZ + 308 <= z)
                 /\ (z + size_chunk ch' <= k0 * OW.OSZ + 236 \/ k0 * OW.OSZ + 240 <= z))) ->
    Mem.load ch' m1 pool z = Mem.load ch' g pool z.
  Proof.
    intros ch' z j A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
    pose proof (size_chunk_pos ch'). pose proof Hz0. unfold OW.OSZ in *.
    destruct (Z.lt_trichotomy j k0) as [L | [<- | L]]; [ left; nia | | right; nia ].
    destruct C as [C | C]; [ exfalso; exact (C eq_refl) | lia ].
  Qed.

  Lemma LPs : forall ch' k off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (k <> k0 \/ ((off + size_chunk ch' <= 160 \/ 172 <= off) /\ (off + size_chunk ch' <= 304 \/ 308 <= off)
                 /\ (off + size_chunk ch' <= 236 \/ 240 <= off))) ->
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

  (* the two shapes of the store: what each leaves alone at k0 *)
  Lemma LT : z0 = k0 * OW.OSZ + 304 -> forall ch' off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    off + size_chunk ch' <= 304 \/ 308 <= off ->
    Mem.load ch' m1 pool (k0 * OW.OSZ + off) = Mem.load ch' g pool (k0 * OW.OSZ + off).
  Proof.
    intros E ch' off A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch, E. lia.
  Qed.

  Lemma LP : (k0 * OW.OSZ + 160 <= z0 /\ z0 + 4 <= k0 * OW.OSZ + 172) \/ z0 = k0 * OW.OSZ + 236 -> forall ch' off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (off + size_chunk ch' <= 160 \/ 172 <= off) /\ (off + size_chunk ch' <= 236 \/ 240 <= off) ->
    Mem.load ch' m1 pool (k0 * OW.OSZ + off) = Mem.load ch' g pool (k0 * OW.OSZ + off).
  Proof.
    intros E ch' off A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch. lia.
  Qed.

  Ltac lt E := apply (LT E); unfold O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, HITBOX_H_OFF, OW.OSZ, RAW_OFF;
    cbn [size_chunk]; lia.

  Section PC.
    Hypothesis Hg : Pc g.

  Lemma ok1 : mem_ok_lp bm MWF m1.
  Proof.
    destruct Hg as ((Hv0 & Hnt & M) & _).
    split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ Hv0) | split ].
    - intros v1 L. rewrite LObm in L. exact (Hnt v1 L).
    - apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm g m1 (fun b H => Mem.store_valid_block_1 _ _ _ _ _ _ S b H));
        [ | | | | exact M ].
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
      + apply maud_w_syms. intros ch0 id x z Hin H.
        exact (LOs _ _ _ _ H (ltac:(apply (maud_ids_ne _ _ Hin); reflexivity))).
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
  Lemma ps1 : ClearKeep.plat_st lp m1.
  Proof.
    destruct Hg as (_ & _ & _ & Hst & _).
    refine (ClearKeep.ps_map lp _ _ Hst _). clear Hst. intros Hst.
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
                 | right; cbn [size_chunk]; lia ].
  Qed.

  Lemma CLm : forall gp, closed_by gp g -> closed_by gp m1.
  Proof. intros gp Hc. exact (ObjExit.nvB_closed _ gp g m1 Hc NV NB (fun b F => False_ind _ F)). Qed.

  Section RUNS.
    (* k0 does not run bhvMario and sits in a list; the store is its type
       (caseT) or its position (caseP) *)
    Hypothesis Rm : OW.runs G pool g k0 OW.MARIOS = false.
    Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
      OW.rings g pool la = Some rs -> In k0 (concat rs).
    (* 2026-12-28 (P14, P15): nor a script whose height obj_w pins *)
    Hypothesis Hnsk : forall s, In s OW.sink_ids -> OW.runs G pool g k0 s = false.
    Hypothesis Hcase :
      (exists tv, z0 = k0 * OW.OSZ + 304 /\ ch = Mint32 /\ v = Vint tv
         /\ In (Int.unsigned tv) wmotr_interact_types /\ Int.unsigned tv <> INTERACT_POLE
         /\ (Int.unsigned tv = INTERACT_CANNON_BASE <-> OW.runs G pool g k0 OW.CANS = true)
         /\ (Int.unsigned tv = INTERACT_TEXT -> OW.runs G pool g k0 OW.TEXTS = true))
      \/ (((k0 * OW.OSZ + 160 <= z0 /\ z0 + 4 <= k0 * OW.OSZ + 172) \/ z0 = k0 * OW.OSZ + 236)
          /\ (forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false)
          /\ OW.runs G pool g k0 OW.REDS = false).

  Lemma pin_k0 : OW.pin_at G pool g k0.
  Proof.
    destruct Hg as (_ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    exact (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 (Hring la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))).
  Qed.

  (* k0's type is not POLE: pin_at ties POLE to bhvPoleGrabbing *)
  Lemma Ht_g : (forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false) -> forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.
  Proof.
    intros Hs t Lt E. destruct pin_k0 as (T & _). destruct (T t Lt) as (T1 & _).
    pose proof (T1 E) as R. destruct (ps_sp _ ps_pole) as [X | X]; [ vm_compute in X; discriminate X | ].
    rewrite (Hs _ X) in R. discriminate R.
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

  (* a bhvCannon k0 sits at a cannon seat height *)
  Lemma seat_k0 : OW.runs G pool g k0 OW.CANS = true -> cannon_obj_ok g pool (k0 * OW.OSZ).
  Proof.
    intros Rc. destruct kind_k0 as (t & Lt & _ & _ & Hc & _ & _).
    destruct (Z.eq_dec (Int.unsigned t) INTERACT_CANNON_BASE) as [E | N]; [ exact (Hc E) | ].
    destruct pin_k0 as (T & _). destruct (T t Lt) as (_ & _ & T3 & _).
    destruct (cannon_xz_seat _ _ _ (T3 Rc N)) as (x & z & y & Hy & _ & _ & Ly & _).
    exists y. exact (conj Hy Ly).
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
    destruct (T3 a La Ha) as (j & Hj & Lu' & (st' & _ & Hsp & ((b & Hb & Lc) & _)) & _).
    rewrite Lu in Lu'. unfold OW.slot_v in Lu'. injection Lu' as Eo.
    rewrite Eo, (Uj j Hj) in Eu. assert (Ej : j = k0) by (unfold OW.OSZ in Eu; lia). subst j.
    assert (R : OW.runs G pool g k0 (v_s st') = true).
    { unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is. rewrite Hb. apply Pos.eqb_refl. }
    rewrite (Hs _ Hsp) in R. discriminate R.
  Qed.

  (* PhiW: Mario's slot runs bhvMario, so it is not k0; the other slots are
     kept whole (Q); k0 is RE-PINNED (Qy: a cannon base, no low pole) or
     TYPE-ONLY (Qt: no special script, so neither pole nor cannon base, and
     never usedObj) *)  (* PhiW: Mario's slot runs bhvMario, so it is not k0; the other slots are
     kept whole (Q); k0 is RE-PINNED (Qy, caseT: its new type is a WMotR
     type, not POLE, CANNON_BASE only at a seat; its other cells stay) or
     TYPE-ONLY (Qt, caseP: no special script, so neither pole nor cannon
     base, and never usedObj) *)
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
    destruct Hcase as [(tv & Ez & Ech & Ev & Hin & Np & Ec & _) | (Ez & Hs & Rr)].
    - (* the type: re-pinned *)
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
                coll_obj_ok g (Vptr pool co) -> coll_obj_ok m1 (Vptr pool co)).
      { intros co Eq _ _. exists pool, co, tv. split; [ reflexivity | ]. unfold Qy, Q0 in Eq. rewrite Eq.
        split.
        { pose proof (Mem.load_store_same _ _ _ _ _ _ S) as Ls. rewrite Ez, Ech, Ev in Ls. exact Ls. }
        split; [ exact Hin | split; [ intros E; exfalso; exact (Np E) | ] ].
        intros E. destruct (seat_k0 (proj1 Ec E)) as (y & Hy & Ly). exists y. split; [ exact Hy | ].
        rewrite <- Ly. lt Ez. }
      assert (QyP : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                low_pole_obj g pool (u co) -> low_pole_obj m1 pool (u co)).
      { intros co Eq _ (base & top & Hb & Ht & L1 & L2 & L3). unfold Qy, Q0 in Eq. rewrite Eq in *.
        exists base, top. split; [ exact Hb | split; [ exact Ht | ] ].
        split; [ rewrite <- L1; lt Ez | split; [ rewrite <- L2; lt Ez | rewrite <- L3; lt Ez ] ]. }
      assert (QyN : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                cannon_obj_ok g pool (u co) -> cannon_obj_ok m1 pool (u co)).
      { intros co Eq _ (y & Hy & Ly). unfold Qy, Q0 in Eq. rewrite Eq in *. exists y. split; [ exact Hy | ].
        rewrite <- Ly. lt Ez. }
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
      { intros co Eq _. unfold Qt, Q0 in Eq. rewrite Eq.
        apply (LP Ez); unfold O_INTERACT_TYPE, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia. }
      assert (QtT : forall co t, Qt co -> Mem.load Mint32 g pool (u co + O_INTERACT_TYPE) = Some (Vint t) ->
                Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE).
      { intros co t Eq Lt. unfold Qt, Q0 in Eq. rewrite Eq in Lt. exact (conj (Ht_g Hs t Lt) (Htc_sp Hs t Lt)). }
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
    assert (HPOS : forall k x ch' off, In x pos_scripts -> OW.runs G pool g k x = true ->
              size_chunk ch' = 4 -> In off [O_POSX; O_POSY; O_POSZ] ->
              Mem.load ch' m1 pool (k * OW.OSZ + off) = Mem.load ch' g pool (k * OW.OSZ + off)).
    { intros k x ch' off Hx Rx H4 Hoff.
      assert (Ro : 160 <= off /\ off + 4 <= 172)
        by (cbn [In] in Hoff; unfold O_POSX, O_POSY, O_POSZ, RAW_OFF in Hoff; lia).
      destruct (Z.eq_dec k k0) as [-> | Nk].
      - destruct Hcase as [(tv & Ez & _) | (_ & Hs & Rr)].
        + apply (LT Ez); rewrite ?H4; unfold OW.OSZ; lia.
        + exfalso. destruct (ps_sp x Hx) as [-> | Hsp]; [ rewrite Rr in Rx | rewrite (Hs x Hsp) in Rx ]; discriminate Rx.
      - apply LPs; rewrite ?H4; [ lia | unfold OW.OSZ; lia | left; exact Nk ]. }
    assert (HTY : forall k,
              Mem.load Mint32 m1 pool (k * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k * OW.OSZ + O_INTERACT_TYPE)
              \/ exists tv, Mem.load Mint32 m1 pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint tv)
                   /\ In (Int.unsigned tv) wmotr_interact_types /\ Int.unsigned tv <> INTERACT_POLE
                   /\ (Int.unsigned tv = INTERACT_CANNON_BASE <-> OW.runs G pool g k OW.CANS = true)
                   /\ (Int.unsigned tv = INTERACT_TEXT -> OW.runs G pool g k OW.TEXTS = true)
                   /\ (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
                         In k (concat rs))).
    { intros k. destruct (Z.eq_dec k k0) as [-> | Nk].
      - destruct Hcase as [(tv & Ez & Ech & Ev & Hin & Np & Ec & Tx) | (Ez & _)].
        + right. exists tv. split; [ | exact (conj Hin (conj Np (conj Ec (conj Tx Hring)))) ].
          pose proof (Mem.load_store_same _ _ _ _ _ _ S) as Ls. rewrite Ez, Ech, Ev in Ls. exact Ls.
        + left. apply (LP Ez); unfold O_INTERACT_TYPE, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia.
      - left. apply LPs; [ unfold O_INTERACT_TYPE, RAW_OFF; lia
                         | unfold O_INTERACT_TYPE, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia | left; exact Nk ]. }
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
        + intros P ? ? HP _ _ ch' z _. exact (KPn P HP ch' z).
        + intros k j _ Hj.
          assert (Hj' : 35 <= j <= 37)
            by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply LPs;
            unfold OW.OSZ, RAW_OFF in *; cbn [size_chunk]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g m1 mv KG'). intros P ? ? HP _ _ ch' z _. exact (KPn P HP ch' z). }
    assert (KC : OW.ctr_s_ok G g -> OW.ctr_s_ok G m1).
    { intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g m1); [ | exact Hgc ].
      intros b Hs ch' z. apply (LOs _ b ch' z Hs); vm_compute; discriminate. }
    assert (Kbm : forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
              Mem.load Mint32 m1 bm z = Mem.load Mint32 g bm z) by (intros z _; apply LObm).
    assert (KSc : forall s b, In s (map v_s vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol G s = Some b ->
              forall ch' z, Mem.load ch' m1 b z = Mem.load ch' g b z).
    { intros s b Hin Hs ch' z. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). exact (LOs s b ch' z Hs N2). }
    exact (obj_w_tp g m1 G pool k0 LPs HPOS Hnsk HTY Hpool bm K KS KC Kbm KSc How).
  Qed.

  Theorem tp_pc : Pc m1.
  Proof. exact (conj ok1 (conj phi1 (conj ad1 (conj ps1 ow1)))). Qed.
  End RUNS.
  End PC.
End TP.

(* ---------------------------------------------------------------------- *)
(* 3. The writers (computed over every reachable VM state)                *)
(* ---------------------------------------------------------------------- *)
(* the value a type-writing word stores is a WMotR type other than POLE,
   is CANNON_BASE exactly at bhvCannon, and TEXT only at the buddy; never at bhvMario *)
Definition ty_ok_b (s : ident) (z : Z) : bool :=
  negb (Pos.eqb s OW.MARIOS) && existsb (Z.eqb z) wmotr_interact_types && negb (z =? INTERACT_POLE)
  && Bool.eqb (z =? INTERACT_CANNON_BASE) (Pos.eqb s OW.CANS) && (negb (z =? INTERACT_TEXT) || Pos.eqb s OW.TEXTS).

Lemma ty_ok : forall s z, ty_ok_b s z = true ->
  s <> OW.MARIOS /\ In z wmotr_interact_types /\ z <> INTERACT_POLE
  /\ (z = INTERACT_CANNON_BASE <-> s = OW.CANS) /\ (z = INTERACT_TEXT -> s = OW.TEXTS).
Proof.
  intros s z H. unfold ty_ok_b in H.
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  split; [ intros ->; rewrite Pos.eqb_refl in H1; discriminate H1 | ].
  split; [ apply existsb_exists in H2 as (x & Hx & Ex); apply Z.eqb_eq in Ex; subst x; exact Hx | ].
  split; [ intros E; apply (proj2 (Z.eqb_eq _ _)) in E; rewrite E in H3; discriminate H3 | ].
  split; [ apply eqb_prop in H4; rewrite <- (Z.eqb_eq z), H4; apply Pos.eqb_eq | ].
  intros E. rewrite E, Z.eqb_refl in H5. apply Pos.eqb_eq. exact H5.
Qed.

(* SET_INT at field 42, outside the pole window *)
Lemma set42_ok : forallb (fun st => implb ((opc st =? 16) && (byte2 (w0 st) =? 42))
    (ObjInv.Wpb st || ty_ok_b (v_s st) (Int.unsigned (BhvStep.s16_of (w0 st))))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma set42_val : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 16 ->
  byte2 w = 42 -> ~ ObjInv.Wp st -> ty_ok_b (v_s st) (Int.unsigned (BhvStep.s16_of w)) = true.
Proof.
  intros st w Hst Hw Ho E Hnw. pose proof (proj1 (forallb_forall _ _) set42_ok st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw, Ho, E in H. change ((16 =? 16) && (42 =? 42)) with true in H. cbn [implb] in H.
  apply orb_prop in H as [H | H]; [ exfalso; apply Hnw; apply ObjInv.Wp_b; exact H | exact H ].
Qed.

(* SET_INTERACT_TYPE: bhvKoopaShellFlame's INTERACT_FLAME aside, which is
   no live script (WMotR's spawn graph, BoxCensus) *)
Lemma sit_ok : forallb (fun st => implb (opc st =? 47)
    (Pos.eqb (v_s st) behavior_data._bhvKoopaShellFlame
     || match word_at (v_s st) (v_i st + 1) with Some z => ty_ok_b (v_s st) z | None => false end)) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma flame_dead : ~ In behavior_data._bhvKoopaShellFlame OW.live_bhvs.
Proof.
  intros H. assert (E : existsb (Pos.eqb behavior_data._bhvKoopaShellFlame) OW.live_bhvs = false) by (vm_compute; reflexivity).
  assert (T : existsb (Pos.eqb behavior_data._bhvKoopaShellFlame) OW.live_bhvs = true)
    by (apply existsb_exists; exists behavior_data._bhvKoopaShellFlame; split; [ exact H | apply Pos.eqb_refl ]).
  rewrite T in E. discriminate E.
Qed.

Lemma sit_val : forall st w z, In st vm_tab -> In (v_s st) OW.live_bhvs ->
  word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 47 ->
  word_at (v_s st) (v_i st + 1) = Some z -> ty_ok_b (v_s st) z = true.
Proof.
  intros st w z Hst Hl Hw Ho Hz. pose proof (proj1 (forallb_forall _ _) sit_ok st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw, Ho, Hz in H. change (47 =? 47) with true in H. cbn [implb] in H.
  apply orb_prop in H as [H | H]; [ | exact H ].
  exfalso. apply Pos.eqb_eq in H. rewrite H in Hl. exact (flame_dead Hl).
Qed.

(* ADD_FLOAT (outside bhvCannon's prologue) and SUM_FLOAT: the stored
   field is 6, 7 or 8 and the script is no special one, nor bhvRedCoin *)
Lemma pos_ok : forallb (fun st => implb ((opc st =? 13) || (opc st =? 31))
    (ObjInv.inPb st
     || existsb (Z.eqb (byte2 (w0 st))) [6; 7; 8]
        && negb (existsb (Pos.eqb (v_s st)) OW.sp_scripts) && negb (Pos.eqb (v_s st) OW.REDS))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pos_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w ->
  Z.shiftr w 24 = 13 \/ Z.shiftr w 24 = 31 -> ~ ObjInv.inP st ->
  In (byte2 w) [6; 7; 8] /\ ~ In (v_s st) OW.sp_scripts /\ v_s st <> OW.REDS.
Proof.
  intros st w Hst Hw Ho Hnp. pose proof (proj1 (forallb_forall _ _) pos_ok st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw in H.
  assert (E : (Z.shiftr w 24 =? 13) || (Z.shiftr w 24 =? 31) = true)
    by (destruct Ho as [-> | ->]; reflexivity).
  rewrite E in H. cbn [implb] in H.
  apply orb_prop in H as [H | H]; [ exfalso; apply Hnp; apply ObjInv.inP_b; exact H | ].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply negb_true_iff in H2, H3.
  split; [ apply existsb_exists in H1 as (x & Hx & Ex); apply Z.eqb_eq in Ex; subst x; exact Hx | split ].
  - intros Hin. assert (T : existsb (Pos.eqb (v_s st)) OW.sp_scripts = true)
      by (apply existsb_exists; exists (v_s st); split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite T in H2. discriminate H2.
  - intros X. rewrite X, Pos.eqb_refl in H3. discriminate H3.
Qed.

(* SUM_FLOAT is not in bhvCannon's prologue *)
Lemma sumf_np : forallb (fun st => implb (opc st =? 31) (negb (ObjInv.inPb st))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sumf_nP : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 31 ->
  ~ ObjInv.inP st.
Proof.
  intros st w Hst Hw Ho Hp. pose proof (proj1 (forallb_forall _ _) sumf_np st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw, Ho, (proj1 (ObjInv.inP_b st) Hp) in H. discriminate H.
Qed.
