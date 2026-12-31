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
(* obj_w_hb: obj_w across any change confined to k0's [504, 524).          *)
(* hb_pc: ClearKeep.Pc across one such store.                              *)
(* M22: the hole is [504, 524) so that SET_HITBOX_WITH_OFFSET's down       *)
(* offset (@520, BhvStep.hbo_keep) is one more such store: @520 is read by *)
(* pole_pin (a bhvPoleGrabbing slot), row 4 (a bhvMario slot) and PhiW's   *)
(* pole / Mario cells, none of them at a 1-Up slot (hbo_cls).             *)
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
    destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]].
    - exfalso. cbn [OW.tr_cells In] in Hc.
      repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. cbn [OW.tr_cells In] in Hc.
      repeat (destruct Hc as [Hc | Hc]; [ discriminate Hc | ]). exact Hc.
    - exfalso. unfold OW.tab_scripts in Hsr. cbn [OW.tr_s OW.LID_ROW In] in Hsr.
      repeat (destruct Hsr as [E | Hsr]; [ vm_compute in E; discriminate E | ]). exact Hsr.
    - exact Rm.
    - exfalso. cbn [OW.tr_cells In] in Hc. destruct Hc as [E | []]. vm_compute in E. discriminate E. }
  pose proof (R (OW.tr_s r) Hsr) as Rr.
  unfold OW.row_b in *. unfold OW.runs, OW.sym_is in Rr, Ec.
  destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |]; [ | reflexivity ].
  destruct (OW.ld32 m' pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H, Ec. cbn [negb orb] in H.
  rewrite (Ec eq_refl), (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact H.
Qed.

(* M21: row 4's check accepts a hitbox height of 160.0f whatever it read *)
Lemma my_chk_160 : forall o x d h, OW.my_chk o [x; d; h] = true ->
  OW.my_chk o [x; d; Some (Vsingle OW.MH_160)] = true.
Proof.
  intros o x d h H. unfold OW.my_chk in *.
  destruct x as [[| | | | f |] |]; try discriminate H.
  cbv beta iota in H |- *.
  apply andb_prop in H as [H _]. rewrite H. vm_compute. reflexivity.
Qed.

(* the same with a bhvMario slot's height cell kept OR set to 160.0f
   (M21, SET_HITBOX at Mario's slot); M22: the down-offset cell (520) too
   is read only at a bhvMario slot (row 4) *)
Lemma tab_at_hbm : forall ge pool m m' k,
  (forall id, In id OW.tab_scripts -> OW.runs ge pool m' k id = OW.runs ge pool m k id) ->
  (forall c, In c OW.tab_cells -> c <> (Mfloat32, HITBOX_H_OFF) -> c <> (Mfloat32, HITBOX_DOWN_OFF) ->
     Mem.load (fst c) m' pool (k * OW.OSZ + snd c) = Mem.load (fst c) m pool (k * OW.OSZ + snd c)) ->
  (OW.runs ge pool m k OW.MARIOS = true \/ OW.runs ge pool m k OW.REDS = true ->
     Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF)) ->
  (OW.runs ge pool m k OW.MARIOS = true ->
     Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_H_OFF)
     \/ Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_H_OFF) = Some (Vsingle OW.MH_160)) ->
  (OW.lid_at ge pool m k -> OW.lid_at ge pool m' k) ->
  OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
Proof.
  intros ge pool m m' k R L LD LY LL H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr.
  specialize (H r Hr). destruct (OW.tab_rows r Hr) as [-> | (Hsr & Hcr & Hfr)]; [ exact (LL H) | ].
  assert (Ec : OW.runs ge pool m k (OW.tr_s r) = true -> forall o,
            OW.tr_chk r o (OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)) = true ->
            OW.tr_chk r o (OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r)) = true).
  { intros Rm o Hc.
    assert (Erd : forall cs, (forall c, In c cs -> In c OW.tab_cells /\ c <> (Mfloat32, HITBOX_H_OFF)
                                 /\ c <> (Mfloat32, HITBOX_DOWN_OFF)) ->
              OW.rd_cells m' pool (k * OW.OSZ) cs = OW.rd_cells m pool (k * OW.OSZ) cs).
    { intros cs Hcs. unfold OW.rd_cells. apply map_ext_in. intros c Hc'. rewrite !CM.load_eq.
      destruct (Hcs c Hc') as (A & B & B2). exact (L c A B B2). }
    unfold OW.slot_tab in Hr.
    destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]].
    - rewrite Erd; [ exact Hc | ]. intros c Hc'. split; [ exact (Hcr c Hc') | ].
      cbn [OW.tr_cells In] in Hc'. split; intros E; subst c;
      repeat (destruct Hc' as [Hc' | Hc']; [ discriminate Hc' | ]); exact Hc'.
    - rewrite Erd; [ exact Hc | ]. intros c Hc'. split; [ exact (Hcr c Hc') | ].
      cbn [OW.tr_cells In] in Hc'. split; intros E; subst c;
      repeat (destruct Hc' as [Hc' | Hc']; [ discriminate Hc' | ]); exact Hc'.
    - exfalso. unfold OW.tab_scripts in Hsr. cbn [OW.tr_s OW.LID_ROW In] in Hsr.
      repeat (destruct Hsr as [E | Hsr]; [ vm_compute in E; discriminate E | ]). exact Hsr.
    - cbn [OW.tr_s OW.tr_chk OW.tr_cells] in *. unfold OW.my_cells, OW.rd_cells in *. cbn [map fst snd] in *.
      rewrite !CM.load_eq in *.
      assert (E1 : Mem.load Mfloat32 m' pool (k * OW.OSZ + O_POSY) = Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSY)).
      { refine (L (Mfloat32, O_POSY) _ _ _);
          [ unfold OW.tab_cells; cbn [In]; repeat (first [ left; reflexivity | right ])
          | intros E; injection E as E; unfold O_POSY, RAW_OFF, HITBOX_H_OFF in E; lia
          | intros E; injection E as E; unfold O_POSY, RAW_OFF, HITBOX_DOWN_OFF in E; lia ]. }
      rewrite E1, (LD (or_introl Rm)).
      destruct (LY Rm) as [E | E]; rewrite E; [ exact Hc | exact (my_chk_160 _ _ _ _ Hc) ].
    - (* row 5 *)
      cbn [OW.tr_s OW.tr_chk OW.tr_cells] in *. unfold OW.rd_cells in *. cbn [map fst snd] in *.
      rewrite !CM.load_eq in *. rewrite (LD (or_intror Rm)). exact Hc. }
  pose proof (R (OW.tr_s r) Hsr) as Rr.
  unfold OW.row_b in *. unfold OW.runs, OW.sym_is in Rr, Ec.
  destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |]; [ | reflexivity ].
  destruct (OW.ld32 m' pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |]; try reflexivity.
  destruct (Pos.eqb b' b) eqn:Eb; [ cbn [negb orb] | reflexivity ].
  destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b2 o2] |]; try discriminate Rr.
  rewrite <- Rr in H, Ec. cbn [negb orb] in H.
  rewrite (Hfr (Ptrofs.unsigned o') (Ptrofs.unsigned o2)). exact (Ec eq_refl _ H).
Qed.

(* M22: ObjWorld.pin_at_eq with the down-offset cell (520) kept only at a
   bhvPoleGrabbing slot (pole_pin, its one reader in the identity pins) *)
Lemma pin_at_eq_hd : forall ge pool m m' k,
  (forall id, In id [OW.POLES; OW.CANS; OW.TEXTS] -> OW.runs ge pool m' k id = OW.runs ge pool m k id) ->
  (forall ch off, In off OW.pin_offs0 -> off <> HITBOX_DOWN_OFF -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) ->
  (OW.runs ge pool m k OW.POLES = true ->
     Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF)) ->
  (OW.can_pin ge pool m k -> OW.can_pin ge pool m' k) ->
  (OW.can_traj ge pool m k -> OW.can_traj ge pool m' k) ->
  (OW.tab_at ge pool m k -> OW.tab_at ge pool m' k) ->
  OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
Proof.
  intros ge pool m m' k R L LD Dk Ct Tk (T & P & D & Tr & Tb).
  assert (Lt0 := L Mint32 O_INTERACT_TYPE ltac:(unfold OW.pin_offs0; cbn [In]; tauto)
                   ltac:(unfold O_INTERACT_TYPE, RAW_OFF, HITBOX_DOWN_OFF; lia) ltac:(tauto)).
  assert (Lx0 := L Mfloat32 O_POSX ltac:(unfold OW.pin_offs0; cbn [In]; tauto)
                   ltac:(unfold O_POSX, RAW_OFF, HITBOX_DOWN_OFF; lia) ltac:(tauto)).
  assert (Ly0 := L Mfloat32 O_POSY ltac:(unfold OW.pin_offs0; cbn [In]; tauto)
                   ltac:(unfold O_POSY, RAW_OFF, HITBOX_DOWN_OFF; lia) ltac:(tauto)).
  assert (Lz0 := L Mfloat32 O_POSZ ltac:(unfold OW.pin_offs0; cbn [In]; tauto)
                   ltac:(unfold O_POSZ, RAW_OFF, HITBOX_DOWN_OFF; lia) ltac:(tauto)).
  assert (Lp0 := L Mint32 OW.O_BPARAMS ltac:(unfold OW.pin_offs0; cbn [In]; tauto)
                   ltac:(unfold OW.O_BPARAMS, RAW_OFF, HITBOX_DOWN_OFF; lia) ltac:(tauto)).
  split; [ | split; [ | split; [ exact (Dk D) | split; [ exact (Ct Tr) | exact (Tk Tb) ] ] ] ].
  - intros t Lt. rewrite Lt0 in Lt. destruct (T t Lt) as (T1 & T2 & T3 & T4).
    rewrite (R OW.POLES (or_introl eq_refl)), (R OW.CANS (or_intror (or_introl eq_refl))), (R OW.TEXTS (or_intror (or_intror (or_introl eq_refl)))).
    split; [ exact T1 | split; [ exact T2 | split; [ | exact T4 ] ] ].
    intros Hc Ht. destruct (T3 Hc Ht) as (x & z & y & dj & Hin & Hdj & Lx & Ly & Lz).
    exists x, z, y, dj. rewrite Lx0, Ly0, Lz0. exact (conj Hin (conj Hdj (conj Lx (conj Ly Lz)))).
  - intros Hp. rewrite (R OW.POLES (or_introl eq_refl)) in Hp.
    destruct (P Hp) as (x & z & base & top & p & Hin & Lx & Ly & Lz & Ld & Lp & Ep).
    exists x, z, base, top, p. rewrite Lx0, Ly0, Lz0, (LD Hp), Lp0.
    exact (conj Hin (conj Lx (conj Ly (conj Lz (conj Ld (conj Lp Ep)))))).
Qed.

(* ---------------------------------------------------------------------- *)
(* 1. obj_w across a change of slot k0's [504, 524) (M22: was [504, 512); *)
(*    the down offset @520 is read at a pole or bhvMario slot only, HD)   *)
(* ---------------------------------------------------------------------- *)
Section DB.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's [504, 524) *)
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ off + size_chunk ch <= 504 \/ 524 <= off) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* M22: the down offset (520) kept at a bhvMario or bhvPoleGrabbing slot
     (row 4 and pole_pin, its readers) *)
  Hypothesis HD : forall k, OW.runs ge pool m k OW.MARIOS = true \/ OW.runs ge pool m k OW.POLES = true
    \/ OW.runs ge pool m k OW.REDS = true ->
    Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF).
  (* a bhvMario slot's hitbox height (row 4) kept or 160.0f after (M21:
     this replaced "k0 runs no bhvMario"), and k0's interact type is not
     POLE *)
  Hypothesis HY : forall k, OW.runs ge pool m k OW.MARIOS = true ->
    Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_H_OFF)
    \/ Mem.load Mfloat32 m' pool (k * OW.OSZ + HITBOX_H_OFF) = Some (Vsingle OW.MH_160).
  Hypothesis Htp : forall t, Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.

  Ltac sd := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ off + 4 <= 504 \/ 524 <= off) ->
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
      apply (pin_at_eq_hd ge pool m m' k (fun id _ => runs_d k id)); [ | | | exact (can_traj_d k) | | exact (Cpin k Hk) ].
      4: { apply (tab_at_hbm ge pool m m' k (fun id _ => runs_d k id)).
           - intros c Hc Nc Nd. unfold OW.tab_cells in Hc. cbn [In] in Hc.
             repeat (destruct Hc as [<- | Hc]; [ first [ exfalso; exact (Nc eq_refl) | exfalso; exact (Nd eq_refl)
                                                       | cbn [fst snd]; apply Kd; sd ] | ]).
             destruct Hc.
           - exact (fun R => HD k (match R with or_introl R1 => or_introl R1 | or_intror R2 => or_intror (or_intror R2) end)).
           - exact (HY k).
           - exact (lid_at_d k). }
      + intros ch off Hoff Nd Hch.
        assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
        unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
        destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
          first [ exfalso; exact (Nd eq_refl) | apply Kd; rewrite ?Hs; sd ].
      + exact (fun R => HD k (or_intror (or_introl R))).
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
End DB.

(* ---------------------------------------------------------------------- *)
(* 1b. PhiW across a change of MARIO'S OWN object's [504, 512) (M21)      *)
(*     RenderKeep.k_all_wc frames Mario's object whole off the windows    *)
(*     (owinc); this is its sibling for a change confined to his hitbox   *)
(*     radius / height, every other byte of memory unchanged.  PhiW reads *)
(*     there only FfWorld's ffw_hh (508: 100.0f or 160.0f; HH, after) and *)
(*     -- were Mario his own collided object of type POLE -- coll_obj_ok's *)
(*     pole cells (Hmt: his type is not POLE).                            *)
(* ---------------------------------------------------------------------- *)
Section MK.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Notation u := Ptrofs.unsigned.
  Variables (bm : block) (m m' : mem) (mb : block) (mo : ptrofs).
  Hypothesis Lmo : Mem.load Mint32 m bm 136 = Some (Vptr mb mo).
  Hypothesis Bmb : bm <> mb.
  Hypothesis NB : Ple (Mem.nextblock m) (Mem.nextblock m').
  Hypothesis PM : forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m' b o k p.
  Hypothesis LD : forall ch b z, (b <> mb \/ z + size_chunk ch <= u mo + 504 \/ u mo + 512 <= z) ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Hypothesis CL : forall gp, closed_by gp m -> gp mb <> None ->
    (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m'.
  Hypothesis HH : ffw_hh m' mb mo.
  Hypothesis Hmt : forall t, Mem.load Mint32 m mb (u mo + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.

  Lemma mLm : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
  Proof. intros ch z. apply LD. left. exact Bmb. Qed.

  Lemma mLo : forall ch z, z + size_chunk ch <= u mo + 504 \/ u mo + 512 <= z ->
    Mem.load ch m' mb z = Mem.load ch m mb z.
  Proof. intros ch z H. apply LD. right. exact H. Qed.

  Lemma mLb : forall ch b z, b <> mb -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof. intros ch b z H. apply LD. left. exact H. Qed.

  Lemma mobj_eq : forall bo oo, Mem.load Mint32 m bm 136 = Some (Vptr bo oo) -> bo = mb /\ oo = mo.
  Proof. intros bo oo H. rewrite Lmo in H. injection H as <- <-. auto. Qed.

  Lemma m_hic : height_invariant bm R_noA m -> height_invariant bm R_noA m'.
  Proof.
    intros (Hs & c & Hc & Hb). split.
    - intros v Hl. apply Hs. rewrite mLm in Hl. exact Hl.
    - exists c. split; [ | exact Hb ].
      destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
      destruct (mobj_eq bo oo H7) as (-> & ->).
      split; [rewrite mLm; exact H1 |]. split; [rewrite mLm; exact H2 |].
      split; [rewrite mLm; exact H3 |]. split; [rewrite mLm; exact H4 |].
      split; [rewrite mLm; exact H5 |]. split; [rewrite mLm; exact H6 |].
      exists mb, mo. split; [rewrite mLm; exact H7 |].
      rewrite mLo by (unfold OFS_GFXY; cbn [size_chunk]; lia). exact H8.
  Qed.

  (* a collided object: of another block, Mario's own (type not POLE), or a
     whole Object away *)
  Lemma m_coll : forall cb co, (cb <> mb \/ co = mo \/ u co + OBJ_SIZE <= u mo \/ u mo + OBJ_SIZE <= u co) ->
    coll_obj_ok m (Vptr cb co) -> coll_obj_ok m' (Vptr cb co).
  Proof.
    intros cb co Hap (b & o & t & E & Lt & Hin & Hp & Hc). injection E as -> ->.
    assert (K : forall ch o', 0 <= o' -> o' + size_chunk ch <= 608 ->
              (b = mb /\ o = mo -> o' + size_chunk ch <= 504 \/ 512 <= o') ->
              Mem.load ch m' b (u o + o') = Mem.load ch m b (u o + o')).
    { intros ch o' A B C. destruct (eq_block b mb) as [-> | N]; [ | exact (mLb ch b _ N) ].
      apply mLo. unfold OBJ_SIZE in Hap.
      destruct Hap as [N | [-> | Hf]]; [ exfalso; exact (N eq_refl) | | lia ].
      destruct (C (conj eq_refl eq_refl)); lia. }
    exists b, o, t. split; [ reflexivity | ].
    split; [ rewrite K by (first [ intros _; unfold O_INTERACT_TYPE, RAW_OFF; cbn [size_chunk]; lia
                                 | unfold O_INTERACT_TYPE, RAW_OFF; cbn [size_chunk]; lia ]); exact Lt | ].
    split; [ exact Hin | split ].
    - intros Ht. assert (Npm : ~ (b = mb /\ o = mo)).
      { intros (-> & ->). exact (Hmt t Lt Ht). }
      destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
      exists base, top. split; [ exact Hi | ].
      rewrite !K by (first [ intros Hx; exfalso; exact (Npm Hx)
                           | unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia ]).
      auto.
    - intros Ht. destruct (Hc Ht) as (y & Hi & P1). exists y. split; [ exact Hi | ].
      rewrite K by (first [ intros _; unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia
                          | unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia ]). exact P1.
  Qed.

  Lemma m_world : wmotr_world bm m -> mobj_apart bm m -> wmotr_world bm m'.
  Proof.
    intros (Hw & Hc & Hfl & Hh & Hr & Hq & Ho) Hmo.
    destruct (Hmo mb mo Lmo) as (_ & P2 & P3).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exact I.
    - exact I.
    - intros v Hl. rewrite mLm in Hl.
      destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
      exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
      rewrite (mLb _ b _ (P2 FLOOR_OFF b o (or_intror (or_intror eq_refl)) Hl)). exact Lt.
    - rewrite mLm. exact Hh.
    - rewrite mLm. exact Hr.
    - rewrite mLm. exact Hq.
    - destruct Ho as (mb' & mo' & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
      destruct (mobj_eq mb' mo' Hl) as (-> & ->).
      exists mb, mo, s, n. split; [rewrite mLm; exact Hl |].
      split; [rewrite mLo by (unfold O_INTERACT_STATUS, RAW_OFF; cbn [size_chunk]; lia); exact Ls |].
      split; [exact Hs |].
      split; [rewrite mLo by (unfold NUMCOLL_OFF; cbn [size_chunk]; lia); exact Ln |].
      split; [exact Hn |].
      intros i v Hi Hl2.
      rewrite mLo in Hl2 by (unfold COLL_OFF; cbn [size_chunk]; lia).
      pose proof (Hall i v Hi Hl2) as Hok. pose proof Hok as (cb & co & t & -> & _).
      exact (m_coll cb co (P3 i cb co ltac:(lia) Hl2) Hok).
  Qed.

  Lemma m_mobj : mobj_apart bm m -> mobj_apart bm m'.
  Proof.
    intros Hmo mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
    destruct (Hmo mb mo Hl) as (P1 & P2 & P3).
    split; [exact P1 |]. split.
    - intros off sb so Hoff Hl'. rewrite mLm in Hl'. exact (P2 off sb so Hoff Hl').
    - intros i cb co Hi Hl'. rewrite mLo in Hl' by (unfold COLL_OFF; cbn [size_chunk]; lia).
      exact (P3 i cb co Hi Hl').
  Qed.

  Lemma m_ffw_ne : ffw G bm m -> forall b, Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> b <> mb.
  Proof.
    intros (_ & EX & _) b Hb.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    assert (b = ab) by congruence. subst b.
    refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10.
  Qed.


  Lemma m_used : used_ok bm m -> used_ok bm m'.
  Proof.
    intros U a La. rewrite mLm in La. destruct (U a La) as (U1 & U2).
    assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
    { intros ub uo A. split; [exact (proj1 A) |]. intros mb' mo' Hl. rewrite mLm in Hl. exact (proj2 A mb' mo' Hl). }
    (* the used object: another block, or a whole Object from Mario's *)
    assert (Ku : forall ub uo, used_apart bm m ub uo -> forall ch o', 0 <= o' -> o' + size_chunk ch <= 608 ->
              Mem.load ch m' ub (u uo + o') = Mem.load ch m ub (u uo + o')).
    { intros ub uo (_ & A) ch o' H1 H2. destruct (A mb mo Lmo) as [N | F]; [ exact (mLb ch ub _ N) | ].
      unfold OBJ_SPAN in F. destruct (eq_block ub mb) as [-> | N]; [ apply mLo; lia | exact (mLb ch ub _ N) ]. }
    split.
    - intros Hp. destruct (U1 Hp) as (ub & uo & Lu & LPo & A & (S & PP) & V).
      destruct (PP mb mo Lmo) as (Eu & p & Lp & Fp & Rp). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |].
      split; [| split; [exact (Ap _ _ A) | split]].
      + destruct LPo as (base & top & Hin & Ht & P1 & P2 & P3).
        exists base, top. split; [exact Hin |]. split; [exact Ht |].
        rewrite !(Ku mb uo A) by (unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia).
        auto.
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. exists p.
        rewrite mLo by (unfold POLEPOS_OFF, RAW_OFF; cbn [size_chunk]; lia). exact (conj Lp (conj Fp Rp)).
      + intros w Lv. rewrite mLm in Lv. exact (V w Lv).
    - intros Hcn. destruct (U2 Hcn) as (ub & uo & Lu & CO & A & (S & CP)).
      destruct (CP mb mo Lmo) as (Eu & CC). subst ub.
      exists mb, uo. split; [rewrite mLm; exact Lu |]. split; [| split; [exact (Ap _ _ A) |]].
      + destruct CO as (y & Hin & P1).
        exists y. split; [exact Hin |].
        rewrite (Ku mb uo A) by (unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia). exact P1.
      + split; [exact S |]. intros mb' mo' Hl. rewrite mLm in Hl. destruct (mobj_eq mb' mo' Hl) as (-> & ->).
        split; [reflexivity |]. intros i cb co Hi Hl2.
        rewrite mLo in Hl2 by (unfold COLL_OFF; cbn [size_chunk]; lia). exact (CC i cb co Hi Hl2).
  Qed.

  Lemma m_ffw : ffw G bm m -> ffw G bm m'.
  Proof.
    intros (Hgn & EX & FD).
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
    assert (Gmb : gp mb <> None) by exact (closed_load gp m Mint32 bm 136 _ HC HM Lmo).
    assert (Nab : ab <> mb)
      by (refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10).
    assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
      by (intros b ofs k p Hb Hp; exact (PM b ofs k p Hb Hp)).
    assert (Hld : keepR rl m m').
    { intros ch b z _ Nr. apply mLb. intros ->. apply (wreg_off _ _ _ _ Nr). exact (ffw_wregF_bo _ _ _ _ FWF). }
    destruct (CL gp HC Gmb HS) as (gp' & Hg & HC').
    assert (W2 : Wff G m' gp' SZ_SURFACE rl) by exact (Wff_keep2 G m m' rl NB Hperm Hld gp gp' Hg W).
    pose proof (wptr_keep_rl G bm m m' _ FWF Hgn Hld) as WK.
    apply (ffw_rebuild_ch G bm m m' _ gp' FWF (Ple_trans _ _ _ Hgn NB) NB Hg HC' WK); ffw_simpl.
    - exact W2.
    - exact (floor_data_keep2 G m m' rl NB Hperm Hld gp W WK FD).
    - intros z ch _. apply mLm.
    - exact (mLb Mint32 ab 8 Nab).
    - apply mLo; unfold FFW_THROW; cbn [size_chunk]; lia.
    - apply mLo; unfold FFW_HD; cbn [size_chunk]; lia.
    - intros i cb co Hi Hl. rewrite mLo in Hl by (unfold FFW_COLL; cbn [size_chunk]; lia).
      exact (conj (Co i cb co Hi Hl) (Cd i cb co Hi Hl)).
    - exact HH.
    - apply (ffw_surf_ok_kept G bm m m' _ FWF). intros z ch _. apply mLm.
  Qed.

  Lemma m_anim_w : ffw G bm m -> AnimWorld.anim_w G bm m -> AnimWorld.anim_w G bm m'.
  Proof.
    intros (Hgn & EX & FD) AW.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & ST).
    pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & E1 & E2 & E3 & E4 & (E5 & RG) & Z1 & Z2 & Z3
                     & P & T & GA & TA & AC & Hbm).
    assert (ab' = ab) by congruence. subst ab'.
    rewrite Lb in L8. injection L8 as <- <-.
    destruct (mobj_eq mb' mo' Lm) as (-> & ->).
    match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
    assert (Nab : ab <> mb)
      by (refine (proj1 (D4 ab (or_introl _))); cbn [In]; auto 10).
    assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
      by (intros b ofs k p Hb Hp; exact (PM b ofs k p Hb Hp)).
    assert (Hld : keepR rl m m').
    { intros ch b z _ Nr. apply mLb. intros ->. apply (wreg_off _ _ _ _ Nr). exact (ffw_wregF_bo _ _ _ _ FWF). }
    assert (NT : forall id b, Genv.find_symbol G id = Some b -> b <> btab)
      by (intros id b H; exact (proj1 (Sy id b H))).
    pose proof (AnimKeep.tab_roff G bm m _ _ _ _ _ FWF B) as Ntab. ffw_simpl_in Ntab.
    assert (Nga : ~ rblk rl bga).
    { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
      refine (ffw_rl_not_sym G bm m _ _ bga FWF Sga ltac:(vm_compute; reflexivity) _ _ _);
        cbn [fw_bo fw_bt];
        first [ congruence | exact (AnimKeep.symne_ids G _ _ _ _ Sga Hbm eq_refl)
              | exact (not_eq_sym (AnimKeep.symne_ids G _ _ _ _ Hbm Sga eq_refl)) ]. }
    pose proof (anim_base_keep G bm m m' gp rl ab bga bauc btab otab bt ot mb mo B W Ntab Nga
                  NB Hperm Hld (mLm Mint32 136) (mLb Mint32 ab 0 Nab)
                  (mLb Mint32 ab 8 Nab) (mLm Mint32 144) (mLm Mint32 156)) as B'.
    exists ab, bga, bauc, btab, otab, bt, ot, mb, mo. split; [exact B' |].
    intros a La0 Ia. rewrite mLm in La0. pose proof (ST a La0 Ia) as Sa.
    destruct Sa as [((i & Li0 & Ni) & C) | (k & Hk & (A1 & A2 & A3 & A4 & Fr & A6))].
    - left. split.
      + exists i. rewrite mLo by (cbn [size_chunk]; lia). split; assumption.
      + rewrite (mLb Mint32 ab 4 Nab). exact C.
    - right. exists k. split; [exact Hk |].
      split; [rewrite (mLb Mint32 ab 4 Nab); exact A1 |].
      split; [rewrite mLo by (cbn [size_chunk]; lia); exact A2 |].
      split; [rewrite mLo by (cbn [size_chunk]; lia); exact A3 |].
      split; [rewrite mLo by (cbn [size_chunk]; lia); exact A4 |].
      split; [ destruct Fr as (f & Rf & L64); exists f; split;
               [ exact Rf | rewrite mLo by (cbn [size_chunk]; lia); exact L64 ] | ].
      intros rel ch v Hin. rewrite (mLb ch bt _ E3). exact (A6 rel ch v Hin).
  Qed.

  Lemma m_ffw_ne_rd : ffw G bm m -> lvl_w G m -> forall b,
    lw_blk G m b \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> b <> mb.
  Proof.
    intros (_ & EX & _) LW b Hb.
    ffw_unpack EX.
    destruct (mobj_eq bo oo Lo) as (-> & ->).
    exact (lvl_rd_not_sym G m b _ _ LW Hb (ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)).
  Qed.

  Lemma m_lvl : ffw G bm m -> lvl_w G m -> lvl_w G m'.
  Proof.
    intros Hf Hl.
    apply (AnimKeep.lvl_w_keep_ne G m m' (fun b => b <> mb)); [ | | exact Hl ].
    - intros b Hb. exact (m_ffw_ne_rd Hf Hl b Hb).
    - intros ch b z N. exact (mLb ch b z N).
  Qed.

  Theorem m_all : phiw lp bm m -> phiw lp bm m'.
  Proof.
    intros (Hh & Hw & Hmo & Hf & Hu & Haw & Hl).
    split; [exact (m_hic Hh) |]. split; [exact (m_world Hw Hmo) |].
    split; [exact (m_mobj Hmo) |].
    split; [exact (m_ffw Hf) |]. split; [exact (m_used Hu) |].
    split; [exact (m_anim_w Hf Haw) |]. exact (m_lvl Hf Hl).
  Qed.
End MK.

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

(* M21: no WMotR pole is 100 or 160 tall (a bhvMario slot's hitbox
   height, ObjWorld row 4), so a bhvMario slot is no low pole *)
Lemma pole_hb_ne :
  forallb (fun bt => negb (OW.veqb (f32z (snd bt - fst bt)) (Vsingle OW.MH_100))
                     && negb (OW.veqb (f32z (snd bt - fst bt)) (Vsingle OW.MH_160))) wmotr_pole_list = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. ClearKeep.Pc across the store                                       *)
(* ---------------------------------------------------------------------- *)
Section HB.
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
  (* M22: [504, 524) (was [504, 512)): SET_HITBOX_WITH_OFFSET's down offset @520 too *)
  Hypothesis Hz0 : k0 * OW.OSZ + 504 <= z0 /\ z0 + 4 <= k0 * OW.OSZ + 524.
  Hypothesis S : Mem.store ch g pool z0 v = Some m1.

  Lemma LO : forall ch' b z, b <> pool -> Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros ch' b z N. exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl N)). Qed.

  Lemma LOs : forall id b ch' z, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    Mem.load ch' m1 b z = Mem.load ch' g b z.
  Proof. intros id b ch' z Hs N. apply LO. exact (ObjExit.SNE lp _ _ _ _ Hs Hpool N). Qed.

  (* a cell of slot j, off k0's [504, 524) *)
  Lemma LPw : forall ch' z j, j * OW.OSZ <= z -> z + size_chunk ch' <= j * OW.OSZ + OW.OSZ ->
    (j <> k0 \/ z + size_chunk ch' <= k0 * OW.OSZ + 504 \/ k0 * OW.OSZ + 524 <= z) ->
    Mem.load ch' m1 pool z = Mem.load ch' g pool z.
  Proof.
    intros ch' z j A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch.
    pose proof (size_chunk_pos ch'). pose proof Hz0. unfold OW.OSZ in *.
    destruct (Z.lt_trichotomy j k0) as [L | [<- | L]]; [ left; nia | | right; nia ].
    destruct C as [C | [C | C]]; [ exfalso; exact (C eq_refl) | left; lia | right; lia ].
  Qed.

  Lemma LPs : forall ch' k off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (k <> k0 \/ off + size_chunk ch' <= 504 \/ 524 <= off) ->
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
                 | right; left; cbn [size_chunk]; lia ].
  Qed.

  Lemma CLm : forall gp, closed_by gp g -> closed_by gp m1.
  Proof. intros gp Hc. exact (ObjExit.nvB_closed _ gp g m1 Hc NV NB (fun b F => False_ind _ F)). Qed.

  Section RUNS.
    (* k0 runs neither bhvMario nor bhvPoleGrabbing, sits in a list, and
       either runs bhvCannon or no special script (ObjWorld.sp_scripts) *)
    Hypothesis Rm : OW.runs G pool g k0 OW.MARIOS = false.
    Hypothesis Rp : OW.runs G pool g k0 OW.POLES = false.
    (* 2026-12-24: nor bhvRedCoin (row 5 reads its down offset) *)
    Hypothesis Rr : OW.runs G pool g k0 OW.REDS = false.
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
    destruct pin_k0 as (T & _). destruct (T t Lt) as (_ & _ & T3 & _).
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

  (* M21: obj_w given row 4's height cell kept or 160.0f after, and k0's
     type not POLE (ow1 below, and ow1M at a bhvMario slot) *)
  Lemma ow1g : (forall k, OW.runs G pool g k OW.MARIOS = true \/ OW.runs G pool g k OW.POLES = true
      \/ OW.runs G pool g k OW.REDS = true ->
      Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 g pool (k * OW.OSZ + HITBOX_DOWN_OFF)) ->
    (forall k, OW.runs G pool g k OW.MARIOS = true ->
      Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 g pool (k * OW.OSZ + HITBOX_H_OFF)
      \/ Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_H_OFF) = Some (Vsingle OW.MH_160)) ->
    (forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
       Int.unsigned t <> INTERACT_POLE) ->
    OW.obj_w G bm m1.
  Proof.
    intros HD HY Htp.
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
    exact (obj_w_hb g m1 G pool k0 LPs HD HY Htp Hpool bm K KS KC Kbm KSc How).
  Qed.

  Lemma ow1 : OW.obj_w G bm m1.
  Proof.
    apply ow1g; [ | | exact Ht_g ].
    { intros k R. apply LPs; [ unfold HITBOX_DOWN_OFF; lia | unfold HITBOX_DOWN_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
      left. intros ->. rewrite Rm, Rp, Rr in R. destruct R as [R | [R | R]]; discriminate R. }
    intros k R. left.
    apply LPs; [ unfold HITBOX_H_OFF; lia | unfold HITBOX_H_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
    left. intros ->. rewrite Rm in R. discriminate R.
  Qed.

  Theorem hb_pc : Pc m1.
  Proof. exact (conj ok1 (conj phi1 (conj ad1 (conj ps1 ow1)))). Qed.
  End RUNS.

  (* ---- M21: the same at a bhvMario slot k0 (SET_HITBOX(37, 160)): the
     store is the radius (504, read by no clause) or the height 160.0f
     (508: row 4 and ffw_hh accept it).  k0 is Mario's own object (PhiW
     by MK's m_all) or another bhvMario slot (RE-PINNED, Qy: its type is
     not POLE by pin_at, and it is no low pole: row 4 pins its height to
     100.0f / 160.0f, no WMotR pole is that tall, pole_hb_ne) ---- *)
  Section RUNSM.
    Hypothesis RmM : OW.runs G pool g k0 OW.MARIOS = true.
    Hypothesis RpM : OW.runs G pool g k0 OW.POLES = false.
    Hypothesis HringM : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
      OW.rings g pool la = Some rs -> In k0 (concat rs).
    Hypothesis Hval : z0 = k0 * OW.OSZ + 504 \/ (z0 = k0 * OW.OSZ + 508 /\ ch = Mfloat32 /\ v = Vsingle OW.MH_160).

  Lemma HtM : forall t, Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE.
  Proof.
    intros t Lt E. destruct (pin_k0 HringM) as (T & _). destruct (T t Lt) as (T1 & _).
    pose proof (T1 E) as R. rewrite RpM in R. discriminate R.
  Qed.

  Lemma HYM : forall k, OW.runs G pool g k OW.MARIOS = true ->
    Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 g pool (k * OW.OSZ + HITBOX_H_OFF)
    \/ Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_H_OFF) = Some (Vsingle OW.MH_160).
  Proof.
    intros k _. destruct (Z.eq_dec k k0) as [-> | Nk].
    - destruct Hval as [E | (E & -> & ->)].
      + left. apply (Mem.load_store_other _ _ _ _ _ _ S). right. right.
        rewrite Hch, E. unfold HITBOX_H_OFF. lia.
      + right. rewrite E in S. unfold HITBOX_H_OFF. exact (Mem.load_store_same _ _ _ _ _ _ S).
    - left. apply LPs; [ unfold HITBOX_H_OFF; lia | unfold HITBOX_H_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
      left. exact Nk.
  Qed.

  Lemma Hz0M : z0 + 4 <= k0 * OW.OSZ + 512.
  Proof. rewrite <- Hch. destruct Hval as [E | (E & -> & _)]; rewrite E; cbn [size_chunk]; lia. Qed.

  Lemma HDM : forall k, OW.runs G pool g k OW.MARIOS = true \/ OW.runs G pool g k OW.POLES = true
      \/ OW.runs G pool g k OW.REDS = true ->
    Mem.load Mfloat32 m1 pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 g pool (k * OW.OSZ + HITBOX_DOWN_OFF).
  Proof.
    intros k _. destruct (Z.eq_dec k k0) as [-> | Nk].
    - apply (Mem.load_store_other _ _ _ _ _ _ S). right. right. rewrite Hch. pose proof Hz0M. unfold HITBOX_DOWN_OFF. lia.
    - apply LPs; [ unfold HITBOX_DOWN_OFF; lia | unfold HITBOX_DOWN_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
      left. exact Nk.
  Qed.

  Lemma ow1M : OW.obj_w G bm m1.
  Proof. exact (ow1g HDM HYM HtM). Qed.

  Lemma nlp_mario : low_pole_obj g pool (k0 * OW.OSZ) -> False.
  Proof.
    intros (base & top & Hin & _ & _ & _ & L3).
    destruct (pin_k0 HringM) as (_ & _ & _ & _ & TB).
    pose proof RmM as R. unfold OW.runs in R.
    destruct (OW.ld32 g pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | b o] |] eqn:Lc; try discriminate R.
    unfold OW.sym_is in R. destruct (Genv.find_symbol G OW.MARIOS) as [bM |] eqn:HbM; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst b.
    destruct (OW.mario_hbox_at G pool g k0 bM o TB HbM Lc) as (_ & Lh).
    rewrite L3 in Lh.
    pose proof (proj1 (forallb_forall _ _) pole_hb_ne (base, top) Hin) as N. cbn beta in N.
    apply andb_prop in N as [N1 N2]. apply negb_true_iff in N1, N2. cbn [fst snd] in N1, N2.
    destruct Lh as [Lh | Lh];
      [ assert (E : f32z (top - base) = Vsingle OW.MH_100) by congruence; rewrite E in N1
      | assert (E : f32z (top - base) = Vsingle OW.MH_160) by congruence; rewrite E in N2 ];
      unfold OW.veqb in *.
    - destruct (Val.eq (Vsingle OW.MH_100) (Vsingle OW.MH_100)) as [_ | X]; [ discriminate N1 | exact (X eq_refl) ].
    - destruct (Val.eq (Vsingle OW.MH_160) (Vsingle OW.MH_160)) as [_ | X]; [ discriminate N2 | exact (X eq_refl) ].
  Qed.

  Lemma phi1M : phiw lp bm m1.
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
    assert (Ukm : u (Ptrofs.repr (km * OW.OSZ)) = km * OW.OSZ) by exact (Uj km Rkm).
    assert (Bpl : bm <> pool) by (apply (ObjExit.SNE lp _ _ _ _ Hbm_sym Hpool); vm_compute; discriminate).
    assert (NB' : Ple (Mem.nextblock g) (Mem.nextblock m1)) by (rewrite NB; apply Ple_refl).
    assert (PM : forall b o k p, Plt b (Mem.nextblock g) -> Mem.perm g b o k p -> Mem.perm m1 b o k p).
    { intros b o k p _ Hp. exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ Hp). }
    destruct (Z.eq_dec km k0) as [-> | Nk].
    - (* Mario's own object: MK *)
      assert (LDm : forall ch' b z', (b <> pool \/ z' + size_chunk ch' <= u (Ptrofs.repr (k0 * OW.OSZ)) + 504
                                       \/ u (Ptrofs.repr (k0 * OW.OSZ)) + 512 <= z') ->
                Mem.load ch' m1 b z' = Mem.load ch' g b z').
      { intros ch' b z' H. destruct (eq_block b pool) as [-> | Np]; [ | exact (LO _ _ _ Np) ].
        rewrite Ukm in H. destruct H as [N | H]; [ exfalso; exact (N eq_refl) | ].
        apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Hch. pose proof Hz0. pose proof Hz0M. lia. }
      assert (CLm' : forall gp, closed_by gp g -> gp pool <> None ->
                (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
                exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1).
      { intros gp HC _ _. exists gp. split; [ intros b H; exact H | exact (CLm gp HC) ]. }
      assert (HH1 : ffw_hh m1 pool (Ptrofs.repr (k0 * OW.OSZ))).
      { unfold ffw_hh. rewrite Ukm.
        destruct Hval as [E | (E & -> & ->)].
        - pose proof Hphi as (_ & _ & _ & (_ & (d & F) & _) & _).
          pose proof (ff_Lo _ _ _ _ F) as Lo. destruct (ff_HH _ _ _ _ F) as (h & Lh & Eh).
          assert (E2 : Some (Vptr (fw_bo d) (fw_oo d)) = Some (OW.slot_v pool k0)) by (rewrite <- Lo; exact Lb).
          unfold OW.slot_v in E2. injection E2 as Eb Eo. rewrite Eb, Eo, Ukm in Lh.
          exists h. split; [ | exact Eh ].
          rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Lh | ].
          right. right. rewrite Hch, E. unfold FFW_HH. lia.
        - exists OW.MH_160. split; [ | right; reflexivity ].
          rewrite E in S. unfold FFW_HH. exact (Mem.load_store_same _ _ _ _ _ _ S). }
      assert (Hmt : forall t, Mem.load Mint32 g pool (u (Ptrofs.repr (k0 * OW.OSZ)) + O_INTERACT_TYPE) = Some (Vint t) ->
                Int.unsigned t <> INTERACT_POLE) by (rewrite Ukm; exact HtM).
      exact (m_all lp bm g m1 pool (Ptrofs.repr (k0 * OW.OSZ)) Lb Bpl NB' PM LDm CLm' HH1 Hmt Hphi).
    - (* another bhvMario slot: re-pinned (Qy) *)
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
        by (intros co Eq _; exact (coll1 co Eq HtM)).
      assert (QyP : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
                low_pole_obj g pool (u co) -> low_pole_obj m1 pool (u co)).
      { intros co Eq _ Hl. unfold Qy, Q0 in Eq. rewrite Eq in Hl. exfalso. exact (nlp_mario Hl). }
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
  Qed.

  Theorem hbm_pc : Pc m1.
  Proof. exact (conj ok1 (conj phi1M (conj ad1 (conj ps1 ow1M)))). Qed.
  End RUNSM.
  End PC.

End HB.

(* ---------------------------------------------------------------------- *)
(* 4. The writers (computed over every reachable VM state): a SET_HITBOX   *)
(*    word outside the pole window is bhvMario's (37, 160), bhvCannon's,   *)
(*    or one of a script running no special state                          *)
(* ---------------------------------------------------------------------- *)
Definition hb_cls_b (st : vst) : bool :=
  implb (opc st =? 35)
    (ObjInv.Wpb st || (negb (Pos.eqb (v_s st) OW.POLES) && negb (Pos.eqb (v_s st) OW.REDS)
       && (Pos.eqb (v_s st) OW.MARIOS || Pos.eqb (v_s st) OW.CANS
           || negb (existsb (Pos.eqb (v_s st)) OW.sp_scripts)))).

Lemma hb_cls_ok : forallb hb_cls_b vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hb_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 35 ->
  ~ ObjInv.Wp st ->
  v_s st <> OW.POLES /\ v_s st <> OW.REDS /\ (v_s st = OW.MARIOS \/ v_s st = OW.CANS \/ ~ In (v_s st) OW.sp_scripts).
Proof.
  intros st w Hst Hw Ho Hnw. pose proof (proj1 (forallb_forall _ _) hb_cls_ok st Hst) as H.
  unfold hb_cls_b, opc, w0 in H. rewrite Hw, Ho in H. change (35 =? 35) with true in H. cbn [implb] in H.
  destruct (ObjInv.Wpb st) eqn:Ew; [ exfalso; apply Hnw; apply ObjInv.Wp_b; exact Ew | ].
  cbn [orb] in H. apply andb_prop in H as [H1 H2]. apply andb_prop in H1 as [H1 H1r].
  apply negb_true_iff in H1, H1r.
  split; [ intros E; rewrite E, Pos.eqb_refl in H1; discriminate H1 | ].
  split; [ intros E; rewrite E, Pos.eqb_refl in H1r; discriminate H1r | ].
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

(* M22: SET_HITBOX_WITH_OFFSET's reachable words (vm): bhv1Up,
   bhv1UpWalking, bhv1UpRunningAway, bhvHidden1UpInPole, each word 3,
   (30, 30, down offset 0) -- none runs bhvMario, bhvPoleGrabbing or a
   special script, none in the pole window *)
Definition hbo_cls_b (st : vst) : bool :=
  implb (opc st =? 43)
    (negb (Pos.eqb (v_s st) OW.POLES) && negb (Pos.eqb (v_s st) OW.MARIOS) && negb (Pos.eqb (v_s st) OW.REDS)
     && negb (existsb (Pos.eqb (v_s st)) OW.sp_scripts)).

Lemma hbo_cls_ok : forallb hbo_cls_b vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hbo_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 43 ->
  v_s st <> OW.POLES /\ v_s st <> OW.MARIOS /\ v_s st <> OW.REDS /\ ~ In (v_s st) OW.sp_scripts.
Proof.
  intros st w Hst Hw Ho. pose proof (proj1 (forallb_forall _ _) hbo_cls_ok st Hst) as H.
  unfold hbo_cls_b, opc, w0 in H. rewrite Hw, Ho in H. change (43 =? 43) with true in H. cbn [implb] in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2r]. apply andb_prop in H as [H1 H2].
  apply negb_true_iff in H1, H2, H2r, H3.
  split; [ intros E; rewrite E, Pos.eqb_refl in H1; discriminate H1 | ].
  split; [ intros E; rewrite E, Pos.eqb_refl in H2; discriminate H2 | ].
  split; [ intros E; rewrite E, Pos.eqb_refl in H2r; discriminate H2r | ].
  intros Hin.
  assert (E : existsb (Pos.eqb (v_s st)) OW.sp_scripts = true)
    by (apply existsb_exists; exists (v_s st); split; [ exact Hin | apply Pos.eqb_refl ]).
  rewrite E in H3. discriminate H3.
Qed.
