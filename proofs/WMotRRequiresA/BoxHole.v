(* BoxHole.v -- the invariant after writes to the bytes Hole of one slot running bhvExclamationBox (LidHole for the box).          *)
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
From SM64.Proofs.WMotRRequiresA Require ObjExit FieldWin ObjVmSwap ObjInv SlotHole.
From SM64.Proofs.WMotRRequiresA Require BlindKeep ObjPhase SurfXf RedRoom ObjAlloc ObjCreate ObjFrame NvTab ObjRows SpawnPc UnloadRows StepFree GsfrKeep PreKeep.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

Module SH := SlotHole.
Module OLP := object_list_processor.
Module RR := RedRoom.
Module BS := SM64.Generated.behavior_script.


(* the bytes of the slot kept *)
Definition SPW (a b : Z) : Prop :=
  b <= 2 \/ (4 <= a /\ b <= 20) \/ (24 <= a /\ b <= 44) \/ (56 <= a /\ b <= 140) \/ (184 <= a /\ b <= 220) \/ (256 <= a /\ b <= 300) \/ (312 <= a /\ b <= 332)
  \/ (336 <= a /\ b <= 380) \/ (396 <= a /\ b <= 408) \/ (412 <= a /\ b <= 504) \/ 524 <= a.
(* the interact type and oFlags of the slot at o: kept, or a type no pin and no pole or cannon clause reads, and flags with the box's mask clear *)
Definition tyk (m m' : mem) (pool : block) (o : Z) : Prop :=
  (Mem.load Mint32 m' pool (o + O_INTERACT_TYPE) = Mem.load Mint32 m pool (o + O_INTERACT_TYPE)
  \/ exists t, Mem.load Mint32 m' pool (o + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types
     /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT)
  /\ (Mem.load Mint32 m' pool (o + OW.O_OFLAGS) = Mem.load Mint32 m pool (o + OW.O_OFLAGS)
     \/ exists f, Mem.load Mint32 m' pool (o + OW.O_OFLAGS) = Some (Vint f) /\ Int.and f (OW.msk OW.BOXS) = Int.zero).

(* bit 0 (ACTIVE) of the activeFlags of the slot at o: all obj_w reads of
   them at a listed slot (cur_obj_update's tail changes bits 1 and 3) *)
Notation fb0 := SlotHole.fb0.

Section OWH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPW off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  Hypothesis HLI : OW.runs ge pool m k0 OW.BOXS = true.
  Hypothesis HAc : exists a, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 6.
  Hypothesis HTy : tyk m m' pool (k0 * OW.OSZ).


  Ltac sd := unfold SPW, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma fb_d : forall k, fb0 m' pool (k * OW.OSZ) = fb0 m pool (k * OW.OSZ).
  Proof.
    intros k. unfold fb0. rewrite Kd by sd. reflexivity.
  Qed.
  Lemma act_f : forall k c, (exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c) ->
    exists f, Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c.
  Proof.
    intros k c (f & L & E). pose proof (fb_d k) as H. unfold fb0 in H. rewrite L in H.
    destruct (Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS)) as [[| f' | | | |] |]; try discriminate H.
    assert (H' : Int.and f' Int.one = Int.and f Int.one) by congruence.
    exists f'. split; [ reflexivity | rewrite H'; exact E ].
  Qed.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ SPW off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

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

  Lemma is_bhv_d : forall k id, OW.is_bhv ge pool m k id -> OW.is_bhv ge pool m' k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kd by sd. exact (conj Hs L). Qed.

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

  Lemma act_tie : forall bh t, In (bh, t) OW.act_pairs -> In bh OW.tie_bhvs.
  Proof.
    intros bh t H. unfold OW.act_pairs in H. cbn [In] in H. unfold OW.tie_bhvs. cbn [In].
    destruct H as [E | [E | [E | []]]]; injection E as <- _; tauto.
  Qed.
  Lemma jump_dead : existsb (Pos.eqb behavior_data._bhvJumpingBox) OW.live_bhvs = false. Proof. vm_compute. reflexivity. Qed.
  Lemma act_d : forall k, OW.bhv_at ge pool m k -> OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k T H bh t Hin Hb. destruct (Z.eq_dec k k0) as [-> | Nk].
    2: { destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R). exists a. rewrite Kd by sd. exact (conj La R). }
    destruct HAc as (a & La & R). exists a. split; [ exact La | ].
    unfold OW.act_pairs in Hin. cbn [In] in Hin. destruct Hin as [E | [E | [E | []]]]; injection E as <- <-.
    - exfalso. destruct T as (id & Iid & (b & Sb & Lb)). destruct (is_bhv_d' _ _ Hb) as (b1 & Sb1 & Lb1). rewrite Lb in Lb1. injection Lb1 as <-.
      pose proof (Genv.genv_vars_inj _ _ _ Sb Sb1) as ->. pose proof (proj1 (OW.bhv_ids_in _ Iid)) as L.
      assert (Q : existsb (Pos.eqb behavior_data._bhvJumpingBox) OW.live_bhvs = true) by (apply existsb_exists; eexists; split; [ exact L | apply Pos.eqb_refl ]).
      rewrite jump_dead in Q. discriminate Q.
    - match goal with |- _ <= _ < ?t => replace t with 7 by (vm_compute; reflexivity) end. lia.
    - match goal with |- _ <= _ < ?t => replace t with 6 by (vm_compute; reflexivity) end. lia.
  Qed.

  Lemma only_box : forall id b, Genv.find_symbol ge id = Some b -> OW.runs ge pool m k0 id = true -> id = OW.BOXS.
  Proof.
    intros id b Hs R. pose proof HLI as R'. unfold OW.runs in R, R'. destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | bc oc] |]; try discriminate R.
    unfold OW.sym_is in R, R'. rewrite Hs in R. destruct (Genv.find_symbol ge OW.BOXS) as [br |] eqn:Hr; [ | discriminate R' ].
    apply Pos.eqb_eq in R. apply Pos.eqb_eq in R'. subst b br. exact (Genv.genv_vars_inj _ _ _ Hs Hr).
  Qed.
  Lemma nbox : forall id, Pos.eqb id OW.BOXS = false -> OW.runs ge pool m k0 id = false.
  Proof.
    intros id N. destruct (OW.runs ge pool m k0 id) eqn:R; [ exfalso | reflexivity ].
    destruct (Genv.find_symbol ge id) as [b |] eqn:Hs.
    - rewrite (only_box id b Hs R), Pos.eqb_refl in N. discriminate N.
    - unfold OW.runs in R. destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | bc oc] |]; try discriminate R.
      unfold OW.sym_is in R. rewrite Hs in R. discriminate R.
  Qed.

  Ltac k6 := vm_compute; reflexivity.
  Lemma ne_of_runs : forall k id, OW.runs ge pool m k id = true -> Pos.eqb id OW.BOXS = false -> k <> k0.
  Proof. intros k id R N ->. rewrite (nbox id N) in R. discriminate R. Qed.
  Lemma KT : OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0.
  Proof.
    intros _ b o Hs L. exfalso. assert (R : OW.runs ge pool m' k0 OW.CANS = true) by (unfold OW.runs; rewrite L; unfold OW.sym_is; rewrite Hs; apply Pos.eqb_refl).
    rewrite runs_d, (nbox OW.CANS ltac:(vm_compute; reflexivity)) in R. discriminate R.
  Qed.
  Lemma old_ty : OW.pin_at ge pool m k0 -> forall t, Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT.
  Proof.
    intros (P & _) t L. destruct (proj1 HTy) as [Ek | (t1 & L1 & _ & N1 & N2 & N3)]; [ | rewrite L in L1; injection L1 as <-; exact (conj N1 (conj N2 N3)) ].
    rewrite Ek in L. destruct (P t L) as (P1 & P2 & _ & P4). split; [ | split ]; intros Et.
    - specialize (P1 Et). rewrite (nbox OW.POLES ltac:(vm_compute; reflexivity)) in P1. discriminate P1.
    - specialize (P2 Et). rewrite (nbox OW.CANS ltac:(vm_compute; reflexivity)) in P2. discriminate P2.
    - specialize (P4 Et). rewrite (nbox OW.TEXTS ltac:(vm_compute; reflexivity)) in P4. discriminate P4.
  Qed.

  Lemma kind_d : forall k, (k = k0 -> OW.pin_at ge pool m k0) -> (forall t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
      Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> True) ->
    OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k Pk T KO. destruct (Z.eq_dec k k0) as [-> | Nk0].
    { assert (L : exists t, Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types).
      { destruct (proj1 HTy) as [Ek | (t1 & L1 & I1 & _)]; [ | exists t1; exact (conj L1 I1) ].
        destruct KO as (t & Lt & Hin & _). exists t. rewrite Ek. exact (conj Lt Hin). }
      destruct L as (t & L & Hin). destruct (old_ty (Pk eq_refl) t L) as (N1 & N2 & _).
      exists t. split; [ exact L | split; [ exact Hin | ] ]. split; [ | split; [ | split ] ]; intros E; contradiction. }
    destruct KO as (t & Lt & Hin & Hp & Hc & Hpx & Hcx). pose proof (T t Lt) as Tk.
    exists t.
    split; [ rewrite Kd by sd; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
    - intros E. pose proof (Tk (or_introl E)) as Nk. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
      exists base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. pose proof (Tk (or_intror E)) as Nk. destruct (Hc E) as (y & Hy & L). exists y. rewrite Kd by sd. exact (conj Hy L).
    - intros E. pose proof (Tk (or_introl E)) as Nk. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. pose proof (Tk (or_intror E)) as Nk. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite !Kd by sd. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.

  Lemma red_d : forall k, (k = k0 -> OW.is_bhv ge pool m k0 OW.HSTARS -> OW.runs ge pool m k0 OW.HSTARS = true) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k Tie (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb.
      destruct (R (is_bhv_d' k _ Hb)) as (c & Lc & Rc). exists c. rewrite Kd; [ exact (conj Lc Rc) | sd | sd | left ].
      intros E. pose proof (Tie E (eq_ind k (fun j => OW.is_bhv ge pool m j OW.HSTARS) (is_bhv_d' k _ Hb) k0 E)) as Q. rewrite (nbox OW.HSTARS ltac:(vm_compute; reflexivity)) in Q. discriminate Q.
  Qed.

  Lemma sdyn_d : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof. intros k. unfold OW.sdyn. rewrite !runs_d. reflexivity. Qed.

  Lemma coll_set_d : forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros k. apply (OW.coll_set_ext ge pool m m' k); apply Kd; sd.
  Qed.

  (* the script keyed clauses: vacuous at k0 *)
  Lemma cmd_runs : forall k id b o, Genv.find_symbol ge id = Some b ->
    OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> OW.runs ge pool m k id = true.
  Proof. intros k id b o Hs L. unfold OW.runs. rewrite L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. Qed.

  Lemma can_traj_d : forall k, OW.can_traj ge pool m k -> OW.can_traj ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (KT H) | ].
    refine (OW.can_traj_eq ge pool m m' k _ _ H); [ | apply ld32_d; sd ].
    intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; sd.
  Qed.
  Lemma can_pin_d : forall k, OW.can_pin ge pool m k -> OW.can_pin ge pool m' k.
  Proof.
    intros k H b o Hb L. rewrite ld32_d in L by sd.
    pose proof (ne_of_runs k _ (cmd_runs k _ b o Hb L) ltac:(k6)) as Nk.
    rewrite Kd by sd. exact (H b o Hb L).
  Qed.

  Lemma tab_key : forall r, In r OW.slot_tab ->
    forall c, In c (OW.tr_cells r) -> 0 <= snd c /\ snd c + size_chunk (fst c) <= OW.OSZ.
  Proof.
    assert (A : forallb (fun r => forallb (fun c => (0 <=? snd c) && (snd c + size_chunk (fst c) <=? OW.OSZ)) (OW.tr_cells r)) OW.slot_tab = true)
      by (vm_compute; reflexivity).
    intros r Hr c Hc. pose proof (proj1 (forallb_forall _ _) A r Hr) as E. cbv beta in E.
    pose proof (proj1 (forallb_forall _ _) E c Hc) as E'. cbv beta in E'. apply andb_prop in E' as [E3 E4].
    apply Z.leb_le in E3. apply Z.leb_le in E4. exact (conj E3 E4).
  Qed.
  Lemma tab_other : forall r, In r OW.slot_tab -> Pos.eqb (OW.tr_s r) OW.BOXS = false \/ r = {| OW.tr_s := OW.BOXS; OW.tr_cells := [(Mint32, OW.O_BP2)]; OW.tr_chk := OW.box_chk |}.
  Proof.
    intros r Hr. unfold OW.slot_tab in Hr. destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]]; first [ right; reflexivity | left; vm_compute; reflexivity ].
  Qed.
  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
    pose proof (tab_key r Hr) as Hcl. destruct (Z.eq_dec k k0) as [-> | Nk].
    - pose proof (runs_d k0 (OW.tr_s r)) as Rd. unfold OW.runs, OW.sym_is in Rd. unfold OW.row_b.
      destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
      pose proof (nbox (OW.tr_s r)) as Rn. pose proof (tab_other r Hr) as TO. rewrite ld32_d by sd. unfold OW.row_b in H. rewrite Hs in H.
      destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
      destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ].
      destruct TO as [N | ->].
      + pose proof (Rn N) as R. unfold OW.runs, OW.sym_is in R. rewrite Hs, L in R. rewrite Eb in R. discriminate R.
      + revert H. cbn [OW.tr_chk OW.tr_cells OW.rd_cells map fst snd]. rewrite !CM.load_eq. rewrite (Kd Mint32 k0 OW.O_BP2) by sd. exact (fun H => H).
    - unfold OW.row_b in *. rewrite ld32_d by sd.
      destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
      destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
      destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'.
      assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
      { unfold OW.rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. destruct (Hcl c Hc) as (? & ?).
        apply Kd; [ assumption .. | left; exact Nk ]. }
      rewrite Ec. exact H.
  Qed.
  Lemma pin_d : forall k, OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | Nk].
    { split; [ | split; [ | split; [ | split ] ] ].
      - intros t L. destruct (old_ty H t L) as (N1 & N2 & N3). split; [ | split; [ | split ] ]; intros E; try contradiction.
        rewrite runs_d, (nbox OW.CANS ltac:(vm_compute; reflexivity)) in E. discriminate E.
      - intros E. rewrite runs_d, (nbox OW.POLES ltac:(vm_compute; reflexivity)) in E. discriminate E.
      - exact (can_pin_d k0 (proj1 (proj2 (proj2 H)))).
      - exact (can_traj_d k0 (proj1 (proj2 (proj2 (proj2 H))))).
      - exact (tab_d k0 (proj2 (proj2 (proj2 (proj2 H))))). }
    apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id));
        [ | exact (can_pin_d k) | exact (can_traj_d k) | exact (tab_d k) | exact H ].
    intros ch off Hoff Hch.
    assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
  Qed.

  Lemma rc_pend_d : forall j k, OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k.
  Proof.
    intros j k. unfold OW.rc_pend. rewrite runs_d. destruct (Z.eq_dec k k0) as [-> | Nk]; [ rewrite (nbox OW.REDS ltac:(vm_compute; reflexivity)), !andb_false_l; reflexivity | ].
    unfold OW.rc_done. rewrite ld32_d by sd. rewrite !CM.load_eq.
    pose proof (fb_d k) as H. unfold fb0 in H.
    destruct (Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS)) as [[| fa | | | |] |];
      destruct (Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS)) as [[| fc | | | |] |];
      try discriminate H; try reflexivity.
    assert (H' : Int.and fa Int.one = Int.and fc Int.one) by congruence.
    rewrite H'. reflexivity.
  Qed.
  Lemma hsc_d : forall j, OW.runs ge pool m j OW.HSTARS = true ->
    Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT).
  Proof. intros j R. pose proof (ne_of_runs j _ R ltac:(k6)) as Nk. apply Kd; sd. Qed.
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S). pose proof (ne_of_runs k _ R ltac:(k6)) as Nk.
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ exact (act_f k _ F) | rewrite Kd by sd; exact S ].
  Qed.

  (* the count: read at hidden-star slots only *)
  Lemma rcount_d : forall rs, OW.rcount_ok ge pool m rs -> OW.rcount_ok ge pool m' rs.
  Proof.
    intros rs C j c Hj Rj Lj. rewrite runs_d in Rj. rewrite (hsc_d j Rj) in Lj.
    pose proof (C j c Hj Rj Lj) as Hc. unfold OW.rc_cnt in *.
    assert (L : (List.length (filter (OW.rc_pend ge pool m' j) (concat rs))
                 <= List.length (filter (OW.rc_pend ge pool m j) (concat rs)))%nat).
    { apply OW.filter_len_mono. intros k _ E.
      rewrite rc_pend_d in E. exact E. }
    lia.
  Qed.


  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  (* THE KEEPER: PollKeep.obj_w_slots_h's hypotheses, the pool frame with
     the hole; the trajectory, lid and collision clauses read no flags *)
  Theorem obj_w_hole : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (forall mv, OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m' mv) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2 KC Kbm KSc Hin0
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
    pose proof (Hin0 la rs S2 Cr) as Hk0.
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk Lg. destruct (Cmvm k Hk Lg) as (st & _ & Es & ((b & Sb & Lc) & _)).
      apply (ne_of_runs k OW.MARIOS); [ | k6 ].
      unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite <- Es, Sb. apply Pos.eqb_refl. }
    constructor.
    - rewrite Kg. exact Cg.
    - rewrite (rings_d la (PK.ld32_eq m m' la Kl)). exact Cr.
    - unfold OW.free_list in *. rewrite (PK.ld32_eq m m' fl Kf).
      destruct (OW.ld32 m fl OW.O_NEXT); [ | discriminate Cf ].
      rewrite free_from_d. exact Cf.
    - exact Cp.
    - intros k Hk. assert (Nk : k <> k0).
      { intros ->. destruct Cp as (ND & _). apply NoDup_app_remove_l in ND as ND2. clear ND2.
        apply in_split in Hk0 as (l1 & l2 & E). rewrite E, <- app_assoc in ND. cbn [app] in ND.
        apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_or_app. right. exact Hk. }
      rewrite Kd by sd. exact (Cfo k Hk).
    - destruct Cm as (k & Hk & Lg & Lb & Kd').
      exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split ] ].
      + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
      + intros j Hj Ne. exact (kind_d j (fun E => eq_ind j (OW.pin_at ge pool m) (Cpin j Hj) k0 E) (fun _ _ _ => I) (Kd' j Hj Ne)).
    - intros k Hk. exact (script_d k (Cs k Hk)).
    - intros k Hk. exact (act_d k (proj1 Cbh k Hk) (Ca k Hk)).
    - intros k Hk. exact (red_d k (fun _ => proj2 (proj2 (proj2 (proj2 Cc2))) k0 Hk0) (Crd k Hk)).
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
    - exact (KS Cso (proj2 Ccls)).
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
    - (* Mario's flags, command and stack: Mario's slot runs bhvMario, so it is not k0 *)
      intros k Hk Lg. rewrite Km in Lg.
      destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
      assert (Nk : k <> k0).
      { apply (ne_of_runs k OW.MARIOS); [ | k6 ].
        unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite Sb. apply Pos.eqb_refl. }
      split; [ exact (act_f k _ (ex_intro _ f (conj Lf Ef))) | exists b; split; [ exact Sb | split ] ].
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
      + intros k id Hk Hid Hr. rewrite runs_d in Hr.
        unfold OW.O_PARENT in *. rewrite Kd by sd.
        exact (P2 k id Hk Hid Hr).
    - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      exists st. exact (conj Hin (conj Hs (vm_at_d k st Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (H1 & H2). exact (KG t H1 H2 b Hs).
    - destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. destruct (Z.eq_dec k k0) as [-> | Nk]; [ destruct (old_ty (Cpin k0 Hk) t L) as (N1 & N2 & _); destruct Ht as [Ht | Ht]; contradiction | ]. rewrite Kd in L by sd. exact (sp_vm_d k (T1 k t Hk L Ht)).
      + apply (ObjVmSwap.cls_surf_mv ge pool m' m m' sp_vm_d). exact (KS2 m T2).
    - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
      intros p b Hp Hs.
      assert (A : forallb (fun t => existsb (Pos.eqb t) PK.ow_ids && negb (existsb (Pos.eqb t) PK.ow_xc)) OW.dparams = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
      apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
    - (* numCollidedObjs (118): off the hole *)
      intros k Hk. destruct (Cnco k Hk) as (n0 & Ln & Rn). exists n0.
      rewrite Kd by sd. exact (conj Ln Rn).
    - (* Mario's collidedObjs (120..136): off the hole *)
      intros k Hk Lg i Hi. rewrite Km in Lg. pose proof (Mne k Hk Lg) as Nk. destruct (Cmco k Hk Lg i Hi) as (v1 & Lv & Sv).
      exists v1. rewrite <- !Z.add_assoc in Lv |- *. rewrite Kd by sd. exact (conj Lv Sv).
    - destruct Ctie as (T1 & T3). split.
      + intros k bh Hk Hb Hi. exact (sp_vm_d k (T1 k bh Hk Hb (is_bhv_d' k bh Hi))).
      + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_vm_d k Sk).
        * exact (OW.pc_run_ext ge pool m m' k (fun id _ => runs_d k id) Pk).
    - intros k Hk. exact (pin_d k (Cpin k Hk)).
    - (* coin #2 (ACTIVE, runs bhvRedCoin: not k0), the count (drops), the
         tie, the hidden star (ACTIVE, runs bhvHiddenRedCoinStar: not k0) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             assert (Nj : j <> k0) by (exact (ne_of_runs j OW.HSTARS (proj1 Cj) ltac:(k6))).
             destruct Cj as (Rj & (b0 & Hb0 & B0) & (Px & Py & Pz) & Fj).
             split; [ rewrite runs_d; exact Rj | split; [ exists b0; rewrite Kd by sd; exact (conj Hb0 B0) | ] ].
             split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | exact (act_f j _ Fj) ].
           - apply (OW.hs_tie_same ge pool m m' rs).
             + intros j. apply runs_d.
             + intros j _. apply Kd; sd. }
      3: { apply (OW.rc_tie_ext ge pool m m' rs rs). intros j Hj.
           split; [ exact Hj | split; [ apply runs_d | split; [ apply Kd; sd | exact (fun H => H) ] ] ]. }
      2: { exact (rcount_d rs). }
      intros c Hc Cc. split; [ exact Hc | ]. exact (coin2_at_d c Cc).
    - (* BHV (2026-12-24): oBehavior, field 524 *)
      apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kd; sd ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - (* MC2 (2026-12-24): the list cells, the scripts and a red coin's position *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + intros k i j Hk Lg Hi Cn _ L. pose proof (Mne k Hk Lg) as Nk. left.
        split; [ refine (OW.coll_in_eq pool m m' k i _ Cn); unfold OW.O_NCOLL; apply Kd; sd | ].
        rewrite <- !Z.add_assoc in L |- *. rewrite Kd in L by sd. exact L.
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R. assert (Nj : j <> k0) by (apply (ne_of_runs j s0 R); destruct Es as [-> | ->]; k6).
        split; [ exact R | apply Kd; sd ].
      + (* bit 0 of activeFlags (fb_d) *)
        intros j _ T (f & Lf & Ef). assert (Tj : OW.pty pool m j).
        { destruct (Z.eq_dec j k0) as [-> | Nj]; [ | exact (OW.pty_eq pool m m' j ltac:(apply Kd; sd) T) ].
          destruct T as (t & L & Ht). destruct (old_ty (Cpin k0 Hk0) t L) as (N1 & N2 & _). destruct Ht as [Ht | Ht]; contradiction. }
        split; [ exact Tj | ].
        pose proof (fb_d j) as H. unfold fb0 in H. rewrite Lf in H.
        destruct (Mem.load Mint16signed m pool (j * OW.OSZ + OW.O_FLAGS)) as [[| f' | | | |] |] eqn:L'; try discriminate H.
        exists f'. split; [ exact L' | ]. assert (H' : Int.and f Int.one = Int.and f' Int.one) by congruence.
        rewrite <- H'. exact Ef.
    - (* FLG (2026-12-25) *)
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk].
      { intros s Hs R. rewrite runs_d in R. destruct (Cfl k0 Hk s Hs R) as ((f & Lf & Ef) & _). split.
        { destruct (proj2 HTy) as [Ek | (f1 & L1 & E1)]; [ exists f; rewrite Ek; exact (conj Lf Ef) | exists f1; split; [ exact L1 | ] ].
          destruct (Pos.eqb s OW.BOXS) eqn:Es; [ apply Pos.eqb_eq in Es; subst s; exact E1 | rewrite (nbox s Es) in R; discriminate R ]. }
        intros V. exfalso. assert (N : Pos.eqb s OW.BOXS = false).
        { assert (A : forallb (fun x => negb (Pos.eqb x OW.BOXS)) OW.vel_ids = true) by (vm_compute; reflexivity). exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A s V)). }
        rewrite (nbox s N) in R. discriminate R. }
      apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; split; apply Kd; sd | exact (Cfl k Hk) ].
      intros s _ R. rewrite (runs_d k s) in R. exact R.
    - (* NODE24 (2026-12-26): bytes 0-1 *)
      apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    - (* PCA (2026-12-27): the scripts, and bit 0 of activeFlags (act_f) *)
      intros k Hk P. apply (act_f k _). apply (Cpca k Hk).
      exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_d k id)) P).
    - (* FIX (2026-12-28): the scripts, the angle velocities, oBehavior, the parent, the scale *)
      destruct Cfix as (Cfix & U20 & P20). split.
      2: { split.
           - intros i j Hi Hj Ri Rj. rewrite runs_d in Ri, Rj. exact (U20 i j Hi Hj Ri Rj).
           - intros k j Hk R Hj L. rewrite runs_d in R. rewrite !runs_d. rewrite Kd in L by sd. exact (P20 k j Hk R Hj L). }
      intros k Hk.
      destruct (Z.eq_dec k k0) as [-> | Nk].
      { destruct (Cfix k0 Hk) as (F1 & F2 & F3 & F4 & F5). split; [ | split; [ | split; [ | split ] ] ].
        - rewrite !runs_d. intros Q a Ha. rewrite <- (F1 Q a Ha). rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
        - intros s Es R. rewrite runs_d in R. exact (is_bhv_d k0 s (F2 s Es R)).
        - intros R. rewrite runs_d, (nbox OW.COINFS ltac:(vm_compute; reflexivity)) in R. discriminate R.
        - intros R. rewrite runs_d, (nbox OW.REDS ltac:(vm_compute; reflexivity)) in R. discriminate R.
        - apply OW.sink_other. intros s Hs. rewrite runs_d. apply nbox.
          assert (A : forallb (fun x => negb (Pos.eqb x OW.BOXS)) OW.sink_ids = true) by (vm_compute; reflexivity).
          exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A s Hs)). }
      apply (OW.fix_at_ext ge pool m m' k); [ | | | | | | | | exact (Cfix k Hk) ].
      + intros id _. apply runs_d.
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + apply Kd; sd.
      + apply Kd; sd.
      + intros _. unfold OW.O_SCALEY. apply Kd; sd.
      + intros (F1 & F2). split.
        * intros s Hs Ns R. rewrite runs_d in R. destruct (F1 s Hs Ns R) as (f & Lf & E). exists f. split; [ | exact E ].
          rewrite <- Lf. apply Kd; sd.
        * intros R. rewrite runs_d in R. destruct (F2 R) as [L | (L & b & Lc)]; [ left; rewrite <- L; apply Kd; sd | right ].
          split; [ | exists b; rewrite <- Lc; apply Kd; sd ]. rewrite <- L. apply Kd; sd.
  Qed.
End OWH.

Section SLOT.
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
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Definition Hole (i : Z) : Prop := 
    2 <= i < 4 \/ 20 <= i < 24 \/ 44 <= i < 56 \/ 140 <= i < 184 \/ 220 <= i < 256 \/ 300 <= i < 312 \/ 332 <= i < 336 \/ 380 <= i < 396 \/ 408 <= i < 412 \/ 504 <= i < 524.
  Lemma HB : forall i, Hole i -> 0 <= i < OW.OSZ. Proof. unfold Hole, OW.OSZ. lia. Qed.
  Lemma HK : forall a b i, SPW a b -> a <= i < b -> ~ Hole i. Proof. unfold Hole, SPW. lia. Qed.
  Variables g g1 : mem.
  Hypothesis U : Mem.unchanged_on (RR.KH lp pool k0 Hole g) g g1.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Variable bcc : block.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis HP : Pobjc g.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis HLI : OW.runs G pool g k0 OW.BOXS = true.
  Hypothesis HAc : exists a, Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 6.
  Hypothesis HTy : tyk g g1 pool (k0 * OW.OSZ).


  Notation gh := (RR.gh pool k0 g g1 bcc).

  Theorem box_pc : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof.
    pose proof (RR.gh_ch lp pool k0 Hpool Hole HB g g1 U NB bcc Hbcc) as C1.
    pose proof (RR.gh_gl lp pool k0 Hpool Hole HB g g1 U PB NB bcc Hbcc) as C2.
    pose proof (PreKeep.h_ld pool k0 Hole _ g gh C1) as Lh.
    assert (LP : forall ch z, Mem.load ch g1 pool z = Mem.load ch gh pool z) by exact (C2 pool (RR.rg_ne lp _ _ Hpool ltac:(vm_compute; reflexivity))).
    assert (Kh : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SPW off (off + size_chunk ch)) ->
       Mem.load ch gh pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off)).
    { intros ch k off A B C. apply Lh. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
      - destruct C as [C | C]; [ exact (C eq_refl) | ]. exact (HK _ _ (i - k0 * OW.OSZ) C ltac:(lia) Hh).
      - pose proof (HB _ Hh). unfold OW.OSZ in *. nia. }
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (Hring la rs S2 Hr) as Hin.
    pose proof (PreKeep.h_sym lp pool k0 Hpool Hole _ g gh C1) as Ls.
    pose proof (PreKeep.h_dyn lp pool k0 Hpool Hole _ g gh C1) as Ld.
    assert (Tyh : tyk g gh pool (k0 * OW.OSZ)) by (unfold tyk; rewrite <- !LP; exact HTy).
    assert (Owh : OW.obj_w G bm gh).
    { refine (obj_w_hole g gh G pool k0 Kh HLI _ Tyh Hpool bm _ _ _ _ _ _ Hring How).
      - rewrite <- LP. exact HAc.
      - intros id b _ Hn Hs. apply (Ls id b Hs). intros ->. vm_compute in Hn. discriminate Hn.
      - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g gh); [ | exact Ld | | exact Cls | exact Cso ].
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros k j _ _ Hj.
          assert (Hj' : 35 <= j <= 37)
            by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply Kh; unfold SPW, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g gh mv).
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros P ? ? HPd _ _ ch z _. exact (Ld P HPd ch z).
      - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
        apply (PK.gcell_K g gh); [ | exact Hgc ].
        intros b Hs ch z. apply (Ls _ b Hs). intros E. vm_compute in E. discriminate E.
      - intros z _. apply (Ls _ bm Hbm_sym). intros E. vm_compute in E. discriminate E.
      - intros s b Hid Hs. destruct (ObjExit.scr_ids_ne3 s Hid) as (_ & N2). exact (Ls s b Hs N2). }
    pose proof (RR.gl_ow lp bm Hbm_sym gh g1 C2 Owh) as How1.
    split; [ | split; [ | split; [ | split ] ] ].
    - assert (sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
      { intros k Hk E. assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
        pose proof (PreKeep.Uj k Hk) as U1. rewrite Eo, (PreKeep.Uj k0 Hk0) in U1. unfold OW.OSZ in U1. lia. }
      assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k0)).
      { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
        pose proof (nbox g G pool k0 HLI OW.MARIOS ltac:(vm_compute; reflexivity)) as R.
        unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
        rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
      pose proof HP as ((_ & _ & HM) & _).
      destruct UnloadRows.dm_bpg as (gd & Hdm).
      destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
      destruct GsfrKeep.aw_ok as (W1 & W2 & W3).
      assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                     /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1).
      { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & Hkp & Nr) _. unfold RR.KH. destruct (peq b pool) as [-> | Np]; [ left | right; exact (conj Np Nr) ].
        split; [ reflexivity | ]. intros Hh. pose proof (HB _ Hh) as B. unfold ObjCreate.KP in Hkp. unfold Hole, OW.OSZ in *.
        destruct Hkp as [H | [H | [H | [H | [H | H]]]]]; [ exact (H eq_refl) | lia .. ]. }
      assert (LCS : NvTab.LC lp g SafeB).
      { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
        - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
        - intros b ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb0 L). }
      assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
      { apply (BhvStep.closed_nvB SafeB SafeB g g1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB LCS) NV) (fun b H => H)).
        - exact (proj1 (proj2 (proj2 LCS))).
        - exact (proj2 (proj2 (proj2 LCS))). }
      assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
                (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
                exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
      { intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ].
        pose (S := fun b : block => gp b <> None).
        assert (HS : NvTab.LC lp g S).
        { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
          - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ].
            exact (closed_valid_mapped _ _ _ _ _ Hcl E).
          - intros b ofs b' o' Hb' L. exact (closed_load gp g Mptr b _ _ Hcl Hb' L). }
        exact (ObjExit.nvB_closed S gp g g1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) NV) NB (fun b H => H)). }
      assert (Av : forall a, In a OW.ANGV ->
                Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
      { intros a Ha.
        assert (Ha' : 35 <= a <= 37)
          by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        rewrite LP. apply Kh; unfold SPW, OW.OSZ; cbn [size_chunk]; lia. }
      assert (Hty : exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types
                /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE).
      { destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        destruct (Kd0 k0 Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t0 & Lt & It0 & _).
        assert (T : exists t, Mem.load Mint32 gh pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types).
        { destruct (proj1 Tyh) as [Ek | (t1 & L1 & I1 & _)]; [ exists t0; rewrite Ek; exact (conj Lt It0) | exists t1; exact (conj L1 I1) ]. }
        destruct T as (t & L' & It). exists t. rewrite LP. split; [ exact L' | split; [ exact It | ] ].
        destruct (old_ty g gh G pool k0 HLI Tyh (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin) t L') as (N1 & N2 & _). exact (conj N1 N2). }
      refine (SpawnPc.pobjc_core lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hpool S2 S3 Hb ObjFrame.allow_n W1
                g g1 k0 HP NB PB U' CL R7' Hk0 Hty (fun _ => or_intror (or_intror Av)) _ _ How1 _).
      + intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. exact Mne.
      + intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & _ & _ & PR).
        rewrite L in Lu. pose proof (sv_inj k Rk ltac:(congruence)) as ->.
        destruct PR as [R | R]; [ rewrite (nbox g G pool k0 HLI OW.POLES ltac:(vm_compute; reflexivity)) in R | rewrite (nbox g G pool k0 HLI OW.CANS ltac:(vm_compute; reflexivity)) in R ]; discriminate R.
      + eapply SpawnPc.lvl1; try eassumption. eapply SpawnPc.aud1; eassumption.
    - intros la' Sl. rewrite (RR.gl_rings lp pool Hpool gh g1 C2 la' Sl). apply (rings_d g gh pool k0 Kh).
      apply PK.ld32_eq. apply (Ls _ la' Sl). intros E. vm_compute in E. discriminate E.
    - intros i. rewrite (RR.gl_cmd lp pool Hpool gh g1 C2 i). apply (ld32_d g gh pool k0 Kh); unfold SPW, OW.O_CMD, OW.OSZ; lia.
    - rewrite (RR.gl_tsa lp gh g1 C2). exact (PreKeep.h_tsa lp pool k0 Hpool Hole _ g gh C1).
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
      assert (Np : b <> pool) by exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
      assert (Nr : ~ rg b).
      { intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
        assert (A : forallb (fun x => negb (existsb (Pos.eqb x) StepFree.sfr_ids)) ObjFrame.allow_n = true) by (vm_compute; reflexivity).
        exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)). }
      rewrite (C2 b Nr). exact (PreKeep.h_off pool k0 Hole _ g gh C1 Mint32 b z Np).
  Qed.
End SLOT.

(* ---- the exit ---- *)

(* the same with blocks added: a native's freed locals *)
Section OWN.
  Variable lp : Clight.program.
  #[local] Existing Instance ClearKeep.pf_on.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (pool bcc : block) (k0 : Z) (st0 : vst).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis E0 : v_s st0 = OW.BOXS.
  Notation oo := (k0 * OW.OSZ).
  Variable R : block -> Z -> Prop.
  Hypothesis HR : forall b z, R b z -> (b = pool /\ Hole (z - oo)) \/ (b <> pool /\ rg b).

  Lemma p_free : forall m m' b, A m -> ObjPhase.noref G b m -> ~ SafeB b -> SurfXf.fr (fun b' _ => b' = b) m m' -> A m'.
  Proof using Hbm Hbc.
    intros m m' b (Ok & Ph & Ad & Ps & _ & W) (g & Hc & Hs & Hgb) Ns (L & U).
    assert (U1 : Mem.unchanged_on (fun b' _ => b' <> b) m m').
    { constructor; [ exact L | | ].
      - intros b1 z k p N V. exact (Mem.unchanged_on_perm _ _ _ U _ _ _ _ (conj V N) V).
      - intros b1 z N P. exact (Mem.unchanged_on_contents _ _ _ U _ _ (conj (Mem.perm_valid_block _ _ _ _ _ P) N) P). }
    destruct (BlindKeep.blind_pcS lp bm Hbm bc oc0 SafeB Hbc g m m' b Hc Hs Hgb U1 Ns _ _ (ClearKeep.ps_map lp m m') (conj Ok (conj Ph (conj Ad (conj Ps W))))) as (Ok' & Ph' & Ad' & Ps' & W').
    exact (conj Ok' (conj Ph' (conj Ad' (conj Ps' (conj (surf_apart_ffw lp bm _ m' (proj1 (proj2 (proj2 (proj2 Ph'))))) W'))))).
  Qed.

  Theorem box_own : forall g h, A g -> BhvStep.Vo lp pool oo g st0 ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k0 (concat rs)) ->
    SurfXf.fr R g h -> BhvStep.pback g h -> BhvStep.nvC (NvTab.PVr lp g) g h ->
    (exists a, Mem.load Mint32 h pool (oo + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 6) -> tyk g h pool oo -> A h.
  Proof using All.
    intros g h HP HV Hring (L & U) PB NV (a & La & Ra) Ty.
    assert (Np : pool <> bcc) by exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hpool ltac:(vm_compute; reflexivity)).
    pose (c := ObjRows.fol g h pool bcc 0 0).
    assert (NBc : Mem.nextblock c = Mem.nextblock g) by reflexivity.
    assert (Nr : forall z, ~ R bcc z).
    { intros z Q. destruct (HR _ _ Q) as [(E & _) | (_ & Q')]; [ exact (Np (eq_sym E)) | exact (RR.rg_ne lp _ _ Hbcc BhvStep.bc_not_allow Q') ]. }
    assert (Pc : forall b o k p, Plt b (Mem.nextblock g) -> (Mem.perm c b o k p <-> Mem.perm h b o k p)) by (intros b o k p V; unfold c; rewrite ObjRows.fol_perm; tauto).
    assert (Cc : forall b o, Mem.perm g b o Cur Readable -> ZMap.get o (Mem.mem_contents c) !! b = ZMap.get o (Mem.mem_contents h) !! b).
    { intros b o P. destruct (peq b pool) as [-> | N1]; [ apply ObjRows.fol_pool_out; cbn; lia | ].
      destruct (peq b bcc) as [-> | N2]; [ | exact (ObjRows.fol_other g h pool bcc 0 0 b o N1 N2) ].
      unfold c. rewrite (ObjRows.fol_bc g h pool bcc 0 0 Np). symmetry. apply (Mem.unchanged_on_contents _ _ _ U); [ | exact P ]. exact (conj (Mem.perm_valid_block _ _ _ _ _ P) (Nr o)). }
    assert (PBc : BhvStep.pback g c) by (intros b o k p V; rewrite (Pc b o k p V); exact (PB b o k p V)).
    assert (NVc : BhvStep.nvB (NvTab.PVr lp g) g c).
    { split; [ exact PBc | ]. intros b o V P D. pose proof (proj1 (PBc b o Cur Readable V) P) as Pg. rewrite (Cc b o Pg) in D |- *.
      exact (NV b o V (proj1 (Pc b o Cur Readable V) P) D). }
    assert (Uc : Mem.unchanged_on (RR.KH lp pool k0 Hole g) g c).
    { constructor; [ rewrite NBc; apply Ple_refl | intros b o k p _ V; symmetry; exact (PBc b o k p V) | ].
      intros b o K P. rewrite (Cc b o P). apply (Mem.unchanged_on_contents _ _ _ U); [ | exact P ]. split; [ exact (Mem.perm_valid_block _ _ _ _ _ P) | ].
      intros Q. destruct (HR _ _ Q) as [(E & H) | (N & H)]; destruct K as [(E1 & H1) | (N1 & H1)]; tauto. }
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ HP Hpool).
    assert (Lc : forall ch z, Mem.load ch h pool z = Mem.load ch c pool z).
    { intros ch z. apply (Mem.load_unchanged_on_1 (fun b _ => b = pool) c h ch pool z); [ | exact Vp | intros; reflexivity ].
      constructor; [ exact L | intros b o k p _ V; exact (Pc b o k p V) | ].
      intros b o -> P. symmetry. apply Cc. exact (proj1 (PBc pool o Cur Readable Vp) P). }
    assert (Rl : OW.runs G pool g k0 OW.BOXS = true).
    { destruct HV as ((b & Sb & Lb) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lb. unfold OW.sym_is. rewrite <- E0, Sb. apply Pos.eqb_refl. }
    assert (P1 : A c).
    { refine (proj1 (box_pc lp H12 bm Hbm bc oc0 SafeB Hbc HSafeB_scr HSafeB_gsv pool k0 Hpool Hk0 g c Uc PBc NBc bcc Hbcc HP NVc Hring Rl _ _)).
      - exists a. rewrite <- Lc. exact (conj La Ra).
      - unfold tyk. rewrite <- !Lc. exact Ty. }
    destruct (Mem.alloc c 0 4) as (m1 & b) eqn:Al. pose proof P1 as ((_ & _ & HM) & (_ & _ & _ & (_ & (d & FWF) & _) & _) & _).
    refine (p_free c h b P1 (proj1 (ObjPhase.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Al)) _ _).
    - rewrite (Mem.alloc_result _ _ _ _ _ Al). intros Hs. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB c HM _ Hs)).
    - split; [ exact L | ]. constructor; [ exact L | intros b1 o k p _ V; exact (Pc b1 o k p V) | ].
      intros b1 o (V & _) P. symmetry. apply Cc. exact (proj1 (PBc b1 o Cur Readable V) P).
  Qed.
End OWN.
