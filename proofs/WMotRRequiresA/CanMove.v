(* ======================================================================= *)
(* CanMove.v -- Pobjc across the cannon base's own native (GOAL 2 objects): *)
(* a slot running bhvCannon past SET_HOME (ObjWorld.can8) moves along its    *)
(* trajectory.                                                               *)
(*   obj_w_can    SlotHole.obj_w_hole, for a slot whose script is bhvCannon: *)
(*                the position, action, interact status and field 27 may      *)
(*                change; the clauses reading them are keyed by other scripts*)
(*                or re-made from can8                                       *)
(*   can_move_pc  Pobjc, the native's three globals (GX) included            *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario
  area platform_displacement behavior_script math_util object_helpers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs Require MarioModel.MathGeomGated MarioModel.MathBodies MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require FpuFloor FloorList ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit ObjVmSwap ObjFamily ObjAlloc ObjCreate BhvKeep SpawnPc UnloadRows
  GsfrKeep SlotHole CannonKeep ObjInv ObjRows ObjLoop ObjPhase EnvSwap RenderAnim StepFree.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.

Notation fb0 := SlotHole.fb0.
Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.
(* what the native leaves alone of its slot, among what obj_w reads *)
Definition SPC (a b : Z) : Prop :=
  (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 108) \/ (116 <= a /\ b <= 136) \/ (140 <= a /\ b <= 144)
  \/ (276 <= a /\ b <= 288) \/ (304 <= a /\ b <= 308) \/ (324 <= a /\ b <= 328)
  \/ (356 <= a /\ b <= 368) \/ (392 <= a /\ b <= 396) \/ (460 <= a /\ b <= 528)
  \/ (536 <= a /\ b <= 540) \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2)
  \/ (48 <= a /\ b <= 52).

Section OWH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPC off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  Hypothesis KT : OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0.
  Hypothesis RC : OW.runs ge pool m k0 OW.CANS = true.
  Hypothesis BC0 : OW.is_bhv ge pool m k0 OW.CANS.
  Hypothesis H28 : forall b o, OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> 28 <= Ptrofs.unsigned o.
  Hypothesis KA : exists a, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 7.
  Hypothesis KK : OW.kind_ok pool m k0 -> OW.kind_ok pool m' k0.
  Hypothesis KX : cannon_xz_ok m' pool (k0 * OW.OSZ).
  Lemma KF : fb0 m' pool (k0 * OW.OSZ) = fb0 m pool (k0 * OW.OSZ).
  Proof. unfold fb0. rewrite Kd; [ reflexivity | .. ]; unfold SPC, OW.O_FLAGS, OW.OSZ; cbn [size_chunk]; lia. Qed.

  Ltac sd := unfold SPC, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma fb_d : forall k, fb0 m' pool (k * OW.OSZ) = fb0 m pool (k * OW.OSZ).
  Proof.
    intros k. destruct (Z.eq_dec k k0) as [-> | N]; [ exact KF | ]. unfold fb0. rewrite Kd by sd. reflexivity.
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
    (k <> k0 \/ SPC off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  Ltac k6 := vm_compute; discriminate.
  Lemma ne_of_runs : forall k id, OW.runs ge pool m k id = true -> id <> OW.CANS -> k <> k0.
  Proof.
    intros k id R N ->. pose proof RC as R2. unfold OW.runs in R, R2.
    destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | b o] |]; try discriminate R.
    unfold OW.sym_is in R, R2.
    destruct (Genv.find_symbol ge id) as [b1 |] eqn:E1; [ | discriminate R ].
    destruct (Genv.find_symbol ge OW.CANS) as [b2 |] eqn:E2; [ | discriminate R2 ].
    apply Pos.eqb_eq in R. apply Pos.eqb_eq in R2. subst. exact (N (Genv.genv_vars_inj _ _ _ E1 E2)).
  Qed.
  Lemma ne_of_bhv : forall k id, OW.is_bhv ge pool m k id -> id <> OW.CANS -> k <> k0.
  Proof.
    intros k id (b & Hs & L) N ->. destruct BC0 as (b2 & Hs2 & L2). rewrite L in L2. injection L2 as ->.
    exact (N (Genv.genv_vars_inj _ _ _ Hs Hs2)).
  Qed.
  Lemma sp_ne : forall k, OW.sp_vm ge pool m k -> True.
  Proof. intros; exact I. Qed.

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
  Lemma act_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True) ->
    OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k T H bh t Hin Hb. destruct (Z.eq_dec k k0) as [-> | N0].
    { pose proof (is_bhv_d' k0 bh Hb) as B. unfold OW.act_pairs in Hin. cbn [In] in Hin.
      destruct Hin as [E | [E | [E | []]]]; injection E as <- <-;
        try (exfalso; refine (ne_of_bhv k0 _ B _ eq_refl); vm_compute; discriminate).
      destruct KA as (a & La & Ra). exists a. split; [ exact La | ]. exact Ra. }
    pose proof (T bh (act_tie bh t Hin) (is_bhv_d' k bh Hb)) as Nk. destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma kind_d : forall k, (forall t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
      Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> True) ->
    OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k T K. destruct (Z.eq_dec k k0) as [-> | N0]; [ exact (KK K) | ].
    destruct K as (t & Lt & Hin & Hp & Hc & Hpx & Hcx). pose proof (T t Lt) as Tk.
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

  Lemma red_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k T (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb. pose proof (T behavior_data._bhvHiddenRedCoinStar ltac:(do 3 right; left; reflexivity) (is_bhv_d' k _ Hb)) as Nk.
      assert (N0 : k <> k0) by exact (ne_of_bhv k _ (is_bhv_d' k _ Hb) ltac:(vm_compute; discriminate)).
      destruct (R (is_bhv_d' k _ Hb)) as (c & Lc & Rc). exists c. rewrite Kd by sd. exact (conj Lc Rc).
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
    intros k H b o Hb L. rewrite ld32_d in L by sd. destruct (Z.eq_dec k k0) as [-> | N0]; [ right; exact (H28 b o L) | ].
    rewrite Kd by sd. exact (H b o Hb L).
  Qed.

  Lemma tab_key : forall r, In r OW.slot_tab ->
    forall c, In c (OW.tr_cells r) -> 0 <= snd c /\ snd c + size_chunk (fst c) <= OW.OSZ /\ (OW.tr_s r <> OW.CANS).
  Proof.
    assert (A : forallb (fun r => forallb (fun c => (0 <=? snd c) && (snd c + size_chunk (fst c) <=? OW.OSZ)
                 && negb (Pos.eqb (OW.tr_s r) OW.CANS)) (OW.tr_cells r)) OW.slot_tab = true)
      by (vm_compute; reflexivity).
    intros r Hr c Hc. pose proof (proj1 (forallb_forall _ _) A r Hr) as E. cbv beta in E.
    pose proof (proj1 (forallb_forall _ _) E c Hc) as E'. cbv beta in E'. apply andb_prop in E' as [E' E5].
    apply andb_prop in E' as [E3 E4]. apply Z.leb_le in E3. apply Z.leb_le in E4. exact (conj E3 (conj E4 (proj1 (Pos.eqb_neq _ _) (proj1 (negb_true_iff _) E5)))).
  Qed.
  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
    pose proof (tab_key r Hr) as Hcl. unfold OW.row_b in *. rewrite ld32_d by sd.
    destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
    destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
    destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'.
    pose proof (cmd_runs k _ b o' Hs L) as Rr.
    assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
    { unfold OW.rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. destruct (Hcl c Hc) as (? & ? & ?).
      apply Kd; [ assumption .. | left; apply (ne_of_runs k _ Rr); assumption ]. }
    rewrite Ec. exact H.
  Qed.
  Lemma pin_d : forall k, OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | N0].
    { destruct H as (T & P & D & Tr & Tb).
      split; [ | split; [ | split; [ exact (can_pin_d k0 D) | split; [ exact (can_traj_d k0 Tr) | exact (tab_d k0 Tb) ] ] ] ].
      - intros t Lt. rewrite Kd in Lt by sd. destruct (T t Lt) as (T1 & T2 & T3 & T4). rewrite !runs_d.
        exact (conj T1 (conj T2 (conj (fun _ _ => KX) T4))).
      - intros R. rewrite runs_d in R. exfalso. exact (ne_of_runs k0 _ R ltac:(k6) eq_refl). }
    apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id));
        [ | exact (can_pin_d k) | exact (can_traj_d k) | exact (tab_d k) | exact H ].
    intros ch off Hoff Hch.
    assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
  Qed.

  Lemma rc_pend_d : forall j k, OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k.
  Proof.
    intros j k. unfold OW.rc_pend. rewrite runs_d. destruct (OW.runs ge pool m k OW.REDS) eqn:Rr; [ | reflexivity ].
    pose proof (ne_of_runs k _ Rr ltac:(k6)) as N0. unfold OW.rc_done. rewrite ld32_d by sd. rewrite !CM.load_eq.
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
  Theorem obj_w_can : forall bm,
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
    assert (Tb : forall k, In k (concat rs) -> forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True)
      by (intros k Hk bh Hb Hi; exact (sp_ne k (proj1 Ctie k bh Hk Hb Hi))).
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
      + intros j Hj Ne. exact (kind_d j (fun t L E => sp_ne j (proj1 Ccls j t Hj L E)) (Kd' j Hj Ne)).
    - intros k Hk. exact (script_d k (Cs k Hk)).
    - intros k Hk. exact (act_d k (Tb k Hk) (Ca k Hk)).
    - intros k Hk. exact (red_d k (Tb k Hk) (Crd k Hk)).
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
      + intros k id Hk Hid Hr. rewrite runs_d in Hr. unfold OW.O_PARENT in *. rewrite Kd by sd.
        exact (P2 k id Hk Hid Hr).
    - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      exists st. exact (conj Hin (conj Hs (vm_at_d k st Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (H1 & H2). exact (KG t H1 H2 b Hs).
    - destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. rewrite Kd in L by sd. exact (sp_vm_d k (T1 k t Hk L Ht)).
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
    -       apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kd; sd ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    -       apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + intros k i j Hk Lg Hi Hn _ L. pose proof (Mne k Hk Lg) as Nk. left.
        split; [ exact (OW.coll_in_eq pool m m' k i ltac:(unfold OW.O_NCOLL; apply Kd; sd) Hn) | ].
        rewrite <- !Z.add_assoc in L |- *. rewrite Kd in L by sd. exact L.
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R. pose proof (ne_of_runs j _ R ltac:(destruct Es as [-> | ->]; k6)) as Nk.
        split; [ exact R | apply Kd; sd ].
      + (* bit 0 of activeFlags (fb_d) *)
        intros j _ T (f & Lf & Ef). split; [ exact (OW.pty_eq pool m m' j ltac:(apply Kd; sd) T) | ].
        pose proof (fb_d j) as H. unfold fb0 in H. rewrite Lf in H.
        destruct (Mem.load Mint16signed m pool (j * OW.OSZ + OW.O_FLAGS)) as [[| f' | | | |] |] eqn:L'; try discriminate H.
        exists f'. split; [ exact L' | ]. assert (H' : Int.and f Int.one = Int.and f' Int.one) by congruence.
        rewrite <- H'. exact Ef.
    -       intros k Hk.
      apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; pose proof (ne_of_runs k sv Rv ltac:(intros ->; cbv in Hsv; repeat (destruct Hsv as [Hsv | Hsv]; [ discriminate Hsv | ]); exact Hsv)) as Nk; split; apply Kd; sd | exact (Cfl k Hk) ].
      intros s _ R. rewrite (runs_d k s) in R. exact R.
    -       apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    -       intros k Hk P. apply (act_f k _). apply (Cpca k Hk).
      exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_d k id)) P).
    -       apply (OW.fix_ext ge pool m m' rs); [ | | | | | | exact Cfix ].
      + intros k id _. apply runs_d.
      + intros k _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + intros k. apply Kd; sd.
      + intros k. apply Kd; sd.
      + intros k _. unfold OW.O_SCALEY. apply Kd; sd.
      + intros k _ (F1 & F2). split.
        * intros s Hs Ns R. rewrite runs_d in R.
          assert (Nk : k <> k0) by (apply (ne_of_runs k _ R); unfold OW.sink_ids in Hs; cbn [In] in Hs;
            repeat (destruct Hs as [<- | Hs]; [ k6 | ]); destruct Hs).
          destruct (F1 s Hs Ns R) as (f & Lf & E). exists f. split; [ | exact E ].
          rewrite <- Lf. apply Kd; sd.
        * intros R. rewrite runs_d in R. pose proof (ne_of_runs k _ R ltac:(k6)) as Nk. destruct (F2 R) as [L | (L & b & Lc)]; [ left; rewrite <- L; apply Kd; sd | right ].
          split; [ | exists b; rewrite <- Lc; apply Kd; sd ]. rewrite <- L.
          apply Kd; sd.
  Qed.
End OWH.
From SM64.Generated Require audio_external behavior_actions.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel.
Definition GX : list ident := [audio_external._sSoundRequests; audio_external._sSoundRequestCount; behavior_actions._gMarioShotFromCannon].
Lemma gx1 : SpawnPc.ws_ok1 GX = true. Proof. vm_compute. reflexivity. Qed.
Lemma gx2 : forallb (SpawnPc.notin lvl_rd_ids) GX = true. Proof. vm_compute. reflexivity. Qed.
Lemma sp_gen : forall ws, SpawnPc.ws_ok1 ws = true -> forall x, In x ws -> SpawnPc.notin core_ids x = true /\ SpawnPc.notin SpawnPc.misc_ids x = true.
Proof.
  intros ws H x Hx. pose proof (proj1 (forallb_forall _ _) H x Hx) as A. cbv beta in A.
  apply andb_prop in A as [A _]. apply andb_prop in A as [A _]. apply andb_prop in A as [A1 A3]. exact (conj A1 A3).
Qed.
Definition sp_and := sp_gen GX gx1.
(* the native's cells: node flags, oIntangibleTimer, the position, words 15, 16, 27, 28, 33, 43, 49, 50, 51, 65 *)
Definition CHole (i : Z) : Prop := 2 <= i < 4 \/ 156 <= i < 172 \/ 196 <= i < 204 \/ 244 <= i < 252 \/ 268 <= i < 272
  \/ 308 <= i < 312 \/ 332 <= i < 344 \/ 396 <= i < 400.
Lemma ch_rng : forall i, CHole i -> 0 <= i < OW.OSZ. Proof. unfold CHole, OW.OSZ. lia. Qed.
Lemma ch_spc : forall a b i, SPC a b -> a <= i < b -> ~ CHole i. Proof. unfold SPC, CHole. lia. Qed.

(* the trajectory's places are the level data's cannon entries and no pole's base *)
Definition geo_chk : bool :=
  forallb (fun xyz => forallb (fun n =>
     existsb (fun e => (fst (fst e) =? fst (fst xyz)) && (snd (fst e) =? snd xyz)
                       && (snd e =? snd (fst xyz) - CANNON_DROP + CANNON_RISE * Z.of_nat n + CANNON_SEAT)) wmotr_cannon_xzy
     && forallb (fun bt => negb (CannonKeep.veqb (f32z (snd (fst xyz) - CANNON_DROP + CANNON_RISE * Z.of_nat n)) (f32z (fst bt)))) wmotr_pole_list)
    (seq 0 70)) OW.cannon_lid_xyz.
Lemma geo_ok : geo_chk = true. Proof. vm_compute. reflexivity. Qed.
Lemma traj_rng : forall a p t d kk, OW.traj_b a p t d kk = true -> 0 <= kk <= 69 /\ In d cannon_jit /\ 0 <= a < 7.
Proof.
  intros a p t d kk H. unfold OW.traj_b in H. apply andb_prop in H as [H0 H]. apply andb_prop in H0 as [H0 _]. apply Z.leb_le in H0.
  assert (J : 0 <= kk <= 69 /\ 0 <= a < 7 /\ (d = OW.jd4 t \/ d = OW.jd6 t \/ d = 0 \/ d = -3)).
  { rewrite ?orb_true_iff, ?andb_true_iff, ?orb_true_iff, ?andb_true_iff, ?Z.eqb_eq, ?Z.leb_le in H. lia. }
  destruct J as (J1 & J2 & J3). split; [ exact J1 | split; [ | exact J2 ] ]. unfold cannon_jit. cbn [In].
  destruct J3 as [-> | [-> | [-> | ->]]]; [ unfold OW.jd4 | unfold OW.jd6 | tauto | tauto ];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; tauto.
Qed.
Lemma can8_kinds : forall m pool o, OW.can8 m pool o -> cannon_obj_ok m pool o /\ cannon_xz_ok m pool o
  /\ (forall base top, In (base, top) wmotr_pole_list -> Mem.load Mfloat32 m pool (o + O_POSY) <> Some (f32z base))
  /\ exists a, Mem.load Mint32 m pool (o + OW.O_ACTION) = Some (Vint a) /\ 0 <= Int.signed a < 7.
Proof.
  intros m pool o (x & y & z & d & kk & a & p & t & Hin & _ & (Px & Py & Pz) & (La & _) & T).
  destruct (traj_rng _ _ _ _ _ T) as (Rk & Hd & Ra).
  pose proof (proj1 (forallb_forall _ _) geo_ok _ Hin) as A. cbv beta in A.
  pose proof (proj1 (forallb_forall _ _) A (Z.to_nat kk) ltac:(apply in_seq; lia)) as B. cbv beta in B. cbn [fst snd] in B.
  rewrite Z2Nat.id in B by lia. apply andb_prop in B as [B1 B2].
  apply existsb_exists in B1 as (((x', z'), y') & Hi & E). cbn [fst snd] in E.
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1, E2, E3. subst x' z'.
  assert (Ey : y' - CANNON_SEAT = y - CANNON_DROP + CANNON_RISE * kk) by lia.
  split; [ exists y'; split; [ exact (cannon_xzy_in_list _ _ _ Hi) | rewrite Ey; exact Py ] | ].
  split; [ exists x, z, y', d; split; [ exact Hi | split; [ exact Hd | rewrite Ey; exact (conj Px (conj Py Pz)) ] ] | ].
  split; [ | exists a; exact (conj La Ra) ].
  intros base top Hb L. rewrite Py in L. pose proof (proj1 (forallb_forall _ _) B2 _ Hb) as N. cbn [fst] in N.
  assert (Q : f32z (y - CANNON_DROP + CANNON_RISE * kk) = f32z base) by congruence.
  rewrite Q, CannonKeep.veqb_refl in N. discriminate N.
Qed.

Section MV.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation u := Ptrofs.unsigned.
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  (* the blocks a stored pointer may name *)
  Variable PV : block -> Prop.

  Definition CH (g g1 : mem) : Prop :=
    Mem.unchanged_on (fun b o => ~ (b = pool /\ CHole (o - k0 * OW.OSZ)) /\ ~ rgb lp GX b) g g1
    /\ BhvStep.nvB PV g g1 /\ Mem.nextblock g1 = Mem.nextblock g.

  Variables g g1 : mem.
  Hypothesis HC : CH g g1.
  Lemma gx_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) GX = false -> ~ rgb lp GX b.
  Proof.
    intros id b Hs N (x & Hx & Hs'). assert (x = id) by (eapply Genv.genv_vars_inj; eassumption). subst x.
    assert (E : existsb (Pos.eqb id) GX = true) by (apply existsb_exists; exists id; split; [ exact Hx | apply Pos.eqb_refl ]). congruence.
  Qed.
  Lemma Npl : ~ rgb lp GX pool. Proof. apply (gx_ne _ _ Hpool). vm_compute. reflexivity. Qed.
  Lemma h_ld : forall ch b z, ~ rgb lp GX b -> (b = pool -> forall i, z <= i < z + size_chunk ch -> ~ CHole (i - k0 * OW.OSZ)) ->
    Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros ch b z Nr Hz. destruct HC as (U & _ & NB). destruct (plt b (Mem.nextblock g)) as [V | V].
    - apply (Mem.load_unchanged_on_1 _ g g1 ch b z U V). intros i Hi. split; [ intros (E & Hh); exact (Hz E i Hi Hh) | exact Nr ].
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.
  Lemma h_off : forall ch b z, b <> pool -> ~ rgb lp GX b -> Mem.load ch g1 b z = Mem.load ch g b z.
  Proof. intros ch b z N Nr. apply h_ld; [ exact Nr | ]. intros E. contradiction. Qed.
  Lemma h_sym : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool -> existsb (Pos.eqb id) GX = false ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros id b Hs N Nx ch z. apply h_off; [ | exact (gx_ne id b Hs Nx) ]. intros ->. apply N. eapply Genv.genv_vars_inj; eassumption.
  Qed.
  Lemma h_dyn : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b Hbd ch z. assert (NS : forall id, Genv.find_symbol G id <> Some b)
      by (intros id Hs; pose proof (Genv.genv_symb_range _ _ Hs) as R0; unfold Plt, Ple in R0, Hbd; lia).
    apply h_off; [ intros ->; exact (NS _ Hpool) | intros (id & _ & Hs); exact (NS _ Hs) ].
  Qed.
  Lemma h_k : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPC off (off + size_chunk ch)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof.
    intros ch k off A B C. apply h_ld; [ exact Npl | ]. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
    - destruct C as [C | C]; [ exact (C eq_refl) | ]. exact (ch_spc _ _ (i - k0 * OW.OSZ) C ltac:(lia) Hh).
    - pose proof (ch_rng _ Hh). unfold OW.OSZ in *. nia.
  Qed.

  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Hcmd : exists b o, Genv.find_symbol G OW.CANS = Some b /\ OW.ld32 g pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o)
    /\ 32 <= u o /\ OW.ccls (u o) = 2.
  Hypothesis C0 : OW.can8 g pool (k0 * OW.OSZ).
  Hypothesis C1 : OW.can8 g1 pool (k0 * OW.OSZ).

  Lemma RC : OW.runs G pool g k0 OW.CANS = true.
  Proof. destruct Hcmd as (b & o & Hb & L & _). unfold OW.runs. rewrite L. unfold OW.sym_is. rewrite Hb. apply Pos.eqb_refl. Qed.
  Lemma KT : OW.can_traj G pool g k0 -> OW.can_traj G pool g1 k0.
  Proof.
    intros _ b o Hb L. destruct Hcmd as (b2 & o2 & Hb2 & L2 & _ & E).
    unfold OW.ld32 in *. rewrite CM.load_eq in *. rewrite h_k in L; [ | unfold OW.O_CMD; lia | unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia |
      right; unfold SPC, OW.O_CMD; cbn [size_chunk]; lia ].
    rewrite L in L2. injection L2 as <- <-. rewrite E. exact C1.
  Qed.
  Lemma no_pole : ~ pole_obj_ok g pool (k0 * OW.OSZ).
  Proof. intros (base & top & Hin & L & _). exact (proj1 (proj2 (proj2 (can8_kinds _ _ _ C0))) base top Hin L). Qed.
  Lemma no_low : ~ low_pole_obj g pool (k0 * OW.OSZ).
  Proof. intros (base & top & Hin & _ & L & _). exact (proj1 (proj2 (proj2 (can8_kinds _ _ _ C0))) base top Hin L). Qed.
  Lemma can1 : cannon_obj_ok g1 pool (k0 * OW.OSZ). Proof. exact (proj1 (can8_kinds _ _ _ C1)). Qed.
  Lemma Lt1 : Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE).
  Proof. apply h_k; [ .. | right ]; unfold SPC, O_INTERACT_TYPE, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia. Qed.
  Lemma KK1 : OW.kind_ok pool g k0 -> OW.kind_ok pool g1 k0.
  Proof.
    intros (t & Lt & Hin & Hp & Hc & Hpx & Hcx). exists t.
    split; [ rewrite Lt1; exact Lt | split; [ exact Hin | ] ].
    split; [ intros Et; exfalso; exact (no_pole (Hp Et)) | ]. split; [ intros _; exact can1 | ].
    split; [ intros Et; exfalso; exact (no_pole (Hp Et)) | intros _; exact (proj1 (proj2 (can8_kinds _ _ _ C1))) ].
  Qed.
  Lemma part_ne : forall id, In id OW.surf_gids -> id <> OLP._gObjectPool /\ existsb (Pos.eqb id) GX = false.
  Proof.
    intros id Hin. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
    destruct Hin as [<- | [<- | [<- | [<- | []]]]]; (split; [ vm_compute; discriminate | vm_compute; reflexivity ]).
  Qed.
  Lemma ow_ne : forall l, forallb (SpawnPc.notin l) GX = true -> forall id, In id l -> existsb (Pos.eqb id) GX = false.
  Proof.
    intros l A id Hin. destruct (existsb (Pos.eqb id) GX) eqn:E; [ exfalso | reflexivity ].
    apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    exact (SpawnPc.notin_ne _ _ (proj1 (forallb_forall _ _) A id Hx) id Hin eq_refl).
  Qed.
  Lemma BHc : OW.is_bhv G pool g k0 OW.CANS.
  Proof.
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    exact (proj1 (proj2 (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) k0 (Hring la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)))) OW.CANS (or_intror (or_introl eq_refl)) RC).
  Qed.

  Lemma m_ow : OW.obj_w G bm g1.
  Proof.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    refine (obj_w_can g g1 G pool k0 h_k KT RC BHc _ (proj2 (proj2 (proj2 (can8_kinds _ _ _ C1)))) KK1 (proj1 (proj2 (can8_kinds _ _ _ C1)))
              Hpool bm _ _ _ _ _ _ Hring How).
    - intros b o L. destruct Hcmd as (b2 & o2 & _ & L2 & R & _). rewrite L in L2. injection L2 as _ <-. lia.
    - intros id b Hin Hn Hs. apply (h_sym id b Hs).
      + intros ->. vm_compute in Hn. discriminate Hn.
      + apply (ow_ne PK.ow_ids ltac:(vm_compute; reflexivity) id Hin).
    - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g g1); [ | exact h_dyn | | exact Cls | exact Cso ].
      + intros id b Hin Hs. exact (h_sym id b Hs (proj1 (part_ne id Hin)) (proj2 (part_ne id Hin))).
      + intros k j _ _ Hj.
        assert (Hj' : 35 <= j <= 37)
          by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
        rewrite <- Z.add_assoc. apply h_k; unfold SPC, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    - intros mv. apply (OW.cls_surf_ext G pool g g1 mv).
      + intros id b Hin Hs. exact (h_sym id b Hs (proj1 (part_ne id Hin)) (proj2 (part_ne id Hin))).
      + intros P ? ? HPd _ _ ch z _. exact (h_dyn P HPd ch z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch z. apply (h_sym _ b Hs); [ vm_compute; discriminate | vm_compute; reflexivity ].
    - intros z _. apply (h_sym _ bm Hbm_sym); [ vm_compute; discriminate | vm_compute; reflexivity ].
    - intros s b Hin Hs. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). apply (h_sym s b Hs N2).
      apply (ow_ne (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) ltac:(vm_compute; reflexivity) s Hin).
  Qed.

  Hypothesis PVs : forall b, PV b -> SafeB b.
  Hypothesis PVc : forall gp, closed_by gp g -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    forall b, PV b -> gp b <> None.
  Lemma CLm : forall gq, closed_by gq g -> (forall id b, Genv.find_symbol G id = Some b -> gq b <> None) -> closed_by gq g1.
  Proof.
    intros gq Hcl Hsy. destruct HC as (_ & NV & NB). exact (ObjExit.nvB_closed PV gq g g1 Hcl NV NB (PVc gq Hcl Hsy)).
  Qed.
  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof.
    intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.OSZ, OW.NSLOT in *. change Ptrofs.max_unsigned with 4294967295; lia.
  Qed.
  Lemma not_mario : forall gmo km, OW.mvm_ok G pool gmo g -> Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool km) -> 0 <= km < OW.NSLOT -> km <> k0.
  Proof.
    intros gmo km Cm Lg Hkm ->. destruct (Cm k0 Hkm Lg) as (stM & _ & EM & (b & Hb & Lb) & _).
    destruct Hcmd as (b0 & o0 & Hb0 & L0 & _). unfold OW.ld32 in L0. rewrite CM.load_eq, Lb in L0. injection L0 as <- _.
    pose proof (Genv.genv_vars_inj _ _ _ Hb0 Hb) as E. rewrite EM in E. vm_compute in E. discriminate E.
  Qed.
  Lemma LPw : forall ch' z j, j * OW.OSZ <= z -> z + size_chunk ch' <= j * OW.OSZ + OW.OSZ -> j <> k0 ->
    Mem.load ch' g1 pool z = Mem.load ch' g pool z.
  Proof.
    intros ch' z j A B N. replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia. apply h_k; [ lia | lia | left; exact N ].
  Qed.
  Lemma phi1 : phiw lp bm g1.
  Proof.
    destruct HP as (Ok & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & KO).
    assert (Hpl : pool <> la) by (apply (ObjExit.SNE lp _ _ _ _ Hpool S2); vm_compute; discriminate).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { pose proof (proj1 (ObjRing.rings_iff pool g la rs Hpl) (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as (_ & Henc).
      destruct (Henc 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hc0 & _).
      exact (ObjRing.chain_range pool g _ _ _ Hc0 km Hkm). }
    assert (Nk : km <> k0) by exact (not_mario gmo' km (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C) Lg Rkm).
    assert (LPlo : forall ch' off, 0 <= off -> off + size_chunk ch' <= 136 -> Mem.load ch' g1 pool (km * OW.OSZ + off) = Mem.load ch' g pool (km * OW.OSZ + off))
      by (intros ch' off A B; apply h_k; [ exact A | unfold OW.OSZ; lia | left; exact Nk ]).
    assert (Ukm : u (Ptrofs.repr (km * OW.OSZ)) = km * OW.OSZ) by exact (Uj km Rkm).
    assert (Bpl : bm <> pool) by (apply (ObjExit.SNE lp _ _ _ _ Hbm_sym Hpool); vm_compute; discriminate).
    set (Q := fun co : ptrofs => exists j, 0 <= j < OW.NSLOT /\ j <> k0 /\ u co = j * OW.OSZ).
    set (Qy := fun co : ptrofs => u co = k0 * OW.OSZ).
    assert (SQ : forall v1 co, OW.slot_ptr pool v1 -> v1 = Vptr pool co -> Q co \/ Qy co).
    { intros v1 co [-> | (j & Hj & ->)] E; [ discriminate E | ].
      unfold OW.slot_v in E. injection E as <-.
      destruct (Z.eq_dec j k0) as [-> | Nj]; [ right; exact (Uj k0 Hk0) | left ].
      exists j. exact (conj Hj (conj Nj (Uj j Hj))). }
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
    assert (HXs : forall id, In id GX -> existsb (Pos.eqb id) core_ids = false) by (intros id Hid; destruct (sp_and id Hid) as (E & _); exact (proj1 (negb_true_iff _) E)).
    assert (HXl : forall id, In id GX -> existsb (Pos.eqb id) lvl_rd_ids = false) by (intros id Hid; exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) gx2 id Hid))).
    assert (Nbm : ~ rgb lp GX bm) by (apply (gx_ne _ _ Hbm_sym); vm_compute; reflexivity).
    assert (RGa : forall b, rgb lp GX b -> b <> pool /\ AnimWorld.tab_apart G g b) by (intros b Hrb; split; [ intros ->; exact (Npl Hrb) | ]; destruct Hrb as (id & _ & Hs);
        pose proof Hphi as (_ & _ & _ & (_ & (d0 & FWF0) & _) & _); exact (tab_apart_global G g _ _ _ b (Genv.genv_symb_range _ _ Hs) (ff_W _ _ _ _ FWF0))).
    assert (NB' : Ple (Mem.nextblock g) (Mem.nextblock g1)) by (rewrite (proj2 (proj2 HC)); apply Ple_refl).
    assert (PM : forall b o k p, Plt b (Mem.nextblock g) -> Mem.perm g b o k p -> Mem.perm g1 b o k p).
    { intros b o k p Hb Hp. exact (proj2 (proj1 (proj1 (proj2 HC)) b o k p Hb) Hp). }
    assert (LD : forall ch' b z', ~ rgb lp GX b -> b <> bm ->
              (b <> pool \/ owinc Q (Ptrofs.repr (km * OW.OSZ)) ch' z') -> Mem.load ch' g1 b z' = Mem.load ch' g b z').
    { intros ch' b z' Nr _ Hw.
      destruct (eq_block b pool) as [-> | Np]; [ | exact (h_off _ _ _ Np Nr) ].
      destruct Hw as [Nb | Hw]; [ congruence | ].
      unfold owinc in Hw. rewrite Ukm in Hw. pose proof (size_chunk_pos ch').
      destruct Hw as [Hw | [Hw | [Hw | [Hw | (co & (j & Hj & Nj & Ec) & _ & Hw)]]]].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | exact Nk ].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | exact Nk ].
      - apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | exact Nk ].
      - destruct Hw as (Hw1 & Hw2 & _).
        apply (LPw ch' z' km); unfold OW.OSZ in *; [ lia | lia | exact Nk ].
      - rewrite Ec in Hw. destruct Hw as (Hw1 & Hw2 & _).
        apply (LPw ch' z' j); unfold OW.OSZ in *; [ lia | lia | exact Nj ]. }
    assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
              (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
    { intros gq HC0 _ HS. exists gq. split; [ intros b H; exact H | exact (CLm gq HC0 HS) ]. }
    assert (FR : forall bt0 ot0 kk, In kk hs_ids ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 60) = Some (Vptr bt0 ot0) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + 72) = Some (Vint Int.zero) ->
              (exists f, -1 <= f <= hs_le kk
                 /\ Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))) ->
              buf_ok g bt0 ot0 kk -> u ot0 + BUFSZ < Ptrofs.modulus ->
              exists f, -1 <= f <= hs_le kk
                /\ Mem.load Mint16signed g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + 64) = Some (Vint (Int.repr f))).
    { intros bt0 ot0 kk _ _ _ (f & Rf & L64) _ _. exists f. split; [ exact Rf | ]. rewrite Ukm in *.
      rewrite LPlo; [ exact L64 | lia | cbn [size_chunk]; lia ]. }
    assert (CKo : forall i cb co, 0 <= i < 4 ->
              Mem.load Mint32 g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
              Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some (Vptr cb co)
              \/ (cb = pool /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros i cb co Hi Hl. left. rewrite Ukm in *. unfold COLL_OFF in *. rewrite <- Z.add_assoc in Hl |- *.
      rewrite LPlo in Hl; [ exact Hl | lia | cbn [size_chunk]; lia ]. }
    assert (CKn : forall n0, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n0) ->
              exists n', Mem.load Mint16signed g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n')
              /\ (n' = n0 \/ 0 <= Int.signed n' <= 4)
              /\ forall i v1, 0 <= i < Int.signed n' -> i < 4 ->
                   Mem.load Mint32 g1 pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some v1 ->
                   (exists n1, Mem.load Mint16signed g pool (u (Ptrofs.repr (km * OW.OSZ)) + NUMCOLL_OFF) = Some (Vint n1)
                      /\ i < Int.signed n1
                      /\ Mem.load Mint32 g pool (u (Ptrofs.repr (km * OW.OSZ)) + COLL_OFF + 4 * i) = Some v1)
                   \/ (exists co, v1 = Vptr pool co /\ coll_new bm g pool (Ptrofs.repr (km * OW.OSZ)) Q co)).
    { intros n0 Ln. rewrite Ukm in *. unfold NUMCOLL_OFF, COLL_OFF in *. exists n0.
      split; [ rewrite LPlo; [ exact Ln | lia | cbn [size_chunk]; lia ] | ].
      split; [ left; reflexivity | ].
      intros i v1 Hi Hi4 Hl. left. exists n0. split; [ exact Ln | split; [ lia | ] ].
      rewrite <- Z.add_assoc in Hl |- *.
      rewrite LPlo in Hl; [ exact Hl | lia | cbn [size_chunk]; lia ]. }
    (* the re-pinned slot *)
    assert (QyK : forall co, Qy co ->
              (pool <> pool \/ co = Ptrofs.repr (km * OW.OSZ) \/ u co + OBJ_SIZE <= u (Ptrofs.repr (km * OW.OSZ))
               \/ u (Ptrofs.repr (km * OW.OSZ)) + OBJ_SIZE <= u co) ->
              coll_obj_ok g (Vptr pool co) -> coll_obj_ok g1 (Vptr pool co)).
    { intros co Eq _ (b & o & t & E & Lt & Hin & Hp & Hc). injection E as <- <-.
      unfold Qy in Eq. rewrite Eq in *.
      exists pool, co, t. split; [ reflexivity | ]. rewrite Eq.
      split; [ rewrite Lt1; exact Lt | split; [ exact Hin | split ] ].
      - intros Et. exfalso. exact (no_pole (coll_pole_pole _ _ _ (Hp Et))).
      - intros _. exact can1. }
    assert (QyP : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
              low_pole_obj g pool (u co) -> low_pole_obj g1 pool (u co)).
    { intros co Eq _ Hl. unfold Qy in Eq. rewrite Eq in *. exfalso. exact (no_low Hl). }
    assert (QyN : forall co, Qy co -> (u co + 608 <= u (Ptrofs.repr (km * OW.OSZ)) \/ u (Ptrofs.repr (km * OW.OSZ)) + 608 <= u co) ->
              cannon_obj_ok g pool (u co) -> cannon_obj_ok g1 pool (u co)).
    { intros co Eq _ _. unfold Qy in Eq. rewrite Eq. exact can1. }
    eapply k_all_wc with (lp := lp) (bm := bm) (Xs := GX) (Qt := fun _ : ptrofs => False) (Qy := Qy);
      first [ exact HXs | exact HXl | exact Lb | exact NB' | exact PM | exact LD
            | exact (fun ch' z' (_ : bmk ch' z') => h_sym _ bm Hbm_sym ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity) ch' z') | exact Hbm_sym
            | exact Nbm | exact Bpl | exact RGa | exact CL | exact FR
            | exact QC | exact QU | exact QyK | exact QyP | exact QyN
            | solve [ intros ? [] ] | solve [ intros ? ? [] ]
            | exact CKo | exact CKn | exact Hphi | exact (phiw_surf_apart lp bm _ g Hphi) ].
  Qed.
  Theorem can_move_pc : Pobjc g1.
  Proof.
    pose proof m_ow as How1. pose proof phi1 as P1.
    pose proof HP as (Ok & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _)).
    rewrite Hpool in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof HC as (U & NV & NB).
    assert (W : SpawnPc.ws_ok1 GX = true) by exact gx1.
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rgb lp GX b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & Nr) _. split; [ intros (-> & Hh) | exact Nr ].
      pose proof (ch_rng _ Hh) as B. unfold ObjCreate.KP in HK. unfold OW.OSZ in *.
      destruct HK as [HK | [HK | [HK | [HK | [HK | HK]]]]]; [ exact (HK eq_refl) | lia | lia | | | ].
      - refine (ch_spc 4 20 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SPC; clear; lia | unfold OW.OSZ; lia ].
      - refine (ch_spc 96 108 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SPC; clear; lia | unfold OW.OSZ; lia ].
      - refine (ch_spc 0 2 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SPC; clear; lia | unfold OW.OSZ; lia ]. }
    assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { pose proof Ok as (_ & _ & HM).
      apply (BhvStep.closed_nvB SafeB SafeB g g1 (BhvStep.nvB_mono _ _ _ _ PVs NV) (fun b H => H)).
      - exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HM).
      - intros b ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HM Hb0 L). }
    assert (Av : forall a, In a OW.ANGV ->
              Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
    { intros a Ha.
      assert (Ha' : 35 <= a <= 37)
        by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
      apply h_k; unfold SPC, OW.OSZ; cbn [size_chunk]; lia. }
    pose proof P1 as (_ & _ & _ & _ & _ & _ & Hlvl1). pose proof (lvl_w_aud _ g1 Hlvl1) as Hau1.
    split; [ eapply SpawnPc.ok1; eassumption | split; [ exact P1 | split; [ eapply SpawnPc.ad1; eassumption | split ] ] ].
    - eapply SpawnPc.ps1; try eassumption. intros _. right. right. exact Av.
    - split; [ exact (phiw_surf_apart lp bm _ g1 P1) | exact How1 ].
  Qed.

  (* what the ghost fact reads *)
  Lemma h_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof.
    intros la Hl. apply (rings_d g g1 pool k0 h_k). apply PK.ld32_eq.
    apply (h_sym _ la Hl); [ vm_compute; discriminate | vm_compute; reflexivity ].
  Qed.
  Lemma h_cmd : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD).
  Proof.
    intros j. unfold OW.ld32. rewrite !CM.load_eq.
    apply h_k; unfold SPC, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
  Lemma h_tsa : OW.tsa G g1 = OW.tsa G g.
  Proof.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
    rewrite (h_sym _ b Hs) by (first [ vm_compute; reflexivity | vm_compute; discriminate ]). reflexivity.
  Qed.
  Lemma h_sfr : RenderKeep.phiw lp bm g -> StepFree.sfr G g g1.
  Proof.
    intros Hphi. apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
    apply (h_off Mint32 b z (StepFree.kb_ne G _ pool Hpool eq_refl b K)).
    intros (id & Hid & Hs). cbn [GX In] in Hid.
    destruct Hid as [<- | [<- | [<- | []]]]; exact (StepFree.kb_ne G _ b Hs eq_refl b K eq_refl).
  Qed.
  Lemma h_vo : forall st, (List.length (v_k st) <= 8)%nat ->
    BhvStep.Vo lp pool (k0 * OW.OSZ) g st -> BhvStep.Vo lp pool (k0 * OW.OSZ) g1 st.
  Proof.
    intros st Hd ((b & Hb & Hl) & Hsi & Hk).
    split; [ exists b; split; [ exact Hb | ] | split ].
    - rewrite h_k; [ exact Hl | .. ]; unfold SPC, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
    - rewrite h_k; [ exact Hsi | .. ]; unfold SPC, OW.O_SIDX, OW.OSZ; cbn [size_chunk]; lia.
    - intros n f Hn. pose proof (Hk n f Hn) as Hf.
      assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      rewrite <- !Z.add_assoc in Hf |- *.
      rewrite h_k; [ exact Hf | .. ]; unfold SPC, OW.O_STK, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
End MV.
