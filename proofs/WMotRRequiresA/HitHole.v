(* HitHole.v -- obj_w across a change of ONE slot running bhvRedCoin: SlotHole.obj_w_hole's hole made larger by parentObj,
   oInteractType and the hitbox, with what obj_w asks of the new values as hypotheses.  bhvRedCoin@7. *)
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
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

Module SH := SlotHole.


(* the bytes of the slot kept: SlotHole.SPW without parentObj (104), oInteractType (304) and the hitbox (504..524) *)
Definition SPW (a b : Z) : Prop :=
  (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 104) \/ (118 <= a /\ b <= 136) \/ (160 <= a /\ b <= 172)
  \/ (244 <= a /\ b <= 248) \/ (276 <= a /\ b <= 288) \/ (308 <= a /\ b <= 312) \/ (324 <= a /\ b <= 328)
  \/ (332 <= a /\ b <= 336) \/ (356 <= a /\ b <= 368) \/ (392 <= a /\ b <= 396) \/ (460 <= a /\ b <= 504)
  \/ (524 <= a /\ b <= 528) \/ (536 <= a /\ b <= 540) \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2)
  \/ (48 <= a /\ b <= 52).

(* bit 0 (ACTIVE) of the activeFlags of the slot at o: all obj_w reads of
   them at a listed slot (cur_obj_update's tail changes bits 1 and 3) *)
Notation fb0 := SlotHole.fb0.

Section OWH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPW off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* the cannon trajectory reads the timer and the previous action *)
  Hypothesis KT : OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0.
  Hypothesis KF : fb0 m' pool (k0 * OW.OSZ) = fb0 m pool (k0 * OW.OSZ).

  Hypothesis HRD : OW.runs ge pool m k0 OW.REDS = true.
  Hypothesis HTy : Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr 16)).
  Hypothesis HDn : Mem.load Mfloat32 m' pool (k0 * OW.OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).
  Hypothesis HPa : Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_PARENT) = Some (Vint Int.zero)
    \/ OW.slot_node pool (Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_PARENT)).
  (* OW.star_par at the new parent *)
  Hypothesis HPn : forall la rs j, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    0 <= j < OW.NSLOT -> Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs ge pool m j OW.MARIOS = false /\ (OW.runs ge pool m j OW.HSTARS = true -> In j (concat rs)).

  Ltac sd := unfold SPW, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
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
    (k <> k0 \/ SPW off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  Ltac k6 := exact I.
  Lemma ne_of_runs : forall k id, OW.runs ge pool m k id = true -> True -> True.
  Proof. intros; exact I. Qed.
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
    intros k T H bh t Hin Hb. pose proof (T bh (act_tie bh t Hin) (is_bhv_d' k bh Hb)) as Nk. destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma only_red : forall id b, Genv.find_symbol ge id = Some b -> OW.runs ge pool m k0 id = true -> id = OW.REDS.
  Proof.
    intros id b Hs R. pose proof HRD as R'. unfold OW.runs in R, R'. destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | bc oc] |]; try discriminate R.
    unfold OW.sym_is in R, R'. rewrite Hs in R. destruct (Genv.find_symbol ge OW.REDS) as [br |] eqn:Hr; [ | discriminate R' ].
    apply Pos.eqb_eq in R. apply Pos.eqb_eq in R'. subst b br. exact (Genv.genv_vars_inj _ _ _ Hs Hr).
  Qed.
  Lemma nred : forall id, Pos.eqb id OW.REDS = false -> OW.runs ge pool m k0 id = false.
  Proof.
    intros id N. destruct (OW.runs ge pool m k0 id) eqn:R; [ exfalso | reflexivity ].
    destruct (Genv.find_symbol ge id) as [b |] eqn:Hs.
    - rewrite (only_red id b Hs R), Pos.eqb_refl in N. discriminate N.
    - unfold OW.runs in R. destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | bc oc] |]; try discriminate R.
      unfold OW.sym_is in R. rewrite Hs in R. discriminate R.
  Qed.

  Lemma nsp : OW.sp_vm ge pool m k0 -> False.
  Proof.
    intros (st & _ & Hsp & ((b & Hs & L) & _)).
    assert (R : OW.runs ge pool m k0 (v_s st) = true).
    { unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. rewrite Hs. apply Pos.eqb_refl. }
    pose proof (only_red _ b Hs R) as E. rewrite E in Hsp.
    assert (A : existsb (Pos.eqb OW.REDS) OW.sp_scripts = true) by (apply existsb_exists; exists OW.REDS; exact (conj Hsp (Pos.eqb_refl _))).
    vm_compute in A. discriminate A.
  Qed.
  Lemma old_ty : OW.pin_at ge pool m k0 -> forall t, Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT.
  Proof.
    intros (P & _) t L. destruct HTy as [E | E]; rewrite E in L.
    - destruct (P t L) as (P1 & P2 & _ & P4). split; [ | split ]; intros Et.
      + specialize (P1 Et). rewrite (nred OW.POLES ltac:(vm_compute; reflexivity)) in P1. discriminate P1.
      + specialize (P2 Et). rewrite (nred OW.CANS ltac:(vm_compute; reflexivity)) in P2. discriminate P2.
      + specialize (P4 Et). rewrite (nred OW.TEXTS ltac:(vm_compute; reflexivity)) in P4. discriminate P4.
    - injection L as <-. split; [ | split ]; vm_compute; discriminate.
  Qed.

  Lemma kind_d : forall k, (k = k0 -> OW.pin_at ge pool m k0) -> (forall t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
      Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> True) ->
    OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k Pk T KO. destruct (Z.eq_dec k k0) as [-> | Nk0].
    { assert (L : exists t, Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types).
      { destruct HTy as [E | E]; [ destruct KO as (t & Lt & Hin & _); exists t; rewrite E; exact (conj Lt Hin) | ].
        exists (Int.repr 16). split; [ exact E | ]. vm_compute. tauto. }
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

  Lemma red_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> True) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k T (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ Hb)).
    - intros Hb. pose proof (T behavior_data._bhvHiddenRedCoinStar ltac:(do 3 right; left; reflexivity) (is_bhv_d' k _ Hb)) as Nk.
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
  Lemma tab_other : forall r, In r OW.slot_tab -> Pos.eqb (OW.tr_s r) OW.REDS = false
    \/ r = {| OW.tr_s := OW.REDS; OW.tr_cells := [(Mfloat32, HITBOX_DOWN_OFF)]; OW.tr_chk := OW.red_chk |}.
  Proof.
    intros r Hr. unfold OW.slot_tab in Hr. destruct Hr as [<- | [<- | [<- | [<- | [<- | []]]]]];
      [ left; vm_compute; reflexivity .. | right; reflexivity ].
  Qed.
  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
    pose proof (tab_key r Hr) as Hcl. destruct (Z.eq_dec k k0) as [-> | Nk].
    - pose proof (runs_d k0 (OW.tr_s r)) as Rd. unfold OW.runs, OW.sym_is in Rd. unfold OW.row_b.
      destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
      destruct (OW.ld32 m' pool (k0 * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
      destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ].
      destruct (tab_other r Hr) as [N | ->].
      + pose proof (nred _ N) as R. unfold OW.runs, OW.sym_is in R. rewrite Hs in R. rewrite R in Rd. discriminate Rd.
      + cbn [OW.tr_chk OW.tr_cells OW.rd_cells map fst snd OW.red_chk]. rewrite CM.load_eq, HDn. vm_compute. reflexivity.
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
        rewrite runs_d, (nred OW.CANS ltac:(vm_compute; reflexivity)) in E. discriminate E.
      - intros E. rewrite runs_d, (nred OW.POLES ltac:(vm_compute; reflexivity)) in E. discriminate E.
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
    intros j k. unfold OW.rc_pend. rewrite runs_d. unfold OW.rc_done. rewrite ld32_d by sd. rewrite !CM.load_eq.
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
    (* FLG (2026-12-25): oFlags is not in SPW *)
    (OW.flg_at ge pool m k0 -> OW.flg_at ge pool m' k0) ->
    (* 2026-12-28 (P14): nor oTimer, which obj_w reads of a water splash *)
    (OW.runs ge pool m k0 OW.WSPL = true ->
       Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_TIMER)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2 KC Kbm KSc Hin0 HFl HTm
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
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> True).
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
      assert (Nk : True).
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
      + intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact HPa | ]. unfold OW.O_PARENT in *. rewrite Kd by sd. exact (P1 k Hk).
      + intros k id Hk Hid Hr. rewrite runs_d in Hr. assert (Nk : k <> k0).
        { intros ->. rewrite nred in Hr; [ discriminate Hr | ].
          assert (A : forallb (fun x => negb (Pos.eqb x OW.REDS)) OW.pbc_ids = true) by (vm_compute; reflexivity).
          exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)). }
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
             assert (Nj : True) by (exact (ne_of_runs j OW.HSTARS (proj1 Cj) ltac:(k6))).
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
      + intros k i j Hk Lg Hi Hn _ L. pose proof (Mne k Hk Lg) as Nk. left.
        split; [ exact (OW.coll_in_eq pool m m' k i ltac:(unfold OW.O_NCOLL; apply Kd; sd) Hn) | ].
        rewrite <- !Z.add_assoc in L |- *. rewrite Kd in L by sd. exact L.
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R.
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
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (HFl (Cfl k0 Hk)) | ].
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
           - intros k j Hk R Hj L. rewrite runs_d in R. rewrite !runs_d. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (HPn la rs j S2 Cr Hj L) | ].
             rewrite Kd in L by sd. exact (P20 k j Hk R Hj L). }
      intros k Hk.
      assert (P3 : k = k0 \/ Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT))
        by (destruct (Z.eq_dec k k0) as [E | Nk]; [ left; exact E | right; apply Kd; sd ]).
      destruct P3 as [-> | P3].
      { destruct (Cfix k0 Hk) as (F1 & F2 & F3 & F4 & F5). split; [ | split; [ | split; [ | split ] ] ].
        - rewrite !runs_d, (nred OW.BOXS ltac:(vm_compute; reflexivity)), (nred OW.LIDS ltac:(vm_compute; reflexivity)). intros [E | E]; discriminate E.
        - intros s Es R. rewrite runs_d in R. exact (is_bhv_d k0 s (F2 s Es R)).
        - intros R. rewrite runs_d, (nred OW.COINFS ltac:(vm_compute; reflexivity)) in R. discriminate R.
        - intros _. rewrite <- (F4 HRD). unfold OW.O_SCALEY. apply Kd; sd.
        - apply OW.sink_other. intros s Hs. rewrite runs_d. apply nred.
          assert (A : forallb (fun x => negb (Pos.eqb x OW.REDS)) OW.sink_ids = true) by (vm_compute; reflexivity).
          exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A s Hs)). }
      apply (OW.fix_at_ext ge pool m m' k); [ | | | | | | | | exact (Cfix k Hk) ].
      + intros id _. apply runs_d.
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + apply Kd; sd.
      + exact P3.
      + intros _. unfold OW.O_SCALEY. apply Kd; sd.
      + intros (F1 & F2). split.
        * intros s Hs Ns R. rewrite runs_d in R. destruct (F1 s Hs Ns R) as (f & Lf & E). exists f. split; [ | exact E ].
          rewrite <- Lf. apply Kd; sd.
        * intros R. rewrite runs_d in R. destruct (F2 R) as [L | (L & b & Lc)]; [ left; rewrite <- L; apply Kd; sd | right ].
          split; [ | exists b; rewrite <- Lc; apply Kd; sd ]. rewrite <- L.
          destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (HTm R) | apply Kd; sd ].
  Qed.
End OWH.
