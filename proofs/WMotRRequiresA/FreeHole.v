(* FreeHole.v -- GsfrKeep.obj_w_gen for a slot running a generic script whose native also sets oInteractType (to a value that is
   no pole, cannon or text) and oBehavior (to bhvYellowCoin): the yellow coins *)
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
From SM64.Proofs.WMotRRequiresA Require ObjExit ObjVmSwap ObjFamily ObjSelf ObjFrame ObjAlloc ObjCreate BhvKeep NvTab SpawnPc UnloadRows StepFree.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

From SM64.Generated Require macro_special_objects.
From SM64.Proofs.WMotRRequiresA Require GsfrKeep.
Import GsfrKeep.
Definition YC : ident := behavior_data._bhvYellowCoin.
Lemma hs_ne : behavior_data._bhvHiddenRedCoinStar <> YC. Proof. vm_compute. discriminate. Qed.
Lemma sc_ne : behavior_data._bhvStarSpawnCoordinates <> YC. Proof. vm_compute. discriminate. Qed.

Section GK.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's outside the
     protected windows (ObjFrame.XBn) *)
  Definition win (a b : Z) : Prop :=
    (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 108) \/ (118 <= a /\ b <= 120)
    \/ (460 <= a /\ b <= 500) \/ (502 <= a /\ b <= 504) \/ (536 <= a /\ b <= 540)
    \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2).
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ win off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* k0 runs no script whose slots' own fields obj_w reads *)
  Hypothesis Rr : OW.runs ge pool m k0 OW.REDS = false.
  Hypothesis Rx : forall s, In s OW.sp_scripts -> OW.runs ge pool m k0 s = false.
  (* 2026-12-28 (P14, P15): nor of the scripts whose height obj_w pins *)
  Hypothesis Rs : forall s, In s OW.sink_ids -> OW.runs ge pool m k0 s = false.
  Definition ty_new (t : int) : Prop := In (Int.unsigned t) wmotr_interact_types /\ Int.unsigned t <> INTERACT_POLE
    /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ Int.unsigned t <> INTERACT_TEXT.
  (* the buddy's own first words set INTERACT_TEXT *)
  Definition ty_nw (t : int) : Prop := In (Int.unsigned t) wmotr_interact_types /\ Int.unsigned t <> INTERACT_POLE
    /\ Int.unsigned t <> INTERACT_CANNON_BASE /\ (Int.unsigned t = INTERACT_TEXT -> OW.runs ge pool m k0 OW.TEXTS = true).
  Hypothesis HTy : Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ exists t, Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ ty_nw t.
  Hypothesis HBh : Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_BHV) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_BHV)
    \/ OW.is_bhv ge pool m' k0 YC.

  Ltac sd := unfold win, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ win off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma ty_d : forall k t, Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) \/ (k = k0 /\ ty_nw t).
  Proof.
    intros k t L. destruct (Z.eq_dec k k0) as [-> | N]; [ | left; rewrite Kd in L by sd; exact L ].
    destruct HTy as [E | (t' & E & H)]; [ left; rewrite <- E; exact L | right ]. rewrite E in L. injection L as <-. exact (conj eq_refl H).
  Qed.
  Lemma runs_d : forall k id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.

  Lemma R0 : forall s, In s key6 -> OW.runs ge pool m k0 s = false.
  Proof. intros s Hs. destruct (key6_in s Hs) as [-> | H]; [ exact Rr | exact (Rx s H) ]. Qed.
  Ltac k6 := unfold key6; cbn [In]; tauto.
  Lemma ne_of_runs : forall k id, OW.runs ge pool m k id = true -> In id key6 -> k <> k0.
  Proof. intros k id R Hid ->. rewrite (R0 id Hid) in R. discriminate R. Qed.
  Lemma sp_ne : forall k, OW.sp_vm ge pool m k -> k <> k0.
  Proof.
    intros k (st & _ & Hsp & ((b & Hs & L) & _)) ->. pose proof (Rx _ Hsp) as R.
    unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, L in R. unfold OW.sym_is in R. rewrite Hs, Pos.eqb_refl in R.
    discriminate R.
  Qed.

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

  Lemma is_bhv_d : forall k id, k <> k0 -> OW.is_bhv ge pool m k id -> OW.is_bhv ge pool m' k id.
  Proof. intros k id Nk (b & Hs & L). exists b. rewrite Kd by sd. exact (conj Hs L). Qed.
  Lemma is_bhv_d' : forall k id, id <> YC -> OW.is_bhv ge pool m' k id -> OW.is_bhv ge pool m k id.
  Proof.
    intros k id N (b & Hs & L). destruct (Z.eq_dec k k0) as [-> | Nk]; [ | exists b; rewrite Kd in L by sd; exact (conj Hs L) ].
    destruct HBh as [E | (b' & Hs' & L')]; [ exists b; rewrite <- E; exact (conj Hs L) | exfalso ].
    rewrite L in L'. injection L' as <-. exact (N (Genv.genv_vars_inj _ _ _ Hs Hs')).
  Qed.
  Lemma tie_ne : forall bh, In bh OW.tie_bhvs -> bh <> YC.
  Proof. intros bh H ->. unfold OW.tie_bhvs in H. cbn [In] in H. repeat (destruct H as [H | H]; [ vm_compute in H; discriminate H | ]). exact H. Qed.
  Lemma is_bhv_b_d : forall id k, id <> YC -> OW.is_bhv_b ge pool m' id k = true -> OW.is_bhv_b ge pool m id k = true.
  Proof.
    intros id k N. destruct (Z.eq_dec k k0) as [-> | Nk]; [ | unfold OW.is_bhv_b; rewrite ld32_d by sd; exact (fun H => H) ].
    unfold OW.is_bhv_b, OW.ld32. rewrite !CM.load_eq. destruct HBh as [E | (b' & Hs' & L')]; [ rewrite E; exact (fun H => H) | ].
    rewrite L'. destruct (Genv.find_symbol ge id) as [b |] eqn:Hs; [ | intros H; discriminate H ].
    unfold OW.veqb. destruct (Val.eq (Vptr b' Ptrofs.zero) (Vptr b Ptrofs.zero)) as [Eb |]; [ | intros H; discriminate H ].
    injection Eb as ->. intros _. destruct (N (Genv.genv_vars_inj _ _ _ Hs Hs')).
  Qed.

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
  Lemma act_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> k <> k0) ->
    OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k T H bh t Hin Hb. pose proof (is_bhv_d' k bh (tie_ne _ (act_tie bh t Hin)) Hb) as Hb0. pose proof (T bh (act_tie bh t Hin) Hb0) as Nk. destruct (H bh t Hin Hb0) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma kind_d : forall k, (forall t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
      Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> k <> k0) ->
    OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k T (t & Lt & Hin & Hp & Hc & Hpx & Hcx). pose proof (T t Lt) as Tk.
    destruct (Z.eq_dec k k0) as [-> | Nk0].
    { assert (X : exists t', Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t') /\ In (Int.unsigned t') wmotr_interact_types
        /\ Int.unsigned t' <> INTERACT_POLE /\ Int.unsigned t' <> INTERACT_CANNON_BASE).
      { destruct HTy as [E | (t' & E & (H1 & H2 & H3 & _))]; [ | exists t'; exact (conj E (conj H1 (conj H2 H3))) ].
        exists t. rewrite E. split; [ exact Lt | split; [ exact Hin | ] ].
        split; intros E'; [ exact (Tk (or_introl E') eq_refl) | exact (Tk (or_intror E') eq_refl) ]. }
      destruct X as (t' & L' & I' & N1 & N2). exists t'. split; [ exact L' | split; [ exact I' | ] ].
      split; [ | split; [ | split ] ]; intros E; contradiction. }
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

  Lemma red_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> k <> k0) ->
    OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k T (N & R). split.
    - intros Hb. exact (N (is_bhv_d' k _ sc_ne Hb)).
    - intros Hb. apply (is_bhv_d' k _ hs_ne) in Hb.
      pose proof (T behavior_data._bhvHiddenRedCoinStar ltac:(do 3 right; left; reflexivity) Hb) as Nk. destruct (R Hb) as (c & Lc & Rc). exists c. rewrite Kd by sd. exact (conj Lc Rc).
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
    intros k H b o Hb L. rewrite ld32_d in L by sd.
    pose proof (ne_of_runs k _ (cmd_runs k _ b o Hb L) ltac:(k6)) as Nk.
    refine (OW.can_traj_eq ge pool m m' k _ _ H b o Hb _); [ | apply ld32_d; sd | rewrite ld32_d by sd; exact L ].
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

  Lemma tab_key : forall r, In r OW.slot_tab -> In (OW.tr_s r) key6
    /\ forall c, In c (OW.tr_cells r) -> 0 <= snd c /\ snd c + size_chunk (fst c) <= OW.OSZ.
  Proof.
    assert (A : forallb (fun r => existsb (Pos.eqb (OW.tr_s r)) key6
                 && forallb (fun c => (0 <=? snd c) && (snd c + size_chunk (fst c) <=? OW.OSZ)) (OW.tr_cells r)) OW.slot_tab = true)
      by (vm_compute; reflexivity).
    intros r Hr. pose proof (proj1 (forallb_forall _ _) A r Hr) as E. cbv beta in E. apply andb_prop in E as [E1 E2].
    apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x. split; [ exact Hx | ].
    intros c Hc. pose proof (proj1 (forallb_forall _ _) E2 c Hc) as E. cbv beta in E. apply andb_prop in E as [E3 E4].
    apply Z.leb_le in E3. apply Z.leb_le in E4. exact (conj E3 E4).
  Qed.
  Lemma tab_d : forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr).
    destruct (tab_key r Hr) as (Hk & Hcl). unfold OW.row_b in *. rewrite ld32_d by sd.
    destruct (Genv.find_symbol ge (OW.tr_s r)) as [b |] eqn:Hs; [ | reflexivity ].
    destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b' o'] |] eqn:L; try reflexivity.
    destruct (Pos.eqb b' b) eqn:Eb; [ | reflexivity ]. apply Pos.eqb_eq in Eb. subst b'.
    pose proof (ne_of_runs k _ (cmd_runs k _ b o' Hs L) Hk) as Nk.
    assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
    { unfold OW.rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. destruct (Hcl c Hc).
      apply Kd; [ assumption .. | left; exact Nk ]. }
    rewrite Ec. exact H.
  Qed.
  Lemma pin_d : forall k, OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | Nk].
    - destruct H as (T & P & D & Tr & Tb).
      split; [ | split; [ | exact (conj (can_pin_d k0 D) (conj (can_traj_d k0 Tr) (tab_d k0 Tb))) ] ].
      + intros t L. rewrite !runs_d. destruct (ty_d _ _ L) as [L0 | (_ & (_ & N1 & N2 & N3))];
          [ clear L; rename L0 into L | split; [ | split; [ | split ] ]; intros E; try contradiction; try exact (N3 E); rewrite (R0 OW.CANS ltac:(k6)) in E; discriminate E ].
        destruct (T t L) as (T1 & T2 & _ & T4).
        split; [ exact T1 | split; [ exact T2 | split; [ | exact T4 ] ] ]. intros E. rewrite (R0 OW.CANS ltac:(k6)) in E. discriminate E.
      + rewrite runs_d. intros E. rewrite (R0 OW.POLES ltac:(k6)) in E. discriminate E.
    - apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_d k id));
        [ | exact (can_pin_d k) | exact (can_traj_d k) | exact (tab_d k) | exact H ].
      intros ch off Hoff Hch.
      assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
      unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
      apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
  Qed.

  Lemma rc_pend_d : forall j k, OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k.
  Proof.
    intros j k. destruct (Z.eq_dec k k0) as [-> | Nk].
    - unfold OW.rc_pend. rewrite runs_d, (R0 OW.REDS ltac:(k6)). reflexivity.
    - apply (OW.rc_pend_ext ge pool m m' j k (runs_d k OW.REDS)); apply Kd; sd.
  Qed.
  Lemma hsc_d : forall j, OW.runs ge pool m j OW.HSTARS = true ->
    Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 m pool (j * OW.OSZ + OW.O_HSCOUNT).
  Proof. intros j R. pose proof (ne_of_runs j _ R ltac:(k6)) as Nk. apply Kd; sd. Qed.
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S). pose proof (ne_of_runs k _ R ltac:(k6)) as Nk.
    split; [ rewrite runs_d; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ rewrite Kd by sd; exact F | rewrite Kd by sd; exact S ].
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
  Theorem obj_w_free_b : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (forall mv, OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m' mv) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [96; 100; 104] -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall z, In z [120; 124; 128; 132] -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z \/ exists v, Mem.load Mint32 m' bm z = Some v /\ OW.slot_ptr pool v) ->
    (forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
       Mem.load Mint32 m bm 12 = Some (Vint a) /\ Mem.load Mint32 m' bm USED_OFF = Mem.load Mint32 m bm USED_OFF) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2 KC Kbm K4 K12 KSc Hin0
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
    assert (Tb : forall k, In k (concat rs) -> forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> k <> k0)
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
    - intros z Hz. destruct (K4 z Hz) as [E | E]; [ rewrite E; exact (Cst z Hz) | exact E ].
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
      assert (Ef : forall id, id <> YC -> (List.length (filter (OW.is_bhv_b ge pool m' id) (concat rs)) <= List.length (filter (OW.is_bhv_b ge pool m id) (concat rs)))%nat)
        by (intros id N; apply OW.filter_len_mono; intros k _; exact (is_bhv_b_d id k N)).
      pose proof (Ef macro_special_objects._bhvExclamationBox ltac:(vm_compute; discriminate)) as E1.
      pose proof (Ef macro_special_objects._bhvCannonClosed ltac:(vm_compute; discriminate)) as E2. split; lia.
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
    - intros z v Hz L. assert (Hz' : In z [96; 100; 104]) by (unfold OW.MSURF, WALL_OFF, CEIL_OFF, FLOOR_OFF in Hz; cbn [In] in Hz |- *; tauto).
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
      + intros k t Hk L Ht. destruct (ty_d _ _ L) as [L0 | (_ & (_ & N1 & N2 & _))]; [ clear L; rename L0 into L | destruct Ht; contradiction ]. exact (sp_vm_d k (T1 k t Hk L Ht)).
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
      + intros k bh Hk Hb Hi. exact (sp_vm_d k (T1 k bh Hk Hb (is_bhv_d' k bh (tie_ne bh Hb) Hi))).
      + intros a La Ha. destruct (K12 a La Ha) as (La0 & Lu0). clear La. rename La0 into La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * rewrite Lu0. exact Lu.
        * exact (sp_vm_d k Sk).
        * exact (OW.pc_run_ext ge pool m m' k (fun id _ => runs_d k id) Pk).
    - intros k Hk. exact (pin_d k (Cpin k Hk)).
    - (* coin #2 (ACTIVE, runs bhvRedCoin: not k0), the count (drops), the
         tie, the hidden star (ACTIVE, runs bhvHiddenRedCoinStar: not k0) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             assert (Nj : j <> k0) by (exact (ne_of_runs j OW.HSTARS (proj1 Cj) ltac:(k6))).
             apply (OW.hsl_at_ext ge pool m m' j); [ apply runs_d | apply Kd; sd .. | exact Cj ].
           - intros T j Hj B. rewrite runs_d. exact (T j Hj (is_bhv_d' j _ hs_ne B)). }
      3: { intros T j Hj R. rewrite runs_d in R. pose proof (ne_of_runs j _ R ltac:(k6)) as Nj. destruct (T j Hj R) as (B & I).
           exact (conj (is_bhv_d j _ Nj B) I). }
      2: { exact (rcount_d rs). }
      intros c Hc Cc. split; [ exact Hc | ]. exact (coin2_at_d c Cc).
    - (* BHV (2026-12-24): oBehavior, field 524 *)
      destruct Cbh as (B1 & B2). split.
      { intros j Hj. destruct (Z.eq_dec j k0) as [-> | Nj]; [ | exact (OW.bhv_at_eq ge pool m m' j ltac:(apply Kd; sd) (B1 j Hj)) ].
        destruct HBh as [E | E]; [ exact (OW.bhv_at_eq ge pool m m' k0 E (B1 k0 Hj)) | ].
        exists YC. split; [ exact (GsfrKeep.ex_in _ _ OW.ycoin_bhv) | exact E ]. }
      refine (OW.bh3_ok_ext ge m m' _ B2).
      { intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0). }
    - (* MC2 (2026-12-24): the list cells, the scripts and a red coin's position *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + intros k i j Hk Lg Hi Hn _ L. pose proof (Mne k Hk Lg) as Nk. left.
        split; [ exact (OW.coll_in_eq pool m m' k i ltac:(unfold OW.O_NCOLL; apply Kd; sd) Hn) | ].
        rewrite <- !Z.add_assoc in L |- *. rewrite Kd in L by sd. exact L.
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R. pose proof (ne_of_runs j _ R ltac:(destruct Es as [-> | ->]; k6)) as Nk.
        split; [ exact R | apply Kd; sd ].
      + (* k0 is no pole or cannon *)
        intros j Hj T (f & Lf & Ef). assert (T0 : OW.pty pool m j).
        { destruct T as (t & L & Ht). destruct (ty_d _ _ L) as [L0 | (_ & (_ & N1 & N2 & _))]; [ exists t; exact (conj L0 Ht) | destruct Ht; contradiction ]. }
        clear T. rename T0 into T. split; [ exact T | ].
        assert (Hpl : pool <> la) by (intros E; subst la; refine (Genv.global_addresses_distinct ge _ Hpool S2 eq_refl); vm_compute; discriminate).
        destruct (ObjRing.pty_case ge pool la fl m rs fs j Hpl Cr Cf Cp Cfo Cpin Hj T) as [P | O]; [ | exact O ].
        assert (Nk : j <> k0) by (destruct P as [P | P]; exact (ne_of_runs j _ P ltac:(k6))).
        exists f. rewrite <- (Kd Mint16signed j OW.O_FLAGS) by sd. exact (conj Lf Ef).
    - (* FLG (2026-12-25): k0 runs none of the scripts *)
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk].
      + apply OW.flg_other. intros s Hs. rewrite (runs_d k0 s).
        destruct (flg_key s Hs) as [-> | [H | H]]; [ exact Rr | exact (Rx s H) | exact (Rs s H) ].
      + apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; split; apply Kd; sd | exact (Cfl k Hk) ].
        intros s _ R. rewrite (runs_d k s) in R. exact R.
    - (* NODE24 (2026-12-26): bytes 0-1 *)
      apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    - (* PCA (2026-12-27): the scripts and the activeFlags cell *)
      apply (OW.pca_ok_ext ge pool m m' rs rs); [ | exact Cpca ]. intros k Hk P. assert (Nk : k <> k0) by (destruct P as [P | P]; rewrite runs_d in P; [ exact (ne_of_runs k _ P ltac:(k6)) | exact (ne_of_runs k _ P ltac:(k6)) ]). 
      split; [ exact Hk | split; [ exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_d k id)) P) | apply Kd; sd ] ].
    - (* FIX (2026-12-28): the scripts, the angle velocities, oBehavior, the parent, the scale *)
      destruct Cfix as (Cfix & Cstp). split.
      2: { apply (OW.star_par_ext ge pool m m' rs rs); [ | | intros j Hj _; exact Hj | | intros j Hj _; exact Hj | exact Cstp ].
           - intros j. rewrite runs_d. exact (fun H => H).
           - intros j. rewrite runs_d. exact (fun H => H).
           - intros k Hk R. rewrite runs_d in R. split; [ exact Hk | split; [ exact R | apply Kd; sd ] ]. }
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk].
      { destruct (Cfix k0 Hk) as (F1 & F2 & F3 & F4 & F5). split; [ | split; [ | split; [ | split ] ] ].
        - rewrite !runs_d, (R0 OW.BOXS ltac:(k6)), (R0 OW.LIDS ltac:(k6)). intros [E | E]; discriminate E.
        - intros s Es R. exfalso. rewrite runs_d in R. destruct Es as [-> | [-> | ->]]; rewrite R0 in R; first [ discriminate R | k6 ].
        - intros R j Hj L. rewrite runs_d in R. rewrite !runs_d. apply (F3 R j Hj). rewrite <- L. symmetry. apply Kd; sd.
        - rewrite runs_d, (R0 OW.REDS ltac:(k6)). intros E. discriminate E.
        - apply OW.sink_other. intros s Hs. rewrite runs_d. exact (Rs s Hs). }
      apply (OW.fix_at_ext ge pool m m' k); [ | | | | | | | | exact (Cfix k Hk) ].
      + intros id _. apply runs_d.
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros j. rewrite runs_d. exact (fun H => H).
      + intros _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + apply Kd; sd.
      + apply Kd; sd.
      + intros _. unfold OW.O_SCALEY. apply Kd; sd.
      + apply (OW.sink_at_ext ge pool m m' k); [ intros s _; apply runs_d | intros s Hs R; split; [ | split ]; apply Kd; sd ].
  Qed.
  Theorem obj_w_free : forall bm,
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
    intros bm K KS KS2 KC Kbm KSc Hin0 H. refine (obj_w_free_b bm K KS KS2 KC _ _ _ KSc Hin0 H).
    - intros z Hz. apply Kbm. destruct Hz as [Hz | Hz]; [ left; exact Hz | right; cbn [In] in Hz |- *; tauto ].
    - intros z Hz. left. apply Kbm. right. exact (ObjVmSwap.in4_in8 z Hz).
    - intros a La _. rewrite Kbm in La by (right; cbn [In]; tauto). split; [ exact La | apply Kbm; right; unfold USED_OFF; cbn [In]; tauto ].
  Qed.
End GK.


(* ---- the whole of Pobjc, and what StarKeep.gen_exit asks ---- *)
From SM64.Proofs.WMotRRequiresA Require NativeSweep TurnTab.
From SM64.Proofs.WMotRRequiresA Require StarKeep.
Module SK := StarKeep.
Module BS := SM64.Generated.behavior_script.
(* the slot's bytes a native may change here *)
Definition FH (i : Z) : Prop := 2 <= i < 4 \/ 20 <= i < 96 \/ 108 <= i < 118 \/ 120 <= i < 276 \/ 288 <= i < 460 \/ 504 <= i < 536 \/ 540 <= i < 604.
Definition free_s (s : ident) : bool := negb (Pos.eqb s OW.REDS) && negb (existsb (Pos.eqb s) OW.sp_scripts) && negb (existsb (Pos.eqb s) OW.sink_ids).
Lemma mpc_bad : forall s, In s SK.mpc -> In s OW.sp_scripts.
Proof.
  assert (A : forallb (fun s => existsb (Pos.eqb s) OW.sp_scripts) SK.mpc = true) by (vm_compute; reflexivity).
  intros s Hs. exact (GsfrKeep.ex_in _ _ (proj1 (forallb_forall _ _) A s Hs)).
Qed.
Lemma aw_good : SK.ws_good ObjFrame.allow_n = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ty_nw_of : forall g ge pool k0 (g1 : mem), (Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ ty_new t) ->
  Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ ty_nw g ge pool k0 t.
Proof. intros g ge pool k0 g1 [E | (t & L & A & B & C & D)]; [ left; exact E | right ]. exists t. split; [ exact L | split; [ exact A | split; [ exact B | split; [ exact C | intros E; contradiction ] ] ] ]. Qed.

Section FREE.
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
  Variable WS : list ident.
  Hypothesis HWS : SK.ws_good WS = true.
  Notation rg := (rgb lp WS).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Notation oc := (k0 * OW.OSZ).
  Definition Hz (z : Z) : Prop := FH (z - oc).
  Variables g g1 : mem.
  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Rr : OW.runs G pool g k0 OW.REDS = false.
  Hypothesis rx_sp : forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false.
  Hypothesis Rk : forall s, In s OW.sink_ids -> OW.runs G pool g k0 s = false.
  Hypothesis U : Mem.unchanged_on (SK.KA lp WS pool Hz) g g1.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis HTy : Mem.load Mint32 g1 pool (oc + O_INTERACT_TYPE) = Mem.load Mint32 g pool (oc + O_INTERACT_TYPE)
    \/ exists t, Mem.load Mint32 g1 pool (oc + O_INTERACT_TYPE) = Some (Vint t) /\ ty_new t.
  Hypothesis HBh : Mem.load Mint32 g1 pool (oc + OW.O_BHV) = Mem.load Mint32 g pool (oc + OW.O_BHV)
    \/ OW.is_bhv G pool g1 k0 YC.

  Lemma f_ld : forall ch b z, (forall i, z <= i < z + size_chunk ch -> SK.KA lp WS pool Hz b i) -> Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using U NB.
    intros ch b z H. destruct (plt b (Mem.nextblock g)) as [V | V].
    - exact (Mem.load_unchanged_on_1 _ g g1 ch b z U V H).
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.
  Lemma f_oth : forall b, b <> pool -> ~ rg b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using U NB. intros b N R ch z. apply f_ld. intros i _. right. exact (conj N R). Qed.
  Lemma f_sym : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) WS = false -> id <> OLP._gObjectPool ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using U NB Hpool.
    intros id b Hs N Np. apply f_oth.
    - intros ->. exact (Np (Genv.genv_vars_inj _ _ _ Hs Hpool)).
    - exact (SK.ws_ne lp WS id b Hs N).
  Qed.
  Lemma f_new : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using U NB Hpool.
    assert (A : forall id b, Genv.find_symbol G id = Some b -> Ple (Genv.genv_next G) b -> False)
      by (intros id b Hs Hb; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hb))).
    intros b Hb. apply f_oth; [ intros ->; exact (A _ _ Hpool Hb) | intros (id & _ & Hs); exact (A _ _ Hs Hb) ].
  Qed.
  Lemma LK : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ win off (off + size_chunk ch) \/ (276 <= off /\ off + size_chunk ch <= 288)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof using U NB.
    intros ch k off A B C. apply f_ld. intros i Hi. left. split; [ reflexivity | ]. clear HTy HBh Hk0 HP Rr rx_sp Rk Hring NV. unfold Hz, FH, win, OW.OSZ in *. intros H.
    destruct (Z.eq_dec k k0) as [-> | Nk]; [ destruct C as [C | C]; [ exact (C eq_refl) | lia ] | lia ].
  Qed.
  Lemma LKw : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ win off (off + size_chunk ch)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof using U NB. intros ch k off A B C. apply LK; [ exact A | exact B | destruct C as [C | C]; [ left; exact C | right; left; exact C ] ]. Qed.

  Lemma f_how : OW.obj_w G bm g1.
  Proof using All.
    pose proof HP as (_ & _ & _ & _ & _ & How). destruct (SK.ws_off WS HWS) as (W1 & W2 & W3 & W4).
    refine (obj_w_free g g1 G pool k0 LKw Rr rx_sp Rk (ty_nw_of g G pool k0 g1 HTy) HBh Hpool bm _ _ _ _ _ _ Hring How).
    - intros id b Hin Hn Hs. apply (f_sym id b Hs (SK.apart_in _ _ W1 id Hin)). intros ->. vm_compute in Hn. discriminate Hn.
    - assert (Sg : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z).
      { assert (A : forallb (fun x => existsb (Pos.eqb x) PK.ow_ids && negb (Pos.eqb x OLP._gObjectPool)) OW.surf_gids = true) by (vm_compute; reflexivity).
        intros id b Hid Hs. pose proof (proj1 (forallb_forall _ _) A id Hid) as E. apply andb_prop in E as [E1 E2].
        apply (f_sym id b Hs (SK.apart_in _ _ W1 id (GsfrKeep.ex_in _ _ E1))). apply Pos.eqb_neq. exact (proj1 (negb_true_iff _) E2). }
      intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g g1); [ exact Sg | exact f_new | | exact Cls | exact Cso ].
      intros k j _ _ Hj.
      assert (Hj' : 35 <= j <= 37) by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
      rewrite <- Z.add_assoc. apply LK; unfold RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    - intros mv. apply (OW.cls_surf_ext G pool g g1 mv).
      + assert (A : forallb (fun x => existsb (Pos.eqb x) PK.ow_ids && negb (Pos.eqb x OLP._gObjectPool)) OW.surf_gids = true) by (vm_compute; reflexivity).
        intros id b Hid Hs. pose proof (proj1 (forallb_forall _ _) A id Hid) as E. apply andb_prop in E as [E1 E2].
        apply (f_sym id b Hs (SK.apart_in _ _ W1 id (GsfrKeep.ex_in _ _ E1))). apply Pos.eqb_neq. exact (proj1 (negb_true_iff _) E2).
      + intros P ? ? HPd _ _ ch z _. exact (f_new P HPd ch z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ]. apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch z. apply (f_sym _ b Hs).
      + apply (SK.apart_in _ _ W1). apply GsfrKeep.ex_in. vm_compute. reflexivity.
      + intros E. vm_compute in E. discriminate E.
    - intros z _. apply (f_sym _ bm Hbm_sym); [ apply (SK.ws_misc WS HWS); vm_compute; reflexivity | intros E; vm_compute in E; discriminate E ].
    - intros s b Hin Hs. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). exact (f_sym s b Hs (SK.apart_in _ _ W2 s Hin) N2).
  Qed.

  Theorem free_pc : SK.mid_ok lp bm bc0 oc0 SafeB pool g g1.
  Proof using All.
    pose proof f_how as How1.
    pose proof HP as (_ & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (Hring la rs S2 Hr) as Hin.
    assert (Rm : forall s, In s SK.mpc -> OW.runs G pool g k0 s = false) by (intros s Hs; exact (rx_sp s (mpc_bad s Hs))).
    split; [ | split; [ | split; [ | split ] ] ].
    - refine (SK.slot_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv WS HWS pool k0 Hpool Hk0 g g1 HP Hring Rm _ NV NB _ _ How1).
      + refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (Hkp & Nr) _. destruct (peq b pool) as [-> | Np]; [ left | right; exact (conj Np Nr) ].
        split; [ reflexivity | ]. unfold Hz, FH. intros H. unfold ObjCreate.KP in Hkp. unfold OW.OSZ in *.
        destruct Hkp as [Q | [Q | [Q | [Q | [Q | Q]]]]]; [ exact (Q eq_refl) | lia .. ].
      + assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k0)).
        { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
          pose proof (Rm OW.MARIOS ltac:(left; reflexivity)) as R.
          unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
          rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
        destruct HTy as [E | (t & E & (T1 & T2 & T3 & _))]; [ | exists t; exact (conj E (conj T1 (conj T2 T3))) ].
        destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        destruct (Kd0 k0 Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t & Lt & It & _). exists t. rewrite E.
        split; [ exact Lt | split; [ exact It | ] ].
        destruct (proj1 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin) t Lt) as (P1 & P2 & _).
        split; intros Et; [ pose proof (P1 Et) as R; rewrite (Rm OW.POLES ltac:(right; left; reflexivity)) in R
                          | pose proof (P2 Et) as R; rewrite (Rm OW.CANS ltac:(do 2 right; left; reflexivity)) in R ]; discriminate R.
      + intros _ a Ha. assert (Ha' : 35 <= a <= 37) by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        apply LK; unfold OW.OSZ; cbn [size_chunk]; lia.
    - intros la' Sl. apply (rings_d g g1 pool k0 LKw). apply PK.ld32_eq.
      apply (f_sym _ la' Sl); [ apply (SK.ws_misc WS HWS); vm_compute; reflexivity | intros E; vm_compute in E; discriminate E ].
    - intros j. unfold OW.ld32. rewrite !CM.load_eq. apply LKw; unfold win, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
      rewrite (f_sym _ b Hs); [ reflexivity | apply (SK.ws_misc WS HWS); vm_compute; reflexivity | intros E; vm_compute in E; discriminate E ].
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K. apply f_oth.
      + exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
      + intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl). apply negb_true_iff.
        destruct (existsb (Pos.eqb id) StepFree.sfr_ids) eqn:E; [ exfalso | reflexivity ].
        destruct (SK.ws_off WS HWS) as (_ & _ & W3 & _). pose proof (SK.apart_in _ _ W3 id (GsfrKeep.ex_in _ _ E)) as N.
        assert (T : existsb (Pos.eqb id) WS = true) by (apply existsb_exists; exists id; exact (conj Hid (Pos.eqb_refl _))). congruence.
  Qed.
End FREE.

(* ---- the exit: a native at a slot running a generic script whose whole effect is WS and the cells FH of the slot ---- *)
Section EXIT.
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
  Variable WS : list ident.
  Hypothesis HWS : SK.ws_good WS = true.
  Notation rg := (rgb lp WS).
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
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).
  Variable S : ident.
  Hypothesis HS0 : v_s st0 = S.
  Hypothesis HSf : free_s S = true.

  Lemma s_plain : SK.plain S = true.
  Proof using HSf.
    clear HS0. unfold SK.plain. apply negb_true_iff. destruct (existsb (Pos.eqb S) [OW.CANS; OW.LIDS; OW.POLES]) eqn:E; [ exfalso | reflexivity ].
    assert (A : forallb (fun s => existsb (Pos.eqb s) OW.sp_scripts) [OW.CANS; OW.LIDS; OW.POLES] = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) A S (GsfrKeep.ex_in _ _ E)) as T. cbv beta in T.
    unfold free_s in HSf. rewrite T in HSf. rewrite andb_false_r in HSf. discriminate HSf.
  Qed.
  Lemma s_rx : forall g, BhvStep.Vo lp pool oc g st0 -> OW.runs G pool g k OW.REDS = false
    /\ (forall s, In s OW.sp_scripts -> OW.runs G pool g k s = false) /\ (forall s, In s OW.sink_ids -> OW.runs G pool g k s = false).
  Proof using HS0 HSf.
    intros g HV. assert (F : forall s, Pos.eqb S s = false -> OW.runs G pool g k s = false).
    { intros s N. destruct (OW.runs G pool g k s) eqn:R; [ exfalso | reflexivity ].
      rewrite (SK.run_S lp pool k st0 S HS0 g s HV R), Pos.eqb_refl in N. discriminate N. }
    unfold free_s in HSf. apply andb_prop in HSf as [F1 F3]. apply andb_prop in F1 as [F1 F2]. apply negb_true_iff in F1, F2, F3.
    assert (I : forall l s, existsb (Pos.eqb S) l = false -> In s l -> Pos.eqb S s = false).
    { intros l s E Hs. destruct (Pos.eqb S s) eqn:Q; [ | reflexivity ]. apply Pos.eqb_eq in Q. rewrite Q in E.
      assert (T : existsb (Pos.eqb s) l = true) by (apply existsb_exists; exists s; exact (conj Hs (Pos.eqb_refl _))). congruence. }
    split; [ exact (F _ F1) | split; intros s Hs; apply F; [ exact (I _ s F2 Hs) | exact (I _ s F3 Hs) ] ].
  Qed.
  (* a cell of the slot outside the VM window, at the ghost *)
  Lemma gr_ld : forall g m ch off, GR g m -> Mem.valid_block g pool -> off + size_chunk ch <= 460 \/ 502 <= off ->
    Mem.load ch m pool (oc + off) = Mem.load ch g pool (oc + off).
  Proof using Hp Hbcc.
    clear HS0 HSf Hk. intros g m ch off (_ & Ug & _) V Ho. apply (Mem.load_unchanged_on_1 _ g m ch pool _ Ug V).
    intros i Hi. split; [ exact (SK.Npb lp pool bcc Hp Hbcc) | intros (_ & H); unfold OW.O_CMD, OW.O_STK in H; lia ].
  Qed.
  Theorem free_exit : forall st m m1, SK.plain (v_s st) = true -> In st vm_tab -> INV st m -> BhvStep.vmc G bcc pool oc m st ->
    Mem.unchanged_on (SK.KA lp WS pool (Hz k)) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
    (Mem.load Mint32 m1 pool (oc + O_INTERACT_TYPE) = Mem.load Mint32 m pool (oc + O_INTERACT_TYPE)
     \/ exists t, Mem.load Mint32 m1 pool (oc + O_INTERACT_TYPE) = Some (Vint t) /\ ty_new t) ->
    (Mem.load Mint32 m1 pool (oc + OW.O_BHV) = Mem.load Mint32 m pool (oc + OW.O_BHV) \/ OW.is_bhv G pool m1 k YC) ->
    (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ BhvStep.vmc G bcc pool oc m1 st.
  Proof using All.
    intros st m m1 Es Hst HI HV U1 NV1 Ty Bh.
    refine (SK.gen_exit_p lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv WS HWS go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt S HS0 s_plain
              (Hz k) _ st m m1 Es Hst HI HV U1 NV1 _).
    - intros z Hzr. unfold Hz, FH. lia.
    - intros g g1 (HP & HVg & HX) Hgr Ug NVg NBg Hgr1.
      assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
      assert (Vp1 : Mem.valid_block g1 pool) by (unfold Mem.valid_block; rewrite NBg; exact Vp).
      destruct (s_rx g HVg) as (R1 & R2 & R3).
      refine (free_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv WS HWS pool k Hp Hk g g1 HP
                (fun la rs Sl Hr => proj1 (HXr g la rs HX Sl Hr)) R1 R2 R3 Ug NVg NBg _ _).
      + rewrite <- (gr_ld g m Mint32 _ Hgr Vp), <- (gr_ld g1 m1 Mint32 _ Hgr1 Vp1); [ exact Ty | left; vm_compute; discriminate .. ].
      + rewrite <- (gr_ld g m Mint32 _ Hgr Vp), <- (gr_ld g1 m1 Mint32 _ Hgr1 Vp1); [ | right; vm_compute; discriminate .. ].
        destruct Bh as [E | (b & Sb & L)]; [ left; exact E | right ]. exists b. split; [ exact Sb | ].
        rewrite <- (gr_ld g1 m1 Mint32 _ Hgr1 Vp1); [ exact L | right; vm_compute; discriminate ].
  Qed.
End EXIT.

(* the update's start script is as free as the script it runs *)
Lemma free_fam : forall s0 st, ObjFamily.Qfam s0 st -> free_s (v_s st) = true -> free_s s0 = true.
Proof.
  intros s0 st HQ F. unfold free_s in *. apply andb_prop in F as [F _]. apply andb_prop in F as [F1 F2]. apply negb_true_iff in F1, F2.
  assert (T : forall s l, In s l -> existsb (Pos.eqb s) l = true) by (intros s l H; apply existsb_exists; exists s; exact (conj H (Pos.eqb_refl s))).
  apply andb_true_intro. split; [ apply andb_true_intro; split | ]; apply negb_true_iff.
  - destruct (Pos.eqb s0 OW.REDS) eqn:E; [ exfalso | reflexivity ]. apply Pos.eqb_eq in E.
    rewrite (proj2 (ObjFamily.Qfam_tab s0 st OW.REDS ltac:(unfold OW.tab_scripts; cbn [In]; tauto) HQ) E), Pos.eqb_refl in F1. discriminate F1.
  - destruct (existsb (Pos.eqb s0) OW.sp_scripts) eqn:E; [ exfalso | reflexivity ].
    rewrite (T _ _ (proj2 (ObjFamily.Qfam_sp s0 st HQ) (GsfrKeep.ex_in _ _ E))) in F2. discriminate F2.
  - destruct (existsb (Pos.eqb s0) OW.sink_ids) eqn:E; [ exfalso | reflexivity ]. exact (ObjFamily.Qfam_ns0 _ _ HQ (GsfrKeep.ex_in _ _ E)).
Qed.
