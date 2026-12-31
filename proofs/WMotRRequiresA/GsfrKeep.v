(* ======================================================================= *)
(* GsfrKeep.v -- a bulk native keeps the objects phase's invariant         *)
(* (GOAL 2 objects, 2026-12-25): the row ObjRows.gsfr_keep, PROVED.        *)
(*                                                                         *)
(* g satisfies ClearKeep.Pobjc; slot k0 is listed and runs a generic       *)
(* script (outside BhvStep.sp_scripts); g1 differs from g only where SFR'  *)
(* (BhvStep.SFPn) lets a bulk native write: slot k0's bytes outside        *)
(* ObjFrame.XBn, and the allow_n globals.  Then g1 satisfies Pobjc.        *)
(*   obj_w_gen   obj_w: every clause that reads another byte of a slot is  *)
(*               keyed by a script k0 does not run, by an oBehavior        *)
(*               (ow_tie) or an interact type (ow_cls) only a special      *)
(*               script's slot has, or by a surface's owner (ow_cls).      *)
(*   gsfr_pc     the rest, by SpawnPc.pobjc_core.  The natives' stored     *)
(*               pointers lie in every load-closed set of g (NvTab.PVr),   *)
(*               so PhiW's closed injection is kept.  plat_still (terrain  *)
(*               stage only): a ring 9 / 11 slot running no special script *)
(*               runs bhvCoinFormation (ow_ter), whose native leaves the   *)
(*               angle velocities alone (BhvStep.AVP).                     *)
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

(* the scripts obj_w's clauses name.  The special scripts are a computed
   list: never let conversion unfold it (OW.sp_scripts stays a name; no cons
   on it, no In of it as a disjunction) *)
Definition key6 : list ident := [OW.MARIOS; OW.REDS; OW.HSTARS; OW.POLES; OW.CANS; OW.BOXS; OW.LIDS].
Lemma key6_chk : forallb (fun s => Pos.eqb s OW.REDS || existsb (Pos.eqb s) OW.sp_scripts) key6 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ex_in : forall s l, existsb (Pos.eqb s) l = true -> In s l.
Proof. intros s l E. apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x. exact Hx. Qed.
Lemma key6_in : forall s, In s key6 -> s = OW.REDS \/ In s OW.sp_scripts.
Proof.
  intros s Hs. pose proof (proj1 (forallb_forall _ _) key6_chk s Hs) as E. cbv beta in E.
  apply orb_prop in E as [E | E]; [ left; apply Pos.eqb_eq; exact E | right; exact (ex_in s _ E) ].
Qed.
Lemma key6_m : In OW.MARIOS key6. Proof. left. reflexivity. Qed.
Lemma key6_b : In OW.BOXS key6. Proof. do 5 right. left. reflexivity. Qed.
Lemma key6_l : In OW.LIDS key6. Proof. do 6 right. left. reflexivity. Qed.

(* FLG's scripts are special (ObjVmSwap.flg_sp0) *)
Lemma flg_key : forall s, In s OW.flg_ids -> s = OW.REDS \/ In s OW.sp_scripts \/ In s OW.sink_ids.
Proof. exact ObjVmSwap.flg_sp0. Qed.

Section GK.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged at every slot's bytes, except k0's outside the
     protected windows (ObjFrame.XBn) *)
  Definition win (a b : Z) : Prop :=
    (4 <= a /\ b <= 20) \/ (96 <= a /\ b <= 108) \/ (118 <= a /\ b <= 120) \/ (304 <= a /\ b <= 308)
    \/ (460 <= a /\ b <= 500) \/ (502 <= a /\ b <= 504) \/ (524 <= a /\ b <= 528) \/ (536 <= a /\ b <= 540)
    \/ (604 <= a /\ b <= 608) \/ (0 <= a /\ b <= 2).
  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ win off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  (* k0 runs no script whose slots' own fields obj_w reads *)
  Hypothesis Rr : OW.runs ge pool m k0 OW.REDS = false.
  Hypothesis Rx : forall s, In s OW.sp_scripts -> OW.runs ge pool m k0 s = false.
  (* 2026-12-28 (P14, P15): nor of the scripts whose height obj_w pins *)
  Hypothesis Rs : forall s, In s OW.sink_ids -> OW.runs ge pool m k0 s = false.

  Ltac sd := unfold win, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ win off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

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
  Lemma act_d : forall k, (forall bh, In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> k <> k0) ->
    OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k T H bh t Hin Hb. pose proof (T bh (act_tie bh t Hin) (is_bhv_d' k bh Hb)) as Nk. destruct (H bh t Hin (is_bhv_d' k bh Hb)) as (a & La & R).
    exists a. rewrite Kd by sd. exact (conj La R).
  Qed.

  Lemma kind_d : forall k, (forall t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
      Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> k <> k0) ->
    OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k T (t & Lt & Hin & Hp & Hc & Hpx & Hcx). pose proof (T t Lt) as Tk.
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
      + intros t L. rewrite Kd in L by sd. destruct (T t L) as (T1 & T2 & _ & T4). rewrite !runs_d.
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
  Theorem obj_w_gen : forall bm,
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
             apply (OW.hsl_at_ext ge pool m m' j); [ apply runs_d | apply Kd; sd .. | exact Cj ].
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
      + intros j s0 _ Es R. rewrite (runs_d j s0) in R. pose proof (ne_of_runs j _ R ltac:(destruct Es as [-> | ->]; k6)) as Nk.
        split; [ exact R | apply Kd; sd ].
      + (* k0 is no pole or cannon *)
        intros j Hj T (f & Lf & Ef). apply (OW.pty_eq pool m m' j) in T; [ | apply Kd; sd ]. split; [ exact T | ].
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
      apply (OW.fix_ext ge pool m m' rs); [ | | | | | | exact Cfix ].
      + intros k id _. apply runs_d.
      + intros k P a Ha. assert (Nk : k <> k0) by (destruct P as [P | P]; exact (ne_of_runs k _ P ltac:(k6))).
        rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + intros k. apply Kd; sd.
      + intros k. apply Kd; sd.
      + intros k P. pose proof (ne_of_runs k _ P ltac:(k6)) as Nk. unfold OW.O_SCALEY. apply Kd; sd.
      + intros k _. apply (OW.sink_at_ext ge pool m m' k); [ intros s _; apply runs_d | intros s Hs R ].
        assert (Nk : k <> k0) by (intros ->; rewrite (Rs s Hs) in R; discriminate R). split; [ | split ]; apply Kd; sd.
  Qed.
End GK.

(* the surfaces' owners' angle velocities, asked at special slots only *)
Lemma surf_obj_own : forall (ge : genv) pool m m',
  (forall id b, In id OW.surf_gids -> Genv.find_symbol ge id = Some b ->
     forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall P, Ple (Genv.genv_next ge) P -> forall ch z, Mem.load ch m' P z = Mem.load ch m P z) ->
  (forall k j, 0 <= k < OW.NSLOT -> OW.sp_vm ge pool m k -> In j OW.ANGV ->
     Mem.load Mint32 m' pool (k * OW.OSZ + RAW_OFF + 4 * j) = Mem.load Mint32 m pool (k * OW.OSZ + RAW_OFF + 4 * j)) ->
  OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m -> OW.surf_obj_ok ge pool m'.
Proof.
  intros ge pool m m' KG KP KA CL (P & no & so & HP & G1 & G2 & LY & W).
  assert (Kc : forall id ch v, In id OW.surf_gids -> OW.gcell ge id ch v m -> OW.gcell ge id ch v m').
  { intros id ch v Hin (b & Hs & L). exists b. rewrite (KG id b Hin Hs). exact (conj Hs L). }
  exists P, no, so. split; [ exact HP | split; [ apply Kc; [ cbn; auto | exact G1 ] | split; [ apply Kc; [ cbn; auto | exact G2 ] | split; [ exact LY | ] ] ] ].
  intros id bp z hd Hin Hs L.
  rewrite (KG id bp ltac:(unfold OW.surf_gids; right; right; exact Hin) Hs) in L.
  destruct (W id bp z hd Hin Hs L) as (l & Hw & F).
  exists l. rewrite (OW.swalk_ext P no m m' (fun ch z _ _ => KP P HP ch z)). split; [ exact Hw | ].
  rewrite Forall_forall in F |- *. intros s Hsl. destruct (F s Hsl) as (o & -> & N & H).
  exists o. split; [ reflexivity | split; [ exact N | ] ]. rewrite (KP P HP).
  destruct H as [H | (k & Hk & Lk & A)]; [ left; exact H | right ].
  exists k. split; [ exact Hk | split; [ exact Lk | ] ]. intros j Hj.
  rewrite (KA k j Hk (proj2 CL P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Hsl N Hk Lk) Hj). exact (A j Hj).
Qed.

(* the special scripts of obj_w are the dispatch's *)
Lemma sp_sub : forallb (fun s => existsb (Pos.eqb s) BhvStep.sp_scripts) OW.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aw_ok : SpawnPc.ws_ok1 ObjFrame.allow_n = true
  /\ forallb (SpawnPc.notin lvl_rd_ids) ObjFrame.allow_n = true /\ SpawnPc.ws_lv ObjFrame.allow_n = true.
Proof. refine (conj _ (conj _ _)); vm_compute; reflexivity. Qed.
Lemma aw_surf : forallb (fun s => negb (existsb (Pos.eqb s) ObjFrame.allow_n))
  (OW.surf_gids ++ PK.ow_ids ++ map v_s vm_tab ++ OW.BH3 ++ [level_update._gMarioStates; OLP._gObjectPool]) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma coinf_in : In OW.COINF [OW.BOXS; OW.LIDS; OW.COINF].
Proof. right. right. left. reflexivity. Qed.
(* a global a bulk native leaves alone *)
Definition clean (id : ident) : bool := negb (Pos.eqb id OLP._gObjectPool) && negb (existsb (Pos.eqb id) ObjFrame.allow_n).
Lemma cl_alloc : clean surface_load._gSurfacesAllocated = true. Proof. vm_compute. reflexivity. Qed.
Lemma cl_ms : clean level_update._gMarioStates = true. Proof. vm_compute. reflexivity. Qed.
Lemma cl_ola : clean OLP._gObjectListArray = true. Proof. vm_compute. reflexivity. Qed.
Lemma cl_ts : clean surface_load._gTimeStopState = true. Proof. vm_compute. reflexivity. Qed.

Section GSFR.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation u := Ptrofs.unsigned.
  Variables (go pool : block) (k0 : Z) (st0 st : vst).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variables g g1 : mem.
  Hypothesis HP : Pobjc g.
  Hypothesis HV : BhvStep.Vo lp pool (k0 * OW.OSZ) g st0.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis U : Mem.unchanged_on (BhvStep.SFPn lp go pool (k0 * OW.OSZ) g) g g1.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis Hav : v_s st = OW.COINF -> Mem.unchanged_on (BhvStep.AVP pool (k0 * OW.OSZ)) g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.

  Lemma g_ld : forall (P : block -> Z -> Prop) ch b z, Mem.unchanged_on P g g1 ->
    (Plt b (Mem.nextblock g) -> forall i, z <= i < z + size_chunk ch -> P b i) ->
    Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros P ch b z UP Hz. destruct (plt b (Mem.nextblock g)) as [V | V].
    - exact (Mem.load_unchanged_on_1 _ g g1 ch b z UP V (Hz V)).
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.

  Lemma Uk : u (Ptrofs.repr (k0 * OW.OSZ)) = k0 * OW.OSZ.
  Proof. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia. Qed.

  (* a block off the pool and the allow_n globals *)
  Lemma LX : forall b, b <> pool -> ~ rgb lp ObjFrame.allow_n b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b N1 N2 ch z. apply (g_ld _ ch b z U). intros V i _.
    unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. right. right. exact (conj N1 (conj V N2)).
  Qed.
  Lemma LXs : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    existsb (Pos.eqb id) ObjFrame.allow_n = false -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros id b Hs N1 N2. apply LX.
    - intros ->. apply N1. eapply Genv.genv_vars_inj; eassumption.
    - intros (x & Hx & Hs'). assert (E : x = id) by (eapply Genv.genv_vars_inj; eassumption). subst x.
      assert (E : existsb (Pos.eqb id) ObjFrame.allow_n = true) by (apply existsb_exists; exists id; split; [ exact Hx | apply Pos.eqb_refl ]).
      congruence.
  Qed.
  Lemma LX1 : forall id b, Genv.find_symbol G id = Some b -> clean id = true ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros id b Hs E. unfold clean in E. apply andb_prop in E as [E1 E2].
    apply negb_true_iff in E1. apply negb_true_iff in E2.
    apply (LXs id b Hs); [ | exact E2 ]. intros ->. rewrite Pos.eqb_refl in E1. discriminate E1.
  Qed.
  Lemma LXd : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof.
    intros b Hbd. assert (NS : forall id, Genv.find_symbol G id <> Some b).
    { intros id Hs. pose proof (Genv.genv_symb_range _ _ Hs) as R0. unfold Plt, Ple in R0, Hbd. lia. }
    apply LX; [ intros ->; exact (NS _ Hpool) | intros (id & _ & Hs); exact (NS _ Hs) ].
  Qed.
  Lemma aw_n : forall id, In id (OW.surf_gids ++ PK.ow_ids ++ map v_s vm_tab ++ OW.BH3 ++ [level_update._gMarioStates; OLP._gObjectPool]) ->
    existsb (Pos.eqb id) ObjFrame.allow_n = false.
  Proof. intros id Hin. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) aw_surf id Hin)). Qed.

  (* the pool: another slot's bytes, or slot k0's protected windows *)
  Lemma LK : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ win off (off + size_chunk ch)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof.
    intros ch k off A B C. apply (g_ld _ ch pool _ U). intros _ i Hi.
    unfold BhvStep.SFPn, ObjSelf.SFP. left. split; [ reflexivity | ].
    destruct (Z.eq_dec k k0) as [-> | Nk].
    - right. destruct C as [C | C]; [ contradiction | ].
      assert (R : exists r, In r ObjFrame.XBn /\ fst r <= off /\ off + size_chunk ch <= snd r).
      { unfold win in C. unfold ObjFrame.XBn.
        destruct C as [C | [C | [C | [C | [C | [C | [C | [C | [C | C]]]]]]]]];
          [ exists (4, 20) | exists (96, 108) | exists (118, 120) | exists (304, 308) | exists (460, 500)
          | exists (502, 504) | exists (524, 528) | exists (536, 540) | exists (604, 608) | exists (0, 2) ];
          (split; [ cbn [In]; tauto | exact C ]). }
      destruct R as (r & Hr & R1 & R2). exists r. split; [ exact Hr | ]. rewrite Uk. lia.
    - left. unfold ObjSelf.own. rewrite Uk. unfold ObjFrame.OSZ, OW.OSZ in *. nia.
  Qed.

  (* what slot k0 runs *)
  Lemma runs_st0 : forall s, OW.runs G pool g k0 s = true -> v_s st0 = s.
  Proof.
    intros s R. destruct HV as ((b & Hb & L) & _). unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, L in R.
    unfold OW.sym_is in R. destruct (Genv.find_symbol G s) as [b' |] eqn:Hs; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst b'. exact (Genv.genv_vars_inj _ _ _ Hb Hs).
  Qed.
  Lemma Rr0 : OW.runs G pool g k0 OW.REDS = false.
  Proof.
    destruct (OW.runs G pool g k0 OW.REDS) eqn:R; [ exfalso | reflexivity ].
    pose proof (proj2 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(unfold OW.tab_scripts; cbn [In]; tauto) HQ) (runs_st0 _ R)) as E.
    pose proof (proj1 BhvKeep.red_mario_sp) as K. rewrite <- E, Hgen in K. discriminate K.
  Qed.
  Lemma Rx0 : forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false.
  Proof.
    intros s Hs. destruct (OW.runs G pool g k0 s) eqn:R; [ exfalso | reflexivity ].
    pose proof (runs_st0 s R) as E. rewrite <- E in Hs.
    pose proof (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ) Hs) as Hs'.
    pose proof (proj1 (forallb_forall _ _) sp_sub (v_s st) Hs') as K. cbv beta in K. rewrite Hgen in K. discriminate K.
  Qed.
  Lemma Rs0 : forall s, In s OW.sink_ids -> OW.runs G pool g k0 s = false.
  Proof.
    intros s Hs. destruct (OW.runs G pool g k0 s) eqn:R; [ exfalso | reflexivity ].
    pose proof (runs_st0 s R) as E. rewrite <- E in Hs. exact (ObjFamily.Qfam_ns0 _ _ HQ Hs).
  Qed.
  Lemma Rk0 : forall s, In s key6 -> OW.runs G pool g k0 s = false.
  Proof. exact (R0 g G pool k0 Rr0 Rx0). Qed.
  Lemma coinf_st : OW.runs G pool g k0 OW.COINF = true -> v_s st = OW.COINF.
  Proof.
    intros R. pose proof (runs_st0 OW.COINF R) as E.
    exact (proj2 (ObjFamily.Qfam_id (v_s st0) st OW.COINF coinf_in HQ) E).
  Qed.
  Lemma sp_ne0 : forall k, OW.sp_vm G pool g k -> k <> k0.
  Proof. exact (sp_ne g G pool k0 Rx0). Qed.

  Lemma how1 : OW.obj_w G bm g1.
  Proof.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    refine (obj_w_gen g g1 G pool k0 LK Rr0 Rx0 Rs0 Hpool bm _ _ _ _ _ _ (fun la rs S R => proj1 (Hring la rs S R)) How).
    - intros id b Hin Hn Hs. apply (LXs id b Hs).
      + intros ->. vm_compute in Hn. discriminate Hn.
      + apply aw_n. apply in_or_app. right. apply in_or_app. left. exact Hin.
    - intros Cso Cls. apply (surf_obj_own G pool g g1); [ | exact LXd | | exact Cls | exact Cso ].
      + intros id b Hin Hs. apply (LXs id b Hs).
        * intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
          destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        * apply aw_n. apply in_or_app. left. exact Hin.
      + intros k j _ Hsp Hj. pose proof (sp_ne0 k Hsp) as Nk.
        assert (Hj' : 35 <= j <= 37)
          by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
        rewrite <- Z.add_assoc. apply LK; [ unfold RAW_OFF; lia | unfold RAW_OFF, OW.OSZ; cbn [size_chunk]; lia | left; exact Nk ].
    - intros mv. apply (OW.cls_surf_ext G pool g g1 mv).
      + intros id b Hin Hs. apply (LXs id b Hs).
        * intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
          destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        * apply aw_n. apply in_or_app. left. exact Hin.
      + intros P ? ? HPd _ _ ch z _. exact (LXd P HPd ch z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch z. exact (LX1 surface_load._gSurfacesAllocated b Hs cl_alloc ch z).
    - intros z _. exact (LX1 _ bm Hbm_sym cl_ms Mint32 z).
    - intros s b Hin Hs. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). apply (LXs s b Hs N2).
      apply aw_n. apply in_or_app. right. apply in_or_app. right. rewrite app_assoc. apply in_or_app. left. exact Hin.
  Qed.

  Lemma sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0.
  Proof.
    intros k Hk E.
    assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
    assert (U1 : u (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ).
    { apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite Eo, Uk in U1. unfold OW.OSZ in U1. lia.
  Qed.

  Theorem gsfr_pc : Pobjc g1.
  Proof.
    pose proof HP as ((_ & _ & HM) & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    destruct (Hring la rs S2 Hr) as (Hin & Hter).
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
    assert (Hpl : pool <> la) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool S2) as E; vm_compute in E; discriminate E).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { apply (BhvKeep.ring_rng g pool la rs km Hpl Hr). apply in_concat. exists (nth 0%nat rs []). split; [ | exact Hkm ].
      destruct rs; [ destruct Hkm | left; reflexivity ]. }
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
      intros ->. pose proof (Rk0 OW.MARIOS key6_m) as R.
      unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
      rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
    assert (LCS : NvTab.LC lp g SafeB).
    { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
      - exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HM).
      - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HM Hb L). }
    assert (Hty : exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
              /\ In (Int.unsigned t) wmotr_interact_types
              /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE).
    { destruct (Kd0 k0 Hin (fun E => Mne km Rkm Lg (eq_sym E))) as (t & Lt & It & _). exists t.
      split; [ rewrite LK; [ exact Lt | .. ]; unfold win, O_INTERACT_TYPE, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
      split; [ exact It | ].
      split; intros E; apply (sp_ne0 k0); try reflexivity;
        [ exact (proj1 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C) k0 t Hin Lt (or_introl E))
        | exact (proj1 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C) k0 t Hin Lt (or_intror E)) ]. }
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    destruct aw_ok as (W1 & W2 & W3).
    pose proof how1 as How1.
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rgb lp ObjFrame.allow_n b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & Na) V.
      unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. destruct (eq_block b pool) as [-> | Np].
      - left. split; [ reflexivity | ]. unfold ObjSelf.own, ObjSelf.obad. rewrite Uk. unfold ObjCreate.KP in HK.
        destruct HK as [HK | [HK | [HK | [HK | [HK | HK]]]]]; [ contradiction | left; lia | | right .. ].
        + left. unfold ObjFrame.OSZ, OW.OSZ in *. lia.
        + exists (4, 20). split; [ left; reflexivity | cbn [fst snd]; lia ].
        + exists (96, 108). split; [ right; left; reflexivity | cbn [fst snd]; lia ].
        + exists (0, 2). split; [ do 9 right; left; reflexivity | cbn [fst snd]; lia ].
      - right. right. exact (conj Np (conj V Na)). }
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
    assert (Av : ClearKeep.pflag = true -> forall a, In a OW.ANGV ->
              Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
    { intros Pf a Ha. destruct (Hter Pf) as (i & Hi & Hki).
      destruct (proj1 (proj2 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C)) i k0 Hi Hki) as [R | [R | R]].
      - rewrite (Rk0 OW.BOXS key6_b) in R. discriminate R.
      - rewrite (Rk0 OW.LIDS key6_l) in R. discriminate R.
      - pose proof (coinf_st R) as Ec.
        apply (g_ld _ Mint32 pool _ (Hav Ec)). intros _ z Hz. unfold BhvStep.AVP. split; [ reflexivity | ].
        unfold OW.ANGV in Ha. cbn [In size_chunk] in *. lia. }
    refine (SpawnPc.pobjc_core lp bm Hbm_sym bc oc0 SafeB Hbc_sym pool la fl bpg Hpool S2 S3 Hb ObjFrame.allow_n W1
              g g1 k0 HP NB (proj1 NV) U' CL R7' Hk0 Hty (fun Pf => or_intror (or_intror (Av Pf))) _ _ How1 _).
    - intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. intros L. exact (Mne k0 Hk0 L eq_refl).
    - intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & Sk & _).
      rewrite L in Lu. exact (sp_ne0 k Sk (sv_inj k Rk ltac:(congruence))).
    - eapply SpawnPc.lvl1; try eassumption.
      eapply SpawnPc.aud1; eassumption.
  Qed.

  (* what the ghost fact reads: the rings, every command cell, the time stop *)
  Lemma rings1 : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof.
    intros la Hl. apply (rings_d g g1 pool k0 LK). apply PK.ld32_eq.
    exact (LX1 _ la Hl cl_ola).
  Qed.
  Lemma cmd1 : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD).
  Proof.
    intros j. unfold OW.ld32. rewrite !CM.load_eq. apply LK; unfold win, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
  Lemma sfr1 : forall bm0, RenderKeep.phiw lp bm0 g -> StepFree.sfr G g g1.
  Proof.
    intros bm0 Hphi. apply (StepFree.sfr_ld lp bm0 g g1 Hphi). intros b z _ K. apply LX.
    - exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
    - intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
      assert (A : forallb (fun x => negb (existsb (Pos.eqb x) StepFree.sfr_ids)) ObjFrame.allow_n = true) by (vm_compute; reflexivity).
      exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)).
  Qed.
  Lemma tsa1 : OW.tsa G g1 = OW.tsa G g.
  Proof.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
    rewrite (LX1 _ b Hs cl_ts). reflexivity.
  Qed.
End GSFR.
