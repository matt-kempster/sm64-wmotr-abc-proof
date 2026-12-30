(* SinkSwap.v -- a slot whose height obj_w pins (ObjWorld.sink_ids) and a plain stand-in script, exchanged.                 *)
(* ObjVmSwap keeps obj_w when one slot's script cells change inside one family; the family excludes the five pinned scripts.  *)
(*   Qfam       neither script is one obj_w speaks of by name; both on the same side of list 12 and of PARENT_BIT_CLEAR       *)
(*   obj_w_vm_swap, relabel   ObjVmSwap's keeper and ObjExit's exit across such a change; the pins of the new script are asked *)
(*       (sink_at, flg_at at the slot).  To the stand-in they are empty, back they are the caller's tracked cells.            *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require object_list_processor debug behavior_script.
From SM64.Proofs Require Interp.CMem.
From SM64.Generated Require mario level_update surface_load area wmotr_level_data behavior_data.
From SM64.Proofs Require Import ActionValueFrame MWFReal SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FfWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFamily PollKeep.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.
Module PK := PollKeep.
Module CM := SM64.Proofs.Interp.CMem.
Module OF := ObjFamily.

From SM64.Proofs.WMotRRequiresA Require Import ObjVmSwap.

Module SF.
  Definition named : list ident := [OW.BOXS; OW.LIDS; OW.COINF; OW.POLES; OW.CANS; OW.TEXTS; OW.COINFS] ++ OW.tab_scripts.
  Definition plain (s : ident) : Prop := ~ In s OW.sp_scripts /\ ~ In s named.
  Definition Qfam (s0 : ident) (st : vst) : Prop := plain s0 /\ plain (v_s st) /\ In (v_s st) OW.live_bhvs
    /\ (In (v_s st) ObjCensus.live12 <-> In s0 ObjCensus.live12) /\ (In (v_s st) OW.pbc_ids <-> In s0 OW.pbc_ids).
  Lemma two : forall s0 st x, In x named -> Qfam s0 st -> (v_s st = x <-> s0 = x).
  Proof. intros s0 st x I ((_ & A) & (_ & B) & _). split; intros E; subst x; [ destruct (B I) | destruct (A I) ]. Qed.
  Ltac nm := unfold named, OW.tab_scripts; cbn [In app]; auto 20.
  Lemma Qfam_id : forall s0 st x, In x [OW.BOXS; OW.LIDS; OW.COINF] -> Qfam s0 st -> (v_s st = x <-> s0 = x).
  Proof. intros s0 st x I. apply two. cbn [In] in I. destruct I as [<- | [<- | [<- | []]]]; nm. Qed.
  Lemma Qfam_id2 : forall s0 st x, In x [OW.POLES; OW.CANS; OW.TEXTS] -> Qfam s0 st -> (v_s st = x <-> s0 = x).
  Proof. intros s0 st x I. apply two. cbn [In] in I. destruct I as [<- | [<- | [<- | []]]]; nm. Qed.
  Lemma Qfam_tab : forall s0 st x, In x OW.tab_scripts -> Qfam s0 st -> (v_s st = x <-> s0 = x).
  Proof. intros s0 st x I. apply two. unfold named. apply in_or_app. right. exact I. Qed.
  Lemma Qfam_cfs : forall s0 st, Qfam s0 st -> (v_s st = OW.COINFS <-> s0 = OW.COINFS).
  Proof. intros s0 st. apply two. nm. Qed.
  Lemma Qfam_sp : forall s0 st, Qfam s0 st -> (In (v_s st) OW.sp_scripts <-> In s0 OW.sp_scripts).
  Proof. intros s0 st ((A & _) & (B & _) & _). split; intros I; [ destruct (B I) | destruct (A I) ]. Qed.
  Lemma Qfam_live : forall s0 st, Qfam s0 st -> In (v_s st) OW.live_bhvs.
  Proof. intros s0 st (_ & _ & H & _). exact H. Qed.
  Lemma Qfam_live12 : forall s0 st, Qfam s0 st -> (In (v_s st) ObjCensus.live12 <-> In s0 ObjCensus.live12).
  Proof. intros s0 st (_ & _ & _ & H & _). exact H. Qed.
  Lemma Qfam_pbc : forall s0 st, Qfam s0 st -> (In (v_s st) OW.pbc_ids <-> In s0 OW.pbc_ids).
  Proof. intros s0 st (_ & _ & _ & _ & H). exact H. Qed.
  Lemma Qfam_mario : forall s0 st, Qfam s0 st -> s0 = OF.MARIO -> v_s st = OF.MARIO.
  Proof. intros s0 st H E. apply (Qfam_tab s0 st OW.MARIOS ltac:(right; right; left; reflexivity) H). exact E. Qed.
End SF.

Section VS.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z).

  (* the pool unchanged where PollKeep.SKc says, except at slot k0's VM
     cells *)
  Hypothesis Kv : forall ch k off, (96 <= off \/ (4 <= off /\ off + size_chunk ch <= 16) \/ (0 <= off /\ off + size_chunk ch <= 2)) ->
    off + size_chunk ch <= OW.OSZ -> (off + size_chunk ch <= 532 \/ 536 <= off) ->
    OW.ccl off (off + size_chunk ch) -> (k <> k0 \/ vmc off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).

  (* slot k0's VM: st0 before, st' after, one family *)
  Variables (st0 st' : vst).
  Hypothesis H1' : exists s, s = st' /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
  Hypothesis V0 : OW.vm_at ge pool m k0 st0.
  Hypothesis V1 : OW.vm_at ge pool m' k0 st'.
  Hypothesis HQ : SF.Qfam (v_s st0) st'.
  Hypothesis Hsk : OW.sink_at ge pool m' k0.
  Hypothesis Hfl0 : OW.flg_at ge pool m' k0.

  (* slot k0's oPosY: kept (the exit), or (CannonKeep) moved with k0's
     kind re-made: not a pole, its cannon pins at m' *)
  Hypothesis Hy0 : (forall ch, Mem.load ch m' pool (k0 * OW.OSZ + O_POSY) = Mem.load ch m pool (k0 * OW.OSZ + O_POSY))
    \/ (OW.kind_ok pool m' k0 /\ OW.runs ge pool m k0 OW.POLES = false
        /\ (forall t, Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
              OW.runs ge pool m k0 OW.CANS = true -> Int.unsigned t <> INTERACT_CANNON_BASE ->
              cannon_xz_ok m' pool (k0 * OW.OSZ))).

  Lemma H1 : In st' vm_tab.
  Proof. destruct H1' as (s & <- & H). exact H. Qed.

  Ltac sv := unfold vmc, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.ccl, FieldWin.ucl_h, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in *; cbn [size_chunk];
    first [ lia | right; lia | left; assumption ].

  Lemma ld32_v : forall k off, 96 <= off -> off + 4 <= OW.OSZ -> (off + 4 <= 532 \/ 536 <= off) ->
    OW.ccl off (off + 4) -> (k <> k0 \/ vmc off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof.
    intros k off A B C D E. unfold OW.ld32. rewrite !CM.load_eq.
    apply Kv; [ left; exact A | exact B | exact C | exact D | exact E ].
  Qed.

  (* ---- the list walks (header links 96, 100) ---- *)
  Lemma ring_from_v : forall hb, (forall z, OW.ld32 m' hb z = OW.ld32 m hb z) ->
    forall n ho prev cur, OW.ring_from m' pool hb ho prev cur n = OW.ring_from m pool hb ho prev cur n.
  Proof.
    intros hb Kh n. induction n as [| n IH]; intros ho prev cur; cbn [OW.ring_from]; [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho); [ rewrite Kh; reflexivity | ].
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite !ld32_v by sv.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    destruct (OW.veqb v prev); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma rings_v : forall la, (forall z, OW.ld32 m' la z = OW.ld32 m la z) ->
    OW.rings m' pool la = OW.rings m pool la.
  Proof.
    intros la Kl. unfold OW.rings.
    assert (E : map (OW.ring_i m' pool la) (seq 0 OW.NLIST) = map (OW.ring_i m pool la) (seq 0 OW.NLIST)).
    { apply map_ext. intros i. unfold OW.ring_i. rewrite Kl.
      destruct (OW.ld32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT)); [ | reflexivity ].
      apply ring_from_v; assumption. }
    rewrite E. reflexivity.
  Qed.

  Lemma free_from_v : forall n cur, OW.free_from m' pool cur n = OW.free_from m pool cur n.
  Proof.
    intros n. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
    destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite ld32_v by sv.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  (* ---- the clauses that read no VM cell ---- *)
  Lemma is_bhv_v : forall k id, OW.is_bhv ge pool m k id -> OW.is_bhv ge pool m' k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kv by sv. exact (conj Hs L). Qed.

  Lemma is_bhv_v' : forall k id, OW.is_bhv ge pool m' k id -> OW.is_bhv ge pool m k id.
  Proof. intros k id (b & Hs & L). exists b. rewrite Kv in L by sv. exact (conj Hs L). Qed.

  Lemma is_bhv_b_v : forall id k, OW.is_bhv_b ge pool m' id k = OW.is_bhv_b ge pool m id k.
  Proof. intros id k. unfold OW.is_bhv_b. rewrite ld32_v by sv. reflexivity. Qed.

  Lemma act_v : forall k, OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof.
    intros k H bh t Hin Hb. destruct (H bh t Hin (is_bhv_v' k bh Hb)) as (a & La & R).
    exists a. rewrite Kv by sv. exact (conj La R).
  Qed.

  Lemma red_v : forall k, OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k (N & R). split.
    - intros Hb. exact (N (is_bhv_v' k _ Hb)).
    - intros Hb. destruct (R (is_bhv_v' k _ Hb)) as (c & Lc & Rc). exists c. rewrite Kv by sv. exact (conj Lc Rc).
  Qed.

  Lemma kind_k0 : OW.kind_ok pool m k0 -> OW.kind_ok pool m' k0.
  Proof.
    intros Kk. destruct Hy0 as [E | (K & _)]; [ | exact K ].
    destruct Kk as (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
    exists t.
    split; [ rewrite Kv by sv; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
    - intros Et. destruct (Hp Et) as (base & top & Hb & L1 & L2 & L3).
      exists base, top. rewrite (E Mfloat32). rewrite !Kv by sv. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros Et. destruct (Hc Et) as (y & Hy & L). exists y. rewrite (E Mfloat32). exact (conj Hy L).
    - intros Et. destruct (Hpx Et) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite (E Mfloat32). rewrite !Kv by sv. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros Et. destruct (Hcx Et) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite (E Mfloat32). rewrite !Kv by sv. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.

  Lemma kind_v : forall k, OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k Kk. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (kind_k0 Kk) | ].
    destruct Kk as (t & Lt & Hin & Hp & Hc & Hpx & Hcx).
    exists t.
    split; [ rewrite Kv by sv; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
    - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
      exists base, top. rewrite !Kv by sv. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite Kv by sv. exact (conj Hy L).
    - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite !Kv by sv. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite !Kv by sv. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.

  (* ---- the VM clauses at a slot other than k0 ---- *)
  Section NE.
    Variable k : Z.
    Hypothesis Hne : k <> k0.

    Lemma vm_at_ne : forall st, In st vm_tab -> OW.vm_at ge pool m k st -> OW.vm_at ge pool m' k st.
    Proof.
      intros st Hin ((b & Hs & L1) & L2 & F).
      pose proof (PK.vm_depth st Hin) as Dp.
      split; [ exists b; rewrite Kv by sv; exact (conj Hs L1) | split ].
      - rewrite Kv by sv. exact L2.
      - intros n f Hn. pose proof (F n f Hn) as Fn.
        assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
        unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
        rewrite Kv by sv. exact Fn.
    Qed.

    Lemma script_ne : OW.script_ok ge pool m k -> OW.script_ok ge pool m' k.
    Proof.
      intros (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kv by sv. exact (conj Hin (conj Hs L)).
    Qed.

    Lemma script12_ne : OW.script12_ok ge pool m k -> OW.script12_ok ge pool m' k.
    Proof.
      intros (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kv by sv. exact (conj Hin (conj Hs L)).
    Qed.

    Lemma runs_ne : forall id, OW.runs ge pool m' k id = OW.runs ge pool m k id.
    Proof. intros id. unfold OW.runs. rewrite ld32_v by sv. reflexivity. Qed.
  End NE.

  (* ---- slot k0: re-made from st' and its class ---- *)
  Lemma cmd_k0 : forall b o id, Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o) ->
    Genv.find_symbol ge id = Some b -> id = v_s st0.
  Proof. intros b o id L Hs. exact (vm_at_cmd ge pool m k0 st0 b o id V0 L Hs). Qed.

  Lemma runs_k0 : forall id, In id [OW.BOXS; OW.LIDS; OW.COINF] ->
    OW.runs ge pool m' k0 id = OW.runs ge pool m k0 id.
  Proof.
    intros id Hid. rewrite (runs_vm_at ge pool m' k0 st' id V1), (runs_vm_at ge pool m k0 st0 id V0).
    pose proof (SF.Qfam_id (v_s st0) st' id Hid HQ) as E.
    destruct (Pos.eqb_spec id (v_s st')) as [E1 | N1]; destruct (Pos.eqb_spec id (v_s st0)) as [E2 | N2];
      try reflexivity.
    - exfalso. apply N2. symmetry. apply E. symmetry. exact E1.
    - exfalso. apply N1. symmetry. apply E. symmetry. exact E2.
  Qed.

  (* 2026-11-09: the pole / cannon-base identity is a class bit too *)
  Lemma runs_k0' : forall id, In id [OW.POLES; OW.CANS; OW.TEXTS] ->
    OW.runs ge pool m' k0 id = OW.runs ge pool m k0 id.
  Proof.
    intros id Hid. rewrite (runs_vm_at ge pool m' k0 st' id V1), (runs_vm_at ge pool m k0 st0 id V0).
    pose proof (SF.Qfam_id2 (v_s st0) st' id Hid HQ) as E.
    destruct (Pos.eqb_spec id (v_s st')) as [E1 | N1]; destruct (Pos.eqb_spec id (v_s st0)) as [E2 | N2];
      try reflexivity.
    - exfalso. apply N2. symmetry. apply E. symmetry. exact E1.
    - exfalso. apply N1. symmetry. apply E. symmetry. exact E2.
  Qed.

  (* 2026-11-13: the slot table (OW.tab_at): its scripts are class bits,
     its cells are off the VM cells, oPosY and the home *)
  Lemma runs_k0t : forall id, In id OW.tab_scripts ->
    OW.runs ge pool m' k0 id = OW.runs ge pool m k0 id.
  Proof.
    intros id Hid. rewrite (runs_vm_at ge pool m' k0 st' id V1), (runs_vm_at ge pool m k0 st0 id V0).
    pose proof (SF.Qfam_tab (v_s st0) st' id Hid HQ) as E.
    destruct (Pos.eqb_spec id (v_s st')) as [E1 | N1]; destruct (Pos.eqb_spec id (v_s st0)) as [E2 | N2];
      try reflexivity.
    - exfalso. apply N2. symmetry. apply E. symmetry. exact E1.
    - exfalso. apply N1. symmetry. apply E. symmetry. exact E2.
  Qed.

  (* 2026-11-25: the lid row (OW.lid_at) reads k0's position and home,
     by its command offset: the caller's (HLt), as the trajectory's *)
  (* 2026-11-29 (C2): row 4 (bhvMario's oPosY) reads k0's oPosY, which a
     cannon base's ADD_FLOAT moves; the caller keeps it at a bhvMario k0 (HMy) *)
  Lemma tab_v : (OW.lid_at ge pool m k0 -> OW.lid_at ge pool m' k0) ->
    (OW.runs ge pool m k0 OW.MARIOS = true ->
       Mem.load Mfloat32 m' pool (k0 * OW.OSZ + O_POSY) = Mem.load Mfloat32 m pool (k0 * OW.OSZ + O_POSY)) ->
    forall k, OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros HLt HMy k. apply (OW.tab_at_scr_my ge pool m m' k).
    - intros id Hid. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (runs_k0t id Hid) | exact (runs_ne k Ne id) ].
    - intros c Hc Nc. unfold OW.tab_cells in Hc. cbn [In] in Hc.
      destruct (Z.eq_dec k k0) as [-> | Ne].
      + (* C9: the hitbox cells after oPosY are off vmc: Kv keeps them *)
        repeat (destruct Hc as [<- | Hc];
                [ first [ exfalso; exact (Nc eq_refl) | cbn [fst snd]; apply Kv; sv ] | ]); destruct Hc.
      + repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd]; apply Kv; sv | ]); destruct Hc.
    - destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact HMy | ].
      intros _. apply Kv; sv.
    - destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact HLt | ].
      apply (OW.lid_at_eq ge pool m m' k); [ exact (ld32_v k OW.O_CMD ltac:(sv) ltac:(sv) ltac:(sv) ltac:(sv) (or_introl Ne)) | ].
      intros c Hc. unfold OW.lid_cells in Hc. cbn [In] in Hc.
      repeat (destruct Hc as [<- | Hc]; [ cbn [fst snd]; apply Kv; sv | ]); destruct Hc.
  Qed.

  (* 2026-11-09: the cannon pin D at k0 -- a cannon that is reached past
     its home-to-lid prologue (index >= 7) is pinned by its offset *)
  Lemma can_k0 : (v_s st' = OW.CANS -> (7 <= v_i st' /\ v_i st' < 1000)%nat) ->
    OW.can_pin ge pool m' k0.
  Proof.
    intros HC b o Hb L. unfold OW.ld32 in L. rewrite CM.load_eq in L.
    pose proof (vm_at_cmd ge pool m' k0 st' b o OW.CANS V1 L Hb) as E.
    destruct (HC (eq_sym E)) as (Lo & Hi). right.
    pose proof V1 as ((b1 & _ & L1) & _). rewrite L1 in L. injection L as _ <-.
    rewrite Ptrofs.unsigned_repr; [ assert (A28 : 28 <= 4 * Z.of_nat (v_i st')) by lia; exact A28 | change Ptrofs.max_unsigned with 4294967295;
      assert (A32 : 0 <= 4 * Z.of_nat (v_i st') <= 4294967295) by lia; exact A32 ].
  Qed.

  Lemma sp_k0 : OW.sp_vm ge pool m k0 -> OW.sp_vm ge pool m' k0.
  Proof.
    intros (st & Hin & Hsp & V). exists st'. split; [ exact H1 | split; [ | exact V1 ] ].
    rewrite (vm_at_same ge pool m k0 st st0 V V0) in Hsp.
    exact (proj2 (SF.Qfam_sp (v_s st0) st' HQ) Hsp).
  Qed.

  Lemma script_k0 : OW.script_ok ge pool m' k0.
  Proof.
    pose proof V1 as ((b & Hs & L) & _).
    exists (v_s st'), b, (Ptrofs.repr (4 * Z.of_nat (v_i st'))).
    exact (conj (SF.Qfam_live _ _ HQ) (conj Hs L)).
  Qed.

  Lemma script12_k0 : OW.script12_ok ge pool m k0 -> OW.script12_ok ge pool m' k0.
  Proof.
    intros (id & b & o & Hin & Hs & L). rewrite (cmd_k0 b o id L Hs) in Hin.
    pose proof V1 as ((b' & Hs' & L') & _).
    exists (v_s st'), b', (Ptrofs.repr (4 * Z.of_nat (v_i st'))).
    exact (conj (proj2 (SF.Qfam_live12 (v_s st0) st' HQ) Hin) (conj Hs' L')).
  Qed.

  Lemma vm_k0 : OW.vm_ok ge pool m' k0.
  Proof. apply (proj2 (OW.vm_ok_at ge pool m' k0)). exists st'. exact (conj H1 V1). Qed.

  (* Mario's slot: st' runs bhvMario, its frames are counts or bhvMario
     addresses *)
  Lemma mario_k0 : forall b, v_s st0 = OF.MARIO -> Genv.find_symbol ge behavior_data._bhvMario = Some b ->
    (exists o, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o))
    /\ (forall d n, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_SIDX) = Some (Vint d) ->
          0 <= n < Z.min (Int.unsigned d) 8 ->
          (exists o, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_STK + 4 * n) = Some (Vptr b o))
          \/ (exists c, Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_STK + 4 * n) = Some (Vint c))).
  Proof.
    intros b E0 Sb. pose proof (SF.Qfam_mario _ _ HQ E0) as E1.
    pose proof V1 as ((b1 & Hs1 & L1) & L2 & F).
    rewrite E1 in Hs1. unfold OF.MARIO in Hs1. rewrite Sb in Hs1. injection Hs1 as <-.
    split; [ eexists; exact L1 | ].
    intros d n Ld Hn. rewrite L2 in Ld. injection Ld as <-.
    pose proof (PK.vm_depth st' H1) as Dp.
    set (len := List.length (v_k st')) in *.
    rewrite Int.unsigned_repr in Hn by (unfold Int.max_unsigned; cbn; lia).
    set (n' := Z.to_nat (Z.of_nat len - 1 - n)).
    assert (Hlt : (n' < len)%nat) by (unfold n'; lia).
    destruct (nth_error (v_k st') n') as [f |] eqn:Hf;
      [ | apply nth_error_None in Hf; unfold len in Hlt; lia ].
    pose proof (F n' f Hf) as Fn. unfold OW.stk_cell in Fn. fold len in Fn.
    replace (k0 * OW.OSZ + OW.O_STK + 4 * (Z.of_nat len - 1 - Z.of_nat n'))
      with (k0 * OW.OSZ + OW.O_STK + 4 * n) in Fn by (unfold n'; lia).
    destruct (OF.mario_frames st' f H1 E1 (nth_error_In _ _ Hf)) as [-> | (i & ->)].
    - right. exact Fn.
    - left. destruct Fn as (b2 & Hs2 & L). unfold OF.MARIO in Hs2. rewrite Sb in Hs2. injection Hs2 as <-.
      eexists. exact L.
  Qed.

  (* ---- the combined slot facts, every slot ---- *)
  Lemma sp_all : forall k, OW.sp_vm ge pool m k -> OW.sp_vm ge pool m' k.
  Proof.
    intros k Hs. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (sp_k0 Hs) | ].
    destruct Hs as (st & Hin & Hsp & V). exists st. exact (conj Hin (conj Hsp (vm_at_ne k Ne st Hin V))).
  Qed.

  Lemma runs_pc : forall k id, In id [OW.POLES; OW.CANS] -> OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof.
    intros k id Hid. destruct (Z.eq_dec k k0) as [-> | Ne]; [ apply runs_k0' | exact (runs_ne k Ne id) ].
    destruct Hid as [<- | [<- | []]]; [ left | right; left ]; reflexivity.
  Qed.

  (* 2026-12-28: ObjWorld.fix_ok's scripts *)
  Lemma runs_fix : forall k id, In id OW.fix_ids -> k <> k0 \/ ~ In id OW.sink_ids -> OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof.
    intros k id Hid Dj. destruct (Z.eq_dec k k0) as [-> | Ne]; [ | exact (runs_ne k Ne id) ].
    unfold OW.fix_ids in Hid. cbn [In] in Hid. destruct Hid as [<- | [<- | [<- | [<- | [<- | [<- | Hs]]]]]].
    - apply runs_k0. left. reflexivity.
    - apply runs_k0. right. left. reflexivity.
    - apply runs_k0t. unfold OW.tab_scripts. left. reflexivity.
    - rewrite (runs_vm_at ge pool m' k0 st' OW.COINFS V1), (runs_vm_at ge pool m k0 st0 OW.COINFS V0).
      pose proof (SF.Qfam_cfs (v_s st0) st' HQ) as E.
      destruct (Pos.eqb_spec OW.COINFS (v_s st')) as [E1 | N1]; destruct (Pos.eqb_spec OW.COINFS (v_s st0)) as [E2 | N2];
        try reflexivity.
      + exfalso. apply N2. symmetry. apply E. symmetry. exact E1.
      + exfalso. apply N1. symmetry. apply E. symmetry. exact E2.
    - apply runs_k0t. unfold OW.tab_scripts. right. right. right. left. reflexivity.
    - apply runs_k0'. right. left. reflexivity.
    - apply (in_app_or OW.sink_ids [OW.MARIOS]) in Hs as [Hs | [<- | []]];
        [ | apply runs_k0t; unfold OW.tab_scripts; right; right; left; reflexivity ].
      destruct Dj as [Dj | Dj]; [ destruct (Dj eq_refl) | destruct (Dj Hs) ].
  Qed.

  Lemma runs_all : forall k id, In id [OW.BOXS; OW.LIDS; OW.COINF] ->
    OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof.
    intros k id Hid. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (runs_k0 id Hid) | exact (runs_ne k Ne id) ].
  Qed.

  Lemma runs_b : forall k, OW.runs ge pool m' k OW.BOXS = OW.runs ge pool m k OW.BOXS.
  Proof. intros k. exact (runs_all k OW.BOXS (or_introl eq_refl)). Qed.
  Lemma runs_l : forall k, OW.runs ge pool m' k OW.LIDS = OW.runs ge pool m k OW.LIDS.
  Proof. intros k. exact (runs_all k OW.LIDS (or_intror (or_introl eq_refl))). Qed.
  Lemma runs_c : forall k, OW.runs ge pool m' k OW.COINF = OW.runs ge pool m k OW.COINF.
  Proof. intros k. exact (runs_all k OW.COINF (or_intror (or_intror (or_introl eq_refl)))). Qed.

  Lemma sdyn_all : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof.
    intros k. unfold OW.sdyn. rewrite runs_b, runs_l. reflexivity.
  Qed.

  (* k0's cursor moves: past LOAD_COLLISION_DATA its mesh is the caller's
     (CtrLoop's run of the script) *)
  Lemma coll_set_all : OW.coll_set ge pool m' k0 -> forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros H0' k. destruct (Z.eq_dec k k0) as [-> | Ne]; [ intros _; exact H0' | ].
    apply (OW.coll_set_ext ge pool m m' k); apply Kv; sv.
  Qed.

  Lemma script_all : forall k, OW.script_ok ge pool m k -> OW.script_ok ge pool m' k.
  Proof.
    intros k Hs. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact script_k0 | exact (script_ne k Ne Hs) ].
  Qed.

  Lemma script12_all : forall k, OW.script12_ok ge pool m k -> OW.script12_ok ge pool m' k.
  Proof.
    intros k Hs. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (script12_k0 Hs) | exact (script12_ne k Ne Hs) ].
  Qed.

  Lemma vm_all : forall k, OW.vm_ok ge pool m k -> OW.vm_ok ge pool m' k.
  Proof.
    intros k Hv. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact vm_k0 | ].
    destruct (proj1 (OW.vm_ok_at ge pool m k) Hv) as (st & Hin & V).
    apply (proj2 (OW.vm_ok_at ge pool m' k)). exists st. exact (conj Hin (vm_at_ne k Ne st Hin V)).
  Qed.

  Lemma nsk_f : forall id, id = OW.BOXS \/ id = OW.LIDS \/ id = OW.HSTARS \/ id = OW.COINFS \/ id = OW.REDS \/ id = OW.CANS \/ id = OW.MARIOS ->
    In id OW.fix_ids /\ ~ In id OW.sink_ids.
  Proof.
    intros id H. split.
    - unfold OW.fix_ids. cbn [In]. destruct H as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; auto 20.
    - apply ObjFamily.nsink_b. destruct H as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; vm_compute; reflexivity.
  Qed.
  Lemma runs_p : forall k id, id = OW.BOXS \/ id = OW.LIDS \/ id = OW.HSTARS \/ id = OW.COINFS \/ id = OW.REDS \/ id = OW.CANS \/ id = OW.MARIOS ->
    OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id H. destruct (nsk_f id H) as (A & B). exact (runs_fix k id A (or_intror B)). Qed.
  Lemma fix_swap : forall rs,
    (forall k, OW.runs ge pool m k OW.REDS = true ->
       Mem.load Mfloat32 m' pool (k * OW.OSZ + OW.O_SCALEY) = Mem.load Mfloat32 m pool (k * OW.OSZ + OW.O_SCALEY)) ->
    OW.fix_ok ge pool m rs -> OW.fix_ok ge pool m' rs.
  Proof.
    intros rs KRs (F & SP).
    assert (RH : forall j, OW.runs ge pool m' j OW.HSTARS = true -> OW.runs ge pool m j OW.HSTARS = true) by (intros j E; rewrite runs_p in E by auto 8; exact E).
    assert (RM : forall j, OW.runs ge pool m' j OW.MARIOS = true -> OW.runs ge pool m j OW.MARIOS = true) by (intros j E; rewrite runs_p in E by auto 8; exact E).
    assert (KP : forall k, Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT)) by (intros k; apply Kv; sv).
    split; [ intros k Hk | apply (OW.star_par_ext ge pool m m' rs rs RH RM); [ intros j Hj _; exact Hj | | intros j Hj _; exact Hj | exact SP ];
      intros k Hk Rk; rewrite runs_p in Rk by auto 8; exact (conj Hk (conj Rk (KP k))) ].
    destruct (F k Hk) as (F1 & F2 & F3 & F4 & F5). unfold OW.fix_at.
    rewrite (runs_p k OW.BOXS), (runs_p k OW.LIDS), (runs_p k OW.COINFS), (runs_p k OW.REDS) by auto 8.
    split; [ | split; [ | split; [ | split ] ] ].
    - intros H a Ha. rewrite <- (F1 H a Ha). rewrite <- !Z.add_assoc. apply Kv; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sv.
    - intros s Es H. assert (Es' : OW.runs ge pool m' k s = OW.runs ge pool m k s) by (apply runs_p; destruct Es as [-> | [-> | ->]]; auto 8).
      rewrite Es' in H. destruct (F2 s Es H) as (b & Hs & L). exists b. split; [ exact Hs | ]. rewrite <- L. apply Kv; sv.
    - intros H j Hj L. rewrite KP in L. destruct (F3 H j Hj L) as (E & Em). rewrite !runs_p by auto 8. exact (conj E Em).
    - intros H. rewrite (KRs k H). exact (F4 H).
    - destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact Hsk | ].
      apply (OW.sink_at_ext ge pool m m' k); [ intros s Hs; exact (runs_ne k Ne s) | intros s Hs R; split; [ | split; [ | split; [ | split ] ] ]; apply Kv; sv | exact F5 ].
  Qed.

  (* ---- THE KEEPER ---- *)
  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  Theorem obj_w_vm_swap : forall bm,
    (v_s st' = OW.CANS -> (7 <= v_i st' /\ v_i st' < 1000)%nat) ->
    (OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0) ->
    (OW.lid_at ge pool m k0 -> OW.lid_at ge pool m' k0) ->
    (* 2026-12-26: k0's collisionData at its new cursor (ObjWorld.coll_set) *)
    OW.coll_set ge pool m' k0 ->
    (* 2026-11-29 (C3): and at a bhvRedCoin k0 (ow_coin2 reads its oPosY) *)
    (* C6: and at a bhvHiddenRedCoinStar k0 (ow_coin2's hsl_ok reads its position) *)
    (* 2026-12-28: and at a pole (nc2) *)
    (OW.runs ge pool m k0 OW.MARIOS = true \/ OW.runs ge pool m k0 OW.REDS = true
       \/ OW.runs ge pool m k0 OW.HSTARS = true \/ OW.runs ge pool m k0 OW.POLES = true ->
       Mem.load Mfloat32 m' pool (k0 * OW.OSZ + O_POSY) = Mem.load Mfloat32 m pool (k0 * OW.OSZ + O_POSY)) ->
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    PK.surf_keep m m' ge ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map v_s vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall rs, OW.ncoll_ok pool m rs -> OW.ncoll_ok pool m' rs) ->
    (forall gmo, Genv.find_symbol ge object_list_processor._gMarioObject = Some gmo ->
       OW.mcoll_ok pool gmo m -> OW.mcoll_ok pool gmo m') ->
    (* 2026-12-24 (MC2): an entry of Mario's collided list is old, or not coin #2 *)
    (forall gmo, Genv.find_symbol ge object_list_processor._gMarioObject = Some gmo -> OW.lst_keep ge pool gmo m m') ->
    (* FLG (2026-12-25): oFlags is a script-written field, off Kv *)
    (forall k, Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_OFLAGS) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_OFLAGS)) ->
    (* FIX (2026-12-28): the scale is below Kv's 96 *)
    (forall k, OW.runs ge pool m k OW.REDS = true ->
       Mem.load Mfloat32 m' pool (k * OW.OSZ + OW.O_SCALEY) = Mem.load Mfloat32 m pool (k * OW.OSZ + OW.O_SCALEY)) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm HCn HCt HLt HCo HMy K KS KC Kbm KSc KNC KMC KLS KFl KRs
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    assert (Kl := K object_list_processor._gObjectListArray la ltac:(iow) ltac:(vm_compute; reflexivity) S2).
    assert (Kf := K object_list_processor._gFreeObjectList fl ltac:(iow) ltac:(vm_compute; reflexivity) S3).
    assert (Kg := K object_list_processor._gObjectLists gol ltac:(iow) ltac:(vm_compute; reflexivity) S4).
    assert (Km := K object_list_processor._gMarioObject gmo ltac:(iow) ltac:(vm_compute; reflexivity) S5).
    assert (Ks := K debug._sDebugPage sdp ltac:(iow) ltac:(vm_compute; reflexivity) S6).
    assert (Kd := K debug._gDebugInfo gdi ltac:(iow) ltac:(vm_compute; reflexivity) S7).
    exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
    refine (conj Hpool (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 _))))))).
    destruct C as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
    assert (HMy1 := fun R => HMy (or_introl R)).
    assert (KG : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
               forall b, Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
      by (intros id Hin Hn b Hs; exact (K id b Hin Hn Hs)).
    constructor.
    - rewrite Kg. exact Cg.
    - rewrite (rings_v la (PK.ld32_eq m m' la Kl)). exact Cr.
    - unfold OW.free_list in *. rewrite (PK.ld32_eq m m' fl Kf).
      destruct (OW.ld32 m fl OW.O_NEXT); [ | discriminate Cf ].
      rewrite free_from_v. exact Cf.
    - exact Cp.
    - intros k Hk. rewrite Kv by sv. exact (Cfo k Hk).
    - destruct Cm as (k & Hk & Lg & Lb & Kd').
      exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split ] ].
      + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
      + intros j Hj Ne. exact (kind_v j (Kd' j Hj Ne)).
    - intros k Hk. exact (script_all k (Cs k Hk)).
    - intros k Hk. exact (act_v k (Ca k Hk)).
    - intros k Hk. exact (red_v k (Crd k Hk)).
    - destruct Cdb as (Cd1 & Cd2). split; [ rewrite Ks; exact Cd1 | ].
      apply (OW.dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb.
      exact (K debug._gDebugInfoFlags b PK.dflags_in_ow ltac:(vm_compute; reflexivity) Sb _ _).
    - intros z Hz. assert (Hz' := in4_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')). exact (Cst z Hz).
    - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j Hj. rewrite (K object_list_processor._sObjectListUpdateOrder b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j Hj).
    - intros k Hk. exact (script12_all k (Cd12 k Hk)).
    - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j id Hj. rewrite (K behavior_script._BehaviorCmdTable b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j id Hj).
    - intros k Hk. exact (vm_all k (Cvm k Hk)).
    - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
      assert (Kc : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 forall ch v, OW.gcell ge id ch v m -> OW.gcell ge id ch v m')
        by (intros id Hin Hn ch v; apply (PK.gcell_K m m'); exact (KG id Hin Hn)).
      split; [ | split; [ | split; [ | split ] ] ];
        (apply Kc; [ iow | vm_compute; reflexivity | assumption ]).
    - exact (proj1 (KS pool Hpool) Cso).
    - destruct Cco as (C1 & C2).
      assert (Ef : forall id, filter (OW.is_bhv_b ge pool m' id) (concat rs) = filter (OW.is_bhv_b ge pool m id) (concat rs))
        by (intros id; apply filter_ext; intros k; exact (is_bhv_b_v id k)).
      split; [ rewrite Ef; exact C1 | rewrite Ef; exact C2 ].
    - exact (KC Cctr).
    - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
      assert (Kme : forall id l, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
      { intros id l Hin Hn (b & Hs & L). exists b. split; [ exact Hs | ].
        intros j x Hj. rewrite (KG id Hin Hn b Hs). exact (L j x Hj). }
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros i k Hk. rewrite sdyn_all. exact (T1 i k Hk).
      + intros i k Hi Hk.
        rewrite runs_b, runs_l, runs_c.
        exact (T2 i k Hi Hk).
      + rewrite (map_ext _ _ sdyn_all). exact T3.
      + intros k Hk. exact (coll_set_all HCo k (T4 k Hk)).
      + apply Kme; [ iow | vm_compute; reflexivity | exact T5 ].
      + apply Kme; [ iow | vm_compute; reflexivity | exact T6 ].
    - exact (OW.scr_ok_ext ge m m' (fun s b H => KSc s b (in_or_app _ _ _ (or_introl H))) Cscr).
    - (* Mario's flags, command and stack *)
      intros k Hk Lg. rewrite Km in Lg.
      destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
      split; [ exists f; rewrite Kv by sv; exact (conj Lf Ef) | exists b; split; [ exact Sb | ] ].
      destruct (Z.eq_dec k k0) as [-> | Ne].
      + exact (mario_k0 b (eq_sym (cmd_k0 b o _ Lc Sb)) Sb).
      + split; [ exists o; rewrite Kv by sv; exact Lc | ].
        intros d n Ld Hn. rewrite Kv in Ld by sv.
        pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *.
        rewrite !Kv by sv. exact Hs.
    - (* respawn targets *)
      intros j Hj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t.
      split; [ rewrite Kv by sv; exact Lt | split ].
      + intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o.
        split; [ rewrite Kv by sv; exact Lr | ].
        destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ | exact Hin ] ].
        apply (PK.gcell_K m m'); [ | exact Hg ].
        apply (KG surface_load._sSurfaceNodePool); [ iow | vm_compute; reflexivity ].
      + intros Et. destruct (R2 Et) as (b & o & Lr & Hor). exists b, o.
        rewrite Kv by sv. exact (conj Lr Hor).
    - (* the graph links *)
      intros bpg Hbpg. destruct (Cgfx bpg Hbpg) as (G1 & G2).
      assert (Kb := KG area._gObjParentGraphNode ltac:(iow) ltac:(vm_compute; reflexivity) bpg Hbpg).
      split.
      + intros k Hk. destruct (G1 k Hk) as (P1 & P2 & P3).
        unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT in *. rewrite !Kv by sv. exact (conj P1 (conj P2 P3)).
      + rewrite !Kb. exact G2.
    - (* Mario's three surface cells *)
      intros z v Hz L. assert (Hz' : In z [120; 124; 128; 132; 96; 100; 104; 12])
        by exact (msurf_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')) in L.
      destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
      exists b, o. split; [ exact E | ]. intros P so (s & Ss & Ls). apply (Hs P so). exists s. split; [ exact Ss | ].
      rewrite <- Ls. symmetry.
      apply (KG surface_load._sSurfacePool); [ iow | vm_compute; reflexivity | exact Ss ].
    - (* the parents: slot word 104; a PARENT_BIT_CLEAR slot at k0 by its class *)
      destruct Cpar as (P1 & P2). split.
      + intros k Hk. rewrite Kv by sv. exact (P1 k Hk).
      + intros k id Hk Hid Hr. rewrite Kv by sv.
        destruct (Z.eq_dec k k0) as [-> | Ne].
        * rewrite (runs_vm_at ge pool m' k0 st' id V1) in Hr. apply Pos.eqb_eq in Hr. subst id.
          apply (P2 k0 (v_s st0) Hk (proj1 (SF.Qfam_pbc (v_s st0) st' HQ) Hid)).
          rewrite (runs_vm_at ge pool m k0 st0 _ V0). apply Pos.eqb_refl.
        * rewrite (runs_ne k Ne id) in Hr. exact (P2 k id Hk Hid Hr).
    - (* Mario's VM *)
      intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      destruct (Z.eq_dec k k0) as [-> | Ne].
      + exists st'. split; [ exact H1 | split; [ | exact V1 ] ].
        apply (SF.Qfam_mario (v_s st0) st' HQ).
        rewrite <- (vm_at_same ge pool m k0 st st0 V V0). exact Hs.
      + exists st. exact (conj Hin (conj Hs (vm_at_ne k Ne st Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (A1 & A2). exact (KG t A1 A2 b Hs).
    - (* the class tie *)
      destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. rewrite Kv in L by sv. exact (sp_all k (T1 k t Hk L Ht)).
      + apply (cls_surf_mv ge pool m' m m' sp_all). exact (proj2 (KS pool Hpool) m T2).
    - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
      intros p b Hp Hs.
      assert (A : forallb (fun t => existsb (Pos.eqb t) PK.ow_ids && negb (existsb (Pos.eqb t) PK.ow_xc)) OW.dparams = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
      apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
    - exact (KNC rs Cnco).
    - exact (KMC gmo S5 Cmco).
    - (* TIE *)
      destruct Ctie as (T1 & T3). split.
      + intros k bh Hk Hb Hi. exact (sp_all k (T1 k bh Hk Hb (is_bhv_v' k bh Hi))).
      + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk).
        exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_all k Sk).
        * exact (OW.pc_run_ext ge pool m m' k (fun id Hid => runs_pc k id Hid) Pk).
    - (* PINS (2026-11-09): slot fields off the VM cells; the pole /
         cannon-base identity of k0 by its class *)
      intros k Hk.
      assert (R : forall id, In id [OW.POLES; OW.CANS; OW.TEXTS] -> OW.runs ge pool m' k id = OW.runs ge pool m k id).
      { intros id Hid. destruct (Z.eq_dec k k0) as [-> | Ne]; [ exact (runs_k0' id Hid) | exact (runs_ne k Ne id) ]. }
      destruct (Z.eq_dec k k0) as [-> | Ne].
      + (* k0 *)
        destruct Hy0 as [E | (_ & Np & Hx)].
        * apply (OW.pin_at_eq ge pool m m' k0 R); [ | | exact (fun _ => HCt (proj1 (proj2 (proj2 (proj2 (Cpin k0 Hk)))))) | exact (tab_v HLt HMy1 k0) | exact (Cpin k0 Hk) ].
          -- intros ch off Hoff Hch.
             assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
             unfold OW.pin_offs0, OW.O_BPARAMS in Hoff. cbn [In] in Hoff.
             destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
               [ apply Kv; rewrite Hs; sv | apply Kv; rewrite Hs; sv | | apply Kv; rewrite Hs; sv
               | apply Kv; rewrite Hs; sv | apply Kv; rewrite Hs; sv ].
             exact (E ch).
          -- intros _. exact (can_k0 HCn).
        * destruct (Cpin k0 Hk) as (T0 & _ & _).
          split; [ | split; [ | split; [ exact (can_k0 HCn) | split; [ exact (HCt (proj1 (proj2 (proj2 (proj2 (Cpin k0 Hk)))))) | exact (tab_v HLt HMy1 k0 (proj2 (proj2 (proj2 (proj2 (Cpin k0 Hk)))))) ] ] ] ].
          -- intros t Lt. rewrite Kv in Lt by sv. destruct (T0 t Lt) as (T1 & T2 & _ & T4).
             rewrite (R OW.POLES ltac:(left; reflexivity)), (R OW.CANS ltac:(right; left; reflexivity)), (R OW.TEXTS ltac:(right; right; left; reflexivity)).
             split; [ exact T1 | split; [ exact T2 | split; [ | exact T4 ] ] ].
             intros Hc Ht. exact (Hx t Lt Hc Ht).
          -- rewrite (R OW.POLES ltac:(left; reflexivity)), Np. intros F; discriminate F.
      + apply (OW.pin_at_eq ge pool m m' k R); [ | | | exact (tab_v HLt HMy1 k) | exact (Cpin k Hk) ].
        * intros ch off Hoff Hch.
          assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
          unfold OW.pin_offs0, OW.O_BPARAMS in Hoff. cbn [In] in Hoff.
          apply Kv; rewrite Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sv.
        * apply OW.can_pin_eq; [ | apply Kv; sv ].
          unfold OW.ld32. rewrite !CM.load_eq. apply Kv; sv.
        * apply (OW.can_traj_eq ge pool m m' k).
          -- intros ch off Hoff Hch.
             assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
             unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
             apply Kv; rewrite Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; sv.
          -- unfold OW.ld32. rewrite !CM.load_eq. apply Kv; sv.
    - (* C3 (2026-11-29): coin #2's cells are off the VM cells; at k0 its
         script and its parent's are class bits (runs_k0t), its oPosY the
         caller's (HMy) *)
      assert (Rt : forall j id, In id OW.tab_scripts -> OW.runs ge pool m' j id = OW.runs ge pool m j id).
      { intros j id Hid. destruct (Z.eq_dec j k0) as [-> | Ne]; [ exact (runs_k0t id Hid) | exact (runs_ne j Ne id) ]. }
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { (* C6: the hidden star's script is a class bit, its cells off the VM
            cells, its oPosY at k0 the caller's (HMy) *)
           apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ].
             apply (OW.hsl_at_ext ge pool m m' j); [ | | | | | | exact Cj ].
             + apply Rt. unfold OW.tab_scripts. left; reflexivity.
             + apply Kv; sv.
             + apply Kv; sv.
             + destruct (Z.eq_dec j k0) as [-> | Ne]; [ apply HMy; right; right; left; exact (proj1 Cj) | apply Kv; sv ].
             + apply Kv; sv.
             + apply Kv; sv.
           - apply (OW.hs_tie_same ge pool m m' rs).
             + intros j. apply Rt. unfold OW.tab_scripts. left; reflexivity.
             + intros j _. apply Kv; sv. }
      3: { (* C3' (the tie): scripts are class bits, oBehavior off the VM cells, same rings *)
           apply (OW.rc_tie_ext ge pool m m' rs rs). intros j Hj.
           split; [ exact Hj | split; [ | split; [ apply Kv; sv | exact (fun H => H) ] ] ].
           apply Rt. unfold OW.tab_scripts. right; right; right; left; reflexivity. }
      2: { (* C3' (the count form): scripts are class bits, the other cells off the VM cells *)
           apply (OW.rcount_same ge pool m m' rs).
           - intros j. apply Rt. unfold OW.tab_scripts. left; reflexivity.
           - intros j. apply Kv; sv.
           - intros j _. apply Rt. unfold OW.tab_scripts. right; right; right; left; reflexivity.
           - intros j _. apply Kv; sv.
           - intros j _. apply Kv; sv.
           - intros j _. unfold OW.O_INTSTAT. apply Kv; sv. }
      intros c Hc Cc. split; [ exact Hc | ].
      apply (OW.coin2_at_ext ge pool m m' c); [ | | | | | | | exact Cc ].
      + apply Rt. unfold OW.tab_scripts. right; right; right; left; reflexivity.
      + apply Kv; sv.
      + apply Kv; sv.
      + destruct (Z.eq_dec c k0) as [-> | Ne]; [ apply HMy; right; left; exact (proj1 Cc) | apply Kv; sv ].
      + apply Kv; sv.
      + apply Kv; sv.
      + unfold OW.O_INTSTAT. apply Kv; sv.
    - (* BHV (2026-12-24): oBehavior, field 524 *)
      apply (OW.bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
      + intros j Hj. split; [ exact Hj | apply Kv; sv ].
      + intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - (* MC2 (2026-12-24): the scripts' runs (runs_all), a red coin's position
         (k0's by HMy) *)
      apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0) (KLS gmo S5)); [ | apply OW.pty_same; intros j; apply Kv; sv | exact Cmc ].
      intros j s0 _ Es R. destruct (Z.eq_dec j k0) as [-> | Ne].
      + destruct Es as [-> | ->].
        * rewrite (runs_k0t OW.REDS ltac:(right; right; right; left; reflexivity)) in R.
          split; [ exact R | exact (HMy (or_intror (or_introl R))) ].
        * rewrite (runs_pc k0 OW.POLES (or_introl eq_refl)) in R.
          split; [ exact R | exact (HMy (or_intror (or_intror (or_intror R)))) ].
      + rewrite (runs_ne j Ne s0) in R. split; [ exact R | apply Kv; sv ].
    - (* FLG (2026-12-25): k0's script stays in its family, with the same mask *)
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Ne].
      + exact Hfl0.
      + apply (OW.flg_at_ext ge pool m m' k); [ | exact (KFl k) | exact (Cfl k Hk) ].
        intros s _ R. rewrite (runs_ne k Ne s) in R. exact R.
    - (* NODE24 (2026-12-26): bytes 0-1 *)
      apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kv; sv.
    - (* PCA (2026-12-27): the scripts and the activeFlags cell *)
      apply (OW.pca_ok_ext ge pool m m' rs rs); [ | exact Cpca ]. intros k Hk P.
      split; [ exact Hk | split; [ exact (OW.pc_run_ext ge pool m' m k (fun id Hid => eq_sym (runs_pc k id Hid)) P) | apply Kv; sv ] ].
    - (* FIX (2026-12-28): the scripts, the angle velocities, oBehavior, the parent, the scale *)
      exact (fix_swap rs KRs Cfix).
  Qed.
End VS.

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area platform_displacement behavior_script interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep ObjFamily.
From SM64.Proofs.WMotRRequiresA Require ObjVmSwap NewKeep ObjInv.
From SM64.Proofs Require Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

From SM64.Proofs.WMotRRequiresA Require Import ObjExit.
Module OLP := object_list_processor.

Section RL.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (pool bcc : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Notation scr := (BhvStep.scr_b lp).
  Hypothesis HSafeB_scr : forall b, scr b -> SafeB b.
  Variables (g m' : mem).
  Hypothesis Hg : Pc g.
  Hypothesis U : Mem.unchanged_on (BhvStep.Pfr pool (k0 * OW.OSZ) bcc) g m'.
  Hypothesis NV : BhvStep.nvB scr g m'.
  Notation m2 := (cut (Mem.nextblock g) m').
  Lemma LOs : forall id b ch z, Genv.find_symbol G id = Some b -> id <> BhvStep.BS._gCurBhvCommand -> id <> OLP._gObjectPool -> Mem.load ch m2 b z = Mem.load ch g b z.
  Proof. eapply ObjExit.LOs; eassumption. Qed.
  Lemma LO : forall ch b z, b <> bcc -> b <> pool -> Mem.load ch m2 b z = Mem.load ch g b z.
  Proof. eapply ObjExit.LO; eassumption. Qed.
  Lemma LM' : forall ch z, Mem.load ch m2 pool z = Mem.load ch m' pool z.
  Proof. eapply ObjExit.LM'; eassumption. Qed.
  Lemma LObm : forall ch z, Mem.load ch m2 bm z = Mem.load ch g bm z.
  Proof. eapply ObjExit.LObm; eassumption. Qed.
  Lemma LPs : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    k <> k0 \/ off + size_chunk ch <= 460 \/ 502 <= off ->
    Mem.load ch m2 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof. eapply ObjExit.LPs; eassumption. Qed.

  Variables st0 st' : vst.
  Hypothesis H1' : exists s, s = st' /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
  Hypothesis V0 : OW.vm_at G pool g k0 st0.
  Hypothesis V1 : OW.vm_at G pool m' k0 st'.
  Hypothesis HQ : SF.Qfam (v_s st0) st'.
  Hypothesis Hsk : OW.sink_at G pool m' k0.
  Hypothesis Hfl0 : OW.flg_at G pool m' k0.
  Lemma at_no : forall s b o, In s SF.named -> Genv.find_symbol G s = Some b -> Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> False.
  Proof.
    intros s b o I Sb L. destruct V1 as ((b1 & S1 & L1) & _). rewrite L1 in L. injection L as Eb _. subst b1.
    destruct HQ as (_ & (_ & N) & _). apply N. rewrite (Genv.genv_vars_inj G _ _ S1 Sb). exact I.
  Qed.
  Lemma coll0 : OW.coll_set G pool m' k0.
  Proof. split; intros b o Sb L; exfalso; (eapply at_no; [ | exact Sb | exact L ]); unfold SF.named; cbn [In app]; auto. Qed.
  Lemma m2_ld32 : forall z, OW.ld32 m2 pool z = OW.ld32 m' pool z.
  Proof. intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (LM' Mint32 z). Qed.
  Lemma traj0 : OW.can_traj G pool m2 k0.
  Proof. intros b o Sb L. exfalso. rewrite m2_ld32 in L. unfold OW.ld32 in L. rewrite CM.load_eq in L. eapply at_no; [ | exact Sb | exact L ]. unfold SF.named; cbn [In app]; auto 10. Qed.
  Lemma lid0 : OW.lid_at G pool m2 k0.
  Proof. apply OW.lid_at_mk. intros b o Sb L. exfalso. rewrite m2_ld32 in L. unfold OW.ld32 in L. rewrite CM.load_eq in L. eapply at_no; [ | exact Sb | exact L ]. unfold SF.named; cbn [In app]; auto. Qed.
  Lemma runs2 : forall id, OW.runs G pool m2 k0 id = OW.runs G pool m' k0 id.
  Proof. intros id. unfold OW.runs. rewrite m2_ld32. reflexivity. Qed.
  Lemma sk2 : OW.sink_at G pool m2 k0.
  Proof. apply (OW.sink_at_ext G pool m' m2 k0); [ intros s _; apply runs2 | intros s _ _; split; [ | split; [ | split; [ | split ] ] ]; apply LM' | exact Hsk ]. Qed.
  Lemma fl2 : OW.flg_at G pool m2 k0.
  Proof. intros s Hs R. rewrite runs2 in R. rewrite LM'. exact (Hfl0 s Hs R). Qed.
  Lemma ow2 : OW.obj_w G bm m2.
  Proof.
    destruct Hg as (_ & _ & _ & _ & How).
    assert (Kv : forall ch k off, (96 <= off \/ (4 <= off /\ off + size_chunk ch <= 16) \/ (0 <= off /\ off + size_chunk ch <= 2)) ->
              off + size_chunk ch <= OW.OSZ -> (off + size_chunk ch <= 532 \/ 536 <= off) ->
              OW.ccl off (off + size_chunk ch) -> (k <> k0 \/ ObjVmSwap.vmc off (off + size_chunk ch)) ->
              Mem.load ch m2 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off)).
    { intros ch k off A B _ _ D. pose proof (size_chunk_pos ch). apply LPs; [ lia | exact B | ].
      unfold ObjVmSwap.vmc, OW.O_CMD, OW.O_STK in D. lia. }
    assert (K : forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol G id = Some b ->
              forall ch z, Mem.load ch m2 b z = Mem.load ch g b z).
    { intros id b Hin Hn Hs ch z. apply (LOs id b ch z Hs).
      - intros ->. exact (PK.not_in_of_existsb BhvStep.BS._gCurBhvCommand PK.ow_ids ltac:(vm_compute; reflexivity) Hin).
      - intros ->. vm_compute in Hn. discriminate Hn. }
    assert (KG' : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b ->
              forall ch z, Mem.load ch m2 b z = Mem.load ch g b z).
    { intros id b Hin Hs ch z. apply (LOs id b ch z Hs);
        unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin;
        destruct Hin as [<- | [<- | [<- | [<- | []]]]]; vm_compute; discriminate. }
    assert (KP : forall P, Ple (Genv.genv_next G) P -> forall ch z, Mem.load ch m2 P z = Mem.load ch g P z).
    { intros P HP ch z. apply LO.
      - intros ->. pose proof (Genv.genv_symb_range _ _ Hbcc). unfold Plt, Ple in *. lia.
      - intros ->. pose proof (Genv.genv_symb_range _ _ Hpool). unfold Plt, Ple in *. lia. }
    assert (KS : PK.surf_keep g m2 G).
    { intros pool' Sp. rewrite Hpool in Sp. injection Sp as <-. split.
      - intros Cso. apply (OW.surf_obj_ok_ext G pool g m2); [ exact KG' | | | exact Cso ].
        + intros P ? ? HP _ _ ch z _. exact (KP P HP ch z).
        + intros k j _ Hj. rewrite <- Z.add_assoc. apply LPs;
            unfold RAW_OFF, OW.OSZ; unfold OW.ANGV in Hj; cbn [In] in Hj; cbn [size_chunk];
            destruct Hj as [<- | [<- | [<- | []]]]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g m2 mv KG'). intros P ? ? HP _ _ ch z _. exact (KP P HP ch z). }
    assert (KC : OW.ctr_s_ok G g -> OW.ctr_s_ok G m2).
    { intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g m2); [ | exact Hgc ].
      intros b Hs ch z. apply (LOs _ b ch z Hs); vm_compute; discriminate. }
    assert (Kbm : forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
              Mem.load Mint32 m2 bm z = Mem.load Mint32 g bm z) by (intros z _; apply LObm).
    assert (KSc : forall s b, In s (map v_s vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol G s = Some b ->
              forall ch z, Mem.load ch m2 b z = Mem.load ch g b z).
    { intros s b Hin Hs ch z. destruct (ObjExit.scr_ids_ne3 s Hin) as (N1 & N2). exact (LOs s b ch z Hs N1 N2). }
    assert (KNC : forall rs, OW.ncoll_ok pool g rs -> OW.ncoll_ok pool m2 rs).
    { intros rs Cn k Hk. destruct (Cn k Hk) as (n & Ln & Rn). exists n. split; [ | exact Rn ].
      unfold OW.O_NCOLL in *. rewrite LPs; [ exact Ln | lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ]. }
    assert (KMC : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
              OW.mcoll_ok pool gmo g -> OW.mcoll_ok pool gmo m2).
    { intros gmo Hgm Cm k Hk Lg i Hi.
      rewrite (LOs _ _ _ _ Hgm) in Lg by (vm_compute; discriminate).
      destruct (Cm k Hk Lg i Hi) as (v & Lv & Sv). exists v. split; [ | exact Sv ].
      unfold OW.O_COLLS in *. rewrite <- Z.add_assoc in Lv |- *.
      rewrite LPs; [ exact Lv | lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ]. }
    assert (KLS : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo -> OW.lst_keep G pool gmo g m2).
    { intros gmo _. apply OW.lst_same. intros k i _ Hi. unfold OW.O_COLLS. rewrite <- !Z.add_assoc.
      apply LPs; [ lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ]. }
    assert (KFl : forall k, Mem.load Mint32 m2 pool (k * OW.OSZ + OW.O_OFLAGS) = Mem.load Mint32 g pool (k * OW.OSZ + OW.O_OFLAGS)).
    { intros k. unfold OW.O_OFLAGS. apply LPs; [ lia | cbn [size_chunk]; unfold OW.OSZ; lia | right; left; cbn [size_chunk]; lia ]. }
    assert (Hy0 : forall ch, Mem.load ch m2 pool (k0 * OW.OSZ + O_POSY) = Mem.load ch g pool (k0 * OW.OSZ + O_POSY)).
    { intros ch. pose proof (size_chunk_pos ch). assert (size_chunk ch <= 8) by (destruct ch; cbn; lia).
      apply LPs; unfold O_POSY, RAW_OFF, OW.OSZ; lia. }
    assert (HCn : v_s st' = OW.CANS -> (7 <= v_i st' /\ v_i st' < 1000)%nat) by (intros E; exfalso; destruct HQ as (_ & (_ & N) & _); apply N; rewrite E; unfold SF.named; cbn [In app]; auto 10).
    assert (V2 : OW.vm_at G pool m2 k0 st') by (eapply ObjExit.vm_at_cut; eassumption).
    assert (KRs : forall k, OW.runs G pool g k OW.REDS = true ->
              Mem.load Mfloat32 m2 pool (k * OW.OSZ + OW.O_SCALEY) = Mem.load Mfloat32 g pool (k * OW.OSZ + OW.O_SCALEY)).
    { intros k _. unfold OW.O_SCALEY. apply LPs; unfold OW.OSZ, OW.O_HOMEX, OW.O_HOMEZ, OW.O_CMD, OW.O_STK, O_POSY, RAW_OFF; cbn [size_chunk]; lia. }
    exact (obj_w_vm_swap g m2 G pool k0 Kv st0 st' H1' V0 V2 HQ sk2 fl2 (or_introl Hy0) Hpool
             bm HCn (fun _ => traj0) (fun _ => lid0) (OW.coll_set_ext G pool m' m2 k0 (LM' Mint32 _) (LM' Mint32 _) coll0) (fun _ => Hy0 Mfloat32) K KS KC Kbm KSc KNC KMC KLS KFl KRs How).
  Qed.
  Theorem relabel : Pobjc m'.
  Proof.
    assert (P2 : Pc m2).
    { split; [ eapply ObjExit.ok2; eassumption | split; [ eapply ObjExit.phi2; eassumption | split; [ eapply ObjExit.ad2; eassumption | split; [ eapply ObjExit.ps2; eassumption | exact ow2 ] ] ] ]. }
    destruct Hg as (_ & (_ & _ & _ & Hf & _) & _). pose proof Hf as (_ & (d & FWF) & _).
    assert (Pm : Pc m').
    { refine (NewKeep.new_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym (FfWorld.fw_gp d) m2 m'
             _ (ff_HS _ _ _ _ FWF) (cut_unch _ _ (Mem.unchanged_on_nextblock _ _ _ U)) _ _ (ClearKeep.ps_map lp m2 m') P2).
      eapply ObjExit.CLm; try eassumption; [ exact (ff_HC _ _ _ _ FWF) | exact (ff_HS _ _ _ _ FWF) ]. }
    destruct Pm as (Ok' & Phi' & HD' & Hst' & How').
    exact (conj Ok' (conj Phi' (conj HD' (conj Hst' (conj (phiw_surf_apart lp bm _ m' Phi') How'))))).
  Qed.
End RL.
