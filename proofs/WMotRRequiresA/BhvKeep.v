(* ======================================================================= *)
(* BhvKeep.v -- what keeps obj_w's oBehavior clause (GOAL 2 objects,       *)
(* 2026-12-24).                                                            *)
(*                                                                         *)
(* ObjWorld.bhv_w (ow_bhv): a listed slot's oBehavior (@524) is a live     *)
(* script's address, and the three scripts BEGIN compares it with have     *)
(* their first word.  BhvStep.begin_ok reads it: before 2026-12-24 the     *)
(* row ranged over made-up oBehavior values (FOUND, M23).                  *)
(*                                                                         *)
(* BW lp m is the clause read off m alone (its own rings).  It is PROVED   *)
(* here across each still-open row of the dispatch loop from the footprint *)
(* the row's own statement gives, and handed to the row as a premise at    *)
(* its end memory (ObjRows.gsfr_w), so that row asks nothing new:        *)
(*   bw_unch    any change off the links, the heads, @524, the 3 scripts;  *)
(*   bw_sfp     a bulk native's SFR' (@524 is an XBn window);              *)
(* (a spawn: SpawnOw.obj_w_spawn, the clause's own case)                   *)
(*   bw_inv     INV_k's ghost to the real memory.                          *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require object_list_processor behavior_script behavior_data area object_helpers graph_node.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld BhvStep ClearKeep ObjWorld ObjFamily ObjSelf ObjFrame
  ObjInv ObjExit ObjLoop ObjRing PollKeep UnloadRows ObjMake ObjAlloc ObjCreate ObjOrigin ObjCopy ObjGeo ObjDroplet.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.

(* ---------------------------------------------------------------------- *)
(* 1. The rings read only the list links (96 / 100) and the list heads.   *)
(* ---------------------------------------------------------------------- *)
Section RL.
  Variables (m m' : mem) (pool hb : block).
  Hypothesis Kp : forall k, 0 <= k < OW.NSLOT ->
    OW.ld32 m' pool (k * OW.OSZ + OW.O_PREV) = OW.ld32 m pool (k * OW.OSZ + OW.O_PREV)
    /\ OW.ld32 m' pool (k * OW.OSZ + OW.O_NEXT) = OW.ld32 m pool (k * OW.OSZ + OW.O_NEXT).
  Hypothesis Kh : forall z, OW.ld32 m' hb z = OW.ld32 m hb z.

  Lemma ring_from_link : forall n ho prev cur,
    OW.ring_from m' pool hb ho prev cur n = OW.ring_from m pool hb ho prev cur n.
  Proof.
    intros n. induction n as [| n IH]; intros ho prev cur; cbn [OW.ring_from]; [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho); [ rewrite Kh; reflexivity | ].
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & Hz). rewrite Eo.
    destruct (Kp z Hz) as (K1 & K2). rewrite K1, K2.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    destruct (OW.veqb v prev); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.
End RL.

Lemma rings_link : forall m m' pool la,
  (forall k, 0 <= k < OW.NSLOT ->
    OW.ld32 m' pool (k * OW.OSZ + OW.O_PREV) = OW.ld32 m pool (k * OW.OSZ + OW.O_PREV)
    /\ OW.ld32 m' pool (k * OW.OSZ + OW.O_NEXT) = OW.ld32 m pool (k * OW.OSZ + OW.O_NEXT)) ->
  (forall z, OW.ld32 m' la z = OW.ld32 m la z) ->
  OW.rings m' pool la = OW.rings m pool la.
Proof.
  intros m m' pool la Kp Kl. unfold OW.rings.
  assert (E : map (OW.ring_i m' pool la) (seq 0 OW.NLIST) = map (OW.ring_i m pool la) (seq 0 OW.NLIST)).
  { apply map_ext. intros i. unfold OW.ring_i. rewrite Kl.
    destruct (OW.ld32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT)); [ | reflexivity ].
    apply ring_from_link; assumption. }
  rewrite E. reflexivity.
Qed.

Lemma ld32_load : forall m b z, OW.ld32 m b z = Mem.load Mint32 m b z.
Proof. intros m b z. unfold OW.ld32. apply OW.CM.load_eq. Qed.

Lemma ring_rng : forall m pool la rs k, pool <> la -> OW.rings m pool la = Some rs -> In k (concat rs) ->
  0 <= k < OW.NSLOT.
Proof.
  intros m pool la rs k Hpl Hr Hk. apply in_concat in Hk as (l & Hl & Hk).
  apply (In_nth _ _ []) in Hl as (i & Hi & E). subst l.
  rewrite (proj1 (proj1 (ObjRing.rings_iff pool m la rs Hpl) Hr)) in Hi.
  destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ Hr i Hi)) as (_ & Hall).
  exact (proj1 (Hall k Hk)).
Qed.

(* no native's allow list names the three scripts *)
Lemma bh3_nallow : forallb (fun s => negb (existsb (Pos.eqb s) ObjFrame.allow_n)) OW.BH3 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The clause off a memory, and its keepers.                            *)
(* ---------------------------------------------------------------------- *)
Section BW.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).

  Definition BW (m : mem) : Prop := forall pool la rs,
    Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings m pool la = Some rs -> OW.bhv_w G pool m rs.

  Lemma bw_ow : forall bm m, OW.obj_w G bm m -> BW m.
  Proof.
    intros bm m (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C) pool' la' rs' S1' S2' R.
    rewrite S1 in S1'. injection S1' as <-. rewrite S2 in S2'. injection S2' as <-.
    rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as <-.
    exact (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C).
  Qed.

  Variables pool la : block.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.

  Lemma sym_ne : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    id1 <> id2 -> b1 <> b2.
  Proof. intros id1 id2 b1 b2 H1 H2 Ne ->. apply Ne. eapply Genv.genv_vars_inj; eassumption. Qed.

  Lemma pl_ne : pool <> la.
  Proof. apply (sym_ne _ _ _ _ Hpool Hla). vm_compute. discriminate. Qed.

  Lemma bh3_ne : forall s b id b', In s OW.BH3 -> Genv.find_symbol G s = Some b -> Genv.find_symbol G id = Some b' ->
    existsb (Pos.eqb id) OW.BH3 = false -> b <> b'.
  Proof.
    intros s b id b' Hin Hs Hi Hn. apply (sym_ne _ _ _ _ Hs Hi). intros ->.
    assert (T : existsb (Pos.eqb id) OW.BH3 = true) by (apply existsb_exists; exists id; split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite T in Hn. discriminate Hn.
  Qed.

  Lemma rings_unch : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' ->
    Mem.valid_block m pool -> Mem.valid_block m la ->
    (forall j z, 0 <= j < OW.NSLOT -> j * OW.OSZ + 96 <= z < j * OW.OSZ + 104 -> P pool z) ->
    (forall z, P la z) -> OW.rings m' pool la = OW.rings m pool la.
  Proof.
    intros P m m' U Vp Vl HP HL. apply rings_link.
    - intros j Hj. rewrite !ld32_load. unfold OW.O_PREV, OW.O_NEXT.
      split; apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp); cbn [size_chunk]; intros i Hi; apply (HP j i Hj); lia.
    - intros z. rewrite !ld32_load. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vl). intros i _. apply HL.
  Qed.

  Lemma bh3_unch : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' ->
    (forall s b, In s OW.BH3 -> Genv.find_symbol G s = Some b -> forall z, P b z) ->
    OW.bh3_ok G m -> OW.bh3_ok G m'.
  Proof.
    intros P m m' U H3 H id Hin. destruct (H id Hin) as (b & v & Hs & L). exists b, v. split; [ exact Hs | ].
    exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun i _ => H3 id b Hin Hs i) L).
  Qed.

  Lemma bhv_unch : forall (P : block -> Z -> Prop) m m' j, Mem.unchanged_on P m m' ->
    (forall z, j * OW.OSZ + 524 <= z < j * OW.OSZ + 528 -> P pool z) ->
    OW.bhv_at G pool m j -> OW.bhv_at G pool m' j.
  Proof.
    intros P m m' j U HP (id & Hin & b & Hs & L). exists id. split; [ exact Hin | exists b; split; [ exact Hs | ] ].
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ].
    unfold OW.O_BHV. cbn [size_chunk]. intros i Hi. apply HP. lia.
  Qed.

  (* any change off the links, the list heads, @524 and the three scripts *)
  Theorem bw_unch : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' ->
    Mem.valid_block m pool -> Mem.valid_block m la ->
    (forall j z, 0 <= j < OW.NSLOT ->
       j * OW.OSZ + 96 <= z < j * OW.OSZ + 104 \/ j * OW.OSZ + 524 <= z < j * OW.OSZ + 528 -> P pool z) ->
    (forall z, P la z) ->
    (forall s b, In s OW.BH3 -> Genv.find_symbol G s = Some b -> forall z, P b z) ->
    BW m -> BW m'.
  Proof.
    intros P m m' U Vp Vl HP HL H3 B pool' la' rs S1 S2 R.
    rewrite Hpool in S1. injection S1 as <-. rewrite Hla in S2. injection S2 as <-.
    rewrite (rings_unch P m m' U Vp Vl (fun j z Hj Hz => HP j z Hj (or_introl Hz)) HL) in R.
    destruct (B pool la rs Hpool Hla R) as (B1 & B3). split; [ | exact (bh3_unch P m m' U H3 B3) ].
    intros j Hj. apply (bhv_unch P m m' j U); [ | exact (B1 j Hj) ].
    intros z Hz. exact (HP j z (ring_rng _ _ _ _ _ pl_ne R Hj) (or_intror Hz)).
  Qed.

  (* a bulk native's footprint: @524 and the links are XBn windows *)
  Variable go : block.
  Hypothesis Hgo : Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go.

  Lemma bw_sfp : forall k m m', 0 <= k < OW.NSLOT ->
    Mem.unchanged_on (BhvStep.SFPn lp go pool (k * OW.OSZ) m) m m' ->
    Mem.valid_block m pool -> Mem.valid_block m la -> BW m -> BW m'.
  Proof.
    intros k m m' Hk U Vp Vl B.
    assert (Uo : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ).
    { apply Ptrofs.unsigned_repr. unfold OW.OSZ, OW.NSLOT in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    assert (PG : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
               existsb (Pos.eqb id) ObjFrame.allow_n = false -> Mem.valid_block m b ->
               forall z, BhvStep.SFPn lp go pool (k * OW.OSZ) m b z).
    { intros id b Hs Np Na Vb z. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. right. right.
      split; [ exact (sym_ne _ _ _ _ Hs Hpool Np) | split; [ exact Vb | ] ].
      intros (x & Hx & Hs'). assert (E : x = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst x.
      assert (T : existsb (Pos.eqb id) ObjFrame.allow_n = true)
        by (apply existsb_exists; exists id; split; [ exact Hx | apply Pos.eqb_refl ]).
      rewrite T in Na. discriminate Na. }
    assert (V3 : forall s b, In s OW.BH3 -> Genv.find_symbol G s = Some b -> OW.bh3_ok G m -> Mem.valid_block m b).
    { intros s b Hin Hs H3. destruct (H3 s Hin) as (b' & v & Hs' & L). rewrite Hs in Hs'. injection Hs' as <-.
      apply (Mem.valid_access_valid_block m Mint32 b 0).
      apply (Mem.valid_access_implies m Mint32 b 0 Readable Nonempty); [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ]. }
    intros pool' la' rs S1 S2 R.
    rewrite Hpool in S1. injection S1 as <-. rewrite Hla in S2. injection S2 as <-.
    assert (PP : forall j z, j * OW.OSZ + 96 <= z < j * OW.OSZ + 104 \/ j * OW.OSZ + 524 <= z < j * OW.OSZ + 528 ->
               BhvStep.SFPn lp go pool (k * OW.OSZ) m pool z).
    { intros j z Hz. unfold BhvStep.SFPn, ObjSelf.SFP. left. split; [ reflexivity | ].
      destruct (Z.eq_dec j k) as [-> | N].
      - right. unfold ObjSelf.obad.
        destruct Hz as [Hz | Hz]; [ exists (96, 108) | exists (524, 528) ];
          (split; [ unfold ObjFrame.XBn; cbn [In]; repeat (first [ left; reflexivity | right ]) | cbn [fst snd]; rewrite Uo; lia ]).
      - left. unfold ObjSelf.own, ObjFrame.OSZ. rewrite Uo. unfold OW.OSZ in *. lia. }
    assert (PL : forall z, BhvStep.SFPn lp go pool (k * OW.OSZ) m la z)
      by (apply (PG OLP._gObjectListArray la Hla); [ vm_compute; discriminate | vm_compute; reflexivity | exact Vl ]).
    rewrite (rings_unch _ m m' U Vp Vl (fun j z _ Hz => PP j z (or_introl Hz)) PL) in R.
    destruct (B pool la rs Hpool Hla R) as (B1 & B3). split.
    - intros j Hj. apply (bhv_unch _ m m' j U); [ | exact (B1 j Hj) ]. intros z Hz. exact (PP j z (or_intror Hz)).
    - apply (bh3_unch _ m m' U); [ | exact B3 ]. intros s b Hin Hs.
      apply (PG s b Hs); [ | | exact (V3 s b Hin Hs B3) ].
      + intros ->. revert Hin. unfold OW.BH3. cbn [In]. intros H.
        repeat (destruct H as [E | H]; [ vm_compute in E; discriminate E | ]). exact H.
      + pose proof (proj1 (forallb_forall _ _) bh3_nallow s Hin) as A. cbv beta in A. apply negb_true_iff. exact A.
  Qed.

  (* ---- 2026-12-24: the clause "no collided entry of Mario's is red coin
     #2" (ObjWorld.mc2_ok) off a memory, and its keeper across a bulk
     native at slot k: k runs neither bhvRedCoin nor bhvMario (both are
     special scripts), so Mario's list, a red coin's position and every
     command pointer are outside the footprint ---- *)
  Definition MW (m : mem) : Prop := forall pool' gmo,
    Genv.find_symbol G OLP._gObjectPool = Some pool' -> Genv.find_symbol G OLP._gMarioObject = Some gmo ->
    OW.mc2_ok G pool' gmo m.

  Lemma mario_runs : forall bm m gmo j, OW.obj_w G bm m -> Genv.find_symbol G OLP._gMarioObject = Some gmo ->
    0 <= j < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool j) -> OW.runs G pool m j OW.MARIOS = true.
  Proof.
    intros bm m gmo j (pool' & la' & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & _ & _ & _ & S5 & _ & _ & C) Hg Hj Lg.
    rewrite Hpool in S1. injection S1 as <-. rewrite Hg in S5. injection S5 as <-.
    destruct (OW.ow_mact _ _ _ _ _ _ _ _ _ _ _ _ C j Hj Lg) as (_ & (b & Hs & (o & Lc) & _)).
    unfold OW.runs. rewrite ld32_load, Lc. unfold OW.sym_is, OW.MARIOS. rewrite Hs. apply Pos.eqb_refl.
  Qed.

  Lemma mw_sfp : forall bm k m m', 0 <= k < OW.NSLOT ->
    Mem.unchanged_on (BhvStep.SFPn lp go pool (k * OW.OSZ) m) m m' ->
    (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) -> OW.obj_w G bm m ->
    OW.runs G pool m k OW.REDS = false -> OW.runs G pool m k OW.MARIOS = false -> MW m'.
  Proof.
    intros bm k m m' Hk U VS How Rr Rm pool' gmo S1 S5.
    rewrite Hpool in S1. injection S1 as <-.
    assert (Uo : Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ).
    { apply Ptrofs.unsigned_repr. unfold OW.OSZ, OW.NSLOT in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    assert (Kg : Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0).
    { apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (VS _ _ S5)). intros z _.
      unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. right. right.
      split; [ apply (sym_ne _ _ _ _ S5 Hpool); vm_compute; discriminate | split; [ exact (VS _ _ S5) | ] ].
      intros (x & Hx & Hs'). assert (E : x = OLP._gMarioObject) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact S5 ]).
      subst x. assert (T : existsb (Pos.eqb OLP._gMarioObject) ObjFrame.allow_n = true)
        by (apply existsb_exists; exists OLP._gMarioObject; split; [ exact Hx | apply Pos.eqb_refl ]).
      vm_compute in T. discriminate T. }
    (* another slot's cells, and slot k's command pointer *)
    assert (KO : forall ch j off, 0 <= j < OW.NSLOT -> j <> k -> 0 <= off -> off + size_chunk ch <= OW.OSZ ->
              Mem.load ch m' pool (j * OW.OSZ + off) = Mem.load ch m pool (j * OW.OSZ + off)).
    { intros ch j off Hj N A B. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (VS _ _ Hpool)). intros z Hz.
      unfold BhvStep.SFPn, ObjSelf.SFP. left. split; [ reflexivity | left ].
      unfold ObjSelf.own, ObjFrame.OSZ. rewrite Uo. unfold OW.OSZ in *. lia. }
    assert (KC : forall j, 0 <= j < OW.NSLOT -> OW.runs G pool m' j OW.REDS = OW.runs G pool m j OW.REDS).
    { intros j Hj. unfold OW.runs. rewrite !ld32_load. destruct (Z.eq_dec j k) as [-> | N];
        [ | rewrite (KO Mint32 j OW.O_CMD Hj N) by (unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia); reflexivity ].
      rewrite (Mem.load_unchanged_on_1 _ _ _ Mint32 pool (k * OW.OSZ + OW.O_CMD) U (VS _ _ Hpool)); [ reflexivity | ].
      intros z Hz. unfold BhvStep.SFPn, ObjSelf.SFP. left. split; [ reflexivity | right ].
      unfold ObjSelf.obad. exists (460, 500).
      split; [ unfold ObjFrame.XBn; cbn [In]; repeat (first [ left; reflexivity | right ]) | ].
      cbn [fst snd]. rewrite Uo. unfold OW.O_CMD in Hz. cbn [size_chunk] in Hz. lia. }
    assert (C : OW.mc2_ok G pool gmo m).
    { destruct How as (pool' & la' & fl & gol & gmo' & sdp & gdi & rs & fs & S1 & _ & _ & _ & S5' & _ & _ & C).
      rewrite Hpool in S1. injection S1 as <-. rewrite S5 in S5'. injection S5' as <-.
      exact (OW.ow_mc2 _ _ _ _ _ _ _ _ _ _ _ _ C). }
    apply (OW.mc2_keep G pool gmo m m' Kg); [ | | exact C ].
    - intros j i j' Hj Lg Hi _ Le. left.
      assert (N : j <> k)
        by (intros ->; rewrite (mario_runs bm m gmo k How S5 Hk Lg) in Rm; discriminate Rm).
      unfold OW.O_COLLS in *. rewrite <- !Z.add_assoc in Le |- *.
      rewrite (KO Mint32 j (120 + 4 * i) Hj N) in Le by (unfold OW.OSZ; cbn [size_chunk]; lia). exact Le.
    - intros j Hj R. rewrite (KC j Hj) in R. split; [ exact R | ].
      apply (KO Mfloat32 j _ Hj); [ intros ->; rewrite R in Rr; discriminate Rr | .. ];
        unfold WMotRWorld.O_POSY, WMotRWorld.RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
End BW.

(* the two scripts are special *)
Lemma red_mario_sp : existsb (Pos.eqb OW.REDS) BhvStep.sp_scripts = true
  /\ existsb (Pos.eqb OW.MARIOS) BhvStep.sp_scripts = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. INV_k's ghost gives the clause of the real memory.                   *)
(* ---------------------------------------------------------------------- *)
Section INV.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Variables (go pool la bcc : block) (k : Z).
  Notation oc := (k * OW.OSZ).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation GPs := (ObjInv.GPs lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  Lemma bw_P : forall g, Pobjl g -> BW lp g.
  Proof. intros g (_ & _ & _ & _ & _ & How). exact (bw_ow lp bm g How). Qed.

  (* a change confined to slot k's own cells off @524 (off the links) *)
  Lemma bw_slot : forall (Q : block -> Z -> Prop) g0 g, Pobjl g0 -> Mem.unchanged_on (fun b o => ~ Q b o) g0 g ->
    (forall b o, Q b o -> b = pool /\ (oc + 104 <= o < oc + 524 \/ oc + 528 <= o < oc + 608)) -> BW lp g.
  Proof.
    intros Q g0 g HP U HQ.
    assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g0 b)
      by (intros id b Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g0 id b HP Hs)).
    apply (bw_unch lp pool la Hpool Hla _ g0 g U (VS _ _ Hpool) (VS _ _ Hla)); [ | | | exact (bw_P g0 HP) ].
    - intros j z Hj Hz H. destruct (HQ _ _ H) as (_ & Hz'). unfold OW.OSZ in *.
      destruct (Z.lt_trichotomy j k) as [L | [-> | L]]; lia.
    - intros z H. exact (pl_ne lp pool la Hpool Hla (eq_sym (proj1 (HQ _ _ H)))).
    - intros s b Hin Hs z H. exact (bh3_ne lp s b _ _ Hin Hs Hpool eq_refl (proj1 (HQ _ _ H))).
  Qed.

  Lemma bw_gps : forall s g, GPs s g -> BW lp g.
  Proof.
    intros s g [(_ & HP & _) | [(_ & g0 & (HP & _) & U & _) | [(_ & _ & HP & _) | [(_ & _ & HP & _)
                | (_ & _ & _ & g1 & a & p & t & H1 & U & _)]]]].
    - exact (bw_P g HP).
    - apply (bw_slot (ObjInv.Rc pool oc) g0 g HP U). intros b o (E & Ho). split; [ exact E | lia ].
    - exact (bw_P g HP).
    - exact (bw_P g HP).
    - apply (bw_slot (ObjInv.Rt pool oc) g1 g (ObjInv.gpr8_P _ _ _ _ _ _ _ _ _ g1 H1) U).
      intros b o (E & Ho). split; [ exact E | unfold OW.O_TIMER, OW.O_PREVACT, WMotRWorld.RAW_OFF in Ho; lia ].
  Qed.

  Lemma inv_valid : forall s m id b, INV s m -> Genv.find_symbol G id = Some b -> Mem.valid_block m b.
  Proof.
    intros s m id b (_ & _ & _ & _ & g & HG & _ & U & _) Hs.
    destruct (ObjInv.gps_g0 lp bm bc0 oc0 SafeB pool oc st0 X s g HG) as (g0 & HP & _ & N).
    pose proof (ObjInv.sym_valid lp bm bc0 oc0 SafeB g0 id b HP Hs) as V.
    apply (Mem.valid_block_unchanged_on _ _ _ _ U). unfold Mem.valid_block in *. rewrite N. exact V.
  Qed.

  Lemma bw_inv : forall s m, INV s m -> BW lp m.
  Proof.
    intros s m (_ & _ & _ & _ & g & HG & _ & U & _).
    destruct (ObjInv.gps_g0 lp bm bc0 oc0 SafeB pool oc st0 X s g HG) as (g0 & HP & _ & N).
    assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b).
    { intros id b Hs. unfold Mem.valid_block. rewrite N. exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g0 id b HP Hs). }
    assert (Npb : pool <> bcc) by (apply (sym_ne lp _ _ _ _ Hpool Hbcc); vm_compute; discriminate).
    apply (bw_unch lp pool la Hpool Hla _ g m U (VS _ _ Hpool) (VS _ _ Hla)); [ | | | exact (bw_gps s g HG) ].
    - intros j z Hj Hz. split; [ exact Npb | intros (_ & Hz') ].
      unfold OW.O_CMD, OW.O_STK, OW.OSZ in *. destruct (Z.lt_trichotomy j k) as [L | [-> | L]]; lia.
    - intros z. split; [ apply (sym_ne lp _ _ _ _ Hla Hbcc); vm_compute; discriminate
                       | intros (E & _); exact (pl_ne lp pool la Hpool Hla (eq_sym E)) ].
    - intros s' b Hin Hs z. split; [ exact (bh3_ne lp s' b _ _ Hin Hs Hbcc eq_refl)
                                  | intros (E & _); exact (bh3_ne lp s' b _ _ Hin Hs Hpool eq_refl E) ].
  Qed.
End INV.

(* ---------------------------------------------------------------------- *)
(* 4. The clause at the end memory of the rows asked at INV_k.             *)
(* ---------------------------------------------------------------------- *)
Section ROWS.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Variables (go pool bcc sb : block) (k : Z).
  Notation oc := (k * OW.OSZ).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hsb : Genv.find_symbol G BhvStep.BS._gRandomSeed16 = Some sb.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).

  Lemma pobj_la : forall g, Pobjl g -> exists la, Genv.find_symbol G OLP._gObjectListArray = Some la.
  Proof.
    intros g (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & S2 & _)).
    exists la. exact S2.
  Qed.

  Lemma inv_la : forall s m, INV s m -> exists la, Genv.find_symbol G OLP._gObjectListArray = Some la.
  Proof.
    intros s m (_ & _ & _ & _ & g & HG & _).
    destruct (ObjInv.gps_g0 lp bm bc0 oc0 SafeB pool oc st0 X s g HG) as (g0 & HP & _). exact (pobj_la g0 HP).
  Qed.

End ROWS.
