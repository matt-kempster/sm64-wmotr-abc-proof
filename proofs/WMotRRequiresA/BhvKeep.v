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
(* its end memory (ObjRows: set42, addf, sumf, sit, gsfr; sc, wd, an, dtf),*)
(* so none of those rows asks anything new:                                *)
(*   bw_off     stores into a slot off the links and @524;                 *)
(*   bw_unch    any change off the links, the heads, @524, the 3 scripts;  *)
(*   bw_sfp     a bulk native's SFR' (@524 is an XBn window);              *)
(*   bw_spawn   a spawn: the new slot's @524 is the child's script;        *)
(*   bw_inv     INV_k's ghost to the real memory.                          *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require object_list_processor behavior_script behavior_data area object_helpers graph_node.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld BhvStep ClearKeep ObjWorld ObjFamily ObjSelf ObjFrame
  ObjInv ObjExit ObjLoop ObjRing PollKeep UnloadRows ObjMake ObjAlloc ObjCreate ObjOrigin ObjCopy ObjGeo ObjDroplet
  ObjFloorH FloorList.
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

  (* a store into the pool off those cells *)
  Lemma bw_store : forall ch m z v m', Mem.store ch m pool z v = Some m' ->
    Mem.valid_block m pool -> Mem.valid_block m la ->
    (forall j, 0 <= j < OW.NSLOT ->
       (z + size_chunk ch <= j * OW.OSZ + 96 \/ j * OW.OSZ + 104 <= z)
       /\ (z + size_chunk ch <= j * OW.OSZ + 524 \/ j * OW.OSZ + 528 <= z)) ->
    BW m -> BW m'.
  Proof.
    intros ch m z v m' S Vp Vl H.
    apply (bw_unch (fun b o => b <> pool \/ ~ (z <= o < z + size_chunk ch)) m m'); [ | exact Vp | exact Vl | | | ].
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi [N | N]; [ exact (N eq_refl) | exact (N Hi) ].
    - intros j o Hj Ho. right. destruct (H j Hj). lia.
    - intros o. left. exact (fun E => pl_ne (eq_sym E)).
    - intros s b Hin Hs o. left. exact (bh3_ne s b _ _ Hin Hs Hpool eq_refl).
  Qed.

  (* the slot form: at offset off of slot k, off [96, 104) and [524, 528) *)
  Lemma bw_off : forall ch m k off v m', Mem.store ch m pool (k * OW.OSZ + off) v = Some m' ->
    Mem.valid_block m pool -> Mem.valid_block m la ->
    0 <= off -> off + size_chunk ch <= OW.OSZ -> (off + size_chunk ch <= 96 \/ 104 <= off) ->
    (off + size_chunk ch <= 524 \/ 528 <= off) -> BW m -> BW m'.
  Proof.
    intros ch m k off v m' S Vp Vl H0 H1 H2 H3. apply (bw_store ch m _ v m' S Vp Vl).
    intros j _. unfold OW.OSZ in *. pose proof (size_chunk_pos ch).
    destruct (Z.lt_trichotomy j k) as [L | [-> | L]]; lia.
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
End BW.

(* ---------------------------------------------------------------------- *)
(* 3. INV_k's ghost gives the clause of the real memory.                   *)
(* ---------------------------------------------------------------------- *)
Section INV.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Variables (go pool la bcc : block) (k : Z).
  Notation oc := (k * OW.OSZ).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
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
      intros b o (E & Ho). split; [ exact E | unfold OW.O_TIMER, OW.O_PREVACT in Ho; lia ].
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
(* 4. A spawn: the child's script at the new slot's @524.                  *)
(* ---------------------------------------------------------------------- *)
(* 4a. the @524 fact survives create_object's later stores (the walkers    *)
(*     ObjCreate.fx / ObjDroplet.fxc over the real bodies: no store hits   *)
(*     it, decided by vm on the statement alone)                          *)
Definition y524 (bv : val) : ObjCreate.fact := (Mint32, 524, ObjCreate.SC bv).
Definition d524 (d n : Z) : bool := ObjCreate.disj d n (y524 Vundef).

Lemma kill_y : forall d n F bv, d524 d n = true -> In (y524 bv) F -> In (y524 bv) (ObjCreate.kill d n F).
Proof. intros d n F bv H Hin. apply filter_In. split; [ exact Hin | exact H ]. Qed.

Lemma fact_eqb_refl : forall x, ObjCreate.fact_eqb x x = true.
Proof.
  intros [[c d] s]. unfold ObjCreate.fact_eqb. destruct (chunk_eq c c) as [_ | N]; [ | contradiction ].
  rewrite Z.eqb_refl. cbn [andb]. unfold ObjCreate.sv_eqb. destruct s as [v |]; [ | reflexivity ].
  destruct (Val.eq v v) as [_ | N]; [ reflexivity | contradiction ].
Qed.

Lemma inter_y : forall F H y, In y F -> In y H -> In y (ObjCreate.inter F H).
Proof.
  intros F H y H1 H2. apply filter_In. split; [ exact H1 | ].
  apply existsb_exists. exists y. split; [ exact H2 | apply fact_eqb_refl ].
Qed.

Fixpoint offy (ce : composite_env) (x : ident) (hs : ident -> bool) (s : statement) : bool :=
  match s with
  | Sassign l _ =>
      match ObjSelf.lad ce [x] l, access_mode (typeof l) with
      | Some d, By_value ch => d524 d (size_chunk ch)
      | _, _ => true
      end
  | Ssequence a b | Sifthenelse _ a b => offy ce x hs a && offy ce x hs b
  | Scall None (Evar g _) _ => hs g
  | _ => true
  end.

Lemma fx_y : forall ce x hs bv s F F', offy ce x hs s = true -> ObjCreate.fx ce x s F = Some F' ->
  In (y524 bv) F -> In (y524 bv) F'.
Proof.
  intros ce x hs bv s. induction s; intros F F' O H Hin; cbn [ObjCreate.fx offy] in O, H; try discriminate H.
  - injection H as <-. exact Hin.
  - destruct (ObjSelf.lad ce [x] e) as [d |]; [ | discriminate H ].
    destruct (access_mode (typeof e)) as [ch | | |]; try discriminate H.
    destruct (ObjCreate.wr_ok d (size_chunk ch)); [ | discriminate H ]. injection H as <-.
    destruct (ObjCreate.sval x e0 (typeof e) ch); [ right | ]; exact (kill_y _ _ _ _ O Hin).
  - destruct (Pos.eqb i x); [ discriminate H | injection H as <-; exact Hin ].
  - apply andb_prop in O as (O1 & O2).
    destruct (ObjCreate.fx ce x s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    exact (IHs2 F1 F' O2 H (IHs1 F F1 O1 E1 Hin)).
  - apply andb_prop in O as (O1 & O2).
    destruct (ObjCreate.fx ce x s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    destruct (ObjCreate.fx ce x s2 F) as [F2 |] eqn:E2; [ | discriminate H ]. injection H as <-.
    exact (inter_y _ _ _ (IHs1 F F1 O1 E1 Hin) (IHs2 F F2 O2 E2 Hin)).
Qed.

Lemma fxc_y : forall ce x R scf hs bv,
  (forall g F F', hs g = true -> scf g F = Some F' -> In (y524 bv) F -> In (y524 bv) F') ->
  forall s F F', offy ce x hs s = true -> ObjDroplet.fxc ce x R scf s F = Some F' -> In (y524 bv) F -> In (y524 bv) F'.
Proof.
  intros ce x R scf hs bv Hsc s. induction s; intros F F' O H Hin; cbn [ObjDroplet.fxc offy] in O, H; try discriminate H.
  - injection H as <-. exact Hin.
  - destruct (ObjSelf.lad ce [x] e) as [d |]; [ | discriminate H ].
    destruct (access_mode (typeof e)) as [ch | | |]; try discriminate H.
    destruct (ObjCreate.wr_ok d (size_chunk ch)); [ | discriminate H ]. injection H as <-.
    destruct (ObjCreate.sval x e0 (typeof e) ch); [ right | ]; exact (kill_y _ _ _ _ O Hin).
  - destruct (Pos.eqb i x); [ discriminate H | injection H as <-; exact Hin ].
  - (* call *)
    revert H.
    repeat (match goal with
            | |- context [match ?c with _ => _ end] =>
                match type of c with
                | option (list ObjCreate.fact) => fail 1
                | _ => destruct c
                end
            end);
      intros H;
      first [ discriminate H | injection H as <-; exact Hin | exact (Hsc _ _ _ O H Hin) ].
  - apply andb_prop in O as (O1 & O2). destruct (ObjDroplet.noret s1); [ | discriminate H ].
    destruct (ObjDroplet.fxc ce x R scf s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    exact (IHs2 F1 F' O2 H (IHs1 F F1 O1 E1 Hin)).
  - apply andb_prop in O as (O1 & O2).
    destruct (ObjDroplet.fxc ce x R scf s1 F) as [F1 |] eqn:E1; [ | discriminate H ].
    destruct (ObjDroplet.fxc ce x R scf s2 F) as [F2 |] eqn:E2; [ | discriminate H ]. injection H as <-.
    exact (inter_y _ _ _ (IHs1 F F1 O1 E1 Hin) (IHs2 F F2 O2 E2 Hin)).
  - injection H as <-. exact Hin.
Qed.

Definition hT (_ : ident) : bool := true.

Lemma origin_y : forall i bv pv, In (y524 bv) (ObjOrigin.origin_facts i bv pv).
Proof.
  intros i bv pv. unfold ObjOrigin.origin_facts, ObjGeo.geo_facts.
  refine (fx_y ObjGeo.CEG _ hT bv ObjGeo.GTAIL _ _ _ (ObjGeo.ffx_ok _) _); [ vm_compute; reflexivity | ].
  repeat (apply kill_y; [ vm_compute; reflexivity | ]). right. apply kill_y; [ vm_compute; reflexivity | ].
  unfold ObjMake.create_facts.
  assert (H0 : In (y524 bv) (ObjMake.cf0 bv)) by (left; reflexivity).
  destruct (Z.eqb i 12); [ right; apply kill_y; [ vm_compute; reflexivity | exact H0 ] | exact H0 ].
Qed.

Lemma cpa_y : forall F bv, In (y524 bv) F -> In (y524 bv) (ObjCopy.cpa_facts F).
Proof.
  intros F bv H. unfold ObjCopy.cpa_facts.
  refine (fx_y ObjCopy.CEH _ hT bv _ _ _ _ (ObjCopy.cfx_ok _ _ ObjCopy.ca_some) _); [ vm_compute; reflexivity | ].
  refine (fx_y ObjCopy.CEH _ hT bv _ _ _ _ (ObjCopy.cfx_ok _ _ ObjCopy.cp_some) H). vm_compute. reflexivity.
Qed.

Definition hsD (g : ident) : bool :=
  existsb (Pos.eqb g) [object_helpers._obj_scale; object_helpers._obj_translate_xz_random;
                       object_helpers._obj_translate_xyz_random].

Lemma scf1_y : forall bv g F F', hsD g = true -> ObjDroplet.scf1 g F = Some F' -> In (y524 bv) F -> In (y524 bv) F'.
Proof.
  intros bv g F F' _ H Hin. unfold ObjDroplet.scf1, ObjDroplet.wbody in H.
  assert (K0 : forall g' F0 F1, (fun _ : ident => false) g' = true -> ObjDroplet.scf0 g' F0 = Some F1 ->
             In (y524 bv) F0 -> In (y524 bv) F1) by (intros g' F0 F1 A; discriminate A).
  destruct (Pos.eqb g _); [ refine (fxc_y _ _ _ _ _ bv K0 _ F F' _ H Hin); vm_compute; reflexivity | ].
  destruct (Pos.eqb g _); [ refine (fxc_y _ _ _ _ _ bv K0 _ F F' _ H Hin); vm_compute; reflexivity | ].
  destruct (Pos.eqb g _); [ refine (fxc_y _ _ _ _ _ bv K0 _ F F' _ H Hin); vm_compute; reflexivity | ].
  discriminate H.
Qed.

Lemma dtail_y : forall F bv, In (y524 bv) F -> In (y524 bv) (ObjDroplet.dtail F).
Proof.
  intros F bv H.
  refine (fxc_y _ _ _ _ hsD bv (scf1_y bv) ObjDroplet.DREST F _ _ (ObjDroplet.dtail_ok F) H). vm_compute. reflexivity.
Qed.

(* 4b. a live state's SPAWN_CHILD names a live script; so is the droplet's *)
Lemma sc_live_b : forallb (fun st =>
    match word_at (v_s st) (v_i st), nth_error (words (v_s st)) (v_i st + 2) with
    | Some w, Some (Init_addrof c _) =>
        negb (Z.shiftr w 24 =? 28) || negb (existsb (Pos.eqb (v_s st)) OW.live_bhvs) || existsb (Pos.eqb c) OW.bhv_ids
    | _, _ => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma eqb_ex : forall (l : list ident) x, In x l -> existsb (Pos.eqb x) l = true.
Proof. intros l x H. apply existsb_exists. exists x. split; [ exact H | apply Pos.eqb_refl ]. Qed.
Lemma ex_eqb : forall (l : list ident) x, existsb (Pos.eqb x) l = true -> In x l.
Proof. intros l x H. apply existsb_exists in H as (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy. Qed.

Lemma sc_live : forall st w c o, In st vm_tab -> In (v_s st) OW.live_bhvs ->
  word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 28 ->
  nth_error (words (v_s st)) (v_i st + 2) = Some (Init_addrof c o) -> In c OW.bhv_ids.
Proof.
  intros st w c o Hst Hl Hw Ho Hc. pose proof (proj1 (forallb_forall _ _) sc_live_b st Hst) as A. cbv beta in A.
  rewrite Hw, Hc, Ho, (eqb_ex _ _ Hl) in A. cbn [negb orb Z.eqb] in A. exact (ex_eqb _ _ A).
Qed.

Lemma droplet_live : existsb (Pos.eqb behavior_data._bhvWaterDroplet) OW.bhv_ids = true.
Proof. vm_compute. reflexivity. Qed.

Lemma concat_upd_app : forall (rs : list (list Z)) i k j,
  In j (concat (ObjRing.upd rs i (nth i rs [] ++ [k]))) -> In j (concat rs) \/ j = k.
Proof.
  intros rs. induction rs as [| r rs IH]; intros [| i] k j H; cbn in H |- *; try (left; exact H).
  - apply in_app_or in H as [H | H]; [ | left; apply in_or_app; right; exact H ].
    apply in_app_or in H as [H | [H | []]]; [ left; apply in_or_app; left; exact H | right; symmetry; exact H ].
  - apply in_app_or in H as [H | H]; [ left; apply in_or_app; left; exact H | ].
    destruct (IH i k j H) as [H' | H']; [ left; apply in_or_app; right; exact H' | right; exact H' ].
Qed.

Section SPAWN.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables pool la fl bpg : block.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hfl : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hbpg : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.

  Theorem bw_spawn : forall (E : block -> Prop) m m' rs i k c bsc F,
    (forall b, E b -> exists id, In id [BhvStep.BS._gCurBhvCommand; BhvStep.BS._gRandomSeed16] /\ Genv.find_symbol G id = Some b) ->
    BW lp m -> OW.rings m pool la = Some rs -> 0 <= k < OW.NSLOT ->
    OW.rings m' pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [k])) ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ E b) m m' ->
    ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k) F -> In (y524 (Vptr bsc Ptrofs.zero)) F ->
    In c OW.bhv_ids -> Genv.find_symbol G c = Some bsc -> BW lp m'.
  Proof.
    intros E m m' rs i k c bsc F HE B R Hk R' U HF Hy Hc Hbsc pool' la' rs' S1 S2 R2.
    rewrite Hpool in S1. injection S1 as <-. rewrite Hla in S2. injection S2 as <-.
    rewrite R' in R2. injection R2 as <-.
    destruct (B pool la rs Hpool Hla R) as (B1 & B3).
    assert (Nl : pool <> la) by exact (pl_ne lp pool la Hpool Hla).
    assert (Nf : pool <> fl) by (apply (sym_ne lp _ _ _ _ Hpool Hfl); vm_compute; discriminate).
    assert (Nb : pool <> bpg) by (apply (sym_ne lp _ _ _ _ Hpool Hbpg); vm_compute; discriminate).
    assert (NE : forall id b, Genv.find_symbol G id = Some b ->
               existsb (Pos.eqb id) [BhvStep.BS._gCurBhvCommand; BhvStep.BS._gRandomSeed16] = false -> ~ E b).
    { intros id b Hs Hn He. destruct (HE b He) as (id' & Hin & Hs').
      assert (Eq : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
      rewrite (eqb_ex _ _ Hin) in Hn. discriminate Hn. }
    split.
    - intros j Hj.
      destruct (Z.eq_dec j k) as [-> | N].
      + exists c. split; [ exact Hc | exists bsc; split; [ exact Hbsc | ] ].
        exact (HF Mint32 524 (ObjCreate.SC (Vptr bsc Ptrofs.zero)) Hy).
      + destruct (concat_upd_app rs i k j Hj) as [Hj0 | ->]; [ | exfalso; exact (N eq_refl) ].
        apply (bhv_unch lp pool _ m m' j U); [ | exact (B1 j Hj0) ].
        intros z Hz. split; [ split | split ].
        * intros [(_ & j' & _ & Hz') | (Eb & _)]; [ | exact (Nb Eb) ].
          unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
        * intros [(_ & j' & _ & Hz') | [Eb | Eb]]; [ | exact (Nl Eb) | exact (Nf Eb) ].
          unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
        * unfold ObjCreate.KP, OW.OSZ in *. right. lia.
        * exact (NE _ _ Hpool eq_refl).
    - apply (bh3_unch lp _ m m' U); [ | exact B3 ]. intros s b Hin Hs z.
      split; [ split | split ].
      + intros [(Eb & _) | (Eb & _)]; [ exact (bh3_ne lp s b _ _ Hin Hs Hpool eq_refl Eb) | exact (bh3_ne lp s b _ _ Hin Hs Hbpg eq_refl Eb) ].
      + intros [(Eb & _) | [Eb | Eb]]; [ exact (bh3_ne lp s b _ _ Hin Hs Hpool eq_refl Eb)
          | exact (bh3_ne lp s b _ _ Hin Hs Hla eq_refl Eb) | exact (bh3_ne lp s b _ _ Hin Hs Hfl eq_refl Eb) ].
      + left. exact (bh3_ne lp s b _ _ Hin Hs Hpool eq_refl).
      + apply (NE s b Hs). revert Hin. unfold OW.BH3. cbn [In]. intros [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  Qed.
End SPAWN.

(* ---------------------------------------------------------------------- *)
(* 5. The clause at the end memory of the rows asked at INV_k.             *)
(* ---------------------------------------------------------------------- *)
Section ROWS.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Variables (go pool bcc sb : block) (k : Z).
  Notation oc := (k * OW.OSZ).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hsb : Genv.find_symbol G BhvStep.BS._gRandomSeed16 = Some sb.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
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

  (* one store at a field below 81 of slot k of a Pobjl memory *)
  Lemma bw_fld : forall g ch f v g1, Pobjl g -> 0 <= f <= 80 -> size_chunk ch <= 4 ->
    Mem.store ch g pool (oc + 136 + 4 * f) v = Some g1 -> BW lp g1.
  Proof.
    intros g ch f v g1 HP Hf Hc S. destruct (pobj_la g HP) as (la & Hla).
    replace (oc + 136 + 4 * f) with (oc + (136 + 4 * f)) in S by lia.
    apply (bw_off lp pool la Hpool Hla ch g k _ v g1 S (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hpool)
             (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hla)); try (unfold OW.OSZ; lia).
    exact (bw_P lp bm bc0 oc0 SafeB g HP).
  Qed.

  Lemma st_vb : forall ch m b z v m1 b', Mem.store ch m b z v = Some m1 -> Mem.valid_block m b' -> Mem.valid_block m1 b'.
  Proof. intros ch m b z v m1 b' S V. exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V). Qed.

  Lemma bw_an : forall s m m1 w, INV s m -> BhvStep.an_post pool oc m m1 w -> BW lp m1.
  Proof.
    intros s m m1 w HI Hp. destruct (inv_la s m HI) as (la & Hla).
    pose proof (bw_inv lp bm bc0 oc0 SafeB go pool la bcc k Hpool Hla Hbcc Hk st0 nb0 X s m HI) as B.
    destruct Hp as [-> | (bt & ot & va & v1 & v2 & v3 & ma & mb & mc & _ & _ & S1 & S2 & S3 & S4)]; [ exact B | ].
    pose proof (inv_valid lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X s m _ _ HI Hpool) as Vp.
    pose proof (inv_valid lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X s m _ _ HI Hla) as Vl.
    rewrite <- Z.add_assoc in S1, S2, S3, S4.
    pose proof (st_vb _ _ _ _ _ _ _ S1 Vp) as Vpa. pose proof (st_vb _ _ _ _ _ _ _ S1 Vl) as Vla.
    pose proof (st_vb _ _ _ _ _ _ _ S2 Vpa) as Vpb. pose proof (st_vb _ _ _ _ _ _ _ S2 Vla) as Vlb.
    pose proof (st_vb _ _ _ _ _ _ _ S3 Vpb) as Vpc. pose proof (st_vb _ _ _ _ _ _ _ S3 Vlb) as Vlc.
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S4 Vpc Vlc); try (unfold OW.OSZ; cbn [size_chunk]; lia).
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S3 Vpb Vlb); try (unfold OW.OSZ; cbn [size_chunk]; lia).
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S2 Vpa Vla); try (unfold OW.OSZ; cbn [size_chunk]; lia).
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S1 Vp Vl); try (unfold OW.OSZ; cbn [size_chunk]; lia).
    exact B.
  Qed.

  Lemma ns_sym : forall m id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b ->
    existsb (Pos.eqb id) FloorList.ff_statics = false -> forall z, ObjFloorH.ns G m b z.
  Proof.
    intros m id b Hs V Hn z. split; [ exact V | ]. intros (id' & Hin & Hs').
    assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
    rewrite (eqb_ex _ _ Hin) in Hn. discriminate Hn.
  Qed.

  Lemma bw_dtf : forall s m m1, INV s m -> BhvStep.dtf_post lp pool oc m m1 -> BW lp m1.
  Proof.
    intros s m m1 HI (fx & fy & fz & tc & mA & h & mB & fl & _ & _ & _ & _ & U & _ & S1 & _ & S2).
    destruct (inv_la s m HI) as (la & Hla).
    pose proof (bw_inv lp bm bc0 oc0 SafeB go pool la bcc k Hpool Hla Hbcc Hk st0 nb0 X s m HI) as B.
    pose proof (fun id b => inv_valid lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X s m id b HI) as VS.
    pose proof (Mem.valid_block_unchanged_on _ _ _ _ U (VS _ _ Hpool)) as Vp.
    pose proof (Mem.valid_block_unchanged_on _ _ _ _ U (VS _ _ Hla)) as Vl.
    rewrite <- Z.add_assoc in S1, S2.
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S2 (st_vb _ _ _ _ _ _ _ S1 Vp) (st_vb _ _ _ _ _ _ _ S1 Vl));
      try (unfold OW.OSZ; cbn [size_chunk]; lia).
    apply (bw_off lp pool la Hpool Hla _ _ k _ _ _ S1 Vp Vl); try (unfold OW.OSZ; cbn [size_chunk]; lia).
    apply (bw_unch lp pool la Hpool Hla _ m mA U (VS _ _ Hpool) (VS _ _ Hla)); [ | | | exact B ].
    - intros j z _ _. apply (ns_sym m _ _ Hpool (VS _ _ Hpool)). vm_compute. reflexivity.
    - apply (ns_sym m _ _ Hla (VS _ _ Hla)). vm_compute. reflexivity.
    - intros s' b Hin Hs. apply (ns_sym m _ _ Hs (VS _ _ Hs)). revert Hin. unfold OW.BH3. cbn [In].
      intros [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  Qed.

  Lemma bw_sc : forall m st w la fl bpg c bsc i rs j m' li pv, INV st m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 28 ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Genv.find_symbol G OLP._gFreeObjectList = Some fl ->
    Genv.find_symbol G area._gObjParentGraphNode = Some bpg ->
    nth_error (words (v_s st)) (v_i st + 2) = Some (Init_addrof c Ptrofs.zero) -> Genv.find_symbol G c = Some bsc ->
    OW.rings m pool la = Some rs -> 0 <= j < OW.NSLOT ->
    OW.rings m' pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [j])) ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (j * OW.OSZ) b z /\ b <> bcc) m m' ->
    ObjCreate.facts m' pool (j * OW.OSZ) (OW.slot_v pool j)
      (ObjCopy.cpa_facts (ObjOrigin.origin_facts li (Vptr bsc Ptrofs.zero) pv)) -> BW lp m'.
  Proof.
    intros m st w la fl bpg c bsc i rs j m' li pv HI Hst HQ Hw Ho Hla Hfl Hbpg Hc Hbsc R Hj R' U HF.
    refine (bw_spawn lp pool la fl bpg Hpool Hla Hfl Hbpg (fun b => b = bcc) m m' rs i j c bsc _ _
              (bw_inv lp bm bc0 oc0 SafeB go pool la bcc k Hpool Hla Hbcc Hk st0 nb0 X st m HI)
              R Hj R' U HF (cpa_y _ _ (origin_y _ _ _)) _ Hbsc).
    - intros b ->. exists BhvStep.BS._gCurBhvCommand. split; [ left; reflexivity | exact Hbcc ].
    - exact (sc_live st w c _ Hst (ObjFamily.Qfam_live _ _ HQ) Hw Ho Hc).
  Qed.

  Lemma bw_wd : forall m st la fl bpg bwd i rs j m' li pv, INV st m ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Genv.find_symbol G OLP._gFreeObjectList = Some fl ->
    Genv.find_symbol G area._gObjParentGraphNode = Some bpg ->
    Genv.find_symbol G behavior_data._bhvWaterDroplet = Some bwd ->
    OW.rings m pool la = Some rs -> 0 <= j < OW.NSLOT ->
    OW.rings m' pool la = Some (ObjRing.upd rs i (nth i rs [] ++ [j])) ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (j * OW.OSZ) b z
                                 /\ b <> bcc /\ b <> sb) m m' ->
    ObjCreate.facts m' pool (j * OW.OSZ) (OW.slot_v pool j)
      (ObjDroplet.dtail (ObjCopy.cpa_facts (ObjOrigin.origin_facts li (Vptr bwd Ptrofs.zero) pv))) -> BW lp m'.
  Proof.
    intros m st la fl bpg bwd i rs j m' li pv HI Hla Hfl Hbpg Hbwd R Hj R' U HF.
    refine (bw_spawn lp pool la fl bpg Hpool Hla Hfl Hbpg (fun b => b = bcc \/ b = sb) m m' rs i j
              behavior_data._bhvWaterDroplet bwd _ _
              (bw_inv lp bm bc0 oc0 SafeB go pool la bcc k Hpool Hla Hbcc Hk st0 nb0 X st m HI)
              R Hj R' _ HF (dtail_y _ _ (cpa_y _ _ (origin_y _ _ _))) (ex_eqb _ _ droplet_live) Hbwd).
    - intros b [-> | ->]; [ exists BhvStep.BS._gCurBhvCommand; split; [ left; reflexivity | exact Hbcc ]
                          | exists BhvStep.BS._gRandomSeed16; split; [ right; left; reflexivity | exact Hsb ] ].
    - refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (A & B & C) _.
      split; [ exact A | split; [ exact B | split ] ]; intros E; apply C; [ left | right ]; exact E.
  Qed.
End ROWS.
