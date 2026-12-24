(* ======================================================================= *)
(* ObjRows.v -- the dispatch loop's row keeps for INV_k, by the ghost      *)
(* (GOAL 2 objects, W2, 2026-11-07).                                       *)
(*                                                                         *)
(* ObjInv.INVk m holds a ghost g: a Pobjl memory whose slot k holds the    *)
(* update's start state st0 (GP g := Pobjl g /\ Vo g st0), equal to m off  *)
(* the VM cursor and slot k's VM cells (GR g m: unchanged_on Pfr g m, and  *)
(* nvB scr_b g m).  A row's change of m is FOLLOWED on the ghost:          *)
(*   - a store into m: the same store into g (gr_store: both memories take *)
(*     the same bytes, so GR is kept);                                     *)
(*   - the RNG call (u16 int stores into gRandomSeed16, BhvStep.seed_ch,   *)
(*     M18): the same stores into g (gr_seed);                             *)
(*   - a footprint-only change m -> m1 (SFR'): the                         *)
(*     ghost fol g m1 -- m1 with g's bytes at the cursor and slot k's VM   *)
(*     cells, g's nextblock (fol_gr).                                      *)
(* So each row keep at INV := INV_k follows from the SAME keep at the      *)
(* ghost, INV := GP (t_set ... t_sir): a premise about Pobjl memories      *)
(* (the frame-start memory, VM cells at st0), no longer about the loop's   *)
(* intermediate memories.  The loads a keep reads are the ghost's loads    *)
(* (off the VM cells: fld_chk, vm-checked over the reachable words).       *)
(*                                                                         *)
(* STAGED in Unwired/ with ObjInv / ObjExit until the objects step row     *)
(* uses them.                                                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Generated Require behavior_script behavior_data object_list_processor area.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require BhvStep ClearKeep ObjWorld ObjFamily ObjSelf ObjFrame.
From SM64.Proofs.WMotRRequiresA Require ObjInv ObjExit BhvKeep.
From SM64.Proofs.WMotRRequiresA Require ObjRing ObjMake ObjAlloc ObjCreate ObjOrigin ObjCopy ObjDroplet.
From SM64.Proofs.WMotRRequiresA Require NativeSweep.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.

(* ---------------------------------------------------------------------- *)
(* 1. A store taken by both memories keeps unchanged_on P and nvB Q.      *)
(* ---------------------------------------------------------------------- *)
Lemma setN_agree : forall bl p (c1 c2 : ZMap.t memval) q,
  ZMap.get q c1 = ZMap.get q c2 \/ p <= q < p + Z.of_nat (length bl) ->
  ZMap.get q (Mem.setN bl p c1) = ZMap.get q (Mem.setN bl p c2).
Proof.
  induction bl as [| a bl IH]; intros p c1 c2 q H; cbn [Mem.setN].
  - destruct H as [H | H]; [ exact H | cbn [length] in H; lia ].
  - apply IH. destruct (Z.eq_dec q p) as [-> | Ne].
    + left. rewrite !ZMap.gss. reflexivity.
    + destruct H as [H | H]; [ left; rewrite !ZMap.gso by exact Ne; exact H | right; cbn [length] in H; lia ].
Qed.

Lemma gr_store : forall (P : block -> Z -> Prop) (Q : block -> Prop) g m ch b z v m1,
  Mem.unchanged_on P g m -> BhvStep.nvB Q g m -> Mem.valid_block g b ->
  Mem.store ch m b z v = Some m1 ->
  exists g1, Mem.store ch g b z v = Some g1 /\ Mem.unchanged_on P g1 m1 /\ BhvStep.nvB Q g1 m1.
Proof.
  intros P Q g m ch b z v m1 U (PB & NC) Hv S.
  assert (Vg : Mem.valid_access g ch b z Writable).
  { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ S) as (Hr & Al). split; [ | exact Al ].
    intros o Ho. exact (proj1 (PB b o Cur Writable Hv) (Hr o Ho)). }
  destruct (Mem.valid_access_store g ch b z v Vg) as (g1 & Sg).
  exists g1. split; [ exact Sg | split ].
  - constructor.
    + rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg), (Mem.nextblock_store _ _ _ _ _ _ S).
      exact (Mem.unchanged_on_nextblock _ _ _ U).
    + intros b' o k p HP Hv'. unfold Mem.valid_block in Hv'. rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg) in Hv'.
      split; intros Hp.
      * apply (Mem.perm_store_1 _ _ _ _ _ _ S).
        apply (proj1 (Mem.unchanged_on_perm _ _ _ U b' o k p HP Hv')).
        exact (Mem.perm_store_2 _ _ _ _ _ _ Sg _ _ _ _ Hp).
      * apply (Mem.perm_store_1 _ _ _ _ _ _ Sg).
        apply (proj2 (Mem.unchanged_on_perm _ _ _ U b' o k p HP Hv')).
        exact (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hp).
    + intros b' o HP Hr.
      pose proof (Mem.perm_store_2 _ _ _ _ _ _ Sg _ _ _ _ Hr) as Hr0.
      rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), (Mem.store_mem_contents _ _ _ _ _ _ Sg).
      destruct (peq b' b) as [-> | Ne]; [ rewrite !PMap.gss | rewrite !PMap.gso by exact Ne ].
      * apply setN_agree. left. exact (Mem.unchanged_on_contents _ _ _ U _ _ HP Hr0).
      * exact (Mem.unchanged_on_contents _ _ _ U _ _ HP Hr0).
  - split.
    + intros b' o k p Hb. rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg) in Hb. split; intros Hp.
      * apply (Mem.perm_store_1 _ _ _ _ _ _ Sg). apply (proj1 (PB b' o k p Hb)).
        exact (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hp).
      * apply (Mem.perm_store_1 _ _ _ _ _ _ S). apply (proj2 (PB b' o k p Hb)).
        exact (Mem.perm_store_2 _ _ _ _ _ _ Sg _ _ _ _ Hp).
    + intros b' o Hb Hr Hne. rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg) in Hb.
      pose proof (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hr) as Hr0.
      rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), (Mem.store_mem_contents _ _ _ _ _ _ Sg) in Hne.
      rewrite (Mem.store_mem_contents _ _ _ _ _ _ S).
      destruct (peq b' b) as [-> | Ne]; [ rewrite !PMap.gss in Hne; rewrite !PMap.gss | rewrite !PMap.gso in Hne by exact Ne; rewrite !PMap.gso by exact Ne ].
      * destruct (zle z o) as [L1 | L1];
          [ destruct (zlt o (z + Z.of_nat (length (encode_val ch v)))) as [L2 | L2] | ].
        -- exfalso. apply Hne. apply setN_agree. right. lia.
        -- rewrite Mem.setN_outside in Hne by lia; rewrite Mem.setN_outside in Hne by lia; rewrite Mem.setN_outside by lia. exact (NC b o Hb Hr0 Hne).
        -- rewrite Mem.setN_outside in Hne by lia; rewrite Mem.setN_outside in Hne by lia; rewrite Mem.setN_outside by lia. exact (NC b o Hb Hr0 Hne).
      * exact (NC b' o Hb Hr0 Hne).
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. fol g m1: m1 with g's bytes at block bc and at pool [lo, lo + n),    *)
(*    g's nextblock (m1's permissions below it).                           *)
(* ---------------------------------------------------------------------- *)
Lemma setN_getN_in : forall n lo (cg c1 : ZMap.t memval) o, lo <= o < lo + Z.of_nat n ->
  ZMap.get o (Mem.setN (Mem.getN n lo cg) lo c1) = ZMap.get o cg.
Proof.
  induction n as [| n IH]; intros lo cg c1 o H; [ lia | ].
  cbn [Mem.getN Mem.setN]. destruct (Z.eq_dec o lo) as [-> | Ne].
  - rewrite Mem.setN_outside by lia. apply ZMap.gss.
  - apply IH. lia.
Qed.

Section Fol.
  Variables (g m1 : mem) (pool bc : block) (lo : Z) (n : nat).

  Definition fol_c : PMap.t (ZMap.t memval) :=
    PMap.set pool (Mem.setN (Mem.getN n lo ((Mem.mem_contents g) !! pool)) lo ((Mem.mem_contents m1) !! pool))
      (PMap.set bc ((Mem.mem_contents g) !! bc) (Mem.mem_contents m1)).

  Definition fol : mem.
  Proof.
    refine (Mem.mkmem fol_c (ObjExit.acc_cut (Mem.nextblock g) m1) (Mem.nextblock g) _ _ _).
    - intros b ofs. rewrite ObjExit.acc_cut_get. destruct (plt b (Mem.nextblock g)); [ apply Mem.access_max | exact I ].
    - intros b ofs k H. rewrite ObjExit.acc_cut_get. destruct (plt b (Mem.nextblock g)) as [P | _]; [ contradiction | reflexivity ].
    - intros b. unfold fol_c. rewrite !PMap.gsspec.
      destruct (peq b pool); [ rewrite Mem.setN_default; apply Mem.contents_default | ].
      destruct (peq b bc); apply Mem.contents_default.
  Defined.

  Lemma fol_nb : Mem.nextblock fol = Mem.nextblock g.
  Proof. reflexivity. Qed.

  Lemma fol_perm : forall b o k p, Mem.perm fol b o k p <-> Plt b (Mem.nextblock g) /\ Mem.perm m1 b o k p.
  Proof.
    intros b o k p. unfold Mem.perm, fol. cbn [Mem.mem_access]. rewrite ObjExit.acc_cut_get.
    destruct (plt b (Mem.nextblock g)) as [P | P]; [ tauto | ]. unfold ObjExit.nonef. cbn. tauto.
  Qed.


  Lemma fol_pool_in : forall o, lo <= o < lo + Z.of_nat n ->
    ZMap.get o ((Mem.mem_contents fol) !! pool) = ZMap.get o ((Mem.mem_contents g) !! pool).
  Proof. intros o Ho. unfold fol, fol_c. cbn [Mem.mem_contents]. rewrite PMap.gss. apply setN_getN_in. exact Ho. Qed.

  Lemma fol_pool_out : forall o, ~ (lo <= o < lo + Z.of_nat n) ->
    ZMap.get o ((Mem.mem_contents fol) !! pool) = ZMap.get o ((Mem.mem_contents m1) !! pool).
  Proof.
    intros o Ho. unfold fol, fol_c. cbn [Mem.mem_contents]. rewrite PMap.gss.
    rewrite Mem.setN_outside; [ reflexivity | rewrite Mem.getN_length; lia ].
  Qed.

  Lemma fol_bc : forall (Hpb : pool <> bc) o, ZMap.get o ((Mem.mem_contents fol) !! bc) = ZMap.get o ((Mem.mem_contents g) !! bc).
  Proof.
    intros Hpb o. unfold fol, fol_c. cbn [Mem.mem_contents].
    rewrite PMap.gso by (intro E; exact (Hpb (eq_sym E))). rewrite PMap.gss. reflexivity.
  Qed.

  Lemma fol_other : forall b o, b <> pool -> b <> bc ->
    ZMap.get o ((Mem.mem_contents fol) !! b) = ZMap.get o ((Mem.mem_contents m1) !! b).
  Proof.
    intros b o H1 H2. unfold fol, fol_c. cbn [Mem.mem_contents].
    rewrite PMap.gso by exact H1. rewrite PMap.gso by exact H2. reflexivity.
  Qed.
End Fol.

(* ---------------------------------------------------------------------- *)
(* 3. The field cells the keeps read are off the VM cells (vm-checked over *)
(*    the reachable words).                                               *)
(* ---------------------------------------------------------------------- *)
Definition fsafe (f : Z) : bool := (f <=? 80) || (92 <=? f).

(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma fld_chk :
  forallb (fun st =>
    (negb (existsb (Z.eqb (opc st)) [15; 17; 13; 52]) || fsafe (byte2 (w0 st)))
    && (negb (opc st =? 51) || (byte2 (w0 st) <=? 80))
    && (negb (opc st =? 31) || (fsafe (byte3 (w0 st)) && fsafe (byte4 (w0 st))))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fld_of : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w ->
  (negb (existsb (Z.eqb (Z.shiftr w 24)) [15; 17; 13; 52]) || fsafe (byte2 w))
  && (negb (Z.shiftr w 24 =? 51) || (byte2 w <=? 80))
  && (negb (Z.shiftr w 24 =? 31) || (fsafe (byte3 w) && fsafe (byte4 w))) = true.
Proof.
  intros st w Hst Hw. pose proof fld_chk as A. rewrite forallb_forall in A. specialize (A st Hst).
  unfold opc, w0 in A. rewrite Hw in A. exact A.
Qed.

(* ADD_FLOAT's and SUM_FLOAT's stored field (PERF TRAP: stated inline) *)
Lemma fld80_chk : forallb (fun st =>
    if existsb (Z.eqb (opc st)) [13; 31] then byte2 (w0 st) <=? 80 else true) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma byte_nn : forall w k, 0 <= Z.land (Z.shiftr w k) 255.
Proof. intros w k. apply Z.land_nonneg. right. lia. Qed.

Lemma fsafe_rng : forall f, fsafe f = true -> 0 <= f -> forall oc (ch : memory_chunk), size_chunk ch <= 4 ->
  oc + 136 + 4 * f + size_chunk ch <= oc + OW.O_CMD \/ oc + OW.O_STK + 34 <= oc + 136 + 4 * f.
Proof.
  intros f Hf H0 oc ch Hc. unfold fsafe, OW.O_CMD, OW.O_STK in *.
  apply orb_true_iff in Hf as [Hf | Hf]; apply Z.leb_le in Hf; [ left | right ]; lia.
Qed.

Lemma fld2 : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w ->
  existsb (Z.eqb (Z.shiftr w 24)) [15; 17; 13; 52] = true ->
  forall oc (ch : memory_chunk), size_chunk ch <= 4 ->
  oc + 136 + 4 * byte2 w + size_chunk ch <= oc + OW.O_CMD \/ oc + OW.O_STK + 34 <= oc + 136 + 4 * byte2 w.
Proof.
  intros st w Hst Hw Ho. pose proof (fld_of st w Hst Hw) as A. rewrite Ho in A. cbn [negb orb] in A.
  apply andb_prop in A as [A _]. apply andb_prop in A as [A _].
  apply fsafe_rng; [ exact A | apply byte_nn ].
Qed.

Lemma fld51 : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 51 ->
  byte2 w <= 80.
Proof.
  intros st w Hst Hw Ho. pose proof (fld_of st w Hst Hw) as A. rewrite Ho in A.
  change (existsb (Z.eqb 51) [15; 17; 13; 52]) with false in A. change (51 =? 51) with true in A.
  change (51 =? 31) with false in A. cbn [negb orb andb] in A.
  apply andb_prop in A as [A _]. apply Z.leb_le. exact A.
Qed.

Lemma fld31 : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 31 ->
  forall oc (ch : memory_chunk), size_chunk ch <= 4 ->
  (oc + 136 + 4 * byte3 w + size_chunk ch <= oc + OW.O_CMD \/ oc + OW.O_STK + 34 <= oc + 136 + 4 * byte3 w)
  /\ (oc + 136 + 4 * byte4 w + size_chunk ch <= oc + OW.O_CMD \/ oc + OW.O_STK + 34 <= oc + 136 + 4 * byte4 w).
Proof.
  intros st w Hst Hw Ho oc ch Hc. pose proof (fld_of st w Hst Hw) as A. rewrite Ho in A.
  change (existsb (Z.eqb 31) [15; 17; 13; 52]) with false in A. change (31 =? 51) with false in A.
  change (31 =? 31) with true in A. cbn [negb orb andb] in A. apply andb_prop in A as [A3 A4].
  split; (apply fsafe_rng; [ assumption | unfold byte3, byte4; apply Z.land_nonneg; right; lia | exact Hc ]).
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. The keeps for INV_k from the keeps for the ghost.                    *)
(* ---------------------------------------------------------------------- *)
(* the cannon's word 7 is SET_HOME, its word 14 END_LOOP *)
Lemma sL_op' : forall st w, st = ObjInv.sL -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 45.
Proof. intros st w -> Hw. exact (ObjInv.sL_op w Hw). Qed.

Lemma c14_op : forall st w, word_at (v_s st) (v_i st) = Some w -> v_s st = OW.CANS -> v_i st = 14%nat ->
  Z.shiftr w 24 = 9.
Proof.
  intros st w Hw Es E14. rewrite Es, E14 in Hw. destruct ObjInv.c14_word as (w' & Hw' & Eo).
  rewrite Hw in Hw'. injection Hw' as <-. exact Eo.
Qed.

Section Rows.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation MWF := (MWF_real lp bm bc0 oc0 SafeB).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  Variables (go pool : block) (oc : Z) (bcc sb : block).
  Hypothesis Hgo : Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Hypothesis Hsb : Genv.find_symbol G BhvStep.BS._gRandomSeed16 = Some sb.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.

  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Notation scr := (BhvStep.scr_b lp).
  Notation cur := (BhvStep.cur go pool oc).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Psd := (BhvStep.Psd sb).

  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).
  Notation HL := (ObjInv.HLk st0 pool oc).

  (* the ghost: Pobjl with slot k at st0, and the step's own fact X *)
  Definition GP (g : mem) : Prop := Pobjl g /\ Vo g st0 /\ X g.
  (* the ghost keeps, state-indexed: at every state (GPi), or outside the
     pole window (GPn: SET_INT and SET_HITBOX, whose window case is PROVED
     here, t_set / t_hb) *)
  Notation GPi := (fun _ : vst => GP).
  Definition GPn (s : vst) (g : mem) : Prop := ~ ObjInv.Wp s /\ GP g.
  Notation GPs := (ObjInv.GPs lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation okA := (ObjInv.okA st0).
  Notation GPL := (ObjInv.GPL lp bm bc0 oc0 SafeB pool oc X).
  Notation GP8 := (ObjInv.GP8 lp bm bc0 oc0 SafeB pool oc X).
  (* 2026-11-09, the cannon's trajectory (ObjInv's kinds): past its
     prologue the ghost is RE-ANCHORED at ObjInv.sL (GPL; t_addf at word 6,
     anc_keep), past SET_HOME at ObjInv.s8 (GP8; t_home at word 7,
     home8_keep).  GPx: the ghost of a one-command keep at state s, the
     start-state ghost (in st0's region, okA) or the s8 one (the keeps at
     GP8 are the same premises at start state s8, ObjStep: gk_8).  At sL
     only SET_HOME runs, at word 14 only END_LOOP *)
  Definition GPx (s : vst) (g : mem) : Prop :=
    (okA s /\ GP g) \/ (v_s st0 = OW.CANS /\ ObjInv.R8n s /\ GP8 g).
  Definition GPxn (s : vst) (g : mem) : Prop := ~ ObjInv.Wp s /\ GPx s g.
  Notation GP8i := (fun _ : vst => GP8).
  Definition GP8n (s : vst) (g : mem) : Prop := ~ ObjInv.Wp s /\ GP8 g.
  Definition GPc (s : vst) (g : mem) : Prop := ~ ObjInv.inP s /\ GP g.
  (* ghost and real memory: equal off the cursor and slot k's VM cells *)
  Definition GR (g m : mem) : Prop :=
    Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.

  Lemma inv_fin_s : forall s, (ObjInv.inP s -> ObjInv.inP st0) ->
    forall m m1 g1, Ple nb0 (Mem.nextblock m) -> Ple (Mem.nextblock m) (Mem.nextblock m1) ->
    cur m1 -> GPs s g1 -> GR g1 m1 -> HL s m1 -> INV s m1.
  Proof.
    intros s Hcp m m1 g1 Hn L Hc HG (Hgn & U & NV) Hh.
    split; [ exact (Ple_trans _ _ _ Hn L) | split; [ exact Hc | split; [ exact Hcp | split; [ exact Hh | ] ] ] ].
    exists g1. exact (conj HG (conj Hgn (conj U NV))).
  Qed.

  Lemma inv_fin : forall s, (ObjInv.inP s -> ObjInv.inP st0) -> okA s ->
    forall m m1 g1, Ple nb0 (Mem.nextblock m) -> Ple (Mem.nextblock m) (Mem.nextblock m1) ->
    cur m1 -> GP g1 -> GR g1 m1 -> HL s m1 -> INV s m1.
  Proof. intros s Hcp Ho m m1 g1 Hn L Hc HG. exact (inv_fin_s s Hcp m m1 g1 Hn L Hc (or_introl (conj Ho HG))). Qed.

  Lemma inv_finx : forall s, (ObjInv.inP s -> ObjInv.inP st0) ->
    forall m m1 g1, Ple nb0 (Mem.nextblock m) -> Ple (Mem.nextblock m) (Mem.nextblock m1) ->
    cur m1 -> GPx s g1 -> GR g1 m1 -> HL s m1 -> INV s m1.
  Proof.
    intros s Hcp m m1 g1 Hn L Hc HG Hgr Hh. refine (inv_fin_s s Hcp m m1 g1 Hn L Hc _ Hgr Hh).
    destruct HG as [HG | (E & R & HG)]; [ left; exact HG | right; right; right; left; exact (conj E (conj R HG)) ].
  Qed.

  (* a symbol's block is valid in the ghost (MWF's nextblock bound; as ObjInv.sym_valid) *)
  Lemma sym_v : forall g id b, GP g -> Genv.find_symbol G id = Some b -> Mem.valid_block g b.
  Proof.
    intros g id b ((Hok & _) & _) Hs. pose proof Hok as (_ & _ & HM).
    pose proof HM as ((_ & _ & _ & _ & _ & _ & _ & Hgn) & _).
    pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Mem.valid_block, Plt, Ple in *. lia.
  Qed.

  Lemma gx_valid : forall s g id b, GPx s g -> Genv.find_symbol G id = Some b -> Mem.valid_block g b.
  Proof.
    intros s g id b [(_ & HG) | (_ & _ & HP & _)] Hs; [ exact (sym_v g id b HG Hs) | ].
    exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id b HP Hs).
  Qed.

  Lemma gr_st : forall g m ch z v m1, GR g m -> Mem.valid_block g pool ->
    Mem.store ch m pool z v = Some m1 ->
    exists g1, Mem.store ch g pool z v = Some g1 /\ GR g1 m1 /\ Mem.valid_block g1 pool.
  Proof.
    intros g m ch z v m1 (Hn & U & NV) Hv S.
    destruct (gr_store _ _ g m ch pool z v m1 U NV Hv S) as (g1 & Sg & U1 & NV1).
    exists g1. split; [ exact Sg | split; [ | exact (Mem.store_valid_block_1 _ _ _ _ _ _ Sg _ Hv) ] ].
    split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact Hn | exact (conj U1 NV1) ].
  Qed.

  Lemma cur_st : forall m ch z v m1, cur m -> Mem.store ch m pool z v = Some m1 -> cur m1.
  Proof.
    unfold BhvStep.cur. intros m ch z v m1 Hc S.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hc | left; exact (fun E => Hpg (eq_sym E)) ].
  Qed.

  Lemma nb_st : forall m ch z v m1, Mem.store ch m pool z v = Some m1 -> Ple (Mem.nextblock m) (Mem.nextblock m1).
  Proof. intros m ch z v m1 S. rewrite (Mem.nextblock_store _ _ _ _ _ _ S). apply Ple_refl. Qed.

  (* a load off the VM cells reads the ghost's value *)
  Lemma ld_gr : forall g m ch z, GR g m -> Mem.valid_block g pool ->
    (z + size_chunk ch <= oc + OW.O_CMD \/ oc + OW.O_STK + 34 <= z) ->
    Mem.load ch m pool z = Mem.load ch g pool z.
  Proof.
    intros g m ch z (_ & U & _) Hv Hz. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Hv).
    intros i Hi. unfold BhvStep.Pfr. split; [ exact (fun E => Hbp (eq_sym E)) | intros (_ & Hi'); lia ].
  Qed.

  Ltac ginv H m := destruct H as (Hn & Hc & Hcp & Hhl & g & HGs & Hgn & U & NV);
    assert (Hgr : GR g m) by exact (conj Hgn (conj U NV)); clear Hgn U NV.
  (* INV_k's lid clause at a same-state command other than CALL_NATIVE /
     BEGIN_LOOP / END_LOOP (ObjInv.hl_same) *)
  Ltac ghl st w m Hst HQ Hw Ho Hhl :=
    assert (Hh : forall m', HL st m');
    [ intros m'; apply (ObjInv.hl_same st0 pool oc st w m m' Hst HQ Hw); [ rewrite Ho; reflexivity | exact Hhl ] | ].
  (* a command other than SET_INT / SET_HITBOX / CALL_NATIVE is never run in
     the pole window (ObjInv.W_not): there the ghost is GP *)
  (* nor SET_HOME (sL's) or END_LOOP (word 14's): there the ghost is GPx *)
  Ltac gout_ HGs g st w Hst Hw Ho :=
    assert (HG : GPx st g) by (destruct HGs as [HG | [(Hwp & _) | [(Ec & Es & _) | [(Ec & Hr & HG) | (Ec & Es & E14 & _)]]]];
      [ left; exact HG | exfalso; exact (ObjInv.W_not st w _ Hst Hwp Hw Ho ltac:(lia) ltac:(lia) ltac:(lia))
      | exfalso; pose proof (sL_op' st w Es Hw) as Eo; rewrite Ho in Eo; discriminate Eo
      | right; exact (conj Ec (conj Hr HG))
      | exfalso; pose proof (c14_op st w Hw Es E14) as Eo; rewrite Ho in Eo; discriminate Eo ]);
    clear HGs; assert (Hv : Mem.valid_block g pool) by exact (gx_valid st g _ _ HG Hpool).
  (* the same outside the pole window, for SET_INT / SET_HITBOX *)
  Ltac gnw HGs g st w Hw Ho Hnw :=
    assert (HG : GPx st g) by (destruct HGs as [HG | [(Hwp & _) | [(Ec & Es & _) | [(Ec & Hr & HG) | (Ec & Es & E14 & _)]]]];
      [ left; exact HG | exfalso; exact (Hnw Hwp)
      | exfalso; pose proof (sL_op' st w Es Hw) as Eo; rewrite Ho in Eo; discriminate Eo
      | right; exact (conj Ec (conj Hr HG))
      | exfalso; pose proof (c14_op st w Hw Es E14) as Eo; rewrite Ho in Eo; discriminate Eo ]).

  (* ---- the one-store keeps ---- *)
  (* SET_INT: in the pole window it is SET_INT(oInteractType, INTERACT_POLE)
     (ObjInv.W_ops), a store into the relaxed cells (PROVED: win_keep) *)
  Lemma t_set : BhvStep.set_keep pool oc GPxn Qk -> BhvStep.set_keep pool oc INV Qk.
  Proof.
    intros K m st w m1 HI Hst HQ Hw Ho S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl.
    assert (Hv : Mem.valid_block g pool) by exact (ObjInv.gps_valid lp bm bc0 oc0 SafeB pool oc st0 X st g _ _ HGs Hpool).
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    destruct (ObjInv.Wp_dec st) as [Hwp | Hnw].
    - destruct (ObjInv.W_ops st w Hst Hwp Hw) as [(_ & E2 & E3) | [E | E]];
        [ | rewrite Ho in E; discriminate E .. ].
      rewrite E2, E3 in Sg.
      destruct (ObjInv.rc_store pool oc g Mint32 _ _ g1 Sg ltac:(left; cbn [size_chunk]; lia)) as (U1 & N1).
      refine (inv_fin_s st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (or_intror (or_introl (conj Hwp _))) Hgr1 (Hh _)).
      refine (ObjInv.win_keep lp bm bc0 oc0 SafeB pool oc st0 X st g g1 Hwp HGs U1 N1 _).
      right. replace (oc + 304) with (oc + 136 + 4 * 42) by lia.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Sg). reflexivity.
    - gnw HGs g st w Hw Ho Hnw.
      destruct (K g st w g1 (conj Hnw HG) Hst HQ Hw Ho Sg) as (_ & HG1).
      exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) HG1 Hgr1 (Hh _)).
  Qed.

  Lemma t_setf : BhvStep.setf_keep pool oc GPx Qk -> BhvStep.setf_keep pool oc INV Qk.
  Proof.
    intros K m st w m1 HI Hst HQ Hw Ho S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w g1 HG Hst HQ Hw Ho Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_addi : BhvStep.addi_keep pool oc GPx Qk -> BhvStep.addi_keep pool oc INV Qk.
  Proof.
    intros K m st w old m1 HI Hst HQ Hw Ho L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m _ _ Hgr Hv (fld2 st w Hst Hw ltac:(rewrite Ho; reflexivity) oc Mint32 ltac:(cbn; lia))) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w old g1 HG Hst HQ Hw Ho L Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_ori : BhvStep.ori_keep pool oc GPx Qk -> BhvStep.ori_keep pool oc INV Qk.
  Proof.
    intros K m st w old m1 HI Hst HQ Hw Ho L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m _ _ Hgr Hv (fld2 st w Hst Hw ltac:(rewrite Ho; reflexivity) oc Mint32 ltac:(cbn; lia))) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w old g1 HG Hst HQ Hw Ho L Sg) Hgr1 (Hh _)).
  Qed.

  (* ADD_FLOAT (2026-11-09).  Outside the cannon: the ghost keep (asked
     outside the prologue, GPc; it is FALSE at a phantom ghost inside it).
     The cannon's ADD_FLOAT is its prologue's (word 6, ObjInv.can_op /
     P_addf), and the update started in the prologue (INV_k's clause), so
     the ghost is GP with slot k at its lid's y (obj_w's can_traj, class
     0): the ghost is RE-ANCHORED at sL, slot k dropped to lid - 340
     (anc_keep, PROVED in ObjAnchor for the objects step's ghost facts) *)
  Definition anc_keep : Prop := forall g m m1 w old, GP g -> ObjInv.inP st0 -> GR g m ->
    word_at OW.CANS 6 = Some w ->
    Mem.load Mfloat32 g pool (oc + 136 + 4 * 7) = Some (Vsingle old) ->
    Mem.store Mfloat32 m pool (oc + 136 + 4 * 7) (Vsingle (Float32.add old (BhvStep.f32_of w))) = Some m1 ->
    exists g1, GPL g1 /\ GR g1 m1.

  Lemma sL_nP : ~ ObjInv.inP ObjInv.sL.
  Proof. intros (_ & H). cbn in H. lia. Qed.

  Lemma t_addf : BhvStep.addf_keep pool oc GPc Qk -> anc_keep -> BhvStep.addf_keep pool oc INV Qk.
  Proof.
    intros K A m st w old m1 HI Hst HQ Hw Ho L S l st' Hl Hin'. ginv HI m. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m _ _ Hgr Hv (fld2 st w Hst Hw ltac:(rewrite Ho; reflexivity) oc Mfloat32 ltac:(cbn; lia))) in L.
    destruct (ObjInv.inP_dec st) as [Hp | Hnp].
    - (* the cannon's word 6: the ghost re-anchored at sL *)
      destruct HG as [(_ & HG) | (_ & (_ & H8 & _) & _)]; [ | exfalso; destruct Hp as (_ & Hp); lia ].
      destruct (ObjInv.P_addf st w Hst Hp Hw Ho) as (Ei & Eb & _ & Es).
      rewrite Es in Hl. injection Hl as <-. destruct Hin' as [<- | []].
      pose proof Hp as (Ec & _). rewrite Ec, Ei in Hw. rewrite Eb in L, S.
      pose proof (Hcp Hp) as Hp0.
      destruct (A g m m1 w old HG Hp0 Hgr Hw L S) as (g1 & HG1 & Hgr1).
      refine (inv_fin_s ObjInv.sL (fun H => False_ind _ (sL_nP H)) m m1 g1 Hn (nb_st _ _ _ _ _ S)
                (cur_st _ _ _ _ _ Hc S) _ Hgr1 (ObjInv.hl_can st0 pool oc _ m1 (proj1 Hp0))).
      right; right; left. exact (conj (proj1 Hp0) (conj eq_refl HG1)).
    - (* not the cannon: its ADD_FLOAT is inside the prologue *)
      destruct (Pos.eq_dec (v_s st0) OW.CANS) as [Ec | Nc].
      { exfalso. apply Hnp.
        assert (Es : v_s st = OW.CANS) by exact (ObjInv.Qk_can st0 st HQ Ec).
        exact (proj2 (proj2 (ObjInv.can_op st Hst Es) w Hw) Ho). }
      destruct HG as [(_ & HG) | (E & _)]; [ | exfalso; exact (Nc E) ].
      destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
      destruct (K g st w old g1 (conj Hnp HG) Hst HQ Hw Ho L Sg l st' Hl Hin') as (Hnp' & HG1).
      exact (inv_finx st' (fun H => False_ind _ (Hnp' H)) m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S)
               (or_introl (conj (fun E => False_ind _ (Nc E)) HG1)) Hgr1
               (ObjInv.hl_nop st0 pool oc st w st' m1 Hst HQ Hw ltac:(rewrite Ho; reflexivity))).
  Qed.

  Lemma t_sumf : BhvStep.sumf_keep pool oc GPx Qk -> BhvStep.sumf_keep pool oc INV Qk.
  Proof.
    intros K m st w a1 a2 m1 HI Hst HQ Hw Ho L1 L2 S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (fld31 st w Hst Hw Ho oc Mfloat32 ltac:(cbn; lia)) as (R3 & R4).
    rewrite (ld_gr g m _ _ Hgr Hv R3) in L1. rewrite (ld_gr g m _ _ Hgr Hv R4) in L2.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w a1 a2 g1 HG Hst HQ Hw Ho L1 L2 Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_deact : BhvStep.deact_keep pool oc GPx Qk -> BhvStep.deact_keep pool oc INV Qk.
  Proof.
    intros K m st w m1 HI Hst HQ Hw Ho S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w g1 HG Hst HQ Hw Ho Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_sit : BhvStep.sit_keep pool oc GPx Qk -> BhvStep.sit_keep pool oc INV Qk.
  Proof.
    intros K m st w a m1 HI Hst HQ Hw Ho Ha S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w a g1 HG Hst HQ Hw Ho Ha Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_atex : BhvStep.atex_keep pool oc GPx Qk -> BhvStep.atex_keep pool oc INV Qk.
  Proof.
    intros K m st w old m1 HI Hst HQ Hw Ho L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m _ _ Hgr Hv (fld2 st w Hst Hw ltac:(rewrite Ho; reflexivity) oc Mint32 ltac:(cbn; lia))) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w old g1 HG Hst HQ Hw Ho L Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_bb : BhvStep.bb_keep pool oc GPx Qk -> BhvStep.bb_keep pool oc INV Qk.
  Proof.
    intros K m st w old m1 HI Hst HQ Hw Ho L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m Mint16signed (oc + 2) Hgr Hv ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w old g1 HG Hst HQ Hw Ho L Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_dr : BhvStep.dr_keep pool oc GPx Qk -> BhvStep.dr_keep pool oc INV Qk.
  Proof.
    intros K m st w old m1 HI Hst HQ Hw Ho L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    rewrite (ld_gr g m Mint16signed (oc + 2) Hgr Hv ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w old g1 HG Hst HQ Hw Ho L Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_la : BhvStep.la_keep lp pool oc GPx Qk -> BhvStep.la_keep lp pool oc INV Qk.
  Proof.
    intros K m st w ta oa bt m1 HI Hst HQ Hw Ho Hn1 Ht S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w ta oa bt g1 HG Hst HQ Hw Ho Hn1 Ht Sg) Hgr1 (Hh _)).
  Qed.

  Lemma t_lcd : BhvStep.lcd_keep lp pool oc GPx Qk -> BhvStep.lcd_keep lp pool oc INV Qk.
  Proof.
    intros K m st w ta oa bt m1 HI Hst HQ Hw Ho Hn1 Ht S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w ta oa bt g1 HG Hst HQ Hw Ho Hn1 Ht Sg) Hgr1 (Hh _)).
  Qed.

  (* ---- the multi-store keeps ---- *)
  (* SET_HITBOX: in the pole window its two stores are the relaxed hitbox
     cells (PROVED: win_keep) *)
  Lemma t_hb : BhvStep.hb_keep pool oc GPxn Qk -> BhvStep.hb_keep pool oc INV Qk.
  Proof.
    intros K m st w z m1 m2 HI Hst HQ Hw Ho Hz S1 S2. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl.
    assert (Hv : Mem.valid_block g pool) by exact (ObjInv.gps_valid lp bm bc0 oc0 SafeB pool oc st0 X st g _ _ HGs Hpool).
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S1) as (g1 & Sg1 & Hgr1 & Hv1).
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S2) as (g2 & Sg2 & Hgr2 & _).
    assert (Nb : Ple (Mem.nextblock m) (Mem.nextblock m2))
      by exact (Ple_trans _ _ _ (nb_st _ _ _ _ _ S1) (nb_st _ _ _ _ _ S2)).
    assert (Cu : cur m2) by exact (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ Hc S1) S2).
    destruct (ObjInv.Wp_dec st) as [Hwp | Hnw].
    - destruct (ObjInv.rc_store pool oc g Mfloat32 _ _ g1 Sg1 ltac:(right; cbn [size_chunk]; lia)) as (U1 & N1).
      destruct (ObjInv.rc_store pool oc g1 Mfloat32 _ _ g2 Sg2 ltac:(right; cbn [size_chunk]; lia)) as (U2 & N2).
      refine (inv_fin_s st Hcp m m2 g2 Hn Nb Cu (or_intror (or_introl (conj Hwp _))) Hgr2 (Hh _)).
      refine (ObjInv.win_keep lp bm bc0 oc0 SafeB pool oc st0 X st g g2 Hwp HGs
                (Mem.unchanged_on_trans _ _ _ _ U1 U2) (eq_trans N2 N1) _).
      left. rewrite (Mem.load_store_other _ _ _ _ _ _ Sg2) by (right; left; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Sg1) by (right; left; cbn [size_chunk]; lia). reflexivity.
    - gnw HGs g st w Hw Ho Hnw.
      destruct (K g st w z g1 g2 (conj Hnw HG) Hst HQ Hw Ho Hz Sg1 Sg2) as (_ & HG2).
      exact (inv_finx st Hcp m m2 g2 Hn Nb Cu HG2 Hgr2 (Hh _)).
  Qed.

  Lemma t_hbo : BhvStep.hbo_keep pool oc GPx Qk -> BhvStep.hbo_keep pool oc INV Qk.
  Proof.
    intros K m st w z z2 m1 m2 m3 HI Hst HQ Hw Ho Hz Hz2 S1 S2 S3. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S1) as (g1 & Sg1 & Hgr1 & Hv1).
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S2) as (g2 & Sg2 & Hgr2 & Hv2).
    destruct (gr_st _ _ _ _ _ _ Hgr2 Hv2 S3) as (g3 & Sg3 & Hgr3 & _).
    exact (inv_finx st Hcp m m3 g3 Hn (Ple_trans _ _ _ (Ple_trans _ _ _ (nb_st _ _ _ _ _ S1) (nb_st _ _ _ _ _ S2)) (nb_st _ _ _ _ _ S3))
             (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ Hc S1) S2) S3)
             (K g st w z z2 g1 g2 g3 HG Hst HQ Hw Ho Hz Hz2 Sg1 Sg2 Sg3) Hgr3 (Hh _)).
  Qed.

  (* SET_HOME (2026-11-09).  Outside the cannon: the ghost keep (ObjStep,
     PROVED: the slot runs no cannon, the trajectory pin is vacuous).  The
     cannon's SET_HOME is sL's (ObjInv.can_op); there the ghost is the
     re-anchored one (GPL), or the start-state ghost of an update started
     at word 7 (st0 = sL, so GPL too): it is RE-ANCHORED at s8 (oHome :=
     oPos, home8_keep, PROVED in ObjHome) *)
  Definition home8_keep : Prop := forall g m f1 f2 f3 m1 m2 m3, GPL g -> GR g m ->
    Mem.load Mfloat32 m pool (oc + 136 + 4 * 6) = Some (Vsingle f1) ->
    Mem.store Mfloat32 m pool (oc + 136 + 4 * 55) (Vsingle f1) = Some m1 ->
    Mem.load Mfloat32 m1 pool (oc + 136 + 4 * 7) = Some (Vsingle f2) ->
    Mem.store Mfloat32 m1 pool (oc + 136 + 4 * 56) (Vsingle f2) = Some m2 ->
    Mem.load Mfloat32 m2 pool (oc + 136 + 4 * 8) = Some (Vsingle f3) ->
    Mem.store Mfloat32 m2 pool (oc + 136 + 4 * 57) (Vsingle f3) = Some m3 ->
    exists g8, GP8 g8 /\ GR g8 m3.

  Lemma creg1 : forall s, ObjInv.creg s = 1%nat -> v_i s = 7%nat.
  Proof.
    intros s E. unfold ObjInv.creg in E.
    destruct (Nat.leb_spec (v_i s) 6); [ discriminate E | ].
    destruct (Nat.eqb_spec (v_i s) 7); [ assumption | discriminate E ].
  Qed.

  (* SET_HOME copies oPos to oHome: a lid position becomes a lid home *)
  Lemma home_lid : forall m x y z f1 f2 f3 m1 m2 m3, In (x, y, z) OW.cannon_lid_xyz ->
    Mem.load Mfloat32 m pool (oc + WMotRWorld.O_POSX) = Some (WMotRWorld.f32z x) ->
    Mem.load Mfloat32 m pool (oc + WMotRWorld.O_POSY) = Some (WMotRWorld.f32z y) ->
    Mem.load Mfloat32 m pool (oc + WMotRWorld.O_POSZ) = Some (WMotRWorld.f32z z) ->
    Mem.load Mfloat32 m pool (oc + 136 + 4 * 6) = Some (Vsingle f1) ->
    Mem.store Mfloat32 m pool (oc + 136 + 4 * 55) (Vsingle f1) = Some m1 ->
    Mem.load Mfloat32 m1 pool (oc + 136 + 4 * 7) = Some (Vsingle f2) ->
    Mem.store Mfloat32 m1 pool (oc + 136 + 4 * 56) (Vsingle f2) = Some m2 ->
    Mem.load Mfloat32 m2 pool (oc + 136 + 4 * 8) = Some (Vsingle f3) ->
    Mem.store Mfloat32 m2 pool (oc + 136 + 4 * 57) (Vsingle f3) = Some m3 ->
    OW.lid_home m3 pool oc.
  Proof.
    intros m x y z f1 f2 f3 m1 m2 m3 Hin P1 P2 P3 L1 S1 L2 S2 L3 S3.
    assert (E1 : oc + WMotRWorld.O_POSX = oc + 136 + 4 * 6) by (unfold WMotRWorld.O_POSX, WMotRWorld.RAW_OFF; lia).
    assert (E2 : oc + WMotRWorld.O_POSY = oc + 136 + 4 * 7) by (unfold WMotRWorld.O_POSY, WMotRWorld.RAW_OFF; lia).
    assert (E3 : oc + WMotRWorld.O_POSZ = oc + 136 + 4 * 8) by (unfold WMotRWorld.O_POSZ, WMotRWorld.RAW_OFF; lia).
    rewrite E1, L1 in P1. rewrite E2 in P2. rewrite E3 in P3.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S1) in L2 by (right; cbn [size_chunk]; lia). rewrite L2 in P2.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S2) in L3 by (right; cbn [size_chunk]; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S1) in L3 by (right; cbn [size_chunk]; lia). rewrite L3 in P3.
    exists x, y, z. split; [ exact Hin | ].
    assert (H1 : oc + OW.O_HOMEX = oc + 136 + 4 * 55) by (unfold OW.O_HOMEX, WMotRWorld.RAW_OFF; lia).
    assert (H2 : oc + OW.O_HOMEY = oc + 136 + 4 * 56) by (unfold OW.O_HOMEY, WMotRWorld.RAW_OFF; lia).
    assert (H3 : oc + OW.O_HOMEZ = oc + 136 + 4 * 57) by (unfold OW.O_HOMEZ, WMotRWorld.RAW_OFF; lia).
    unfold OW.can_home. rewrite H1, H2, H3. split; [ | split ].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ S1). exact P1.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ S2). exact P2.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S3). exact P3.
  Qed.

  (* the lid's position, while its update started at or before SET_HOME
     (word 4): obj_w's lid row (ObjWorld.LID_ROW) at the ghost's cursor *)
  Definition lidp_keep : Prop := forall g, GP g -> v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat ->
    OW.lid_pos g pool oc.

  Lemma t_home : In st0 vm_tab ->
    (v_s st0 <> OW.CANS -> (v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> BhvStep.home_keep pool oc GPi Qk) ->
    home8_keep -> lidp_keep -> BhvStep.home_keep pool oc INV Qk.
  Proof.
    intros H0 K KH KL m st w f1 f2 f3 m1 m2 m3 HI Hst HQ Hw Ho L1 S1 L2 S2 L3 S3 l st' Hl Hin. ginv HI m.
    assert (Nb : Ple (Mem.nextblock m) (Mem.nextblock m3))
      by exact (Ple_trans _ _ _ (Ple_trans _ _ _ (nb_st _ _ _ _ _ S1) (nb_st _ _ _ _ _ S2)) (nb_st _ _ _ _ _ S3)).
    assert (Cu : cur m3) by exact (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ Hc S1) S2) S3).
    destruct (Pos.eq_dec (v_s st0) OW.CANS) as [Ec | Nc].
    - (* the cannon: SET_HOME at sL, the ghost re-anchored at s8 *)
      assert (Es : v_s st = OW.CANS) by exact (ObjInv.Qk_can st0 st HQ Ec).
      pose proof (proj1 (proj2 (ObjInv.can_op st Hst Es) w Hw) Ho) as EsL. subst st.
      pose proof (ObjInv.sL_succ l st' Hl Hin) as ->.
      assert (HL : GPL g).
      { destruct HGs as [(Hoa & HG) | [(Hwp & _) | [(_ & _ & HG) | [(_ & (_ & H8 & _) & _) | (_ & _ & E14 & _)]]]].
        - destruct (Hoa Ec) as (Er & _). pose proof (creg1 st0 (eq_sym Er)) as E7.
          pose proof (proj1 (ObjInv.can_op st0 H0 Ec) E7) as E0. rewrite E0 in HG. exact HG.
        - exfalso. destruct Hwp as (Ew & _). vm_compute in Ew. discriminate Ew.
        - exact HG.
        - exfalso. cbn in H8. lia.
        - exfalso. cbn in E14. discriminate E14. }
      destruct (KH g m f1 f2 f3 m1 m2 m3 HL Hgr L1 S1 L2 S2 L3 S3) as (g8 & HG8 & Hgr8).
      refine (inv_fin_s ObjInv.s8 _ m m3 g8 Hn Nb Cu _ Hgr8 (ObjInv.hl_can st0 pool oc _ m3 Ec)).
      + intros (_ & H8). cbn in H8. lia.
      + right; right; right; left. exact (conj Ec (conj ObjInv.s8_R8n HG8)).
    - (* any other script: the ghost keep *)
      assert (HG : GPx st g) by (destruct HGs as [HG | [(Hwp & _) | [(Ec & _) | [(Ec & _) | (Ec & _)]]]];
        [ left; exact HG | exfalso; exact (ObjInv.W_not st w _ Hst Hwp Hw Ho ltac:(lia) ltac:(lia) ltac:(lia))
        | exfalso; exact (Nc Ec) .. ]).
      clear HGs. assert (Hv : Mem.valid_block g pool) by exact (gx_valid st g _ _ HG Hpool).
      destruct HG as [(_ & HG) | (E & _)]; [ | exfalso; exact (Nc E) ].
      (* the lid's SET_HOME is word 4: its update started at or before it *)
      assert (L0 : v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat).
      { intros E. destruct (Hhl E) as (H1 & _). apply H1.
        pose proof (ObjInv.hl_lid st0 st HQ E) as El.
        destruct (ObjInv.lid_facts st Hst El) as (_ & (w' & Hw' & _ & F2 & _) & _).
        rewrite Hw in Hw'. injection Hw' as <-. rewrite (F2 Ho). lia. }
      (* INV_k's lid clause: oHome := oPos, a lid position *)
      assert (Hh : HL st' m3).
      { intros E. pose proof (ObjInv.hl_lid st0 st HQ E) as El.
        destruct (ObjInv.lid_facts st Hst El) as (_ & _ & Sc).
        destruct (Sc l st' Hl Hin) as (_ & S1' & _).
        destruct (Hhl E) as (H1 & _).
        split; [ intros A; exact (H1 (S1' A)) | intros A _ ].
        destruct (KL g HG E A) as (x & y & z & Hxyz & P1 & P2 & P3).
        refine (home_lid m x y z f1 f2 f3 m1 m2 m3 Hxyz _ _ _ L1 S1 L2 S2 L3 S3);
          (rewrite (ld_gr g m _ _ Hgr Hv); [ eassumption | ]);
          left; unfold OW.O_CMD, WMotRWorld.O_POSX, WMotRWorld.O_POSY, WMotRWorld.O_POSZ, WMotRWorld.RAW_OFF;
          cbn [size_chunk]; lia. }
      rewrite (ld_gr g m Mfloat32 (oc + 136 + 4 * 6) Hgr Hv ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in L1.
      destruct (gr_st _ _ _ _ _ _ Hgr Hv S1) as (g1 & Sg1 & Hgr1 & Hv1).
      rewrite (ld_gr g1 m1 Mfloat32 (oc + 136 + 4 * 7) Hgr1 Hv1 ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in L2.
      destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S2) as (g2 & Sg2 & Hgr2 & Hv2).
      rewrite (ld_gr g2 m2 Mfloat32 (oc + 136 + 4 * 8) Hgr2 Hv2 ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in L3.
      destruct (gr_st _ _ _ _ _ _ Hgr2 Hv2 S3) as (g3 & Sg3 & Hgr3 & _).
      exact (inv_finx st' (fun H => Hcp (ObjInv.P_back st l st' Hst Hl Hin H)) m m3 g3 Hn Nb Cu
               (or_introl (conj (fun E => False_ind _ (Nc E))
                  (K Nc L0 g st w f1 f2 f3 g1 g2 g3 HG Hst HQ Hw Ho L1 Sg1 L2 Sg2 L3 Sg3 l st' Hl Hin))) Hgr3 Hh).
  Qed.

  Lemma t_phys : BhvStep.phys_keep pool oc GPx Qk -> BhvStep.phys_keep pool oc INV Qk.
  Proof.
    intros K m st w z1 z2 z3 m1 m2 m3 m4 m5 m6 HI Hst HQ Hw Ho Hz1 Hz2 Hz3 S1 S2 S3 S4 S5 S6. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S1) as (g1 & Sg1 & Hgr1 & Hv1).
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S2) as (g2 & Sg2 & Hgr2 & Hv2).
    destruct (gr_st _ _ _ _ _ _ Hgr2 Hv2 S3) as (g3 & Sg3 & Hgr3 & Hv3).
    destruct (gr_st _ _ _ _ _ _ Hgr3 Hv3 S4) as (g4 & Sg4 & Hgr4 & Hv4).
    destruct (gr_st _ _ _ _ _ _ Hgr4 Hv4 S5) as (g5 & Sg5 & Hgr5 & Hv5).
    destruct (gr_st _ _ _ _ _ _ Hgr5 Hv5 S6) as (g6 & Sg6 & Hgr6 & _).
    refine (inv_finx st Hcp m m6 g6 Hn _ _ (K g st w z1 z2 z3 g1 g2 g3 g4 g5 g6 HG Hst HQ Hw Ho Hz1 Hz2 Hz3 Sg1 Sg2 Sg3 Sg4 Sg5 Sg6) Hgr6 (Hh _)).
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ S6), (Mem.nextblock_store _ _ _ _ _ _ S5), (Mem.nextblock_store _ _ _ _ _ _ S4),
        (Mem.nextblock_store _ _ _ _ _ _ S3), (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S1).
      apply Ple_refl.
    - exact (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _
               (cur_st _ _ _ _ _ Hc S1) S2) S3) S4) S5) S6).
  Qed.

  Lemma t_scale : BhvStep.scale_keep pool oc GPx Qk -> BhvStep.scale_keep pool oc INV Qk.
  Proof.
    intros K m st w m1 m2 m3 HI Hst HQ Hw Ho S1 S2 S3. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S1) as (g1 & Sg1 & Hgr1 & Hv1).
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S2) as (g2 & Sg2 & Hgr2 & Hv2).
    destruct (gr_st _ _ _ _ _ _ Hgr2 Hv2 S3) as (g3 & Sg3 & Hgr3 & _).
    exact (inv_finx st Hcp m m3 g3 Hn (Ple_trans _ _ _ (Ple_trans _ _ _ (nb_st _ _ _ _ _ S1) (nb_st _ _ _ _ _ S2)) (nb_st _ _ _ _ _ S3))
             (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ (cur_st _ _ _ _ _ Hc S1) S2) S3)
             (K g st w g1 g2 g3 HG Hst HQ Hw Ho Sg1 Sg2 Sg3) Hgr3 (Hh _)).
  Qed.

  (* ---- PARENT_BIT_CLEAR: the parent slot's cell, off slot k's VM cells
     (the parent is slot k itself or a disjoint slot; field <= 80) ---- *)
  Lemma t_par51 : BhvStep.par51_ok pool oc GPx Qk -> BhvStep.par51_ok pool oc INV Qk.
  Proof.
    intros K m st w HI Hst HQ Hw Ho. ginv HI m. gout_ HGs g st w Hst Hw Ho.
    destruct (K g st w HG Hst HQ Hw Ho) as (po & L & R).
    exists po. split; [ | exact R ].
    rewrite (ld_gr g m Mint32 (oc + 104) Hgr Hv ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)). exact L.
  Qed.

  Lemma t_pbc : BhvStep.pbc_keep pool oc GPx Qk -> BhvStep.pbc_keep pool oc INV Qk.
  Proof.
    intros K m st w po a old m1 HI Hst HQ Hw Ho Lp Rp Dp Ha L S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    pose proof (fld51 st w Hst Hw Ho) as Hb. pose proof (byte_nn w 16) as Hb0. unfold byte2 in Hb.
    rewrite (ld_gr g m Mint32 (oc + 104) Hgr Hv ltac:(left; unfold OW.O_CMD; cbn [size_chunk]; lia)) in Lp.
    assert (R : po + 136 + 4 * byte2 w + size_chunk Mint32 <= oc + OW.O_CMD
                \/ oc + OW.O_STK + 34 <= po + 136 + 4 * byte2 w).
    { unfold OW.O_CMD, OW.O_STK, byte2. cbn [size_chunk].
      destruct Dp as [-> | [Dp | Dp]]; [ left | left | right ]; lia. }
    rewrite (ld_gr g m _ _ Hgr Hv R) in L.
    destruct (gr_st _ _ _ _ _ _ Hgr Hv S) as (g1 & Sg & Hgr1 & _).
    exact (inv_finx st Hcp m m1 g1 Hn (nb_st _ _ _ _ _ S) (cur_st _ _ _ _ _ Hc S) (K g st w po a old g1 HG Hst HQ Hw Ho Lp Rp Dp Ha L Sg) Hgr1 (Hh _)).
  Qed.

  (* ---- BEGIN: the slot's behavior pointer and three symbols are valid ---- *)
  Lemma vp_gr : forall g m b o, GR g m -> Mem.valid_pointer g b o = true -> Mem.valid_pointer m b o = true.
  Proof.
    intros g m b o (_ & _ & PB & _) H. apply Mem.valid_pointer_nonempty_perm in H.
    apply Mem.valid_pointer_nonempty_perm.
    exact (proj2 (PB b o Cur Nonempty (Mem.perm_valid_block _ _ _ _ _ H)) H).
  Qed.

  Lemma t_begin : BhvStep.begin_ok lp pool oc GPx Qk -> BhvStep.begin_ok lp pool oc INV Qk.
  Proof.
    intros K m st w HI Hst HQ Hw Ho. ginv HI m. gout_ HGs g st w Hst Hw Ho.
    destruct (K g st w HG Hst HQ Hw Ho) as (bb & ob & L & Vb & Hs).
    exists bb, ob. split; [ | split ].
    - rewrite (ld_gr g m Mint32 (oc + 524) Hgr Hv ltac:(right; unfold OW.O_STK; cbn [size_chunk]; lia)). exact L.
    - exact (vp_gr g m _ _ Hgr Vb).
    - intros id Hid. destruct (Hs id Hid) as (bs & Hbs & Ne & Vs).
      exists bs. split; [ exact Hbs | split; [ exact Ne | exact (vp_gr g m _ _ Hgr Vs) ] ].
  Qed.

  (* ---- the RNG keeps (M18): the call is u16 int stores into
     gRandomSeed16 (BhvStep.seed_ch); the ghost takes the same stores
     (gr_seed).  fol (g's cursor and VM cells, m1's rest) is SFR''s ---- *)
  Hypothesis Hsg : sb <> go.

  Lemma fol_gr_n : forall n g m m1, Z.of_nat n <= 42 -> GR g m -> Ple (Mem.nextblock m) (Mem.nextblock m1) ->
    (forall b o, b = bcc \/ (b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + Z.of_nat n) ->
       Mem.perm m1 b o Cur Readable ->
       Mem.perm m b o Cur Readable /\ ZMap.get o ((Mem.mem_contents m1) !! b) = ZMap.get o ((Mem.mem_contents m) !! b)) ->
    GR (fol g m1 pool bcc (oc + OW.O_CMD) n) m1.
  Proof.
    intros n g m m1 Hn42 (Hgn & U & PB & NC) L HH. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (Hpb : pool <> bcc) by exact (fun E => Hbp (eq_sym E)).
    split; [ rewrite fol_nb; exact Hgn | split ].
    - constructor.
      + rewrite fol_nb. exact (Ple_trans _ _ _ Lg L).
      + intros b o k p _ Hv'. unfold Mem.valid_block in Hv'. rewrite fol_nb in Hv'. rewrite fol_perm. tauto.
      + intros b o (Hb & Hnp) _. destruct (peq b pool) as [-> | Hne].
        * rewrite (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) n); [ reflexivity | ].
          intros Ho. apply Hnp. split; [ reflexivity | ]. unfold OW.O_CMD, OW.O_STK in *. lia.
        * rewrite (fol_other g m1 pool bcc (oc + OW.O_CMD) n b o Hne Hb). reflexivity.
    - split.
      + intros b o k p Hb. rewrite fol_nb in Hb. rewrite fol_perm. tauto.
      + intros b o Hb Hr Hne. rewrite fol_nb in Hb.
        destruct (peq b bcc) as [-> | Hnb].
        * destruct (HH bcc o (or_introl eq_refl) Hr) as (Hr0 & E). rewrite E in Hne |- *.
          rewrite (fol_bc g m1 pool bcc (oc + OW.O_CMD) n Hpb) in Hne. exact (NC bcc o Hb Hr0 Hne).
        * destruct (peq b pool) as [-> | Hnp].
          -- destruct (zle (oc + OW.O_CMD) o) as [L1 | L1];
               [ destruct (zlt o (oc + OW.O_CMD + Z.of_nat n)) as [L2 | L2] | ].
             ++ destruct (HH pool o (or_intror (conj eq_refl (conj L1 L2))) Hr) as (Hr0 & E).
                rewrite E in Hne |- *. rewrite (fol_pool_in g m1 pool bcc (oc + OW.O_CMD) n o ltac:(lia)) in Hne.
                exact (NC pool o Hb Hr0 Hne).
             ++ exfalso. apply Hne. rewrite (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) n); [ reflexivity | lia ].
             ++ exfalso. apply Hne. rewrite (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) n); [ reflexivity | lia ].
          -- exfalso. apply Hne. rewrite (fol_other g m1 pool bcc (oc + OW.O_CMD) n b o Hnp Hnb). reflexivity.
  Qed.

  Lemma cur_psd : forall m m1, cur m -> Mem.unchanged_on Psd m m1 -> cur m1.
  Proof.
    unfold BhvStep.cur. intros m m1 Hc P. eapply Mem.load_unchanged_on; [ exact P | | exact Hc ].
    intros i _. unfold BhvStep.Psd. exact (fun E => Hsg (eq_sym E)).
  Qed.


  (* M18: the RNG call is u16 int stores into gRandomSeed16 (BhvStep.seed_ch);
     the ghost takes the same stores (gr_store), so GR is kept *)
  Lemma gr_seed : forall m m1, BhvStep.seed_ch sb m m1 -> forall g, GR g m -> Mem.valid_block g sb ->
    exists g1, BhvStep.seed_ch sb g g1 /\ GR g1 m1 /\ Mem.nextblock g1 = Mem.nextblock g.
  Proof.
    intros m m1 H. induction H as [| m1 i m2 _ IH S]; intros g Hgr Hv.
    - exists g. split; [ apply BhvStep.sch_refl | exact (conj Hgr eq_refl) ].
    - destruct (IH g Hgr Hv) as (g1 & C1 & (Hn & U & NV) & E1).
      assert (Hv1 : Mem.valid_block g1 sb) by (unfold Mem.valid_block in *; rewrite E1; exact Hv).
      destruct (gr_store _ _ g1 m1 Mint16unsigned sb 0 (Vint i) m2 U NV Hv1 S) as (g2 & Sg & U2 & NV2).
      exists g2. split; [ eapply BhvStep.sch_step; [ exact C1 | exact Sg ] | ].
      rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg). split; [ | exact E1 ].
      unfold GR. rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg). exact (conj Hn (conj U2 NV2)).
  Qed.

  Ltac gseed P g Hgr HG st :=
    destruct (gr_seed _ _ P g Hgr (gx_valid st g _ _ HG Hsb)) as (g1 & Pg & Hgr1 & Eg1);
    assert (Hv1 : Mem.valid_block g1 pool) by (unfold Mem.valid_block in *; rewrite Eg1; assumption);
    pose proof (BhvStep.seed_ch_psd sb _ _ P) as Pu.

  Lemma t_srf : BhvStep.srf_keep pool oc sb GPx Qk -> BhvStep.srf_keep pool oc sb INV Qk.
  Proof.
    intros K m st w z u m1 m2 HI Hst HQ Hw Ho Hz Hu P S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    gseed P g Hgr HG st.
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S) as (g2 & Sg & Hgr2 & _).
    exact (inv_finx st Hcp m m2 g2 Hn (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ Pu) (nb_st _ _ _ _ _ S))
             (cur_st _ _ _ _ _ (cur_psd _ _ Hc Pu) S) (K g st w z u g1 g2 HG Hst HQ Hw Ho Hz Hu Pg Sg) Hgr2 (Hh _)).
  Qed.

  Lemma t_sri : BhvStep.sri_keep pool oc sb GPx Qk -> BhvStep.sri_keep pool oc sb INV Qk.
  Proof.
    intros K m st w z u ri m1 m2 HI Hst HQ Hw Ho Hz Hu Hri P S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    gseed P g Hgr HG st.
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S) as (g2 & Sg & Hgr2 & _).
    exact (inv_finx st Hcp m m2 g2 Hn (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ Pu) (nb_st _ _ _ _ _ S))
             (cur_st _ _ _ _ _ (cur_psd _ _ Hc Pu) S) (K g st w z u ri g1 g2 HG Hst HQ Hw Ho Hz Hu Hri Pg Sg) Hgr2 (Hh _)).
  Qed.

  Lemma t_sir : BhvStep.sir_keep pool oc sb GPx Qk -> BhvStep.sir_keep pool oc sb INV Qk.
  Proof.
    intros K m st w z u ri m1 m2 HI Hst HQ Hw Ho Hz Hu Hri P S. ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho.
    gseed P g Hgr HG st.
    destruct (gr_st _ _ _ _ _ _ Hgr1 Hv1 S) as (g2 & Sg & Hgr2 & _).
    exact (inv_finx st Hcp m m2 g2 Hn (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ Pu) (nb_st _ _ _ _ _ S))
             (cur_st _ _ _ _ _ (cur_psd _ _ Hc Pu) S) (K g st w z u ri g1 g2 HG Hst HQ Hw Ho Hz Hu Hri Pg Sg) Hgr2 (Hh _)).
  Qed.
  (* ---- SFR' (sfr_keep): a bulk native at a generic state.  The ghost
     follows by fol with g's bytes at the cursor and slot k's Vo cells
     [460, 500) only: SFR' lets a native write the slot's non-XBn bytes,
     the delay timer [500, 502) among them.  The ghost keep (gsfr_keep)
     is sfr_keep's own shape on the ghost: g -> g1 changes only what SFR'
     allows at g, every changed readable byte holds no pointer but into a
     script or a SafeB block (the natives' values, PV := SafeB, and the
     VM's own pushes), g's nextblock ---- *)
  Hypothesis Hoc : 0 <= oc <= 145312.
  Hypothesis Hk0 : (List.length (v_k st0) <= 8)%nat.
  Notation SFPn := (BhvStep.SFPn lp go pool oc).
  Notation folv g m1 := (fol g m1 pool bcc (oc + OW.O_CMD) 40).

  Definition gsfr_keep : Prop := forall g g1 st, GP g -> In st vm_tab -> Qk st ->
    existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false ->
    Mem.unchanged_on (SFPn g) g g1 -> BhvStep.nvB (fun b => scr b \/ SafeB b) g g1 ->
    Mem.nextblock g1 = Mem.nextblock g -> Pobjl g1 /\ X g1.

  Lemma uoc : Ptrofs.unsigned (Ptrofs.repr oc) = oc.
  Proof. apply Ptrofs.unsigned_repr. rewrite BhvStep.maxu. lia. Qed.

  Lemma sfp_vm : forall m o, oc + OW.O_CMD <= o < oc + OW.O_CMD + Z.of_nat 40 -> SFPn m pool o.
  Proof.
    intros m o Ho. unfold BhvStep.SFPn, ObjSelf.SFP. left. split; [ reflexivity | right ].
    exists (460, 500). split; [ unfold ObjFrame.XBn; cbn [In]; do 3 right; left; reflexivity | ].
    cbn [fst snd]. rewrite uoc. unfold OW.O_CMD in Ho. cbn in Ho. lia.
  Qed.

  Lemma sfp_bc : forall m, Mem.valid_block m bcc -> forall o, SFPn m bcc o.
  Proof.
    intros m Hv o. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. right. right.
    split; [ exact Hbp | split; [ exact Hv | ] ].
    intros (x & Hx & Hs).
    assert (Ex : x = BhvStep.BS._gCurBhvCommand) by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hbcc ]).
    subst x. pose proof BhvStep.bc_not_allow as Hn.
    assert (Ht : existsb (Pos.eqb BhvStep.BS._gCurBhvCommand) ObjFrame.allow_n = true)
      by (apply existsb_exists; exists BhvStep.BS._gCurBhvCommand; split; [ exact Hx | apply Pos.eqb_refl ]).
    rewrite Ht in Hn. discriminate Hn.
  Qed.

  Lemma sfp_mono : forall g m b o, Ple (Mem.nextblock g) (Mem.nextblock m) -> SFPn g b o -> SFPn m b o.
  Proof.
    intros g m b o L H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB in *.
    destruct H as [H | [H | (H1 & H2 & H3)]]; [ left; exact H | right; left; exact H | right; right ].
    exact (conj H1 (conj (Plt_Ple_trans _ _ _ H2 L) H3)).
  Qed.

  (* an SFR' cell off the ghost's fol cells is a frame cell *)
  Lemma sfp_pfr : forall g b o, SFPn g b o -> b <> bcc ->
    ~ (b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + Z.of_nat 40) -> Pfr b o.
  Proof.
    intros g b o H Hb Hn. unfold BhvStep.Pfr. split; [ exact Hb | ]. intros (-> & Ho).
    apply Hn. split; [ reflexivity | ]. cbn. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB in H.
    destruct H as [(_ & [Nown | (r & Hr & Hro)]) | [E | (E & _)]].
    - exfalso. apply Nown. unfold ObjSelf.own. rewrite uoc. unfold ObjFrame.OSZ, OW.O_CMD, OW.O_STK in *. lia.
    - unfold ObjFrame.XBn in Hr. rewrite uoc in Hro. unfold OW.O_CMD, OW.O_STK in *.
      cbn [In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd] in Hro; lia | ]). destruct Hr.
    - exfalso. exact (Hpg E).
    - exfalso. exact (E eq_refl).
  Qed.

  Lemma pmvok_mono : forall (P Q : block -> Prop) mv, (forall b, P b -> Q b) -> BhvStep.pmvok P mv -> BhvStep.pmvok Q mv.
  Proof.
    intros P Q mv H. destruct mv as [ | | v q n ]; cbn; auto. destruct v; auto.
  Qed.

  Lemma sfr_hh : forall g m m1, GR g m -> Mem.valid_block g pool -> Mem.valid_block g bcc ->
    Mem.unchanged_on (SFPn m) m m1 ->
    forall b o, b = bcc \/ (b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + Z.of_nat 40) ->
      Mem.perm m1 b o Cur Readable ->
      Mem.perm m b o Cur Readable /\ ZMap.get o ((Mem.mem_contents m1) !! b) = ZMap.get o ((Mem.mem_contents m) !! b).
  Proof.
    intros g m m1 (_ & U & _) Hv Hvc P b o Hb Hr.
    assert (Vm : Mem.valid_block m b)
      by (destruct Hb as [-> | (-> & _)]; eapply Mem.valid_block_unchanged_on; eassumption).
    assert (Hs : SFPn m b o)
      by (destruct Hb as [-> | (-> & Ho)]; [ exact (sfp_bc m Vm o) | exact (sfp_vm m o Ho) ]).
    pose proof (proj2 (Mem.unchanged_on_perm _ _ _ P b o Cur Readable Hs Vm) Hr) as Hr0.
    exact (conj Hr0 (Mem.unchanged_on_contents _ _ _ P b o Hs Hr0)).
  Qed.

  Lemma sfr_fol : forall g m m1, GR g m -> Mem.unchanged_on (SFPn m) m m1 -> BhvStep.pback m m1 ->
    Mem.unchanged_on (SFPn g) g (folv g m1).
  Proof.
    intros g m m1 (_ & U & PB & _) P PB1. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (Hpb : pool <> bcc) by exact (fun E => Hbp (eq_sym E)).
    constructor.
    - rewrite fol_nb. apply Ple_refl.
    - intros b o k p Hs Hv'. rewrite fol_perm. unfold Mem.valid_block in Hv'.
      rewrite (PB1 b o k p (Plt_Ple_trans _ _ _ Hv' Lg)), (PB b o k p Hv'). tauto.
    - intros b o Hs Hr. pose proof (Mem.perm_valid_block _ _ _ _ _ Hr) as Vg.
      destruct (peq b bcc) as [-> | Hnb]; [ exact (fol_bc g m1 pool bcc (oc + OW.O_CMD) 40 Hpb o) | ].
      assert (Hr' : Mem.perm m b o Cur Readable) by exact (proj2 (PB b o Cur Readable Vg) Hr).
      assert (Hsm : SFPn m b o) by exact (sfp_mono g m b o Lg Hs).
      destruct (peq b pool) as [-> | Hnp].
      + destruct (zle (oc + OW.O_CMD) o) as [L1 | L1];
          [ destruct (zlt o (oc + OW.O_CMD + 40)) as [L2 | L2] | ].
        * exact (fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 40 o ltac:(cbn; lia)).
        * rewrite (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 40) by (cbn; lia).
          rewrite (Mem.unchanged_on_contents _ _ _ P _ _ Hsm Hr').
          apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
          apply (sfp_pfr g pool o Hs Hpb). cbn. lia.
        * rewrite (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 40) by (cbn; lia).
          rewrite (Mem.unchanged_on_contents _ _ _ P _ _ Hsm Hr').
          apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
          apply (sfp_pfr g pool o Hs Hpb). cbn. lia.
      + rewrite (fol_other g m1 pool bcc (oc + OW.O_CMD) 40 b o Hnp Hnb).
        rewrite (Mem.unchanged_on_contents _ _ _ P _ _ Hsm Hr').
        apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
        apply (sfp_pfr g b o Hs Hnb). intros (E & _). exact (Hnp E).
  Qed.

  Lemma sfr_nv : forall g m m1, GR g m -> BhvStep.nvB SafeB m m1 ->
    BhvStep.nvB (fun b => scr b \/ SafeB b) g (folv g m1).
  Proof.
    intros g m m1 (_ & U & PB & NC) (PB1 & NC1). pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (Hpb : pool <> bcc) by exact (fun E => Hbp (eq_sym E)).
    split.
    - intros b o k p Hb. rewrite fol_perm. rewrite (PB1 b o k p (Plt_Ple_trans _ _ _ Hb Lg)), (PB b o k p Hb). tauto.
    - intros b o Hb Hr Hne. apply fol_perm in Hr as (_ & Hr1).
      assert (Hr0 : Mem.perm m b o Cur Readable) by exact (proj1 (PB1 b o Cur Readable (Plt_Ple_trans _ _ _ Hb Lg)) Hr1).
      assert (Fo : ZMap.get o ((Mem.mem_contents (folv g m1)) !! b) = ZMap.get o ((Mem.mem_contents m1) !! b)
                   \/ ZMap.get o ((Mem.mem_contents (folv g m1)) !! b) = ZMap.get o ((Mem.mem_contents g) !! b)).
      { destruct (peq b bcc) as [-> | Hnb]; [ right; exact (fol_bc g m1 pool bcc (oc + OW.O_CMD) 40 Hpb o) | ].
        destruct (peq b pool) as [-> | Hnp].
        - destruct (zle (oc + OW.O_CMD) o) as [L1 | L1];
            [ destruct (zlt o (oc + OW.O_CMD + 40)) as [L2 | L2] | ].
          + right. exact (fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 40 o ltac:(cbn; lia)).
          + left. apply (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 40). cbn. lia.
          + left. apply (fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 40). cbn. lia.
        - left. exact (fol_other g m1 pool bcc (oc + OW.O_CMD) 40 b o Hnp Hnb). }
      destruct Fo as [Fo | Fo]; [ | exfalso; exact (Hne Fo) ].
      rewrite Fo in Hne |- *.
      destruct (BhvStep.memval_eq_dec (ZMap.get o ((Mem.mem_contents m1) !! b))
                                      (ZMap.get o ((Mem.mem_contents m) !! b))) as [E | E].
      + rewrite E in Hne |- *. apply (pmvok_mono scr); [ intros x Hx; left; exact Hx | exact (NC b o Hb Hr0 Hne) ].
      + apply (pmvok_mono SafeB); [ intros x Hx; right; exact Hx | ].
        exact (NC1 b o (Plt_Ple_trans _ _ _ Hb Lg) Hr1 E).
  Qed.

  (* slot k's Vo cells are g's in fol *)
  Lemma vo_fol : forall g m m1, Vo g st0 -> GR g m -> BhvStep.pback m m1 -> Mem.valid_block g pool ->
    Vo (folv g m1) st0.
  Proof.
    intros g m m1 HV (_ & U & PB & _) PB1 Hv. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (U' : Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g (folv g m1)).
    { constructor.
      - rewrite fol_nb. apply Ple_refl.
      - intros b o k p (-> & _) Hvb. rewrite fol_perm. unfold Mem.valid_block in Hvb.
        rewrite (PB1 pool o k p (Plt_Ple_trans _ _ _ Hvb Lg)), (PB pool o k p Hvb). tauto.
      - intros b o (-> & Ho) _. exact (fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 40 o ltac:(cbn; lia)). }
    destruct HV as ((b & Hb & Hl) & Hsi & Hk).
    split; [ exists b; split; [ exact Hb | ] | split ].
    - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hl).
      intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. lia.
    - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hsi).
      intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_SIDX, OW.O_CMD in *. lia.
    - intros j f Hj. pose proof (Hk j f Hj) as Hf.
      assert (Hlt : (j < List.length (v_k st0))%nat) by (apply nth_error_Some; rewrite Hj; discriminate).
      assert (R : forall i, oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) <= i
                  < oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) + size_chunk Mint32 ->
                  pool = pool /\ oc + OW.O_CMD <= i < oc + OW.O_CMD + 40).
      { intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_STK, OW.O_CMD in *. lia. }
      destruct f as [s0 i0 |];
        [ destruct Hf as (b0 & Hb0 & Hl0); exists b0; split; [ exact Hb0 | ] | destruct Hf as (c & Hl0); exists c ];
        exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U' R Hl0).
  Qed.

  Lemma cur_sfr : forall m m1, cur m -> Mem.unchanged_on (SFPn m) m m1 -> cur m1.
  Proof.
    unfold BhvStep.cur. intros m m1 Hc P. eapply Mem.load_unchanged_on; [ exact P | | exact Hc ].
    intros i _. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB. right. left. reflexivity.
  Qed.

  Lemma t_sfr : gsfr_keep -> BhvStep.sfr_keep lp go pool oc bcc INV Qk (fun _ => SafeB).
  Proof.
    intros K m m1 st HI _ Hst HQ Hgen U1 NV1. ginv HI m.
    (* the pole and the cannon are special scripts: their natives are the residual's *)
    destruct HGs as [(Ho & HG) | [(Hwp & _) | [(_ & Es & _) | [(_ & (Es & _) & _) | (_ & Es & _)]]]];
      [ | rewrite (ObjInv.W_sp st Hwp) in Hgen; discriminate Hgen
        | subst st; cbn [v_s ObjInv.sL] in Hgen; rewrite ObjInv.P_sp in Hgen; discriminate Hgen
        | rewrite Es, ObjInv.P_sp in Hgen; discriminate Hgen .. ].
    assert (Hv : Mem.valid_block g pool) by exact (sym_v g _ _ HG Hpool).
    pose proof (sym_v g _ _ HG Hbcc) as Hvc.
    destruct (K g (folv g m1) st HG Hst HQ Hgen (sfr_fol g m m1 Hgr U1 (proj1 NV1)) (sfr_nv g m m1 Hgr NV1)
                (fol_nb _ _ _ _ _ _)) as (Kp & Kx).
    exact (inv_fin st Hcp Ho m m1 (folv g m1) Hn (Mem.unchanged_on_nextblock _ _ _ U1) (cur_sfr m m1 Hc U1)
             (conj Kp (conj (vo_fol g m m1 (proj1 (proj2 HG)) Hgr (proj1 NV1) Hv) Kx))
             (fol_gr_n 40 g m m1 ltac:(cbn; lia) Hgr (Mem.unchanged_on_nextblock _ _ _ U1) (sfr_hh g m m1 Hgr Hv Hvc U1))
             (ObjInv.hl_sp st0 pool oc st st m1 HQ Hgen)).
  Qed.
  (* ---- the bundle: BhvStep.row_keeps at INV := INV_k, PV := SafeB, from
     the ghost keeps (premises about Pobjl memories) and the keeps not yet
     moved to the ghost (the natives' value side and residual, the spawns,
     ANIMATE, DROP_TO_FLOOR: they read cells or run code the ghost does not
     follow by one store / one footprint) ---- *)
  Definition ghost_keeps : Prop :=
    BhvStep.set_keep pool oc GPn Qk /\ BhvStep.setf_keep pool oc GPi Qk /\ BhvStep.addi_keep pool oc GPi Qk
    /\ BhvStep.ori_keep pool oc GPi Qk /\ BhvStep.addf_keep pool oc GPc Qk /\ BhvStep.sumf_keep pool oc GPi Qk
    /\ BhvStep.deact_keep pool oc GPi Qk /\ BhvStep.sit_keep pool oc GPi Qk /\ BhvStep.srf_keep pool oc sb GPi Qk
    /\ BhvStep.sri_keep pool oc sb GPi Qk /\ BhvStep.sir_keep pool oc sb GPi Qk /\ BhvStep.par51_ok pool oc GPi Qk
    /\ BhvStep.pbc_keep pool oc GPi Qk /\ BhvStep.atex_keep pool oc GPi Qk /\ BhvStep.bb_keep pool oc GPi Qk
    /\ BhvStep.dr_keep pool oc GPi Qk /\ BhvStep.hb_keep pool oc GPn Qk /\ BhvStep.hbo_keep pool oc GPi Qk
    /\ (v_s st0 <> OW.CANS -> (v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> BhvStep.home_keep pool oc GPi Qk) /\ BhvStep.phys_keep pool oc GPi Qk /\ BhvStep.la_keep lp pool oc GPi Qk
    /\ BhvStep.lcd_keep lp pool oc GPi Qk /\ BhvStep.scale_keep pool oc GPi Qk /\ BhvStep.begin_ok lp pool oc GPi Qk
    /\ gsfr_keep.

  (* the same keeps at the s8 ghost (ObjStep: ghost_keeps at start state
     s8, gk_8); ADD_FLOAT's, SET_HOME's and SFR's are not asked (not run
     past SET_HOME; the cannon is a special script) *)
  Definition ghost_keeps_8 : Prop :=
    BhvStep.set_keep pool oc GP8n Qk /\ BhvStep.setf_keep pool oc GP8i Qk /\ BhvStep.addi_keep pool oc GP8i Qk
    /\ BhvStep.ori_keep pool oc GP8i Qk /\ BhvStep.sumf_keep pool oc GP8i Qk
    /\ BhvStep.deact_keep pool oc GP8i Qk /\ BhvStep.sit_keep pool oc GP8i Qk /\ BhvStep.srf_keep pool oc sb GP8i Qk
    /\ BhvStep.sri_keep pool oc sb GP8i Qk /\ BhvStep.sir_keep pool oc sb GP8i Qk /\ BhvStep.par51_ok pool oc GP8i Qk
    /\ BhvStep.pbc_keep pool oc GP8i Qk /\ BhvStep.atex_keep pool oc GP8i Qk /\ BhvStep.bb_keep pool oc GP8i Qk
    /\ BhvStep.dr_keep pool oc GP8i Qk /\ BhvStep.hb_keep pool oc GP8n Qk /\ BhvStep.hbo_keep pool oc GP8i Qk
    /\ BhvStep.phys_keep pool oc GP8i Qk /\ BhvStep.la_keep lp pool oc GP8i Qk
    /\ BhvStep.lcd_keep lp pool oc GP8i Qk /\ BhvStep.scale_keep pool oc GP8i Qk /\ BhvStep.begin_ok lp pool oc GP8i Qk.

  (* 2026-12-24: obj_w's oBehavior clause (ObjWorld.bhv_w, ow_bhv) at a
     row's END memory is PROVED from the row's own footprint (BhvKeep.BW)
     and handed to the row as a premise, so the clause adds nothing to
     these four rows' conclusions, nor to ghost_keeps_r's: each _w form is
     the BhvStep / set42_keep / gsfr_keep form with that premise, and the
     *_of_w lemmas give those forms back *)
  Notation BW := (BhvKeep.BW lp).
  Definition sc_w : Prop := forall m st w la fl bpg c bsc n rs k fs' m', BW m' ->
    INV st m -> In st vm_tab -> Qk st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 28 ->
    Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
    Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl ->
    Genv.find_symbol G area._gObjParentGraphNode = Some bpg ->
    nth_error (words (v_s st)) (v_i st + 2) = Some (Init_addrof c Ptrofs.zero) ->
    Genv.find_symbol G c = Some bsc -> nth_error (words c) 0 = Some (Init_int32 n) ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some (k :: fs') -> 0 <= k < OW.NSLOT ->
    OW.rings m' pool la
      = Some (ObjRing.upd rs (Z.to_nat (ObjMake.bhv_list n)) (nth (Z.to_nat (ObjMake.bhv_list n)) rs [] ++ [k])) ->
    OW.free_list m' pool fl = Some fs' -> OW.gfx_ok G pool m' ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ b <> bcc) m m' ->
    ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k)
      (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list n) (Vptr bsc Ptrofs.zero) (Vptr pool (Ptrofs.repr oc)))) ->
    BhvStep.Vcmd lp m' (v_s st) (v_i st + 3) -> INV st m'.
  Definition wd_w : Prop := forall m st w la fl bpg bwd n rs k fs' m', BW m' ->
    INV st m -> In st vm_tab -> Qk st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 55 ->
    Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
    Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl ->
    Genv.find_symbol G area._gObjParentGraphNode = Some bpg ->
    Genv.find_symbol G behavior_data._bhvWaterDroplet = Some bwd ->
    nth_error (words behavior_data._bhvWaterDroplet) 0 = Some (Init_int32 n) ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some (k :: fs') -> 0 <= k < OW.NSLOT ->
    OW.rings m' pool la
      = Some (ObjRing.upd rs (Z.to_nat (ObjMake.bhv_list n)) (nth (Z.to_nat (ObjMake.bhv_list n)) rs [] ++ [k])) ->
    OW.free_list m' pool fl = Some fs' -> OW.gfx_ok G pool m' ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                                 /\ b <> bcc /\ b <> sb) m m' ->
    ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k)
      (ObjDroplet.dtail (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list n) (Vptr bwd Ptrofs.zero)
                                                                   (Vptr pool (Ptrofs.repr oc))))) ->
    BhvStep.Vcmd lp m' (v_s st) (v_i st + 2) -> INV st m'.
  Definition an_w : Prop := forall m st w m1, BW m1 -> INV st m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 40 -> BhvStep.an_post pool oc m m1 w -> INV st m1.
  Definition dtf_w : Prop := forall m st w m1, BW m1 -> INV st m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 30 -> BhvStep.dtf_post lp pool oc m m1 -> INV st m1.

  (* the slot is slot kk *)
  Hypothesis Hock : exists kk, 0 <= kk < OW.NSLOT /\ oc = kk * OW.OSZ.

  Lemma sc_of_w : sc_w -> BhvStep.sc_keep lp pool oc bcc INV Qk.
  Proof.
    intros K m st w la fl bpg c bsc n rs k fs' m' HI Hst HQ Hw Ho Hla Hfl Hbpg Hc Hbsc Hn R F Hk R' F' GX U HF HV.
    refine (K m st w la fl bpg c bsc n rs k fs' m' _ HI Hst HQ Hw Ho Hla Hfl Hbpg Hc Hbsc Hn R F Hk R' F' GX U HF HV).
    destruct Hock as (kk & Hkk & E). rewrite E in HI.
    exact (BhvKeep.bw_sc lp bm bc0 oc0 SafeB go pool bcc kk Hpool Hbcc Hkk st0 nb0 X m st w la fl bpg c bsc _ rs k m' _ _
             HI Hst HQ Hw Ho Hla Hfl Hbpg Hc Hbsc R Hk R' U HF).
  Qed.
  Lemma wd_of_w : wd_w -> BhvStep.wd_keep lp pool oc bcc sb INV Qk.
  Proof.
    intros K m st w la fl bpg bwd n rs k fs' m' HI Hst HQ Hw Ho Hla Hfl Hbpg Hbwd Hn R F Hk R' F' GX U HF HV.
    refine (K m st w la fl bpg bwd n rs k fs' m' _ HI Hst HQ Hw Ho Hla Hfl Hbpg Hbwd Hn R F Hk R' F' GX U HF HV).
    destruct Hock as (kk & Hkk & E). rewrite E in HI.
    exact (BhvKeep.bw_wd lp bm bc0 oc0 SafeB go pool bcc sb kk Hpool Hbcc Hsb Hkk st0 nb0 X m st la fl bpg bwd _ rs k m' _ _
             HI Hla Hfl Hbpg Hbwd R Hk R' U HF).
  Qed.
  Lemma an_of_w : an_w -> BhvStep.an_keep pool oc INV Qk.
  Proof.
    intros K m st w m1 HI Hst HQ Hw Ho Hp. refine (K m st w m1 _ HI Hst HQ Hw Ho Hp).
    destruct Hock as (kk & Hkk & E). rewrite E in HI, Hp.
    exact (BhvKeep.bw_an lp bm bc0 oc0 SafeB go pool bcc kk Hpool Hbcc Hkk st0 nb0 X st m m1 w HI Hp).
  Qed.
  Lemma dtf_of_w : dtf_w -> BhvStep.dtf_keep lp pool oc INV Qk.
  Proof.
    intros K m st w m1 HI Hst HQ Hw Ho Hp. refine (K m st w m1 _ HI Hst HQ Hw Ho Hp).
    destruct Hock as (kk & Hkk & E). rewrite E in HI, Hp.
    exact (BhvKeep.bw_dtf lp bm bc0 oc0 SafeB go pool bcc kk Hpool Hbcc Hkk st0 nb0 X st m m1 HI Hp).
  Qed.

  (* 2026-11-29 (C7): native_res is asked at NativeSweep.open_sites only
     (53 of its 79 sites): the 24 dead sites are vacuous and the done
     sites are PROVED (NativeDone.done_keep), rows_k's argument Kd *)
  Definition rest_keeps : Prop :=
    BhvStep.native_vals lp pool oc bcc INV Qk (fun _ => SafeB)
    /\ BhvStep.native_res_on lp pool oc bcc INV Qk NativeSweep.open_sites
    /\ BhvStep.sc_pre lp pool oc INV Qk /\ BhvStep.sc_free lp pool INV Qk
    /\ sc_w /\ BhvStep.wd_pre lp pool oc INV Qk
    /\ BhvStep.wd_free lp pool INV Qk /\ BhvStep.wd_dp lp INV
    /\ wd_w /\ an_w
    /\ BhvStep.dtf_ff lp INV /\ dtf_w.

  (* the residual ghost keeps (2026-11-08): BILLBOARD's and
     DISABLE_RENDERING's (the s16 store into the slot's graph-node flags,
     @2) are PROVED for the objects step's ghost facts (ObjStep.bb_g /
     dr_g, from ObjGfl); the window fields and SCALE too (ObjStep) *)
  (* SET_INT's keep at its one read field, 42 (oInteractType: the pole /
     cannon pins, BhvStep.set42); its other fields are windows (ObjStep.set_g) *)
  Definition set42_keep : Prop := forall m st w m1, ~ ObjInv.Wp st -> GP m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 16 -> byte2 w = 42 ->
    Mem.store Mint32 m pool (oc + 136 + 4 * 42) (Vint (BhvStep.s16_of w)) = Some m1 -> GP m1.

  (* FOUND/REPAIRED 2026-11-09 (the earlier set42_keep was FALSE in the real game, so were the
     capstones' Hobj_cou_nt / Hobj_cou_t, which ask it for every slot and
     start state): bhvPoleGrabbing's word 2 is SET_INT(oInteractType,
     INTERACT_POLE = 64), word 3-4 SET_HITBOX(80, 1500), word 5 the
     CALL_NATIVE of bhv_pole_init (which sets hitboxHeight from the
     params).  On a pole's first update hitboxHeight is allocate_object's
     100.0f, then 1500; no WMotR pole is 100 or 1500 tall.  So right after
     word 2, obj_w's kind_ok (POLE: hitboxHeight = top - base) fails at the
     updated slot, and INV_k's ghost (Pobjl after every command) was not an
     invariant of the real dispatch loop.  Checked here from the generated
     script and level data.
     REPAIRED: INV_k is state-indexed and relaxes slot k's interact type and
     hitbox cells in the pole window (ObjInv.Wp: words 2, 3, 5); set42_keep
     and SET_HITBOX's keep are asked outside it only (GPn), their window
     case is PROVED (t_set, t_hb); the native at word 5 re-establishes the
     full ghost (native_res; obj_w's pole pins P give its height).
     FOUND + REPAIRED 2026-11-09: bhvCannon's word 6, ADD_FLOAT(oPosY,
     -340), asked at every ghost by addf_keep, is false at a phantom ghost
     (slot k already CANNON_BASE at the lid's y - 340, VM back at word 0 --
     a legal Pobjl memory): re-running word 6 leaves cannon_obj_ok.  REPAIRED
     by re-anchoring (t_addf, anc_keep; addf_keep asked outside the prologue, GPc). *)
  Lemma set42_pole_found :
    map (fun i => option_map (fun w => (Z.shiftr w 24, byte2 w, Z.land w 65535))
                    (word_at behavior_data._bhvPoleGrabbing i)) [2; 3; 4; 5]%nat
      = [Some (16, 42, WMotRWorld.INTERACT_POLE); Some (35, 0, 0); Some (0, 80, 1500); Some (12, 0, 0)]
    /\ forallb (fun bt => negb ((snd bt - fst bt =? 100) || (snd bt - fst bt =? 1500))) WMotRLevel.wmotr_pole_list = true.
  Proof. split; vm_compute; reflexivity. Qed.

  (* M18: SET_RANDOM_FLOAT's keep at its one non-window field, 27
     (PROVED M19: ObjStep.srf27_g, by HsKeep)
     (oHiddenStarTriggerCounter; the words of bhvSparkleParticleSpawner and
     two water-wave scripts).  Its window fields 10 / 28 / 29 are PROVED
     (ObjStep.srf_g).  Field 27 is read by obj_w (the hidden star's clauses,
     red_ok / tab rows / hs_tie: only at a bhvHiddenRedCoinStar slot) and by
     PhiW's footprint (RenderKeep.owinc: every non-window byte of Mario's
     slot and of his collided / used objects) *)
  Definition srf27_keep : Prop := forall m st w z u m1 m2, GP m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 20 -> byte2 w = 27 ->
    word_at (v_s st) (v_i st + 1) = Some z -> 0 <= Int.unsigned u < 65536 ->
    BhvStep.seed_ch sb m m1 ->
    Mem.store Mfloat32 m1 pool (oc + 136 + 4 * byte2 w)
      (Vsingle (Float32.add (Float32.mul (BhvStep.rng_of z) (BhvStep.rf_of u)) (BhvStep.f32_of w))) = Some m2 ->
    GP m2.

  (* M20: SET_HITBOX's keep at a bhvMario slot only.  Every reachable
     SET_HITBOX word outside the pole window is bhvMario's word 4 (37, 160:
     HbKeep.mario_hb_val), bhvCannon's word 8 or a word of a script running
     no special state (HbKeep.hb_cls); all but bhvMario's are PROVED
     (ObjStep.hb_g, by HbKeep: no clause reads a non-Mario slot's hitbox
     but a pole's, and no such slot is a pole, Mario's slot or a used
     pole).  This row: the two stores at a bhvMario slot, the one obj_w's
     row 4 reads (160.0f is one of its two values) and, when it is Mario's
     own object, PhiW's frame (RenderKeep.owinc) reads whole.  M21: PROVED
     (HbKeep.hbm_pc, ObjStep.hbm_g), supplied to hb_g; no longer asked *)
  Definition hbm_keep : Prop := forall m m1 m2, v_s st0 = OW.MARIOS -> GP m ->
    Mem.store Mfloat32 m pool (oc + 504) (Vsingle (Float32.of_int (Int.repr 37))) = Some m1 ->
    Mem.store Mfloat32 m1 pool (oc + 508) (Vsingle (Float32.of_int (Int.repr 160))) = Some m2 -> GP m2.

  (* the _w forms of the residual keeps (BW at the end memory, see sc_w) *)
  Definition set42_w : Prop := forall m st w m1, BW m1 -> ~ ObjInv.Wp st -> GP m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 16 -> byte2 w = 42 ->
    Mem.store Mint32 m pool (oc + 136 + 4 * 42) (Vint (BhvStep.s16_of w)) = Some m1 -> GP m1.
  Definition addf_w : Prop := forall m st w old m1, BW m1 -> GPc st m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 13 ->
    Mem.load Mfloat32 m pool (oc + 136 + 4 * byte2 w) = Some (Vsingle old) ->
    Mem.store Mfloat32 m pool (oc + 136 + 4 * byte2 w) (Vsingle (Float32.add old (BhvStep.f32_of w))) = Some m1 ->
    forall l st', succs st = Some l -> In st' l -> GPc st' m1.
  Definition sumf_w : Prop := forall m st w a1 a2 m1, BW m1 -> GP m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 31 ->
    Mem.load Mfloat32 m pool (oc + 136 + 4 * byte3 w) = Some (Vsingle a1) ->
    Mem.load Mfloat32 m pool (oc + 136 + 4 * byte4 w) = Some (Vsingle a2) ->
    Mem.store Mfloat32 m pool (oc + 136 + 4 * byte2 w) (Vsingle (Float32.add a1 a2)) = Some m1 -> GP m1.
  Definition sit_w : Prop := forall m st w a m1, BW m1 -> GP m -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 47 ->
    word_at (v_s st) (v_i st + 1) = Some (Int.unsigned a) ->
    Mem.store Mint32 m pool (oc + 136 + 4 * 42) (Vint a) = Some m1 -> GP m1.
  Definition gsfr_w : Prop := forall g g1 st, BW g1 -> GP g -> In st vm_tab -> Qk st ->
    existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false ->
    Mem.unchanged_on (SFPn g) g g1 -> BhvStep.nvB (fun b => scr b \/ SafeB b) g g1 ->
    Mem.nextblock g1 = Mem.nextblock g -> Pobjl g1 /\ X g1.

  Lemma bw_g : forall g f v g1 ch, GP g -> 0 <= f <= 80 -> size_chunk ch <= 4 ->
    Mem.store ch g pool (oc + 136 + 4 * f) v = Some g1 -> BW g1.
  Proof.
    intros g f v g1 ch (HP & _) Hf Hc S. destruct Hock as (kk & Hkk & E). rewrite E in S.
    exact (BhvKeep.bw_fld lp bm bc0 oc0 SafeB pool kk Hpool g ch f v g1 HP Hf Hc S).
  Qed.

  Lemma fld2_80 : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w ->
    Z.shiftr w 24 = 13 \/ Z.shiftr w 24 = 31 -> 0 <= byte2 w <= 80.
  Proof.
    intros st w Hst Hw Ho. split; [ apply byte_nn | ].
    pose proof (proj1 (forallb_forall _ _) fld80_chk st Hst) as A. cbv beta in A.
    unfold opc, w0 in A. rewrite Hw in A. apply Z.leb_le.
    destruct Ho as [Ho | Ho]; rewrite Ho in A; exact A.
  Qed.

  Lemma set42_of_w : set42_w -> set42_keep.
  Proof.
    intros K m st w m1 Hn HG Hst HQ Hw Ho E S.
    exact (K m st w m1 (bw_g m 42 _ m1 Mint32 HG ltac:(lia) ltac:(cbn; lia) S) Hn HG Hst HQ Hw Ho E S).
  Qed.
  Lemma addf_of_w : addf_w -> BhvStep.addf_keep pool oc GPc Qk.
  Proof.
    intros K m st w old m1 HG Hst HQ Hw Ho L S.
    exact (K m st w old m1 (bw_g m _ _ m1 Mfloat32 (proj2 HG) (fld2_80 st w Hst Hw (or_introl Ho)) ltac:(cbn; lia) S)
             HG Hst HQ Hw Ho L S).
  Qed.
  Lemma sumf_of_w : sumf_w -> BhvStep.sumf_keep pool oc GPi Qk.
  Proof.
    intros K m st w a1 a2 m1 HG Hst HQ Hw Ho L1 L2 S.
    exact (K m st w a1 a2 m1 (bw_g m _ _ m1 Mfloat32 HG (fld2_80 st w Hst Hw (or_intror Ho)) ltac:(cbn; lia) S)
             HG Hst HQ Hw Ho L1 L2 S).
  Qed.
  Lemma sit_of_w : sit_w -> BhvStep.sit_keep pool oc GPi Qk.
  Proof.
    intros K m st w a m1 HG Hst HQ Hw Ho Hz S.
    exact (K m st w a m1 (bw_g m 42 _ m1 Mint32 HG ltac:(lia) ltac:(cbn; lia) S) HG Hst HQ Hw Ho Hz S).
  Qed.
  Lemma gsfr_of_w : gsfr_w -> gsfr_keep.
  Proof.
    intros K g g1 st HG Hst HQ Hsp U Hnv Hnb. refine (K g g1 st _ HG Hst HQ Hsp U Hnv Hnb).
    pose proof HG as (HP & _). destruct Hock as (kk & Hkk & E). rewrite E in U.
    destruct (BhvKeep.pobj_la lp bm bc0 oc0 SafeB g HP) as (la & Hla).
    exact (BhvKeep.bw_sfp lp pool la Hpool Hla go kk g g1 Hkk U (sym_v g _ _ HG Hpool) (sym_v g _ _ HG Hla)
             (BhvKeep.bw_P lp bm bc0 oc0 SafeB g HP)).
  Qed.

  Definition ghost_keeps_r : Prop := set42_w /\ addf_w /\ sumf_w /\ sit_w /\ gsfr_w.

  (* the keeps PROVED in ObjStep (bb / dr: ObjGfl; setf / addi / ori /
     atex / home / phys: ObjFld + FieldWinCensus; scale: ObjFldLo, the
     slot is not Mario's; deact (M17): StoreKeeps, the slot runs none of
     bhvMario / bhvRedCoin / bhvHiddenRedCoinStar; sir and srf's window
     fields (M18): the RNG's seed stores (ClearKeep.gstore_keep) then a
     window store; srf's field 27 (srf27_keep) and sri (M19): HsKeep, a
     store at field 27 of a slot running neither bhvMario nor
     bhvHiddenRedCoinStar; hb (M20): HbKeep, every slot not running
     bhvMario; M21: at a bhvMario slot too, hbm_keep by HbKeep.hbm_pc),
     par51 (M21: obj_w's par_ok), la (M21: a SafeB symbol's address
     into window field 38), hbo (M22: HbKeep's hole widened to
     [504, 524), the 1-Up scripts' slots run no special script) and lcd
     (M22: LcdKeep, the lid's / box's own mesh into @536) and begin
     (2026-12-24: obj_w's bhv_w, BhvKeep / ObjStep.begin_g) are this
     lemma's arguments; ghost_keeps_r is what is still asked *)

  Lemma ghost_keeps_of : BhvStep.set_keep pool oc GPn Qk ->
    BhvStep.bb_keep pool oc GPi Qk -> BhvStep.dr_keep pool oc GPi Qk ->
    BhvStep.setf_keep pool oc GPi Qk -> BhvStep.addi_keep pool oc GPi Qk -> BhvStep.ori_keep pool oc GPi Qk ->
    BhvStep.atex_keep pool oc GPi Qk -> BhvStep.pbc_keep pool oc GPi Qk -> (v_s st0 <> OW.CANS -> (v_s st0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> BhvStep.home_keep pool oc GPi Qk) -> BhvStep.phys_keep pool oc GPi Qk ->
    BhvStep.scale_keep pool oc GPi Qk -> BhvStep.deact_keep pool oc GPi Qk ->
    BhvStep.sir_keep pool oc sb GPi Qk -> BhvStep.srf_keep pool oc sb GPi Qk -> BhvStep.sri_keep pool oc sb GPi Qk ->
    BhvStep.hb_keep pool oc GPn Qk ->
    BhvStep.par51_ok pool oc GPi Qk -> BhvStep.la_keep lp pool oc GPi Qk ->
    BhvStep.hbo_keep pool oc GPi Qk -> BhvStep.lcd_keep lp pool oc GPi Qk ->
    BhvStep.begin_ok lp pool oc GPi Qk ->
    ghost_keeps_r -> ghost_keeps.
  Proof.
    intros K16 K33 K53 K14 K15 K17 K52 K51 K45 K48 K50 K29 K19 K20 K21 K35 K51p K39 K43 K42 K0
      (_ & K13w & K31w & K47w & Ksfrw).
    pose proof (addf_of_w K13w) as K13. pose proof (sumf_of_w K31w) as K31.
    pose proof (sit_of_w K47w) as K47. pose proof (gsfr_of_w Ksfrw) as Ksfr.
    repeat (apply conj; [ eassumption | ]). exact Ksfr.
  Qed.

  Theorem rows_k : In st0 vm_tab -> ghost_keeps -> (v_s st0 = OW.CANS -> ghost_keeps_8) -> anc_keep -> home8_keep ->
    lidp_keep -> rest_keeps -> BhvStep.native_res_on lp pool oc bcc INV Qk NativeSweep.done_sites ->
    BhvStep.row_keeps lp go pool oc bcc sb INV Qk (fun _ => SafeB).
  Proof.
    intros H0 (K16 & K14 & K15 & K17 & K13 & K31 & K29 & K47 & K20 & K21 & K19 & K51p & K51 & K52 & K33 & K53
            & K35 & K43 & K45 & K48 & K39 & K42 & K50 & K0 & Ksfr) K8 Kanc Khome Klid
           (Kv & Kro & Kc1 & Kc2 & Kc3 & Kw1 & Kw2 & Kw3 & Kw4 & Kan & Kd1 & Kd2) Kd.
    pose proof (NativeSweep.native_res_of_open lp pool oc bcc INV (v_s st0) Kro Kd) as Kr.
    (* the keeps at GPx / GPxn *)
    assert (X16 : BhvStep.set_keep pool oc GPxn Qk).
    { intros m st w m1 (Hnw & HG) Hst HQ Hw Hop S. split; [ exact Hnw | ].
      destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (proj2 (K16 m st w m1 (conj Hnw H) Hst HQ Hw Hop S))).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (proj2 (L16 m st w m1 (conj Hnw H) Hst HQ Hw Hop S)))). }
    assert (X35 : BhvStep.hb_keep pool oc GPxn Qk).
    { intros m st w z m1 m2 (Hnw & HG) Hst HQ Hw Hop Hz S1 S2. split; [ exact Hnw | ].
      destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (proj2 (K35 m st w z m1 m2 (conj Hnw H) Hst HQ Hw Hop Hz S1 S2))).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (proj2 (L35 m st w z m1 m2 (conj Hnw H) Hst HQ Hw Hop Hz S1 S2)))). }
    assert (X14 : BhvStep.setf_keep pool oc GPx Qk).
    { intros m st w m1 HG h1 h2 h3 h4 h5. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K14 m st w m1 H h1 h2 h3 h4 h5)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L14 m st w m1 H h1 h2 h3 h4 h5))). }
    assert (X15 : BhvStep.addi_keep pool oc GPx Qk).
    { intros m st w old m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K15 m st w old m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L15 m st w old m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X17 : BhvStep.ori_keep pool oc GPx Qk).
    { intros m st w old m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K17 m st w old m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L17 m st w old m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X31 : BhvStep.sumf_keep pool oc GPx Qk).
    { intros m st w a1 a2 m1 HG h1 h2 h3 h4 h5 h6 h7. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K31 m st w a1 a2 m1 H h1 h2 h3 h4 h5 h6 h7)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L31 m st w a1 a2 m1 H h1 h2 h3 h4 h5 h6 h7))). }
    assert (X29 : BhvStep.deact_keep pool oc GPx Qk).
    { intros m st w m1 HG h1 h2 h3 h4 h5. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K29 m st w m1 H h1 h2 h3 h4 h5)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L29 m st w m1 H h1 h2 h3 h4 h5))). }
    assert (X47 : BhvStep.sit_keep pool oc GPx Qk).
    { intros m st w a m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K47 m st w a m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L47 m st w a m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X20 : BhvStep.srf_keep pool oc sb GPx Qk).
    { intros m st w z u m1 m2 HG h1 h2 h3 h4 h5 h6 h7 h8. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K20 m st w z u m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L20 m st w z u m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8))). }
    assert (X21 : BhvStep.sri_keep pool oc sb GPx Qk).
    { intros m st w z u ri m1 m2 HG h1 h2 h3 h4 h5 h6 h7 h8 h9. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K21 m st w z u ri m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8 h9)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L21 m st w z u ri m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8 h9))). }
    assert (X19 : BhvStep.sir_keep pool oc sb GPx Qk).
    { intros m st w z u ri m1 m2 HG h1 h2 h3 h4 h5 h6 h7 h8 h9. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K19 m st w z u ri m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8 h9)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L19 m st w z u ri m1 m2 H h1 h2 h3 h4 h5 h6 h7 h8 h9))). }
    assert (X51p : BhvStep.par51_ok pool oc GPx Qk).
    { intros m st w HG h1 h2 h3 h4. destruct HG as [(Ho & H) | (E & R & H)].
      - exact (K51p m st w H h1 h2 h3 h4).
      - destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (L51p m st w H h1 h2 h3 h4). }
    assert (X51 : BhvStep.pbc_keep pool oc GPx Qk).
    { intros m st w po a old m1 HG h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K51 m st w po a old m1 H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L51 m st w po a old m1 H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))). }
    assert (X52 : BhvStep.atex_keep pool oc GPx Qk).
    { intros m st w old m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K52 m st w old m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L52 m st w old m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X33 : BhvStep.bb_keep pool oc GPx Qk).
    { intros m st w old m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K33 m st w old m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L33 m st w old m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X53 : BhvStep.dr_keep pool oc GPx Qk).
    { intros m st w old m1 HG h1 h2 h3 h4 h5 h6. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K53 m st w old m1 H h1 h2 h3 h4 h5 h6)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L53 m st w old m1 H h1 h2 h3 h4 h5 h6))). }
    assert (X43 : BhvStep.hbo_keep pool oc GPx Qk).
    { intros m st w z z2 m1 m2 m3 HG h1 h2 h3 h4 h5 h6 h7 h8 h9. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K43 m st w z z2 m1 m2 m3 H h1 h2 h3 h4 h5 h6 h7 h8 h9)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L43 m st w z z2 m1 m2 m3 H h1 h2 h3 h4 h5 h6 h7 h8 h9))). }
    assert (X48 : BhvStep.phys_keep pool oc GPx Qk).
    { intros m st w z1 z2 z3 m1 m2 m3 m4 m5 m6 HG h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K48 m st w z1 z2 z3 m1 m2 m3 m4 m5 m6 H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L48 m st w z1 z2 z3 m1 m2 m3 m4 m5 m6 H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))). }
    assert (X39 : BhvStep.la_keep lp pool oc GPx Qk).
    { intros m st w ta oa bt m1 HG h1 h2 h3 h4 h5 h6 h7. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K39 m st w ta oa bt m1 H h1 h2 h3 h4 h5 h6 h7)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L39 m st w ta oa bt m1 H h1 h2 h3 h4 h5 h6 h7))). }
    assert (X42 : BhvStep.lcd_keep lp pool oc GPx Qk).
    { intros m st w ta oa bt m1 HG h1 h2 h3 h4 h5 h6 h7. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K42 m st w ta oa bt m1 H h1 h2 h3 h4 h5 h6 h7)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L42 m st w ta oa bt m1 H h1 h2 h3 h4 h5 h6 h7))). }
    assert (X50 : BhvStep.scale_keep pool oc GPx Qk).
    { intros m st w m1 m2 m3 HG h1 h2 h3 h4 h5 h6 h7. destruct HG as [(Ho & H) | (E & R & H)].
      - left. exact (conj Ho (K50 m st w m1 m2 m3 H h1 h2 h3 h4 h5 h6 h7)).
      - right. destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (conj E (conj R (L50 m st w m1 m2 m3 H h1 h2 h3 h4 h5 h6 h7))). }
    assert (X0 : BhvStep.begin_ok lp pool oc GPx Qk).
    { intros m st w HG h1 h2 h3 h4. destruct HG as [(Ho & H) | (E & R & H)].
      - exact (K0 m st w H h1 h2 h3 h4).
      - destruct (K8 E) as (L16 & L14 & L15 & L17 & L31 & L29 & L47 & L20 & L21 & L19 & L51p & L51 & L52 & L33 & L53 & L35 & L43 & L48 & L39 & L42 & L50 & L0). exact (L0 m st w H h1 h2 h3 h4). }
    unfold BhvStep.row_keeps.
    refine (conj (t_set X16) _).
    refine (conj (t_setf X14) _).
    refine (conj (t_addi X15) _).
    refine (conj (t_ori X17) _).
    refine (conj (t_addf K13 Kanc) _).
    refine (conj (t_sumf X31) _).
    refine (conj (t_deact X29) _).
    refine (conj (t_sit X47) _).
    refine (conj (t_srf X20) _).
    refine (conj (t_sri X21) _).
    refine (conj (t_sir X19) _).
    refine (conj (t_par51 X51p) _).
    refine (conj (t_pbc X51) _).
    refine (conj (t_atex X52) _).
    refine (conj (t_bb X33) _).
    refine (conj (t_dr X53) _).
    refine (conj (t_hb X35) _).
    refine (conj (t_hbo X43) _).
    refine (conj (t_home H0 K45 Khome Klid) _).
    refine (conj (t_phys X48) _).
    refine (conj (t_la X39) _).
    refine (conj (t_lcd X42) _).
    refine (conj (t_scale X50) _).
    refine (conj (t_begin X0) _).
    refine (conj (t_sfr Ksfr) _).
    refine (conj (Kv) _).
    refine (conj (Kr) _).
    refine (conj (Kc1) _).
    refine (conj (Kc2) _).
    refine (conj (sc_of_w Kc3) _).
    refine (conj (Kw1) _).
    refine (conj (Kw2) _).
    refine (conj (Kw3) _).
    refine (conj (wd_of_w Kw4) _).
    refine (conj (an_of_w Kan) _).
    refine (conj (Kd1) _).
    exact (dtf_of_w Kd2).
  Qed.
End Rows.

(* the keeps at the s8 ghost are the ghost keeps at start state s8 *)
Lemma gk_8 : forall lp bm bc0 oc0 SafeB go pool oc sb st0 X, v_s st0 = OW.CANS ->
  ghost_keeps lp bm bc0 oc0 SafeB go pool oc sb ObjInv.s8 X -> ghost_keeps_8 lp bm bc0 oc0 SafeB pool oc sb st0 X.
Proof.
  intros lp bm bc0 oc0 SafeB go pool oc sb st0 X E GK. unfold ghost_keeps_8.
  assert (EQ : ObjFamily.Qfam (v_s st0) = ObjFamily.Qfam (v_s ObjInv.s8)) by (rewrite E; reflexivity).
  rewrite EQ.
  destruct GK as (K16 & K14 & K15 & K17 & K13 & K31 & K29 & K47 & K20 & K21 & K19 & K51p & K51 & K52 & K33 & K53
            & K35 & K43 & K45 & K48 & K39 & K42 & K50 & K0 & _).
  exact (conj K16 (conj K14 (conj K15 (conj K17 (conj K31 (conj K29 (conj K47 (conj K20 (conj K21
          (conj K19 (conj K51p (conj K51 (conj K52 (conj K33 (conj K53 (conj K35 (conj K43 (conj K48
          (conj K39 (conj K42 (conj K50 K0))))))))))))))))))))).
Qed.
