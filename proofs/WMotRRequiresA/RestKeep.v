(* ======================================================================= *)
(* RestKeep.v -- the object-script rows ANIMATE (0x28), DROP_TO_FLOOR      *)
(* (0x1E) and the water droplet's params pin, at the step invariant INV_k  *)
(* (GOAL 2 objects, M25; dropped from ObjRows.rest_keeps).                 *)
(*                                                                         *)
(* inv_g0:  INV_k's real memory agrees with a Pobjl memory g0 (the ghost,  *)
(*   or its frame-boundary witness) off the cursor, slot k's VM cells and  *)
(*   the few cells the pole window / the cannon's tail relax.  So:         *)
(* wd_dp_k:  the params' behavior field is obj_w's ow_dp.                  *)
(* dtf_ff_k: find_floor's entry facts are obj_w's ow_surf_obj: every       *)
(*   partition word walks the node pool (swalk) to NULL.                   *)
(* t_an:   ANIMATE's four stores, followed by the ghost.  The stored       *)
(*   pointer curAnim is read out of the real memory (oAnimations[index]):  *)
(*   its block is SafeB (MWF's R7 twice, from the pool, itself SafeB       *)
(*   through gMarioState->marioObj) and is mapped by every injection that  *)
(*   closes the ghost.                                                     *)
(* t_dtf:  DROP_TO_FLOOR: the find_floor_height run is followed by int     *)
(*   stores into find_floor's statics (FfhGhost), then oPosY and           *)
(*   oMoveFlags.                                                           *)
(* t_an / t_dtf take the keep at the GHOST (Pobjl, slot k at its start     *)
(* state); ObjStep supplies it (an_g: ObjFldLo; dtf_g: TyPosKeep).         *)
(* an_cls / dtf_cls: which live scripts run the two commands (vm).         *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor mario behavior_data surface_collision surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Interp.CMem CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM FloorList.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ClearKeep BhvStep ObjFamily ObjInv ObjExit ObjSelf ObjRows ObjFloorH FfhGhost.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module CM := SM64.Proofs.Interp.CMem.

(* ---------------------------------------------------------------------- *)
(* 1. The census: ANIMATE is never bhvMario's nor bhvCannon's; a live      *)
(*    script running DROP_TO_FLOOR is no special one and not bhvRedCoin.   *)
(* ---------------------------------------------------------------------- *)
Lemma an_cls_ok : forallb (fun st => implb (opc st =? 40)
    (negb (Pos.eqb (v_s st) OW.MARIOS) && negb (Pos.eqb (v_s st) OW.CANS))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma an_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 40 ->
  v_s st <> OW.MARIOS /\ v_s st <> OW.CANS.
Proof.
  intros st w Hst Hw Ho. pose proof (proj1 (forallb_forall _ _) an_cls_ok st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw, Ho in H. change (40 =? 40) with true in H. cbn [implb] in H.
  apply andb_prop in H as [H1 H2]. apply negb_true_iff in H1, H2.
  split; intros E; rewrite E, Pos.eqb_refl in *; discriminate.
Qed.

Lemma cans_sp : In OW.CANS OW.sp_scripts.
Proof.
  assert (T : existsb (Pos.eqb OW.CANS) OW.sp_scripts = true) by (vm_compute; reflexivity).
  apply existsb_exists in T as (x & Hx & E). apply Pos.eqb_eq in E. rewrite E. exact Hx.
Qed.

Lemma dtf_cls_ok : forallb (fun st => implb (opc st =? 30)
    (negb (existsb (Pos.eqb (v_s st)) OW.sp_scripts) && negb (Pos.eqb (v_s st) OW.REDS))) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* PERF TRAP: over variables; with sp_scripts / vm_tab in the term the Qed
   conversion unfolds the table and does not end *)
Lemma cls_gen : forall (tab : list vst) (L : list ident) (r : ident) (o : Z),
  forallb (fun st => implb (opc st =? o) (negb (existsb (Pos.eqb (v_s st)) L) && negb (Pos.eqb (v_s st) r))) tab = true ->
  forall st w, In st tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = o ->
  ~ In (v_s st) L /\ v_s st <> r.
Proof.
  intros tab L r o A st w Hst Hw Ho. pose proof (proj1 (forallb_forall _ _) A st Hst) as H. cbv beta in H.
  unfold opc, w0 in H. rewrite Hw, Ho, Z.eqb_refl in H. cbn [implb] in H.
  apply andb_prop in H as [H2 H3]. apply negb_true_iff in H2, H3. split.
  - intros Hin. assert (T : existsb (Pos.eqb (v_s st)) L = true)
      by (apply existsb_exists; exists (v_s st); split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite T in H2. discriminate H2.
  - intros E. rewrite E, Pos.eqb_refl in H3. discriminate H3.
Qed.

Lemma dtf_cls : forall st w, In st vm_tab -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 30 ->
  ~ In (v_s st) OW.sp_scripts /\ v_s st <> OW.REDS.
Proof. exact (cls_gen vm_tab OW.sp_scripts OW.REDS 30 dtf_cls_ok). Qed.

(* ---------------------------------------------------------------------- *)
(* 2. Generic bricks                                                       *)
(* ---------------------------------------------------------------------- *)
(* the cut (ObjExit) of a real memory at the ghost's nextblock *)
Lemma nvB_cut : forall P g m, BhvStep.nvB P g m -> BhvStep.nvB P g (ObjExit.cut (Mem.nextblock g) m).
Proof.
  intros P g m (PB & NC). split.
  - intros b ofs k p Hb. rewrite ObjExit.cut_perm. split; [ intros (_ & Hp) | intros Hp; split; [ exact Hb | ] ];
      [ exact (proj1 (PB b ofs k p Hb) Hp) | exact (proj2 (PB b ofs k p Hb) Hp) ].
  - intros b ofs Hb Hr Hne. exact (NC b ofs Hb (proj2 (proj1 (ObjExit.cut_perm _ _ _ _ _ _) Hr)) Hne).
Qed.

(* a pointer read out of a block a closing injection of g maps, in a real
   memory whose changed bytes name only blocks it maps, is mapped *)
Lemma closed_load : forall P gp g m ch b z b' o', closed_by gp g -> BhvStep.nvB P g m ->
  Ple (Mem.nextblock g) (Mem.nextblock m) -> (forall x, P x -> gp x <> None) ->
  gp b <> None -> Mem.load ch m b z = Some (Vptr b' o') -> gp b' <> None.
Proof.
  intros P gp g m ch b z b' o' Hc NV Hle HP Hb L.
  pose proof (ObjExit.nvB_closed P gp g _ Hc (nvB_cut _ _ _ NV) (ObjExit.cut_nb _ _) HP) as Hc2.
  destruct (gp b) as [[b1 d1] |] eqn:E; [ | contradiction ].
  assert (Vb : Plt b (Mem.nextblock g)) by exact (closed_valid_mapped _ _ _ _ _ Hc E).
  rewrite <- (ObjExit.cut_load_old _ m ch b z Hle Vb) in L.
  destruct Hc2 as (_ & Hi). destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ Hi L E) as (v2 & _ & Iv).
  inv Iv. congruence.
Qed.

(* a node-pool walk is a well-formed list off any block but the pool's (the
   block is allocated as soon as the walk reads it) *)
Lemma swalk_wf : forall (g m : mem) (A : block -> Prop) P no, ~ A P ->
  (forall ch z v, Mem.load ch g P z = Some v -> Mem.load ch m P z = Some v) ->
  forall f v l, OW.swalk P no g f v = Some l -> wf_list m A v.
Proof.
  intros g m A P no Na K f. induction f as [| f IH]; intros v l H; [ discriminate H | ].
  cbn [OW.swalk] in H. destruct v as [ | i | | | | b o ]; try discriminate H.
  - destruct (Int.eq i Int.zero) eqn:E; [ | discriminate H ]. apply Int.same_if_eq in E. subst i. constructor.
  - destruct (Pos.eqb b P) eqn:Eb; [ | discriminate H ]. apply Pos.eqb_eq in Eb. subst b.
    destruct (OW.in_np no (Ptrofs.unsigned o)); [ cbn [andb] in H | discriminate H ].
    rewrite !CM.load_eq in H.
    destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_SURF)))); [ | discriminate H ].
    destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx |] eqn:L2; [ | discriminate H ].
    destruct (OW.swalk P no g f nx) as [l' |] eqn:Hw; [ | discriminate H ].
    apply K in L2.
    apply wf_cons with nx; [ | exact Na | exact L2 | exact (IH nx l' Hw) ].
    destruct (Mem.load_valid_access _ _ _ _ _ L2) as (Rp & _).
    apply (Mem.perm_valid_block _ _ _ _ _ (Rp _ ltac:(cbn [size_chunk]; split; [ apply Z.le_refl | lia ]))).
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. The rows at INV_k                                                    *)
(* ---------------------------------------------------------------------- *)
Section RK.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Notation MWF := (MWF_real lp bm bc0 oc0 SafeB).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  Variables (go pool : block) (oc : Z) (bcc : block).
  Hypothesis Hgo : Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Hypothesis Hoc : 0 <= oc <= 145312.

  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Notation scr := (BhvStep.scr_b lp).
  Notation cur := (BhvStep.cur go pool oc).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).
  Notation HL := (ObjInv.HLk st0 pool oc).
  Notation GP := (ObjRows.GP lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjRows.GR lp pool oc bcc nb0).
  Notation GPs := (ObjInv.GPs lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation okA := (ObjInv.okA st0).

  (* the cells the ghost's witness and the ghost may differ at *)
  Definition Rx (b : block) (o : Z) : Prop := ObjInv.Rc pool oc b o \/ ObjInv.Rt pool oc b o.

  Lemma gps_g0x : forall s g, GPs s g ->
    exists g0, Pobjl g0 /\ X g0 /\ Mem.unchanged_on (fun b o => ~ Rx b o) g0 g.
  Proof using Type.
    clear.
    intros s g [(_ & Hp & _ & HX) | [(_ & g0 & (Hp & _ & HX) & U & _) | [(_ & _ & Hp & _ & HX) | [(_ & _ & Hp & _ & HX)
                | (_ & _ & _ & g1 & a & p & t & H1 & U & _)]]]].
    - exists g. exact (conj Hp (conj HX (Mem.unchanged_on_refl _ _))).
    - exists g0. split; [ exact Hp | split; [ exact HX | ] ].
      apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o Hb _ E. exact (Hb (or_introl E)).
    - exists g. exact (conj Hp (conj HX (Mem.unchanged_on_refl _ _))).
    - exists g. exact (conj Hp (conj HX (Mem.unchanged_on_refl _ _))).
    - assert (HP1 : Pobjl g1 /\ X g1)
        by (destruct H1 as [(_ & Hp & _ & HX) | (Hp & _ & HX)]; exact (conj Hp HX)).
      exists g1. split; [ exact (proj1 HP1) | split; [ exact (proj2 HP1) | ] ].
      apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o Hb _ E. exact (Hb (or_intror E)).
  Qed.

  Theorem inv_g0 : forall s m, INV s m ->
    exists g0, Pobjl g0 /\ X g0 /\ Mem.unchanged_on (fun b o => Pfr b o /\ ~ Rx b o) g0 m.
  Proof using Type.
    clear.
    intros s m (_ & _ & _ & _ & g & Hg & _ & U & _).
    destruct (gps_g0x s g Hg) as (g0 & Hp & HX & U0). exists g0. split; [ exact Hp | split; [ exact HX | ] ].
    apply (Mem.unchanged_on_trans _ _ g).
    - exact (Mem.unchanged_on_implies _ _ _ _ U0 (fun b o H _ => proj2 H)).
    - exact (Mem.unchanged_on_implies _ _ _ _ U (fun b o H _ => proj1 H)).
  Qed.

  (* a block off the pool and the cursor reads the same *)
  Lemma ld_off : forall g0 m b, Mem.unchanged_on (fun b o => Pfr b o /\ ~ Rx b o) g0 m ->
    Mem.valid_block g0 b -> b <> pool -> b <> bcc -> forall ch z, Mem.load ch m b z = Mem.load ch g0 b z.
  Proof using Type.
    clear. intros g0 m b U V Np Nb ch z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V).
    intros i _. split; [ split; [ exact Nb | intros (E & _); exact (Np E) ] | ].
    intros [(E & _) | (E & _)]; exact (Np E).
  Qed.

  Lemma sym_off : forall id b x bx, Genv.find_symbol G id = Some b -> Genv.find_symbol G x = Some bx ->
    Pos.eqb id x = false -> b <> bx.
  Proof using Type.
    clear. intros id b x bx H1 H2 N E. subst bx.
    assert (E : id = x) by (eapply Genv.genv_vars_inj; eassumption). subst x. rewrite Pos.eqb_refl in N. discriminate N.
  Qed.

  Lemma sym_ld : forall g0 m id b, Pobjl g0 -> Mem.unchanged_on (fun b o => Pfr b o /\ ~ Rx b o) g0 m ->
    Genv.find_symbol G id = Some b -> Pos.eqb id ObjSelf.POOL = false -> Pos.eqb id BhvStep.BS._gCurBhvCommand = false ->
    forall ch z, Mem.load ch m b z = Mem.load ch g0 b z.
  Proof using Hbcc Hpool.
    intros g0 m id b HP U Hs N1 N2. apply (ld_off g0 m b U (ObjInv.sym_valid lp bm bc0 oc0 SafeB g0 id b HP Hs)).
    - exact (sym_off _ _ _ _ Hs Hpool N1).
    - exact (sym_off _ _ _ _ Hs Hbcc N2).
  Qed.

  (* ---- the droplet's params ---- *)
  Theorem wd_dp_k : BhvStep.wd_dp lp INV.
  Proof using Hbcc Hpool.
    clear - Hbcc Hpool.
    intros s m p bp HI Hin Hs. destruct (inv_g0 s m HI) as (g0 & HP & _ & U).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C)).
    destruct (OW.ow_dp _ _ _ _ _ _ _ _ _ _ _ _ C p bp Hin Hs) as (bwd & Hb & L).
    exists bwd. split; [ exact Hb | ].
    assert (N : Pos.eqb p ObjSelf.POOL = false /\ Pos.eqb p BhvStep.BS._gCurBhvCommand = false).
    { assert (A : forallb (fun p => negb (Pos.eqb p ObjSelf.POOL) && negb (Pos.eqb p BhvStep.BS._gCurBhvCommand)) BhvStep.dparams = true)
        by (vm_compute; reflexivity).
      rewrite forallb_forall in A. specialize (A p Hin). apply andb_prop in A as [A1 A2].
      apply negb_true_iff in A1, A2. exact (conj A1 A2). }
    rewrite (sym_ld g0 m p bp HP U Hs (proj1 N) (proj2 N)). exact L.
  Qed.

  (* ---- find_floor's entry facts ---- *)
  Theorem dtf_ff_k : BhvStep.dtf_ff lp INV.
  Proof using Hbcc Hpool.
    clear - Hbcc Hpool.
    intros s m HI. destruct (inv_g0 s m HI) as (g0 & HP & _ & U).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & _ & _ & _ & _ & _ & _ & C)).
    assert (Ep : pool' = pool) by (unfold ObjSelf.POOL in Hpool; congruence). subst pool'.
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Hle.
    assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b).
    { intros id b Hs. exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc0 oc0 SafeB g0 id b HP Hs) Hle). }
    split; [ intros b (id & _ & Hs); exact (VS id b Hs) | split; [ intros id bp _ Hs; exact (VS id bp Hs) | ] ].
    intros hd (id & bp & o & Hin & Hs & Hl). cbn [Mem.loadv] in Hl.
    assert (N : Pos.eqb id ObjSelf.POOL = false /\ Pos.eqb id BhvStep.BS._gCurBhvCommand = false).
    { assert (A : forallb (fun p => negb (Pos.eqb p ObjSelf.POOL) && negb (Pos.eqb p BhvStep.BS._gCurBhvCommand)) part_ids = true)
        by (vm_compute; reflexivity).
      rewrite forallb_forall in A. specialize (A id Hin). apply andb_prop in A as [A1 A2].
      apply negb_true_iff in A1, A2. exact (conj A1 A2). }
    rewrite (sym_ld g0 m id bp HP U Hs (proj1 N) (proj2 N)) in Hl.
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & HPn & _ & _ & _ & W).
    destruct (W id bp _ hd Hin Hs Hl) as (l & Hw & _).
    assert (NG : forall id' b, Genv.find_symbol G id' = Some b -> P <> b).
    { intros id' b Hs' ->. pose proof (Genv.genv_symb_range _ _ Hs') as R. unfold Plt, Ple in *. lia. }
    apply (swalk_wf g0 m (is_static G) P no) with (f := OW.SFUEL) (l := l); [ | | exact Hw ].
    - intros (id' & _ & Hs'). exact (NG id' P Hs' eq_refl).
    - intros ch z v L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ].
      intros i _. split; [ split; [ exact (NG _ _ Hbcc) | intros (E & _); exact (NG _ _ Hpool E) ] | ].
      intros [(E & _) | (E & _)]; exact (NG _ _ Hpool E).
  Qed.

  (* ---- the two keeps, off the ghost's ---- *)
  Ltac ginv H m := destruct H as (Hn & Hc & Hcp & Hhl & g & HGs & Hgn & U & NV);
    assert (Hgr : GR g m) by exact (conj Hgn (conj U NV)).
  Ltac ghl st w m Hst HQ Hw Ho Hhl :=
    assert (Hh : forall m', HL st m');
    [ intros m'; apply (ObjInv.hl_same st0 pool oc st w m m' Hst HQ Hw); [ rewrite Ho; reflexivity | exact Hhl ] | ].
  (* outside the pole window, sL and word 14: GPx; not at the cannon: GP *)
  Ltac gout_ HGs g st w Hst Hw Ho Nc :=
    assert (HG : okA st /\ GP g) by (destruct HGs as [HG | [(Hwp & _) | [(Ec & Es & _) | [(Ec & Hr & HG) | (Ec & Es & E14 & _)]]]];
      [ exact HG | exfalso; exact (ObjInv.W_not st w _ Hst Hwp Hw Ho ltac:(lia) ltac:(lia) ltac:(lia))
      | exfalso; exact (Nc Ec) | exfalso; exact (Nc Ec) | exfalso; exact (Nc Ec) ]).

  (* a block the stored curAnim points into: SafeB, and mapped by every
     injection closing the ghost *)
  Definition Pan (g : mem) (b : block) : Prop :=
    SafeB b /\ forall gp, closed_by gp g -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) -> gp b <> None.

  Definition an_ghost : Prop := forall g st w va v1 v3 ga gb gc gd, GP g -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 40 -> BhvStep.pvok (Pan g) va ->
    Mem.store Mint32 g pool (oc + 56 + 4) va = Some ga ->
    Mem.store Mint16signed ga pool (oc + 56 + 8) v1 = Some gb ->
    Mem.store Mint32 gb pool (oc + 56 + 16) (Vint Int.zero) = Some gc ->
    Mem.store Mint16signed gc pool (oc + 56 + 2) v3 = Some gd -> GP gd.

  Lemma pool_safe : forall g, Pobjl g -> SafeB pool.
  Proof using Hpool.
    clear - Hpool. intros g HP.
    pose proof HP as ((_ & _ & HM) & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & _ & _ & _ & _ & _ & _ & C)).
    assert (Ep : pool' = pool) by (unfold ObjSelf.POOL in Hpool; congruence). subst pool'.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & _ & _ & L & _).
    apply (mwf_real_chase_root lp bm bc0 oc0 SafeB mario._marioObj 136 g pool (Ptrofs.repr (k * OW.OSZ)));
      [ vm_compute; reflexivity | vm_compute; reflexivity | exact HM | exact L ].
  Qed.

  Theorem t_an : an_ghost -> BhvStep.an_keep pool oc INV Qk.
  Proof using Hbcc Hpool Hpg Hbp Hoc HSafeB_scr.
    intros K m st w m1 HI Hst HQ Hw Ho [-> | (bt & ot & va & v1 & v3 & ma & mb & mc & L1 & L2 & S1 & S2 & S3 & S4)]; [ exact HI | ].
    destruct (an_cls st w Hst Hw Ho) as (_ & Nc').
    assert (Nc : v_s st0 <> OW.CANS)
      by (intros E; exact (Nc' (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E))).
    ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho Nc.
    destruct HG as (Hoa & HG). pose proof HG as (HP & HV & HX).
    assert (Hv : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hpool).
    pose proof HP as ((_ & _ & HM) & _).
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Hle.
    assert (St : forall b ofs b' o', SafeB b -> Mem.loadv Mptr m (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { apply (BhvStep.closed_nvB SafeB scr g m NV HSafeB_scr).
      - intros b Hb. exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM b Hb).
      - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb L). }
    assert (Hva : BhvStep.pvok (Pan g) va).
    { destruct va as [ | | | | | b o ]; try exact I.
      assert (U1 : Ptrofs.unsigned (Ptrofs.repr (oc + 136 + 4 * 38)) = oc + 136 + 4 * 38)
        by (apply Ptrofs.unsigned_repr; rewrite BhvStep.maxu; lia).
      split.
      - assert (SafeB bt).
        { apply (St pool (Ptrofs.repr (oc + 136 + 4 * 38)) bt ot (pool_safe g HP)). cbn [Mem.loadv]. rewrite U1. exact L1. }
        exact (St _ _ _ _ H L2).
      - intros gp Hcl Hsy.
        assert (HS : forall x, scr x -> gp x <> None) by (intros x (id & _ & Hs); exact (Hsy id x Hs)).
        assert (Hbt : gp bt <> None) by exact (closed_load scr gp g m _ _ _ _ _ Hcl NV Hle HS (Hsy _ _ Hpool) L1).
        exact (closed_load scr gp g m _ _ _ _ _ Hcl NV Hle HS Hbt L2). }
    destruct (ObjRows.gr_st lp pool oc bcc nb0 g m _ _ _ _ Hgr Hv S1) as (ga & T1 & R1 & V1).
    destruct (ObjRows.gr_st lp pool oc bcc nb0 ga ma _ _ _ _ R1 V1 S2) as (gb & T2 & R2 & V2).
    destruct (ObjRows.gr_st lp pool oc bcc nb0 gb mb _ _ _ _ R2 V2 S3) as (gc & T3 & R3 & V3).
    destruct (ObjRows.gr_st lp pool oc bcc nb0 gc mc _ _ _ _ R3 V3 S4) as (gd & T4 & R4 & V4).
    assert (HGd : GP gd) by exact (K g st w va v1 v3 ga gb gc gd HG Hst HQ Hw Ho Hva T1 T2 T3 T4).
    assert (Hc4 : cur m1) by exact (ObjRows.cur_st go pool oc Hpg _ _ _ _ _ (ObjRows.cur_st go pool oc Hpg _ _ _ _ _
      (ObjRows.cur_st go pool oc Hpg _ _ _ _ _ (ObjRows.cur_st go pool oc Hpg _ _ _ _ _ Hc S1) S2) S3) S4).
    refine (ObjRows.inv_fin lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X st Hcp Hoa m m1 gd Hn _ Hc4 HGd R4 (Hh _)).
    rewrite (Mem.nextblock_store _ _ _ _ _ _ S4), (Mem.nextblock_store _ _ _ _ _ _ S3),
      (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S1). apply Ple_refl.
  Qed.

  Definition dtf_ghost : Prop := forall g st w g1 h fl i g2 g3, GP g -> In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 30 -> FfhGhost.ss G g g1 ->
    Mem.store Mfloat32 g1 pool (oc + 136 + 4 * 7) (Vsingle h) = Some g2 ->
    Mem.load Mint32 g2 pool (oc + 136 + 4 * 25) = Some (Vint fl) ->
    Mem.store Mint32 g2 pool (oc + 136 + 4 * 25) (Vint i) = Some g3 -> GP g3.

  Theorem t_dtf : dtf_ghost -> BhvStep.dtf_keep lp pool oc INV Qk.
  Proof using H12 Hgo Hbcc Hpool Hpg Hbp Hoc.
    intros K m st w m1 HI Hst HQ Hw Ho (fx & fy & fz & tc & mA & h & mB & fl & _ & _ & _ & Hcall & Uns & Pm & S1 & L2 & S2).
    destruct (dtf_cls st w Hst Hw Ho) as (Nsp & _).
    assert (Nc : v_s st0 <> OW.CANS).
    { intros E. apply Nsp. rewrite (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E).
      exact cans_sp. }
    ginv HI m. ghl st w m Hst HQ Hw Ho Hhl. gout_ HGs g st w Hst Hw Ho Nc.
    destruct HG as (Hoa & HG). pose proof HG as (HP & HV & HX).
    assert (Hv : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hpool).
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Hle.
    destruct (FfhGhost.ffh_ghost G (BhvStep.sc_cenv_has lp H12) (BhvStep.sc_ffl_pin lp H12)
                (BhvStep.fun_sc lp H12 _ _ BhvStep.dm_ff0) Pfr scr g
                (fun id b _ Hs => ObjInv.sym_valid lp bm bc0 oc0 SafeB g id b HP Hs) m _ _ _ _ _ _ U NV Hcall)
      as (g1 & Hss & U1 & NV1).
    pose proof (FfhGhost.ss_nb _ _ _ Hss) as En.
    assert (Hv1 : Mem.valid_block g1 pool) by (unfold Mem.valid_block; rewrite En; exact Hv).
    assert (R1 : GR g1 mA) by (split; [ rewrite En; exact Hgn | exact (conj U1 NV1) ]).
    destruct (ObjRows.gr_st lp pool oc bcc nb0 g1 mA _ _ _ _ R1 Hv1 S1) as (g2 & T1 & R2 & V2).
    rewrite (ObjRows.ld_gr lp go pool oc bcc Hpg Hbp nb0 g2 mB _ _ R2 V2) in L2
      by (left; unfold OW.O_CMD; cbn [size_chunk]; lia).
    destruct (ObjRows.gr_st lp pool oc bcc nb0 g2 mB _ _ _ _ R2 V2 S2) as (g3 & T2 & R3 & V3).
    assert (HGd : GP g3) by exact (K g st w g1 h fl _ g2 g3 HG Hst HQ Hw Ho Hss T1 L2 T2).
    assert (HcA : cur mA) by exact (BhvStep.ns_cur lp go pool oc Hgo bcc Hbcc Hpool m mA Uns Hc).
    assert (Hc3 : cur m1) by exact (ObjRows.cur_st go pool oc Hpg _ _ _ _ _ (ObjRows.cur_st go pool oc Hpg _ _ _ _ _ HcA S1) S2).
    refine (ObjRows.inv_fin lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X st Hcp Hoa m m1 g3 Hn _ Hc3 HGd R3 (Hh _)).
    rewrite (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S1).
    exact (Mem.unchanged_on_nextblock _ _ _ Uns).
  Qed.
End RK.
