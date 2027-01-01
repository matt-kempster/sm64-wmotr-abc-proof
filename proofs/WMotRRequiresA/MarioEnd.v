(* ======================================================================= *)
(* MarioEnd.v -- Mario's object's whole turn: NonTerTurn.Hmario_turn from    *)
(* named rows.                                                              *)
(*   ENTRY       the memory bhv_mario_update starts in, seen from the turn's *)
(*               start m0: MarioRel.LS off the cells the script's own words  *)
(*               write, his oFlags still, his hitbox m0's or the script's    *)
(*   EMB         what the turn wants after execute_mario_action beside H and *)
(*               more (Hema's part)                                         *)
(*   upd_stage   bhv_mario_update: ENTRY to QB; MarioTurn.mario_upd at the   *)
(*               stages MID (MarioRaw) and QB with SpW                      *)
(*   mario_turn  the turn: MarioCou.mario_cou, the tail, the freed local,    *)
(*               MarioRel.rel_h5                                            *)
(* The rows it still asks (none is new to the plan, none proved here):       *)
(*   Hema     holdp and more after execute_mario_action.  hold and more:   *)
(*             EmaAll.ema_HM, given the frame's facts at the entry and     *)
(*             HoldKeep.his after it.  places (lids' and boxes' matrices)   *)
(*             is not in it: MF keeps no matrix cell; it is (b) below       *)
(*   Hemb     EMB after it.  Both are proved in EmaRow (EmaEnt, EmaAll,     *)
(*             EmaAfter, EmaTurn), at the turns whose start has Xt.          *)
(* eb_vw does not say HoldFrame.weq: FALSE between his action and the copy  *)
(* (beside the buddy his state has moved, his object not yet).              *)
(* His oFlags at the turn's start are MarioStill.mflg, carried in H5.        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjLoop ObjPhase ObjSelf LinkWalk SurfObj SurfXf BhvVM BhvStep ClearKeep FfWorld TabDef.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidReal LidPlace LidUpd LidView SavePin HoldMore BuddyPlace BuddyEnv BuddyFit ObjLists NonTerWalk NonTerTurn OtherKeep SpawnWalk SpawnHold SlotUpd SlotMore BoxHold CoinHold SurfSame ListRel CopyHold.
From SM64.Proofs.WMotRRequiresA Require SurfSo ParticleBits MarioTurn MarioRow MarioStage MarioPart MarioRaw MarioCopy MarioCou MarioRel EmaCall.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module NW := NonTerWalk.
Module NT := NonTerTurn.
Module CH := CoinHold.
Module MR := MarioRaw.
Module ME := MarioRel.
Module OP := ObjPhase.
Notation fr := SurfXf.fr.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 120.

(* his cells that neither the frame's first writes nor his script's words before the native touch *)
Definition DA (d : Z) : Prop := 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 140 <= d < 144 /\ ~ 148 <= d < 152 /\ ~ 156 <= d < 160 /\ ~ 336 <= d < 344 /\ ~ 348 <= d < 356
  /\ ~ 396 <= d < 400 /\ ~ 460 <= d < 502 /\ ~ 504 <= d < 512.
Lemma tab_bset : forall s, In s (map snd ParticleBits.TAB) -> In s LinkWalk.bset.
Proof.
  assert (C : forallb (fun s => existsb (Pos.eqb s) LinkWalk.bset) (map snd ParticleBits.TAB) = true) by (vm_compute; reflexivity).
  intros s I. exact (ObjPhase.existsb_in _ _ (proj1 (forallb_forall _ _) C s I)).
Qed.

(* no run gives a block back: the next block only grows *)
Section NB.
Variable ge : genv.
Notation nb := Mem.nextblock.
Lemma nb_assign : forall e ty m b o bf v m', assign_loc e ty m b o bf v m' -> Ple (nb m) (nb m').
Proof.
  intros e ty m b o bf v m' H. inv H.
  - match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; rewrite (Mem.nextblock_store _ _ _ _ _ _ S) end. apply Ple_refl.
  - match goal with S : Mem.storebytes _ _ _ _ = Some _ |- _ => rewrite (Mem.nextblock_storebytes _ _ _ _ _ S) end. apply Ple_refl.
  - match goal with S : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv S end. match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; rewrite (Mem.nextblock_store _ _ _ _ _ _ S) end. apply Ple_refl.
Qed.
Lemma nb_allocs : forall e m l e' m', alloc_variables ge e m l e' m' -> Ple (nb m) (nb m').
Proof.
  intros e m l e' m' H. induction H; [ apply Ple_refl | ]. apply (Ple_trans _ (nb m1)); [ | assumption ].
  match goal with A : Mem.alloc _ _ _ = _ |- _ => rewrite (Mem.nextblock_alloc _ _ _ _ _ A) end. apply Ple_succ.
Qed.
Lemma nb_frees : forall l m m', Mem.free_list m l = Some m' -> nb m' = nb m.
Proof.
  induction l as [| ((b & lo) & hi) l IH]; intros m m' H; cbn [Mem.free_list] in H; [ injection H as <-; reflexivity | ].
  destruct (Mem.free m b lo hi) as [m1|] eqn:F; [ | discriminate H ]. rewrite (IH _ _ H). exact (Mem.nextblock_free _ _ _ _ _ F).
Qed.
Lemma nb_ext : forall ef vs m t vr m', external_call ef ge vs m t vr m' -> Ple (nb m) (nb m').
Proof.
  intros ef vs m t vr m' H. destruct (plt (nb m') (nb m)) as [L | L]; [ | unfold Plt, Ple in *; lia ].
  exfalso. assert (V : Mem.valid_block m' (nb m')) by (eapply external_call_valid_block; [ exact H | exact L ]). exact (Plt_strict _ V).
Qed.
Theorem nb_mono : (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> Ple (nb m) (nb m'))
  /\ (forall m fd vs t m' vr, eval_funcall function_entry2 ge m fd vs t m' vr -> Ple (nb m) (nb m')).
Proof.
  apply (exec_stmt_funcall_ind function_entry2 ge (fun e le m s t le' m' out => Ple (nb m) (nb m')) (fun m fd vs t m' vr => Ple (nb m) (nb m'))); intros; try apply Ple_refl; try assumption;
    try (match goal with A : Ple (nb ?a) (nb ?b), B : Ple (nb ?b) (nb ?c) |- Ple (nb ?a) (nb ?c) => exact (Ple_trans _ _ _ A B) end);
    try (match goal with A : Ple (nb ?a) (nb ?b), B : Ple (nb ?b) (nb ?c), C : Ple (nb ?c) (nb ?d) |- Ple (nb ?a) (nb ?d) => exact (Ple_trans _ _ _ A (Ple_trans _ _ _ B C)) end).
  - eapply nb_assign; eassumption.
  - eapply nb_ext; eassumption.
  - match goal with E : function_entry2 _ _ _ _ _ _ _ |- _ => inv E end.
    match goal with F : Mem.free_list _ _ = Some _ |- _ => rewrite (nb_frees _ _ _ F) end.
    match goal with A : alloc_variables _ _ _ _ _ _ |- _ => pose proof (nb_allocs _ _ _ _ _ A) as N end. eapply Ple_trans; eassumption.
  - eapply nb_ext; eassumption.
Qed.
End NB.

Section END.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hscr : forall b, BhvStep.scr_b lp b -> SafeB b.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation H5 := (NW.H5 lp bm bc oc0 SafeB pool la).
Notation GS PB no so k0 := (MR.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation MID PB no so k0 := (MR.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation LS PB no so k0 := (ME.LS lp pool la bco PB no so k0).
Notation LC PB no so k0 := (ME.LC lp pool la PB no so k0).
Notation SPW k0 := (SpawnHold.SpW lp pool bco la fl gol k0).
Notation PSTEP PB no so k0 := (ME.PSTEP lp pool la fl gol bco PB no so k0).
Notation still k0 m := (LidPlace.bstill m pool (k0 * OW.OSZ)).

Definition HIT (k0 : Z) (m0 m : mem) : Prop := LidUpd.KDg pool k0 (fun d => 504 <= d < 512) m0 m
  \/ Mem.load Mfloat32 m pool (k0 * OW.OSZ + 504) = Some MarioCou.F37 /\ Mem.load Mfloat32 m pool (k0 * OW.OSZ + 508) = Some MarioCou.F160.
(* what the frame's first writes and the script's words before the native write: the command pointer and some of his own cells *)
Definition EN (k0 : Z) : SurfXf.reg := fun b z => b = bcc \/ SlotUpd.Rgs pool k0 (fun d => 140 <= d < 144 \/ 148 <= d < 152 \/ 156 <= d < 160 \/ 336 <= d < 344
  \/ 348 <= d < 356 \/ 396 <= d < 400 \/ 464 <= d < 502 \/ 504 <= d < 512) b z.   (* not 460: BhvStep.Pfk *)
(* the objects phase's ghost (EmaCall): what the frame theorem of execute_mario_action asks *)
Notation GHs k0 := (EmaCall.GH lp bm bc oc0 SafeB pool bcc k0).
Definition GHx (k0 : Z) (m0 m : mem) : Prop := exists st0, In st0 BhvVM.vm_tab /\ BhvVM.v_s st0 = ObjWorld.MARIOS /\ GHs k0 st0 m0 m.
Definition ENTRY PB no so (k0 : Z) rs (m0 m : mem) : Prop := LS PB no so k0 rs m0 DA m /\ still k0 m /\ HIT k0 m0 m /\ fr (EN k0) m0 m /\ GHx k0 m0 m.
(* the script VM's cells, as it reads them (words) *)
Definition VMC : list Z := [460; 464; 468; 472; 476; 480; 484; 488; 492; 496].
Definition VMK (k0 : Z) (m m' : mem) : Prop := (forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v) /\ (forall d v, In d VMC -> Mem.load Mint32 m pool (k0 * OW.OSZ + d) = Some v -> Mem.load Mint32 m' pool (k0 * OW.OSZ + d) = Some v).
Record EMB PB no so (k0 : Z) (rs : list (list Z)) (m0 m m' : mem) : Prop := {
  eb_st : HF.stat0 lp m';
  eb_sv : MR.pin0 lp m';   (* not same_y: false between his action and the copy *)
  eb_vw : HF.VW lp m' (fun v => MR.wfree v && HF.nod0 v && HF.lead v);
  eb_s1 : HF.S1 lp pool la m';
  eb_place : BuddyPlace.bplace G m';
  eb_env : BuddyEnv.buddy_env G m';
  eb_ls : ObjLists.lists_ok G m';
  eb_kb : NT.KB lp pool la gmo m' rs;
  eb_i : In k0 (nth 0 rs []);
  eb_m : Mem.load Mint32 m' gmo 0 = Some (OW.slot_v pool k0);
  eb_x : OW.runs G pool m' k0 bhvM = true;
  eb_w : SPW k0 rs m';
  eb_g : SpawnWalk.GFP lp m';
  eb_o : SurfSo.SO lp m';
  eb_n : Mem.load Mint32 m' bnp 0 = Some (Vptr PB no);
  eb_p : Mem.valid_block m' PB;
  eb_bw : SlotUpd.BW lp pool bco k0 m';
  eb_c : LidView.cam_ok lp PB no so m';
  eb_cam : forall v, gl G m0 Mint32 camera._gCamera 0 = Some v -> gl G m' Mint32 camera._gCamera 0 = Some v;
  eb_f : still k0 m';
  eb_ev : MR.EV lp m';
  eb_d : ME.DBG lp m';
  eb_vm : VMK k0 m m';
  eb_md : MarioStill.mode0 G m' }.
(* his x and z are numbers, when gCurrentObject and gMarioObject point at slot k0: what the copy's run says of the memory before it
   (CopyHold.copy_num), so of the one execute_mario_action leaves *)
Definition NmU (k0 : Z) (m : mem) : Prop := CopyHold.Nm bm bco gmo pool (k0 * OW.OSZ) m.
(* what the turn's start says beside the invariant (EmaRow: part_cells, and his object's x and z are no huge numbers) *)
Variable Xt : mem -> Prop.
(* a memory execute_mario_action is called in *)
Definition CALL PB no so k0 rs m0 m : Prop := An m0 /\ H5 HF.Sn0 m0 /\ (forall id b, Genv.find_symbol G id = Some b -> b <> PB) /\ GS PB no so k0 rs m0 /\ ENTRY PB no so k0 rs m0 m /\ Xt m0.

Hypothesis Hema : forall PB no so k0 rs m0, OP.call_rel G (CALL PB no so k0 rs m0) (fun m' => NmU k0 m' -> LidPlace.holdp G m' /\ HoldMore.more G m') OLP._execute_mario_action.
Hypothesis Hemb : forall PB no so k0 rs m0 m, CALL PB no so k0 rs m0 m -> OP.call_rel G (fun x => x = m) (fun m' => NmU k0 m' -> exists rs', EMB PB no so k0 rs' m0 m m') OLP._execute_mario_action.
(* ---- 1. the turn's start ---- *)
Lemma gs_start : forall k m, An m -> H5 HF.Sn0 m -> NW.at_turn lp pool la m 0 k bhvM -> exists PB no so rs,
  (forall id b, Genv.find_symbol G id = Some b -> b <> PB) /\ 0 <= k < OW.NSLOT /\ GS PB no so k rs m /\ ME.DBG lp m /\ OW.vm_ok G pool m k.
Proof.
  intros k m HA H T. destruct T as ((rs & R & Ik) & Rn & _ & Cu).
  pose proof (NW.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB m HA) as Ph. pose proof (BuddyFit.phi_lvl lp bm m Ph) as Lv.
  pose proof Ph as (_ & _ & _ & (Hgn & _) & _).
  pose proof O as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (b1 & S1 & L1) & (b2 & S2 & L2) & _).
  change (Genv.find_symbol G surface_load._sSurfacePool = Some b1) in S1. change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some b2) in S2.
  rewrite Ssp in S1. injection S1 as <-. rewrite Snp in S2. injection S2 as <-.
  destruct (BuddyFit.pool_val lp bm bc oc0 SafeB m PB no HA (ex_intro _ bnp (conj Snp L2))) as (_ & Pv).
  pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic. pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ R ltac:(unfold OW.NLIST; lia) Ik) as Hk.
  assert (Lc : Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k)).
  { unfold gl in Cu. change (Genv.find_symbol G behavior_script._gCurrentObject) with (Genv.find_symbol G OLP._gCurrentObject) in Cu. rewrite Hco, CM.load_eq in Cu. exact Cu. }
  destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3).
  pose proof H as (((Hh & Hst & Hsv) & (v & V & Qv) & Hs1) & Hmr & Hpl & Hev & Hli & Hfl & (Hmd & _)).
  exists PB, no, so, rs. split; [ | split; [ exact Hk | split; [ | split ] ] ].
  - intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)).
  - constructor.
    + split; [ split; [ exact (conj Hh (conj Hst (SavePin.pins_weak G m Hsv))) | split; [ exists v; split; [ exact V | ] | exact Hs1 ] ] | exact (conj Hmr (conj Hpl (conj Hev (conj Hli (conj Hfl (conj Hmd I)))))) ].
      apply andb_prop in Qv as (Qv & Q3). apply andb_prop in Qv as (Qv & Q2). apply andb_prop in Qv as (Q1 & _). rewrite Q1, Q2, Q3. reflexivity.
    + exact (NT.kb_of lp bm pool la _ _ _ _ _ _ _ _ W).
    + exact Ik.
    + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (kn & I1 & Lm & _). destruct Hli as (p2 & l2 & g2 & rs2 & F1 & F2 & _ & R2 & (kh & Eh & _) & _).
      rewrite Hp in F1. injection F1 as <-. rewrite Hl in F2. injection F2 as <-. rewrite R in R2. injection R2 as <-.
      rewrite Eh in I1, Ik. cbn [In] in I1, Ik. destruct I1 as [<- | []]. destruct Ik as [<- | []]. exact Lm.
    + exact Rn.
    + apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k rs m fs); try assumption.
      * exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exists 0%nat. split; [ apply Nat.ltb_lt; vm_compute; reflexivity | exact Ik ].
      * exact (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
      * exact (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (FfWorld.lvl_w_aud _ _ Lv).
      * exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (FfWorld.lvl_w_tabs _ _ Lv).
      * eapply SpawnHold.opt_of; eassumption.
      * exact (BuddyEnv.be_pin _ _ Hev).
      * intros j I6. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6.
    + exact (proj2 (proj2 (BuddyEnv.be_pin _ _ Hev))).
    + exact (SurfSo.so_ow lp bm m O).
    + exact L2.
    + exact Pv.
    + constructor; [ exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Lc | exact (Bh k Ic) | exact B3 ].
    + exact (LidView.cam_ok_w lp PB no so m bnp bsp (FfWorld.lvl_w_cam _ _ Lv) Snp Ssp L2 L1).
    + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (kn & I1 & Lm & _). pose proof Hli as (p2 & l2 & g2 & rs2 & F1 & F2 & _ & R2 & (kh & Eh & _) & _).
      rewrite Hp in F1. injection F1 as <-. rewrite Hl in F2. injection F2 as <-. rewrite R in R2. injection R2 as <-.
      rewrite Eh in I1, Ik. cbn [In] in I1, Ik. destruct I1 as [<- | []]. destruct Ik as [<- | []]. exact (Hfl pool gmo kh Hp Hmo Hk Lm).
  - intros b Sb. change (Genv.find_symbol G debug._sDebugPage = Some sdp) in E6. rewrite E6 in Sb. injection Sb as <-. exact (proj1 (OW.ow_debug _ _ _ _ _ _ _ _ _ _ _ _ W)).
  - exact (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
Qed.

(* ---- 2. bhv_mario_update ---- *)
Lemma Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. exact (ObjAlloc.cenv_of lp _ (OP.LO_olp lp H12)). Qed.
Lemma gs_clos : forall PB no so k rs g, GS PB no so k rs g -> OW.rings g pool la = Some rs /\ Ple (Genv.genv_next G) (Mem.nextblock g) /\ Mem.valid_block g PB.
Proof. intros PB no so k rs g [_ K _ _ _ W _ _ _ P _ _ _]. exact (conj (NT.kb_r _ _ _ _ _ _ K) (conj (proj1 W) P)). Qed.
Section UPD.
Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs0 : list (list Z)) (m0 : mem).
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Hypothesis HA0 : An m0.
Hypothesis H50 : H5 HF.Sn0 m0.
Hypothesis Q0 : GS PB no so k0 rs0 m0.
Hypothesis X0 : Xt m0.
Hypothesis D0 : ME.DBG lp m0.
Notation oo := (k0 * OW.OSZ).
Notation GSk := (GS PB no so k0).
Notation LSk := (LS PB no so k0).
(* gCamera still points where it did at m0 *)
Definition CAM (m : mem) : Prop := forall v, gl G m0 Mint32 camera._gCamera 0 = Some v -> gl G m Mint32 camera._gCamera 0 = Some v.
(* after the update: a memory g with GS, and what is kept since *)
Definition QB (m : mem) : Prop := exists rs g, GSk rs g /\ CAM g /\ Ple (Mem.nextblock m0) (Mem.nextblock g) /\ LSk rs g ME.DL m.
Definition QA (m : mem) : Prop := ENTRY PB no so k0 rs0 m0 m.
Variable mU : mem.
Hypothesis QU : QA mU.
Notation VK := (VMK k0 mU).
Lemma nU : Ple (Mem.nextblock m0) (Mem.nextblock mU).
Proof. exact (ME.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 QU))). Qed.
Definition P1 (x : mem) : Prop := MID PB no so k0 x /\ ME.DBG lp x /\ CAM x /\ Ple (Mem.nextblock m0) (Mem.nextblock x) /\ VK x.
Definition P3 (x : mem) : Prop := exists rs g, GSk rs g /\ CAM g /\ Ple (Mem.nextblock m0) (Mem.nextblock g) /\ LSk rs g ME.DL x /\ SPW k0 rs x /\ VK x.
Lemma ne_pool : forall id b, id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> b <> pool.
Proof. intros id b N S ->. exact (N (Genv.genv_vars_inj G _ _ S Hp)). Qed.
Lemma vmk_os : forall a b, VK a -> fr (MR.OS pool k0) a b -> VK b.
Proof.
  intros a b (A & B) R. split.
  - intros ch q v L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A ch q v L)). intros i _ (E & _). exact (ne_pool behavior_script._gCurBhvCommand bcc ltac:(discriminate) Hcc E).
  - intros d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (B d v W L)). intros i Hi (_ & X). cbn [size_chunk] in Hi. assert (Y : 460 <= d) by (unfold VMC in W; cbn [In] in W; lia). lia.
Qed.
Lemma dbg_os : forall a b, ME.DBG lp a -> fr (MR.OS pool k0) a b -> ME.DBG lp b.
Proof. intros a b A R c S. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A c S)). intros i _ (E & _). exact (ne_pool debug._sDebugPage c ltac:(discriminate) S E). Qed.
Lemma cam_os : forall a b, CAM a -> fr (MR.OS pool k0) a b -> CAM b.
Proof.
  intros a b A R v E. pose proof (A v E) as L. unfold gl in L |- *. destruct (Genv.find_symbol G camera._gCamera) as [c|] eqn:S; [ | discriminate L ]. rewrite CM.load_eq in L |- *.
  apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i _ (X & _). exact (ne_pool camera._gCamera c ltac:(discriminate) S X).
Qed.
(* the stages up to the copy, given what the copy's run says *)
Definition P1n (x : mem) : Prop := NmU k0 x -> P1 x.
Lemma ema_p1 : OP.call_rel G (fun x => x = mU) P1n OLP._execute_mario_action.
Proof.
  intros bf fd m vs t m' vr S F -> Ev Nu. assert (C : CALL PB no so k0 rs0 m0 mU) by exact (conj HA0 (conj H50 (conj Gl (conj Q0 (conj QU X0))))).
  destruct (Hema PB no so k0 rs0 m0 bf fd mU vs t m' vr S F C Ev Nu) as (HH1 & HM1). destruct (Hemb PB no so k0 rs0 m0 mU C bf fd mU vs t m' vr S F eq_refl Ev Nu) as (rs & B).
  destruct B as [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18 B19 B20 B21 B22 B23 B24].
  split; [ split; [ exists rs; constructor; try assumption | exact B21 ] | split; [ exact B22 | split; [ exact B19 | split; [ | exact B23 ] ] ] ].
  - split; [ split; [ exact (conj HH1 (conj B1 B2)) | exact (conj B3 B4) ] | exact (conj HM1 (conj B5 (conj B6 (conj B7 (conj (MarioStill.mf_of G m' pool gmo k0 Hp Hmo Hk0 B10 B20) (conj B24 I)))))) ].
  - exact (Ple_trans _ _ _ nU (proj2 (nb_mono G) _ _ _ _ _ _ Ev)).
Qed.
Lemma raw_p1 : forall le m t le' m' out, P1 m -> exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> P1 m'.
Proof.
  intros le m t le' m' out (M & D & C & N & V) X. pose proof Hcm as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0. pose proof M as ((rs & Q) & _).
  assert (R : fr (MR.OS pool k0) m m') by (eapply MR.rw_os; eapply MR.raw_fr; eassumption).
  split; [ eapply MR.mid_raw; eassumption | split; [ exact (dbg_os _ _ D R) | split; [ exact (cam_os _ _ C R) | split; [ exact (Ple_trans _ _ _ N (proj1 R)) | exact (vmk_os _ _ V R) ] ] ] ].
Qed.
Lemma copy_p3 : OP.call_rel G P1 P3 OLP._copy_mario_state_to_object.
Proof.
  intros bf fd m vs t m' vr S F (((rs & Q) & E) & D & C & N & V) Ev.
  pose proof (MarioCopy.fd_olp lp H12 OLP._copy_mario_state_to_object OLP.f_copy_mario_state_to_object bf fd ltac:(vm_compute; reflexivity) S F) as ->.
  pose proof (MarioCopy.no_args lp OLP.f_copy_mario_state_to_object m vs t m' vr eq_refl Ev) as ->.
  assert (Q' : GSk rs m') by (pose proof Hcm as Hcm0; eapply MarioCopy.copy_gs; eassumption).
  assert (R : fr (MR.OS pool k0) m m') by (pose proof Hcm as Hcm0; eapply MarioCopy.copy_fr; eassumption).
  destruct (gs_clos _ _ _ _ rs m' Q') as (Vr & N0 & PBv). pose proof Q' as [_ _ _ _ _ Wx Gx _ _ _ Bx _ _].
  exists rs, m'. split; [ exact Q' | split; [ exact (cam_os _ _ C R) | split; [ exact (Ple_trans _ _ _ N (proj1 R)) | split; [ | split; [ exact Wx | exact (vmk_os _ _ V R) ] ] ] ] ].
  exact (ME.ls_0 lp pool la bco PB no so k0 rs m' Vr ME.DL Gx (dbg_os _ _ D R) Bx).
Qed.
Lemma copy_ne : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool.
Proof.
  assert (I : forall i j a b, Pos.eqb i j = false -> Genv.find_symbol G i = Some a -> Genv.find_symbol G j = Some b -> a <> b).
  { intros i j a b Nij A B E. subst b. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in Nij. discriminate Nij. }
  split; [ refine (I _ _ _ _ _ Hbm_sym Hco); reflexivity | split; [ refine (I _ _ _ _ _ Hbm_sym Hmo); reflexivity | split; [ refine (I _ _ _ _ _ Hbm_sym Hp); reflexivity |
    split; [ refine (I _ _ _ _ _ Hco Hp); reflexivity | refine (I _ _ _ _ _ Hmo Hp); reflexivity ] ] ] ].
Qed.
Lemma raw_p1n : forall le m t le' m' out, P1n m -> exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> P1n m'.
Proof.
  intros le m t le' m' out H X Nu. refine (raw_p1 le m t le' m' out (H _) X). intros Lc Lm. pose proof Hcm as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0.
  destruct copy_ne as (_ & _ & N3 & N4 & N5).
  assert (St : exists w, Mem.store Mint32 m pool (oo + 244) w = Some m') by (eapply MR.raw_run; try eassumption; unfold OW.NSLOT, OW.OSZ in *; lia).
  destruct St as (w & St). assert (K : forall ch b z, b <> pool -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  unfold NmU, CopyHold.Nm in Nu. rewrite !K in Nu by assumption. exact (Nu Lc Lm).
Qed.
Lemma copy_p3n : OP.call_rel G P1n P3 OLP._copy_mario_state_to_object.
Proof.
  intros bf fd m vs t m' vr S F H Ev. refine (copy_p3 bf fd m vs t m' vr S F (H _) Ev).
  pose proof (MarioCopy.fd_olp lp H12 OLP._copy_mario_state_to_object OLP.f_copy_mario_state_to_object bf fd ltac:(vm_compute; reflexivity) S F) as ->.
  pose proof (MarioCopy.no_args lp OLP.f_copy_mario_state_to_object m vs t m' vr eq_refl Ev) as ->.
  exact (CopyHold.copy_num G (ClearKeep.cenv_G lp H12) Hcm bm bco gmo pool oo Hbm_sym Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) copy_ne m t m' vr Ev).
Qed.
Lemma tabs_p3 : forall m, P3 m -> TabDef.TABS G m.
Proof. intros m (rs & g & _ & _ & _ & _ & W & _). pose proof (SpawnWalk.j_l _ _ _ _ _ _ _ _ _ _ _ _ (proj2 W)) as L. eapply LinkWalk.i_tb. exact L. Qed.
Lemma part_p3 : forall bf fd m vs t m' vr, Genv.find_symbol G OLP._spawn_particle = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  P3 m -> MarioTurn.ROW G m vs -> eval_funcall function_entry2 G m fd vs t m' vr -> P3 m'.
Proof.
  intros bf fd m vs t m' vr S F P R Ev. destruct (MarioRow.row_of G Hcm m vs (tabs_p3 m P) R) as (x & y & s & bs & -> & Is & Ss).
  destruct P as (rs & g & Q & C & N & L & W & V). destruct (gs_clos _ _ _ _ rs g Q) as (Vr & N0 & PBv).
  assert (Pv : Mem.valid_block m PB) by exact (Plt_Ple_trans _ _ _ PBv (ME.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 L))).
  assert (PS : PSTEP PB no so k0 rs m m').
  { eapply ME.ps_bset; try eassumption. exists x, y, s, bs. exact (conj eq_refl (conj (tab_bset s Is) Ss)). }
  assert (LW : LSk rs g ME.DL m' /\ SPW k0 rs m') by (eapply ME.ps_ls; eassumption).
  exists rs, g. split; [ exact Q | split; [ exact C | split; [ exact N | split; [ exact (proj1 LW) | split; [ exact (proj2 LW) | ] ] ] ] ].
  destruct PS as (_ & _ & _ & _ & Kc & Kg & _). destruct V as (V1 & V2). split.
  - intros ch q v Lq. exact (Kg ch behavior_script._gCurBhvCommand bcc q v Hcc ltac:(vm_compute; reflexivity) (V1 ch q v Lq)).
  - intros d v Wd Ld. assert (E0 : 460 <= d <= 496) by (unfold VMC in Wd; cbn [In] in Wd; lia).
    apply Kc; [ | exact (V2 d v Wd Ld) ]. exists (228, 608). split; [ right; right; left; reflexivity | cbn [fst snd size_chunk]; lia ].
Qed.
Lemma upd_stage : forall t m' vr, eval_funcall function_entry2 G mU (Internal OLP.f_bhv_mario_update) [] t m' vr -> QB m' /\ VK m'.
Proof.
  intros t m' vr Ev.
  destruct (MarioTurn.mario_upd G (fun x => x = mU) P1n P1n P3 ema_p1 raw_p1n copy_p3n
    (fun le m i v P Hi I Fl => MarioRow.flag_lt G Hcm le m i v (tabs_p3 m P) Hi I Fl) part_p3 mU t m' vr eq_refl Ev) as (rs & g & Q & C & N & L & _ & V).
  split; [ exists rs, g; exact (conj Q (conj C (conj N L))) | exact V ].
Qed.
End UPD.

(* ---- 3. the turn ---- *)
Notation MARIOS := ObjWorld.MARIOS.
Lemma own_own : forall k (D : Z -> Prop), (forall d, D d -> 0 <= d < 608 /\ ~ 96 <= d < 104) -> CH.ownr lp pool k (SlotUpd.Rgs pool k D).
Proof. intros k D H b q (E & Q). left. split; [ exact E | exact (H _ Q) ]. Qed.
Lemma own_cu : forall k, CH.ownr lp pool k (SlotUpd.CU pool bcc k).
Proof. intros k b q [-> | (E & D)]; [ right; exists behavior_script._gCurBhvCommand; split; [ left; reflexivity | exact Hcc ] | left; split; [ exact E | lia ] ]. Qed.
Lemma bcc_np : bcc <> pool.
Proof. intros ->. discriminate (Genv.genv_vars_inj G _ _ Hcc Hp). Qed.
Lemma cam_some : forall PB no so k rs m, GS PB no so k rs m -> exists v, gl G m Mint32 camera._gCamera 0 = Some v.
Proof.
  intros PB no so k rs m Q. destruct (proj1 (proj2 (proj1 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)))) as (v & V & _). pose proof (SavePin.view_cut _ _ _ V) as C. unfold rd_cut in C.
  change (gl G m Mint32 CA._gCamera 0) with (gl G m Mint32 camera._gCamera 0) in C. destruct (gl G m Mint32 camera._gCamera 0) as [w|]; [ exists w; reflexivity | discriminate C ].
Qed.
Lemma vm_32 : forall k a b st, In st BhvVM.vm_tab -> VMK k a b -> SlotMore.BX.vmc G bcc pool (k * OW.OSZ) a st -> SlotMore.BX.vmc G bcc pool (k * OW.OSZ) b st.
Proof.
  intros k a b st Hst (Kc & K) ((b0 & S & Lc) & Li & Lk). destruct (SlotMore.BX.st_facts st Hst) as (_ & _ & Hd & _).
  assert (Kp : forall d q v, 460 <= d <= 496 -> (d - 460) mod 4 = 0 -> q = k * OW.OSZ + d -> Mem.load Mint32 a pool q = Some v -> Mem.load Mint32 b pool q = Some v).
  { intros d q v Hr Hm -> L. apply K; [ | exact L ]. pose proof (Z.div_mod (d - 460) 4 ltac:(lia)) as E. rewrite Hm in E. unfold VMC. cbn [In].
    assert (H : 0 <= (d - 460) / 4 <= 9) by (split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia ]). lia. }
  split; [ exists b0; split; [ exact S | exact (Kc _ _ _ Lc) ] | split; [ exact (Kp 464 _ _ ltac:(lia) eq_refl eq_refl Li) | ] ].
  intros n f Hn. pose proof (Lk n f Hn) as Q. assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  set (j := Z.of_nat (List.length (BhvVM.v_k st)) - 1 - Z.of_nat n) in *. assert (Hj : 0 <= j <= 7) by (unfold j; lia).
  assert (Hm : (468 + 4 * j - 460) mod 4 = 0) by (replace (468 + 4 * j - 460) with ((j + 2) * 4) by lia; apply Z.mod_mul; lia).
  destruct f as [s0 i0|]; [ destruct Q as (b1 & S1 & L0); exists b1; split; [ exact S1 | ] | destruct Q as (c & L0); exists c ];
    (refine (Kp (468 + 4 * j) _ _ _ Hm _ L0); [ lia | unfold OW.O_STK; lia ]).
Qed.
Lemma mario_word : forall m k, OW.runs G pool m k bhvM = true -> exists b o, Genv.find_symbol G bhvM = Some b /\ Mem.load Mint32 m pool (k * OW.OSZ + 460) = Some (Vptr b o).
Proof.
  intros m k R. unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq in R. change (k * OW.OSZ + OW.O_CMD) with (k * OW.OSZ + 460) in R.
  destruct (Mem.load Mint32 m pool (k * OW.OSZ + 460)) as [[ | | | | | b0 o0]|]; try discriminate R. unfold OW.sym_is in R. destruct (Genv.find_symbol G bhvM) as [b|]; [ | discriminate R ].
  apply Pos.eqb_eq in R. subst b0. exists b, o0. auto.
Qed.
Ltac nxt MC := match type of MC with ?A -> _ => let h := fresh in assert (h : A); [ | specialize (MC h); clear h ] end.
Theorem mario_turn : forall k m m', Xt m -> NW.FS lp bm bc oc0 SafeB pool la HF.Sn0 m -> An m' -> NW.at_turn lp pool la m 0 k bhvM -> NW.cou lp m m' -> H5 HF.Sn1 m'.
Proof.
  intros k m0 m' XT0 (HA & H) HA' T (t & vr & Ev). destruct (gs_start k m0 HA H T) as (PB & no & so & rs & Gl & Hk & Q & D & Vm).
  destruct (gs_clos _ _ _ _ rs m0 Q) as (Vr & N0 & PBv). pose proof Q as [_ _ _ _ Rx _ Gx _ _ _ Bx _ Sx].
  destruct (BhvStep.vm_ok_Vo lp pool (k * OW.OSZ) m0 k eq_refl Vm) as (st & Hst & HV). destruct (mario_word m0 k Rx) as (bM & o0 & SM & L0).
  assert (Es : BhvVM.v_s st = MARIOS).
  { destruct HV as ((b & Sb & Lb) & _). change (Mem.load Mint32 m0 pool (k * OW.OSZ + 460) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (BhvVM.v_i st))))) in Lb. rewrite L0 in Lb. injection Lb as <- _.
    exact (Genv.genv_vars_inj G _ _ Sb SM). }
  assert (Own : forall (C : Z -> Prop) F a b, CH.ownr lp pool k F -> (forall q, C (q - k * OW.OSZ) -> ~ F pool q) -> fr F a b -> LidUpd.KDg pool k C a b).
  { intros C F a b _ N R ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply N. exact (W (i - k * OW.OSZ) ltac:(lia)). }
  assert (HIt : forall a b, LidUpd.KDg pool k (fun d => 504 <= d < 512) a b -> HIT k m0 a -> HIT k m0 b).
  { intros a b K [A | (A & B)]; [ left; intros ch d v W L; exact (K ch d v W (A ch d v W L)) | right; split; (apply K; [ cbn [size_chunk]; intros; lia | assumption ]) ]. }
  (* a step of the frame or of the script's words *)
  assert (Aow : forall F a b, CH.ownr lp pool k F -> (forall q, DA (q - k * OW.OSZ) -> ~ F pool q) -> (still k a -> still k b) -> (HIT k m0 a -> HIT k m0 b) -> (forall b z, F b z -> EN k b z) -> fr F a b -> (GHx k m0 a -> GHx k m0 b) ->
    QA PB no so k rs m0 a -> QA PB no so k rs m0 b).
  { intros F a b O N S Hh FE R Gh (A & B & C & D1 & E1). split; [ | exact (conj (S B) (conj (Hh C) (conj (SurfXf.fr_trans _ _ _ _ D1 (SurfXf.fr_impl _ _ _ _ (fun b1 z _ => FE b1 z) R)) (Gh E1)))) ].
    refine (ME.ls_own lp pool la bco PB no so Hp Hl Hco Gl k rs m0 Vr N0 PBv DA F a b O N _ R A). intros q Hq. apply N. unfold DA. lia. }
  assert (Bow : forall F a b, CH.ownr lp pool k F -> (forall q, ME.DL (q - k * OW.OSZ) -> ~ F pool q) -> fr F a b -> QB PB no so k m0 a -> QB PB no so k m0 b).
  { intros F a b O N R (rs1 & g & Q1 & C1 & N1 & L1). destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). exists rs1, g. split; [ exact Q1 | split; [ exact C1 | split; [ exact N1 | ] ] ].
    refine (ME.ls_own lp pool la bco PB no so Hp Hl Hco Gl k rs1 g Vr1 N01 PBv1 ME.DL F a b O N _ R L1). intros q Hq. apply N. unfold ME.DL. lia. }
  assert (Off : forall (C D1 : Z -> Prop) q, (forall d, C d -> ~ D1 d) -> C (q - k * OW.OSZ) -> ~ SlotUpd.Rgs pool k D1 pool q) by (intros C D1 q N Cq (_ & X); exact (N _ Cq X)).
  assert (Ocu : forall (C : Z -> Prop) q, (forall d, C d -> ~ 460 <= d < 502) -> C (q - k * OW.OSZ) -> ~ SlotUpd.CU pool bcc k pool q)
    by (intros C q N Cq [E | (_ & X)]; [ exact (bcc_np (eq_sym E)) | exact (N _ Cq X) ]).
  assert (Stl : forall F a b, CH.ownr lp pool k F -> (forall q, 140 <= q - k * OW.OSZ < 144 -> ~ F pool q) -> fr F a b -> still k a -> still k b).
  { intros F a b O N R. eapply LidUpd.bst_kd; [ exact (Own (fun d => 140 <= d < 144) F a b O N R) | intros d X; exact X ]. }
  assert (Oprg : CH.ownr lp pool k (SlotUpd.PRg pool k)) by (apply own_own; intros; lia).
  assert (Oini : CH.ownr lp pool k (MarioCou.INI pool k)) by (apply own_own; intros; lia).
  pose proof (MarioCou.mario_cou lp H12 Hsq pool bco bcc Hp Hco Hcc k Hk (QA PB no so k rs m0) (QB PB no so k m0)) as MC.
  nxt MC. { intros a b Uk. pose proof (SlotUpd.pfk_cu lp pool bcc k a b Uk) as Rk. pose proof (SlotUpd.cuk_cu pool bcc k a b Rk) as R.
    assert (Ik : forall b0 z, SlotUpd.CUk pool bcc k b0 z -> SlotUpd.CU pool bcc k b0 z) by (intros b0 z [E | (E & X)]; [ left; exact E | right; split; [ exact E | lia ] ]).
    apply (Aow _ a b (fun b0 q X => own_cu k b0 q (Ik b0 q X))); [ intros q Dq X; refine (Ocu DA q _ Dq (Ik _ _ X)); unfold DA; intros; lia | | | intros b0 z [E | (E & X)]; [ left; exact E | right; split; [ exact E | cbv beta in X |- *; lia ] ] | exact Rk
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_cu lp bm bc oc0 SafeB pool bcc k s0 m0 a b Uk X) ] ] ].
    + apply (Stl _ a b (own_cu k)); [ intros q; apply (Ocu (fun d => 140 <= d < 144)); intros; lia | exact R ].
    + apply HIt. apply (Own _ _ a b (own_cu k)); [ intros q; apply (Ocu (fun d => 504 <= d < 512)); intros; lia | exact R ]. }
  nxt MC. { intros s1 w a b Is1 Es1 W1 Io R S. apply (Aow _ a b Oini); [ intros q; apply Off; unfold DA; intros; lia | exact S | | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_ini lp bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hcc Hk s0 m0 Es0 I0 s1 w a b Is1 Es1 W1 Io X) ] ] ].
    apply HIt. apply (Own _ _ a b Oini); [ intros q; apply (Off (fun d => 504 <= d < 512)); intros; lia | exact R ]. }
  nxt MC. { intros a a1 a2 S1 S2. set (HB := SlotUpd.Rgs pool k (fun d => 504 <= d < 512)).
    assert (R : fr HB a a2).
    { apply (SurfXf.fr_trans _ a a1 a2); [ apply (SurfXf.fr_store _ _ _ _ _ _ _ S1) | apply (SurfXf.fr_store _ _ _ _ _ _ _ S2) ]; cbn [size_chunk]; intros q Hq; (split; [ reflexivity | lia ]). }
    assert (O : CH.ownr lp pool k HB) by (apply own_own; intros; lia).
    apply (Aow HB a a2 O); [ intros q; apply Off; unfold DA; intros; lia | apply (Stl HB a a2 O); [ intros q; apply (Off (fun d => 140 <= d < 144)); intros; lia | exact R ] | | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_hb lp bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hk s0 m0 Es0 I0 a a1 a2 S1 S2 X) ] ] ].
    intros _. right. split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; cbn [size_chunk]; lia); exact (Mem.load_store_same _ _ _ _ _ _ S1) | exact (Mem.load_store_same _ _ _ _ _ _ S2) ]. }
  nxt MC. { intros a (A & _). exact (proj2 A). }
  nxt MC. { intros a b R. apply (Bow _ a b (own_cu k)); [ intros q; apply Ocu; unfold ME.DL; intros; lia | exact R ]. }
  nxt MC. { intros a b b0 Nv R (rs1 & g & Q1 & C1 & N1 & L1). destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). exists rs1, g. split; [ exact Q1 | split; [ exact C1 | split; [ exact N1 | ] ] ].
    exact (ME.ls_new lp pool la bco PB no so Hp Hl Hco Gl k rs1 g N01 PBv1 ME.DL b0 a b Nv R L1). }
  nxt MC. { intros a (rs1 & g & _ & _ & _ & L1). exact (proj2 L1). }
  nxt MC. { intros a (rs1 & g & Q1 & _ & _ & L1) id b Sb. destruct (gs_clos _ _ _ _ rs1 g Q1) as (_ & N01 & _).
    exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) (Ple_trans _ _ _ N01 (ME.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)))). }
  nxt MC. { intros a [(A & _) | (rs1 & g & _ & _ & _ & A)]; exact (ME.l_p _ _ _ _ _ _ _ _ _ _ _ (proj1 A)). }
  nxt MC. { intros a t1 a1 v1 A E1. exact (match upd_stage PB no so k rs m0 Gl Hk HA H Q XT0 a A t1 a1 v1 E1 with conj X (conj Y1 Y2) => conj X (fun s Is V => vm_32 k a a1 s Is (conj Y1 Y2) V) end). }
  specialize (MC m0 t m' vr st Ev Hst Es HV (SlotUpd.bw_o _ _ _ _ _ Bx)).
  nxt MC. { intros id b Sb. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N0). }
  assert (Xk : EmaCall.XK lp Vundef pool k m0).
  { intros la1 rs1 S1 R1. rewrite Hl in S1. injection S1 as <-. rewrite Vr in R1. injection R1 as <-.
    apply in_concat. exists (nth 0 rs []). split; [ apply nth_In; destruct rs; [ destruct (MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) | cbn [List.length]; lia ] | exact (MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) ]. }
  nxt MC. { intros a R _ Pm. split.
    + apply (Aow _ m0 a Oprg); [ intros q; apply Off; unfold DA; intros; lia | apply (Stl _ m0 a Oprg); [ intros q; apply (Off (fun d => 140 <= d < 144)); intros; lia | exact R ]
        | apply HIt; apply (Own _ _ m0 a Oprg); [ intros q; apply (Off (fun d => 504 <= d < 512)); intros; lia | exact R ] | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
        | intros _; exists st; split; [ exact Hst | split; [ exact Es | exact (EmaCall.gh_pre lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hk st m0 Es Hst a HA HV Xk Pm) ] ] | ].
      split; [ exact (ME.ls_0 lp pool la bco PB no so k rs m0 Vr DA Gx D Bx) | split; [ exact Sx | split; [ left; intros ch d v _ L; exact L | split; [ apply SurfXf.fr_refl | ] ] ] ].
      exists st. split; [ exact Hst | split; [ exact Es | exact (EmaCall.gh_0 lp bm bc oc0 SafeB pool bcc k st m0 HA HV Xk) ] ].
    + apply (Bow _ m0 a Oprg); [ intros q; apply Off; unfold ME.DL; intros; lia | exact R | ].
      exists rs, m0. split; [ exact Q | split; [ intros v E; exact E | split; [ apply Ple_refl | exact (ME.ls_0 lp pool la bco PB no so k rs m0 Vr ME.DL Gx D Bx) ] ] ]. }
  (* the tail, and the freed local *)
    destruct MC as (st' & bF & le & m3 & t3 & le3 & m6 & out & Es' & (rs1 & g & Q1 & C1 & N1 & L1) & HV' & XT & NF & RF).
    destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). pose proof Q1 as [_ _ _ _ Rx1 _ _ _ _ _ _ _ Sx1]. pose proof (ME.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)) as N3.
    assert (V3 : Mem.valid_block m3 pool) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (Ple_trans _ _ _ N01 N3)).
    assert (S3 : still k m3) by (eapply LidUpd.bst_kd; [ exact (ME.l_d _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)) | intros d X; left; exact X | exact Sx1 ]).
    pose proof (SlotMore.tail_cells lp H12 Hsq pool bco bcc Hp Hco Hcc k Hk le m3 t3 le3 m6 out (SlotUpd.bw_o _ _ _ _ _ (proj2 L1)) V3 S3 XT) as R6.
    assert (Oq : CH.ownr lp pool k (SlotMore.TQr lp pool k)).
    { intros b q [(E & X) | (id & I & S)]; [ left; split; [ exact E | unfold SlotMore.Tq in X; lia ] | right; exists id; split; [ right; apply in_or_app; left; exact I | exact S ] ]. }
    assert (Nq : forall q, SlotMore.TQr lp pool k pool q -> SlotMore.Tq (q - k * OW.OSZ)).
    { intros q [(_ & X) | (id & I & S)]; [ exact X | exfalso ]. pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [E | [E | []]]; discriminate E. }
    pose proof (ME.lc_own lp pool la PB no so Hp Hl Gl k rs1 g Vr1 N01 PBv1 ME.DL _ m3 m6 Oq ltac:(intros q X Y; apply Nq in Y; unfold ME.DL in X; unfold SlotMore.Tq in Y; lia) R6 (proj1 L1)) as L6.
    pose proof (ME.l_n _ _ _ _ _ _ _ _ _ _ _ L6) as N6.
    assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (NF (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0))).
    assert (NC : forall b w, gl G g Mint32 camera._gCamera 0 = Some (Vptr b w) -> b <> bF).
    { intros b w E ->. destruct (cam_some _ _ _ _ rs m0 Q) as (v & E0). pose proof (C1 v E0) as E1. rewrite E in E1. injection E1 as <-.
      exact (NF (MR.g_cv lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k rs m0 Q bF w E0)). }
    pose proof (ME.hk_free lp pool la PB no so Hp Hl Gl k rs1 g N01 bF m6 m' NG NC RF N6 (ME.l_k _ _ _ _ _ _ _ _ _ _ _ L6)) as K7.
    pose proof (ME.lc_free lp pool la PB no so Hp Hl k rs1 g ME.DL m0 bF m6 m' N0 PBv N1 NF RF K7 L6) as L7.
    refine (ME.rel_h5 lp pool la fl gol gmo bco PB no so Hp Hl Hmo Gl k Hk bm bc bnp oc0 SafeB Snp Hbm_sym rs1 g m' Q1 L7 _ (NW.an_ow lp bm bc oc0 SafeB m' HA')).
    destruct (mario_word g k Rx1) as (b1 & o1 & S1 & W1). rewrite SM in S1. injection S1 as <-.
    destruct HV' as ((b & Sb & Lb) & _). rewrite Es' in Sb. change (Genv.find_symbol G bhvM = Some b) in Sb. rewrite SM in Sb. injection Sb as <-.
    exists bM. eexists. eexists. split; [ exact W1 | ]. apply (SurfXf.fr_keep _ _ _ _ _ _ _ RF); [ | intros i _ E; exact (NG _ _ Hp E) ].
    apply (SurfXf.fr_keep _ _ _ _ _ _ _ R6 Lb). intros i Hi X. apply Nq in X. unfold SlotMore.Tq in X. cbn [size_chunk] in Hi. change (k * OW.OSZ + OW.O_CMD) with (k * OW.OSZ + 460) in Hi. lia.
Qed.
End END.
