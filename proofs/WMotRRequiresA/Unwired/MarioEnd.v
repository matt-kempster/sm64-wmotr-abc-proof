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
(*   Hstill   his oFlags have none of bits 1, 2, 4, 9, 11 at the turn's      *)
(*            start.  ObjWorld.flg_at (msk MARIOS) has bits 0, 1, 2, 9, 11; *)
(*            bit 4 (0x10) is in no clause of obj_w                         *)
(*   Hema     holdp and more after execute_mario_action (MarioEma.ema_hold)  *)
(*   Hemb     EMB after it.  Its parts, and the fact that should give each:  *)
(*     eb_st     the static surface counts: LK over the call, SurfSo.so_sf   *)
(*     eb_sv     the save pins: SavePin, no save word stored (MF)            *)
(*     eb_vw     weq, nod0, lead: the view after it (MarioEma's `next')      *)
(*     eb_s1     surfaces' objects: LK and NonTerTurn.t_S1                   *)
(*     eb_place, eb_env   the buddies' cells: Hk (NonTerTurn.t_place, t_env) *)
(*     eb_ls     the script lists: LSR (t_lists), a spawn being one of bset  *)
(*     eb_kb     the rings, NoDup, scripts: SpawnWalk's WI over the call     *)
(*     eb_i, eb_m, eb_x   his slot stays the head of list 0 and his script:  *)
(*               no store to gMarioObject, his @460 and links                *)
(*     eb_w      SpW: the spawner's invariant, as after each spawn (tof_sem) *)
(*     eb_g, eb_o, eb_n, eb_p, eb_bw   GFP, SO, the node pool's word, BW:    *)
(*               no store to those globals; the pool block stays             *)
(*     eb_c, eb_cam   gCamera is not stored, its cutscene byte's place       *)
(*     eb_f      his oFlags stay still: no store of bits 1, 2, 4, 9, 11      *)
(*     eb_ev     MarioRaw.EV (e_box, his y, no entry wall): MarioFoot        *)
(*     eb_d      sDebugPage stays 0: no generated code stores it             *)
(*     eb_vm     gCurBhvCommand and his cells 460..500: only the script VM   *)
(*               stores them                                                *)
(*   Hsplash, Hplunge   the two water rows of the particle table: PSTEP of   *)
(*            one spawn.  OPEN IN THE DEFINITIONS TOO: PSTEP's LSR asks a    *)
(*            new slot's script in LinkWalk.bset, and bhvWaterSplash,        *)
(*            bhvPlungeBubble are not (ObjLists.waves), so as the lists      *)
(*            stand the two rows are FALSE of a spawn that takes a slot, and *)
(*            so is lists_ok after it.  They become computation when the two *)
(*            scripts go back into bset and calm (spawn_water_droplet)       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop ObjPhase ObjSelf LinkWalk SurfObj SurfXf BhvVM BhvStep ClearKeep FfWorld TabDef.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd LidView SavePin HoldMore BuddyPlace BuddyEnv BuddyFit ObjLists NonTerWalk NonTerTurn OtherKeep SpawnWalk SpawnHold
  SlotUpd SlotMore BoxHold CoinHold SurfSame SurfSo ListRel ParticleBits MarioTurn MarioRow MarioStage MarioPart MarioRaw MarioCopy MarioCou MarioRel.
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
Definition WS : ident := object_list_processor._bhvWaterSplash.
Definition PLB : ident := object_list_processor._bhvPlungeBubble.
Lemma tab_two : forall s, In s (map snd ParticleBits.TAB) -> In s LinkWalk.bset \/ s = WS \/ s = PLB.
Proof.
  assert (C : forallb (fun s => existsb (Pos.eqb s) LinkWalk.bset || Pos.eqb s WS || Pos.eqb s PLB) (map snd ParticleBits.TAB) = true) by (vm_compute; reflexivity).
  intros s I. pose proof (proj1 (forallb_forall _ _) C s I) as Q. cbv beta in Q. apply orb_prop in Q as [Q | Q]; [ apply orb_prop in Q as [Q | Q] | ].
  - left. exact (ObjPhase.existsb_in _ _ Q).
  - right. left. apply Pos.eqb_eq. exact Q.
  - right. right. apply Pos.eqb_eq. exact Q.
Qed.

Section END.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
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
Definition ENTRY PB no so (k0 : Z) rs (m0 m : mem) : Prop := LS PB no so k0 rs m0 DA m /\ still k0 m /\ HIT k0 m0 m.
(* the script VM's cells *)
Definition VMK (k0 : Z) (m m' : mem) : Prop := (forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v) /\ LidUpd.KDg pool k0 (fun d => 460 <= d < 500) m m'.
Record EMB PB no so (k0 : Z) (rs : list (list Z)) (m0 m m' : mem) : Prop := {
  eb_st : HF.stat0 lp m';
  eb_sv : SavePin.pins G m';
  eb_vw : HF.VW lp m' (fun v => HF.weq v && HF.nod0 v && HF.lead v);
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
  eb_vm : VMK k0 m m' }.
(* a memory execute_mario_action is called in *)
Definition CALL PB no so k0 rs m0 m : Prop := An m0 /\ H5 HF.Sn0 m0 /\ (forall id b, Genv.find_symbol G id = Some b -> b <> PB) /\ GS PB no so k0 rs m0 /\ ENTRY PB no so k0 rs m0 m.

Hypothesis Hstill : forall k m, An m -> H5 HF.Sn0 m -> NW.at_turn lp pool la m 0 k bhvM -> still k m.
Hypothesis Hema : forall PB no so k0 rs m0, OP.call_rel G (CALL PB no so k0 rs m0) (fun m' => LidPlace.holdp G m' /\ HoldMore.more G m') OLP._execute_mario_action.
Hypothesis Hemb : forall PB no so k0 rs m0 m, CALL PB no so k0 rs m0 m -> OP.call_rel G (fun x => x = m) (fun m' => exists rs', EMB PB no so k0 rs' m0 m m') OLP._execute_mario_action.
(* the spawn of a row whose script is s *)
Definition PROW (s : ident) : Prop := forall PB no so k0 rs m bf fd a b bs t m' vr, Genv.find_symbol G MarioPart.SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  (forall id b, Genv.find_symbol G id = Some b -> b <> PB) -> 0 <= k0 < OW.NSLOT -> SPW k0 rs m -> Mem.valid_block m PB -> Genv.find_symbol G s = Some bs ->
  eval_funcall function_entry2 G m fd [a; b; Vptr bs Ptrofs.zero] t m' vr -> PSTEP PB no so k0 rs m m'.
Hypothesis Hsplash : PROW WS.
Hypothesis Hplunge : PROW PLB.

(* ---- 1. the turn's start ---- *)
Lemma gs_start : forall k m, An m -> H5 HF.Sn0 m -> NW.at_turn lp pool la m 0 k bhvM -> exists PB no so rs,
  (forall id b, Genv.find_symbol G id = Some b -> b <> PB) /\ 0 <= k < OW.NSLOT /\ GS PB no so k rs m /\ ME.DBG lp m /\ OW.vm_ok G pool m k.
Proof.
  intros k m HA H T. pose proof (Hstill k m HA H T) as Fs. destruct T as ((rs & R & Ik) & Rn & _ & Cu).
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
  pose proof H as (((Hh & Hst & Hsv) & (v & V & Qv) & Hs1) & Hmr & Hpl & Hev & Hli).
  exists PB, no, so, rs. split; [ | split; [ exact Hk | split; [ | split ] ] ].
  - intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)).
  - constructor.
    + split; [ split; [ exact (conj Hh (conj Hst Hsv)) | split; [ exists v; split; [ exact V | ] | exact Hs1 ] ] | exact (conj Hmr (conj Hpl (conj Hev Hli))) ].
      apply andb_prop in Qv as (Qv & Q3). apply andb_prop in Qv as (Qv & Q2). apply andb_prop in Qv as (Q1 & _). rewrite Q1, Q2, Q3. reflexivity.
    + exact (NT.kb_of lp bm pool la _ _ _ _ _ _ _ _ W).
    + exact Ik.
    + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (kn & I1 & Lm & _). destruct Hli as (p2 & l2 & g2 & rs2 & F1 & F2 & _ & R2 & (kh & Eh & _) & _).
      rewrite Hp in F1. injection F1 as <-. rewrite Hl in F2. injection F2 as <-. rewrite R in R2. injection R2 as <-.
      rewrite Eh in I1, Ik. cbn [In] in I1, Ik. destruct I1 as [<- | []]. destruct Ik as [<- | []]. exact Lm.
    + exact Rn.
    + apply (SpawnHold.spw_of lp pool bco la fl gol k rs m fs); try assumption.
      * exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exists 0%nat. split; [ unfold LinkWalk.LM; cbn; lia | exact Ik ].
      * exact (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
      * exact (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (NW.an_aud lp bm bc oc0 SafeB m HA).
      * exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
      * exact (NW.an_tabs lp bm bc oc0 SafeB m HA).
      * eapply SpawnHold.opt_of; eassumption.
      * exact (BuddyEnv.be_pin _ _ Hev).
    + exact (proj2 (proj2 (BuddyEnv.be_pin _ _ Hev))).
    + exact (SurfSo.so_ow lp bm m O).
    + exact L2.
    + exact Pv.
    + constructor; [ exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Lc | exact (Bh k Ic) | exact B3 ].
    + exact (LidView.cam_ok_w lp PB no so m bnp bsp (FfWorld.lvl_w_cam _ _ Lv) Snp Ssp L2 L1).
    + exact Fs.
  - intros b Sb. change (Genv.find_symbol G debug._sDebugPage = Some sdp) in E6. rewrite E6 in Sb. injection Sb as <-. exact (proj1 (OW.ow_debug _ _ _ _ _ _ _ _ _ _ _ _ W)).
  - exact (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
Qed.
End END.
