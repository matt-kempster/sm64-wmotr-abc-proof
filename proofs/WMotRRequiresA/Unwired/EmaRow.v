(* ======================================================================= *)
(* EmaRow.v -- one real update of Mario keeps the lid rule: the statement   *)
(* of HoldReal.mario_turn_row, from the real code.  Hema and Hemb of         *)
(* MarioEnd are EmaAll.ema_HM, EmaAfter.ema_after and EmaTurn.emb_of at      *)
(* EmaEnt's facts; the frame rows of the code are FrameRun's.               *)
(* His cells after his action are numbers: his x and z by the copy's run     *)
(* (CopyHold.copy_num), the rest by MarioFoot (his_of).                      *)
(* STILL ASKED, a named argument, not a labeled premise:                     *)
(*   part_bd    at the turn's start: a partition word is read below 2^32     *)
(*              (true; branch native-bulk carries it: ObjWorld.cls_surf_at)  *)
(* What sqrtf returns is SqrtIeee.sqrtf_ieee, which is to replace            *)
(* sqrtf_value in the capstone's Hsqrtf_val (TRUST 3.5).                     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug mario save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require Import FrameCalls FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require FpuValue ObjWorld ObjRing ObjLoop ObjPhase SurfXf BhvVM BhvStep ObjStep NvTab ClearKeep FfWorld CollSlots MarioFoot FfKeepCheck RenderKeep AudioInv.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd LidView SavePin HoldMore HoldKeep OtherKeep NonTerWalk NonTerTurn HoldReal BuddyFit UnloadRows ProRows.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioCopy MarioRaw MarioRel MarioEnd EmaPost EmaEmb EmaTurn EmaCall EmaAll EmaAfter EmaEnt FrameRun SqrtIeee.
From SM64.Proofs.WMotRRequiresA Require CopyHold SlotUpd.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MF := MarioFoot.
Module NW := NonTerWalk.
Module MN := MarioEnd.
Module LU := LidUpd.
Module LP := LidPlace.
Set Default Timeout 120.

(* ---- 1. the places of the lids and boxes: every cell but raw 43 (oInteractStatus), which no clause reads ---- *)
Definition Dn (d : Z) : Prop := 104 <= d < 108 \/ 16 <= d < 96 \/ 112 <= d < 224 \/ 228 <= d < 244 \/ 248 <= d < 308 \/ 312 <= d < 608.
Section PLACES.
Variables (ge : genv) (pool : block) (m m' : mem).
Notation KD j := (LU.KDg pool j).
Lemma dn_ld : forall j, KD j Dn m m' -> forall ch d x, OtherKeep.rd_c ch d = true -> d + size_chunk ch <= 308 \/ 312 <= d ->
  CM.load ch m pool (j * OW.OSZ + d) = Some x -> CM.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof. intros j K ch d x D O L. apply OtherKeep.rd_cE in D. rewrite CM.load_eq in *. apply (K ch d x); [ unfold Dn; intros; lia | exact L ]. Qed.
Lemma dn_lid : forall j l, KD j Dn m m' -> rd_lid m pool j = Some l -> rd_lid m' pool j = Some l.
Proof.
  intros j l K H. pose proof (dn_ld j K) as P. destruct (LidView.rd_lid_inv pool m j l H) as ((b & w & E1 & W) & (g & E2 & W2) & E3 & E4 & E5 & _).
  unfold rd_lid, OW.ld32 in *. cbv zeta in *. rewrite E1, E2, E3, E4, E5 in H.
  rewrite (P Mint32 OW.O_CMD _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; right; discriminate) E1), (P Mint16signed OW.O_FLAGS _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; left; discriminate) E2),
    (P Mint32 OW.O_ACTION _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; right; discriminate) E3),
    (P Mint32 OW.O_PREVACT _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; right; discriminate) E4), (P Mint32 OW.O_TIMER _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; right; discriminate) E5). exact H.
Qed.
Lemma prd_dn : forall d, LU.PRd d -> Dn d.
Proof. unfold LU.PRd, Dn. intros. lia. Qed.
Lemma dn_home : forall j, KD j Dn m m' -> LP.lid_at_home m pool j -> LP.lid_at_home m' pool j.
Proof.
  intros j KJ (x & y & z & l1 & I & Rl & PL & (SC & ST) & PG).
  exists x, y, z, l1. split; [ exact I | split; [ exact (dn_lid j l1 KJ Rl) | split; [ exact (LU.plw_kd Dn _ m m' KJ prd_dn PL) | split; [ split | ] ] ] ].
  - exact (LU.scl_kd Dn m m' _ KJ ltac:(unfold Dn; intros; lia) SC).
  - exact (LU.stf_kd Dn m m' KJ ltac:(unfold Dn; intros; lia) ST).
  - intros Lv1. destruct (PG Lv1) as (P0 & P1).
    split; [ exact (LU.psf_kd Dn m m' 0 _ _ KJ ltac:(unfold Dn; intros; lia) P0) | exact (LU.psf_kd Dn m m' 1 _ _ KJ ltac:(unfold Dn; intros; lia) P1) ].
Qed.
Lemma dn_box : forall j, KD j Dn m m' -> LP.box_at_home m pool j -> LP.box_at_home m' pool j.
Proof.
  intros j KJ (x & y & z & l1 & I & Rl & PL & SC & BB).
  exists x, y, z, l1. split; [ exact I | split; [ exact (dn_lid j l1 KJ Rl) | split; [ exact (LU.plw_kd Dn _ m m' KJ prd_dn PL) | split ] ] ].
  - intros A T. exact (LU.scl_kd Dn m m' _ KJ ltac:(unfold Dn; intros; lia) (SC A T)).
  - exact (LU.bxs_kd Dn m m' _ _ KJ ltac:(unfold Dn, LU.PRb; intros; lia) BB).
Qed.
End PLACES.

(* ---- 2. the row ---- *)
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
(* HeightFrame's floors, by its names *)
Hypothesis Hls : AudioInv.ls_contract_ai lp bm (NoA_real bm) MWF.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : OsDmaFloor.pi_dma_anim_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.

Definition Xt (m : mem) : Prop := EmaTurn.part_bd G m.

Lemma scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.

(* his cells after execute_mario_action: his x and z by the copy's run (Nm), the rest by the frame.  C1: his action and state words *)
Lemma his_of : forall m m' pool gmo bco k0 v c', 0 <= k0 < OW.NSLOT -> bm <> pool ->
  Genv.find_symbol G OLP._gMarioObject = Some gmo -> Genv.find_symbol G OLP._gCurrentObject = Some bco ->
  MF.MFw G bm m m' -> rd_view G m = Some v ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) ->
  Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) ->
  read_cells bm m' c' -> CopyHold.Nm bm bco gmo pool (k0 * OW.OSZ) m' ->
  exists a st sx sz ox oz tm, HoldKeep.his G m' a st sx sz ox oz tm.
Proof using Hbm.
  intros m m' pool gmo bco k0 v c' Rk Nb Sg Sc F Rv Lo Lg Lc (Ca & Cs & _) Nu.
  pose proof (MF.mf_z _ _ _ _ F) as Fz.
  assert (U0 : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) = k0 * OW.OSZ) by (apply Ptrofs.unsigned_repr; unfold OW.NSLOT, OW.OSZ in *; change Ptrofs.max_unsigned with 4294967295; lia).
  assert (Kg : forall id b, existsb (Pos.eqb id) MF.mf_ids = true -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0).
  { intros id b I S. apply existsb_exists in I as (x & Ix & E). apply Pos.eqb_eq in E. subst x. exact (MF.mf_gl _ _ _ _ Fz id b Mint32 0 Ix S). }
  pose proof (Kg _ _ ltac:(vm_compute; reflexivity) Sg) as Kgm. pose proof (Kg _ _ ltac:(vm_compute; reflexivity) Sc) as Kcm.
  destruct (Nu (eq_trans Kcm Lc) (eq_trans Kgm Lg)) as (sx & sz & Lx & Lz).
  assert (Kh : forall d, In (d, Mfloat32) FfKeepCheck.own_cells -> Mem.load Mfloat32 m' pool (k0 * OW.OSZ + d) = Mem.load Mfloat32 m pool (k0 * OW.OSZ + d))
    by (intros d I; pose proof (MF.mf_his _ _ _ _ Fz pool _ d Mfloat32 Lo I) as E; unfold MF.same in E; rewrite U0 in E; exact E).
  assert (W : (exists ox, Mem.load Mfloat32 m pool (k0 * OW.OSZ + 160) = Some (Vsingle ox)) /\ (exists oz, Mem.load Mfloat32 m pool (k0 * OW.OSZ + 168) = Some (Vsingle oz))
    /\ exists bt n, Genv.find_symbol G OLP._gTimeStopState = Some bt /\ Mem.load Mint32 m bt 0 = Some (Vint n)).
  { unfold rd_view in Rv. assert (Gm : gl G m Mint32 OLP._gMarioObject 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))) by (unfold gl; rewrite Sg, CM.load_eq; exact Lg).
    rewrite Gm in Rv. rewrite !CM.load_eq, U0 in Rv.
    change O_POSX with 160 in Rv. change O_POSZ with 168 in Rv.
    repeat match type of Rv with
    | match fs (Mem.load Mfloat32 m pool (k0 * OW.OSZ + 160)) with _ => _ end = _ => destruct (Mem.load Mfloat32 m pool (k0 * OW.OSZ + 160)) as [[ | | | | ox | ]|] eqn:Eox; cbn [fs] in Rv; try discriminate Rv
    | match fs (Mem.load Mfloat32 m pool (k0 * OW.OSZ + 168)) with _ => _ end = _ => destruct (Mem.load Mfloat32 m pool (k0 * OW.OSZ + 168)) as [[ | | | | oz | ]|] eqn:Eoz; cbn [fs] in Rv; try discriminate Rv
    | match zu (gl G m Mint32 OLP._gTimeStopState 0) with _ => _ end = _ => destruct (gl G m Mint32 OLP._gTimeStopState 0) as [[ | n | | | | ]|] eqn:Etm; cbn [zu] in Rv; try discriminate Rv
    | match ?x with _ => _ end = _ => let E := fresh "Ev" in destruct x eqn:E; try discriminate Rv
    end.
    all: split; [ eexists; reflexivity | split; [ eexists; reflexivity | ] ].
    all: unfold gl in Etm; destruct (Genv.find_symbol G OLP._gTimeStopState) as [bt|]; [ | discriminate Etm ]; rewrite CM.load_eq in Etm; exists bt, n; auto. }
  destruct W as ((ox & Lox) & (oz & Loz) & bt & n & St & Lt).
  destruct (MF.mf_tnum _ _ _ _ Fz bt n St Lt) as (n' & Lt').
  exists (Int.unsigned (c_action c')), (Int.unsigned (c_state c')), sx, sz, ox, oz, (Int.unsigned n'). change level_update._gMarioStates with OLP._gMarioStates in Hbm.
  constructor; unfold gl.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Hbm, CM.load_eq. change (Mem.load Mint32 m' bm M_ACT) with (Mem.load Mint32 m' bm OFS_ACTION). rewrite Ca. reflexivity.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Hbm, CM.load_eq. change (Mem.load Mint16unsigned m' bm M_ST) with (Mem.load Mint16unsigned m' bm OFS_ASTATE). rewrite Cs. reflexivity.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Hbm, CM.load_eq. change M_PX with 60. rewrite Lx. reflexivity.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Hbm, CM.load_eq. change M_PZ with 68. rewrite Lz. reflexivity.
  - exists pool, (Ptrofs.repr (k0 * OW.OSZ)). rewrite Sg, !CM.load_eq, U0. change O_POSX with 160. change O_POSZ with 168. split; [ exact (eq_trans Kgm Lg) | ].
    rewrite (Kh 160 ltac:(unfold FfKeepCheck.own_cells; cbn [In]; tauto)), (Kh 168 ltac:(unfold FfKeepCheck.own_cells; cbn [In]; tauto)), Lox, Loz. split; reflexivity.
  - rewrite St, CM.load_eq, Lt'. reflexivity.
Qed.

Section SYMS.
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
Notation CALL := (MN.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt).
Notation EMB := (MN.EMB lp pool la fl gol gmo bco bcc bnp).

(* execute_mario_action, from a memory the turn calls it in *)
Theorem ema_call : forall PB no so k0 rs m0 m m' vs t vr, CALL PB no so k0 rs m0 m ->
  eval_funcall function_entry2 G m (Internal mario.f_execute_mario_action) vs t m' vr -> MN.NmU bm pool gmo bco k0 m' ->
  (LP.holdp G m' /\ HoldMore.more G m') /\ EMB PB no so k0 rs m0 m m'.
Proof using All.
  intros PB no so k0 rs m0 m m' vs t vr (HA & H50 & Gl & Q & E & Pt) Ev Nu.
  pose proof (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Kb. pose proof (NonTerTurn.kb_r _ _ _ _ _ _ Kb) as Vr.
  pose proof (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Ki.
  pose proof (MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as RUN0.
  assert (Rk0 : 0 <= k0 < OW.NSLOT) by exact (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) Ki).
  assert (N0 : Ple (Genv.genv_next G) (Mem.nextblock m0)) by exact (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA).
  pose proof (proj1 (proj2 (proj2 (proj2 E)))) as Ren.
  assert (D0 : MarioRel.DBG lp m0).
  { intros b S. rewrite <- (MarioRel.l_p _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 E)) b S). symmetry.
    exact (EmaTurn.en_s lp bm bc oc0 SafeB pool la bco bcc Hp Hcc PB no so k0 rs m0 m HA E debug._sDebugPage b Mint8signed 0 ltac:(discriminate) ltac:(discriminate) S). }
  (* what the frame rows ask of m *)
  destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  assert (C0 : mem_ok_lp bm MWF m /\ RenderKeep.phiw lp bm m /\ a_down_real bm m = false /\ CollSlots.coll_slots bm m)
    by exact (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc scr pool bcc k0 Hp Hcc st0 m0 Es0 m Gh).
  destruct C0 as (Ok & Ph & Ad & Cs). pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  assert (S1 : FS lp bm MWF (MF.Frame_start c m) m') by exact (FrameRun.frame_FS lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf (MF.Frame_start c m) m m' I Bc S0 Cs vs t vr Ev).
  pose proof S1 as (_ & (_ & _ & _ & _ & W & _ & _ & Lw) & c' & Rc' & _ & F).
  assert (Y' : exists y, Mem.load Mfloat32 m' bm HoldMore.M_PY = Some (Vsingle y)) by (destruct Rc' as (_ & _ & _ & Py & _); exact (ex_intro _ _ Py)).
  destruct (FrameRun.call_facts lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) as (_ & Hcall & Hgms & Hchase & Hstore).
  assert (Hrc : seg_call_rows_fr lp bm MWF) by exact (FrameRun.Hseg_call lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf).
  assert (Hrr : slot_rows lp bm MWF) by exact (FrameRun.Hslot_rows lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq).
  pose proof (ProRows.seg_any_rows_proved lp H12 bm MWF) as Hra.
  assert (Hnoa : forall x, MWF x -> NoA_real bm x) by (intros x HM; exact (mwf_real_ctl lp bm bc oc0 SafeB x HM)).
  assert (NsBM : ~ SafeB bm) by exact (FrameRun.ns_bm lp bm SafeB Hsyms Hbm).
  assert (NsAB : forall ab, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab) by exact (FrameRun.ns_ab lp SafeB Hsyms).
  assert (NsBC : forall x b oc, MWF x -> Mem.load Mptr x bm 156 = Some (Vptr b oc) -> ~ SafeB b) by exact (FrameRun.ns_bc lp bm bc oc0 SafeB Hsyms Hbc).
  pose proof (FrameRun.window lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0) as Win.
  pose proof (FrameRun.ints lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) as Ints.
  (* the stage's facts at m *)
  assert (V0 : exists v, rd_view G m0 = Some v /\ rd_view G m = Some v /\ HoldFrame.weq v = true /\ HoldFrame.gent v = true /\ HoldFrame.nod0 v = true /\ HoldFrame.lead v = true)
    by exact (EmaEnt.en_v0 lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hl Hmo Hcc PB no so k0 rs m0 m HA H50 Gl Q Rk0 E).
  destruct V0 as (v & Rv0 & Rv & Wq & Gt & N1 & Ld).
  assert (Ct : TalkStart.contact_near G m v /\ TalkStart.bud_rad v /\ TalkStart.bud_y G m) by exact (EmaEnt.en_ct lp H12 SV bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA H50 Q Rk0 E v Rv0). destruct Ct as (CN & RA & BY).
  assert (TB : EmaQuiet.text_bud G m) by exact (EmaEnt.en_text lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA H50 Q Rk0 E).
  assert (Hh : hold G m) by exact (EmaEnt.en_hold lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hl Hmo Hcc Snp PB no so k0 rs m0 m HA H50 Gl Q Rk0 E).
  assert (Mr : HoldMore.more G m) by exact (EmaEnt.en_more lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc Snp PB no so k0 rs m0 m HA H50 Gl Q Rk0 E).
  assert (Ap : HoldKeep.apart G m) by exact (EmaEnt.en_apart lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hl Hmo Hcc PB no so k0 rs m0 m HA Q Rk0 E).
  assert (LY : SavePin.low_y SavePin.Y_ENT G m) by exact (EmaEnt.en_low lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hl Hmo Hcc PB no so k0 rs m0 m HA H50 Gl Q Rk0 E).
  assert (ET : BuddyGeo.etop G m) by exact (EmaEnt.en_etop lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Snp PB no so k0 rs m0 m H50 Q E).
  assert (Gm : gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF) by exact (EmaEnt.en_gm lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  assert (Mo : forall p mo, HoldKeep.mslot G m p mo -> mo = Ptrofs.repr (k0 * OW.OSZ)) by exact (EmaEnt.en_ms lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hmo Hcc PB no so k0 rs m0 m HA Q E).
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  assert (Np : bm <> pool) by (intros X; rewrite <- X in Hp; pose proof (Genv.genv_vars_inj G _ _ Hp Hbm) as Y; vm_compute in Y; discriminate Y).
  assert (Lgm : Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))).
  { pose proof Gm as X. unfold gl in X. rewrite Hmo, CM.load_eq in X. rewrite X. exact Lo. }
  assert (Lbc : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))) by exact (SlotUpd.bw_o _ _ _ _ _ (proj2 (proj1 E))).
  pose proof (his_of m m' pool gmo bco k0 v c' Rk0 Np Hmo Hco F Rv Lo Lgm Lbc Rc' Nu) as Hs.
  destruct (EmaAll.ema_HM lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore NsBM NsAB NsBC Hrc Hrr Hra (proj2 Hls) Hbm Win Ints Hdma Hsq Hsqf
    c m m' k0 v Bc S0 Cs Hh Mr Rv Ap Gt N1 Wq LY ET CN RA BY TB Rk0 Gm Mo F W Hs vs t vr Ev) as ((Hh' & Mr') & _).
  destruct (EmaAfter.ema_after lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore NsBM NsAB NsBC Hrc Hrr Hra (proj2 Hls) Hbm Win Ints Hdma Hsq Hsqf
    c m m' k0 v Bc S0 Cs Hh Mr Rv Ap Gt N1 Ld Wq LY ET CN RA BY TB Rk0 Gm Mo F W Hs Y' vs t vr Ev) as (w & Rw & [Eu El Vw Ev']).
  assert (B : EMB PB no so k0 rs m0 m m').
  { refine (EmaTurn.emb_of lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hco Hcc Snp PB no so k0 rs m0 m m' HA Q Rk0 D0 E F (proj2 Cs) Lw _ _ Ev' Pt).
    - exists w. exact (conj Rw Vw).
    - intros v1 R1. rewrite Rv0 in R1. injection R1 as <-. exists w. exact (conj Rw El). }
  split; [ split; [ split; [ exact Hh' | ] | exact Mr' ] | exact B ].
  (* the places *)
  pose proof (EmaEmb.c_g lp bm pool bcc k0 m0 m m' Hp Hcc N0 Ren F) as Cg.
  pose proof (EmaEmb.c_o lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F (proj2 Cs) Lo RUN0) as Co.
  pose proof (EmaEmb.c_h lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F Lo RUN0) as Ch.
  pose proof (EmaEmb.run' lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F Lo RUN0) as Rn'.
  destruct (proj2 (proj1 (proj1 (proj1 H50)))) as (p1 & l1 & lk & bk & Sp1 & Sl1 & RL & RB & HL & HB).
  change (Genv.find_symbol G OLP._gObjectPool = Some p1) in Sp1. change (Genv.find_symbol G OLP._gObjectListArray = Some l1) in Sl1. rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  assert (KJ : forall id l j, ring_runs G m0 pool la 9 id = Some l -> In j l -> LU.KDg pool j Dn m0 m').
  { intros id l j Rl Ij. pose proof (NonTerTurn.nth_rr lp pool la m0 gmo rs Kb 9%nat id l ltac:(unfold OW.NLIST; lia) Rl j Ij) as I9.
    assert (Nj : j <> k0) by exact (EmaTurn.ne_ring lp bm bc oc0 SafeB pool la fl gol gmo bco bnp Hp Hl Hf Hgl Hmo PB no so k0 rs m0 HA Q j (in_or_app _ _ _ (or_intror I9))).
    intros ch d x Wd L. rewrite <- L. pose proof (size_chunk_pos ch) as Pc. apply (Co j d ch (ObjLoop.ring_k _ _ _ _ 9%nat j Vr ltac:(unfold OW.NLIST; lia) I9) Nj).
    pose proof (Wd d ltac:(lia)) as X1. pose proof (Wd (d + size_chunk ch - 1) ltac:(lia)) as X2. unfold Dn in X1, X2. unfold MF.offist. change MF.MF_IST with 308.
    destruct (Z_lt_dec 308 (d + size_chunk ch)) as [Y1 | Y1]; [ | lia ]. destruct (Z_lt_dec d 308) as [Y2 | Y2]; [ | lia ].
    pose proof (Wd 308 ltac:(lia)) as X3. unfold Dn in X3. lia. }
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | ] ].
  rewrite !(EmaPost.k_rr lp pool la k0 m0 m' Hl Cg Co Ch Rn' RUN0 rs 9%nat _ Vr ltac:(unfold OW.NLIST; lia)).
  split; [ exact RL | split; [ exact RB | split ] ]; intros j Ij; [ exact (dn_home pool m0 m' j (KJ _ _ j RL Ij) (HL j Ij)) | exact (dn_box pool m0 m' j (KJ _ _ j RB Ij) (HB j Ij)) ].
Qed.

Lemma ema_fd : forall bf fd, Genv.find_symbol G OLP._execute_mario_action = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> fd = Internal mario.f_execute_mario_action.
Proof using H12.
  intros bf fd S F. destruct (linkorder_resolves_funct lp mario.prog mario._execute_mario_action mario.f_execute_mario_action (linked12_LO_mario lp H12) ltac:(vm_compute; reflexivity)) as (b' & S' & F').
  change mario._execute_mario_action with OLP._execute_mario_action in S'. unfold lp_ge in S, F. rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->. reflexivity.
Qed.
Theorem turn_syms : forall k m m', Xt m -> NW.FS lp bm bc oc0 SafeB pool la HoldFrame.Sn0 m -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' ->
  NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' -> NW.H5 lp bm bc oc0 SafeB pool la HoldFrame.Sn1 m'.
Proof using All.
  refine (MN.mario_turn lp H12 Hsq bm bc oc0 SafeB Hbm Hbc pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp Xt _ _).
  - intros PB no so k0 rs m0 bf fd m vs t m' vr S F C Ev Nu. rewrite (ema_fd bf fd S F) in Ev. exact (proj1 (ema_call _ _ _ _ _ _ _ _ _ _ _ C Ev Nu)).
  - intros PB no so k0 rs m0 m C bf fd x vs t m' vr S F -> Ev Nu. rewrite (ema_fd bf fd S F) in Ev. exists rs. exact (proj2 (ema_call _ _ _ _ _ _ _ _ _ _ _ C Ev Nu)).
Qed.
End SYMS.

(* HoldReal.mario_turn_row, with Xt at the turn's start *)
Theorem mario_turn_real : HoldReal.at_syms lp (fun pool la => forall k m m', Xt m ->
  NW.FS lp bm bc oc0 SafeB pool la HoldFrame.Sn0 m -> HoldFrame.AA lp bm bc oc0 SafeB HoldFrame.Sn1 m' -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' ->
  NW.H5 lp bm bc oc0 SafeB pool la HoldFrame.Sn1 m').
Proof using All.
  intros pool la Hp Hl k m m' X FS0 A T C. pose proof (NW.an_ow lp bm bc oc0 SafeB m (proj1 FS0)) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & _ & _ & W).
  destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (BuddyFit.sym_ex lp OLP.prog OLP._gCurrentObject (ObjPhase.LO_olp lp H12) ltac:(vm_compute; reflexivity)) as (bco & Hco).
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (BuddyFit.sym_ex lp UnloadRows.SO.prog area._gObjParentGraphNode (linked12_LO_spawn_object lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  exact (turn_syms pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl S3 Hb S4 S5 Hco Hcc Snp Ssp k m m' X FS0 A T C).
Qed.
End ROW.
