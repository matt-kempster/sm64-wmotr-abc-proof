(* ====================================================================== *)
(* CannonRow (GOAL 2): the IN_CANNON case of the automatic dispatcher.     *)
(*                                                                        *)
(* PoleRow's construction for act_in_cannon: from the frame world (whose   *)
(* used_ok gives, in ACT_IN_CANNON, usedObj = one of WMotR's cannon bases, *)
(* a gObjectPool slot in Mario's object's block, a whole Object away from  *)
(* his object and the same slot as each collided object or a whole Object *)
(* away from it) the walk's start state on any twelve-TU link, then        *)
(* CannonRun.cfinal (one RangedMove per outcome, the kept world, the kept  *)
(* cannon cells, still ACT_IN_CANNON) and the frame world at the end,      *)
(* used_ok included.  The walk runs once per WMotR cannon (its oPosY is a  *)
(* known cell, so the seat is a folded constant).                          *)
(*                                                                        *)
(* The file ends with the dispatcher's IN_CANNON case:                     *)
(* aut_case_rest_climb_cannon leaves the pole cases (PoleCasesT).          *)
(* Premises beyond the link: as KbRow (DMA floor, the labeled open audio   *)
(* premise).                                                               *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Reals Lra.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep Linking.
From SM64.Generated Require mario_step mario mario_actions_airborne mario_actions_automatic memory
  surface_collision level_update camera.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld.
From SM64.Proofs Require Import RealFrameLinked AirborneSurface NoAImpliesNoFlyLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec AirRun AirStart AirMatch
  ExtInert FfRun FfWorld FrameSplit AirSplit FfKeepCheck FfKeep FfClass KbRun
  PoleXc PoleClass PoleKeep PoleSound PoleRun CannonClass CannonRun.
From SM64.Proofs.WMotRRequiresA Require KbRow FloorHeight PoleRow.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep.
From SM64.Proofs Require Generic.SymbolicLinking.
From SM64.Proofs.WMotRRequiresA Require Import RegList AnimData.
Import ListNotations.

Module AUT := mario_actions_automatic.

Lemma kvC_cells : forall acn yc g r o ch sv,
  In (r, o, ch, sv) (kvC acn yc g) ->
  In (r, o, ch, sv) (kvK acn g) \/ (r = RM /\ o = USED_OFF /\ ch = Mint32 /\ sv = Sptr RU Ptrofs.zero)
  \/ (r = RU /\ o = O_POSY /\ ch = Mfloat32 /\ sv = Sconst (f32z (yc - CANNON_SEAT))).
Proof.
  intros acn yc g r o ch sv H. unfold kvC in H. apply in_app_or in H as [H | [H | [H | []]]].
  - left. exact H.
  - injection H as <- <- <- <-. right; left. auto.
  - injection H as <- <- <- <-. right; right. auto.
Qed.

Section CANNONROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).

Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.

(* the case: act_in_cannon's walk, for each WMotR cannon *)
Variable fK : function.
Hypothesis Hfin : forall yc, In yc wmotr_cannon_list -> cfinal lp ACT_IN_CANNON_Z yc fK.

Local Ltac epl := cbn [PoleRow.Epl e_blk e_base]; cbn [Pos.eqb RM RO RFI RMISS RCALLS RSIN RLD RBUF RIOM RMQ RRM RAR RLK RPC RSR RSRC RSMS RBS RFA RU RBT RGP RLV].
Local Ltac epl_in H := cbn [PoleRow.Epl e_blk e_base] in H; cbn [Pos.eqb RM RO RFI RMISS RCALLS RSIN RLD RBUF RIOM RMQ RRM RAR RLK RPC RSR RSRC RSMS RBS RFA RU RBT RGP RLV] in H.
Local Ltac r0p_cases H :=
  destruct (PoleRow.r0p_size lp _ _ H) as
    [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?)
    | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?) | [(-> & ?)
    | [(-> & ?) | [(-> & ?) | (-> & ?)]]]]]]]]]]]]]]]]].
Ltac mem_tac := unfold fk_same; repeat (first [left; reflexivity | right]).

(* THE CANNON ROW: from the frame world and a fresh floor, the real
   act_in_cannon keeps the frame world, moves Phi's cells by a MoveChain,
   and returns FALSE or leaves the floor fresh *)
Theorem cannon_row : forall m t m' vres c0,
  Plt bm (Mem.nextblock m) -> fworld lp bm m ->
  read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr ACT_IN_CANNON_Z)) -> fresh bm m ->
  eval_funcall function_entry2 G m (Internal fK) [Vptr bm Ptrofs.zero] t m' vres ->
  (MarioFoot.MF (globalenv lp) bm m m' /\ fworld lp bm m' /\ exists c2, read_cells bm m' c2 /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c0 c2)
  /\ (vres = Vint Int.zero \/ fresh bm m').
Proof.
  intros m t m' vres c0 Vm (Ha & HW & Hmob & Hd & FW & UO & AW & LV) RC Hbud Hact Hfr EV.
  destruct FW as (Hgn & EX & FD).
  ffw_unpack EX.
  (* the floor is a pointer at the dispatch (fresh), so a world surface *)
  pose proof (ffw_floor_w G bm m _ FWF (fresh_floor_nn bm m Hfr)) as Wf0. ffw_simpl_in Wf0.
  clear Wf. rename Wf0 into Wf.
  destruct (KbRow.ff_layout lp H12) as (FO & FA & FF & FAr & FH & FR & ZO & ZS & ZA & ZM & ZD).
  destruct (aud_sym lp H12) as (bau & S9).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp AUT.prog _ _ (linked12_LO_aut lp H12) PoleRow.dm_bt)
    as (bbt & Sbt).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp AUT.prog _ _ (linked12_LO_aut lp H12) PoleRow.dm_gpo)
    as (bgp & Sgp).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp AUT.prog _ _ (linked12_LO_aut lp H12) PoleRow.dm_lv)
    as (blv & Slv).
  (* ---- the cannon (used_ok, in ACT_IN_CANNON) ---- *)
  destruct (UO _ Hact) as (_ & UC).
  destruct (UC ltac:(rewrite Int.unsigned_repr by (unfold ACT_IN_CANNON_Z; cbn; lia); reflexivity))
    as (ub & uo & Lu & (yc & Hyc & P1) & UA & (Suo & CPm)).
  assert (Lo0 : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
  destruct (CPm bo oo Lo0) as (-> & CC).
  destruct UA as (Ubm & UAm).
  destruct (UAm bo oo Lo0) as [N | Dis]; [congruence |].
  unfold OBJ_SPAN in Suo, Dis, CC.
  set (E := PoleRow.Epl bm bo bfi bmiss bcalls bsin ab bt biom bmq brm bau blk bpc bsr bsrc bsms bbs bfa bbt bgp blv oo uo ot).
  (* validity *)
  assert (GPO : forall b x, gp b = Some x -> Plt b (Mem.nextblock m))
    by (intros b x H; exact (closed_old gp m b x HC H)).
  assert (MCg : forall ch b z v, gp b <> None -> Mem.load ch m b z = Some v -> val_old gp v)
    by (intros ch b z v Hb Hl; exact (closed_load gp m ch b z v HC Hb Hl)).
  assert (GV : forall b, gp b <> None -> Plt b (Mem.nextblock m))
    by (intros b H; destruct (gp b) as [x|] eqn:E0; [exact (GPO b x E0) | congruence]).
  assert (Gbo : gp bo <> None) by exact (closed_load gp m _ _ _ _ HC HM Lo).
  assert (Gab : gp ab <> None) by exact (HS _ _ S5).
  assert (Gbt : gp bt <> None) by exact (closed_load gp m _ _ _ _ HC Gab Lb).
  assert (Vo : Plt bo (Mem.nextblock m)) by exact (GV _ Gbo).
  assert (Vab : Plt ab (Mem.nextblock m)) by exact (GV _ Gab).
  assert (Vbt : Plt bt (Mem.nextblock m)) by exact (GV _ Gbt).
  pose proof (KbRow.sym_valid lp m _ _ Hgn S1) as V1. pose proof (KbRow.sym_valid lp m _ _ Hgn S2) as V2.
  pose proof (KbRow.sym_valid lp m _ _ Hgn S3) as V3. pose proof (KbRow.sym_valid lp m _ _ Hgn S4) as V4.
  pose proof (KbRow.sym_valid lp m _ _ Hgn S6) as V6. pose proof (KbRow.sym_valid lp m _ _ Hgn S7) as V7.
  pose proof (KbRow.sym_valid lp m _ _ Hgn S8) as V8. pose proof (KbRow.sym_valid lp m _ _ Hgn S9) as V9.
  pose proof (KbRow.sym_valid lp m _ _ Hgn Slv) as V10.
  (* distinctness: symbols, then Mario's object and the buffer *)
  assert (DS : forall i1 i2 b1 b2, Genv.find_symbol G i1 = Some b1 -> Genv.find_symbol G i2 = Some b2 ->
             Pos.eqb i1 i2 = false -> b1 <> b2)
    by (intros i1 i2 b1 b2 H1 H2 N; apply (KbRow.sym_ne lp i1 i2 b1 b2 H1 H2); apply Pos.eqb_neq; exact N).
  pose proof (DS _ _ _ _ Hbm S1 eq_refl) as N01. pose proof (DS _ _ _ _ Hbm S2 eq_refl) as N02.
  pose proof (DS _ _ _ _ Hbm S3 eq_refl) as N03. pose proof (DS _ _ _ _ Hbm S4 eq_refl) as N04.
  pose proof (DS _ _ _ _ Hbm S5 eq_refl) as N05. pose proof (DS _ _ _ _ Hbm S6 eq_refl) as N06.
  pose proof (DS _ _ _ _ Hbm S7 eq_refl) as N07. pose proof (DS _ _ _ _ Hbm S8 eq_refl) as N08.
  pose proof (DS _ _ _ _ S1 S2 eq_refl) as N12. pose proof (DS _ _ _ _ S1 S3 eq_refl) as N13.
  pose proof (DS _ _ _ _ S1 S4 eq_refl) as N14. pose proof (DS _ _ _ _ S1 S5 eq_refl) as N15.
  pose proof (DS _ _ _ _ S1 S6 eq_refl) as N16. pose proof (DS _ _ _ _ S1 S7 eq_refl) as N17.
  pose proof (DS _ _ _ _ S1 S8 eq_refl) as N18.
  pose proof (DS _ _ _ _ S2 S3 eq_refl) as N23. pose proof (DS _ _ _ _ S2 S4 eq_refl) as N24.
  pose proof (DS _ _ _ _ S2 S5 eq_refl) as N25. pose proof (DS _ _ _ _ S2 S6 eq_refl) as N26.
  pose proof (DS _ _ _ _ S2 S7 eq_refl) as N27. pose proof (DS _ _ _ _ S2 S8 eq_refl) as N28.
  pose proof (DS _ _ _ _ S3 S4 eq_refl) as N34. pose proof (DS _ _ _ _ S3 S5 eq_refl) as N35.
  pose proof (DS _ _ _ _ S3 S6 eq_refl) as N36. pose proof (DS _ _ _ _ S3 S7 eq_refl) as N37.
  pose proof (DS _ _ _ _ S3 S8 eq_refl) as N38.
  pose proof (DS _ _ _ _ S4 S5 eq_refl) as N45. pose proof (DS _ _ _ _ S4 S6 eq_refl) as N46.
  pose proof (DS _ _ _ _ S4 S7 eq_refl) as N47. pose proof (DS _ _ _ _ S4 S8 eq_refl) as N48.
  pose proof (DS _ _ _ _ S5 S6 eq_refl) as N56. pose proof (DS _ _ _ _ S5 S7 eq_refl) as N57.
  pose proof (DS _ _ _ _ S5 S8 eq_refl) as N58.
  pose proof (DS _ _ _ _ S6 S7 eq_refl) as N67. pose proof (DS _ _ _ _ S6 S8 eq_refl) as N68.
  pose proof (DS _ _ _ _ S7 S8 eq_refl) as N78.
  pose proof (DS _ _ _ _ S9 Hbm eq_refl) as N90. pose proof (DS _ _ _ _ S9 S1 eq_refl) as N91.
  pose proof (DS _ _ _ _ S9 S2 eq_refl) as N92. pose proof (DS _ _ _ _ S9 S3 eq_refl) as N93.
  pose proof (DS _ _ _ _ S9 S4 eq_refl) as N94. pose proof (DS _ _ _ _ S9 S5 eq_refl) as N95.
  pose proof (DS _ _ _ _ S9 S6 eq_refl) as N96. pose proof (DS _ _ _ _ S9 S7 eq_refl) as N97.
  pose proof (DS _ _ _ _ S9 S8 eq_refl) as N98.
  pose proof (DS _ _ _ _ Slv S4 eq_refl) as NL4. pose proof (DS _ _ _ _ Slv S9 eq_refl) as NL9.
  pose proof (DS _ _ _ _ Slv Hbm eq_refl) as NL0. pose proof (DS _ _ _ _ Slv S1 eq_refl) as NL1.
  pose proof (DS _ _ _ _ Slv S2 eq_refl) as NL2. pose proof (DS _ _ _ _ Slv S3 eq_refl) as NL3.
  pose proof (DS _ _ _ _ Slv S5 eq_refl) as NL5. pose proof (DS _ _ _ _ Slv S6 eq_refl) as NL6.
  pose proof (DS _ _ _ _ Slv S7 eq_refl) as NL7. pose proof (DS _ _ _ _ Slv S8 eq_refl) as NL8.
  assert (Slv' : Genv.find_symbol G mario._gCurrLevelNum = Some blv) by exact Slv.
  destruct (D4 blv (or_intror (or_intror (lvl_sym_of _ _ blv (or_introl eq_refl) Slv')))) as (OL & TL).
  destruct (D4 bau (or_intror (or_introl S9))) as (O9 & T9).
  pose proof (KbRow.sym_valid lp m _ _ Hgn SL) as VK.
  pose proof (DS _ _ _ _ SL Hbm eq_refl) as NK0. pose proof (DS _ _ _ _ SL S1 eq_refl) as NK1.
  pose proof (DS _ _ _ _ SL S2 eq_refl) as NK2. pose proof (DS _ _ _ _ SL S3 eq_refl) as NK3.
  pose proof (DS _ _ _ _ SL S4 eq_refl) as NK4. pose proof (DS _ _ _ _ SL S5 eq_refl) as NK5.
  pose proof (DS _ _ _ _ SL S6 eq_refl) as NK6. pose proof (DS _ _ _ _ SL S7 eq_refl) as NK7.
  pose proof (DS _ _ _ _ SL S8 eq_refl) as NK8. pose proof (DS _ _ _ _ SL S9 eq_refl) as NK9.
  pose proof (DS _ _ _ _ SL Slv eq_refl) as NKL. pose proof (DS _ _ _ _ SL Sbt eq_refl) as NKT.
  pose proof (DS _ _ _ _ SL Sgp eq_refl) as NKG.
  destruct (D4 blk ltac:(left; cbn; auto 12)) as (OK & TK).
  pose proof (KbRow.sym_valid lp m _ _ Hgn SP) as VPC.
  pose proof (DS _ _ _ _ SP Hbm eq_refl) as NP0. pose proof (DS _ _ _ _ SP S1 eq_refl) as NP1.
  pose proof (DS _ _ _ _ SP S2 eq_refl) as NP2. pose proof (DS _ _ _ _ SP S3 eq_refl) as NP3.
  pose proof (DS _ _ _ _ SP S4 eq_refl) as NP4. pose proof (DS _ _ _ _ SP S5 eq_refl) as NP5.
  pose proof (DS _ _ _ _ SP S6 eq_refl) as NP6. pose proof (DS _ _ _ _ SP S7 eq_refl) as NP7.
  pose proof (DS _ _ _ _ SP S8 eq_refl) as NP8. pose proof (DS _ _ _ _ SP S9 eq_refl) as NP9.
  pose proof (DS _ _ _ _ SP SL eq_refl) as NPK. pose proof (DS _ _ _ _ SP Slv eq_refl) as NPL.
  pose proof (DS _ _ _ _ SP Sbt eq_refl) as NPT. pose proof (DS _ _ _ _ SP Sgp eq_refl) as NPG.
  destruct (D4 bpc ltac:(left; cbn; auto 14)) as (OP & TP).
  pose proof (DS _ _ _ _ SR Hbm eq_refl) as NsrHbm. pose proof (DS _ _ _ _ SR S1 eq_refl) as NsrS1.
  pose proof (DS _ _ _ _ SR S2 eq_refl) as NsrS2. pose proof (DS _ _ _ _ SR S3 eq_refl) as NsrS3.
  pose proof (DS _ _ _ _ SR S4 eq_refl) as NsrS4. pose proof (DS _ _ _ _ SR S5 eq_refl) as NsrS5.
  pose proof (DS _ _ _ _ SR S6 eq_refl) as NsrS6. pose proof (DS _ _ _ _ SR S7 eq_refl) as NsrS7.
  pose proof (DS _ _ _ _ SR S8 eq_refl) as NsrS8. pose proof (DS _ _ _ _ SR S9 eq_refl) as NsrS9.
  pose proof (DS _ _ _ _ SR SL eq_refl) as NsrSL. pose proof (DS _ _ _ _ SR SP eq_refl) as NsrSP.
  pose proof (DS _ _ _ _ SR Slv eq_refl) as NsrSlv. pose proof (DS _ _ _ _ SR Sbt eq_refl) as NsrSbt.
  pose proof (DS _ _ _ _ SR Sgp eq_refl) as NsrSgp.
  pose proof (DS _ _ _ _ SRC Hbm eq_refl) as NsrcHbm. pose proof (DS _ _ _ _ SRC S1 eq_refl) as NsrcS1.
  pose proof (DS _ _ _ _ SRC S2 eq_refl) as NsrcS2. pose proof (DS _ _ _ _ SRC S3 eq_refl) as NsrcS3.
  pose proof (DS _ _ _ _ SRC S4 eq_refl) as NsrcS4. pose proof (DS _ _ _ _ SRC S5 eq_refl) as NsrcS5.
  pose proof (DS _ _ _ _ SRC S6 eq_refl) as NsrcS6. pose proof (DS _ _ _ _ SRC S7 eq_refl) as NsrcS7.
  pose proof (DS _ _ _ _ SRC S8 eq_refl) as NsrcS8. pose proof (DS _ _ _ _ SRC S9 eq_refl) as NsrcS9.
  pose proof (DS _ _ _ _ SRC SL eq_refl) as NsrcSL. pose proof (DS _ _ _ _ SRC SP eq_refl) as NsrcSP.
  pose proof (DS _ _ _ _ SRC Slv eq_refl) as NsrcSlv. pose proof (DS _ _ _ _ SRC Sbt eq_refl) as NsrcSbt.
  pose proof (DS _ _ _ _ SRC Sgp eq_refl) as NsrcSgp. pose proof (DS _ _ _ _ SRC SR eq_refl) as NsrcSR.
  pose proof (DS _ _ _ _ SMS Hbm eq_refl) as NsmsHbm. pose proof (DS _ _ _ _ SMS S1 eq_refl) as NsmsS1.
  pose proof (DS _ _ _ _ SMS S2 eq_refl) as NsmsS2. pose proof (DS _ _ _ _ SMS S3 eq_refl) as NsmsS3.
  pose proof (DS _ _ _ _ SMS S4 eq_refl) as NsmsS4. pose proof (DS _ _ _ _ SMS S5 eq_refl) as NsmsS5.
  pose proof (DS _ _ _ _ SMS S6 eq_refl) as NsmsS6. pose proof (DS _ _ _ _ SMS S7 eq_refl) as NsmsS7.
  pose proof (DS _ _ _ _ SMS S8 eq_refl) as NsmsS8. pose proof (DS _ _ _ _ SMS S9 eq_refl) as NsmsS9.
  pose proof (DS _ _ _ _ SMS SL eq_refl) as NsmsSL. pose proof (DS _ _ _ _ SMS SP eq_refl) as NsmsSP.
  pose proof (DS _ _ _ _ SMS Slv eq_refl) as NsmsSlv. pose proof (DS _ _ _ _ SMS Sbt eq_refl) as NsmsSbt.
  pose proof (DS _ _ _ _ SMS Sgp eq_refl) as NsmsSgp. pose proof (DS _ _ _ _ SMS SR eq_refl) as NsmsSR.
  pose proof (DS _ _ _ _ SMS SRC eq_refl) as NsmsSRC.
  destruct (D4 bsr ltac:(left; cbn; auto 20)) as (OSR & TSR).
  destruct (D4 bsrc ltac:(left; cbn; auto 20)) as (OSRC & TSRC).
  destruct (D4 bsms ltac:(left; cbn; auto 20)) as (OSMS & TSMS).
  (* gBodyStates (2026-10-23): a symbol, off Mario's object and the buffer *)
  try (pose proof (DS _ _ _ _ Hbm SBS eq_refl) as NBS_Hbm).
  try (pose proof (DS _ _ _ _ S1 SBS eq_refl) as NBS_S1).
  try (pose proof (DS _ _ _ _ S2 SBS eq_refl) as NBS_S2).
  try (pose proof (DS _ _ _ _ S3 SBS eq_refl) as NBS_S3).
  try (pose proof (DS _ _ _ _ S4 SBS eq_refl) as NBS_S4).
  try (pose proof (DS _ _ _ _ S5 SBS eq_refl) as NBS_S5).
  try (pose proof (DS _ _ _ _ S6 SBS eq_refl) as NBS_S6).
  try (pose proof (DS _ _ _ _ S7 SBS eq_refl) as NBS_S7).
  try (pose proof (DS _ _ _ _ S8 SBS eq_refl) as NBS_S8).
  try (pose proof (DS _ _ _ _ S9 SBS eq_refl) as NBS_S9).
  try (pose proof (DS _ _ _ _ SL SBS eq_refl) as NBS_SL).
  try (pose proof (DS _ _ _ _ SP SBS eq_refl) as NBS_SP).
  try (pose proof (DS _ _ _ _ SR SBS eq_refl) as NBS_SR).
  try (pose proof (DS _ _ _ _ SRC SBS eq_refl) as NBS_SRC).
  try (pose proof (DS _ _ _ _ SMS SBS eq_refl) as NBS_SMS).
  try (pose proof (DS _ _ _ _ Hbm SFA eq_refl) as NFA_Hbm).
  try (pose proof (DS _ _ _ _ S1 SFA eq_refl) as NFA_S1).
  try (pose proof (DS _ _ _ _ S2 SFA eq_refl) as NFA_S2).
  try (pose proof (DS _ _ _ _ S3 SFA eq_refl) as NFA_S3).
  try (pose proof (DS _ _ _ _ S4 SFA eq_refl) as NFA_S4).
  try (pose proof (DS _ _ _ _ S5 SFA eq_refl) as NFA_S5).
  try (pose proof (DS _ _ _ _ S6 SFA eq_refl) as NFA_S6).
  try (pose proof (DS _ _ _ _ S7 SFA eq_refl) as NFA_S7).
  try (pose proof (DS _ _ _ _ S8 SFA eq_refl) as NFA_S8).
  try (pose proof (DS _ _ _ _ S9 SFA eq_refl) as NFA_S9).
  try (pose proof (DS _ _ _ _ SL SFA eq_refl) as NFA_SL).
  try (pose proof (DS _ _ _ _ SP SFA eq_refl) as NFA_SP).
  try (pose proof (DS _ _ _ _ SR SFA eq_refl) as NFA_SR).
  try (pose proof (DS _ _ _ _ SRC SFA eq_refl) as NFA_SRC).
  try (pose proof (DS _ _ _ _ SMS SFA eq_refl) as NFA_SMS).
  try (pose proof (DS _ _ _ _ SBS SFA eq_refl) as NFA_SBS).
  destruct (D4 bbs ltac:(left; cbn; auto 20)) as (OBS & TBS).
  destruct (D4 bfa ltac:(left; cbn; auto 22)) as (OFA & TFA).
  destruct (D4 bfi ltac:(left; cbn; auto 10)) as (O1 & T1). destruct (D4 bmiss ltac:(left; cbn; auto 10)) as (O2 & T2).
  destruct (D4 bcalls ltac:(left; cbn; auto 10)) as (O3 & T3). destruct (D4 bsin ltac:(left; cbn; auto 10)) as (O4 & T4).
  destruct (D4 ab ltac:(left; cbn; auto 10)) as (O5 & T5). destruct (D4 biom ltac:(left; cbn; auto 10)) as (O6 & T6).
  destruct (D4 bmq ltac:(left; cbn; auto 10)) as (O7 & T7). destruct (D4 brm ltac:(left; cbn; auto 10)) as (O8 & T8).
  clear DS.
  set (RL0 := ff_rl bm bo oo bfi bmiss bcalls ab bt ot biom bmq brm blk bpc bsr bsrc bsms bbs bfa) in *.
  assert (Rbo : rblk RL0 bo) by (exists oo; unfold RL0, ff_rl; cbn; auto 12).
  assert (Rbo' : forall b z n, roff RL0 b z n -> b <> bo)
    by (intros b z n Hr; exact (ffw_roffF_bo _ _ _ _ b z n FWF Hr)).
  (* the DMA table *)
  destruct (AnimKeep.anim_start G bm m _ FWF AW) as (btab & otab & bga & L0 & Wtab & Sga & Tab).
  ffw_simpl_in L0. ffw_simpl_in Wtab.
  assert (Zt : Ptrofs.unsigned otab + TABSZ <= Ptrofs.modulus)
    by (destruct Wtab as (b0 & o0 & E0 & _ & _ & Z0 & _); injection E0 as <- <-; exact Z0).
  (* the region pointer list: ffw's, and the cannon *)
  assert (RL : map (den G m E) (wargs (R0P G)) = RL0 ++ [Some (Vptr bo uo)]).
  { unfold R0P. rewrite wargs_app, (wargs_R0F lp H12), (wargs_obj lp H12). unfold rlF, RL0, ff_rl. cbn [map app den]. unfold E; epl.
    rewrite !Ptrofs.add_zero. reflexivity. }
  (* the cannon's block is Mario's object's: no new region *)
  assert (RLo : forall b z n, roff (RL0 ++ [Some (Vptr bo uo)]) b z n <-> roff RL0 b z n)
    by (intros b z n; exact (PoleRow.roff_app1 RL0 bo uo b z n Rbo')).
  assert (WW : forall p v n, den G m E p = Some v -> wblk m RL0 v n ->
            fact_holds G (R0P G) m (ufP G m gp) E (Fworld p n)).
  { intros p v n D (b & o & -> & Hp & Hn & Ho & Hr). cbn [fact_holds]. exists b, o.
    split; [exact D |]. split; [exact Hp |]. split; [exact Hn |]. split; [exact Ho |].
    intros r sz Hs. apply (r0_off G (R0P G) m E r sz b _ _ Hs). rewrite RL. apply RLo. exact Hr. }
  assert (DI : forall o ch, den G m E (Sinit RM o ch) = Mem.load ch m bm o).
  { intros o ch. unfold E; cbn [den]; epl. rewrite Ptrofs.unsigned_zero, Z.add_0_l. reflexivity. }
  (* env_ok *)
  assert (EO : env_ok G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m gp E).
  { split; [| split; [| split; [| split; [| split]]]].
    - intros r _. unfold E; cbn [PoleRow.Epl e_blk].
      repeat match goal with |- context [if Pos.eqb ?a ?b then _ else _] =>
        destruct (Pos.eqb a b) end;
      first [exact HM | exact Gbo | exact Gab | exact Gbt | exact (HS _ _ S1) | exact (HS _ _ S2)
            | exact (HS _ _ S3) | exact (HS _ _ S4) | exact (HS _ _ S6) | exact (HS _ _ S7) | exact (HS _ _ S8)
            | exact (HS _ _ S9) | exact (HS _ _ Sbt) | exact (HS _ _ Sgp) | exact (HS _ _ Slv) | exact (HS _ _ SL) | exact (HS _ _ SP)
            | exact (HS _ _ SR) | exact (HS _ _ SRC) | exact (HS _ _ SMS) | exact (HS _ _ SBS) | exact (HS _ _ SFA)].
    - exact (PoleRow.pl_sizes lp H12 bm bo bfi bmiss bcalls bsin ab bt biom bmq brm bau blk bpc bsr bsrc bsms bbs bfa bbt bgp blv oo uo ot Soo
               ltac:(unfold SZ_OBJECT; lia) Sot).
    - intros r sz r' sz' H H' N.
      r0p_cases H; r0p_cases H'; subst sz sz'; unfold E; epl;
        first [left; congruence | right; rewrite ?ZO; unfold SZ_OBJECT in *; lia].
    - intros id r H. unfold gfind, gtabP, gtabF in H. cbn [app find fst] in H.
      repeat (let Ei := fresh "Ei" in
        match type of H with context [Pos.eqb ?i id] =>
          destruct (Pos.eqb i id) eqn:Ei;
          [ apply Pos.eqb_eq in Ei; subst id; injection H as <-;
            unfold E; epl;
            refine (conj _ (conj eq_refl _)); [unfold Plt, NBP; reflexivity | assumption]
          | ] end).
      cbn in H. discriminate H.
    - intros r o ch sv H. unfold kvC, kvK in H. cbn [app] in H.
      destruct H as [H | [H | [H | [H | [H | [H | [H | [H | []]]]]]]]]; injection H as <- <- <- <-;
        (split; [unfold Plt, NBP, RM, RU; reflexivity |]); unfold addr; unfold E; epl;
        rewrite ?Ptrofs.unsigned_zero, ?Z.add_0_l.
      + split; [cbn [sok nlt]; split; [cbn [nlt]; unfold Plt, NBP, RO; reflexivity | exact I] |].
        unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero, FO. exact Lo.
      + split; [cbn [sok]; split; [cbn [nlt]; exact I | cbn [dold]; cbn; auto] |]. exact Hact.
      + split; [cbn [sok]; split; [cbn [nlt]; exact I | cbn [dold]; cbn; auto] |].
        rewrite FH. destruct HW as (_ & _ & _ & HH & _). exact HH.
      + split; [cbn [sok]; split; [cbn [nlt]; exact I | cbn [dold]; cbn; auto] |].
        rewrite FR. destruct HW as (_ & _ & _ & _ & HR & _). exact HR.
      + split; [cbn [sok nlt]; split; [cbn [nlt]; unfold Plt, NBP, RLD; reflexivity | exact I] |].
        unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero, FA. exact La.
      + split; [cbn [sok nlt]; split; [cbn [nlt]; unfold Plt, NBP, RPC; reflexivity | exact I] |].
        unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero. exact LPC.
      + split; [cbn [sok nlt]; split; [cbn [nlt]; unfold Plt, NBP, RU; reflexivity | exact I] |].
        unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero. exact Lu.
      + split; [cbn [sok]; split; [cbn [nlt]; exact I | cbn [dold]; cbn; auto] |]. exact P1.
    - intros n v H. discriminate H. }
  (* the start facts *)
  assert (PC : forall f, In f (pc0C G) -> fact_holds G (R0P G) m (ufP G m gp) E f).
  { intros f Hf. unfold pc0C in Hf. cbn [app In ffacts] in Hf.
    destruct HW as (_ & _ & HFl & _).
    specialize (HFl _ Lf). pose proof Wf as (wfb & wfo & Ewf & _).
    apply (surface_ok_ptr _ _ _ _ Ewf) in HFl. destruct HFl as (fb & fo' & ft & -> & Lt & Int).
    destruct Hf as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [] ] ] ] ] ] ] ] ] ] ] ] ].
    - cbn [fact_holds]. rewrite RL. unfold ufP. rewrite ?Pos.eqb_refl. rewrite ZS.
      exact (PoleRow.Wff_app1 G m gp RL0 bo uo Rbo Rbo' W).
    - cbn [fact_holds]. exists inp. rewrite DI. split; [exact Li | exact Ai].
    - apply (WW _ (Vptr fb fo')); [rewrite DI, FF; exact Lf | rewrite ZS; exact Wf].
    - apply (WW _ ar); [rewrite DI, FAr; exact Lar | rewrite ZA; exact War].
    - apply (WW _ (Vptr bsin Ptrofs.zero)).
      + unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero. reflexivity.
      + exists bsin, Ptrofs.zero. split; [reflexivity |]. split; [exact V4 |].
        split; [clear; pose proof Ptrofs.modulus_pos; lia |]. split; [rewrite Ptrofs.unsigned_zero; clear; lia |].
        apply roff_nblk. intros (o & Hin). unfold RL0, ff_rl in Hin. cbn in Hin.
        repeat (destruct Hin as [Hin | Hin]; [first [discriminate Hin | injection Hin as Hin _; congruence] |]). exact Hin.
    - apply (WW _ (Vptr bau Ptrofs.zero)).
      + unfold E; cbn [den]; epl. rewrite Ptrofs.add_zero. reflexivity.
      + exists bau, Ptrofs.zero. split; [reflexivity |]. split; [exact V9 |].
        split; [clear; lia |]. split; [vm_compute; discriminate |].
        apply roff_nblk. intros (o & Hin). unfold RL0, ff_rl in Hin. cbn in Hin.
        repeat (destruct Hin as [Hin | Hin]; [first [discriminate Hin | injection Hin as Hin _; congruence] |]). exact Hin.
    - cbn [fact_holds map]. unfold ufP. cbn [Pos.eqb kB kW kH kS kL kC kP].
      exists bt, ot, btab, otab, bga. split; [| split; [exact Sot | split; [exact Zt | exact (conj Sga Tab)]]].
      unfold E; cbn [den]; epl.
      rewrite !Ptrofs.unsigned_zero, !Z.add_0_l, Ptrofs.add_zero, Lb, L0. reflexivity.
    - apply (WW _ (Vptr btab otab)); [| exact Wtab].
      unfold E; cbn [den]; epl. rewrite Ptrofs.unsigned_zero. exact L0.
    - cbn [fact_holds map]. unfold ufP. cbn [Pos.eqb kB kW kH kS kL kC kP].
      rewrite RL, DI, FF, Lf. exists fb, fo'. split; [reflexivity |]. split; [exists ft; split; assumption |].
      destruct Wf as (b & o & E1 & _ & _ & _ & Hr). injection E1 as <- <-.
      split; [apply RLo; exact Hr | exact (conj (Spl _ _ Lf) (or_intror (ex_intro _ bm (conj SbmW Lf))))].
    - (* m->controller *)
      apply (WW _ ctl); [rewrite DI; exact Lc | exact Wc].
    - refine (fty_holds G (R0P G) m (ufP G m gp) E (Sinit RM (AirRun.fo G mario._MarioState mario._floor) Mint32) fb fo' 56 _ _ _);
        [rewrite DI, FF; exact Lf | exists ft; split; assumption | right; reflexivity].
    - refine (fty_holds G (R0P G) m (ufP G m gp) E (Sinit RM (AirRun.fo G mario._MarioState mario._floor) Mint32) fb fo' 1 _ _ _);
        [rewrite DI, FF; exact Lf | exists ft; split; assumption | left; reflexivity]. }
  assert (EV' : eval_funcall function_entry2 G m (Internal fK)
                  [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t m' vres).
  { unfold E; epl. rewrite Ptrofs.add_zero. exact EV. }
  assert (IR0 : InRange c0) by exact (proj1 Hbud).
  destruct (Hfin yc Hyc m gp GPO MCg (proj1 FD) E t m' vres c0 EO PC EV' ltac:(exact RC) IR0)
    as (E' & gs & X & MM & FK & RT & KC & RI & c2 & RC2 & RM2 & Hac2).
  (* the kept cannon cells *)
  assert (KU : forall z ch, In (RU, z, ch) (cannon_cells RM RU) ->
             Mem.load ch m' bo (Ptrofs.unsigned uo + z) = Mem.load ch m bo (Ptrofs.unsigned uo + z)).
  { intros z ch Hin. pose proof (KC _ _ _ Hin) as H. unfold addr, E in H. epl_in H. exact H. }
  assert (KUsed : Mem.load Mint32 m' bm USED_OFF = Mem.load Mint32 m bm USED_OFF).
  { pose proof (KC RM USED_OFF Mint32 ltac:(left; reflexivity)) as H. unfold addr, E in H. epl_in H.
    rewrite Ptrofs.unsigned_zero, Z.add_0_l in H. exact H. }
  (* ---- the walk's outcome, in terms of the blocks ---- *)
  assert (XB : forall r, Plt r NBP -> e_blk E' r = e_blk E r /\ e_base E' r = e_base E r)
    by (intros r Hr; destruct (X r Hr) as (A & B & _); exact (conj A B)).
  pose proof MM as (_ & _ & _ & _ & VP & NBm & _).
  pose proof (fkp_cell G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
                (fun vs H => H) FK) as FC.
  pose proof (fkp_frame G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
                (fun vs H => H) FK) as KR.
  pose proof (fkp_action G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
                (fun vs H => H) FK) as KA.
  pose proof (fkp_floor G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
                (fun vs H => H) FK) as KF.
  pose proof (fkp_wall G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
                (fun vs H => H) FK) as FWl.
  destruct (XB RM ltac:(vm_compute; reflexivity)) as (BM1 & BM2).
  destruct (XB RO ltac:(vm_compute; reflexivity)) as (BO1 & BO2).
  destruct (XB RLD ltac:(vm_compute; reflexivity)) as (BL1 & BL2).
  assert (EM : e_blk E' RM = bm /\ forall o, addr E' RM o = o).
  { rewrite BM1. split; [reflexivity |]. intros o. unfold addr. rewrite BM2.
    unfold E; epl. rewrite Ptrofs.unsigned_zero. clear; lia. }
  destruct EM as (EM1 & EM2).
  rewrite EM1, !EM2 in KA, KF, FWl.
  (* the kept cells *)
  assert (CM : forall o ch, In (RM, o, ch) (fk_same RM RO RLD) -> Mem.load ch m' bm o = Mem.load ch m bm o).
  { intros o ch Hin. pose proof (FC _ _ _ Hin) as H. rewrite EM1, EM2 in H. exact H. }
  (* the outcome: FALSE, or the floor and the input cells kept *)
  assert (FIN : floor_nn bm m' -> vres = Vint Int.zero \/ fresh bm m')
    by (intros NN1; change (e_blk E RM) with bm in RT; exact (fresh_ret_ns bm m m' vres ACT_IN_CANNON_Z Hact ltac:(vm_compute; reflexivity) Hfr RT (CM WL_OFF Mint16signed ltac:(mem_tac)) (CM 2 Mint16unsigned ltac:(mem_tac)) NN1)).
  enough (FWN : (MarioFoot.MF G bm m m' /\ fworld lp bm m' /\ floor_nn bm m') /\ exists c2, read_cells bm m' c2 /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c0 c2)
    by (destruct FWN as ((MK & FW1 & NN1) & C2); exact (conj (conj MK (conj FW1 C2)) (FIN NN1))).
  split; [| exists c2; split; [exact RC2 | apply Relation_Operators.rt_step; exact RM2]].
  assert (CO : forall o ch, In (RO, o, ch) (fk_same RM RO RLD) ->
             Mem.load ch m' bo (Ptrofs.unsigned oo + o) = Mem.load ch m bo (Ptrofs.unsigned oo + o)).
  { intros o ch Hin. pose proof (FC _ _ _ Hin) as H. unfold addr in H. rewrite BO1, BO2 in H.
    unfold E in H; epl_in H. exact H. }
  assert (CL : forall o ch, In (RLD, o, ch) (fk_same RM RO RLD) -> Mem.load ch m' ab o = Mem.load ch m ab o).
  { intros o ch Hin. pose proof (FC _ _ _ Hin) as H. unfold addr in H. rewrite BL1, BL2 in H.
    unfold E in H; epl_in H. rewrite Ptrofs.unsigned_zero, Z.add_0_l in H. exact H. }
  (* the frame *)
  assert (OFF : keepR RL0 m m').
  { intros ch b z Hp Hr. apply KR; [exact Hp |]. intros r sz Hs.
    destruct (XB r (proj1 (PoleRow.pl_sizes lp H12 bm bo bfi bmiss bcalls bsin ab bt biom bmq brm bau blk bpc bsr bsrc bsms bbs bfa bbt bgp blv oo uo ot Soo
                             ltac:(unfold SZ_OBJECT; lia) Sot r sz Hs))) as (B1 & B2).
    rewrite B1, B2. apply (r0_off G (R0P G) m E r sz b z _ Hs). rewrite RL. apply RLo. exact Hr. }
  (* the object block, away from Mario's object and the cannon *)
  assert (OBJ : forall ch z, z + size_chunk ch <= Ptrofs.unsigned oo \/ Ptrofs.unsigned oo + SZ_OBJECT <= z ->
             z + size_chunk ch <= Ptrofs.unsigned uo \/ Ptrofs.unsigned uo + SZ_OBJECT <= z ->
             Mem.load ch m' bo z = Mem.load ch m bo z).
  { intros ch z Hz Hzu. apply KR; [exact Vo |]. intros r sz Hs.
    destruct (XB r (proj1 (PoleRow.pl_sizes lp H12 bm bo bfi bmiss bcalls bsin ab bt biom bmq brm bau blk bpc bsr bsrc bsms bbs bfa bbt bgp blv oo uo ot Soo
                             ltac:(unfold SZ_OBJECT; lia) Sot r sz Hs))) as (B1 & B2).
    rewrite B1, B2. clear -Hs Hz Hzu D1 D3 O1 O2 O3 O5 O6 O7 O8 OL OK OP OSR OSRC OSMS OBS OFA ZO.
    r0p_cases Hs; subst sz; unfold E; epl;
      first [left; congruence | right; rewrite ?ZO; unfold SZ_OBJECT in *; lia]. }
  (* ... and the cannon but for its oInteractStatus *)
  assert (OBU : forall ch z, z + size_chunk ch <= Ptrofs.unsigned oo \/ Ptrofs.unsigned oo + SZ_OBJECT <= z ->
             z + size_chunk ch <= Ptrofs.unsigned uo + 308 \/ Ptrofs.unsigned uo + 312 <= z ->
             Mem.load ch m' bo z = Mem.load ch m bo z).
  { intros ch z Hz Hzu.
    apply (PoleKeep.fkp_frame_but G NBP (R0P G) gtabP (kvC ACT_IN_CANNON_Z yc G) m (ufP G m gp) gp GPO E' m' gs RM RO RLD kS clokF MM
             (fun vs H => H) FK RU 308 312 RI ltac:(vm_compute; intuition discriminate) bo z ch Vo).
    - destruct (XB RU ltac:(vm_compute; reflexivity)) as (B1 & B2). rewrite B1, B2. unfold E; epl. right. clear -Hzu. lia.
    - intros r sz Nr Hs.
      destruct (XB r (proj1 (PoleRow.pl_sizes lp H12 bm bo bfi bmiss bcalls bsin ab bt biom bmq brm bau blk bpc bsr bsrc bsms bbs bfa bbt bgp blv oo uo ot Soo
                               ltac:(unfold SZ_OBJECT; lia) Sot r sz Hs))) as (B1 & B2).
      rewrite B1, B2. clear -Hs Nr Hz D1 D3 O1 O2 O3 O5 O6 O7 O8 OL OK OP OSR OSRC OSMS OBS OFA ZO.
      r0p_cases Hs; subst sz; unfold E; epl;
        first [exfalso; apply Nr; reflexivity | left; congruence | right; rewrite ?ZO; unfold SZ_OBJECT in *; lia]. }
  (* usedObj is a pool slot (used_slot): the walk stores its oInteractStatus and keeps MF's cells of it *)
  assert (IcU : In (Int.unsigned (Int.repr ACT_IN_CANNON_Z)) used_acts)
    by (left; rewrite Int.unsigned_repr by (unfold ACT_IN_CANNON_Z; cbn; clear; lia); reflexivity).
  assert (US0 : CollSlots.used_slot bm m -> exists k0, 0 <= k0 < 240 /\ Ptrofs.unsigned uo = k0 * 608).
  { intros U. destruct (U _ Hact IcU) as (mb & mo & k0 & Rk & L1 & L2). rewrite Lu in L2. injection L2 as _ E2.
    exists k0. unfold CollSlots.SLOTS in Rk. split; [exact Rk |]. rewrite E2. unfold OBJ_SPAN. apply Ptrofs.unsigned_repr.
    change Ptrofs.max_unsigned with 4294967295. clear - Rk. lia. }
  assert (OBK : forall k dd ch, MarioFoot.apart_mo oo k -> 0 <= dd -> dd + size_chunk ch <= 608 ->
             (k * 608 + 608 <= Ptrofs.unsigned uo \/ Ptrofs.unsigned uo + 608 <= k * 608) ->
             Mem.load ch m' bo (k * 608 + dd) = Mem.load ch m bo (k * 608 + dd)).
  { intros k dd ch Ap D8 D9 Du. unfold MarioFoot.apart_mo in Ap.
    apply OBJ; unfold SZ_OBJECT; [clear - Ap D8 D9; lia | clear - Du D8 D9; lia]. }
  assert (UAP : forall k k0, k <> k0 -> k * 608 + 608 <= k0 * 608 \/ k0 * 608 + 608 <= k * 608) by (clear; intros; lia).
  assert (PCU : CollSlots.used_slot bm m -> forall k dd ch, 0 <= k < 240 -> MarioFoot.apart_mo oo k -> In (dd, ch) MarioFoot.mf_cells ->
             Mem.load ch m' bo (k * 608 + dd) = Mem.load ch m bo (k * 608 + dd)).
  { intros U k dd ch Rk Ap I. destruct (US0 U) as (k0 & Rk0 & Euo). destruct (MarioFoot.mf_cells_in _ _ I) as (I1 & I2).
    destruct (Z.eq_dec k k0) as [-> | Nk].
    - rewrite <- Euo. apply KU. unfold cannon_cells. apply in_or_app. right.
      exact (in_map (fun x : Z * memory_chunk => (RU, fst x, snd x)) _ _ I).
    - apply (OBK k dd ch Ap I1 I2). rewrite Euo. exact (UAP k k0 Nk). }
  assert (PIU : CollSlots.used_slot bm m -> forall k, 0 <= k < 240 -> MarioFoot.apart_mo oo k ->
             Mem.load Mint32 m' bo (k * 608 + MarioFoot.MF_IST) = Mem.load Mint32 m bo (k * 608 + MarioFoot.MF_IST)
             \/ @MarioFoot.marked False m bo oo k).
  { intros U k Rk Ap. destruct (US0 U) as (k0 & Rk0 & Euo). destruct (Z.eq_dec k k0) as [-> | Nk].
    - right. assert (C : cannon_obj_ok m bo (k0 * 608)) by (rewrite <- Euo; exists yc; exact (conj Hyc P1)). exact (conj (or_intror C) (or_intror C)).
    - left. apply (OBK k MarioFoot.MF_IST Mint32 Ap); [discriminate | discriminate |]. rewrite Euo. exact (UAP k k0 Nk). }
  (* what MarioFoot.MF names *)
  split; [refine (MarioFoot.mf_of_no G bm m m' _ (MarioFoot.stopa_no bm m _ Hact ltac:(vm_compute; reflexivity))); apply (MarioFoot.mf_offP G bm Hbm m m' _ (conj Hgn (conj (ex_intro _ _ FWF) FD)) FWF LV NBm OFF PCU PIU);
    [ exact (MarioFoot.us_used bm m m' _ Hact IcU KUsed (CM 136 Mint32 ltac:(mem_tac))
        (MarioFoot.dlg_none bm m m' (c_action c2) (proj1 RC2) ltac:(rewrite Hac2; vm_compute; reflexivity)))
      | exact (CM 136 Mint32 ltac:(mem_tac))
      | exact (CO NUMCOLL_OFF Mint16signed ltac:(mem_tac))
      | apply MarioFoot.coll4; apply CO; mem_tac
      | exact (CO 504 Mfloat32 ltac:(mem_tac))
      | intros U k dd ch Rk Ap (I1 & I2 & I3); change (MarioFoot.apart_mo oo k) in Ap; destruct (US0 U) as (k0 & Rk0 & Euo); unfold MarioFoot.apart_mo in Ap; unfold MarioFoot.MF_IST in I3;
          apply OBU; unfold SZ_OBJECT; [ clear - Ap I1 I2; lia | rewrite Euo; clear - I1 I2 I3; destruct (Z.eq_dec k k0) as [-> | Nk]; lia ]
      | intros dd ch I; exact (CO dd ch (fk_own RM RO RLD dd ch I))
      | intros o [-> | [-> | [-> | [-> | ->]]]]; apply CM; mem_tac
      | intros bA SA; pose proof (eq_trans (eq_sym SA) S5) as EA; injection EA as ->; split; apply CL; mem_tac ] |].
  (* the region list, through E' *)
  assert (RL' : map (den G m E') (wargs (R0P G)) = RL0 ++ [Some (Vptr bo uo)]).
  { rewrite <- RL. eapply map_den_ext; [| exact X].
    apply Forall_forall. intros a Hin. unfold R0P in Hin. rewrite wargs_app, (wargs_R0F lp H12), (wargs_obj lp H12) in Hin. unfold rlF in Hin. cbn [app In] in Hin.
    repeat (destruct Hin as [<- | Hin]; [first [exact Logic.I | vm_compute; reflexivity] |]). contradiction. }
  (* a stored surface the walk found *)
  assert (NEW : forall p v, fk_surf G (R0P G) m (ufP G m gp) E' p v ->
             exists b o, v = Vptr b o /\ Plt b (Mem.nextblock m) /\ Ptrofs.unsigned o + SZ_SURFACE <= Ptrofs.modulus
               /\ styp m b o /\ roff RL0 b (Ptrofs.unsigned o) SZ_SURFACE /\ Ple (Genv.genv_next G) b /\ known_surf G m b o).
  { intros p v (b & o & -> & D & FWd & St & Nr & Pl). cbn [fact_holds] in FWd.
    destruct FWd as (b' & o' & D' & Pb & _ & Ho & _). rewrite D in D'. injection D' as <- <-.
    rewrite RL' in Nr. exists b, o. split; [reflexivity |]. split; [exact Pb |]. split; [exact Ho |].
    split; [exact St |]. split; [| exact Pl]. apply RLo. exact Nr. }
  assert (VB : forall ch b z v, Mem.load ch m b z = Some v -> Plt b (Mem.nextblock m)).
  { intros ch b z v Hl. eapply Mem.valid_access_valid_block.
    eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact Hl | constructor]. }
  assert (SOK : forall v, (forall sb so, v = Vptr sb so -> roff RL0 sb (Ptrofs.unsigned so) SZ_SURFACE) -> surface_ok m v -> surface_ok m' v).
  { intros v Hr [Hn | (b & o & ty & -> & Hl & Hin)]; [left; exact Hn |].
    right. exists b, o, ty. split; [reflexivity |]. split; [| exact Hin].
    rewrite OFF; [exact Hl | exact (VB _ _ _ _ Hl) |].
    apply (roff_sub _ _ _ _ _ _ (Hr b o eq_refl)); [apply Z.le_refl | unfold SZ_SURFACE; cbn [size_chunk]; lia]. }
  assert (STY : forall b o, Plt b (Mem.nextblock m) -> roff RL0 b (Ptrofs.unsigned o) SZ_SURFACE -> styp m b o ->
             surface_nonnull_ok m' (Vptr b o)).
  { intros b o Hp Hr (ty & Hl & Hin). exists b, o, ty. split; [reflexivity |]. split; [| exact Hin].
    rewrite OFF; [exact Hl | exact Hp |].
    apply (roff_sub _ _ _ _ _ _ Hr); [apply Z.le_refl | unfold SZ_SURFACE; cbn [size_chunk]; lia]. }
  (* the three surface cells at m' *)
  assert (SV : forall off v, off = FFW_WALL \/ off = FFW_CEIL \/ off = FFW_FLOOR ->
             Mem.load Mint32 m' bm off = Some v ->
             Mem.load Mint32 m bm off = Some v \/ v = Vint Int.zero
             \/ exists b o, v = Vptr b o /\ Plt b (Mem.nextblock m)
                  /\ Ptrofs.unsigned o + SZ_SURFACE <= Ptrofs.modulus /\ styp m b o /\ roff RL0 b (Ptrofs.unsigned o) SZ_SURFACE /\ Ple (Genv.genv_next G) b /\ known_surf G m b o).
  { intros off v [-> | [-> | ->]] Hl.
    - change FFW_WALL with 96 in Hl |- *. destruct FWl as [E0 | [E0 | (p & v' & E0 & Hs)]]; rewrite Hl in E0.
      + left. symmetry. exact E0.
      + right; left. injection E0 as <-. reflexivity.
      + right; right. injection E0 as <-. exact (NEW p v Hs).
    - left. rewrite <- Hl. symmetry. apply CM. mem_tac.
    - change FFW_FLOOR with 104 in Hl |- *. destruct KF as [E0 | (p & v' & E0 & Hs)]; rewrite Hl in E0.
      + left. symmetry. exact E0.
      + right; right. injection E0 as <-. exact (NEW p v Hs). }
  assert (SPg : forall sb so,
             Mem.load Mint32 m' bm FFW_FLOOR = Some (Vptr sb so) -> Ple (Genv.genv_next G) sb).
  { intros sb so Hl. destruct (SV FFW_FLOOR _ (or_intror (or_intror eq_refl)) Hl) as [H | [H | (b & o & E0 & _ & _ & _ & _ & Pl & _)]].
    - exact (Spl sb so H).
    - discriminate H.
    - injection E0 as -> _. exact Pl. }
  (* ... and the floor after is a slot of the surface pool *)
  assert (SNg : slot_next G bm m m').
  { intros bs P so sb s Hs Lp Hl.
    apply (known_slot G bm m bs P so sb s SbmW (proj2 (proj2 FD)) SlotW Hs Lp).
    destruct (SV FFW_FLOOR _ (or_intror (or_intror eq_refl)) Hl) as [H | [H | (b & o & E0 & _ & _ & _ & _ & _ & Kn)]].
    - right. exists bm. exact (conj SbmW H).
    - discriminate H.
    - injection E0 as -> ->. exact Kn. }
  assert (SB : forall off sb so, off = FFW_WALL \/ off = FFW_CEIL \/ off = FFW_FLOOR ->
             Mem.load Mint32 m' bm off = Some (Vptr sb so) ->
             Mem.load Mint32 m bm off = Some (Vptr sb so) \/ roff RL0 sb (Ptrofs.unsigned so) SZ_SURFACE).
  { intros off sb so Hoff Hl. destruct (SV off _ Hoff Hl) as [H | [H | (b & o & E0 & _ & _ & _ & Hr & _)]].
    - left. exact H.
    - discriminate H.
    - right. injection E0 as -> ->. exact Hr. }
  (* Mario's object *)
  assert (Lo' : Mem.load Mint32 m' bm FFW_OBJ = Some (Vptr bo oo)) by (rewrite CM by mem_tac; exact Lo).
  assert (COLL : forall i, 0 <= i < 4 ->
             Mem.load Mint32 m' bo (Ptrofs.unsigned oo + COLL_OFF + 4 * i)
             = Mem.load Mint32 m bo (Ptrofs.unsigned oo + COLL_OFF + 4 * i)).
  { intros i Hi. rewrite <- Z.add_assoc.
    assert (Hc : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by (clear - Hi; lia).
    destruct Hc as [-> | [-> | [-> | ->]]]; apply CO; mem_tac. }
  (* a collided object's four cells: it is Mario's object, the cannon, or a
     whole Object away from both *)
  assert (SLOT : forall co z ch, co = oo \/ Ptrofs.unsigned co + OBJ_SIZE <= Ptrofs.unsigned oo
                   \/ Ptrofs.unsigned oo + OBJ_SIZE <= Ptrofs.unsigned co ->
             co = uo \/ Ptrofs.unsigned co + 608 <= Ptrofs.unsigned uo
                   \/ Ptrofs.unsigned uo + 608 <= Ptrofs.unsigned co ->
             In (z, ch) [(O_INTERACT_TYPE, Mint32); (O_POSY, Mfloat32); (HITBOX_DOWN_OFF, Mfloat32);
                         (HITBOX_H_OFF, Mfloat32)] ->
             Mem.load ch m' bo (Ptrofs.unsigned co + z) = Mem.load ch m bo (Ptrofs.unsigned co + z)).
  { intros co z ch Hco Hcu Hin.
    destruct Hco as [-> | Hco].
    { destruct Hin as [E0 | [E0 | [E0 | [E0 | []]]]]; injection E0 as <- <-; apply CO; mem_tac. }
    destruct Hcu as [-> | Hcu].
    { destruct Hin as [E0 | [E0 | [E0 | [E0 | []]]]]; injection E0 as <- <-; apply KU; apply in_or_app; left; cbn [In]; auto 7. }
    apply OBJ.
    - pose proof (Ptrofs.unsigned_range co) as Rco. clear - Hin Hco Rco.
      destruct Hin as [E0 | [E0 | [E0 | [E0 | []]]]]; injection E0 as <- <-;
        cbn [size_chunk]; unfold O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF, OBJ_SIZE, SZ_OBJECT in *;
        lia.
    - pose proof (Ptrofs.unsigned_range co) as Rco. clear - Hin Hcu Rco.
      destruct Hin as [E0 | [E0 | [E0 | [E0 | []]]]]; injection E0 as <- <-;
        cbn [size_chunk]; unfold O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF, OBJ_SIZE, SZ_OBJECT in *;
        lia. }
  assert (COK : forall i v, 0 <= i < 4 ->
             Mem.load Mint32 m bo (Ptrofs.unsigned oo + COLL_OFF + 4 * i) = Some v ->
             coll_obj_ok m v -> coll_obj_ok m' v).
  { intros i v Hi Hl (cb & co & ty & -> & Lt & Hin & Hp & Hc).
    pose proof (Co i cb co Hi Hl) as ->.
    destruct (Hmob bo oo Lo) as (_ & _ & Hm3).
    destruct (Hm3 i bo co Hi Hl) as [N | Hco]; [congruence |].
    pose proof (CC i bo co Hi Hl) as Hcu.
    exists bo, co, ty. split; [reflexivity |].
    rewrite SLOT by (first [exact Hco | exact Hcu | cbn; auto]). split; [exact Lt |]. split; [exact Hin |].
    split.
    - intros Hty. destruct (Hp Hty) as (base & top & Hb' & Q1 & Q2 & Q3). exists base, top.
      rewrite !SLOT by (first [exact Hco | exact Hcu | cbn; auto 6]). auto.
    - intros Hty. destruct (Hc Hty) as (y & Hy & Q1). exists y.
      rewrite SLOT by (first [exact Hco | exact Hcu | cbn; auto]). auto. }
  (* the new floor *)
  assert (FLR : exists fl', Mem.load Mint32 m' bm FFW_FLOOR = Some fl' /\ wblk m RL0 fl' SZ_SURFACE
                  /\ surface_ok m' fl').
  { destruct KF as [E0 | (p & v & E0 & Hs)].
    - exists fl. change FFW_FLOOR with 104. rewrite E0. split; [exact Lf |]. split; [exact Wf |].
      destruct HW as (_ & _ & Hf & _). apply SOK; [| exact (Hf fl Lf)].
      destruct Wf as (b & o & -> & _ & _ & _ & Hr). intros sb so E1. injection E1 as <- <-. exact Hr.
    - destruct (NEW p v Hs) as (b & o & -> & Pb & Hsz & St & Hr & _). exists (Vptr b o).
      split; [exact E0 |]. split; [| exact (surface_nn_ok _ _ (STY b o Pb Hr St))].
      exists b, o. split; [reflexivity |]. split; [exact Pb |]. split; [clear; unfold SZ_SURFACE; lia |].
      split; [exact Hsz | exact Hr]. }
  destruct FLR as (fl' & Lf' & Wf' & Sf').
  split; [| exact (floor_nn_of bm m' m fl' RL0 SZ_SURFACE Lf' Wf')].
  (* ---- usedObj at m': still the cannon ---- *)
  assert (UO' : WMotRWorld.used_ok bm m').
  { destruct RC2 as (A2 & _). change (e_blk E RM) with bm in A2.
    intros a La'. change OFS_ACTION with 12 in A2. rewrite A2 in La'. injection La' as <-.
    rewrite Hac2. split.
    - intros Hp. exfalso. rewrite Int.unsigned_repr in Hp by (unfold ACT_IN_CANNON_Z; cbn; lia).
      vm_compute in Hp. repeat (destruct Hp as [Hp | Hp]; [discriminate Hp |]). exact Hp.
    - intros _. exists bo, uo. split; [rewrite KUsed; exact Lu |].
      split; [| split; [| split]].
      + exists yc. split; [exact Hyc |]. rewrite KU by (apply in_or_app; left; right; left; reflexivity). exact P1.
      + split; [exact Ubm |]. intros mb mo Hl. change MARIOOBJ_OFF with FFW_OBJ in Hl.
        rewrite Lo' in Hl. injection Hl as <- <-. right. exact Dis.
      + unfold OBJ_SPAN. exact Suo.
      + intros mb mo Hl. change MARIOOBJ_OFF with FFW_OBJ in Hl.
        rewrite Lo' in Hl. injection Hl as <- <-. split; [reflexivity |].
        intros i cb co Hi Hl2. rewrite COLL in Hl2 by exact Hi. unfold OBJ_SPAN. exact (CC i cb co Hi Hl2). }
  (* the animation world: kept (IN_CANNON is no pole action) *)
  assert (AW' : AnimWorld.anim_w G bm m').
  { apply (AnimKeep.anim_w_keep G bm m m' _ FWF AW NBm
             (fun b ofs k p Hp Hq => proj2 (VP b ofs k p Hp) Hq) OFF);
      [ apply CM; mem_tac | apply CL; mem_tac | apply CL; mem_tac | apply CM; mem_tac | apply CM; mem_tac | ].
    left. destruct RC2 as (A2 & _). change (e_blk E RM) with bm in A2.
    intros a La'. change OFS_ACTION with 12 in A2. rewrite A2 in La'. injection La' as <-.
    rewrite Hac2, Int.unsigned_repr by (unfold ACT_IN_CANNON_Z; cbn; lia).
    vm_compute. intuition discriminate. }
  (* ---- the frame world at m' ---- *)
  (* the level cells (FfWorld.lvl_w): globals' blocks off the regions *)
  (* ... and gMarioAnimsBuf's two pool pointers (for cam_w) *)
  assert (K8w : ab_same G m m').
  { intros ab0 S0 z0 Hz0. pose proof (ff_S5 _ _ _ _ FWF) as S5w. cbn [fw_ab] in S5w.
    pose proof (eq_trans (eq_sym S0) S5w) as E0. injection E0 as ->.
    destruct Hz0 as [-> | ->]; [apply (CL 0 Mint32) | apply (CL 8 Mint32)]; mem_tac. }
  assert (LV' : lvl_w G m')
    by exact (AnimKeep.lvl_w_keep G bm m m' _ FWF AW Hgn OFF K8w LV).
  split; [| split; [| split; [| split; [| split; [| exact (conj UO' (conj AW' LV'))]]]]].
  - (* the action *)
    destruct KA as (a & La' & Ina). intros v Hl. rewrite La' in Hl. injection Hl as <-. exact Ina.
  - (* W *)
    destruct HW as (Hw & Hc & Hf & Hh & Hr & Hq & Ho).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    + exact I.
    + exact I.
    + intros v Hl. change FLOOR_OFF with FFW_FLOOR in Hl. rewrite Lf' in Hl. injection Hl as <-. exact Sf'.
    + rewrite CM by mem_tac. exact Hh.
    + rewrite CM by mem_tac. exact Hr.
    + rewrite CM by mem_tac. exact Hq.
    + destruct Ho as (mb' & mo' & s0 & n & Lmo & Ls & Hz & Ln & Hn4 & Hall).
      change MARIOOBJ_OFF with FFW_OBJ in Lmo. rewrite Lo in Lmo. injection Lmo as <- <-.
      exists bo, oo, s0, n. split; [exact Lo' |].
      split; [rewrite CO by mem_tac; exact Ls |]. split; [exact Hz |].
      split; [rewrite CO by mem_tac; exact Ln |]. split; [exact Hn4 |].
      intros i v Hi Hl. assert (Hi4 : 0 <= i < 4) by (clear - Hi Hn4; lia).
      rewrite COLL in Hl by exact Hi4. exact (COK i v Hi4 Hl (Hall i v Hi Hl)).
  - (* Mario's object stays off the world *)
    intros mb' mo' Hl1. change MARIOOBJ_OFF with FFW_OBJ in Hl1.
    rewrite Lo' in Hl1. injection Hl1 as <- <-.
    destruct (Hmob bo oo Lo) as (A1 & A2 & A3). split; [exact A1 |]. split.
    + intros off sb so Hoff Hl2. destruct (SB off sb so Hoff Hl2) as [H | Hr].
      * exact (A2 off sb so Hoff H).
      * exact (Rbo' _ _ _ Hr).
    + intros i cb co Hi Hl2. rewrite COLL in Hl2 by exact Hi. exact (A3 i cb co Hi Hl2).
  - (* the A button *)
    unfold AGates.a_down_real in Hd |- *.
    rewrite (CM 156 Mptr) by mem_tac.
    assert (Lc' : Mem.load Mptr m bm 156 = Some ctl) by exact Lc.
    rewrite Lc' in Hd |- *.
    pose proof Wc as (bc & oc & -> & Pc & _).
    rewrite OFF; [exact Hd | exact Pc | exact (wblk_cell _ _ _ _ _ 16 2 Wc ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; unfold SZ_CTL; lia))].
  - (* the walk's world *)
    assert (Hvok : Forall (vok gp) [Vptr bm Ptrofs.zero]).
    { constructor; [| constructor]. apply vok_mk_ptr. exact (closed_mapped_flat _ _ _ HC HM). }
    destruct (funcall_closed G m _ _ t m' vres gp EV HC HS Hvok) as (gp' & I & HC' & HS' & _).
    assert (Hinc : forall b, gp b <> None -> gp' b <> None).
    { intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence].
      rewrite (I _ _ _ E0). discriminate. }
    assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
      by (intros b ofs k p Hp Hq; exact (proj2 (VP b ofs k p Hp) Hq)).
    apply (ffw_rebuild_off G bm m m' _ gp' Hgn FWF FD NBm Hperm OFF Hinc HC').
    + intros ch b z Hr. ffw_read_split Hr;
        first [ solve [apply CM; mem_tac] | solve [apply CL; mem_tac]
              | solve [change FFW_COLL with COLL_OFF; apply COLL; assumption]
              | solve [apply CO; mem_tac] ].
    + split; [exists fl'; split; [exact Lf' | left; exact Wf'] |]. exact (conj SPg SNg).
Qed.
End CANNONROW.

(* ---- the automatic dispatcher's IN_CANNON case (and CLIMBING_POLE's label) ---- *)
From SM64.Proofs.WMotRRequiresA Require Import AutoSplit LedgeRow CannonWalk.

Lemma rs3 : forall A B C D : Prop, (A /\ B /\ D) /\ C -> A /\ B /\ D /\ C.
Proof. tauto. Qed.

Lemma dm_ic :(prog_defmap AUT.prog) ! AUT._act_in_cannon = Some (Gfun (Internal AUT.f_act_in_cannon)).
Proof. vm_compute. reflexivity. Qed.
Lemma ic_label_b : forallb (fun x => if Pos.eqb (snd x) AUT._act_in_cannon then Z.eqb (fst x) ACT_IN_CANNON_Z else true)
  aut_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ic_label : forall n, In (n, AUT._act_in_cannon) aut_case_list -> n = ACT_IN_CANNON_Z.
Proof.
  intros n H. pose proof (proj1 (forallb_forall _ _) ic_label_b _ H) as X.
  cbn [fst snd] in X. rewrite Pos.eqb_refl in X. apply Z.eqb_eq in X. exact X.
Qed.

Lemma dm_cp : (prog_defmap AUT.prog) ! AUT._act_climbing_pole = Some (Gfun (Internal AUT.f_act_climbing_pole)).
Proof. vm_compute. reflexivity. Qed.
Lemma cp_label_b : forallb (fun x => if Pos.eqb (snd x) AUT._act_climbing_pole then Z.eqb (fst x) 1049411 else true)
  aut_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp_label : forall n, In (n, AUT._act_climbing_pole) aut_case_list -> n = 1049411.
Proof.
  intros n H. pose proof (proj1 (forallb_forall _ _) cp_label_b _ H) as X.
  cbn [fst snd] in X. rewrite Pos.eqb_refl in X. apply Z.eqb_eq in X. exact X.
Qed.

Section CANNONCASE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.

Lemma cannon_cf : forall yc, In yc wmotr_cannon_list -> cfinal lp ACT_IN_CANNON_Z yc AUT.f_act_in_cannon.
Proof.
  intros yc Hy. exact (cannon_cfinal lp H12 Hdma _ _ _ (cannoncheck_all yc Hy) Hy).
Qed.

(* LedgeRow's rest, less IN_CANNON: the three pole cases CLIMBING_POLE,
   TOP_OF_POLE_TRANSITION and TOP_OF_POLE (PoleCasesT.rest_cannon) *)
Definition aut_case_rest_cannon : Prop :=
  forall n f fd v, In (n, f) aut_case_list ->
    f <> AUT._act_grab_pole_slow -> f <> AUT._act_grab_pole_fast -> f <> AUT._act_holding_pole ->
    f <> AUT._act_ledge_grab -> f <> AUT._act_ledge_climb_down ->
    f <> AUT._act_ledge_climb_slow -> f <> AUT._act_ledge_climb_fast ->
    f <> AUT._act_in_cannon ->
    resolves lp f fd ->
    seg_okR lp bm MWF fd [v]
      (fun m => v = Vptr bm Ptrofs.zero /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n)) /\ fresh bm m)
      (fun m' vr => vr = Vint Int.zero \/ fresh bm m').

Theorem aut_case_rest_climb_cannon : aut_case_rest_cannon -> aut_case_rest_climb lp bm MWF.
Proof.
  intros Hrest n f fd v Hin Hne1 Hne2 Hne0 Hne3 Hne4 Hne5 Hne6 Hr.
  destruct (Pos.eq_dec f AUT._act_in_cannon) as [-> | Hne7].
  { pose proof (ic_label n Hin) as ->.
    pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_aut lp H12) dm_ic Hr) as ->.
    intros m t m' vr c Hok Hw (-> & Hact & Hfr) Hok' Hc Hb Hev.
    destruct Hok as (Vm & _).
    exact (rs3 _ _ _ _ (cannon_row lp H12 bm Hbm _ cannon_cf
             m t m' vr c Vm Hw Hc Hb Hact Hfr Hev)). }
  exact (Hrest n f fd v Hin Hne1 Hne2 Hne0 Hne3 Hne4 Hne5 Hne6 Hne7 Hr).
Qed.
End CANNONCASE.
