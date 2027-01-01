(* ======================================================================= *)
(* EmaEntry.v -- the frame that removes the cannon lids: Mario drops in at   *)
(* the entry point (6450).                                                  *)
(*   sma_hk       set_mario_animation keeps what HoldKeep.HK0 lists, and     *)
(*                every byte off its buffer and animInfo (SmaFoot.sma_foot)  *)
(*   spawn_drop   the real handler, every premise of SpawnRun closed from    *)
(*                the frame world: DROP                                     *)
(*   DROP         x z, his object's x z and gTimeStopState kept, y over      *)
(*                -8000                                                     *)
(*   stage_entry  gent, nod0, weq and H: every lid gone, he is at the entry  *)
(*   entry_closed MarioEma.run_entry of the real execute_mario_action, from  *)
(*                the stage facts, SavePin.low_y and the floor under the     *)
(*                entry point (BuddyGeo.etop, in BuddyEnv.flr1)              *)
(*   low_step     the same call: low_y at Y_ENT gives low_y at Y_FL: he is    *)
(*                at 1669 or more after it,                                  *)
(*                and lands on, stays over or keeps to a floor at 1669 or    *)
(*                more in every branch of the quarter step (QStep)           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Reals Lra.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require surface_collision mario math_util memory game_init camera mario_step object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue AGates CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked NoAActions FrameCalls.
From SM64.Proofs.WMotRRequiresA Require AudioInv MpiSplit.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import RegRange FloorList FloorHeight FloorExec FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require AnimData AnimWorld AnimKeep SmaFoot AirXc GeoCalls GeoSquish SurfXf MarioFoot ObjPhase.
From SM64.Proofs.WMotRRequiresA Require Import WallOff HoldMore WallStay.
From SM64.Proofs.WMotRRequiresA Require Import EmaCalls GeoStay.
From SM64.Proofs.WMotRRequiresA Require LidHold SavePin HoldKeep SpawnStay StepCalls BuddyGeo.
From SM64.Proofs.WMotRRequiresA Require EntryFloor QStep AirStay SpawnRun TalkText.
From SM64.Proofs.WMotRRequiresA Require TabsSine.
From SM64.Proofs.WMotRRequiresA Require EmaDisp.
From SM64.Proofs.WMotRRequiresA Require HoldFrame BuddyFloat.
From SM64.Proofs.WMotRRequiresA Require MarioEma EmaTalk EmaQuiet.
From SM64.Proofs.WMotRRequiresA Require Import EmaChain.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Local Notation u := Ptrofs.unsigned.
Module MF := EmaChain.MF.
Module HK := HoldKeep.
Module HF := HoldFrame.
Module CUT := EmaChain.CUT.
Module MS := mario_step.
Module OLP := object_list_processor.
Notation fi := LidHold.fi.

(* ---- 1. what the handler leaves ---- *)
(* the floor under the entry point is 1669 or more, and so is his y *)
Definition LOm (ge : genv) (bm : block) (m : mem) : Prop :=
  BuddyGeo.etop ge m /\ exists y, Mem.load Mfloat32 m bm 64 = Some (Vsingle y) /\ EntryFloor.lo y.
Record DROP (ge : genv) (bm : block) (m m' : mem) : Prop := {
  dr_x : Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60;
  dr_z : Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68;
  dr_y : exists y, Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Float32.cmp Cle (fi (-8000)) y = true /\ (LOm ge bm m -> EntryFloor.lo y);
  dr_mo : Mem.load Mint32 m' bm 136 = Mem.load Mint32 m bm 136;
  dr_tm : forall b, Genv.find_symbol ge OLP._gTimeStopState = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0;
  dr_ob : forall pool mo d, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> d = 160 \/ d = 168 ->
    Mem.load Mfloat32 m' pool (u mo + d) = Mem.load Mfloat32 m pool (u mo + d) }.
Lemma drop_stay : forall ge bm m m1 m2, DROP ge bm m m1 -> STAY ge bm m1 m2 -> DROP ge bm m m2.
Proof.
  intros ge bm m m1 m2 [A B (y & C & Cy) M T O] S.
  assert (K : forall z ch, In (z, ch) bm_cells -> Mem.load ch m2 bm z = Mem.load ch m1 bm z) by exact (sy_bm _ _ _ _ S).
  split.
  - rewrite (K 60 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). exact A.
  - rewrite (K 68 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). exact B.
  - exists y. rewrite (K 64 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). auto.
  - rewrite (K 136 Mint32) by (unfold bm_cells; cbn [In]; auto 12). exact M.
  - intros b Sb. rewrite (sy_gl _ _ _ _ S OLP._gTimeStopState b Mint32 0 ltac:(left; reflexivity) Sb). exact (T b Sb).
  - intros pool mo d L D. rewrite (sy_obj _ _ _ _ S pool mo d); [ exact (O pool mo d L D) | rewrite M; exact L | tauto ].
Qed.
Lemma stay_drop : forall ge bm m m1 m2, (LOm ge bm m -> LOm ge bm m1) -> STAY ge bm m m1 -> DROP ge bm m1 m2 -> DROP ge bm m m2.
Proof.
  intros ge bm m m1 m2 Q S [A B (y & C & Cy & Lw) M T O].
  assert (K : forall z ch, In (z, ch) bm_cells -> Mem.load ch m1 bm z = Mem.load ch m bm z) by exact (sy_bm _ _ _ _ S).
  split.
  - rewrite A. apply K. unfold bm_cells; cbn [In]; auto 12.
  - rewrite B. apply K. unfold bm_cells; cbn [In]; auto 12.
  - exists y. auto.
  - rewrite M. apply K. unfold bm_cells; cbn [In]; auto 12.
  - intros b Sb. rewrite (T b Sb). exact (sy_gl _ _ _ _ S OLP._gTimeStopState b Mint32 0 ltac:(left; reflexivity) Sb).
  - intros pool mo d L D. rewrite (O pool mo d); [ apply (sy_obj _ _ _ _ S pool mo d L); tauto | | exact D ].
    rewrite (K 136 Mint32) by (unfold bm_cells; cbn [In]; auto 12). exact L.
Qed.

Lemma tab_all_ext : forall m m' b o g, (forall z, Mem.load Mint32 m' b z = Mem.load Mint32 m b z) -> AnimData.tab_all m b o g -> AnimData.tab_all m' b o g.
Proof.
  intros m m' b o g E (T1 & T2 & T3). unfold AnimData.tab_all. rewrite !E. split; [ exact T1 | split; [ exact T2 | ] ].
  intros j p s I. rewrite !E. exact (T3 j p s I).
Qed.

Section EN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hdma : os_dma_floor.
Variable bm : block.
Notation G := (lp_ge lp).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (m : mem) (d : ffw_wit).
Hypothesis FW : fworld lp bm m.
Hypothesis F : ffw_facts G bm m d.
Hypothesis La : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)).
Variable km : Z.
Hypothesis Rk : 0 <= km < LidHold.OW.NSLOT.
Hypothesis Gm : LidHold.gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis Mo : forall pool mo, HK.mslot G m pool mo -> mo = Ptrofs.repr (km * LidHold.OW.OSZ).
Let Hf : ffw G bm m := proj1 (proj2 (proj2 (proj2 (proj2 FW)))).
Let HA : AnimWorld.anim_w G bm m := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 FW)))))).
Let HL : lvl_w G m := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 FW)))))).
Let Lo : Mem.load Mint32 m bm 136 = Some (Vptr (fw_bo d) (fw_oo d)) := ff_Lo _ _ _ _ F.

Lemma used0 : used_slot bm m.
Proof. intros a L I. rewrite La in L. injection L as <-. exfalso. revert I. change (Int.unsigned (Int.repr 6450)) with 6450. intros I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I. Qed.
Lemma sym_v : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Proof. intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (proj1 Hf)). Qed.
Lemma sym_ne : forall id id' b b', Genv.find_symbol G id = Some b -> Genv.find_symbol G id' = Some b' -> Pos.eqb id id' = false -> b <> b'.
Proof. intros id id' b b' S S' N ->. rewrite (Genv.genv_vars_inj _ _ _ S S'), Pos.eqb_refl in N. discriminate N. Qed.
Lemma oo_eq : u (fw_oo d) = km * 608.
Proof.
  pose proof (Mo (fw_bo d) (fw_oo d)) as E. rewrite E.
  - apply Ptrofs.unsigned_repr. unfold LidHold.OW.NSLOT, LidHold.OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
  - split; [ exact (ff_Spool _ _ _ _ F) | ]. change MARIOOBJ_OFF with 136 in Gm. rewrite Lo in Gm. unfold LidHold.gl in Gm.
    destruct (Genv.find_symbol G OLP._gMarioObject) as [g|] eqn:S; [ | discriminate Gm ]. rewrite LidHold.CM.load_eq in Gm. exists g. auto.
Qed.

(* ---- 2. set_mario_animation ---- *)
(* what it and the speed store before it may change *)
Definition FM : SurfXf.reg := fun b i => SpawnStay.Fv bm b i
  \/ SmaFoot.Wa (fw_ab d) (fw_bt d) (fw_biom d) (fw_bmq d) (fw_brm d) (fw_ot d) (fw_bo d) (fw_oo d) b i.
Ltac nx E := match goal with N : forall _ _, In _ _ -> _ |- _ => match type of E with _ = ?x => exact (N x Ptrofs.zero ltac:(cbn [In]; auto 20) E) end end.
Lemma fm_off : forall b z n, roff (ff_rl_of bm d) b z n -> forall i, z <= i < z + n -> ~ FM b i.
Proof using Type.
  intros b z n R i Hi.
  assert (N : forall b' o, In (b', o, None) (rregs (ff_rl_of bm d)) -> b <> b') by (intros b' o I; exact (roff_whole _ _ _ _ _ _ R I)).
  rewrite ffw_rregs in N. pose proof (ffw_roff_bt bm d b z n R) as BT.
  intros [(E & _) | [[[W | [W | [W | W]]] | W] | W]].
  - nx E.
  - destruct W as (E & W). destruct BT as [BT | BT]; [ exact (BT E) | lia ].
  - apply proj1 in W. nx W.
  - apply proj1 in W. nx W.
  - apply proj1 in W. nx W.
  - apply proj1 in W. nx W.
  - exact (N (fw_bo d) (fw_oo d) ltac:(cbn [In]; auto 20) (proj1 W)).
Qed.
(* a named global that is none of its blocks *)
Lemma fm_sym : forall id b i, existsb (Pos.eqb id) (level_update._gMarioStates :: OLP._gObjectPool :: ffw_reg_ids) = false ->
  Genv.find_symbol G id = Some b -> ~ FM b i.
Proof using Hbm F.
  intros id b i N S. apply (fm_off b i 1); [ | lia ]. exact (MF.not_rblk _ _ _ _ (MF.sym_off G bm Hbm m d id b F N S)).
Qed.
(* Mario's object: animInfo only *)
Lemma fm_bo : forall i, FM (fw_bo d) i -> u (fw_oo d) + 56 <= i < u (fw_oo d) + 76.
Proof using Hbm F.
  intros i W. pose proof (ff_Spool _ _ _ _ F) as Sp.
  assert (N : forall id b, In id ffw_reg_ids -> Genv.find_symbol G id = Some b -> fw_bo d <> b).
  { intros id b I S. assert (E : forallb (fun id => negb (Pos.eqb OLP._gObjectPool id)) ffw_reg_ids = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in E. exact (sym_ne _ _ _ _ Sp S (proj1 (negb_true_iff _) (E id I))). }
  destruct W as [(E & _) | [[[W | [W | [W | W]]] | W] | W]].
  7: { destruct W as (_ & W). lia. }
  2-6: exfalso; apply proj1 in W; revert W.
  - destruct (ff_D1 _ _ _ _ F E).
  - intros E. exact (ff_D3 _ _ _ _ F (eq_sym E)).
  - apply (N memory._gDmaIoMesg); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S6 _ _ _ _ F) ].
  - apply (N memory._gDmaMesgQueue); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S7 _ _ _ _ F) ].
  - apply (N memory._gMainReceivedMesg); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S8 _ _ _ _ F) ].
  - apply (N mario._gMarioAnimsBuf); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S5 _ _ _ _ F) ].
Qed.
(* the animation list: its current address only *)
Lemma fm_ab : forall b i, Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> FM b i -> 4 <= i < 8.
Proof using Hbm F.
  intros b i S W. destruct W as [(E & _) | [[[W | [W | [W | W]]] | W] | W]].
  6: exact (proj2 W).
  all: exfalso; try (apply proj1 in W; revert W).
  - exact (sym_ne _ _ _ _ S Hbm eq_refl E).
  - intros ->. pose proof (ff_Dbt _ _ _ _ F). pose proof (Genv.genv_symb_range _ _ S). unfold Plt, Ple in *. lia.
  - exact (sym_ne _ _ _ _ S (ff_S6 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ S (ff_S7 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ S (ff_S8 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ S (ff_Spool _ _ _ _ F) eq_refl).
Qed.
Lemma fm_bm : forall i, FM bm i -> SpawnStay.Fv bm bm i.
Proof using Hbm F.
  intros i [W | W]; [ exact W | exfalso ].
  assert (N : forall id b, In id ffw_reg_ids -> Genv.find_symbol G id = Some b -> bm <> b).
  { intros id b I S. assert (E : forallb (fun id => negb (Pos.eqb level_update._gMarioStates id)) ffw_reg_ids = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in E. exact (sym_ne _ _ _ _ Hbm S (proj1 (negb_true_iff _) (E id I))). }
  destruct W as [[[W | [W | [W | W]]] | W] | W]; apply proj1 in W; revert W.
  - intros E. exact (ff_D2 _ _ _ _ F (eq_sym E)).
  - apply (N memory._gDmaIoMesg); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S6 _ _ _ _ F) ].
  - apply (N memory._gDmaMesgQueue); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S7 _ _ _ _ F) ].
  - apply (N memory._gMainReceivedMesg); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S8 _ _ _ _ F) ].
  - apply (N mario._gMarioAnimsBuf); [ unfold ffw_reg_ids; cbn [In]; auto 20 | exact (ff_S5 _ _ _ _ F) ].
  - intros E. exact (ff_D1 _ _ _ _ F (eq_sym E)).
Qed.

Lemma sma_fr : forall m1 t m2 vr v2, SurfXf.fr (SpawnStay.Fv bm) m m1 ->
  eval_funcall function_entry2 G m1 (Internal mario.f_set_mario_animation) [Vptr bm (Ptrofs.repr 0); v2] t m2 vr ->
  SurfXf.fr (fun b i => FM b i /\ ~ SpawnStay.Fv bm b i) m1 m2.
Proof using All.
  intros m1 t m2 vr v2 F1 EV. destruct (AnimKeep.anim_start G bm m d F HA) as (btab & otab & bga & Lt & Wt & Sga & Tb).
  destruct Wt as (b' & o' & E & _ & _ & Zt & Rt). injection E as <- <-.
  pose proof (ffw_roff_bm bm d _ _ _ Rt) as Nt.
  assert (K : forall ch b z w, Mem.load ch m b z = Some w -> b <> bm \/ 96 <= z -> Mem.load ch m1 b z = Some w).
  { intros ch b z w L N. eapply SurfXf.fr_keep; [ exact F1 | exact L | ]. intros i Hi (E & R). destruct N as [N | N]; [ exact (N E) | lia ]. }
  assert (Nab : fw_ab d <> bm) by exact (sym_ne _ _ _ _ (ff_S5 _ _ _ _ F) Hbm eq_refl).
  assert (Tb1 : AnimData.tab_all m1 btab otab bga).
  { destruct Tb as (T1 & T2 & T3). split; [ exact (K _ _ _ _ T1 (or_introl Nt)) | split; [ exact (K _ _ _ _ T2 (or_introl Nt)) | ] ].
    intros j o s I. destruct (T3 j o s I) as (A & B). exact (conj (K _ _ _ _ A (or_introl Nt)) (K _ _ _ _ B (or_introl Nt))). }
  destruct (SmaFoot.sma_foot lp H12 Hdma (fw_ab d) (fw_bt d) (fw_biom d) (fw_bmq d) (fw_brm d) (fw_ot d)
      (ff_S6 _ _ _ _ F) (ff_S7 _ _ _ _ F) (ff_S8 _ _ _ _ F) m1 bm (Ptrofs.repr 0) (fw_bo d) (fw_oo d)
      (K Mint32 bm 160 _ (ff_La _ _ _ _ F) ltac:(lia)) (K Mint32 bm 136 _ Lo ltac:(lia)) (K _ _ _ _ (ff_Lb _ _ _ _ F) (or_introl Nab))
      btab bga otab (K _ _ _ _ Lt (or_introl Nab)) Sga Tb1 Zt (ff_Sot _ _ _ _ F)
      ltac:(pose proof (ff_Soo _ _ _ _ F) as Z0; unfold SZ_OBJECT in Z0; lia) v2 t m2 vr EV) as (_ & FT).
  assert (FT1 : SmaFoot.foot (SmaFoot.Wa (fw_ab d) (fw_bt d) (fw_biom d) (fw_bmq d) (fw_brm d) (fw_ot d) (fw_bo d) (fw_oo d)) m1 m2).
  { destruct FT as [FT | (FT & _)]; [ | exact FT ]. eapply SmaFoot.foot_mono; [ | exact FT ]. intros b z W. left. exact W. }
  destruct FT1 as (U & N & _). split; [ rewrite N; apply Ple_refl | ].
  eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (_ & Q) _ W. apply Q. split; [ right; exact W | ].
  intros V. pose proof (proj1 V) as E. subst b.
  (* the walk's own writes are not in Mario's state *)
  assert (X : forall P : Prop, (SmaFoot.Wa (fw_ab d) (fw_bt d) (fw_biom d) (fw_bmq d) (fw_brm d) (fw_ot d) (fw_bo d) (fw_oo d) bm i -> P) -> P) by auto.
  clear X. destruct W as [[[W | [W | [W | W]]] | W] | W]; apply proj1 in W; revert W.
  - intros E. exact (ff_D2 _ _ _ _ F (eq_sym E)).
  - exact (sym_ne _ _ _ _ Hbm (ff_S6 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ Hbm (ff_S7 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ Hbm (ff_S8 _ _ _ _ F) eq_refl).
  - exact (sym_ne _ _ _ _ Hbm (ff_S5 _ _ _ _ F) eq_refl).
  - intros E. exact (ff_D1 _ _ _ _ F (eq_sym E)).
Qed.

Theorem sma_hk : forall m1 m2, SurfXf.fr FM m m1 -> SurfXf.fr FM m1 m2 -> HK.HK0 G m m2.
Proof using All.
  intros m1 m2 F1 F2. pose proof (SurfXf.fr_trans _ _ _ _ F1 F2) as F3.
  assert (Vbm : Mem.valid_block m bm) by exact (sym_v _ _ Hbm).
  assert (Vbo : Mem.valid_block m (fw_bo d)) by exact (sym_v _ _ (ff_Spool _ _ _ _ F)).
  assert (KM : forall ch z, z + size_chunk ch <= 72 \/ 96 <= z -> Mem.load ch m2 bm z = Mem.load ch m bm z).
  { intros ch z R. apply (SurfXf.fr_load _ _ _ _ _ _ F3 Vbm). intros i Hi W. apply fm_bm in W. destruct W as (_ & W). lia. }
  assert (KO : forall ch z, z + size_chunk ch <= u (fw_oo d) + 56 \/ u (fw_oo d) + 76 <= z -> Mem.load ch m2 (fw_bo d) z = Mem.load ch m (fw_bo d) z).
  { intros ch z R. apply (SurfXf.fr_load _ _ _ _ _ _ F3 Vbo). intros i Hi W. apply fm_bo in W. lia. }
  apply (HK.mf_hk0 G bm m m2 km); [ | exact used0 | exact Rk | exact Gm | exact Mo ].
  refine (MF.mf_of_no G bm m m2 _ (MF.stopa_ns bm m 6450 La eq_refl)).
  assert (GT : MF.time_same G m m2).
  { intros b S. apply (SurfXf.fr_load _ _ _ _ _ _ F3 (sym_v _ _ S)). intros i Hi W. exact (fm_sym OLP._gTimeStopState b i ltac:(vm_compute; reflexivity) S W). }
  apply (MF.mf_off G bm Hbm m m2 d Hf F HL (proj1 F3)).
  - intros ch b z V R. exact (SurfXf.fr_load _ _ _ _ _ _ F3 V (fm_off b z _ R)).
  - intros ch z R. apply KO. unfold SZ_OBJECT in R. lia.
  - assert (La2 : Mem.load Mint32 m2 bm 12 = Some (Vint (Int.repr 6450))) by (rewrite KM by (cbn [size_chunk]; lia); exact La).
    refine (MF.us_act bm m m2 (Int.repr 6450) La2 _ (MF.dlg_none bm m m2 _ La2 eq_refl)).
    change (Int.unsigned (Int.repr 6450)) with 6450. intros I. vm_compute in I.
    repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I.
  - apply KM. unfold MARIOOBJ_OFF. lia.
  - apply KO. unfold NUMCOLL_OFF. lia.
  - intros i I. apply KO. unfold COLL_OFF. lia.
  - apply KO. lia.
  - intros dd ch I. apply KO. unfold FfKeepCheck.own_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
  - intros o Ho. apply KM. cbn [size_chunk]. lia.
  - intros b S. split; apply (SurfXf.fr_load _ _ _ _ _ _ F3 (sym_v _ _ S)); intros i Hi W; cbn [size_chunk] in Hi; pose proof (fm_ab b i S W); lia.
Qed.

(* ---- 3. the handler ---- *)
Lemma world_w : StepCalls.world G bm m.
Proof using All.
  pose proof (AnimKeep.WffB_of _ _ _ _ _ (ff_W _ _ _ _ F)) as (Hp & _ & W2 & W3 & W4 & _).
  assert (Sr : forall b, StepCalls.W G bm b -> rblk (AnimKeep.ff_rlB bm d) b).
  { intros b [-> | (id & Hin & Hs)]; [ apply AnimKeep.ff_rlB_bm | ]. apply (AnimKeep.ff_rlB_sym G bm m d id b F); [ | exact Hs ].
    unfold ff_statics in Hin. unfold ffw_reg_ids. cbn [In] in Hin |- *. destruct Hin as [<- | [<- | [<- | []]]]; auto. }
  split.
  - intros b (id & _ & S). exact (sym_v _ _ S).
  - intros id bp I S. destruct (W2 id bp I S) as (V & N & _). exact (conj V (fun K => N (Sr _ K))).
  - intros hd P. apply (wf_weaken m _ _ hd (wf_off_ptr m _ hd Hp (W3 hd P))). intros b _ N K. exact (N (Sr _ K)).
  - intros hd b o P O. destruct (W4 hd _ P O) as (b' & o' & E & V & _ & R & _). injection E as <- <-.
    split; [ exact V | ]. intros K. exact (allptr_nblk _ _ _ _ Hp R (Sr _ K)).
Qed.
Lemma calm_quiet : forall x b z, calm G m x b z -> StepCalls.quiet G m x b z.
Proof using Type.
  intros x lb z (Gr & C). split; [ exact Gr | ]. pose proof Gr as (X & Z & EX & EZ & _).
  assert (E : exists c, cell_of x z = Some c) by (unfold cell_of; rewrite EX, EZ; eauto).
  destruct E as (c & E). exists c. split; [ exact E | ]. intros hd s y r H O Hb Fy Fr Hr. exact (C y r Hb Fy Fr Hr c hd s E H O).
Qed.
Lemma vel_btw : forall v, Binary.is_finite 24 128 v = true -> (-75 <= Binary.B2R 24 128 v <= 43)%R -> LidHold.btw (-100) 100 v = true.
Proof using Type.
  intros v Fv (A & B). destruct (fi_v (-100) ltac:(lia)) as ((F1 & _) & V1). destruct (fi_v 100 ltac:(lia)) as ((F2 & _) & V2).
  unfold LidHold.btw. apply andb_true_intro. split; apply (cmp_R Cle); try assumption; rewrite ?V1, ?V2; lra.
Qed.
Ltac lnk LO := refine (AirXc.res_link lp _ _ _ LO _); vm_compute; reflexivity.
Lemma pins : SpawnRun.s_pins G.
Proof using H12.
  pose proof (linked12_LO_mario lp H12) as Lm. pose proof (linked12_LO_surf lp H12) as Ls. pose proof (linked12_LO_math lp H12) as Lu.
  pose proof (linked12_LO_stp lp H12) as Lp. pose proof (linked12_LO_cut lp H12) as Lc.
  split; [ split; [ split | .. ] | .. ]; first [ lnk Lm | lnk Ls | lnk Lu | lnk Lp | lnk Lc ].
Qed.
Definition KC : SurfXf.reg := fun b i => b = bm /\ 136 <= i < 140
  \/ Genv.find_symbol G OLP._gTimeStopState = Some b
  \/ b = fw_bo d /\ u (fw_oo d) + 160 <= i < u (fw_oo d) + 172.
Theorem spawn_drop : forall c y t m' vr, read_cells bm m c -> budget_ok c -> fresh bm m -> calm G m (fi (-67)) (fi 2500) (fi (-16)) ->
  Pos3 bm m (fi (-67)) y (fi (-16)) -> LidHold.btw 2600 8000 y = true ->
  eval_funcall function_entry2 G m (Internal CUT.f_act_spawn_no_spin_airborne) [Vptr bm Ptrofs.zero] t m' vr -> DROP G bm m m'.
Proof using All.
  intros c y t m' vr RC HB FR C (Lx & Ly & Lz) By EV.
  pose proof (linked12_LO_mario lp H12) as Lm. pose proof (linked12_LO_surf lp H12) as Ls.
  assert (Nst : ~ is_static G bm) by exact (GeoSquish.Nbm lp bm Hbm).
  destruct (GeoSquish.pool_nb lp bm Hbm _ (ff_Spool _ _ _ _ F)) as (Nbo & Sbo).
  pose proof oo_eq as Eo.
  assert (Nts : forall b, Genv.find_symbol G OLP._gTimeStopState = Some b -> b <> bm /\ ~ is_static G b /\ b <> fw_bbs d /\ b <> fw_bo d).
  { intros b S. split; [ exact (sym_ne _ _ _ _ S Hbm eq_refl) | split; [ | split; [ exact (sym_ne _ _ _ _ S (ff_SBS _ _ _ _ F) eq_refl) | exact (sym_ne _ _ _ _ S (ff_Spool _ _ _ _ F) eq_refl) ] ] ].
    intros (id & I & S'). unfold ff_statics in I. cbn [In] in I. destruct I as [<- | [<- | [<- | []]]]; exact (sym_ne _ _ _ _ S S' eq_refl eq_refl). }
  assert (Nob : fw_bo d <> fw_bbs d) by exact (sym_ne _ _ _ _ (ff_Spool _ _ _ _ F) (ff_SBS _ _ _ _ F) eq_refl).
  assert (Nmb : bm <> fw_bbs d) by exact (sym_ne _ _ _ _ Hbm (ff_SBS _ _ _ _ F) eq_refl).
  assert (KV : forall b i, KC b i -> Mem.valid_block m b).
  { intros b i [(-> & _) | [S | (-> & _)]]; [ exact (sym_v _ _ Hbm) | exact (sym_v _ _ S) | exact (sym_v _ _ (ff_Spool _ _ _ _ F)) ]. }
  assert (KF : forall b i, KC b i -> ~ SpawnStay.Fv bm b i /\ ~ AirStay.FA G bm (fw_bbs d) (fw_bo d) (u (fw_oo d)) b i /\ ~ SpawnRun.FS bm b i).
  { intros b i K. unfold SpawnStay.Fv, AirStay.FA, SpawnRun.FS. destruct K as [(-> & R) | [S | (-> & R)]].
    - split; [ intros (_ & Q); lia | split; [ | intros (_ & Q); lia ] ].
      intros [(_ & Q) | [Q | [Q | (Q & _)]]]; [ lia | exact (Nst Q) | exact (Nmb Q) | exact (Nbo (eq_sym Q)) ].
    - destruct (Nts b S) as (N1 & N2 & N3 & N4). split; [ intros (Q & _); exact (N1 Q) | split; [ | intros (Q & _); exact (N1 Q) ] ].
      intros [(Q & _) | [Q | [Q | (Q & _)]]]; [ exact (N1 Q) | exact (N2 Q) | exact (N3 Q) | exact (N4 Q) ].
    - split; [ intros (Q & _); exact (Nbo Q) | split; [ | intros (Q & _); exact (Nbo Q) ] ].
      intros [(Q & _) | [Q | [Q | (_ & Q)]]]; [ exact (Nbo Q) | exact (Sbo Q) | exact (Nob Q) | lia ]. }
  assert (KM : forall b i, KC b i -> ~ FM b i).
  { intros b i K W. pose proof (KF b i K) as (N1 & _). destruct K as [(-> & R) | [S | (-> & R)]].
    - exact (N1 (fm_bm i W)).
    - exact (fm_sym OLP._gTimeStopState b i ltac:(vm_compute; reflexivity) S W).
    - apply fm_bo in W. lia. }
  destruct RC as (_ & _ & _ & _ & Lv & _). change OFS_VELY with 76 in Lv.
  pose proof HB as ((_ & Fv & _ & _ & _ & _ & Rv) & _).
  assert (Eoo : Ptrofs.repr (u (fw_oo d)) = fw_oo d) by apply Ptrofs.repr_unsigned.
  destruct (Genv.find_symbol G mario._gSineTable) as [bs|] eqn:Sbs; [ | pose proof (ff_S4 _ _ _ _ F); congruence ].
  assert (R : SpawnRun.S_ok G bm m y m' /\ Mem.unchanged_on KC m m').
  { refine (SpawnRun.spawn_run G (AirXc.cenv_has_link lp Ls) (TalkText.cenv_sl lp H12) (EmaDisp.cenv_ma lp H12)
      (AirXc.res_link lp _ _ _ Ls AirXc.dm_wfl) (GeoStay.numcalls_sym lp H12) bm _ pins (fw_bbs d) (fw_bo d) bs Ptrofs.zero (u (fw_oo d))
      Nst (fun E => Nmb (eq_sym E)) Nbo Sbo _ Sbs (sym_ne _ _ _ _ Sbs Hbm eq_refl) m y (c_vely c) world_w (calm_quiet _ _ _ C)
      (TabsSine.read_sine G m (lvl_w_tabs _ _ HL)) Lx Ly Lz Lv La _ (ff_LBS _ _ _ _ F) (proj1 (fresh_inputs _ _ FR))
      (sym_v _ _ (ff_Spool _ _ _ _ F)) By (vel_btw _ Fv Rv) KC KV KF _ t m' vr EV).
    - lnk Lm.
    - unfold LidHold.OW.NSLOT in Rk. lia.
    - rewrite Eoo. exact Lo.
    - intros m1 t1 m2 vr1 F1 E1. pose proof (sma_fr m1 t1 m2 vr1 _ F1 E1) as F2.
      split; [ apply (sma_hk m1 m2) | split; [ exact (proj1 F2) | split ] ].
      + eapply SurfXf.fr_impl; [ | exact F1 ]. intros b i _ K. left. exact K.
      + eapply SurfXf.fr_impl; [ | exact F2 ]. intros b i _ (K & _). exact K.
      + intros ch z. apply (SurfXf.fr_load _ _ _ _ _ _ F2 (SurfXf.fr_valid _ _ _ _ F1 (sym_v _ _ Hbm))). intros i _ (K & N). exact (N (fm_bm i K)).
      + eapply Mem.unchanged_on_implies; [ exact (proj2 F2) | ]. intros b i K _.
        split; [ exact (SurfXf.fr_valid _ _ _ _ F1 (KV b i K)) | intros (Q & _); exact (KM b i K Q) ]. }
  destruct R as ((X & Z & _ & yy & Y & CY & CL) & UU).
  split.
  - rewrite X, Lx. reflexivity.
  - rewrite Z, Lz. reflexivity.
  - exists yy. split; [ exact Y | split; [ exact CY | ] ]. intros (T & y1 & L1 & Lo1). rewrite Ly in L1. injection L1 as <-. exact (CL (conj T Lo1)).
  - eapply Mem.load_unchanged_on_1; [ exact UU | exact (sym_v _ _ Hbm) | ]. intros i Hi. left. cbn [size_chunk] in Hi. split; [ reflexivity | lia ].
  - intros b S. eapply Mem.load_unchanged_on_1; [ exact UU | exact (sym_v _ _ S) | ]. intros i _. right. left. exact S.
  - intros pool mo dd L D. rewrite Lo in L. injection L as <- <-.
    eapply Mem.load_unchanged_on_1; [ exact UU | exact (sym_v _ _ (ff_Spool _ _ _ _ F)) | ]. intros i Hi. cbn [size_chunk] in Hi. right. right. split; [ reflexivity | lia ].
Qed.
End EN.

(* ---- 4. the stage facts at Mario's update (HoldFrame, stage Sn0) ---- *)
(* gent alone gives neither the box nor "all gone": it says `entry` once some
   lid is gone.  With nod0 and H itself every lid of an unlocked level is
   gone and he is in the box; weq then puts his state at the entry too *)
Lemma stage_entry : forall v, LidHold.holdv v = true -> HF.gent v = true -> HF.nod0 v = true -> HF.weq v = true ->
  LidHold.talk v = false -> LidHold.v_unl v = true -> LidHold.v_lids v <> [] ->
  (forall l, In l (LidHold.v_lids v) -> LidHold.gone l = true) /\ LidHold.box v = true /\ LidHold.entry v = true
  /\ LidHold.v_sx v = fi (-67) /\ LidHold.v_sz v = fi (-16).
Proof.
  intros v H Ge N W T U L.
  assert (Hd : LidHold.held v = false).
  { destruct (LidHold.held v) eqn:E; [ exfalso | reflexivity ]. unfold LidHold.held in E. unfold LidHold.talk in T.
    repeat match type of E with (_ && _)%bool = true => apply andb_prop in E as (E & ?) end.
    match goal with K : (LidHold.v_st v =? 8) = true |- _ => apply Z.eqb_eq in K; rewrite K in T end.
    rewrite E in T. repeat match goal with K : LidHold.near _ _ = true |- _ => rewrite K in T; clear K end.
    rewrite orb_true_r in T. discriminate T. }
  assert (GB : forall l, In l (LidHold.v_lids v) -> LidHold.gone l = true /\ LidHold.box v = true).
  { intros l I. unfold HF.nod0 in N. rewrite U in N. cbn [negb orb] in N. rewrite forallb_forall in N. pose proof (N l I) as N1. apply negb_true_iff in N1.
    unfold LidHold.holdv in H. apply andb_prop in H as (_ & H). rewrite forallb_forall in H. pose proof (H l I) as H1.
    unfold LidHold.lid_ok in H1. rewrite U, N1 in H1. unfold LidHold.d2 in H1. rewrite Hd in H1. cbn [orb andb] in H1. rewrite orb_false_r in H1.
    apply andb_prop in H1. exact H1. }
  destruct (LidHold.v_lids v) as [ | l0 ls] eqn:EL; [ destruct (L eq_refl) | ].
  destruct (GB l0 (or_introl eq_refl)) as (G0 & Bx).
  assert (En : LidHold.entry v = true).
  { unfold HF.gent in Ge. rewrite U, Hd, EL in Ge. cbn [existsb negb andb] in Ge. rewrite G0 in Ge. exact Ge. }
  split; [ intros l I; exact (proj1 (GB l I)) | split; [ exact Bx | split; [ exact En | ] ] ].
  assert (GT : HF.gate v = true).
  { unfold HF.gate. rewrite En, U, EL. cbn [existsb]. rewrite G0, (orb_true_r (LidHold.d0 v l0)). cbn [orb andb]. apply orb_true_r. }
  unfold HF.weq in W. rewrite GT in W. cbn [implb] in W.
  apply andb_prop in W as (W1 & W2). unfold LidHold.entry in En. apply andb_prop in En as (En & E2). apply andb_prop in En as (_ & E1).
  apply (BuddyFloat.feq_eq _ (-67) ltac:(lia) ltac:(lia)) in E1. apply (BuddyFloat.feq_eq _ (-16) ltac:(lia) ltac:(lia)) in E2.
  rewrite E1 in W1. rewrite E2 in W2.
  split; [ exact (BuddyFloat.feq_eq _ (-67) ltac:(lia) ltac:(lia) W1) | exact (BuddyFloat.feq_eq _ (-16) ltac:(lia) ltac:(lia) W2) ].
Qed.

(* no wall from 2500 on: none from his height on *)
Lemma calm_at : forall ge m x y z, calm ge m x (fi 2500) z -> LidHold.btw 2600 8000 y = true -> calm ge m x y z.
Proof.
  intros ge m x y z C By. destruct (btw_v 2600 8000 y ltac:(lia) ltac:(lia) By) as (Fy & Ry & _). destruct (fi_v 2500 ltac:(lia)) as ((F & _) & V).
  apply (calm_mono _ _ _ _ _ _ C F Fy). apply (cmp_R Cle); [ exact F | exact Fy | ]. rewrite V. lra.
Qed.

(* ---- 5. the whole call ---- *)
Section ENTRY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 ge).
(* what HeightFrame.frame_FS gives frame_stage *)
Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF (call_gate bm SafeB) (reached_v2 lp).
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
Hypothesis HnsBM : ~ SafeB bm.
Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.
Hypothesis Hrc : seg_call_rows_fr lp bm MWF.
Hypothesis Hrr : slot_rows lp bm MWF.
Hypothesis Hra : seg_any_rows lp bm MWF.
(* what its rows use *)
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Hypothesis Hdma : os_dma_floor.

Lemma gl_bm : forall m0 ch d, LidHold.gl ge m0 ch level_update._gMarioStates d = Mem.load ch m0 bm d.
Proof using Hbm. intros m0 ch d. unfold LidHold.gl. rewrite Hbm. apply LidHold.CM.load_eq. Qed.
Lemma mobj_eq {p1 p2 : Prop} : forall m m', @MF.MFg p1 p2 ge bm m m' -> LidHold.gl ge m' Mint32 OLP._gMarioObject 0 = LidHold.gl ge m Mint32 OLP._gMarioObject 0.
Proof using Type.
  intros m m' F. unfold LidHold.gl. destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|] eqn:Sg; [ | reflexivity ]. rewrite !LidHold.CM.load_eq.
  exact (MF.mf_gl _ _ _ _ F OLP._gMarioObject g Mint32 0 ltac:(unfold MF.mf_ids; cbn [In app]; auto 20) Sg).
Qed.

(* the handler, through the dispatcher *)
Lemma disp_drop : forall m t m' vr c km y, fworld lp bm m -> read_cells bm m c -> budget_ok c -> fresh bm m ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)) -> 0 <= km < LidHold.OW.NSLOT ->
  LidHold.gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, HK.mslot ge m pool mo -> mo = Ptrofs.repr (km * LidHold.OW.OSZ)) ->
  calm ge m (fi (-67)) (fi 2500) (fi (-16)) -> Pos3 bm m (fi (-67)) y (fi (-16)) -> LidHold.btw 2600 8000 y = true ->
  evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t m' vr -> vr = Vint Int.zero /\ DROP ge bm m m'.
Proof using H12 Hbm Hdma.
  intros m t m' vr c km y FW RC HB FR La Rk Gm Mo C P By EV.
  destruct (EmaDisp.disp_run lp H12 bm 6450 m t m' vr (or_intror (or_intror eq_refl)) La EV) as (-> & t1 & m1 & E1 & T). split; [ reflexivity | ].
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 FW))))) as (_ & (d & F) & _).
  change (snd (EmaDisp.hand 6450)) with CUT.f_act_spawn_no_spin_airborne in E1.
  pose proof (spawn_drop lp H12 Hdma bm Hbm m d FW F La km Rk Gm Mo c y t1 m1 _ RC HB FR C P By E1) as D.
  destruct T as [-> | (w & S)]; [ exact D | ]. apply (drop_stay _ _ _ m1 _ D).
  refine (EmaDisp.store8 lp bm Hbm m1 m' w (fw_bo d) (fw_oo d) (ff_Spool _ _ _ _ F) _ S). rewrite (dr_mo _ _ _ _ D). exact (ff_Lo _ _ _ _ F).
Qed.

(* the call as DROP *)
Theorem entry_drop : forall c m m' km v, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  LidHold.hold ge m -> more ge m -> LidHold.rd_view ge m = Some v -> LidHold.talk v = false -> LidHold.v_unl v = true -> LidHold.v_lids v <> [] ->
  HF.gent v = true -> HF.nod0 v = true -> HF.weq v = true -> SavePin.low_y SavePin.Y_ENT ge m -> BuddyGeo.etop ge m ->
  0 <= km < LidHold.OW.NSLOT ->
  LidHold.gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, HK.mslot ge m pool mo -> mo = Ptrofs.repr (km * LidHold.OW.OSZ)) -> MF.MFw ge bm m m' ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr ->
  FS lp bm MWF (MF.Frame_start c m) m' /\ DROP ge bm m m' /\ LOm ge bm m.
Proof using All.
  intros c m m' km v Hb HF0 Hsl Ho M R T Un NL Gt N0 Wq Low Et Rk Gm Mo F vargs t vr Hev.
  pose proof (HK.hold_v ge m v Ho R) as Hv.
  destruct (stage_entry v Hv Gt N0 Wq T Un NL) as (Gn & Bx & En & Esx & Esz).
  destruct (EmaTalk.view_cells _ _ _ R) as [Ca _ Cx Cz (b & o & Co & Cox & Coz) Ct _]. rewrite (gl_bm m) in Ca, Cx, Cz.
  apply EmaTalk.zu_v in Ca. apply EmaTalk.fs_v in Cx, Cz. rewrite Esx in Cx. rewrite Esz in Cz.
  assert (Ea : LidHold.v_act v = 6450) by (unfold LidHold.entry in En; apply andb_prop in En as (En & _); apply andb_prop in En as (En & _); exact (proj1 (Z.eqb_eq _ _) En)).
  rewrite Ea in Ca.
  destruct M as (v0 & p0 & l0 & b0 & R0 & _ & _ & _ & _ & WO & HY & _). rewrite R in R0. injection R0 as <-.
  destruct (HY (or_intror (conj Un (conj NL En)))) as (b1 & y1 & Sb & Ly1 & By). rewrite Hbm in Sb. injection Sb as <-.
  change M_PY with 64 in Ly1. rename y1 into y, Ly1 into Ly.
  assert (Hy : SavePin.hgt ge m = Some (Vsingle y)) by (unfold SavePin.hgt; rewrite gl_bm; exact Ly).
  assert (By' : LidHold.btw 2600 8000 y = true)
    by (apply (SavePin.low_over SavePin.Y_ENT ge m v y Low R En Un NL Hy); unfold LidHold.btw in By; apply andb_prop in By as (_ & By); exact By).
  assert (LM : LOm ge bm m).
  { split; [ exact Et | ]. destruct (SavePin.low_weak ge m Low v R) as (y1 & Y1 & L1); [ unfold SavePin.low_at; rewrite En, Un; destruct (LidHold.v_lids v); [ destruct (NL eq_refl) | reflexivity ] | ].
    rewrite Hy in Y1. injection Y1 as <-. exists y. exact (conj Ly L1). }
  assert (P : Pos3 bm m (fi (-67)) y (fi (-16))) by exact (conj Cx (conj Ly Cz)).
  assert (C : calm ge m (fi (-67)) (fi 2500) (fi (-16))) by exact (entry_calm ge m v (fi (-67)) (fi (-16)) WO Un NL En ltac:(vm_compute; reflexivity)).
  assert (QQ : FS lp bm MWF (MF.Frame_start c m) m' /\ DROP ge bm m m').
  { refine (ema_chain lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl
              c m 6450 _ y _ (DROP ge bm m) Hb HF0 Hsl Ca (or_intror (or_intror eq_refl)) P By (calm_at _ _ _ _ _ C By') (drop_stay ge bm m) _ vargs t m' vr Hev).
    intros m1 t1 m2 vr1 c1 Ok FW Rc Bc Fr Y Kf Ev.
    assert (K : forall z ch, In (z, ch) bm_cells -> Mem.load ch m1 bm z = Mem.load ch m bm z) by exact (sy_bm _ _ _ _ Y).
    assert (Mb : forall pool mo, HK.mslot ge m1 pool mo -> HK.mslot ge m pool mo).
    { intros pool mo (Sp & g & Sg & L). split; [ exact Sp | ]. exists g. split; [ exact Sg | ].
      pose proof (MF.mf_gl _ _ _ _ Kf OLP._gMarioObject g Mint32 0 ltac:(unfold MF.mf_ids; cbn [In app]; auto 20) Sg) as E. unfold MF.same in E. congruence. }
    destruct (disp_drop m1 t1 m2 vr1 c1 km y FW Rc Bc Fr
                ltac:(rewrite (K 12 Mint32) by (unfold bm_cells; cbn [In]; auto 12); exact Ca) Rk
                ltac:(rewrite (mobj_eq _ _ Kf), Gm; symmetry; exact (MF.mf_mo _ _ _ _ Kf))
                (fun pool mo Ms => Mo pool mo (Mb pool mo Ms)) (calm_mf _ _ _ _ _ _ _ Kf C)
                ltac:(destruct P as (P1 & P2 & P3); unfold Pos3; rewrite !K by (unfold bm_cells; cbn [In]; auto 12); auto) By' Ev) as (Z & D).
    assert (LQ : LOm ge bm m -> LOm ge bm m1).
    { intros (E1 & y2 & L2 & Lo2). split; [ exact (etop_mf _ _ _ _ Kf E1) | ]. exists y2. split; [ rewrite (K 64 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12); exact L2 | exact Lo2 ]. }
    exact (conj Z (stay_drop _ _ _ _ _ LQ Y D)). }
  destruct QQ as (Q1 & Q2). exact (conj Q1 (conj Q2 LM)).
Qed.

Theorem entry_closed : forall c m m' km v a st sx sz ox oz tm, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  LidHold.hold ge m -> more ge m -> LidHold.rd_view ge m = Some v -> LidHold.talk v = false -> LidHold.v_unl v = true -> LidHold.v_lids v <> [] ->
  (* the stage facts at Mario's update *)
  HF.gent v = true -> HF.nod0 v = true -> HF.weq v = true -> SavePin.low_y SavePin.Y_ENT ge m -> BuddyGeo.etop ge m ->
  0 <= km < LidHold.OW.NSLOT ->
  LidHold.gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, HK.mslot ge m pool mo -> mo = Ptrofs.repr (km * LidHold.OW.OSZ)) -> MF.MFw ge bm m m' ->
  HK.his ge m' a st sx sz ox oz tm -> HoldKeep.bud_free ge m -> EmaQuiet.text_bud ge m ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr -> MarioEma.run_entry ge m' v a st sx sz ox oz tm.
Proof using All.
  intros c m m' km v a st sx sz ox oz tm Hb HF0 Hsl Ho M R T Un NL Gt N0 Wq Low Et Rk Gm Mo F S BF TB vargs t vr Hev.
  pose proof (HK.hold_v ge m v Ho R) as Hv.
  destruct (stage_entry v Hv Gt N0 Wq T Un NL) as (Gn & Bx & En & Esx & Esz).
  destruct (EmaTalk.view_cells _ _ _ R) as [_ _ _ _ (b & o & Co & Cox & Coz) Ct _].
  assert (Ea : LidHold.v_act v = 6450) by (unfold LidHold.entry in En; apply andb_prop in En as (En & _); apply andb_prop in En as (En & _); exact (proj1 (Z.eqb_eq _ _) En)).
  destruct (entry_drop c m m' km v Hb HF0 Hsl Ho M R T Un NL Gt N0 Wq Low Et Rk Gm Mo F vargs t vr Hev) as (HF1 & D & LM).
  assert (ND : ~ is_dlg a).
  { intros Da. pose proof (EmaQuiet.quiet_start ge bm m m' km v Hbm R (proj2 Hsl) Rk Gm Mo F
      (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 HF1))))))) a st sx sz ox oz tm S BF TB Da) as E. rewrite Ea in E. destruct Da as [X | X]; rewrite X in E; discriminate E. }
  destruct S as [Sa _ _ _ (b' & o' & So & Sox & Soz) St].
  rewrite (mobj_eq _ _ F), Co in So. injection So as <- <-. rewrite Co in Gm. symmetry in Gm. change MARIOOBJ_OFF with 136 in Gm.
  rewrite LidHold.CM.load_eq in Cox, Coz, Sox, Soz. change O_POSX with 160 in *. change O_POSZ with 168 in *.
  rewrite (dr_ob _ _ _ _ D b o 160 Gm (or_introl eq_refl)), Cox in Sox. rewrite (dr_ob _ _ _ _ D b o 168 Gm (or_intror eq_refl)), Coz in Soz.
  injection Sox as <-. injection Soz as <-.
  assert (Etm : LidHold.gl ge m' Mint32 OLP._gTimeStopState 0 = LidHold.gl ge m Mint32 OLP._gTimeStopState 0).
  { unfold LidHold.gl. destruct (Genv.find_symbol ge OLP._gTimeStopState) as [g|] eqn:Sg; [ | reflexivity ]. rewrite !LidHold.CM.load_eq. exact (dr_tm _ _ _ _ D g Sg). }
  rewrite Etm, Ct in St. injection St as <-.
  split; try reflexivity; try assumption.
  - intros _. exact Ea.
  - intros _. destruct (dr_y _ _ _ _ D) as (y2 & Ly2 & Lo2 & _). exists bm, y2. split; [ exact Hbm | split; [ exact Ly2 | ] ].
    unfold LidHold.btw. rewrite Lo2. cbn [andb].
    destruct (FS_rd lp bm MWF (MF.Frame_start c m) Hb m' HF1) as (_ & _ & _ & c2 & (_ & _ & _ & Py & _) & ((Fy & _) & Bd & _)).
    change OFS_POSY with 64 in Py. rewrite Ly2 in Py. injection Py as ->.
    pose proof (credit_nonneg (c_action c2) (state_of c2) (timer_of c2) (Binary.B2R 24 128 (c_vely c2))) as Cn. unfold credit_of, PHI_K, PHI_A in Bd.
    destruct (fi_v 8000 ltac:(lia)) as ((F2 & _) & V2). apply (cmp_R Cle); [ exact Fy | exact F2 | ]. rewrite V2. lra.
Qed.

(* the lids and the unlock flag, through HK0 alone *)
Lemma view_ul : forall m v pool la, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la ->
  LidHold.rd_view ge m = Some v -> LidHold.rd_unl ge m = Some (LidHold.v_unl v)
  /\ exists lk, LidHold.ring_runs ge m pool la 9 LidHold.OW.LIDS = Some lk /\ LidHold.OW.all_some (map (LidHold.rd_lid m pool) lk) = Some (LidHold.v_lids v).
Proof using Type.
  intros m v pool la Sp Sl H. unfold LidHold.rd_view in H. rewrite Sp, Sl in H. destruct (LidHold.rd_unl ge m) as [un|]; [ | discriminate H ].
  repeat match type of H with
    | match LidHold.ring_runs _ _ _ _ _ _ with _ => _ end = _ => fail 1
    | match ?X with _ => _ end = Some _ => destruct X; try discriminate H end.
  destruct (LidHold.ring_runs ge m pool la 9 LidHold.OW.LIDS) as [lk|]; [ | discriminate H ].
  destruct (LidHold.ring_runs ge m pool la 4 LidHold.BUDS) as [bk|]; [ | discriminate H ].
  destruct (LidHold.OW.all_some (map (LidHold.rd_lid m pool) lk)) as [ls|] eqn:E; [ | discriminate H ].
  destruct (LidHold.OW.all_some _) in H; [ | discriminate H ]. injection H as <-. split; [ reflexivity | ]. exists lk. exact (conj eq_refl E).
Qed.
Lemma ul_same : forall m m' v w, HK.HK0 ge m m' -> HK.apart ge m -> LidHold.rd_view ge m = Some v -> LidHold.rd_view ge m' = Some w ->
  LidHold.v_unl w = LidHold.v_unl v /\ LidHold.v_lids w = LidHold.v_lids v.
Proof using Type.
  intros m m' v w K A R R'. pose proof A as (pool & la & km & M & Rk & Sl & Out). pose proof (proj1 M) as Sp.
  destruct (view_ul m v pool la Sp Sl R) as (U1 & lk & R9 & L9). destruct (view_ul m' w pool la Sp Sl R') as (U2 & lk' & R9' & L9').
  split; [ rewrite (HK.unl_eq ge m m' K) in U2; congruence | ].
  assert (Q9 := R9). unfold LidHold.ring_runs in Q9. destruct (LidHold.OW.ring_i m pool la 9) as [r9|] eqn:E9; [ | discriminate Q9 ]. injection Q9 as <-.
  pose proof (Out 9%nat r9 (or_intror eq_refl) E9) as N9.
  erewrite HK.ring_runs_eq in R9' by eassumption. rewrite R9 in R9'. injection R9' as <-.
  assert (E : map (LidHold.rd_lid m' pool) (filter (fun k => LidHold.OW.runs ge pool m k LidHold.OW.LIDS) r9) = map (LidHold.rd_lid m pool) (filter (fun k => LidHold.OW.runs ge pool m k LidHold.OW.LIDS) r9)).
  { apply map_ext_in. intros k I. apply filter_In in I as (I & _). eapply HK.lid_eq; try eassumption.
    - exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ E9) k I)).
    - intros ->. exact (N9 I). }
  rewrite E, L9 in L9'. congruence.
Qed.

(* his height after the call.  Talking (EmaTalk.talk_closed) he is not in 6450 *)
Theorem low_step : forall c m m' km v a st sx sz ox oz tm, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  LidHold.hold ge m -> more ge m -> LidHold.rd_view ge m = Some v -> HK.apart ge m ->
  HF.gent v = true -> HF.nod0 v = true -> HF.weq v = true -> SavePin.low_y SavePin.Y_ENT ge m -> BuddyGeo.etop ge m ->
  0 <= km < LidHold.OW.NSLOT ->
  LidHold.gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, HK.mslot ge m pool mo -> mo = Ptrofs.repr (km * LidHold.OW.OSZ)) -> MF.MFw ge bm m m' ->
  HK.his ge m' a st sx sz ox oz tm -> (LidHold.talk v = true -> MarioEma.run_talk ge m m' v a st sx sz ox oz tm) ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr -> SavePin.low_y SavePin.Y_FL ge m'.
Proof using All.
  intros c m m' km v a st sx sz ox oz tm Hb HF0 Hsl Ho M R Ap Gt N0 Wq Low Et Rk Gm Mo F S TK vargs t vr Hev w Rw Aw.
  pose proof (HK.mf_hk0 ge bm m m' km F (proj2 Hsl) Rk Gm Mo) as K. destruct (ul_same m m' v w K Ap R Rw) as (Eu & El).
  unfold SavePin.low_at in Aw. apply andb_prop in Aw as (Aw & NE). apply andb_prop in Aw as (En & Un). rewrite Eu in Un. rewrite El in NE.
  assert (NL : LidHold.v_lids v <> []) by (intros X; rewrite X in NE; discriminate NE).
  destruct (LidHold.talk v) eqn:T.
  - exfalso. pose proof (MarioEma.rt_act _ _ _ _ _ _ _ _ _ _ _ (TK eq_refl)) as Ra. destruct S as [Sa _ _ _ _ _].
    destruct (EmaTalk.view_cells _ _ _ Rw) as [Ca _ _ _ _ _ _]. rewrite Sa in Ca. injection Ca as Ca.
    unfold LidHold.entry in En. apply andb_prop in En as (En & _). apply andb_prop in En as (En & _). apply Z.eqb_eq in En.
    unfold LidHold.talk in T. rewrite <- Ra, Ca, En in T. discriminate T.
  - destruct (entry_drop c m m' km v Hb HF0 Hsl Ho M R T Un NL Gt N0 Wq Low Et Rk Gm Mo F vargs t vr Hev) as (_ & D & LM).
    destruct (dr_y _ _ _ _ D) as (y & Ly & _ & Lo). exists y. split; [ unfold SavePin.hgt; rewrite gl_bm; exact Ly | exact (Lo LM) ].
Qed.
End ENTRY.
