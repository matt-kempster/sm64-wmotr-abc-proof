(* ======================================================================= *)
(* EmaCalls.v -- one real execute_mario_action, call by call, for a Mario    *)
(* who must stay put: he waits for a dialog (4874), reads one (536875782),   *)
(* or drops in at the entry point (6450).  THE TABLE (read off the generated *)
(* body), then what is proved.  Not used by a capstone yet.                  *)
(*                                                                          *)
(* All three actions are intangible (bit 0x1000) and of the cutscene group   *)
(* (& 0x1C0 = 0x100).  STAY keeps, exactly: his action, actionState, pos,    *)
(* vel y, his object's x y z, gTimeStopState, sObjectCutscene, and the       *)
(* oInteractStatus of every other pool slot.  Who can write one of these:    *)
(*   gfx flags store                  none        EmaBits.stay_flags         *)
(*   mario_reset_bodystate            none                   stay_reset      *)
(*   update_mario_inputs              pos: two wall tests (50 and 24), the   *)
(*                                    gfx copy if no floor.  stay_umi: only  *)
(*                                    its geometry call can; GeoStay         *)
(*                                    (stay_umi2): it does not               *)
(*   mario_handle_special_floors      nothing runs: cutscene group  sf_mem   *)
(*                                    any action: sf_stay                   *)
(*   mario_process_interactions       no handler runs: intangible.  What is  *)
(*                                    left: check_kick_or_punch_wall (vel x, *)
(*                                    z; the action only from ACT_PUNCHING). *)
(*                                    MpiStay.mpi_stay                       *)
(*   mario_execute_cutscene_action    the handler: MarioTalk.wait_run,       *)
(*                                    read_run (EmaHand.wait_stay,           *)
(*                                    read_stay); SpawnRun.spawn_run         *)
(*                                    (EmaEntry.DROP); EmaDisp around them.  *)
(*                                    The whole chain: EmaChain.ema_chain    *)
(*   sink_mario_in_quicksand          none                   stay_sink       *)
(*   squish_mario_model               none                   stay_squish     *)
(*   set_submerged_cam_preset_...     memory unchanged       stay_ssc        *)
(*   update_mario_health              none                   stay_health     *)
(*   update_mario_info_for_cam        none                   stay_cam        *)
(*   mario_update_hitbox_and_cap_...  none                   stay_hitbox     *)
(*   the two wind blocks              dead: EmaBits.stay_guard               *)
(*   play_infinite_stairs_music       unchanged: EmaBits.stay_pism           *)
(*   his own oInteractStatus := 0     none        EmaBits.stay_status        *)
(* MF alone does not say this: it leaves Mario's own cells, gTimeStopState,  *)
(* sObjectCutscene and touched slots' status open.                          *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario math_util camera mario_actions_moving object_list_processor level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AirSplit AutoSplit ProRows BodyFrame.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep LsContract CapAudio HitboxFrame HoleX AudioInv MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import NaSplit.
From SM64.Proofs.WMotRRequiresA Require UmiFoot UmiSplit UmiRow GeoCalls SfRow RenderAnim.
From SM64.Proofs Require Import MarioModel.AudioBodies MarioModel.LinkedTwelve.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

(* ---- 1. what stays ---- *)
Definition bm_cells : list (Z * memory_chunk) :=
  [(12, Mint32); (24, Mint16unsigned); (60, Mfloat32); (64, Mfloat32); (68, Mfloat32); (76, Mfloat32); (136, Mint32)].
Definition stay_ids : list ident := [object_list_processor._gTimeStopState; camera._sObjectCutscene].
Section ST.
Variables (ge : genv) (bm : block).
Record STAY (m m' : mem) : Prop := {
  sy_bm : forall z ch, In (z, ch) bm_cells -> Mem.load ch m' bm z = Mem.load ch m bm z;
  sy_gl : forall id b ch z, In id stay_ids -> Genv.find_symbol ge id = Some b -> Mem.load ch m' b z = Mem.load ch m b z;
  sy_obj : forall pool mo d, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> d = 160 \/ d = 164 \/ d = 168 ->
    Mem.load Mfloat32 m' pool (u mo + d) = Mem.load Mfloat32 m pool (u mo + d);
  sy_ist : forall pool mo k, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> 0 <= k < 240 -> MarioFoot.apart_mo mo k ->
    Mem.load Mint32 m' pool (k * 608 + 308) = Mem.load Mint32 m pool (k * 608 + 308) }.
Lemma STAY_refl : forall m, STAY m m.
Proof. intros m. split; intros; reflexivity. Qed.
Lemma STAY_trans : forall m1 m2 m3, STAY m1 m2 -> STAY m2 m3 -> STAY m1 m3.
Proof.
  intros m1 m2 m3 A B.
  assert (MO : forall v, Mem.load Mint32 m1 bm 136 = Some v -> Mem.load Mint32 m2 bm 136 = Some v)
    by (intros v L; rewrite (sy_bm _ _ A 136 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)); exact L).
  split.
  - intros z ch I. exact (eq_trans (sy_bm _ _ B z ch I) (sy_bm _ _ A z ch I)).
  - intros id b ch z I S. exact (eq_trans (sy_gl _ _ B id b ch z I S) (sy_gl _ _ A id b ch z I S)).
  - intros pool mo d L D. exact (eq_trans (sy_obj _ _ B pool mo d (MO _ L) D) (sy_obj _ _ A pool mo d L D)).
  - intros pool mo k L R N. exact (eq_trans (sy_ist _ _ B pool mo k (MO _ L) R N) (sy_ist _ _ A pool mo k L R N)).
Qed.
(* a footprint that misses the cells; his object is (bo, oo) *)
Lemma stay_mk : forall m m' bo oo, Mem.load Mint32 m bm 136 = Some (Vptr bo oo) ->
  (forall ch z, 8 <= z -> z + size_chunk ch <= 174 -> Mem.load ch m' bm z = Mem.load ch m bm z) ->
  (forall id b ch z, In id stay_ids -> Genv.find_symbol ge id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall ch z, u oo + 56 <= z /\ z + size_chunk ch <= u oo + 500 \/ z + size_chunk ch <= u oo \/ u oo + 608 <= z ->
     Mem.load ch m' bo z = Mem.load ch m bo z) -> STAY m m'.
Proof.
  intros m m' bo oo L A B C. split.
  - intros z ch I. unfold bm_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; apply A; cbn [size_chunk]; lia | ]). destruct I.
  - exact B.
  - intros pool mo d L' D. rewrite L in L'. injection L' as <- <-. apply C. cbn [size_chunk]. lia.
  - intros pool mo k L' R N. rewrite L in L'. injection L' as <- <-. apply C. unfold MarioFoot.apart_mo in N. cbn [size_chunk]. lia.
Qed.
End ST.

(* ---- 2. the calls that write none of it ---- *)
Section NA2.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Variable MWF : mem -> Prop.
  Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
  Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
  Notation ge := (lp_ge lp).
  Local Notation marg_of_gms := (NaSplit.marg_of_gms lp bm MWF Hgms).
  Local Notation fld_store := (NaSplit.fld_store lp H12 bm).
  Local Notation fld_step := (NaSplit.fld_step lp H12 bm).
  Local Notation tp_step := (NaSplit.tp_step lp bm).
  Local Notation tp_set := (NaSplit.tp_set lp H12 bm).
  Local Notation v3_step := (NaSplit.v3_step lp H12 bm).
  Local Notation sc_step := (NaSplit.sc_step lp H12).
  Local Notation sc_callstep := (NaSplit.sc_callstep lp H12).
  Local Notation sq_set := (NaSplit.sq_set lp H12 bm).
  Local Notation qs_set := (NaSplit.qs_set lp H12 bm).
  Local Notation qs_store := (NaSplit.qs_store lp H12).
  Ltac ffw_open Hw :=
    let Hf := fresh "Hf" in let Haw := fresh "Haw" in
    pose proof Hw as (_ & _ & _ & _ & Hf & _ & Haw & _);
    pose proof Hf as (Hgn & EX & _);
    ffw_unpack EX;
    pose proof Haw as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & _);
    pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & Hbm0).
  (* one call f(gMarioState), as FrameSplit.seg_okR takes it *)
  Definition stays (f : function) : Prop := forall v m t m' vr c, mem_ok_lp bm MWF m -> fworld lp bm m -> gms_val lp v m ->
    read_cells bm m c -> budget_ok c -> eval_funcall function_entry2 ge m (Internal f) [v] t m' vr -> STAY ge bm m m'.
  (* a named global is not a stay_ids one *)
  Ltac sid := let E := fresh in intros ->;
    match goal with I : In ?id stay_ids, S : Genv.find_symbol _ ?id = Some ?b |- _ =>
      unfold stay_ids in I; cbn [In] in I;
      match goal with S2 : Genv.find_symbol _ ?id2 = Some b |- _ => lazymatch id2 with id => fail | _ =>
        pose proof (Genv.genv_vars_inj _ _ _ S S2) as E; destruct I as [I | [I | []]]; rewrite E in I; vm_compute in I; discriminate I end end end.
  (* Mario's object is in the pool: its block is no other named global's *)
  Ltac pne := let E := fresh in let X := fresh in intros X;
    match goal with S1 : Genv.find_symbol _ object_list_processor._gObjectPool = Some ?b, S2 : Genv.find_symbol _ ?id2 = Some ?b2 |- _ =>
      lazymatch type of X with b = b2 => idtac | b2 = b => symmetry in X end;
      rewrite <- X in S2; pose proof (Genv.genv_vars_inj _ _ _ S1 S2) as E; vm_compute in E; discriminate E end.

  Lemma stay_ssc : stays mario.f_set_submerged_cam_preset_and_spawn_bubbles.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    rewrite (NaSplit.ssc_mem lp H12 bm v m t m' vr (marg_of_gms v m Hok Hgv) (proj1 Hw) Hev). apply STAY_refl.
  Qed.

  Lemma stay_reset : stays mario.f_mario_reset_bodystate.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    assert (NB1 : bm <> bbs) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SBS eq_refl).
    assert (NB2 : bm <> bpc) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SP eq_refl).
    assert (HQ : Q2 (PH bm bbs bpc) m m').
    { refine (lw_body_frame ge (Q2 (PH bm bbs bpc) m) mario.f_mario_reset_bodystate
                (fun le => le ! mario._m = Some v /\ tp_ok bbs bpc le)
                tp_set_ok bs_store_ok no_call eq_refl reset_chk
                _ _ _ m [v] t m' vr Hev _ (Q2_refl _ m)).
      - intros id a le m1 v1 Hs Hp HQ1 Ea.
        exact (tp_set v bbs bpc m id a le m1 v1 Hs Hp HQ1 Hmarg LBS LPC NB1 NB2 Ea).
      - intros lv rhs le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
        apply (Q2_trans _ _ _ _ HQ1).
        apply orb_true_iff in Hs as [Hs | Hs].
        + exact (fld_step v lv rhs le m1 t1 le1 m2 out bbs bpc Hs Hp Hmarg Hx).
        + exact (tp_step bbs bpc lv rhs le m1 t1 le1 m2 out Hs Ht Hx).
      - intros optid a al le m1 t1 le1 m2 out Hs. exact (False_ind _ (diff_false_true Hs)).
      - intros le1 Hb1. exact (tp_init v mario.f_mario_reset_bodystate bbs bpc le1 eq_refl Hb1). }
    apply (stay_mk ge bm m m' bo oo ltac:(exact Lo)).
    - intros ch z Z1 Z2. apply (Q2_load _ _ _ HQ). cbn [size_chunk]. intros j Hj. unfold PH. split; [ assumption | split; [ assumption | ] ]. lia.
    - intros id b ch z I S. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ sid | split; [ sid | ] ].
      intros (E & _). revert E. sid.
    - intros ch z Z1. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ pne | split; [ pne | ] ]. intros (E & _). exact (D1 E).
  Qed.

  Lemma stay_cam : stays mario.f_update_mario_info_for_cam.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    assert (NB1 : bm <> bbs) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SBS eq_refl).
    assert (NB2 : bm <> bpc) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SP eq_refl).
    assert (Vbs : Plt bbs (Mem.nextblock m))
      by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ SBS) Hgn).
    assert (Vpc : Plt bpc (Mem.nextblock m))
      by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ SP) Hgn).
    assert (HQ : Q2 (PH bm bbs bpc) m m').
    { refine (lw_body_frame ge (Q2 (PH bm bbs bpc) m) mario.f_update_mario_info_for_cam
                (fun le => le ! mario._m = Some v /\ tp_ok bbs bpc le)
                tp_set_ok bs_store_ok v3_call eq_refl cam_chk
                _ _ _ m [v] t m' vr Hev _ (Q2_refl _ m)).
      - intros id a le m1 v1 Hs Hp HQ1 Ea.
        exact (tp_set v bbs bpc m id a le m1 v1 Hs Hp HQ1 Hmarg LBS LPC NB1 NB2 Ea).
      - intros lv rhs le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
        apply (Q2_trans _ _ _ _ HQ1).
        apply orb_true_iff in Hs as [Hs | Hs].
        + exact (fld_step v lv rhs le m1 t1 le1 m2 out bbs bpc Hs Hp Hmarg Hx).
        + exact (tp_step bbs bpc lv rhs le m1 t1 le1 m2 out Hs Ht Hx).
      - intros optid a al le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
        assert (Nle : Ple (Mem.nextblock m) (Mem.nextblock m1)) by exact (proj1 (proj2 HQ1)).
        destruct (v3_step bbs bpc optid a al le m1 t1 le1 m2 out Hs Ht
                    (Plt_Ple_trans _ _ _ Vbs Nle) (Plt_Ple_trans _ _ _ Vpc Nle) Hx) as (HQ2 & ->).
        split; [exact (Q2_trans _ _ _ _ HQ1 HQ2) | exact (conj Hp Ht)].
      - intros le1 Hb1. exact (tp_init v mario.f_update_mario_info_for_cam bbs bpc le1 eq_refl Hb1). }
    apply (stay_mk ge bm m m' bo oo ltac:(exact Lo)).
    - intros ch z Z1 Z2. apply (Q2_load _ _ _ HQ). cbn [size_chunk]. intros j Hj. unfold PH. split; [ assumption | split; [ assumption | ] ]. lia.
    - intros id b ch z I S. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ sid | split; [ sid | ] ].
      intros (E & _). revert E. sid.
    - intros ch z Z1. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ pne | split; [ pne | ] ]. intros (E & _). exact (D1 E).
  Qed.

  Lemma stay_health : stays mario.f_update_mario_health.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    assert (HQ : Qrel bm bsr bsrc m m').
    { refine (lw_body_frame ge (Qrel bm bsr bsrc m) mario.f_update_mario_health
                (fun le => le ! mario._m = Some v)
                (fun id _ => negb (Pos.eqb id mario._m)) (fld_store_ok mario._m) pffs_call_ok eq_refl hl_chk
                _ _ _ m [v] t m' vr Hev _ _).
      - intros id a le m1 v1 Hs Hp _ _. cbv beta in *.
        rewrite PTree.gso; [exact Hp |]. intros E. rewrite E, Pos.eqb_refl in Hs. discriminate Hs.
      - intros lv rhs le m1 t1 le1 m2 out Hs Hp Hx HQ1.
        exact (fld_store v lv rhs le m m1 t1 le1 m2 out bsr bsrc Hs Hp Hmarg Hx HQ1).
      - intros optid a al le m1 t1 le1 m2 out Hs Hp Hx HQ1.
        exact (pffs_call lp H12 bm v optid a al le m m1 t1 le1 m2 out bsr bsrc SR SRC Hs Hp Hx HQ1).
      - intros le1 Hb1. change (fn_params mario.f_update_mario_health) with [(mario._m, tyMSp)] in Hb1.
        cbn [bind_parameter_temps] in Hb1. injection Hb1 as <-. apply PTree.gss.
      - split; [apply Mem.unchanged_on_refl | split; [reflexivity | tauto]]. }
    pose proof HQ as (U & N & _).
    assert (KL : forall ch b z, Plt b (Mem.nextblock m) -> (forall j, z <= j < z + size_chunk ch -> PH bm bsr bsrc b j) ->
      Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z V K; eapply Mem.load_unchanged_on_1; [ exact U | exact V | exact K ]).
    assert (VG : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m))
      by (intros id b S; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hgn)).
    apply (stay_mk ge bm m m' bo oo ltac:(exact Lo)).
    - intros ch z Z1 Z2. apply KL; [ exact (VG _ _ Hbm0) | ]. intros j Hj. split; [ | split ].
      + exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SR eq_refl).
      + exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SRC eq_refl).
      + lia.
    - intros id b ch z I S. apply KL; [ exact (VG _ _ S) | ]. intros j Hj. split; [ sid | split; [ sid | ] ].
      intros (E & _). revert E. sid.
    - intros ch z Z1. apply KL; [ exact (VG _ _ Spool) | ]. intros j Hj. split; [ pne | split; [ pne | ] ]. intros (E & _). exact (D1 E).
  Qed.

  Lemma stay_squish : stays mario.f_squish_mario_model.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    assert (NB1 : bm <> bbs) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SBS eq_refl).
    assert (NB2 : bm <> bpc) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SP eq_refl).
    assert (NBO : bm <> bo) by exact (not_eq_sym D1).
    assert (LO : Mem.load Mint32 m bm 136 = Some (Vptr bo oo)) by exact Lo.
    assert (Hb56 : Ptrofs.unsigned oo + 56 <= Ptrofs.modulus) by (unfold SZ_OBJECT in Soo; lia).
    assert (Vbo : Plt bo (Mem.nextblock m)).
    { destruct Hc as (_ & _ & _ & _ & _ & _ & bo' & oo' & H7 & H8).
      assert (H7' : Mem.load Mint32 m bm 136 = Some (Vptr bo' oo')) by exact H7.
      rewrite LO in H7'. injection H7' as <- <-.
      exact (Mem.valid_access_valid_block _ _ _ _
               (Mem.valid_access_implies _ _ _ _ _ _ (Mem.load_valid_access _ _ _ _ _ H8) (perm_any_N _))). }
    set (K := fun b z => PH bm bbs bpc b z /\ PHo bo oo b z).
    assert (HQ : Q2 K m m').
    { refine (lw_body_frame ge (Q2 K m) mario.f_squish_mario_model
                (fun le => le ! mario._m = Some v /\ ot_ok bo oo le)
                sq_set_ok sq_store_ok sc_call eq_refl sq_chk
                _ _ _ m [v] t m' vr Hev _ (Q2_refl _ m)).
      - intros id a le m1 v1 Hs Hp HQ1 Ea.
        refine (sq_set K v bo oo m id a le m1 v1 Hs Hp HQ1 _ Hmarg LO Ea).
        intros z Hz. split.
        + split; [exact NB1 | split; [exact NB2 |]]. intros (_ & H). lia.
        + intros (E & _). exact (NBO E).
      - intros lv rhs le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
        apply (Q2_trans _ _ _ _ HQ1).
        apply orb_true_iff in Hs as [Hs | Hs].
        + apply (Q2_mono (PH bm bbs bpc)); [intros b z (KA & _); exact KA |].
          exact (fld_step v lv rhs le m1 t1 le1 m2 out bbs bpc Hs Hp Hmarg Hx).
        + apply (Q2_mono (PHo bo oo)); [intros b z (_ & KB); exact KB |].
          exact (sc_step bo oo lv rhs le m1 t1 le1 m2 out Hs Ht Hb56 Hx).
      - intros optid a al le m1 t1 le1 m2 out Hs (Hp & Ht) Hx HQ1.
        assert (Nle : Ple (Mem.nextblock m) (Mem.nextblock m1)) by exact (proj1 (proj2 HQ1)).
        destruct (sc_callstep bo oo optid a al le m1 t1 le1 m2 out Hs Ht Hb56
                    (Plt_Ple_trans _ _ _ Vbo Nle) Hx) as (HQ2 & ->).
        split; [| exact (conj Hp Ht)].
        apply (Q2_trans _ _ _ _ HQ1).
        apply (Q2_mono (PHo bo oo)); [intros b z (_ & KB); exact KB | exact HQ2].
      - intros le1 Hb1. exact (ot_init v mario.f_squish_mario_model bo oo le1 eq_refl Hb1). }
    apply (stay_mk ge bm m m' bo oo LO).
    - intros ch z Z1 Z2. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ | intros (E & _); exact (NBO E) ].
      split; [ assumption | split; [ assumption | ] ]. lia.
    - intros id b ch z I S. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ split; [ sid | split; [ sid | ] ] | ];
        intros (E & _); revert E; sid.
    - intros ch z Z1. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ split; [ pne | split; [ pne | ] ] | ]; intros (E & J); [ exact (D1 E) | lia ].
  Qed.

  Lemma stay_sink : stays mario.f_sink_mario_in_quicksand.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    pose proof Hw as (_ & (_ & _ & _ & _ & _ & LQ & _) & _).
    assert (NBO : bm <> bo) by exact (not_eq_sym D1).
    assert (NFA : bm <> bfa) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SFA eq_refl).
    assert (OFA : bo <> bfa)
      by (destruct (D4 bfa ltac:(left; cbn; auto 20)) as (Of & _); exact (not_eq_sym Of)).
    assert (LO : Mem.load Mint32 m bm 136 = Some (Vptr bo oo)) by exact Lo.
    assert (Hb84 : Ptrofs.unsigned oo + 84 <= Ptrofs.modulus) by (unfold SZ_OBJECT in Soo; lia).
    assert (Hb44 : Ptrofs.unsigned oo + 44 <= Ptrofs.modulus) by lia.
    assert (LT : Mem.load Mint32 m bo (Ptrofs.unsigned oo + 80) = Some (Vint Int.zero)
                 \/ exists o, Mem.load Mint32 m bo (Ptrofs.unsigned oo + 80) = Some (Vptr bfa o))
      by exact LTM.
    pose proof Hc as (_ & _ & _ & _ & _ & _ & bo' & oo' & H7 & H8).
    assert (H7' : Mem.load Mint32 m bm 136 = Some (Vptr bo' oo')) by exact H7.
    rewrite LO in H7'. injection H7' as <- <-.
    assert (H8' : Mem.load Mfloat32 m bo (Ptrofs.unsigned oo + 36) = Some (Vsingle (c_gfxy c))) by exact H8.
    destruct Hb as ((_ & _ & Fg & _) & _).
    set (K := fun b z => b <> bfa /\ ~ (b = bo /\ Ptrofs.unsigned oo + 36 <= z < Ptrofs.unsigned oo + 40)).
    assert (HQ : Q2 K m m' /\ Mem.load Mfloat32 m' bo (Ptrofs.unsigned oo + 36) = Some (Vsingle (c_gfxy c))).
    { refine (lw_body_frame ge
                (fun m1 => Q2 K m m1 /\ Mem.load Mfloat32 m1 bo (Ptrofs.unsigned oo + 36) = Some (Vsingle (c_gfxy c)))
                mario.f_sink_mario_in_quicksand (qs_P v bo oo bfa (c_gfxy c))
                qs_set_ok qs_store_ok qs_call eq_refl qs_chk
                _ _ _ m [v] t m' vr Hev _ (conj (Q2_refl _ m) H8')).
      - intros id a le m1 v1 Hs Hp (HQ1 & Hg1) Ea.
        refine (qs_set K v bo oo bfa (c_gfxy c) m id a le m1 v1 Hs Hp HQ1 Hg1 _ _ Hmarg LO LQ LT Hb84 Ea).
        + intros z Hz. split; [exact NFA |]. intros (E & _). exact (NBO E).
        + intros z Hz. split; [exact OFA |]. intros (_ & Hz'). lia.
      - intros lv rhs le m1 t1 le1 m2 out Hs Hp Hx (HQ1 & Hg1).
        refine (qs_store K v bo oo bfa (c_gfxy c) m lv rhs le m1 t1 le1 m2 out Hs Hp _ OFA Fg Hb44 Hx HQ1 Hg1).
        intros b z Hk. exact Hk.
      - intros optid a al le m1 t1 le1 m2 out Hs. discriminate Hs.
      - intros le1 Hb1. exact (qs_init v bo oo bfa (c_gfxy c) le1 Hb1). }
    destruct HQ as (HQ & Hg').
    apply (stay_mk ge bm m m' bo oo LO).
    - intros ch z Z1 Z2. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ exact NFA | intros (E & _); exact (NBO E) ].
    - intros id b ch z I S. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ sid | ]. intros (E & _); revert E; sid.
    - intros ch z Z1. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ exact OFA | ]. intros (E & J). lia.
  Qed.

  Lemma stay_hitbox : stays mario.f_mario_update_hitbox_and_cap_model.
  Proof.
    intros v m t m' vr c Hok Hw Hgv Hc Hb Hev.
    pose proof (marg_of_gms v m Hok Hgv) as Hmarg.
    ffw_open Hw.
    destruct Hgv as (bg & Hbg & _).
    assert (HLG : forall b o, Mem.load Mint32 m bg 0 = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero)
      by (intros b o Hl; exact (Hgms m (proj2 (proj2 Hok)) bg b o Hbg Hl)).
    assert (HLO : forall b o, Mem.load Mint32 m bm 136 = Some (Vptr b o) -> b = bo /\ o = oo).
    { intros b o Hl. change 136 with FFW_OBJ in Hl. rewrite Lo in Hl. injection Hl as <- <-. split; reflexivity. }
    assert (HLB : forall b o, Mem.load Mint32 m bm 152 = Some (Vptr b o) -> b = bbs).
    { intros b o Hl. change 152 with FFW_BODY in Hl. rewrite LBS in Hl. injection Hl as <- _. reflexivity. }
    assert (NGm : ~ LsContract.gblk ge CapAudio.cap_ids bm).
    { intros (g & Hin & Hg).
      assert (g = level_update._gMarioStates) by (eapply Genv.genv_vars_inj; [exact Hg | exact Hbm0]).
      subst g. refine (NaSplit.not_in_ids level_update._gMarioStates CapAudio.cap_ids _ Hin). vm_compute. reflexivity. }
    assert (Nmb : bm <> bbs) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbm0 SBS eq_refl).
    assert (Nmo : bm <> bo) by exact (not_eq_sym D1).
    assert (Ngb : bg <> bbs) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbg SBS eq_refl).
    assert (Ngo : bg <> bo) by exact (AnimKeep.symne_ids ge _ _ _ _ Hbg Spool eq_refl).
    assert (Hoo : Ptrofs.unsigned oo + 512 <= Ptrofs.modulus) by (unfold SZ_OBJECT in Soo; lia).
    assert (Nbo : bbs <> bo) by exact (proj1 (D4 bbs ltac:(left; cbn; auto 20))).
    (* the scoped audio contract (AudioInv.ls_frame_ai): AudioInv before
       the call is lvl_w's aud_w; the body gives it after *)
    assert (NLo : ~ LsContract.gblk ge LsContract.ls_ids bo).
    { intros (g & Hin & Hg).
      assert (g = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; [exact Hg | exact Spool]).
      subst g. refine (NaSplit.not_in_ids _ LsContract.ls_ids _ Hin). vm_compute. reflexivity. }
    assert (NLb : ~ LsContract.gblk ge LsContract.ls_ids bbs).
    { intros (g & Hin & Hg).
      assert (g = mario._gBodyStates) by (eapply Genv.genv_vars_inj; [exact Hg | exact SBS]).
      subst g. refine (NaSplit.not_in_ids _ LsContract.ls_ids _ Hin). vm_compute. reflexivity. }
    assert (AI0 : AudioInv.AudioInv ge m).
    { apply AudioInv.aud_w_eq. pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & HLW).
      exact (lvl_w_aud ge m HLW). }
    assert (HQH : (Q2 (HitboxFrame.K2 lp bm bbs bo oo) m m' /\ HitboxFrame.HH bo oo m') /\ AudioInv.AudioInv ge m')
      by (eapply HitboxFrame.hitbox_hh_ai; eassumption).
    destruct HQH as ((HQ & _) & _).
    assert (NC : forall id b, existsb (Pos.eqb id) CapAudio.cap_ids = false -> Genv.find_symbol ge id = Some b -> ~ LsContract.gblk ge CapAudio.cap_ids b).
    { intros id b E S (g & Hin & Hg). assert (g = id) by (eapply Genv.genv_vars_inj; [ exact Hg | exact S ]). subst g.
      exact (NaSplit.not_in_ids _ _ E Hin). }
    apply (stay_mk ge bm m m' bo oo ltac:(exact Lo)).
    - intros ch z Z1 Z2. apply (Q2_load _ _ _ HQ). intros j Hj. unfold HitboxFrame.K2, HitboxFrame.K1, HitboxFrame.mhole.
      split; [ split; [ exact NGm | ] | split ]; [ lia | exact Nmb | intros (E & _); exact (Nmo E) ].
    - intros id b ch z I S. apply (Q2_load _ _ _ HQ). intros j Hj. unfold HitboxFrame.K2, HitboxFrame.K1.
      split; [ split | split ].
      + apply (NC id b); [ | exact S ]. unfold stay_ids in I. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
      + intros (E & _). revert E. sid.
      + sid.
      + intros (E & _). revert E. sid.
    - intros ch z Z1. apply (Q2_load _ _ _ HQ). intros j Hj. unfold HitboxFrame.K2, HitboxFrame.K1.
      split; [ split | split ].
      + apply (NC object_list_processor._gObjectPool bo); [ vm_compute; reflexivity | exact Spool ].
      + intros (E & _). exact (D1 E).
      + exact (not_eq_sym Nbo).
      + intros (_ & E). lia.
  Qed.

End NA2.

(* ---- 3. mario_handle_special_floors in the cutscene group: returns at once ---- *)
Lemma sb_shl_4_6 : forall (ce : composite_env) m,
  sem_binary_operation ce Oshl (Vint (Int.repr 4)) tint (Vint (Int.repr 6)) tint m = Some (Vint (Int.repr 256)).
Proof. reflexivity. Qed.
Definition cut_grp (a : int) : Prop := Int.and a (Int.repr 448) = Int.repr 256.
Lemma cut_grps : cut_grp (Int.repr 4874) /\ cut_grp (Int.repr 536875782) /\ cut_grp (Int.repr 6450).
Proof. unfold cut_grp. vm_compute. auto. Qed.

Section REST.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Notation ge := (lp_ge lp).
  Theorem sf_mem : forall v m t m' vr a, marg_ok bm [v] -> Mem.load Mint32 m bm 12 = Some (Vint a) -> cut_grp a ->
    eval_funcall function_entry2 ge m (Internal interaction.f_mario_handle_special_floors) [v] t m' vr -> m' = m.
  Proof.
    intros v m t m' vr a Hmarg La Ga Hev.
    destruct (fc_entry ge m interaction.f_mario_handle_special_floors [v] t m' vr eq_refl Hev) as (le0 & le' & t' & out & Hbind & H).
    assert (Hle : le0 ! interaction._m = Some v).
    { change (fn_params interaction.f_mario_handle_special_floors) with [(interaction._m, tyMSp)] in Hbind.
      cbn [bind_parameter_temps] in Hbind. injection Hbind as <-. apply PTree.gss. }
    unfold interaction.f_mario_handle_special_floors in H. cbn [fn_body] in H.
    assert (R : forall le1 t1 m1 o1, exec_stmt function_entry2 ge empty_env le0 m
      (Ssequence (Sset interaction._t'6 (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
          (Tstruct interaction._MarioState noattr)) interaction._action tuint))
        (Sifthenelse (Ebinop Oeq (Ebinop Oand (Etempvar interaction._t'6 tuint) (Econst_int (Int.repr 448) tint) tuint)
             (Ebinop Oshl (Econst_int (Int.repr 4) tint) (Econst_int (Int.repr 6) tint) tint) tint) (Sreturn None) Sskip))
      t1 le1 m1 o1 -> m1 = m /\ o1 <> Out_normal).
    { clear H. intros le1 t1 m1 o1 H. apply (seq_set_inv lp) in H as (va & Ea & H).
      destruct (ev_fld lp H12 bm interaction._m le0 m v interaction._action tuint Mint32 12 va Hle Hmarg
                  action_fo ltac:(lia) eq_refl Ea) as (-> & L).
      assert (va = Vint a) by congruence. subst va.
      apply x_if in H as (vc & bc & Ec & Bc & H).
      apply eval_expr_Ebinop_inv in Ec as (v1 & v2 & E1 & E2 & S1).
      apply eval_expr_Ebinop_inv in E1 as (v3 & v4 & E3 & E4 & S3).
      apply eval_expr_Etempvar_val in E3. rewrite PTree.gss in E3. injection E3 as <-.
      apply eval_expr_Econst_int_val in E4. subst v4.
      cbn [typeof] in S3. destruct (sw_and_448 _ _ _ _ S3) as (a2 & Ea2 & ->). injection Ea2 as <-.
      apply eval_expr_Ebinop_inv in E2 as (v5 & v6 & E5 & E6 & S5).
      apply eval_expr_Econst_int_val in E5. apply eval_expr_Econst_int_val in E6. subst v5 v6.
      cbn [typeof] in S5. rewrite sb_shl_4_6 in S5. injection S5 as <-.
      cbn [typeof] in S1, Bc. rewrite sb_eq_ui in S1. injection S1 as <-.
      apply bv_of_bool in Bc. subst bc. rewrite Ga, Int.eq_true in H.
      inv H. split; [ reflexivity | discriminate ]. }
    inv H.
    - match goal with K : exec_stmt _ _ _ le0 m _ _ _ _ Out_normal |- _ => apply R in K as (_ & Nn) end. destruct (Nn eq_refl).
    - match goal with K : exec_stmt _ _ _ le0 m _ _ _ _ _ |- _ => exact (proj1 (R _ _ _ _ K)) end.
  Qed.

(* ---- 4. update_mario_inputs: all but its geometry call ---- *)
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  (* any action: at most a delayed warp starts (check_death_barrier), and his invincTimer moves *)
  Theorem sf_stay : forall v m t m' vr, marg_ok bm [v] -> FrameSplit.fworld lp bm m ->
    eval_funcall function_entry2 ge m (Internal interaction.f_mario_handle_special_floors) [v] t m' vr ->
    STAY ge bm m m' /\ Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR.
  Proof.
    intros v m t m' vr Hmarg Hw Hev. pose proof Hw as (_ & HWorld & _ & _ & (_ & (d & F) & _) & _ & _ & HLW).
    destruct (SfRow.sf_shape lp H12 bm v m t m' vr Hmarg HWorld Hev) as [-> | (t1 & vr1 & Hcdb)];
      [ split; [ apply STAY_refl | reflexivity ] | ].
    assert (AI0 : AudioInv.AudioInv ge m) by (apply AudioInv.aud_w_eq; exact (lvl_w_aud ge m HLW)).
    assert (WW0 : warp_w ge m) by exact (proj1 (proj2 (proj2 HLW))).
    destruct (SfRow.cdb_keep lp H12 bm Hbm m t1 m' vr1 Hcdb AI0 WW0) as (HQ & _ & _).
    assert (NG : forall id b, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) LtwFrame.ltw_ws = false -> ~ LsContract.gblk ge LtwFrame.ltw_ws b).
    { intros id b Hs N (g & Hin & Hg). assert (g = id) by (eapply Genv.genv_vars_inj; [ exact Hg | exact Hs ]). subst g.
      assert (T : existsb (Pos.eqb id) LtwFrame.ltw_ws = true) by (apply existsb_exists; exists id; split; [ exact Hin | apply Pos.eqb_refl ]). congruence. }
    assert (LO : forall id b ch z, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) LtwFrame.ltw_ws = false -> id <> level_update._gMarioStates ->
              Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b ch z Hs N Ne. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ exact (NG id b Hs N) | ].
      intros (-> & _). exact (Ne (Genv.genv_vars_inj _ _ _ Hs Hbm)). }
    assert (KM : forall ch z, z + size_chunk ch <= 38 \/ 40 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z).
    { intros ch z Hz. apply (Q2_load _ _ _ HQ). intros j Hj. split; [ exact (NG _ bm Hbm ltac:(vm_compute; reflexivity)) | ].
      intros (_ & Hm). unfold LtwFrame.OFS_INV in Hm. lia. }
    pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo. pose proof (ff_Spool _ _ _ _ F) as Sp.
    assert (KP : forall pool mo ch z, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> Mem.load ch m' pool z = Mem.load ch m pool z).
    { intros pool mo ch z L. rewrite Lo in L. injection L as <- _. apply (LO _ _ ch z Sp); [ vm_compute; reflexivity | ].
      intros E. vm_compute in E. discriminate E. }
    split; [ split | apply KM; unfold FFW_FLOOR; cbn [size_chunk]; lia ].
    - intros z ch I. unfold bm_cells in I. cbn [In] in I.
      repeat (destruct I as [I | I]; [ injection I as <- <-; apply KM; cbn [size_chunk]; lia | ]). destruct I.
    - intros id b ch z I S. unfold stay_ids in I. cbn [In] in I.
      destruct I as [<- | [<- | []]]; (apply (LO _ _ ch z S); [ vm_compute; reflexivity | intros E; vm_compute in E; discriminate E ]).
    - intros pool mo dd L _. exact (KP _ _ _ _ L).
    - intros pool mo k L _ _. exact (KP _ _ _ _ L).
  Qed.
  (* a footprint on cells of his state and gCameraMovementFlags *)
  Lemma stay_fpx : forall cells gl m m' bo oo, Mem.load Mint32 m bm 136 = Some (Vptr bo oo) ->
    Genv.find_symbol ge object_list_processor._gObjectPool = Some bo ->
    forallb (fun c => (0 <=? fst c) && (fst c <=? 4096)) cells = true ->
    forallb (fun c => GeoCalls.off cells (fst c) (size_chunk (snd c))) bm_cells = true ->
    (gl = [] \/ gl = [mario._gCameraMovementFlags]) -> UmiFoot.fpx ge bm cells gl m m' -> STAY ge bm m m'.
  Proof.
    intros cells gl m m' bo oo L P C1 C2 Gl F.
    assert (NG : forall id b, Genv.find_symbol ge id = Some b -> id <> mario._gCameraMovementFlags -> ~ UmiFoot.gblk ge gl b).
    { intros id b S N (x & I & X). pose proof (Genv.genv_vars_inj _ _ _ S X) as E. destruct Gl as [-> | ->]; [ destruct I | ].
      destruct I as [<- | []]. exact (N E). }
    assert (LD : forall id b ch z, Genv.find_symbol ge id = Some b -> id <> mario._gCameraMovementFlags -> id <> level_update._gMarioStates ->
      Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b ch z S N1 N2. apply (UmiRow.fpx_ld lp bm cells gl m m' ch b z C1 F); [ | exact (NG id b S N1) ].
      intros ->. destruct (N2 (Genv.genv_vars_inj _ _ _ S Hbm)). }
    split.
    - intros z ch I. apply (UmiRow.fpx_ld lp bm cells gl m m' ch bm z C1 F).
      + intros _. rewrite forallb_forall in C2. exact (C2 _ I).
      + apply (NG level_update._gMarioStates bm Hbm). intros E. vm_compute in E. discriminate E.
    - intros id b ch z I S. apply (LD id b ch z S); intros ->; unfold stay_ids in I; cbn [In] in I;
        destruct I as [I | [I | []]]; vm_compute in I; discriminate I.
    - intros pool mo d L' _. rewrite L in L'. injection L' as <- <-.
      apply (LD _ _ _ _ P); intros E; vm_compute in E; discriminate E.
    - intros pool mo k L' _ _. rewrite L in L'. injection L' as <- <-.
      apply (LD _ _ _ _ P); intros E; vm_compute in E; discriminate E.
  Qed.
  (* GEO: the geometry call from any memory that differs from m by the prefix.  True of the game: no wall within 50 of the
     strip or the entry (HoldMore.walls_off), and a floor under him (y >= -8000), so the gfx copy does not run. *)
  Theorem stay_umi : forall m t m' vr bo oo, Mem.load Mint32 m bm 136 = Some (Vptr bo oo) ->
    Genv.find_symbol ge object_list_processor._gObjectPool = Some bo -> UmiSplit.ctl_ok bm m ->
    (forall m1 t1 m2 vr1, UmiFoot.fpx ge bm UmiFoot.pre_cells [] m m1 ->
       eval_funcall function_entry2 ge m1 (Internal mario.f_update_mario_geometry_inputs) [Vptr bm Ptrofs.zero] t1 m2 vr1 ->
       STAY ge bm m1 m2 /\ UmiSplit.dbg_off lp m2 /\ ~ floor_null bm m2) ->
    eval_funcall function_entry2 ge m (Internal mario.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vr -> STAY ge bm m m' /\ ~ floor_null bm m'.
  Proof.
    intros m t m' vr bo oo L P C GEO Hev.
    destruct (UmiSplit.umi_shape lp H12 bm Hbm m t m' vr Hev C) as (m1 & t1 & m2 & vr1 & F1 & _ & Hg & Suf).
    destruct (GEO _ _ _ _ F1 Hg) as (S2 & D & Nn). destruct (Suf D) as ((F3 & _) & _).
    split; [ | intros Nl; apply Nn; unfold floor_null in *; rewrite <- Nl; symmetry; apply (UmiRow.fpx_ld lp bm UmiFoot.suf_cells [mario._gCameraMovementFlags] _ _ Mint32 bm FFW_FLOOR eq_refl F3);
      [ intros _; vm_compute; reflexivity | intros (g & I & X); destruct I as [<- | []];
        pose proof (Genv.genv_vars_inj _ _ _ Hbm X) as E; vm_compute in E; discriminate E ] ].
    pose proof (stay_fpx UmiFoot.pre_cells [] _ _ bo oo L P eq_refl eq_refl (or_introl eq_refl) F1) as S1.
    pose proof (STAY_trans _ _ _ _ _ S1 S2) as S12. refine (STAY_trans _ _ _ _ _ S12 _).
    refine (stay_fpx UmiFoot.suf_cells [mario._gCameraMovementFlags] _ _ bo oo _ P eq_refl eq_refl (or_intror eq_refl) F3).
    rewrite (sy_bm _ _ _ _ S12 136 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)). exact L.
  Qed.
End REST.
