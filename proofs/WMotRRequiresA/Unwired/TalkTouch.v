(* ======================================================================= *)
(* TalkTouch.v -- the frame in which Mario touches the buddy: run_start of   *)
(* TalkStart, from the real execute_mario_action.                            *)
(*   touch_mpi    mario_process_interactions, an action that can touch:      *)
(*                nobody's status moved and no dialog started (KP), or he    *)
(*                talks (TK).  MpiSplit.mpi_K, K indexed by the table; the   *)
(*                other five handlers by MpiSplit.live_oth, interact_text    *)
(*                (the last entry) by TalkText.text_run                      *)
(*   touch_start  EmaChain.ema_head before it, tail_hs or ema_tail after it  *)
(* Premises beside the spine's: the stage facts contact_near, bud_rad,       *)
(* bud_y (TalkStart), HoldFrame.weq, and EmaQuiet's text_bud and on_dlg.     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario camera object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FfWorld CollSlots SurfFloat SurfXf.
From SM64.Proofs.WMotRRequiresA Require InteractFoot MpiRows MpiWall MpiSplit AudioInv NaSplit MarioFoot FpuFloor ExtInert FfKeepCheck.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore HoldKeep MarioHold EmaCalls GeoStay MpiStay EmaDisp EmaHand EmaChain
  StepCalls TalkPush TalkText MarioEma TalkStart EmaQuiet.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldFrame EmaTalk BuddyFit SpawnRun.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Transparent Archi.ptr64.
Local Opaque CM.load.
Module MF := MarioFoot.
Module IF := InteractFoot.
Module INT := interaction.
Module CUT := mario_actions_cutscene.

Lemma stop_intang : forall a, In (Int.unsigned a) MF.stop_acts -> Int.eq (Int.and a (Int.repr 4096)) Int.zero = false.
Proof.
  intros a I. rewrite <- (Int.repr_unsigned a). revert I. generalize (Int.unsigned a). intros n I. unfold MF.stop_acts in I. cbn [In] in I.
  repeat (destruct I as [<- | I]; [ vm_compute; reflexivity | ]). destruct I.
Qed.
Lemma itab_text : forall i, 0 <= i < 31 -> nth_error MpiSplit.itab_init (2 * Z.to_nat i) = Some (Init_int32 (Int.repr 8388608)) -> i = 30.
Proof.
  assert (T : forallb (fun n => match nth_error MpiSplit.itab_init (2 * n) with Some (Init_int32 t) => negb (Int.eq t (Int.repr 8388608)) | _ => true end) (seq 0 30) = true)
    by (vm_compute; reflexivity).
  intros i R E. destruct (Z.eq_dec i 30) as [-> | N]; [ reflexivity | exfalso ]. rewrite forallb_forall in T.
  specialize (T (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite E, Int.eq_true in T. discriminate T.
Qed.

Section TOUCH.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables bm pool : block.
Variable MWF : mem -> Prop.
Notation G := (lp_ge lp).
Notation mem_ok := (mem_ok_lp bm MWF).
Notation evf := (eval_funcall function_entry2 G).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hpb : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.

(* ms: the start of execute_mario_action; ma: mario_process_interactions' start *)
Variables (ms ma : mem) (km k0 : Z) (v : view) (y : float32) (a : int) (ca : cells).
Notation mo := (Ptrofs.repr (km * 608)).
Hypothesis H : hold G ms.
Hypothesis M : more G ms.
Hypothesis R : rd_view G ms = Some v.
Hypothesis U : used_slot bm ms.
Hypothesis Rm : 0 <= km < 240.
Hypothesis GO : gl G ms Mint32 OLP._gMarioObject 0 = Mem.load Mint32 ms bm 136.
Hypothesis CN : contact_near G ms v.
Hypothesis TB : text_bud G ms.
Hypothesis B : a_bud G ms pool mo k0.
Hypothesis C : collided ms pool mo k0.
Hypothesis AB : atb lp bm pool k0 km (v_sx v) y (v_sz v) ms.
Hypothesis No : near (v_sx v) (v_sz v) = true.
Hypothesis La : Mem.load Mint32 ms bm 12 = Some (Vint a).
Hypothesis Ta : Int.eq (Int.and a (Int.repr 4096)) Int.zero = true.
Hypothesis SY : STAY G bm ms ma.
Hypothesis Fa : MF.MFw G bm ms ma.
Hypothesis Oa : mem_ok ma.
Hypothesis Wa : fworld lp bm ma.
Hypothesis Ia : mpi_in bm ma.
Hypothesis Ra : MpiRows.FR bm ma.
Hypothesis Ca : read_cells bm ma ca.
Hypothesis Ba : budget_ok ca.

Lemma u_mo : forall j, 0 <= j < 240 -> u (Ptrofs.repr (j * 608)) = j * 608.
Proof using Type. intros j Rj. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma Lo : Mem.load Mint32 ms bm 136 = Some (Vptr pool mo).
Proof using AB. exact (ab_o _ _ _ _ _ _ _ _ _ AB). Qed.
Lemma ap : forall j, 0 <= j < 240 -> j <> km -> MF.apart_mo mo j.
Proof using Rm. intros j Rj N. unfold MF.apart_mo. rewrite (u_mo km Rm). lia. Qed.

(* his object's x and z are the start's *)
Definition PO (m1 : mem) : Prop := forall d, d = 160 \/ d = 168 -> Mem.load Mfloat32 m1 pool (km * 608 + d) = Mem.load Mfloat32 ms pool (km * 608 + d).
(* no dialog started, no buddy's status moved *)
Definition KP (m1 : mem) : Prop :=
  (forall b, Mem.load Mint32 m1 bm 12 = Some (Vint b) -> In (Int.unsigned b) FfKeepCheck.dlg_acts -> Mem.load Mint32 ms bm 12 = Some (Vint b))
  /\ forall j, a_bud G ms pool mo j -> Mem.load Mint32 m1 pool (j * 608 + 308) = Mem.load Mint32 ms pool (j * 608 + 308).
(* he has not moved *)
Definition XY (m1 : mem) : Prop := Mem.load Mfloat32 m1 bm 60 = Some (Vsingle (v_sx v)) /\ Mem.load Mfloat32 m1 bm 64 = Some (Vsingle y)
  /\ Mem.load Mfloat32 m1 bm 68 = Some (Vsingle (v_sz v)) /\ PO m1.
(* he talks to the buddy, slot k0 *)
Definition TK (m1 : mem) : Prop := Mem.load Mint32 m1 bm 12 = Some (Vint (Int.repr 4874))
  /\ (exists x z, Mem.load Mfloat32 m1 bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 m1 bm 68 = Some (Vsingle z) /\ near x z = true)
  /\ Mem.load Mfloat32 m1 bm 64 = Some (Vsingle y) /\ PO m1 /\ Mem.load Mint32 m1 pool (k0 * 608 + 308) = Some (Vint TALKED).
Definition KF (m1 : mem) : Prop := KP m1 \/ TK m1.
Definition K (i : Z) (m1 : mem) : Prop := XY m1 /\ KP m1 \/ 31 <= i /\ KF m1.

Lemma kp_same : forall m1 m2, Mem.load Mint32 m2 bm 12 = Mem.load Mint32 m1 bm 12 ->
  (forall j, 0 <= j < 240 -> j <> km -> Mem.load Mint32 m2 pool (j * 608 + 308) = Mem.load Mint32 m1 pool (j * 608 + 308)) -> KP m1 -> KP m2.
Proof using Rm.
  intros m1 m2 E1 E2 (D & I). split; [ intros b L; rewrite E1 in L; exact (D b L) | ].
  intros j Bj. rewrite (E2 j); [ exact (I j Bj) | exact (proj1 (proj2 Bj)) | ]. intros ->. destruct Bj as (_ & _ & N & _). apply N. rewrite (u_mo km Rm). reflexivity.
Qed.
Lemma k0_km : 0 <= k0 < 240 /\ k0 <> km.
Proof using B Rm. destruct B as (_ & Rk & N & _). split; [ exact Rk | intros ->; apply N; rewrite (u_mo km Rm); reflexivity ]. Qed.
Lemma tk_same : forall m1 m2, (forall z ch, In (z, ch) [(12, Mint32); (60, Mfloat32); (64, Mfloat32); (68, Mfloat32)] -> Mem.load ch m2 bm z = Mem.load ch m1 bm z) ->
  (forall j, 0 <= j < 240 -> j <> km -> Mem.load Mint32 m2 pool (j * 608 + 308) = Mem.load Mint32 m1 pool (j * 608 + 308)) ->
  (forall d, d = 160 \/ d = 168 -> Mem.load Mfloat32 m2 pool (km * 608 + d) = Mem.load Mfloat32 m1 pool (km * 608 + d)) -> TK m1 -> TK m2.
Proof using B Rm.
  intros m1 m2 E1 E2 E3 (T1 & (x & z & T2 & T3 & N) & T4 & T5 & T6). destruct k0_km as (Rk & Nk).
  split; [ rewrite E1 by (cbn [In]; auto); exact T1 | ]. split; [ exists x, z; rewrite !E1 by (cbn [In]; auto); auto | ].
  split; [ rewrite E1 by (cbn [In]; auto); exact T4 | ]. split; [ intros d D; rewrite (E3 d D); exact (T5 d D) | rewrite (E2 k0 Rk Nk); exact T6 ].
Qed.

Notation Wm := (MpiSplit.W lp bm MWF ca ma).
Lemma rg_ld : forall m1 m2, Wm m1 -> MpiSplit.Rg bm pool m1 m2 ->
  (forall ch d, 8 <= d /\ d + size_chunk ch <= 38 \/ 40 <= d /\ d + size_chunk ch <= 164 -> Mem.load ch m2 bm d = Mem.load ch m1 bm d)
  /\ forall ch d, Mem.load ch m2 pool d = Mem.load ch m1 pool d.
Proof using Hbm Hpb.
  intros m1 m2 (_ & FW & _) Q. pose proof (MpiRows.w_gn lp bm m1 FW) as Gn. unfold MpiSplit.Rg in Q.
  split; intros ch d; [ intros D | ]; apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Q);
    try (match goal with S : Genv.find_symbol _ _ = Some ?b |- Mem.valid_block _ ?b => exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Gn) end).
  - intros i Hi. right. split; [ reflexivity | lia ].
  - intros i _. left. reflexivity.
Qed.
Lemma kf_rg : forall m1 m2, Wm m1 -> MpiSplit.Rg bm pool m1 m2 -> KF m1 -> KF m2.
Proof using Hbm Hpb B Rm.
  intros m1 m2 W1 Q [X | X]; destruct (rg_ld m1 m2 W1 Q) as (Q1 & Q2); [ left | right ].
  - apply (kp_same m1 m2); [ apply Q1; cbn [size_chunk]; lia | intros; apply Q2 | exact X ].
  - apply (tk_same m1 m2); [ | intros; apply Q2 | intros; apply Q2 | exact X ].
    intros z ch I. cbn [In] in I. repeat (destruct I as [I | I]; [ injection I as <- <-; apply Q1; cbn [size_chunk]; lia | ]). destruct I.
Qed.

(* what a memory inside the call has of the start *)
Lemma fz : forall m1, Wm m1 -> @MF.MFzg True True G bm ms m1 /\ MF.time_same G ms m1.
Proof using Fa SY.
  intros m1 (_ & _ & _ & _ & c1 & _ & _ & (Z & T)). split; [ exact (MF.MFz_trans G bm ms ma m1 (MF.mf_z _ _ _ _ Fa) Z) | ].
  intros b S. unfold MF.same. rewrite (T b S). exact (sy_gl _ _ _ _ SY MF.TSS b Mint32 0 (or_introl eq_refl) S).
Qed.
Lemma no_stopa : ~ MF.stopa bm ms.
Proof using La Ta. intros (b & L & I). rewrite La in L. injection L as <-. rewrite (stop_intang a I) in Ta. discriminate Ta. Qed.
Lemma fw : forall m1, Wm m1 -> MF.MFw G bm ms m1.
Proof using Fa SY La Ta. intros m1 W1. destruct (fz m1 W1) as (Z & T). split; [ exact Z | ]. intros _. right. exact (conj T no_stopa). Qed.

Lemma coll_bk : forall m1 k, Wm m1 -> IF.coll_at pool km m1 k -> collided ms pool mo k /\ MF.touched m1 pool mo k.
Proof using Fa SY AB Rm.
  intros m1 k W1 (Rk & n & i & L1 & Ri & Ri4 & L2). destruct (fz m1 W1) as (Z & _). change IF.SLOT with 608 in *.
  assert (X : MF.in_coll m1 pool mo k).
  { exists n, i. rewrite (u_mo km Rm). unfold NUMCOLL_OFF, COLL_OFF. auto. }
  split; [ | left; exact X ]. destruct X as (n' & i' & X1 & X2 & X3 & X4). exists n', i'.
  pose proof (MF.mf_num _ _ _ _ Z pool mo Lo) as E1. pose proof (MF.mf_coll _ _ _ _ Z pool mo i' Lo ltac:(lia)) as E2. unfold MF.same in E1, E2.
  rewrite E1 in X1. rewrite E2 in X4. auto.
Qed.
Lemma mslot0 : HK.mslot G ms pool mo.
Proof using B. exact (proj1 B). Qed.
Lemma cell_k : forall m1 k d ch, Wm m1 -> 0 <= k < 240 -> k <> km -> In (d, ch) MF.mf_cells -> Mem.load ch m1 pool (k * 608 + d) = Mem.load ch ms pool (k * 608 + d).
Proof using Fa SY AB Rm U. intros m1 k d ch W1 Rk Nk I. exact (MF.mf_pool _ _ _ _ (proj1 (fz m1 W1)) U pool mo k d ch Lo Rk (ap k Rk Nk) I). Qed.
(* a touched buddy's type is INTERACT_TEXT, or none yet *)
Lemma bud_ty : forall k, a_bud G ms pool mo k -> collided ms pool mo k -> bud_type ms pool k.
Proof using CN M.
  intros k Bk Ck. destruct (CN pool mo k Bk Ck) as ((la & bk & Sl & Rr & I) & _).
  destruct M as (v0 & p0 & l0 & b0 & _ & Sp & Sl0 & Rr0 & T & _). rewrite Hpb in Sp. injection Sp as <-. rewrite Sl in Sl0. injection Sl0 as <-.
  rewrite Rr in Rr0. injection Rr0 as <-. exact (T k I).
Qed.

Lemma oth_step : forall m1 m2 k ty h, Wm m1 -> IF.coll_at pool km m1 k -> k <> km -> Mem.load Mint32 m1 pool (k * 608 + 304) = Some (Vint ty) ->
  In (Int.unsigned ty, h) IF.live_h -> h <> INT._interact_text -> MpiRows.AT bm pool km m1 -> MpiSplit.QUI lp bm pool k m1 m2 -> XY m1 /\ KP m1 -> XY m2 /\ KP m2.
Proof using Fa SY AB Rm U CN M Hpb.
  intros m1 m2 k ty h W1 Hk Nk Lt Hh Nt HA (QY & (O1 & O2 & O3) & (Qz & _)) ((X1 & X2 & X3 & X4) & (D & I)).
  assert (Rk : 0 <= k < 240) by exact (proj1 Hk).
  split.
  - split; [ rewrite (O2 60 (or_introl eq_refl)); exact X1 | ]. split; [ rewrite QY; exact X2 | ].
    split; [ rewrite (O2 68 (or_intror eq_refl)); exact X3 | ]. intros d Dd. rewrite (O1 km Mfloat32 d HA) by (cbn [size_chunk]; lia). exact (X4 d Dd).
  - split.
    + intros b L Ib. destruct (MF.mf_dlg _ _ _ _ Qz (MF.mf_us _ _ _ _ (proj1 (fz m1 W1)) U) b L Ib) as [E | ([] & _)]. exact (D b E Ib).
    + intros j Bj. assert (Nj : j <> km) by (intros ->; destruct Bj as (_ & _ & N & _); apply N; rewrite (u_mo km Rm); reflexivity).
      rewrite (O3 km j HA (proj1 (proj2 Bj)) Nj); [ exact (I j Bj) | ]. intros ->.
      destruct (bud_ty k Bj (proj1 (coll_bk m1 k W1 Hk))) as (t & Lt0 & T). change (k * OW.OSZ + O_INTERACT_TYPE) with (k * 608 + 304) in Lt0.
      rewrite (cell_k m1 k 304 Mint32 W1 Rk Nk) in Lt by (unfold MF.mf_cells; cbn [In]; auto 20). rewrite Lt0 in Lt. injection Lt as <-.
      unfold IF.live_h in Hh. cbn [In] in Hh. destruct T as [-> | (-> & _)];
        repeat (destruct Hh as [Hh | Hh]; [ pose proof (f_equal fst Hh) as E1; pose proof (f_equal snd Hh) as E2; cbn [fst snd] in E1, E2;
                  first [ exact (Nt (eq_sym E2)) | vm_compute in E1; discriminate E1 ] | ]); destruct Hh.
Qed.

Lemma text_step : forall m1 m2 ty t vr k, Wm m1 -> IF.coll_at pool km m1 k -> k <> km ->
  Mem.load Mint32 m1 pool (k * 608 + 304) = Some (Vint (Int.repr 8388608)) -> XY m1 /\ KP m1 ->
  evf m1 (Internal INT.f_interact_text) [Vptr bm Ptrofs.zero; ty; Vptr pool (Ptrofs.repr (k * 608))] t m2 vr -> KF m2.
Proof using All.
  intros m1 m2 ty t vr k W1 Hk Nk Lt ((X1 & X2 & X3 & X4) & (D & I)) Hev. pose proof W1 as (_ & FW & _). destruct (coll_bk m1 k W1 Hk) as (Ck & Tk).
  assert (Rk : 0 <= k < 240) by exact (proj1 Hk).
  assert (Bk : a_bud G ms pool mo k).
  { split; [ exact mslot0 | split; [ exact Rk | split; [ rewrite (u_mo km Rm); unfold OW.OSZ; lia | ] ] ]. apply (TB pool mo k mslot0 Rk).
    change (k * OW.OSZ + O_INTERACT_TYPE) with (k * 608 + 304). rewrite <- (cell_k m1 k 304 Mint32 W1 Rk Nk) by (unfold MF.mf_cells; cbn [In]; auto 20). exact Lt. }
  assert (k = k0) as ->.
  { exact (one_bud G ms v R (hold_v G ms v H R) pool k0 k Hpb (proj1 (CN pool mo k0 B C)) (proj1 (CN pool mo k Bk Ck))). }
  destruct (bud_ty k0 B C) as (t0 & Lt0 & T). change (k0 * OW.OSZ + O_INTERACT_TYPE) with (k0 * 608 + 304) in Lt0.
  pose proof Lt as Lt1. rewrite (cell_k m1 k0 304 Mint32 W1 Rk Nk) in Lt1 by (unfold MF.mf_cells; cbn [In]; auto 20). rewrite Lt0 in Lt1. injection Lt1 as ->.
  destruct T as [E | (_ & s0 & Ls & N1 & N2)]; [ vm_compute in E; discriminate E | ]. change (k0 * OW.OSZ + O_SUBT) with (k0 * 608 + 400) in Ls.
  rewrite <- (cell_k m1 k0 400 Mint32 W1 Rk Nk) in Ls by (unfold MF.mf_cells; cbn [In]; auto 20).
  pose proof (fw m1 W1) as F1. destruct (fz m1 W1) as (Z1 & _).
  assert (GG : gl G m1 Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m1 bm 136).
  { rewrite (EmaEntry.mobj_eq lp bm _ _ F1), GO. symmetry. exact (MF.mf_mo _ _ _ _ F1). }
  assert (FF : ffw G bm m1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 FW))))).
  assert (LV : lvl_w G m1) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 FW))))))).
  assert (AB1 : atb lp bm pool k0 km (v_sx v) y (v_sz v) m1).
  { pose proof AB as [A1 A2 A3 A4 A5 A6 A7 (r1 & A8 & B8) (r2 & A9 & B9) (bx & A10 & B10) (bz & A11 & B11) A12].
    assert (HK0m : HK0 G ms m1).
    { apply (mf_hk0 G bm ms m1 km F1 U Rm GO). intros p2 m2' (S & g & Sg & L). pose proof GO as GO1. unfold gl in GO1. rewrite Sg, CM.load_eq, L, Lo in GO1. injection GO1 as _ ->. reflexivity. }
    pose proof (MF.mf_nb _ _ _ _ Z1) as N.
    split; try assumption.
    - exact (SpawnRun.hk_world G bm ms m1 HK0m N A1).
    - intros X Z Nr. exact (SpawnRun.hk_quiet G bm ms m1 HK0m N A1 X Z (A2 X Z Nr)).
    - exact (BuddyFit.sine_tab G m1 (lvl_w_tabs _ _ LV)).
    - pose proof (MF.mf_mo _ _ _ _ Z1) as E. unfold MF.same in E. change MARIOOBJ_OFF with 136 in E. rewrite E. exact A7.
    - exists r1. split; [ rewrite (cell_k m1 k0 504 Mfloat32 W1 Rk Nk) by (unfold MF.mf_cells; cbn [In]; auto 20); exact A8 | exact B8 ].
    - exists r2. split; [ | exact B9 ]. pose proof (MF.mf_rad _ _ _ _ Z1 pool mo Lo) as E. unfold MF.same in E. rewrite (u_mo km Rm) in E. rewrite E. exact A9.
    - exists bx. split; [ rewrite (cell_k m1 k0 160 Mfloat32 W1 Rk Nk) by (unfold MF.mf_cells; cbn [In]; auto 20); exact A10 | exact B10 ].
    - exists bz. split; [ rewrite (cell_k m1 k0 168 Mfloat32 W1 Rk Nk) by (unfold MF.mf_cells; cbn [In]; auto 20); exact A11 | exact B11 ]. }
  pose proof (MpiRows.w_gn lp bm m1 FW) as Gn.
  assert (V : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m1 b)
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Gn)).
  pose proof (IF.bm_pb lp bm pool Hbm Hpb) as Nbp.
  assert (Nst : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ff_statics = false -> ~ is_static G b).
  { intros id b S E (id' & I' & S'). pose proof (Genv.genv_vars_inj _ _ _ S S') as X. subst id'.
    assert (T : existsb (Pos.eqb id) ff_statics = true) by (apply existsb_exists; exists id; split; [ exact I' | apply Pos.eqb_refl ]). congruence. }
  pose proof (Nst _ _ Hbm ltac:(vm_compute; reflexivity)) as Nsb. pose proof (Nst _ _ Hpb ltac:(vm_compute; reflexivity)) as Nsp.
  destruct (text_run lp H12 bm pool k0 km Hbm Hpb Hsq Rk Rm Nk (v_sx v) y (v_sz v) m1 ty s0 t m2 vr FF LV
              (MF.mf_us _ _ _ _ Z1 U) GG Tk AB1 Ls N1 N2 Hev) as [(F2 & _) | F2 (Y2 & x' & z' & X' & Z' & Nr) I2 A2 _].
  - left. unfold TalkRun.FP in F2. apply (kp_same m1 m2); [ | | exact (conj D I) ].
    + apply (fr_load _ _ _ _ _ _ F2 (V _ _ Hbm)). cbn [size_chunk]. intros i Hi [(_ & X) | X]; [ lia | exact (Nsb X) ].
    + intros j _ _. apply (fr_load _ _ _ _ _ _ F2 (V _ _ Hpb)). intros i _ [(X & _) | X]; [ exact (Nbp (eq_sym X)) | exact (Nsp X) ].
  - right. split; [ exact A2 | ]. split.
    { exists x', z'. split; [ exact X' | split; [ exact Z' | ] ]. destruct Nr as [(-> & ->) | Nr]; [ exact No | exact Nr ]. }
    split; [ exact Y2 | ]. split; [ | exact I2 ]. intros d Dd. rewrite <- (X4 d Dd). unfold TalkText.TK in F2.
    apply (fr_load _ _ _ _ _ _ F2 (V _ _ Hpb)). cbn [size_chunk]. intros i Hi [(X & _) | [X | (_ & X)]]; [ exact (Nbp (eq_sym X)) | exact (Nsp X) | lia ].
Qed.

Theorem touch_mpi : forall t m' vr, evf ma (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
  MF.time_same G ma m' /\ KF m'.
Proof using All.
  intros t m' vr Hev. pose proof Hintl as (Lg & Lt & Lh & Lk).
  assert (HW : Wm ma)
    by (split; [ exact Oa | split; [ exact Wa | split; [ exact Ia | split; [ exact Ra | exists ca; split; [ exact Ca | exact (conj (rt_refl _ _ _) (MF.MFt_refl _ _ _)) ] ] ] ] ]).
  assert (K0 : XY ma /\ KP ma).
  { pose proof AB as [_ _ _ A4 A5 A6 _ _ _ _ _ _].
    split; [ split; [ | split; [ | split ] ] | split ].
    - rewrite (sy_bm _ _ _ _ SY 60 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). exact A4.
    - rewrite (sy_bm _ _ _ _ SY 64 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). exact A5.
    - rewrite (sy_bm _ _ _ _ SY 68 Mfloat32) by (unfold bm_cells; cbn [In]; auto 12). exact A6.
    - intros d Dd. pose proof (sy_obj _ _ _ _ SY pool mo d Lo ltac:(lia)) as E. rewrite (u_mo km Rm) in E. exact E.
    - intros b L _. rewrite <- L. symmetry. apply (sy_bm _ _ _ _ SY 12 Mint32). unfold bm_cells. cbn [In]. auto 12.
    - intros j Bj. apply (sy_ist _ _ _ _ SY pool mo j Lo (proj1 (proj2 Bj))). apply (ap j (proj1 (proj2 Bj))).
      intros ->. destruct Bj as (_ & _ & N & _). apply N. rewrite (u_mo km Rm). reflexivity. }
  destruct (MpiSplit.mpi_K lp H12 bm pool MWF Hbm Hpb Hwin Lg Lt (fun hid f A1 A2 m0 ty mo1 o => Lh hid f A1 A2 m0 ty pool mo1 o) Lk
              Hlsf Hsq ca Ba ma K KF) with (m := ma) (t := t) (m' := m') (vr := vr) as (W2 & K2); try assumption.
  - intros i m1 m2 W1 W2 Q [((X1 & X2 & X3 & X4) & X) | (I & X)]; [ left | right; exact (conj I (kf_rg m1 m2 W1 Q X)) ].
    destruct (rg_ld m1 m2 W1 Q) as (Q1 & Q2). split.
    + split; [ rewrite Q1 by (cbn [size_chunk]; lia); exact X1 | ]. split; [ rewrite Q1 by (cbn [size_chunk]; lia); exact X2 | ].
      split; [ rewrite Q1 by (cbn [size_chunk]; lia); exact X3 | ]. intros d Dd. rewrite Q2. exact (X4 d Dd).
    + apply (kp_same m1 m2); [ apply Q1; cbn [size_chunk]; lia | intros; apply Q2 | exact X ].
  - intros m1 m2 W1 _ Q X. exact (kf_rg m1 m2 W1 Q X).
  - intros i m1 [X | (I & X)]; [ left; exact X | right; split; [ lia | exact X ] ].
  - intros i m1 [(_ & X) | (_ & X)]; [ left; exact X | exact X ].
  - intros i km1 m1 k ty h hb fd t1 m2 vr1 Ri W1 HA Ki Nt Hin Hs Hf Hk Lt1 Hx W2 Q.
    destruct Ki as [Ki | (I & _)]; [ | lia ].
    assert (HA0 : MpiRows.AT bm pool km m1).
    { destruct HA as (A1 & A2 & A3). pose proof (MF.mf_mo _ _ _ _ (proj1 (fz m1 W1))) as E. unfold MF.same in E. change MARIOOBJ_OFF with 136 in E.
      rewrite Lo, A2 in E. injection E as E. pose proof (f_equal u E) as E1. rewrite !u_mo in E1 by assumption.
      assert (km1 = km) as -> by lia. exact (conj A1 (conj A2 A3)). }
    assert (km1 = km) as -> by exact (MpiRows.at_uniq bm pool m1 km1 km HA HA0).
    pose proof (IF.coll_ne pool km m1 (proj2 (proj2 HA)) k Hk) as Nk.
    destruct (Pos.eq_dec h INT._interact_text) as [-> | Nh].
    + assert (Ety : ty = Int.repr 8388608).
      { rewrite <- (Int.repr_unsigned ty). f_equal. unfold IF.live_h in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [Hin | Hin]; [ pose proof (f_equal fst Hin) as E1; pose proof (f_equal snd Hin) as E2; cbn [fst snd] in E1, E2;
                  first [ exact (eq_sym E1) | exfalso; vm_compute in E2; discriminate E2 ] | ]). destruct Hin. }
      subst ty. pose proof (itab_text i Ri Nt) as ->.
      rewrite (IF.fun_int lp H12 _ _ IF.dm_text _ _ Hs Hf) in Hx.
      pose proof (text_step m1 m2 _ t1 vr1 k W1 Hk Nk Lt1 Ki Hx) as X. split; [ exact X | intros _; right; split; [ lia | exact X ] ].
    + pose proof (oth_step m1 m2 k ty h W1 Hk Nk Lt1 Hin Nh HA (Q Nh) Ki) as X. split; [ left; exact (proj2 X) | intros _; left; exact X ].
  - intros m1 t1 m2 vr1 W1 X _ W2 (WY & (km1 & HA & (O1 & O2 & O3)) & (Wz & _) & WA).
    assert (km1 = km) as ->.
    { destruct HA as (A1 & A2 & _). pose proof (MF.mf_mo _ _ _ _ (proj1 (fz m1 W1))) as E. unfold MF.same in E. change MARIOOBJ_OFF with 136 in E.
      rewrite Lo, A2 in E. injection E as E. pose proof (f_equal u E) as E1. rewrite !u_mo in E1 by assumption. lia. }
    destruct X as [(D & I) | X].
    + left. split.
      * intros b L Ib. destruct (MF.mf_dlg _ _ _ _ Wz (MF.mf_us _ _ _ _ (proj1 (fz m1 W1)) U) b L Ib) as [E | ([] & _)]. exact (D b E Ib).
      * intros j Bj. rewrite (O3 km j HA (proj1 (proj2 Bj))); [ exact (I j Bj) | | ];
          intros ->; destruct Bj as (_ & _ & N & _); apply N; rewrite (u_mo km Rm); reflexivity.
    + right. destruct WA as [(E & _) | (E & _)]; [ | destruct X as (X & _); rewrite X in E; vm_compute in E; discriminate E ].
      apply (tk_same m1 m2); [ | intros j Rj Nj; exact (O3 km j HA Rj Nj Nj) | intros d Dd; apply (O1 km Mfloat32 d HA); cbn [size_chunk]; lia | exact X ].
      intros z ch Iz. cbn [In] in Iz. destruct Iz as [Iz | [Iz | [Iz | [Iz | []]]]]; injection Iz as <- <-; [ exact E | | exact WY | ]; apply O2; auto.
  - left. exact K0.
  - split; [ | exact K2 ]. destruct W2 as (_ & _ & _ & _ & c2 & _ & _ & (_ & T)). exact T.
Qed.
End TOUCH.
