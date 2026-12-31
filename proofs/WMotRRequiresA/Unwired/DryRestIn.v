(* DryRestIn.v -- DryRow.r_in: update_mario_inputs ends with particleFlags 0, and without a floor or with a terrain sound that is not water. *)
(* It zeroes the word first; update_mario_geometry_inputs then takes the sound from the floor and the water level of this frame (GeoSquish.End, PfDry). *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require mario level_update object_list_processor.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv MarioModel.MathGeomGated MarioModel.MathBodies MarioModel.RealFrameValue MarioModel.RealFrameLinked
  WMotRRequiresA.FloorList WMotRRequiresA.FloorHeight WMotRRequiresA.FloorExec
  WMotRRequiresA.AirXc WMotRRequiresA.FpWalk WMotRRequiresA.BodyFrame WMotRRequiresA.LsContract
  WMotRRequiresA.UmiFoot WMotRRequiresA.GeoFoot WMotRRequiresA.GeoCalls WMotRRequiresA.GeoVals WMotRRequiresA.SquishData.
From SM64.Proofs.WMotRRequiresA Require Import GeoSquish.
From SM64.Proofs Require Import AGates NoAImpliesNoFlyLinked NoAActions.
From SM64.Proofs Require MarioModel.OutParamSurface.
From SM64.Proofs.WMotRRequiresA Require UmiRow WMotRWorld HeightInvariant FfWorld AnimKeep FrameSplit RenderAnim UmiSplit AirMatch LtwFrame TabDef ProRows MarioFoot.
From SM64.Proofs.WMotRRequiresA Require RegRange Unwired.PfDry Unwired.DryActOne Unwired.DryActStep.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryRestCk.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
Module RA := RenderAnim.

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
Local Notation G := (lp_ge lp).
Local Notation V0 := (Vptr bm Ptrofs.zero).
Local Notation xs := (exec_stmt function_entry2 G empty_env).
Local Notation evf := (eval_funcall function_entry2 G).

Lemma w_all : in_walks G = true.
Proof. pose proof in_chk12 as W. rewrite (ge12_ok lp H12) in W. exact W. Qed.
Lemma w_p : forall s, In s [upc 1; upc 2; upc 3] -> fpx_chk G M._m p1 [] no_call s = true.
Proof. pose proof w_all as W. unfold in_walks in W. apply andb_prop in W as (W & _). apply andb_prop in W as (W & _). apply andb_prop in W as (W & _). apply forallb_forall. exact W. Qed.
Lemma w_8 : cell_is G e_pf 8 4 = true.
Proof. pose proof w_all as W. unfold in_walks in W. apply andb_prop in W as (W & _). apply andb_prop in W as (W & _). apply andb_prop in W as (_ & W). exact W. Qed.
Lemma w_20 : cell_is G e_ts 20 4 = true.
Proof. pose proof w_all as W. unfold in_walks in W. apply andb_prop in W as (W & _). apply andb_prop in W as (_ & W). exact W. Qed.
Lemma w_g : forall s, In s [gpc 8; gpc 10; sq_st; gpc 12; gpc 13; gpc 14] -> fpx_chk G M._m gg [] geo_ok s = true.
Proof. pose proof w_all as W. unfold in_walks in W. apply andb_prop in W as (_ & W). apply forallb_forall. exact W. Qed.

(* ---- the prefix: particleFlags := 0, and nothing after it writes the word ---- *)
Lemma ld8 : forall cells m m', forallb (fun c => (0 <=? fst c) && (fst c <=? 4096)) cells = true -> off cells 8 4 = true -> fpx G bm cells [] m m' -> Mem.load Mint32 m' bm 8 = Mem.load Mint32 m bm 8.
Proof. intros cells m m' R O F. exact (UmiRow.fpx_ld lp bm cells [] m m' Mint32 bm 8 R F (fun _ => O) ltac:(intros (x & [] & _))). Qed.

Theorem in_split : forall m t m' vr, evf m (Internal M.f_update_mario_inputs) [V0] t m' vr ->
  exists m1 t1 m2 vr1 le2 t2 le' out, fpx G bm pre_cells [] m m1 /\ Mem.load Mint32 m1 bm 8 = Some (Vint Int.zero)
    /\ evf m1 (Internal M.f_update_mario_geometry_inputs) [V0] t1 m2 vr1 /\ le2 ! M._m = Some V0 /\ xs le2 m2 (upc 7) t2 le' m' out.
Proof using H12 Hbm.
  intros m t m' vr Hev. destruct (UmiSplit.fc1 lp _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le0 & le' & t' & out & G0 & X). rewrite umi_body_eq in X.
  pose proof strt_chk as S. rewrite forallb_forall in S.
  apply seq_n in X as (t0 & l0 & m0 & t0' & X0 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t1 & l1 & m1 & t1' & X1 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t2 & l2 & m2 & t2' & X2 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t3 & l3 & m3 & t3' & X3 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t4 & l4 & m4 & t4' & X4 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t5 & l5 & m5 & t5' & X5 & X); [ | apply S; cbn [In]; auto 10 ].
  apply seq_n in X as (t6 & l6 & m6 & t6' & X6 & X); [ | apply S; cbn [In]; auto 10 ].
  assert (NC : forall optid a al le m t le' m' out, no_call a al = true -> le ! M._m = Some V0 -> xs le m (Scall optid a al) t le' m' out -> fpx G bm p1 [] m m') by (intros optid a al le7 m7 t7 le7' m7' out7 Hok; discriminate Hok).
  rewrite u0_eq in X0. pose proof X0 as X0'.
  apply (st lp bm _ _ _ Mint32 _ _ _ _ _ _ _ w_8 ltac:(lia) eq_refl G0) in X0 as (v2 & v & E2 & Cv & Sv & E0 & _).
  apply eval_expr_Econst_int_val in E2. subst v2. cbn in Cv. injection Cv as <-.
  assert (L0 : Mem.load Mint32 m0 bm 8 = Some (Vint Int.zero)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Sv); reflexivity).
  assert (g0 : l0 ! M._m = Some V0) by (subst l0; exact G0).
  destruct (fpx_walk G M._m bm p1 [] _ NC _ _ _ _ _ _ _ _ X1 eq_refl (w_p (upc 1) ltac:(cbn [In]; auto)) g0) as (F1 & g1).
  destruct (fpx_walk G M._m bm p1 [] _ NC _ _ _ _ _ _ _ _ X2 eq_refl (w_p (upc 2) ltac:(cbn [In]; auto)) g1) as (F2 & g2).
  destruct (fpx_walk G M._m bm p1 [] _ NC _ _ _ _ _ _ _ _ X3 eq_refl (w_p (upc 3) ltac:(cbn [In]; auto)) g2) as (F3 & g3).
  destruct UmiSplit.u4_eq as (a4 & al4 & E4 & C4). rewrite E4 in X4. destruct (UmiSplit.scall_le _ _ _ _ _ _ _ _ _ _ _ X4) as (v4 & Q4 & _). cbn [set_opttemp] in Q4. subst l4.
  destruct (UmiSplit.mcall_run lp bm _ _ _ _ _ _ _ _ _ _ C4 g3 X4) as (fid4 & b4 & fd4 & vres4 & [<- | []] & Hs4 & Hf4 & Hev4).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_btn) Hs4 Hf4) in Hev4.
  pose proof (fp_fpx G bm btn_cells [] _ _ (proj1 (UmiSplit.btn_run lp H12 bm _ _ _ _ Hev4))) as F4.
  destruct UmiSplit.u5_eq as (a5 & al5 & E5 & C5). rewrite E5 in X5. destruct (UmiSplit.scall_le _ _ _ _ _ _ _ _ _ _ _ X5) as (v5 & Q5 & _). cbn [set_opttemp] in Q5. subst l5.
  destruct (UmiSplit.mcall_run lp bm _ _ _ _ _ _ _ _ _ _ C5 g3 X5) as (fid5 & b5 & fd5 & vres5 & [<- | []] & Hs5 & Hf5 & Hev5).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_joy) Hs5 Hf5) in Hev5.
  pose proof (fp_fpx G bm joy_cells [] _ _ (proj1 (UmiSplit.joy_run lp H12 bm _ _ _ _ Hev5))) as F5.
  rewrite UmiSplit.upc6_eq in X6. destruct (UmiSplit.scall_le _ _ _ _ _ _ _ _ _ _ _ X6) as (v6 & Q6 & _). cbn [set_opttemp] in Q6. subst l6.
  destruct (UmiSplit.mcall_run lp bm _ _ _ _ _ _ _ _ _ _ UmiSplit.mcall_geo g3 X6) as (fid6 & b6 & fd6 & vres6 & [<- | []] & Hs6 & Hf6 & Hev6).
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_geo) Hs6 Hf6) in Hev6.
  exists m5, t6, m6, vres6, l3, t6', le', out.
  split; [ | split; [ | split; [ exact Hev6 | split; [ exact g3 | exact X ] ] ] ].
  - assert (MN : forall c m m', incl c pre_cells -> fpx G bm c [] m m' -> fpx G bm pre_cells [] m m').
    { intros c a a' I0 (U & N & P). split; [ | split; [ exact N | exact P ] ]. eapply Mem.unchanged_on_implies; [ exact U | ]. cbn beta. intros b z (K & K2) _. split; [ | exact K2 ].
      intros (E & d & s & J & R). apply K. split; [ exact E | exists d, s; split; [ exact (I0 _ J) | exact R ] ]. }
    assert (F0 : fpx G bm pre_cells [] m m0).
    { assert (Q : fpx_chk G M._m pre_cells [] no_call (upc 0) = true) by (rewrite u0_eq; cbn [fpx_chk]; apply orb_true_iff; left; pose proof w_8 as W; revert W; unfold cell_is; unfold store_ok; destruct (lv_cell G M._m e_pf) as [[d s] | ]; [ | discriminate ];
        intros W; apply andb_prop in W as (W1 & W2); apply Z.eqb_eq in W1, W2; subst d s; reflexivity).
      rewrite <- u0_eq in X0'. refine (proj1 (fpx_walk G M._m bm pre_cells [] _ _ _ _ _ _ _ _ _ _ X0' eq_refl Q G0)).
      intros optid a al le7 m7 t7 le7' m7' out7 Hok; discriminate Hok. }
    refine (fpx_trans _ _ _ _ _ _ _ F0 (fpx_trans _ _ _ _ _ _ _ (MN _ _ _ _ F1) (fpx_trans _ _ _ _ _ _ _ (MN _ _ _ _ F2) (fpx_trans _ _ _ _ _ _ _ (MN _ _ _ _ F3) (fpx_trans _ _ _ _ _ _ _ (MN _ _ _ _ F4) (MN _ _ _ _ F5))))));
      intros x J; unfold p1, btn_cells, joy_cells, pre_cells in *; cbn [In] in *; tauto.
  - rewrite (ld8 joy_cells _ _ eq_refl eq_refl F5), (ld8 btn_cells _ _ eq_refl eq_refl F4), (ld8 p1 _ _ eq_refl eq_refl F3), (ld8 p1 _ _ eq_refl eq_refl F2), (ld8 p1 _ _ eq_refl eq_refl F1). exact L0.
Qed.

(* ---- the warp of a Mario without floor keeps both words and m->floor ---- *)
Lemma ltw_ld : forall m w t m' vr ch z, evf m (Internal level_update.f_level_trigger_warp) [V0; w] t m' vr -> z + size_chunk ch <= 38 \/ 40 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z.
Proof using Hbm H12.
  intros m w t m' vr ch z Ev R. apply (Q2_load _ _ _ (LtwFrame.ltw_frame lp H12 bm _ _ _ _ _ Ev)). intros i Hi. split.
  - intros (g & Hin & Hg). pose proof (Genv.genv_vars_inj _ _ _ Hg Hbm) as E. subst g.
    assert (T : existsb (Pos.eqb level_update._gMarioStates) LtwFrame.ltw_ws = true) by (apply existsb_exists; exists level_update._gMarioStates; split; [ exact Hin | apply Pos.eqb_refl ]). vm_compute in T. discriminate T.
  - unfold LtwFrame.OFS_INV. intros (_ & R0). lia.
Qed.
Lemma warp_ld : forall le m t le' m' out ch z, le ! M._m = Some V0 -> xs le m warp_st t le' m' out -> z + size_chunk ch <= 38 \/ 40 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z.
Proof using Hbm H12.
  intros le m t le' m' out ch z G8 X R. unfold warp_st in X.
  apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr0 & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
  cbn in Hcf. injection Hcf as <- <- <-. apply RA.ev_fun in Evf as (bf & Hsf & ->); [ | apply PTree.gempty | reflexivity ].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ (linked12_LO_lvl lp H12) dm_ltw) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ em _ |- _ => apply eval_expr_Etempvar_val in He; rewrite G8 in He; injection He as <- end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end. exact (ltw_ld _ _ _ _ _ ch z Hcall R).
Qed.

(* ---- the geometry call: a Mario with a floor has the sound of this floor and this water level ---- *)
Notation WSND := PfDry.WSND.
Definition TBL (m : mem) : Prop := forall b z v, Genv.find_symbol G M._sTerrainSounds = Some b -> Mem.load Mint8signed m b z = Some v -> DryActOne.snd_ok v.
Lemma nk : forall s le m t le' m' out, le ! M._m = Some V0 -> xs le m s t le' m' out -> In s [wall_st wo1 wr1; wall_st wo2 wr2; ff_st M._t'46 M._t'47 M._t'48 M._t'1; null_st; ceil_st; gas_st; gpc 6] -> le' ! M._m = Some V0.
Proof using. intros s le m t le' m' out G0 X I0. rewrite (nset_ok _ _ _ _ _ _ _ _ _ _ X (proj1 (forallb_forall _ _) in_nset s I0)). exact G0. Qed.
Lemma g2_run : forall s le m t le' m' out, le ! M._m = Some V0 -> xs le m s t le' m' out -> In s [gpc 8; gpc 10; sq_st; gpc 12; gpc 13; gpc 14] -> fpx G bm gg [] m m' /\ le' ! M._m = Some V0.
Proof using H12 Hbm.
  intros s le m t le' m' out G0 X I0.
  refine (fpx_walk G M._m bm gg [] geo_ok _ _ _ _ _ _ _ _ _ X eq_refl (w_g s I0) G0).
  intros optid a al le1 m1 t1 le2 m2 out1 Hok _ Hx. rewrite (geo_memid lp H12 _ _ _ _ _ _ _ _ _ Hok Hx). apply fpx_refl.
Qed.
Lemma sym_nb : forall b, Genv.find_symbol G M._sTerrainSounds = Some b -> b <> bm /\ ~ UmiFoot.gblk G [M._gCameraMovementFlags] b.
Proof using Hbm.
  intros b S. split.
  - intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as E. vm_compute in E. discriminate E.
  - intros (x & [<- | []] & Hx). pose proof (Genv.genv_vars_inj _ _ _ S Hx) as E. vm_compute in E. discriminate E.
Qed.
Theorem geo_dry : forall m t m2 vr fh, evf m (Internal M.f_update_mario_geometry_inputs) [V0] t m2 vr -> TBL m2 ->
  Mem.load Mint16signed m2 bm 118 = Some (Vint (Int.repr (-11000))) -> Mem.load Mfloat32 m2 bm 112 = Some (Vsingle fh) -> Binary.is_finite 24 128 fh = true -> (Rdefinitions.Rle (Rdefinitions.IZR (-11000)) (Binary.B2R 24 128 fh)) ->
  FfWorld.floor_null bm m2 \/ exists i, Mem.load Mint32 m2 bm 20 = Some (Vint i) /\ i <> WSND.
Proof using H12 Hbm.
  intros m t m2 vr fh Hev Tb Lw Lf Ff Bf. destruct (UmiSplit.fc1 lp _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le0 & le' & t' & out & G0 & X). rewrite geo_body_eq in X.
  pose proof (proj1 (forallb_forall _ _) in_strt) as S.
  apply seq_n in X as (t1 & l1 & n1 & t1' & X1 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G0 X1 ltac:(cbn [In]; auto 20)) as G1.
  apply seq_n in X as (t2 & l2 & n2 & t2' & X2 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G1 X2 ltac:(cbn [In]; auto 20)) as G2.
  apply seq_n in X as (t3 & l3 & n3 & t3' & X3 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G2 X3 ltac:(cbn [In]; auto 20)) as G3.
  apply seq_n in X as (t4 & l4 & n4 & t4' & X4 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G3 X4 ltac:(cbn [In]; auto 20)) as G4.
  apply seq_n in X as (t5 & l5 & n5 & t5' & X5 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G4 X5 ltac:(cbn [In]; auto 20)) as G5.
  apply seq_n in X as (t6 & l6 & n6 & t6' & X6 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G5 X6 ltac:(cbn [In]; auto 20)) as G6.
  apply seq_n in X as (t7 & l7 & n7 & t7' & X7 & X); [ | apply S; cbn [In]; auto 20 ]. pose proof (nk _ _ _ _ _ _ _ G6 X7 ltac:(cbn [In]; auto 20)) as G7.
  clear X1 X2 X3 X4 X5 X6 X7 G0 G1 G2 G3 G4 G5 G6.
  apply seq_n in X as (t8 & l8 & n8 & t8' & X8 & X); [ | reflexivity ].
  apply RA.set_inv in X8 as (v8 & E8 & -> & -> & _). apply (rd lp bm _ _ _ Mint32 _ _ _ (Cf lp H12) ltac:(lia) eq_refl G7) in E8.
  match type of X with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (G8 : L ! M._m = Some V0) by (rewrite PTree.gso by (intros H; vm_compute in H; discriminate H); exact G7) end.
  apply RA.if_inv in X as (vc & b & Ec & Bc & X). destruct b.
  - right. unfold floor_br in X.
    apply seq_n in X as (u1 & k1 & a1 & u1' & Y1 & X); [ | apply S; cbn [In]; auto 20 ]. destruct (g2_run _ _ _ _ _ _ _ G8 Y1 ltac:(cbn [In]; auto 20)) as (_ & K1).
    apply seq_n in X as (u2 & k2 & a2 & u2' & Y2 & X); [ | apply S; cbn [In]; auto 20 ].
    rewrite g9_eq in Y2. apply seq_n in Y2 as (w1 & j1 & a1' & w1' & Z1 & Z2); [ | reflexivity ].
    apply RA.call_inv in Z1 as (tya & tyr & cc & vf & vargs & fd & vr0 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-. apply RA.ev_fun in Evf as (bf & Hsf & ->); [ | apply PTree.gempty | reflexivity ].
    rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_ts) Hsf Hff) in Hcall.
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ em _ |- _ => apply eval_expr_Etempvar_val in He; rewrite K1 in He; injection He as <- end.
    match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
    pose proof (TerrainSound.terrain_sound_value_contract G _ _ _ _ _ Hcall) as (-> & _). cbn [set_opttemp] in Z2.
    apply (st lp bm _ _ _ Mint32 _ _ _ _ _ _ _ (w_20) ltac:(lia) eq_refl ltac:(rewrite PTree.gso by exact (not_eq_sym t9_m); exact K1)) in Z2 as (v2 & v & E2 & Cv & Sv & -> & _).
    apply eval_expr_Etempvar_val in E2. rewrite PTree.gss in E2. injection E2 as <-.
    assert (K2 : (PTree.set t9 vr0 k1) ! M._m = Some V0) by (rewrite PTree.gso by exact (not_eq_sym t9_m); exact K1).
    apply seq_n in X as (u3 & k3 & a3 & u3' & Y3 & X); [ | apply S; cbn [In]; auto 20 ]. destruct (g2_run _ _ _ _ _ _ _ K2 Y3 ltac:(cbn [In]; auto 20)) as (F3 & K3).
    apply seq_n in X as (u4 & k4 & a4 & u4' & Y4 & X); [ | apply S; cbn [In]; auto 20 ]. destruct (g2_run _ _ _ _ _ _ _ K3 Y4 ltac:(cbn [In]; auto 20)) as (F4 & K4).
    apply seq_n in X as (u5 & k5 & a5 & u5' & Y5 & X); [ | apply S; cbn [In]; auto 20 ]. destruct (g2_run _ _ _ _ _ _ _ K4 Y5 ltac:(cbn [In]; auto 20)) as (F5 & K5).
    apply seq_n in X as (u6 & k6 & a6 & u6' & Y6 & X); [ | apply S; cbn [In]; auto 20 ]. destruct (g2_run _ _ _ _ _ _ _ K5 Y6 ltac:(cbn [In]; auto 20)) as (F6 & K6).
    destruct (g2_run _ _ _ _ _ _ _ K6 X ltac:(cbn [In]; auto 20)) as (F7 & _).
    pose proof (fpx_trans _ _ _ _ _ _ _ F3 (fpx_trans _ _ _ _ _ _ _ F4 (fpx_trans _ _ _ _ _ _ _ F5 (fpx_trans _ _ _ _ _ _ _ F6 F7)))) as FF. clear F3 F4 F5 F6 F7.
    assert (LL : forall ch bb z, (bb = bm -> off gg z (size_chunk ch) = true) -> Mem.load ch m2 bb z = Mem.load ch a2 bb z) by (intros ch bb z O; exact (UmiRow.fpx_ld lp bm gg [] _ _ ch bb z eq_refl FF O ltac:(intros (x & [] & _)))).
    destruct (DryActStep.tsa_dryT lp H12 bm a1 fh) with (6 := Hcall) as (_ & i & -> & Ni).
    + intros bb z w Sb Lb. destruct (sym_nb bb Sb) as (Nb & _). apply (Tb bb z w Sb). rewrite LL by (intros E; destruct (Nb E)). rewrite (Mem.load_store_other _ _ _ _ _ _ Sv) by (left; exact Nb). exact Lb.
    + rewrite <- Lw, LL by reflexivity. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ Sv). right. right. cbn. lia.
    + rewrite <- Lf, LL by reflexivity. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ Sv). right. right. cbn. lia.
    + exact Ff.
    + exact Bf.
    + exists i. split; [ | exact Ni ]. rewrite LL by reflexivity. cbn in Cv. injection Cv as <-. rewrite (Mem.load_store_same _ _ _ _ _ _ Sv). reflexivity.
  - left. unfold FfWorld.floor_null. change FfWorld.FFW_FLOOR with 104. rewrite (warp_ld _ _ _ _ _ _ Mint32 104 G8 X) by (right; lia). rewrite E8. f_equal.
    apply RA.ev_binop in Ec as (x1 & x2 & Ea & Eb & Sb). apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
    unfold nullp in Eb. apply RA.ev_cast in Eb as (w & Eb & C). apply eval_expr_Econst_int_val in Eb. subst w. cbn in C. injection C as <-.
    cbn in Sb. unfold cmp_ptr in Sb. cbn in Sb. destruct v8 as [ | i | | | | bb oo ]; cbn in Sb; try discriminate Sb.
    + destruct (Int.eq i (Int.repr 0)) eqn:Q; cbn in Sb; injection Sb as <-; cbn in Bc; [ | discriminate Bc ]. pose proof (Int.eq_spec i (Int.repr 0)) as Q'. rewrite Q in Q'. rewrite Q'. reflexivity.
    + match type of Sb with context [if ?c then _ else _] => destruct c end; cbn in Sb; try discriminate Sb. injection Sb as <-. cbn in Bc. discriminate Bc.
Qed.

(* ---- the row ---- *)
Variable MWF : mem -> Prop.
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Import HeightInvariant FrameSplit WMotRWorld.
Theorem in_row : forall fd v m t m' vr c, resolves lp mario._update_mario_inputs fd -> mem_ok_lp bm MWF m -> fworld lp bm m -> pre_of lp bm mario._update_mario_inputs v m ->
  fworld lp bm m' -> read_cells bm m c -> budget_ok c -> evf m fd [v] t m' vr ->
  Mem.load Mint32 m' bm 8 = Some (Vint Int.zero) /\ (FfWorld.floor_null bm m' \/ exists i, Mem.load Mint32 m' bm 20 = Some (Vint i) /\ i <> WSND).
Proof using All.
  intros fd v m t m' vr c Hr Hok Hw (Hgv & _) Hw' Hc Hb Hev.
  pose proof (OutParamSurface.resolve_pin_fd lp _ _ _ _ (linked12_LO_mario lp H12) UmiFoot.dm_umi Hr) as ->.
  pose proof Hw as (_ & HWd & _ & Had & Hf & _ & HAW & HL). pose proof Hf as (Hgn & (d & F) & FD). pose proof (proj1 (proj2 FD)) as SQ.
  destruct (UmiRow.umi_ptr lp _ _ _ _ _ Hev) as (b0 & o0 & ->).
  assert (Ev : b0 = bm /\ o0 = Ptrofs.zero) by (destruct Hgv as (gb & Hg & Hl); exact (Hgms m (proj2 (proj2 Hok)) gb b0 o0 Hg Hl)). destruct Ev as (-> & ->).
  destruct (GeoSquish.geo_in_fw lp bm m d c F HL ltac:(exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HWd))))))) Hc Hb) as (Gi & Dg).
  destruct (in_split m t m' vr Hev) as (m1 & t1 & m2 & vr1 & le2 & t2 & le' & out & Fp & L8 & Hg & Gm & Xs).
  set (rl := AnimKeep.ff_rlB bm d).
  assert (Hsr : forall b, is_static G b -> rblk rl b).
  { intros b (id & Hin & Hs). apply (AnimKeep.ff_rlB_sym G bm m d id b F); [ | exact Hs ]. unfold ff_statics in Hin. unfold FfWorld.ffw_reg_ids. cbn [In] in Hin |- *. destruct Hin as [<- | [<- | [<- | []]]]; auto. }
  assert (Hbr : rblk rl bm) by apply AnimKeep.ff_rlB_bm. pose proof (AnimKeep.WffB_of _ _ _ _ _ (FfWorld.ff_W _ _ _ _ F)) as W. fold rl in W.
  assert (V : Mem.valid_block m bm) by exact (ld_vb _ _ _ _ _ (FfWorld.ff_Lf _ _ _ _ F)).
  pose proof (fpx_stp G bm pre_cells _ _ eq_refl Fp) as S. pose proof (stp_wff G bm (FfWorld.fw_gp d) rl Hsr Hbr _ _ _ S W) as W1.
  assert (SQ1 : sq_data G m1) by exact (sq_data_keep2 G m m1 rl (FfWorld.fw_gp d) (fun ch b z Hv N => stp_nr G bm rl Hsr Hbr _ _ _ ch b z S Hv (FfWorld.allptr_nblk _ _ _ _ (proj1 W) N)) (proj2 W) SQ).
  assert (D1 : UmiSplit.dbg_off lp m1).
  { intros b Hs. destruct (dbg_nb lp bm Hbm b Hs) as (Nb & Ns). rewrite (stp_ld G bm _ _ _ Mint8signed b 0 S (ld_vb _ _ _ _ _ (Dg b Hs)) ltac:(intros i _; split; [ exact Ns | congruence ])). exact (Dg b Hs). }
  pose proof (geo_in_stp lp bm Hbm _ _ _ _ _ _ _ S V eq_refl eq_refl Gi) as Gi1. pose proof (stp_valid G bm _ _ _ _ S V) as V1.
  destruct (geo_squish lp H12 bm Hbm m1 _ _ _ _ _ _ _ _ _ Hsr Hbr W1 SQ1 V1 Gi1 Hg) as (_ & _ & _ & _ & D2 & _ & E2 & _).
  destruct (UmiSplit.umi_suf lp H12 bm Hbm _ _ _ _ _ _ Gm (D2 D1) Xs) as (Fs & _).
  assert (LS : forall ch b z, (b = bm -> off suf_cells z (size_chunk ch) = true) -> ~ UmiFoot.gblk G [M._gCameraMovementFlags] b -> Mem.load ch m' b z = Mem.load ch m2 b z) by (intros ch b z O N; exact (UmiRow.fpx_ld lp bm suf_cells _ _ _ ch b z eq_refl Fs O N)).
  assert (Nc : ~ UmiFoot.gblk G [M._gCameraMovementFlags] bm) by (intros (x & I0 & Hx); exact (UmiSplit.gl_cmf lp bm Hbm x bm I0 Hx eq_refl)).
  destruct E2 as (ma & xv & zv & hf & hc & (Sj & _) & P & _ & WLa & C).
  assert (C8 : Mem.load Mint32 m2 bm 8 = Mem.load Mint32 ma bm 8) by (destruct C as [(-> & _) | (_ & tw & vw & Hcall)]; [ reflexivity | exact (ltw_ld _ _ _ _ _ Mint32 8 Hcall ltac:(left; cbn; lia)) ]).
  assert (NB : bm <> bm -> False) by (intros N; exact (N eq_refl)).
  split.
  { rewrite (LS Mint32 bm 8 (fun _ => eq_refl) Nc), C8, (stp_bm G bm (Nbm lp bm Hbm) _ _ _ Mint32 8 Sj V1 eq_refl). exact L8. }
  assert (EF : FfWorld.floor_null bm m' <-> FfWorld.floor_null bm m2) by (unfold FfWorld.floor_null; change FfWorld.FFW_FLOOR with 104; rewrite (LS Mint32 bm 104 (fun _ => eq_refl) Nc); reflexivity).
  rewrite EF, (LS Mint32 bm 20 (fun _ => eq_refl) Nc).
  destruct C as [(-> & _) | (Z0 & tw & vw & Hcall)].
  2: { left. unfold FfWorld.floor_null. change FfWorld.FFW_FLOOR with 104. rewrite (ltw_ld _ _ _ _ _ Mint32 104 Hcall ltac:(right; lia)). exact Z0. }
  destruct P as ((y & f & Ly & Yk & Lf & Hfl & HP) & _ & _ & Lfh & _).
  assert (H1 : forall ch b z, (b = bm -> off pre_cells z (size_chunk ch) = true) -> Mem.load ch m1 b z = Mem.load ch m b z) by (intros ch b z O; exact (UmiRow.fpx_ld lp bm pre_cells [] _ _ ch b z eq_refl Fp O ltac:(intros (x & [] & _)))).
  assert (NRm : forall b z n, roff (FfWorld.ff_rl_of bm d) b z n -> b <> bm) by exact (FfWorld.ffw_roff_bm bm d).
  assert (KR1 : RegRange.keepR (FfWorld.ff_rl_of bm d) m m1) by (intros ch b z _ N; apply H1; intros E; exfalso; exact (NRm b _ _ N E)).
  pose proof (FfWorld.wptr_keep_rl G bm m m1 d F Hgn KR1) as WK1. pose proof Fp as (_ & N1 & P1).
  assert (WD1 : FfWorld.world_data G m1).
  { apply (FfWorld.floor_data_keep2 G m m1 (FfWorld.ff_rl_of bm d)) with (gp := FfWorld.fw_gp d); [ rewrite N1; apply Ple_refl | intros b o k p _ H; apply P1; exact H | exact KR1 | exact (FfWorld.ff_W _ _ _ _ F) | exact WK1 | exact FD ]. }
  destruct (UmiRow.budget_rng c Hb) as (Ry & Rg). assert (Y : UmiRow.yrng y) by (destruct Yk as [-> | ->]; auto).
  destruct (UmiRow.refresh_num G m1 y hf (proj1 WD1) Y HP) as ((Fh & Bh) & _).
  refine (geo_dry m1 t1 ma vr1 hf Hg _ WLa Lfh Fh (FLB_low _ Bh)).
  intros b z w Sb Lb. destruct (sym_nb b Sb) as (Nb & Ncb). rewrite <- (LS Mint8signed b z (fun E => False_ind _ (Nb E)) Ncb) in Lb.
  destruct Hw' as (_ & _ & _ & _ & _ & _ & _ & HL'). exact (PfDry.snd_cell G m' b z w (FfWorld.lvl_w_tabs _ _ HL') Sb Lb).
Qed.
End LP.
