(* ======================================================================= *)
(* GeoStay.v -- update_mario_geometry_inputs leaves a Mario who must stay    *)
(* put where he is, and so does update_mario_inputs.                        *)
(*   calm        no wall of the point's cell pushes it, at any height, for   *)
(*               a radius up to 50 (HoldMore.walls_off gives it)             *)
(*   geo_stay    the two wall tests give pos back (WallStay.f32_stay); the   *)
(*               floor search misses nothing above the death plane           *)
(*               (FfComplete.ff_complete), so the copy of the gfx position   *)
(*               does not run; the rest writes no pos (GeoSquish's pieces)   *)
(*   stay_umi2   update_mario_inputs in the frame world: STAY, and he has a  *)
(*               floor after it (the frame goes on to the dispatch)          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require object_list_processor mario math_util surface_collision level_update camera.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv
  MarioModel.MathGeomGated MarioModel.MathBodies MarioModel.RealFrameValue MarioModel.RealFrameLinked
  WMotRRequiresA.FloorList WMotRRequiresA.FloorHeight WMotRRequiresA.CeilPair WMotRRequiresA.FloorExec
  WMotRRequiresA.AirXc WMotRRequiresA.FpWalk WMotRRequiresA.BodyFrame WMotRRequiresA.LsContract
  WMotRRequiresA.UmiFoot WMotRRequiresA.GeoFoot WMotRRequiresA.GeoCalls WMotRRequiresA.GeoVals WMotRRequiresA.SquishData.
From SM64.Proofs.WMotRRequiresA Require Import GeoSquish.
From SM64.Proofs Require Import AGates NoAImpliesNoFlyLinked NoAActions EngineV2Consumer.
From SM64.Proofs.WMotRRequiresA Require UmiRow.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld HeightInvariant FfWorld AnimKeep FrameSplit RenderAnim UmiSplit FfComplete
  AirMatch FloorLow FloorBound SurfXf SurfFloat MplatKeep.
From SM64.Proofs.WMotRRequiresA Require LidReal LidPlat LidHold LidPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require TalkPush.
From SM64.Proofs.WMotRRequiresA Require Import WallOff HoldMore WallStay.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module CM := SM64.Proofs.WMotRRequiresA.LidHold.CM.
Module RA := RenderAnim.
Module LU := SM64.Generated.level_update.
Module SC := surface_collision.
Local Notation F32 := (Binary.is_finite 24 128).

(* at height b or more (2026-12-27: at the entry the walls are off from 2500 only) *)
Definition calm (ge : genv) (m : mem) (x b z : float32) : Prop := grid x z /\
  forall y r, Float32.cmp Cle b y = true -> F32 y = true -> F32 r = true -> Float32.cmp Cle r f50 = true -> clean ge m x y z r.
Lemma strip_calm : forall ge m v x b z, walls_off ge m v -> LidHold.near x z = true -> calm ge m x b z.
Proof. intros ge m v x b z W N. split; [ exact (near_grid _ _ N) | ]. intros y r _ Fy Fr Hr. exact (strip_clean ge m v x y z r W N Fy Fr Hr). Qed.
Lemma entry_calm : forall ge m v x z, walls_off ge m v -> LidHold.v_unl v = true -> LidHold.v_lids v <> [] -> LidHold.entry v = true ->
  at_entry x z = true -> calm ge m x (LidHold.fi 2500) z.
Proof.
  intros ge m v x z W U L En N. split; [ exact (entry_grid _ _ N) | ]. intros y r Hb Fy Fr Hr. refine (entry_clean ge m v x y z r W U L En N _ Fy Fr Hr).
  change (Cge) with (swap_comparison Cle). rewrite Float32.cmp_swap. exact Hb.
Qed.
Lemma calm_mono : forall ge m x b b' z, calm ge m x b z -> F32 b = true -> F32 b' = true -> Float32.cmp Cle b b' = true -> calm ge m x b' z.
Proof.
  intros ge m x b b' z (Gr & C) F F' L. split; [ exact Gr | ]. intros y r Hb Fy Fr Hr. apply (C y r); try assumption.
  apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle) in Hb; [ | assumption .. ]. apply (cmp_R Cle); [ assumption .. | ]. lra.
Qed.
(* the two wall tests are over his y *)
Lemma y_up : forall y o, LidHold.btw (-8000) 8000 y = true -> o = wo1 \/ o = wo2 -> Float32.cmp Cle y (Float32.add y o) = true.
Proof.
  intros y o H O. destruct (btw_v (-8000) 8000 y ltac:(lia) ltac:(lia) H) as (Fy & Ry).
  assert (B : LidHold.btw 0 60 o = true) by (destruct O as [-> | ->]; vm_compute; reflexivity). exact (add_up (-8000) 8000 y o ltac:(lia) ltac:(lia) H B).
Qed.

(* every hit is over -11000 *)
Lemma fd_lo : forall ge m, AirMatch.floor_data ge m -> forall h, Hit_at ge m h -> Float32.cmp Cgt c11000 h = false.
Proof.
  intros ge m Fd h Hh. destruct (Fd h Hh) as (Fi & _ & Wf). pose proof (FloorLow.wmotr_floor_dp _ Wf) as Lo.
  destruct (Float32.cmp Cgt c11000 h) eqn:C; [ exfalso | reflexivity ].
  destruct FloorBound.c11000_val as (V & Fc). apply (WallOff.cmp_R Cgt _ _ Fc Fi) in C. cbv iota in C. lra.
Qed.
Lemma y_ok : forall y, LidHold.btw (-8000) 8000 y = true ->
  F32 (Float32.add y wo1) = true /\ F32 (Float32.add y wo2) = true /\ exists Y, ycast (Vsingle y) = Vint Y /\ -8269 <= Int.signed Y <= 32767.
Proof.
  intros y H. destruct (btw_v (-8000) 8000 y ltac:(lia) ltac:(lia) H) as (Fy & Ry).
  split; [ | split ].
  - exact (proj1 (SurfFloat.add_fin (-8000) 8000 60 60 y wo1 ltac:(lia) ltac:(lia) (conj Fy Ry) (TalkPush.feq_fin wo1 60 ltac:(lia) ltac:(vm_compute; reflexivity)))).
  - exact (proj1 (SurfFloat.add_fin (-8000) 8000 30 30 y wo2 ltac:(lia) ltac:(lia) (conj Fy Ry) (TalkPush.feq_fin wo2 30 ltac:(lia) ltac:(vm_compute; reflexivity)))).
  - destruct (LidPlat.btw_cast (-8000) 8000 y ltac:(lia) ltac:(lia) H) as (Y & E & R). exists Y. split; [ exact E | lia ].
Qed.

Lemma sub1 : forall a b : Z * Z, incl [a] [a; b].  Proof. intros a b c [<- | []]. left. reflexivity. Qed.
Lemma sub2 : forall a b : Z * Z, incl [b] [a; b].  Proof. intros a b c [<- | []]. right. left. reflexivity. Qed.

Section GS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) LU._gMarioStates = Some bm.
Local Notation G := (lp_ge lp).
Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.
Let LOs : linkorder SC.prog lp := linked12_LO_surf lp H12.
Let HC : cenv_has G := cenv_has_link lp LOs.
Let Rffl : ffl_pinned G := res_link lp _ _ _ LOs dm_ffl.
Let Rwl : WallFind.wfl_pinned G := res_link lp _ _ _ LOs dm_wfl.
Let Rff : resolves_to G mario._find_floor SC.f_find_floor := res_link lp _ _ _ LOs dm_ff.
Let Rfc : resolves_to G mario._find_ceil SC.f_find_ceil := res_link lp _ _ _ LOs dm_fc.
Let Rfcl : CeilList.fcl_pinned G := res_link lp _ _ _ LOs dm_fcl.
Let Rfw : resolves_to G SC._find_wall_collisions SC.f_find_wall_collisions := res_link lp _ _ _ LOs dm_fw.
Local Notation V0 := (Vptr bm Ptrofs.zero).
Local Notation xs := (exec_stmt function_entry2 G empty_env).
Variables (gp : meminj) (rl : list (option val)).
Hypothesis Hsr : forall b, is_static G b -> rblk rl b.
Hypothesis Hbr : rblk rl bm.
Local Notation WB := (fun m => AnimKeep.WffB G m gp rl).
Let NB : ~ is_static G bm := Nbm lp bm Hbm.

Lemma numcalls_sym : exists bn, Genv.find_symbol G SC._gNumCalls = Some bn.
Proof.
  destruct ((prog_defmap SC.prog) ! SC._gNumCalls) as [gd|] eqn:E; [ | vm_compute in E; discriminate E ].
  exact (SymbolicLinking.linkorder_resolves_symbol lp SC.prog _ gd LOs E).
Qed.

(* ---- 1. the walls, in a memory that reads the surfaces as before ---- *)
Lemma c_unsig : forall c, 0 <= c <= Ptrofs.max_unsigned -> Ptrofs.unsigned (Ptrofs.repr c) = c.
Proof. intros c H. apply Ptrofs.unsigned_repr. exact H. Qed.
Lemma wh_part : forall m c hd, 0 <= c <= Ptrofs.max_unsigned -> wall_hd G m c hd -> part_head G m hd.
Proof. intros m c hd R (id & bp & I & S & L). exists id, bp, (Ptrofs.repr c). cbn [Mem.loadv]. rewrite (c_unsig c R). auto. Qed.
Lemma wb_lists : forall m, WB m -> lists_ok G m.
Proof.
  intros m W. split; [ intros id bp I S; exact (proj1 (w_part G gp rl m id bp W I S)) | ].
  intros c hd R H. refine (wf_weaken m _ _ hd (w_wf G gp rl m hd W (wh_part _ _ _ R H)) _). intros b _ _ [].
Qed.
Lemma calm_sk : forall m m' x b z, WB m -> sk G m m' -> calm G m x b z -> calm G m' x b z.
Proof.
  intros m m' x lb z W (N & P & Q) (Gr & C). split; [ exact Gr | ]. intros y r Hlb Fy Fr Hr c hd s Ec H O.
  assert (H0 : wall_hd G m c hd) by (destruct H as (id & bp & I & S & L); exists id, bp; rewrite (P id bp I S) in L; auto).
  pose proof (wh_part _ _ _ (cell_rg _ _ _ Gr Ec) H0) as Ph. pose proof W as (_ & _ & _ & _ & W4 & _ & W6 & _).
  assert (O0 : on_list m hd s) by (apply (ol_back_v m _ hd (proj1 (W6 hd Ph)) m' s); [ intros b i Hb V; exact (Q b Hb V Mint32 i) | exact O ]).
  intros b o E. destruct (C y r Hlb Fy Fr Hr c hd s Ec H0 O0 b o E) as (R & w & Wf & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  subst s. destruct (W4 hd _ Ph O0) as (b' & o' & E & V & _). injection E as <- <-.
  assert (Nb : ~ Plt b (Genv.genv_next G)) by (pose proof (proj2 (W6 hd Ph) b o O0) as L; unfold Plt, Ple in *; lia).
  unfold rd_wf in *. rewrite !CM.load_eq in *. rewrite !(Q b Nb V). exact Wf.
Qed.

Definition Pos3 (m : mem) (x y z : float32) : Prop :=
  Mem.load Mfloat32 m bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 m bm 64 = Some (Vsingle y) /\ Mem.load Mfloat32 m bm 68 = Some (Vsingle z).

Lemma wall_pos : forall o r le m t le' m' out x y z, WB m -> Mem.valid_block m bm -> calm G m x y z -> Pos3 m x y z -> Float32.cmp Cle y (Float32.add y o) = true ->
  F32 (Float32.add y o) = true -> F32 r = true -> Float32.cmp Cle r f50 = true ->
  le ! mario._m = Some V0 -> xs le m (wall_st o r) t le' m' out -> Pos3 m' x y z.
Proof.
  intros o r le m t le' m' out x y z W V (Gr & C) (Lx & Ly & Lz) Hb Fy Fr Hr Hg X. unfold wall_st in X.
  apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| apply PTree.gempty | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOs dm_wall) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 0) _ |- _ => apply (pel lp H12 bm _ _ _ _ _ _ (C0 lp H12) Hg) in He; subst end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 1) _ |- _ => apply (pel lp H12 bm _ _ _ _ _ _ (C1 lp H12) Hg) in He; subst end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 2) _ |- _ => apply (pel lp H12 bm _ _ _ _ _ _ (C2 lp H12) Hg) in He; subst end.
  repeat match goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => apply RA.ev_single in He; subst end.
  repeat match goal with
    | K : sem_cast (Vptr ?b1 ?o1) _ _ _ = Some ?w |- _ => change (Some (Vptr b1 o1) = Some w) in K; injection K as <-
    | K : sem_cast (Vsingle ?f1) _ _ _ = Some ?w |- _ => change (Some (Vsingle f1) = Some w) in K; injection K as <- end.
  assert (S : WallStay.stays G m bm 60 x y z m').
  { refine (proj2 (f32_stay G HC (LidReal.Hcs lp H12) Rwl numcalls_sym Rfw m bm 60 x y z o r ltac:(lia) Lx Ly Lz Hr (wb_lists m W) _ Gr (C _ _ Hb Fy Fr Hr) t m' vr Hcall)).
    intros bn S. assert (St : is_static G bn) by (exists SC._gNumCalls; split; [ unfold ff_statics; cbn [In]; auto | exact S ]).
    split; [ exact (w_static G gp rl m bn W St) | intros ->; exact (NB St) ]. }
  destruct S as (_ & S1 & S2 & S3). split; [ exact S1 | split; [ exact S2 | exact S3 ] ].
Qed.

(* ---- 2. the floor search does not miss ---- *)
Lemma ff_hit : forall tx ty tz tr le m t le' m' out x y z,
  forallb (fun x => negb (Pos.eqb x mario._m)) [tx; ty; tz; tr]
  && negb (Pos.eqb tx ty) && negb (Pos.eqb tx tz) && negb (Pos.eqb ty tz) = true ->
  WB m -> Mem.valid_block m bm -> AirMatch.floor_data G m -> grid x z -> LidHold.btw (-8000) 8000 y = true -> Pos3 m x y z ->
  le ! mario._m = Some V0 -> xs le m (ff_st tx ty tz tr) t le' m' out ->
  Stp G bm [(104, 4); (112, 4)] m m' /\ exists f, Mem.load Mint32 m' bm 104 = Some f /\ f <> Vint Int.zero.
Proof.
  intros tx ty tz tr le m t le' m' out x y z Hn W V Fd Gr By (Lx & Ly & Lz) Hg X. unfold ff_st in X.
  cbn [forallb] in Hn.
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff, Pos.eqb_neq in H end.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (xv & Ex & -> & -> & _).
  apply seq_n in X4 as (t5 & le5 & m5 & t6 & X5 & X6); [| reflexivity].
  apply RA.set_inv in X5 as (yv & Ey & -> & -> & _).
  apply seq_n in X6 as (t7 & le7 & m7 & t8 & X7 & X8); [| reflexivity].
  apply RA.set_inv in X7 as (zv & Ez & -> & -> & _).
  assert (G1 : (PTree.set tx xv le) ! mario._m = Some V0) by (rewrite PTree.gso by congruence; exact Hg).
  assert (G2 : (PTree.set ty yv (PTree.set tx xv le)) ! mario._m = Some V0) by (rewrite PTree.gso by congruence; exact G1).
  assert (G3 : (PTree.set tz zv (PTree.set ty yv (PTree.set tx xv le))) ! mario._m = Some V0)
    by (rewrite PTree.gso by congruence; exact G2).
  apply (rd lp bm _ _ _ Mfloat32 _ _ _ (C0 lp H12) ltac:(lia) eq_refl Hg) in Ex.
  apply (rd lp bm _ _ _ Mfloat32 _ _ _ (C1 lp H12) ltac:(lia) eq_refl G1) in Ey.
  apply (rd lp bm _ _ _ Mfloat32 _ _ _ (C2 lp H12) ltac:(lia) eq_refl G2) in Ez.
  rewrite Lx in Ex. injection Ex as <-. rewrite Ly in Ey. injection Ey as <-. rewrite Lz in Ez. injection Ez as <-.
  apply RA.call_inv in X8 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| apply PTree.gempty | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ Rff Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => apply (adr lp bm _ _ _ _ _ _ _ (Cf lp H12) G3) in He; subst end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar tx _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite !PTree.gso in He by congruence; rewrite PTree.gss in He; injection He as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar ty _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite PTree.gso in He by congruence; rewrite PTree.gss in He; injection He as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar tz _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <- end.
  cbn [typeof] in *.
  repeat match goal with Hc : sem_cast _ tfloat tfloat _ = Some _ |- _ => apply cast_f in Hc; subst end.
  destruct Gr as (Xi & Zi & EX & EZ & RX & RZ). destruct (y_ok y By) as (_ & _ & Yi & EY & RY).
  pose proof W as (_ & W').
  destruct (ff_stp G bm gp rl Hsr Hbr NB HC Rffl m _ _ _ 104 _ _ _ W V ltac:(lia) Hcall) as (S1 & _).
  assert (Cm : exists F, Mem.loadv Mint32 m1 (Vptr bm (Ptrofs.repr 104)) = Some F /\ F <> Vint Int.zero).
  { eapply (FfComplete.ff_complete G HC Rffl m) with (X := Xi) (Y := Yi) (Z := Zi);
      [ exact EX | exact EY | exact EZ | exact RX | exact RY | exact RZ | exact V | | exact (Wff_dp _ _ _ _ _ W') | | | | exact (fd_lo G m Fd) | exact Hcall ].
    - intros id b I S. assert (St : is_static G b) by (exists id; auto). split; [ exact (w_static G gp rl m b W St) | intros ->; exact (NB St) ].
    - intros bp S ->. exact (proj2 (w_part G gp rl m _ _ W (or_introl eq_refl) S) Hbr).
    - intros hd Fh. refine (wf_weaken m _ _ hd (w_wf G gp rl m hd W (floor_head_part _ _ _ Fh)) _). intros b _ N ->. exact (N Hbr).
    - intros hd b o Fh O. pose proof (floor_head_part _ _ _ Fh) as Ph. destruct (w_on G gp rl m hd _ W Ph O) as (b' & o' & E & Vb & N). injection E as <- <-.
      split; [ exact Vb | split; [ intros ->; exact (N Hbr) | ] ].
      destruct W' as (_ & _ & _ & _ & Ty & _). destruct (Ty hd b o Ph O) as (ty0 & L & I). exists ty0. split; [ exact L | ].
      rewrite WMotRWorld.wmotr_surface_types_value in I. cbn [In] in I. lia. }
  destruct Cm as (f & Lf & Nf). cbn [Mem.loadv] in Lf. change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Lf.
  cbn [set_opttemp] in X2.
  match type of X2 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G4 : L ! mario._m = Some V0) by (rewrite PTree.gso by congruence; exact G3) end.
  apply (st lp bm _ _ _ Mfloat32 _ _ _ _ _ _ _ (Cfh lp H12) ltac:(lia) eq_refl G4) in X2 as (v2 & v & _ & _ & Sv & _ & _).
  split.
  { apply (stp_trans G bm _ _ _ _ (stp_mono G bm [(104, 4)] [(104, 4); (112, 4)] _ _ (sub1 _ _) S1)).
    apply (stp_mono G bm [(112, 4)]); [ exact (sub2 _ _) | ].
    refine (st_stp G bm _ _ _ Mfloat32 112 _ _ (stp_refl G bm _ _) _ Sv). reflexivity. }
  exists f. split; [ | exact Nf ]. rewrite (Mem.load_store_other _ _ _ _ _ _ Sv) by (right; cbn [size_chunk]; lia). exact Lf.
Qed.

(* the ceiling search writes ceil and ceilHeight *)
Lemma ceil_stp : forall le m t le' m' out, WB m -> Mem.valid_block m bm -> le ! mario._m = Some V0 ->
  xs le m ceil_st t le' m' out -> Stp G bm [(100, 4); (108, 4)] m m'.
Proof.
  intros le m t le' m' out W V Hg X. unfold ceil_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (v3 & _ & -> & -> & _).
  assert (G1 : (PTree.set mario._t'40 v3 le) ! mario._m = Some V0) by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact Hg).
  apply RA.call_inv in X4 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| apply PTree.gempty | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_vfc) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ mposa _ |- _ => apply (parr lp H12 bm _ _ _ G1) in He; subst end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => apply (adr lp bm _ _ _ _ _ _ _ (Cc lp H12) G1) in He; subst end.
  repeat match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  destruct (vfc_stp G bm gp rl Hsr Hbr NB HC Rfcl Rfc m _ _ _ _ W V Hcall) as (S1 & _).
  cbn [set_opttemp] in X2.
  match type of X2 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G4 : L ! mario._m = Some V0) by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact G1) end.
  apply (st lp bm _ _ _ Mfloat32 _ _ _ _ _ _ _ (Cch lp H12) ltac:(lia) eq_refl G4) in X2 as (v2 & v & _ & _ & Sv & _ & _).
  apply (stp_trans G bm _ _ _ _ (stp_mono G bm [(100, 4)] [(100, 4); (108, 4)] _ _ (sub1 _ _) S1)).
  apply (stp_mono G bm [(108, 4)]); [ exact (sub2 _ _) | ].
  refine (st_stp G bm _ _ _ Mfloat32 108 _ _ (stp_refl G bm _ _) _ Sv). reflexivity.
Qed.

(* m->floor == NULL, as tested *)
Lemma eqn_test : forall ml le m f v b, WB ml -> FL G ml f -> f <> Vint Int.zero -> le ! mario._t'41 = Some f ->
  eval_expr G empty_env le m (Ebinop Oeq (Etempvar mario._t'41 (tptr tSf)) nullp tint) v ->
  bool_val v tint m = Some b -> b = false.
Proof.
  intros ml le m f v b W Hf Nf Hl E B.
  apply RA.ev_binop in E as (a1 & a2 & Ea & Eb & Sb). apply eval_expr_Etempvar_val in Ea.
  rewrite Hl in Ea. injection Ea as <-.
  unfold nullp in Eb. apply RA.ev_cast in Eb as (w & Eb & C). apply eval_expr_Econst_int_val in Eb. subst w.
  cbn in C. injection C as <-.
  destruct Hf as [-> | (hd & Hp & Ho)]; [ destruct (Nf eq_refl) | ].
  destruct (w_on G gp rl ml hd f W Hp Ho) as (bs & os & -> & _).
  destruct b; [ exfalso | reflexivity ]. cbn in Sb. unfold cmp_ptr in Sb. cbn in Sb.
  match type of Sb with context [if ?c then _ else _] => destruct c end; cbn in Sb; try discriminate Sb.
  injection Sb as <-. cbn in B. discriminate B.
Qed.

(* ---- 3. from the floor search on: J of the memory after the walls ---- *)
Section REST.
Variables (m0 : mem) (x y z : float32).
Hypothesis W0 : WB m0.
Hypothesis SQ : sq_data G m0.
Hypothesis Vm : Mem.valid_block m0 bm.
Hypothesis Fd : AirMatch.floor_data G m0.
Hypothesis Gr : grid x z.
Hypothesis By : LidHold.btw (-8000) 8000 y = true.
Hypothesis P0 : Pos3 m0 x y z.
Hypothesis Gy : Float32.cmp Clt y gas_lim = false.
Hypothesis En : env_null G m0.
Variable bM : block.
Hypothesis Nob : bM <> bm.
Local Notation JJ := (J lp bm m0 y y).
Local Notation SS := (St lp bm m0 y y).
Ltac inr := cbn [In]; auto 12.

Lemma floor_jj : forall le m t le' m' out xv zv hf hc, SS le m xv zv hf hc ->
  xs le m floor_br t le' m' out -> JJ m' /\ PF lp bm m0 y y m' xv zv hf /\ ~ FfWorld.floor_null bm m'.
Proof using All.
  intros le m t le' m' out xv zv hf hc H0 X. unfold floor_br in X.
  eapply (st_seq lp H12 bm Hbm) with (xv := xv) (zv := zv) (hf := hf) (hc := hc) in X as (le1 & m1 & t1 & H1 & X); [ | eassumption .. | inr | exact H0 ].
  eapply (st_seq lp H12 bm Hbm) with (xv := xv) (zv := zv) (hf := hf) (hc := hc) in X as (le2 & m2 & t2 & H2 & X); [ | eassumption .. | inr | exact H1 ].
  eapply (st_seq lp H12 bm Hbm) with (xv := xv) (zv := zv) (hf := hf) (hc := hc) in X as (le3 & m3 & t3 & H3 & X); [ | eassumption .. | inr | exact H2 ].
  assert (H4 : exists le4 t4, SS le4 m3 xv zv hf hc
            /\ xs le4 m3 (Ssequence (gpc 12) (Ssequence (gpc 13) (gpc 14))) t4 le' m' out).
  { destruct H3 as (J3 & G3 & P3 & Q3 & W3 & Gl3 & Fn3).
    assert (SR : forall t4 le4 m4 o4, xs le3 m3 sq_st t4 le4 m4 o4 -> m4 = m3 /\ o4 = Out_normal /\ le4 ! mario._m = Some V0)
      .
    { intros t4 le4 m4 o4 X1. exact (sq_run lp H12 bm gp rl m0 Hsr Hbr W0 SQ y y bM Nob _ _ _ _ _ _ _ _ _ _ J3 G3 P3 Q3 X1). }
    apply RA.seq_inv in X as [(t4 & le4 & m4 & t5 & X1 & X) | (X1 & Nn)];
      destruct (SR _ _ _ _ X1) as (E4 & O4 & G4); [subst m4 | contradiction].
    exists le4, t5. split; [| exact X].
    split; [exact J3 |]. split; [exact G4 |]. split; [exact P3 |]. split; [exact Q3 |]. split; [exact W3 |].
    split; [| exact Fn3].
    pose proof gas_nset as F. cbn [forallb] in F. apply andb_true_iff in F as (F & _).
    rewrite (nset_ok _ _ _ _ _ _ _ _ _ _ X1 F). exact Gl3. }
  destruct H4 as (le4 & t4 & H4 & X4). clear X.
  eapply (st_seq lp H12 bm Hbm) with (xv := xv) (zv := zv) (hf := hf) (hc := hc) in X4 as (le5 & m5 & t5 & H5 & X); [ | eassumption .. | inr | exact H4 ].
  eapply (st_seq lp H12 bm Hbm) with (xv := xv) (zv := zv) (hf := hf) (hc := hc) in X as (le6 & m6 & t6 & H6 & X); [ | eassumption .. | inr | exact H5 ].
  destruct H6 as (J6 & G6 & P6 & Q6 & W6 & Gl6 & Fn6).
  pose proof (proj1 (gast_run lp H12 bm m0 y y bM Nob Gy Gy _ _ _ _ _ _ J6 G6 Gl6 X)) as E. subst m'. split; [ exact J6 | split; [ exact P6 | exact Fn6 ] ].
Qed.

Lemma rest_jj : forall le t le' m' out, le ! mario._m = Some V0 ->
  xs le m0 (Ssequence (ff_st mario._t'46 mario._t'47 mario._t'48 mario._t'1)
      (Ssequence null_st (Ssequence ceil_st (Ssequence gas_st (Ssequence (gpc 6)
        (Ssequence (Sset mario._t'12 e_floor)
          (Sifthenelse (Ebinop One (Etempvar mario._t'12 (tptr tSf)) nullp tint)
             floor_br warp_st))))))) t le' m' out -> JJ m' /\ Pos3 m' x y z /\ ~ FfWorld.floor_null bm m'.
Proof using All.
  intros le t le' m' out Hg X. pose proof P0 as (Lx & Ly & Lz).
  pose proof (J0 lp bm m0 y y Ly) as Ji.
  apply seq_n in X as (t3 & le3 & m3 & t3' & X3 & X); [| reflexivity].
  assert (R3 : JJ m3 /\ le3 ! mario._m = Some V0 /\ (exists hf, PF lp bm m0 y y m3 (Vsingle x) (Vsingle z) hf)
    /\ exists f, Mem.load Mint32 m3 bm 104 = Some f /\ f <> Vint Int.zero).
  { assert (Hn : forallb (fun x => negb (Pos.eqb x mario._m)) [mario._t'46; mario._t'47; mario._t'48; mario._t'1]
       && negb (Pos.eqb mario._t'46 mario._t'47) && negb (Pos.eqb mario._t'46 mario._t'48) && negb (Pos.eqb mario._t'47 mario._t'48) = true) by (vm_compute; reflexivity).
    destruct (ff_run lp H12 bm Hbm gp rl m0 Hsr Hbr W0 Vm y y bM Nob _ _ _ _ _ _ _ _ _ _ Hn Ji Hg X3) as (J3 & G3 & _ & xv & zv & hf & P3). destruct (ff_hit _ _ _ _ _ _ _ _ _ _ _ _ _ Hn W0 Vm Fd Gr By P0 Hg X3) as (S3 & f & Lf & Nf).
    split; [ exact J3 | split; [ exact G3 | ] ]. split; [ | eauto ]. exists hf. pose proof P3 as (_ & A & B & _).
    rewrite (stp_bm G bm NB _ _ _ Mfloat32 60 S3 Vm eq_refl), Lx in A. rewrite (stp_bm G bm NB _ _ _ Mfloat32 68 S3 Vm eq_refl), Lz in B.
    injection A as <-. injection B as <-. exact P3. }
  clear X3. destruct R3 as (J3 & G3 & (hf & P3) & f & Lf & Nf).
  pose proof (J_w lp bm gp rl m0 Hsr Hbr W0 y y m3 J3) as W3.
  assert (N4 : exists le4 t4, le4 ! mario._m = Some V0 /\ xs le4 m3 (Ssequence ceil_st (Ssequence gas_st (Ssequence (gpc 6)
        (Ssequence (Sset mario._t'12 e_floor)
          (Sifthenelse (Ebinop One (Etempvar mario._t'12 (tptr tSf)) nullp tint)
             floor_br warp_st))))) t4 le' m' out).
  { assert (NR : forall t4 le4 m4 o4, xs le3 m3 null_st t4 le4 m4 o4 -> m4 = m3 /\ o4 = Out_normal /\ le4 ! mario._m = Some V0).
    { clear X. intros t4 le4 m4 o4 X. unfold null_st in X.
      apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
      apply RA.set_inv in X1 as (v1 & E1 & -> & -> & _).
      apply (rd lp bm _ _ _ Mint32 _ _ _ (Cf lp H12) ltac:(lia) eq_refl G3) in E1. rewrite Lf in E1. injection E1 as <-.
      apply RA.if_inv in X2 as (vc & b & Ec & Bc & X2).
      destruct P3 as ((y' & f' & _ & _ & Lf' & FLf & _) & _). rewrite Lf in Lf'. injection Lf' as <-.
      assert (Eb : b = false) by exact (eqn_test m0 _ _ _ _ _ W0 FLf Nf (PTree.gss _ _ _) Ec Bc).
      subst b. apply RA.skip_inv in X2 as (-> & -> & ->). split; [ reflexivity | split; [ reflexivity | ] ].
      rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH). exact G3. }
    apply RA.seq_inv in X as [(t4 & le4 & m4 & t5 & X1 & X) | (X1 & Nn)]; destruct (NR _ _ _ _ X1) as (E4 & O4 & G4); [ subst m4 | contradiction ].
    exists le4, t5. split; [ exact G4 | exact X ]. }
  clear X G3 le3. destruct N4 as (le4 & t4 & G4 & X).
  apply seq_n in X as (t5 & le5 & m5 & t5' & X5 & X); [| reflexivity].
  assert (JV : forall m, JJ m -> Mem.valid_block m bm) by (intros m HJ; eapply J_v; eassumption).
  pose proof (ceil_stp _ _ _ _ _ _ W3 (JV _ J3) G4 X5) as S5.
  destruct (ceil_run lp H12 bm Hbm gp rl m0 Hsr Hbr W0 Vm y y bM Nob _ _ _ _ _ _ _ _ _ J3 G4 P3 X5) as (J5 & G5 & _ & P5 & hc & Q5).
  apply seq_n in X as (t6 & le6 & m6 & t6' & X6 & X); [| reflexivity].
  destruct (gas_run lp H12 bm Hbm m0 Vm y y bM Nob En _ _ _ _ _ _ J5 G5 X6) as (S6 & J6 & G6 & _ & Gl6).
  assert (P6 : PF lp bm m0 y y m6 (Vsingle x) (Vsingle z) hf) by (eapply PF_keep; [ exact Hbm | exact S6 | exact (JV _ J5) | reflexivity | exact P5 ]).
  assert (Q6 : PC lp bm m0 m6 (Vsingle x) (Vsingle z) hc) by (eapply PC_keep; [ exact Hbm | exact S6 | exact (JV _ J5) | reflexivity | exact Q5 ]).
  apply seq_n in X as (t7 & le7 & m7 & t7' & X7 & X); [| reflexivity].
  destruct (rest_run lp H12 bm Hbm m0 Vm y y (gpc 6) _ _ _ _ _ _ (or_introl eq_refl) J6 G6 X7) as (S7 & J7 & G7).
  assert (P7 : PF lp bm m0 y y m7 (Vsingle x) (Vsingle z) hf) by (eapply PF_keep; [ exact Hbm | exact S7 | exact (JV _ J6) | reflexivity | exact P6 ]).
  assert (Q7 : PC lp bm m0 m7 (Vsingle x) (Vsingle z) hc) by (eapply PC_keep; [ exact Hbm | exact S7 | exact (JV _ J6) | reflexivity | exact Q6 ]).
  pose proof (wat_run lp H12 bm Hbm m0 y y bM Nob En _ _ _ _ _ _ J6 G6 X7) as W7.
  assert (Gl7 : le7 ! mario._gasLevel = Some (Vsingle c11000))
    by (rewrite (nset_in lp (gpc 6) _ _ _ _ _ _ (or_introl eq_refl) X7); exact Gl6).
  apply seq_n in X as (t8 & le8 & m8 & t8' & X8 & X); [| reflexivity].
  apply RA.set_inv in X8 as (v8 & E8 & -> & -> & _).
  apply (rd lp bm _ _ _ Mint32 _ _ _ (Cf lp H12) ltac:(lia) eq_refl G7) in E8.
  assert (Lf7 : Mem.load Mint32 m7 bm 104 = Some f).
  { rewrite (stp_bm G bm NB _ _ _ Mint32 104 S7 (JV _ J6) eq_refl), (stp_bm G bm NB _ _ _ Mint32 104 S6 (JV _ J5) eq_refl),
      (stp_bm G bm NB _ _ _ Mint32 104 S5 (JV _ J3) eq_refl). exact Lf. }
  rewrite Lf7 in E8. injection E8 as <-.
  match type of X with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G8 : L ! mario._m = Some V0) by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact G7);
    assert (Gl8 : L ! mario._gasLevel = Some (Vsingle c11000)) by (rewrite PTree.gso by (intros HH; vm_compute in HH; discriminate HH); exact Gl7) end.
  assert (Hf8 : FL G m0 f).
  { destruct P7 as ((y' & f' & _ & _ & L & Hf & _) & _). rewrite Lf7 in L. injection L as <-. exact Hf. }
  apply RA.if_inv in X as (vc & b & Ec & Bc & X).
  pose proof (nn_test lp gp rl m0 W0 _ _ _ _ _ Hf8 (PTree.gss _ _ _) Ec Bc) as Hn.
  destruct b; [ | destruct (Nf Hn) ].
  assert (S8 : SS (PTree.set mario._t'12 f le7) m7 (Vsingle x) (Vsingle z) hf hc).
  { split; [exact J7 |]. split; [exact G8 |]. split; [exact P7 |]. split; [exact Q7 |].
    split; [exact W7 |]. split; [exact Gl8 |]. rewrite Lf7. intros E. injection E as E. exact (Hn E). }
  destruct (floor_jj _ _ _ _ _ _ _ _ _ _ S8 X) as (Jf & Pf & Nn).
  split; [ exact Jf | ]. split; [ | exact Nn ]. destruct Pf as (_ & A & B & _). destruct Jf as (_ & _ & y' & Ly' & Ey'). unfold yok in Ey'.
  assert (y' = y) by (destruct Ey'; assumption). subst y'. split; [ exact A | split; [ exact Ly' | exact B ] ].
Qed.
End REST.

(* ---- 4. the whole call ---- *)
Section CALL.
Variables (x y z : float32) (bM : block).
Hypothesis By : LidHold.btw (-8000) 8000 y = true.
Hypothesis Nob : bM <> bm.
Record GW (m : mem) : Prop := {
  gw_w : WB m; gw_sq : sq_data G m; gw_v : Mem.valid_block m bm; gw_fd : AirMatch.floor_data G m;
  gw_en : env_null G m; gw_c : calm G m x y z; gw_p : Pos3 m x y z }.
Lemma gw_stp : forall ws m m', Stp G bm ws m m' -> Pos3 m' x y z -> GW m -> GW m'.
Proof using Hsr Hbr Hbm.
  intros ws m m' S P' [W SQ V Fd En C _]. pose proof (stp_sk lp bm Hbm gp rl Hsr Hbr ws m m' S W) as K. split.
  - exact (stp_wff G bm gp rl Hsr Hbr _ _ _ S W).
  - exact (sk_sq G _ _ _ _ _ K (proj2 W) SQ).
  - exact (stp_valid G bm _ _ _ _ S V).
  - intros h H. exact (Fd h (Hit_back lp bm gp rl m Hsr Hbr W ws m' h S H)).
  - intros b Hb. destruct (env_st lp bm Hbm b Hb) as (N & N'). pose proof (En b Hb) as L.
    rewrite (stp_ld G bm _ _ _ Mint32 b 0 S (ld_vb _ _ _ _ _ L)); [ exact L | ]. intros i _. split; [ exact N' | intros E; exfalso; exact (N E) ].
  - exact (calm_sk _ _ _ _ _ W K C).
  - exact P'.
Qed.
Theorem geo_pos : forall m t m' vr, GW m ->
  eval_funcall function_entry2 G m (Internal mario.f_update_mario_geometry_inputs) [V0] t m' vr -> Stp G bm WA m m' /\ Pos3 m' x y z /\ ~ FfWorld.floor_null bm m'.
Proof using All.
  intros m t m' vr Gw Hev. destruct (y_ok y By) as (F1 & F2 & _).
  destruct (UmiSplit.fc1 lp _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le & le' & t' & out & Hg & X).
  rewrite geo_body_eq in X. pose proof Gw as [W SQ V Fd En C P].
  apply seq_n in X as (t1 & le1 & m1 & t1' & X1 & X); [| reflexivity].
  destruct (wall_run lp H12 bm Hbm gp rl m Hsr Hbr W V y y _ _ _ _ _ _ _ _ (J0 lp bm m y y (proj1 (proj2 P))) Hg X1) as ((S1 & _) & -> & _).
  pose proof (wall_pos _ _ _ _ _ _ _ _ _ _ _ W V C P (y_up y _ By (or_introl eq_refl)) F1 (eq_refl : F32 wr1 = true) (ltac:(vm_compute; reflexivity) : Float32.cmp Cle wr1 f50 = true) Hg X1) as P1.
  pose proof (gw_stp _ _ _ S1 P1 Gw) as Gw1. clear W SQ V Fd En C P. pose proof Gw1 as [W SQ V Fd En C P].
  apply seq_n in X as (t2 & le2 & m2 & t2' & X2 & X); [| reflexivity].
  destruct (wall_run lp H12 bm Hbm gp rl m1 Hsr Hbr W V y y _ _ _ _ _ _ _ _ (J0 lp bm m1 y y (proj1 (proj2 P))) Hg X2) as ((S2 & _) & -> & _).
  pose proof (wall_pos _ _ _ _ _ _ _ _ _ _ _ W V C P (y_up y _ By (or_intror eq_refl)) F2 (eq_refl : F32 wr2 = true) (ltac:(vm_compute; reflexivity) : Float32.cmp Cle wr2 f50 = true) Hg X2) as P2.
  pose proof (gw_stp _ _ _ S2 P2 Gw1) as [W' SQ' V' Fd' En' C' P'].
  destruct (btw_v (-8000) 8000 y ltac:(lia) ltac:(lia) By) as (Fy & Ry).
  destruct (rest_jj m2 x y z W' SQ' V' Fd' (proj1 C') By P' (gas_above y Fy ltac:(lra)) En' bM Nob _ _ _ _ _ Hg X) as ((S3 & _) & P3 & Nn).
  split; [ | split; [ exact P3 | exact Nn ] ].
  exact (stp_trans G bm _ _ _ _ S1 (stp_trans G bm _ _ _ _ S2 S3)).
Qed.

(* ---- 5. STAY ---- *)
Lemma stp_stay : forall m m' oo, Stp G bm WA m m' -> Mem.valid_block m bm -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) ->
  Pos3 m x y z -> Pos3 m' x y z -> Mem.load Mint32 m bm 136 = Some (Vptr bM oo) ->
  Genv.find_symbol G object_list_processor._gObjectPool = Some bM -> STAY G bm m m'.
Proof using Hbm.
  intros m m' oo S V VG (Lx & Ly & Lz) (Lx' & Ly' & Lz') Lo Sp.
  assert (ST : forall id b, existsb (Pos.eqb id) (LU._gMarioStates :: ff_statics) = false -> Genv.find_symbol G id = Some b -> forall ch i, Mem.load ch m' b i = Mem.load ch m b i).
  { intros id b E Hs ch i. apply (stp_ld G bm _ _ _ ch b i S (VG _ _ Hs)).
    assert (N : forall g, In g (LU._gMarioStates :: ff_statics) -> Genv.find_symbol G g <> Some b).
    { intros g I Hg. pose proof (Genv.genv_vars_inj _ _ _ Hs Hg) as Eq. subst g.
      assert (T : existsb (Pos.eqb id) (LU._gMarioStates :: ff_statics) = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
    intros k _. split; [ intros (g & I & Hg); exact (N g (or_intror I) Hg) | intros ->; destruct (N _ (or_introl eq_refl) Hbm) ]. }
  assert (EO : existsb (Pos.eqb object_list_processor._gObjectPool) (LU._gMarioStates :: ff_statics) = false) by (vm_compute; reflexivity).
  pose proof (ST _ _ EO Sp) as SO. clear EO.
  split.
  - clear SO. assert (K : forall ch i, off WA i (size_chunk ch) = true -> Mem.load ch m' bm i = Mem.load ch m bm i)
      by (intros ch i O; exact (stp_bm G bm NB _ _ _ ch i S V O)).
    intros i ch I. unfold bm_cells in I. cbn [In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | []]]]]]]]; injection I as <- <-;
      [ apply K; reflexivity | apply K; reflexivity | rewrite Lx'; symmetry; exact Lx | rewrite Ly'; symmetry; exact Ly | rewrite Lz'; symmetry; exact Lz
      | apply K; reflexivity | apply K; reflexivity ].
  - intros id b ch i I Hs. apply (ST id b); [ | exact Hs ]. unfold stay_ids in I. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
  - intros pool mo d L _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
  - intros pool mo k L _ _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
Qed.
Lemma stp_dbg : forall m m', Stp G bm WA m m' -> UmiSplit.dbg_off lp m -> UmiSplit.dbg_off lp m'.
Proof using Hbm.
  intros m m' S D b Hs. destruct (dbg_nb lp bm Hbm b Hs) as (Nb & Ns).
  rewrite (stp_ld G bm _ _ _ Mint8signed b 0 S (ld_vb _ _ _ _ _ (D b Hs)) ltac:(intros i _; split; [ exact Ns | congruence ])). exact (D b Hs).
Qed.
End CALL.
End GS.

(* ---- 6. update_mario_inputs in the frame world ---- *)
Section UMI.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable MWF : mem -> Prop.
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Local Notation G := (lp_ge lp).
Theorem stay_umi2 : forall v m t m' vr c x y z, mem_ok_lp bm MWF m -> FrameSplit.fworld lp bm m -> FrameSplit.gms_val lp v m ->
  HeightInvariant.read_cells bm m c -> HeightInvariant.budget_ok c ->
  Pos3 bm m x y z -> LidHold.btw (-8000) 8000 y = true -> calm G m x y z ->
  eval_funcall function_entry2 G m (Internal mario.f_update_mario_inputs) [v] t m' vr -> STAY G bm m m' /\ ~ FfWorld.floor_null bm m'.
Proof.
  intros v m t m' vr c x y z Hok Hw Hgv Hc Hb P By C Hev.
  pose proof Hw as (_ & HWd & _ & Had & Hf & _ & HAW & HL).
  pose proof Hf as (Hgn & (d & F) & FD). pose proof (proj1 (proj2 FD)) as SQ. pose proof (FfWorld.ffw_floor _ _ _ Hf) as Fd.
  assert (Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm).
  { destruct HAW as (? & ? & ? & ? & ? & ? & ? & ? & ? & B & _). do 20 (destruct B as (_ & B)). exact B. }
  destruct (UmiRow.umi_ptr lp _ _ _ _ _ Hev) as (b0 & o0 & ->).
  assert (Ev : b0 = bm /\ o0 = Ptrofs.zero)
    by (destruct Hgv as (gb & Hg & Hl); exact (Hgms m (proj2 (proj2 Hok)) gb b0 o0 Hg Hl)).
  destruct Ev as (-> & ->).
  assert (Cok : UmiSplit.ctl_ok bm m).
  { intros bc oc L. split.
    - intros ->. pose proof (FfWorld.ff_Lc _ _ _ _ F) as Lc. change FfWorld.FFW_CTL with 156 in Lc. rewrite L in Lc.
      injection Lc as Ec. destruct (FfWorld.ff_Wc _ _ _ _ F) as (b & o & E & _ & _ & _ & N). rewrite <- Ec in E.
      injection E as <- _. exact (FfWorld.ffw_roff_bm bm d _ _ _ N eq_refl).
    - intros k w [-> | ->] L2.
      + unfold a_down_real in Had. change Mptr with Mint32 in Had. rewrite L, L2 in Had.
        apply negb_false_iff in Had. exact (Int.same_if_eq _ _ Had).
      + exact (Hnoa m (proj2 (proj2 Hok)) bc oc w L L2). }
  destruct (geo_in_fw lp bm m d c F HL ltac:(exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HWd))))))) Hc Hb)
    as ((_ & Lo & Sp & _ & _ & _ & _ & En & _) & Dg).
  destruct (pool_nb lp bm Hbm _ Sp) as (Nob & _).
  set (rl := AnimKeep.ff_rlB bm d).
  assert (Hsr : forall b, is_static G b -> rblk rl b).
  { intros b (id & Hin & Hs). apply (AnimKeep.ff_rlB_sym G bm m d id b F); [| exact Hs].
    unfold ff_statics in Hin. unfold FfWorld.ffw_reg_ids. cbn [In] in Hin |- *.
    destruct Hin as [<- | [<- | [<- | []]]]; auto. }
  assert (Hbr : rblk rl bm) by apply AnimKeep.ff_rlB_bm.
  pose proof (AnimKeep.WffB_of _ _ _ _ _ (FfWorld.ff_W _ _ _ _ F)) as W. fold rl in W.
  assert (V : Mem.valid_block m bm) by exact (ld_vb _ _ _ _ _ (FfWorld.ff_Lf _ _ _ _ F)).
  assert (GW0 : GW lp bm (FfWorld.fw_gp d) rl x y z m) by (split; assumption).
  refine (stay_umi lp H12 bm Hbm m t m' vr _ _ Lo Sp Cok _ Hev).
  intros m1 t1 m2 vr1 Fp Hg. pose proof (fpx_stp G bm pre_cells _ _ eq_refl Fp) as S1.
  assert (K : forall ch i, off pre_cells i (size_chunk ch) = true -> Mem.load ch m1 bm i = Mem.load ch m bm i)
    by (intros ch i O; exact (stp_bm G bm (Nbm lp bm Hbm) _ _ _ ch i S1 V O)).
  assert (P1 : Pos3 bm m1 x y z) by (destruct P as (Lx & Ly & Lz); unfold Pos3; rewrite !K by reflexivity; auto).
  pose proof (gw_stp lp bm Hbm _ rl Hsr Hbr x y z _ _ _ S1 P1 GW0) as GW1.
  destruct (geo_pos lp H12 bm Hbm _ rl Hsr Hbr x y z _ By Nob m1 t1 m2 vr1 GW1 Hg) as (S2 & P2 & Nn).
  assert (N1 : Ple (Mem.nextblock m) (Mem.nextblock m1)) by exact (stp_nb G bm _ _ _ S1).
  split.
  - apply (stp_stay lp bm Hbm x y z (FfWorld.fw_bo d) m1 m2 (FfWorld.fw_oo d) S2 (gw_v _ _ _ _ _ _ _ _ GW1)); [ | exact P1 | exact P2 | | exact Sp ].
    + intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (Ple_trans _ _ _ Hgn N1)).
    + rewrite K by reflexivity. exact Lo.
  - split; [ | exact Nn ]. apply (stp_dbg lp bm Hbm m1 m2 S2). intros b Hs. destruct (dbg_nb lp bm Hbm b Hs) as (Nb & Ns).
    rewrite (stp_ld G bm _ _ _ Mint8signed b 0 S1 (ld_vb _ _ _ _ _ (Dg b Hs)) ltac:(intros i _; split; [ exact Ns | congruence ])). exact (Dg b Hs).
Qed.
End UMI.
