(* ======================================================================= *)
(* MpiStay.v -- mario_process_interactions while Mario is intangible (bit    *)
(* 0x1000 of his action): no handler runs, and STAY holds.                   *)
(*   ckpw_foot   check_kick_or_punch_wall writes listed cells of his state,  *)
(*               listed globals, and no action but out of ACT_PUNCHING       *)
(*   mpi_stay    the whole call.  Premises: MpiSplit.mpi_row's               *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
From SM64.Generated Require mario level_update object_list_processor interaction camera audio_external.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame Taint.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal MpiBreak MpiWall MpiSplit.
From SM64.Proofs.WMotRRequiresA Require InteractFoot CollWalk ObjLoop RegRange AnimKeep FloorList GeoCalls SurfXf SurfVerts SndXc LsContract MarioFoot.
From SM64.Proofs Require MarioModel.AudioBodies.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FrFoot EmaCalls.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module IFF := InteractFoot.
Module GCC := GeoCalls.
Module SX := SurfXf.

Definition c1 : list (Z * Z) := [(4, 4); (8, 4); (38, 2); (72, 4); (80, 4); (84, 4); (88, 4); (92, 4)].
Definition c2 : list (Z * Z) := (12, 4) :: c1.
Definition mgl : list ident := mpi_globs ++ SndXc.ps_globals ++ FloorList.ff_statics.
Definition cal1 (o : option ident) (a : expr) (al : list expr) : bool :=
  match o, a with
  | None, Evar f (Tfunction tys _ _) => Pos.eqb f INT._play_sound || Pos.eqb f INT._mario_set_forward_vel &&
      match tys, al with
      | Tpointer _ _ :: _, [Etempvar x ty; _] => Pos.eqb x INT._m && IFF.teq ty (tptr IFF.tMSx)
      | _, _ => false end
  | _, _ => false end.
Lemma kp_post_foot : AudioBodies.lw_chk (set0 INT._m) (sto0 INT._m c2 mgl) cal1 kp_post = true.
Proof. vm_compute. reflexivity. Qed.

Section MS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables bm pb : block.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hglob : forall gid bg ch d v m m', In gid mpi_globs -> Genv.find_symbol ge gid = Some bg ->
  MWF m -> Mem.store ch m bg d v = Some m' -> MWF m'.
Notation V0 := (Vptr bm Ptrofs.zero).
Notation xs := (exec_stmt function_entry2 ge empty_env).
Notation K2 := (kr lp bm c2 mgl).

(* the region, and his action as it was *)
Definition RR (m m' : mem) : Prop := SX.fr K2 m m' /\ Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12.
Lemma rr_refl : forall m, RR m m.  Proof. intros m. split; [ apply SX.fr_refl | reflexivity ]. Qed.
Lemma rr_trans : forall a b c, RR a b -> RR b c -> RR a c.
Proof. intros a b c (A & B) (C & D). split; [ exact (SX.fr_trans _ _ _ _ A C) | congruence ]. Qed.

Lemma call1 : forall cells o a al le m t le' m' out, incl msfv_cells cells -> cal1 o a al = true -> le ! INT._m = Some V0 ->
  xs le m (Scall o a al) t le' m' out -> SX.fr (kr lp bm cells mgl) m m' /\ le' ! INT._m = Some V0.
Proof.
  intros cells o a al le m t le' m' out Ic C P X. unfold cal1 in C. destruct o; [ discriminate C | ]. destruct a; try discriminate C. destruct t0; try discriminate C.
  apply call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn [set_opttemp]. split; [ | exact P ].
  destruct (CollWalk.evf ge _ _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
  apply orb_prop in C as [C | C].
  - apply Pos.eqb_eq in C. subst i. refine (ps_kr lp H12 bm cells mgl bf fd _ _ _ _ _ _ Hsf Hff Hcall).
    intros x I. unfold mgl. apply in_or_app. right. apply in_or_app. left. exact I.
  - apply andb_prop in C as (E & C). apply Pos.eqb_eq in E. subst i.
    destruct l as [ | t1 l ]; [ discriminate C | ]. destruct t1; try discriminate C.
    destruct al as [ | e1 al ]; [ discriminate C | ]. destruct e1; try discriminate C. destruct al as [ | e2 al ]; [ discriminate C | ]. destruct al; [ | discriminate C ].
    apply andb_prop in C as (E1 & E2). apply Pos.eqb_eq in E1. apply IFF.teq_ok in E2. subst.
    cbn [typeof classify_fun] in Hcf. injection Hcf as <- <- <-.
    inv Eal. match goal with Hl : eval_exprlist _ _ _ _ (e2 :: _) _ _ |- _ => inv Hl end. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Etempvar INT._m _) _ |- _ => apply ev_temp in He; rewrite P in He; injection He as <- end.
    match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some ?w |- _ => assert (Ew : w = V0) by (cbn in Hc; injection Hc as <-; reflexivity) end. subst.
    eapply (kr_mono lp bm msfv_cells cells [] mgl); [ exact Ic | intros ? [] | ]. eapply msfv_kr; eassumption.
Qed.

(* a piece without calls *)
Lemma piece : forall le m s t le' m' out, xs le m s t le' m' out ->
  AudioBodies.lw_chk (set0 INT._m) (sto0 INT._m c1 mgl) (fun _ _ _ => false) s = true -> le ! INT._m = Some V0 -> Mem.valid_block m bm ->
  RR m m' /\ le' ! INT._m = Some V0.
Proof.
  intros le m s t le' m' out X C P V.
  destruct (fr_walk lp H12 bm c1 mgl eq_refl INT._m (fun _ _ _ => false) ltac:(intros; discriminate) _ _ _ _ _ _ _ X C P) as (F & P').
  split; [ split | exact P' ].
  - exact (kr_mono lp bm c1 c2 mgl mgl m m' (fun x I => or_intror I) (fun x I => I) F).
  - apply (SX.fr_load _ _ _ _ _ _ F V). cbn [size_chunk]. intros i Hi [(_ & d & s0 & I & R) | (x & I & S)].
    + unfold c1 in I. cbn [In] in I. repeat (destruct I as [I | I]; [ injection I as <- <-; lia | ]). destruct I.
    + pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as E. subst x.
      assert (T : existsb (Pos.eqb level_update._gMarioStates) mgl = true) by (apply existsb_exists; exists level_update._gMarioStates; split; [ exact I | apply Pos.eqb_refl ]).
      vm_compute in T. discriminate T.
Qed.

Lemma nxt : forall m m', RR m m' -> Mem.valid_block m bm -> Mem.valid_block m' bm.
Proof. intros m m' (F & _) V. exact (SX.fr_valid _ _ _ _ F V). Qed.

(* ---- check_kick_or_punch_wall ---- *)
Lemma ckpw_foot : forall m t m' vr c km, fworld lp bm m -> read_cells bm m c -> 0 <= km < 240 -> c_action c <> Int.repr 8389504 ->
  eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [V0] t m' vr -> RR m m'.
Proof.
  intros m t m' vr c km FW Hc Hkm Na H. pose proof (w_gn lp bm m FW) as Gn.
  assert (Vb : forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b)
    by (intros id b Hs; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Gn)).
  assert (Vbm : Mem.valid_block m bm) by exact (Vb _ _ Hbm).
  destruct (ckpw_split lp H12 bm MWF Hbm m t m' vr FW H) as (m1 & mZ & bD & ND & S1 & R & F1).
  assert (Nbm : ~ FloorList.is_static ge bm).
  { intros (id & I & S). pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as E. subst id. unfold FloorList.ff_statics in I. cbn [In] in I.
    destruct I as [E | [E | [E | []]]]; vm_compute in E; discriminate E. }
  assert (R1 : RR m m1).
  { split; [ | exact (GCC.stp_bm ge bm Nbm [] m m1 Mint32 12 S1 Vbm eq_refl) ]. destruct S1 as (U & P). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ].
    eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (_ & N) _. split.
    - intros (id & I & S). apply N. right. exists id. split; [ | exact S ]. unfold mgl. apply in_or_app. right. apply in_or_app. right. exact I.
    - intros _ d s []. }
  assert (R2 : RR m mZ).
  { destruct R as [-> | (le1 & t1 & le2 & out1 & (P1 & _) & X)]; [ exact R1 | ]. apply (rr_trans _ _ _ R1).
    destruct (fr_walk lp H12 bm c2 mgl eq_refl INT._m cal1
      (fun o a al le mm t0 le' mm' out C P X0 => call1 c2 o a al le mm t0 le' mm' out ltac:(intros x I; unfold msfv_cells in I; cbn [In] in I; unfold c2, c1; cbn [In]; tauto) C P X0)
      _ _ _ _ _ _ _ X kp_post_foot P1) as (F2 & _).
    split; [ exact F2 | ].
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & _).
    assert (V1 : VS bm (c_action c) (c_state c) (c_timer c) (c_posy c) (c_vely c) m1).
    { assert (K : forall ch z v, Mem.load ch m bm z = Some v -> Mem.load ch m1 bm z = Some v)
        by (intros ch z v L; rewrite <- L; exact (GCC.stp_bm ge bm Nbm [] m m1 ch z S1 Vbm eq_refl)).
      repeat split; apply K; assumption. }
    assert (G1 : GN lp m1) by (unfold GN; exact (Ple_trans _ _ _ Gn (proj1 (proj1 R1)))).
    destruct (post_val lp H12 bm pb Hbm Hpb km Hkm _ _ _ _ _ _ _ _ _ _ _ G1 P1 V1 X) as [K | (E & _)]; [ | destruct (Na E) ].
    eapply Mem.load_unchanged_on_1; [ exact K | exact (nxt _ _ R1 Vbm) | ]. cbn [size_chunk]. intros i Hi. left. split; [ reflexivity | ].
    exists (12, 16). split; [ unfold VRL; cbn [In]; auto | cbn [fst snd]; lia ]. }
  assert (Fz : SX.fr (fun b _ => ~ Mem.valid_block m b) mZ m').
  { split; [ rewrite (Mem.nextblock_free _ _ _ _ _ F1); apply Ple_refl | ]. eapply Mem.free_unchanged_on; [ exact F1 | ]. intros i _ (_ & N). exact (N ND). }
  split.
  - apply SurfVerts.fr_new. eapply SX.fr_trans; [ eapply SX.fr_impl; [ | exact (proj1 R2) ]; intros b z _ K; left; exact K | eapply SX.fr_impl; [ | exact Fz ]; intros b z _ K; right; exact K ].
  - rewrite <- (proj2 R2). apply (SX.fr_load _ _ _ _ _ _ Fz (nxt _ _ R2 Vbm)). intros i _ N. exact (N Vbm).
Qed.

(* ---- the whole call ---- *)
Lemma sb_shl12 : forall ce mm, sem_binary_operation ce Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 12)) tint mm = Some (Vint (Int.repr 4096)).
Proof. reflexivity. Qed.
Lemma sb_and12 : forall ce a b mm, sem_binary_operation ce Oand (Vint a) tuint (Vint b) tint mm = Some (Vint (Int.and a b)).
Proof. reflexivity. Qed.
Lemma su_not : forall x mm, sem_unary_operation Onotbool (Vint x) tuint mm = Some (Val.of_bool (Int.eq x Int.zero)).
Proof. intros x mm. cbn. unfold sem_notbool. cbn. destruct (Int.eq x Int.zero); reflexivity. Qed.
Variable c0 : cells.
Variable m00 : mem.
Notation WW := (W lp bm MWF c0 m00).
Definition cal0 (o : option ident) (a : expr) (al : list expr) : bool := false.
Definition okp (s : statement) : bool := ws s && negb (InteractPole.so_sets INT._o s) && AudioBodies.lw_chk (set0 INT._m) (sto0 INT._m c1 mgl) cal0 s.
Lemma w_vb : forall m, WW m -> Mem.valid_block m bm.
Proof. intros m (_ & FW & _). exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) (w_gn lp bm m FW)). Qed.
Lemma step : forall le m s t le' m' out, WW m -> le ! INT._m = Some V0 -> xs le m s t le' m' out -> okp s = true ->
  WW m' /\ RR m m' /\ le' ! INT._m = Some V0 /\ out = Out_normal.
Proof.
  intros le m s t le' m' out HW P X C. unfold okp in C. apply andb_prop in C as (C & D).
  destruct (ws_step lp H12 bm pb MWF Hbm Hpb Hwin Hglob c0 m00 _ _ _ _ _ _ _ HW P X C) as (W' & P' & O).
  destruct (piece _ _ _ _ _ _ _ X D P (w_vb _ HW)) as (R & _). auto.
Qed.

Theorem mpi_foot : forall m t m' vr a, WW m -> Mem.load Mint32 m bm 12 = Some (Vint a) ->
  Int.eq (Int.and a (Int.repr 4096)) Int.zero = false ->
  eval_funcall function_entry2 ge m (Internal INT.f_mario_process_interactions) [V0] t m' vr -> RR m m'.
Proof.
  intros m t m' vr a HW La Ha H.
  destruct (IFF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
  cbn [fn_params INT.f_mario_process_interactions bind_parameter_temps] in Hb. injection Hb as <-.
  cbn [INT.f_mario_process_interactions fn_body] in Hx.
  match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (P0 : L ! INT._m = Some V0) by apply PTree.gss; generalize dependent L end.
  intros le0 Hx P0.
  apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)];
    destruct (step _ _ _ _ _ _ _ HW P0 H1 ltac:(vm_compute; reflexivity)) as (W1 & R1 & P1 & O1); [ clear O1 | destruct (Hn O1) ].
  apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H3 & Hx) | (H3 & Hn)];
    destruct (step _ _ _ _ _ _ _ W1 P1 H3 ltac:(vm_compute; reflexivity)) as (W3 & R3 & P3 & O3); [ clear O3 | destruct (Hn O3) ].
  pose proof (rr_trans _ _ _ R1 R3) as R. clear R1 R3 H1 H3 W1.
  assert (La3 : Mem.load Mint32 m3 bm 12 = Some (Vint a)) by (rewrite (proj2 R); exact La).
  (* the intangible test, and no loop *)
  assert (Z3 : forall t5 le5 m5 out5, xs le3 m3
      (match fn_body INT.f_mario_process_interactions with Ssequence _ (Ssequence _ (Ssequence p _)) => p | _ => Sskip end) t5 le5 m5 out5 ->
      m5 = m3 /\ le5 ! INT._m = Some V0 /\ out5 = Out_normal).
  { intros t5 le5 m5 out5 X. cbn [INT.f_mario_process_interactions fn_body] in X.
    assert (Z : forall t6 le6 m6 out6, xs le3 m3
      (match fn_body INT.f_mario_process_interactions with Ssequence _ (Ssequence _ (Ssequence (Ssequence p _) _)) => p | _ => Sskip end) t6 le6 m6 out6 ->
      m6 = m3 /\ le6 ! INT._m = Some V0 /\ out6 = Out_normal /\ le6 ! INT._t'4 = Some (Vint Int.zero)).
    { clear X. intros t6 le6 m6 out6 X. cbn [INT.f_mario_process_interactions fn_body] in X.
      apply seq_inv in X as [(t7 & le7 & m7 & t8 & A & X) | (A & Hn)];
        apply set_inv in A as (v0 & Ev & -> & -> & O); [ clear O | destruct (Hn O) ].
      assert (Ea : v0 = Vint a).
      { inv Ev. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
          destruct (lv_fld ge empty_env m3 le3 INT._m INT._MarioState INT._action _ _ _ _ 12 (IFF.fo_act lp H12) Hl) as (o0 & Hm' & -> & ->) end.
        rewrite P3 in Hm'. injection Hm' as <- <-.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite Ptrofs.add_zero_l in Hl; change (Ptrofs.unsigned (Ptrofs.repr 12)) with 12 in Hl; rewrite La3 in Hl; injection Hl as <- end. reflexivity. }
      subst v0. apply if_inv in X as (vc & b & Ec & Bc & X).
      inv Ec; [ | match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end ].
      match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => rename He into HE end. apply RenderAnim.ev_binop in HE as (q1 & q2 & E1 & E2 & SA1).
      apply ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
      apply ev_binop in E2 as (q3 & q4 & E3 & E4 & S2). apply ev_const in E3, E4. subst q3 q4. cbn [typeof] in *.
      rewrite sb_shl12 in S2. injection S2 as <-. rewrite sb_and12 in SA1. injection SA1 as <-.
      match goal with Hu : sem_unary_operation _ _ _ _ = Some _ |- _ => rewrite su_not, Ha in Hu; injection Hu as <- end.
      change (Some false = Some b) in Bc. injection Bc as <-.
      apply set_inv in X as (v5 & E5 & -> & -> & ->). apply ev_const in E5. subst v5.
      split; [ reflexivity | split; [ | split; [ reflexivity | apply PTree.gss ] ] ].
      rewrite !PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity). exact P3. }
    apply seq_inv in X as [(t7 & le7 & m7 & t8 & A & X) | (A & Hn)]; destruct (Z _ _ _ _ A) as (-> & P7 & O & T4); [ clear O | destruct (Hn O) ].
    apply if_inv in X as (vc & b & Ec & Bc & X). apply ev_temp in Ec. rewrite T4 in Ec. injection Ec as <-.
    change (Some false = Some b) in Bc. injection Bc as <-. apply skip_inv in X as (-> & -> & ->). auto. }
  apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H5 & Hx) | (H5 & Hn)]; destruct (Z3 _ _ _ _ H5) as (-> & P5 & O); [ clear O H5 Z3 | destruct (Hn O) ].
  apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & H9 & Hx) | (H9 & Hn)];
    destruct (step _ _ _ _ _ _ _ W3 P5 H9 ltac:(vm_compute; reflexivity)) as (W9 & R9 & P9 & O9); [ clear O9 | exact (rr_trans _ _ _ R R9) ].
  pose proof (rr_trans _ _ _ R R9) as RA. clear H9 R9 R W3 La3.
  assert (La9 : Mem.load Mint32 m9 bm 12 = Some (Vint a)) by (rewrite (proj2 RA); exact La).
  assert (CK : forall t11 le11 m11 out11, xs le9 m9 (match fn_body INT.f_mario_process_interactions with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence p _)))) => p | _ => Sskip end) t11 le11 m11 out11 ->
     RR m9 m11 /\ le11 ! INT._m = Some V0 /\ out11 = Out_normal).
  { intros t11 le11 m11 out11 X. cbn [INT.f_mario_process_interactions fn_body] in X.
    apply call_inv in X as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    cbn [set_opttemp]. split; [ | auto ]. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge _ _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (IFF.fun_int lp H12 _ _ IFF.dm_ckpw _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite P9 in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    destruct W9 as (_ & FW & HIn & _ & c & Hc & _). destruct (at_ lp bm pb Hpb m9 FW (proj1 HIn)) as (km & Hkm & _).
    refine (ckpw_foot _ _ _ _ c km FW Hc Hkm _ Hcall). intros E. destruct Hc as (C1 & _). change OFS_ACTION with 12 in C1. rewrite La9 in C1. injection C1 as C1.
    rewrite C1, E in Ha. vm_compute in Ha. discriminate Ha. }
  apply seq_inv in Hx as [(t11 & le11 & m11 & t12 & HB & Hx) | (HB & Hn)]; destruct (CK _ _ _ _ HB) as (RB & PB & O); [ clear O | destruct (Hn O) ].
  apply (rr_trans _ _ _ RA). apply (rr_trans _ _ _ RB).
  exact (proj1 (piece _ _ _ _ _ _ _ Hx ltac:(vm_compute; reflexivity) PB (nxt _ _ RB (w_vb _ W9)))).
Qed.

(* ---- STAY from the region ---- *)
Lemma rr_stay : forall m m' oo, (forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b) ->
  Mem.load Mint32 m bm 136 = Some (Vptr pb oo) -> RR m m' -> STAY ge bm m m' /\ Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR.
Proof.
  intros m m' oo Vb Lo (F & La).
  assert (NG : forall id b, existsb (Pos.eqb id) mgl = false -> Genv.find_symbol ge id = Some b -> ~ LsContract.gblk ge mgl b).
  { intros id b E S (x & I & X). pose proof (Genv.genv_vars_inj _ _ _ S X) as Eq. subst x.
    assert (T : existsb (Pos.eqb id) mgl = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  assert (GL : forall id b, existsb (Pos.eqb id) (level_update._gMarioStates :: mgl) = false -> Genv.find_symbol ge id = Some b ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b E S ch z. cbn [existsb] in E. apply orb_false_iff in E as (E1 & E2). apply (SX.fr_load _ _ _ _ _ _ F (Vb _ _ S)).
    intros i _ [(-> & _) | K]; [ | exact (NG _ _ E2 S K) ]. rewrite (Genv.genv_vars_inj _ _ _ S Hbm), Pos.eqb_refl in E1. discriminate E1. }
  assert (EO : existsb (Pos.eqb object_list_processor._gObjectPool) (level_update._gMarioStates :: mgl) = false) by (vm_compute; reflexivity).
  pose proof (GL _ _ EO Hpb) as SO. clear EO.
  assert (EB : existsb (Pos.eqb level_update._gMarioStates) mgl = false) by (vm_compute; reflexivity).
  assert (BM : forall ch z, forallb (fun p => (z + size_chunk ch <=? fst p) || (fst p + snd p <=? z)) c2 = true -> Mem.load ch m' bm z = Mem.load ch m bm z).
  { intros ch z O. apply (SX.fr_load _ _ _ _ _ _ F (Vb _ _ Hbm)). intros i Hi [(_ & d & s0 & I & R) | K]; [ | exact (NG _ _ EB Hbm K) ].
    rewrite forallb_forall in O. specialize (O _ I). cbn [fst snd] in O. apply orb_true_iff in O as [O | O]; apply Z.leb_le in O; lia. }
  split; [ | apply BM; reflexivity ]. split.
  - intros z ch I. unfold bm_cells in I. cbn [In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | []]]]]]]]; injection I as <- <-; first [ exact La | apply BM; reflexivity ].
  - intros id b ch z I S. apply (GL id b); [ | exact S ]. unfold stay_ids in I. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
  - intros pool mo d L _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
  - intros pool mo k L _ _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
Qed.
End MS.

Theorem mpi_stay : forall lp (H12 : linked12 lp) bm (MWF : mem -> Prop),
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  (forall m v, mem_ok_lp bm MWF m -> gms_val lp v m -> marg_ok bm [v]) ->
  (forall mm mm' ch (delta : Z) vv, MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm') ->
  int_leaves lp bm MWF ->
  forall v m t m' vr c, mem_ok_lp bm MWF m -> fworld lp bm m -> gms_val lp v m -> mpi_in bm m -> FR bm m -> read_cells bm m c ->
  Int.eq (Int.and (c_action c) (Int.repr 4096)) Int.zero = false ->
  eval_funcall function_entry2 (lp_ge lp) m (Internal INT.f_mario_process_interactions) [v] t m' vr ->
  STAY (lp_ge lp) bm m m' /\ Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR.
Proof.
  intros lp H12 bm MWF Hbm Hgms Hwin (Lg & _) v m t m' vr c Hok FW Hgv HIn HF Hc Ha H.
  pose proof (Hgms m v Hok Hgv) as Hmarg.
  destruct (mpi_arg lp H12 m v t m' vr H) as (b1 & o1 & ->). destruct Hmarg as [-> ->].
  assert (exists d, ffw_facts (lp_ge lp) bm m d) as (d & F) by (destruct FW as (_ & _ & _ & _ & (_ & X & _) & _); exact X).
  pose proof (ff_Spool _ _ _ _ F) as Hpb. pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo.
  assert (HW : W lp bm MWF c m m)
    by (split; [exact Hok | split; [exact FW | split; [exact HIn | split; [exact HF | exists c; split; [exact Hc | exact (conj (rt_refl _ _ _) (MarioFoot.MF_refl _ _ _))]]]]]).
  pose proof (mpi_foot lp H12 bm (fw_bo d) MWF Hbm Hpb Hwin Lg c m m t m' vr (c_action c) HW (proj1 Hc) Ha H) as R.
  apply (rr_stay lp bm (fw_bo d) Hbm Hpb m m' (fw_oo d)); [ | exact Lo | exact R ].
  intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (w_gn lp bm m FW)).
Qed.
