(* ======================================================================= *)
(* MpiSplit (GOAL 2, 2026-12-24): the mario_process_interactions row of    *)
(* FrameSplit, from one row per handler.                                   *)
(*                                                                         *)
(* The generated body is walked: its flag stores, the 31-step loop over    *)
(* sInteractionHandlers (mario_get_collided_object walked, the table read  *)
(* at its boot value, the handler pinned to the six WMotR's types reach),  *)
(* check_kick_or_punch_wall, the closing stores.  Between any two steps    *)
(* the state W holds (MpiRows).  coin / pole / cannon are proved there,    *)
(* breakable in MpiBreak, cap in MpiCap (its music on the audio contract), *)
(* text in MpiText, check_kick_or_punch_wall in MpiWall: nothing of the    *)
(* call stays assumed but floors the capstone already has (load_sequence's *)
(* footprint, sqrtf's memory).                                             *)
(*                                                                         *)
(* UB COVERAGE (TRUST 3.2): a bit of m->collidedObjInteractTypes that no   *)
(* collided object's type matches makes mario_get_collided_object return   *)
(* NULL, and the C reads object->oInteractStatus through it.  Clight has   *)
(* no such run (iter's first `exfalso`), so nothing is claimed about it.   *)
(* detect_object_collisions sets a bit only with its object.               *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
From SM64.Generated Require mario level_update object_list_processor interaction.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame Taint.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiBreak MpiWall MpiCap MpiText.
From SM64.Proofs.WMotRRequiresA Require InteractFoot MpiKeep CollWalk ObjLoop AudioInv FpuFloor.
From SM64.Proofs Require BootMWF.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Lemma dm_mpi : (prog_defmap INT.prog) ! INT._mario_process_interactions
  = Some (Gfun (Internal INT.f_mario_process_interactions)).
Proof. vm_compute. reflexivity. Qed.

(* ---- the straight-line stores -------------------------------------------- *)
Definition mpi_globs : list ident :=
  [INT._sDelayInvincTimer; INT._sInvulnerable; INT._sDisplayingDoorText; INT._sJustTeleported].

Definition small_int (ty : type) : bool :=
  match ty with
  | Tint I8 Unsigned a | Tint I16 Signed a => proj_sumbool (attr_eq a noattr)
  | _ => false
  end.

Definition ws_lv (lv : expr) : bool :=
  match lv with
  | Evar id ty => existsb (Pos.eqb id) mpi_globs && small_int ty
  | Efield (Ederef (Etempvar x t1) t2) f ty =>
      Pos.eqb x INT._m && IF.teq t1 (tptr IF.tMSx) && IF.teq t2 IF.tMSx && Pos.eqb f INT._invincTimer
      && IF.teq ty tshort
  | _ => false
  end.

(* m->flags = a & b *)
Definition ws_fl (lv rhs : expr) : bool :=
  match lv, rhs with
  | Efield (Ederef (Etempvar x t1) t2) f ty, Ebinop Oand _ _ tr =>
      Pos.eqb x INT._m && IF.teq t1 (tptr IF.tMSx) && IF.teq t2 IF.tMSx && Pos.eqb f INT._flags
      && IF.teq ty tuint && IF.teq tr tuint
  | _, _ => false
  end.

Fixpoint ws (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset x _ => negb (Pos.eqb x INT._m)
  | Sassign lv rhs => (ws_lv lv && IF.teq (typeof rhs) tint) || ws_fl lv rhs
  | Ssequence a b | Sifthenelse _ a b => ws a && ws b
  | _ => false
  end.

Lemma small_cast : forall ty v v' m, small_int ty = true -> sem_cast v tint ty m = Some v' -> exists i, v' = Vint i.
Proof.
  intros ty v v' m Hs Hc. destruct ty; try discriminate Hs.
  destruct i, s; try discriminate Hs; unfold sem_cast in Hc; cbn in Hc;
    destruct v; try discriminate Hc; injection Hc as <-; eauto.
Qed.

Lemma and_int : forall v1 t1 v2 t2 m v v', sem_and v1 t1 v2 t2 m = Some v ->
  sem_cast v tuint tuint m = Some v' -> exists i, v' = Vint i.
Proof.
  intros v1 t1 v2 t2 m v v' H C. unfold sem_and, sem_binarith in H.
  assert (N : forall b o, v <> Vptr b o).
  { intros b o ->.
    destruct (classify_binarith t1 t2); try discriminate H;
      destruct (sem_cast v1 t1 _ m) as [w1 |]; try discriminate H;
      destruct (sem_cast v2 t2 _ m) as [w2 |]; try discriminate H;
      destruct w1; try discriminate H; destruct w2; discriminate H. }
  unfold sem_cast in C. cbn in C. destruct v; try discriminate C.
  - injection C as <-. eauto.
  - exfalso. exact (N _ _ eq_refl).
Qed.

Section MS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
  Notation mem_ok := (mem_ok_lp bm MWF).
  Notation slotv k := (Vptr pb (Ptrofs.repr (k * 608))).
  Notation OUT := (OUT lp bm).
  Notation AT := (AT bm pb).
  Notation FR := (FR bm).

  (* ---- GOAL 1's facts about the intermediate memories (IntLeaves) ---- *)
  Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
  Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
      MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
  Hypothesis Hglob : forall gid bg ch d v m m', In gid mpi_globs -> Genv.find_symbol ge gid = Some bg ->
      MWF m -> Mem.store ch m bg d v = Some m' -> MWF m'.
  Hypothesis Hitab : forall m tb ofs v, MWF m ->
      Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
      Mem.load Mint32 m tb ofs = Some v -> itab_val ge ofs v.
  Hypothesis Hih : forall hid f, In hid interaction_handler_ids ->
      (prog_defmap INT.prog) ! hid = Some (Gfun (Internal f)) ->
      forall m ty mo o t m' vr, Mem.load Mint32 m bm 136 = Some (Vptr pb mo) ->
      eval_funcall function_entry2 ge m (Internal f) [Vptr bm Ptrofs.zero; Vint ty; Vptr pb o] t m' vr ->
      mem_ok m -> mem_ok m'.
  Hypothesis Hckp : resolves lp INT._check_kick_or_punch_wall (Internal INT.f_check_kick_or_punch_wall) -> forall m t m' vr,
      eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
      mem_ok m -> mem_ok m'.

  (* the capstone's audio contract (load_sequence's footprint), for the cap music *)
  Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
  (* the FPU floor (TRUST 3.5), for push_mario_out_of_object's sqrtf *)
  Hypothesis Hsq : FpuFloor.sqrtf_spec.

  (* ---- the state between two steps ---- *)
  Variable c0 : cells.
  Hypothesis Hb0 : budget_ok c0.
  Variable m00 : mem.
  Definition W (m : mem) : Prop :=
    mem_ok m /\ fworld lp bm m /\ mpi_in bm m /\ FR m /\ exists c, read_cells bm m c /\ MCh c0 c /\ MarioFoot.MFtw ge bm m00 m.

  Lemma w_bud : forall c, MCh c0 c -> budget_ok c.
  Proof.
    intros c. exact (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                       wmotr_cannon wmotr_cannons_proved c0 c Hb0).
  Qed.

  Lemma w_out {tk : Prop} : forall m1 m c, mem_ok m -> OUT tk m1 m c -> MCh c0 c -> MarioFoot.MFtw ge bm m00 m1 -> W m.
  Proof.
    intros m1 m c Hok (K & A & B & C & c' & D & E & _) H K0. split; [exact Hok |]. split; [exact A |]. split; [exact B |].
    split; [exact C |]. exists c'. split; [exact D | exact (conj (rt_trans _ _ _ _ _ H E) (MarioFoot.MFt_trans _ _ _ _ _ K0 (MarioFoot.mft_w _ _ _ _ _ _ K)))].
  Qed.

  Lemma ok_same : forall m m', mem_ok m -> MWF m' -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
    fworld lp bm m' -> mem_ok m'.
  Proof.
    intros m m' (V & _ & _) M N F. split; [exact (Plt_Ple_trans _ _ _ V N) | split; [| exact M]].
    intros v L. exact (R_noA_not_tainted _ (w_act lp bm m' F v L)).
  Qed.

  (* a step that keeps the value cells and Mario's object *)
  Lemma same_step : forall km m m', W m -> AT km m -> IF.Inv lp bm pb km m AUD 1 m' -> MWF m' ->
    CLK lp bm m m' -> W m'.
  Proof.
    intros km m m' (Hok & FW & HIn & HF & c & Hc & HM & K0) HA HI HM' HK.
    pose proof (@same_out lp bm pb Hbm Hpb False km m m' c HA FW HIn HF Hc HI HK) as HO.
    exact (w_out m m' c (ok_same m m' Hok HM' (Mem.unchanged_on_nextblock _ _ _ (proj1 HI)) (proj1 (proj2 HO))) HO HM K0).
  Qed.

  Lemma clk_refl : forall m, CLK lp bm m m.
  Proof. intros m gp A B _. exists gp. auto. Qed.
  Lemma clk_trans : forall a b c, CLK lp bm a b -> CLK lp bm b c -> CLK lp bm a c.
  Proof.
    intros a b c H1 H2 gp A B C. destruct (H1 gp A B C) as (g1 & I1 & A1 & B1).
    destruct (H2 g1 A1 B1 (I1 _ C)) as (g2 & I2 & A2 & B2). exists g2. split; [intros x Hx; exact (I2 _ (I1 _ Hx)) | auto].
  Qed.
  Lemma clk_store : forall ch m b d i m', Mem.store ch m b d (Vint i) = Some m' ->
    (exists id, Genv.find_symbol ge id = Some b) -> CLK lp bm m m'.
  Proof.
    intros ch m b d i m' S (id & Hs) gp A B _. exists gp. split; [auto |]. split; [| exact B].
    exact (store_mapped_closed gp m ch b d (Vint i) m' A (closed_mapped_flat _ _ _ A (B _ _ Hs)) (Val.inject_int _ _) S).
  Qed.

  (* the simple statements write neither the pool nor his state, but flags, invincTimer and
     collidedObjInteractTypes *)
  Definition Rg (m m' : mem) : Prop :=
    Mem.unchanged_on (fun b z => b = pb \/ b = bm /\ ~ (4 <= z < 8) /\ ~ (38 <= z < 40) /\ ~ (164 <= z < 168)) m m'.
  Lemma rg_bm : forall ch d v m m', Mem.store ch m bm d v = Some m' ->
    (d = 4 \/ d = 164) /\ size_chunk ch = 4 \/ d = 38 /\ size_chunk ch = 2 -> Rg m m'.
  Proof.
    intros ch d v m m' S D. eapply Mem.store_unchanged_on; [exact S |]. intros i Hi [E | (_ & A)].
    - exact (IF.bm_pb lp bm pb Hbm Hpb (eq_sym E)) || exact (IF.bm_pb lp bm pb Hbm Hpb E).
    - lia.
  Qed.
  Lemma rg_gl : forall g b ch d v m m', In g mpi_globs -> Genv.find_symbol ge g = Some b -> Mem.store ch m b d v = Some m' -> Rg m m'.
  Proof.
    assert (NG : forall x, In x mpi_globs -> existsb (Pos.eqb x) mpi_globs = false -> False).
    { intros x Ix E. assert (T : existsb (Pos.eqb x) mpi_globs = true) by (apply existsb_exists; exists x; split; [exact Ix | apply Pos.eqb_refl]). congruence. }
    intros g b ch d v m m' Ig Sg S. eapply Mem.store_unchanged_on; [exact S |]. intros i _ [-> | (-> & _)].
    - pose proof (Genv.genv_vars_inj _ _ _ Sg Hpb) as ->. exact (NG _ Ig ltac:(vm_compute; reflexivity)).
    - pose proof (Genv.genv_vars_inj _ _ _ Sg Hbm) as ->. exact (NG _ Ig ltac:(vm_compute; reflexivity)).
  Qed.

  (* ---- the simple statements ---- *)
  Lemma ws_ss : forall s, ws s = true -> negb (IP.so_sets INT._o s) = true -> IF.SS lp AUD s.
  Proof.
    induction s; intros H N; cbn [ws IP.so_sets] in H, N; try discriminate H.
    - apply IF.ss_skip.
    - apply IF.ss_asg. apply orb_true_iff in H as [H | H].
      2: { destruct e; try discriminate H. destruct e; try discriminate H. destruct e; try discriminate H.
           destruct e0; try discriminate H. cbn [ws_fl] in H. destruct b; try discriminate H.
           apply andb_prop in H as [H _]. apply andb_prop in H as [H E5]. apply andb_prop in H as [H E4].
           apply andb_prop in H as [H E3]. apply andb_prop in H as [E1 E2].
           apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. apply Pos.eqb_eq in E4.
           apply IF.teq_ok in E5. subst.
           apply (IF.sa_fld lp AUD _ _ Mint32 4 (IF.fo_flags lp H12)); [reflexivity | cbn; lia]. }
      apply andb_prop in H as [H _]. destruct e; try discriminate H; cbn [ws_lv] in H.
      + apply andb_prop in H as [Hg Ht]. apply existsb_exists in Hg as (g & Hg & E). apply Pos.eqb_eq in E. subst g.
        assert (exists ch, access_mode t = By_value ch) as (ch & Ha).
        { destruct t; try discriminate Ht. destruct i0, s; try discriminate Ht; cbn; eauto. }
        assert (X : existsb (Pos.eqb i) IF.mpi_kept = false /\ existsb (Pos.eqb i) FfWorld.aud_ls_ids = false).
        { unfold mpi_globs in Hg. cbn [In] in Hg.
          destruct Hg as [<- | [<- | [<- | [<- | []]]]]; split; vm_compute; reflexivity. }
        refine (IF.sa_var lp AUD i t ch (IF.notkept _ (proj1 X)) _ Ha).
        exact (IF.notkx AUD (incl_refl _) _ (proj2 X)).
      + destruct e; try discriminate H. destruct e; try discriminate H.
        apply andb_prop in H as [H E5]. apply andb_prop in H as [H E4]. apply andb_prop in H as [H E3].
        apply andb_prop in H as [E1 E2].
        apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. apply Pos.eqb_eq in E4.
        apply IF.teq_ok in E5. subst.
        apply (IF.sa_fld lp AUD _ _ Mint16signed 38 (IF.fo_inv lp H12)); [reflexivity | cbn; lia].
    - apply IF.ss_set; [apply Pos.eqb_neq, negb_true_iff; exact H | apply not_eq_sym, Pos.eqb_neq, negb_true_iff; exact N].
    - apply andb_prop in H as [H1 H2]. apply negb_true_iff, orb_false_iff in N as [N1 N2].
      apply IF.ss_seq; [apply IHs1; [exact H1 | rewrite N1; reflexivity] | apply IHs2; [exact H2 | rewrite N2; reflexivity]].
    - apply andb_prop in H as [H1 H2]. apply negb_true_iff, orb_false_iff in N as [N1 N2].
      apply IF.ss_if; [apply IHs1; [exact H1 | rewrite N1; reflexivity] | apply IHs2; [exact H2 | rewrite N2; reflexivity]].
  Qed.

  Lemma ws_eff : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    e = empty_env -> ws s = true -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal /\ (MWF m -> MWF m') /\ CLK lp bm m m' /\ Rg m m'.
  Proof.
    intros e le m s t le' m' out H. induction H; intros Ee Hs Hm; subst e; cbn [ws] in Hs; try discriminate Hs.
    - pose proof clk_refl. pose proof (Mem.unchanged_on_refl : forall P m, Mem.unchanged_on P m m). unfold Rg. auto 6.
    - split; [exact Hm | split; [reflexivity |]].
      apply orb_true_iff in Hs as [Hs | Hl].
      2: { destruct a1; try discriminate Hl. destruct a1; try discriminate Hl. destruct a1; try discriminate Hl.
           destruct a2; try discriminate Hl. cbn [ws_fl] in Hl. destruct b; try discriminate Hl.
           apply andb_prop in Hl as [Hl E6]. apply andb_prop in Hl as [Hl E5]. apply andb_prop in Hl as [Hl E4].
           apply andb_prop in Hl as [Hl E3]. apply andb_prop in Hl as [E1 E2].
           apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. apply Pos.eqb_eq in E4.
           apply IF.teq_ok in E5. apply IF.teq_ok in E6. subst.
           match goal with Hx : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
             destruct (lv_fld ge empty_env m le INT._m INT._MarioState _ _ _ _ _ 4 (IF.fo_flags lp H12) Hx)
               as (o0 & Hm' & -> & ->) end.
           rewrite Hm in Hm'. injection Hm' as <- <-. cbn [typeof] in *.
           match goal with Hx : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
             apply ev_binop in Hx as (w1 & w2 & _ & _ & W3) end.
           match goal with Hx : sem_cast _ _ _ _ = Some _ |- _ =>
             destruct (and_int _ _ _ _ _ _ _ W3 Hx) as (n & ->) end.
           match goal with As : assign_loc _ _ _ _ _ _ _ _ |- _ => rename As into As9 end.
           apply (store_by_value ge tuint _ _ _ _ _ _ Mint32 eq_refl eq_refl) in As9.
           rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As9 by (rewrite CollWalk.maxu; lia).
           split; [intros HM; exact (Hwin _ _ Mint32 4 _ HM (eq_refl true) As9)
                  | split; [exact (clk_store _ _ _ _ _ _ As9 (ex_intro _ _ Hbm)) | apply (rg_bm _ _ _ _ _ As9); cbn [size_chunk]; lia]]. }
      apply andb_prop in Hs as [Hl Hr]. apply IF.teq_ok in Hr.
      rewrite Hr in *.
      destruct a1; try discriminate Hl; cbn [ws_lv] in Hl.
      + apply andb_prop in Hl as [Hg Ht]. apply existsb_exists in Hg as (g & Hg & E). apply Pos.eqb_eq in E. subst g.
        match goal with Hx : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          apply (lv_gvar ge empty_env m le) in Hx as (Hsy & -> & ->); [| apply PTree.gempty] end.
        cbn [typeof] in *.
        match goal with Hx : sem_cast _ _ _ _ = Some _ |- _ => destruct (small_cast _ _ _ _ Ht Hx) as (n & ->) end.
        assert (exists ch, access_mode t = By_value ch) as (ch & Ha).
        { destruct t; try discriminate Ht. destruct i0, s; try discriminate Ht; cbn; eauto. }
        match goal with As : assign_loc _ _ _ _ _ _ _ _ |- _ => apply (store_by_value ge _ _ _ _ _ _ _ ch Ha eq_refl) in As;
          split; [intros HM; exact (Hglob _ _ _ _ _ _ _ Hg Hsy HM As) | split; [exact (clk_store _ _ _ _ _ _ As (ex_intro _ _ Hsy)) | exact (rg_gl _ _ _ _ _ _ _ Hg Hsy As)]] end.
      + destruct a1; try discriminate Hl. destruct a1; try discriminate Hl.
        apply andb_prop in Hl as [Hl E5]. apply andb_prop in Hl as [Hl E4]. apply andb_prop in Hl as [Hl E3].
        apply andb_prop in Hl as [E1 E2].
        apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. apply Pos.eqb_eq in E4.
        apply IF.teq_ok in E5. subst.
        match goal with Hx : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
          destruct (lv_fld ge empty_env m le INT._m INT._MarioState _ _ _ _ _ 38 (IF.fo_inv lp H12) Hx)
            as (o0 & Hm' & -> & ->) end.
        rewrite Hm in Hm'. injection Hm' as <- <-. cbn [typeof] in *.
        match goal with Hx : sem_cast _ _ _ _ = Some _ |- _ =>
          destruct (small_cast tshort _ _ _ eq_refl Hx) as (n & ->) end.
        match goal with As : assign_loc _ _ _ _ _ _ _ _ |- _ => rename As into As9 end.
        apply (store_by_value ge tshort _ _ _ _ _ _ Mint16signed eq_refl eq_refl) in As9.
        rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As9 by (rewrite CollWalk.maxu; lia).
        split; [intros HM; exact (Hwin _ _ Mint16signed 38 _ HM (eq_refl true) As9)
               | split; [exact (clk_store _ _ _ _ _ _ As9 (ex_intro _ _ Hbm)) | apply (rg_bm _ _ _ _ _ As9); cbn [size_chunk]; lia]].
    - split; [| pose proof clk_refl; pose proof (Mem.unchanged_on_refl : forall P m, Mem.unchanged_on P m m); unfold Rg; auto 6]. apply negb_true_iff, Pos.eqb_neq in Hs.
      rewrite PTree.gso by congruence. exact Hm.
    - apply andb_prop in Hs as [Y1 Y2].
      destruct (IHexec_stmt1 eq_refl Y1 Hm) as (A & _ & B & C & R1).
      destruct (IHexec_stmt2 eq_refl Y2 A) as (D & E & F & G & R2). split; [exact D | split; [exact E | split; [auto |]]].
      split; [exact (clk_trans _ _ _ C G) | exact (Mem.unchanged_on_trans _ _ _ _ R1 R2)].
    - apply andb_prop in Hs as [Y1 _]. destruct (IHexec_stmt eq_refl Y1 Hm) as (_ & E & _). contradiction.
    - apply andb_prop in Hs as [Y1 Y2]. apply IHexec_stmt; [reflexivity | destruct b; assumption | exact Hm].
  Qed.

  Lemma ws_step : forall le m s t le' m' out, W m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    ws s && negb (IP.so_sets INT._o s) = true ->
    W m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal.
  Proof.
    intros le m s t le' m' out HW Hm Hx Hs. apply andb_prop in Hs as [Hs No].
    pose proof HW as (Hok & FW & HIn & _). destruct (at_ lp bm pb Hpb m FW (proj1 HIn)) as (km & HA).
    destruct (ws_eff _ _ _ _ _ _ _ _ Hx eq_refl Hs Hm) as (A & B & C & D & _).
    split; [| auto].
    destruct (IF.simp_ok lp bm pb km m AUD 1 Hbm (proj1 HA) _ _ _ _ _ _ _ Hx (ws_ss _ Hs No)
                (IF.Inv_refl _ _ _ _ _ _ _) Hm) as (HI & _).
    exact (same_step km m m' HW HA HI (C (proj2 (proj2 Hok))) D).
  Qed.

  (* ---- the handler call ---- *)
  Lemma live_call : forall km m k ty h hb fd t m' vr, W m -> AT km m ->
    In (Int.unsigned ty, h) IF.live_h -> Genv.find_symbol ge h = Some hb ->
    Genv.find_funct ge (Vptr hb Ptrofs.zero) = Some fd ->
    IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr -> W m'.
  Proof.
    intros km m k ty h hb fd t m' vr (Hok & FW & HIn & HF & c & Hc & HM & K0) HA Hin Hs Hf Hk Lt Hx.
    pose proof (w_bud c HM) as Hb.
    assert (R : forall (tk : Prop) f, hrow lp bm pb MWF tk h f -> In h interaction_handler_ids ->
                (prog_defmap INT.prog) ! h = Some (Gfun (Internal f)) -> fd = Internal f -> W m').
    { intros tk f Hr Hi Hd ->.
      pose proof (Hih h f Hi Hd m ty _ _ t m' vr (proj1 (proj2 HA)) Hx Hok) as Hok'.
      exact (w_out m m' c Hok' (Hr km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hin Hok' Hc Hb Hx) HM K0). }
    assert (I : In h [INT._interact_coin; INT._interact_cannon_base; INT._interact_pole; INT._interact_breakable;
                      INT._interact_cap; INT._interact_text]).
    { unfold IF.live_h in Hin. cbn [In] in Hin |- *.
      destruct Hin as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as _ <-; tauto. }
    assert (J : In h interaction_handler_ids).
    { apply BootMWF.mem_id_true_in. cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; vm_compute; reflexivity. }
    cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]].
    - exact (R _ _ (coin_row lp H12 bm pb MWF Hbm Hpb) J IF.dm_coin (IF.fun_int lp H12 _ _ IF.dm_coin _ _ Hs Hf)).
    - exact (R _ _ (cannon_row lp H12 bm pb MWF Hbm Hpb) J IF.dm_cannon (IF.fun_int lp H12 _ _ IF.dm_cannon _ _ Hs Hf)).
    - exact (R _ _ (pole_row lp H12 bm pb MWF Hbm Hpb) J IF.dm_pole (IF.fun_int lp H12 _ _ IF.dm_pole _ _ Hs Hf)).
    - exact (R _ _ (breakable_row lp H12 bm pb MWF Hbm Hpb) J IF.dm_breakable (IF.fun_int lp H12 _ _ IF.dm_breakable _ _ Hs Hf)).
    - exact (R _ _ (cap_row lp H12 bm pb MWF Hbm Hpb Hlsf) J IF.dm_cap (IF.fun_int lp H12 _ _ IF.dm_cap _ _ Hs Hf)).
    - exact (R _ _ (text_row lp H12 bm pb MWF Hbm Hpb Hsq) J IF.dm_text (IF.fun_int lp H12 _ _ IF.dm_text _ _ Hs Hf)).
  Qed.

  (* the five handlers but interact_text: they start no dialog, do not move him, and mark their own slot only *)
  Definition QUI (k : Z) (m m' : mem) : Prop := Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 /\ OTH bm pb k m m' /\ @MarioFoot.MFtg False True ge bm m m'.
  Lemma live_oth : forall km m k ty h hb fd t m' vr, W m -> AT km m ->
    In (Int.unsigned ty, h) IF.live_h -> Genv.find_symbol ge h = Some hb ->
    Genv.find_funct ge (Vptr hb Ptrofs.zero) = Some fd ->
    IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr ->
    h <> INT._interact_text -> QUI k m m'.
  Proof.
    intros km m k ty h hb fd t m' vr (Hok & FW & HIn & HF & c & Hc & HM & K0) HA Hin Hs Hf Hk Lt Hx Nt.
    pose proof (w_bud c HM) as Hb.
    assert (R : forall f, hrow lp bm pb MWF False h f -> hrowO lp bm pb MWF h f -> In h interaction_handler_ids ->
                (prog_defmap INT.prog) ! h = Some (Gfun (Internal f)) -> fd = Internal f -> QUI k m m').
    { intros f Hr Ho Hi Hd ->.
      pose proof (Hih h f Hi Hd m ty _ _ t m' vr (proj1 (proj2 HA)) Hx Hok) as Hok'.
      pose proof (Hr km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hin Hok' Hc Hb Hx) as O.
      split; [exact (out_y lp bm _ _ _ O Hc) | split; [exact (Ho km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hin Hok' Hc Hb Hx) | exact (proj1 O)]]. }
    assert (I : In h [INT._interact_coin; INT._interact_cannon_base; INT._interact_pole; INT._interact_breakable; INT._interact_cap]).
    { unfold IF.live_h in Hin. cbn [In] in Hin |- *.
      destruct Hin as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as _ <-; try tauto. exfalso; exact (Nt eq_refl). }
    assert (J : In h interaction_handler_ids).
    { apply BootMWF.mem_id_true_in. cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | []]]]]]; vm_compute; reflexivity. }
    cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | []]]]]].
    - exact (R _ (coin_row lp H12 bm pb MWF Hbm Hpb) (coin_oth lp H12 bm pb MWF Hbm Hpb) J IF.dm_coin (IF.fun_int lp H12 _ _ IF.dm_coin _ _ Hs Hf)).
    - exact (R _ (cannon_row lp H12 bm pb MWF Hbm Hpb) (cannon_oth lp H12 bm pb MWF Hbm Hpb) J IF.dm_cannon (IF.fun_int lp H12 _ _ IF.dm_cannon _ _ Hs Hf)).
    - exact (R _ (pole_row lp H12 bm pb MWF Hbm Hpb) (pole_oth lp H12 bm pb MWF Hbm Hpb) J IF.dm_pole (IF.fun_int lp H12 _ _ IF.dm_pole _ _ Hs Hf)).
    - exact (R _ (breakable_row lp H12 bm pb MWF Hbm Hpb) (breakable_oth lp H12 bm pb MWF Hbm Hpb) J IF.dm_breakable (IF.fun_int lp H12 _ _ IF.dm_breakable _ _ Hs Hf)).
    - exact (R _ (cap_row lp H12 bm pb MWF Hbm Hpb Hlsf) (cap_oth lp H12 bm pb MWF Hbm Hpb Hlsf) J IF.dm_cap (IF.fun_int lp H12 _ _ IF.dm_cap _ _ Hs Hf)).
  Qed.

  Lemma ws_rg : forall le m s t le' m' out, le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out -> ws s && negb (IP.so_sets INT._o s) = true -> Rg m m'.
  Proof.
    intros le m s t le' m' out Hm Hx Hs. apply andb_prop in Hs as [Hs _].
    exact (proj2 (proj2 (proj2 (proj2 (ws_eff _ _ _ _ _ _ _ _ Hx eq_refl Hs Hm))))).
  Qed.

  (* ---- a second fact carried through the walk ---- *)
  (* K i: before entry i of the table; KF: after the last handler that runs *)
  Variable K : Z -> mem -> Prop.
  Variable KF : mem -> Prop.
  Hypothesis K_rg : forall i m m', W m -> W m' -> Rg m m' -> K i m -> K i m'.
  Hypothesis KF_rg : forall m m', W m -> W m' -> Rg m m' -> KF m -> KF m'.
  Hypothesis K_up : forall i m, K i m -> K (i + 1) m.
  Hypothesis K_fin : forall i m, K i m -> KF m.
  Hypothesis K_hnd : forall i km m k ty h hb fd t m' vr, 0 <= i < 31 -> W m -> AT km m -> K i m ->
    nth_error itab_init (2 * Z.to_nat i) = Some (Init_int32 ty) -> In (Int.unsigned ty, h) IF.live_h ->
    Genv.find_symbol ge h = Some hb -> Genv.find_funct ge (Vptr hb Ptrofs.zero) = Some fd ->
    IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr -> W m' -> (h <> INT._interact_text -> QUI k m m') ->
    KF m' /\ (bool_val vr tuint m' = Some false -> K (i + 1) m').
  Hypothesis KF_ck : forall m t m' vr, W m -> KF m ->
    eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr -> W m' -> WAL lp bm pb m m' -> KF m'.

  (* ---- one step of the loop (InteractFoot.mi_iter's walk, from m) ---- *)
  Ltac le_simp :=
    repeat first [ rewrite PTree.gss
                 | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity) ].
  Ltac get_le E x v H :=
    match type of E with eval_expr _ _ ?L _ _ _ => assert (H : L ! x = Some v) by (le_simp; assumption) end.
  Notation LIm := (IF.LIm bm).

  Definition LK (le : temp_env) (m : mem) : Prop := forall i, le ! INT._i = Some (Vint i) -> K (Int.signed i) m.
  Lemma iter : forall le m t le1 m1 out1, W m -> LIm le -> LK le m ->
    exec_stmt function_entry2 ge empty_env le m IF.mi_body t le1 m1 out1 ->
    W m1 /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero) /\
    ((out1 = Out_normal /\ (exists i, le1 ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31)
        /\ forall i, le1 ! INT._i = Some (Vint i) -> K (Int.signed i + 1) m1)
     \/ out1 = Out_break /\ KF m1).
  Proof.
    intros le m tr le1 m1 out1 HW (Hm & i & Hi & Hir) HK H. specialize (HK i Hi).
    pose proof HW as (Hok & FW & HIn & _). destruct (at_ lp bm pb Hpb m FW (proj1 HIn)) as (km & HA).
    pose proof HA as (Hkm & Hmo & Hcl). pose proof (w_gn lp bm m FW) as Hgn.
    pose proof (IF.Inv_refl lp bm pb km m AUD 1) as I0.
    pose proof (fun tb ofs v => Hitab m tb ofs v (proj2 (proj2 Hok))) as Hit.
    unfold IF.mi_body, IF.mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply seq_inv in H as [(t1 & le2 & m2 & t2 & Hg & H) | (Hg & Hn)].
    2: { apply if_inv in Hg as (vc & bc & _ & _ & Hg). destruct bc.
         - apply skip_inv in Hg as (_ & _ & E). exfalso; exact (Hn E).
         - apply IF.brk_inv in Hg as (-> & -> & ->). split; [exact HW | split; [exact Hm | right; split; [reflexivity | exact (K_fin _ _ HK)]]]. }
    apply if_inv in Hg as (vc & bc & Ec & Bc & Hg).
    destruct bc; [| apply IF.brk_inv in Hg as (_ & _ & E); discriminate E].
    apply skip_inv in Hg as (-> & -> & _).
    apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs). apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-.
    apply (IF.ev_n31 lp H12) in X2. subst x2. cbn in Xs. injection Xs as <-.
    cbn in Bc. destruct (Int.lt i (Int.repr 31)) eqn:Elt; cbn in Bc; [| discriminate Bc].
    assert (Hi31 : Int.signed i < 31).
    { unfold Int.lt in Elt. rewrite (Int.signed_repr 31) in Elt by (cbn; lia).
      destruct (zlt _ _); [lia | discriminate Elt]. }
    apply seq_inv in H as [(t3 & le3 & m3 & t4 & Ha & H) | (Ha & Hn)];
      [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ Ha))].
    apply set_inv in Ha as (vt & Evt & -> & -> & _).
    destruct (IF.ev_tab lp H12 m le i INT._interactType tuint 0 vt (IF.fo_ity lp H12) eq_refl Hi Evt) as (tb & Htb & Lt).
    rewrite IF.u_tab in Lt by lia. rewrite Z.add_0_r in Lt.
    destruct (IF.tab_type lp bm pb km m AUD 1 Hbm Hpb Hkm Hgn Hit m tb i vt I0 Htb ltac:(lia) Lt) as (t & -> & Nt).
    apply seq_inv in H as [(t5 & le5 & m5 & t6 & Hb & H) | (Hb & Hn)];
      [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ Hb))].
    apply set_inv in Hb as (v14 & Ev14 & -> & -> & _).
    get_le Ev14 INT._m (Vptr bm Ptrofs.zero) Hm3.
    pose proof (IF.ev_mf lp bm m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v14 (IF.fo_cit lp H12) eq_refl ltac:(lia) Hm3 Ev14) as Lc.
    apply if_inv in H as (vc2 & bc2 & Ec2 & Bc2 & H).
    apply ev_binop in Ec2 as (y1 & y2 & Y1 & Y2 & Ys). apply ev_temp in Y1. apply ev_temp in Y2.
    getnorm Y1. injection Y1 as <-. getnorm Y2. injection Y2 as <-.
    assert (exists c, v14 = Vint c) as (c & ->).
    { destruct v14 as [| c | | | | b o]; cbn in Ys; try discriminate Ys. eauto. }
    cbn in Ys. injection Ys as <-.
    destruct bc2.
    2: { apply skip_inv in H as (-> & -> & ->). split; [exact HW |].
         split; [le_simp; exact Hm | left].
         split; [reflexivity | split; [exists i; split; [le_simp; exact Hi | lia] |]].
         intros j Hj. getnorm Hj. rewrite Hi in Hj. injection Hj as <-. exact (K_up _ _ HK). }
    (* object = mario_get_collided_object(m, interactType) *)
    apply seq_inv in H as [(t7 & le7 & m7 & t8 & Hc & H) | (Hc & Hn)].
    2: { exfalso. apply seq_inv in Hc as [(? & ? & ? & ? & Hc1 & Hc2) | (Hc1 & Hn1)].
         - exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ Hc2)).
         - apply call_inv in Hc1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
           exact (Hn1 E). }
    apply seq_inv in Hc as [(t9 & le9 & m9 & t10 & Hcall & Hso) | (Hcall & Hn)].
    2: { exfalso. apply call_inv in Hcall as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
         exact (Hn E). }
    apply call_inv in Hcall as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (IF.fun_int lp H12 _ _ IF.dm_mgco _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & E2 & C2).
    injection E as <- <-. apply ev_temp in E1. apply ev_temp in E2.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-.
    cbn in C1, C2. injection C1 as <-. injection C2 as <-.
    pose proof (IF.w_types bm pb km m Hkm Hmo (w_ww lp bm m FW)) as Hty.
    pose proof (IF.w_ncoll bm pb km m Hkm Hmo (w_ww lp bm m FW)) as Hnc.
    destruct (IF.mgco_ok lp H12 bm pb km m AUD 1 Hbm Hpb Hkm Hgn Hmo Hcl Hty Hnc m t _ _ _ I0 Hcall)
      as (-> & Hres).
    apply set_inv in Hso as (vo & Evo & -> & -> & _). apply ev_temp in Evo. getnorm Evo. injection Evo as <-.
    (* m->collidedObjInteractTypes &= ~interactType *)
    apply seq_inv in H as [(t11 & le11 & m11 & t12 & Hd & H) | (Hd & Hn)].
    2: { exfalso. apply seq_inv in Hd as [(? & ? & ? & ? & Hd1 & Hd2) | (Hd1 & Hn1)].
         - apply assign_inv in Hd2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (IF.set_normal _ _ _ _ _ _ _ _ _ Hd1)). }
    apply seq_inv in Hd as [(t13 & le13 & m13 & t14 & Hd1 & Hd2) | (Hd1 & Hn)];
      [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ Hd1))].
    apply set_inv in Hd1 as (v17 & Ev17 & -> & -> & _).
    get_le Ev17 INT._m (Vptr bm Ptrofs.zero) Hm7.
    pose proof (IF.ev_mf lp bm m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v17 (IF.fo_cit lp H12) eq_refl ltac:(lia) Hm7 Ev17) as L17.
    rewrite Lc in L17. injection L17 as <-.
    apply assign_inv in Hd2 as (b2 & o2 & bf2 & w & v & Hl & Ea & Ca & As & -> & _).
    destruct (lv_fld ge empty_env m _ INT._m INT._MarioState INT._collidedObjInteractTypes tuint b2 o2 bf2 164 (IF.fo_cit lp H12) Hl)
      as (o0 & Hm' & -> & ->).
    getnorm Hm'. rewrite Hm in Hm'. injection Hm' as <- <-.
    apply (store_by_value ge tuint _ _ _ _ _ _ Mint32) in As; [| reflexivity | reflexivity].
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    apply ev_binop in Ea as (z1 & z2 & Z1 & Z2 & Zs). apply ev_temp in Z1. getnorm Z1. injection Z1 as <-.
    apply IF.ev_unop in Z2 as (z3 & Z3 & Zu). apply ev_temp in Z3. getnorm Z3. injection Z3 as <-.
    cbn in Zu. injection Zu as <-. cbn in Zs. injection Zs as <-. cbn in Ca. injection Ca as <-.
    rename m11 into m'.
    assert (HI2 : IF.Inv lp bm pb km m AUD 1 m').
    { apply (IF.inv_store lp bm pb km m AUD 1 m Mint32 bm 164 _ m' I0 As); [| right; right; lia].
      intros j Hj. left. split; [reflexivity | unfold IF.bm_prot; cbn [size_chunk] in Hj; lia]. }
    assert (HW2 : W m').
    { apply (same_step km m m' HW HA HI2).
      - exact (Hwin _ _ Mint32 164 _ (proj2 (proj2 Hok)) (eq_refl true) As).
      - exact (clk_store _ _ _ _ _ _ As (ex_intro _ _ Hbm)). }
    assert (HK2 : K (Int.signed i) m') by (apply (K_rg _ m m' HW HW2); [apply (rg_bm _ _ _ _ _ As); cbn [size_chunk]; lia | exact HK]).
    assert (KP : forall ch d, Mem.load ch m' pb d = Mem.load ch m pb d).
    { intros ch d. apply (Mem.load_store_other _ _ _ _ _ _ As). left. exact (not_eq_sym (IF.bm_pb lp bm pb Hbm Hpb)). }
    assert (HA2 : AT km m').
    { split; [exact Hkm |]. split.
      - rewrite (Mem.load_store_other _ _ _ _ _ _ As) by (right; cbn [size_chunk]; lia). exact Hmo.
      - intros j v Hj Lv. rewrite KP in Lv. exact (Hcl j v Hj Lv). }
    (* t'15 = object->oInteractStatus *)
    apply seq_inv in H as [(t15 & le15 & m15 & t16 & He & H) | (He & Hn)];
      [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ He))].
    apply set_inv in He as (v15 & Ev15 & -> & -> & _).
    destruct Hres as [(-> & _) | (k & Hk & -> & Lk)].
    { (* NULL: the C reads through it (header, UB COVERAGE) *)
      exfalso. inv Ev15.
      match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        destruct (CollWalk.lv_rawk lp H12 _ _ INT._object _ _ _ _ _ _ (IF.ufo_s lp H12) Hx) as (b0 & o9 & Hx0 & _) end.
      getnorm Hx0. discriminate Hx0. }
    clear Ev15.
    assert (Hk2 : IF.coll_at pb km m' k).
    { destruct Hk as (Hk0 & n & j & Ln & Hj & Hj4 & Lj). split; [exact Hk0 |]. exists n, j. rewrite !KP. auto. }
    assert (Lk' : Mem.load Mint32 m' pb (k * 608 + 304) = Some (Vint t)) by (rewrite KP; exact Lk).
    apply if_inv in H as (vc3 & bc3 & _ & _ & H).
    destruct bc3.
    2: { apply skip_inv in H as (-> & -> & ->). split; [exact HW2 |].
         split; [le_simp; exact Hm | left].
         split; [reflexivity | split; [exists i; split; [le_simp; exact Hi | lia] |]].
         intros j Hj. getnorm Hj. rewrite Hi in Hj. injection Hj as <-. exact (K_up _ _ HK2). }
    apply seq_inv in H as [(t17 & le17 & m17 & t18 & Hf & H) | (Hf & Hn)].
    2: { exfalso. apply seq_inv in Hf as [(? & ? & ? & ? & Hf1 & Hf2) | (Hf1 & Hn1)].
         - apply call_inv in Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (IF.set_normal _ _ _ _ _ _ _ _ _ Hf1)). }
    apply seq_inv in Hf as [(t19 & le19 & m19 & t20 & Hf1 & Hf2) | (Hf1 & Hn)];
      [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ Hf1))].
    apply set_inv in Hf1 as (vh & Evh & -> & -> & _).
    get_le Evh INT._i (Vint i) Hi'.
    destruct (IF.ev_tab lp H12 m' _ i INT._handler
                (tptr (Tfunction ((tptr (Tstruct INT._MarioState noattr)) :: tuint ::
                                  (tptr (Tstruct INT._Object noattr)) :: nil) tuint cc_default))
                4 vh (IF.fo_hnd lp H12) eq_refl Hi' Evh) as (tb' & Htb' & Lh).
    rewrite Htb in Htb'. injection Htb' as <-.
    rewrite IF.u_tab in Lh by lia.
    destruct (IF.tab_hnd lp bm pb km m AUD 1 Hbm Hpb Hkm Hgn Hit m' tb i vh HI2 Htb ltac:(lia) Lh) as (h & o & hb & Nh & Hhb & ->).
    destruct (Hty k Hk) as (ty & Lty & Hwm).
    change IF.SLOT with 608 in Lty, Lk. rewrite Lk in Lty. injection Lty as <-.
    destruct (IF.pair_live _ _ _ _ Nt Nh Hwm) as (Hlive & ->).
    apply call_inv in Hf2 as (tya' & tyr' & cc' & vf' & vargs' & fd' & vres' & Hcf' & Evf' & Eal' & Hff' & _ & Hcall' & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf'. injection Hcf' as <- <- <-.
    apply ev_temp in Evf'. rewrite PTree.gss in Evf'. injection Evf' as <-.
    destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal')
      as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. apply ev_temp in E2. apply ev_temp in E3.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-. getnorm E3. injection E3 as <-.
    cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
    pose proof (live_call km m' k t h hb fd' _ _ _ HW2 HA2 Hlive Hhb Hff' Hk2 Lk' Hcall') as HW3.
    destruct (K_hnd _ km m' k t h hb fd' _ _ _ (conj (proj1 Hir) Hi31) HW2 HA2 HK2 Nt Hlive Hhb Hff' Hk2 Lk' Hcall' HW3 (live_oth km m' k t h hb fd' _ _ _ HW2 HA2 Hlive Hhb Hff' Hk2 Lk' Hcall')) as (HF3 & HK3).
    apply if_inv in H as (vc4 & bc4 & Ec4 & Bc4 & H). apply ev_temp in Ec4. getnorm Ec4. injection Ec4 as <-. cbn [typeof] in Bc4. destruct bc4.
    - apply IF.brk_inv in H as (-> & -> & ->). split; [exact HW3 |].
      split; [le_simp; exact Hm | right; split; [reflexivity | exact HF3]].
    - apply skip_inv in H as (-> & -> & ->). split; [exact HW3 |].
      split; [le_simp; exact Hm | left].
      split; [reflexivity | split; [exists i; split; [le_simp; exact Hi | lia] |]].
      intros j Hj. getnorm Hj. rewrite Hi in Hj. injection Hj as <-. exact (HK3 Bc4).
  Qed.

  Lemma incr_i : forall le m t le' m' out, exec_stmt function_entry2 ge empty_env le m IF.mi_incr t le' m' out ->
    (exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31) ->
    (forall i, le ! INT._i = Some (Vint i) -> K (Int.signed i + 1) m) -> LK le' m.
  Proof.
    intros le m t le' m' out H (i & Hi & Hr) A j Hj. specialize (A i Hi).
    unfold IF.mi_incr, IF.mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply set_inv in H as (v & Ev & -> & -> & _). apply ev_binop in Ev as (x1 & x2 & X1 & X2 & Xs).
    apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-. apply ev_const in X2. subst x2.
    cbn in Xs. injection Xs as <-. rewrite PTree.gss in Hj. injection Hj as <-.
    rewrite Int.add_signed, (Int.signed_repr 1) by (cbn; lia). rewrite Int.signed_repr by (cbn; lia). exact A.
  Qed.

  Lemma loop : forall le m t le' m' out, W m -> LIm le -> LK le m ->
    exec_stmt function_entry2 ge empty_env le m (Sloop IF.mi_body IF.mi_incr) t le' m' out ->
    W m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal /\ KF m'.
  Proof.
    intros le m t le' m' out HW HL HK H.
    remember (Sloop IF.mi_body IF.mi_incr) as S eqn:ES.
    remember empty_env as e eqn:Ee.
    revert HW HL HK. induction H; intros HW HL HK; try discriminate ES; injection ES as E1 E2; subst.
    - match goal with Hb : exec_stmt _ _ _ _ _ IF.mi_body _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        destruct (iter _ _ _ _ _ _ HW HL HK Hb) as (HI1 & Hm1 & [(-> & _) | (-> & HF1)]); inv Ho end.
      auto.
    - match goal with Hb : exec_stmt _ _ _ _ _ IF.mi_incr _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        unfold IF.mi_incr, IF.mpi_loop in Hb; cbn [INT.f_mario_process_interactions fn_body] in Hb;
        apply set_inv in Hb as (_ & _ & _ & _ & ->); inv Ho end.
    - match goal with Hb : exec_stmt _ _ _ _ _ IF.mi_body _ _ _ _, Hnc : out_normal_or_continue _,
                      Hc : exec_stmt _ _ _ _ _ IF.mi_incr _ _ _ _ |- _ =>
        destruct (iter _ _ _ _ _ _ HW HL HK Hb) as (HI1 & Hm1 & [(_ & Hi1 & HK1) | (-> & _)]); [| inv Hnc];
        pose proof (incr_i _ _ _ _ _ _ Hc Hi1 HK1) as HK2;
        destruct (IF.mi_incr_ok lp bm _ _ _ _ _ _ Hm1 Hi1 Hc) as (-> & _ & HL2)
      end.
      eapply IHexec_stmt3; eauto.
  Qed.

  (* ---- the whole call ---- *)
  Theorem mpi_K : forall m t m' vr, W m -> K 0 m ->
    eval_funcall function_entry2 ge m (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    W m' /\ KF m'.
  Proof.
    intros m t m' vr HW HK H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    cbn [fn_params INT.f_mario_process_interactions bind_parameter_temps] in Hb. injection Hb as <-.
    cbn [INT.f_mario_process_interactions fn_body] in Hx.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Hm0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by apply PTree.gss; generalize dependent L end.
    intros le0 Hx Hm0.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)].
    2: { exfalso. exact (Hn (proj2 (proj2 (ws_step _ _ _ _ _ _ _ HW Hm0 H1 ltac:(vm_compute; reflexivity))))). }
    destruct (ws_step _ _ _ _ _ _ _ HW Hm0 H1 ltac:(vm_compute; reflexivity)) as (HW1 & Hm1 & _).
    pose proof (K_rg _ _ _ HW HW1 (ws_rg _ _ _ _ _ _ _ Hm0 H1 ltac:(vm_compute; reflexivity)) HK) as HK1.
    apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H2 & Hx) | (H2 & Hn)].
    2: { exfalso. exact (Hn (proj2 (proj2 (ws_step _ _ _ _ _ _ _ HW1 Hm1 H2 ltac:(vm_compute; reflexivity))))). }
    destruct (ws_step _ _ _ _ _ _ _ HW1 Hm1 H2 ltac:(vm_compute; reflexivity)) as (HW2 & Hm2 & _).
    pose proof (K_rg _ _ _ HW1 HW2 (ws_rg _ _ _ _ _ _ _ Hm1 H2 ltac:(vm_compute; reflexivity)) HK1) as HK2.
    assert (P3 : forall t5 le5 m5 out5, exec_stmt function_entry2 ge empty_env le3 m3
                   (match fn_body INT.f_mario_process_interactions with
                    | Ssequence _ (Ssequence _ (Ssequence p _)) => p | _ => Sskip end) t5 le5 m5 out5 ->
                   W m5 /\ le5 ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out5 = Out_normal /\ KF m5).
    { intros t5 le5 m5 out5 H3. cbn [INT.f_mario_process_interactions fn_body] in H3.
      apply seq_inv in H3 as [(t7 & le7 & m7 & t8 & A3 & IF3) | (A3 & Hn)].
      2: { exfalso. exact (Hn (proj2 (proj2 (ws_step _ _ _ _ _ _ _ HW2 Hm2 A3 ltac:(vm_compute; reflexivity))))). }
      destruct (ws_step _ _ _ _ _ _ _ HW2 Hm2 A3 ltac:(vm_compute; reflexivity)) as (HW7 & Hm7 & _).
      pose proof (K_rg _ _ _ HW2 HW7 (ws_rg _ _ _ _ _ _ _ Hm2 A3 ltac:(vm_compute; reflexivity)) HK2) as HK7.
      apply if_inv in IF3 as (vc & bc & _ & _ & IF3). destruct bc.
      - apply seq_inv in IF3 as [(t9 & le9 & m9 & t10 & S0 & Lp) | (S0 & Hn)];
          [| exfalso; exact (Hn (IF.set_normal _ _ _ _ _ _ _ _ _ S0))].
        apply set_inv in S0 as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
        assert (HL : LIm (PTree.set INT._i (Vint (Int.repr 0)) le7)).
        { split; [le_simp; exact Hm7 | exists (Int.repr 0); split; [apply PTree.gss |]].
          change (Int.signed (Int.repr 0)) with 0. lia. }
        refine (loop _ _ _ _ _ _ HW7 HL _ Lp). intros j Hj. rewrite PTree.gss in Hj. injection Hj as <-. exact HK7.
      - apply skip_inv in IF3 as (-> & -> & ->). pose proof (K_fin _ _ HK7). auto. }
    apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H3 & Hx) | (H3 & Hn)].
    2: { exfalso. destruct (P3 _ _ _ _ H3) as (_ & _ & E & _). exact (Hn E). }
    destruct (P3 _ _ _ _ H3) as (HW5 & Hm5 & _ & HF5).
    apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & Q1 & Hx) | (Q1 & Hn)].
    2: { exfalso. exact (Hn (proj2 (proj2 (ws_step _ _ _ _ _ _ _ HW5 Hm5 Q1 ltac:(vm_compute; reflexivity))))). }
    destruct (ws_step _ _ _ _ _ _ _ HW5 Hm5 Q1 ltac:(vm_compute; reflexivity)) as (HW9 & Hm9 & _).
    pose proof (KF_rg _ _ HW5 HW9 (ws_rg _ _ _ _ _ _ _ Hm5 Q1 ltac:(vm_compute; reflexivity)) HF5) as HF9.
    (* check_kick_or_punch_wall(m) *)
    apply seq_inv in Hx as [(t11 & le11 & m11 & t12 & Q2 & Hx) | (Q2 & Hn)].
    2: { exfalso. apply call_inv in Q2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E). }
    apply call_inv in Q2 as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge _ _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    pose proof (IF.fun_int lp H12 _ _ IF.dm_ckpw _ _ Hsf Hff) as Efd. rewrite Efd in Hcall, Hff. clear Efd.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite Hm9 in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    assert (HW11 : W m11 /\ WAL lp bm pb m9 m11).
    { destruct HW9 as (Hok & FW & HIn & HF & c & Hc & HM & K0). pose proof (Hckp (ex_intro _ bf (conj Hsf Hff)) _ _ _ _ Hcall Hok) as Hok'.
      destruct (ckpw_both lp H12 bm pb MWF Hbm Hpb _ _ _ _ c Hok FW HIn HF Hok' Hc (w_bud c HM) Hcall) as (OO & WL).
      exact (conj (w_out _ m11 c Hok' OO HM K0) WL). }
    destruct HW11 as (HW11 & WL11).
    pose proof (KF_ck _ _ _ _ HW9 HF9 Hcall HW11 WL11) as HF11.
    pose proof (proj1 (ws_step _ _ _ _ _ _ _ HW11 Hm9 Hx ltac:(vm_compute; reflexivity))) as HWe.
    split; [exact HWe | exact (KF_rg _ _ HW11 HWe (ws_rg _ _ _ _ _ _ _ Hm9 Hx ltac:(vm_compute; reflexivity)) HF11)].
  Qed.
End MS.

(* ======================================================================= *)
(* THE ROW                                                                 *)
(* ======================================================================= *)
(* GOAL 1's facts the walk uses at its intermediate memories (IntLeaves) *)
Definition int_leaves (lp : Clight.program) (bm : block) (MWF : mem -> Prop) : Prop :=
  (forall gid bg ch d v m m', In gid mpi_globs -> Genv.find_symbol (lp_ge lp) gid = Some bg ->
     MWF m -> Mem.store ch m bg d v = Some m' -> MWF m')
  /\ (forall m tb ofs v, MWF m -> Genv.find_symbol (lp_ge lp) INT._sInteractionHandlers = Some tb ->
     Mem.load Mint32 m tb ofs = Some v -> itab_val (lp_ge lp) ofs v)
  /\ (forall hid f, In hid interaction_handler_ids ->
     (prog_defmap INT.prog) ! hid = Some (Gfun (Internal f)) ->
     forall m ty pb mo o t m' vr, Mem.load Mint32 m bm 136 = Some (Vptr pb mo) ->
     eval_funcall function_entry2 (lp_ge lp) m (Internal f) [Vptr bm Ptrofs.zero; Vint ty; Vptr pb o] t m' vr ->
     mem_ok_lp bm MWF m -> mem_ok_lp bm MWF m')
  /\ (resolves lp INT._check_kick_or_punch_wall (Internal INT.f_check_kick_or_punch_wall) -> forall m t m' vr,
     eval_funcall function_entry2 (lp_ge lp) m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
     mem_ok_lp bm MWF m -> mem_ok_lp bm MWF m').

(* m is read before anything can depend on it: a non-pointer m has no run *)
Lemma mpi_arg : forall lp (H12 : linked12 lp) m v t m' vr,
  eval_funcall function_entry2 (lp_ge lp) m (Internal INT.f_mario_process_interactions) [v] t m' vr ->
  exists b o, v = Vptr b o.
Proof.
  intros lp H12 m v t m' vr H.
  destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
  cbn [fn_params INT.f_mario_process_interactions bind_parameter_temps] in Hb. injection Hb as <-.
  cbn [INT.f_mario_process_interactions fn_body] in Hx.
  match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (Hm0 : L ! INT._m = Some v) by apply PTree.gss; generalize dependent L end.
  intros le0 Hx Hm0.
  apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)];
    apply assign_inv in H1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & -> & E); [| exfalso; exact (Hn E)].
  assert (P : forall t3 le3 m3 out3, exec_stmt function_entry2 (lp_ge lp) empty_env le0 m1
      (match fn_body INT.f_mario_process_interactions with
       | Ssequence _ (Ssequence p _) => p | _ => Sskip end) t3 le3 m3 out3 -> exists b o, v = Vptr b o).
  { clear Hx. intros t3 le3 m3 out3 Hx. cbn [INT.f_mario_process_interactions fn_body] in Hx.
    assert (Q : forall t4 le4 m4 out4, exec_stmt function_entry2 (lp_ge lp) empty_env le0 m1
        (match fn_body INT.f_mario_process_interactions with
         | Ssequence _ (Ssequence (Ssequence p _) _) => p | _ => Sskip end) t4 le4 m4 out4 -> exists b o, v = Vptr b o).
    { clear Hx. intros t4 le4 m4 out4 Hx. cbn [INT.f_mario_process_interactions fn_body] in Hx.
      assert (R : forall t5 le5 m5 out5, exec_stmt function_entry2 (lp_ge lp) empty_env le0 m1
          (Sset INT._t'20 (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._action tuint)) t5 le5 m5 out5 ->
          exists b o, v = Vptr b o).
      { intros t5 le5 m5 out5 Hs. apply set_inv in Hs as (w & Ew & _). inv Ew.
        match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
          destruct (lv_fld (lp_ge lp) empty_env m1 le0 INT._m INT._MarioState INT._action _ _ _ _ 12 (IF.fo_act lp H12) Hl)
            as (o0 & Hm' & _) end.
        rewrite Hm0 in Hm'. injection Hm' as ->. eauto. }
      apply seq_inv in Hx as [(t6 & le6 & m6 & t7 & Hx & _) | (Hx & _)]; exact (R _ _ _ _ Hx). }
    apply seq_inv in Hx as [(t6 & le6 & m6 & t7 & Hx & _) | (Hx & _)]; exact (Q _ _ _ _ Hx). }
  apply seq_inv in Hx as [(t6 & le6 & m6 & t7 & Hx & _) | (Hx & _)]; exact (P _ _ _ _ Hx).
Qed.

(* THE ROW but for who owns a time stop: MFt, not MF.  MpiGate.mpi_row closes that *)
Theorem mpi_rowT : forall lp (H12 : linked12 lp) bm (MWF : mem -> Prop),
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  (forall m v, mem_ok_lp bm MWF m -> gms_val lp v m -> marg_ok bm [v]) ->
  (forall mm mm' ch (delta : Z) vv,
      MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm') ->
  int_leaves lp bm MWF -> AudioInv.ls_frame_ai lp -> FpuFloor.sqrtf_spec ->
  forall fd v, resolves lp mario._mario_process_interactions fd ->
  forall m t m' vr c, mem_ok_lp bm MWF m -> fworld lp bm m -> row_pre lp bm mario._mario_process_interactions v m ->
    mem_ok_lp bm MWF m' -> read_cells bm m c -> budget_ok c -> eval_funcall function_entry2 (lp_ge lp) m fd [v] t m' vr ->
    MarioFoot.MFtw (lp_ge lp) bm m m' /\ fworld lp bm m'
    /\ (exists c', read_cells bm m' c' /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c c')
    /\ post_of bm mario._mario_process_interactions m' vr.
Proof.
  intros lp H12 bm MWF Hbm Hgms Hwin (Lg & Lt & Lh & Lk) Hlsf Hsq fd v (b & Hs & Hf)
    m t m' vr c Hok FW ((Hgv & Hx) & Hsp) Hok' Hc Hb Hev.
  rewrite (IF.fun_int lp H12 _ _ dm_mpi _ _ Hs Hf) in Hev.
  pose proof (Hgms m v Hok Hgv) as Hmarg.
  destruct (mpi_arg lp H12 m v t m' vr Hev) as (b1 & o1 & ->). destruct Hmarg as [-> ->].
  assert (exists pb, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pb) as (pb & Hpb)
    by (destruct FW as (_ & _ & _ & _ & (_ & (d & F) & _) & _); eexists; exact (ff_Spool _ _ _ _ F)).
  assert (HIn : mpi_in bm m) by (unfold spre, is_mpi in Hsp; rewrite Pos.eqb_refl in Hsp; exact Hsp).
  assert (HF : FR bm m) by (unfold xpre, is_fk in Hx; rewrite Pos.eqb_refl, !orb_true_r in Hx; exact Hx).
  assert (HW : W lp bm MWF c m m)
    by (split; [exact Hok | split; [exact FW | split; [exact HIn | split; [exact HF | exists c; split; [exact Hc | exact (conj (rt_refl _ _ _) (MarioFoot.MFt_refl _ _ _))]]]]]).
  destruct (mpi_K lp H12 bm pb MWF Hbm Hpb Hwin Lg Lt (fun hid f A B m0 ty mo o => Lh hid f A B m0 ty pb mo o) Lk
              Hlsf Hsq c Hb m (fun _ _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ => I) (fun _ _ _ _ _ _ => I) (fun _ _ _ => I) (fun _ _ _ => I)
              ltac:(intros; split; [exact I | intros _; exact I]) (fun _ _ _ _ _ _ _ _ _ => I) m t m' vr HW I Hev) as ((_ & A & _ & C & c' & D1 & D2 & D3) & _).
  split; [exact D3 | split; [exact A | split; [exists c'; exact (conj D1 D2) |]]].
  unfold post_of, is_fk. rewrite Pos.eqb_refl, !orb_true_r. exact C.
Qed.
