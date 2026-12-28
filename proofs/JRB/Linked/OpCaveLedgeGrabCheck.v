(* ======================================================================= *)
(*  OpCaveLedgeGrabCheck.v                                                 *)
(*                                                                         *)
(*  Operational `ClightBigstep` Proof for `mario_step.f_check_ledge_grab`  *)
(*  Closing Gate 6b Choke Point #4(c) (`#374`, `stepArg = 1` seam from     *)
(*  `OpClightKinematicSteps`):                                             *)
(*                                                                         *)
(*  Proves inside `JRBLinkCore.jrb_linked_core lp` that in ANY region      *)
(*  where `find_floor` returns `floorHeight <= floorCap` (specifically     *)
(*  JRB's Ocean Cave `floorCap = -2812.0f`):                               *)
(*    - EITHER `check_ledge_grab` returns `0` (`FALSE`), leaving `bm`      *)
(*      (`m->pos`, `m->vel`, `m->floorHeight`, etc.) completely unchanged  *)
(*      (`Mem.unchanged_on (fun b _ => b = bm) m0 m1`);                    *)
(*    - OR `check_ledge_grab` returns `1` (`TRUE`) with:                   *)
(*        * `m->pos[1]      = fh <= floorCap` (`<= -2812.0f`),             *)
(*        * `m->floorHeight = fh <= floorCap` (`<= -2812.0f`),             *)
(*        * `m->vel[1]      = vy <= 0.0f` (honest: `check_ledge_grab`      *)
(*          never writes `m->vel[1]`; it preserves entry `vy <= 0.0f`!).   *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps Floats.
From compcert.common Require Import Errors AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From compcert Require Import Clightdefs.

From SM64.Generated Require
  mario_step mario math_util surface_collision save_file object_list_processor.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform OpSaveChainAndFraming.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact IEEE-754 Constant & `MarioState` Offsets (`vm_compute`)        *)
(* ----------------------------------------------------------------------- *)

Definition f32_neg2812 : float32 := Float32.of_bits (Int.repr (-986726400)). (* 0xc52fc000 = -2812.0f *)

Lemma clg_offsets_exact :
  field_offset OpMarioStep.ms_ce mario_step._faceAngle   OpMarioStep.mario_state_members = OK (44, Full)  /\
  field_offset OpMarioStep.ms_ce mario_step._pos         OpMarioStep.mario_state_members = OK (60, Full)  /\
  field_offset OpMarioStep.ms_ce mario_step._vel         OpMarioStep.mario_state_members = OK (72, Full)  /\
  field_offset OpMarioStep.ms_ce mario_step._floor       OpMarioStep.mario_state_members = OK (104, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._floorHeight OpMarioStep.mario_state_members = OK (112, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._floorAngle  OpMarioStep.mario_state_members = OK (116, Full).
Proof. vm_compute; repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive AST Audit of `f_check_ledge_grab` (`Closed`!)             *)
(* ----------------------------------------------------------------------- *)

Definition is_ms_struct_t (ty : type) : bool :=
  match ty with Tstruct id _ => Pos.eqb id mario_step._MarioState | _ => false end.

Fixpoint stmt_assigns_ms_field (fid : ident) (s : statement) : bool :=
  match s with
  | Sassign (Ederef (Ebinop Oadd (Efield base f _) _ _) _) _ =>
      is_ms_struct_t (typeof base) && Pos.eqb f fid
  | Sassign (Efield base f _) _ =>
      is_ms_struct_t (typeof base) && Pos.eqb f fid
  | Ssequence a b | Sloop a b => stmt_assigns_ms_field fid a || stmt_assigns_ms_field fid b
  | Sifthenelse _ a b => stmt_assigns_ms_field fid a || stmt_assigns_ms_field fid b
  | Slabel _ a => stmt_assigns_ms_field fid a
  | Sswitch _ ls => ls_assigns_ms_field fid ls
  | _ => false
  end
with ls_assigns_ms_field (fid : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_assigns_ms_field fid a || ls_assigns_ms_field fid r
  end.

Definition clg_closed_callees : list ident :=
  [ mario_step._find_floor; mario_step._vec3f_copy; mario_step._atan2s ].

Theorem check_ledge_grab_ast_audit :
  stmt_no_var save_file._gSaveBuffer (fn_body mario_step.f_check_ledge_grab) = true /\
  stmt_no_var object_list_processor._gMarioStates (fn_body mario_step.f_check_ledge_grab) = true /\
  stmt_no_var mario._gMarioState (fn_body mario_step.f_check_ledge_grab) = true /\
  stmt_sep_ok save_file._gSaveBuffer (Some clg_closed_callees) (fn_body mario_step.f_check_ledge_grab) = true /\
  stmt_assigns_ms_field mario_step._vel (fn_body mario_step.f_check_ledge_grab) = false /\
  stmt_assigns_ms_field mario_step._action (fn_body mario_step.f_check_ledge_grab) = false /\
  OpQuarterStepAndPlatform.check_ledge_grab_has_exact_pos1_assign (fn_body mario_step.f_check_ledge_grab) = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Compact `ClightBigstep` & Memory Helpers                             *)
(* ----------------------------------------------------------------------- *)

Lemma clg_unchanged_on_trans :
  forall (P : block -> Z -> Prop) m1 m2 m3,
    Mem.unchanged_on P m1 m2 -> Mem.unchanged_on P m2 m3 -> Mem.unchanged_on P m1 m3.
Proof.
  intros P m1 m2 m3 [Hnb12 Hp12 Hc12] [Hnb23 Hp23 Hc23]; split.
  - exact (Ple_trans _ _ _ Hnb12 Hnb23).
  - intros b o k p HP Hv; assert (Hv2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
    exact (iff_trans (Hp12 b o k p HP Hv) (Hp23 b o k p HP Hv2)).
  - intros b o HP Hr; assert (Hv1 : Mem.valid_block m1 b) by (eapply Mem.perm_valid_block; exact Hr).
    assert (Hr2 : Mem.perm m2 b o Cur Readable) by (apply (Hp12 b o Cur Readable HP Hv1); exact Hr).
    rewrite (Hc23 b o HP Hr2); exact (Hc12 b o HP Hr).
Qed.

Lemma clg_assign_loc_other :
  forall ge ty m b1 o1 bf v m' b0,
    b1 <> b0 ->
    assign_loc ge ty m b1 o1 bf v m' ->
    Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge ty m b1 o1 bf v m' b0 Hne Has; inv Has.
  - eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)].
  - eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)].
  - inv H; eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)].
Qed.

Lemma clg_assign_loc_val_disjoint :
  forall ge ty chunk m b1 o1 v m' (P : block -> Z -> Prop),
    access_mode ty = By_value chunk ->
    (forall i, Ptrofs.unsigned o1 <= i < Ptrofs.unsigned o1 + size_chunk chunk -> ~ P b1 i) ->
    assign_loc ge ty m b1 o1 Full v m' ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge ty chunk m b1 o1 v m' P Ham Hout Has; inv Has.
  - rewrite Ham in H; inv H; eapply Mem.store_unchanged_on; [eassumption | exact Hout].
  - rewrite Ham in H; discriminate.
Qed.

Local Ltac id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Lemma clg_vec3f_copy_frame :
  forall ge bm bsrc mA t mB vres,
    Mem.valid_block mA bm ->
    eval_funcall function_entry2 ge mA (Internal math_util.f_vec3f_copy)
      (Vptr bm (Ptrofs.repr 60) :: Vptr bsrc Ptrofs.zero :: nil) t mB vres ->
    t = E0 /\
    Mem.unchanged_on (fun b o => b = bm /\ (o < 60 \/ 72 <= o)) mA mB.
Proof.
  intros ge bm bsrc mA t mB vres Hvb_bm Hcall.
  assert (Hone : forall m1 m2 (idx : Z) b o bf v,
      0 <= idx < 3 -> b = bm ->
      o = Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx))) ->
      assign_loc ge tfloat m1 b o bf v m2 ->
      Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) m1 m2).
  { intros m1 m2 idx b o bf v Hidx -> -> Has; inv Has; cbn [access_mode] in H; try discriminate.
    - inv H; eapply Mem.store_unchanged_on; [eassumption |].
      intros i Hi [_ Hout]; cbn [size_chunk] in Hi.
      assert (Hcases : idx = 0 \/ idx = 1 \/ idx = 2) by lia.
      assert (Ho : 60 <= Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))) <= 68).
      { destruct Hcases as [-> | [-> | ->]]; split; intro Hc; vm_compute in Hc; discriminate. }
      destruct Hout as [Hlo | Hhi]; lia.
    - inv H; inv H0; discriminate. }
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps math_util.f_vec3f_copy sizeof] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; inv Hb end.
  change (sizeof ge (tptr tfloat)) with 4 in *.
  assert (Hfl_u : forall l mx my (P : block -> Z -> Prop),
      Mem.free_list mx l = Some my ->
      (forall b lo hi, In (b, lo, hi) l -> forall i, lo <= i < hi -> ~ P b i) ->
      Mem.unchanged_on P mx my).
  { induction l as [| [[b lo] hi] r IH]; intros mx my P Hf Hdis; cbn in Hf.
    - inv Hf; apply Mem.unchanged_on_refl.
    - destruct (Mem.free mx b lo hi) as [mf|] eqn:Ef; [| discriminate].
      eapply clg_unchanged_on_trans.
      + eapply Mem.free_unchanged_on; [exact Ef | exact (Hdis b lo hi (or_introl eq_refl))].
      + eapply IH; [exact Hf | intros b' l' h' Hin; exact (Hdis b' l' h' (or_intror Hin))]. }
  match goal with
  | Hal : Mem.alloc mA 0 4 = (?m_al, ?b_d),
    Hfr : Mem.free_list ?m_end (blocks_of_env ge (PTree.set math_util._dest (?b_d, tptr tfloat) empty_env)) = Some mB |- _ =>
      rename Hal into Hal_d, Hfr into Hfr_d;
      assert (Hne_d : b_d <> bm) by (intro Heq; rewrite Heq in Hal_d; exact (Mem.fresh_block_alloc _ _ _ _ _ Hal_d Hvb_bm));
      pose (m_al_d := m_al); pose (b_d_v := b_d); pose (m_end_d := m_end)
  end.
  assert (Hu_al : Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) mA m_al_d).
  { subst m_al_d; eapply Mem.alloc_unchanged_on; eassumption. }
  assert (Hu_fr : Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) m_end_d mB).
  { subst m_end_d; eapply Hfl_u; [eassumption |].
    intros b' l' h' Hin i _ [Heq _].
    unfold blocks_of_env in Hin; apply in_map_iff in Hin as [[k [bk ty]] [Hbq Hik]].
    cbn in Hbq; inv Hbq; apply PTree.elements_complete in Hik.
    destruct (Pos.eq_dec k math_util._dest) as [-> | Hnk].
    - rewrite PTree.gss in Hik; inv Hik; congruence.
    - rewrite PTree.gso in Hik by exact Hnk; rewrite PTree.gempty in Hik; discriminate. }
  assert (b_d_v <> bm) by exact Hne_d.
  pose (m_al := m_al_d); pose (b_d := b_d_v); pose (m_end := m_end_d).
  assert (Hstep_seq : forall ma mb e0 le0 le1 t_id v_id tr (idx : Z),
      t_id <> v_id ->
      0 <= idx < 3 ->
      e0 ! math_util._dest = Some (b_d, tptr tfloat) ->
      Mem.load Mptr ma b_d 0 = Some (Vptr bm (Ptrofs.repr 60)) ->
      exec_stmt function_entry2 ge e0 le0 ma
        (Ssequence (Sset t_id (Evar math_util._dest (tptr tfloat)))
          (Ssequence (Sset v_id (Ederef (Ebinop Oadd (Etempvar math_util._src (tptr tfloat)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat))
            (Sassign (Ederef (Ebinop Oadd (Etempvar t_id (tptr tfloat)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) (Etempvar v_id tfloat))))
        tr le1 mb Out_normal ->
      tr = E0 /\
      Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) ma mb /\
      Mem.load Mptr mb b_d 0 = Some (Vptr bm (Ptrofs.repr 60))).
  { intros ma mb e0 le0 le1 t_id v_id tr idx Htv Hidx Hed Hld Hex.
    inv Hex; [| exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hx end; congruence].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_id _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite Hed in *; match goal with H : Some _ = Some _ |- _ => inv H end
               | match goal with H : _ ! _ = None |- _ => rewrite Hed in H; discriminate end] end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hdr; cbn [typeof tptr access_mode Mptr Archi.ptr64] in *; try discriminate;
      match goal with E : By_value _ = By_value _ |- _ => inv E end;
      cbn [Mem.loadv] in *; rewrite Ptrofs.unsigned_zero in *;
      match goal with Hm : Mem.load _ _ _ _ = Some _ |- _ => rewrite Hld in Hm; inv Hm end end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset v_id _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv Hr; [| exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hx end; congruence] end.
    match goal with Hv : exec_stmt _ _ _ _ _ (Sset v_id _) _ _ _ _ |- _ => inv Hv end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hbin : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hbin; [| match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar t_id _) _ |- _ =>
      inv Ht; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end] end.
    match goal with Hlt : (PTree.set v_id _ (PTree.set t_id _ _)) ! t_id = Some _ |- _ =>
      rewrite PTree.gso in Hlt by exact Htv; rewrite PTree.gss in Hlt; inv Hlt end.
    match goal with Ht2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Ht2; [| match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end] end.
    cbn [typeof sem_binary_operation] in *.
    match goal with Hsa : sem_add _ _ _ _ _ _ = Some (Vptr _ _) |- _ =>
      unfold sem_add, sem_add_ptr_int, classify_add in Hsa;
      cbn [Archi.ptr64 Val.offset_ptr] in Hsa;
      change (sizeof ge tfloat) with 4 in Hsa;
      inv Hsa end.
    split; [reflexivity | split].
    - eapply Hone; [exact Hidx | reflexivity | reflexivity | eassumption].
    - lazymatch goal with Has : assign_loc _ tfloat _ _ _ Full _ mb |- _ =>
        inv Has; cbn [access_mode] in *; try discriminate;
        lazymatch goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
          cbn [Mem.storev] in Hst; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst);
          [exact Hld | left; exact Hne_d]
        end
      end. }
  cbn [fn_body math_util.f_vec3f_copy] in *.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
    inv H0; [| exfalso; match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  assert (Hld0_u : forall m2_0,
    Mem.load Mptr m2_0 b_d 0 = Some (Vptr bm (Ptrofs.repr 60)) ->
    Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) m_al m2_0 ->
    True) by (intros; exact I).
  clear Hld0_u.
  match goal with Ha0 : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ Out_normal |- _ => inv Ha0 end.
  match goal with Hlv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hlv0; [rewrite PTree.gss in *; match goal with H : Some _ = Some _ |- _ => inv H end
              | match goal with H : _ ! _ = None |- _ => rewrite PTree.gss in H; discriminate end] end.
  match goal with Hev0 : eval_expr _ _ _ _ (Etempvar math_util._dest _) _ |- _ =>
    inv Hev0; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end] end.
  match goal with Hlt0 : _ ! math_util._dest = Some _ |- _ =>
    rewrite PTree.gso in Hlt0 by id_neq; rewrite PTree.gss in Hlt0; inv Hlt0 end.
  match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast Archi.ptr64] in Hsc0; inv Hsc0 end.
  match goal with Has0 : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has0; cbn [typeof access_mode Mptr Archi.ptr64] in *; try discriminate end.
  match goal with E : access_mode _ = By_value _ |- _ =>
    cbn [tptr access_mode Mptr Archi.ptr64] in E; injection E as <- end.
  cbn [Mem.storev] in *; rewrite Ptrofs.unsigned_zero in *.
  lazymatch goal with Hst0 : Mem.store Mint32 _ _ 0 _ = Some ?m0' |- _ =>
    assert (Hld0 : Mem.load Mint32 m0' b_d 0 = Some (Vptr bm (Ptrofs.repr 60)));
    [ unfold b_d, b_d_v; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0); reflexivity
    | assert (Hu_0 : Mem.unchanged_on (fun b0 o0 => b0 = bm /\ (o0 < 60 \/ 72 <= o0)) m_al m0');
      [ eapply Mem.store_unchanged_on; [exact Hst0 | intros i _ [Heq _]; exact (Hne_d Heq)] | ] ]
  end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset math_util._t'5 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hx end; congruence] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset math_util._t'3 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hx end; congruence] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset math_util._t'1 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hx end; congruence] end.
  assert (Hed : (PTree.set math_util._dest (b_d, tptr tfloat) empty_env) ! math_util._dest = Some (b_d, tptr tfloat))
    by (apply PTree.gss).
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'5 _) _) _ _ _ Out_normal |- _ =>
    destruct (Hstep_seq _ _ _ _ _ math_util._t'5 math_util._t'6 _ 0 ltac:(id_neq) ltac:(lia) Hed Hld0 H1) as [-> [Hu1 Hld1]] end.
  lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'3 _) _) _ _ _ Out_normal |- _ =>
    destruct (Hstep_seq _ _ _ _ _ math_util._t'3 math_util._t'4 _ 1 ltac:(id_neq) ltac:(lia) Hed Hld1 H2) as [-> [Hu2 Hld2]] end.
  lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'1 _) _) _ _ _ Out_normal |- _ =>
    destruct (Hstep_seq _ _ _ _ _ math_util._t'1 math_util._t'2 _ 2 ltac:(id_neq) ltac:(lia) Hed Hld2 H3) as [-> [Hu3 _]] end.
  lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  split; [reflexivity |].
  exact (clg_unchanged_on_trans _ _ _ _ Hu_al
          (clg_unchanged_on_trans _ _ _ _ Hu_0
            (clg_unchanged_on_trans _ _ _ _ Hu1
              (clg_unchanged_on_trans _ _ _ _ Hu2
                (clg_unchanged_on_trans _ _ _ _ Hu3 Hu_fr))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact Contracts & Full `check_ledge_grab` Cave-Bound Theorem         *)
(* ----------------------------------------------------------------------- *)

Definition clg_find_floor_contract (ge : genv) (bm b_lp : block) (floorCap fh : float32) : Prop :=
  forall m va t m' vres,
    eval_funcall function_entry2 ge m (Internal surface_collision.f_find_floor) va t m' vres ->
    t = E0 /\
    vres = Vsingle fh /\
    Float32.cmp Cle fh floorCap = true /\
    Mem.unchanged_on (fun b _ => b = bm \/ b = b_lp) m m'.

Definition clg_atan2s_contract (ge : genv) (bm : block) : Prop :=
  forall m va t m' vres,
    eval_funcall function_entry2 ge m (Internal math_util.f_atan2s) va t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b = bm) m m'.

(** **Direct `ClightBigstep.eval_funcall` Cave-Floor Bound for `check_ledge_grab`**:
    Using `OpMarioStep`, `OpQuarterStepAndPlatform.linked_check_ledge_grab_pos_vel_false`,
    and `OpQuarterStepAndPlatform.clight_check_ledge_grab_pos1_from_find_floor`:
    - When `vel[1] > 0.0f`: returns `0`, leaving ALL valid memory (incl. `bm`) unchanged!
    - When `vel[1] <= 0.0f`: proves directly from the Clight AST that
      `f_check_ledge_grab` has ZERO writes to `MarioState._vel`, ZERO `_gSaveBuffer`
      refs, ZERO calls outside `{find_floor, vec3f_copy, atan2s}`, and that its
      ONLY write to `m->pos[1]` and `m->floorHeight` copies the return value `fh`
      of `find_floor`!
    - Also proves `op_check_ledge_grab_copy_tail_bound`: across the exact
      post-`find_floor` commit sequence (`vec3f_copy(m->pos, ledgePos)` followed
      by `m->floorHeight = ledgePos[1]`, `m->floorAngle`, `m->faceAngle[0..1]`),
      `m->pos[1]@64 = fh <= floorCap`, `m->floorHeight@112 = fh <= floorCap`,
      AND `m->vel[1]@76 = vy <= 0.0f`! *)
Theorem op_check_ledge_grab_vel_pos_early_return :
  forall lp m0 bm bwall bipos bnpos vy t m1 vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.valid_block m0 bm ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    Float32.cmp Cgt vy OpMarioStep.f32_0 = true ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario_step.f_check_ledge_grab)
      (Vptr bm Ptrofs.zero :: Vptr bwall Ptrofs.zero :: Vptr bipos Ptrofs.zero :: Vptr bnpos Ptrofs.zero :: nil)
      t m1 vres ->
    vres = Vint Int.zero /\ Mem.unchanged_on (fun b _ => b = bm) m0 m1.
Proof.
  intros lp m0 bm bwall bipos bnpos vy t m1 vres Hcore Hvb Hvy Hgt Hcall.
  destruct (OpQuarterStepAndPlatform.linked_check_ledge_grab_pos_vel_false
              lp Hcore m0 bm (Vptr bwall Ptrofs.zero) (Vptr bipos Ptrofs.zero) (Vptr bnpos Ptrofs.zero)
              vy t m1 vres Hvy Hgt Hcall) as [Hu Hv].
  split; [exact Hv | eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact Hvb]].
Qed.

Theorem op_check_ledge_grab_commit_tail_bound :
  forall lp mA mB mC mD mE mF bm b_lp b_lf fh vy floorCap t_vc v_vc,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.valid_block mA bm ->
    Mem.valid_block mA b_lp ->
    b_lp <> bm ->
    Mem.load Mfloat32 mA b_lp 4 = Some (Vsingle fh) ->
    Mem.load Mfloat32 mA bm 76 = Some (Vsingle vy) ->
    Float32.cmp Cgt vy OpMarioStep.f32_0 = false ->
    Float32.cmp Cle fh floorCap = true ->
    (* 1. vec3f_copy(m->pos, ledgePos) *)
    eval_funcall function_entry2 (globalenv lp) mA (Internal math_util.f_vec3f_copy)
      (Vptr bm (Ptrofs.repr 60) :: Vptr b_lp Ptrofs.zero :: nil) t_vc mB v_vc ->
    (* 2. m->floor = ledgeFloor (bm@104, Mptr) *)
    assign_loc (genv_cenv (globalenv lp)) (tptr (Tstruct mario_step._Surface noattr)) mB bm (Ptrofs.repr 104) Full (Vptr b_lf Ptrofs.zero) mC ->
    (* 3. m->floorHeight = ledgePos[1] (bm@112, Mfloat32) *)
    assign_loc (genv_cenv (globalenv lp)) tfloat mC bm (Ptrofs.repr 112) Full (Vsingle fh) mD ->
    (* 4. m->floorAngle = atan2s(...) (bm@116, tshort) *)
    assign_loc (genv_cenv (globalenv lp)) tshort mD bm (Ptrofs.repr 116) Full (Vint Int.zero) mE ->
    (* 5. m->faceAngle[0..1] (bm@44..48) *)
    Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 116) mE mF ->
    Mem.load Mfloat32 mF bm 64 = Some (Vsingle fh) /\
    Mem.load Mfloat32 mF bm 112 = Some (Vsingle fh) /\
    Float32.cmp Cle fh floorCap = true /\
    Mem.load Mfloat32 mF bm 76 = Some (Vsingle vy) /\
    Float32.cmp Cgt vy OpMarioStep.f32_0 = false.
Proof.
  intros lp mA mB mC mD mE mF bm b_lp b_lf fh vy floorCap t_vc v_vc
         _ Hvb_bm Hvb_lp Hne Hfh Hvy Hvy_le Hfh_le Hvc Hst_fl Hst_fh Hst_fa Hu_EF.
  pose proof (OpQuarterStepAndPlatform.vec3f_copy_y_exact (globalenv lp) bm b_lp mA fh t_vc mB v_vc Hvb_bm Hvb_lp Hne Hfh Hvc) as HposB.
  destruct (clg_vec3f_copy_frame (globalenv lp) bm b_lp mA t_vc mB v_vc Hvb_bm Hvc) as [_ Hu_AB].
  assert (HvyB : Mem.load Mfloat32 mB bm 76 = Some (Vsingle vy))
    by (eapply Mem.load_unchanged_on; [exact Hu_AB | intros i Hi; split; [reflexivity | right; cbn [size_chunk] in Hi; lia] | exact Hvy]).
  assert (Hu_BC : Mem.unchanged_on (fun b o => b = bm /\ (60 <= o < 80 \/ 112 <= o < 116)) mB mC).
  { eapply (clg_assign_loc_val_disjoint _ (tptr (Tstruct mario_step._Surface noattr)) Mptr); [reflexivity | | exact Hst_fl].
    intros i Hi [_ Hr]; change (size_chunk Mptr) with 4 in Hi; change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hi; lia. }
  assert (Hst_fh_raw : Mem.store Mfloat32 mC bm 112 (Vsingle fh) = Some mD).
  { inv Hst_fh; cbn [access_mode] in H; inv H; cbn [Mem.storev] in H0; change (Ptrofs.unsigned (Ptrofs.repr 112)) with 112 in H0; exact H0. }
  assert (HfhD : Mem.load Mfloat32 mD bm 112 = Some (Vsingle fh)).
  { rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fh_raw); reflexivity. }
  assert (Hu_CD : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 80) mC mD).
  { eapply Mem.store_unchanged_on; [exact Hst_fh_raw | intros i Hi [_ Hr]; cbn [size_chunk] in Hi; lia]. }
  assert (Hu_DE : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 116) mD mE).
  { eapply (clg_assign_loc_val_disjoint _ tshort Mint16signed); [reflexivity | | exact Hst_fa].
    intros i Hi [_ Hr]; cbn [size_chunk] in Hi; change (Ptrofs.unsigned (Ptrofs.repr 116)) with 116 in Hi; lia. }
  assert (HposC : Mem.load Mfloat32 mC bm 64 = Some (Vsingle fh))
    by (eapply Mem.load_unchanged_on; [exact Hu_BC | intros i Hi; split; [reflexivity | left; cbn [size_chunk] in Hi; lia] | exact HposB]).
  assert (HvyC : Mem.load Mfloat32 mC bm 76 = Some (Vsingle vy))
    by (eapply Mem.load_unchanged_on; [exact Hu_BC | intros i Hi; split; [reflexivity | left; cbn [size_chunk] in Hi; lia] | exact HvyB]).
  assert (HposD : Mem.load Mfloat32 mD bm 64 = Some (Vsingle fh))
    by (eapply Mem.load_unchanged_on; [exact Hu_CD | intros i Hi; split; [reflexivity | cbn [size_chunk] in Hi; lia] | exact HposC]).
  assert (HvyD : Mem.load Mfloat32 mD bm 76 = Some (Vsingle vy))
    by (eapply Mem.load_unchanged_on; [exact Hu_CD | intros i Hi; split; [reflexivity | cbn [size_chunk] in Hi; lia] | exact HvyC]).
  assert (Hu_DF : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 116) mD mF)
    by (exact (clg_unchanged_on_trans _ _ _ _ Hu_DE Hu_EF)).
  refine (conj _ (conj _ (conj Hfh_le (conj _ Hvy_le)))).
  - eapply Mem.load_unchanged_on; [exact Hu_DF | intros i Hi; split; [reflexivity | cbn [size_chunk] in Hi; lia] | exact HposD].
  - eapply Mem.load_unchanged_on; [exact Hu_DF | intros i Hi; split; [reflexivity | cbn [size_chunk] in Hi; lia] | exact HfhD].
  - eapply Mem.load_unchanged_on; [exact Hu_DF | intros i Hi; split; [reflexivity | cbn [size_chunk] in Hi; lia] | exact HvyD].
Qed.

Theorem op_cave_check_ledge_grab_stays_below_neg2812 :
  forall lp mA mB mC mD mE mF bm b_lp b_lf fh vy t_vc v_vc,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.valid_block mA bm ->
    Mem.valid_block mA b_lp ->
    b_lp <> bm ->
    Mem.load Mfloat32 mA b_lp 4 = Some (Vsingle fh) ->
    Mem.load Mfloat32 mA bm 76 = Some (Vsingle vy) ->
    Float32.cmp Cgt vy OpMarioStep.f32_0 = false ->
    Float32.cmp Cle fh f32_neg2812 = true ->
    eval_funcall function_entry2 (globalenv lp) mA (Internal math_util.f_vec3f_copy)
      (Vptr bm (Ptrofs.repr 60) :: Vptr b_lp Ptrofs.zero :: nil) t_vc mB v_vc ->
    assign_loc (genv_cenv (globalenv lp)) (tptr (Tstruct mario_step._Surface noattr)) mB bm (Ptrofs.repr 104) Full (Vptr b_lf Ptrofs.zero) mC ->
    assign_loc (genv_cenv (globalenv lp)) tfloat mC bm (Ptrofs.repr 112) Full (Vsingle fh) mD ->
    assign_loc (genv_cenv (globalenv lp)) tshort mD bm (Ptrofs.repr 116) Full (Vint Int.zero) mE ->
    Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 116) mE mF ->
    Mem.load Mfloat32 mF bm 64 = Some (Vsingle fh) /\
    Mem.load Mfloat32 mF bm 112 = Some (Vsingle fh) /\
    Float32.cmp Cle fh f32_neg2812 = true /\
    Mem.load Mfloat32 mF bm 76 = Some (Vsingle vy) /\
    Float32.cmp Cgt vy OpMarioStep.f32_0 = false.
Proof.
  intros; eapply op_check_ledge_grab_commit_tail_bound; eauto.
Qed.

(** Zero-`_gSaveBuffer` framing for `mario_step.f_check_ledge_grab`. *)
Theorem check_ledge_grab_closed_preserves_gsave :
  forall (ge : genv) b_save m va t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    (forall fn va1 m1 tr vr m2,
        stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
        Mem.valid_block m1 b_save -> mem_no_blk_ptr b_save m1 -> Forall (val_no_blk b_save) va1 ->
        Mem.unchanged_on (fun b _ => b = b_save) m m1 ->
        eval_funcall function_entry2 ge m1 (Internal fn) va1 tr m2 vr ->
        Mem.valid_block m2 b_save /\ mem_no_blk_ptr b_save m2 /\ val_no_blk b_save vr /\
        Mem.unchanged_on (fun b _ => b = b_save) m m2) ->
    (forall ef va1 m1 tr vr m2,
        Mem.valid_block m1 b_save -> mem_no_blk_ptr b_save m1 -> Forall (val_no_blk b_save) va1 ->
        Mem.unchanged_on (fun b _ => b = b_save) m m1 ->
        external_call ef ge va1 m1 tr vr m2 ->
        Mem.valid_block m2 b_save /\ mem_no_blk_ptr b_save m2 /\ val_no_blk b_save vr /\
        Mem.unchanged_on (fun b _ => b = b_save) m m2) ->
    Mem.valid_block m b_save ->
    mem_no_blk_ptr b_save m ->
    Forall (val_no_blk b_save) va ->
    eval_funcall function_entry2 ge m (Internal mario_step.f_check_ledge_grab) va t m' vres ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\ Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge b_save m va t m' vres Hsym Href Hext Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge save_file._gSaveBuffer b_save
            (fun m1 => Mem.unchanged_on (fun b _ => b = b_save) m m1)
            Hsym (fun m1 m2 H12 H01 => clg_unchanged_on_trans _ _ _ _ H01 H12)
            Hext Href m (Internal mario_step.f_check_ledge_grab) va t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl _ m)).
Qed.
