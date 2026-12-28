(* OpClightForward.v -- VST-style recursive forward stepper for CompCert ClightBigstep
   (`exec_stmt function_entry2`). Imports OpClightStepTactics (zero heavy TU imports).
   Precomputed struct offsets (MarioState, Object, ObjectNode, GraphNodeObject, Surface,
   Vec3f, WallCollisionData), pure expr/PTree/Ptrofs evaluator, `cl_frame_load`, and
   `cl_peel_seq`/`cl_step1`/`cl_forward`/`cl_forward_branch`. 0 Admitted, <= 300L. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario_step surface_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore.
Local Open Scope Z_scope.
Module MS := mario_step. Module SC := surface_collision.
Local Opaque MS.prog SC.prog prog_comp_env.
(* 1. Precomputed Struct-Field Offsets (zero `field_offset` cbn) *)
Definition cl_fo_ok (ge : genv) (sid fld : ident) (ofs : Z) : Prop :=
  exists co, (genv_cenv ge) ! sid = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) fld (co_members co) = OK (ofs, Full).
Definition cl_fo_chk (ce : composite_env) (sid fld : ident) (ofs : Z) : bool :=
  match ce ! sid with
  | Some co => match co_su co with
    | Struct => complete_members ce (co_members co) &&
        match field_offset ce fld (co_members co) with OK (o, Full) => Z.eqb o ofs | _ => false end
    | Union => false end
  | None => false end.
Lemma cl_fo_from_linkorder : forall (q lp : Clight.program) sid fld ofs,
  linkorder q lp -> cl_fo_chk (prog_comp_env q) sid fld ofs = true ->
  cl_fo_ok (globalenv lp) sid fld ofs.
Proof.
  intros q lp sid fld ofs Hlo Hc; unfold cl_fo_chk in Hc.
  destruct ((prog_comp_env q) ! sid) as [co|] eqn:Hco; [| discriminate].
  destruct (co_su co) eqn:Hsu; [| discriminate]; apply andb_prop in Hc as [Hcomp Hf].
  destruct (field_offset (prog_comp_env q) fld (co_members co)) as [[o [|]]|] eqn:Hfo; try discriminate.
  apply Z.eqb_eq in Hf; subst o.
  destruct (cl_linkorder_field_offset q lp sid fld co ofs Full Hlo Hco Hcomp Hfo); exists co; auto.
Qed.
Definition cl_fo_table (ce : composite_env) (sid : ident) (tbl : list (ident * Z)) : bool :=
  forallb (fun p => cl_fo_chk ce sid (fst p) (snd p)) tbl.
Lemma cl_fo_table_lookup : forall (q lp : Clight.program) sid tbl fld ofs,
  linkorder q lp -> cl_fo_table (prog_comp_env q) sid tbl = true ->
  In (fld, ofs) tbl -> cl_fo_ok (globalenv lp) sid fld ofs.
Proof.
  intros q lp sid tbl fld ofs Hlo Ht Hin; unfold cl_fo_table in Ht; rewrite forallb_forall in Ht.
  exact (cl_fo_from_linkorder q lp sid fld ofs Hlo (Ht (fld, ofs) Hin)).
Qed.
Definition cl_ms_tbl : list (ident * Z) :=
  [(MS._input,2);(MS._flags,4);(MS._action,12);(MS._terrainSoundAddend,20);(MS._actionState,24);
   (MS._actionTimer,26);(MS._actionArg,28);(MS._intendedMag,32);(MS._intendedYaw,36);
   (MS._faceAngle,44);(MS._angleVel,50);(MS._slideYaw,56);(MS._twirlYaw,58);(MS._pos,60);
   (MS._vel,72);(MS._forwardVel,84);(MS._slideVelX,88);(MS._slideVelZ,92);(MS._wall,96);
   (MS._ceil,100);(MS._floor,104);(MS._ceilHeight,108);(MS._floorHeight,112);(MS._floorAngle,116);
   (MS._waterLevel,118);(MS._marioObj,136);(MS._peakHeight,188);(MS._quicksandDepth,192)].
Definition cl_obj_tbl : list (ident * Z) :=
  [(MS._header,0);(MS._parentObj,104);(MS._prevObj,108);(MS._activeFlags,116);(MS._numCollidedObjs,118);
   (MS._hitboxRadius,504);(MS._hitboxHeight,508);(MS._behavior,524);(MS._platform,532);(MS._collisionData,536)].
Definition cl_surf_tbl : list (ident * Z) :=
  [(MS._type,0);(MS._force,2);(MS._flags,4);(MS._room,5);(MS._lowerY,6);(MS._upperY,8);
   (MS._vertex1,10);(MS._vertex2,16);(MS._vertex3,22);(MS._normal,28);(MS._originOffset,40);(MS._object,44)].
Definition cl_vec3f_tbl : list (ident * Z) := [(MS._x,0);(MS._y,4);(MS._z,8)].
Definition cl_gno_tbl   : list (ident * Z) := [(MS._angle,26);(MS._pos,32)].
Definition cl_on_tbl    : list (ident * Z) := [(MS._gfx,0)].
Definition cl_wcd_tbl   : list (ident * Z) :=
  [(SC._x,0);(SC._y,4);(SC._z,8);(SC._offsetY,12);(SC._radius,16);(SC._numWalls,22);(SC._walls,24)].
Transparent MS.prog SC.prog prog_comp_env.
Lemma cl_ms_tbl_ok    : cl_fo_table (prog_comp_env MS.prog) MS._MarioState cl_ms_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_obj_tbl_ok   : cl_fo_table (prog_comp_env MS.prog) MS._Object cl_obj_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_surf_tbl_ok  : cl_fo_table (prog_comp_env MS.prog) MS._Surface cl_surf_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_vec3f_tbl_ok : cl_fo_table (prog_comp_env MS.prog) MS.__732 cl_vec3f_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_gno_tbl_ok   : cl_fo_table (prog_comp_env MS.prog) MS._GraphNodeObject cl_gno_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_on_tbl_ok    : cl_fo_table (prog_comp_env MS.prog) MS._ObjectNode cl_on_tbl = true. Proof. vm_compute; reflexivity. Qed.
Lemma cl_wcd_tbl_ok   : cl_fo_table (prog_comp_env SC.prog) SC._WallCollisionData cl_wcd_tbl = true. Proof. vm_compute; reflexivity. Qed.
Opaque MS.prog SC.prog prog_comp_env.
Ltac cl_fo_solve Hlo s_id :=
  first [ lazymatch s_id with MS._MarioState => eapply cl_fo_table_lookup; [exact Hlo | exact cl_ms_tbl_ok |] end
        | lazymatch s_id with MS._Object => eapply cl_fo_table_lookup; [exact Hlo | exact cl_obj_tbl_ok |] end
        | lazymatch s_id with MS._Surface => eapply cl_fo_table_lookup; [exact Hlo | exact cl_surf_tbl_ok |] end
        | lazymatch s_id with MS.__732 => eapply cl_fo_table_lookup; [exact Hlo | exact cl_vec3f_tbl_ok |] end
        | lazymatch s_id with MS._GraphNodeObject => eapply cl_fo_table_lookup; [exact Hlo | exact cl_gno_tbl_ok |] end
        | lazymatch s_id with MS._ObjectNode => eapply cl_fo_table_lookup; [exact Hlo | exact cl_on_tbl_ok |] end
        | lazymatch s_id with SC._WallCollisionData => eapply cl_fo_table_lookup; [exact Hlo | exact cl_wcd_tbl_ok |] end ];
  repeat first [ left; reflexivity | right ].
(* 2. Pure Expression / Lvalue / Cast / PTree / Ptrofs Evaluator (zero `cbn in *`) *)
Lemma cl_ptrofs_add_repr : forall a b, Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof. intros a b; unfold Ptrofs.add; apply Ptrofs.eqm_samerepr; exact (Ptrofs.eqm_sym _ _ (Ptrofs.eqm_add _ _ _ _ (Ptrofs.eqm_unsigned_repr a) (Ptrofs.eqm_unsigned_repr b))). Qed.
Lemma cl_ptrofs_mul_of_ints : forall a b, 0 <= b <= Int.max_signed -> Ptrofs.mul (Ptrofs.repr a) (Ptrofs.of_ints (Int.repr b)) = Ptrofs.repr (a * b).
Proof.
  intros a b Hb; unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); lia).
  apply Ptrofs.eqm_samerepr; exact (Ptrofs.eqm_sym _ _ (Ptrofs.eqm_mult _ _ _ _ (Ptrofs.eqm_unsigned_repr a) (Ptrofs.eqm_unsigned_repr b))).
Qed.
Ltac cl_ptree_in H := cbn [set_opttemp] in H; repeat first [ rewrite PTree.gss in H | rewrite PTree.gso in H by cl_ident_neq ].
Ltac cl_ptrofs_simp := repeat first [ rewrite Ptrofs.add_zero_l | rewrite Ptrofs.add_zero | rewrite Ptrofs.unsigned_zero | rewrite cl_ptrofs_mul_of_ints by (change Int.max_signed with 2147483647; lia) | rewrite cl_ptrofs_add_repr | rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia) ].
Ltac cl_ptrofs_simp_in H := repeat first [ rewrite Ptrofs.add_zero_l in H | rewrite Ptrofs.add_zero in H | rewrite Ptrofs.unsigned_zero in H | rewrite cl_ptrofs_mul_of_ints in H by (change Int.max_signed with 2147483647; lia) | rewrite cl_ptrofs_add_repr in H | rewrite Ptrofs.unsigned_repr in H by (change Ptrofs.max_unsigned with 4294967295; lia) ].
Lemma cl_eval_field_lval_ok : forall ge e le m a sid fty fld fofs loc ofs bf,
  typeof a = Tstruct sid noattr -> cl_fo_ok ge sid fld fofs -> eval_lvalue ge e le m (Efield a fld fty) loc ofs bf ->
  exists o0, eval_expr ge e le m a (Vptr loc o0) /\ ofs = Ptrofs.add o0 (Ptrofs.repr fofs) /\ bf = Full.
Proof. intros ge e le m a sid fty fld fofs loc ofs bf Hty (co & Hco & Hsu & Hf) Hlv; exact (cl_eval_field_struct_lval_inv ge e le m a sid fty fld co fofs loc ofs bf Hty Hco Hsu Hf Hlv). Qed.
Lemma cl_eval_field_val_ok : forall ge e le m a sid fty fld fofs ch v,
  typeof a = Tstruct sid noattr -> cl_fo_ok ge sid fld fofs -> access_mode fty = By_value ch -> eval_expr ge e le m (Efield a fld fty) v ->
  exists loc o0, eval_expr ge e le m a (Vptr loc o0) /\ Mem.load ch m loc (Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr fofs))) = Some v.
Proof.
  intros ge e le m a sid fty fld fofs ch v Hty Hfo Ham He; inv He.
  destruct (cl_eval_field_lval_ok _ _ _ _ _ _ _ _ _ _ _ _ Hty Hfo H) as (o0 & Ha & -> & ->); cbn [typeof] in H0; inv H0; rewrite Ham in H1; try discriminate; inv H1; eauto.
Qed.
Lemma cl_eval_field_ref_ok : forall ge e le m a sid fty fld fofs ty_el n v,
  typeof a = Tstruct sid noattr -> cl_fo_ok ge sid fld fofs -> fty = tarray ty_el n -> eval_expr ge e le m (Efield a fld fty) v ->
  exists loc o0, eval_expr ge e le m a (Vptr loc o0) /\ v = Vptr loc (Ptrofs.add o0 (Ptrofs.repr fofs)).
Proof.
  intros ge e le m a sid fty fld fofs ty_el n v Hty Hfo -> He; inv He.
  destruct (cl_eval_field_lval_ok _ _ _ _ _ _ _ _ _ _ _ _ Hty Hfo H) as (o0 & Ha & -> & ->); inv H0; cbn [typeof access_mode tarray] in H1; try discriminate; eauto.
Qed.
Lemma cl_eval_field_struct_val : forall ge e le m a sid sid2 fld fofs v,
  typeof a = Tstruct sid noattr -> cl_fo_ok ge sid fld fofs -> eval_expr ge e le m (Efield a fld (Tstruct sid2 noattr)) v ->
  exists loc o0, eval_expr ge e le m a (Vptr loc o0) /\ v = Vptr loc (Ptrofs.add o0 (Ptrofs.repr fofs)).
Proof.
  intros ge e le m a sid sid2 fld fofs v Hty Hfo He; inv He.
  destruct (cl_eval_field_lval_ok _ _ _ _ _ _ _ _ _ _ _ _ Hty Hfo H) as (o0 & Ha & -> & ->); inv H0; cbn [typeof access_mode] in H1; try discriminate; eauto.
Qed.
Lemma cl_eval_cast_inv : forall ge e le m a ty v, eval_expr ge e le m (Ecast a ty) v -> exists v0, eval_expr ge e le m a v0 /\ Cop.sem_cast v0 (typeof a) ty m = Some v.
Proof. intros; inv H; [eauto | inv H0]. Qed.
Lemma cl_eval_unop_inv : forall ge e le m op a ty v, eval_expr ge e le m (Eunop op a ty) v -> exists v0, eval_expr ge e le m a v0 /\ Cop.sem_unary_operation op v0 (typeof a) m = Some v.
Proof. intros; inv H; [eauto | inv H0]. Qed.
Lemma cl_deref_by_val : forall ty m b o v ch, access_mode ty = By_value ch -> deref_loc ty m b o Full v -> Mem.load ch m b (Ptrofs.unsigned o) = Some v.
Proof. intros ty m b o v ch Ham Hd; inv Hd; rewrite Ham in H; try discriminate; inv H; exact H0. Qed.
Lemma cl_deref_struct : forall sid m b o v, deref_loc (Tstruct sid noattr) m b o Full v -> v = Vptr b o.
Proof. intros sid m b o v Hd; inv Hd; cbn [access_mode] in H; try discriminate; reflexivity. Qed.
Lemma cl_deref_array : forall ty n m b o v, deref_loc (tarray ty n) m b o Full v -> v = Vptr b o.
Proof. intros ty n m b o v Hd; inv Hd; cbn [access_mode tarray] in H; try discriminate; reflexivity. Qed.
Lemma cl_assign_unch_rng : forall ge ty m b o v m_out ch, access_mode ty = By_value ch -> assign_loc ge ty m b o Full v m_out ->
  Mem.store ch m b (Ptrofs.unsigned o) v = Some m_out /\ Mem.unchanged_on (fun b0 x => b0 <> b \/ x < Ptrofs.unsigned o \/ Ptrofs.unsigned o + size_chunk ch <= x) m m_out.
Proof. intros ge ty m b o v m_out ch Ham Has; inv Has; rewrite Ham in H; try discriminate; inv H; cbn [Mem.storev] in H0; split; [exact H0 | exact (cl_store_unch_rng _ m b (Ptrofs.unsigned o) v m_out H0)]. Qed.
(* 3. Memory Framing Helper *)
Ltac cl_frame_load Hload :=
  first [ exact Hload
        | match goal with Hu : Mem.unchanged_on _ _ _ |- _ => eapply cl_load_unch; [exact Hu | intros; repeat split; first [lia | congruence | assumption] | exact Hload] end
        | match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ Hs) by (cbn [size_chunk]; first [left; congruence | right; lia]); exact Hload end
        | match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => exact (cl_load_store_eq _ _ _ _ _ _ Hs) end ].
(* 4. VST-Style Recursive Forward Stepper *)
Lemma cl_call_normal : forall ge e le m optid a al t le_out m_out out, exec_stmt function_entry2 ge e le m (Scall optid a al) t le_out m_out out -> out = Out_normal.
Proof. intros; inv H; reflexivity. Qed.
Lemma cl_call_none_le : forall ge e le m a al t le_out m_out out, exec_stmt function_entry2 ge e le m (Scall None a al) t le_out m_out out -> le_out = le.
Proof. intros; inv H; reflexivity. Qed.
Lemma cl_seq_assoc_inv : forall ge e le m sa sb sc t le_out m_out out,
  exec_stmt function_entry2 ge e le m (Ssequence (Ssequence sa sb) sc) t le_out m_out out ->
  exec_stmt function_entry2 ge e le m (Ssequence sa (Ssequence sb sc)) t le_out m_out out.
Proof.
  intros ge e le m sa sb sc t le_out m_out out H; inv H.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence sa sb) _ _ _ Out_normal |- _ => inv H1 end; try congruence; rewrite Eapp_assoc; eapply exec_Sseq_1; [eassumption | eapply exec_Sseq_1; eassumption].
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence sa sb) _ _ _ _ |- _ => inv H1 end; [eapply exec_Sseq_1; [eassumption | eapply exec_Sseq_2; eassumption] | eapply exec_Sseq_2; eassumption].
Qed.
Lemma cl_seq_skip_inv : forall ge e le m st2 t le_out m_out out,
  exec_stmt function_entry2 ge e le m (Ssequence Sskip st2) t le_out m_out out -> exec_stmt function_entry2 ge e le m st2 t le_out m_out out.
Proof. intros; inv H; match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end; [assumption | congruence]. Qed.
Lemma cl_seq_call_inv : forall ge e le m optid a al st2 t le_out m_out out,
  exec_stmt function_entry2 ge e le m (Ssequence (Scall optid a al) st2) t le_out m_out out ->
  exists t1 t2 l1 m1, t = Eapp t1 t2 /\ exec_stmt function_entry2 ge e le m (Scall optid a al) t1 l1 m1 Out_normal /\ exec_stmt function_entry2 ge e l1 m1 st2 t2 le_out m_out out.
Proof. intros; exact (cl_seq_normal_inv _ _ _ _ _ _ _ _ _ _ (cl_call_normal _ _ _ _ _ _ _) H). Qed.
Lemma cl_seq_if_norm_inv : forall ge e le m a st1 st2 st3 t le_out m_out out,
  (forall t0 l0 m0 o0, exec_stmt function_entry2 ge e le m st1 t0 l0 m0 o0 -> o0 = Out_normal) ->
  (forall t0 l0 m0 o0, exec_stmt function_entry2 ge e le m st2 t0 l0 m0 o0 -> o0 = Out_normal) ->
  exec_stmt function_entry2 ge e le m (Ssequence (Sifthenelse a st1 st2) st3) t le_out m_out out ->
  exists t1 t2 l1 m1, t = Eapp t1 t2 /\ exec_stmt function_entry2 ge e le m (Sifthenelse a st1 st2) t1 l1 m1 Out_normal /\ exec_stmt function_entry2 ge e l1 m1 st3 t2 le_out m_out out.
Proof.
  intros ge e le m a st1 st2 st3 t le_out m_out out H1 H2 H; eapply cl_seq_normal_inv; [| exact H].
  intros t0 l0 m0 o0 Hi; inv Hi; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => first [exact (H1 _ _ _ _ Hs) | exact (H2 _ _ _ _ Hs)] end.
Qed.
Ltac cl_stmt_norm :=
  intros ? ? ? ? Hs;
  repeat match goal with
    | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end;
  try (reflexivity || congruence).
Ltac cl_eval_field Hlo H :=
  first
    [ match type of H with eval_expr _ _ _ _ (Efield ?a _ ?ft) _ =>
        let ta := eval cbn [typeof] in (typeof a) in let tft := eval hnf in ft in
        match ta with Tstruct ?s_id noattr => match tft with
          | Tarray _ _ _ => eapply cl_eval_field_ref_ok with (sid := s_id) in H; [| reflexivity | cl_fo_solve Hlo s_id | reflexivity]
          | Tstruct _ noattr => eapply cl_eval_field_struct_val with (sid := s_id) in H; [| reflexivity | cl_fo_solve Hlo s_id]
          | _ => eapply cl_eval_field_val_ok with (sid := s_id) in H; [| reflexivity | cl_fo_solve Hlo s_id | reflexivity] end end end
    | match type of H with eval_lvalue _ _ _ _ (Efield ?a _ _) _ _ _ =>
        let ta := eval cbn [typeof] in (typeof a) in
        match ta with Tstruct ?s_id noattr => eapply cl_eval_field_lval_ok with (sid := s_id) in H; [| reflexivity | cl_fo_solve Hlo s_id] end end ].
Ltac cl_eval_pure :=
  repeat first
    [ match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in H; cl_ptree_in H; try inv H end
    | match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; try subst end
    | match goal with H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => apply cl_eval_const_single_inv in H; try subst end
    | match goal with H : eval_expr _ _ _ _ (Econst_float _ _) _ |- _ => apply cl_eval_const_float_inv in H; try subst end
    | match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => apply cl_eval_cast_inv in H; destruct H as (? & ? & ?) end
    | match goal with H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => apply cl_eval_unop_inv in H; destruct H as (? & ? & ?) end
    | match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply cl_eval_binop_inv in H; destruct H as (? & ? & ? & ? & ?) end
    | match goal with H : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H end
    | match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end
    | progress cl_ptrofs_simp ].
Ltac cl_eval_pure_fo Hlo :=
  repeat first
    [ progress cl_eval_pure
    | match goal with H : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => cl_eval_field Hlo H; first [destruct H as (? & ? & ? & ?) | destruct H as (? & ? & ?)] end
    | match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => cl_eval_field Hlo H; first [destruct H as (? & ? & ? & ?) | destruct H as (? & ? & ?)] end
    | match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end
    | match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end end
    | match goal with H : deref_loc ?ty _ _ _ Full _ |- _ =>
        let t := eval cbn [typeof] in ty in match t with
        | Tstruct _ noattr => change ty with t in H; apply cl_deref_struct in H; try (inv H)
        | Tarray _ _ _ => change ty with t in H; apply cl_deref_array in H; try (inv H)
        | _ => eapply cl_deref_by_val in H; [| reflexivity] end end
    | match goal with H : assign_loc _ _ _ _ _ Full _ _ |- _ => eapply cl_assign_unch_rng in H; [destruct H as [? ?] | reflexivity] end
    | match goal with H : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
        cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int tarray tptr sizeof Archi.ptr64] in H; inv H end
    | match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        progress (cbn [typeof Cop.sem_cast Cop.classify_cast tarray tptr Archi.ptr64] in H); try match type of H with Some _ = Some _ => inv H end end
    | match goal with H : _ ! _ = Some _ |- _ => progress (cl_ptree_in H); try match type of H with Some _ = Some _ => inv H end end ].
Ltac cl_resolve_call H Hsym Hfd :=
  inv H; cbn [set_opttemp] in *;
  match goal with Hf : eval_expr _ _ _ _ (Evar _ _) ?vf, Hff : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with He : _ ! _ = Some _ |- _ => cl_ptree_in He; discriminate He end |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (cbn [typeof access_mode] in *; discriminate) end;
    match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hs; inv Hs end;
    rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd in Hff; inv Hff end;
  try match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end; cl_eval_pure.
Ltac cl_peel_seq H :=
  first [ apply cl_seq_assoc_inv in H | apply cl_seq_skip_inv in H
        | apply cl_seq_set_inv in H; let v := fresh "v" in let t2 := fresh "t2" in destruct H as (v & t2 & ? & ? & ?); try rewrite E0_left in *; try subst
        | apply cl_seq_assign_inv in H; let t2 := fresh "t2" in let m1 := fresh "m1" in destruct H as (t2 & m1 & ? & ? & ?); try rewrite E0_left in *; try subst
        | apply cl_seq_call_inv in H; let t1 := fresh "t1" in let t2 := fresh "t2" in let l1 := fresh "l1" in let m1 := fresh "m1" in destruct H as (t1 & t2 & l1 & m1 & ? & ? & ?)
        | eapply cl_seq_if_norm_inv in H; [let t1 := fresh "t1" in let t2 := fresh "t2" in let l1 := fresh "l1" in let m1 := fresh "m1" in destruct H as (t1 & t2 & l1 & m1 & ? & ? & ?) | cl_stmt_norm | cl_stmt_norm] ].
Ltac cl_step1 :=
  match goal with
  | H : exec_stmt function_entry2 _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip H
  | H : exec_stmt function_entry2 _ _ _ _ Sbreak _ _ _ _ |- _ => inv_sbreak H
  | H : exec_stmt function_entry2 _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => cl_peel_seq H
  | H : exec_stmt function_entry2 _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv_sset H
  | H : exec_stmt function_entry2 _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv_sassign H
  | H : exec_stmt function_entry2 _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv_sreturn H
  end.
Ltac cl_forward := repeat (cl_step1; try cl_eval_pure).
Ltac cl_forward_fo Hlo := repeat (cl_step1; try cl_eval_pure_fo Hlo).
Ltac cl_forward_branch Hlo :=
  repeat first [ progress (cl_forward_fo Hlo)
               | match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end
               | match goal with H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv_sifthenelse H; try (match goal with Hb : Cop.bool_val ?v _ _ = Some _ |- _ =>
                     cbn [typeof Cop.bool_val Cop.classify_bool] in Hb; try (rewrite Int.eq_true in Hb; inv Hb);
                     try (rewrite Int.eq_false in Hb by (discriminate || (vm_compute; congruence)); inv Hb) end) end ].
(* 5. Smoke Tests on Real SM64 `mario_step.v` Functions *)
Theorem cl_forward_smoke_stop_and_set_height :
  forall lp m bm b_o t_all m_end v_end b_sfv b_vc b_vs (fd_sfv fd_vc fd_vs : fundef),
    linkorder MS.prog lp -> let ge := globalenv lp in
    Genv.find_symbol ge MS._mario_set_forward_vel = Some b_sfv -> Genv.find_funct_ptr ge b_sfv = Some fd_sfv ->
    Genv.find_symbol ge MS._vec3f_copy = Some b_vc -> Genv.find_funct_ptr ge b_vc = Some fd_vc ->
    Genv.find_symbol ge MS._vec3s_set = Some b_vs -> Genv.find_funct_ptr ge b_vs = Some fd_vs ->
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    eval_funcall function_entry2 ge m (Internal MS.f_stop_and_set_height_to_floor) [Vptr bm Ptrofs.zero] t_all m_end v_end ->
    exists t1 m1 v1 t2 m2 v2 t3 v3 fh_v fh_c fa1_v fa1_c m_v m_p,
      t_all = Eapp t1 (Eapp t2 t3) /\
      eval_funcall function_entry2 ge m fd_sfv [Vptr bm Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 0))] t1 m1 v1 /\
      Mem.store Mfloat32 m1 bm 76 (Vsingle (Float32.of_bits (Int.repr 0))) = Some m_v /\
      Mem.load Mfloat32 m_v bm 112 = Some fh_v /\
      Cop.sem_cast fh_v tfloat tfloat m_v = Some fh_c /\ Mem.store Mfloat32 m_v bm 64 fh_c = Some m_p /\
      eval_funcall function_entry2 ge m_p fd_vc [Vptr b_o (Ptrofs.repr 32); Vptr bm (Ptrofs.repr 60)] t2 m2 v2 /\
      Mem.load Mint16signed m2 bm 46 = Some fa1_v /\ Cop.sem_cast fa1_v tshort tshort m2 = Some fa1_c /\
      eval_funcall function_entry2 ge m2 fd_vs [Vptr b_o (Ptrofs.repr 26); Vint Int.zero; fa1_c; Vint Int.zero] t3 m_end v3.
Proof.
  intros lp m bm b_o t_all m_end v_end b_sfv b_vc b_vs fd_sfv fd_vc fd_vs Hlo ge Hss Hfs Hsc Hfc Hsv Hfv Hmo Hex.
  inv_fn_no_vars Hex MS.f_stop_and_set_height_to_floor; cl_forward_fo Hlo.
  repeat match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
    first [ cl_resolve_call H Hss Hfs | cl_resolve_call H Hsc Hfc | cl_resolve_call H Hsv Hfv ] end.
  cl_eval_pure_fo Hlo; repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    progress (cbn [typeof Cop.sem_cast Cop.classify_cast tfloat tshort tint tarray tptr Archi.ptr64] in H); try match type of H with Some _ = Some _ => inv H end end;
  repeat match goal with H : _ |- _ => progress (cl_ptrofs_simp_in H) end; cbn [Z.mul Z.add Pos.mul] in *; repeat rewrite E0_left in *.
  replace (Int.sign_ext 16 (Int.repr 0)) with Int.zero in * by (vm_compute; reflexivity).
  match goal with H1 : Mem.load Mptr _ _ 136 = Some (Vptr ?x ?y), H2 : Mem.load Mptr _ _ 136 = Some (Vptr b_o Ptrofs.zero) |- _ =>
    rewrite H2 in H1; inv H1 end; repeat match goal with H : Vptr _ _ = Vptr _ _ |- _ => inv H end;
  repeat match goal with H : _ |- _ => progress (cl_ptrofs_simp_in H) end.
  repeat match goal with |- exists _, _ => eexists end; repeat match goal with |- _ /\ _ => split end;
    match goal with |- _ = Eapp _ _ => reflexivity | |- _ => eassumption end. Qed.
Theorem cl_forward_smoke_push_off_steep :
  forall lp m bm act arg t_all m_end v_end b_sma (fd_sma : fundef),
    linkorder MS.prog lp -> let ge := globalenv lp in
    Genv.find_symbol ge MS._set_mario_action = Some b_sma -> Genv.find_funct_ptr ge b_sma = Some fd_sma ->
    eval_funcall function_entry2 ge m (Internal MS.f_mario_push_off_steep_floor) [Vptr bm Ptrofs.zero; Vint act; Vint arg] t_all m_end v_end ->
    exists fv m_fv m_fa fa_v v_ret,
      (fv = Float32.of_bits (Int.repr 1098907648) \/ fv = Float32.neg (Float32.of_bits (Int.repr 1098907648))) /\
      Mem.store Mfloat32 m bm 84 (Vsingle fv) = Some m_fv /\ Mem.store Mint16signed m_fv bm 46 fa_v = Some m_fa /\
      eval_funcall function_entry2 ge m_fa fd_sma [Vptr bm Ptrofs.zero; Vint act; Vint arg] t_all m_end v_ret.
Proof.
  intros lp m bm act arg t_all m_end v_end b_sma fd_sma Hlo ge Hsma Hfsma Hex.
  inv_fn_no_vars Hex MS.f_mario_push_off_steep_floor.
  repeat first [ progress (cl_forward_branch Hlo)
               | match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => cl_resolve_call H Hsma Hfsma end ].
  all: cl_eval_pure_fo Hlo; repeat match goal with H : _ |- _ => progress (cl_ptrofs_simp_in H) end; cbn [Z.mul Z.add Pos.mul] in *;
    repeat first [rewrite E0_left in * | rewrite E0_right in *];
    repeat match goal with H : Cop.sem_unary_operation Oneg (Vsingle _) _ _ = Some _ |- _ => cbn [typeof Cop.sem_unary_operation Cop.sem_neg] in H; inv H end;
    repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ => progress (cbn [typeof Cop.sem_cast Cop.classify_cast tfloat tshort tint tuint tarray tptr Archi.ptr64] in H); try match type of H with Some _ = Some _ => inv H end end; eauto 12. Qed.
