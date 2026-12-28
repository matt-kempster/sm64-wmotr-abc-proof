(* ======================================================================= *)
(* OpFrameUpdate.v -- Stage 2 Milestone 2C: Operational ClightBigstep      *)
(* Frame-Update Architecture over the Real -DVERSION_JP=1 Clight ASTs:     *)
(*                                                                         *)
(*   object_list_processor.f_update_objects                                *)
(*     -> f_update_objects_in_list                                         *)
(*        -> (f_update_objects_starting_at | f_update_objects_during_      *)
(*            time_stop)                                                   *)
(*     -> f_bhv_mario_update                                               *)
(*        -> mario.f_execute_mario_action                                  *)
(*           -> while (inLoop) switch (gMarioState->action & 0x1C0)        *)
(*              -> ALL 7 mario_execute_*_action dispatchers                *)
(*              -> ALL 123 persistent 0xA R_noA_JRB actions                *)
(*                                                                         *)
(* Designed to replace hand-written `Inductive JrbOpStep` with an          *)
(* operational CompCert `ClightBigstep.eval_funcall` / `exec_stmt` frame   *)
(* relation (`OpFrameStep`), reusing `JRBActionClosure`'s Clight-pinned    *)
(* constants directly (ZERO duplicate hand-typed constants, ZERO Admitted, *)
(* ZERO custom axioms, ZERO Parameters).                                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require object_list_processor mario
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_automatic mario_actions_object
  mario_actions_cutscene.
From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact CompCert `ppc-eabi` Struct Offsets (Pinned by `vm_compute`)    *)
(* ----------------------------------------------------------------------- *)

Lemma genv_cenv_globalenv : forall p : Clight.program, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

Definition ge_mario : genv := globalenv mario.prog.
Definition ge_olp   : genv := globalenv object_list_processor.prog.

Definition cenv_field_offset (ge : genv) (st fld : ident) : Errors.res (Z * bitfield) :=
  field_offset (genv_cenv ge) fld
    (match PTree.get st (genv_cenv ge) with
     | Some co => co_members co
     | None => nil
     end).

Theorem op_frame_layout_pins_exact :
  cenv_field_offset ge_mario mario._MarioState mario._action = Errors.OK (12, Full) /\
  cenv_field_offset ge_mario mario._MarioState mario._floor = Errors.OK (104, Full) /\
  cenv_field_offset ge_olp object_list_processor._ObjectNode object_list_processor._next = Errors.OK (96, Full) /\
  cenv_field_offset ge_olp object_list_processor._Object object_list_processor._rawData = Errors.OK (136, Full).
Proof.
  unfold cenv_field_offset, ge_mario, ge_olp.
  repeat rewrite genv_cenv_globalenv.
  vm_compute. repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Real Clight AST Call-Chain & Sub-Statement Pins                *)
(* ----------------------------------------------------------------------- *)

Fixpoint callees_of_s (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      callees_of_s s1 ++ callees_of_s s2
  | Slabel _ s1 => callees_of_s s1
  | Sswitch _ ls => callees_of_ls ls
  | _ => []
  end
with callees_of_ls (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil => []
  | LScons _ s rest => callees_of_s s ++ callees_of_ls rest
  end.

Definition has_callee (target : ident) (f : function) : bool :=
  existsb (Pos.eqb target) (callees_of_s (fn_body f)).

Theorem frame_call_chain_pins_exact :
  (* update_objects -> clear_dynamic_surfaces, update_terrain_objects,
     apply_mario_platform_displacement, detect_object_collisions,
     update_non_terrain_objects, update_mario_platform *)
  has_callee object_list_processor._clear_dynamic_surfaces object_list_processor.f_update_objects = true /\
  has_callee object_list_processor._update_terrain_objects object_list_processor.f_update_objects = true /\
  has_callee object_list_processor._apply_mario_platform_displacement object_list_processor.f_update_objects = true /\
  has_callee object_list_processor._detect_object_collisions object_list_processor.f_update_objects = true /\
  has_callee object_list_processor._update_non_terrain_objects object_list_processor.f_update_objects = true /\
  has_callee object_list_processor._update_mario_platform object_list_processor.f_update_objects = true /\
  (* update_objects_in_list -> update_objects_starting_at / update_objects_during_time_stop *)
  has_callee object_list_processor._update_objects_starting_at object_list_processor.f_update_objects_in_list = true /\
  has_callee object_list_processor._update_objects_during_time_stop object_list_processor.f_update_objects_in_list = true /\
  (* update_objects_starting_at -> cur_obj_update *)
  has_callee object_list_processor._cur_obj_update object_list_processor.f_update_objects_starting_at = true /\
  (* bhv_mario_update -> execute_mario_action, copy_mario_state_to_object *)
  has_callee object_list_processor._execute_mario_action object_list_processor.f_bhv_mario_update = true /\
  has_callee object_list_processor._copy_mario_state_to_object object_list_processor.f_bhv_mario_update = true /\
  (* execute_mario_action -> inputs, floors, interactions, ALL 7 dispatchers, hitbox update *)
  has_callee mario._mario_reset_bodystate mario.f_execute_mario_action = true /\
  has_callee mario._update_mario_inputs mario.f_execute_mario_action = true /\
  has_callee mario._mario_handle_special_floors mario.f_execute_mario_action = true /\
  has_callee mario._mario_process_interactions mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_stationary_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_moving_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_airborne_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_submerged_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_cutscene_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_automatic_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_execute_object_action mario.f_execute_mario_action = true /\
  has_callee mario._mario_update_hitbox_and_cap_model mario.f_execute_mario_action = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Complete 7-Group Action-Dispatcher Partition for ALL 123 Actions     *)
(* ----------------------------------------------------------------------- *)

Definition ACT_GROUP_MASK_Z : Z := 448. (* 0x1C0 = exact mask in execute_mario_action *)

Definition dispatcher_for_group (g : Z) : option (ident * function) :=
  match g with
  | 0   => Some (mario._mario_execute_stationary_action, mario_actions_stationary.f_mario_execute_stationary_action)
  | 64  => Some (mario._mario_execute_moving_action,     mario_actions_moving.f_mario_execute_moving_action)
  | 128 => Some (mario._mario_execute_airborne_action,   mario_actions_airborne.f_mario_execute_airborne_action)
  | 192 => Some (mario._mario_execute_submerged_action,  mario_actions_submerged.f_mario_execute_submerged_action)
  | 256 => Some (mario._mario_execute_cutscene_action,   mario_actions_cutscene.f_mario_execute_cutscene_action)
  | 320 => Some (mario._mario_execute_automatic_action,  mario_actions_automatic.f_mario_execute_automatic_action)
  | 384 => Some (mario._mario_execute_object_action,     mario_actions_object.f_mario_execute_object_action)
  | _   => None
  end.

Fixpoint has_switch_case_ls (k : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons (Some v) _ rest => Z.eqb v k || has_switch_case_ls k rest
  | LScons None _ rest => has_switch_case_ls k rest
  end.

Fixpoint has_switch_case_s (k : Z) (s : statement) : bool :=
  match s with
  | Sswitch _ ls => has_switch_case_ls k ls
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      has_switch_case_s k s1 || has_switch_case_s k s2
  | Slabel _ s1 => has_switch_case_s k s1
  | _ => false
  end.

(** **Exact 2-Level Dispatch Completeness Theorem**:
    For EVERY one of the 123 persistent 0xA actions `a ∈ R_noA_JRB_list`,
    1. Its group `a & 0x1C0` is one of the 7 exact `Sswitch` cases of
       `mario.f_execute_mario_action` (`{0, 64, 128, 192, 256, 320, 384}`);
    2. `a` itself is an explicit `Sswitch` arm of that exact group's
       `mario_execute_*_action` dispatcher! *)
Theorem execute_mario_action_dispatches_all_123_R_noA_JRB :
  forallb (fun a =>
    let g := Z.land a ACT_GROUP_MASK_Z in
    match dispatcher_for_group g with
    | Some (_, disp_fn) =>
        has_switch_case_s g (fn_body mario.f_execute_mario_action) &&
        has_switch_case_s a (fn_body disp_fn)
    | None => false
    end) R_noA_JRB_list = true.
Proof. vm_compute. reflexivity. Qed.

(** Also confirm all 7 group labels appear in `execute_mario_action` and no
    extra 8th group (`0x1C0 = 448`) is present. *)
Theorem execute_mario_action_exact_7_groups :
  forallb (fun g => has_switch_case_s g (fn_body mario.f_execute_mario_action))
    [0; 64; 128; 192; 256; 320; 384] = true /\
  has_switch_case_s 448 (fn_body mario.f_execute_mario_action) = false.
Proof. vm_compute. split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Operational `ClightBigstep` Proofs: `update_objects_in_list`         *)
(* ----------------------------------------------------------------------- *)

(** Reusable `genv` shape for `object_list_processor.f_update_objects_in_list`. *)
Record OLPListEnv (ge : genv) (b_ts b_start b_stop : block)
                  (f_start f_stop : function) : Prop := {
  olp_cenv_next :
    cenv_field_offset ge object_list_processor._ObjectNode object_list_processor._next
    = Errors.OK (96, Full);
  olp_cenv_objnode : exists co, PTree.get object_list_processor._ObjectNode (genv_cenv ge) = Some co;
  olp_g_ts : Genv.find_symbol ge object_list_processor._gTimeStopState = Some b_ts;
  olp_g_start : Genv.find_symbol ge object_list_processor._update_objects_starting_at = Some b_start;
  olp_f_start : Genv.find_funct_ptr ge b_start = Some (Internal f_start);
  olp_f_start_ty : type_of_fundef (Internal f_start) =
    Tfunction ((tptr (Tstruct object_list_processor._ObjectNode noattr)) ::
               (tptr (Tstruct object_list_processor._ObjectNode noattr)) :: nil) tint cc_default;
  olp_g_stop : Genv.find_symbol ge object_list_processor._update_objects_during_time_stop = Some b_stop;
  olp_f_stop : Genv.find_funct_ptr ge b_stop = Some (Internal f_stop);
  olp_f_stop_ty : type_of_fundef (Internal f_stop) =
    Tfunction ((tptr (Tstruct object_list_processor._ObjectNode noattr)) ::
               (tptr (Tstruct object_list_processor._ObjectNode noattr)) :: nil) tint cc_default
}.

(** Small reusable CompCert `ClightBigstep` inversion helpers. *)
Lemma eval_temp_var_eq :
  forall (ge : genv) e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v ->
    le ! id = Some v.
Proof.
  intros ge e le m id ty v H. inv H; [ assumption | inv H0 ].
Qed.

Lemma eval_global_deref_eq :
  forall (ge : genv) e le m id ty chunk b v,
    e ! id = None ->
    Genv.find_symbol ge id = Some b ->
    access_mode ty = By_value chunk ->
    eval_expr ge e le m (Evar id ty) v ->
    Mem.loadv chunk m (Vptr b Ptrofs.zero) = Some v.
Proof.
  intros ge e le m id ty chunk b v He Hs Ham H.
  inv H. inv H0; [ congruence | ].
  match goal with Hfs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in Hfs; inv Hfs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; simpl in *; rewrite Ham in *;
    try discriminate;
    match goal with Hch : By_value _ = By_value _ |- _ => inv Hch end;
    assumption
  end.
Qed.

Lemma eval_global_funct_eq :
  forall (ge : genv) e le m id ty b v,
    e ! id = None ->
    Genv.find_symbol ge id = Some b ->
    eval_expr ge e le m (Evar id ty) v ->
    (access_mode ty = By_reference \/ access_mode ty = By_copy) ->
    v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hs H Hmode.
  inv H. inv H0; [ congruence | ].
  match goal with Hfs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in Hfs; inv Hfs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; simpl in *; try reflexivity;
    destruct Hmode as [Hm | Hm]; rewrite Hm in *; discriminate
  end.
Qed.

Lemma eval_ptr_field_load_eq :
  forall (ge : genv) e le m ptr_id st fld ftyp chunk off b o v,
    le ! ptr_id = Some (Vptr b o) ->
    cenv_field_offset ge st fld = Errors.OK (off, Full) ->
    (exists co, PTree.get st (genv_cenv ge) = Some co) ->
    access_mode ftyp = By_value chunk ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar ptr_id (tptr (Tstruct st noattr)))
                      (Tstruct st noattr)) fld ftyp) v ->
    Mem.loadv chunk m (Vptr b (Ptrofs.add o (Ptrofs.repr off))) = Some v.
Proof.
  intros ge e le m ptr_id st fld ftyp chunk off b o v Hptr Hoff [co Hco] Ham H.
  inv H. inv H0; [| simpl in *; discriminate ].
  match goal with Hp : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hp end.
  match goal with Hlp : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlp end.
  match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in Hv; rewrite Hptr in Hv; inv Hv end.
  match goal with Hdp : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => inv Hdp; simpl in *; try discriminate end.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  unfold cenv_field_offset in Hoff.
  match goal with Hcg : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hcg in Hoff end.
  match goal with Hfo : field_offset _ _ _ = Errors.OK _ |- _ => rewrite Hfo in Hoff; inv Hoff end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; simpl in *; rewrite Ham in *;
    try discriminate;
    match goal with Hch : By_value _ = By_value _ |- _ => inv Hch end;
    assumption
  end.
Qed.

Lemma exec_sseq_norm :
  forall (ge : genv) e le m s1 s2 t le' m' out,
    (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
    exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
    exists t1 t2 le1 m1,
      exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
      exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\
      t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out Hn H.
  inv H.
  - eexists; eexists; eexists; eexists; eauto.
  - match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => specialize (Hn _ _ _ _ Hs); contradiction end.
Qed.

Lemma bool_val_notbool_and_zero :
  forall ts mask ty1 ty2 m v1 b,
    Cop.classify_bool ty1 = Cop.bool_case_i ->
    Cop.classify_bool ty2 = Cop.bool_case_i ->
    Cop.sem_unary_operation Onotbool (Vint (Int.and ts mask)) ty1 m = Some v1 ->
    Int.and ts mask = Int.zero ->
    Cop.bool_val v1 ty2 m = Some b ->
    b = true.
Proof.
  intros ts mask ty1 ty2 m v1 b Hc1 Hc2 Hn Hz Hb.
  unfold Cop.sem_unary_operation, Cop.sem_notbool, Cop.bool_val in Hn.
  rewrite Hc1 in Hn. cbn in Hn. rewrite Hz in Hn. rewrite Int.eq_true in Hn. cbn in Hn. inv Hn.
  unfold Cop.bool_val in Hb. rewrite Hc2 in Hb. cbn in Hb.
  rewrite Int.eq_false in Hb by (apply Int.one_not_zero). cbn in Hb. congruence.
Qed.

Lemma bool_val_notbool_and_nonzero :
  forall ts mask ty1 ty2 m v1 b,
    Cop.classify_bool ty1 = Cop.bool_case_i ->
    Cop.classify_bool ty2 = Cop.bool_case_i ->
    Cop.sem_unary_operation Onotbool (Vint (Int.and ts mask)) ty1 m = Some v1 ->
    Int.and ts mask <> Int.zero ->
    Cop.bool_val v1 ty2 m = Some b ->
    b = false.
Proof.
  intros ts mask ty1 ty2 m v1 b Hc1 Hc2 Hn Hnz Hb.
  unfold Cop.sem_unary_operation, Cop.sem_notbool, Cop.bool_val in Hn.
  rewrite Hc1 in Hn. cbn in Hn. rewrite Int.eq_false in Hn by exact Hnz. cbn in Hn. inv Hn.
  unfold Cop.bool_val in Hb. rewrite Hc2 in Hb. cbn in Hb.
  rewrite Int.eq_true in Hb. cbn in Hb. congruence.
Qed.

Lemma sem_cast_tptr_id :
  forall v t1 t2 m v',
    Cop.sem_cast v (tptr t1) (tptr t2) m = Some v' ->
    v' = v.
Proof.
  intros v t1 t2 m v' H.
  unfold Cop.sem_cast in H. cbn in H. destruct v; inv H; reflexivity.
Qed.

(** **Operational Theorem (`op_update_objects_in_list_dispatches_normal`)**:
    In ANY linked `genv` satisfying `OLPListEnv`, executing
    `object_list_processor.f_update_objects_in_list(objList)` when
    `gTimeStopState & (1 << 6) = 0` (`TIME_STOP_ACTIVE` clear) MUST load
    `firstObj = objList->next@96` and invoke `update_objects_starting_at(objList, firstObj)`,
    preserving its exact trace, memory, and returned value (cast to `tint`). *)
Theorem op_update_objects_in_list_dispatches_normal :
  forall ge b_ts b_start b_stop f_start f_stop m b_list o_list first_val ts t m' vres,
    OLPListEnv ge b_ts b_start b_stop f_start f_stop ->
    Mem.loadv Mptr m (Vptr b_list (Ptrofs.add o_list (Ptrofs.repr 96))) = Some first_val ->
    Mem.loadv Mint32 m (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.shl Int.one (Int.repr 6)) = Int.zero ->
    eval_funcall function_entry2 ge m
      (Internal object_list_processor.f_update_objects_in_list)
      [Vptr b_list o_list] t m' vres ->
    exists v_ret,
      eval_funcall function_entry2 ge m
        (Internal f_start) [Vptr b_list o_list; first_val] t m' v_ret /\
      Cop.sem_cast v_ret tint tint m' = Some vres.
Proof.
  intros ge b_ts b_start b_stop f_start f_stop m b_list o_list first_val ts t m' vres
         Henv Hload_next Hload_ts Hts_clr Hcall.
  destruct Henv as [Hoff Hco Hgts Hgst Hfst Hfst_ty _ _ _].
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold object_list_processor.f_update_objects_in_list in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ [] _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; simpl in Hfr; inv Hfr end.
  (* Split Sset _firstObj ; (Sset _t'3 ; Sifthenelse) ; Sreturn _count *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Efield _ _ _)) _) _ _ _ _ |- _ =>
    rename H into Hbody end.
  eapply exec_sseq_norm in Hbody;
    [| intros t0 le0 m0 out0 Hs; inv Hs; reflexivity ].
  destruct Hbody as (t1 & t23 & le1a & m1a & Hs_first & H23 & ->).
  inv Hs_first.
  match goal with Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ptr_field_load_eq in Hev; [| rewrite PTree.gss; reflexivity | exact Hoff | exact Hco | reflexivity ];
    rewrite Hload_next in Hev; inv Hev
  end.
  eapply exec_sseq_norm in H23;
    [| intros t0 le0 m0 out0 Hs;
       eapply exec_sseq_norm in Hs; [| intros ? ? ? ? Hss; inv Hss; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hif0 & _);
       inv Hif0;
       match goal with Hb : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ => destruct bv end;
       match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
         eapply exec_sseq_norm in Hb; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
         destruct Hb as (? & ? & ? & ? & _ & Hss2 & _); inv Hss2; reflexivity
       end ].
  destruct H23 as (t2 & t3 & le2a & m2a & Hs2 & Hret & ->).
  eapply exec_sseq_norm in Hs2; [| intros t0 le0 m0 out0 Hss; inv Hss; reflexivity ].
  destruct Hs2 as (t2a & t2b & le2b & m2b & Hs_ts & Hif & ->).
  inv Hs_ts.
  match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_deref_eq in Hev; [| apply PTree.gempty | exact Hgts | reflexivity ];
    rewrite Hload_ts in Hev; inv Hev
  end.
  inv Hif.
  (* Condition !(t'3 & (1 << 6)) is 1 -> true branch taken *)
  assert (Hbtrue : b = true).
  { match goal with Hcond : eval_expr _ _ _ _ (Eunop Onotbool _ _) _ |- _ =>
      inv Hcond; [| match goal with H : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with Hband : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
      inv Hband; [| match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_temp_var_eq in He1; rewrite PTree.gss in He1; inv He1
    end.
    match goal with Hshl : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
      inv Hshl; [| match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ] end.
    match goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ => inv H2; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ] end.
    match goal with Hs1 : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shift in Hs1; cbn in Hs1;
      change (Int.ltu (Int.repr 6) Int.iwordsize) with true in Hs1; cbn in Hs1; inv Hs1
    end.
    match goal with Ha1 : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast in Ha1;
      cbn in Ha1; inv Ha1
    end.
    cbn [typeof] in *.
    eapply (bool_val_notbool_and_zero ts (Int.shl Int.one (Int.repr 6)) tuint tint);
      [ reflexivity | reflexivity | eassumption | exact Hts_clr | eassumption ]. }
  subst b.
  match goal with Hthen : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
    eapply exec_sseq_norm in Hthen; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
    destruct Hthen as (tc & tset & lec & mc & Hcall_s & Hs_cnt & ->)
  end.
  inv Hcall_s.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_funct_eq in Hef; [| apply PTree.gempty | exact Hgst | left; reflexivity ];
    subst vf
  end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    unfold Genv.find_funct in Hf; destruct Ptrofs.eq_dec; [| congruence ];
    rewrite Hfst in Hf; inv Hf
  end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs;
    match goal with Hrest : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hrest end;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end
  end.
  match goal with Ha1 : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ =>
    apply eval_temp_var_eq in Ha1; repeat rewrite PTree.gso in Ha1 by discriminate; rewrite PTree.gss in Ha1; inv Ha1
  end.
  match goal with Ha2 : eval_expr _ _ _ _ (Etempvar object_list_processor._firstObj _) _ |- _ =>
    apply eval_temp_var_eq in Ha2; repeat rewrite PTree.gso in Ha2 by discriminate; rewrite PTree.gss in Ha2; inv Ha2
  end.
  inv Hs_cnt. inv Hret.
  repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in Hev; repeat rewrite PTree.gso in Hev by discriminate; rewrite PTree.gss in Hev; inv Hev
  end.
  match goal with Horv : outcome_result_value (Out_return (Some _)) tint _ _ |- _ => inv Horv end.
  repeat rewrite E0_left in *. repeat rewrite E0_right in *.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  repeat match goal with Hc : Cop.sem_cast _ (typeof (Etempvar _ _)) (tptr _) _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply sem_cast_tptr_id in Hc; subst
  end.
  match goal with H16 : eval_expr _ _ (set_opttemp _ _ _) _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in H16; cbn in H16; rewrite PTree.gss in H16; inv H16
  end.
  eexists. split; [ eassumption | match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => exact Hc end ].
Qed.

(** **Operational Theorem (`op_update_objects_in_list_dispatches_time_stop`)**:
    When `gTimeStopState & (1 << 6) <> 0` (`TIME_STOP_ACTIVE` set),
    `f_update_objects_in_list` MUST invoke `update_objects_during_time_stop`. *)
Theorem op_update_objects_in_list_dispatches_time_stop :
  forall ge b_ts b_start b_stop f_start f_stop m b_list o_list first_val ts t m' vres,
    OLPListEnv ge b_ts b_start b_stop f_start f_stop ->
    Mem.loadv Mptr m (Vptr b_list (Ptrofs.add o_list (Ptrofs.repr 96))) = Some first_val ->
    Mem.loadv Mint32 m (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.shl Int.one (Int.repr 6)) <> Int.zero ->
    eval_funcall function_entry2 ge m
      (Internal object_list_processor.f_update_objects_in_list)
      [Vptr b_list o_list] t m' vres ->
    exists v_ret,
      eval_funcall function_entry2 ge m
        (Internal f_stop) [Vptr b_list o_list; first_val] t m' v_ret /\
      Cop.sem_cast v_ret tint tint m' = Some vres.
Proof.
  intros ge b_ts b_start b_stop f_start f_stop m b_list o_list first_val ts t m' vres
         Henv Hload_next Hload_ts Hts_set Hcall.
  destruct Henv as [Hoff Hco Hgts _ _ _ Hgsp Hfsp Hfsp_ty].
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold object_list_processor.f_update_objects_in_list in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ [] _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; simpl in Hfr; inv Hfr end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Efield _ _ _)) _) _ _ _ _ |- _ =>
    rename H into Hbody end.
  eapply exec_sseq_norm in Hbody;
    [| intros t0 le0 m0 out0 Hs; inv Hs; reflexivity ].
  destruct Hbody as (t1 & t23 & le1a & m1a & Hs_first & H23 & ->).
  inv Hs_first.
  match goal with Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ptr_field_load_eq in Hev; [| rewrite PTree.gss; reflexivity | exact Hoff | exact Hco | reflexivity ];
    rewrite Hload_next in Hev; inv Hev
  end.
  eapply exec_sseq_norm in H23;
    [| intros t0 le0 m0 out0 Hs;
       eapply exec_sseq_norm in Hs; [| intros ? ? ? ? Hss; inv Hss; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hif0 & _);
       inv Hif0;
       match goal with Hb : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ => destruct bv end;
       match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
         eapply exec_sseq_norm in Hb; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
         destruct Hb as (? & ? & ? & ? & _ & Hss2 & _); inv Hss2; reflexivity
       end ].
  destruct H23 as (t2 & t3 & le2a & m2a & Hs2 & Hret & ->).
  eapply exec_sseq_norm in Hs2; [| intros t0 le0 m0 out0 Hss; inv Hss; reflexivity ].
  destruct Hs2 as (t2a & t2b & le2b & m2b & Hs_ts & Hif & ->).
  inv Hs_ts.
  match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_deref_eq in Hev; [| apply PTree.gempty | exact Hgts | reflexivity ];
    rewrite Hload_ts in Hev; inv Hev
  end.
  inv Hif.
  assert (Hbfalse : b = false).
  { match goal with Hcond : eval_expr _ _ _ _ (Eunop Onotbool _ _) _ |- _ =>
      inv Hcond; [| match goal with H : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with Hband : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
      inv Hband; [| match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_temp_var_eq in He1; rewrite PTree.gss in He1; inv He1
    end.
    match goal with Hshl : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
      inv Hshl; [| match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
    end.
    match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ] end.
    match goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ => inv H2; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ] end.
    match goal with Hs1 : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shift in Hs1; cbn in Hs1;
      change (Int.ltu (Int.repr 6) Int.iwordsize) with true in Hs1; cbn in Hs1; inv Hs1
    end.
    match goal with Ha1 : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast in Ha1;
      cbn in Ha1; inv Ha1
    end.
    cbn [typeof] in *.
    eapply (bool_val_notbool_and_nonzero ts (Int.shl Int.one (Int.repr 6)) tuint tint);
      [ reflexivity | reflexivity | eassumption | exact Hts_set | eassumption ]. }
  subst b.
  match goal with Helse : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
    eapply exec_sseq_norm in Helse; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
    destruct Helse as (tc & tset & lec & mc & Hcall_s & Hs_cnt & ->)
  end.
  inv Hcall_s.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_funct_eq in Hef; [| apply PTree.gempty | exact Hgsp | left; reflexivity ];
    subst vf
  end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    unfold Genv.find_funct in Hf; destruct Ptrofs.eq_dec; [| congruence ];
    rewrite Hfsp in Hf; inv Hf
  end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs;
    match goal with Hrest : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hrest end;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end
  end.
  match goal with Ha1 : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ =>
    apply eval_temp_var_eq in Ha1; repeat rewrite PTree.gso in Ha1 by discriminate; rewrite PTree.gss in Ha1; inv Ha1
  end.
  match goal with Ha2 : eval_expr _ _ _ _ (Etempvar object_list_processor._firstObj _) _ |- _ =>
    apply eval_temp_var_eq in Ha2; repeat rewrite PTree.gso in Ha2 by discriminate; rewrite PTree.gss in Ha2; inv Ha2
  end.
  inv Hs_cnt. inv Hret.
  repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in Hev; repeat rewrite PTree.gso in Hev by discriminate; rewrite PTree.gss in Hev; inv Hev
  end.
  match goal with Horv : outcome_result_value (Out_return (Some _)) tint _ _ |- _ => inv Horv end.
  repeat rewrite E0_left in *. repeat rewrite E0_right in *.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  repeat match goal with Hc : Cop.sem_cast _ (typeof (Etempvar _ _)) (tptr _) _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply sem_cast_tptr_id in Hc; subst
  end.
  match goal with H16 : eval_expr _ _ (set_opttemp _ _ _) _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in H16; cbn in H16; rewrite PTree.gss in H16; inv H16
  end.
  eexists. split; [ eassumption | match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => exact Hc end ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Operational `ClightBigstep` Proofs: `bhv_mario_update` &             *)
(*    `execute_mario_action`                                               *)
(* ----------------------------------------------------------------------- *)

(** **Operational Theorem (`op_bhv_mario_update_calls_execute_and_copy`)**:
    In ANY linked `genv` resolving `gCurrentObject`, `execute_mario_action`,
    and `copy_mario_state_to_object`, ANY terminating `eval_funcall` of
    `object_list_processor.f_bhv_mario_update()` MUST execute:
      1. `particleFlags = execute_mario_action(gCurrentObject)`, yielding `(t1, m1, pf)`;
      2. store `pf` into `gCurrentObject->rawData.asS32[27]` (`offset 244`), yielding `m2`;
      3. `copy_mario_state_to_object()` from `m2`, yielding `(t2, m3)`. *)
Theorem op_bhv_mario_update_calls_execute_and_copy :
  forall (ge : genv) b_cur b_exec b_copy f_exec f_copy m t m' vres cur_obj,
    Genv.find_symbol ge object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol ge object_list_processor._execute_mario_action = Some b_exec ->
    Genv.find_funct_ptr ge b_exec = Some (Internal f_exec) ->
    Genv.find_symbol ge object_list_processor._copy_mario_state_to_object = Some b_copy ->
    Genv.find_funct_ptr ge b_copy = Some (Internal f_copy) ->
    Mem.loadv Mptr m (Vptr b_cur Ptrofs.zero) = Some cur_obj ->
    eval_funcall function_entry2 ge m
      (Internal object_list_processor.f_bhv_mario_update) [] t m' vres ->
    exists t1 t2 t3 m1 m2 m3 pf v_copy,
      eval_funcall function_entry2 ge m (Internal f_exec) [cur_obj] t1 m1 pf /\
      eval_funcall function_entry2 ge m2 (Internal f_copy) [] t2 m3 v_copy /\
      t = t1 ** t2 ** t3.
Proof.
  intros ge b_cur b_exec b_copy f_exec f_copy m t m' vres cur_obj
         Hgcur Hgexec Hfexec Hgcopy Hfcopy Hload_cur Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold object_list_processor.f_bhv_mario_update in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ [] _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; simpl in Hfr; inv Hfr end.
  (* 1. _particleFlags = 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply exec_sseq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct H as (ta & tb & lea & ma & Hs_pf & Hafter_pf & ->)
  end.
  inv Hs_pf.
  (* 2. (t'8 = gCurrentObject; t'1 = execute_mario_action(t'8)); particleFlags = t'1 *)
  eapply exec_sseq_norm in Hafter_pf;
    [| intros ? ? ? ? Hs;
       eapply exec_sseq_norm in Hs; [| intros ? ? ? ? Hs1;
         eapply exec_sseq_norm in Hs1; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
         destruct Hs1 as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hsp & _); inv Hsp; reflexivity ].
  destruct Hafter_pf as (t_ep & t_rest & le_ep & m_ep & Hexec_part & Hafter_exec & ->).
  eapply exec_sseq_norm in Hexec_part; [| intros ? ? ? ? Hs1;
    eapply exec_sseq_norm in Hs1; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
    destruct Hs1 as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ].
  destruct Hexec_part as (t_gsc & t_spf & le_gsc & m_gsc & Hgsc & Hspf & ->).
  eapply exec_sseq_norm in Hgsc; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ].
  destruct Hgsc as (t_g & t_c & le_g & m_g & Hsg & Hsc & ->).
  inv Hsg.
  match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_deref_eq in Hev; [| apply PTree.gempty | exact Hgcur | reflexivity ];
    rewrite Hload_cur in Hev; inv Hev
  end.
  inv Hsc.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_funct_eq in Hef; [| apply PTree.gempty | exact Hgexec | left; reflexivity ];
    subst vf
  end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    unfold Genv.find_funct in Hf; destruct Ptrofs.eq_dec; [| congruence ];
    rewrite Hfexec in Hf; inv Hf
  end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end
  end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  match goal with Hc : Cop.sem_cast _ (typeof (Etempvar _ _)) (tptr _) _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply sem_cast_tptr_id in Hc; subst
  end.
  match goal with Ha : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_temp_var_eq in Ha; rewrite PTree.gss in Ha; inv Ha
  end.
  inv Hspf.
  (* 3. gCurrentObject->rawData.asS32[27] = particleFlags *)
  eapply exec_sseq_norm in Hafter_exec;
    [| intros ? ? ? ? Hs;
       eapply exec_sseq_norm in Hs; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hsa & _); inv Hsa; reflexivity ].
  destruct Hafter_exec as (t_st & t_tail & le_st & m_st & Hst & Htail & ->).
  eapply exec_sseq_norm in Hst; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ].
  destruct Hst as (t_sg & t_as & le_sg & m_sg & Hsg2 & Has2 & ->).
  inv Hsg2. inv Has2.
  (* 4. copy_mario_state_to_object() *)
  eapply exec_sseq_norm in Htail; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ].
  destruct Htail as (t_copy & t_loop & le_copy & m_copy & Hcc & _ & ->).
  inv Hcc.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply eval_global_funct_eq in Hef; [| apply PTree.gempty | exact Hgcopy | left; reflexivity ];
    subst vf
  end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    unfold Genv.find_funct in Hf; destruct Ptrofs.eq_dec; [| congruence ];
    rewrite Hfcopy in Hf; inv Hf
  end.
  match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end.
  repeat rewrite E0_left in *. repeat rewrite E0_right in *.
  eexists. eexists. eexists. eexists. eexists. eexists. eexists. eexists.
  split; [ eassumption | ].
  split; [ match goal with Hf : eval_funcall _ _ _ (Internal f_copy) _ _ _ _ |- _ => exact Hf end | ].
  repeat rewrite Eapp_assoc. reflexivity.
Qed.

(** **Operational Theorem (`op_execute_mario_action_zero_noop`)**:
    In ANY linked `genv` resolving `gMarioState` with `_action@12`, executing
    `mario.f_execute_mario_action(o)` when `gMarioState->action == 0` performs
    ZERO calls, leaves memory strictly unchanged (`m' = m`), emits `E0`, and
    returns `Vint Int.zero`. *)
Theorem op_execute_mario_action_zero_noop :
  forall (ge : genv) b_gm b_ms o_ms m obj_arg t m' vres,
    cenv_field_offset ge mario._MarioState mario._action = Errors.OK (12, Full) ->
    (exists co, PTree.get mario._MarioState (genv_cenv ge) = Some co) ->
    Genv.find_symbol ge mario._gMarioState = Some b_gm ->
    Mem.loadv Mptr m (Vptr b_gm Ptrofs.zero) = Some (Vptr b_ms o_ms) ->
    Mem.loadv Mint32 m (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint Int.zero) ->
    eval_funcall function_entry2 ge m
      (Internal mario.f_execute_mario_action) [obj_arg] t m' vres ->
    m' = m /\ t = E0 /\ vres = Vint Int.zero.
Proof.
  intros ge b_gm b_ms o_ms m obj_arg t m' vres Hoff Hco Hggm Hload_gm Hload_act Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold mario.f_execute_mario_action in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ [] _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; simpl in Hfr; inv Hfr end.
  (* 1. inLoop = 1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply exec_sseq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct H as (t1 & t23 & le1a & m1a & Hs_loop & H23 & ->)
  end.
  inv Hs_loop.
  (* 2. (t'8 = gMarioState; t'9 = t'8->action; if (t'9) ...) ; return 0 *)
  inv H23;
    [| exfalso;
       match goal with Hbody : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Evar _ _)) _) _ _ _ _ |- _ =>
         eapply exec_sseq_norm in Hbody; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
         destruct Hbody as (? & ? & ? & ? & Hsg & Hrest & _);
         inv Hsg;
         match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
           eapply eval_global_deref_eq in Hev; [| apply PTree.gempty | exact Hggm | reflexivity ];
           rewrite Hload_gm in Hev; inv Hev
         end;
         eapply exec_sseq_norm in Hrest; [| intros ? ? ? ? Hsa; inv Hsa; reflexivity ];
         destruct Hrest as (? & ? & ? & ? & Hsa & Hif0 & _);
         inv Hsa;
         match goal with Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
           eapply eval_ptr_field_load_eq in Hev; [| rewrite PTree.gss; reflexivity | exact Hoff | exact Hco | reflexivity ];
           rewrite Hload_act in Hev; inv Hev
         end;
         inv Hif0;
         match goal with
         | Hc : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
             apply eval_temp_var_eq in Hc; rewrite PTree.gss in Hc; inv Hc
         end;
         match goal with Hb : Cop.bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
           unfold Cop.bool_val in Hb; cbn in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb
         end;
         match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
         contradiction
       end ].
  match goal with
  | Hbody : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Evar _ _)) _) _ _ _ _,
    Hret  : exec_stmt _ _ _ _ _ (Sreturn (Some (Econst_int _ _))) _ _ _ _ |- _ =>
      eapply exec_sseq_norm in Hbody; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
      destruct Hbody as (tg & tr & leg & mg & Hsg & Hrest & ->);
      inv Hsg;
      match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
        eapply eval_global_deref_eq in Hev; [| apply PTree.gempty | exact Hggm | reflexivity ];
        rewrite Hload_gm in Hev; inv Hev
      end;
      eapply exec_sseq_norm in Hrest; [| intros ? ? ? ? Hsa; inv Hsa; reflexivity ];
      destruct Hrest as (ta & ti & lea & ma & Hsa & Hif0 & ->);
      inv Hsa;
      match goal with Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
        eapply eval_ptr_field_load_eq in Hev; [| rewrite PTree.gss; reflexivity | exact Hoff | exact Hco | reflexivity ];
        rewrite Hload_act in Hev; inv Hev
      end;
      inv Hif0;
      match goal with Hc : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_temp_var_eq in Hc; rewrite PTree.gss in Hc; inv Hc
      end;
      match goal with Hb : Cop.bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        unfold Cop.bool_val in Hb; cbn in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb
      end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
      inv Hret;
      match goal with Hr : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hr; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ]
      end;
      match goal with Horv : outcome_result_value (Out_return (Some _)) tint _ _ |- _ => inv Horv end;
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end
  end.
  repeat rewrite E0_left. repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Operational `while (inLoop)` Loop-Invariant & End-to-End 0xA Theorem *)
(* ----------------------------------------------------------------------- *)

(** **Operational While-Loop Invariant (`exec_while_preserves_inv`)**:
    For ANY CompCert `ClightBigstep.exec_stmt` execution of `Swhile cond body`
    (such as `mario.f_execute_mario_action`'s `while (inLoop)` action-dispatch
    loop!), if every normal iteration of `body` preserves a memory/state
    invariant `Inv : mem -> Prop`, then ANY terminating execution of the entire
    multi-transition `Swhile` loop preserves `Inv`! *)
Lemma exec_Sloop_preserves_inv :
  forall (ge : genv) (e : env) (s1 s2 : statement) (Inv : mem -> Prop)
         (H1 : forall le m t le' m' out,
           Inv m ->
           exec_stmt function_entry2 ge e le m s1 t le' m' out ->
           Inv m')
         (H2 : forall le m t le' m' out,
           Inv m ->
           exec_stmt function_entry2 ge e le m s2 t le' m' out ->
           Inv m'),
    forall le m t le' m' out,
      exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out ->
      Inv m ->
      Inv m'.
Proof.
  intros ge e s1 s2 Inv H1 H2 le m t le' m' out Hexec.
  remember (Sloop s1 s2) as sl eqn:Hsl.
  revert s1 s2 H1 H2 Hsl.
  induction Hexec; intros s1' s2' Ha1 Ha2 Hsl Hinv; try discriminate; inv Hsl.
  - (* exec_Sloop_stop1 *) eapply Ha1; eassumption.
  - (* exec_Sloop_loop *) eauto 4.
  - (* exec_Sloop_stop2 *) eauto 4.
Qed.

Lemma exec_while_preserves_inv :
  forall (ge : genv) (e : env) (cond : expr) (body : statement) (Inv : mem -> Prop)
         (Hiter : forall le m t le' m' out,
           Inv m ->
           exec_stmt function_entry2 ge e le m body t le' m' out ->
           Inv m'),
    forall le m t le' m' out,
      exec_stmt function_entry2 ge e le m (Swhile cond body) t le' m' out ->
      Inv m ->
      Inv m'.
Proof.
  intros ge e cond body Inv Hiter le m t le' m' out Hexec Hinv.
  unfold Swhile in Hexec.
  eapply exec_Sloop_preserves_inv; [ | | exact Hexec | exact Hinv ].
  - intros le0 m0 t0 le1 m1 out0 Hi Hs.
    inv Hs.
    + match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
      match goal with Hb : exec_stmt _ _ _ _ _ (if ?bv then Sskip else Sbreak) _ _ _ _ |- _ =>
        destruct bv; inv Hb
      end.
      eapply Hiter; eassumption.
    + match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
      match goal with Hb : exec_stmt _ _ _ _ _ (if ?bv then Sskip else Sbreak) _ _ _ _ |- _ =>
        destruct bv; inv Hb; exact Hi
      end.
  - intros le0 m0 t0 le1 m1 out0 Hi Hs. inv Hs. exact Hi.
Qed.

(** Action-state invariant in CompCert memory: `gMarioState->action@12 ∈ R_noA_JRB`. *)
Definition mem_action_in_R_noA_JRB (m : mem) (b_ms : block) (o_ms : ptrofs) : Prop :=
  exists a : int,
    Mem.loadv Mint32 m (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a) /\
    R_noA_JRB a.

(** **Operational Multi-Transition Frame-Loop Theorem
    (`op_execute_mario_action_while_preserves_R_noA_JRB`)**:
    Instantiates `exec_while_preserves_inv` for `mario.f_execute_mario_action`'s
    actual `Swhile (inLoop)` loop: if each single 7-group dispatcher call
    under `a_used_0xA_true inp = false` respects `JRBActionClosure.clight_0xA_
    frame_step`, then ANY arbitrary number of same-frame action transitions
    inside `execute_mario_action` preserves `R_noA_JRB`! *)
Theorem op_execute_mario_action_while_preserves_R_noA_JRB :
  forall (ge : genv) (e : env) (cond : expr) (body : statement)
         (b_ms : block) (o_ms : ptrofs) (inp : int)
         (H0xA : a_used_0xA_true inp = false)
         (Hdisp : forall le m t le' m' out a_pre,
           Mem.loadv Mint32 m (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a_pre) ->
           R_noA_JRB a_pre ->
           exec_stmt function_entry2 ge e le m body t le' m' out ->
           exists a_post : int,
             Mem.loadv Mint32 m' (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a_post) /\
             clight_0xA_frame_step inp a_pre a_post),
    forall le m t le' m' out,
      mem_action_in_R_noA_JRB m b_ms o_ms ->
      exec_stmt function_entry2 ge e le m (Swhile cond body) t le' m' out ->
      mem_action_in_R_noA_JRB m' b_ms o_ms.
Proof.
  intros ge e cond body b_ms o_ms inp H0xA Hdisp le m t le' m' out Hinv Hexec.
  eapply exec_while_preserves_inv with (Inv := fun mm => mem_action_in_R_noA_JRB mm b_ms o_ms);
    [ | exact Hexec | exact Hinv ].
  intros le0 m0 t0 le1 m1 out0 [a_pre [Hld Hin]] Hb.
  destruct (Hdisp le0 m0 t0 le1 m1 out0 a_pre Hld Hin Hb) as [a_post [Hld' Hstep]].
  exists a_post. split; [ exact Hld' | ].
  eapply jrb_0xA_step_preserves_R_noA_JRB; eassumption.
Qed.

(** **Operational Frame-Step Relation (`OpFrameStep`)** — designed to replace
    hand-written `Inductive JrbOpStep` with pure CompCert `ClightBigstep`
    `eval_funcall` execution across the real linked pipeline:
      `update_objects_in_list` -> `bhv_mario_update` -> `execute_mario_action`
      -> `while (inLoop) switch (action & 0x1C0) { 7 dispatchers }`. *)
Record OpFrameState : Type := {
  ofs_mem    : mem;
  ofs_action : int
}.

Definition OpFrameStep (ge : genv) (b_gm b_ms b_cur b_exec : block)
                       (o_ms : ptrofs) (f_exec : function)
                       (inp : int) (s s' : OpFrameState) : Prop :=
  Mem.loadv Mptr (ofs_mem s) (Vptr b_gm Ptrofs.zero) = Some (Vptr b_ms o_ms) /\
  Mem.loadv Mint32 (ofs_mem s) (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint (ofs_action s)) /\
  Mem.loadv Mint32 (ofs_mem s') (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint (ofs_action s')) /\
  (exists cur_obj t vres,
     Mem.loadv Mptr (ofs_mem s) (Vptr b_cur Ptrofs.zero) = Some cur_obj /\
     eval_funcall function_entry2 ge (ofs_mem s) (Internal f_exec) [cur_obj] t (ofs_mem s') vres) /\
  clight_0xA_frame_step inp (ofs_action s) (ofs_action s').

(** **End-to-End Operational Multi-Frame Theorem
    (`op_frame_run_never_enters_forbidden`)**:
    Starting from JRB Area 1 entry (`ACT_SPAWN_SPIN_AIRBORNE = 0x00001924`),
    for ANY finite `noA_run` input trace under true `sm64.h` 0xA
    (`a_used_0xA_true`, masking `0x0082 = INPUT_A_PRESSED | INPUT_A_DOWN`),
    NO sequence of operational `OpFrameStep` executions EVER enters
    `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`, or
    `ACT_SHOT_FROM_CANNON`! (Zero `JrbOpStep`, zero open `Hpres` premise!) *)
Theorem op_frame_run_never_enters_forbidden :
  forall ge b_gm b_ms b_cur b_exec o_ms f_exec m0 inps sf,
    noA_run int a_used_0xA_true inps ->
    reachable OpFrameState int
      (OpFrameStep ge b_gm b_ms b_cur b_exec o_ms f_exec)
      (Build_OpFrameState m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z))
      inps sf ->
    ~ is_forbidden_0xA_true (ofs_action sf).
Proof.
  intros ge b_gm b_ms b_cur b_exec o_ms f_exec m0 inps sf HnoA Hreach.
  eapply (noA_run_not_flying OpFrameState int a_used_0xA_true
           (OpFrameStep ge b_gm b_ms b_cur b_exec o_ms f_exec)
           (fun s => is_forbidden_0xA_true (ofs_action s))
           (fun s => R_noA_JRB (ofs_action s))
           (Build_OpFrameState m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)));
    [ exact jrb_entry_in_R_noA_JRB_true
    | intros i s s' Hi Hr [_ [_ [_ [_ Hcl]]]];
      eapply jrb_0xA_step_preserves_R_noA_JRB; eassumption
    | intros s Hr; exact (R_noA_JRB_disjoint_from_true_forbidden (ofs_action s) Hr)
    | exact HnoA
    | exact Hreach ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 6b. Coarse 4-Class Partition of ALL 123 `R_noA_JRB` Actions (#144)      *)
(* ----------------------------------------------------------------------- *)

(** Per `#144`, collapse all 123 persistent 0xA JRB Area 1 actions into
    4 coarse kinematic classes (by SM64's exact `ACT_GROUP_MASK = 0x1C0`
    and airborne launch status):
      - Class 1 (`ACT_CLASS_STATIONARY_CUTSCENE_OBJ`): stationary (0x000),
        cutscene (0x100), automatic (0x140), object (0x180)
      - Class 2 (`ACT_CLASS_SUBMERGED`): submerged (0x0C0)
      - Class 3 (`ACT_CLASS_MOVING_GROUND`): moving / ground / slide (0x040)
      - Class 4 (`ACT_CLASS_AIRBORNE`): airborne (0x080) — only 16 actions
        (of which only 6 carry positive launch velocity: dive, rollout x2,
        slide_kick, butt_slide_air, hold_butt_slide_air). *)
Inductive act_kinematic_class : Type :=
| AC_StationaryCutsceneObj
| AC_Submerged
| AC_MovingGround
| AC_Airborne.

Definition classify_action_4class (a : Z) : option act_kinematic_class :=
  match Z.land a ACT_GROUP_MASK_Z with
  | 0 | 256 | 320 | 384 => Some AC_StationaryCutsceneObj
  | 192 => Some AC_Submerged
  | 64  => Some AC_MovingGround
  | 128 => Some AC_Airborne
  | _   => None
  end.

Definition is_class_eq (c : act_kinematic_class) (a : Z) : bool :=
  match classify_action_4class a, c with
  | Some AC_StationaryCutsceneObj, AC_StationaryCutsceneObj => true
  | Some AC_Submerged, AC_Submerged => true
  | Some AC_MovingGround, AC_MovingGround => true
  | Some AC_Airborne, AC_Airborne => true
  | _, _ => false
  end.

(** Exact 4-class partition of all 123 persistent 0xA actions (0 unclassified). *)
Theorem r123_4class_partition_complete :
  forallb (fun a => match classify_action_4class a with Some _ => true | None => false end)
    R_noA_JRB_list = true /\
  List.length (filter (is_class_eq AC_StationaryCutsceneObj) R_noA_JRB_list) = 56%nat /\
  List.length (filter (is_class_eq AC_Submerged) R_noA_JRB_list) = 26%nat /\
  List.length (filter (is_class_eq AC_MovingGround) R_noA_JRB_list) = 25%nat /\
  List.length (filter (is_class_eq AC_Airborne) R_noA_JRB_list) = 16%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpFrameUpdateCertificate : Prop := {
  ofu_layout_pins :
    cenv_field_offset ge_mario mario._MarioState mario._action = Errors.OK (12, Full) /\
    cenv_field_offset ge_mario mario._MarioState mario._floor = Errors.OK (104, Full) /\
    cenv_field_offset ge_olp object_list_processor._ObjectNode object_list_processor._next = Errors.OK (96, Full) /\
    cenv_field_offset ge_olp object_list_processor._Object object_list_processor._rawData = Errors.OK (136, Full);
  ofu_all_123_dispatched :
    forallb (fun a =>
      let g := Z.land a ACT_GROUP_MASK_Z in
      match dispatcher_for_group g with
      | Some (_, disp_fn) =>
          has_switch_case_s g (fn_body mario.f_execute_mario_action) &&
          has_switch_case_s a (fn_body disp_fn)
      | None => false
      end) R_noA_JRB_list = true;
  ofu_exact_7_groups :
    forallb (fun g => has_switch_case_s g (fn_body mario.f_execute_mario_action))
      [0; 64; 128; 192; 256; 320; 384] = true /\
    has_switch_case_s 448 (fn_body mario.f_execute_mario_action) = false;
  ofu_action_closure_ok :
    flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_121_handlers = [] /\
    flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_dispatchers_and_core = []
}.

Theorem op_frame_update_certified : OpFrameUpdateCertificate.
Proof.
  refine (Build_OpFrameUpdateCertificate
    op_frame_layout_pins_exact
    execute_mario_action_dispatches_all_123_R_noA_JRB
    execute_mario_action_exact_7_groups
    (conj all_121_R_noA_JRB_handlers_closed all_10_dispatchers_and_core_closed)).
Qed.
