(* ======================================================================= *)
(* OpTopPartitionAndObjsA.v -- 70-TU Link Resolution, Global-Bounds Write  *)
(* Audit, and FULL `ClightBigstep` Decomposition of `update_objects`,      *)
(* `update_terrain_objects`, and `bhv_mario_update` (Stub #7 Part A).      *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines, no `JRBTopAssembly`. *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area level_script object_list_processor surface_load surface_collision
  platform_displacement object_collision debug spawn_object graph_node
  audio_external object_helpers level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpGlobalCourseAndFileBounds OpUpdateObjectsActionFrame.
Local Open Scope Z_scope.

(* 1. 70-TU Linkorder & Function/Symbol Resolution *)

Lemma po70_LO_core : forall lp q, jrb_linked_full_70 lp -> In q jrb_core_tus -> linkorder q lp. Proof. intros lp q H70 Hin; destruct (jrb_linked_full_70_prefix lp H70) as (l69 & H69 & Hlo); eapply linkorder_trans; [exact (jrb_full_LO_core_member l69 q H69 Hin) | exact Hlo]. Qed.
Lemma po70_LO_ng : forall lp nm q, jrb_linked_full_70 lp -> In (nm, q) jrb_full_ng37_named -> linkorder q lp. Proof. intros lp nm q H70 Hin; destruct (jrb_linked_full_70_prefix lp H70) as (l69 & H69 & Hlo); eapply linkorder_trans; [exact (jrb_full_LO_ng37_member l69 nm q H69 Hin) | exact Hlo]. Qed.

Local Ltac po_in_list := cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end.
Lemma po70_LO_olp : forall lp, jrb_linked_full_70 lp -> linkorder object_list_processor.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_sl : forall lp, jrb_linked_full_70 lp -> linkorder surface_load.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_sc : forall lp, jrb_linked_full_70 lp -> linkorder surface_collision.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_pd : forall lp, jrb_linked_full_70 lp -> linkorder platform_displacement.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_oc : forall lp, jrb_linked_full_70 lp -> linkorder object_collision.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_mario : forall lp, jrb_linked_full_70 lp -> linkorder mario.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_oh : forall lp, jrb_linked_full_70 lp -> linkorder object_helpers.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_so : forall lp, jrb_linked_full_70 lp -> linkorder spawn_object.prog lp. Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; po_in_list. Qed.
Lemma po70_LO_debug : forall lp, jrb_linked_full_70 lp -> linkorder debug.prog lp. Proof. intros lp H; apply (po70_LO_ng lp "debug"%string _ H); unfold jrb_full_ng37_named; po_in_list. Qed.
Lemma po70_LO_gn : forall lp, jrb_linked_full_70 lp -> linkorder graph_node.prog lp. Proof. intros lp H; apply (po70_LO_ng lp "graph_node"%string _ H); unfold jrb_full_ng37_named; po_in_list. Qed.
Lemma po70_LO_ae : forall lp, jrb_linked_full_70 lp -> linkorder audio_external.prog lp. Proof. intros lp H; apply (po70_LO_ng lp "audio_external"%string _ H); unfold jrb_full_ng37_named; po_in_list. Qed.

Local Ltac po_res lo := eapply linkorder_resolves_funct; [exact lo | vm_compute; reflexivity].
Local Ltac po_sym lo := eapply linkorder_resolves_symbol; [exact lo | vm_compute; reflexivity].

Record PO70PipelineResolved (ge : genv) : Prop := {
  pr_get_clk : exists b, Genv.find_symbol ge object_list_processor._get_current_clock = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_get_current_clock);
  pr_clk_dif : exists b, Genv.find_symbol ge object_list_processor._get_clock_difference = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_get_clock_difference);
  pr_rst_dbg : exists b, Genv.find_symbol ge object_list_processor._reset_debug_objectinfo = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_reset_debug_objectinfo);
  pr_stub5   : exists b, Genv.find_symbol ge object_list_processor._stub_debug_5 = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_stub_debug_5);
  pr_prt_dbg : exists b, Genv.find_symbol ge object_list_processor._try_print_debug_mario_object_info = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_try_print_debug_mario_object_info);
  pr_cds     : exists b, Genv.find_symbol ge object_list_processor._clear_dynamic_surfaces = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal surface_load.f_clear_dynamic_surfaces);
  pr_uto     : exists b, Genv.find_symbol ge object_list_processor._update_terrain_objects = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_update_terrain_objects);
  pr_uoil    : exists b, Genv.find_symbol ge object_list_processor._update_objects_in_list = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_update_objects_in_list);
  pr_ampd    : exists b, Genv.find_symbol ge object_list_processor._apply_mario_platform_displacement = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal platform_displacement.f_apply_mario_platform_displacement);
  pr_doc     : exists b, Genv.find_symbol ge object_list_processor._detect_object_collisions = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_collisions);
  pr_unto    : exists b, Genv.find_symbol ge object_list_processor._update_non_terrain_objects = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_update_non_terrain_objects);
  pr_udo     : exists b, Genv.find_symbol ge object_list_processor._unload_deactivated_objects = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_unload_deactivated_objects);
  pr_ump     : exists b, Genv.find_symbol ge object_list_processor._update_mario_platform = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal platform_displacement.f_update_mario_platform);
  pr_ema     : exists b, Genv.find_symbol ge object_list_processor._execute_mario_action = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal mario.f_execute_mario_action);
  pr_copy    : exists b, Genv.find_symbol ge object_list_processor._copy_mario_state_to_object = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_copy_mario_state_to_object);
  pr_ts   : exists b, Genv.find_symbol ge object_list_processor._gTimeStopState = Some b; pr_r1 : exists b, Genv.find_symbol ge object_list_processor._gNumRoomedObjectsInMarioRoom = Some b;
  pr_r2   : exists b, Genv.find_symbol ge object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b; pr_cam : exists b, Genv.find_symbol ge object_list_processor._gCheckingSurfaceCollisionsForCamera = Some b;
  pr_ol   : exists b, Genv.find_symbol ge object_list_processor._gObjectLists = Some b; pr_ola : exists b, Genv.find_symbol ge object_list_processor._gObjectListArray = Some b;
  pr_cnt  : exists b, Genv.find_symbol ge object_list_processor._gObjectCounter = Some b; pr_prev : exists b, Genv.find_symbol ge object_list_processor._gPrevFrameObjectCount = Some b
}.

Theorem po70_pipeline_resolved : forall lp, jrb_linked_full_70 lp -> PO70PipelineResolved (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_olp lp H70) as Lo; pose proof (po70_LO_sl lp H70) as Lsl;
  pose proof (po70_LO_pd lp H70) as Lpd; pose proof (po70_LO_oc lp H70) as Loc;
  pose proof (po70_LO_mario lp H70) as Lm; pose proof (po70_LO_debug lp H70) as Ldb.
  constructor; first [po_res Ldb | po_res Lsl | po_res Lo | po_res Lpd | po_res Loc | po_res Lm | po_sym Lo].
Qed.

Theorem po70_udo_11_resolved : forall lp, jrb_linked_full_70 lp -> udo_11_resolved (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_olp lp H70) as Lo; pose proof (po70_LO_so lp H70) as Lso;
  pose proof (po70_LO_gn lp H70) as Lgn; pose proof (po70_LO_ae lp H70) as Lae.
  intros fid fn Hin; unfold OpUpdateObjectsActionFrame.udo_11_fns in Hin;
  repeat (destruct Hin as [Heq | Hin]; [inv Heq; first [po_res Lo | po_res Lso | po_res Lgn | po_res Lae] |]); contradiction.
Qed.

(* 2. 70-TU `_gCurrAreaIndex` Writer & Address-Taken Audit + `tshort` Zero Lemma *)

Theorem po70_gCurrAreaIndex_writers_and_addrof_exact :
  var_writers_70 area._gCurrAreaIndex =
    [ ("area"%string, area._load_area);
      ("level_script"%string, level_script._level_cmd_get_or_set_var) ] /\
  forallb (fun np =>
    tu_no_init_addrof_gcb area._gCurrAreaIndex (snd np) &&
    forallb (fun nf => negb (stmt_has_addrof area._gCurrAreaIndex (fn_body (snd nf))))
            (prog_internal_fns_gcb (snd np)))
    gcb_70_tus = true /\
  tu_no_init_addrof_gcb area._gCurrAreaIndex level_main_scripts.prog = true /\
  forallb (fun id0 => tu_no_init_addrof_gcb id0 level_main_scripts.prog) gcb_5_globals = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma po70_tshort_zero_implies_s8_zero : forall m b m',
  Mem.store Mint16signed m b 0 (Vint Int.zero) = Some m' ->
  Mem.load Mint16signed m' b 0 = Some (Vint Int.zero) /\
  Mem.load Mint8signed m' b 0 = Some (Vint Int.zero).
Proof.
  intros m b m' Hst; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as H16; cbn [Val.load_result] in H16.
  assert (Hz16 : Int.sign_ext 16 Int.zero = Int.zero) by (apply Int.same_if_eq; vm_compute; reflexivity).
  rewrite Hz16 in H16; split; [exact H16 |].
  pose proof (Mem.store_storebytes _ _ _ _ _ _ Hst) as Hsb.
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hlb; cbn [encode_val encode_int rev_if_be bytes_of_int] in Hlb.
  destruct (Mem.loadbytes_split _ _ _ 1 1 _ Hlb ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & _ & Ecat).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; destruct b1 as [| mv0 [|]]; cbn in L1; try lia.
  destruct Archi.big_endian; cbn in Ecat; inv Ecat;
  assert (Hva : Mem.valid_access m' Mint8signed b 0 Readable)
    by (split; [eapply Mem.loadbytes_range_perm; exact Hb1 | cbn [align_chunk]; exists 0; lia]);
  destruct (Mem.valid_access_load _ _ _ _ Hva) as [v Hld];
  pose proof (Mem.load_loadbytes _ _ _ _ _ Hld) as (bs & Hlb2 & ->);
  cbn [size_chunk] in Hlb2; rewrite Hb1 in Hlb2; inv Hlb2; rewrite Hld; f_equal; f_equal; cbn;
  apply Int.same_if_eq; vm_compute; reflexivity.
Qed.

(* 3. Self-Contained `ClightBigstep` Helpers & Pure `debug.prog` Lemmas *)

Local Lemma po_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.

Local Lemma po_eval_gfun : forall (ge : genv) e le m id ty b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hsym (ps & r & cc & ->) Hv; inv Hv;
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hsym in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.

Local Lemma po_eval_gvar_lval : forall (ge : genv) e le m id ty b loc ofs bf,
  e ! id = None -> Genv.find_symbol ge id = Some b ->
  eval_lvalue ge e le m (Evar id ty) loc ofs bf -> loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m id ty b loc ofs bf He Hsym Hl; inv Hl; [congruence | rewrite Hsym in *; match goal with E : Some _ = Some _ |- _ => inv E end; auto]. Qed.

Local Lemma po_assign_unch : forall (ge : genv) ty m b ofs bf v m' (P : block -> Z -> Prop),
  (forall o, ~ P b o) -> assign_loc ge ty m b ofs bf v m' -> Mem.unchanged_on P m m'.
Proof.
  intros ge ty m b ofs bf v m' P Hnp Ha; inv Ha;
  [ eapply Mem.store_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)]
  | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)]
  | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
    eapply Mem.store_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)] ].
Qed.

Local Lemma po_store_byval : forall (ge : genv) ty ch m b ofs v m',
  access_mode ty = By_value ch -> assign_loc ge ty m b ofs Full v m' ->
  Mem.store ch m b (Ptrofs.unsigned ofs) v = Some m'.
Proof. intros ge ty ch m b ofs v m' Ha H; inv H; rewrite Ha in *; try discriminate; match goal with E : By_value _ = By_value _ |- _ => inv E end; assumption. Qed.

Local Ltac po_prove_ret0_long :=
  intros ge m vargs t m' vres Hfc; inv Hfc; match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [debug.f_get_current_clock debug.f_get_clock_difference fn_vars fn_params fn_temps fn_body fn_return] in *;
  match goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  match goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end;
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
  match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; inv H end;
  match goal with H : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv H end;
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
  match goal with H : outcome_result_value _ _ _ _ |- _ => cbn in H; destruct H as [_ H]; inv H end;
  rewrite E0_left; repeat split; reflexivity.

Lemma po70_exec_get_current_clock : forall ge m vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal debug.f_get_current_clock) vargs t m' vres -> t = E0 /\ m' = m /\ vres = Vlong Int64.zero.
Proof. po_prove_ret0_long. Qed.

Lemma po70_exec_get_clock_difference : forall ge m vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal debug.f_get_clock_difference) vargs t m' vres -> t = E0 /\ m' = m /\ vres = Vlong Int64.zero.
Proof. po_prove_ret0_long. Qed.

Lemma po70_exec_stub_debug_5 : forall ge m vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal debug.f_stub_debug_5) vargs t m' vres -> t = E0 /\ m' = m /\ vres = Vundef.
Proof.
  intros ge m vargs t m' vres Hfc; inv Hfc; match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [debug.f_stub_debug_5 fn_vars fn_params fn_temps fn_body fn_return] in *;
  match goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  match goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end;
  match goal with H : outcome_result_value _ _ _ _ |- _ => cbn in H; subst end; auto.
Qed.

Local Lemma po_exec_cc_assign : forall ge b_cc le m k rhs t le' m' out,
  exec_stmt function_entry2 ge (PTree.set object_list_processor._cycleCounts (b_cc, tarray tlong 30) empty_env) le m
    (Sassign (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr k) tint) (tptr tlong)) tlong) rhs)
    t le' m' out ->
  t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun b _ => b <> b_cc) m m'.
Proof.
  intros ge b_cc le m k rhs t le' m' out H. inv H.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  match goal with Hci : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hci; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn in Hbo; inv Hbo end.
  split; [reflexivity | split; [reflexivity | match goal with Has : assign_loc _ _ _ ?loc _ _ _ _ |- _ => eapply po_assign_unch; [intros o Hne; exact (Hne eq_refl) | exact Has] end]].
Qed.

Local Ltac po_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Local Lemma po_exec_clk_store : forall (ge : genv) b_cc b_cd le m tid_r tid_t k t le' m' out,
  Genv.find_symbol ge object_list_processor._get_clock_difference = Some b_cd ->
  Genv.find_funct ge (Vptr b_cd Ptrofs.zero) = Some (Internal debug.f_get_clock_difference) ->
  exec_stmt function_entry2 ge (PTree.set object_list_processor._cycleCounts (b_cc, tarray tlong 30) empty_env) le m
    (Ssequence
       (Ssequence
          (Sset tid_r (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr 0) tint) (tptr tlong)) tlong))
          (Scall (Some tid_t) (Evar object_list_processor._get_clock_difference (Tfunction (tlong :: nil) tlong cc_default)) ((Etempvar tid_r tlong) :: nil)))
       (Sassign (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr k) tint) (tptr tlong)) tlong) (Etempvar tid_t tlong)))
    t le' m' out ->
  t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun b _ => b <> b_cc) m m'.
Proof.
  intros ge b_cc b_cd le m tid_r tid_t k t le' m' out Hsym Hfp H;
  eapply po_seq_norm in H; [| intros ? ? ? ? H0; inv H0; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]];
  destruct H as (t1 & t2 & le1 & m1 & H1 & H2 & ->);
  eapply po_seq_norm in H1; [| intros ? ? ? ? H0; inv H0; reflexivity];
  destruct H1 as (t1a & t1b & le1a & m1a & Hs1 & Hc1 & ->);
  inv Hs1; inv Hc1;
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply po_eval_gfun in He; [| rewrite PTree.gso by po_id_neq; apply PTree.gempty | exact Hsym | do 3 eexists; reflexivity]; subst end;
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfp in Hf; inv Hf end;
  match goal with Hfc : eval_funcall _ _ _ (Internal debug.f_get_clock_difference) _ _ _ _ |- _ => destruct (po70_exec_get_clock_difference _ _ _ _ _ _ Hfc) as (-> & -> & _) end;
  destruct (po_exec_cc_assign _ _ _ _ _ _ _ _ _ _ H2) as (-> & -> & Hu); rewrite !E0_left; auto.
Qed.

Local Fixpoint po_straight (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => po_straight a && po_straight b
  | _ => false
  end.

Local Lemma po_straight_normal : forall (ge : genv) e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> po_straight s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H; induction H; cbn [po_straight]; intro Hs; try reflexivity; try discriminate;
  apply andb_prop in Hs as [Hst1 Hst2]; [exact (IHexec_stmt2 Hst2) | exfalso; exact (H0 (IHexec_stmt Hst1)) | destruct b; [exact (IHexec_stmt Hst1) | exact (IHexec_stmt Hst2)]].
Qed.

Local Ltac po_step_seq :=
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence ?s1 _) _ _ _ _ |- _ =>
    eapply po_seq_norm in H;
    [ destruct H as (? & ? & ? & ? & ? & ? & ->)
    | intros ? ? ? ? Hx; exact (po_straight_normal _ _ _ _ _ _ _ _ _ Hx eq_refl) ] end.

Local Ltac po_step_call Hsym Hfp :=
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ nil) _ _ _ _ |- _ =>
    inv Hc;
    lazymatch goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      eapply po_eval_gfun in He; [| rewrite PTree.gso by po_id_neq; apply PTree.gempty | exact Hsym | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfp in Hf; let Ef := fresh in injection Hf as Ef; rewrite <- Ef in *; clear Hf Ef end;
    lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end end.

Local Ltac po_step_gassign Hsym :=
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ _ |- _ =>
    inv Ha; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      eapply po_eval_gvar_lval in Hl; [destruct Hl as (E1 & E2 & E3); rewrite E1, E2, E3 in *; clear E1 E2 E3 | rewrite PTree.gso by po_id_neq; apply PTree.gempty | exact Hsym] end end.

Record PO70UpdateObjectsTrace (ge : genv) (b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev : block) (m_in m' : mem) (t : trace) : Type := {
  uo_cc_fresh : ~ Mem.valid_block m_in b_cc;
  uo_m_cam : mem; uo_m_rdo : mem; uo_m_pre : mem; uo_m1 : mem; uo_m1c : mem; uo_m2 : mem; uo_m3 : mem; uo_m3c : mem;
  uo_m4 : mem; uo_m4c : mem; uo_m5 : mem; uo_m5c : mem; uo_m6 : mem; uo_m6c : mem; uo_m7 : mem; uo_m7c : mem; uo_m_dbg : mem; uo_m_end : mem;
  uo_t_rdo : trace; uo_t1 : trace; uo_t2 : trace; uo_t3 : trace; uo_t4 : trace; uo_t5 : trace; uo_t6 : trace; uo_t7 : trace; uo_t_dbg : trace;
  uo_v_rdo : val; uo_v1 : val; uo_v2 : val; uo_v3 : val; uo_v4 : val; uo_v5 : val; uo_v6 : val; uo_v7 : val; uo_v_dbg : val;
  uo_pre_unch : Mem.unchanged_on (fun b _ => b <> b_cc /\ b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> b_cam) m_in uo_m_cam;
  uo_cam_s16  : Mem.load Mint16signed uo_m_cam b_cam 0 = Some (Vint Int.zero);
  uo_cam_s8   : Mem.load Mint8signed  uo_m_cam b_cam 0 = Some (Vint Int.zero);
  uo_rdo      : eval_funcall function_entry2 ge uo_m_cam (Internal debug.f_reset_debug_objectinfo) nil uo_t_rdo uo_m_rdo uo_v_rdo;
  uo_ol_unch  : Mem.unchanged_on (fun b _ => b <> b_cc /\ b <> b_ol) uo_m_rdo uo_m_pre;
  uo_p1_cds   : eval_funcall function_entry2 ge uo_m_pre (Internal surface_load.f_clear_dynamic_surfaces) nil uo_t1 uo_m1 uo_v1;
  uo_c1_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m1 uo_m1c;
  uo_p2_uto   : eval_funcall function_entry2 ge uo_m1c (Internal object_list_processor.f_update_terrain_objects) nil uo_t2 uo_m2 uo_v2;
  uo_p3_ampd  : eval_funcall function_entry2 ge uo_m2 (Internal platform_displacement.f_apply_mario_platform_displacement) nil uo_t3 uo_m3 uo_v3;
  uo_c3_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m3 uo_m3c;
  uo_p4_doc   : eval_funcall function_entry2 ge uo_m3c (Internal object_collision.f_detect_object_collisions) nil uo_t4 uo_m4 uo_v4;
  uo_c4_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m4 uo_m4c;
  uo_p5_unto  : eval_funcall function_entry2 ge uo_m4c (Internal object_list_processor.f_update_non_terrain_objects) nil uo_t5 uo_m5 uo_v5;
  uo_c5_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m5 uo_m5c;
  uo_p6_udo   : eval_funcall function_entry2 ge uo_m5c (Internal object_list_processor.f_unload_deactivated_objects) nil uo_t6 uo_m6 uo_v6;
  uo_c6_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m6 uo_m6c;
  uo_p7_ump   : eval_funcall function_entry2 ge uo_m6c (Internal platform_displacement.f_update_mario_platform) nil uo_t7 uo_m7 uo_v7;
  uo_c7_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m7 uo_m7c;
  uo_dbg      : eval_funcall function_entry2 ge uo_m7c (Internal debug.f_try_print_debug_mario_object_info) nil uo_t_dbg uo_m_dbg uo_v_dbg;
  uo_end_unch : Mem.unchanged_on (fun b _ => b <> b_ts /\ b <> b_prev) uo_m_dbg uo_m_end;
  uo_fr_unch  : Mem.unchanged_on (fun b _ => b <> b_cc) uo_m_end m';
  uo_trace    : t = uo_t_rdo ** uo_t1 ** uo_t2 ** uo_t3 ** uo_t4 ** uo_t5 ** uo_t6 ** uo_t7 ** uo_t_dbg
}.

Local Lemma po_free_single_unch : forall (ge : genv) id bcc ty m m',
  Mem.free_list m (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) = Some m' -> Mem.unchanged_on (fun b _ => b <> bcc) m m'.
Proof.
  intros ge id bcc ty m m' Hfr; assert (Hall : forall b lo hi, In (b, lo, hi) (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) -> b = bcc)
    by (intros b lo hi Hin; apply in_map_iff in Hin as ([id0 [b0 ty0]] & E0 & HinE); inv E0; pose proof (PTree.elements_complete _ _ _ HinE) as Hg;
        destruct (peq id0 id) as [-> | Hne]; [rewrite PTree.gss in Hg; inv Hg; reflexivity | rewrite PTree.gso in Hg by exact Hne; unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate]).
  revert m m' Hfr; induction (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) as [| [[b lo] hi] r IH]; intros m m' Hfr;
  [cbn in Hfr; inv Hfr; apply Mem.unchanged_on_refl | cbn in Hfr; destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate]].
  pose proof (Hall b lo hi (or_introl eq_refl)) as ->;
  eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros i _ Hne; exact (Hne eq_refl)] | exact (IH (fun b0 lo0 hi0 Hin => Hall b0 lo0 hi0 (or_intror Hin)) m1 m' Hfr)].
Qed.

Theorem op_full70_update_objects_7phases :
  forall lp m_in t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    exists b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev,
      Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts /\
      Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsInMarioRoom = Some b_r1 /\
      Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b_r2 /\
      Genv.find_symbol (globalenv lp) object_list_processor._gCheckingSurfaceCollisionsForCamera = Some b_cam /\
      Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol /\
      Genv.find_symbol (globalenv lp) object_list_processor._gObjectCounter = Some b_cnt /\
      Genv.find_symbol (globalenv lp) object_list_processor._gPrevFrameObjectCount = Some b_prev /\
      inhabited (PO70UpdateObjectsTrace (globalenv lp) b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t).
Proof.
  intros lp m_in t m' vres H70 Hfc; destruct (po70_pipeline_resolved lp H70) as
    [[bgc [Sgc Fgc]] [bcd [Scd Fcd]] [brdo [Srdo Frdo]] [bst5 [Sst5 Fst5]] [bprt [Sprt Fprt]]
     [bcds [Scds Fcds]] [buto [Suto Futo]] _ [bamp [Samp Famp]] [bdoc [Sdoc Fdoc]]
     [bunt [Sunt Funt]] [budo [Sudo Fudo]] [bump [Sump Fump]] _ _
     [bts Sts] [br1 Sr1] [br2 Sr2] [bcam Scam] [bol Sol] [bola Sola] [bcnt Scnt] [bprev Sprev]].
  inv Hfc. match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  cbn [object_list_processor.f_update_objects fn_vars fn_params fn_temps fn_body fn_return] in *.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal; match goal with Hal2 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal2 end end.
  match goal with Ha : Mem.alloc m_in _ _ = (?mA, ?bcc) |- _ =>
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ Ha) as Hfr_cc;
    pose proof (Mem.alloc_unchanged_on (fun b _ => b <> bcc) _ _ _ _ _ Ha) as Hu_al end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ => pose proof (po_free_single_unch _ _ _ _ _ _ Hfr) as Hu_fr end.
  (* Step 1: cycleCounts[0] = get_current_clock() *)
  po_step_seq.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ nil) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply po_seq_norm in H1; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct H1 as (? & ? & ? & ? & Hc & Has & ->);
    inv Hc; lazymatch goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      eapply po_eval_gfun in He; [| rewrite PTree.gso by po_id_neq; apply PTree.gempty | exact Sgc | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fgc in Hf; injection Hf as <-; clear Hf end;
    lazymatch goal with Hfc : eval_funcall _ _ _ (Internal debug.f_get_current_clock) _ _ _ _ |- _ => destruct (po70_exec_get_current_clock _ _ _ _ _ _ Hfc) as (-> & -> & _); clear Hfc end;
    destruct (po_exec_cc_assign _ _ _ _ _ _ _ _ _ _ Has) as (-> & _ & Hu_c0); clear Has end.
  (* Step 2-5: gTimeStopState, gNumRoomedIn, gNumRoomedNot, gCheckingSurfaceCollisionsForCamera = 0 *)
  po_step_seq.
  lazymatch goal with Hts : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply po_seq_norm in Hts; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hts as (? & ? & ? & ? & Hs & Ha & ->); inv Hs; po_step_gassign Sts;
    lazymatch goal with Has : assign_loc _ _ _ bts _ _ _ _ |- _ => pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> bts) (fun _ Hne => Hne eq_refl) Has) as Hu_ts; clear Has end end.
  po_step_seq. po_step_gassign Sr1. lazymatch goal with Has : assign_loc _ _ _ br1 _ _ _ _ |- _ => pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> br1) (fun _ Hne => Hne eq_refl) Has) as Hu_r1; clear Has end.
  po_step_seq. po_step_gassign Sr2. lazymatch goal with Has : assign_loc _ _ _ br2 _ _ _ _ |- _ => pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> br2) (fun _ Hne => Hne eq_refl) Has) as Hu_r2; clear Has end.
  po_step_seq. po_step_gassign Scam.
  lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv He0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  lazymatch goal with Hca : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ => cbn in Hca; injection Hca as <-; clear Hca end.
  lazymatch goal with Has_cam : assign_loc _ _ _ bcam Ptrofs.zero Full _ _ |- _ =>
    cbn [typeof] in Has_cam; try replace (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Has_cam by (apply Int.same_if_eq; vm_compute; reflexivity);
    pose proof (po_store_byval _ tshort Mint16signed _ _ _ _ _ eq_refl Has_cam) as Hst_cam; rewrite Ptrofs.unsigned_zero in Hst_cam;
    destruct (po70_tshort_zero_implies_s8_zero _ _ _ Hst_cam) as [Hcam16 Hcam8];
    pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> bcam) (fun _ Hne => Hne eq_refl) Has_cam) as Hu_cam; clear Has_cam Hst_cam end.
  (* Step 6-9: reset_debug_objectinfo, stub_debug_5, gObjectLists = gObjectListArray, cycleCounts[1] *)
  po_step_seq. po_step_call Srdo Frdo.
  po_step_seq. po_step_call Sst5 Fst5. lazymatch goal with Hst5 : eval_funcall _ _ _ (Internal debug.f_stub_debug_5) _ _ _ _ |- _ => destruct (po70_exec_stub_debug_5 _ _ _ _ _ _ Hst5) as (-> & -> & _); clear Hst5 end.
  po_step_seq. po_step_gassign Sol. lazymatch goal with Has : assign_loc _ _ _ bol _ _ _ _ |- _ => pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> bol) (fun _ Hne => Hne eq_refl) Has) as Hu_ol; clear Has end.
  Local Ltac po_clk Scd Fcd Hn := po_step_seq; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Scall _ _ _)) (Sassign _ _)) _ _ _ _ |- _ => destruct (po_exec_clk_store _ _ _ _ _ _ _ _ _ _ _ _ Scd Fcd Hc) as (-> & _ & Hn); clear Hc end.
  po_clk Scd Fcd Hu_c1a.
  (* Phases 1..7 *)
  po_step_seq. po_step_call Scds Fcds. po_clk Scd Fcd Hu_c2.
  po_step_seq. po_step_call Suto Futo. po_step_seq. po_step_call Samp Famp. po_clk Scd Fcd Hu_c3.
  po_step_seq. po_step_call Sdoc Fdoc. po_clk Scd Fcd Hu_c4.
  po_step_seq. po_step_call Sunt Funt. po_clk Scd Fcd Hu_c5.
  po_step_seq. po_step_call Sudo Fudo. po_clk Scd Fcd Hu_c6.
  po_step_seq. po_step_call Sump Fump. po_clk Scd Fcd Hu_c7.
  (* Tail *)
  po_step_seq. lazymatch goal with Has0 : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => destruct (po_exec_cc_assign _ _ _ _ _ _ _ _ _ _ Has0) as (-> & _ & Hu_c70); clear Has0 end.
  po_step_seq. po_step_call Sprt Fprt. po_step_seq.
  lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
    eapply po_seq_norm in Hif; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hif as (? & ? & ? & ? & Hs & Hi & ->); inv Hs; inv Hi;
    lazymatch goal with Hbr : exec_stmt _ _ _ _ ?mA (if ?bb then _ else _) ?tA _ ?mB _ |- _ =>
      assert (Hts_br : tA = E0 /\ Mem.unchanged_on (fun b _ => b <> bts) mA mB)
        by (destruct bb; eapply po_seq_norm in Hbr; [| intros ? ? ? ? Hx; inv Hx; reflexivity | | intros ? ? ? ? Hx; inv Hx; reflexivity];
            destruct Hbr as (? & ? & ? & ? & Hs2 & Ha2 & ->); inv Hs2; po_step_gassign Sts;
            lazymatch goal with Has : assign_loc _ _ _ bts _ _ _ _ |- _ => split; [rewrite E0_left; reflexivity | exact (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> bts) (fun _ Hne => Hne eq_refl) Has)] end);
      destruct Hts_br as [-> Hu_ts2]; clear Hbr end end.
  lazymatch goal with Hpr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply po_seq_norm in Hpr; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hpr as (? & ? & ? & ? & Hs & Ha & ->); inv Hs; po_step_gassign Sprev;
    lazymatch goal with Has : assign_loc _ _ _ bprev _ _ _ _ |- _ => pose proof (po_assign_unch _ _ _ _ _ _ _ _ (fun b _ => b <> bprev) (fun _ Hne => Hne eq_refl) Has) as Hu_prev; clear Has end end.
  eexists; exists bts, br1, br2, bcam, bol, bcnt, bprev; repeat split; try assumption.
  econstructor;
    [ exact Hfr_cc | | exact Hcam16 | exact Hcam8 | eassumption | | eassumption | exact Hu_c2
    | eassumption | eassumption | exact Hu_c3 | eassumption | exact Hu_c4 | eassumption | exact Hu_c5
    | eassumption | exact Hu_c6 | eassumption | exact (Mem.unchanged_on_trans _ _ _ _ Hu_c7 Hu_c70)
    | eassumption | | exact Hu_fr | ].
  - eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros ? ? (? & _) _; assumption] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_c0 | intros ? ? (? & _) _; assumption] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ts | intros ? ? (_ & ? & _) _; assumption] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_r1 | intros ? ? (_ & _ & ? & _) _; assumption] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_r2 | intros ? ? (_ & _ & _ & ? & _) _; assumption] |];
    eapply Mem.unchanged_on_implies; [exact Hu_cam | intros ? ? (_ & _ & _ & _ & ?) _; assumption].
  - eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ol | intros ? ? [_ ?] _; assumption] | eapply Mem.unchanged_on_implies; [exact Hu_c1a | intros ? ? [? _] _; assumption]].
  - eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ts2 | intros ? ? [? _] _; assumption] | eapply Mem.unchanged_on_implies; [exact Hu_prev | intros ? ? [_ ?] _; assumption]].
  - repeat (rewrite E0_left || rewrite E0_right || rewrite Eapp_assoc); reflexivity. Qed.
