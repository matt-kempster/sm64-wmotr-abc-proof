(* OpTopActionClosure70A.v -- Stub #5A: 70-TU ClightBigstep Action Closure
   lifting OpClight0xAExecMarioClose (121 handlers) + OpActPickingUpClosure
   (0x383) directly onto jrb_linked_full_70 lp. NO A1DynamicLeafSeam,
   0 Admitted, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_object.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClightSetMarioAction OpClight0xAExecMarioClose OpActPickingUpClosure OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionClosureRawC OpTopActionRegionFull70A OpTopActionRegionFull70B.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog mario_actions_object.prog prog_comp_env.

(* 1. 70-TU Resolution of Setters & `act_picking_up` *)
Theorem jrb_70_resolves_set_mario_action_family : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action) /\
  resolves_lp lp mario._drop_and_set_mario_action (Internal mario.f_drop_and_set_mario_action) /\
  resolves_lp lp mario._set_mario_action_moving (Internal mario.f_set_mario_action_moving) /\
  resolves_lp lp mario._set_mario_action_airborne (Internal mario.f_set_mario_action_airborne) /\
  resolves_lp lp mario._set_mario_action_submerged (Internal mario.f_set_mario_action_submerged) /\
  resolves_lp lp mario._set_mario_action_cutscene (Internal mario.f_set_mario_action_cutscene).
Proof. intros lp H70; pose proof (jrb_70_LO_mario lp H70) as LO; repeat split; (eapply linkorder_resolves_funct; [exact LO | vm_compute; reflexivity]). Qed.
Theorem jrb_70_resolves_act_picking_up : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp mario_actions_object._act_picking_up (Internal mario_actions_object.f_act_picking_up).
Proof. intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo); eapply linkorder_resolves_funct; [exact (linkorder_trans _ _ _ (jrb_core_LO_object lc Hc) Hlo) | vm_compute; reflexivity]. Qed.
(* 2. 70-TU `drop_and_set_mario_action` & `act_picking_up` Re-Entry to R *)
Lemma drop_and_set_mario_action_preserves_P_70 :
  forall (P : int -> Prop) lp bm o_ms a argv m t m' vres,
    jrb_linked_full_70 lp ->
    (is_R_noA_closed_Z (Int.unsigned a) = true -> forall x, R_noA_JRB x -> P x) ->
    (is_R_noA_closed_Z (Int.unsigned a) = true \/ (a = Int.repr c_ACT_PICKING_UP_Z /\ P a)) ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
    exists a', Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a') /\ P a'.
Proof.
  intros P lp bm o_ms a argv m t m' vres H70 Himpl Htgt Hwrap Hcall.
  destruct (jrb_70_resolves_set_mario_action_family lp H70) as ((b_sma & Hsym & Hff) & _).
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hv : fn_vars mario.f_drop_and_set_mario_action = []) by (vm_compute; reflexivity).
  rewrite Hv in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  assert (Hm0 : le1 ! mario._m = Some (Vptr bm o_ms)) by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params mario.f_drop_and_set_mario_action] in Hb; inv Hb; cl_ptree_lookup; reflexivity end).
  assert (Ha0 : le1 ! mario._action = Some (Vint a)) by (eapply (bind_setter_params_action mario.f_drop_and_set_mario_action); [vm_compute; reflexivity | eassumption]).
  assert (Harg0 : le1 ! mario._actionArg = Some argv) by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params mario.f_drop_and_set_mario_action] in Hb; inv Hb; cl_ptree_lookup; reflexivity end).
  set (c_drop := match fn_body mario.f_drop_and_set_mario_action with Ssequence x _ => x | _ => Sskip end).
  assert (Hbody : fn_body mario.f_drop_and_set_mario_action = Ssequence c_drop (Ssequence (Scall (Some 128%positive) (Evar mario._set_mario_action (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default)) [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Etempvar mario._action tuint; Etempvar mario._actionArg tuint]) (Sreturn (Some (Etempvar 128%positive tuint))))) by (vm_compute; reflexivity).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hbody in Hex; inv Hex end;
    [| match goal with Hc : exec_stmt _ _ _ _ _ c_drop _ _ _ _ |- _ => assert (Hc_eq : exists f args, c_drop = Scall None f args) by (repeat eexists; vm_compute; reflexivity); destruct Hc_eq as [? [? Heq]]; rewrite Heq in Hc; inv Hc; congruence end].
  match goal with Hc : exec_stmt _ _ _ _ _ c_drop _ _ _ Out_normal |- _ =>
    pose proof (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Hm0) as Hm1; pose proof (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Ha0) as Ha1; pose proof (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Harg0) as Harg1 end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Hq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal |- _ => inv H end.
  match goal with Hf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hf end; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with Hg : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hg; inv Hg end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [match goal with H : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in H; discriminate end | idtac | match goal with H : access_mode _ = By_copy |- _ => cbn [typeof access_mode] in H; discriminate end] end.
  rewrite Hff in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: _ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Hev end.
  rewrite Hm1, Ha1, Harg1 in *; repeat match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
  match goal with Htf : type_of_fundef (Internal mario.f_set_mario_action) = _ |- _ => unfold type_of_fundef, type_of_function in Htf; replace (fn_params mario.f_set_mario_action) with [(mario._m, tptr (Tstruct mario._MarioState noattr)); (mario._action, tuint); (mario._actionArg, tuint)] in Htf by (vm_compute; reflexivity); inv Htf end.
  repeat match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc end.
  match goal with Hec : eval_funcall _ _ _ (Internal mario.f_set_mario_action) _ _ _ _, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; exact (set_mario_action_preserves_P_70 P lp bm o_ms a _ _ _ _ _ H70 Himpl Htgt Hwrap Hec) end.
Qed.

Theorem drop_and_set_mario_action_preserves_R_ext_70 : forall lp bm o_ms a argv m t m' vres,
  jrb_linked_full_70 lp -> (is_R_noA_closed_Z (Int.unsigned a) = true \/ a = Int.repr c_ACT_PICKING_UP_Z) ->
  Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
  eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres -> ms_action_in_R_ext bm o_ms m'.
Proof. intros lp bm o_ms a argv m t m' vres H70 Ht Hw Hfc; eapply drop_and_set_mario_action_preserves_P_70; [exact H70 | intros _ x Hx; left; exact Hx | destruct Ht as [H1 | ->]; [left; exact H1 | right; split; [reflexivity | right; reflexivity]] | exact Hw | exact Hfc]. Qed.

Theorem act_picking_up_setters_reenter_R_70 : forall lp bm o_ms a argv m t m' vres,
  jrb_linked_full_70 lp -> (a = Int.repr c_ACT_FREEFALL_Z \/ a = Int.repr c_ACT_HOLD_IDLE_Z) ->
  Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
  (eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
   eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) -> ms_action_in_R bm o_ms m'.
Proof. intros lp bm o_ms a argv m t m' vres H70 Ha Hw [Hfc | Hfc]; [eapply set_mario_action_preserves_R_70 | eapply drop_and_set_mario_action_preserves_P_70]; try exact H70; try exact Hw; try exact Hfc; try (intros _ x Hx; exact Hx); first [destruct Ha as [-> | ->]; vm_compute; reflexivity | left; destruct Ha as [-> | ->]; vm_compute; reflexivity]. Qed.

(* 3. Full 70-TU Execution-Tree-Scoped Closure (121 + 0x383, No A1LeafSeam) *)
Lemma assign_loc_disj_preserves_action_loadv : forall ge ty m loc ofs bf v m' bm o_ms a,
  assign_loc ge ty m loc ofs bf v m' ->
  (loc <> bm \/ Ptrofs.unsigned ofs + sizeof ge ty <= ms_action_addr bm o_ms \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
  Mem.loadv Mint32 m (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some a ->
  Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some a.
Proof.
  intros ge ty m loc ofs bf v m' bm o_ms a Hal Hd Hld; unfold Mem.loadv in *; cbn in *; unfold ms_action_addr in Hd.
  destruct Hal as [v0 ch m1 Ham Hst | b' ofs' bytes m1 Ham _ _ _ Hlb Hsb | sz sg pos width v0 m1 v' Hsb].
  - unfold Mem.storev in Hst; erewrite Mem.load_store_other; [exact Hld | exact Hst |]; destruct Hd as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; right | right; left; exact Hhi]; assert (Hsz : size_chunk ch = sizeof ge ty) by (unfold access_mode in Ham; destruct ty; try discriminate; try (destruct i, s); try (destruct f); inv Ham; reflexivity); rewrite Hsz; exact Hlo.
  - erewrite Mem.load_storebytes_other; [exact Hld | exact Hsb |]; destruct Hd as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; right | right; left; exact Hhi]; rewrite (Mem.loadbytes_length _ _ _ _ _ Hlb), Z2Nat.id by (pose proof (sizeof_pos ge ty); lia); exact Hlo.
  - inv Hsb; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hst; erewrite Mem.load_store_other; [exact Hld | exact Hst |] end; destruct Hd as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; right; destruct sz; cbn in *; lia | right; left; exact Hhi].
Qed.

Inductive Stmt0xASafe70 (lp : Clight.program) (bm : block) (o_ms : ptrofs) (inp : int)
  : env -> temp_env -> mem -> statement -> trace -> temp_env -> mem -> outcome -> Prop :=
| s70_skip : forall e le m, Stmt0xASafe70 lp bm o_ms inp e le m Sskip E0 le m Out_normal
| s70_assign_other : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = false -> eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    (loc <> bm \/ Ptrofs.unsigned ofs + sizeof (globalenv lp) (typeof a1) <= ms_action_addr bm o_ms \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    Stmt0xASafe70 lp bm o_ms inp e le m (Sassign a1 a2) E0 le m' Out_normal
| s70_assign_ms_action : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = true -> eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    ((loc = bm /\ bf = Full /\ ofs = Ptrofs.add o_ms (Ptrofs.repr 12)) \/ loc <> bm \/ Ptrofs.unsigned ofs + 4 <= ms_action_addr bm o_ms \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    Stmt0xASafe70 lp bm o_ms inp e le m (Sassign a1 a2) E0 le m' Out_normal
| s70_set : forall e le m id a v, eval_expr (globalenv lp) e le m a v -> Stmt0xASafe70 lp bm o_ms inp e le m (Sset id a) E0 (PTree.set id v le) m Out_normal
| s70_call : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv -> eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al tyargs vargs ->
    Genv.find_funct (globalenv lp) vf = Some f -> type_of_fundef f = Tfunction tyargs tyres cconv ->
    f <> Internal mario.f_init_mario -> f <> Internal mario.f_init_mario_from_save_file ->
    ((f = Internal mario.f_set_mario_action \/ f = Internal mario.f_drop_and_set_mario_action) ->
     Raw0xAHandlerCtx inp lp bm o_ms e le m optid a al vargs \/
     (exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\ (is_R_noA_closed_Z (Int.unsigned a0) = true \/ a0 = Int.repr c_ACT_PICKING_UP_Z))) ->
    Call0xASafe70 lp bm o_ms inp m f vargs t m' vres ->
    Stmt0xASafe70 lp bm o_ms inp e le m (Scall optid a al) t (set_opttemp optid vres le) m' Out_normal
| s70_builtin : forall e le m optid ef al tyargs vargs t m' vres,
    eval_exprlist (globalenv lp) e le m al tyargs vargs -> external_call ef (globalenv lp) vargs m t vres m' ->
    (forall id b ty, e ! id = Some (b, ty) -> b <> bm) ->
    Stmt0xASafe70 lp bm o_ms inp e le m (Sbuiltin optid ef tyargs al) t (set_opttemp optid vres le) m' Out_normal
| s70_seq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out, Stmt0xASafe70 lp bm o_ms inp e le m s1 t1 le1 m1 Out_normal -> Stmt0xASafe70 lp bm o_ms inp e le1 m1 s2 t2 le2 m2 out -> Stmt0xASafe70 lp bm o_ms inp e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out
| s70_seq_2 : forall e le m s1 s2 t1 le1 m1 out, Stmt0xASafe70 lp bm o_ms inp e le m s1 t1 le1 m1 out -> out <> Out_normal -> Stmt0xASafe70 lp bm o_ms inp e le m (Ssequence s1 s2) t1 le1 m1 out
| s70_ifthenelse : forall e le m a s1 s2 v1 b t le' m' out, eval_expr (globalenv lp) e le m a v1 -> bool_val v1 (typeof a) m = Some b -> Stmt0xASafe70 lp bm o_ms inp e le m (if b then s1 else s2) t le' m' out -> Stmt0xASafe70 lp bm o_ms inp e le m (Sifthenelse a s1 s2) t le' m' out
| s70_return_none : forall e le m, Stmt0xASafe70 lp bm o_ms inp e le m (Sreturn None) E0 le m (Out_return None)
| s70_return_some : forall e le m a v, eval_expr (globalenv lp) e le m a v -> Stmt0xASafe70 lp bm o_ms inp e le m (Sreturn (Some a)) E0 le m (Out_return (Some (v, typeof a)))
| s70_break : forall e le m, Stmt0xASafe70 lp bm o_ms inp e le m Sbreak E0 le m Out_break
| s70_continue : forall e le m, Stmt0xASafe70 lp bm o_ms inp e le m Scontinue E0 le m Out_continue
| s70_loop_stop1 : forall e le m s1 s2 t le' m' out' out, Stmt0xASafe70 lp bm o_ms inp e le m s1 t le' m' out' -> out_break_or_return out' out -> Stmt0xASafe70 lp bm o_ms inp e le m (Sloop s1 s2) t le' m' out
| s70_loop_stop2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out, Stmt0xASafe70 lp bm o_ms inp e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 -> Stmt0xASafe70 lp bm o_ms inp e le1 m1 s2 t2 le2 m2 out2 -> out_break_or_return out2 out -> Stmt0xASafe70 lp bm o_ms inp e le m (Sloop s1 s2) (t1 ** t2) le2 m2 out
| s70_loop_loop : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out, Stmt0xASafe70 lp bm o_ms inp e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 -> Stmt0xASafe70 lp bm o_ms inp e le1 m1 s2 t2 le2 m2 Out_normal -> Stmt0xASafe70 lp bm o_ms inp e le2 m2 (Sloop s1 s2) t3 le3 m3 out -> Stmt0xASafe70 lp bm o_ms inp e le m (Sloop s1 s2) (t1 ** t2 ** t3) le3 m3 out
| s70_switch : forall e le m a t v n sl le1 m1 out, eval_expr (globalenv lp) e le m a v -> sem_switch_arg v (typeof a) = Some n -> Stmt0xASafe70 lp bm o_ms inp e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out -> Stmt0xASafe70 lp bm o_ms inp e le m (Sswitch a sl) t le1 m1 (outcome_switch out)
with Call0xASafe70 (lp : Clight.program) (bm : block) (o_ms : ptrofs) (inp : int)
  : mem -> fundef -> list val -> trace -> mem -> val -> Prop :=
| c70_set_mario_action : forall m vargs t m' vres, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_set_mario_action) vargs t m' vres -> Call0xASafe70 lp bm o_ms inp m (Internal mario.f_set_mario_action) vargs t m' vres
| c70_internal : forall m f vargs t e le1 le2 m1 m2 out vres m3, f <> mario.f_set_mario_action -> f <> mario.f_init_mario -> f <> mario.f_init_mario_from_save_file -> function_entry2 (globalenv lp) f vargs m e le1 m1 -> Stmt0xASafe70 lp bm o_ms inp e le1 m1 f.(fn_body) t le2 m2 out -> outcome_result_value out f.(fn_return) vres m2 -> Mem.free_list m2 (blocks_of_env (globalenv lp) e) = Some m3 -> Call0xASafe70 lp bm o_ms inp m (Internal f) vargs t m3 vres
| c70_external : forall m nm sg targs tres cconv vargs t vres m', external_call (EF_external nm sg) (globalenv lp) vargs m t vres m' ->
    (nm = "bzero"%string -> exists bd od len, vargs = [Vptr bd od; Vint len] /\ (bd <> bm \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (nm = "bcopy"%string -> exists bs os bd od len, vargs = [Vptr bs os; Vptr bd od; Vint len] /\ (bd <> bm \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (nm = "osEepromLongRead"%string -> exists mq addr bd od nb, vargs = [mq; Vint addr; Vptr bd od; Vint nb] /\ bd <> bm) ->
    Call0xASafe70 lp bm o_ms inp m (External (EF_external nm sg) targs tres cconv) vargs t m' vres.

Scheme stmt_0xA70_ind2 := Minimality for Stmt0xASafe70 Sort Prop
  with call_0xA70_ind2 := Minimality for Call0xASafe70 Sort Prop.

Lemma exact_ms_action_lhs_tuint : forall a1, is_exact_ms_action_lhs a1 = true -> typeof a1 = tuint.
Proof.
  intros a1 Hex; destruct a1; cbn [is_exact_ms_action_lhs] in Hex; try discriminate.
  destruct a1; try discriminate; destruct t0; try discriminate; destruct t; try (rewrite !Bool.andb_false_r in Hex; discriminate).
  destruct i1; try (rewrite !Bool.andb_false_r in Hex; discriminate); destruct s; try (rewrite !Bool.andb_false_r in Hex; discriminate).
  destruct a0 as [vol aln]; cbn in Hex; apply andb_true_iff in Hex as [_ H2]; apply andb_true_iff in H2 as [Hv Ha].
  destruct vol; try discriminate; destruct aln; try discriminate; reflexivity.
Qed.

Lemma exact_const_write_establishes_R_ext : forall lp bm o_ms e le m a1 a2 loc ofs bf v2 v m',
  is_ms_action_field_lhs a1 = true -> stmt_action_writes_all_R (Sassign a1 a2) = true ->
  eval_expr (globalenv lp) e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
  loc = bm -> bf = Full -> ofs = Ptrofs.add o_ms (Ptrofs.repr 12) -> ms_action_in_R_ext bm o_ms m'.
Proof.
  intros lp bm o_ms e le m a1 a2 loc ofs bf v2 v m' Ef Hw Hev Hsc Hal -> -> ->.
  cbn [stmt_action_writes_all_R] in Hw; rewrite Ef in Hw; apply andb_true_iff in Hw as [Hex Hrhs].
  pose proof (exact_ms_action_lhs_tuint a1 Hex) as Hty1.
  destruct a2; cbn [is_R_const_expr] in Hrhs; try discriminate; destruct t; try discriminate; destruct i0; try discriminate.
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  rewrite Hty1 in Hsc, Hal; cbn [typeof] in Hsc; unfold sem_cast, classify_cast in Hsc; cbn in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc.
  inv Hal; match goal with H : access_mode tuint = By_value _ |- _ => cbn in H; inv H end; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; exists i; split; [cbn [Mem.loadv]; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | left; exact (proj1 (mem_Z_in_iff _ _) Hrhs)] end.
Qed.

Theorem op_full70_clight_action_in_R_ext_ind2 :
  forall lp b_save bm b_pool o_ms inp,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    a_used_0xA_true inp = false -> jrb_no_poison_or_stomped inp ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    forall m fd vargs t m' vres,
      (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) ->
      fd <> Internal mario.f_init_mario -> fd <> Internal mario.f_init_mario_from_save_file ->
      (fd = Internal mario.f_set_mario_action ->
         exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\ (is_R_noA_closed_Z (Int.unsigned a0) = true \/ a0 = Int.repr c_ACT_PICKING_UP_Z)) ->
      Call0xASafe70 lp bm o_ms inp m fd vargs t m' vres ->
      ms_action_in_R_ext bm o_ms m -> ms_action_in_R_ext bm o_ms m'.
Proof.
  intros lp b_save bm b_pool o_ms inp H70 Hsym Habi HnoA Hhaz Hwrap m0 fd0 vargs0 t0 m0' vres0 Hfind Hni1 Hni2 Hset Hcall Hpre.
  assert (Hwrap32 : Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus) by lia.
  revert Hfind Hni1 Hni2 Hset Hpre; revert m0 fd0 vargs0 t0 m0' vres0 Hcall.
  apply (call_0xA70_ind2 lp bm o_ms inp
    (fun e le m s t le' m' out => stmt_action_writes_all_R s = true -> stmt_builtins_safe_bm s = true -> ms_action_in_R_ext bm o_ms m -> ms_action_in_R_ext bm o_ms m')
    (fun m fd vargs t m' vres => (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) ->
       fd <> Internal mario.f_init_mario -> fd <> Internal mario.f_init_mario_from_save_file ->
       (fd = Internal mario.f_set_mario_action -> exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\ (is_R_noA_closed_Z (Int.unsigned a0) = true \/ a0 = Int.repr c_ACT_PICKING_UP_Z)) ->
       ms_action_in_R_ext bm o_ms m -> ms_action_in_R_ext bm o_ms m'));
    try solve [intros; assumption].
  - intros e le m a1 a2 loc ofs bf v2 v m' _ _ _ _ Hal Hd _ _ (a & L & HR).
    exists a; split; [exact (assign_loc_disj_preserves_action_loadv _ _ _ _ _ _ _ _ _ _ _ Hal Hd L) | exact HR].
  - intros e le m a1 a2 loc ofs bf v2 v m' Ef _ Hev Hsc Hal Halg Hw _ (a & L & HR).
    destruct Halg as [[Hloc [Hbf Hofs]] | Hd].
    + exact (exact_const_write_establishes_R_ext lp bm o_ms e le m a1 a2 loc ofs bf v2 v m' Ef Hw Hev Hsc Hal Hloc Hbf Hofs).
    + cbn [stmt_action_writes_all_R] in Hw; rewrite Ef in Hw; apply andb_true_iff in Hw as [Hex _].
      pose proof (exact_ms_action_lhs_tuint a1 Hex) as Hty1.
      exists a; split; [exact (assign_loc_disj_preserves_action_loadv _ _ _ _ _ _ _ _ _ _ _ Hal (ltac:(rewrite Hty1; cbn [sizeof]; exact Hd)) L) | exact HR].
  - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ _ _ Hff _ Hni1' Hni2' Hraw _ IH _ _ Hpr.
    apply IH; [exact (find_funct_in_prog_ptr _ _ _ Hff) | exact Hni1' | exact Hni2' | | exact Hpr].
    intro Heq; destruct (Hraw (or_introl Heq)) as [Hctx | Hdir]; [| exact Hdir].
    destruct (raw_handler_ctx_implies_setter_closed inp lp bm o_ms e le m optid a al vargs HnoA Hhaz Hctx) as (a0 & argv & Hv & Hcl); exists a0, argv; exact (conj Hv (or_introl Hcl)).
  - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Henv _ Hbs (a & L & HR); exists a; split; [| exact HR].
    rewrite <- (sbuiltin_safe_bm_preserves_action_load (globalenv lp) bm e le m optid ef tyargs al vargs t vres m' Hsym Henv Hbs Hal Hec o_ms); exact L.
  - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 Hw2]; apply andb_true_iff in Hbs as [Hb1 Hb2]; exact (IH2 Hw2 Hb2 (IH1 Hw1 Hb1 Hpr)).
  - intros e le m s1 s2 t1 le1 m1 out _ IH1 _ Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 _]; apply andb_true_iff in Hbs as [Hb1 _]; exact (IH1 Hw1 Hb1 Hpr).
  - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 Hw2]; apply andb_true_iff in Hbs as [Hb1 Hb2]; destruct b; [exact (IH Hw1 Hb1 Hpr) | exact (IH Hw2 Hb2 Hpr)].
  - intros e le m s1 s2 t le' m' out' out _ IH _ Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 _]; apply andb_true_iff in Hbs as [Hb1 _]; exact (IH Hw1 Hb1 Hpr).
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 _ Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 Hw2]; apply andb_true_iff in Hbs as [Hb1 Hb2]; exact (IH2 Hw2 Hb2 (IH1 Hw1 Hb1 Hpr)).
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; apply andb_true_iff in Hw as [Hw1 Hw2]; apply andb_true_iff in Hbs as [Hb1 Hb2]; exact (IH3 (proj2 (andb_true_iff _ _) (conj Hw1 Hw2)) (proj2 (andb_true_iff _ _) (conj Hb1 Hb2)) (IH2 Hw2 Hb2 (IH1 Hw1 Hb1 Hpr))).
  - intros e le m a t v n sl le1 m1 out _ _ _ IH Hw Hbs Hpr; cbn [stmt_action_writes_all_R stmt_builtins_safe_bm] in Hw, Hbs; exact (IH (ls_action_writes_all_R_seq _ (select_switch_preserves_writes_all_R n _ Hw)) (select_switch_preserves_builtins_safe_bm n _ Hbs) Hpr).
  - intros m vargs t m' vres Hfc _ _ _ Hset' _; destruct (Hset' eq_refl) as (a0 & argv & -> & Ht).
    exact (set_mario_action_preserves_R_ext_70 lp bm o_ms a0 argv m t m' vres H70 Ht Hwrap32 Hfc).
  - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hns Hni1' Hni2' Hfe _ IH _ Hfr [bf Hff] _ _ _ Hpr.
    destruct (jrb_full_70_internal_fn_classified lp bf f H70 Hff) as ([-> | [-> | [-> | Hw]]] & Hbs); try contradiction.
    inv Hfe; assert (Hvb := ms_action_in_R_ext_valid_bm bm o_ms m Hpr).
    destruct Hpr as (a & L & HR); match goal with Hal : alloc_variables _ _ _ _ _ m1 |- _ =>
      assert (L1 : Mem.loadv Mint32 m1 (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a))
        by (unfold Mem.loadv in *; cbn in *; clear -Hal L; revert m1 Hal L; generalize (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12))); induction 1; auto; intro H0; apply IHalloc_variables; eapply Mem.load_alloc_other; eassumption) end.
    destruct (IH Hw Hbs (ex_intro _ a (conj L1 HR))) as (a2 & L2 & HR2); exists a2; split; [| exact HR2].
    assert (Hf : Forall (fun '(b0, _, _) => b0 <> bm) (blocks_of_env (globalenv lp) e)).
    { rewrite Forall_forall; intros [[b0 lo] hi] Hin; unfold blocks_of_env in Hin; apply in_map_iff in Hin as [[id [b1 ty]] [Heq Hin]]; inv Heq.
      assert (Hfr_a : forall e0 m0 vs e' m', alloc_variables (globalenv lp) e0 m0 vs e' m' -> Mem.valid_block m0 bm -> (forall i0 b_0 t0, e0 ! i0 = Some (b_0, t0) -> b_0 <> bm) -> forall i0 b_0 t0, e' ! i0 = Some (b_0, t0) -> b_0 <> bm)
        by (induction 1 as [| e0 m0 ia ta vs ma ba e' m' Ha Har IHa]; intros Hv0 He0 i0 b_0 t0 Hg; [exact (He0 _ _ _ Hg) | eapply IHa; [unfold Mem.valid_block in *; erewrite Mem.nextblock_alloc by exact Ha; apply Plt_trans_succ; exact Hv0 | intros i1 b1 t1 Hg1; destruct (peq i1 ia) as [-> | Hn]; [rewrite PTree.gss in Hg1; inv Hg1; intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ Ha Hv0) | rewrite PTree.gso in Hg1 by exact Hn; exact (He0 _ _ _ Hg1)] | exact Hg]]).
      exact (Hfr_a _ _ _ _ _ H2 Hvb (fun i0 b_0 t0 H0 => ltac:(rewrite PTree.gempty in H0; discriminate)) id b0 ty (PTree.elements_complete _ _ _ Hin)). }
    unfold Mem.loadv in *; cbn in *; clear -Hfr Hf L2; revert m2 m3 Hfr Hf L2.
    induction (blocks_of_env (globalenv lp) e) as [| [[b0 lo] hi] r IHr]; intros ma mb Hfl Hfa Hld0; cbn in Hfl; [inv Hfl; exact Hld0 |].
    destruct (Mem.free ma b0 lo hi) as [ma1|] eqn:Efr; [| discriminate]; inversion Hfa as [| ? ? Hne Hfa']; subst.
    apply (IHr _ _ Hfl Hfa'); erewrite Mem.load_free; [exact Hld0 | exact Efr | left; exact (not_eq_sym Hne)].
  - intros m nm sg targs tres cconv vargs t vres m' Hec Hbz Hbc Herd [bf Hff] _ _ _ (a & L & HR).
    exists a; split; [| exact HR]; exact (extcall_abi_70_preserves_action_load lp b_save bm b_pool o_ms bf nm sg targs tres cconv vargs m t vres m' H70 Habi Hff Hbz Hbc Herd Hec (Vint a) L).
Qed.
