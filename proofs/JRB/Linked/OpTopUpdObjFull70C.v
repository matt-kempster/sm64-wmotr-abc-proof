(* OpTopUpdObjFull70C.v -- `update_terrain_objects`/`update_objects_in_list`
   70-TU Clight unfolds + direct `Remaining_7` & `Remaining_8` theorems
   matching updated `JRBTopAssembly.v` (20 blocks incl. `gb_ew`, `R_noA_JRB_ext`,
   `bmobj_p = gb_pool g`, 16-field `JRBTopFrameInv`, ALL 5 RO tables via Clause 7).
   Record-independent (NO `JRBTopAssembly` import), 0 `Admitted`, <= 400 lines. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario area save_file math_util interaction level_script level_main_scripts object_list_processor surface_load surface_collision platform_displacement object_collision debug object_helpers behavior_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpUnified0xAInvariant OpMarioHitboxSync OpJRBArea1ObjectInventory OpInteractStar3Guard OpGlobalCourseAndFileBounds OpFull69ReadOnlyTables OpTopROTables70 OpTopSaveCollapse70 OpTopUpdateObjectsStep OpTopPartitionAndObjs OpTopActionClosureRawA.
From SM64.Proofs.Linked Require Export OpTopUpdObjFull70A OpTopUpdObjFull70B.
Local Open Scope Z_scope.

(* 1. 70-TU `update_terrain_objects` & `update_objects_in_list` Decompositions *)

Local Lemma uo_sem_cast_ptr_id : forall v ty m v', sem_cast v (tptr ty) (tptr ty) m = Some v' -> v' = v.
Proof. intros [] ty m v' H; cbv [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in H; inv H; reflexivity. Qed.

Local Lemma uo_ptr_add_objnode : forall (ge : genv) le m tid b_arr o_arr k v,
  sizeof (genv_cenv ge) (Tstruct object_list_processor._ObjectNode noattr) = 104 -> le ! tid = Some (Vptr b_arr o_arr) ->
  eval_expr ge empty_env le m (Ebinop Oadd (Etempvar tid (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) v ->
  v = Vptr b_arr (Ptrofs.add o_arr (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr k)))).
Proof.
  intros ge le m tid b_arr o_arr k v Hsz Hle He; inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite Hle in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end;
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hbo; cbn [typeof] in Hbo;
    replace (classify_add (tptr (Tstruct object_list_processor._ObjectNode noattr)) tint) with (add_case_pi (Tstruct object_list_processor._ObjectNode noattr) Signed) in Hbo by reflexivity;
    cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int] in Hbo; rewrite Hsz in Hbo; inv Hbo; reflexivity end.
Qed.

Theorem op_full70_update_terrain_objects_decomp :
  forall lp b_ol b_cnt m0 t m_end vres, jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectCounter = Some b_cnt ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_update_terrain_objects) nil t m_end vres ->
    exists v1_arg m1 t1 v1 m1c v2_arg m2 t2 v2,
      (forall b1 o1, Mem.load Mptr m0 b_ol 0 = Some (Vptr b1 o1) -> v1_arg = Vptr b1 (Ptrofs.add o1 (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr 11))))) /\
      eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_update_objects_in_list) [v1_arg] t1 m1 v1 /\
      Mem.unchanged_on (fun b _ => b <> b_cnt) m1 m1c /\
      (forall b2 o2, Mem.load Mptr m1c b_ol 0 = Some (Vptr b2 o2) -> v2_arg = Vptr b2 (Ptrofs.add o2 (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr 9))))) /\
      eval_funcall function_entry2 (globalenv lp) m1c (Internal object_list_processor.f_update_objects_in_list) [v2_arg] t2 m2 v2 /\
      Mem.unchanged_on (fun b _ => b <> b_cnt) m2 m_end /\ t = t1 ** t2.
Proof.
  intros lp b_ol b_cnt m0 t m_end vres H70 Sol Scnt Hfc.
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._update_objects_in_list object_list_processor.f_update_objects_in_list (po70_LO_olp lp H70) ltac:(vm_compute; reflexivity)) as [bu [Su Fu]].
  destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  assert (Hblk : forall tid1 tid2 k mA leA tA leB mB outB,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Ssequence (Sset tid1 (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
          (Scall (Some tid2) (Evar object_list_processor._update_objects_in_list (Tfunction (tptr (Tstruct object_list_processor._ObjectNode noattr) :: nil) tint cc_default))
            (Ebinop Oadd (Etempvar tid1 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr)) :: nil)))
        (Sassign (Evar object_list_processor._gObjectCounter tuint) (Etempvar tid2 tint))) tA leB mB outB ->
    outB = Out_normal /\ exists va m1 v1,
      (forall ba oa, Mem.load Mptr mA b_ol 0 = Some (Vptr ba oa) -> va = Vptr ba (Ptrofs.add oa (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr k))))) /\
      eval_funcall function_entry2 (globalenv lp) mA (Internal object_list_processor.f_update_objects_in_list) [va] tA m1 v1 /\
      Mem.unchanged_on (fun b _ => b <> b_cnt) m1 mB).
  { intros tid1 tid2 k mA leA tA leB mB outB Hx; inv Hx;
    [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
         inv H1; [lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end
                 | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end].
    lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _, Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hs; inv Hc; inv Ha end end.
    lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gObjectLists _) _ |- _ => eapply uo_eval_gvar_load in He; [| exact Sol | reflexivity] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._update_objects_in_list _) _ |- _ => pose proof (uo_eval_gfun _ _ _ _ _ _ _ Su (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end.
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fu in Hf; inv Hf end.
    lazymatch goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
    lazymatch goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hal; lazymatch goal with Hal2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal2 end end.
    split; [reflexivity |]; lazymatch goal with Hfc0 : eval_funcall _ _ _ _ [?va0] _ _ _, Hll : Mem.load Mptr _ b_ol 0 = Some _, Hpa : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _, Hca : sem_cast _ (typeof (Ebinop Oadd _ _ _)) _ _ = Some _ |- _ =>
      exists va0; eexists _, _; rewrite E0_left, E0_right; split;
      [ intros ba oa Lba; rewrite Lba in Hll; inv Hll; pose proof (uo_ptr_add_objnode _ _ _ _ ba oa k _ Hsz (PTree.gss _ _ _) Hpa) as ->; cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hca; inv Hca; reflexivity
      | split; [exact Hfc0 |] ] end.
    lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar object_list_processor._gObjectCounter _) _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Scnt in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end.
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hne; exact (Hne eq_refl)]
               | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ Hne; exact (Hne eq_refl)]] end. }
  inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [object_list_processor.f_update_terrain_objects fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'4 _) _) _) _ _ _ _ |- _ => destruct (Hblk _ _ _ _ _ _ _ _ _ H1) as [-> _]; contradiction end] end;
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'4 _) _) _) _ _ _ _, H2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'3 _) _) _) _ _ _ _ |- _ =>
    destruct (Hblk _ _ _ _ _ _ _ _ _ H1) as (_ & va1 & ma1 & v1 & L1 & Fc1 & U1); destruct (Hblk _ _ _ _ _ _ _ _ _ H2) as (_ & va2 & ma2 & v2 & L2 & Fc2 & U2);
    exists va1, ma1; eexists _, v1, _, va2, ma2; eexists _, v2; exact (conj L1 (conj Fc1 (conj U1 (conj L2 (conj Fc2 (conj U2 eq_refl)))))) end.
Qed.

Theorem op_full70_update_objects_in_list_decomp :
  forall lp b_ts b_ol o_ol m0 t m_end vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_update_objects_in_list) [Vptr b_ol o_ol] t m_end vres ->
    exists v_first ts v_cnt,
      Mem.load Mptr m0 b_ol (Ptrofs.unsigned (Ptrofs.add o_ol (Ptrofs.repr 96))) = Some v_first /\
      Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) /\
      ((Int.and ts (Int.repr 64) = Int.zero /\
        eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_update_objects_starting_at) [Vptr b_ol o_ol; v_first] t m_end v_cnt) \/
       (Int.and ts (Int.repr 64) <> Int.zero /\
        eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_update_objects_during_time_stop) [Vptr b_ol o_ol; v_first] t m_end v_cnt)).
Proof.
  intros lp b_ts b_ol o_ol m0 t m_end vres H70 Sts Hfc.
  pose proof (uo70_extra_resolved lp H70) as Hres; destruct (er_uosa _ Hres) as [bsa [Ssa Fsa]]; destruct (er_uodts _ Hres) as [bdt [Sdt Fdt]]; clear Hres.
  destruct (uo70_cenv_object_layout lp H70) as [(coN & CcoN & SuN & FoN & _) _]; clear H70.
  inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [object_list_processor.f_update_objects_in_list fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  lazymatch goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in H; inv H end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._firstObj _) _) _ _ _ _ |- _ => inv H; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._firstObj _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ =>
    inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; cbn [typeof] in *; try discriminate; lazymatch goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end;
    rewrite CcoN in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite FoN in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end;
    lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end end;
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end;
    repeat lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate; try (lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end) end; unfold Mem.loadv in * end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'3 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv H; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'3 _) _) _ _ _ _ |- _ =>
      inv H1; [lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end end
              | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'3 _) _) _ _ _ _, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'3 _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi; inv Hr end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gTimeStopState _) _ |- _ => eapply uo_eval_gvar_load in He; [| exact Sts | reflexivity] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Eunop Onotbool _ _) _, Hb : bool_val _ _ _ = Some ?bb |- _ =>
    inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => inv Ha; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'3 _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end;
    lazymatch goal with Hs : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv Hs; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; repeat lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hsh : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbv [typeof sem_binary_operation sem_shl sem_shift classify_shift typeconv remove_attributes tint cast_int_int] in Hsh; replace (Int.ltu (Int.repr 6) Int.iwordsize) with true in Hsh by (vm_compute; reflexivity); cbn iota in Hsh; inv Hsh end end;
    lazymatch goal with Lts : Mem.load Mint32 _ b_ts 0 = Some ?vts |- _ => destruct vts as [| ts | | | |] end;
    lazymatch goal with Ho : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbv [typeof sem_binary_operation sem_and sem_binarith classify_binarith sem_cast classify_cast typeconv remove_attributes tint tuint binarith_type cast_int_int Archi.ptr64] in Ho; inv Ho end;
    lazymatch goal with Hu : sem_unary_operation Onotbool _ _ _ = Some _ |- _ => cbv [typeof sem_unary_operation sem_notbool option_map tuint] in Hu; rewrite OpMarioStep.bool_val_int in Hu; cbn [negb] in Hu; inv Hu end;
    replace (Int.shl (Int.repr 1) (Int.repr 6)) with (Int.repr 64) in Hb by (apply Int.same_if_eq; vm_compute; reflexivity);
    cbn [typeof] in Hb; unfold Val.of_bool, Vtrue, Vfalse, tint in Hb; destruct (Int.eq (Int.and ts (Int.repr 64)) Int.zero) eqn:Eeq;
    [ apply Int.same_if_eq in Eeq; cbn [negb] in Hb; cbn iota in Hb; rewrite OpMarioStep.bool_val_int in Hb; replace (Int.eq Int.one Int.zero) with false in Hb by (vm_compute; reflexivity); cbn [negb] in Hb; inv Hb
    | assert (Hne : Int.and ts (Int.repr 64) <> Int.zero) by (intro E0; rewrite E0, Int.eq_true in Eeq; discriminate); cbn [negb] in Hb; cbn iota in Hb; rewrite OpMarioStep.bool_val_int in Hb; rewrite Int.eq_true in Hb; cbn [negb] in Hb; inv Hb ] end.
  all: cbn iota in *; lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
    inv Hbr; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _, Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; inv Hs end;
    lazymatch goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end end.
  all: lazymatch goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hal; lazymatch goal with Hal2 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal2; lazymatch goal with Hal3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  all: do 2 (lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ (tptr _)) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end);
    repeat (first [rewrite PTree.gss in * | rewrite PTree.gso in * by (apply Pos.eqb_neq; vm_compute; reflexivity)]);
    repeat lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
    do 2 (lazymatch goal with Hca : sem_cast _ (typeof (Etempvar _ (tptr _))) (tptr _) _ = Some _ |- _ => cbn [typeof] in Hca; apply uo_sem_cast_ptr_id in Hca; subst end).
  - lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._update_objects_starting_at _) _ |- _ => pose proof (uo_eval_gfun _ _ _ _ _ _ _ Ssa (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fsa in Hf; inv Hf end;
    eexists _, _, _; repeat first [rewrite E0_left | rewrite E0_right]; split; [eassumption | split; [eassumption | left; split; [exact Eeq | eassumption]]].
  - lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._update_objects_during_time_stop _) _ |- _ => pose proof (uo_eval_gfun _ _ _ _ _ _ _ Sdt (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fdt in Hf; inv Hf end;
    eexists _, _, _; repeat first [rewrite E0_left | rewrite E0_right]; split; [eassumption | split; [eassumption | right; split; [exact Hne | eassumption]]].
Qed.

(* 2. Exact Record-Independent Mirrors of Updated `JRBTopAssembly.v` *)

Record UO70GlobalBlocks : Type := mkUO70GlobalBlocks {
  uo_gm : block; uo_bm : block; uo_cur : block; uo_mobj : block; uo_pool : block; uo_save : block; uo_ctrl : block; uo_main : block;
  uo_collect : block; uo_set_sf : block; uo_ew : block; uo_sin : block; uo_sfn : block; uo_crs : block; uo_lvl : block; uo_area : block;
  uo_camcoll : block; uo_tbl_crs : block; uo_tbl_int : block; uo_tbl_ls : block
}.
Definition uo_to_po (g : UO70GlobalBlocks) : POGlobalBlocks :=
  mkPOGlobalBlocks (uo_gm g) (uo_bm g) (uo_cur g) (uo_mobj g) (uo_pool g) (uo_save g) (uo_ctrl g) (uo_main g)
    (uo_collect g) (uo_set_sf g) (uo_sin g) (uo_sfn g) (uo_crs g) (uo_lvl g) (uo_area g) (uo_camcoll g) (uo_tbl_crs g) (uo_tbl_int g) (uo_tbl_ls g).
Definition UO70GlobalBlocksMatch (ge : genv) (g : UO70GlobalBlocks) : Prop :=
  POGlobalBlocksMatch ge (uo_to_po g) /\ Genv.find_symbol ge save_file._osEepromLongWrite = Some (uo_ew g).
Definition UO70GlobalBoundsInv (g : UO70GlobalBlocks) (m : mem) : Prop := POGlobalBoundsInv (uo_to_po g) m.
Definition UO70ScriptAddrInv (ge : genv) (g : UO70GlobalBlocks) (addr : val) : Prop :=
  spec_val_no_blk (uo_save g) addr /\ spec_val_no_blk (uo_collect g) addr /\ spec_val_no_blk (uo_set_sf g) addr /\
  spec_val_no_blk (uo_ew g) addr /\ spec_val_no_blk (uo_sin g) addr /\ exists b o, addr = Vptr b o /\ Genv.find_funct_ptr ge b = None.
Definition UO70A1ActiveInv (g : UO70GlobalBlocks) (m : mem) : Prop :=
  Mem.load Mint16signed m (uo_crs g) 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m (uo_area g) 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m (uo_bm g) 12 = Some (Vint act) /\ R_noA_JRB_ext act) /\
  (exists py, Mem.load Mfloat32 m (uo_bm g) 64 = Some (Vsingle py) /\ Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) /\
  (exists bmobj_p omobj istat, Mem.load Mptr m (uo_bm g) 136 = Some (Vptr bmobj_p omobj) /\
     bmobj_p = uo_pool g /\ bmobj_p <> uo_bm g /\ bmobj_p <> uo_ctrl g /\ bmobj_p <> uo_save g /\
     Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\ Int.and istat (Int.repr 19) = Int.zero) /\
  (exists s : OpUnified0xAInvariant.JRBUnifiedState, OpUnified0xAInvariant.us_mem s = m /\
     (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> OpUnified0xAInvariant.jrb_unified_invariant (uo_bm g) (uo_save g) (112 * fi + 56 * cp + 14) s)).
Record UO70TopFrameInv (ge : genv) (g : UO70GlobalBlocks) (m_init m : mem) (eep : Z -> byte) (addr : val) : Prop := {
  uo_tfi_vb_save : Mem.valid_block m (uo_save g); uo_tfi_nb_save : spec_mem_no_blk (uo_save g) m;
  uo_tfi_ram_star3 : spec_all4_jrb_star3_bit0 (uo_save g) m; uo_tfi_eep_star3 : spec_eeprom_jrb_star3_bit0 eep;
  uo_tfi_vb_col : Mem.valid_block m (uo_collect g); uo_tfi_nb_col : spec_mem_no_blk (uo_collect g) m;
  uo_tfi_vb_ssf : Mem.valid_block m (uo_set_sf g); uo_tfi_nb_ssf : spec_mem_no_blk (uo_set_sf g) m;
  uo_tfi_vb_ew : Mem.valid_block m (uo_ew g); uo_tfi_nb_ew : spec_mem_no_blk (uo_ew g) m;
  uo_tfi_vb_sin : Mem.valid_block m (uo_sin g); uo_tfi_nb_sin : spec_mem_no_blk (uo_sin g) m;
  uo_tfi_ro_tables : Mem.unchanged_on (fun b _ => b = uo_gm g \/ b = uo_sin g \/ b = uo_tbl_crs g \/ b = uo_tbl_int g \/ b = uo_tbl_ls g) m_init m;
  uo_tfi_bounds : UO70GlobalBoundsInv g m; uo_tfi_addr : UO70ScriptAddrInv ge g addr; uo_tfi_a1_active : UO70A1ActiveInv g m
}.
Definition UO70RO4Hygiene (g : UO70GlobalBlocks) (m : mem) : Prop :=
  forall b, In b [uo_gm g; uo_tbl_crs g; uo_tbl_int g; uo_tbl_ls g] -> Mem.valid_block m b /\ spec_mem_no_blk b m.
Definition UO70Full70SaveCollapseHyp (lp : Clight.program) (g : UO70GlobalBlocks) (m_init : mem) : Prop :=
  save_file_all40_70_raw_leaf_hyp lp (uo_save g) (uo_ew g) ->
  forall bf fd vargs m_in m' eep eep' addr t vres,
    Genv.find_funct_ptr (globalenv lp) bf = Some fd -> bf <> uo_ew g ->
    UO70TopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    Forall (spec_val_no_blk (uo_save g)) vargs -> Forall (spec_val_no_blk (uo_collect g)) vargs ->
    Forall (spec_val_no_blk (uo_set_sf g)) vargs -> Forall (spec_val_no_blk (uo_ew g)) vargs ->
    eval_funcall function_entry2 (globalenv lp) m_in fd vargs t m' vres ->
    Mem.valid_block m' (uo_save g) /\ spec_mem_no_blk (uo_save g) m' /\ spec_val_no_blk (uo_save g) vres /\
    Mem.valid_block m' (uo_collect g) /\ spec_mem_no_blk (uo_collect g) m' /\ spec_val_no_blk (uo_collect g) vres /\
    Mem.valid_block m' (uo_set_sf g) /\ spec_mem_no_blk (uo_set_sf g) m' /\ spec_val_no_blk (uo_set_sf g) vres /\
    Mem.valid_block m' (uo_ew g) /\ spec_mem_no_blk (uo_ew g) m' /\ spec_val_no_blk (uo_ew g) vres /\
    spec_all4_jrb_star3_bit0 (uo_save g) m' /\ spec_eeprom_jrb_star3_bit0 eep'.
Definition UO70UpdateObjectsPartitionAndFrameHyp (lp : Clight.program) (g : UO70GlobalBlocks) : Prop :=
  forall m_in m' t vres, UO70GlobalBoundsInv g m_in -> UO70A1ActiveInv g m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    UO70A1ActiveInv g m' /\ UO70GlobalBoundsInv g m'.

Local Lemma uo70_unch7_preserves_a1_ext : forall g m1 m2,
  POGlobalHygiene (uo_to_po g) m1 -> POUnch7 (uo_to_po g) m1 m2 ->
  (forall omobj istat, Mem.load Mptr m1 (uo_bm g) 136 = Some (Vptr (uo_pool g) omobj) ->
     Mem.load Mint32 m1 (uo_pool g) (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
     Mem.load Mint32 m2 (uo_pool g) (Ptrofs.unsigned omobj + 308) = Some (Vint istat)) ->
  UO70A1ActiveInv g m1 -> UO70A1ActiveInv g m2.
Proof.
  intros g m1 m2 Hhy Hu Hist Ha Lc2 La2.
  assert (Hld : forall ch b o, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g] -> Mem.load ch m2 b o = Mem.load ch m1 b o)
    by (intros ch b o Hin; exact (po_unch_load_eq ch b o m1 m2 (proj1 (Hhy b Hin)) (Hu b Hin))).
  rewrite Hld in Lc2, La2 by (cbn; tauto); destruct (Ha Lc2 La2) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bo & oo & ist & Lmobj & -> & N1 & N2 & N3 & List & Hist0) & (s & Hsm & Hinv)).
  repeat split; [exists act; rewrite Hld by (cbn; tauto); exact (conj Lact HR)
  | exists py; rewrite Hld by (cbn; tauto); exact (conj Lpy Hpy)
  | exists (uo_pool g), oo, ist; rewrite Hld by (cbn; tauto); repeat split; try assumption; exact (Hist oo ist Lmobj List)
  | exact (po_unch_bm_save_preserves_unified (uo_to_po g) m1 m2 s Hsm (Hu (uo_bm g) ltac:(cbn; tauto)) (Hu (uo_save g) ltac:(cbn; tauto)) Hinv) ].
Qed.

(* 3. Direct `Remaining_7` Theorem (Updated `R_noA_JRB_ext` & `bmobj_p = uo_pool g`) *)

Definition UO70Hygiene8 (g : UO70GlobalBlocks) (m : mem) : Prop :=
  POGlobalHygiene (uo_to_po g) m /\ Mem.valid_block m (uo_pool g) /\ mem_no_blk_ptr (uo_pool g) m.
Definition UO70GlueNoBlk (g : UO70GlobalBlocks) (b_cc b_ts b_r1 b_r2 b_ol b_prev : block) : Prop :=
  forall m1 m2,
    (Mem.unchanged_on (fun b _ => b <> b_cc /\ b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> uo_camcoll g) m1 m2 \/
     Mem.unchanged_on (fun b _ => b <> b_cc /\ b <> b_ol) m1 m2 \/ Mem.unchanged_on (fun b _ => b <> b_cc) m1 m2 \/
     Mem.unchanged_on (fun b _ => b <> b_ts /\ b <> b_prev) m1 m2) ->
    UO70Hygiene8 g m1 -> forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> mem_no_blk_ptr b m2.
Record UO70MinimalDynamicSeamExt (lp : Clight.program) (g : UO70GlobalBlocks) (b_ts b_dpage b_dflags b_plat : block) : Prop := {
  se_glue_noblk : forall b_cc b_r1 b_r2 b_ol b_prev, UO70GlueNoBlk g b_cc b_ts b_r1 b_r2 b_ol b_prev;
  se_doc_udo_ump_pool : forall m1 m2 t v, UO70Hygiene8 g m1 ->
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal object_collision.f_detect_object_collisions) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_unload_deactivated_objects) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_update_mario_platform) nil t m2 v) ->
    Mem.valid_block m2 (uo_pool g) /\ mem_no_blk_ptr (uo_pool g) m2 /\
    (forall oo ist, Mem.load Mptr m1 (uo_bm g) 136 = Some (Vptr (uo_pool g) oo) -> Mem.load Mint32 m1 (uo_pool g) (Ptrofs.unsigned oo + 308) = Some (Vint ist) -> Mem.load Mint32 m2 (uo_pool g) (Ptrofs.unsigned oo + 308) = Some (Vint ist));
  se_dbg_and_plat : forall m1, UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 ->
    Mem.load Mint8signed m1 b_dpage 0 = Some (Vint Int.zero) /\
    (exists df, Mem.load Mint32 m1 b_dflags 0 = Some (Vint df) /\ Int.and df (Int.repr 1) = Int.zero) /\
    (exists ts, Mem.load Mint32 m1 b_ts 0 = Some (Vint ts)) /\ (exists vm, Mem.load Mptr m1 (uo_mobj g) 0 = Some vm) /\
    (exists vp, Mem.load Mptr m1 b_plat 0 = Some vp /\ (vp = Vnullptr \/ exists op, vp = Vptr (uo_pool g) op));
  se_ampd_nonnull_step : forall m1 m2 t v, UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 -> UO70A1ActiveInv g m1 ->
    (exists op, Mem.load Mptr m1 b_plat 0 = Some (Vptr (uo_pool g) op)) ->
    eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m2 v ->
    UO70Hygiene8 g m2 /\ UO70GlobalBoundsInv g m2 /\ UO70A1ActiveInv g m2;
  se_uto_unto_step : forall m1 m2 t v, UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 -> UO70A1ActiveInv g m1 ->
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_terrain_objects) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_non_terrain_objects) nil t m2 v) ->
    UO70Hygiene8 g m2 /\ UO70GlobalBoundsInv g m2 /\ UO70A1ActiveInv g m2
}.

Theorem op_full70_remaining_7_update_objects_partition_and_frame :
  forall lp g b_ts b_dpage b_dflags b_plat m_in m' t vres, jrb_linked_full_70 lp -> UO70GlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (uo_save g) (uo_bm g) (uo_pool g) ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    Genv.find_symbol (globalenv lp) debug._sDebugPage = Some b_dpage ->
    Genv.find_symbol (globalenv lp) debug._gDebugInfoFlags = Some b_dflags ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat ->
    UO70MinimalDynamicSeamExt lp g b_ts b_dpage b_dflags b_plat -> UO70Hygiene8 g m_in -> UO70GlobalBoundsInv g m_in -> UO70A1ActiveInv g m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    UO70A1ActiveInv g m' /\ UO70GlobalBoundsInv g m'.
Proof.
  intros lp g b_ts b_dpage b_dflags b_plat m_in m' t vres H70 [Hpm _] Habi Sts0 Sdp Sdf Splat Hse Hhy0 Hb0 Ha0 Hfc.
  destruct (op_full70_update_objects_7phases lp m_in t m' vres H70 Hfc) as (b_cc & b_ts1 & b_r1 & b_r2 & b_cam & b_ol & b_cnt & b_prev & Sts & Sr1 & Sr2 & Scam & Sol & Scnt & Sprev & [tr]).
  rewrite Sts0 in Sts; injection Sts as <-; destruct (op_full70_rs_blocks_and_camcoll_disj lp (uo_to_po g) b_ts b_r1 b_r2 b_ol b_prev Hpm Sts0 Sr1 Sr2 Sol Sprev) as [Hdisj Hcamd].
  pose proof (se_glue_noblk _ _ _ _ _ _ Hse b_cc b_r1 b_r2 b_ol b_prev) as Hgn; destruct Hpm as (_ & Sbm & _ & Smobj & Spool & Ssv & _ & _ & _ & _ & _ & Ssfn & Scrs & Slvl & Sarea & Scam2 & _ & _ & _).
  change object_list_processor._gCheckingSurfaceCollisionsForCamera with surface_collision._gCheckingSurfaceCollisionsForCamera in Scam; rewrite Scam in Scam2; injection Scam2 as ->; destruct tr.
  assert (Hpd : uo_pool g <> b_ts /\ uo_pool g <> b_r1 /\ uo_pool g <> b_r2 /\ uo_pool g <> b_ol /\ uo_pool g <> b_prev /\ uo_pool g <> uo_camcoll g)
    by (repeat split; (eapply Genv.global_addresses_distinct; [| exact Spool | eassumption]; apply Pos.eqb_neq; vm_compute; reflexivity)).
  assert (Hne_cc : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> b <> b_cc)
    by (intros b Hin E; subst b; destruct Hhy0 as [Hh0 [Hvp0 _]]; destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; try (subst; exact (uo_cc_fresh Hvp0)); exact (uo_cc_fresh (proj1 (Hh0 b_cc ltac:(subst; cbn; tauto))))).
  assert (Hstep_unch : forall (P : block -> Z -> Prop) m1 m2, Mem.unchanged_on P m1 m2 ->
    (forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> forall o, P b o) ->
    (forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> mem_no_blk_ptr b m2) ->
    UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 -> UO70A1ActiveInv g m1 -> UO70Hygiene8 g m2 /\ UO70GlobalBoundsInv g m2 /\ UO70A1ActiveInv g m2).
  { intros P m1 m2 Hu HP Hnb8 [Hhp1 [Hvp1 _]] Hb1 Ha1; destruct (po_unch_nonblk_preserves_hyg (uo_to_po g) m1 m2 P (fun b Hin => HP b ltac:(cbn in Hin |- *; tauto)) Hu Hhp1) as [Hu7 Hvb7].
    assert (Hup : Mem.unchanged_on (fun b _ => b = uo_pool g) m1 m2) by (eapply Mem.unchanged_on_implies; [exact Hu | intros bx o -> _; exact (HP (uo_pool g) ltac:(cbn; tauto) o)]).
    split; [split; [intros bx Hin; exact (conj (Hvb7 bx Hin) (Hnb8 bx ltac:(cbn in Hin |- *; tauto))) | exact (conj (Mem.valid_block_unchanged_on _ _ _ _ Hup Hvp1) (Hnb8 (uo_pool g) ltac:(cbn; tauto)))]
    | split; [exact (po_unch7_preserves_bounds (uo_to_po g) m1 m2 Hhp1 Hu7 Hb1) | eapply uo70_unch7_preserves_a1_ext; [exact Hhp1 | exact Hu7 | intros oo ist _ List; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hup (fun _ _ => eq_refl) List) | exact Ha1]] ]. }
  assert (Hstep_cc : forall m1 m2, Mem.unchanged_on (fun b _ => b <> b_cc) m1 m2 -> UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 -> UO70A1ActiveInv g m1 -> UO70Hygiene8 g m2 /\ UO70GlobalBoundsInv g m2 /\ UO70A1ActiveInv g m2)
    by (intros m1 m2 Hu Hh1; exact (Hstep_unch _ m1 m2 Hu (fun b Hin _ => Hne_cc b Hin) (Hgn m1 m2 (or_intror (or_intror (or_introl Hu))) Hh1) Hh1)).
  assert (Hsym_of : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g] ->
    exists id0, In id0 po_protected_7 /\ Genv.find_symbol (globalenv lp) id0 = Some b /\ (b <> uo_camcoll g -> In id0 po_protected_6))
    by (intros b [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; [exists object_list_processor._gMarioStates | exists save_file._gSaveBuffer | exists area._gCurrSaveFileNum | exists area._gCurrCourseNum | exists area._gCurrLevelNum | exists area._gCurrAreaIndex | exists surface_collision._gCheckingSurfaceCollisionsForCamera];
        (split; [unfold po_protected_7; cbn [In]; repeat first [left; reflexivity | right] | split; [assumption | intro Hn; try (exfalso; exact (Hn eq_refl)); unfold po_protected_6; cbn [In]; repeat first [left; reflexivity | right]]])).
  assert (Hstep_cl : forall m1 m2 t0 v0,
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal debug.f_reset_debug_objectinfo) nil t0 m2 v0 \/ eval_funcall function_entry2 (globalenv lp) m1 (Internal surface_load.f_clear_dynamic_surfaces) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_collision.f_detect_object_collisions) nil t0 m2 v0 \/ eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_unload_deactivated_objects) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_update_mario_platform) nil t0 m2 v0) ->
    UO70Hygiene8 g m1 -> UO70GlobalBoundsInv g m1 -> UO70A1ActiveInv g m1 -> UO70Hygiene8 g m2 /\ UO70GlobalBoundsInv g m2 /\ UO70A1ActiveInv g m2).
  { intros m1 m2 t0 v0 Hcall [Hhp1 [Hvp1 Hnp1]] Hb1 Ha1.
    assert (Hall : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g] -> Mem.valid_block m2 b /\ mem_no_blk_ptr b m2 /\ Mem.unchanged_on (fun bx _ => bx = b) m1 m2)
      by (intros b Hin; destruct (Hsym_of b Hin) as (id0 & Hid7 & Hs0 & Hid6); destruct (Hhp1 b Hin) as [Hv1 Hn1]; destruct Hcall as [Hc|[Hc|[Hc|[Hc|Hc]]]];
          [ exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_introl (conj Hid7 Hc)))
          | exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_introl (conj Hid7 Hc))))
          | exact (op_full70_doc_preserves_blocks lp (uo_save g) (uo_bm g) (uo_pool g) id0 b m1 t0 m2 v0 H70 Habi Hs0 Hid7 Hv1 Hn1 Hc)
          | exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_intror (or_introl (conj Hid7 Hc)))))
          | destruct (peq b (uo_camcoll g)) as [-> | Hnc]; [exact (op_full70_ump_preserves_camcoll lp (uo_camcoll g) m1 t0 m2 v0 H70 Scam Hv1 Hn1 Hc) | exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_intror (or_intror (conj (Hid6 Hnc) Hc)))))] ]).
    assert (Hpool2 : Mem.valid_block m2 (uo_pool g) /\ mem_no_blk_ptr (uo_pool g) m2 /\ (forall oo ist, Mem.load Mptr m1 (uo_bm g) 136 = Some (Vptr (uo_pool g) oo) -> Mem.load Mint32 m1 (uo_pool g) (Ptrofs.unsigned oo + 308) = Some (Vint ist) -> Mem.load Mint32 m2 (uo_pool g) (Ptrofs.unsigned oo + 308) = Some (Vint ist)))
      by (destruct Hcall as [Hc|[Hc|[Hc|[Hc|Hc]]]];
          [ destruct (op_full70_rdo_cds_preserve_pool lp (uo_pool g) m1 t0 m2 v0 H70 Spool Hvp1 Hnp1 (or_introl Hc)) as (Vp & Np & Up); exact (conj Vp (conj Np (fun oo ist _ L => Mem.load_unchanged_on _ _ _ _ _ _ _ Up (fun _ _ => eq_refl) L)))
          | destruct (op_full70_rdo_cds_preserve_pool lp (uo_pool g) m1 t0 m2 v0 H70 Spool Hvp1 Hnp1 (or_intror Hc)) as (Vp & Np & Up); exact (conj Vp (conj Np (fun oo ist _ L => Mem.load_unchanged_on _ _ _ _ _ _ _ Up (fun _ _ => eq_refl) L)))
          | exact (se_doc_udo_ump_pool _ _ _ _ _ _ Hse m1 m2 t0 v0 (conj Hhp1 (conj Hvp1 Hnp1)) (or_introl Hc))
          | exact (se_doc_udo_ump_pool _ _ _ _ _ _ Hse m1 m2 t0 v0 (conj Hhp1 (conj Hvp1 Hnp1)) (or_intror (or_introl Hc)))
          | exact (se_doc_udo_ump_pool _ _ _ _ _ _ Hse m1 m2 t0 v0 (conj Hhp1 (conj Hvp1 Hnp1)) (or_intror (or_intror Hc))) ]).
    destruct Hpool2 as (Hvp2 & Hnp2 & Hist2); assert (Hu7 : POUnch7 (uo_to_po g) m1 m2) by (intros b Hin; exact (proj2 (proj2 (Hall b Hin)))).
    exact (conj (conj (fun b Hin => conj (proj1 (Hall b Hin)) (proj1 (proj2 (Hall b Hin)))) (conj Hvp2 Hnp2)) (conj (po_unch7_preserves_bounds (uo_to_po g) m1 m2 Hhp1 Hu7 Hb1) (uo70_unch7_preserves_a1_ext g m1 m2 Hhp1 Hu7 Hist2 Ha1))). }
  assert (Hcam : UO70Hygiene8 g uo_m_cam /\ UO70GlobalBoundsInv g uo_m_cam /\ UO70A1ActiveInv g uo_m_cam).
  { pose proof (Hgn m_in uo_m_cam (or_introl uo_pre_unch) Hhy0) as Hnb8; destruct Hhy0 as [Hhp0 [Hvp0 _]].
    assert (Hu6 : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_pool g] -> Mem.unchanged_on (fun bx _ => bx = b) m_in uo_m_cam)
      by (intros b Hin; eapply Mem.unchanged_on_implies; [exact uo_pre_unch | intros bx _ -> _; destruct (peq b (uo_pool g)) as [-> | Hnp];
          [ destruct Hpd as (A&B&C&_&_&D); exact (conj (Hne_cc (uo_pool g) ltac:(cbn; tauto)) (conj A (conj B (conj C D))))
          | assert (Hin6 : In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g]) by (cbn in Hin |- *; intuition congruence);
            destruct (Hdisj b ltac:(cbn in Hin6 |- *; tauto)) as (A&B&C&_); exact (conj (Hne_cc b ltac:(cbn in Hin6 |- *; tauto)) (conj A (conj B (conj C (Hcamd b Hin6))))) ] ]).
    assert (Hld6 : forall ch b o, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g] -> Mem.load ch uo_m_cam b o = Mem.load ch m_in b o)
      by (intros ch b o Hin; exact (po_unch_load_eq ch b o m_in uo_m_cam (proj1 (Hhp0 b ltac:(cbn in Hin |- *; tauto))) (Hu6 b ltac:(cbn in Hin |- *; tauto)))).
    split; [split; [intros bx Hin; exact (conj (Mem.valid_block_unchanged_on _ _ _ _ uo_pre_unch (proj1 (Hhp0 bx Hin))) (Hnb8 bx ltac:(cbn in Hin |- *; tauto))) | exact (conj (Mem.valid_block_unchanged_on _ _ _ _ uo_pre_unch Hvp0) (Hnb8 (uo_pool g) ltac:(cbn; tauto)))] | split ];
    [ destruct Hb0 as ((sfn & Ls & Hs) & (crs & lvl & Lc & Ll & Hc & Hiff) & _ & Hmc); repeat split; [exists sfn; rewrite Hld6 by (cbn; tauto); exact (conj Ls Hs) | exists crs, lvl; rewrite !Hld6 by (cbn; tauto); exact (conj Lc (conj Ll (conj Hc Hiff))) | exact uo_cam_s8 | intros aidx La Lcr; rewrite Hld6 in La, Lcr by (cbn; tauto); rewrite Hld6 by (cbn; tauto); exact (Hmc aidx La Lcr)]
    | intros Lc2 La2; rewrite Hld6 in Lc2, La2 by (cbn; tauto); destruct (Ha0 Lc2 La2) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bo & oo & ist & Lmobj & -> & N1 & N2 & N3 & List & Hist0) & (s & Hsm & Hinv)); repeat split;
      [exists act; rewrite Hld6 by (cbn; tauto); exact (conj Lact HR) | exists py; rewrite Hld6 by (cbn; tauto); exact (conj Lpy Hpy) | exists (uo_pool g), oo, ist; rewrite Hld6 by (cbn; tauto); repeat split; try reflexivity; try assumption; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ (Hu6 (uo_pool g) ltac:(cbn; tauto)) (fun _ _ => eq_refl) List) | exact (po_unch_bm_save_preserves_unified (uo_to_po g) m_in uo_m_cam s Hsm (Hu6 (uo_bm g) ltac:(cbn; tauto)) (Hu6 (uo_save g) ltac:(cbn; tauto)) Hinv)] ]. }
  destruct Hcam as (Hh_c & Hb_c & Ha_c); destruct (Hstep_cl _ _ _ _ (or_introl uo_rdo) Hh_c Hb_c Ha_c) as (Hh_r & Hb_r & Ha_r).
  assert (HP_ol : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> forall o : Z, b <> b_cc /\ b <> b_ol) by (intros b Hin _; split; [exact (Hne_cc b Hin) | destruct (peq b (uo_pool g)) as [-> | Hnp]; [exact (proj1 (proj2 (proj2 (proj2 Hpd)))) | destruct (Hdisj b ltac:(cbn in Hin |- *; intuition congruence)) as (_&_&_&D&_); exact D]]).
  destruct (Hstep_unch _ _ _ uo_ol_unch HP_ol (Hgn _ _ (or_intror (or_introl uo_ol_unch)) Hh_r) Hh_r Hb_r Ha_r) as (Hh_p & Hb_p & Ha_p).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_introl uo_p1_cds)) Hh_p Hb_p Ha_p) as (Hh1 & Hb1 & Ha1); destruct (Hstep_cc _ _ uo_c1_unch Hh1 Hb1 Ha1) as (Hh1c & Hb1c & Ha1c).
  destruct (se_uto_unto_step _ _ _ _ _ _ Hse _ _ _ _ Hh1c Hb1c Ha1c (or_introl uo_p2_uto)) as (Hh2 & Hb2 & Ha2).
  assert (H3 : UO70Hygiene8 g uo_m3 /\ UO70GlobalBoundsInv g uo_m3 /\ UO70A1ActiveInv g uo_m3)
    by (destruct (se_dbg_and_plat _ _ _ _ _ _ Hse _ Hh2 Hb2) as (_ & _ & [ts Lts] & [vm Lvm] & vp & Lvp & [-> | [op ->]]);
        [destruct (op_full70_ampd_null_noop lp b_plat b_ts (uo_mobj g) _ Vnullptr ts vm _ _ _ Splat Sts0 Smobj Lvp Lts Lvm (or_introl eq_refl) uo_p3_ampd) as [-> _]; exact (conj Hh2 (conj Hb2 Ha2)) | exact (se_ampd_nonnull_step _ _ _ _ _ _ Hse _ _ _ _ Hh2 Hb2 Ha2 (ex_intro _ op Lvp) uo_p3_ampd)]).
  destruct H3 as (Hh3 & Hb3 & Ha3); destruct (Hstep_cc _ _ uo_c3_unch Hh3 Hb3 Ha3) as (Hh3c & Hb3c & Ha3c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_introl uo_p4_doc))) Hh3c Hb3c Ha3c) as (Hh4 & Hb4 & Ha4); destruct (Hstep_cc _ _ uo_c4_unch Hh4 Hb4 Ha4) as (Hh4c & Hb4c & Ha4c).
  destruct (se_uto_unto_step _ _ _ _ _ _ Hse _ _ _ _ Hh4c Hb4c Ha4c (or_intror uo_p5_unto)) as (Hh5 & Hb5 & Ha5); destruct (Hstep_cc _ _ uo_c5_unch Hh5 Hb5 Ha5) as (Hh5c & Hb5c & Ha5c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_intror (or_introl uo_p6_udo)))) Hh5c Hb5c Ha5c) as (Hh6 & Hb6 & Ha6); destruct (Hstep_cc _ _ uo_c6_unch Hh6 Hb6 Ha6) as (Hh6c & Hb6c & Ha6c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_intror (or_intror uo_p7_ump)))) Hh6c Hb6c Ha6c) as (Hh7 & Hb7 & Ha7); destruct (Hstep_cc _ _ uo_c7_unch Hh7 Hb7 Ha7) as (Hh7c & Hb7c & Ha7c).
  destruct (se_dbg_and_plat _ _ _ _ _ _ Hse _ Hh7c Hb7c) as (Ldp & (df & Ldf & Hz) & _); destruct (op_full70_try_print_debug_noop lp b_dpage b_dflags df _ _ _ _ H70 Sdp Sdf Ldp Ldf Hz uo_dbg) as [Edbg _]; rewrite Edbg in *.
  assert (HP_end : forall b, In b [uo_bm g; uo_save g; uo_sfn g; uo_crs g; uo_lvl g; uo_area g; uo_camcoll g; uo_pool g] -> forall o : Z, b <> b_ts /\ b <> b_prev) by (intros b Hin _; destruct (peq b (uo_pool g)) as [-> | Hnp]; [exact (conj (proj1 Hpd) (proj1 (proj2 (proj2 (proj2 (proj2 Hpd)))))) | destruct (Hdisj b ltac:(cbn in Hin |- *; intuition congruence)) as (A&_&_&_&E); exact (conj A E)]).
  destruct (Hstep_unch _ _ _ uo_end_unch HP_end (Hgn _ _ (or_intror (or_intror (or_intror uo_end_unch))) Hh7c) Hh7c Hb7c Ha7c) as (Hhe & Hbe & Hae).
  destruct (Hstep_cc _ _ uo_fr_unch Hhe Hbe Hae) as (_ & Hbf & Haf); exact (conj Haf Hbf).
Qed.

(* 4. Direct `Remaining_8` Theorem (All 16 `JRBTopFrameInv` Fields + `UO70RO4Hygiene`) *)

Theorem op_full70_remaining_8_update_objects_step :
  forall lp g m_init m_in m' eep eep' addr t vres,
    jrb_linked_full_70 lp -> UO70GlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (uo_save g) (uo_bm g) (uo_pool g) ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    save_file_all40_70_raw_leaf_hyp lp (uo_save g) (uo_ew g) ->
    UO70Full70SaveCollapseHyp lp g m_init -> UO70UpdateObjectsPartitionAndFrameHyp lp g ->
    UO70TopFrameInv (globalenv lp) g m_init m_in eep addr -> UO70RO4Hygiene g m_in -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    UO70TopFrameInv (globalenv lp) g m_init m' eep' addr /\ UO70RO4Hygiene g m'.
Proof.
  intros lp g m_init m_in m' eep eep' addr t vres H70 [Hpm Sew] Habi Hinit Hleaf Hcol Hpart Hinv Hro4 Htr Hfc.
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._update_objects object_list_processor.f_update_objects (po70_LO_olp lp H70) ltac:(vm_compute; reflexivity)) as [b_uo [Suo Fuo]].
  rewrite Genv.find_funct_find_funct_ptr in Fuo.
  assert (Hne_ew : b_uo <> uo_ew g) by (eapply Genv.global_addresses_distinct; [| exact Suo | exact Sew]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hva : forall bx, Forall (spec_val_no_blk bx) [Vint Int.zero]) by (intro; constructor; [exact I | constructor]).
  destruct (Hcol Hleaf b_uo _ [Vint Int.zero] m_in m' eep eep' addr t vres Fuo Hne_ew Hinv Htr (Hva _) (Hva _) (Hva _) (Hva _) Hfc)
    as (Vsv & Nsv & _ & Vcl & Ncl & _ & Vsf & Nsf & _ & Vew & New & _ & Hram & Heep).
  destruct Hpm as (Sgm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ssin & _ & _ & _ & _ & _ & Stcrs & Stint & Stls).
  destruct (op_full70_preserves_gsine lp (uo_save g) (uo_bm g) (uo_pool g) (uo_sin g) b_uo _ m_in [Vint Int.zero] t m' vres H70 Habi Ssin Fuo Hfc (uo_tfi_vb_sin _ _ _ _ _ _ Hinv) (uo_tfi_nb_sin _ _ _ _ _ _ Hinv) (Hva _)) as (Vsin & Nsin & _ & Husin).
  destruct (full70_ro4_init_and_eval_funcall_preserved lp (uo_save g) (uo_bm g) (uo_pool g) (uo_gm g) (uo_tbl_crs g) (uo_tbl_int g) (uo_tbl_ls g) m_init H70 Habi Sgm Stcrs Stint Stls Hinit) as [_ Hro4_step].
  assert (Hro4_all : forall b0, In b0 [uo_gm g; uo_tbl_crs g; uo_tbl_int g; uo_tbl_ls g] -> (Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\ Mem.unchanged_on (fun bx _ => bx = b0) m_in m')
    by (intros b0 Hin; destruct (Hro4_step b0 Hin b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc (Hro4 b0 Hin) (Hva _)) as (Hr & _ & Hu); exact (conj Hr Hu)).
  assert (Hro5_step : Mem.unchanged_on (fun b _ => b = uo_gm g \/ b = uo_sin g \/ b = uo_tbl_crs g \/ b = uo_tbl_int g \/ b = uo_tbl_ls g) m_in m').
  { refine (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Husin) _ _);
    [ intros b o k p H5 Hvb; destruct (peq b (uo_sin g)) as [-> | Hns]; [exact (Mem.unchanged_on_perm _ _ _ Husin _ o k p eq_refl Hvb) | exact (Mem.unchanged_on_perm _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o k p eq_refl Hvb)]
    | intros b o H5 Hpm0; destruct (peq b (uo_sin g)) as [-> | Hns]; [exact (Mem.unchanged_on_contents _ _ _ Husin _ o eq_refl Hpm0) | exact (Mem.unchanged_on_contents _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o eq_refl Hpm0)] ]. }
  destruct (Hpart m_in m' t vres (uo_tfi_bounds _ _ _ _ _ _ Hinv) (uo_tfi_a1_active _ _ _ _ _ _ Hinv) Hfc) as [Ha1' Hbnd'].
  split; [constructor; try assumption; [exact (Mem.unchanged_on_trans _ _ _ _ (uo_tfi_ro_tables _ _ _ _ _ _ Hinv) Hro5_step) | exact (uo_tfi_addr _ _ _ _ _ _ Hinv)]
         | intros b0 Hin; exact (proj1 (Hro4_all b0 Hin))].
Qed.

(* 5. Master Non-Vacuity & Full 70-TU Audit Certificate *)

Theorem op_top_updobj_full70_certified :
  (jrb_script_area_indices = Some [1; 2]) /\
  (match jrb_a2_script_objs with Some os => forallb (fun o => negb (so_bp1 o =? 2) && negb (Int.signed (star_index_of (Int.repr (so_param o))) =? 2)) os | None => false end = true) /\
  (forallb (fun q => forallb (fun f => stmt_pv debug._sDebugPage (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true) /\
  (forallb (fun q => forallb (fun f => stmt_table_ro object_list_processor._sObjectListUpdateOrder (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true) /\
  (var_writers_70 area._gCurrAreaIndex = [("area"%string, area._load_area); ("level_script"%string, level_script._level_cmd_get_or_set_var)]).
Proof.
  destruct jrb_a2_zero_star3_objects as (Ha2 & _); destruct uo70_debug_and_update_order_static_audits as (_ & Hdp & Hord & _);
  destruct op_top_partition_and_objs_audit_bundle as (Harea & _);
  exact (conj jrb_script_areas_exact (conj Ha2 (conj Hdp (conj Hord Harea)))).
Qed.
