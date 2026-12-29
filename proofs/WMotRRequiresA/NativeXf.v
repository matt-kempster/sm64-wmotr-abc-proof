(* kept: for the turn row of bhvHidden1UpInPoleSpawner (TurnRow.turn_nt), which calls spawn_object_relative;
   the rest of that proof, without the child height, is in git b0887cb7 (NativeOwn2.hid_good). *)
(* ======================================================================= *)
(* NativeXf.v -- what spawn_object_relative calls (GOAL 2 objects).        *)
(*   Section XF   obj_build_relative_transform on one slot: its stores are  *)
(*                floats into the slot's transform (540..604) and position  *)
(*                (160..172) and into its own locals; any memory predicate  *)
(*                those stores keep is kept                                 *)
(*   so_join      its first two calls are one run of spawn_object           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily ObjSelf NvTab
  ObjInv ObjCensus SpawnRow StepFree PreKeep SlotHole PostKeep NativeSweep NativeSpawn NativeBulk NativeRun NativeOwn.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead CtrTov LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module MU := SM64.Generated.math_util.
Module OH := SM64.Generated.object_helpers.

(* the slot bytes these bodies store floats into *)
Definition XR (d : Z) : Prop := 540 <= d /\ d + 4 <= 604 \/ 160 <= d /\ d + 4 <= 172.

Section XF.
  Variable ge : genv.
  Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables (Ob : block) (oo : Z).
  Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
  Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
  Hypothesis Fbld : is_fn ge OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
  Hypothesis Ftrl : is_fn ge OH._obj_translate_local OH.f_obj_translate_local.
  Variables (K : mem -> Prop) (NEW : block -> Prop).
  Hypothesis Kst : forall m z v m1, K m -> XR (z - oo) -> Mem.store Mfloat32 m Ob z v = Some m1 -> K m1.
  Hypothesis Klo : forall m ch b z v m1, K m -> NEW b -> Mem.store ch m b z v = Some m1 -> K m1.
  Hypothesis Kal : forall m lo hi m1 b, K m -> Mem.alloc m lo hi = (m1, b) -> K m1 /\ NEW b.
  Hypothesis Kfr : forall m b lo hi m1, K m -> NEW b -> Mem.free m b lo hi = Some m1 -> K m1.

  Lemma k_frees : forall l m m', Forall (fun x => NEW (fst (fst x))) l -> Mem.free_list m l = Some m' -> K m -> K m'.
  Proof using Kfr.
    induction l as [| [[b lo] hi] l IH]; intros m m' F H Hk; cbn [Mem.free_list] in H; [ injection H as <-; exact Hk | ].
    inversion F as [ | x l' H1 H2 ]; subst. destruct (Mem.free m b lo hi) as [m1 |] eqn:E; [ | discriminate H ].
    exact (IH m1 m' H2 H (Kfr _ _ _ _ _ Hk H1 E)).
  Qed.

  Ltac cadg := repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
  Ltac cadh S := repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b) in S; cbn [Z.add Pos.add Pos.succ] in S end.
  (* one store whose value is not looked at *)
  Ltac ksto := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; cadh S; ofs S; evs;
    match type of S with Mem.store ?ch ?m ?b ?z ?v = Some m1 => match goal with H : K m |- _ =>
      let H1 := fresh "HK" in assert (H1 : K m1) by (first [ refine (Kst m z v m1 H _ S); unfold XR; lia | refine (Klo m ch b z v m1 H _ S); assumption ]);
      clear S H end end.
  Ltac kasg := strt; cadg; evs; stp; cadg; (split; [ reflexivity | ]); evs; anyl; ksto.

  Lemma rot_k : forall m t m' vr tb to rb ro, K m ->
    eval_funcall function_entry2 ge m (Internal MU.f_mtxf_rotate_zxy_and_translate) [Vptr Ob (Ptrofs.repr (oo + 540)); Vptr tb to; Vptr rb ro] t m' vr -> K m'.
  Proof using Hcenv Hoo Kst.
    clear Klo Kal Kfr. intros m t m' vr tb to rb ro HK H. fstart MU.f_mtxf_rotate_zxy_and_translate.
    do 16 (strt; stp; (split; [ reflexivity | ]); evs; anyl;
      let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; evs;
      match type of S with Mem.store _ ?m0 _ ?z ?v = Some m1 => match goal with H0 : K m0 |- _ =>
        let H1 := fresh "HK" in assert (H1 : K m1) by (refine (Kst m0 z v m1 H0 _ S); unfold XR; lia); clear S H0 end end).
    unfold Post; evs. assumption.
  Qed.

  Lemma bld_k : forall m t m' vr v1 v2, K m ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle) [Vptr Ob (Ptrofs.repr oo); v1; v2] t m' vr -> K m'.
  Proof using Hcenv Hoo Frot Kst Klo Kal Kfr.
    intros m t m' vr v1 v2 HK H. pose proof rot_k as RK. fstartv OH.f_obj_build_transform_from_pos_and_angle.
    match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b') |- _ =>
      destruct (Kal _ _ _ _ _ HK A1) as (Ka & Na); destruct (Kal _ _ _ _ _ Ka A2) as (Kb & Nb); clear HK Ka A1 A2 end.
    do 6 kasg.
    strt. stp. repeat first [ pcast | rewrite padd_repr ].
    intros vr0 m5 (b & fd & t0 & F1 & F2 & EV). rewrite (Frot _ _ F1 F2) in EV. clear F1 F2 b fd.
    apply RK in EV; [ | assumption ].
    unfold Post; evs. intros mf Hf. refine (k_frees _ _ _ _ Hf EV).
    apply Forall_forall. intros x I. vm_compute in I. repeat match type of I with _ \/ _ => destruct I as [<- | I]; [ cbn [fst]; assumption | ] | False => destruct I end.
  Qed.

  Lemma trl_k : forall m t m' vr, K m ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_translate_local) [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 44)] t m' vr -> K m'.
  Proof using Hcenv Hoo Kst.
    clear Klo Kal Kfr. intros m t m' vr HK H. fstart OH.f_obj_translate_local.
    do 3 (strt; cadg; evs; stp; cadg; (split; [ reflexivity | ]); evs; anyl;
      let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; cadh S; ofs S; evs;
      match type of S with Mem.store _ ?m0 _ ?z ?v = Some m1 => match goal with H0 : K m0 |- _ =>
        let H1 := fresh "HK" in assert (H1 : K m1) by (refine (Kst m0 z v m1 H0 _ S); unfold XR; lia); clear S H0 end end).
    unfold Post; evs. assumption.
  Qed.

  Lemma brt_k : forall m t m' vr, K m ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_relative_transform) [Vptr Ob (Ptrofs.repr oo)] t m' vr -> K m'.
  Proof using Hcenv Hoo Frot Fbld Ftrl Kst Klo Kal Kfr.
    intros m t m' vr HK H. pose proof bld_k as BK. pose proof trl_k as TK. fstart OH.f_obj_build_relative_transform.
    stp. stp. repeat pcast. callee Fbld m1 E1. apply BK in E1; [ | exact HK ]. evs.
    stp. repeat pcast.
    callee Ftrl m2 E2. rewrite !sext_small in E2 by lia. unfold Post; evs. exact (TK _ _ _ _ E1 E2).
  Qed.
  (* the slot argument is a pointer *)
  Ltac goi := repeat first [ exact I | stp | progress evs | (let E := fresh "E" in intros E; discriminate E) | (apply cst_any; intro) | lazymatch goal with |- forall (_ : val) (_ : mem), _ => fail | |- forall _ : val, _ => intro end ].
  Lemma bld_np : forall m v v1 v2 t m' vr, (forall b o, v <> Vptr b o) ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle) [v; v1; v2] t m' vr -> False.
  Proof using Hcenv.
    intros m v v1 v2 t m' vr N H. destruct v; [ .. | exact (N _ _ eq_refl) ]; (fstartv OH.f_obj_build_transform_from_pos_and_angle; goi).
  Qed.
  Lemma brt_np : forall m v t m' vr, (forall b o, v <> Vptr b o) ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_relative_transform) [v] t m' vr -> False.
  Proof using Hcenv Fbld.
    intros m v t m' vr N H. pose proof bld_np as BN. destruct v; [ .. | exact (N _ _ eq_refl) ]; clear N;
      (fstart OH.f_obj_build_relative_transform; goi; (callee Fbld m1 E1; exfalso; eapply BN; [ | exact E1 ]; discriminate)).
  Qed.
End XF.

(* the first two calls of spawn_object_relative are spawn_object's run *)
Lemma cast_pp : forall v t1 a1 t2 a2 m w, sem_cast v (Tpointer t1 a1) (Tpointer t2 a2) m = Some w ->
  w = v /\ forall m', sem_cast v (Tpointer t1 a1) (Tpointer t2 a2) m' = Some v.
Proof. intros v t1 a1 t2 a2 m w H. destruct v; vm_compute in H; first [ discriminate H | injection H as <-; split; [ reflexivity | intros m'; vm_compute; reflexivity ] ]. Qed.
Definition TO := Tstruct OH._Object noattr.
Definition SOO := Evar OH._spawn_object_at_origin (Tfunction (tptr TO :: tint :: tuint :: tptr tuint :: nil) (tptr TO) cc_default).
Definition CPA := Evar OH._obj_copy_pos_and_angle (Tfunction (tptr TO :: tptr TO :: nil) tvoid cc_default).
Definition SOA := [Etempvar OH._parent (tptr TO); Econst_int (Int.repr 0) tint; Etempvar OH._model tint; Etempvar OH._behavior (tptr tuint)].
Definition REL_REST : statement := match fn_body OH.f_spawn_object_relative with Ssequence _ (Ssequence _ s) => s | _ => Sskip end.
Lemma rel_body : fn_body OH.f_spawn_object_relative =
  Ssequence (Ssequence (Scall (Some OH._t'1) SOO SOA) (Sset OH._obj (Etempvar OH._t'1 (tptr TO))))
    (Ssequence (Scall None CPA [Etempvar OH._obj (tptr TO); Etempvar OH._parent (tptr TO)]) REL_REST).
Proof. reflexivity. Qed.
Lemma so_body : fn_body OH.f_spawn_object =
  Ssequence (Ssequence (Scall (Some OH._t'1) SOO SOA) (Sset OH._obj (Etempvar OH._t'1 (tptr TO))))
    (Ssequence (Scall None CPA [Etempvar OH._obj (tptr TO); Etempvar OH._parent (tptr TO)]) (Sreturn (Some (Etempvar OH._obj (tptr TO))))).
Proof. reflexivity. Qed.

Section SPLIT.
  Variable ge : genv.
  Notation xs := (exec_stmt function_entry2 ge).
  Notation ec := (eval_funcall function_entry2 ge).
  (* a direct call from a body without a local of that name *)
  Lemma call_dir : forall e le m oid f tys r al t le' m' out, e ! f = None ->
    xs e le m (Scall oid (Evar f (Tfunction tys r cc_default)) al) t le' m' out ->
    exists b fd vs vr, Genv.find_symbol ge f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd
      /\ type_of_fundef fd = Tfunction tys r cc_default /\ eval_exprlist ge e le m al tys vs
      /\ ec m fd vs t m' vr /\ le' = set_opttemp oid vr le /\ out = Out_normal.
  Proof using Type.
    intros e le m oid f tys r al t le' m' out Ne H. inv H.
    match goal with H : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in H; injection H as <- <- <- end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end; [ congruence | ].
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => try discriminate A | _ => idtac end.
    do 4 eexists. repeat (split; [ eassumption | ]). split; reflexivity.
  Qed.
  Lemma dir_call : forall le m oid f tys r al vs b fd t m' vr, Genv.find_symbol ge f = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> type_of_fundef fd = Tfunction tys r cc_default ->
    eval_exprlist ge empty_env le m al tys vs -> ec m fd vs t m' vr ->
    xs empty_env le m (Scall oid (Evar f (Tfunction tys r cc_default)) al) t (set_opttemp oid vr le) m' Out_normal.
  Proof using Type.
    intros le m oid f tys r al vs b fd t m' vr Sb Ff Ty Ev E. eapply exec_Scall; [ reflexivity | | exact Ev | exact Ff | exact Ty | exact E ].
    eapply eval_Elvalue; [ apply eval_Evar_global; [ apply PTree.gempty | exact Sb ] | apply deref_loc_reference; reflexivity ].
  Qed.

  (* the two calls, as one run of spawn_object *)
  Lemma so_join : forall e le m t1 le1 m1 o1 t2 le2 m2 o2 w0, e ! OH._spawn_object_at_origin = None -> e ! OH._obj_copy_pos_and_angle = None ->
    xs e le m (Scall (Some OH._t'1) SOO SOA) t1 le1 m1 o1 ->
    le1 ! OH._t'1 = Some w0 -> xs e (PTree.set OH._obj w0 le1) m1
      (Scall None CPA [Etempvar OH._obj (tptr TO); Etempvar OH._parent (tptr TO)]) t2 le2 m2 o2 ->
    exists vs1 vp v0 vm vb v t, eval_exprlist ge e le m SOA (tptr TO :: tint :: tuint :: tptr tuint :: nil) vs1
      /\ vs1 = [vp; v0; vm; vb] /\ le1 = PTree.set OH._t'1 v le /\ le2 = PTree.set OH._obj v le1 /\ o1 = Out_normal /\ o2 = Out_normal
      /\ (forall i, vm = Vint i -> ec m (Internal OH.f_spawn_object) [vp; vm; vb] t m2 v).
  Proof using Type.
    intros e le m t1 le1 m1 o1 t2 le2 m2 o2 w0 N1 N2 X1 W0 X2.
    destruct (call_dir _ _ _ _ _ _ _ _ _ _ _ _ N1 X1) as (b1 & fd1 & vs1 & v & S1 & F1 & T1 & A1 & E1 & -> & ->). clear X1.
    cbn [set_opttemp] in X2, W0. rewrite PTree.gss in W0. injection W0 as <-.
    destruct (call_dir _ _ _ _ _ _ _ _ _ _ _ _ N2 X2) as (b2 & fd2 & vs2 & w & S2 & F2 & T2 & A2 & E2 & -> & ->). clear X2.
    cbn [set_opttemp].
    pose proof A1 as A0. unfold SOA in A1. repeat match goal with A : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv A end.
    repeat match goal with A : eval_exprlist _ _ _ _ [] _ _ |- _ => inv A end.
    repeat match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end end.
    match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E; try match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end end.
    match goal with K : (PTree.set OH._obj v _) ! OH._obj = Some _ |- _ => rewrite PTree.gss in K; injection K as <- end.
    match goal with K : (PTree.set OH._obj v _) ! OH._parent = Some _ |- _ =>
      rewrite PTree.gso in K by (vm_compute; discriminate); rewrite PTree.gso in K by (vm_compute; discriminate) end.
    cbn [typeof] in *.
    repeat match goal with C : sem_cast _ (tptr _) (tptr _) _ = Some _ |- _ =>
      let Q := fresh "Q" in destruct (cast_pp _ _ _ _ _ _ _ C) as (-> & Q); clear C end.
    match goal with P1 : le ! OH._parent = Some ?p, P2 : le ! OH._parent = Some ?q |- _ => assert (E : p = q) by congruence; subst p; clear P2 | _ => idtac end.
    do 7 eexists. split; [ exact A0 | ]. split; [ reflexivity | ]. do 4 (split; [ reflexivity | ]).
    intros i Ei. subst.
    match goal with C : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ => vm_compute in C; injection C as <- end.
    eapply eval_funcall_internal with (e := empty_env).
    - apply function_entry2_intro; [ constructor | .. | constructor | reflexivity ].
      + repeat constructor; intros K; vm_compute in K; repeat destruct K as [K | K]; try discriminate K; exact K.
      + intros x y Hx Hy ->. vm_compute in Hx, Hy. repeat destruct Hx as [Hx | Hx]; repeat destruct Hy as [Hy | Hy]; subst; first [ discriminate | contradiction ].
    - rewrite so_body. eapply exec_Sseq_1.
      + eapply exec_Sseq_1; [ | apply exec_Sset; constructor; cbn [set_opttemp]; apply PTree.gss ].
        refine (dir_call _ _ (Some OH._t'1) _ _ _ _ _ _ _ _ _ _ S1 F1 T1 _ E1).
        unfold SOA. repeat (eapply eval_Econs; [ first [ apply eval_Econst_int | apply eval_Etempvar; vm_compute; reflexivity ] | cbn [typeof]; first [ solve [ auto ] | reflexivity ] | ]). apply eval_Enil.
      + eapply exec_Sseq_1; [ | apply exec_Sreturn_some; apply eval_Etempvar; cbn [set_opttemp]; apply PTree.gss ].
        refine (dir_call _ _ None _ _ _ _ _ _ _ _ _ _ S2 F2 T2 _ E2).
        eapply eval_Econs; [ apply eval_Etempvar; apply PTree.gss | cbn [typeof]; solve [ auto ] | ].
        eapply eval_Econs; [ apply eval_Etempvar; cbn [set_opttemp]; rewrite PTree.gso by (vm_compute; discriminate); rewrite PTree.gso by (vm_compute; discriminate); vm_compute; reflexivity | cbn [typeof]; solve [ auto ] | apply eval_Enil ].
    - cbn [outcome_result_value typeof]. split; [ discriminate | auto ].
    - reflexivity.
  Qed.
End SPLIT.

Lemma nvB_store_new : forall P m0 ch m b z v m', BhvStep.nvB P m0 m -> ~ Plt b (Mem.nextblock m0) ->
  Mem.store ch m b z v = Some m' -> BhvStep.nvB P m0 m'.
Proof.
  intros P m0 ch m b z v m' (A1 & A) Hn S. split.
  - intros b0 o0 kd0 p Hb. apply (iff_trans (B := Mem.perm m b0 o0 kd0 p)); [ | exact (A1 b0 o0 kd0 p Hb) ].
    split; [ apply (Mem.perm_store_2 _ _ _ _ _ _ S) | apply (Mem.perm_store_1 _ _ _ _ _ _ S) ].
  - intros b0 o0 Hb Hr. pose proof (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hr) as Hr'.
    rewrite (Mem.store_mem_contents _ _ _ _ _ _ S). rewrite PMap.gso by (intros E; subst b0; exact (Hn Hb)). exact (A b0 o0 Hb Hr').
Qed.
Lemma xr_okd : forall d, XR d -> NativeRun.okd d 4 = true.
Proof.
  intros d H. unfold NativeRun.okd. rewrite !andb_true_iff, !Z.leb_le. split; [ split; [ unfold XR in H; lia | ] | ].
  - apply forallb_forall. intros r Hr. unfold ObjFrame.XBn in Hr. cbn [In] in Hr. apply orb_true_iff. rewrite !Z.leb_le. unfold XR in H.
    repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr.
  - apply orb_true_iff. rewrite !Z.leb_le. unfold XR in H. lia.
Qed.
