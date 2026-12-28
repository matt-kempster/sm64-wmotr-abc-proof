(* ======================================================================= *)
(* NativeOwn2.v -- more natives proved by hand beside NativeRun's checker   *)
(* (GOAL 2 objects), in NativeOwn.v's form.                                 *)
(*   Section XF   obj_build_relative_transform on one slot: its stores are  *)
(*                floats into the slot's transform (540..604) and position  *)
(*                (160..172) and into its own locals; any memory predicate  *)
(*                those stores keep is kept                                 *)
(*   sor_good     spawn_object_relative: its first two calls are the run of *)
(*                spawn_object (NativeOwn.so_run)                           *)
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
    apply Forall_forall. intros x I. vm_compute in I. repeat (destruct I as [<- | I]; [ cbn [fst]; assumption | ]). destruct I.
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
    stp. stp. repeat pcast. anyl. callee Fbld m1 E1. apply BK in E1; [ | exact HK ]. evs.
    stp. repeat pcast.
    let v := fresh "v" in let E := fresh "E" in intros v E; vm_compute in E; injection E as <-.
    let v := fresh "v" in let E := fresh "E" in intros v E; vm_compute in E; injection E as <-.
    evs. callee Ftrl m2 E2. unfold Post; evs. exact (TK _ _ _ _ E1 E2).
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
    intros m v t m' vr N H. pose proof bld_np as BN. fstart OH.f_obj_build_relative_transform. stp. stp.
    intros w Cw. assert (w = v) by (destruct v; vm_compute in Cw; first [ discriminate Cw | congruence | destruct (N _ _ eq_refl) ]). subst w.
    evs. goi. callee Fbld m1 E1. destruct (BN _ _ _ _ _ _ _ N E1).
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
    refine (eval_funcall_internal _ _ m OH.f_spawn_object _ _ empty_env _ m _ _ m2 _ m2 _ _ _ _).
    - apply function_entry2_intro; [ constructor | .. | constructor | reflexivity ].
      + repeat constructor; intros K; vm_compute in K; repeat destruct K as [K | K]; try discriminate K; exact K.
      + intros x y Hx Hy ->. vm_compute in Hx, Hy. repeat destruct Hx as [Hx | Hx]; repeat destruct Hy as [Hy | Hy]; subst; first [ discriminate | contradiction ].
    - rewrite so_body. eapply exec_Sseq_1.
      + eapply exec_Sseq_1; [ | apply exec_Sset; constructor; cbn [set_opttemp]; apply PTree.gss ].
        eapply dir_call; [ exact S1 | exact F1 | exact T1 | | exact E1 ].
        unfold SOA. repeat (eapply eval_Econs; [ first [ apply eval_Econst_int | apply eval_Etempvar; vm_compute; reflexivity ] | cbn [typeof]; first [ solve [ auto ] | reflexivity ] | ]). apply eval_Enil.
      + eapply exec_Sseq_1; [ | apply exec_Sreturn_some; apply eval_Etempvar; cbn [set_opttemp]; apply PTree.gss ].
        eapply dir_call; [ exact S2 | exact F2 | exact T2 | | exact E2 ].
        eapply eval_Econs; [ apply eval_Etempvar; apply PTree.gss | cbn [typeof]; solve [ auto ] | ].
        eapply eval_Econs; [ apply eval_Etempvar; cbn [set_opttemp]; rewrite PTree.gso by (vm_compute; discriminate); rewrite PTree.gso by (vm_compute; discriminate); vm_compute; reflexivity | cbn [typeof]; solve [ auto ] | apply eval_Enil ].
    - cbn [outcome_result_value typeof]. split; [ discriminate | auto ].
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
  intros d H. unfold NativeRun.okd. repeat (apply andb_true_intro; split); try (apply Z.leb_le; unfold XR in H; lia).
  - apply forallb_forall. intros r Hr. unfold ObjFrame.XBn in Hr. cbn [In] in Hr. apply orb_true_iff. rewrite !Z.leb_le. unfold XR in H.
    repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr.
  - apply orb_true_iff. rewrite !Z.leb_le. unfold XR in H. lia.
Qed.
Import NativeRun NativeOwn.
Definition own2_sites : list NativeSweep.site :=
  [ (behavior_data._bhvHidden1UpInPoleSpawner, 3%nat, obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop) ].
Definition BRe : ident * (list kd * kd) := (OH._obj_build_relative_transform, ([KO], KA)).
Definition SRe : ident * (list kd * kd) := (OH._spawn_object_relative, ([KI; KA; KA; KA; KO; KM; KS], KO)).
Definition IPe : ident * (list kd * kd) := (OH._is_point_within_radius_of_mario, ([KA; KA; KA; KA], KI)).
Definition sor_s := Eval vm_compute in srt (SOe :: BRe :: TE) OH.f_spawn_object_relative (fst (snd SRe)).

Section KEEP2.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hce : forall id co, CE ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.

  Section ST.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis F1 : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Hypothesis Hnb : Ple (Genv.genv_next G) nb0.
  Definition J : mem -> Prop := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st.
  Notation mono := (mono lp pool k).
  Notation Good := (Good lp pool k J).
  Notation TG := (TG lp pool k J).


  Lemma ops2 : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof. eapply NativeOwn.ops; eassumption. Qed.
  Lemma te2 : TG TE.
  Proof. eapply NativeOwn.te_good; eassumption. Qed.
  Lemma chk2 : forall so si ss sp rk T s, TG T -> chk CE T so si ss sp rk s = true -> SOK lp pool k J nb0 so si ss sp rk s.
  Proof. eapply NativeOwn.chk_s; eassumption. Qed.
  Lemma fn_oh : forall f fn, (prog_defmap OH.prog) ! f = Some (Gfun (Internal fn)) -> is_fn G f fn.
  Proof. intros f fn D. exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D). Qed.

  (* a store into a block made during the run *)
  Lemma js_new : forall m ch b z v m1, J m -> Ple nb0 b -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1.
  Proof.
    intros m ch b z v m1 HJ Hb S.
    assert (N : ~ Plt b nb0) by (unfold Plt, Ple in *; lia).
    refine (js_ext lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st m m1 HJ _ _).
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i _ H. exact (N H).
    - intros g Hgn NV. refine (nvB_store_new _ _ _ _ _ _ _ _ NV _ S). unfold Plt, Ple in *; lia.
  Qed.

  Lemma brt_good : Good OH._obj_build_relative_transform [KO] KA.
  Proof.
    destruct ops2 as (O1 & O2 & _ & _ & O5 & O6). pose proof js_new as JN.
    pose proof (fn_oh OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle ltac:(vm_compute; reflexivity)) as Fb.
    pose proof (fn_oh OH._obj_translate_local OH.f_obj_translate_local ltac:(vm_compute; reflexivity)) as Ft.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) TailFoot.dm_rot) as Fr.
    pose proof (LidReal.Hcs lp H12) as Hcenv.
    intros b fd m args t m' vr Sb Ff HJ Fa E0.
    rewrite (fn_oh OH._obj_build_relative_transform OH.f_obj_build_relative_transform ltac:(vm_compute; reflexivity) b fd Sb Ff) in E0.
    inversion Fa as [ | k1 v ks1 r1 K1 R1 ]; subst. inversion R1; subst. clear Fa R1.
    assert (Q : (forall b o, v <> Vptr b o) \/ exists b o, v = Vptr b o) by (destruct v; first [ right; do 2 eexists; reflexivity | left; discriminate ]).
    destruct Q as [Q | (bp & op & ->)]; [ destruct (brt_np G Hcenv Fb _ _ _ _ _ Q E0) | ].
    destruct (K1 bp op eq_refl) as (-> & (j & Hj & ->)). pose proof (obj_rng lp pool k Hk m j Hj) as Rj.
    enough (H : J m' /\ mono m m') by (exact (conj (proj1 H) (conj (proj2 H) I))).
    refine (brt_k G Hcenv pool (j * OW.OSZ) ltac:(unfold OW.OSZ, OW.NSLOT in *; lia) Fr Fb Ft (fun m1 => J m1 /\ mono m m1) (Ple nb0) _ _ _ _
      m t m' vr (conj HJ (mono_refl lp pool k m)) E0).
    - intros ma z x mb (Ja & Ma) HX S.
      destruct (O2 ma Mfloat32 pool z x mb Ja) as (J2 & M2); [ | exact (fun _ => I) | exact S | exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)) ].
      left. exists j, (z - j * OW.OSZ). split; [ destruct Hj as [Hj | Hj]; [ left; exact Hj | right; exact (Ma j Hj) ] | ].
      split; [ reflexivity | split; [ lia | exact (xr_okd _ HX) ] ].
    - intros ma ch b0 z x mb (Ja & Ma) Hb S. destruct (JN ma ch b0 z x mb Ja Hb S) as (J2 & M2). exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)).
    - intros ma lo hi mb b0 (Ja & Ma) A. destruct (O5 ma lo hi mb b0 Ja A) as (J2 & M2 & Hb). exact (conj (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)) Hb).
    - intros ma b0 lo hi mb (Ja & Ma) Hb F. destruct (O6 ma b0 lo hi mb Ja Hb F) as (J2 & M2). exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)).
  Qed.

  Lemma sor_good : ~ In (v_s st0) ObjCensus.live12 -> Good OH._spawn_object_relative [KI; KA; KA; KA; KO; KM; KS] KO.
  Proof.
    intros N12. destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6). pose proof chk2 as CS.
    assert (SR0 : forall m args t m' vr, NS.noev lp pool st0 m -> J m -> Forall2 (fun k0 v => kval lp pool k k0 m v) [KO; KM; KS] args ->
      eval_funcall function_entry2 G m (Internal OH.f_spawn_object) args t m' vr -> J m' /\ mono m m' /\ kval lp pool k KO m' vr)
      by (eapply NativeOwn.so_run; eassumption).
    assert (HT : TG (BRe :: TE)) by exact (NativeOwn.tg_cons lp pool k st nb0 TE _ (snd BRe) te2 brt_good).
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst sor_s)) (snd (fst sor_s)) (snd sor_s) _ _ _ _
              (fn_oh OH._spawn_object_relative OH.f_spawn_object_relative ltac:(vm_compute; reflexivity)) _ _); [ vm_compute; reflexivity | ].
    intros e le m t le' m' out Ex Ee HJ HTI. rewrite rel_body in Ex.
    assert (Loc : forall x, mem_i x LV = false -> e ! x = None).
    { intros x Hx. destruct (e ! x) as [[b0 ty0] |] eqn:E; [ destruct (ee_no nb0 e x b0 ty0 Ee E Hx) | reflexivity ]. }
    inv Ex; [ | match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Y end;
         [ match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence
         | match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence ] ].
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Y end; [ | congruence ].
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end.
    match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ => inv Y end;
      [ | match goal with Y : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with X1 : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _, W : _ ! OH._t'1 = Some _, X2 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ =>
      destruct (so_join G _ _ _ _ _ _ _ _ _ _ _ _ (Loc _ ltac:(vm_compute; reflexivity)) (Loc _ ltac:(vm_compute; reflexivity)) X1 W X2)
        as (vs1 & vp & v0 & vm & vb & v & tj & Ev & -> & -> & -> & _ & _ & Run); clear X1 X2 W end.
    pose proof (argsk_ok lp go pool k Hgo Hk J O1 nb0 (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) (snd sor_s) _ Ee _ _ HJ HTI
      _ [KO; KA; KM; KS] _ _ ltac:(vm_compute; reflexivity) Ev) as Fa. clear Ev.
    inversion Fa as [ | a1 b1 l1 r1 K1 R1 ]; subst. inversion R1 as [ | a2 b2 l2 r2 _ R2 ]; subst. inversion R2 as [ | a3 b3 l3 r3 K3 R3 ]; subst.
    inversion R3 as [ | a4 b4 l4 r4 K4 _ ]; subst. clear Fa R1 R2 R3.
    pose proof K3 as (im & Em). specialize (Run im Em).
    destruct (SR0 _ _ _ _ _ (or_introl N12) HJ (Forall2_cons _ _ K1 (Forall2_cons _ _ K3 (Forall2_cons _ _ K4 (Forall2_nil _)))) Run) as (J2 & M2 & Kv).
    match goal with Y : exec_stmt _ _ _ _ _ REL_REST _ _ _ _ |- _ => rename Y into Xr end.
    destruct (CS (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) (snd sor_s) KO
                (BRe :: TE) REL_REST HT ltac:(vm_compute; reflexivity) _ _ _ _ _ _ _ Xr Ee J2) as (J3 & M3 & T3 & O).
    { refine (ti_set lp pool k _ _ _ _ _ _ _ _ true false false (ti_set lp pool k _ _ _ _ _ _ _ _ true false false (ti_mono lp pool k _ _ _ _ _ _ _ M2 HTI) _ _ _ _) _ _ _ _);
        first [ vm_compute; reflexivity | exact (fun _ => Kv) | discriminate ]. }
    exact (conj J3 (conj (mono_tr _ _ _ _ _ _ M2 M3) (conj T3 O))).
  Qed.

  Lemma hid_good : ~ In (v_s st0) ObjCensus.live12 -> Good obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop [] KA.
  Proof.
    intros N12. destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    assert (Fn : is_fn G obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop obj_behaviors.f_bhv_1up_hidden_in_pole_spawner_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12)); vm_compute; reflexivity).
    assert (Gi : Good OH._is_point_within_radius_of_mario [KA; KA; KA; KA] KI)
      by exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce TE _ _ _ _ te2
                  (fn_oh OH._is_point_within_radius_of_mario OH.f_is_point_within_radius_of_mario ltac:(vm_compute; reflexivity)) ltac:(vm_compute; reflexivity)).
    assert (HT : TG (SRe :: IPe :: TE))
      by exact (NativeOwn.tg_cons lp pool k st nb0 _ _ (snd SRe) (NativeOwn.tg_cons lp pool k st nb0 TE _ (snd IPe) te2 Gi) (sor_good N12)).
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (SRe :: IPe :: TE) _ _ _ _ HT Fn ltac:(vm_compute; reflexivity)).
  Qed.
  End ST.

  Theorem own2_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) own2_sites.
  Proof.
    eapply NativeOwn.own_gen; try eassumption. intros s i f [E | []]; injection E as <- <- <-; (split; [ vm_compute; reflexivity | ]);
      intros st Hst Es HQ F1 Hncf Hnt Hnb.
    apply (hid_good st Hst HQ F1 Hncf Hnt Hnb). intros I0. pose proof (proj2 (ObjFamily.Qfam_live12 _ _ HQ) I0) as I1. rewrite Es in I1.
    assert (B : fam_okt [] ObjCensus.live12 [] behavior_data._bhvHidden1UpInPoleSpawner = true) by (vm_compute; reflexivity).
    exact (proj1 (proj2 (fam_split _ _ _ _ B)) I1).
  Qed.
End KEEP2.
