(* kept: reusable CompCert ClightBigstep stepping and framing tactics *)
(* OpClightStepTactics.v — Lightweight reusable CompCert ClightBigstep
   stepping, expression/lvalue inversion, symbol/field resolution, and
   memory-framing helper library (0 heavy TU imports, compiles in ~1-2s).
   0 `Admitted`, 0 custom axioms, 0 warnings, <= 250L. *)
From Coq Require Import Bool ZArith List Lia.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore.

Local Open Scope Z_scope.

(* 1. Identifier & PTree Simplification *)
Ltac cl_ident_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac cl_ptree_lookup :=
  repeat first
    [ rewrite PTree.gss
    | rewrite PTree.gso by cl_ident_neq ].

(* 2. Normal-Outcome & Statement-Stepping Helpers *)
Lemma cl_set_normal : forall ge e le m id a t le' m' o,
  exec_stmt function_entry2 ge e le m (Sset id a) t le' m' o -> o = Out_normal.
Proof. intros; inv H; reflexivity. Qed.
Lemma cl_assign_normal : forall ge e le m l r t le' m' o,
  exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' o -> o = Out_normal.
Proof. intros; inv H; reflexivity. Qed.
Lemma cl_skip_normal : forall ge e le m t le' m' o,
  exec_stmt function_entry2 ge e le m Sskip t le' m' o -> o = Out_normal /\ t = E0 /\ le' = le /\ m' = m.
Proof. intros; inv H; repeat split; reflexivity. Qed.
Lemma cl_break_inv : forall ge e le m t le' m' o,
  exec_stmt function_entry2 ge e le m Sbreak t le' m' o -> o = Out_break /\ t = E0 /\ le' = le /\ m' = m.
Proof. intros; inv H; repeat split; reflexivity. Qed.

Lemma cl_seq_normal_inv : forall ge e le m s1 s2 t le' m' out,
  (forall t0 l0 m0 o0, exec_stmt function_entry2 ge e le m s1 t0 l0 m0 o0 -> o0 = Out_normal) ->
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  exists t1 t2 l1 m1,
    t = Eapp t1 t2 /\
    exec_stmt function_entry2 ge e le m s1 t1 l1 m1 Out_normal /\
    exec_stmt function_entry2 ge e l1 m1 s2 t2 le' m' out.
Proof.
  intros ge e le m s1 s2 t le' m' out Hn H; inv H.
  - eauto 8.
  - exfalso; match goal with Hne : ?o <> Out_normal, Hs : exec_stmt _ _ _ _ _ _ _ _ _ ?o |- _ =>
      exact (Hne (Hn _ _ _ _ Hs)) end.
Qed.

Lemma cl_seq_set_inv : forall ge e le m id a s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence (Sset id a) s2) t le' m' out ->
  exists v t2,
    eval_expr ge e le m a v /\
    exec_stmt function_entry2 ge e (PTree.set id v le) m s2 t2 le' m' out /\
    t = Eapp E0 t2.
Proof.
  intros ge e le m id a s2 t le' m' out H.
  destruct (cl_seq_normal_inv _ _ _ _ _ _ _ _ _ _ (cl_set_normal _ _ _ _ _ _) H) as (t1 & t2 & l1 & m1 & -> & Hs1 & Hs2).
  inv Hs1; eauto 6.
Qed.

Lemma cl_seq_assign_inv : forall ge e le m l r s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence (Sassign l r) s2) t le' m' out ->
  exists t2 m1,
    exec_stmt function_entry2 ge e le m (Sassign l r) E0 le m1 Out_normal /\
    exec_stmt function_entry2 ge e le m1 s2 t2 le' m' out /\
    t = Eapp E0 t2.
Proof.
  intros ge e le m l r s2 t le' m' out H.
  destruct (cl_seq_normal_inv _ _ _ _ _ _ _ _ _ _ (cl_assign_normal _ _ _ _ _ _) H) as (t1 & t2 & l1 & m1 & -> & Hs1 & Hs2).
  inv Hs1; eexists t2, m1; split; [econstructor; eassumption | split; [exact Hs2 | reflexivity]].
Qed.

Lemma cl_set_keep : forall ge e le m id a tid t le' m' out,
  tid <> id -> exec_stmt function_entry2 ge e le m (Sset id a) t le' m' out ->
  t = E0 /\ out = Out_normal /\ m' = m /\ le' ! tid = le ! tid.
Proof.
  intros ge e le m id a tid t le' m' out Hne H; inv H.
  repeat split; try reflexivity; rewrite PTree.gso by exact Hne; reflexivity.
Qed.

Ltac inv_fn_no_vars Hfc f :=
  inv Hfc;
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps f] in *;
  match goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inversion Hal; subst; clear Hal end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  match goal with Hbt : Some _ = Some _ |- _ => inv Hbt end.

Ltac inv_sseq H :=
  inv H;
  [| exfalso; first
       [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
       | match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs; congruence end
       | match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; congruence end ] ].

Ltac inv_sseq_norm H Hnorm :=
  let t1 := fresh "t1" in let t2 := fresh "t2" in let l1 := fresh "l1" in let m1 := fresh "m1" in
  let Ht := fresh "Ht" in let Hs1 := fresh "Hs1" in let Hs2 := fresh "Hs2" in
  destruct (cl_seq_normal_inv _ _ _ _ _ _ _ _ _ _ Hnorm H) as (t1 & t2 & l1 & m1 & Ht & Hs1 & Hs2).

Ltac inv_sset H := inv H.
Ltac inv_sassign H := inv H.
Ltac inv_scall H := inv H.
Ltac inv_sifthenelse H := inv H.
Ltac inv_sreturn H := inv H.
Ltac inv_sbreak H := apply cl_break_inv in H; destruct H as (? & ? & ? & ?); subst.
Ltac inv_sswitch H := inv H.
Ltac inv_sskip H := apply cl_skip_normal in H; destruct H as (? & ? & ? & ?); subst.

(* 3. Deterministic Expression / Lvalue / Deref / Assign Simplification *)
Lemma cl_eval_temp_inv : forall (ge : genv) e le m id ty v,
  eval_expr ge e le m (Etempvar id ty) v -> le ! id = Some v.
Proof. intros; inv H; [assumption | inv H0]. Qed.
Lemma cl_eval_var_global_inv : forall (ge : genv) e le m id ty loc ofs bf,
  e ! id = None -> eval_lvalue ge e le m (Evar id ty) loc ofs bf ->
  Genv.find_symbol ge id = Some loc /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros; inv H0; [rewrite H in *; discriminate | repeat split; assumption]. Qed.
Lemma cl_eval_const_int_inv : forall (ge : genv) e le m n ty v,
  eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
Proof. intros; inv H; [reflexivity | inv H0]. Qed.
Lemma cl_eval_const_single_inv : forall (ge : genv) e le m f ty v,
  eval_expr ge e le m (Econst_single f ty) v -> v = Vsingle f.
Proof. intros; inv H; [reflexivity | inv H0]. Qed.
Lemma cl_eval_const_float_inv : forall (ge : genv) e le m f ty v,
  eval_expr ge e le m (Econst_float f ty) v -> v = Vfloat f.
Proof. intros; inv H; [reflexivity | inv H0]. Qed.
Lemma cl_eval_deref_lval_inv : forall (ge : genv) e le m a ty loc ofs bf,
  eval_lvalue ge e le m (Ederef a ty) loc ofs bf -> bf = Full /\ eval_expr ge e le m a (Vptr loc ofs).
Proof. intros; inv H; split; [reflexivity | assumption]. Qed.

Lemma cl_eval_field_struct_lval_inv : forall (ge : genv) e le m a sid fty fld co fofs loc ofs bf,
  typeof a = Tstruct sid noattr ->
  (genv_cenv ge) ! sid = Some co -> co_su co = Struct ->
  field_offset (genv_cenv ge) fld (co_members co) = OK (fofs, Full) ->
  eval_lvalue ge e le m (Efield a fld fty) loc ofs bf ->
  exists o0, eval_expr ge e le m a (Vptr loc o0) /\ ofs = Ptrofs.add o0 (Ptrofs.repr fofs) /\ bf = Full.
Proof.
  intros ge e le m a sid fty fld co fofs loc ofs bf Hty Hco Hsu Hf Hlv.
  inv Hlv; rewrite Hty in *;
    match goal with H : Tstruct _ _ = _ |- _ => inv H end;
    rewrite Hco in *;
    match goal with H : Some _ = Some _ |- _ => inv H end;
    rewrite Hf in *; match goal with H : OK _ = OK _ |- _ => inv H end.
  exists ofs0; repeat split; assumption.
Qed.

Lemma cl_eval_binop_inv : forall (ge : genv) e le m op a1 a2 ty v,
  eval_expr ge e le m (Ebinop op a1 a2 ty) v ->
  exists v1 v2,
    eval_expr ge e le m a1 v1 /\ eval_expr ge e le m a2 v2 /\
    sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof. intros ge e le m op a1 a2 ty v H; inv H; [eauto 6 | inv H0]. Qed.

Ltac simp_deref_val Hd :=
  cbn [typeof] in Hd; inv Hd;
  try (cbn [tptr tint tuint tshort tushort tschar tuchar tfloat tdouble access_mode] in *; discriminate);
  cbn [tptr tint tuint tshort tushort tschar tuchar tfloat tdouble access_mode] in *;
  try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end).

Ltac simp_assign_val Has :=
  cbn [typeof] in Has; inv Has;
  try (cbn [tptr tint tuint tshort tushort tschar tuchar tfloat tdouble access_mode] in *; discriminate);
  cbn [tptr tint tuint tshort tushort tschar tuchar tfloat tdouble access_mode Mem.storev] in *;
  try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end).

(* 4. Symbol, Function & Field Resolution (`linkorder`) *)
Ltac res_sym q lp id Hlo :=
  eapply SymbolicLinking.linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity].

Ltac res_fun q lp id Hlo :=
  eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity].

Ltac addr_distinct S1 S2 :=
  eapply Genv.global_addresses_distinct; [| exact S1 | exact S2]; cl_ident_neq.

Lemma cl_linkorder_field_offset : forall (q lp : Clight.program) sid fld co ofs bf,
  linkorder q lp ->
  (prog_comp_env q) ! sid = Some co ->
  complete_members (prog_comp_env q) (co_members co) = true ->
  field_offset (prog_comp_env q) fld (co_members co) = OK (ofs, bf) ->
  (genv_cenv (globalenv lp)) ! sid = Some co /\
  field_offset (genv_cenv (globalenv lp)) fld (co_members co) = OK (ofs, bf).
Proof.
  intros q lp sid fld co ofs bf Hlo Hco Hcomp Hf.
  split; [exact (linkorder_genv_cenv_extends lp q sid co Hlo Hco) |].
  rewrite (linkorder_field_offset_agree_ge lp q fld (co_members co) Hlo Hcomp); exact Hf.
Qed.

(* 5. Memory Framing & Transitivity Helpers *)
Lemma cl_load_unch : forall (P : block -> Z -> Prop) ch m m' b o v,
  Mem.unchanged_on P m m' -> (forall x, o <= x < o + size_chunk ch -> P b x) ->
  Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v.
Proof. intros; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ H H0 H1). Qed.
Lemma cl_loadbytes_unch : forall (P : block -> Z -> Prop) m m' b o n bs,
  Mem.unchanged_on P m m' -> (forall x, o <= x < o + n -> P b x) ->
  Mem.loadbytes m b o n = Some bs -> Mem.loadbytes m' b o n = Some bs.
Proof. intros; exact (Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ H H0 H1). Qed.
Lemma cl_store_unch_other : forall (P : block -> Z -> Prop) ch m b o v m',
  Mem.store ch m b o v = Some m' -> (forall x, o <= x < o + size_chunk ch -> ~ P b x) ->
  Mem.unchanged_on P m m'.
Proof. intros; exact (Mem.store_unchanged_on _ _ _ _ _ _ _ H H0). Qed.
Lemma cl_store_unch_blk : forall ch m b0 o v m',
  Mem.store ch m b0 o v = Some m' -> Mem.unchanged_on (fun b _ => b <> b0) m m'.
Proof. intros; eapply Mem.store_unchanged_on; [exact H | intros x _ Hn; exact (Hn eq_refl)]. Qed.
Lemma cl_store_unch_rng : forall ch m b0 o v m',
  Mem.store ch m b0 o v = Some m' ->
  Mem.unchanged_on (fun b x => b <> b0 \/ x < o \/ o + size_chunk ch <= x) m m'.
Proof. intros; eapply Mem.store_unchanged_on; [exact H | intros x Hx [Hn | [Hl | Hh]]; [exact (Hn eq_refl) | lia | lia]]. Qed.
Lemma cl_unch_refl : forall (P : block -> Z -> Prop) m, Mem.unchanged_on P m m.
Proof. exact Mem.unchanged_on_refl. Qed.
Lemma cl_unch_trans : forall (P : block -> Z -> Prop) m1 m2 m3,
  Mem.unchanged_on P m1 m2 -> Mem.unchanged_on P m2 m3 -> Mem.unchanged_on P m1 m3.
Proof. exact Mem.unchanged_on_trans. Qed.
Lemma cl_unch_weaken : forall (P Q : block -> Z -> Prop) m m',
  Mem.unchanged_on P m m' -> (forall b o, Q b o -> Mem.valid_block m b -> P b o) ->
  Mem.unchanged_on Q m m'.
Proof. exact Mem.unchanged_on_implies. Qed.
Lemma cl_load_store_eq : forall ch m b o v m',
  Mem.store ch m b o v = Some m' -> Mem.load ch m' b o = Some (Val.load_result ch v).
Proof. intros; exact (Mem.load_store_same _ _ _ _ _ _ H). Qed.
Lemma cl_load_store_ne : forall ch ch' m b b' o o' v m',
  Mem.store ch m b o v = Some m' ->
  b' <> b \/ o' + size_chunk ch' <= o \/ o + size_chunk ch <= o' ->
  Mem.load ch' m' b' o' = Mem.load ch' m b' o'.
Proof. intros; exact (Mem.load_store_other _ _ _ _ _ _ H _ _ _ H0). Qed.

Lemma cl_load_unch_rev : forall (P : block -> Z -> Prop) ch m m' b o v,
  Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m ->
  (forall x, o <= x < o + size_chunk ch -> P b x) ->
  Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v.
Proof.
  intros P ch m m' b o v Hu Enb HP Hl'.
  pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hrp' Hal].
  pose proof (size_chunk_pos ch) as Hpos.
  assert (Hvb : Mem.valid_block m b)
    by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hva : Mem.valid_access m ch b o Readable)
    by (split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (HP x Hx) Hvb) (Hrp' x Hx)) | exact Hal]).
  destruct (Mem.valid_access_load _ _ _ _ Hva) as [v0 Hl].
  pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu HP Hl) as Hl2; rewrite Hl' in Hl2; inv Hl2; exact Hl.
Qed.
