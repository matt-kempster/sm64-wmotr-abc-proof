(* ======================================================================= *)
(*  OpTopMarioInputsPure.v                                                 *)
(*                                                                         *)
(*  Generic `ClightBigstep` purity proofs for the read-only callees of     *)
(*  `mario.f_update_mario_inputs` (Stub #4, board #396/#397):              *)
(*                                                                         *)
(*    - `stmt_pure_no_mem` + `exec_stmt_pure_no_mem` +                     *)
(*      `eval_funcall_pure_no_mem`                                         *)
(*    - `stmt_only_pure_call` + `eval_funcall_only_pure_callee`            *)
(*    - `tmi_pure_callees_check` (`stub_mario_step_1`, `atan2_lookup`,     *)
(*      `mario_get_floor_class`, `mario_get_terrain_sound_addend`,         *)
(*      `find_water_level`)                                                *)
(*    - `tmi_atan2s_pure`, `tmi_mario_floor_is_slippery_pure`              *)
(*    - `env_regions_no_poison_gas` & `tmi_exec_pure_preserves_temps`      *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.

Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog prog_comp_env.

Fixpoint stmt_pure_no_mem (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_pure_no_mem s1 && stmt_pure_no_mem s2
  | Sswitch _ ls => labeled_stmt_pure_no_mem ls
  | Slabel _ s1 => stmt_pure_no_mem s1
  | _ => false
  end
with labeled_stmt_pure_no_mem (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => stmt_pure_no_mem s && labeled_stmt_pure_no_mem ls'
  end.

Lemma select_switch_pure :
  forall n ls,
    labeled_stmt_pure_no_mem ls = true ->
    stmt_pure_no_mem (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros n ls H.
  assert (Hseq : forall ls', labeled_stmt_pure_no_mem ls' = true ->
                             stmt_pure_no_mem (seq_of_labeled_statement ls') = true).
  { induction ls'; cbn; intro Hl; [reflexivity |].
    apply Bool.andb_true_iff in Hl as [H1 H2]; rewrite H1, (IHls' H2); reflexivity. }
  apply Hseq; unfold select_switch.
  destruct (select_switch_case n ls) eqn:Hc.
  - revert l Hc H; induction ls; cbn; intros l0 Heq Hp; [discriminate |].
    apply Bool.andb_true_iff in Hp as [H1 H2].
    destruct o; [destruct (zeq z n); [inv Heq; cbn; rewrite H1, H2; reflexivity |] |];
      exact (IHls l0 Heq H2).
  - clear Hc; induction ls; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in H as [H1 H2].
    destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity].
Qed.

Lemma exec_stmt_pure_no_mem :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_pure_no_mem s = true ->
    m' = m /\ t = E0.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intro Hp; cbn [stmt_pure_no_mem] in Hp; try discriminate; auto;
    try (exact (IHHexec (select_switch_pure _ _ Hp)));
    repeat match goal with
           | H : (_ && _) = true |- _ => apply Bool.andb_true_iff in H as [? ?]
           end;
    try (destruct b; auto; fail);
    repeat match goal with
           | IH : stmt_pure_no_mem ?s = true -> _, H : stmt_pure_no_mem ?s = true |- _ =>
               destruct (IH H) as [? ?]; clear IH
           end;
    subst; try (split; reflexivity); auto.
  all: cbn [stmt_pure_no_mem] in *;
       repeat match goal with
              | H1 : stmt_pure_no_mem ?s1 = true, H2 : stmt_pure_no_mem ?s2 = true,
                IH : (stmt_pure_no_mem ?s1 && stmt_pure_no_mem ?s2)%bool = true -> _ |- _ =>
                  destruct (IH (andb_true_intro (conj H1 H2))) as [? ?]; clear IH
              end; subst; try (split; reflexivity); auto.
Qed.

Lemma eval_funcall_pure_no_mem :
  forall ge m f vargs t m' vres,
    fn_vars f = [] ->
    stmt_pure_no_mem (fn_body f) = true ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m f vargs t m' vres Hvars Hp Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  assert (Hm : m2 = m') by (cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf; reflexivity end).
  subst m'; exact (exec_stmt_pure_no_mem _ _ _ _ _ _ _ _ _ H1 Hp).
Qed.

Fixpoint stmt_only_pure_call (cal : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
  | Scall _ (Evar id (Tfunction _ _ _)) _ => Pos.eqb id cal
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_only_pure_call cal s1 && stmt_only_pure_call cal s2
  | Sswitch _ ls => labeled_only_pure_call cal ls
  | Slabel _ s1 => stmt_only_pure_call cal s1
  | _ => false
  end
with labeled_only_pure_call (cal : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => stmt_only_pure_call cal s && labeled_only_pure_call cal ls'
  end.

Lemma select_switch_only_pure_call :
  forall cal n ls,
    labeled_only_pure_call cal ls = true ->
    stmt_only_pure_call cal (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros cal n ls H.
  assert (Hseq : forall ls', labeled_only_pure_call cal ls' = true ->
                             stmt_only_pure_call cal (seq_of_labeled_statement ls') = true).
  { induction ls'; cbn; intro Hl; [reflexivity |].
    apply Bool.andb_true_iff in Hl as [H1 H2]; rewrite H1, (IHls' H2); reflexivity. }
  apply Hseq; unfold select_switch.
  destruct (select_switch_case n ls) eqn:Hc.
  - revert l Hc H; induction ls; cbn; intros l0 Heq Hp; [discriminate |].
    apply Bool.andb_true_iff in Hp as [H1 H2].
    destruct o; [destruct (zeq z n); [inv Heq; cbn; rewrite H1, H2; reflexivity |] |];
      exact (IHls l0 Heq H2).
  - clear Hc; induction ls; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in H as [H1 H2].
    destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity].
Qed.

Lemma eval_funcall_only_pure_callee :
  forall (ge : genv) m f cal cf vargs t m' vres,
    fn_vars f = [] ->
    fn_vars cf = [] ->
    stmt_pure_no_mem (fn_body cf) = true ->
    stmt_only_pure_call cal (fn_body f) = true ->
    (forall b, Genv.find_symbol ge cal = Some b ->
               Genv.find_funct_ptr ge b = Some (Internal cf)) ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m f cal cf vargs t m' vres Hvf Hvcf Hpc Hok Hres Hcall.
  assert (Hexec : forall e le m0 s t0 le' m1 out,
             e = empty_env ->
             exec_stmt function_entry2 ge e le m0 s t0 le' m1 out ->
             stmt_only_pure_call cal s = true ->
             m1 = m0 /\ t0 = E0).
  { intros e le m0 s t0 le' m1 out Hemp Hex.
    induction Hex; cbn [stmt_only_pure_call]; intro Hs; try discriminate; auto;
      repeat match goal with
             | H : (_ && _) = true |- _ => apply Bool.andb_true_iff in H as [? ?]
             end;
      try (destruct b; auto; fail).
    - destruct a; try discriminate.
      destruct t1; try discriminate.
      apply Pos.eqb_eq in Hs; subst i e.
      inv H0.
      inv H5; [rewrite PTree.gempty in *; discriminate |].
      inv H6; cbn in *; try discriminate.
      destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
      rewrite (Hres _ H12) in H2; inv H2.
      exact (eval_funcall_pure_no_mem ge m0 cf _ _ _ _ Hvcf Hpc H4).
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        repeat match goal with
               | IH : stmt_only_pure_call cal ?st = true -> _,
                 H : stmt_only_pure_call cal ?st = true |- _ =>
                   destruct (IH H) as [? ?]; clear IH
               end; subst; try (split; reflexivity); auto.
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        repeat match goal with
               | IH : stmt_only_pure_call cal ?st = true -> _,
                 H : stmt_only_pure_call cal ?st = true |- _ =>
                   destruct (IH H) as [? ?]; clear IH
               end; subst; try (split; reflexivity); auto.
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        repeat match goal with
               | IH : stmt_only_pure_call cal ?st = true -> _,
                 H : stmt_only_pure_call cal ?st = true |- _ =>
                   destruct (IH H) as [? ?]; clear IH
               end; subst; try (split; reflexivity); auto.
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        repeat match goal with
               | IH : stmt_only_pure_call cal ?st = true -> _,
                 H : stmt_only_pure_call cal ?st = true |- _ =>
                   destruct (IH H) as [? ?]; clear IH
               end; subst; try (split; reflexivity); auto.
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        cbn [stmt_only_pure_call] in *;
        repeat match goal with
               | IH : stmt_only_pure_call cal ?st = true -> _,
                 H : stmt_only_pure_call cal ?st = true |- _ =>
                   destruct (IH H) as [? ?]; clear IH
               end;
        repeat match goal with
               | H1 : stmt_only_pure_call cal ?s1 = true, H2 : stmt_only_pure_call cal ?s2 = true,
                 IH : (stmt_only_pure_call cal ?s1 && stmt_only_pure_call cal ?s2)%bool = true -> _ |- _ =>
                   destruct (IH (andb_true_intro (conj H1 H2))) as [? ?]; clear IH
               end; subst; try (split; reflexivity); auto.
    - subst e; repeat match goal with IH : empty_env = empty_env -> _ |- _ => specialize (IH eq_refl) end;
        exact (IHHex (select_switch_only_pure_call cal _ _ Hs)). }
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  rewrite Hvf in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  assert (Hm : m2 = m') by (cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf; reflexivity end).
  subst m'; exact (Hexec _ _ _ _ _ _ _ _ eq_refl H1 Hok).
Qed.

Lemma tmi_pure_callees_check :
  stmt_pure_no_mem (fn_body mario_step.f_stub_mario_step_1) = true /\
  stmt_pure_no_mem (fn_body math_util.f_atan2_lookup) = true /\
  stmt_pure_no_mem (fn_body mario.f_mario_get_floor_class) = true /\
  stmt_pure_no_mem (fn_body mario.f_mario_get_terrain_sound_addend) = true /\
  stmt_pure_no_mem (fn_body surface_collision.f_find_water_level) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Lemma tmi_atan2s_pure :
  forall (ge : genv) m vargs t m' vres,
    (forall b, Genv.find_symbol ge math_util._atan2_lookup = Some b ->
               Genv.find_funct_ptr ge b = Some (Internal math_util.f_atan2_lookup)) ->
    eval_funcall function_entry2 ge m (Internal math_util.f_atan2s) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m vargs t m' vres Hres Hcall.
  exact (eval_funcall_only_pure_callee ge m math_util.f_atan2s
           math_util._atan2_lookup math_util.f_atan2_lookup vargs t m' vres
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
           Hres Hcall).
Qed.

Lemma tmi_mario_floor_is_slippery_pure :
  forall (ge : genv) m vargs t m' vres,
    (forall b, Genv.find_symbol ge mario._mario_get_floor_class = Some b ->
               Genv.find_funct_ptr ge b = Some (Internal mario.f_mario_get_floor_class)) ->
    eval_funcall function_entry2 ge m (Internal mario.f_mario_floor_is_slippery) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m vargs t m' vres Hres Hcall.
  exact (eval_funcall_only_pure_callee ge m mario.f_mario_floor_is_slippery
           mario._mario_get_floor_class mario.f_mario_get_floor_class vargs t m' vres
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
           Hres Hcall).
Qed.

Definition env_regions_no_poison_gas (m : mem) (b_env : block) : Prop :=
  Mem.load Mptr m b_env 0 = Some Vnullptr \/
  exists b_er o_er nreg,
    Mem.load Mptr m b_env 0 = Some (Vptr b_er o_er) /\
    0 <= Int.signed nreg /\
    Ptrofs.unsigned o_er + 2 + 12 * Int.signed nreg <= Ptrofs.modulus /\
    Mem.load Mint16signed m b_er (Ptrofs.unsigned o_er) = Some (Vint nreg) /\
    forall k, 0 <= k < Int.signed nreg ->
      exists vid,
        Mem.load Mint16signed m b_er (Ptrofs.unsigned o_er + 2 + 12 * k) = Some (Vint vid) /\
        (Int.signed vid < 50 \/ Z.rem (Int.signed vid) 10 <> 0).

Fixpoint stmt_only_set_outside (keep : list ident) (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset id _ => forallb (fun k => negb (Pos.eqb id k)) keep
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      stmt_only_set_outside keep s1 && stmt_only_set_outside keep s2
  | _ => false
  end.

Lemma tmi_exec_pure_preserves_temps :
  forall (keep : list ident) ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_only_set_outside keep s = true ->
    m' = m /\ t = E0 /\ out = Out_normal /\
    (forall k, In k keep -> le' ! k = le ! k).
Proof.
  intros keep ge e le m s t le' m' out Hexec.
  induction Hexec; intro Hok; cbn [stmt_only_set_outside] in Hok; try discriminate; auto.
  - repeat split; auto; intros k Hk.
    rewrite forallb_forall in Hok.
    pose proof (Hok k Hk) as Hne.
    apply Bool.negb_true_iff in Hne.
    apply Pos.eqb_neq in Hne; rewrite PTree.gso by (exact (not_eq_sym Hne)); reflexivity.
  - apply Bool.andb_true_iff in Hok as [H1 H2].
    destruct (IHHexec1 H1) as (-> & -> & _ & Hk1).
    destruct (IHHexec2 H2) as (-> & -> & Ho & Hk2).
    repeat split; auto; intros k Hk; rewrite (Hk2 k Hk), (Hk1 k Hk); reflexivity.
  - apply Bool.andb_true_iff in Hok as [H1 _].
    destruct (IHHexec H1) as (_ & _ & Ho & _); congruence.
  - apply Bool.andb_true_iff in Hok as [H1 H2].
    destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
Qed.
