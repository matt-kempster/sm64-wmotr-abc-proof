(* ======================================================================= *)
(* OpTopUpdObjFull70D.v -- Genuine Non-Vacuous Dynamic Leaf Proofs for     *)
(* Stub #7/#8 on `jrb_linked_full_70 lp`:                                  *)
(*   1. Honest vacuity diagnosis (`uo70_hygiene8_a1_contradiction`):       *)
(*      `mem_no_blk_ptr (uo_pool g) m` contradicts `marioObj = Vptr pool _`. *)
(*   2. Full 7-phase `update_objects` glue `mem_no_blk_ptr` preservation   *)
(*      (`op_full70_update_objects_7phases_noblk`): proves ALL 10 glue     *)
(*      steps preserve `mem_no_blk_ptr b0` for every `b0 <> b_cc, b_ola`.  *)
(*   3. Helper lemmas for `assign_loc` / `free_list` / `update_objects`.   *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util object_list_processor surface_load surface_collision platform_displacement object_collision debug object_helpers.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpFull70TuCallCollapse
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C.
Local Open Scope Z_scope.
Theorem uo70_hygiene8_a1_contradiction :
  forall g m, UO70Hygiene8 g m -> UO70A1ActiveInv g m -> Mem.load Mint16signed m (uo_crs g) 0 = Some (Vint (Int.repr 3)) ->
    Mem.load Mint16signed m (uo_area g) 0 = Some (Vint (Int.repr 1)) -> False.
Proof.
  intros g m (_ & _ & Hnp) Ha Lc La. destruct (Ha Lc La) as (_ & _ & (bp & om & _ & Lm & -> & _) & _).
  exact (osr_mem_load_no_blk (uo_pool g) Mptr m (uo_bm g) 136 (Vptr (uo_pool g) om) Hnp Lm eq_refl).
Qed.
Local Lemma uo_free_single_noblk : forall (ge : genv) b0 id bcc ty m m',
  mem_no_blk_ptr b0 m -> Mem.valid_block m b0 -> bcc <> b0 -> Mem.free_list m (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) = Some m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m'.
Proof.
  intros ge b0 id bcc ty m m' Hm Hvb Hne Hfr.
  apply (f70_free_list_no_blk b0 (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) m m' Hvb Hm); [| exact Hfr].
  intros b lo hi Hin; apply in_map_iff in Hin as ([id0 [b1 ty1]] & E0 & HinE); inv E0. pose proof (PTree.elements_complete _ _ _ HinE) as Hg.
  destruct (peq id0 id) as [-> | Hn]; [rewrite PTree.gss in Hg; inv Hg; exact Hne |].
  rewrite PTree.gso in Hg by exact Hn; unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate.
Qed.
Local Lemma uo_free_single_unch : forall (ge : genv) id bcc ty m m',
  Mem.free_list m (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) = Some m' -> Mem.unchanged_on (fun b _ => b <> bcc) m m'.
Proof.
  intros ge id bcc ty m m' Hfr. assert (Hall : forall b lo hi, In (b, lo, hi) (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) -> b = bcc)
    by (intros b lo hi Hin; apply in_map_iff in Hin as ([id0 [b0 ty0]] & E0 & HinE); inv E0; pose proof (PTree.elements_complete _ _ _ HinE) as Hg;
        destruct (peq id0 id) as [-> | Hne]; [rewrite PTree.gss in Hg; inv Hg; reflexivity
          | rewrite PTree.gso in Hg by exact Hne; unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate]).
  revert m m' Hfr; induction (blocks_of_env ge (PTree.set id (bcc, ty) empty_env)) as [| [[b lo] hi] r IH]; intros m m' Hfr;
  [cbn in Hfr; inv Hfr; apply Mem.unchanged_on_refl | cbn in Hfr; destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate]].
  pose proof (Hall b lo hi (or_introl eq_refl)) as ->. eapply Mem.unchanged_on_trans;
  [eapply Mem.free_unchanged_on; [exact Ef | intros i _ Hne; exact (Hne eq_refl)]
  | exact (IH (fun b0 lo0 hi0 Hin => Hall b0 lo0 hi0 (or_intror Hin)) m1 m' Hfr)].
Qed.
Local Lemma uo_assign_unch_noblk : forall (ge : genv) ty m b ofs bf v m' (P : block -> Z -> Prop),
  (forall o, ~ P b o) -> assign_loc ge ty m b ofs bf v m' -> Mem.unchanged_on P m m' /\
  (forall b0, Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> val_no_blk b0 v -> Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m').
Proof.
  intros ge ty m b ofs bf v m' P Hnp Ha; split.
  - inv Ha; [ eapply Mem.store_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)]
    | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)]
    | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
      eapply Mem.store_unchanged_on; [eassumption | intros i _ Hp; exact (Hnp i Hp)] ].
  - intros b0 Hvb Hm Hv; exact (f70_assign_loc_no_blk ge b0 ty m b ofs bf v m' Hvb Hm Hv Ha).
Qed.
Definition uo_noblk_all (b_cc b_ola : block) (m1 m2 : mem) : Prop :=
  forall b0, b0 <> b_cc -> b0 <> b_ola -> Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2.
Local Lemma uo_noblk_all_trans : forall b_cc b_ola m1 m2 m3,
  uo_noblk_all b_cc b_ola m1 m2 -> uo_noblk_all b_cc b_ola m2 m3 -> uo_noblk_all b_cc b_ola m1 m3.
Proof. intros b_cc b_ola m1 m2 m3 H1 H2 b0 H1c H2c Hv Hm; destruct (H1 b0 H1c H2c Hv Hm) as [Hv2 Hm2]; exact (H2 b0 H1c H2c Hv2 Hm2). Qed.
Local Lemma uo_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.
Local Fixpoint uo_straight (s : statement) : bool :=
  match s with | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true | Ssequence a b | Sifthenelse _ a b => uo_straight a && uo_straight b | _ => false
  end.
Local Lemma uo_straight_normal : forall (ge : genv) e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> uo_straight s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H; induction H; cbn [uo_straight]; intro Hs; try reflexivity; try discriminate;
  apply andb_prop in Hs as [Hst1 Hst2]; [exact (IHexec_stmt2 Hst2) | exfalso; exact (H0 (IHexec_stmt Hst1)) | destruct b; [exact (IHexec_stmt Hst1) | exact (IHexec_stmt Hst2)]].
Qed.
Local Ltac uo_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.
Local Lemma uo_eval_gfun : forall (ge : genv) e le m id ty b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hsym (ps & r & cc & ->) Hv; inv Hv;
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hsym in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Local Lemma uo_eval_gvar_lval : forall (ge : genv) e le m id ty b loc ofs bf,
  e ! id = None -> Genv.find_symbol ge id = Some b -> eval_lvalue ge e le m (Evar id ty) loc ofs bf -> loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m id ty b loc ofs bf He Hsym Hl; inv Hl; [congruence | rewrite Hsym in *; match goal with E : Some _ = Some _ |- _ => inv E end; auto]. Qed.
Local Lemma uo_is_nonptr_val_cast : forall v1 t1 t2 m v2,
  (match v1 with Vptr _ _ => False | _ => True end) -> sem_cast v1 t1 t2 m = Some v2 -> forall b0, val_no_blk b0 v2.
Proof.
  intros v1 t1 t2 m v2 Hnp Hca b0. assert (Hv : val_no_blk b0 v1) by (destruct v1; cbn; try contradiction; exact I).
  exact (osr_sem_cast_no_blk b0 v1 t1 t2 m v2 Hv Hca).
Qed.
Local Lemma uo_exec_cc_assign_nb : forall ge b_cc b_ola le m k tid ty_t t le' m' out,
  (exists v, le ! tid = Some v /\ match v with Vptr _ _ => False | _ => True end) ->
  exec_stmt function_entry2 ge (PTree.set object_list_processor._cycleCounts (b_cc, tarray tlong 30) empty_env) le m
    (Sassign (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr k) tint) (tptr tlong)) tlong) (Etempvar tid ty_t))
    t le' m' out -> t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun b _ => b <> b_cc) m m' /\ uo_noblk_all b_cc b_ola m m'.
Proof.
  intros ge b_cc b_ola le m k tid ty_t t le' m' out (v0 & Hle & Hnv) H; inv H.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  match goal with Hci : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hci; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn in Hbo; inv Hbo end.
  destruct (uo_assign_unch_noblk ge tlong m loc _ Full v m' (fun b _ => b <> loc) (fun _ Hne => Hne eq_refl) ltac:(eassumption)) as [Hu Hnb].
  split; [reflexivity | split; [reflexivity | split; [exact Hu |]]].
  match goal with He2 : eval_expr _ _ _ _ (Etempvar _ _) _, Hca : sem_cast _ _ _ _ = Some _ |- _ =>
    inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hle in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    intros b0 _ _ Hvb Hm; exact (Hnb b0 Hvb Hm (uo_is_nonptr_val_cast _ _ _ _ _ Hnv Hca b0)) end.
Qed.
Local Lemma uo_exec_cc_const_nb : forall ge b_cc b_ola le m k n t le' m' out,
  exec_stmt function_entry2 ge (PTree.set object_list_processor._cycleCounts (b_cc, tarray tlong 30) empty_env) le m
    (Sassign (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr k) tint) (tptr tlong)) tlong) (Econst_int n tint))
    t le' m' out -> t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun b _ => b <> b_cc) m m' /\ uo_noblk_all b_cc b_ola m m'.
Proof.
  intros ge b_cc b_ola le m k n t le' m' out H; inv H. match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  match goal with Hci : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hci; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn in Hbo; inv Hbo end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  destruct (uo_assign_unch_noblk ge tlong m loc _ Full v m' (fun b _ => b <> loc) (fun _ Hne => Hne eq_refl) ltac:(eassumption)) as [Hu Hnb].
  split; [reflexivity | split; [reflexivity | split; [exact Hu |]]].
  intros b0 _ _ Hvb Hm; exact (Hnb b0 Hvb Hm (uo_is_nonptr_val_cast (Vint n) _ _ _ _ I ltac:(eassumption) b0)).
Qed.
Local Lemma uo_exec_clk_store_nb : forall (ge : genv) b_cc b_ola b_cd le m tid_r tid_t k t le' m' out,
  Genv.find_symbol ge object_list_processor._get_clock_difference = Some b_cd ->
  Genv.find_funct ge (Vptr b_cd Ptrofs.zero) = Some (Internal debug.f_get_clock_difference) ->
  exec_stmt function_entry2 ge (PTree.set object_list_processor._cycleCounts (b_cc, tarray tlong 30) empty_env) le m (Ssequence (Ssequence
          (Sset tid_r (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr 0) tint) (tptr tlong)) tlong))
          (Scall (Some tid_t) (Evar object_list_processor._get_clock_difference (Tfunction (tlong :: nil) tlong cc_default)) ((Etempvar tid_r tlong) :: nil)))
       (Sassign (Ederef (Ebinop Oadd (Evar object_list_processor._cycleCounts (tarray tlong 30)) (Econst_int (Int.repr k) tint) (tptr tlong)) tlong) (Etempvar tid_t tlong)))
    t le' m' out -> t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun b _ => b <> b_cc) m m' /\ uo_noblk_all b_cc b_ola m m'.
Proof.
  intros ge b_cc b_ola b_cd le m tid_r tid_t k t le' m' out Hsym Hfp H.
  eapply uo_seq_norm in H; [| intros ? ? ? ? H0; inv H0; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; reflexivity end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct H as (t1 & t2 & le1 & m1 & H1 & H2 & ->). eapply uo_seq_norm in H1; [| intros ? ? ? ? H0; inv H0; reflexivity].
  destruct H1 as (t1a & t1b & le1a & m1a & Hs1 & Hc1 & ->); inv Hs1; inv Hc1.
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply uo_eval_gfun in He; [| rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Hsym | do 3 eexists; reflexivity]; subst end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfp in Hf; inv Hf end.
  match goal with Hfc : eval_funcall _ _ _ (Internal debug.f_get_clock_difference) _ _ _ _ |- _ => destruct (po70_exec_get_clock_difference _ _ _ _ _ _ Hfc) as (-> & -> & ->) end.
  cbn [set_opttemp] in H2; destruct (uo_exec_cc_assign_nb ge b_cc b_ola _ _ _ _ _ _ _ _ _
              (ex_intro _ (Vlong Int64.zero) (conj (PTree.gss _ _ _) I)) H2) as (-> & -> & Hu & Hnb). rewrite !E0_left; auto.
Qed.
Local Lemma uo_store_byval : forall (ge : genv) ty ch m b ofs v m',
  access_mode ty = By_value ch -> assign_loc ge ty m b ofs Full v m' -> Mem.store ch m b (Ptrofs.unsigned ofs) v = Some m'.
Proof. intros ge ty ch m b ofs v m' Ha H; inv H; rewrite Ha in *; try discriminate; match goal with E : By_value _ = By_value _ |- _ => inv E end; assumption. Qed.
Local Lemma uo_exec_gassign_int_nb : forall (ge : genv) b_cc b_ola e le m id ty b rhs t le' m' out,
  e ! id = None -> Genv.find_symbol ge id = Some b ->
  (forall v, eval_expr ge e le m rhs v -> forall b0, b0 <> b_ola -> mem_no_blk_ptr b0 m -> val_no_blk b0 v) ->
  exec_stmt function_entry2 ge e le m (Sassign (Evar id ty) rhs) t le' m' out ->
  t = E0 /\ out = Out_normal /\ Mem.unchanged_on (fun bx _ => bx <> b) m m' /\ uo_noblk_all b_cc b_ola m m'.
Proof.
  intros ge b_cc b_ola e le m id ty b rhs t le' m' out He Hs Hrhs Ha; inv Ha. match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    destruct (uo_eval_gvar_lval _ _ _ _ _ _ _ _ _ _ He Hs Hl) as (-> & -> & ->) end. match goal with Has : assign_loc _ _ _ b _ _ _ _ |- _ =>
    destruct (uo_assign_unch_noblk _ _ _ _ _ _ _ _ (fun bx _ => bx <> b) (fun _ Hne => Hne eq_refl) Has) as [Hu Hnb] end.
  split; [reflexivity | split; [reflexivity | split; [exact Hu |]]]. intros b0 _ Hno Hvb Hm; apply Hnb; [exact Hvb | exact Hm |].
  match goal with Hv : eval_expr _ _ _ _ rhs _, Hca : sem_cast _ _ _ _ = Some _ |- _ =>
    exact (osr_sem_cast_no_blk _ _ _ _ _ _ (Hrhs _ Hv b0 Hno Hm) Hca) end.
Qed.
Local Lemma uo_eval_binop_no_blk : forall (ge : genv) b0 op v1 t1 v2 t2 m v,
  (match op with Oor | Oand => True | _ => False end) -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros ge b0 op v1 t1 v2 t2 m v Hop Hs; destruct op; cbn in Hop; try contradiction; unfold sem_binary_operation, sem_or, sem_and, sem_binarith in Hs;
  destruct v1; destruct v2;
  repeat match goal with H : None = Some _ |- _ => discriminate | H : Some _ = Some _ |- _ => inv H | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:? | |- _ => cbn in * end;
  exact I.
Qed.
Local Arguments uo_m_cam {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m_rdo {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m_pre {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m1 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m1c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m3 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m3c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m4 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m4c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m5 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m5c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m6 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m6c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m7 {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m7c {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m_dbg {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Local Arguments uo_m_end {ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t} _.
Record PO70UpdateObjectsTraceNoBlk (ge : genv)
    (b_cc b_ts b_r1 b_r2 b_cam b_ol b_ola b_cnt b_prev : block) (m_in m' : mem) (t : trace) : Type := {
  uon_base :> PO70UpdateObjectsTrace ge b_cc b_ts b_r1 b_r2 b_cam b_ol b_cnt b_prev m_in m' t;
  uon_pre_nb : uo_noblk_all b_cc b_ola m_in (uo_m_cam uon_base); uon_ol_nb  : uo_noblk_all b_cc b_ola (uo_m_rdo uon_base) (uo_m_pre uon_base);
  uon_c1_nb  : uo_noblk_all b_cc b_ola (uo_m1 uon_base) (uo_m1c uon_base); uon_c3_nb  : uo_noblk_all b_cc b_ola (uo_m3 uon_base) (uo_m3c uon_base);
  uon_c4_nb  : uo_noblk_all b_cc b_ola (uo_m4 uon_base) (uo_m4c uon_base); uon_c5_nb  : uo_noblk_all b_cc b_ola (uo_m5 uon_base) (uo_m5c uon_base);
  uon_c6_nb  : uo_noblk_all b_cc b_ola (uo_m6 uon_base) (uo_m6c uon_base); uon_c7_nb  : uo_noblk_all b_cc b_ola (uo_m7 uon_base) (uo_m7c uon_base);
  uon_end_nb : uo_noblk_all b_cc b_ola (uo_m_dbg uon_base) (uo_m_end uon_base); uon_fr_nb  : uo_noblk_all b_cc b_ola (uo_m_end uon_base) m'
}.
Local Ltac uo_step_seq :=
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence ?s1 _) _ _ _ _ |- _ => eapply uo_seq_norm in H; [ destruct H as (? & ? & ? & ? & ? & ? & ->)
    | intros ? ? ? ? Hx; exact (uo_straight_normal _ _ _ _ _ _ _ _ _ Hx eq_refl) ] end.
Local Ltac uo_step_call Hsym Hfp :=
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ nil) _ _ _ _ |- _ => inv Hc; lazymatch goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      eapply uo_eval_gfun in He; [| rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Hsym | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfp in Hf; let Ef := fresh in injection Hf as Ef; rewrite <- Ef in *; clear Hf Ef end;
    lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end end.
Local Ltac uo_gvar_nb Hsym :=
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ _ |- _ =>
    eapply uo_exec_gassign_int_nb in Ha; [destruct Ha as (_ & _ & ? & ?) | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Hsym |] end.
Theorem op_full70_update_objects_7phases_noblk :
  forall lp m_in t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    exists b_cc b_ts b_r1 b_r2 b_cam b_ol b_ola b_cnt b_prev, Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts /\
      Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsInMarioRoom = Some b_r1 /\
      Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b_r2 /\
      Genv.find_symbol (globalenv lp) object_list_processor._gCheckingSurfaceCollisionsForCamera = Some b_cam /\
      Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol /\
      Genv.find_symbol (globalenv lp) object_list_processor._gObjectListArray = Some b_ola /\
      Genv.find_symbol (globalenv lp) object_list_processor._gObjectCounter = Some b_cnt /\
      Genv.find_symbol (globalenv lp) object_list_processor._gPrevFrameObjectCount = Some b_prev /\
      inhabited (PO70UpdateObjectsTraceNoBlk (globalenv lp) b_cc b_ts b_r1 b_r2 b_cam b_ol b_ola b_cnt b_prev m_in m' t).
Proof.
  intros lp m_in t m' vres H70 Hfc; destruct (po70_pipeline_resolved lp H70) as
    [[bgc [Sgc Fgc]] [bcd [Scd Fcd]] [brdo [Srdo Frdo]] [bst5 [Sst5 Fst5]] [bprt [Sprt Fprt]]
     [bcds [Scds Fcds]] [buto [Suto Futo]] _ [bamp [Samp Famp]] [bdoc [Sdoc Fdoc]] [bunt [Sunt Funt]] [budo [Sudo Fudo]] [bump [Sump Fump]] _ _
     [bts Sts] [br1 Sr1] [br2 Sr2] [bcam Scam] [bol Sol] [bola Sola] [bcnt Scnt] [bprev Sprev]].
  inv Hfc. match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  cbn [object_list_processor.f_update_objects fn_vars fn_params fn_temps fn_body fn_return] in *. match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
    pose proof Hal as Hal0; inv Hal; match goal with Hal2 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal2 end end.
  match goal with Ha : Mem.alloc m_in _ _ = (?mA, ?b_al) |- _ => pose proof (Mem.fresh_block_alloc _ _ _ _ _ Ha) as Hfr_cc;
    pose proof (Mem.alloc_unchanged_on (fun b _ => b <> b_al) _ _ _ _ _ Ha) as Hu_al;
    assert (Hnb_al : uo_noblk_all b_al bola m_in mA) by (intros b0 _ _ Hvb Hm;
      destruct (f70_alloc_vars_no_blk (globalenv lp) b0 empty_env m_in _ _ mA Hvb Hm
                  (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal0) as [A [B _]]; exact (conj A B));
    clear Hal0; rename b_al into bcc end. match goal with Hfr : Mem.free_list _ (blocks_of_env _ (PTree.set _ (?bcc, _) _)) = Some m' |- _ =>
    pose proof (uo_free_single_unch _ _ _ _ _ _ Hfr) as Hu_fr;
    assert (Hnb_fr : uo_noblk_all bcc bola _ m') by (intros b0 Hne_cc _ Hvb Hm; exact (uo_free_single_noblk _ b0 _ _ _ _ _ Hm Hvb (fun E => Hne_cc (eq_sym E)) Hfr)) end.
  uo_step_seq. lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ nil) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply uo_seq_norm in H1; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct H1 as (? & ? & ? & ? & Hc & Has & ->);
    inv Hc; lazymatch goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      eapply uo_eval_gfun in He; [| rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sgc | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fgc in Hf; injection Hf as <-; clear Hf end;
    lazymatch goal with Hfc : eval_funcall _ _ _ (Internal debug.f_get_current_clock) _ _ _ _ |- _ => destruct (po70_exec_get_current_clock _ _ _ _ _ _ Hfc) as (-> & -> & ->); clear Hfc end;
    destruct (uo_exec_cc_assign_nb _ _ bola _ _ _ _ _ _ _ _ _ (ex_intro _ (Vlong Int64.zero) (conj (PTree.gss _ _ _) I)) Has) as (-> & _ & Hu_c0 & Hnb_c0); clear Has end.
  uo_step_seq. lazymatch goal with Hts : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply uo_seq_norm in Hts; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hts as (? & ? & ? & ? & Hs & Ha & ->); inv Hs;
    eapply (uo_exec_gassign_int_nb _ bcc bola) in Ha; [destruct Ha as (-> & _ & Hu_ts & Hnb_ts) | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sts |
      intros vr Hev b0 _ _; inv Hev; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hbi : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => exact (uo_eval_binop_no_blk _ b0 Oand _ _ _ _ _ _ I Hbi) end ] end.
  uo_step_seq. lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    eapply (uo_exec_gassign_int_nb _ bcc bola) in Ha; [destruct Ha as (-> & _ & Hu_r1 & Hnb_r1) | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sr1 |
      intros vr Hev b0 _ _; inv Hev; [exact I | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]] end.
  uo_step_seq. lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    eapply (uo_exec_gassign_int_nb _ bcc bola) in Ha; [destruct Ha as (-> & _ & Hu_r2 & Hnb_r2) | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sr2 |
      intros vr Hev b0 _ _; inv Hev; [exact I | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]] end.
  uo_step_seq. lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ _ |- _ =>
    inv Ha; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      eapply uo_eval_gvar_lval in Hl; [destruct Hl as (E1 & E2 & E3); rewrite E1, E2, E3 in *; clear E1 E2 E3 | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Scam] end end.
  lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv He0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  lazymatch goal with Hca : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ => cbn in Hca; injection Hca as <-; clear Hca end.
  lazymatch goal with Has_cam : assign_loc _ _ _ bcam Ptrofs.zero Full _ _ |- _ =>
    cbn [typeof] in Has_cam; try replace (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Has_cam by (apply Int.same_if_eq; vm_compute; reflexivity);
    pose proof (uo_store_byval _ tshort Mint16signed _ _ _ _ _ eq_refl Has_cam) as Hst_cam; rewrite Ptrofs.unsigned_zero in Hst_cam;
    destruct (po70_tshort_zero_implies_s8_zero _ _ _ Hst_cam) as [Hcam16 Hcam8];
    destruct (uo_assign_unch_noblk _ _ _ _ _ _ _ _ (fun b _ => b <> bcam) (fun _ Hne => Hne eq_refl) Has_cam) as [Hu_cam Hnb_cam0];
    assert (Hnb_cam : uo_noblk_all bcc bola _ _) by (intros b0 _ _ Hvb Hm; exact (Hnb_cam0 b0 Hvb Hm I)); clear Has_cam Hst_cam Hnb_cam0 end.
  uo_step_seq. uo_step_call Srdo Frdo.
  uo_step_seq. uo_step_call Sst5 Fst5. lazymatch goal with Hst5 : eval_funcall _ _ _ (Internal debug.f_stub_debug_5) _ _ _ _ |- _ => destruct (po70_exec_stub_debug_5 _ _ _ _ _ _ Hst5) as (-> & -> & _); clear Hst5 end.
  uo_step_seq. lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ _ |- _ =>
    inv Ha; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      eapply uo_eval_gvar_lval in Hl; [destruct Hl as (E1 & E2 & E3); rewrite E1, E2, E3 in *; clear E1 E2 E3 | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sol] end end.
  lazymatch goal with Has : assign_loc _ _ _ bol _ _ _ _ |- _ =>
    destruct (uo_assign_unch_noblk _ _ _ _ _ _ _ _ (fun b _ => b <> bol) (fun _ Hne => Hne eq_refl) Has) as [Hu_ol Hnb_ol0];
    assert (Hnb_ol : uo_noblk_all bcc bola _ _) by (
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar object_list_processor._gObjectListArray _) _, Hca : sem_cast _ _ _ _ = Some _ |- _ => inv Hev;
        lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar object_list_processor._gObjectListArray _) _ _ _ |- _ =>
          eapply uo_eval_gvar_lval in Hl; [destruct Hl as (E1 & E2 & E3); rewrite E1, E2, E3 in *; clear E1 E2 E3 | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sola] end;
        lazymatch goal with Hd : deref_loc _ _ bola Ptrofs.zero Full _ |- _ =>
          inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end;
        intros b0 _ Hno Hvb Hm; exact (Hnb_ol0 b0 Hvb Hm (osr_sem_cast_no_blk b0 (Vptr bola Ptrofs.zero) _ _ _ _ (fun E => Hno (eq_sym E)) Hca)) end);
    clear Has Hnb_ol0 end.
  Local Ltac uo_clk Scd Fcd bola Hu Hnb := uo_step_seq; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Scall _ _ _)) (Sassign _ _)) _ _ _ _ |- _ => destruct (uo_exec_clk_store_nb _ _ bola _ _ _ _ _ _ _ _ _ _ Scd Fcd Hc) as (-> & _ & Hu & Hnb); clear Hc end.
  uo_clk Scd Fcd bola Hu_c1a Hnb_c1a. uo_step_seq. uo_step_call Scds Fcds. uo_clk Scd Fcd bola Hu_c2 Hnb_c2.
  uo_step_seq. uo_step_call Suto Futo. uo_step_seq. uo_step_call Samp Famp. uo_clk Scd Fcd bola Hu_c3 Hnb_c3.
  uo_step_seq. uo_step_call Sdoc Fdoc. uo_clk Scd Fcd bola Hu_c4 Hnb_c4. uo_step_seq. uo_step_call Sunt Funt. uo_clk Scd Fcd bola Hu_c5 Hnb_c5.
  uo_step_seq. uo_step_call Sudo Fudo. uo_clk Scd Fcd bola Hu_c6 Hnb_c6. uo_step_seq. uo_step_call Sump Fump. uo_clk Scd Fcd bola Hu_c7 Hnb_c7.
  uo_step_seq. lazymatch goal with Has0 : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) (Econst_int _ _)) _ _ _ _ |- _ =>
    destruct (uo_exec_cc_const_nb _ bcc bola _ _ _ _ _ _ _ _ Has0) as (-> & _ & Hu_c70 & Hnb_c70); clear Has0 end.
  uo_step_seq. uo_step_call Sprt Fprt. uo_step_seq.
  lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
    eapply uo_seq_norm in Hif; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hif as (? & ? & ? & ? & Hs & Hi & ->); inv Hs; inv Hi;
    lazymatch goal with Hbr : exec_stmt _ _ _ _ ?mA (if ?bb then _ else _) ?tA _ ?mB _ |- _ =>
      assert (Hts_br : tA = E0 /\ Mem.unchanged_on (fun b _ => b <> bts) mA mB /\ uo_noblk_all bcc bola mA mB) by (destruct bb;
            (eapply uo_seq_norm in Hbr; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hbr as (? & ? & ? & ? & Hs2 & Ha2 & ->); inv Hs2;
             eapply (uo_exec_gassign_int_nb _ bcc bola) in Ha2;
             [ destruct Ha2 as (-> & _ & Hu2 & Hnb2); rewrite E0_left; exact (conj eq_refl (conj Hu2 Hnb2))
             | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sts
             | intros vr Hev b0 _ _; inv Hev; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
               lazymatch goal with Hbi : sem_binary_operation _ ?op _ _ _ _ _ = Some _ |- _ =>
                 exact (uo_eval_binop_no_blk _ b0 op _ _ _ _ _ _ I Hbi) end ])); destruct Hts_br as [-> [Hu_ts2 Hnb_ts2]]; clear Hbr end end.
  lazymatch goal with Hpr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    eapply uo_seq_norm in Hpr; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hpr as (? & ? & ? & ? & Hs & Ha & ->); inv Hs;
    eapply (uo_exec_gassign_int_nb _ bcc bola) in Ha; [destruct Ha as (-> & _ & Hu_prev & Hnb_prev) | rewrite PTree.gso by uo_id_neq; apply PTree.gempty | exact Sprev |
      intros vr Hev b0 _ Hmb; inv Hev; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
      lazymatch goal with Hc : eval_expr _ _ _ _ (Evar object_list_processor._gObjectCounter _) _ |- _ =>
        inv Hc; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gso in * by uo_id_neq; rewrite PTree.gempty in *; discriminate |] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [eapply osr_mem_load_no_blk; [exact Hmb | eassumption] | discriminate | discriminate] end end ] end.
  eexists; exists bts, br1, br2, bcam, bol, bola, bcnt, bprev; repeat split; try assumption.
  lazymatch goal with |- PO70UpdateObjectsTraceNoBlk _ ?eb _ _ _ _ _ _ _ _ _ _ ?tt => unify eb bcc; let Hbg := fresh "Hbase_goal" in
    refine (let Hbg : PO70UpdateObjectsTrace (globalenv lp) bcc bts br1 br2 bcam bol bcnt bprev m_in m' tt := ltac:(econstructor;
        [ exact Hfr_cc | | exact Hcam16 | exact Hcam8 | eassumption | | eassumption | exact Hu_c2
        | eassumption | eassumption | exact Hu_c3 | eassumption | exact Hu_c4 | eassumption | exact Hu_c5
        | eassumption | exact Hu_c6 | eassumption | exact (Mem.unchanged_on_trans _ _ _ _ Hu_c7 Hu_c70) | eassumption | | exact Hu_fr | ];
        [ eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros ? ? (? & _) _; assumption] |];
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_c0 | intros ? ? (? & _) _; assumption] |];
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ts | intros ? ? (_ & ? & _) _; assumption] |];
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_r1 | intros ? ? (_ & _ & ? & _) _; assumption] |];
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_r2 | intros ? ? (_ & _ & _ & ? & _) _; assumption] |];
          eapply Mem.unchanged_on_implies; [exact Hu_cam | intros ? ? (_ & _ & _ & _ & ?) _; assumption]
        | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ol | intros ? ? [_ ?] _; assumption] | eapply Mem.unchanged_on_implies; [exact Hu_c1a | intros ? ? [? _] _; assumption]]
        | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ts2 | intros ? ? [? _] _; assumption] | eapply Mem.unchanged_on_implies; [exact Hu_prev | intros ? ? [_ ?] _; assumption]]
        | repeat (rewrite E0_left || rewrite E0_right || rewrite Eapp_assoc); reflexivity ])
      in Build_PO70UpdateObjectsTraceNoBlk _ _ _ _ _ _ _ _ _ _ _ _ _ Hbg
        (uo_noblk_all_trans _ _ _ _ _ Hnb_al (uo_noblk_all_trans _ _ _ _ _ Hnb_c0 (uo_noblk_all_trans _ _ _ _ _ Hnb_ts (uo_noblk_all_trans _ _ _ _ _ Hnb_r1 (uo_noblk_all_trans _ _ _ _ _ Hnb_r2 Hnb_cam)))))
        (uo_noblk_all_trans _ _ _ _ _ Hnb_ol Hnb_c1a) Hnb_c2 Hnb_c3 Hnb_c4 Hnb_c5 Hnb_c6 (uo_noblk_all_trans _ _ _ _ _ Hnb_c7 Hnb_c70)
        (uo_noblk_all_trans _ _ _ _ _ Hnb_ts2 Hnb_prev) Hnb_fr) end.
Qed.
