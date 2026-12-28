(* ======================================================================= *)
(* OpTopSave40NoBlk70B.v -- Universal 70-TU Pointer Non-Leakage Across ALL *)
(* 40/40 `save_file.prog` Functions (`b_save` & `b_ew`) Using ONLY Frozen  *)
(* `JRBTopSpec.spec_extcall_abi_ok`! ZERO `Admitted`, <= 250 lines.        *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require math_util save_file sound_init.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpSaveFileComplete40
  OpSaveHwAbi OpEepromRetryLoops OpFull70TuCallCollapse OpTopFull70Engine
  OpTopROTables70 OpSaveFileMenu70 OpTopSave40NoBlk70.
Local Open Scope Z_scope.

Local Lemma n70_sem_unary_no_blk : forall b0 op v1 t1 m v,
  val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.

Local Lemma n70_sem_binary_no_blk : forall (ge : genv) b0 op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros ge b0 op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.

Local Lemma n70_eval_expr_no_blk :
  forall (ge : genv) b0 e le m ids a v, mem_no_blk_ptr b0 m ->
    (forall id w, In id ids -> le ! id = Some w -> val_no_blk b0 w) ->
    eval_expr ge e le m a v -> sf_expr_no_blk ids a = true -> val_no_blk b0 v.
Proof.
  intros ge b0 e le m ids a v Hm Hle Hex; induction Hex; intros Hsf; cbn [sf_expr_no_blk] in Hsf; try exact I; try discriminate.
  - apply existsb_exists in Hsf as (x & Hx & E); apply Pos.eqb_eq in E; subst x; exact (Hle _ _ Hx H).
  - destruct op; try (eapply n70_sem_unary_no_blk; [exact (IHHex Hsf) | exact H]).
    unfold sem_unary_operation, sem_notbool, option_map in H; destruct (bool_val _ _ _) as [[]|]; inv H; exact I.
  - assert (Hcmp : forall c, sem_cmp c v1 (typeof a1) v2 (typeof a2) m = Some v -> val_no_blk b0 v)
      by (intros c Hc; unfold sem_cmp, cmp_ptr, sem_binarith in Hc;
          repeat match type of Hc with
          | option_map Val.of_bool ?x = Some _ => destruct x as [[]|]; inv Hc; exact I
          | Some _ = Some _ => inv Hc; unfold Val.of_bool; lazymatch goal with |- context [if ?b then _ else _] => destruct b; exact I | _ => exact I end
          | None = Some _ => discriminate Hc
          | context [match ?x with _ => _ end] => destruct x; try discriminate Hc end; exact I).
    destruct op; try (apply andb_prop in Hsf as [H1 H2]; eapply n70_sem_binary_no_blk; [exact (IHHex1 H1) | exact (IHHex2 H2) | exact H]); try exact (Hcmp _ H).
    destruct (typeof a1), (typeof a2); try (apply andb_prop in Hsf as [H1 H2]; eapply n70_sem_binary_no_blk; [exact (IHHex1 H1) | exact (IHHex2 H2) | exact H]).
    unfold sem_binary_operation, sem_sub, classify_sub, typeconv in H; cbn in H; destruct v1, v2; try discriminate.
    destruct (eq_block _ _); [| discriminate]; destruct (zlt 0 (sizeof ge t) && zle (sizeof ge t) Ptrofs.max_signed); [inv H; unfold Vptrofs; destruct Archi.ptr64; exact I | discriminate].
  - eapply osr_sem_cast_no_blk; [exact (IHHex Hsf) | exact H].
  - inv H0; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | | | inv H1; exact I];
      inv H; cbn [sf_expr_no_blk typeof] in *;
      lazymatch goal with Ht : is_int_type ?t0 = true |- _ => destruct t0 as [| sz sg at0 | | | | | | |]; cbn [is_int_type access_mode] in *; try discriminate; destruct sz; try destruct sg; discriminate end.
Qed.

Local Lemma n70_args_int_ok_eval :
  forall (ge : genv) b0 e le m ids al tys vargs, mem_no_blk_ptr b0 m ->
    (forall id w, In id ids -> le ! id = Some w -> val_no_blk b0 w) ->
    eval_exprlist ge e le m al tys vargs -> sf_args_int_ok ids al tys = true ->
    Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b0 v) tys vargs.
Proof.
  intros ge b0 e le m ids al tys vargs Hm Hle Hal; induction Hal; intros Hsf; cbn [sf_args_int_ok] in Hsf; [constructor |].
  apply andb_prop in Hsf as [H1 H2]; constructor; [| exact (IHHal H2)].
  intro Hint; rewrite Hint in H1; eapply osr_sem_cast_no_blk; [exact (n70_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle H H1) | exact H0].
Qed.

Local Lemma n70_ls_no_ptr_select : forall ids n sl, sf_ls_no_ptr_leak ids sl = true -> sf_stmt_no_ptr_leak ids (seq_of_labeled_statement (select_switch n sl)) = true.
Proof.
  assert (Hs : forall ids l, sf_ls_no_ptr_leak ids l = true -> sf_stmt_no_ptr_leak ids (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros ids n sl H; apply Hs; unfold select_switch.
  assert (Hc : forall l, sf_ls_no_ptr_leak ids l = true -> sf_ls_no_ptr_leak ids (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => sf_ls_no_ptr_leak ids l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
  destruct (Hc sl H); destruct (select_switch_case n sl); assumption.
Qed.

Local Lemma n70_alloc_vars_no_callee : forall (ge : genv) e m vars e' m',
  (forall id b ty, e ! id = Some (b, ty) -> ~ In id save_file_closed_callees) ->
  (forall id ty, In (id, ty) vars -> ~ In id save_file_closed_callees) ->
  alloc_variables ge e m vars e' m' -> forall id b ty, e' ! id = Some (b, ty) -> ~ In id save_file_closed_callees.
Proof.
  intros ge e m vars e' m' He Hvs Hal; induction Hal; [exact He |].
  apply IHHal; [intros id0 b0 ty0 Eg; destruct (peq id0 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact (Hvs _ _ (or_introl eq_refl)) | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg)] | intros id0 ty0 Hi; exact (Hvs _ _ (or_intror Hi))].
Qed.

Local Lemma n70_bind_params_int_no_blk : forall b0 ids params vargs le le',
  (forall id v, In id ids -> le ! id = Some v -> val_no_blk b0 v) ->
  (forall id ty, In (id, ty) params -> In id ids -> is_int_type ty = true) ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) params vargs ->
  bind_parameter_temps params vargs le = Some le' ->
  forall id v, In id ids -> le' ! id = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ids params; induction params as [| [pid pty] r IH]; intros vargs le le' Hle Hty Hfa Hbp; destruct vargs as [| v vr]; cbn in Hbp; try discriminate; [inv Hbp; exact Hle |].
  inversion Hfa as [| ? ? ? ? Hhd Htl]; subst; cbn [snd] in Hhd.
  eapply IH; [| intros id ty Hin; exact (Hty _ _ (or_intror Hin)) | exact Htl | exact Hbp].
  intros id v0 Hin Eg; destruct (peq id pid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact (Hhd (Hty _ _ (or_introl eq_refl) Hin)) | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin Eg)].
Qed.

Local Lemma n70_sf_int_ids_only_int : forall fn id ty,
  list_norepet (var_names (fn_params fn)) -> list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) ->
  In (id, ty) (fn_params fn) -> In id (sf_int_ids fn) -> is_int_type ty = true.
Proof.
  intros fn id ty Hnr Hdis Hinp Hin; unfold sf_int_ids in Hin.
  apply in_map_iff in Hin as ([i1 t1] & <- & Hfil); apply filter_In in Hfil as [Hin1 Ht1]; cbn [fst snd] in *.
  apply in_app_or in Hin1 as [H1 | H2].
  - assert (Et : t1 = ty) by (clear -Hnr Hinp H1; induction (fn_params fn) as [| [a b] r IH]; cbn in *; [contradiction |]; inv Hnr; destruct Hinp as [E1 | H1a], H1 as [E2 | H2a]; [inv E1; inv E2; reflexivity | inv E1; exfalso; apply H2; apply in_map_iff; exists (i1, t1); auto | inv E2; exfalso; apply H2; apply in_map_iff; exists (i1, ty); auto | exact (IH H3 H1a H2a)]).
    subst; exact Ht1.
  - exfalso; eapply (Hdis i1 i1); [apply in_map_iff; exists (i1, ty); auto | apply in_map_iff; exists (i1, t1); auto | reflexivity].
Qed.

Local Lemma n70_forall2_type_of_params : forall b0 ps vargs,
  Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b0 v) (type_of_params ps) vargs ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vargs.
Proof. induction ps as [| [i t] r IH]; intros vargs H; destruct vargs; inversion H; subst; constructor; auto. Qed.

(** Universal 70-TU pointer non-leakage across ALL 40/40 `save_file.prog`
    functions using ONLY frozen `JRBTopSpec.spec_extcall_abi_ok`! *)
Theorem op_full70_save_file_all40_preserve_no_blk :
  forall lp b_save bm b_pool,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    forall fid fn vargs m t m' vres,
      In (fid, fn) save_file_all40_fns ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
      Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs ->
      eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres.
Proof.
  intros lp b_save bm b_pool H70 Habi Hsv.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as ((b_bz & Hbz & _) & (b_bc & Hbc & _) & (b_ew & Hew & _)).
  destruct (jrb_full70_resolves_save_ext_read lp H70) as (b_er & Her & _).
  set (ge := globalenv lp) in *.
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
    ((exists fid fn, In (fid, fn) save_file_all40_fns /\ fd = Internal fn /\
        Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs) \/
     fd = Internal math_util.f_vec3s_copy \/ fd = Internal math_util.f_vec3s_set \/ fd = Internal sound_init.f_set_sound_mode \/
     fd = External (EF_external "bzero"%string sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default \/
     fd = External (EF_external "bcopy"%string sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default \/
     fd = External (EF_external "osEepromLongRead"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default \/
     fd = External (EF_external "osEepromLongWrite"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default) ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres).
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    forall ids, sf_stmt_no_ptr_leak ids s = true ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
      (forall id v, In id ids -> le ! id = Some v -> val_no_blk b_save v) ->
      (forall id b ty, e ! id = Some (b, ty) -> b <> b_save /\ ~ In id save_file_closed_callees) ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      (forall id v, In id ids -> le' ! id = Some v -> val_no_blk b_save v) /\
      match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_fc P_st; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha ids Hsf Hvb Hm Hle He; clear H70.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [_ Hr2].
      assert (Hv : val_no_blk b_save v) by (eapply osr_sem_cast_no_blk; [exact (n70_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hr2) | exact Hca]).
      destruct (f70_assign_loc_no_blk ge b_save _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm']; repeat split; assumption.
    - intros e le m id a v Hex ids Hsf Hvb Hm Hle He; clear H70.
      cbn [sf_stmt_no_ptr_leak] in Hsf; repeat split; try assumption; try exact I.
      intros id0 v0 Hin Eg; destruct (peq id0 id) as [-> | Hn];
        [rewrite PTree.gss in Eg; inv Eg; assert (Eex : existsb (Pos.eqb id) ids = true) by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]); rewrite Eex in Hsf; exact (n70_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hsf)
        | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres Hcf Hex Hal Hff Htf Hfc IH ids Hsf Hvb Hm Hle He.
      destruct a; cbn [sf_stmt_no_ptr_leak] in Hsf; try discriminate Hsf;
        lazymatch type of Hex with eval_expr _ _ _ _ (Evar ?fid ?tf) _ =>
          destruct tf; try discriminate Hsf;
          lazymatch type of Hex with eval_expr _ _ _ _ (Evar _ (Tfunction ?tys _ _)) _ =>
            apply andb_prop in Hsf as [Hfid Hargs]; apply existsb_exists in Hfid as (x & Hxin & Hxeq); apply Pos.eqb_eq in Hxeq; subst x;
            cbn [typeof classify_fun] in Hcf; injection Hcf as <- <- <-; inversion Hex; subst;
            lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl; subst end; [exfalso; exact (proj2 (He _ _ _ ltac:(eassumption)) Hxin) |];
            lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inversion Hd; subst; try (lazymatch goal with Em : access_mode _ = _ |- _ => cbn [access_mode] in Em; discriminate Em end) end;
            cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
            pose proof (r70_closed_callee_resolve lp fid _ f H70 Hxin ltac:(eassumption) Hff) as Hres; clear H70;
            assert (Hfa_ty : Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b_save v) tys vargs) by (eapply n70_args_int_ok_eval; eassumption);
            assert (Hpost : Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres) by
              (destruct Hres as [(fn & Hin_fn & ->) | Hoth];
               [cbn [type_of_fundef] in Htf; inv Htf; exact (IH Hvb Hm (or_introl (ex_intro _ fid (ex_intro _ fn (conj Hin_fn (conj eq_refl (n70_forall2_type_of_params _ _ _ Hfa_ty))))))) | exact (IH Hvb Hm (or_intror Hoth))]);
            destruct Hpost as (Hv' & Hm' & Hvr); split; [exact Hv' | split; [exact Hm' | split; [| exact I]]];
            destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle];
            intros id0 v0 Hin0 Eg; destruct (peq id0 oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin0 Eg)]
          end end.
    - intros; clear H70; cbn [sf_stmt_no_ptr_leak] in *; discriminate.
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2]; destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 ids H2 Hv1 Hm1 Hle1 He).
    - intros e le m s1 s2 t le1 m1 out _ IH _ ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 _]; exact (IH ids H1 Hvb Hm Hle He).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2]; destruct b; [exact (IH ids H1 Hvb Hm Hle He) | exact (IH ids H2 Hvb Hm Hle He)].
    - intros; repeat split; auto.
    - intros e le m a v Hex ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; repeat split; try assumption; exact (n70_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hsf).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hout_eq ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 _]; destruct (IH ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; inv Hout_eq; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hout_eq ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2]; destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 ids H2 Hv1 Hm1 Hle1 He) as (Hv2 & Hm2 & Hle2 & Ho2); repeat split; try assumption; inv Hout_eq; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2]; destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 ids H2 Hv1 Hm1 Hle1 He) as (Hv2 & Hm2 & Hle2 & _); apply (IH3 ids); [cbn [sf_stmt_no_ptr_leak]; rewrite H1, H2; reflexivity | exact Hv2 | exact Hm2 | exact Hle2 | exact He].
    - intros e le m a t v n sl le1 m1 out1 _ _ _ IH ids Hsf Hvb Hm Hle He; clear H70; cbn [sf_stmt_no_ptr_leak] in Hsf; destruct (IH ids (n70_ls_no_ptr_select ids n sl Hsf) Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; destruct out1; cbn; exact Ho1.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr Hvb Hm [(fid & fn & Hin & Ef & Hfa) | [Ef | [Ef | [Ef | [Hbad | [Hbad | [Hbad | Hbad]]]]]]]; try discriminate Hbad.
      + clear H70; inv Ef; pose proof (proj2 (proj2 save_file_all40_exact_and_no_ptr_leak)) as Hall; rewrite forallb_forall in Hall; specialize (Hall (fid, fn) Hin); unfold sf_fn_no_ptr_leak in Hall; cbn [snd] in Hall; apply andb_prop in Hall as [Hrv Hst]; apply andb_prop in Hrv as [_ Hvars_nc]; inv Hfe.
        lazymatch goal with Hnrp : list_norepet (var_names (fn_params fn)), Hdis : list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)), Hal : alloc_variables _ empty_env m (fn_vars fn) e m1, Hbp : bind_parameter_temps (fn_params fn) vargs (create_undef_temps (fn_temps fn)) = Some le1 |- _ =>
          destruct (f70_alloc_vars_no_blk ge b_save empty_env m (fn_vars fn) e m1 Hvb Hm (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
          assert (He1_nc : forall id b ty, e ! id = Some (b, ty) -> ~ In id save_file_closed_callees) by
            (eapply n70_alloc_vars_no_callee; [intros id b ty Eg; unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate | intros id ty Hinv Hin_c; rewrite forallb_forall in Hvars_nc; specialize (Hvars_nc (id, ty) Hinv); cbn [fst] in Hvars_nc; assert (Eex : existsb (Pos.eqb id) save_file_closed_callees = true) by (apply existsb_exists; exists id; split; [exact Hin_c | apply Pos.eqb_refl]); rewrite Eex in Hvars_nc; discriminate | exact Hal]);
          assert (Hle1 : forall id v, In id (sf_int_ids fn) -> le1 ! id = Some v -> val_no_blk b_save v) by
            (eapply n70_bind_params_int_no_blk; [intros id v _ Eg; exact (f70_create_undef_no_blk b_save (fn_temps fn) id v Eg) | intros id ty Hinp Hid; exact (n70_sf_int_ids_only_int fn id ty Hnrp Hdis Hinp Hid) | exact Hfa | exact Hbp]);
          destruct (IH (sf_int_ids fn) Hst Hv1 Hm1 Hle1 (fun id b ty Eg => conj (He1 id b ty Eg) (He1_nc id b ty Eg))) as (Hv2 & Hm2 & _ & Hout);
          destruct (f70_free_list_no_blk b_save (blocks_of_env ge e) m2 m3 Hv2 Hm2 (fun b lo hi Hinb => ltac:(unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b0 ty0]] & E0 & HinE); cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)))) Hfr) as [Hv3 Hm3];
          split; [exact Hv3 | split; [exact Hm3 |]]; destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
          [destruct (fn_return fn); cbn in Horv; try contradiction; subst vres; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Hout | exact Hcast] | destruct (fn_return fn); cbn in Horv; try contradiction; subst vres; exact I] end.
      + inv Ef; eapply op_vec3s_both_preserve_no_blk; [left; reflexivity | exact Hvb | exact Hm | econstructor; eassumption].
      + inv Ef; eapply op_vec3s_both_preserve_no_blk; [right; reflexivity | exact Hvb | exact Hm | econstructor; eassumption].
      + inv Ef; destruct (op_full70_set_sound_mode_preserves_save lp b_save vargs m t m3 vres H70 Hsv (eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfe Hex Horv Hfr)) as (_ & -> & Enb & _ & Hnb); split; [unfold Mem.valid_block; rewrite Enb; exact Hvb | split; [exact (Hnb b_save Hm) | exact I]].
    - intros m ef targs tres cc vargs t vres m' Hec Hvb Hm [(? & ? & _ & Hbad & _) | [Hbad | [Hbad | [Hbad | Hext]]]]; try discriminate Hbad.
      destruct Habi as (Hb0 & Hbc0 & _ & _ & Her0 & Hew0 & _).
      assert (Hno1 : forall m1, (forall b o mv, Mem.loadbytes m1 b o 1 = Some [mv] -> memval_no_blk b_save mv) -> mem_no_blk_ptr b_save m1).
      { intros m1 H1 b ofs n bs mv Hlb Hin; destruct (In_nth bs mv Undef Hin) as (k & Hk & <-).
        pose proof (loadbytes_1_extract m1 b ofs n bs k Hlb Hk) as Hlk; exact (H1 _ _ _ Hlk). }
      assert (Hrev : forall P m1 m2 b o mv, Mem.unchanged_on P m1 m2 -> Mem.nextblock m2 = Mem.nextblock m1 -> P b o -> Mem.loadbytes m2 b o 1 = Some [mv] -> Mem.loadbytes m1 b o 1 = Some [mv]).
      { intros P m1 m2 b o mv Hu Enb HP Hlb'; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb') as Hrp'.
        assert (Hvb1 : Mem.valid_block m1 b) by (unfold Mem.valid_block; rewrite <- Enb; exact (Mem.perm_valid_block _ _ _ _ _ (Hrp' o ltac:(lia)))).
        assert (Hrp : Mem.range_perm m1 b o (o + 1) Cur Readable) by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb1) (Hrp' o ltac:(lia)))).
        destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb].
        assert (H2 : Mem.loadbytes m2 b o 1 = Some bs) by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
        rewrite Hlb' in H2; inv H2; exact Hlb. }
      assert (Hvb' : Mem.valid_block m' b_save) by (eapply external_call_valid_block; eassumption).
      destruct Hext as [E | [E | [E | E]]]; inv E.
      + destruct (Hb0 _ _ _ _ _ _ Hec) as (bd & od & len & -> & _ & -> & Enb & Hu & Hwr).
        split; [exact Hvb' | split; [| exact I]]; apply Hno1; intros b o mv Hlb'.
        destruct (peq b bd) as [-> | Hn]; [| eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_introl Hn) Hlb') | left; reflexivity]].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od)) as [Hl | Hge]; [eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_introl Hl)) Hlb') | left; reflexivity] |].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.unsigned len)) as [Hlt | Hr]; [rewrite (Hwr o (conj (Z.ge_le _ _ Hge) Hlt)) in Hlb'; inv Hlb'; exact I | eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_intror (Z.ge_le _ _ Hr))) Hlb') | left; reflexivity]].
      + destruct (Hbc0 _ _ _ _ _ _ Hec) as (bs & os & bd & od & len & -> & _ & -> & Enb & Hu & Hcp).
        split; [exact Hvb' | split; [| exact I]]; apply Hno1; intros b o mv Hlb'.
        destruct (peq b bd) as [-> | Hn]; [| eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_introl Hn) Hlb') | left; reflexivity]].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od)) as [Hl | Hge]; [eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_introl Hl)) Hlb') | left; reflexivity] |].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.unsigned len)) as [Hlt | Hr];
          [pose proof (Hcp (o - Ptrofs.unsigned od) ltac:(lia)) as Ecp; replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ecp by lia; rewrite Ecp in Hlb'; eapply Hm; [exact Hlb' | left; reflexivity]
          | eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_intror (Z.ge_le _ _ Hr))) Hlb') | left; reflexivity]].
      + destruct (Her0 _ _ _ _ _ _ Hec) as (mq & addr & bd & od & nby & st & -> & -> & Enb & [[-> _] | (bs & Hlen & Hnn & _ & _ & Hu & Hwr)]); [exact (conj Hvb' (conj Hm I)) |].
        split; [exact Hvb' | split; [| exact I]]; apply Hno1; intros b o mv Hlb'.
        destruct (peq b bd) as [-> | Hn]; [| eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_introl Hn) Hlb') | left; reflexivity]].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od)) as [Hl | Hge]; [eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_introl Hl)) Hlb') | left; reflexivity] |].
        destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.signed nby)) as [Hlt | Hr];
          [destruct (nth_error bs (Z.to_nat (o - Ptrofs.unsigned od))) as [by0|] eqn:En; [| exfalso; exact (proj2 (nth_error_Some bs (Z.to_nat (o - Ptrofs.unsigned od))) ltac:(lia) En)];
           pose proof (Hwr _ _ En) as Ewr; rewrite Z2Nat.id in Ewr by lia; replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ewr by lia; rewrite Ewr in Hlb'; inv Hlb'; exact I
          | eapply Hm; [exact (Hrev _ _ _ _ _ _ Hu Enb (or_intror (or_intror (Z.ge_le _ _ Hr))) Hlb') | left; reflexivity]].
      + destruct (Hew0 _ _ _ _ _ _ Hec) as (_ & _ & _ & _ & _ & st & _ & -> & -> & _); exact (conj Hvb' (conj Hm I)). }
  intros fid fn vargs m t m' vres Hin Hvb Hm Hfa Hfc.
  exact (Hmut _ _ _ _ _ _ Hfc Hvb Hm (or_introl (ex_intro _ fid (ex_intro _ fn (conj Hin (conj eq_refl Hfa)))))).
Qed.
