(* ======================================================================= *)
(* OpTopSave40Pure70.v -- 70-TU `save_file` Pure-28 (`t = E0`) &           *)
(* 12-Getter (`m' = m /\ t = E0`) Theorems (fresh 20:23+ `.vo` deps only). *)
(* ZERO `Admitted`, ZERO custom axioms, <= 260 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require math_util save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull OpSaveFileComplete40 OpTopSave40NoBlk70.
Local Open Scope Z_scope.

Definition s70_pure28_fns : list (ident * function) :=
  [ (save_file._stub_save_file_1, save_file.f_stub_save_file_1);
    (save_file._calc_checksum, save_file.f_calc_checksum);
    (save_file._verify_save_block_signature, save_file.f_verify_save_block_signature);
    (save_file._add_save_block_signature, save_file.f_add_save_block_signature);
    (save_file._get_coin_score_age, save_file.f_get_coin_score_age);
    (save_file._set_coin_score_age, save_file.f_set_coin_score_age);
    (save_file._touch_coin_score_age, save_file.f_touch_coin_score_age);
    (save_file._touch_high_score_ages, save_file.f_touch_high_score_ages);
    (save_file._save_file_collect_star_or_key, save_file.f_save_file_collect_star_or_key);
    (save_file._save_file_exists, save_file.f_save_file_exists);
    (save_file._save_file_get_max_coin_score, save_file.f_save_file_get_max_coin_score);
    (save_file._save_file_get_course_star_count, save_file.f_save_file_get_course_star_count);
    (save_file._save_file_get_total_star_count, save_file.f_save_file_get_total_star_count);
    (save_file._save_file_set_flags, save_file.f_save_file_set_flags);
    (save_file._save_file_clear_flags, save_file.f_save_file_clear_flags);
    (save_file._save_file_get_flags, save_file.f_save_file_get_flags);
    (save_file._save_file_get_star_flags, save_file.f_save_file_get_star_flags);
    (save_file._save_file_set_star_flags, save_file.f_save_file_set_star_flags);
    (save_file._save_file_get_course_coin_score, save_file.f_save_file_get_course_coin_score);
    (save_file._save_file_is_cannon_unlocked, save_file.f_save_file_is_cannon_unlocked);
    (save_file._save_file_set_cannon_unlocked, save_file.f_save_file_set_cannon_unlocked);
    (save_file._save_file_set_cap_pos, save_file.f_save_file_set_cap_pos);
    (save_file._save_file_get_cap_pos, save_file.f_save_file_get_cap_pos);
    (save_file._save_file_get_sound_mode, save_file.f_save_file_get_sound_mode);
    (save_file._save_file_move_cap_to_default_location, save_file.f_save_file_move_cap_to_default_location);
    (save_file._disable_warp_checkpoint, save_file.f_disable_warp_checkpoint);
    (save_file._check_if_should_set_warp_checkpoint, save_file.f_check_if_should_set_warp_checkpoint);
    (save_file._check_warp_checkpoint, save_file.f_check_warp_checkpoint) ].

Definition s70_pure28_callees : list ident :=
  map fst s70_pure28_fns ++ [save_file._vec3s_copy; save_file._vec3s_set].

Definition s70_12_getters : list (ident * function) :=
  [ (save_file._calc_checksum, save_file.f_calc_checksum);
    (save_file._verify_save_block_signature, save_file.f_verify_save_block_signature);
    (save_file._get_coin_score_age, save_file.f_get_coin_score_age);
    (save_file._save_file_exists, save_file.f_save_file_exists);
    (save_file._save_file_get_max_coin_score, save_file.f_save_file_get_max_coin_score);
    (save_file._save_file_get_course_star_count, save_file.f_save_file_get_course_star_count);
    (save_file._save_file_get_total_star_count, save_file.f_save_file_get_total_star_count);
    (save_file._save_file_get_flags, save_file.f_save_file_get_flags);
    (save_file._save_file_get_star_flags, save_file.f_save_file_get_star_flags);
    (save_file._save_file_get_course_coin_score, save_file.f_save_file_get_course_coin_score);
    (save_file._save_file_is_cannon_unlocked, save_file.f_save_file_is_cannon_unlocked);
    (save_file._save_file_get_sound_mode, save_file.f_save_file_get_sound_mode) ].

Local Ltac p70_find := repeat lazymatch goal with |- In (?id, _) ((?id, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Fixpoint s70_ro_stmt (ids : list ident) (s : statement) : bool :=
  match s with Sskip | Sset _ _ | Sbreak | Scontinue | Sgoto _ | Sreturn _ => true
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) ids
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => s70_ro_stmt ids a && s70_ro_stmt ids b
  | Slabel _ a => s70_ro_stmt ids a | Sswitch _ ls => s70_ro_ls ids ls end
with s70_ro_ls (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => s70_ro_stmt ids a && s70_ro_ls ids r end.

Local Lemma s70_ro_ls_select : forall ids n sl, s70_ro_ls ids sl = true -> s70_ro_stmt ids (seq_of_labeled_statement (select_switch n sl)) = true.
Proof.
  assert (Hs : forall ids l, s70_ro_ls ids l = true -> s70_ro_stmt ids (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros ids n sl H; apply Hs; unfold select_switch.
  assert (Hc : forall l, s70_ro_ls ids l = true -> s70_ro_ls ids (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => s70_ro_ls ids l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
  destruct (Hc sl H); destruct (select_switch_case n sl); assumption.
Qed.

Local Lemma s70_12_getters_ro_check : forallb (fun p => match fn_vars (snd p) with nil => true | _ => false end && s70_ro_stmt (map fst s70_12_getters) (fn_body (snd p))) s70_12_getters = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma s70_12_sub_all40 : forall fid fn, In (fid, fn) s70_12_getters -> In (fid, fn) save_file_all40_fns.
Proof.
  intros fid fn Hin; unfold s70_12_getters in Hin; cbn [In] in Hin;
    repeat (destruct Hin as [E | Hin]; [inv E; unfold save_file_all40_fns; p70_find |]); contradiction.
Qed.

Theorem op_full70_12_getters_readonly :
  forall lp fid fn vargs m t m' vres,
    jrb_linked_full_70 lp -> In (fid, fn) s70_12_getters ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres -> m' = m /\ t = E0.
Proof.
  intros lp fid fn vargs m t m' vres H70.
  pose proof (fun id0 f0 H0 => jrb_full70_resolves_save_all40 lp id0 f0 H70 H0) as Hres40; clear H70.
  set (ge := globalenv lp) in *.
  set (P_fc := fun (m0 : mem) (fd : fundef) (_ : list val) (tr : trace) (m1 : mem) (_ : val) =>
    (exists fid0 fn0, In (fid0, fn0) s70_12_getters /\ fd = Internal fn0) -> m1 = m0 /\ tr = E0).
  set (P_st := fun (e : env) (_ : temp_env) (m0 : mem) (s : statement) (tr : trace) (_ : temp_env) (m1 : mem) (_ : outcome) =>
    e = empty_env -> s70_ro_stmt (map fst s70_12_getters) s = true -> m1 = m0 /\ tr = E0).
  assert (Hmut : forall m0 fd va tr m1 vr, eval_funcall function_entry2 ge m0 fd va tr m1 vr -> P_fc m0 fd va tr m1 vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_fc P_st; cbn beta;
      try (intros; split; reflexivity); try (intros; cbn [s70_ro_stmt] in *; discriminate).
    - intros e le m0 optid a al tyargs tyres cc vf va fd tr m1 vr Hcf Hex Hal Hff Htf Hfc IH -> Hc.
      destruct a; cbn [s70_ro_stmt] in Hc; try discriminate; destruct t0; try discriminate.
      apply existsb_exists in Hc as (x & Hxin & Hxeq); apply Pos.eqb_eq in Hxeq; subst x.
      inv Hex; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end.
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
      apply in_map_iff in Hxin as ([id0 f0] & Hid & Hinf); cbn [fst] in Hid; rewrite <- Hid in *.
      destruct (Hres40 id0 f0 (s70_12_sub_all40 _ _ Hinf)) as (b' & Hs' & Hf').
      rewrite Genv.find_funct_find_funct_ptr in Hf'; assert (Efd : fd = Internal f0) by (unfold ge in *; congruence); subst fd.
      exact (IH (ex_intro _ id0 (ex_intro _ f0 (conj Hinf eq_refl)))).
    - intros e le m0 s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 H2]; destruct (IH1 He H1) as [-> ->]; exact (IH2 He H2).
    - intros e le m0 s1 s2 t1 le1 m1 out _ IH _ He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 _]; exact (IH He H1).
    - intros e le m0 a s1 s2 v1 b tr le1 m1 out _ _ _ IH He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 H2]; destruct b; [exact (IH He H1) | exact (IH He H2)].
    - intros e le m0 s1 s2 tr le1 m1 out1 out _ IH _ He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 _]; exact (IH He H1).
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 _ He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 H2]; destruct (IH1 He H1) as [-> ->]; exact (IH2 He H2).
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 He Hc; cbn [s70_ro_stmt] in Hc; apply andb_prop in Hc as [H1 H2]; destruct (IH1 He H1) as [-> ->]; destruct (IH2 He H2) as [-> ->]; exact (IH3 He ltac:(cbn [s70_ro_stmt]; rewrite H1, H2; reflexivity)).
    - intros e le m0 a tr v n sl le1 m1 out1 _ _ _ IH He Hc; cbn [s70_ro_stmt] in Hc; exact (IH He (s70_ro_ls_select _ _ _ Hc)).
    - intros m0 f va tr e le1 le2 m1 m2 out vr m3 Hfe Hex IH Horv Hfr (id0 & f0 & Hin & Ef); inv Ef; inv Hfe.
      pose proof s70_12_getters_ro_check as Hall; rewrite forallb_forall in Hall; specialize (Hall (id0, f0) Hin); cbn [snd] in Hall; apply andb_prop in Hall as [Hvn Hbd].
      destruct (fn_vars f0); [| discriminate]; lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
      lazymatch goal with Hfr0 : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr0; inv Hfr0 end; exact (IH eq_refl Hbd).
    - intros m0 ef ta tr0 cc va tr vr m1 Hec (? & ? & _ & Hbad); discriminate Hbad. }
  intros Hin Hfc; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ fid (ex_intro _ fn (conj Hin eq_refl)))).
Qed.

Local Fixpoint s70_calls_in (ids : list ident) (s : statement) : bool :=
  match s with Sskip | Sassign _ _ | Sset _ _ | Sbreak | Scontinue | Sgoto _ | Sreturn _ => true
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) ids
  | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => s70_calls_in ids a && s70_calls_in ids b
  | Slabel _ a => s70_calls_in ids a | Sswitch _ ls => s70_ls_calls_in ids ls end
with s70_ls_calls_in (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => s70_calls_in ids a && s70_ls_calls_in ids r end.

Local Lemma s70_ls_calls_select : forall ids n sl, s70_ls_calls_in ids sl = true -> s70_calls_in ids (seq_of_labeled_statement (select_switch n sl)) = true.
Proof.
  assert (Hs : forall ids l, s70_ls_calls_in ids l = true -> s70_calls_in ids (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros ids n sl H; apply Hs; unfold select_switch.
  assert (Hc : forall l, s70_ls_calls_in ids l = true -> s70_ls_calls_in ids (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => s70_ls_calls_in ids l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
  destruct (Hc sl H); destruct (select_switch_case n sl); assumption.
Qed.

Local Lemma s70_pure28_closed : forallb (fun p => forallb (fun v => negb (existsb (Pos.eqb (fst v)) s70_pure28_callees)) (fn_vars (snd p)) && s70_calls_in s70_pure28_callees (fn_body (snd p)))
  (s70_pure28_fns ++ [(save_file._vec3s_copy, math_util.f_vec3s_copy); (save_file._vec3s_set, math_util.f_vec3s_set)]) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma s70_pure28_sub_all40 : forall fid fn, In (fid, fn) s70_pure28_fns -> In (fid, fn) save_file_all40_fns.
Proof.
  intros fid fn Hin; unfold s70_pure28_fns in Hin; cbn [In] in Hin;
    repeat (destruct Hin as [E | Hin]; [inv E; unfold save_file_all40_fns; p70_find |]); contradiction.
Qed.

Theorem op_full70_pure28_trace_E0 :
  forall lp fid fn vargs m t m' vres,
    jrb_linked_full_70 lp -> In (fid, fn) s70_pure28_fns ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres -> t = E0.
Proof.
  intros lp fid fn vargs m t m' vres H70.
  pose proof (fun id0 f0 H0 => jrb_full70_resolves_save_all40 lp id0 f0 H70 H0) as Hres40.
  pose proof (jrb_full70_resolves_save_helpers lp H70) as (Hvc & Hvs & _); clear H70.
  set (ge := globalenv lp) in *.
  set (P_fc := fun (_ : mem) (fd : fundef) (_ : list val) (tr : trace) (_ : mem) (_ : val) =>
    ((exists fid0 fn0, In (fid0, fn0) s70_pure28_fns /\ fd = Internal fn0) \/ fd = Internal math_util.f_vec3s_copy \/ fd = Internal math_util.f_vec3s_set) -> tr = E0).
  set (P_st := fun (e : env) (_ : temp_env) (_ : mem) (s : statement) (tr : trace) (_ : temp_env) (_ : mem) (_ : outcome) =>
    s70_calls_in s70_pure28_callees s = true -> (forall id b ty, e ! id = Some (b, ty) -> ~ In id s70_pure28_callees) -> tr = E0).
  assert (Hmut : forall m0 fd va tr m1 vr, eval_funcall function_entry2 ge m0 fd va tr m1 vr -> P_fc m0 fd va tr m1 vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_fc P_st; cbn beta; try (intros; reflexivity); try (intros; cbn [s70_calls_in] in *; discriminate).
    - intros e le m0 optid a al tyargs tyres cc vf va fd tr m1 vr Hcf Hex Hal Hff Htf Hfc IH Hc He.
      destruct a; cbn [s70_calls_in] in Hc; try discriminate; destruct t0; try discriminate.
      apply existsb_exists in Hc as (x & Hxin & Hxeq); apply Pos.eqb_eq in Hxeq; subst x.
      inv Hex; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; [exfalso; exact (He _ _ _ ltac:(eassumption) Hxin) |].
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end.
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
      unfold s70_pure28_callees in Hxin; apply in_app_or in Hxin as [Hp | [<- | [<- | []]]].
      + apply in_map_iff in Hp as ([id0 f0] & Hid & Hinf); cbn [fst] in Hid; rewrite <- Hid in *.
        destruct (Hres40 id0 f0 (s70_pure28_sub_all40 _ _ Hinf)) as (b' & Hs' & Hf').
        rewrite Genv.find_funct_find_funct_ptr in Hf'; assert (Efd : fd = Internal f0) by (unfold ge in *; congruence); subst fd; exact (IH (or_introl (ex_intro _ id0 (ex_intro _ f0 (conj Hinf eq_refl))))).
      + destruct Hvc as (b1 & S1 & F1); rewrite Genv.find_funct_find_funct_ptr in F1; assert (Efd : fd = Internal math_util.f_vec3s_copy) by (unfold ge in *; congruence); subst fd; exact (IH (or_intror (or_introl eq_refl))).
      + destruct Hvs as (b2 & S2 & F2); rewrite Genv.find_funct_find_funct_ptr in F2; assert (Efd : fd = Internal math_util.f_vec3s_set) by (unfold ge in *; congruence); subst fd; exact (IH (or_intror (or_intror eq_refl))).
    - intros e le m0 s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 H2]; rewrite (IH1 H1 He), (IH2 H2 He); reflexivity.
    - intros e le m0 s1 s2 t1 le1 m1 out _ IH _ Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 _]; exact (IH H1 He).
    - intros e le m0 a s1 s2 v1 b tr le1 m1 out _ _ _ IH Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 H2]; destruct b; [exact (IH H1 He) | exact (IH H2 He)].
    - intros e le m0 s1 s2 tr le1 m1 out1 out _ IH _ Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 _]; exact (IH H1 He).
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 _ Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 H2]; rewrite (IH1 H1 He), (IH2 H2 He); reflexivity.
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hc He; cbn [s70_calls_in] in Hc; apply andb_prop in Hc as [H1 H2]; rewrite (IH1 H1 He), (IH2 H2 He), (IH3 ltac:(cbn [s70_calls_in]; rewrite H1, H2; reflexivity) He); reflexivity.
    - intros e le m0 a tr v n sl le1 m1 out1 _ _ _ IH Hc He; cbn [s70_calls_in] in Hc; exact (IH (s70_ls_calls_select _ _ _ Hc) He).
    - intros m0 f va tr e le1 le2 m1 m2 out vr m3 Hfe Hex IH Horv Hfr Hcase.
      assert (Hin30 : exists id0, In (id0, f) (s70_pure28_fns ++ [(save_file._vec3s_copy, math_util.f_vec3s_copy); (save_file._vec3s_set, math_util.f_vec3s_set)])).
      { destruct Hcase as [(id0 & f0 & Hin & Ef) | [Ef | Ef]]; inv Ef; [exists id0; apply in_or_app; left; exact Hin | exists save_file._vec3s_copy; apply in_or_app; right; left; reflexivity | exists save_file._vec3s_set; apply in_or_app; right; right; left; reflexivity]. }
      destruct Hin30 as [id0 Hin30]; inv Hfe.
      pose proof s70_pure28_closed as Hall; rewrite forallb_forall in Hall; specialize (Hall (id0, f) Hin30); cbn [snd] in Hall; apply andb_prop in Hall as [Hvs0 Hbd].
      assert (Hdisj : forall e0 mx vars my e1, (forall id b ty, e0 ! id = Some (b, ty) -> ~ In id s70_pure28_callees) ->
        (forall id ty, In (id, ty) vars -> ~ In id s70_pure28_callees) -> alloc_variables ge e0 mx vars e1 my ->
        forall id b ty, e1 ! id = Some (b, ty) -> ~ In id s70_pure28_callees).
      { intros e0 mx vars my e1 He0 Hv0 Hal; induction Hal; [exact He0 |].
        apply IHHal; [intros id1 bx1 ty1 Eg; destruct (peq id1 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact (Hv0 _ _ (or_introl eq_refl)) | rewrite PTree.gso in Eg by exact Hn; exact (He0 _ _ _ Eg)] | intros id1 ty1 Hi; exact (Hv0 _ _ (or_intror Hi))]. }
      apply IH; [exact Hbd | eapply Hdisj; [intros ? ? ? Eg; unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate | | eassumption]].
      intros id1 ty1 Hinv Hin_c; rewrite forallb_forall in Hvs0; specialize (Hvs0 (id1, ty1) Hinv); cbn [fst] in Hvs0;
        assert (Ex : existsb (Pos.eqb id1) s70_pure28_callees = true) by (apply existsb_exists; exists id1; split; [exact Hin_c | apply Pos.eqb_refl]); rewrite Ex in Hvs0; discriminate.
    - intros m0 ef ta tr0 cc va tr vr m1 Hec [(? & ? & _ & Hbad) | [Hbad | Hbad]]; discriminate Hbad. }
  intros Hin Hfc; exact (Hmut _ _ _ _ _ _ Hfc (or_introl (ex_intro _ fid (ex_intro _ fn (conj Hin eq_refl))))).
Qed.
