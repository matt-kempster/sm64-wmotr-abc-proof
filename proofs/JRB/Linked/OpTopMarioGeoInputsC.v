(* OpTopMarioGeoInputsC.v — Exact `ClightBigstep` frame lemmas for
   `find_floor`, `find_ceil`, and `vec3f_find_ceil`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario math_util surface_collision level_update area audio_external.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpTopMarioGeoInputsA OpTopMarioGeoInputsB.

Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog prog_comp_env.
Module M := mario.
Module SC := surface_collision.
Module LU := level_update.

Lemma tmi_geo_write_globals_sub : forall (ge : genv) (W : block -> Z -> Prop) (av : list ident),
  tmi_geo_globals_disj ge W ->
  forallb (fun id => tmi_in_id id tmi_geo_write_globals) av = true ->
  forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o.
Proof.
  intros ge W av Hgd Hsub id b Hin Hs o.
  apply forallb_forall with (x := id) in Hsub; [| exact Hin].
  apply tmi_in_id_spec in Hsub; exact (Hgd id b Hsub Hs o).
Qed.

(** Check callee's last arg: 0=none, 1=&local in lv, 2=param in ap. *)
Definition tmi_call_arg_ok (lv ap : list ident) (mode : Z) (args : list expr) : bool :=
  match mode with
  | 0 => true
  | 1 => match rev args with Eaddrof (Evar id _) _ :: _ => tmi_in_id id lv | _ => false end
  | 2 => match rev args with Etempvar id _ :: _ => tmi_in_id id ap | _ => false end
  | _ => false
  end.

Definition tmi_bv4_b (ty : type) : bool :=
  match access_mode ty with By_value ch => size_chunk ch <=? 4 | _ => false end.

Fixpoint tmi_deref_only_ok (av lv ap ac : list ident) (cmode : Z) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (tmi_in_id id ap)
  | Sassign lhs _ =>
      tmi_bv4_b (typeof lhs) &&
      match lhs with
      | Evar id _ => tmi_in_id id (av ++ lv)
      | Efield e' _ _ => tmi_field_evar_root av e'
      | Ederef (Etempvar t _) _ => tmi_in_id t ap
      | _ => false
      end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      tmi_deref_only_ok av lv ap ac cmode s1 && tmi_deref_only_ok av lv ap ac cmode s2
  | Sswitch _ ls => tmi_lderef_only_ok av lv ap ac cmode ls
  | Slabel _ s1 => tmi_deref_only_ok av lv ap ac cmode s1
  | Scall optid (Evar fid fty) args =>
      match optid with Some id => negb (tmi_in_id id ap) | None => true end &&
      match fty with Tfunction ptys _ _ =>
        tmi_in_id fid ac && tmi_call_arg_ok lv ap cmode args &&
        (match cmode with 1 | 2 => match rev ptys with Tpointer _ _ :: _ => true | _ => false end | _ => true end)
      | _ => false end
  | _ => false
  end
with tmi_lderef_only_ok (av lv ap ac : list ident) (cmode : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => tmi_deref_only_ok av lv ap ac cmode s && tmi_lderef_only_ok av lv ap ac cmode ls'
  end.

Local Lemma tmi_select_switch_deref_ok : forall av lv ap ac cmode n ls,
  tmi_lderef_only_ok av lv ap ac cmode ls = true ->
  tmi_deref_only_ok av lv ap ac cmode (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros av lv ap ac cmode n ls H.
  assert (Hseq : forall ls', tmi_lderef_only_ok av lv ap ac cmode ls' = true ->
    tmi_deref_only_ok av lv ap ac cmode (seq_of_labeled_statement ls') = true).
  { induction ls'; cbn; intro Hl; [reflexivity |]. apply andb_true_iff in Hl as [H1 H2]; rewrite H1, (IHls' H2); reflexivity. }
  apply Hseq; unfold select_switch; destruct (select_switch_case n ls) eqn:Hc.
  - revert l Hc H; induction ls; cbn; intros l0 Heq Hp; [discriminate |].
    apply andb_true_iff in Hp as [H1 H2]; destruct o; [destruct (zeq z n); [inv Heq; cbn; rewrite H1, H2; reflexivity |] |]; exact (IHls l0 Heq H2).
  - clear Hc; induction ls; cbn in *; [reflexivity |].
    apply andb_true_iff in H as [H1 H2]; destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity].
Qed.

Local Lemma tmi_eval_exprlist_last : forall ge e le m args tys va a0 ty0,
  eval_exprlist ge e le m args tys va ->
  hd_error (rev args) = Some a0 ->
  hd_error (rev tys) = Some ty0 ->
  exists v v0, hd_error (rev va) = Some v0 /\ eval_expr ge e le m a0 v /\ sem_cast v (typeof a0) ty0 m = Some v0.
Proof.
  intros ge e le m args tys va a0 ty0 He; revert a0 ty0; induction He; intros a0 ty0 Hhd Ht; [cbn in Hhd; discriminate |].
  cbn [rev] in *; destruct (rev bl) eqn:Hr.
  - destruct bl; [| assert (Hn : rev (e0 :: bl) <> []) by (cbn; intro Hx; apply app_eq_nil in Hx; discriminate (proj2 Hx)); congruence].
    inv He; cbn in Hhd, Ht; inv Hhd; inv Ht; cbn; eexists; eexists; exact (conj eq_refl (conj H H0)).
  - cbn [app hd_error] in Hhd.
    assert (Htl : rev tyl <> []).
    { clear -He Hr; intro Hx; apply (f_equal (@length _)) in Hx; rewrite rev_length in Hx.
      apply (f_equal (@length _)) in Hr; rewrite rev_length in Hr.
      assert (Hl : length tyl = length bl) by (clear -He; induction He; cbn; auto).
      rewrite Hl in Hx; cbn [length] in Hx, Hr; lia. }
    destruct (rev tyl) eqn:Hrt; [congruence |].
    cbn [app hd_error] in Ht.
    destruct (IHHe a0 ty0 Hhd Ht) as (v & v0 & Hv & Hex & Hsc).
    exists v, v0; split; [| exact (conj Hex Hsc)].
    assert (Hnr : rev vl <> []).
    { clear -He Hr; intro Hx; apply (f_equal (@length _)) in Hx; rewrite rev_length in Hx.
      apply (f_equal (@length _)) in Hr; rewrite rev_length in Hr.
      assert (Hl : length vl = length bl) by (clear -He; induction He; cbn; auto).
      rewrite Hl in Hx; cbn [length] in Hx, Hr; lia. }
    destruct (rev vl) eqn:Hrv; [congruence |].
    cbn [app hd_error]; exact Hv.
Qed.

Local Lemma tmi_sem_cast_vptr : forall v ty1 ty2 m b o v0,
  (match ty2 with Tpointer _ _ => True | _ => False end) ->
  v = Vptr b o -> sem_cast v ty1 ty2 m = Some v0 -> v0 = Vptr b o.
Proof.
  intros v ty1 ty2 m b o v0 Hptr -> Hsc.
  destruct ty2; try contradiction.
  unfold sem_cast, classify_cast in Hsc; cbn [Archi.ptr64] in Hsc.
  destruct ty1; cbn [Archi.ptr64] in Hsc; try discriminate;
    repeat match type of Hsc with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    inv Hsc; reflexivity.
Qed.

Local Lemma tmi_exec_deref_only :
  forall (ge : genv) e le m s t le' m' out av lv ap ac (cmode : Z) (W : block -> Z -> Prop) (bp : block) (op : ptrofs),
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    tmi_deref_only_ok av lv ap ac cmode s = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b ty, In id av -> e ! id = Some (b, ty) -> forall o, ~ W b o) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall id, In id lv -> exists b ty, e ! id = Some (b, ty) /\ forall o, ~ W b o) ->
    (forall id, In id ap -> le ! id = Some (Vptr bp op)) ->
    (forall i, Ptrofs.unsigned op <= i < Ptrofs.unsigned op + 4 -> ~ W bp i) ->
    (forall fid, In fid ac -> e ! fid = None) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) ->
       (cmode = 1 -> exists b0, hd_error (rev va) = Some (Vptr b0 Ptrofs.zero) /\ forall o, ~ W b0 o) ->
       (cmode = 2 -> hd_error (rev va) = Some (Vptr bp op)) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m' /\ (forall id, In id ap -> le' ! id = le ! id).
Proof.
  intros ge e le m s t le' m' out av lv ap ac cmode W bp op Hexec.
  induction Hexec; intros Hok Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall; cbn [tmi_deref_only_ok] in Hok; try discriminate.
  - split; [apply Mem.unchanged_on_refl | auto].
  - apply andb_true_iff in Hok as [Hbv Hlhs].
    assert (Hbv4 : forall ch, access_mode (typeof a1) = By_value ch -> size_chunk ch <= 4)
      by (intros ch Ha; unfold tmi_bv4_b in Hbv; rewrite Ha in Hbv; apply Z.leb_le in Hbv; exact Hbv).
    assert (Hbyv : tmi_by_value_b (typeof a1) = true)
      by (unfold tmi_bv4_b, tmi_by_value_b in *; destruct (access_mode (typeof a1)); try discriminate; reflexivity).
    assert (Hdisj : forall sz0, sz0 <= 4 -> forall j, Ptrofs.unsigned ofs <= j < Ptrofs.unsigned ofs + sz0 -> ~ W loc j).
    { intros sz0 Hsz j Hj; destruct a1; try discriminate.
      - inv H; [apply tmi_in_id_spec, in_app_or in Hlhs; destruct Hlhs as [Hla | Hll]; [exact (Henv _ _ _ Hla ltac:(eassumption) j) | destruct (Hlv _ Hll) as (bl0 & tl0 & Hbl0 & Hnwl); rewrite Hbl0 in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end; exact (Hnwl j)]
               | apply tmi_in_id_spec, in_app_or in Hlhs; destruct Hlhs as [Hla | Hll]; [exact (Hsym _ _ Hla ltac:(eassumption) j) | destruct (Hlv _ Hll) as (bl0 & tl0 & Hbl0 & _); congruence]].
      - destruct a1; try discriminate; inv H. match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
        apply tmi_in_id_spec in Hlhs; rewrite (Hptr _ Hlhs) in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
        exact (Hrng j (ltac:(lia))).
      - assert (Hbd : forall x, ~ W loc x) by (eapply (tmi_lhs_write_disjoint_W _ _ _ _ av [] [] W); [unfold tmi_lhs_ok; rewrite Hbyv, Hlhs; reflexivity | exact Henv | exact Hsym | intros ? ? ? Hi; destruct Hi | exact H]).
        exact (Hbd j). }
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end.
    + cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros j Hj Hw; exact (Hdisj (size_chunk chunk) (Hbv4 _ ltac:(eassumption)) j Hj Hw)] | auto].
    + unfold tmi_by_value_b in Hbyv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbyv; discriminate end.
    + match goal with Hst : context [store_bitfield] |- _ => inv Hst end.
      split; [eapply Mem.store_unchanged_on; [eassumption | intros j Hj Hw] | auto].
      destruct a1; try discriminate; [inv H | destruct a1; try discriminate; inv H |].
      eapply (tmi_lhs_write_disjoint_W _ _ _ _ av [] [] W); [unfold tmi_lhs_ok; rewrite Hbyv, Hlhs; reflexivity | exact Henv | exact Hsym | intros ? ? ? Hi; destruct Hi | exact H | exact Hw].
  - split; [apply Mem.unchanged_on_refl | intros id0 Hid0].
    apply negb_true_iff in Hok; rewrite PTree.gso; [reflexivity | intro Heq; subst; rewrite (proj2 (tmi_in_id_spec id ap) Hid0) in Hok; discriminate].
  - destruct a; try discriminate; destruct t0; try (rewrite andb_false_r in Hok; discriminate).
    apply andb_true_iff in Hok as [Hopt Hfc0]; apply andb_true_iff in Hfc0 as [Hfc1 Hpt]; apply andb_true_iff in Hfc1 as [Hfid Harg].
    apply tmi_in_id_spec in Hfid.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [match goal with He : e ! _ = Some _ |- _ => rewrite (Hnl _ Hfid) in He; discriminate end |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    split.
    + match goal with Hev : eval_exprlist _ _ _ _ ?al ?tl0 _ |- _ => set (argl := al) in *; set (ptyl := tl0) in *; rename Hev into Hevlist end.
      eapply Hcall; try eassumption.
      * intro Hm1; subst cmode; cbn [tmi_call_arg_ok] in Harg; cbn in Hpt.
        match goal with Hct : classify_fun _ = _ |- _ => cbn [classify_fun] in Hct; inv Hct end.
        destruct (rev argl) as [| a0 rr] eqn:Hra; [discriminate |].
        destruct a0; try discriminate; destruct a0; try discriminate.
        destruct (rev ptyl) as [| tlast tr] eqn:Hrtl; [discriminate |]; destruct tlast; try discriminate.
        apply tmi_in_id_spec in Harg; destruct (Hlv i0 Harg) as (b0 & ty0 & Heb & Hnw).
        assert (Hhd : hd_error (rev argl) = Some (Eaddrof (Evar i0 t1) t0)) by (rewrite Hra; reflexivity).
        assert (Hht : hd_error (rev ptyl) = Some (Tpointer tlast a)) by (rewrite Hrtl; reflexivity).
        destruct (tmi_eval_exprlist_last _ _ _ _ _ _ _ _ _ Hevlist Hhd Hht) as (v & v0 & Hv & Hex & Hsc).
        inv Hex; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
        match goal with Hl : eval_lvalue _ _ _ _ (Evar i0 _) _ _ _ |- _ => inv Hl; [rewrite Heb in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end | rewrite Heb in *; discriminate] end.
        rewrite (tmi_sem_cast_vptr _ _ (Tpointer tlast a) _ _ _ _ I eq_refl Hsc) in Hv; eexists; exact (conj Hv Hnw).
      * intro Hm2; subst cmode; cbn [tmi_call_arg_ok] in Harg; cbn in Hpt.
        match goal with Hct : classify_fun _ = _ |- _ => cbn [classify_fun] in Hct; inv Hct end.
        destruct (rev argl) as [| a0 rr] eqn:Hra; [discriminate |].
        destruct a0; try discriminate; apply tmi_in_id_spec in Harg.
        destruct (rev ptyl) as [| tlast tr] eqn:Hrtl; [discriminate |]; destruct tlast; try discriminate.
        assert (Hhd : hd_error (rev argl) = Some (Etempvar i0 t0)) by (rewrite Hra; reflexivity).
        assert (Hht : hd_error (rev ptyl) = Some (Tpointer tlast a)) by (rewrite Hrtl; reflexivity).
        destruct (tmi_eval_exprlist_last _ _ _ _ _ _ _ _ _ Hevlist Hhd Hht) as (v & v0 & Hv & Hex & Hsc).
        inv Hex; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
        rewrite (Hptr _ Harg) in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
        rewrite (tmi_sem_cast_vptr _ _ (Tpointer tlast a) _ _ _ _ I eq_refl Hsc) in Hv; exact Hv.
    + intros id0 Hid0; destruct optid; cbn [set_opttemp]; [rewrite PTree.gso; [reflexivity | intro Heq; subst; apply negb_true_iff in Hopt; rewrite (proj2 (tmi_in_id_spec _ ap) Hid0) in Hopt; discriminate] | reflexivity].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bp op)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hlv Hptr1 Hrng Hnl Hcall) as [Hu2 Hk2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHexec H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall) | exact (IHHexec H2 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall)].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bp op)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hlv Hptr1 Hrng Hnl Hcall) as [Hu2 Hk2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bp op)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hlv Hptr1 Hrng Hnl Hcall) as [Hu2 Hk2].
    assert (Hval2 : forall b o, W b o -> Mem.valid_block m2 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu2 (Hval1 b o Hw))).
    assert (Hptr2 : forall id, In id ap -> le2 ! id = Some (Vptr bp op)) by (intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec3 (proj2 (andb_true_iff _ _) (conj H1 H2)) Hval2 Henv Hsym Hlv Hptr2 Hrng Hnl Hcall) as [Hu3 Hk3].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | intros id Hi; rewrite (Hk3 id Hi), (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - exact (IHHexec (tmi_select_switch_deref_ok _ _ _ _ _ _ _ Hok) Hval Henv Hsym Hlv Hptr Hrng Hnl Hcall).
Qed.

Local Lemma tmi_alloc_vars_mono : forall (ge : genv) e0 m0 vars e1 m1 x,
  alloc_variables ge e0 m0 vars e1 m1 -> (exists b ty, e0 ! x = Some (b, ty)) -> exists b ty, e1 ! x = Some (b, ty).
Proof.
  intros ge e0 m0 vars e1 m1 x Ha; induction Ha; [auto | intros (b2 & ty2 & He0); apply IHHa].
  destruct (ident_eq x id); [subst; exists b1, ty; rewrite PTree.gss; reflexivity | exists b2, ty2; rewrite PTree.gso by exact n; exact He0].
Qed.

Local Lemma tmi_alloc_vars_in : forall (ge : genv) e0 m0 vars e1 m1 x,
  alloc_variables ge e0 m0 vars e1 m1 -> In x (map fst vars) -> exists b ty, e1 ! x = Some (b, ty).
Proof.
  intros ge e0 m0 vars e1 m1 x Ha; induction Ha; cbn; intro Hi; [contradiction |].
  destruct Hi as [-> | Hi]; [exact (tmi_alloc_vars_mono _ _ _ _ _ _ _ Ha (ex_intro _ b1 (ex_intro _ ty (PTree.gss _ _ _)))) | exact (IHHa Hi)].
Qed.

Lemma tmi_eval_funcall_deref_only :
  forall (ge : genv) m (f : Clight.function) vargs t m' vres av lv ap ac (cmode : Z) (W : block -> Z -> Prop) (bp : block) (op : ptrofs),
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    tmi_deref_only_ok av lv ap ac cmode (fn_body f) = true ->
    forallb (fun id => negb (tmi_in_id id (map fst (fn_vars f)))) ac = true ->
    forallb (fun id => tmi_in_id id (map fst (fn_vars f))) lv = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall le0 id, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 -> In id ap -> le0 ! id = Some (Vptr bp op)) ->
    (forall i, Ptrofs.unsigned op <= i < Ptrofs.unsigned op + 4 -> ~ W bp i) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) ->
       (cmode = 1 -> exists b0, hd_error (rev va) = Some (Vptr b0 Ptrofs.zero) /\ forall o, ~ W b0 o) ->
       (cmode = 2 -> hd_error (rev va) = Some (Vptr bp op)) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m f vargs t m' vres av lv ap ac cmode W bp op Hfc Hok Hnl_b Hlv_b Hval Hsym Hptr Hrng Hcall.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  destruct (tmi_alloc_vars_fresh_unch _ _ _ _ _ _ W Hal0 Hval) as [Hu_a He_a].
  assert (Hval_a : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_a (Hval b o Hw))).
  assert (He_nw : forall id b ty, e ! id = Some (b, ty) -> forall o, ~ W b o)
    by (intros id b ty He0 o Hw; destruct (He_a id b ty He0) as [H0 | H0]; [rewrite PTree.gempty in H0; discriminate | exact (H0 (Hval b o Hw))]).
  assert (Hlv : forall id, In id lv -> exists b ty, e ! id = Some (b, ty) /\ forall o, ~ W b o).
  { intros id Hi; pose proof (proj1 (tmi_in_id_spec _ _) (proj1 (forallb_forall _ _) Hlv_b id Hi)) as Hin.
    destruct (tmi_alloc_vars_in _ _ _ _ _ _ id Hal0 Hin) as (b & ty & He0); exists b, ty; exact (conj He0 (He_nw id b ty He0)). }
  assert (Hnl : forall fid, In fid ac -> e ! fid = None).
  { intros fid Hfid; pose proof (proj1 (forallb_forall _ _) Hnl_b fid Hfid) as Hnb; apply negb_true_iff in Hnb.
    eapply tmi_alloc_vars_dom; [exact Hal0 | apply PTree.gempty | intro Hin; rewrite (proj2 (tmi_in_id_spec _ _) Hin) in Hnb; discriminate]. }
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hbt into Hbt0 end.
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  pose proof (tmi_exec_deref_only ge e le1 m1 (fn_body f) t le2 m2 out av lv ap ac cmode W bp op
                Hb0 Hok Hval_a (fun id b ty _ => He_nw id b ty) Hsym Hlv (fun id Hi => Hptr le1 id Hbt0 Hi) Hrng Hnl Hcall) as [Hu_b _].
  match goal with Hfr : Mem.free_list _ _ = Some m' |- _ =>
    pose proof (tmi_free_blocks_of_env_unch ge e m2 m' W He_nw Hfr) as Hu_f end.
  eapply Mem.unchanged_on_trans; [exact Hu_a | eapply Mem.unchanged_on_trans; [exact Hu_b | exact Hu_f]].
Qed.

Lemma tmi_fc_deref_checks :
  tmi_deref_only_ok [] [] [SC._pheight] [] 0 (fn_body SC.f_find_floor_from_list) = true /\
  tmi_deref_only_ok [SC._gFindFloorIncludeSurfaceIntangible; SC._gNumFindFloorMisses; SC._gNumCalls] [SC._height; SC._dynamicHeight] [SC._pfloor] [SC._find_floor_from_list] 1 (fn_body SC.f_find_floor) = true /\
  tmi_deref_only_ok [] [] [SC._pheight] [] 0 (fn_body SC.f_find_ceil_from_list) = true /\
  tmi_deref_only_ok [SC._gNumCalls] [SC._height; SC._dynamicHeight] [SC._pceil] [SC._find_ceil_from_list] 1 (fn_body SC.f_find_ceil) = true /\
  tmi_deref_only_ok [] [] [M._ceil] [M._find_ceil] 2 (fn_body M.f_vec3f_find_ceil) = true /\
  forallb (fun id => tmi_in_id id tmi_geo_write_globals) [SC._gFindFloorIncludeSurfaceIntangible; SC._gNumFindFloorMisses; SC._gNumCalls] = true.
Proof.
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |]. vm_compute; reflexivity. Qed.
Local Lemma tmi_ff_fc_list_frame :
  forall (ge : genv) f m sl vx vy vz bp op t m' vres (W : block -> Z -> Prop),
    (f = SC.f_find_floor_from_list \/ f = SC.f_find_ceil_from_list) ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall o, ~ W bp o) ->
    eval_funcall function_entry2 ge m (Internal f) [sl; vx; vy; vz; Vptr bp op] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge f m sl vx vy vz bp op t m' vres W Hf Hval Hdisj Hfc.
  destruct Hf as [-> | ->];
    [pose proof (proj1 tmi_fc_deref_checks) as Hchk | pose proof (proj1 (proj2 (proj2 tmi_fc_deref_checks))) as Hchk];
  (eapply tmi_eval_funcall_deref_only; [exact Hfc | exact Hchk | reflexivity | reflexivity | exact Hval | intros ? ? Hi; destruct Hi | | intros i _; exact (Hdisj i) | intros ? ? ? ? ? ? ? ? Hi; destruct Hi]);
  intros le0 id Hbt Hi; cbn in Hi; destruct Hi as [<- | []];
  cbn [fn_params SC.f_find_floor_from_list SC.f_find_ceil_from_list bind_parameter_temps] in Hbt; inv Hbt;
  rewrite PTree.gss; reflexivity.
Qed.
Local Lemma tmi_va5_of_last : forall va b0,
  length va = 5%nat -> hd_error (rev va) = Some (Vptr b0 Ptrofs.zero) ->
  exists a0 a1 a2 a3, va = [a0; a1; a2; a3; Vptr b0 Ptrofs.zero].
Proof.
  intros va b0 Hl Hr.
  destruct va as [| a0 [| a1 [| a2 [| a3 [| a4 [| a5 va']]]]]]; cbn in Hl; try discriminate.
  cbn in Hr; inv Hr; eauto.
Qed.
Lemma tmi_find_floor_frame :
  forall (ge : genv) m vx vy vz bp op t m' vres (W : block -> Z -> Prop),
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    (forall i, Ptrofs.unsigned op <= i < Ptrofs.unsigned op + 4 -> ~ W bp i) ->
    (forall b, Genv.find_symbol ge SC._find_floor_from_list = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_floor_from_list)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_floor) [vx; vy; vz; Vptr bp op] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vx vy vz bp op t m' vres W Hval Hgd Hrng Hres Hfc.
  destruct tmi_fc_deref_checks as (_ & Hff & _ & _ & _ & Hsub).
  eapply tmi_eval_funcall_deref_only; [exact Hfc | exact Hff | vm_compute; reflexivity | vm_compute; reflexivity | exact Hval | exact (tmi_geo_write_globals_sub ge W _ Hgd Hsub) | | exact Hrng |].
  - intros le0 id Hbt Hi; cbn in Hi; destruct Hi as [<- | []];
    cbn [fn_params SC.f_find_floor bind_parameter_temps] in Hbt; inv Hbt; rewrite PTree.gss; reflexivity.
  - intros fid b fd va t0 m0 m1 vr Hi Hs Hf Hval0 Hlast _ Hfc0; cbn in Hi; destruct Hi as [<- | []].
    rewrite (Hres b Hs) in Hf; inv Hf; destruct (Hlast eq_refl) as (b0 & Hv0 & Hnw).
    pose proof Hfc0 as Hfc0'; inv Hfc0'; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ =>
      destruct va as [| a0 [| a1 [| a2 [| a3 [| a4 [| a5 va']]]]]]; cbn [fn_params SC.f_find_floor_from_list bind_parameter_temps] in Hbt; try discriminate; cbn in Hv0; inv Hv0 end.
    eapply tmi_ff_fc_list_frame; [left; reflexivity | exact Hval0 | exact Hnw | exact Hfc0].
Qed.

Lemma tmi_find_ceil_frame :
  forall (ge : genv) m vx vy vz bp op t m' vres (W : block -> Z -> Prop),
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    (forall i, Ptrofs.unsigned op <= i < Ptrofs.unsigned op + 4 -> ~ W bp i) ->
    (forall b, Genv.find_symbol ge SC._find_ceil_from_list = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_ceil_from_list)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil) [vx; vy; vz; Vptr bp op] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vx vy vz bp op t m' vres W Hval Hgd Hrng Hres Hfc.
  destruct tmi_fc_deref_checks as (_ & _ & _ & Hce & _ & _).
  eapply tmi_eval_funcall_deref_only; [exact Hfc | exact Hce | vm_compute; reflexivity | vm_compute; reflexivity | exact Hval | exact (tmi_geo_write_globals_sub ge W [SC._gNumCalls] Hgd ltac:(vm_compute; reflexivity)) | | exact Hrng |].
  - intros le0 id Hbt Hi; cbn in Hi; destruct Hi as [<- | []];
    cbn [fn_params SC.f_find_ceil bind_parameter_temps] in Hbt; inv Hbt; rewrite PTree.gss; reflexivity.
  - intros fid b fd va t0 m0 m1 vr Hi Hs Hf Hval0 Hlast _ Hfc0; cbn in Hi; destruct Hi as [<- | []].
    rewrite (Hres b Hs) in Hf; inv Hf; destruct (Hlast eq_refl) as (b0 & Hv0 & Hnw).
    pose proof Hfc0 as Hfc0'; inv Hfc0'; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ =>
      destruct va as [| a0 [| a1 [| a2 [| a3 [| a4 [| a5 va']]]]]]; cbn [fn_params SC.f_find_ceil_from_list bind_parameter_temps] in Hbt; try discriminate; cbn in Hv0; inv Hv0 end.
    eapply tmi_ff_fc_list_frame; [right; reflexivity | exact Hval0 | exact Hnw | exact Hfc0].
Qed.

Lemma tmi_vec3f_find_ceil_frame :
  forall (ge : genv) m vpos vh bp op t m' vres (W : block -> Z -> Prop),
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    (forall i, Ptrofs.unsigned op <= i < Ptrofs.unsigned op + 4 -> ~ W bp i) ->
    (forall b, Genv.find_symbol ge M._find_ceil = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_ceil)) ->
    (forall b, Genv.find_symbol ge SC._find_ceil_from_list = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_ceil_from_list)) ->
    eval_funcall function_entry2 ge m (Internal M.f_vec3f_find_ceil) [vpos; vh; Vptr bp op] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vpos vh bp op t m' vres W Hval Hgd Hrng HresC HresL Hfc.
  destruct tmi_fc_deref_checks as (_ & _ & _ & _ & Hvc & _).
  eapply tmi_eval_funcall_deref_only; [exact Hfc | exact Hvc | vm_compute; reflexivity | reflexivity | exact Hval | intros ? ? Hi; destruct Hi | | exact Hrng |].
  - intros le0 id Hbt Hi; cbn in Hi; destruct Hi as [<- | []];
    cbn [fn_params M.f_vec3f_find_ceil bind_parameter_temps] in Hbt; inv Hbt; rewrite PTree.gss; reflexivity.
  - intros fid b fd va t0 m0 m1 vr Hi Hs Hf Hval0 _ Hlast Hfc0; cbn in Hi; destruct Hi as [<- | []].
    rewrite (HresC b Hs) in Hf; inv Hf; pose proof (Hlast eq_refl) as Hv0.
    pose proof Hfc0 as Hfc0'; inv Hfc0'; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ =>
      destruct va as [| a0 [| a1 [| a2 [| a3 [| a4 va']]]]]; cbn [fn_params SC.f_find_ceil bind_parameter_temps] in Hbt; try discriminate;
      cbn in Hv0; inv Hv0 end.
    eapply tmi_find_ceil_frame; [exact Hval0 | exact Hgd | exact Hrng | exact HresL | exact Hfc0].
Qed.
