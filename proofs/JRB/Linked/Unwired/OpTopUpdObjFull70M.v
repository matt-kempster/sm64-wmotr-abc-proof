(* OpTopUpdObjFull70M.v -- Direct 70-TU `ClightBigstep` proofs for Target 2c: *)
(* `set_object_respawn_info_bits`, `unload_deactivated_objects_in_list`, and   *)
(* `unload_deactivated_objects`. ZERO `Admitted`, ZERO custom axioms.           *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor spawn_object object_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopPartitionAndObjsA OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70G OpTopUpdObjFull70J OpTopUpdObjFull70J2 OpTopUpdObjFull70L.
Local Open Scope Z_scope.

Definition udo_safe (b_pool b_ol b_ord : block) (omobj : Z) (b : block) (o : Z) : Prop :=
  b = b_ol \/ b = b_ord \/ (b = b_pool /\ omobj + 308 <= o < omobj + 312).

Definition udo_post (b_pool b_ol b_ord : block) (omobj : Z) (m m' : mem) : Prop :=
  Mem.valid_block m' b_pool /\ Mem.unchanged_on (udo_safe b_pool b_ol b_ord omobj) m m'.

Lemma udo_post_refl : forall b_pool b_ol b_ord omobj m,
  Mem.valid_block m b_pool -> udo_post b_pool b_ol b_ord omobj m m.
Proof. intros; split; [assumption | apply Mem.unchanged_on_refl]. Qed.

Lemma udo_post_trans : forall b_pool b_ol b_ord omobj m1 m2 m3,
  udo_post b_pool b_ol b_ord omobj m1 m2 -> udo_post b_pool b_ol b_ord omobj m2 m3 ->
  udo_post b_pool b_ol b_ord omobj m1 m3.
Proof. intros bp bo br om m1 m2 m3 [_ Hu1] [Hv2 Hu2]; exact (conj Hv2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)). Qed.

Lemma udo_post_preserves_istat : forall b_pool b_ol b_ord omobj m m' ist,
  udo_post b_pool b_ol b_ord omobj m m' ->
  Mem.load Mint32 m b_pool (omobj + 308) = Some (Vint ist) ->
  Mem.load Mint32 m' b_pool (omobj + 308) = Some (Vint ist).
Proof.
  intros bp bo br om m m' ist [_ Hu] Hl; eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
  intros i Hi; right; right; change (size_chunk Mint32) with 4 in Hi; split; [reflexivity | lia].
Qed.

Lemma udo_store_disjoint_post : forall b_pool b_ol b_ord omobj ch m b o v m',
  Mem.valid_block m b_pool ->
  (b <> b_ol /\ b <> b_ord /\ (b <> b_pool \/ o + size_chunk ch <= omobj + 308 \/ omobj + 312 <= o)) ->
  Mem.store ch m b o v = Some m' ->
  udo_post b_pool b_ol b_ord omobj m m'.
Proof.
  intros bp bo br om ch m b o v m' Hv (Ho & Hr & Hdis) Hst.
  split; [eapply Mem.store_valid_block_1; eassumption |].
  eapply Mem.store_unchanged_on; [exact Hst |].
  intros i Hi [E | [E | [E Hrng]]]; subst; [exact (Ho eq_refl) | exact (Hr eq_refl) |].
  destruct Hdis as [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | lia | lia].
Qed.

Definition udo_respawn_disjoint (b_pool b_ol b_ord b_curr : block) (omobj : Z) (b_ri : block) (o_ri : ptrofs) (sz : Z) : Prop :=
  b_ri <> b_ol /\ b_ri <> b_ord /\ b_ri <> b_curr /\
  (b_ri <> b_pool \/
   ((Ptrofs.unsigned o_ri + sz <= omobj + 308 \/ omobj + 312 <= Ptrofs.unsigned o_ri) /\
    (forall i, Ptrofs.unsigned o_ri <= i < Ptrofs.unsigned o_ri + sz ->
      (i - omobj) mod 608 < 96 \/ 100 <= (i - omobj) mod 608))).

Local Lemma udo_assign_val_inv : forall (ce : composite_env) ch ty m b o v m',
  access_mode ty = By_value ch -> assign_loc ce ty m b o Full v m' ->
  Mem.store ch m b (Ptrofs.unsigned o) v = Some m'.
Proof. intros ce ch ty m b o v m' Ha Hl; inv Hl; [rewrite Ha in *; inv H; unfold Mem.storev in H0; exact H0 | congruence]. Qed.

Local Lemma udo_deref_fun : forall ty m b o v,
  access_mode ty = By_reference -> deref_loc ty m b o Full v -> v = Vptr b o.
Proof. intros ty m b o v Ha Hd; inv Hd; congruence. Qed.

Local Lemma udo_switch_seq : forall ge e le m a ls t le' m' out,
  exec_stmt function_entry2 ge e le m (Sswitch a ls) t le' m' out ->
  exists v n out0, eval_expr ge e le m a v /\ sem_switch_arg v (typeof a) = Some n /\
    exec_stmt function_entry2 ge e le m (seq_of_labeled_statement (select_switch n ls)) t le' m' out0 /\
    outcome_switch out0 = out.
Proof. intros ge e le m a ls t le' m' out H; inv H; eexists _, _, _; eauto. Qed.

Local Lemma udo_chain_store_disj : forall b_pool omobj sent k b o ch m bs os v m',
  (bs <> b_pool \/ forall i, os <= i < os + size_chunk ch -> (i - omobj) mod 608 < 96 \/ 100 <= (i - omobj) mod 608) ->
  Mem.store ch m bs os v = Some m' ->
  doc_chain_k b_pool omobj m sent k b o -> doc_chain_k b_pool omobj m' sent k b o.
Proof.
  intros bp om sent k b o ch m bs os v m' Hdis Hst Hch; induction Hch.
  - apply dck_nil.
  - eapply dck_cons; [exact H | | exact IHHch].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact H0 |].
    destruct Hdis as [Hne | Hmod]; [left; exact (fun E => Hne (eq_trans (eq_sym E) (proj1 H))) |].
    destruct (peq bs b) as [-> | Hne]; [| left; exact (not_eq_sym Hne)].
    right; change (size_chunk Mptr) with 4.
    destruct (Z_le_gt_dec (os + size_chunk ch) (Ptrofs.unsigned o + 96)) as [?|?]; [right; lia |].
    destruct (Z_le_gt_dec (Ptrofs.unsigned o + 100) os) as [?|?]; [left; lia |].
    exfalso; assert (Hov : exists i, os <= i < os + size_chunk ch /\ Ptrofs.unsigned o + 96 <= i < Ptrofs.unsigned o + 100)
      by (pose proof (size_chunk_pos ch); exists (Z.max os (Ptrofs.unsigned o + 96)); lia).
    destruct Hov as (i & Hi1 & Hi2); specialize (Hmod i Hi1); destruct H as (_ & Hm & _).
    assert (Hid : (i - om) mod 608 = i - Ptrofs.unsigned o).
    { replace (i - om) with ((Ptrofs.unsigned o - om) + (i - Ptrofs.unsigned o)) by lia.
      rewrite Z.add_mod, Hm, Z.add_0_l, Z.mod_mod, Z.mod_small by lia; reflexivity. }
    lia.
Qed.

Local Lemma udo_obj_respawn_chk : forall ce,
  (match ce ! object_list_processor._Object with
   | Some co => complete_members ce (co_members co) &&
     match field_offset ce object_list_processor._respawnInfo (co_members co) with
     | OK (o_ri, Full) => Z.leb 0 o_ri | _ => false end
   | None => false end) = true ->
  exists co_obj o_ri, ce ! object_list_processor._Object = Some co_obj /\
    complete_members ce (co_members co_obj) = true /\
    field_offset ce object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri, Full) /\ 0 <= o_ri.
Proof.
  intros ce H; destruct (ce ! object_list_processor._Object) as [co|] eqn:Eo; [| discriminate].
  apply andb_true_iff in H; destruct H as [Hcm H].
  destruct (field_offset ce object_list_processor._respawnInfo (co_members co)) as [[o_ri [|]]|] eqn:F; try discriminate.
  apply Z.leb_le in H; exists co, o_ri; auto.
Qed.

Lemma udo70_obj_respawn_ok : forall lp, jrb_linked_full_70 lp ->
  exists co_obj o_ri, (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj /\
    field_offset (genv_cenv (globalenv lp)) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri, Full) /\ 0 <= o_ri.
Proof.
  intros lp H70; pose proof (po70_LO_olp lp H70) as Lo.
  destruct (udo_obj_respawn_chk (prog_comp_env object_list_processor.prog) ltac:(vm_compute; reflexivity))
    as (co & o_ri & Eco & Hcm & Fri & Hri).
  exists co, o_ri; split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lo Eco) |].
  split; [rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm); exact Fri | exact Hri].
Qed.

Local Lemma udo_seq_break_inv : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 (Ssequence s2 Sbreak)) t le' m' out ->
  dl_only_norm s1 = true -> dl_only_norm s2 = true ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' Out_normal /\ t = t1 ** t2 /\ out = Out_break.
Proof.
  intros ge e le m s1 s2 t le' m' out H H1 H2. inv H.
  - inv H12.
    + inv H13; exists t1, t0, le1, m1; repeat split; [exact H7 | exact H6 | rewrite E0_right; reflexivity].
    + exfalso; match goal with Hb : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ => apply dl_only_norm_sound in Hb; [congruence | exact H2] end.
  - exfalso; match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => apply dl_only_norm_sound in Hs; [congruence | exact H1] end.
Qed.

Local Lemma udo_sloop_skip_inv : forall ge e le m body t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop body Sskip) t le' m' out ->
  (exec_stmt function_entry2 ge e le m body t le' m' Out_break /\ out = Out_normal) \/
  (exists t1 t2 le1 m1 out1, exec_stmt function_entry2 ge e le m body t1 le1 m1 out1 /\
    (out1 = Out_normal \/ out1 = Out_continue) /\
    exec_stmt function_entry2 ge e le1 m1 (Sloop body Sskip) t2 le' m' out /\ t = t1 ** t2) \/
  (exists rv, exec_stmt function_entry2 ge e le m body t le' m' (Out_return rv) /\ out = Out_return rv).
Proof.
  intros ge e le m body t le' m' out H; inv H.
  - match goal with Hbr : out_break_or_return _ _ |- _ => inv Hbr end;
      [left; exact (conj ltac:(eassumption) eq_refl) | right; right; eexists; exact (conj ltac:(eassumption) eq_refl)].
  - match goal with Hnc : out_normal_or_continue _ |- _ => inv Hnc end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
      match goal with Hbr : out_break_or_return _ _ |- _ => inv Hbr end.
  - match goal with Hnc : out_normal_or_continue _ |- _ => inv Hnc end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
      right; left; eexists _, _, _, _, _;
      refine (conj _ (conj _ (conj _ _))); try eassumption; try (left; reflexivity); try (right; reflexivity); try (rewrite E0_left; reflexivity).
Qed.

Local Lemma udo_alloc_post : forall (ge : genv) b_pool b_ol b_ord omobj e0 m vars e m1,
  Mem.valid_block m b_pool -> alloc_variables ge e0 m vars e m1 ->
  udo_post b_pool b_ol b_ord omobj m m1 /\ (forall id b ty, e ! id = Some (b, ty) -> e0 ! id = Some (b, ty) \/ ~ Mem.valid_block m b).
Proof.
  intros ge bp bo br om e0 m vars e m1 Hv Ha; induction Ha as [e0 m0 | e0 m0 id ty vars0 m2 b1 m3 e2 Hall Ha_r IH].
  - split; [exact (udo_post_refl _ _ _ _ _ Hv) | intros; left; assumption].
  - assert (Hva : Mem.valid_block m2 bp) by (eapply Mem.valid_block_alloc; eassumption).
    pose proof (Mem.alloc_unchanged_on (udo_safe bp bo br om) _ _ _ _ _ Hall) as Hua.
    destruct (IH Hva) as [[Hvf Huf] Hfr]; split.
    + split; [exact Hvf | exact (Mem.unchanged_on_trans _ _ _ _ Hua Huf)].
    + intros id' b' ty' He; destruct (Hfr _ _ _ He) as [Hset | Hnv].
      * destruct (ident_eq id' id) as [-> | Hne];
          [rewrite PTree.gss in Hset; inv Hset; right; exact (Mem.fresh_block_alloc _ _ _ _ _ Hall)
          | rewrite PTree.gso in Hset by exact Hne; left; exact Hset].
      * right; intro Hv'; exact (Hnv ltac:(eapply Mem.valid_block_alloc; eassumption)).
Qed.

Local Lemma udo_free_list_post : forall b_pool b_ol b_ord omobj m blks m1,
  Mem.valid_block m b_pool -> (forall b lo hi, In (b, lo, hi) blks -> b <> b_pool /\ b <> b_ol /\ b <> b_ord) ->
  Mem.free_list m blks = Some m1 -> udo_post b_pool b_ol b_ord omobj m m1.
Proof.
  intros bp bo br om m blks; revert m; induction blks as [| [[b lo] hi] rest IH]; intros m m1 Hv Hne Hf; cbn in Hf.
  - inv Hf; exact (udo_post_refl _ _ _ _ _ Hv).
  - destruct (Mem.free m b lo hi) as [m'|] eqn:Hfr; [| discriminate].
    destruct (Hne b lo hi (or_introl eq_refl)) as (Hbp & Hbo & Hbr).
    assert (Hv' : Mem.valid_block m' bp) by (eapply Mem.valid_block_free_1; eassumption).
    assert (Hu' : Mem.unchanged_on (udo_safe bp bo br om) m m')
      by (eapply Mem.free_unchanged_on; [exact Hfr | intros i _ [-> | [-> | [-> _]]]; [exact (Hbo eq_refl) | exact (Hbr eq_refl) | exact (Hbp eq_refl)]]).
    exact (udo_post_trans _ _ _ _ _ _ _ (conj Hv' Hu') (IH _ _ Hv' (fun b0 l0 h0 Hi => Hne _ _ _ (or_intror Hi)) Hf)).
Qed.

Local Lemma udo_load_respawnInfo : forall (ge : genv) le m b_obj o_obj co_obj o_ri_f v,
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri_f, Full) ->
  le ! object_list_processor._obj = Some (Vptr b_obj o_obj) ->
  eval_expr ge empty_env le m
    (Efield (Ederef (Etempvar object_list_processor._obj (tptr (Tstruct object_list_processor._Object noattr)))
                    (Tstruct object_list_processor._Object noattr))
            object_list_processor._respawnInfo (tptr tvoid)) v ->
  Mem.load Mptr m b_obj (Ptrofs.unsigned (Ptrofs.add o_obj (Ptrofs.repr o_ri_f))) = Some v.
Proof.
  intros ge le m b_obj o_obj co_obj o_ri_f v Cobj Fri Hobj He; inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Cobj in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Fri in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end.
  match goal with Hd2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hd2; match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hobj in Ht; inv Ht end.
  match goal with E : By_value Mptr = By_value _ |- _ => inv E end.
  unfold Mem.loadv in *; assumption.
Qed.

(* 2. `set_object_respawn_info_bits`: exact 70-TU Clight proof with explicit non-alias hyp on `obj->respawnInfo`. *)
Lemma udo_set_respawn_info_bits_safe :
  forall lp b_pool b_ol b_ord b_curr omobj b_obj o_obj bits m t m' vr sent k0 b_f o_f,
    jrb_linked_full_70 lp -> Mem.valid_block m b_pool ->
    doc_chain_k b_pool omobj m sent k0 b_f o_f ->
    (forall b_ri o_ri sz, (sz = 4 \/ sz = 2) ->
      (exists co_obj o_ri_f,
        (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj /\
        field_offset (genv_cenv (globalenv lp)) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri_f, Full) /\
        Mem.load Mptr m b_obj (Ptrofs.unsigned (Ptrofs.add o_obj (Ptrofs.repr o_ri_f))) = Some (Vptr b_ri o_ri)) ->
      udo_respawn_disjoint b_pool b_ol b_ord b_curr omobj b_ri o_ri sz) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_list_processor.f_set_object_respawn_info_bits) [Vptr b_obj o_obj; Vint bits] t m' vr ->
    t = E0 /\ udo_post b_pool b_ol b_ord omobj m m' /\ doc_chain_k b_pool omobj m' sent k0 b_f o_f /\
    (forall vc, Mem.load Mptr m b_curr 0 = Some vc -> Mem.load Mptr m' b_curr 0 = Some vc).
Proof.
  intros lp b_pool b_ol b_ord b_curr omobj b_obj o_obj bits m t m' vr sent k0 b_f o_f H70 Hv Hch Hna Hfc.
  destruct (udo70_obj_respawn_ok lp H70) as (co_obj & o_ri_f & Cobj & Fri & Hri).
  inv_fn_no_vars Hfc object_list_processor.f_set_object_respawn_info_bits.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sswitch _ _)) _ _ _ _ |- _ => dl_seq_no_br H end.
  match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0 end.
  match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ =>
    destruct (udo_switch_seq _ _ _ _ _ _ _ _ _ _ Hsw) as (vt & nv & out0 & _ & _ & Hbody & _) end.
  destruct (zeq nv 1) as [-> | Hn1].
  - cbn [select_switch select_switch_case select_switch_default seq_of_labeled_statement] in Hbody.
    inv Hbody;
      [match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ Sbreak)) _ _ _ _ |- _ =>
         eapply udo_seq_break_inv in H1; [destruct H1 as (? & ? & ? & ? & _ & _ & _ & Hbr); discriminate | reflexivity | reflexivity] end
      | match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ Sbreak)) _ _ _ _ |- _ =>
         eapply udo_seq_break_inv in H1; [destruct H1 as (? & ? & ? & ? & Hld & Hst_s & -> & _) | reflexivity | reflexivity] end].
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hld) as (? & ? & Hri_e & Hc_e & ->);
      eapply udo_load_respawnInfo in Hri_e; [| exact Cobj | exact Fri | repeat rewrite PTree.gso by cl_ident_neq; rewrite PTree.gss; reflexivity]; inv Hc_e.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end.
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hst_s) as (? & ? & _ & Has & ->); inv Has.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => apply (udo_assign_val_inv _ Mint32) in Hal; [| reflexivity] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; repeat rewrite PTree.gso in Ht by cl_ident_neq; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hst : Mem.store Mint32 _ ?br (Ptrofs.unsigned ?or_) _ = Some _ |- _ =>
      destruct (Hna br or_ 4 (or_introl eq_refl) (ex_intro _ co_obj (ex_intro _ o_ri_f (conj Cobj (conj Fri Hri_e))))) as (Ho & Hr & Hcu & Hdis) end.
    rewrite !E0_left; split; [reflexivity | split; [| split]].
    + eapply udo_store_disjoint_post; [exact Hv | | eassumption].
      split; [exact Ho | split; [exact Hr |]].
      change (size_chunk Mint32) with 4; destruct Hdis as [Hnp | [[Hlo | Hhi] _]];
        [left; exact Hnp | right; left; exact Hlo | right; right; exact Hhi].
    + eapply udo_chain_store_disj; [| eassumption | exact Hch].
      destruct Hdis as [Hnp | [_ Hm]]; [left; exact Hnp | right; intros i Hi; exact (Hm i Hi)].
    + intros vc Lvc; rewrite (Mem.load_store_other _ _ _ _ _ _ ltac:(eassumption) _ _ _ (or_introl (not_eq_sym Hcu))); exact Lvc.
  - destruct (zeq nv 2) as [-> | Hn2].
    + cbn [select_switch select_switch_case select_switch_default seq_of_labeled_statement] in Hbody.
      inv Hbody;
        [match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ Sbreak)) _ _ _ _ |- _ =>
           eapply udo_seq_break_inv in H1; [destruct H1 as (? & ? & ? & ? & _ & _ & _ & Hbr); discriminate | reflexivity | reflexivity] end
        | match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ Sbreak)) _ _ _ _ |- _ =>
           eapply udo_seq_break_inv in H1; [destruct H1 as (? & ? & ? & ? & Hld & Hst_s & -> & _) | reflexivity | reflexivity] end].
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hld) as (? & ? & Hri_e & Hc_e & ->);
        eapply udo_load_respawnInfo in Hri_e; [| exact Cobj | exact Fri | repeat rewrite PTree.gso by cl_ident_neq; rewrite PTree.gss; reflexivity]; inv Hc_e.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hst_s) as (? & ? & _ & Has & ->); inv Has.
      match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
      match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => apply (udo_assign_val_inv _ Mint16unsigned) in Hal; [| reflexivity] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; repeat rewrite PTree.gso in Ht by cl_ident_neq; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hst : Mem.store Mint16unsigned _ ?br (Ptrofs.unsigned ?or_) _ = Some _ |- _ =>
        destruct (Hna br or_ 2 (or_intror eq_refl) (ex_intro _ co_obj (ex_intro _ o_ri_f (conj Cobj (conj Fri Hri_e))))) as (Ho & Hr & Hcu & Hdis) end.
      rewrite !E0_left; split; [reflexivity | split; [| split]].
      * eapply udo_store_disjoint_post; [exact Hv | | eassumption].
        split; [exact Ho | split; [exact Hr |]].
        change (size_chunk Mint16unsigned) with 2; destruct Hdis as [Hnp | [[Hlo | Hhi] _]];
          [left; exact Hnp | right; left; exact Hlo | right; right; exact Hhi].
      * eapply udo_chain_store_disj; [| eassumption | exact Hch].
        destruct Hdis as [Hnp | [_ Hm]]; [left; exact Hnp | right; intros i Hi; exact (Hm i Hi)].
      * intros vc Lvc; rewrite (Mem.load_store_other _ _ _ _ _ _ ltac:(eassumption) _ _ _ (or_introl (not_eq_sym Hcu))); exact Lvc.
    + unfold select_switch in Hbody; cbn [select_switch_case select_switch_default] in Hbody.
      destruct (zeq 1 nv); [congruence |]; destruct (zeq 2 nv); [congruence |].
      cbn [seq_of_labeled_statement] in Hbody; inv_sskip Hbody; rewrite !E0_left; exact (conj eq_refl (conj (udo_post_refl _ _ _ _ _ Hv) (conj Hch (fun _ H => H)))).
Qed.

(* 3. `unload_deactivated_objects_in_list` & `unload_deactivated_objects` (Target 2c). *)

Local Lemma udo_no_break_ret_swhile_inv : forall ge e le m cond body t le' m' out,
  exec_stmt function_entry2 ge e le m (Swhile cond body) t le' m' out ->
  doc_no_break_ret body = true -> out = Out_normal.
Proof.
  intros ge e le m cond body t le' m' out Hw Hnb; remember (Swhile cond body) as sw eqn:Esw.
  induction Hw; try discriminate; inv Esw.
  - (* Sloop stop1: out' is Out_break or Out_return *)
    inv H; [reflexivity | exfalso].
    inv Hw.
    + match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
      destruct b; [match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end
                  | match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end].
      match goal with Hbd : exec_stmt _ _ _ _ _ body _ _ _ _ |- _ =>
        destruct (doc_no_break_ret_sound _ _ _ _ _ _ _ _ _ Hnb Hbd) as [E | E]; discriminate E end.
    + match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
      destruct b; [match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end
                  | match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end].
  - (* Sloop stop2: out_normal_or_continue + Sskip + out_break_or_return -> impossible *)
    inv H; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end; inv H0.
  - (* Sloop loop: IH *)
    exact (IHHw3 eq_refl).
Qed.

Local Lemma udo_seq_inv : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2) \/
  (exec_stmt function_entry2 ge e le m s1 t le' m' out /\ out <> Out_normal).
Proof. intros ge e le m s1 s2 t le' m' out H; inv H; [left; eexists _, _, _, _; eauto | right; eauto]. Qed.

Local Lemma udo_if_inv : forall ge e le m a s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Sifthenelse a s1 s2) t le' m' out ->
  exists v b, eval_expr ge e le m a v /\ bool_val v (typeof a) m = Some b /\
    exec_stmt function_entry2 ge e le m (if b then s1 else s2) t le' m' out.
Proof. intros ge e le m a s1 s2 t le' m' out H; inv H; eexists _, _; eauto. Qed.

Local Lemma udo_seq_while_ret_inv : forall ge e le m cond body rv t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence (Swhile cond body) (Sreturn (Some rv))) t le' m' out ->
  doc_no_break_ret body = true ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m (Swhile cond body) t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 (Sreturn (Some rv)) t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m cond body rv t le' m' out H Hnb; inv H.
  - eexists _, _, _, _; repeat split; eauto.
  - exfalso; match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
      pose proof (udo_no_break_ret_swhile_inv _ _ _ _ _ _ _ _ _ _ Hw Hnb); congruence end.
Qed.

Local Lemma udo_node_next_ptr : forall (ge : genv) le m tid b o co_node v,
  (genv_cenv ge) ! object_list_processor._ObjectNode = Some co_node ->
  field_offset (genv_cenv ge) object_list_processor._next (co_members co_node) = OK (96, Full) ->
  le ! tid = Some (Vptr b o) ->
  eval_expr ge empty_env le m
    (Efield (Ederef (Etempvar tid (tptr (Tstruct object_list_processor._ObjectNode noattr)))
                    (Tstruct object_list_processor._ObjectNode noattr))
            object_list_processor._next (tptr (Tstruct object_list_processor._ObjectNode noattr))) v ->
  Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 96))) = Some v.
Proof.
  intros ge le m tid b o co_node v Cnode Fnxt Hle He; inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Cnode in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Fnxt in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end.
  match goal with Hd2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hd2; match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hle in Ht; inv Ht end.
  match goal with E : By_value Mptr = By_value _ |- _ => inv E end; unfold Mem.loadv in *; assumption.
Qed.

Lemma udo_in_list_safe :
  forall lp b_pool b_ola b_ol b_ord b_curr omobj b_sr b_uo k,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curr ->
    Genv.find_symbol (globalenv lp) object_list_processor._set_object_respawn_info_bits = Some b_sr ->
    Genv.find_funct (globalenv lp) (Vptr b_sr Ptrofs.zero) = Some (Internal object_list_processor.f_set_object_respawn_info_bits) ->
    Genv.find_symbol (globalenv lp) object_list_processor._unload_object = Some b_uo ->
    Genv.find_funct (globalenv lp) (Vptr b_uo Ptrofs.zero) = Some (Internal spawn_object.f_unload_object) ->
    b_curr <> b_ol -> b_curr <> b_ord -> b_curr <> b_pool -> 0 <= k < 16 ->
    (forall m0 b_c o_c b_ri o_ri sz, (sz = 4 \/ sz = 2) ->
      (exists co_obj o_ri_f,
        (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj /\
        field_offset (genv_cenv (globalenv lp)) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri_f, Full) /\
        Mem.load Mptr m0 b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr o_ri_f))) = Some (Vptr b_ri o_ri)) ->
      udo_respawn_disjoint b_pool b_ol b_ord b_curr omobj b_ri o_ri sz) ->
    (forall m0 b_c o_c k0 b_n o_n t0 m1 vr0,
      doc_aligned_obj b_pool omobj b_c o_c -> doc_chain_k b_pool omobj m0 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n ->
      Mem.valid_block m0 b_pool ->
      eval_funcall function_entry2 (globalenv lp) m0 (Internal spawn_object.f_unload_object) [Vptr b_c o_c] t0 m1 vr0 ->
      t0 = E0 /\ udo_post b_pool b_ol b_ord omobj m0 m1 /\ doc_chain_k b_pool omobj m1 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n) ->
    forall m b_first o_first k_len t m' vr,
      Mem.valid_block m b_pool -> Mem.load Mptr m b_ola (104 * k + 96) = Some (Vptr b_first o_first) ->
      doc_chain_k b_pool omobj m (b_ola, Ptrofs.repr (104 * k)) k_len b_first o_first ->
      eval_funcall function_entry2 (globalenv lp) m
        (Internal object_list_processor.f_unload_deactivated_objects_in_list) [Vptr b_ola (Ptrofs.repr (104 * k))] t m' vr ->
      t = E0 /\ udo_post b_pool b_ol b_ord omobj m m'.
Proof.
  intros lp b_pool b_ola b_ol b_ord b_curr omobj b_sr b_uo k H70 Scurr Ssr Fsr Suo Fuo Hco Hcr Hcp Hk Hna Huo.
  destruct (uo70_cenv_object_layout lp H70) as [(co_node & Cnode & _ & Fnxt & _) _].
  intros m b_first o_first k_len t m' vr Hv Lhd Hch Hfc.
  inv_fn_no_vars Hfc object_list_processor.f_unload_deactivated_objects_in_list.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Ssequence _ _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (? & ? & Hld & Hrest & ->) end.
  eapply udo_node_next_ptr in Hld; [| exact Cnode | exact Fnxt | rewrite PTree.gss; reflexivity].
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by reflexivity; assert (Hmod : Ptrofs.modulus = 4294967296) by reflexivity.
  change (Ptrofs.repr (match k with | 0 => 0 | Z.pos y' => Z.pos (y' + (y' + y'~0)~0~0)~0~0~0 | Z.neg y' => Z.neg (y' + (y' + y'~0)~0~0)~0~0~0 end)) with (Ptrofs.repr (104 * k)) in Hld.
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (104 * k)), (Ptrofs.unsigned_repr 96), (Ptrofs.unsigned_repr (104 * k + 96)) in Hld by lia; rewrite Lhd in Hld; inv Hld.
  eapply udo_seq_while_ret_inv in Hrest; [destruct Hrest as (? & ? & ? & ? & Hw_in & Hret & ->) | vm_compute; reflexivity].
  inv Hret.
  assert (Hloop : forall k0 b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (b_ola, Ptrofs.repr (104 * k)) k0 b_c o_c -> Mem.valid_block m_c b_pool ->
    le_c ! object_list_processor._objList = Some (Vptr b_ola (Ptrofs.repr (104 * k))) ->
    le_c ! object_list_processor._obj = Some (Vptr b_c o_c) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c
      (match object_list_processor.f_unload_deactivated_objects_in_list.(fn_body) with Ssequence _ (Ssequence w _) => w | _ => Sskip end)
      t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ udo_post b_pool b_ol b_ord omobj m_c m_f).
  { induction k0 as [| k0 IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hchk Hv_c Hlist_l Hobj_l Hw;
      cbn [object_list_processor.f_unload_deactivated_objects_in_list fn_body] in Hw; apply doc_swhile_inv in Hw;
      [inv Hchk | inversion Hchk as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)];
        [exact (conj eq_refl (conj eq_refl (udo_post_refl _ _ _ _ _ Hv_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hlist_l Hobj_l Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & tt & leb & mb & ob & _ & _ & Hbd & Hdisp)];
        [exact (conj eq_refl (conj eq_refl (udo_post_refl _ _ _ _ _ Hv_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)];
        [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      dl_seq_no_br Hbd.
      match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Evar _ _) _) _ _ _ _ |- _ =>
        inv Has; match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Scurr in Hgs; inv Hgs end end.
      match goal with Hc_e : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv Hc_e; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hobj_l in Ht; inv Ht end.
      repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end.
      match goal with Hal_s : assign_loc _ _ _ _ _ _ _ _ |- _ => apply (udo_assign_val_inv _ Mptr) in Hal_s; [| reflexivity] end.
      match goal with Hst_c : Mem.store _ _ _ _ _ = Some _ |- _ => rename Hst_c into Hst_curr end.
      pose proof (udo_store_disjoint_post b_pool b_ol b_ord omobj _ _ _ _ _ _ Hv_c (conj Hco (conj Hcr (or_introl Hcp))) Hst_curr) as Hp_curr.
      pose proof (udo_chain_store_disj b_pool omobj _ _ _ _ _ _ _ _ _ _ (or_introl Hcp) Hst_curr Hch_r) as Hch_1.
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_curr) as Lcurr1; cbn [Val.load_result] in Lcurr1; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Lcurr1; change Mint32 with Mptr in Lcurr1.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Efield _ _ _)) _) _ _ _ _ |- _ =>
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hr) as (? & ? & Hen & Hrest2 & ->) end.
      assert (Lnext1 : Mem.load Mptr _ b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n))
        by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_curr _ _ _ (or_introl (fun E => Hcp (eq_trans (eq_sym E) (proj1 Hal))))); exact Lnext).
      eapply udo_node_next_ptr in Hen; [| exact Cnode | exact Fnxt | exact Hobj_l].
      apply dj_ptr_add_96_ok in Hen; [rewrite Lnext1 in Hen; inv Hen | exact (proj2 (proj2 Hal))].
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Evar _ _)) _) _ _ _ _ |- _ =>
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hr) as (? & ? & _ & Hrest3 & ->) end.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hrest3) as (? & ? & _ & Hif & ->).
      match goal with Hif0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) ?tb_i ?le_i ?m_i _ |- _ =>
        assert (Haft : tb_i = E0 /\ udo_post b_pool b_ol b_ord omobj m_c m_i /\ doc_chain_k b_pool omobj m_i (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n /\
          le_i ! object_list_processor._objList = Some (Vptr b_ola (Ptrofs.repr (104 * k))) /\ le_i ! object_list_processor._obj = Some (Vptr b_n o_n)) end.
      { inv Hif; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hsk end; refine (conj eq_refl (conj Hp_curr (conj Hch_1 (conj _ _)))); [repeat rewrite PTree.gso by cl_ident_neq; exact Hlist_l | repeat rewrite PTree.gso by cl_ident_neq; exact (PTree.gss _ _ _)]].
        match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Ssequence _ _)) _) _ _ _ _ |- _ => dl_seq_no_br Hb1 end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Ssequence _ _)) _ _ _ _ |- _ =>
          destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (? & ? & Hlc1 & Hsr_b & ->) end.
        eapply uo_eval_gvar_load in Hlc1; [rewrite Lcurr1 in Hlc1; inv Hlc1 | exact Scurr | reflexivity].
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hsr_b) as (? & ? & _ & Hif_sr & ->).
        match goal with Hif0 : exec_stmt _ _ _ _ ?m_i (Sifthenelse _ _ _) ?t_sr ?le_s ?m_s _ |- _ =>
          assert (Hsr_ok : t_sr = E0 /\ udo_post b_pool b_ol b_ord omobj m_i m_s /\
            doc_chain_k b_pool omobj m_s (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n /\
            Mem.load Mptr m_s loc 0 = Some (Vptr b_c o_c) /\
            le_s ! object_list_processor._objList = Some (Vptr b_ola (Ptrofs.repr (104 * k))) /\
            le_s ! object_list_processor._obj = Some (Vptr b_n o_n)) end.
        { inv Hif_sr; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hsk end; split; [reflexivity | split; [exact (udo_post_refl _ _ _ _ _ (proj1 Hp_curr)) | split; [exact Hch_1 | split; [exact Lcurr1 | split; [repeat rewrite PTree.gso by cl_ident_neq; exact Hlist_l | repeat rewrite PTree.gso by cl_ident_neq; exact (PTree.gss _ _ _)]]]]]].
          match goal with Hs_sr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
            destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_sr) as (? & ? & Hlc2 & Hcall_sr & ->) end.
          eapply uo_eval_gvar_load in Hlc2; [rewrite Lcurr1 in Hlc2; inv Hlc2 | exact Scurr | reflexivity].
          inv Hcall_sr; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
          match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Ssr in Hgs; inv Hgs end.
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply udo_deref_fun in Hd; [subst | reflexivity] end.
          rewrite Fsr in *; match goal with E : Some _ = Some _ |- _ => inv E end; match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
          match goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
          match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
          repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
          match goal with Hfc0 : eval_funcall _ _ _ (Internal object_list_processor.f_set_object_respawn_info_bits) _ _ _ _ |- _ =>
            eapply udo_set_respawn_info_bits_safe in Hfc0; [destruct Hfc0 as (-> & Hp_sr & Hch_sr & Hcur_sr) | exact H70 | exact (proj1 Hp_curr) | exact Hch_1 | exact (Hna _ _ _) ] end.
          rewrite !E0_left; refine (conj eq_refl (conj Hp_sr (conj Hch_sr (conj (Hcur_sr _ Lcurr1) (conj _ _))))); cbn [set_opttemp]; [repeat rewrite PTree.gso by cl_ident_neq; exact Hlist_l | repeat rewrite PTree.gso by cl_ident_neq; exact (PTree.gss _ _ _)]. }
        destruct Hsr_ok as (-> & Hp_sr & Hch_sr & Lcurr2 & Hl2 & Ho2).
        match goal with Hs_u : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
          destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_u) as (? & ? & Hlc3 & Hcall_u & ->) end.
        eapply uo_eval_gvar_load in Hlc3; [rewrite Lcurr2 in Hlc3; inv Hlc3 | exact Scurr | reflexivity].
        inv Hcall_u; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
        match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Suo in Hgs; inv Hgs end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply udo_deref_fun in Hd; [subst | reflexivity] end.
        rewrite Fuo in *; match goal with E : Some _ = Some _ |- _ => inv E end; match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
        match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
        repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
        match goal with Hfc0 : eval_funcall _ _ _ (Internal spawn_object.f_unload_object) _ _ _ _ |- _ =>
          destruct (Huo _ _ _ _ _ _ _ _ _ Hal Hch_sr (proj1 Hp_sr) Hfc0) as (-> & Hp_u & Hch_u) end.
        rewrite !E0_left; refine (conj eq_refl (conj (udo_post_trans _ _ _ _ _ _ _ Hp_curr (udo_post_trans _ _ _ _ _ _ _ Hp_sr Hp_u)) (conj Hch_u (conj _ _))));
          cbn [set_opttemp]; [repeat rewrite PTree.gso by cl_ident_neq; exact Hl2 | repeat rewrite PTree.gso by cl_ident_neq; exact Ho2]. }
      destruct Haft as (-> & Hp_b & Hch_b & Hl_b & Ho_b).
      eapply IH in Hcont; [destruct Hcont as (-> & -> & Hp_r); rewrite !E0_left; exact (conj eq_refl (conj eq_refl (udo_post_trans _ _ _ _ _ _ _ Hp_b Hp_r)))
        | exact Hch_b | exact (proj1 Hp_b) | exact Hl_b | exact Ho_b]. }
  match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    eapply Hloop in Hw; [destruct Hw as (-> & _ & Hp); rewrite !E0_left; exact (conj eq_refl Hp) | exact Hch | exact Hv | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity] end.
Qed.

Theorem op_full70_udo_preserves_pool_and_istat :
  forall lp b_pool b_ola b_ol b_ord b_curr b_ts omobj m t m' vr,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    Genv.find_symbol (globalenv lp) object_list_processor._sObjectListUpdateOrder = Some b_ord ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curr ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    b_curr <> b_ol -> b_curr <> b_ord -> b_curr <> b_pool ->
    b_ts <> b_ol -> b_ts <> b_ord -> b_ts <> b_pool ->
    Mem.valid_block m b_pool ->
    Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    (forall k z, nth_error [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1] k = Some z ->
      Mem.load Mint8signed m b_ord (Z.of_nat k) = Some (Vint (Int.repr z))) ->
    (forall k, 0 <= k < 16 -> forall m0, udo_post b_pool b_ol b_ord omobj m m0 ->
      exists bf of_, Mem.load Mptr m0 b_ola (104 * k + 96) = Some (Vptr bf of_) /\
        exists kl, doc_chain_k b_pool omobj m0 (b_ola, Ptrofs.repr (104 * k)) kl bf of_) ->
    (forall m0 b_c o_c b_ri o_ri sz, (sz = 4 \/ sz = 2) ->
      (exists co_obj o_ri_f,
        (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj /\
        field_offset (genv_cenv (globalenv lp)) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri_f, Full) /\
        Mem.load Mptr m0 b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr o_ri_f))) = Some (Vptr b_ri o_ri)) ->
      udo_respawn_disjoint b_pool b_ol b_ord b_curr omobj b_ri o_ri sz) ->
    (forall k, 0 <= k < 16 -> forall m0 b_c o_c k0 b_n o_n t0 m1 vr0,
      doc_aligned_obj b_pool omobj b_c o_c -> doc_chain_k b_pool omobj m0 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n ->
      Mem.valid_block m0 b_pool ->
      eval_funcall function_entry2 (globalenv lp) m0 (Internal spawn_object.f_unload_object) [Vptr b_c o_c] t0 m1 vr0 ->
      t0 = E0 /\ udo_post b_pool b_ol b_ord omobj m0 m1 /\ doc_chain_k b_pool omobj m1 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_list_processor.f_unload_deactivated_objects) nil t m' vr ->
    t = E0 /\ udo_post b_pool b_ol b_ord omobj m m' /\
    (forall ist, Mem.load Mint32 m b_pool (omobj + 308) = Some (Vint ist) -> Mem.load Mint32 m' b_pool (omobj + 308) = Some (Vint ist)).
Proof.
  intros lp b_pool b_ola b_ol b_ord b_curr b_ts omobj m t m' vr H70 Sol Sord Scurr Sts Hco Hcr Hcp Hto Htr Htp Hv Lol Hord Hch_all Hna Huo Hfc.
  destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  pose proof (po70_LO_olp lp H70) as Lolp.
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._unload_deactivated_objects_in_list object_list_processor.f_unload_deactivated_objects_in_list Lolp ltac:(vm_compute; reflexivity)) as (binl & Sinl & Finl).
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._set_object_respawn_info_bits object_list_processor.f_set_object_respawn_info_bits Lolp ltac:(vm_compute; reflexivity)) as (bsr & Ssr & Fsr).
  destruct (linkorder_resolves_funct lp spawn_object.prog spawn_object._unload_object spawn_object.f_unload_object (po70_LO_so lp H70) ltac:(vm_compute; reflexivity)) as (buo & Suo & Fuo).
  assert (Hvol : Mem.valid_block m b_ol) by (eapply Mem.valid_access_valid_block; exact (Mem.valid_access_implies _ _ _ _ _ Nonempty (Mem.load_valid_access _ _ _ _ _ Lol) ltac:(constructor))).
  assert (Hvord : Mem.valid_block m b_ord) by (eapply Mem.valid_access_valid_block; exact (Mem.valid_access_implies _ _ _ _ _ Nonempty (Mem.load_valid_access _ _ _ _ _ (Hord 0%nat 11 eq_refl)) ltac:(constructor))).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Ha : alloc_variables (globalenv lp) empty_env m _ _ _ |- _ =>
    destruct (udo_alloc_post (globalenv lp) b_pool b_ol b_ord omobj empty_env _ _ _ _ Hv Ha) as [Hp_al Hfresh] end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    assert (Hfr_ne : forall b lo hi, In (b, lo, hi) (blocks_of_env (globalenv lp) e) -> b <> b_pool /\ b <> b_ol /\ b <> b_ord)
      by (intros b lo hi Hin; unfold blocks_of_env in Hin; apply in_map_iff in Hin; destruct Hin as ([id [b0 ty]] & Heq & Hin_e);
          inv Heq; apply PTree.elements_complete in Hin_e; destruct (Hfresh _ _ _ Hin_e) as [Hemp | Hnv];
          [rewrite PTree.gempty in Hemp; discriminate |
           repeat split; intro E; subst; [exact (Hnv Hv) | exact (Hnv Hvol) | exact (Hnv Hvord)]]) end.
  assert (Honly_fill : forall id, id <> object_list_processor._filler -> e ! id = None).
  { intros id Hne; match goal with Ha : alloc_variables (globalenv lp) empty_env m _ e _ |- _ =>
      cbn [object_list_processor.f_unload_deactivated_objects fn_vars] in Ha; inv Ha;
      match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end; apply PTree.gso; exact Hne end. }
  assert (Hloop : forall n z_i m0 le0 t0 le1 m1 out1,
    Z.of_nat (11 - n) = z_i -> (1 <= n <= 11)%nat -> udo_post b_pool b_ol b_ord omobj m m0 ->
    le0 ! object_list_processor._i = Some (Vint (Int.repr z_i)) ->
    exec_stmt function_entry2 (globalenv lp) e le0 m0
      (match object_list_processor.f_unload_deactivated_objects.(fn_body) with Ssequence _ (Ssequence l _) => l | _ => Sskip end)
      t0 le1 m1 out1 ->
    t0 = E0 /\ out1 = Out_normal /\ udo_post b_pool b_ol b_ord omobj m m1).
  { intros n; induction n as [| n IH]; intros z_i m0 le0 t0 le_f m_f out1 Hi Hle Hp0 Hil Hl; [lia |].
    cbn [object_list_processor.f_unload_deactivated_objects fn_body] in Hl.
    apply udo_sloop_skip_inv in Hl; destruct Hl as [[Hbr ->] | [(t1 & t2 & le_m & m_m & out_b & Hb & Hoc & Hlp2 & ->) | (rv & Hret & _)]].
    - (* break branch: listIndex == -1 *)
      inv Hbr; [exfalso; match goal with Htail : exec_stmt _ _ _ _ _ (Ssequence _ (Sset _ _)) _ _ _ _ |- _ =>
                  apply dl_only_norm_sound in Htail; [congruence | vm_compute; reflexivity] end |].
      match goal with Hhd : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
        inv Hhd; [match goal with Hset : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) (Sset _ _)) _ _ _ _ |- _ =>
                    dl_seq_no_br Hset end;
                  match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
                    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (? & ? & _ & Hs2 & ->); inv Hs2 end;
                  match goal with Hs3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs3 end;
                  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hif; destruct b; [match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end
                                         | match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end] end
                 | exfalso; match goal with Hset : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
                    apply dl_only_norm_sound in Hset; [congruence | vm_compute; reflexivity] end] end.
      rewrite !E0_left; exact (conj eq_refl (conj eq_refl Hp0)).
    - (* normal/continue branch: load listIndex, call udo_in_list_safe, increment i *)
      apply udo_seq_inv in Hb; destruct Hb as [(t_hd & t_rst & le_hd & m_hd & Hhdr & Hrest & Et_hb) | [Hhdr Hne_n]];
        [idtac | exfalso; apply udo_seq_inv in Hhdr; destruct Hhdr as [(? & ? & ? & ? & _ & Hif & _) | [Hs Hne_s]];
          [apply udo_if_inv in Hif; destruct Hif as (_ & b & _ & _ & Hbr0); destruct b;
             [inv_sskip Hbr0; exact (Hne_n eq_refl) | inv Hbr0; destruct Hoc as [Hoc|Hoc]; subst; discriminate]
          | apply dl_only_norm_sound in Hs; [exact (Hne_s Hs) | reflexivity]]].
      assert (Hhdr_ok : exists z_li, nth_error [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1] (Z.to_nat z_i) = Some z_li /\
        z_li <> -1 /\ 0 <= z_li < 16 /\ t_hd = E0 /\ m_hd = m0 /\ le_hd ! object_list_processor._listIndex = Some (Vint (Int.repr z_li)) /\
        le_hd ! object_list_processor._i = Some (Vint (Int.repr z_i))).
      { assert (Hk_lt : (Z.to_nat z_i < 11)%nat) by lia.
        destruct (nth_error [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1] (Z.to_nat z_i)) as [z_li|] eqn:Enth;
          [| exfalso; apply nth_error_None in Enth; cbn in Enth; lia].
        assert (Hord0 : Mem.load Mint8signed m0 b_ord (Z.of_nat (Z.to_nat z_i)) = Some (Vint (Int.repr z_li)))
          by (eapply Mem.load_unchanged_on; [exact (proj2 Hp0) | intros i _ ; right; left; reflexivity | exact (Hord _ _ Enth)]).
        rewrite Z2Nat.id in Hord0 by lia.
        eapply dl_seq_norm in Hhdr; [destruct Hhdr as (? & ? & ? & ? & Hset & Hif & ->) | vm_compute; reflexivity].
        dl_seq_no_br Hset.
        match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
          destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (? & ? & Hsub & Hcast & ->) end.
        match goal with Hs3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs3 end.
        inv Hif; destruct b; [| match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end].
        inv Hsub. match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
        match goal with Hb0 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => rename Hb0 into Hbin end.
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hbin) as (? & ? & Hev & Hei & Hbo).
        inv Hev.
        match goal with Hlv2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => rename Hlv2 into Hlv_ord end.
        eapply cl_eval_var_global_inv in Hlv_ord; [destruct Hlv_ord as (Hgs & -> & ->) | apply Honly_fill; cl_ident_neq].
        rewrite Sord in Hgs; inv Hgs.
        match goal with Hd : deref_loc (typeof (Evar _ (tarray _ _))) _ _ _ _ _ |- _ => apply udo_deref_fun in Hd; [subst | reflexivity] end.
        apply cl_eval_temp_inv in Hei; rewrite Hil in Hei; inv Hei.
        unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hbo;
          cbn [typeof classify_add typeconv remove_attributes tarray tschar tint noattr Archi.ptr64 ptrofs_of_int sizeof] in Hbo; cbn iota in Hbo; inv Hbo.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
          inv Hd;
          [ match goal with Ha : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end
          | match goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; discriminate end
          | match goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; discriminate end ] end.
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
          unfold Mem.loadv in Hl; rewrite Ptrofs.add_zero_l in Hl;
          match type of Hl with Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr ?z)))) = _ =>
            assert (Ez : z = Z.of_nat (11 - S n)) by (destruct n as [|[|[|[|[|[|[|[|[|[|]]]]]]]]]]; reflexivity);
            rewrite Ez in Hl;
            replace (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr (Z.of_nat (11 - S n)))))) with (Z.of_nat (11 - S n)) in Hl by
              (unfold Ptrofs.mul, Ptrofs.of_ints;
               assert (Int.min_signed = -2147483648) by reflexivity; assert (Int.max_signed = 2147483647) by reflexivity; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity;
               rewrite (Int.signed_repr (Z.of_nat (11 - S n))), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (Z.of_nat (11 - S n))) by lia;
               rewrite Z.mul_1_l, Ptrofs.unsigned_repr by lia; reflexivity) end;
          rewrite Hord0 in Hl; inv Hl end.
        match goal with Hc : eval_expr _ _ _ _ (Ecast (Etempvar object_list_processor._t'4 tschar) tint) _ |- _ =>
          inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
        assert (Hz_vals : z_li = 11 \/ z_li = 9 \/ z_li = 10 \/ z_li = 0 \/ z_li = 5 \/ z_li = 4 \/ z_li = 2 \/ z_li = 6 \/ z_li = 8 \/ z_li = 12 \/ z_li = -1)
          by (remember (Z.to_nat (Z.of_nat (11 - S n))) as k0;
              destruct k0 as [|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]; cbn in Enth; inv Enth; lia).
        match goal with H : sem_cast _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_cast classify_cast typeconv remove_attributes] in H; inv H end.
        match goal with H8 : exec_stmt _ _ _ _ _ (Sset object_list_processor._listIndex _) _ _ _ _ |- _ => inv H8 end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'1 _) _ |- _ =>
          apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hsk end.
        match goal with Ht4 : eval_expr _ _ _ _ (Etempvar object_list_processor._t'4 tschar) _ |- _ =>
          apply cl_eval_temp_inv in Ht4; rewrite PTree.gss in Ht4; inv Ht4 end.
        match goal with Hne : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hne) as (? & ? & Ht1 & Hm1 & Hbo);
          apply cl_eval_temp_inv in Ht1; repeat rewrite PTree.gso in Ht1 by cl_ident_neq; rewrite PTree.gss in Ht1; inv Ht1;
          inv Hm1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end;
          cbn [typeof sem_unary_operation sem_neg sem_binary_operation sem_cmp] in Hbo; inv Hbo end.
        assert (Hne_m1 : z_li <> -1).
        { intro E; subst z_li.
          match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; inv Hsc end.
          match goal with Hn : sem_unary_operation Oneg _ _ _ = Some _ |- _ => cbn in Hn; inv Hn end.
          match goal with Hc : sem_cmp Cne _ _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
          match goal with Hbv : _ = Some true |- _ => cbn in Hbv; discriminate Hbv end. }
        exists z_li; split; [exact eq_refl | repeat split].
        - exact Hne_m1.
        - destruct Hz_vals as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]; try lia; exact (False_ind _ (Hne_m1 eq_refl)).
        - destruct Hz_vals as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]; try lia; exact (False_ind _ (Hne_m1 eq_refl)).
        - cl_ptree_lookup; destruct Hz_vals as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]];
            match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; inv Hsc; reflexivity end.
        - repeat rewrite PTree.gso by cl_ident_neq; exact Hil. }
      destruct Hhdr_ok as (z_li & Enth & Hne_m1 & Hz_rng & -> & -> & Hli_l & Hi_l).
      destruct (Hch_all z_li Hz_rng m0 Hp0) as (bf & of_ & Lhd & kl & Hch).
      assert (Lo0 : Mem.load Mptr m0 b_ol 0 = Some (Vptr b_ola Ptrofs.zero))
        by (eapply Mem.load_unchanged_on; [exact (proj2 Hp0) | intros i _; left; reflexivity | exact Lol]).
      eapply dl_seq_norm in Hrest; [destruct Hrest as (? & ? & ? & ? & Hcall_s & Hinc & ->) | vm_compute; reflexivity].
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hcall_s) as (? & ? & Hgl & Hcall & ->).
      inv Hgl;
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        eapply cl_eval_var_global_inv in Hlv; [destruct Hlv as (Hgs & -> & ->) | apply Honly_fill; cl_ident_neq];
        rewrite Sol in Hgs; inv Hgs end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd;
        [ match goal with Ha : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end
        | match goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; discriminate end
        | match goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; discriminate end ] end;
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hl; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hl; rewrite Lo0 in Hl; inv Hl end.
      inv Hcall; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        eapply cl_eval_var_global_inv in Hlv; [destruct Hlv as (Hgs & -> & ->) | apply Honly_fill; cl_ident_neq];
        rewrite Sinl in Hgs; inv Hgs end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply udo_deref_fun in Hd; [subst | reflexivity] end.
      rewrite Finl in *; match goal with E : Some _ = Some _ |- _ => inv E end; match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
      match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
      match goal with Hb0 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb0) as (? & ? & Htv & Hli & Hbo);
        apply cl_eval_temp_inv in Htv; rewrite PTree.gss in Htv; inv Htv;
        apply cl_eval_temp_inv in Hli; rewrite PTree.gso in Hli by cl_ident_neq; rewrite Hli_l in Hli; inv Hli;
        cbn [typeof] in Hbo; unfold sem_binary_operation, sem_add in Hbo;
        change (classify_add (tptr (Tstruct object_list_processor._ObjectNode noattr)) tint)
          with (add_case_pi (Tstruct object_list_processor._ObjectNode noattr) Signed) in Hbo;
        unfold sem_add_ptr_int in Hbo;
        cbn [Archi.ptr64 ptrofs_of_int] in Hbo; rewrite Hsz in Hbo; inv Hbo end.
      match goal with Esc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
        cbn [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
      match goal with Hfc0 : eval_funcall _ _ _ (Internal object_list_processor.f_unload_deactivated_objects_in_list) _ _ _ _ |- _ =>
        replace (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr z_li)))) with (Ptrofs.repr (104 * z_li)) in Hfc0 by
          (rewrite Ptrofs.add_zero_l; unfold Ptrofs.mul, Ptrofs.of_ints;
           assert (Int.min_signed = -2147483648) by reflexivity; assert (Int.max_signed = 2147483647) by reflexivity; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity;
           rewrite (Int.signed_repr z_li), (Ptrofs.unsigned_repr 104), (Ptrofs.unsigned_repr z_li) by lia; reflexivity) end.
      match goal with Hfc0 : eval_funcall _ _ _ (Internal object_list_processor.f_unload_deactivated_objects_in_list) _ _ _ _ |- _ =>
        eapply udo_in_list_safe in Hfc0; [destruct Hfc0 as (-> & Hp_step) | exact H70 | exact Scurr | exact Ssr | exact Fsr | exact Suo | exact Fuo | exact Hco | exact Hcr | exact Hcp | exact Hz_rng | exact Hna | exact (Huo z_li Hz_rng) | exact (proj1 Hp0) | exact Lhd | exact Hch] end.
      inv Hinc; match goal with Ht : eval_expr _ _ _ _ (Ebinop Oadd (Etempvar object_list_processor._i _) _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Ht) as (? & ? & Hti & Hc1 & Hbo);
        apply cl_eval_temp_inv in Hti; cbn [set_opttemp] in Hti; repeat rewrite PTree.gso in Hti by cl_ident_neq; rewrite Hi_l in Hti; inv Hti;
        apply cl_eval_const_int_inv in Hc1; subst; cbn in Hbo; inv Hbo end.
      eapply IH with (z_i := Z.of_nat (11 - S n) + 1) in Hlp2;
        [destruct Hlp2 as (-> & -> & Hpf); rewrite !E0_left; exact (conj eq_refl (conj eq_refl Hpf))
        | lia
        | assert (Hn_ge1 : (1 <= n)%nat) by (destruct n as [| n']; [exfalso; assert (z_li = -1) by (cbn in Enth; inv Enth; reflexivity); exact (Hne_m1 ltac:(assumption)) | lia]); lia
        | exact (udo_post_trans _ _ _ _ _ _ _ Hp0 Hp_step)
        | cbn [set_opttemp]; rewrite PTree.gss;
          destruct n as [|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]; try lia;
          try (cbn in Enth; inv Enth; exact (False_ind _ (Hne_m1 eq_refl))); reflexivity].
    - (* unreachable Sreturn inside loop body *)
      exfalso; apply udo_seq_inv in Hret;
      destruct Hret as [(? & ? & ? & ? & _ & Hrest & _) | [Hhdr _]].
      + apply dl_only_norm_sound in Hrest; [discriminate | vm_compute; reflexivity].
      + apply udo_seq_inv in Hhdr; destruct Hhdr as [(? & ? & ? & ? & _ & Hif & _) | [Hs _]].
        * apply udo_if_inv in Hif; destruct Hif as (_ & b & _ & _ & Hb0); destruct b; [inv Hb0 | inv Hb0].
        * apply dl_only_norm_sound in Hs; [discriminate | vm_compute; reflexivity]. }
  match goal with Hbd : exec_stmt _ _ _ _ _ (fn_body object_list_processor.f_unload_deactivated_objects) _ _ _ _ |- _ =>
    cbn [object_list_processor.f_unload_deactivated_objects fn_body] in Hbd; dl_seq_no_br Hbd end.
  match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0 end.
  match goal with Hc0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc0; subst end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sloop _ _) _) _ _ _ _ |- _ =>
    apply udo_seq_inv in H; destruct H as [(? & ? & ? & ? & Hlp & Hts & ->) | [Hlp Hne]];
    [| exfalso; eapply Hloop with (n := 11%nat) (z_i := 0) in Hlp;
       [destruct Hlp as (_ & Ho & _); exact (Hne Ho) | reflexivity | lia | exact Hp_al | cl_ptree_lookup; reflexivity]] end.
  eapply Hloop with (n := 11%nat) (z_i := 0) in Hlp; [destruct Hlp as (-> & _ & Hp1) | reflexivity | lia | exact Hp_al | cl_ptree_lookup; reflexivity].
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hts) as (? & ? & _ & Has_ts & ->).
  inv Has_ts; match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    eapply cl_eval_var_global_inv in Hlv; [destruct Hlv as (Hgs & -> & ->) | apply Honly_fill; cl_ident_neq]; rewrite Sts in Hgs; inv Hgs end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => apply (udo_assign_val_inv _ Mint32) in Hal; [| reflexivity] end.
  match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
    pose proof (udo_store_disjoint_post b_pool b_ol b_ord omobj _ _ _ _ _ _ (proj1 Hp1) (conj Hto (conj Htr (or_introl Htp))) Hst) as Hp2 end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    pose proof (udo_free_list_post b_pool b_ol b_ord omobj _ _ _ (proj1 Hp2) Hfr_ne Hfr) as Hp3 end.
  pose proof (udo_post_trans _ _ _ _ _ _ _ Hp1 (udo_post_trans _ _ _ _ _ _ _ Hp2 Hp3)) as Hpf.
  rewrite !E0_left; split; [reflexivity | split; [exact Hpf | intros ist List; exact (udo_post_preserves_istat _ _ _ _ _ _ _ Hpf List)]].
Qed.
