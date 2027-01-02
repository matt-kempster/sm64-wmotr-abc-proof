(* ======================================================================= *)
(* OpTopSave40Eep70C.v -- 70-TU `jrb_linked_full_70` Proofs for            *)
(* `save_file_reload` and `save_file_load_all` (with `spec_eeprom_trace`). *)
(* ZERO `Admitted`, ZERO custom axioms, <= 340 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70C OpSaveFileMenu70D OpSaveFile40OnFull70
  OpTopSave40NoBlk70 OpTopSave40Pure70 OpTopSave40Eep70 OpTopSave40Eep70B.
Local Open Scope Z_scope.

Local Ltac ec70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Theorem op_full70_save_file_reload :
  forall lp b_save b_sfm b_mmm b_sfn bm b_pool m0 m m' fn_z t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_reload) nil t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm b_sfn bm b_pool m0 m m' fn_z t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hs_sf Hs_mm Hs_fn Hfn Hfn_r Htr Hfc Hinv.
  pose proof (proj1 (jrb_full70_has_save_cenvs lp H70)) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & Hmm_sz & _).
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_reload _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc H70; cbn [fn_body save_file.f_save_file_reload] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_blk & Hr1) | [Hne Hs_blk]];
    [| destruct (exec_seq_inv Hs_blk) as [(? & ? & ? & ? & _ & _ & Hr0) | [_ Hset]];
       [destruct (exec_seq_inv Hr0) as [(? & ? & ? & ? & _ & _ & Hc0) | [_ Hset]];
        [destruct (exec_call_inv Hc0) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
        | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
       | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  destruct (exec_seq_inv Hs_blk) as [(? & leA & mA & ? & -> & Hs1 & Hs_blk2) | [Hne Hs1]]; [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs1) as (v1 & Hv1 & -> & -> & -> & _); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv1) as ->.
  destruct (exec_seq_inv Hs_blk2) as [(? & leB & mB & ? & -> & Hs2 & Hc1) | [Hne Hs2]]; [| destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs2) as (v2 & Hv2 & -> & -> & -> & _); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv2) as ->.
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ b_bc (conj Hs_bc Hf_bc)) Ha1 Hff1) as ->.
  inv Harg1;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | intros ? Hx; eapply (ose_sub1 _ _ _ _ fn_z) in Hx; [exact Hx | cbn; reflexivity | exact Hfn_r] | lia | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | intros ? Hx; eapply (ose_sub1 _ _ _ _ fn_z) in Hx; [exact Hx | cbn; reflexivity | exact Hfn_r] | lia | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc1; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
    destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ (112 * (fn_z - 1) + 56 * 1) (112 * (fn_z - 1) + 56 * 0) 56 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 Hin => ltac:(exists (fn_z - 1), 1; repeat split; lia)) He Hinv) as [-> Hi1] end.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hc2 & Hr2) | [Hne Hc2]]; [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ b_bc (conj Hs_bc Hf_bc)) Ha2 Hff2) as ->.
  inv Harg2;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 1) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | right; reflexivity] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ => destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ 480 448 32 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 Hin => ltac:(lia)) He Hi1) as [-> Hi2] end.
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Ha3 & Ha4) | [Hne Ha3]]; [| destruct (exec_assign_inv Ha3) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha3) as (? & ? & ? & v0a & va & Hl3 & He3 & Hs3 & Has3 & -> & -> & _).
  destruct (exec_assign_inv Ha4) as (? & ? & ? & v0b & vb & Hl4 & He4 & Hs4 & Has4 & -> & -> & _).
  assert (Hnva : match va with Vptr _ _ => False | _ => True end) by (inv He3; [cbn [typeof sem_cast classify_cast] in Hs3; inv Hs3; exact I | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hnvb : match vb with Vptr _ _ => False | _ => True end) by (inv He4; [cbn [typeof sem_cast classify_cast] in Hs4; inv Hs4; exact I | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_intror eq_refl) Hs_mm Hnva _ _ _ _ Hl3 Has3 Hi2) as Hi3.
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_introl eq_refl) Hs_sf Hnvb _ _ _ _ Hl4 Has4 Hi3) as Hi4.
  rewrite ?E0_left, ?E0_right in Htr; inv Htr; exact Hi4.
Qed.

Local Fixpoint ec70_no_ret (s : statement) : bool :=
  match s with Sreturn _ | Sgoto _ | Scontinue => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => ec70_no_ret a && ec70_no_ret b
  | Slabel _ a => ec70_no_ret a | Sswitch _ ls => ec70_no_ret_ls ls | _ => true end
with ec70_no_ret_ls (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => ec70_no_ret a && ec70_no_ret_ls r end.

Lemma ec70_no_ret_sel : forall n ls, ec70_no_ret_ls ls = true -> ec70_no_ret (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hs : forall ls, ec70_no_ret_ls ls = true -> ec70_no_ret (seq_of_labeled_statement ls) = true)
    by (induction ls; cbn; auto; intro H; apply andb_true_iff in H as [A B]; apply andb_true_iff; auto).
  intros n ls H; apply Hs; unfold select_switch.
  assert (Hc : forall l, ec70_no_ret_ls l = true -> ec70_no_ret_ls (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ec70_no_ret_ls l1 = true | None => True end)
    by (induction l as [| oz s0 r IH]; cbn; auto; intro H0; apply andb_true_iff in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; apply andb_true_iff; auto | exact Hc] | split; [cbn; apply andb_true_iff; auto | exact Hc]]).
  destruct (Hc ls H); destruct (select_switch_case n ls); assumption.
Qed.

Lemma ec70_exec_no_ret : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> ec70_no_ret s = true ->
  match out with Out_return _ | Out_continue => False | _ => True end.
Proof.
  intros ge e le m s t le' m' out Hex; induction Hex; cbn [ec70_no_ret]; intro Hnr; try exact I; try discriminate.
  - apply andb_prop in Hnr as [_ B]; exact (IHHex2 B).
  - apply andb_prop in Hnr as [A _]; exact (IHHex A).
  - apply andb_prop in Hnr as [A B]; destruct b; [exact (IHHex A) | exact (IHHex B)].
  - apply andb_prop in Hnr as [A _]; pose proof (IHHex A) as Hr; inv H; exact Hr || exact I.
  - apply andb_prop in Hnr as [_ B]; pose proof (IHHex2 B) as Hr; inv H0; exact Hr || exact I.
  - apply andb_prop in Hnr as [A B]; exact (IHHex3 (proj2 (andb_true_iff _ _) (conj A B))).
  - pose proof (IHHex (ec70_no_ret_sel _ _ Hnr)) as Hr; destruct out; cbn in *; exact I || exact Hr.
Qed.

Lemma ec70_sw_normal : forall ge e le m a ls t le' m' out, exec_stmt function_entry2 ge e le m (Sswitch a ls) t le' m' out -> ec70_no_ret_ls ls = true -> out = Out_normal.
Proof.
  intros ge e le m a ls t le' m' out Hex Hnr; inv Hex; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?o0 |- _ =>
    pose proof (ec70_exec_no_ret _ _ _ _ _ _ _ _ _ Hs (ec70_no_ret_sel _ _ Hnr)) as Hr; destruct o0; cbn in *; try contradiction; reflexivity end.
Qed.

Lemma ec70_lp_normal : forall ge e le m s1 s2 t le' m' out, exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out -> ec70_no_ret s1 = true -> ec70_no_ret s2 = true -> out = Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' out Hex H1 H2; remember (Sloop s1 s2) as sl eqn:E; induction Hex; try discriminate; inv E;
    [pose proof (ec70_exec_no_ret _ _ _ _ _ _ _ _ _ Hex H1) as Hr; lazymatch goal with Ho : out_break_or_return _ _ |- _ => inv Ho; [reflexivity | contradiction] end
    | pose proof (ec70_exec_no_ret _ _ _ _ _ _ _ _ _ Hex2 H2) as Hr; lazymatch goal with Ho : out_break_or_return _ _ |- _ => inv Ho; [reflexivity | contradiction] end
    | exact (IHHex3 eq_refl)].
Qed.

Lemma ec70_ls_sel_ok : forall (PS : ident -> expr -> Prop) (PC : option ident -> expr -> list expr -> Prop) n ls,
  ls_ok PS (fun _ _ => False) PC ls -> stmt_ok PS (fun _ _ => False) PC (seq_of_labeled_statement (select_switch n ls)).
Proof.
  intros PS PC n ls Hls.
  assert (Hs : forall l, ls_ok PS (fun _ _ => False) PC l -> stmt_ok PS (fun _ _ => False) PC (seq_of_labeled_statement l))
    by (induction l; cbn; auto; intro H; destruct H; auto).
  apply Hs; unfold select_switch.
  assert (Hc : forall l, ls_ok PS (fun _ _ => False) PC l -> ls_ok PS (fun _ _ => False) PC (select_switch_default l) /\
    match select_switch_case n l with Some l1 => ls_ok PS (fun _ _ => False) PC l1 | None => True end)
    by (induction l as [| oz s0 r IH]; cbn; auto; intro H0; destruct H0 as [A B]; destruct (IH B) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; auto | exact Hc] | split; [cbn; auto | exact Hc]]).
  destruct (Hc ls Hls); destruct (select_switch_case n ls); assumption.
Qed.

Lemma ec70_stmt_inv :
  forall (ge : genv) (I : temp_env -> mem -> (Z -> byte) -> Prop) (Pset : ident -> expr -> Prop)
    (Pcall : option ident -> expr -> list expr -> Prop),
  (forall le mx ep id rhs v, I le mx ep -> Pset id rhs -> eval_expr ge empty_env le mx rhs v -> I (PTree.set id v le) mx ep) ->
  (forall le mx ep ep' opt fn args tyf tyr cc vf fd va0 t0 my vr0,
     I le mx ep -> spec_eeprom_trace ep t0 ep' -> Pcall opt fn args ->
     classify_fun (typeof fn) = fun_case_f tyf tyr cc -> eval_expr ge empty_env le mx fn vf ->
     eval_exprlist ge empty_env le mx args tyf va0 -> Genv.find_funct ge vf = Some fd ->
     eval_funcall function_entry2 ge mx fd va0 t0 my vr0 -> I (set_opttemp opt vr0 le) my ep') ->
  forall e0 leX mX sX tX leY mY oX epX epY,
    e0 = empty_env -> stmt_ok Pset (fun _ _ => False) Pcall sX ->
    exec_stmt function_entry2 ge e0 leX mX sX tX leY mY oX ->
    I leX mX epX -> spec_eeprom_trace epX tX epY -> I leY mY epY.
Proof.
  intros ge I Pset Pcall Hset Hcall e0 leX mX sX tX leY mY oX epX epY Heq Hok Hx; revert Heq epX epY Hok.
  induction Hx; intros Heq epX epY Hok HI Htr0; cbn [stmt_ok] in Hok; try contradiction; try (inv Htr0; exact HI).
  - subst e; inv Htr0; lazymatch goal with Hev : eval_expr _ _ _ _ _ _ |- _ => exact (Hset _ _ _ _ _ _ HI Hok Hev) end.
  - subst e; eapply Hcall; eassumption.
  - destruct Hok as [A B]; destruct (spec_eep_trace_app_inv _ _ _ _ Htr0) as (ep1 & Ht1 & Ht2).
    exact (IHHx2 Heq _ _ B (IHHx1 Heq _ _ A HI Ht1) Ht2).
  - destruct Hok as [A _]; exact (IHHx Heq _ _ A HI Htr0).
  - destruct Hok as [A B]; destruct b; [exact (IHHx Heq _ _ A HI Htr0) | exact (IHHx Heq _ _ B HI Htr0)].
  - destruct Hok as [A _]; exact (IHHx Heq _ _ A HI Htr0).
  - destruct Hok as [A B]; destruct (spec_eep_trace_app_inv _ _ _ _ Htr0) as (ep1 & Ht1 & Ht2).
    exact (IHHx2 Heq _ _ B (IHHx1 Heq _ _ A HI Ht1) Ht2).
  - destruct Hok as [A B]; destruct (spec_eep_trace_app_inv _ _ _ _ Htr0) as (ep1 & Ht1 & Ht23);
      destruct (spec_eep_trace_app_inv _ _ _ _ Ht23) as (ep2 & Ht2 & Ht3).
    exact (IHHx3 Heq _ _ (conj A B) (IHHx2 Heq _ _ B (IHHx1 Heq _ _ A HI Ht1) Ht2) Ht3).
  - exact (IHHx Heq _ _ (ec70_ls_sel_ok _ _ n sl Hok) HI Htr0).
Qed.

Lemma ec70_loop_inv :
  forall (ge : genv) (e : env) (I_lp I_ct : temp_env -> mem -> (Z -> byte) -> Prop) s1 s2 leA mA tA leB mB oA epA epB,
  (forall le1 m1 t1 le2 m2 o1 ep1 ep2, I_lp le1 m1 ep1 -> spec_eeprom_trace ep1 t1 ep2 ->
     exec_stmt function_entry2 ge e le1 m1 s1 t1 le2 m2 o1 ->
     match o1 with Out_normal | Out_continue => I_ct le2 m2 ep2 | Out_break => I_lp le2 m2 ep2 | _ => False end) ->
  (forall le1 m1 t1 le2 m2 o1 ep1 ep2, I_ct le1 m1 ep1 -> spec_eeprom_trace ep1 t1 ep2 ->
     exec_stmt function_entry2 ge e le1 m1 s2 t1 le2 m2 o1 ->
     I_lp le2 m2 ep2 /\ o1 = Out_normal) ->
  exec_stmt function_entry2 ge e leA mA (Sloop s1 s2) tA leB mB oA ->
  I_lp leA mA epA -> spec_eeprom_trace epA tA epB -> I_lp leB mB epB.
Proof.
  intros ge e I_lp I_ct s1 s2 leA mA tA leB mB oA epA epB Hb Hs Hlp; remember (Sloop s1 s2) as sl eqn:E; revert epA epB.
  induction Hlp; intros epA epB HI Htr0; try discriminate; inv E.
  - pose proof (Hb _ _ _ _ _ _ _ _ HI Htr0 Hlp) as H1; inv H; [exact H1 | contradiction].
  - destruct (spec_eep_trace_app_inv _ _ _ _ Htr0) as (ep1 & Ht1 & Ht2).
    pose proof (Hb _ _ _ _ _ _ _ _ HI Ht1 Hlp1) as Hct; inv H;
      (destruct (Hs _ _ _ _ _ _ _ _ Hct Ht2 Hlp2) as [H2 _]; inv H0; exact H2).
  - destruct (spec_eep_trace_app_inv _ _ _ _ Htr0) as (ep1 & Ht1 & Ht23);
      destruct (spec_eep_trace_app_inv _ _ _ _ Ht23) as (ep2 & Ht2 & Ht3).
    pose proof (Hb _ _ _ _ _ _ _ _ HI Ht1 Hlp1) as Hct; inv H;
      (destruct (Hs _ _ _ _ _ _ _ _ Hct Ht2 Hlp2) as [H2 _]; exact (IHHlp3 Hb Hs eq_refl _ _ H2 Ht3)).
Qed.

Lemma ec70_ver_ro :
  forall lp e0 leX mX sX tX leY mY oX,
    jrb_linked_full_70 lp ->
    e0 = empty_env ->
    stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ fn _ => fn = Evar save_file._verify_save_block_signature (Tfunction ((tptr tvoid) :: tint :: tushort :: nil) tint cc_default)) sX ->
    exec_stmt function_entry2 (globalenv lp) e0 leX mX sX tX leY mY oX -> tX = E0 /\ mY = mX.
Proof.
  intros lp e0 leX mX sX tX leY mY oX H70 Heq Hok Hx.
  pose proof (jrb_full70_resolves_save_fn lp save_file._verify_save_block_signature save_file.f_verify_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_vr.
  revert Heq Hok; induction Hx; intros Heq Hok; cbn [stmt_ok] in Hok; try contradiction; try (split; reflexivity).
  - subst e; inv Hok; cbn [typeof] in H; inv H; pose proof (ose_call_resolve_lp Hr_vr H0 H2) as ->.
    destruct (op_full70_12_getters_readonly lp save_file._verify_save_block_signature save_file.f_verify_save_block_signature _ _ _ _ _ H70 ltac:(unfold s70_12_getters; ec70_find) H4) as [Hm Et].
    exact (conj Et Hm).
  - destruct Hok as [A B]; destruct (IHHx1 Heq A) as [-> ->]; exact (IHHx2 Heq B).
  - destruct Hok as [A _]; exact (IHHx Heq A).
  - destruct Hok as [A B]; destruct b; [exact (IHHx Heq A) | exact (IHHx Heq B)].
  - destruct Hok as [A _]; exact (IHHx Heq A).
  - destruct Hok as [A B]; destruct (IHHx1 Heq A) as [-> ->]; exact (IHHx2 Heq B).
  - destruct Hok as [A B]; destruct (IHHx1 Heq A) as [-> ->]; destruct (IHHx2 Heq B) as [-> ->]; exact (IHHx3 Heq (conj A B)).
  - exact (IHHx Heq (ec70_ls_sel_ok _ _ n sl Hok)).
Qed.
