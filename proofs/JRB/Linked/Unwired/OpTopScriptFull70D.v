(* ======================================================================= *)
(* OpTopScriptFull70D.v -- Part 4/5 of full `level_script_execute` closure.*)
(* 1. Exact 38-byte `gLevelToCourseNumTable` RO lookup.                    *)
(* 2. Direct `ClightBigstep` proofs on `jrb_linked_full_70 lp` for:        *)
(*    - `0x3C` (`level_cmd_get_or_set_var` `OP_GET` read-only branch),     *)
(*    - `0x2D` (`area_update_objects` -> `update_objects(0)`),             *)
(*    - all 8 other `verified_9_level_callbacks`.                          *)
(* ZERO `JRBTopAssembly` dependency, ZERO `Admitted`, ZERO custom axioms.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_script level_update area memory save_file surface_collision object_list_processor level_main_scripts jrb_script title_screen file_select star_select.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA OpLevelScriptAndInitEval OpROMLevelScripts OpMainLevelScripts OpLevelScriptExecLoop OpFull69ReadOnlyTables OpFull70TuCallCollapse OpTopFull70Engine OpTopInit70 OpTopROTables70 OpTopSaveCollapse70 OpTopLvlInitUpdateStep OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

Local Ltac c70_inv_fn Hfc := inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *; match goal with Hav : alloc_variables _ _ _ nil ?ma ?mb |- _ => inversion Hav; subst mb; clear Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end; match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac c70_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Theorem ls70_level_to_course_table_exact :
  forall lp m_init m b_tcrs k v,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
    Mem.unchanged_on (fun b _ => b = b_tcrs) m_init m -> 0 <= k < 38 ->
    Mem.load Mint8signed m b_tcrs k = Some v -> exists c, v = Vint c /\ 0 <= Int.signed c <= 25 /\ (Int.signed c = 3 <-> k = 11).
Proof.
  intros lp m_init m b_tcrs k v H70 Hinit Hsym Hunch Hk Hld; destruct ls70c_rom_static_extra as (_ & _ & _ & Dtbl & Hall38 & Hsz1 & Hnv).
  destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo); pose proof (linkorder_trans _ _ _ (jrb_core_LO_save_file lc Hc) Hlo) as LO_sf.
  destruct (lo_resolves_gvar_init_def save_file.prog lp _ _ (ls70c_norepet_70 lp H70) LO_sf Dtbl ltac:(cbn; discriminate) ltac:(intros ? E; cbn in E; discriminate)) as (b0 & gv' & Sb0 & Hvi & Hgi & Hgv_nv).
  rewrite Hsym in Sb0; injection Sb0 as <-; rewrite Hnv in Hgv_nv; pose proof (proj1 (proj2 (proj2 (Genv.init_mem_characterization _ _ Hvi Hinit))) Hgv_nv) as Hls0; rewrite Hgi in Hls0.
  assert (Hnth : forall ds ofs j i, (forall x, In x ds -> init_data_size x = 1) -> Genv.load_store_init_data (globalenv lp) m_init b_tcrs ofs ds -> nth_error ds j = Some (Init_int8 i) -> Mem.load Mint8signed m_init b_tcrs (ofs + Z.of_nat j) = Some (Vint (Int.sign_ext 8 i))).
  { clear - lp m_init b_tcrs; induction ds as [| d r IH]; intros ofs j i Hs1 Hl Hn; [destruct j; discriminate |].
    pose proof (Hs1 d (or_introl eq_refl)) as Hd1; destruct d; cbn [init_data_size Genv.load_store_init_data] in Hd1, Hl; change Archi.ptr64 with false in Hd1; try lia.
    - destruct Hl as [H0 Hr]; destruct j as [| j']; cbn [nth_error] in Hn;
      [inv Hn; rewrite Z.add_0_r; destruct (Mem.load_loadbytes _ _ _ _ _ H0) as (bs & Hlb & Hdc); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hln;
       destruct bs as [| [| by0 |] [|]]; cbn [length size_chunk Z.to_nat] in Hln; try lia; unfold decode_val in Hdc; cbn [proj_bytes] in Hdc; try discriminate;
       assert (Eint : Int.zero_ext 8 (Int.repr (decode_int [by0])) = Int.zero_ext 8 i) by congruence;
       pose proof (Mem.loadbytes_load Mint8signed _ _ _ _ Hlb (ex_intro _ ofs (eq_sym (Z.mul_1_r _)))) as Hls;
       unfold decode_val in Hls; cbn [proj_bytes] in Hls; rewrite <- (Int.sign_ext_zero_ext 8) in Hls by lia; rewrite Eint, Int.sign_ext_zero_ext in Hls by lia; exact Hls
      | pose proof (IH (ofs + 1) j' i (fun x Hx => Hs1 x (or_intror Hx)) Hr Hn) as Hr2; replace (ofs + Z.of_nat (S j')) with (ofs + 1 + Z.of_nat j') by lia; exact Hr2].
    - destruct j as [| j']; cbn [nth_error] in Hn; [discriminate |]; replace (Z.max z 0) with 1 in Hl by lia;
      pose proof (IH (ofs + 1) j' i (fun x Hx => Hs1 x (or_intror Hx)) (proj2 Hl) Hn) as Hr2; replace (ofs + Z.of_nat (S j')) with (ofs + 1 + Z.of_nat j') by lia; exact Hr2. }
  pose proof (proj1 (forallb_forall _ _) Hall38 (Z.to_nat k) ltac:(apply in_seq; lia)) as Hq.
  destruct (nth_error (gvar_init save_file.v_gLevelToCourseNumTable) (Z.to_nat k)) as [[i | | | | | | |]|] eqn:En; cbn beta in Hq; rewrite En in Hq; try discriminate Hq.
  pose proof (Hnth _ 0 (Z.to_nat k) i (fun x Hx => proj1 (Z.eqb_eq _ _) (proj1 (forallb_forall _ _) Hsz1 x Hx)) Hls0 En) as Hl0.
  rewrite Z.add_0_l, Z2Nat.id in Hl0 by lia; pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => eq_refl) Hl0) as Hlm; rewrite Hld in Hlm; inv Hlm.
  apply andb_prop in Hq as [Hq Heq]; apply andb_prop in Hq as [Hge Hle]; apply Z.leb_le in Hge; apply Z.leb_le in Hle; apply Bool.eqb_prop in Heq.
  clear - Hk Hge Hle Heq; eexists; split; [reflexivity | split; [lia | split; intro H; [assert (Hb : Z.eqb (Int.signed (Int.sign_ext 8 i)) 3 = true) by (apply Z.eqb_eq; exact H); rewrite Heq in Hb; apply Nat.eqb_eq in Hb; lia | assert (Hb : Nat.eqb (Z.to_nat k) 11 = true) by (apply Nat.eqb_eq; lia); rewrite <- Heq in Hb; apply Z.eqb_eq in Hb; exact Hb]]].
Qed.


(* 4. Direct `ClightBigstep`: `0x3C` (`OP_GET`), `0x2D` (`area_update_objects`), & 8 Callbacks *)

Local Lemma ls70d_eval_tshort_int : forall (ge : genv) e le m id v vr,
  eval_expr ge e le m (Evar id tshort) v -> sem_cast v tshort tint m = Some vr -> exists ir, vr = Vint ir.
Proof.
  intros ge e le m id v vr He Hc; inv He; inv H0; unfold tshort, noattr, Mem.loadv in *; cbn [typeof access_mode attr_volatile] in *; try discriminate.
  - inv H1; destruct (Mem.load_loadbytes _ _ _ _ _ H2) as (bs & _ & ->); unfold decode_val in Hc; destruct (proj_bytes bs); unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; try discriminate Hc; inv Hc; eexists; reflexivity.
  - inv H1; unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; inv Hc; eexists; reflexivity.
Qed.

Theorem op_full70_level_cmd_get_or_set_var_get :
  forall lp b_curcmd b_reg m t m' vres b_cmd o_cmd op_b,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) level_script._sCurrentCmd = Some b_curcmd ->
    Genv.find_symbol (globalenv lp) level_script._sRegister = Some b_reg ->
    Mem.load Mptr m b_curcmd 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 2))) = Some (Vint op_b) ->
    Int.eq op_b Int.zero = false ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_get_or_set_var) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_reg /\ b <> b_curcmd) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
    exists m1 sz, (m1 = m \/ exists ir, Mem.store Mint32 m b_reg 0 (Vint ir) = Some m1) /\
      Mem.load Mptr m1 b_curcmd 0 = Some (Vptr b_cmd o_cmd) /\
      Mem.load Mint8unsigned m1 b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) /\
      Mem.store Mptr m1 b_curcmd 0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m'.
Proof.
  intros lp b_curcmd b_reg m t m' vres b_cmd o_cmd op_b H70 Hs_cc Hs_reg Hcc Hop_b Hnz Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); clear H70.
  assert (Hreg_cc : b_reg <> b_curcmd) by (eapply Genv.global_addresses_distinct; [| exact Hs_reg | exact Hs_cc]; c70_neq).
  assert (Ez : Int.zero_ext 8 op_b = op_b) by (clear - Hop_b; destruct (Mem.load_loadbytes _ _ _ _ _ Hop_b) as (bs & Hlb & Hdc); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hln; destruct bs as [| [| by0 |] [|]]; cbn [length size_chunk Z.to_nat] in Hln; try lia; unfold decode_val in Hdc; cbn [proj_bytes] in Hdc; try discriminate; assert (E : op_b = Int.zero_ext 8 (Int.repr (decode_int [by0]))) by congruence; rewrite E, Int.zero_ext_idem by lia; reflexivity).
  unfold level_script.f_level_cmd_get_or_set_var in Hfc; c70_inv_fn Hfc.
  assert (Hsw_n : forall le0 m0 s_sw t0 le1 m1 o1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Ssequence (Sset level_script._t'6 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr)))) (Ssequence (Sset level_script._t'7 (Ederef (Ecast (Ebinop Oadd (Ebinop Oor (Ebinop Oand (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint) tint) (Ebinop Oshl (Ebinop Oand (Econst_int (Int.repr 3) tint) (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tint) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) tint) (Ecast (Etempvar level_script._t'6 (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (tptr tuchar)) (tptr tuchar)) tuchar)) (Sswitch (Etempvar level_script._t'7 tuchar) s_sw))) t0 le1 m1 o1 ->
    (forall le_sw n t2 le2 m2 o2, exec_stmt function_entry2 (globalenv lp) empty_env le_sw m0 (seq_of_labeled_statement (select_switch n s_sw)) t2 le2 m2 o2 -> t2 = E0 /\ (o2 = Out_normal \/ o2 = Out_break) /\ (m2 = m0 \/ exists ir, Mem.store Mint32 m0 b_reg 0 (Vint ir) = Some m2)) ->
    Mem.load Mptr m0 b_curcmd 0 = Some (Vptr b_cmd o_cmd) -> t0 = E0 /\ o1 = Out_normal /\ (m1 = m0 \/ exists ir, Mem.store Mint32 m0 b_reg 0 (Vint ir) = Some m1)).
  { intros le0 m0 s_sw t0 le1 m1a o1 Hx Hcases Hcc0; eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx as (? & ? & ? & ? & Hs6 & Hx & ->); apply ls_exec_Sset_inv in Hs6 as (? & Hev6 & -> & -> & -> & _); eapply ls_eval_global_load in Hev6; [| exact Hs_cc | reflexivity]; rewrite Hcc0 in Hev6; inv Hev6; eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx as (? & ? & ? & ? & Hs7 & Hsw & ->); apply ls_exec_Sset_inv in Hs7 as (v7 & Hev7 & -> & -> & -> & _); eapply ls70c_eval_cmd_get_deref in Hev7; [| rewrite PTree.gss; reflexivity | right; left; reflexivity | reflexivity]; destruct Hev7 as (? & ? & Ep & Hld3); injection Ep as <- <-; inv Hsw; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end; match goal with Hs : Cop.sem_switch_arg ?vv _ = Some _ |- _ => destruct vv as [| i7 | | | |]; unfold Cop.sem_switch_arg in Hs; cbn in Hs; try discriminate Hs; inv Hs end; destruct (Hcases _ _ _ _ _ _ ltac:(eassumption)) as (-> & [-> | ->] & Hm1a); rewrite ?E0_left, ?E0_right; (split; [reflexivity | split; [reflexivity | exact Hm1a]]). }
  assert (Hget_cases : forall le0 n t2 le2 m2 o2, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (seq_of_labeled_statement (select_switch n (LScons (Some 0) (Ssequence (Ssequence (Sset level_script._t'12 (Evar level_script._gCurrSaveFileNum tshort)) (Sassign (Evar level_script._sRegister tint) (Etempvar level_script._t'12 tshort))) Sbreak) (LScons (Some 1) (Ssequence (Ssequence (Sset level_script._t'11 (Evar level_script._gCurrCourseNum tshort)) (Sassign (Evar level_script._sRegister tint) (Etempvar level_script._t'11 tshort))) Sbreak) (LScons (Some 2) (Ssequence (Ssequence (Sset level_script._t'10 (Evar level_script._gCurrActNum tshort)) (Sassign (Evar level_script._sRegister tint) (Etempvar level_script._t'10 tshort))) Sbreak) (LScons (Some 3) (Ssequence (Ssequence (Sset level_script._t'9 (Evar level_script._gCurrLevelNum tshort)) (Sassign (Evar level_script._sRegister tint) (Etempvar level_script._t'9 tshort))) Sbreak) (LScons (Some 4) (Ssequence (Ssequence (Sset level_script._t'8 (Evar level_script._gCurrAreaIndex tshort)) (Sassign (Evar level_script._sRegister tint) (Etempvar level_script._t'8 tshort))) Sbreak) LSnil))))))) t2 le2 m2 o2 -> t2 = E0 /\ (o2 = Out_normal \/ o2 = Out_break) /\ (m2 = m \/ exists ir, Mem.store Mint32 m b_reg 0 (Vint ir) = Some m2)).
  { Local Ltac c70_get_arm Hx Hs_reg := cbn [seq_of_labeled_statement] in Hx; inv Hx;
      [exfalso; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sassign _ _)) Sbreak) _ _ _ _ |- _ => inv Ha; [lazymatch goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv Hb; [lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hc; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end
      | lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sassign _ _)) Sbreak) _ _ _ _ |- _ => inv Ha; [lazymatch goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv Hb; [lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hc; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end]; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv Hb; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end]; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc end; lazymatch goal with Hd : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply ls_exec_global_assign in Hd; [| exact Hs_reg | reflexivity]; destruct Hd as (v0 & v_r & Hev_r & Hcr & Hst & -> & -> & _); apply ls_eval_temp_eq in Hev_r; rewrite PTree.gss in Hev_r; inv Hev_r; (lazymatch goal with He0 : eval_expr _ _ _ _ (Evar _ tshort) _ |- _ => destruct (ls70d_eval_tshort_int _ _ _ _ _ _ _ He0 Hcr) as [? ->] end); rewrite ?E0_left, ?E0_right; split; [reflexivity | split; [right; reflexivity | right; eexists; exact Hst]] end end end].
    intros le0 n t2 le2a m2 o2 Hx; unfold select_switch in Hx; cbn [select_switch_default select_switch_case] in Hx; destruct (zeq 0 n); [c70_get_arm Hx Hs_reg |]; destruct (zeq 1 n); [c70_get_arm Hx Hs_reg |]; destruct (zeq 2 n); [c70_get_arm Hx Hs_reg |]; destruct (zeq 3 n); [c70_get_arm Hx Hs_reg |]; destruct (zeq 4 n); [c70_get_arm Hx Hs_reg |]; cbn [seq_of_labeled_statement] in Hx; inv Hx; repeat split; auto. }
  Local Ltac c70_get_prefix H1 Hs_cc Hcc Hop_b Hnz Ez Hsw_n Hget_cases :=
    eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H1 as (? & ? & ? & ? & Hs4 & H1 & ->); apply ls_exec_Sset_inv in Hs4 as (? & He4 & -> & -> & -> & _); eapply ls_eval_global_load in He4; [| exact Hs_cc | reflexivity]; rewrite Hcc in He4; inv He4;
    eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H1 as (? & ? & ? & ? & Hs5 & Hif & ->); apply ls_exec_Sset_inv in Hs5 as (? & He5 & -> & -> & -> & _);
    eapply ls70c_eval_cmd_get_deref in He5; [| rewrite PTree.gss; reflexivity | left; reflexivity | reflexivity]; destruct He5 as (? & ? & Ep & Hl2); injection Ep as <- <-; rewrite Hop_b in Hl2; inv Hl2;
    inv Hif; match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
    lazymatch goal with Ho : sem_binary_operation _ Oeq _ _ _ _ _ = Some _, Hb : bool_val _ _ _ = Some ?b0 |- _ =>
      unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith, sem_cast, classify_cast in Ho; cbn [typeof] in Ho; change Archi.ptr64 with false in Ho; cbn in Ho; change (Int.repr 0) with Int.zero in Ho; rewrite ?Ez, Hnz in Ho; inv Ho;
      unfold bool_val, classify_bool, Val.of_bool, Vfalse in Hb; cbn in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [| exfalso; lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      c70_get_prefix H1 Hs_cc Hcc Hop_b Hnz Ez Hsw_n Hget_cases; edestruct Hsw_n as (_ & Hn & _); [eassumption | intros; exact (Hget_cases _ _ _ _ _ _ ltac:(eassumption)) | exact Hcc | subst; contradiction] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ ?m1b Out_normal,
                      Hnx : exec_stmt _ _ _ _ ?m1b (Ssequence (Sset level_script._t'1 _) _) _ _ _ _ |- _ =>
    c70_get_prefix H1 Hs_cc Hcc Hop_b Hnz Ez Hsw_n Hget_cases; edestruct Hsw_n as (Ht0 & _ & Hm1); [eassumption | intros; exact (Hget_cases _ _ _ _ _ _ ltac:(eassumption)) | exact Hcc |]; rewrite Ht0;
    eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact Hs_cc | c70_neq | c70_neq]; destruct Hnx as (-> & _ & bc2 & oc2 & sz & Lcc1 & Lsz1 & Hst2);
    assert (Hcc1 : Mem.load Mptr m1b b_curcmd 0 = Some (Vptr b_cmd o_cmd)) by (destruct Hm1 as [-> | [vr Hsr]]; [exact Hcc | rewrite (Mem.load_store_other _ _ _ _ _ _ Hsr _ _ _ (or_introl (not_eq_sym Hreg_cc))); exact Hcc]);
    rewrite Hcc1 in Lcc1; inv Lcc1; rewrite ?E0_left, ?E0_right;
    assert (Hu1 : Mem.unchanged_on (fun b _ => b <> b_reg /\ b <> b_curcmd) m m1b /\ Mem.nextblock m1b = Mem.nextblock m)
      by (destruct Hm1 as [-> | [vr Hsr]]; [split; [apply Mem.unchanged_on_refl | reflexivity] | split; [eapply Mem.store_unchanged_on; [exact Hsr | intros ? _ [Hne _]; exact (Hne eq_refl)] | exact (Mem.nextblock_store _ _ _ _ _ _ Hsr)]]);
    split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact (proj1 Hu1) | eapply Mem.store_unchanged_on; [exact Hst2 | intros ? _ [_ Hne]; exact (Hne eq_refl)]] | split; [rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst2); exact (proj2 Hu1) | exists m1b, sz; repeat split; assumption]]] end.
Qed.

Theorem op_full70_area_update_objects_dispatch :
  forall lp b_auc m t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) area._gAreaUpdateCounter = Some b_auc ->
    eval_funcall function_entry2 (globalenv lp) m (Internal area.f_area_update_objects) nil t m' vres ->
    exists m1 cnt v_u,
      Mem.load Mint16unsigned m b_auc 0 = Some (Vint cnt) /\
      Mem.store Mint16unsigned m b_auc 0 (Vint (Int.zero_ext 16 (Int.add cnt Int.one))) = Some m1 /\
      eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' v_u.
Proof.
  intros lp b_auc m t m' vres H70 Hauc Hfc; destruct (lu70_resolves_update_objects lp H70) as (b_uo & Hsuo & Hfuo); clear H70.
  unfold area.f_area_update_objects in Hfc; c70_inv_fn Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end]];
    destruct H as (? & ? & ? & m1 & Hinc & Hcall & ->); inv Hinc; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply ls_exec_Sset_inv in Hs as (vc & Hevc & -> & -> & -> & _); eapply ls_eval_global_load in Hevc; [| exact Hauc | reflexivity] end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply ls_exec_global_assign in Ha; [| exact Hauc | reflexivity]; destruct Ha as (v0 & v1 & Hev0 & Hc0 & Hst & -> & -> & _) end;
    lazymatch goal with Hev0 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hev0; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    lazymatch goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hi; subst end;
    lazymatch goal with Hld : Mem.load Mint16unsigned _ b_auc 0 = Some ?vc0, Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _, Hca : sem_cast _ _ _ _ = Some _ |- _ =>
      destruct vc0 as [| cnt | | | |]; unfold sem_binary_operation, sem_add, classify_add, sem_binarith, sem_cast, classify_cast in Hbo, Hca; cbn [typeof] in Hbo, Hca; change Archi.ptr64 with false in Hbo, Hca; cbn in Hbo, Hca; try discriminate; inv Hbo; inv Hca;
    inv Hcall; lazymatch goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end;
    lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hsuo | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfuo in Hff; inv Hff end;
    lazymatch goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal; lazymatch goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hi; subst end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; inv Hc end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end end;
    rewrite ?E0_left, ?E0_right;
    lazymatch goal with Hfc_u : eval_funcall _ _ m1 _ _ _ _ ?vu, Hst : Mem.store Mint16unsigned _ _ _ _ = Some m1 |- _ =>
      exists m1, cnt, vu; repeat split; try assumption;
      assert (Ez16 : Int.zero_ext 16 cnt = cnt) by (clear - Hld; destruct (Mem.load_loadbytes _ _ _ _ _ Hld) as (bs & Hlb & Hdc); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hln; destruct bs as [| [| b0 |] [| [| b1 |] [|]]]; cbn [length size_chunk Z.to_nat] in Hln; try lia; unfold decode_val in Hdc; cbn [proj_bytes] in Hdc; try discriminate; assert (E : cnt = Int.zero_ext 16 (Int.repr (decode_int [b0; b1]))) by congruence; rewrite E, Int.zero_ext_idem by lia; reflexivity);
      change (Int.repr 1) with Int.one in Hst; rewrite ?Ez16 in Hst; exact Hst end end end.
Qed.

Definition ls70c_init_from_save_callees : list ident :=
  [ mario._init_mario_from_save_file; level_update._disable_warp_checkpoint; save_file._save_file_move_cap_to_default_location;
    level_update._select_mario_cam_mode; level_update._set_yoshi_as_not_dead; save_file._save_file_exists;
    save_file._save_file_get_course_star_count; save_file._save_file_get_flags; save_file._save_file_get_star_flags;
    save_file._save_file_get_total_star_count; save_file._save_file_clear_flags; save_file._save_file_set_flags ].

Definition ls70c_pure_cb_closure : list ident :=
  [ level_update._lvl_play_the_end_screen_sound; level_update._play_sound;
    file_select._lvl_init_menu_values_and_cursor_pos; save_file._save_file_get_sound_mode;
    star_select._lvl_init_act_selector_values_and_stars; save_file._save_file_get_course_star_count; save_file._save_file_get_star_flags;
    level_update._disable_warp_checkpoint; level_update._nop_change_course ].

Theorem ls70c_callbacks_nw_audits :
  check_closed_set_nw ls70c_init_from_save_callees ls70_14_ids = true /\
  check_closed_set_nw ls70c_pure_cb_closure ls70_14_ids = true /\
  forallb (fun id => match (ids_to_ptree ls70c_init_from_save_callees) ! id with Some tt => true | None => false end) ls70c_init_from_save_callees = true /\
  forallb (fun id => match (ids_to_ptree ls70c_pure_cb_closure) ! id with Some tt => true | None => false end) ls70c_pure_cb_closure = true /\
  check_closed_set_nw (level_update._lvl_init_from_save_file :: ls70c_init_from_save_callees) (ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera]) = true /\
  check_closed_set_nw (level_update._lvl_set_current_level :: ls70c_pure_cb_closure) (ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera]) = true.
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

Theorem op_full70_3_pure_callbacks_unch_ls14 :
  forall lp b_save bm b_pool fid bf fd id0 b0 m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In fid [level_update._lvl_play_the_end_screen_sound; file_select._lvl_init_menu_values_and_cursor_pos; star_select._lvl_init_act_selector_values_and_stars] ->
    In id0 ls70_14_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.find_symbol (globalenv lp) fid = Some bf -> Genv.find_funct_ptr (globalenv lp) bf = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool fid bf fd id0 b0 m vargs t m' vres H70 Habi Hfid Hi14 Hs0 Hsf Hff Hfc Hvb Hm Hfa.
  destruct ls70c_callbacks_nw_audits as (_ & Hcl & _ & Hpt & _ & _).
  assert (Hin : In fid ls70c_pure_cb_closure) by (unfold ls70c_pure_cb_closure; cbn [In] in Hfid |- *; tauto).
  pose proof (proj1 (forallb_forall _ _) Hpt fid Hin) as Hq; cbn beta in Hq; destruct ((ids_to_ptree ls70c_pure_cb_closure) ! fid) as [[]|] eqn:Ef; [| discriminate Hq].
  exact (op_full70_closed_set_unch_ls14 lp b_save bm b_pool ls70c_pure_cb_closure ls70_14_ids id0 b0 H70 Habi Hcl Hi14 Hi14 Hs0 fid bf fd m vargs t m' vres Hsf Ef Hff Hfc Hvb Hm Hfa).
Qed.

Theorem op_full70_lvl_init_from_save_file_step :
  forall lp b_save bm b_pool b_crs b_lvl arg0 lvl_i m t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b_lvl ->
    Mem.valid_block m b_crs -> spec_mem_no_blk b_crs m -> Mem.valid_block m b_lvl -> spec_mem_no_blk b_lvl m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_lvl_init_from_save_file) [Vint arg0; Vint lvl_i] t m' vres ->
    Mem.load Mint16signed m' b_crs 0 = Some (Vint Int.zero) /\
    Mem.load Mint16signed m' b_lvl 0 = Some (Vint (Int.sign_ext 16 lvl_i)) /\ vres = Vint lvl_i /\
    (forall id0 b0, In id0 (ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera]) ->
       Genv.find_symbol (globalenv lp) id0 = Some b0 -> Mem.valid_block m b0 -> spec_mem_no_blk b0 m ->
       Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m').
Proof.
  intros lp b_save bm b_pool b_crs b_lvl arg0 lvl_i m t m' vres H70 Habi Scrs Slvl Hvc Hnc Hvl Hnl Hfc.
  destruct ls70c_callbacks_nw_audits as (Hcl_if & _ & Hpt_if & _ & Hcl_self & _).
  assert (Hunch_other : forall id0 b0, In id0 (ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera]) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 -> Mem.valid_block m b0 -> spec_mem_no_blk b0 m ->
    Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  { intros id0 b0 Hin Hs0 Hv0 Hm0.
    assert (Hi14 : In id0 ls70_14_ids) by (unfold ls70_14_ids, ls70_bounds5_ids in *; apply in_app_or in Hin as [H1 | H2]; apply in_or_app; [left; exact H1 | right; cbn [In] in H2 |- *; tauto]).
    destruct (ls70_resolves_lvl_init_from_save_file lp H70) as (bf & Hsf & Hff); rewrite Genv.find_funct_find_funct_ptr in Hff.
    assert (Esf : (ids_to_ptree (level_update._lvl_init_from_save_file :: ls70c_init_from_save_callees)) ! level_update._lvl_init_from_save_file = Some tt) by (vm_cast_no_check (eq_refl (Some tt))).
    destruct (op_full70_closed_set_unch_ls14 lp b_save bm b_pool _ _ id0 b0 H70 Habi Hcl_self Hi14 Hin Hs0 _ bf _ m _ t m' vres Hsf Esf Hff Hfc Hv0 Hm0 ltac:(repeat constructor)) as (A & B & _ & D); exact (conj A (conj B D)). }
  unfold level_update.f_lvl_init_from_save_file in Hfc; c70_inv_fn Hfc.
  Local Ltac c70_sq H :=
    let Hhd := fresh "Hs" in let le_n := fresh "len" in let Ele := fresh "Ele" in
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hst0; inv Hst0; reflexivity];
    destruct H as (? & ? & le_n & ? & Hhd & H & ->);
    lazymatch type of Hhd with exec_stmt _ _ _ ?le_o _ _ _ _ _ _ =>
      assert (Ele : le_n = le_o) by (inv Hhd; cbn [set_opttemp]; reflexivity); subst le_n end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    c70_sq H; c70_sq H;
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hst0; inv Hst0; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end | match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end]];
    destruct H as (? & ? & ? & ? & Hsfe & H & ->); c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H; c70_sq H end.
  inv Hsfe; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ => inv Hx; [match goal with Hy : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hy; contradiction end | match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; contradiction end] end].
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _,
                      Ha_n : exec_stmt _ _ _ _ _ (Sassign (Evar level_update._gNeverEnteredCastle _) _) _ _ _ _ |- _ =>
    inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; contradiction end];
    lazymatch goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply ls_exec_Sset_inv in Hy as (? & _ & -> & -> & -> & _) end;
    lazymatch goal with Hy : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
      inv Hy; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar level_update._save_file_exists _) _ |- _ => inv Hef; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn in Ham; discriminate Ham end) end end;
      lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr in Hff end;
      lazymatch goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some ?v1, Hc : sem_cast ?v1 _ _ _ = Some ?v2 |- _ => assert (Hv2 : forall bx, val_no_blk bx v2) by (clear - Ho Hc; intro bx; destruct v1; unfold sem_binary_operation, sem_sub, classify_sub, sem_binarith, sem_cast, classify_cast in *; cbn in *; repeat match goal with Hq : match ?z with _ => _ end = Some _ |- _ => destruct z; cbn in Hq end; try discriminate; inv Hc; exact I) end end; lazymatch goal with Hl2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl2 end end end;
    inv Ha_n end.
  lazymatch goal with Hlvl : exec_stmt _ _ _ _ _ (Sassign (Evar level_update._gCurrLevelNum tshort) _) _ _ ?m_l _,
                      Hcrs : exec_stmt _ _ _ _ ?m_l (Sassign (Evar level_update._gCurrCourseNum tshort) _) _ _ ?m_c _,
                      Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    eapply ls_exec_global_assign in Hlvl; [| exact Slvl | reflexivity]; destruct Hlvl as (? & ? & He_l & Hc_l & Hst_l & _ & _ & _);
    eapply ls_exec_global_assign in Hcrs; [| exact Scrs | reflexivity]; destruct Hcrs as (? & ? & He_c & Hc_c & Hst_c & _ & _ & _);
    inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar level_update._levelNum tint) _ |- _ => apply ls_eval_temp_eq in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by c70_neq); rewrite PTree.gss in He; inv He end;
    lazymatch goal with Ho : outcome_result_value _ _ _ _ |- _ => inv Ho; lazymatch goal with Hcr : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hcr; change Archi.ptr64 with false in Hcr; cbn in Hcr; inv Hcr end end;
    apply ls_eval_temp_eq in He_l; cbn [set_opttemp] in He_l; repeat (rewrite PTree.gso in He_l by c70_neq); rewrite PTree.gss in He_l; inv He_l;
    unfold sem_cast, classify_cast in Hc_l; change Archi.ptr64 with false in Hc_l; cbn in Hc_l; inv Hc_l;
    apply ls_eval_const_int_eq in He_c; subst; unfold sem_cast, classify_cast in Hc_c; change Archi.ptr64 with false in Hc_c; cbn in Hc_c;
    replace (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Hc_c by (vm_compute; reflexivity); inv Hc_c;
    assert (Hld_l0 : Mem.load Mint16signed m_l b_lvl 0 = Some (Vint (Int.sign_ext 16 lvl_i))) by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_l) as Hl0; cbn in Hl0; rewrite Int.sign_ext_idem in Hl0 by lia; exact Hl0);
    assert (Hld_c0 : Mem.load Mint16signed m_c b_crs 0 = Some (Vint Int.zero)) by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_c) as Hc0; cbn in Hc0; replace (Int.sign_ext 16 Int.zero) with Int.zero in Hc0 by (vm_compute; reflexivity); exact Hc0);
    assert (Hlc_ne : b_crs <> b_lvl) by (eapply Genv.global_addresses_distinct; [| exact Scrs | exact Slvl]; c70_neq);
    assert (Hld_l1 : Mem.load Mint16signed m_c b_lvl 0 = Some (Vint (Int.sign_ext 16 lvl_i))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_c _ _ _ (or_introl (not_eq_sym Hlc_ne))); exact Hld_l0);
    cut (forall id0 b0, (id0 = area._gCurrCourseNum /\ b0 = b_crs) \/ (id0 = area._gCurrLevelNum /\ b0 = b_lvl) -> Mem.unchanged_on (fun b _ => b = b0) m_c m');
    [ intros Hpres; split; [eapply Mem.load_unchanged_on; [exact (Hpres _ _ (or_introl (conj eq_refl eq_refl))) | intros; reflexivity | exact Hld_c0]
                           | split; [eapply Mem.load_unchanged_on; [exact (Hpres _ _ (or_intror (conj eq_refl eq_refl))) | intros; reflexivity | exact Hld_l1] | split; [reflexivity | exact Hunch_other]]] |] end.
  intros id0 b0 [[-> Eb0] | [-> Eb0]];
    [assert (Hi14 : In area._gCurrCourseNum ls70_14_ids) by (unfold ls70_14_ids, ls70_bounds5_ids; apply in_or_app; right; cbn; tauto); assert (Hsym0 : Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b0) by (rewrite Eb0; exact Scrs); assert (Hv0 : Mem.valid_block m b0) by (rewrite Eb0; exact Hvc); assert (Hm0 : spec_mem_no_blk b0 m) by (rewrite Eb0; exact Hnc); clear Eb0
    | assert (Hi14 : In area._gCurrLevelNum ls70_14_ids) by (unfold ls70_14_ids, ls70_bounds5_ids; apply in_or_app; right; cbn; tauto); assert (Hsym0 : Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b0) by (rewrite Eb0; exact Slvl); assert (Hv0 : Mem.valid_block m b0) by (rewrite Eb0; exact Hvl); assert (Hm0 : spec_mem_no_blk b0 m) by (rewrite Eb0; exact Hnl); clear Eb0];
  repeat (lazymatch goal with
    | Hc : exec_stmt _ _ _ _ _ (Scall _ (Evar _ _) _) _ _ _ _ |- _ =>
        inv Hc; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hef; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn in Ham; discriminate Ham end) end end;
        lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr in Hff end;
        lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end
    | Hva : Mem.valid_block ?ma b0, Has : assign_loc _ _ ?ma ?l0 _ _ _ ?mb, Hl : eval_lvalue _ _ _ _ (Evar level_update._gNeverEnteredCastle _) ?l0 _ _, He : eval_expr _ _ _ ?ma (Eunop Onotbool _ _) ?v0, Hca : sem_cast ?v0 _ _ ?ma = Some _ |- _ =>
        pose proof (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hva ltac:(first [assumption | apply (proj1 (spec_mem_no_blk_iff b0 ma)); assumption]) ltac:(eapply osr_sem_cast_no_blk; [| exact Hca]; clear - He; inv He; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end]; unfold sem_unary_operation, sem_notbool, bool_val, classify_bool in *; change Archi.ptr64 with false in *; cbn in *; repeat match goal with Hq : match ?z with _ => _ end = Some _ |- _ => destruct z; cbn in Hq | Hq : option_map _ ?z = Some _ |- _ => destruct z; cbn in Hq end; try discriminate; repeat (match goal with E : Some _ = Some _ |- _ => inv E end); unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; exact I) Has) as [? ?]; clear Has Hl He Hca
    | Hva : Mem.valid_block ?ma b0, Ha : exec_stmt _ _ _ _ ?ma (Sassign (Evar ?idw _) ?rhs) _ _ ?mb _ |- _ =>
        inv Ha; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar idw _) ?l0 _ _, Has : assign_loc _ _ ma ?l0 _ _ _ mb |- _ =>
          let Hnb := fresh "Hnb" in
          assert (Hnb : l0 <> b0) by (inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | eapply Genv.global_addresses_distinct; [| eassumption | exact Hsym0]; c70_neq]);
          pose proof (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hva ltac:(first [assumption | apply (proj1 (spec_mem_no_blk_iff b0 ma)); assumption]) ltac:(eapply osr_sem_cast_no_blk; [| eassumption]; lazymatch goal with He : eval_expr _ _ _ _ rhs _ |- _ => clear - He; repeat match goal with Hx : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hx; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] | Hx : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hx; subst end; unfold sem_cast, classify_cast in *; change Archi.ptr64 with false in *; cbn in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end; exact I end) Has) as [? ?];
          pose proof (ls70c_assign_loc_unch _ _ _ _ _ _ _ _ _ Hnb Has); clear Ha Hl Has Hnb end
    | Hva : Mem.valid_block ?ma b0, Ha : exec_stmt _ _ _ _ ?ma (Sassign (Efield (Evar level_update._sWarpDest _) _ _) _) _ _ ?mb _ |- _ =>
        inv Ha; lazymatch goal with Has : assign_loc _ _ ma _ _ _ _ mb |- _ =>
          pose proof (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hva ltac:(first [assumption | apply (proj1 (spec_mem_no_blk_iff b0 ma)); assumption]) ltac:(eapply osr_sem_cast_no_blk; [| eassumption]; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in He; subst; exact I end) Has) as [? ?]; clear Ha Has end
    | Hva : Mem.valid_block ?ma b0, Hst : Mem.store Mint16signed ?ma _ 0 (Vint ?v0) = Some ?mb |- _ =>
        pose proof (Mem.store_valid_block_1 _ _ _ _ _ _ Hst b0 Hva); pose proof (osr_mem_store_no_blk b0 Mint16signed ma _ _ (Vint v0) mb ltac:(first [assumption | apply (proj1 (spec_mem_no_blk_iff b0 ma)); assumption]) I Hst); clear Hst
    | Hva : Mem.valid_block ?ma b0, Hfc0 : eval_funcall _ _ ?ma ?fd ?va _ ?mb _ |- _ =>
        lazymatch goal with Hs_f : Genv.find_symbol _ ?fid = Some ?bf0, Hf_f : Genv.find_funct_ptr _ ?bf0 = Some fd |- _ =>
          pose proof (proj1 (forallb_forall _ _) Hpt_if fid ltac:(unfold ls70c_init_from_save_callees; cbn [In]; repeat (first [left; reflexivity | right]))) as Hq0; cbn beta in Hq0;
          destruct ((ids_to_ptree ls70c_init_from_save_callees) ! fid) as [[]|] eqn:Ef0; [| discriminate Hq0];
          assert (Hm_no : spec_mem_no_blk b0 ma) by (first [assumption | apply (proj2 (spec_mem_no_blk_iff b0 ma)); assumption]);
          assert (Hv_no : Forall (spec_val_no_blk b0) va) by (lazymatch va with nil => constructor | _ :: nil => constructor; [apply spec_val_no_blk_iff; exact (Hv2 b0) | constructor] end);
          destruct (op_full70_closed_set_unch_ls14 lp b_save bm b_pool ls70c_init_from_save_callees ls70_14_ids _ b0 H70 Habi Hcl_if Hi14 Hi14 Hsym0 fid bf0 fd ma va _ mb _ Hs_f Ef0 Hf_f Hfc0 Hva Hm_no Hv_no) as (? & ? & _ & ?);
          clear Hm_no Hv_no Hfc0 Hq0 Ef0 end end);
  repeat (lazymatch goal with
    | H : Mem.unchanged_on _ ?ma ?mb |- Mem.unchanged_on _ ?ma ?mb => exact H
    | H : Mem.unchanged_on _ ?ma ?mc |- Mem.unchanged_on _ ?ma ?mb => apply (Mem.unchanged_on_trans _ _ _ _ H) end).
Qed.

Local Lemma ls70d_ts_defmaps :
  (prog_defmap title_screen.prog) ! title_screen._intro_play_its_a_me_mario = Some (Gfun (Internal title_screen.f_intro_play_its_a_me_mario)) /\
  (prog_defmap title_screen.prog) ! title_screen._intro_regular = Some (Gfun (Internal title_screen.f_intro_regular)) /\
  (prog_defmap title_screen.prog) ! title_screen._intro_game_over = Some (Gfun (Internal title_screen.f_intro_game_over)) /\
  (prog_defmap title_screen.prog) ! title_screen._intro_level_select = Some (Gfun (Internal title_screen.f_intro_level_select)).
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.
Local Lemma ls70d_LO_ts : forall lp, jrb_linked_full_70 lp -> linkorder title_screen.prog lp.
Proof. intros lp H70; apply (jrb_full_70_LO_tu title_screen.prog lp H70); unfold jrb_full_70_tus, jrb_full_tus; apply in_or_app; left; apply in_or_app; right; unfold jrb_full_ng37; apply in_map_iff; exists ("title_screen"%string, title_screen.prog); split; [reflexivity | apply (nth_error_In jrb_full_ng37_named 30%nat); reflexivity]. Qed.

Local Lemma ls70d_sub1_ofs : forall lvl_i, 1 <= Int.signed lvl_i <= 38 ->
  Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.sub lvl_i (Int.repr 1))))) = Int.signed lvl_i - 1.
Proof.
  intros lvl_i Hrng; rewrite Ptrofs.add_zero_l, Ptrofs.mul_commut, Ptrofs.mul_one; unfold Ptrofs.of_ints.
  rewrite Int.sub_signed, (Int.signed_repr 1) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); reflexivity.
Qed.

Local Lemma ls70d_set_lvl_prefix : forall lp m lvl_i t le_b le2 m' out s_tl b_tcrs b_crs b_lvl m_init,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
  Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
  Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs -> Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b_lvl ->
  Mem.unchanged_on (fun b _ => b = b_tcrs) m_init m -> 1 <= Int.signed lvl_i <= 38 ->
  exec_stmt function_entry2 (globalenv lp) empty_env (PTree.set level_update._levelNum (Vint lvl_i) le_b) m
    (Ssequence (Sset level_update._warpCheckpointActive (Evar level_update._sWarpCheckpointActive tschar))
    (Ssequence (Sassign (Evar level_update._sWarpCheckpointActive tschar) (Econst_int (Int.repr 0) tint))
    (Ssequence (Sassign (Evar level_update._gCurrLevelNum tshort) (Etempvar level_update._levelNum tint))
    (Ssequence (Ssequence (Sset level_update._t'23 (Ederef (Ebinop Oadd (Evar level_update._gLevelToCourseNumTable (tarray tschar 0)) (Ebinop Osub (Etempvar level_update._levelNum tint) (Econst_int (Int.repr 1) tint) tint) (tptr tschar)) tschar)) (Sassign (Evar level_update._gCurrCourseNum tshort) (Etempvar level_update._t'23 tschar))) s_tl)))) t le2 m' out ->
  exists m1 m2 crs, Mem.store Mint16signed m1 b_lvl 0 (Vint (Int.sign_ext 16 lvl_i)) = Some m2 /\ Mem.load Mint8signed m2 b_tcrs (Int.signed lvl_i - 1) = Some (Vint crs) /\ 0 <= Int.signed crs <= 25 /\ (Int.signed crs = 3 <-> Int.signed lvl_i = 12).
Proof.
  intros lp m lvl_i t le_b le2 m' out s_tl b_tcrs b_crs b_lvl m_init H70 Hinit Stcrs Scrs Slvl Hunch Hrng H.
  eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hst0; inv Hst0; reflexivity]; destruct H as (? & ? & ? & ? & Hs1 & H & ->); apply ls_exec_Sset_inv in Hs1 as (? & _ & -> & -> & -> & _);
  eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hst0; inv Hst0; reflexivity]; destruct H as (? & ? & ? & m1 & Ha1 & H & ->); inv Ha1;
  eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hst0; inv Hst0; reflexivity]; destruct H as (? & ? & ? & m2 & Ha2 & H & ->);
  eapply ls_exec_global_assign in Ha2; [| exact Slvl | reflexivity]; destruct Ha2 as (? & ? & Hel & Hcl & Hstl & -> & -> & _);
  apply ls_eval_temp_eq in Hel; rewrite PTree.gso in Hel by c70_neq; rewrite PTree.gss in Hel; inv Hel; unfold sem_cast, classify_cast in Hcl; change Archi.ptr64 with false in Hcl; cbn in Hcl; inv Hcl;
  eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; [match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; reflexivity end | match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; contradiction end]];
  destruct H as (? & ? & ? & ? & Htbl & _ & _); inv Htbl; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; contradiction end];
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply ls_exec_Sset_inv in Hx as (vt & Hevt & -> & -> & -> & _); inv Hevt end;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn in Ham; try discriminate Ham; inv Ham end) end;
  lazymatch goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar level_update._gLevelToCourseNumTable _) _ |- _ => eapply ls_eval_global_array_eq in Hv; [| exact Stcrs]; subst end;
  lazymatch goal with Hs : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hs; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._levelNum _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gso in Ht by c70_neq; rewrite PTree.gss in Ht; inv Ht end;
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
  lazymatch goal with Hsub : sem_binary_operation _ Osub _ _ _ _ _ = Some _, Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_sub, classify_sub, sem_binarith, sem_cast, classify_cast in Hsub; cbn [typeof] in Hsub; change Archi.ptr64 with false in Hsub; cbn in Hsub; inv Hsub;
    unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int, Val.offset_ptr in Hadd; cbn [typeof sizeof] in Hadd; change Archi.ptr64 with false in Hadd; cbn in Hadd; injection Hadd as <- <- end;
  lazymatch goal with Hld : Mem.loadv Mint8signed m2 (Vptr b_tcrs ?o) = Some ?v |- _ =>
    unfold Mem.loadv in Hld; rewrite (ls70d_sub1_ofs lvl_i Hrng) in Hld;
    assert (Hu2 : Mem.unchanged_on (fun b _ => b = b_tcrs) m_init m2) by (eapply Mem.unchanged_on_trans; [exact Hunch | eapply Mem.unchanged_on_trans; [eapply ls70c_assign_loc_unch; [| eassumption]; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar level_update._sWarpCheckpointActive _) _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | eapply Genv.global_addresses_distinct; [| eassumption | exact Stcrs]; c70_neq] end | eapply Mem.store_unchanged_on; [exact Hstl | intros ? _; eapply Genv.global_addresses_distinct; [| exact Slvl | exact Stcrs]; c70_neq]]]);
    destruct (ls70_level_to_course_table_exact lp m_init m2 b_tcrs (Int.signed lvl_i - 1) v H70 Hinit Stcrs Hu2 ltac:(clear - Hrng; lia) Hld) as (crs & Ev & Hc1 & Hc2); subst v;
    exists m1, m2, crs; repeat split; try assumption; clear - Hc1 Hc2; [lia | lia | intro Hq; apply Hc2 in Hq; lia | intro Hq; apply Hc2; lia] end.
Qed.
Theorem op_full70_lvl_set_current_level_step : forall lp m arg0 lvl_i t m' vres b_tcrs b_crs b_lvl m_init,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
  Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
  Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs -> Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b_lvl ->
  Mem.unchanged_on (fun b _ => b = b_tcrs) m_init m -> 1 <= Int.signed lvl_i <= 38 ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_lvl_set_current_level) [Vint arg0; Vint lvl_i] t m' vres ->
  exists m1 m2 crs, Mem.store Mint16signed m1 b_lvl 0 (Vint (Int.sign_ext 16 lvl_i)) = Some m2 /\ Mem.load Mint8signed m2 b_tcrs (Int.signed lvl_i - 1) = Some (Vint crs) /\ 0 <= Int.signed crs <= 25 /\ (Int.signed crs = 3 <-> Int.signed lvl_i = 12).
Proof. intros lp m arg0 lvl_i t m' vres b_tcrs b_crs b_lvl m_init H70 Hinit Stcrs Scrs Slvl Hunch Hrng Hfc; unfold level_update.f_lvl_set_current_level in Hfc; c70_inv_fn Hfc; eapply ls70d_set_lvl_prefix; eassumption. Qed.
Theorem op_full70_lvl_update_file_select_dispatch :
  forall lp m a1 a2 t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal file_select.f_lvl_update_obj_and_load_file_selected) [a1; a2] t m' vres ->
    exists v_a, eval_funcall function_entry2 (globalenv lp) m (Internal area.f_area_update_objects) nil t m' v_a.
Proof.
  intros lp m a1 a2 t m' vres H70 Hfc; destruct (ls70_resolves_area_update_objects lp H70) as (b_a & Hsa & Hfa); clear H70.
    unfold file_select.f_lvl_update_obj_and_load_file_selected in Hfc; c70_inv_fn Hfc.
    lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
      eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct H as (? & ? & ? & ? & Hcall & Hrest & ->); inv Hcall;
      lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hsa | do 3 eexists; reflexivity]; subst end;
      lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfa in Hff; inv Hff end; lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end;
      eapply ls_exec_seq_norm in Hrest; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hrest as (? & ? & ? & ? & Hs1 & Hret & ->); apply ls_exec_Sset_inv in Hs1 as (? & _ & -> & -> & -> & _); inv Hret; rewrite ?E0_left, ?E0_right; eexists; eassumption end.
Qed.
Theorem op_full70_lvl_intro_update_dispatch :
  forall lp m a1 a2 t m' vres, jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal title_screen.f_lvl_intro_update) [Vint a1; a2] t m' vres ->
    (Int.unsigned a1 = 0 /\ exists v0, eval_funcall function_entry2 (globalenv lp) m (Internal title_screen.f_intro_play_its_a_me_mario) nil t m' v0) \/
    (Int.unsigned a1 = 1 /\ exists v0, eval_funcall function_entry2 (globalenv lp) m (Internal title_screen.f_intro_regular) nil t m' v0) \/
    (Int.unsigned a1 = 2 /\ exists v0, eval_funcall function_entry2 (globalenv lp) m (Internal title_screen.f_intro_game_over) nil t m' v0) \/
    (Int.unsigned a1 = 3 /\ exists v0, eval_funcall function_entry2 (globalenv lp) m (Internal title_screen.f_intro_level_select) nil t m' v0) \/
    (Int.unsigned a1 <> 0 /\ Int.unsigned a1 <> 1 /\ Int.unsigned a1 <> 2 /\ Int.unsigned a1 <> 3 /\ t = E0 /\ m' = m).
Proof.
  intros lp m a1 a2 t m' vres H70 Hfc; destruct ls70d_ts_defmaps as (Dt0 & Dt1 & Dt2 & Dt3); pose proof (ls70d_LO_ts lp H70) as LO_ts;
    destruct (linkorder_resolves_funct _ _ _ _ LO_ts Dt0) as (b0 & Hs0 & Hf0); destruct (linkorder_resolves_funct _ _ _ _ LO_ts Dt1) as (b1 & Hs1 & Hf1);
    destruct (linkorder_resolves_funct _ _ _ _ LO_ts Dt2) as (b2 & Hs2 & Hf2); destruct (linkorder_resolves_funct _ _ _ _ LO_ts Dt3) as (b3 & Hs3 & Hf3); clear LO_ts Dt0 Dt1 Dt2 Dt3 H70.
    unfold title_screen.f_lvl_intro_update in Hfc; c70_inv_fn Hfc.
  Local Ltac c70_ts_arm Hsw Hs Hf := cbn [seq_of_labeled_statement] in Hsw; inv Hsw;
    [exfalso; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) (Sset _ _)) Sbreak) _ _ _ _ |- _ => inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end
    | lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) (Sset _ _)) Sbreak) _ _ _ _ |- _ => inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end]; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end]; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc end; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hs | do 3 eexists; reflexivity]; subst end; lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hf in Hff; inv Hff end; lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end end end; rewrite ?E0_left, ?E0_right; eexists; eassumption end].
  Local Ltac c70_ts_contra Hs := cbn [seq_of_labeled_statement] in Hs; inv Hs; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) (Sset _ _)) Sbreak) _ _ _ _ |- _ => inv Ha; [lazymatch goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; cbn [outcome_switch] in *; lazymatch goal with Hne : Out_normal <> Out_normal |- _ => exact (Hne eq_refl) end end | lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv H; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end; rewrite ?E0_right; lazymatch goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end
           | exfalso; lazymatch goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; repeat (rewrite PTree.gso in Ht by c70_neq); rewrite PTree.gss in Ht; inv Ht end; lazymatch goal with Hsa : Cop.sem_switch_arg _ _ = Some _ |- _ => unfold Cop.sem_switch_arg in Hsa; cbn in Hsa; inv Hsa end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => unfold select_switch in Hs; cbn [select_switch_default select_switch_case] in Hs; destruct (zeq 0 (Int.unsigned a1)); [c70_ts_contra Hs |]; destruct (zeq 1 (Int.unsigned a1)); [c70_ts_contra Hs |]; destruct (zeq 2 (Int.unsigned a1)); [c70_ts_contra Hs |]; destruct (zeq 3 (Int.unsigned a1)); [c70_ts_contra Hs |]; cbn [seq_of_labeled_statement] in Hs; inv Hs; cbn [outcome_switch] in *; lazymatch goal with Hne : Out_normal <> Out_normal |- _ => exact (Hne eq_refl) end end] end;
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; repeat (rewrite PTree.gso in Ht by c70_neq); rewrite PTree.gss in Ht; inv Ht end;
  lazymatch goal with Hsa : Cop.sem_switch_arg _ _ = Some _ |- _ => unfold Cop.sem_switch_arg in Hsa; cbn in Hsa; inv Hsa end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => unfold select_switch in Hs; cbn [select_switch_default select_switch_case] in Hs; destruct (zeq 0 (Int.unsigned a1)) as [Ez0 | N0]; [left; split; [symmetry; exact Ez0 | c70_ts_arm Hs Hs0 Hf0] |]; destruct (zeq 1 (Int.unsigned a1)) as [Ez1 | N1]; [right; left; split; [symmetry; exact Ez1 | c70_ts_arm Hs Hs1 Hf1] |]; destruct (zeq 2 (Int.unsigned a1)) as [Ez2 | N2]; [right; right; left; split; [symmetry; exact Ez2 | c70_ts_arm Hs Hs2 Hf2] |]; destruct (zeq 3 (Int.unsigned a1)) as [Ez3 | N3]; [right; right; right; left; split; [symmetry; exact Ez3 | c70_ts_arm Hs Hs3 Hf3] |]; cbn [seq_of_labeled_statement] in Hs; inv Hs; right; right; right; right; repeat split; auto end.
Qed.
