(* OpTopScriptFull70G.v -- Shared stack/loop engine + 0x07 (return), 0x0E (skip_if), 0x0F (skip). (<= 250L) *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_script level_update area memory save_file surface_collision object_list_processor level_main_scripts jrb_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpROMLevelScripts OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70D OpTopScriptFull70E OpTopScriptFull70F.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

Ltac g70_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil ?ma ?mb |- _ => inversion Hav; subst mb; clear Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Ltac g70_neq := apply Pos.eqb_neq; vm_compute; reflexivity.
Ltac g70_mptr := unfold Mptr in *; change Archi.ptr64 with false in *.

(* Pure no-write check -> eval_script_op purity *)
Local Fixpoint stmt_no_mem_write (s : statement) : bool :=
  match s with Sset _ _ | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Ssequence a b | Sifthenelse _ a b => stmt_no_mem_write a && stmt_no_mem_write b | _ => false end.
Local Lemma exec_stmt_no_write_nosw : forall ge e le m s t le' m' ox,
  stmt_no_mem_write s = true -> exec_stmt function_entry2 ge e le m s t le' m' ox -> t = E0 /\ m' = m.
Proof.
  intros ge e le m s; revert le m; induction s; intros le m t le' m' ox Hw Hx; cbn in Hw; try discriminate; try solve [inv Hx; auto].
  - apply andb_prop in Hw as [A B]; inv Hx; [destruct (IHs1 _ _ _ _ _ _ A ltac:(eassumption)) as [-> ->]; destruct (IHs2 _ _ _ _ _ _ B ltac:(eassumption)) as [-> ->]; rewrite E0_left; auto | exact (IHs1 _ _ _ _ _ _ A ltac:(eassumption))].
  - apply andb_prop in Hw as [A B]; inv Hx; destruct b; [exact (IHs1 _ _ _ _ _ _ A ltac:(eassumption)) | exact (IHs2 _ _ _ _ _ _ B ltac:(eassumption))].
Qed.
Lemma ls70g_eval_script_op_pure : forall lp vop varg m t m' vres,
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_eval_script_op) [vop; varg] t m' vres -> t = E0 /\ m' = m.
Proof.
  intros lp vop varg m t m' vres Hfc; unfold level_script.f_eval_script_op in Hfc; g70_inv_fn Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Ssequence (Sswitch _ ?ls0) (Sreturn _))) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros; inv H0; reflexivity]; destruct H as (? & ? & ? & ? & Hs0 & H & ->); inv Hs0;
    inv H; match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end;
    match goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?n _)) _ _ _ _ |- _ =>
      assert (Hok : stmt_no_mem_write (seq_of_labeled_statement (select_switch n ls0)) = true) by (unfold select_switch; cbn [select_switch_default select_switch_case]; repeat (destruct (zeq _ _); [reflexivity |]); reflexivity);
      destruct (exec_stmt_no_write_nosw _ _ _ _ _ _ _ _ _ Hok Hs) as [-> ->] end end;
  try (match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end); rewrite ?E0_left, ?E0_right; auto.
Qed.

(* Exported stack, distinctness, priv-store & ROM helpers *)
Lemma ls70g_ptr_u32_ofs : forall (ce : composite_env) b k d (m : mem) op,
  ((op = Oadd /\ 0 <= k /\ 0 <= d /\ k + d <= 32) \/ (op = Osub /\ 0 <= d <= k /\ k <= 32)) ->
  sem_binary_operation ce op (Vptr b (Ptrofs.repr (4 * k))) (tptr tuint) (Vint (Int.repr d)) tint m =
  Some (Vptr b (Ptrofs.repr (4 * (if match op with Oadd => true | _ => false end then k + d else k - d)))).
Proof.
  intros ce b k d m op H; assert (H4 : forall z, match z with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * z) by (destruct z; reflexivity);
    destruct H as [[-> [Hk [Hd Hs]]] | [-> [Hd Hk]]];
    unfold sem_binary_operation, sem_add, sem_sub, classify_add, classify_sub, sem_add_ptr_int; cbn [sizeof]; change Archi.ptr64 with false; cbn;
    do 3 f_equal; unfold Ptrofs.add, Ptrofs.sub, Ptrofs.mul, Ptrofs.of_ints; rewrite !H4;
    rewrite ?(Int.signed_repr d) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
    rewrite ?(Ptrofs.unsigned_repr 4), ?(Ptrofs.unsigned_repr d), ?(Ptrofs.unsigned_repr (4 * k)), ?(Ptrofs.unsigned_repr (4 * d)) by (change Ptrofs.max_unsigned with 4294967295; lia);
    f_equal; lia.
Qed.
Lemma ls70g_sb_distinct : forall ge sb b1 b2, LS70ScriptBlocksMatch ge sb ->
  In (b1, b2) [(lsb_curcmd sb, lsb_stack sb); (lsb_curcmd sb, lsb_stack_top sb); (lsb_stack_top sb, lsb_stack sb);
    (lsb_status sb, lsb_stack sb); (lsb_reg sb, lsb_stack sb); (lsb_stack_base sb, lsb_stack sb); (lsb_delay1 sb, lsb_stack sb);
    (lsb_delay2 sb, lsb_stack sb); (lsb_scur_area sb, lsb_stack sb); (lsb_lvl_pool sb, lsb_stack sb);
    (lsb_status sb, lsb_stack_top sb); (lsb_reg sb, lsb_stack_top sb); (lsb_stack_base sb, lsb_stack_top sb); (lsb_delay1 sb, lsb_stack_top sb);
    (lsb_delay2 sb, lsb_stack_top sb); (lsb_scur_area sb, lsb_stack_top sb); (lsb_lvl_pool sb, lsb_stack_top sb);
    (lsb_status sb, lsb_curcmd sb); (lsb_reg sb, lsb_curcmd sb); (lsb_stack_base sb, lsb_curcmd sb); (lsb_delay1 sb, lsb_curcmd sb);
    (lsb_delay2 sb, lsb_curcmd sb); (lsb_scur_area sb, lsb_curcmd sb); (lsb_lvl_pool sb, lsb_curcmd sb)] -> b1 <> b2.
Proof.
  intros ge sb b1 b2 (Scc & Sss & Srg & Ssk & Sst & Ssb & Sd1 & Sd2 & Ssa & Slp & _) Hin; cbn [In] in Hin.
  repeat (destruct Hin as [E | Hin]; [inv E; eapply Genv.global_addresses_distinct; [| eassumption | eassumption]; g70_neq |]); contradiction.
Qed.
Lemma ls70g_valid_ptr_noblk : forall ge sb m_init m vp, LS70ScriptBlocksMatch ge sb -> ls70_valid_script_ptr ge m_init m vp ->
  (forall b ox, vp = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p) ->
  forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 vp.
Proof.
  intros ge sb m_init m vp Hsb [(id & gv & b & ox & _ & _ & Hi & Hs & _ & -> & _) | (b & ox & -> & _ & Hnp)] Hperm b0 Hb0;
    [cbn; exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct ge sb Hsb) b0 id gv b Hb0 Hi Hs)) | destruct (Hperm b ox eq_refl) as (k & p & Hp); exact (False_ind _ (Hnp k p Hp))].
Qed.
Lemma ls70g_priv_step : forall ge sb m_init m m' ch b_dst ofs v,
  LS70ScriptBlocksMatch ge sb -> In b_dst [lsb_curcmd sb; lsb_stack_top sb; lsb_stack sb] -> Mem.store ch m b_dst ofs v = Some m' ->
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m b0 /\ spec_mem_no_blk b0 m /\ spec_val_no_blk b0 v) ->
  Mem.valid_block m (lsb_stack sb) ->
  (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m) ->
  Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\ Mem.valid_block m' (lsb_stack sb) /\
  (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m') /\
  (forall vp, ls70_valid_script_ptr ge m_init m vp -> ls70_valid_script_ptr ge m_init m' vp).
Proof.
  intros ge sb m_init m m' ch b_dst ofs v Hsb Hin Hst Hp Hv Hrom.
  destruct (ls70e_store_rom_core ge sb m_init m m' ch b_dst ofs v Hsb ltac:(cbn [ls70_priv9_blocks In] in Hin |- *; tauto) Hst Hp Hv Hrom) as (_ & A & B & C & D & E & F).
  exact (conj B (conj A (conj C (conj D (conj E F))))).
Qed.
Lemma ls70g_rebuild_rom : forall ge sb m_init m m' addr0 addr fs sp ob,
  LS70RomStateInv ge sb m_init m addr0 -> ls70_valid_script_ptr ge m_init m' addr -> 0 <= sp <= 32 ->
  Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) ->
  Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match ge m_init m' (lsb_stack sb) fs sp ob ->
  (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 addr) ->
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') -> Mem.valid_block m' (lsb_stack sb) ->
  (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m') ->
  (forall bx ch ox v, In bx [lsb_status sb; lsb_reg sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb] -> Mem.load ch m bx ox = Some v -> Mem.load ch m' bx ox = Some v) ->
  LS70RomStateInv ge sb m_init m' addr.
Proof.
  intros ge sb m_init m m' addr0 addr fs sp ob (_ & [st Hst] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & _) Hvp Hrsp Htop Hbase Hfm Hnb Hpr Hvsk Hrom Hld.
  unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [exact Hvp | exists st; apply Hld; [cbn; tauto | exact Hst] | exists reg; apply Hld; [cbn; tauto | exact Hreg]
    | exists d1, d2; split; apply Hld; [cbn; tauto | exact Hd1 | cbn; tauto | exact Hd2]
    | exists sai; split; [apply Hld; [cbn; tauto | exact Hsai] | exact Rsai] | exists lpv; apply Hld; [cbn; tauto | exact Hlpv]
    | exists fs, sp, ob; exact (conj Hrsp (conj Htop (conj Hbase Hfm)))
    | intros b0 Hb0; destruct (Hpr b0 Hb0) as [A B]; exact (conj A (conj B (Hnb b0 (or_intror Hb0))))
    | exact Hvsk | exact (Hnb _ (or_introl eq_refl)) | exact Hrom].
Qed.
Lemma ls70g_next_ptr_valid : forall lp sb m_init m b_cmd o_cmd op sz,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  ls70_valid_script_ptr (globalenv lp) m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) ->
  ls70_valid_script_ptr (globalenv lp) m_init m (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) /\
  (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz))))).
Proof.
  intros lp sb m_init m b_cmd o_cmd op sz H70 Hinit Hsb Hvp Hop Hsz.
  destruct (ls70_rom_cmd_at_exact lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hop) as (id & gv & _ & c & _ & Hin & Hs & _ & _ & _ & _ & _ & Hszb & _ & Hld1 & _ & _ & Hnx & _).
  assert (Esz : sz = Int.repr (4 * Z.of_nat (dc_words c))) by congruence; subst sz; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  split; [exact Hnx | intros b0 Hb0; cbn; exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct _ _ Hsb) b0 id gv b_cmd Hb0 Hin Hs))].
Qed.
Lemma ls70g_store_priv_keep_6 : forall ge sb m m' ch b_dst ofs v,
  LS70ScriptBlocksMatch ge sb -> In b_dst [lsb_curcmd sb; lsb_stack_top sb; lsb_stack sb] -> Mem.store ch m b_dst ofs v = Some m' ->
  forall bx ch0 ox v0, In bx [lsb_status sb; lsb_reg sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb] ->
    Mem.load ch0 m bx ox = Some v0 -> Mem.load ch0 m' bx ox = Some v0.
Proof.
  intros ge sb m m' ch b_dst ofs v Hsb Hin Hst bx ch0 ox v0 Hbx Hl; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst _ _ _); [exact Hl | left; eapply ls70g_sb_distinct; [exact Hsb | cbn [In] in Hin, Hbx |- *; intuition subst; tauto]].
Qed.
Lemma ls70g_load_store_ne : forall ch m m' b_dst ofs v bx ch0 ox v0,
  Mem.store ch m b_dst ofs v = Some m' -> b_dst <> bx -> Mem.load ch0 m bx ox = Some v0 -> Mem.load ch0 m' bx ox = Some v0.
Proof. intros; rewrite (Mem.load_store_other _ _ _ _ _ _ H _ _ _ (or_introl (not_eq_sym H0))); assumption. Qed.
Lemma ls70g_priv9_val_stack : forall ge sb ofs, LS70ScriptBlocksMatch ge sb ->
  forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 (Vptr (lsb_stack sb) ofs).
Proof.
  intros ge sb ofs Hsb b0 Hb0; cbn [ls70_priv9_blocks In] in Hb0; cbn;
  destruct Hb0 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]];
  (symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]).
Qed.
Lemma ls70g_valid_ptr_lr : forall ge m_init m v, ls70_valid_script_ptr ge m_init m v -> Val.load_result Mptr v = v.
Proof. intros ge m_init m v [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; reflexivity. Qed.
Lemma ls70g_skip_loop : forall lp sb m_init m b_cmd o_cmd op t le le' m' ox t_a t_b t_c s_tail,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  t_a <> t_b -> t_a <> t_c ->
  (forall le0 m0 t0 le1 m1 o1 b0 o0, Mem.load Mptr m0 (lsb_curcmd sb) 0 = Some (Vptr b0 o0) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 s_tail t0 le1 m1 o1 ->
    t0 = E0 /\ m1 = m0 /\ (o1 = Out_normal \/ o1 = Out_break) /\ exists op0, Mem.load Mint8unsigned m0 b0 (Ptrofs.unsigned o0) = Some (Vint op0)) ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m
    (Sloop (Ssequence (Sset t_a (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
             (Ssequence (Sset t_b (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
               (Ssequence (Sset t_c (Efield (Ederef (Etempvar t_b (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._size tuchar))
                 (Sassign (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr)))
                   (Ecast (Ebinop Oadd (Ecast (Etempvar t_a (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar))
                     (Ebinop Oshl (Etempvar t_c tuchar) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) (tptr tuchar))
                     (tptr (Tstruct level_script._LevelCommand noattr))))))) s_tail) t le' m' ox ->
  ox = Out_normal /\ t = E0 /\ Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
  exists b1 o1 op1, Mem.load Mptr m' (lsb_curcmd sb) 0 = Some (Vptr b1 o1) /\ Mem.load Mint8unsigned m' b1 (Ptrofs.unsigned o1) = Some (Vint op1) /\
    LS70RomStateInv (globalenv lp) sb m_init m' (Vptr b1 o1).
Proof.
  intros lp sb m_init m b_cmd o_cmd op t le le' m' ox t_a t_b t_c s_tail H70 Hinit Hsb Hab Hac Htl Hinv Hcc Hop Hloop.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (proj1 Hsb) as Scc.
  remember (Sloop _ s_tail) as sl eqn:Esl; remember empty_env as ee eqn:Eee; revert b_cmd o_cmd op Hinv Hcc Hop Esl Eee.
  induction Hloop; intros bc oc op0 Hinv0 Hcc0 Hop0 Esl Eee; try discriminate Esl; inv Esl; try subst e.
  - exfalso; destruct (ls70c_exec_cmd_next_stmt _ _ _ _ _ _ _ _ _ _ _ _ Eco Hft Hfs Scc Hab Hac Hloop) as (_ & Ho & _); rewrite Ho in H; inv H.
  - destruct (ls70c_exec_cmd_next_stmt _ _ _ _ _ _ _ _ _ _ _ _ Eco Hft Hfs Scc Hab Hac Hloop1) as (-> & _ & bc1 & oc1 & sz & Lcc & Lsz & Hst); rewrite Hcc0 in Lcc; inv Lcc.
    destruct (ls70e_cmd_next_preserves_rom_inv lp sb m_init m m1 bc1 oc1 op0 sz H70 Hinit Hsb Hinv0 Hcc0 Hop0 Lsz Hst) as (Hinv1 & Hu1 & Enb1).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hcc1; cbn in Hcc1; destruct (Htl _ _ _ _ _ _ _ _ Hcc1 Hloop2) as (-> & -> & Ho & op1 & Hop1).
    destruct Ho as [Ho | Ho]; rewrite Ho in H0; inv H0.
    rewrite !E0_left; split; [reflexivity | split; [reflexivity | split; [exact Hu1 | split; [exact Enb1 | exists bc1, (Ptrofs.add oc1 (Ptrofs.repr (Int.unsigned sz))), op1; exact (conj Hcc1 (conj Hop1 Hinv1))]]]].
  - destruct (ls70c_exec_cmd_next_stmt _ _ _ _ _ _ _ _ _ _ _ _ Eco Hft Hfs Scc Hab Hac Hloop1) as (-> & _ & bc1 & oc1 & sz & Lcc & Lsz & Hst); rewrite Hcc0 in Lcc; inv Lcc.
    destruct (ls70e_cmd_next_preserves_rom_inv lp sb m_init m m1 bc1 oc1 op0 sz H70 Hinit Hsb Hinv0 Hcc0 Hop0 Lsz Hst) as (Hinv1 & Hu1 & Enb1).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hcc1; cbn in Hcc1; destruct (Htl _ _ _ _ _ _ _ _ Hcc1 Hloop2) as (-> & -> & _ & op1 & Hop1).
    destruct (IHHloop3 Htl _ _ _ Hinv1 Hcc1 Hop1 eq_refl eq_refl) as (-> & -> & Hu2 & Enb2 & Hr).
    rewrite !E0_left; split; [reflexivity | split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | exact Hr]]]].
Qed.
Ltac g70_nx Hnx H70 Hinit Hsb Hinv1 Hu1 Hcc1 Hop1 Eco Hft Hfs :=
  eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact (proj1 Hsb) | g70_neq | g70_neq];
  destruct Hnx as (-> & _ & ? & ? & ? & Lcc & Lsz & Hst2); rewrite Hcc1 in Lcc; inv Lcc;
  pose proof (ls70e_cmd_next_preserves_rom_inv _ _ _ _ _ _ _ _ _ H70 Hinit Hsb Hinv1 Hcc1 Hop1 Lsz Hst2) as (Hinv2 & Hu2 & Enb2);
  repeat (rewrite E0_left || rewrite E0_right);
  split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | eexists; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | exact Hinv2]]]].

(* 1. 0x07 (return): pops LSF_Link ret *)
Theorem op_full70_cmd_return : forall lp sb m_init m b_cmd o_cmd ret fs sp ob t m' vres,
  jrb_linked_full_70 lp -> LS70ScriptBlocksMatch (globalenv lp) sb -> LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) ->
  Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Link ret :: fs) sp ob -> sp <= 32 ->
  (forall b ox, ret = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_return) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd ret fs sp ob t m' vres _ Hsb Hinv Htop Hbase (Hsp1 & Hrv & Hrld & Hfm) Hsp32 Hperm Hfc.
  destruct Hsb as (Scc & Sss & Srg & Ssk & Sst & Ssb' & Sd1 & Sd2 & Ssa & Slp & Sjt); pose proof (conj Scc (conj Sss (conj Srg (conj Ssk (conj Sst (conj Ssb' (conj Sd1 (conj Sd2 (conj Ssa (conj Slp Sjt)))))))))) as Hsb.
  unfold level_script.f_level_cmd_return in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & m1 & H1a & H2a & ->).
  eapply ls_exec_seq_norm in H1a; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1a as (? & ? & ? & ? & Hs1 & Ha1 & ->).
  eapply ls_exec_seq_norm in Hs1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hs1 as (? & ? & ? & ? & Hs3 & Hs1 & ->).
  apply ls_exec_Sset_inv in Hs3 as (? & He3 & -> & -> & -> & _); eapply ls_eval_global_load in He3; [| exact Sst | reflexivity]; rewrite Htop in He3; inv He3.
  apply ls_exec_Sset_inv in Hs1 as (? & He1 & -> & -> & -> & _); inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ho;
    assert (H4sp : match sp with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * sp) by (destruct sp; reflexivity);
    rewrite ?H4sp in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 1 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; inv Hc end.
  eapply ls_exec_global_assign in Ha1; [| exact Sst | reflexivity]; destruct Ha1 as (? & ? & Hea1 & Hca1 & Hst1 & -> & -> & _).
  apply ls_eval_temp_eq in Hea1; cl_ptree_lookup; inv Hea1; unfold sem_cast, classify_cast in Hca1; change Archi.ptr64 with false in Hca1; cbn in Hca1; inv Hca1.
  eapply ls_exec_seq_norm in H2a; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H2a as (? & ? & ? & ? & Hs2 & Ha2 & ->).
  apply ls_exec_Sset_inv in Hs2 as (vr & Her & -> & -> & -> & _); inv Her; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => simp_deref_val Hd; cbn [Mem.loadv] in * end.
  assert (H4x : forall z, match z with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * z) by (destruct z; reflexivity); rewrite ?H4x in *.
  g70_mptr; lazymatch goal with Hl : Mem.load Mint32 m1 (lsb_stack sb) _ = Some _ |- _ =>
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Hl; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    rewrite Ptrofs.unsigned_repr in Hl by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Hrld in Hl; assert (vr = ret) by congruence; subst vr end.
  pose proof (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb Hrv Hperm) as Hrnb.
  eapply ls_exec_global_assign in Ha2; [| exact Scc | reflexivity]; destruct Ha2 as (? & ? & Hea2 & Hca2 & Hst2 & -> & -> & _).
  inv Hea2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  assert (Ev1 : x0 = v1) by (destruct Hrv as [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; unfold sem_cast, classify_cast in Hca2, H8; change Archi.ptr64 with false in Hca2, H8; cbn in Hca2, H8; inv H8; inv Hca2; reflexivity); rewrite Ev1 in *.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) as (Hpr0 & Hvsk0 & _ & Hrom0).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst1 (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk0 Hrom0) as (Hu1 & Enb1 & Hpr1 & Hvsk1 & Hrom1 & Hvp1).
  assert (Hp2 : forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m1 b0 /\ spec_mem_no_blk b0 m1 /\ spec_val_no_blk b0 v1) by (intros b0 Hb0; exact (conj (proj1 (Hpr1 b0 Hb0)) (conj (proj2 (Hpr1 b0 Hb0)) (Hrnb b0 (or_intror Hb0))))).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst2 Hp2 Hvsk1 Hrom1) as (Hu2 & Enb2 & Hpr2 & Hvsk2 & Hrom2 & Hvp2).
  assert (Htop' : Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp - 1))))) by (eapply ls70g_load_store_ne; [exact Hst2 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact (Mem.load_store_same _ _ _ _ _ _ Hst1)]).
  assert (Hbase' : Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob)) by (eapply ls70g_load_store_ne; [exact Hst2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | eapply ls70g_load_store_ne; [exact Hst1 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hbase]]).
  assert (Hfm' : ls70_frames_match (globalenv lp) m_init m' (lsb_stack sb) fs (sp - 1) ob) by (eapply ls70e_frames_of_store; [exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp2 | eapply ls70e_frames_of_store; [exact Hst1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp1 | exact Hfm]]).
  assert (Hrsp : 0 <= sp - 1 <= 32) by lia.
  assert (Hinv' : LS70RomStateInv (globalenv lp) sb m_init m' v1) by (eapply ls70g_rebuild_rom; [exact Hinv | exact (Hvp2 _ (Hvp1 _ Hrv)) | exact Hrsp | exact Htop' | exact Hbase' | exact Hfm' | exact Hrnb | exact Hpr2 | exact Hvsk2 | exact Hrom2 | intros bx ch ox v0 Hbx Hl; eapply ls70g_store_priv_keep_6; [exact Hsb | left; reflexivity | exact Hst2 | exact Hbx | eapply ls70g_store_priv_keep_6; [exact Hsb | right; left; reflexivity | exact Hst1 | exact Hbx | exact Hl]]]).
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | exists v1; split; [rewrite <- (ls70g_valid_ptr_lr _ _ _ _ Hrv); exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | exact Hinv']]]].
Qed.

Local Lemma ls70g_u8_int_of_eq : forall ce m b ox v n r,
  Mem.load Mint8unsigned m b ox = Some v ->
  sem_binary_operation ce Oeq v tuchar (Vint n) tint m = Some r ->
  exists i, v = Vint i.
Proof. intros ce m b ox v n r Hl Heq; destruct (Mem.load_loadbytes _ _ _ _ _ Hl) as (bs & _ & ->); unfold decode_val in Heq |- *; destruct (proj_bytes bs); [eexists; reflexivity | cbn in Heq; discriminate]. Qed.

(* 2. 0x0F (skip) and 0x0E (skip_if) *)
Theorem op_full70_cmd_skip : forall lp sb m_init m b_cmd o_cmd op t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_skip) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op t m' vres H70 Hinit Hsb Hinv Hcc Hop Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (proj1 Hsb) as Scc.
  unfold level_script.f_level_cmd_skip in Hfc; g70_inv_fn Hfc.
  assert (Htl : forall le0 m0 t0 le1 m1 o1 b0 o0, Mem.load Mptr m0 (lsb_curcmd sb) 0 = Some (Vptr b0 o0) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0
      (Ssequence (Sset level_script._t'4 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
        (Ssequence (Sset level_script._t'5 (Efield (Ederef (Etempvar level_script._t'4 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._type tuchar))
          (Sifthenelse (Ebinop Oeq (Etempvar level_script._t'5 tuchar) (Econst_int (Int.repr 16) tint) tint) Sskip Sbreak))) t0 le1 m1 o1 ->
    t0 = E0 /\ m1 = m0 /\ (o1 = Out_normal \/ o1 = Out_break) /\ exists op0, Mem.load Mint8unsigned m0 b0 (Ptrofs.unsigned o0) = Some (Vint op0)).
  { intros le0 m0 t0 le1 m1 o1 b0 o0 Lcc0 Hx.
    eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx as (? & ? & ? & ? & Hs4 & Hx & ->).
    apply ls_exec_Sset_inv in Hs4 as (? & He4 & -> & -> & -> & _); eapply ls_eval_global_load in He4; [| exact Scc | reflexivity]; rewrite Lcc0 in He4; inv He4.
    eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx as (? & ? & ? & ? & Hs5 & Hif & ->).
    apply ls_exec_Sset_inv in Hs5 as (v5 & He5 & -> & -> & -> & _); eapply ls_eval_cmd_field_u8 in He5; [| exact Eco | exact Hft | exact Hfs | rewrite PTree.gss; reflexivity | left; split; reflexivity].
    inv Hif; lazymatch goal with Heq : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv Heq; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
    lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; destruct (ls70g_u8_int_of_eq _ _ _ _ _ _ _ He5 Hs) as [i5 ->] end.
    destruct b; lazymatch goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; rewrite ?E0_left, ?E0_right; repeat split; auto; eexists; rewrite ?Ptrofs.add_zero in He5; exact He5. }
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sloop _ _) _) _ _ _ _ |- _ =>
    inv Hx; [lazymatch goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _, Hn : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      eapply ls70g_skip_loop in Hl; [| exact H70 | exact Hinit | exact Hsb | g70_neq | g70_neq | exact Htl | exact Hinv | exact Hcc | exact Hop];
      destruct Hl as (_ & -> & Hu1 & Enb1 & b1 & o1 & op1 & Hcc1 & Hop1 & Hinv1); g70_nx Hn H70 Hinit Hsb Hinv1 Hu1 Hcc1 Hop1 Eco Hft Hfs end
    | lazymatch goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
      eapply ls70g_skip_loop in Hl; [| exact H70 | exact Hinit | exact Hsb | g70_neq | g70_neq | exact Htl | exact Hinv | exact Hcc | exact Hop];
      destruct Hl as (Ho & _); congruence end] end.
Qed.

Theorem op_full70_cmd_skip_if : forall lp sb m_init m b_cmd o_cmd op t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_skip_if) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op t m' vres H70 Hinit Hsb Hinv Hcc Hop Hfc.
  destruct ls70e_static_checks as (_ & Devo & _); destruct (linkorder_resolves_funct _ _ _ _ (ls70e_LO_ls lp H70) Devo) as (b_ev & Hsev & Hfev).
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (proj1 Hsb) as Scc.
  unfold level_script.f_level_cmd_skip_if in Hfc; g70_inv_fn Hfc.
  assert (Htl : forall le0 m0 t0 le1 m1 o1 b0 o0, Mem.load Mptr m0 (lsb_curcmd sb) 0 = Some (Vptr b0 o0) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0
      (Ssequence (Ssequence (Sset level_script._t'6 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
        (Ssequence (Sset level_script._t'7 (Efield (Ederef (Etempvar level_script._t'6 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._type tuchar))
          (Sifthenelse (Ebinop Oeq (Etempvar level_script._t'7 tuchar) (Econst_int (Int.repr 15) tint) tint) (Sset level_script._t'1 (Econst_int (Int.repr 1) tint))
            (Ssequence (Sset level_script._t'8 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
              (Ssequence (Sset level_script._t'9 (Efield (Ederef (Etempvar level_script._t'8 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._type tuchar))
                (Sset level_script._t'1 (Ecast (Ebinop Oeq (Etempvar level_script._t'9 tuchar) (Econst_int (Int.repr 16) tint) tint) tbool)))))))
        (Sifthenelse (Etempvar level_script._t'1 tint) Sskip Sbreak)) t0 le1 m1 o1 ->
    t0 = E0 /\ m1 = m0 /\ (o1 = Out_normal \/ o1 = Out_break) /\ exists op0, Mem.load Mint8unsigned m0 b0 (Ptrofs.unsigned o0) = Some (Vint op0)).
  { intros le0 m0 t0 le1 m1 o1 b0 o0 Lcc0 Hx.
    eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hx as (? & ? & ? & ? & Hc & Hif2 & ->).
    eapply ls_exec_seq_norm in Hc; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hc as (? & ? & ? & ? & Hs6 & Hc & ->).
    apply ls_exec_Sset_inv in Hs6 as (? & He6 & -> & -> & -> & _); eapply ls_eval_global_load in He6; [| exact Scc | reflexivity]; rewrite Lcc0 in He6; inv He6.
    eapply ls_exec_seq_norm in Hc; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hc as (? & ? & ? & ? & Hs7 & Hif1 & ->).
    apply ls_exec_Sset_inv in Hs7 as (v7 & He7 & -> & -> & -> & _); eapply ls_eval_cmd_field_u8 in He7; [| exact Eco | exact Hft | exact Hfs | rewrite PTree.gss; reflexivity | left; split; reflexivity].
    inv Hif1; lazymatch goal with Heq : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv Heq; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
    lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; destruct (ls70g_u8_int_of_eq _ _ _ _ _ _ _ He7 Hs) as [i7 ->] end.
    destruct b; [lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hb end | lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hb as (? & ? & ? & ? & Hs8 & Hb & ->); inv Hs8; eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hb as (? & ? & ? & ? & Hs9 & Hs1 & ->); inv Hs9; inv Hs1 end];
    inv Hif2; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ => destruct bb; inv Hb end; rewrite ?E0_left, ?E0_right; repeat split; auto; eexists; rewrite ?Ptrofs.add_zero in He7; exact He7. }
  assert (Hstep_pre : forall l0 t0 l1 m1 o1,
    exec_stmt function_entry2 (globalenv lp) empty_env l0 m
      (Ssequence (Ssequence (Sset level_script._t'13 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
        (Ssequence (Sset level_script._t'14 (Ederef (Ecast (Ebinop Oadd (Ebinop Oor (Ebinop Oand (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 3) tint) tint) (Ebinop Oshl (Ebinop Oand (Econst_int (Int.repr 2) tint) (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tint) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) tint) (Ecast (Etempvar level_script._t'13 (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (tptr tuchar)) (tptr tuchar)) tuchar))
          (Ssequence (Sset level_script._t'15 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
            (Ssequence (Sset level_script._t'16 (Ederef (Ecast (Ebinop Oadd (Ebinop Oor (Ebinop Oand (Econst_int (Int.repr 4) tint) (Econst_int (Int.repr 3) tint) tint) (Ebinop Oshl (Ebinop Oand (Econst_int (Int.repr 4) tint) (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tint) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) tint) (Ecast (Etempvar level_script._t'15 (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (tptr tuchar)) (tptr tint)) tint))
              (Scall (Some level_script._t'2) (Evar level_script._eval_script_op (Tfunction (tschar :: tint :: nil) tint cc_default)) ((Etempvar level_script._t'14 tuchar) :: (Etempvar level_script._t'16 tint) :: nil))))))
        (Sifthenelse (Ebinop Oeq (Etempvar level_script._t'2 tint) (Econst_int (Int.repr 0) tint) tint)
          (Sloop (Ssequence (Sset level_script._t'10 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
            (Ssequence (Sset level_script._t'11 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
              (Ssequence (Sset level_script._t'12 (Efield (Ederef (Etempvar level_script._t'11 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._size tuchar))
                (Sassign (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))) (Ecast (Ebinop Oadd (Ecast (Etempvar level_script._t'10 (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (Ebinop Oshl (Etempvar level_script._t'12 tuchar) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) (tptr tuchar)) (tptr (Tstruct level_script._LevelCommand noattr)))))))
            (Ssequence (Ssequence (Sset level_script._t'6 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
              (Ssequence (Sset level_script._t'7 (Efield (Ederef (Etempvar level_script._t'6 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._type tuchar))
                (Sifthenelse (Ebinop Oeq (Etempvar level_script._t'7 tuchar) (Econst_int (Int.repr 15) tint) tint) (Sset level_script._t'1 (Econst_int (Int.repr 1) tint))
                  (Ssequence (Sset level_script._t'8 (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
                    (Ssequence (Sset level_script._t'9 (Efield (Ederef (Etempvar level_script._t'8 (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._type tuchar))
                      (Sset level_script._t'1 (Ecast (Ebinop Oeq (Etempvar level_script._t'9 tuchar) (Econst_int (Int.repr 16) tint) tint) tbool)))))))
              (Sifthenelse (Etempvar level_script._t'1 tint) Sskip Sbreak))) Sskip)) t0 l1 m1 o1 ->
    o1 = Out_normal /\ t0 = E0 /\ Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m1 /\ Mem.nextblock m1 = Mem.nextblock m /\
    exists b1 o1' op1, Mem.load Mptr m1 (lsb_curcmd sb) 0 = Some (Vptr b1 o1') /\ Mem.load Mint8unsigned m1 b1 (Ptrofs.unsigned o1') = Some (Vint op1) /\ LS70RomStateInv (globalenv lp) sb m_init m1 (Vptr b1 o1')).
  { intros l0 t0 l1 m1 o1 Hx.
    eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hx as (? & ? & ? & ? & Hev & Hif & ->).
    repeat lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply ls_exec_seq_norm in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (? & ? & ? & ? & Hs0 & Ha & ->); apply ls_exec_Sset_inv in Hs0 as (? & _ & -> & -> & -> & _) end.
    inv Hev; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hsev | do 3 eexists; reflexivity]; subst end.
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfev in Hff; inv Hff end.
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    lazymatch goal with Hfc0 : eval_funcall _ _ _ (Internal level_script.f_eval_script_op) _ _ _ _ |- _ => destruct (ls70g_eval_script_op_pure _ _ _ _ _ _ _ Hfc0) as (-> & ->) end.
    rewrite ?E0_left, ?E0_right; inv Hif; destruct b;
      [lazymatch goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ => eapply ls70g_skip_loop in Hl; [| exact H70 | exact Hinit | exact Hsb | g70_neq | g70_neq | exact Htl | exact Hinv | exact Hcc | exact Hop]; destruct Hl as (Ho & -> & Hu1 & Enb1 & Hr); exact (conj Ho (conj eq_refl (conj Hu1 (conj Enb1 Hr)))) end
      | lazymatch goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; exact (conj eq_refl (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (ex_intro _ b_cmd (ex_intro _ o_cmd (ex_intro _ op (conj Hcc (conj Hop Hinv))))))))) end]. }
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Hs; exact (proj1 (Hstep_pre _ _ _ _ _ Hs))]; destruct Hx as (? & ? & ? & ? & Hp & Hn & ->);
    destruct (Hstep_pre _ _ _ _ _ Hp) as (_ & -> & Hu1 & Enb1 & b1 & o1 & op1 & Hcc1 & Hop1 & Hinv1); g70_nx Hn H70 Hinit Hsb Hinv1 Hu1 Hcc1 Hop1 Eco Hft Hfs end.
Qed.
