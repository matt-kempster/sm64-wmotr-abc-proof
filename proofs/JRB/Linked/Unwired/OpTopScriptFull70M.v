(* OpTopScriptFull70M.v -- 70-TU full `eval_funcall` closure for:
   - ALL 28/28 `l70_ro_handlers_28` (`0x14..0x1A, 0x21, 0x23..0x28, 0x2B, 0x2E..0x31, 0x33..0x3B`),
     wiring `70L.op_full70_ro28_prefix_preserve` + `m70_always_norm` + `m70_exec_cmd_next_env` +
     `70E.ls70e_cmd_next_preserves_rom_inv` (0 callee hyps, 0 indirect hyps, 0 perm hyps!).
   - `0x1D` `level_cmd_alloc_level_pool` (0 callee hyps, 0 indirect hyps, 0 perm hyps!).
   - `0x1E` `level_cmd_free_level_pool` (0 callee hyps, 0 indirect hyps, 0 perm hyps!).
   Honest framing note (`#492`): ROM scripts emit `gvar_readonly := false` and `sCurrentCmd` holds
   a pointer into a ROM script block, so `mem_no_blk_ptr b_scr m` does not hold; ROM-script
   immutability across the handler prefix `p` is carried as an explicit hypothesis `Hrom_pre`.
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require level_script area memory surface_load.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA OpTopSaveCollapse70B OpFull70TuCallCollapse OpROMLevelScripts OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopFull70Engine OpTopROTables70 OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70G OpTopScriptFull70H OpTopScriptFull70I OpTopScriptFull70K OpTopScriptFull70L.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

(* 1. ROM-only Script Pointer & Frame Helpers (eliminates `Mem.perm` monotonicity hyp) *)
Definition m70_is_rom_script_ptr (ge : genv) (m_init m : mem) (v : val) : Prop :=
  exists id gv b o cmds c,
    In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = None /\
    v = Vptr b o /\ Mem.unchanged_on (fun bx _ => bx = b) m_init m /\ decode_gvar_script gv = Some cmds /\
    In (Ptrofs.unsigned o, c) (decoded_cmd_offsets cmds 0).
Fixpoint m70_frames_rom_only (ge : genv) (m_init m : mem) (fs : list LS70Frame) : Prop :=
  match fs with
  | nil => True
  | LSF_Exec ret _ :: r | LSF_Link ret :: r | LSF_Loop ret _ :: r =>
      m70_is_rom_script_ptr ge m_init m ret /\ m70_frames_rom_only ge m_init m r
  end.
Definition m70_rom_state_inv (ge : genv) (sb : LS70ScriptBlocks) (m_init m : mem) (addr : val) : Prop :=
  LS70RomStateInv ge sb m_init m addr /\
  exists fs sp ob, 0 <= sp <= 32 /\
    Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) /\
    Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) /\
    ls70_frames_match ge m_init m (lsb_stack sb) fs sp ob /\ m70_frames_rom_only ge m_init m fs.
Definition m70_nonrom_prot_ok (ge : genv) (m : mem) : Prop :=
  forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids ->
    Genv.find_symbol ge id0 = Some b0 -> Mem.valid_block m b0 /\ mem_no_blk_ptr b0 m.
Definition m70_nonrom_prot_post (ge : genv) (ex : list ident) (m m' : mem) : Prop :=
  forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids ->
    Genv.find_symbol ge id0 = Some b0 ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ (~ In id0 ex -> Mem.unchanged_on (fun b _ => b = b0) m m').
Definition m70_rom_unch (ge : genv) (m m' : mem) : Prop :=
  forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr ->
    Mem.unchanged_on (fun b _ => b = b_scr) m m'.

Local Lemma m70_rom_ptr_of_unch : forall ge m_init m m' v,
  m70_rom_unch ge m m' -> m70_is_rom_script_ptr ge m_init m v -> m70_is_rom_script_ptr ge m_init m' v.
Proof.
  intros ge m_init m m' v Hu (id & gv & b & o & cmds & c & Hi & Hs & Hff & Ev & Hur & Hdec & Hco).
  exists id, gv, b, o, cmds, c; exact (conj Hi (conj Hs (conj Hff (conj Ev (conj (Mem.unchanged_on_trans _ _ _ _ Hur (Hu id gv b Hi Hs)) (conj Hdec Hco)))))).
Qed.
Local Lemma m70_frames_rom_of_unch : forall ge m_init m m' b_sk fs sp ob,
  Mem.unchanged_on (fun b _ => b = b_sk) m m' -> m70_rom_unch ge m m' ->
  ls70_frames_match ge m_init m b_sk fs sp ob -> m70_frames_rom_only ge m_init m fs ->
  ls70_frames_match ge m_init m' b_sk fs sp ob /\ m70_frames_rom_only ge m_init m' fs.
Proof.
  intros ge m_init m m' b_sk fs; induction fs as [| [ret pb | ret | ret cnt] r IH]; intros sp ob Husk Hur Hfm Hrf; cbn in Hfm, Hrf |- *;
    [exact (conj Hfm I) | | |];
    assert (Hld : forall ch o v, Mem.load ch m b_sk o = Some v -> Mem.load ch m' b_sk o = Some v)
      by (intros ch o v Hl; eapply Mem.load_unchanged_on; [exact Husk | intros; reflexivity | exact Hl]).
  - destruct Hfm as (H1 & H2 & _ & H4 & H5 & H6); destruct Hrf as [Hr1 Hr2]; destruct (IH _ _ Husk Hur H6 Hr2) as [A B];
    pose proof (m70_rom_ptr_of_unch _ _ _ _ _ Hur Hr1) as Hr1';
    exact (conj (conj H1 (conj H2 (conj (or_introl Hr1') (conj (Hld _ _ _ H4) (conj (Hld _ _ _ H5) A))))) (conj Hr1' B)).
  - destruct Hfm as (H1 & _ & H3 & H4); destruct Hrf as [Hr1 Hr2]; destruct (IH _ _ Husk Hur H4 Hr2) as [A B];
    pose proof (m70_rom_ptr_of_unch _ _ _ _ _ Hur Hr1) as Hr1';
    exact (conj (conj H1 (conj (or_introl Hr1') (conj (Hld _ _ _ H3) A))) (conj Hr1' B)).
  - destruct Hfm as (H1 & _ & H3 & H4 & H5); destruct Hrf as [Hr1 Hr2]; destruct (IH _ _ Husk Hur H5 Hr2) as [A B];
    pose proof (m70_rom_ptr_of_unch _ _ _ _ _ Hur Hr1) as Hr1';
    exact (conj (conj H1 (conj (or_introl Hr1') (conj (Hld _ _ _ H3) (conj (Hld _ _ _ H4) A)))) (conj Hr1' B)).
Qed.
Local Lemma m70_rom_inv_of_unch : forall ge sb m_init m m' b_cmd o_cmd,
  m70_rom_state_inv ge sb m_init m (Vptr b_cmd o_cmd) ->
  m70_is_rom_script_ptr ge m_init m (Vptr b_cmd o_cmd) ->
  (forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.unchanged_on (fun bx _ => bx = b) m m') ->
  m70_rom_unch ge m m' ->
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') ->
  Mem.valid_block m' (lsb_stack sb) ->
  m70_rom_state_inv ge sb m_init m' (Vptr b_cmd o_cmd).
Proof.
  intros ge sb m_init m m' b_cmd o_cmd ((_ & [st Hst] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & _ & Hpr0 & _ & Hna & Hrom) & fs & sp & ob & Rsp & Htop & Hbase & Hfm & Hrf) Haddr Huls Hur Hpr' Hvsk'.
  assert (Hld : forall ch b o v, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hin Hl; eapply Mem.load_unchanged_on; [exact (Huls b Hin) | intros; reflexivity | exact Hl]).
  destruct (m70_frames_rom_of_unch ge m_init m m' (lsb_stack sb) fs sp ob (Huls _ (or_introl eq_refl)) Hur Hfm Hrf) as [Hfm' Hrf'].
  assert (Htop' : Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp)))) by (eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Htop]).
  assert (Hbase' : Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob)) by (eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hbase]).
  split; [unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [ exact (or_introl (m70_rom_ptr_of_unch _ _ _ _ _ Hur Haddr))
    | exists st; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hst]
    | exists reg; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hreg]
    | exists d1, d2; split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hd1] | eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hd2]]
    | exists sai; split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hsai] | exact Rsai]
    | exists lpv; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hlpv]
    | exists fs, sp, ob; exact (conj Rsp (conj Htop' (conj Hbase' Hfm')))
    | intros b0 Hb0; destruct (Hpr' b0 Hb0) as [A B]; destruct (Hpr0 b0 Hb0) as (_ & _ & C); exact (conj A (conj B C))
    | exact Hvsk' | exact Hna
    | intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_trans _ _ _ _ (Hrom id gv b_scr Hi Hs) (Hur id gv b_scr Hi Hs)) ]
  | exists fs, sp, ob; exact (conj Rsp (conj Htop' (conj Hbase' (conj Hfm' Hrf')))) ].
Qed.
Local Lemma m70_rom_inv_of_store_lvl_pool : forall ge sb m_init m m' addr v,
  LS70ScriptBlocksMatch ge sb -> m70_rom_state_inv ge sb m_init m addr ->
  Mem.store Mptr m (lsb_lvl_pool sb) 0 v = Some m' ->
  (forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 v) ->
  m70_rom_state_inv ge sb m_init m' addr.
Proof.
  intros ge sb m_init m m' addr v Hsb (Hinv & fs & sp & ob & Rsp & Htop & Hbase & Hfm & Hrf) Hst Hvn.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) as (Hpr0 & Hvsk0 & _ & Hrom0).
  destruct (ls70e_store_rom_core ge sb m_init m m' Mptr (lsb_lvl_pool sb) 0 v Hsb (ltac:(cbn [ls70_priv9_blocks In]; tauto)) Hst
              (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) (Hvn b0 Hb0))) Hvsk0 Hrom0)
    as (Hu & _ & _ & Hpr' & Hvsk' & Hrom' & Hvp').
  assert (Hld : forall ch bx o v0, bx <> lsb_lvl_pool sb -> Mem.load ch m bx o = Some v0 -> Mem.load ch m' bx o = Some v0)
    by (intros ch bx o v0 Hne Hl; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst ch bx o (or_introl Hne)); exact Hl).
  assert (Hne : forall b1, In b1 [lsb_status sb; lsb_reg sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_stack_top sb; lsb_stack_base sb; lsb_stack sb] -> b1 <> lsb_lvl_pool sb)
    by (pose proof Hsb as (_ & Sss & Srg & Ssk & Sst' & Ssb' & Sd1 & Sd2 & Ssa & Slp & _); intros b1 Hin; cbn [In] in Hin;
        repeat (destruct Hin as [<- | Hin]; [eapply Genv.global_addresses_distinct; [| eassumption | exact Slp]; apply Pos.eqb_neq; vm_compute; reflexivity |]); contradiction).
  assert (Hur : m70_rom_unch ge m m')
    by (intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_implies; [exact Hu | intros bx _ -> _;
        exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct ge sb Hsb) (lsb_lvl_pool sb) id gv b_scr ltac:(cbn [ls70_priv9_blocks In]; tauto) Hi Hs))]).
  destruct Hinv as (Hvp & [st Hst0] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & _ & _ & _ & _ & Hna & _).
  assert (Hu_sk : Mem.unchanged_on (fun b _ => b = lsb_stack sb) m m')
    by (eapply Mem.unchanged_on_implies; [exact Hu | intros bx _ -> _; apply Hne; cbn; tauto]).
  destruct (m70_frames_rom_of_unch ge m_init m m' (lsb_stack sb) fs sp ob Hu_sk Hur Hfm Hrf) as [Hfm' Hrf'].
  assert (Htop' : Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp)))) by (apply Hld; [apply Hne; cbn; tauto | exact Htop]).
  assert (Hbase' : Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob)) by (apply Hld; [apply Hne; cbn; tauto | exact Hbase]).
  split; [unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [ exact (Hvp' _ Hvp) | exists st; apply Hld; [apply Hne; cbn; tauto | exact Hst0] | exists reg; apply Hld; [apply Hne; cbn; tauto | exact Hreg]
    | exists d1, d2; split; [apply Hld; [apply Hne; cbn; tauto | exact Hd1] | apply Hld; [apply Hne; cbn; tauto | exact Hd2]]
    | exists sai; split; [apply Hld; [apply Hne; cbn; tauto | exact Hsai] | exact Rsai]
    | eexists; exact (Mem.load_store_same _ _ _ _ _ _ Hst)
    | exists fs, sp, ob; exact (conj Rsp (conj Htop' (conj Hbase' Hfm')))
    | intros b0 Hb0; destruct (Hpr' b0 Hb0) as [A B]; destruct (Hpr0 b0 Hb0) as (_ & _ & C); exact (conj A (conj B C))
    | exact Hvsk' | exact Hna | exact Hrom' ]
  | exists fs, sp, ob; exact (conj Rsp (conj Htop' (conj Hbase' (conj Hfm' Hrf')))) ].
Qed.
Local Lemma m70_cmd_next_preserves_m70_inv :
  forall lp sb m_init m m' b_cmd o_cmd op sz,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    m70_rom_state_inv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) ->
    Mem.store Mptr m (lsb_curcmd sb) 0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m' ->
    m70_rom_state_inv (globalenv lp) sb m_init m' (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) /\
    Mem.unchanged_on (fun b _ => b <> lsb_curcmd sb) m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros lp sb m_init m m' b_cmd o_cmd op sz H70 Hinit Hsb (Hinv & fs & sp & ob & Rsp & Htop & Hbase & Hfm & Hrf) Hcc Hop Hsz Hst.
  destruct (ls70e_cmd_next_preserves_rom_inv lp sb m_init m m' b_cmd o_cmd op sz H70 Hinit Hsb Hinv Hcc Hop Hsz Hst) as (Hinv' & _ & Enb).
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lsb_curcmd sb) m m') by (eapply Mem.store_unchanged_on; [exact Hst | intros ? _ Hn; exact (Hn eq_refl)]).
  assert (Hur : m70_rom_unch (globalenv lp) m m')
    by (intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_implies; [exact Hu | intros bx _ -> _;
        exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct _ _ Hsb) (lsb_curcmd sb) id gv b_scr (or_intror (or_introl eq_refl)) Hi Hs))]).
  assert (Hu_sk : Mem.unchanged_on (fun b _ => b = lsb_stack sb) m m')
    by (eapply Mem.unchanged_on_implies; [exact Hu | intros bx _ -> _; exact (not_eq_sym (ls70g_sb_distinct _ _ _ _ Hsb (or_introl eq_refl)))]).
  destruct (m70_frames_rom_of_unch (globalenv lp) m_init m m' (lsb_stack sb) fs sp ob Hu_sk Hur Hfm Hrf) as [Hfm' Hrf'].
  assert (Hne_top : lsb_curcmd sb <> lsb_stack_top sb) by (exact (ls70g_sb_distinct _ _ _ _ Hsb (or_intror (or_introl eq_refl)))).
  assert (Hne_base : lsb_curcmd sb <> lsb_stack_base sb)
    by (pose proof Hsb as (Scc & _ & _ & _ & _ & Ssb & _); eapply Genv.global_addresses_distinct; [| exact Scc | exact Ssb]; apply Pos.eqb_neq; vm_compute; reflexivity).
  split; [split; [exact Hinv' | exists fs, sp, ob; exact (conj Rsp (conj (ls70g_load_store_ne _ _ _ _ _ _ _ _ _ _ Hst Hne_top Htop) (conj (ls70g_load_store_ne _ _ _ _ _ _ _ _ _ _ Hst Hne_base Hbase) (conj Hfm' Hrf'))))]
         | exact (conj Hu Enb)].
Qed.
Local Lemma m70_cmd_is_rom : forall ge sb m_init m b_cmd o_cmd op,
  m70_rom_state_inv ge sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  m70_is_rom_script_ptr ge m_init m (Vptr b_cmd o_cmd).
Proof.
  intros ge sb m_init m b_cmd o_cmd op Hinv Hop;
  destruct (proj1 (proj1 Hinv)) as [Hr | (b0 & o0 & Ev & _ & Hnp0)];
  [exact Hr | injection Ev as <- <-; exfalso; apply (Hnp0 Cur Readable); exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hop) (Ptrofs.unsigned o_cmd) ltac:(cbn [size_chunk]; lia))].
Qed.
Local Lemma m70_rom_valid : forall (lp : Clight.program) m_init m id gv b_scr,
  Genv.init_mem (program_of_program lp) = Some m_init ->
  In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr ->
  (forall i g b, In (i, g) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) i = Some b -> Mem.unchanged_on (fun bx _ => bx = b) m_init m) ->
  Mem.valid_block m b_scr.
Proof.
  intros lp m_init m id gv b_scr Hinit Hi Hs Hrom;
  assert (Hvi : Mem.valid_block m_init b_scr) by (unfold Mem.valid_block; rewrite <- (Genv.init_mem_genv_next _ Hinit); exact (Genv.genv_symb_range _ _ Hs));
  unfold Mem.valid_block in *; eapply Pos.lt_le_trans; [exact Hvi | exact (Mem.unchanged_on_nextblock _ _ _ (Hrom id gv b_scr Hi Hs))].
Qed.
Local Ltac m70_in10 := cbn [In]; repeat first [left; reflexivity | right].
Local Lemma m70_priv10_lookup :
  forall ge sb (P : block -> Prop),
    LS70ScriptBlocksMatch ge sb ->
    (forall id0 b0, In id0 (level_script._sStack :: ls70_priv9_ids) -> Genv.find_symbol ge id0 = Some b0 -> P b0) ->
    forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> P b.
Proof.
  intros ge sb P (Scc & Sss & Srg & Ssk & Sst & Ssb' & Sd1 & Sd2 & Ssa & Slp & _) H b Hb;
  cbn [ls70_priv9_blocks In] in Hb;
  destruct Hb as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]];
  [ exact (H level_script._sStack _ (or_introl eq_refl) Ssk)
  | exact (H level_script._sCurrentCmd _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Scc)
  | exact (H level_script._sScriptStatus _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Sss)
  | exact (H level_script._sRegister _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Srg)
  | exact (H level_script._sStackTop _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Sst)
  | exact (H level_script._sStackBase _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Ssb')
  | exact (H level_script._sDelayFrames _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Sd1)
  | exact (H level_script._sDelayFrames2 _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Sd2)
  | exact (H level_script._sCurrAreaIndex _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Ssa)
  | exact (H level_script._sLevelPool _ ltac:(right; unfold ls70_priv9_ids; m70_in10) Slp) ].
Qed.
Local Lemma m70_priv10_not_rom : forall id0, In id0 (level_script._sStack :: ls70_priv9_ids) -> ~ In id0 ls70_linked_rom_script_ids.
Proof.
  intros id0 Hi Hin; pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ls70e_static_checks)))))) as Hd;
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hd id0 Hi) id0 Hin) as Hbad;
  cbn in Hbad; rewrite Pos.eqb_refl in Hbad; discriminate Hbad.
Qed.
Local Lemma m70_prot_in_priv9 : forall ge sb m b0,
  LS70ScriptBlocksMatch ge sb -> m70_nonrom_prot_ok ge m -> In b0 (ls70_priv9_blocks sb) ->
  Mem.valid_block m b0 /\ spec_mem_no_blk b0 m.
Proof.
  intros ge sb m b0 (Scc & Sss & Srg & _ & Sst & Ssb & Sd1 & Sd2 & Ssa & Slp & _) Hp Hb0;
  assert (Hok : forall id0, In id0 ls70_priv9_ids -> Genv.find_symbol ge id0 = Some b0 -> Mem.valid_block m b0 /\ spec_mem_no_blk b0 m)
    by (intros id0 Hi Hs; destruct (Hp id0 b0 ltac:(unfold k70_prot_save_ids, k70_prot_ids; right; right; apply in_or_app; left; exact Hi) (m70_priv10_not_rom id0 (or_intror Hi)) Hs) as [Hv Hm]; exact (conj Hv (proj2 (spec_mem_no_blk_iff _ _) Hm)));
  cbn [ls70_priv9_blocks In] in Hb0; destruct Hb0 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]];
  eapply Hok; try eassumption; unfold ls70_priv9_ids; cbn; tauto.
Qed.

(* 2. `Out_normal` Checker for Loops/Branches (covers all 28 handlers + `0x1E`) *)
Fixpoint m70_no_ret_goto (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ | Sbreak | Scontinue => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => m70_no_ret_goto a && m70_no_ret_goto b
  | Slabel _ a => m70_no_ret_goto a | Sswitch _ ls => m70_ls_no_ret_goto ls | Sreturn _ | Sgoto _ => false end
with m70_ls_no_ret_goto (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => m70_no_ret_goto a && m70_ls_no_ret_goto r end.
Fixpoint m70_always_norm (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => m70_always_norm a && m70_always_norm b
  | Slabel _ a => m70_always_norm a | Sloop a b => m70_no_ret_goto a && m70_no_ret_goto b | _ => false end.

Local Lemma m70_no_ret_sound : forall ge e le m s t le' m' out,
  m70_no_ret_goto s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> match out with Out_return _ => False | _ => True end.
Proof.
  intros ge e le m s t le' m' out Hn Hx; revert Hn; induction Hx; cbn; intros Hn; try exact I; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    try (match goal with b0 : bool |- _ => destruct b0 end);
    try (match goal with H : out_break_or_return _ _ |- _ => inv H; auto end);
    try (match goal with IH : m70_no_ret_goto (Sloop ?a ?b) = true -> _, Ha : m70_no_ret_goto ?a = true, Hb : m70_no_ret_goto ?b = true |- _ => apply IH; cbn; rewrite Ha, Hb; reflexivity end);
    try (match goal with IH : m70_no_ret_goto ?x = true -> _, H0 : m70_no_ret_goto ?x = true |- _ => exact (IH H0) end);
    try exact I; auto.
  destruct out; cbn; try exact I;
  match goal with IH : m70_no_ret_goto (seq_of_labeled_statement _) = true -> _ |- _ => apply IH end;
    assert (Hsel : forall l, m70_ls_no_ret_goto l = true -> m70_no_ret_goto (seq_of_labeled_statement l) = true)
      by (induction l; intro Hl; [exact eq_refl | cbn in Hl |- *; apply andb_prop in Hl as [A B]; rewrite A, (IHl B); reflexivity]);
    assert (Hc : forall l, m70_ls_no_ret_goto l = true -> m70_ls_no_ret_goto (select_switch_default l) = true /\ match select_switch_case n l with Some l' => m70_ls_no_ret_goto l' = true | None => True end)
      by (induction l as [| [z|] s0 r IHr]; intro Hl; [split; exact eq_refl || exact I | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hl) as [_ B]; destruct (IHr B); split; [assumption | destruct (zeq z n); [exact Hl | assumption]] | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hl) as [_ B]; destruct (IHr B); split; [exact Hl | assumption]]);
    apply Hsel; unfold select_switch; match goal with H : m70_ls_no_ret_goto ?sl0 = true |- _ => destruct (Hc sl0 H); destruct (select_switch_case n sl0); assumption end.
Qed.
Local Lemma m70_always_norm_sound : forall ge e le m s t le' m' out,
  m70_always_norm s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Ha Hx; revert Ha; induction Hx; cbn; intros Ha; try reflexivity; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    try (match goal with b0 : bool |- _ => destruct b0 end);
    try (match goal with H : out_break_or_return _ _ |- _ => inv H; [reflexivity | exfalso; match goal with H0 : m70_no_ret_goto ?x = true, Hx0 : exec_stmt _ _ _ _ _ ?x _ _ _ (Out_return _) |- _ => exact (m70_no_ret_sound _ _ _ _ _ _ _ _ _ H0 Hx0) end] end);
    try (match goal with IH : m70_always_norm (Sloop ?a ?b) = true -> _, Ha : m70_no_ret_goto ?a = true, Hb : m70_no_ret_goto ?b = true |- _ => apply IH; cbn; rewrite Ha, Hb; reflexivity end);
    try (match goal with IH : m70_always_norm ?x = true -> _, H0 : m70_always_norm ?x = true |- _ => exact (IH H0) end);
    try (exfalso; match goal with IH : m70_always_norm ?x = true -> _ = Out_normal, H0 : m70_always_norm ?x = true, Hne : _ <> Out_normal |- _ => exact (Hne (IH H0)) end);
    auto.
Qed.

(* 3. General `CMD_NEXT` Executor (arbitrary `e` with `e ! _sCurrentCmd = None`) *)
Local Lemma m70_exec_cmd_next_env :
  forall (ge : genv) co b_curcmd t_a t_b t_c e le m t le' m' out,
    (genv_cenv ge) ! level_script._LevelCommand = Some co ->
    field_offset (genv_cenv ge) level_script._type (co_members co) = OK (0, Full) ->
    field_offset (genv_cenv ge) level_script._size (co_members co) = OK (1, Full) ->
    Genv.find_symbol ge level_script._sCurrentCmd = Some b_curcmd -> e ! level_script._sCurrentCmd = None ->
    t_a <> t_b -> t_a <> t_c ->
    exec_stmt function_entry2 ge e le m (i70_cmd_next_stmt t_a t_b t_c) t le' m' out ->
    t = E0 /\ out = Out_normal /\
    exists b_cmd o_cmd sz,
      Mem.load Mptr m b_curcmd 0 = Some (Vptr b_cmd o_cmd) /\
      Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) /\
      Mem.store Mptr m b_curcmd 0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m'.
Proof.
  intros ge co b_curcmd t_a t_b t_c e le m t le' m' out Eco Hft Hfs Hs_cc Hecc Hab Hac Hexec.
  assert (Hgl : forall le0 v0, eval_expr ge e le0 m (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))) v0 -> Mem.load Mptr m b_curcmd 0 = Some v0).
  { intros le0 v0 He; inv He;
    match goal with Hx : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hx; [rewrite Hecc in *; discriminate | match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs_cc in Hs; inv Hs end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => simp_deref_val Hd; cbn [Mem.loadv] in *; rewrite Ptrofs.unsigned_zero in *; assumption end. }
  unfold i70_cmd_next_stmt in Hexec.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Ha & Hexec & ->).
  apply ls_exec_Sset_inv in Ha as (va & Heva & -> & -> & -> & _); apply Hgl in Heva.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Hb & Hexec & ->).
  apply ls_exec_Sset_inv in Hb as (vb & Hevb & -> & -> & -> & _); apply Hgl in Hevb; rewrite Heva in Hevb; injection Hevb as <-.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Hc & Has & ->).
  apply ls_exec_Sset_inv in Hc as (vc & Hevc & -> & -> & -> & _).
  destruct va as [| | | | | b_cmd o_cmd]; try solve [exfalso; inv Hevc; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; cbn [typeof] in *; try discriminate end; match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end; match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end].
  assert (Hevc' : Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some vc).
  { inv Hevc; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; cbn [typeof] in *; try discriminate end;
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end;
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in He; rewrite PTree.gss in He; inv He end;
    match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end;
    match goal with Hc0 : _ ! level_script._LevelCommand = Some _ |- _ => rewrite Eco in Hc0; inv Hc0 end;
    match goal with Hf0 : field_offset _ _ _ = OK _ |- _ => rewrite Hfs in Hf0; inv Hf0 end;
    match goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    match goal with Hd : deref_loc tuchar _ _ _ _ _ |- _ => simp_deref_val Hd; cbn [Mem.loadv] in *; assumption end. }
  inv Has; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite Hecc in *; discriminate | match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs_cc in Hs; inv Hs end] end;
  match goal with Ha0 : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha0; cbn [typeof access_mode Mem.storev] in *; try discriminate end;
  rewrite Ptrofs.unsigned_zero in *;
  lazymatch goal with Hst0 : Mem.store _ _ _ _ _ = Some _, Hc0' : sem_cast _ _ _ _ = Some _, Hev0' : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => rename Hst0 into Hst; rename Hc0' into Hc0; rename Hev0' into Hev0 end.
  inv Hev0; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oadd _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast (Etempvar _ _) _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gso in Ht by exact Hac; rewrite PTree.gso in Ht by exact Hab; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oshl _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Hsr : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ => inv Hsr; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oshr _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hs : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv Hs; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  cbn [typeof tptr sizeof sem_binary_operation] in *; unfold Vptrofs in *; change Archi.ptr64 with false in *; cbn [sizeof] in *.
  match goal with Hsr : sem_shr _ _ _ _ = Some _ |- _ => cbn in Hsr; change (Int.ltu (Int.repr 3) Int.iwordsize) with true in Hsr; inv Hsr end.
  destruct vc as [| sz | | | |]; match goal with Hsh : sem_shl _ _ _ _ = Some _ |- _ => cbn in Hsh; try discriminate Hsh; change (Int.ltu (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) Int.iwordsize) with true in Hsh; inv Hsh end.
  change (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) with Int.zero in *; rewrite Int.shl_zero in *.
  repeat match goal with H : sem_add _ _ _ _ _ _ = Some _ |- _ => unfold sem_add, classify_add, sem_add_ptr_int, tuchar in H; cbn in H; inv H | H : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in H; cbn in H; inv H | H : Some _ = Some _ |- _ => inv H end; repeat match goal with H : match Vptr _ _ with _ => _ end = Some _ |- _ => inv H end.
  pose proof (ls_load_u8_bound _ _ _ _ Hevc') as [_ Hsz_sgn].
  replace (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints sz)) with (Ptrofs.repr (Int.unsigned sz)) in Hst
    by (unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Hsz_sgn, (Ptrofs.unsigned_repr 1) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Z.mul_1_l, Ptrofs.repr_unsigned; reflexivity).
  match goal with H : access_mode (tptr _) = By_value _ |- _ => cbn [access_mode] in H; inv H end;
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [reflexivity | exists b_cmd, o_cmd, sz; split; [exact Heva | split; [exact Hevc' | exact Hst]]]].
Qed.

(* 4. Local `alloc_variables` / `free_list` Framing *)
Local Lemma m70_alloc_vars_ok : forall (ge : genv) vs e0 m0 e1 m1,
  alloc_variables ge e0 m0 vs e1 m1 ->
  (forall id b ty, e1 ! id = Some (b, ty) -> e0 ! id = Some (b, ty) \/ (~ Mem.valid_block m0 b /\ In id (map fst vs))) /\
  (forall b0, Mem.valid_block m0 b0 -> Mem.valid_block m1 b0 /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1) /\
  (forall b0, mem_no_blk_ptr b0 m0 -> mem_no_blk_ptr b0 m1) /\
  (forall id, ~ In id (map fst vs) -> e1 ! id = e0 ! id).
Proof.
  intros ge vs e0 m0 e1 m1 Ha; induction Ha.
  - split; [intros id b ty H; left; exact H | split; [intros b0 Hv; exact (conj Hv (Mem.unchanged_on_refl _ _)) | split; [intros b0 H; exact H | intros; reflexivity]]].
  - destruct IHHa as (He1 & Hvb1 & Hm1 & Hni1);
    split; [intros id0 b ty0 Eg; destruct (He1 id0 b ty0 Eg) as [Hset | [Hnv Hin]];
      [destruct (peq id0 id) as [E0 | Hn]; [subst id0; rewrite PTree.gss in Hset; inv Hset; right; split; [exact (Mem.fresh_block_alloc _ _ _ _ _ H) | left; reflexivity]
       | rewrite PTree.gso in Hset by exact Hn; left; exact Hset]
      | right; split; [intro Hv; exact (Hnv (Mem.valid_block_alloc _ _ _ _ _ H _ Hv)) | right; exact Hin]]
    | split; [intros b0 Hv; destruct (Hvb1 b0 (Mem.valid_block_alloc _ _ _ _ _ H _ Hv)) as [Hv2 Hu2]; exact (conj Hv2 (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ H) Hu2))
    | split; [intros b0 Hm; exact (Hm1 b0 (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm H))
    | intros id0 Hni; rewrite Hni1 by (intro Hi; apply Hni; right; exact Hi); apply PTree.gso; intro E; apply Hni; left; symmetry; exact E]]].
Qed.
Local Lemma m70_free_list_ok : forall l m0 m1,
  Mem.free_list m0 l = Some m1 ->
  (forall b0, (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.valid_block m0 b0 -> Mem.valid_block m1 b0 /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1) /\
  (forall b0, mem_no_blk_ptr b0 m0 -> mem_no_blk_ptr b0 m1).
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m0 m1 Hf; cbn in Hf.
  - inv Hf; split; [intros b0 _ Hv; exact (conj Hv (Mem.unchanged_on_refl _ _)) | intros b0 H; exact H].
  - destruct (Mem.free m0 b lo hi) as [m'|] eqn:Ef; [| discriminate]; destruct (IH m' m1 Hf) as (Hu_r & Hm_r).
    split; [intros b0 Hne Hv; destruct (Hu_r b0 (fun bx lx hx Hi => Hne bx lx hx (or_intror Hi)) (Mem.valid_block_free_1 _ _ _ _ _ Ef _ Hv)) as [Hv1 Hu1];
      exact (conj Hv1 (Mem.unchanged_on_trans (fun bx _ => bx = b0) m0 m' m1 (ltac:(eapply Mem.free_unchanged_on; [exact Ef | intros i _ E; exact (Hne b lo hi (or_introl eq_refl) E)])) Hu1))
    | intros b0 Hm; exact (Hm_r b0 (osr_mem_free_no_blk _ _ _ _ _ _ Hm Ef))].
Qed.
Local Lemma m70_undef_temps_no_blk : forall b0 l, tenv_no_blk b0 (create_undef_temps l).
Proof.
  intros b0 l; induction l as [| [k ty] r IH]; intros id v Eg; cbn in Eg;
  [rewrite PTree.gempty in Eg; discriminate | destruct (peq id k) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact I | rewrite PTree.gso in Eg by exact Hn; exact (IH _ _ Eg)]].
Qed.

(* 5. Static `vm_compute` Audit *)
Definition m70_ro28_handler_ok (f : function) : bool :=
  match fn_params f, l70_strip_cmd_next (fn_body f) with
  | nil, Some (p, (ta, tb, tc)) =>
      negb (Pos.eqb ta tb) && negb (Pos.eqb ta tc) && m70_always_norm p &&
      forallb (fun q => negb (k70_mem l70_pt_c (fst q))) (fn_vars f) &&
      forallb (fun q => negb (Pos.eqb (fst q) level_script._sCurrentCmd)) (fn_vars f)
  | _, _ => false end.

Theorem m70_static_audits :
  forallb (fun '(_, _, f) => m70_ro28_handler_ok f) l70_ro_handlers_28 = true /\
  (prog_defmap memory.prog) ! memory._main_pool_available = Some (Gfun (Internal memory.f_main_pool_available)) /\
  (prog_defmap memory.prog) ! memory._alloc_only_pool_init = Some (Gfun (Internal memory.f_alloc_only_pool_init)) /\
  (prog_defmap memory.prog) ! memory._alloc_only_pool_resize = Some (Gfun (Internal memory.f_alloc_only_pool_resize)) /\
  (prog_defmap surface_load.prog) ! surface_load._alloc_surface_pools = Some (Gfun (Internal surface_load.f_alloc_surface_pools)) /\
  Pos.eqb level_script._main_pool_available memory._main_pool_available = true /\
  Pos.eqb level_script._alloc_only_pool_init memory._alloc_only_pool_init = true /\
  Pos.eqb level_script._alloc_only_pool_resize memory._alloc_only_pool_resize = true /\
  Pos.eqb level_script._alloc_surface_pools surface_load._alloc_surface_pools = true /\
  In memory._main_pool_available l70_callees_94_ids /\
  In memory._alloc_only_pool_init l70_callees_94_ids /\
  In memory._alloc_only_pool_resize l70_callees_94_ids /\
  In surface_load._alloc_surface_pools l70_callees_94_ids /\
  In level_script._sCurrentCmd k70_prot_save_ids /\
  In level_script._sLevelPool k70_prot_save_ids /\
  negb (h70_in level_script._sCurrentCmd ls70_linked_rom_script_ids) = true /\
  negb (h70_in level_script._sLevelPool ls70_linked_rom_script_ids) = true.
Proof.
  repeat split; first [vm_cast_no_check (eq_refl _) | unfold l70_callees_94_ids, k70_prot_save_ids, k70_prot_ids, ls70_priv9_ids; cbn; tauto].
Qed.

Local Lemma m70_is_cmd_next_spec : forall s ta tb tc, i70_is_cmd_next s = Some (ta, tb, tc) -> s = i70_cmd_next_stmt ta tb tc /\ ta <> tb /\ ta <> tc.
Proof.
  intros s ta tb tc H; unfold i70_is_cmd_next in H;
  repeat match type of H with
  | (if ?c then Some _ else None) = Some _ => destruct c eqn:Hc; [inv H | discriminate]
  | match ?x with _ => _ end = Some _ => destruct x; try discriminate
  end;
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
  | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
  | H : negb (Pos.eqb _ _) = true |- _ => apply negb_true_iff, Pos.eqb_neq in H
  | H : Int.eq ?x ?y = true |- _ => pose proof (Int.eq_spec x y) as Hie; rewrite H in Hie; subst
  | H : i70_eq_noattr ?a = true |- _ => destruct a as [[] [|]]; cbn in H; try discriminate
  | H : i70_eq_lc_ptr ?t = true |- _ => unfold i70_eq_lc_ptr in H; destruct t; cbn in H; try discriminate; repeat match goal with H0 : match ?u with _ => _ end = true |- _ => destruct u; cbn in H0; try discriminate end
  | H : i70_eq_u8_ptr ?t = true |- _ => unfold i70_eq_u8_ptr in H; destruct t; cbn in H; try discriminate; repeat match goal with H0 : match ?u with _ => _ end = true |- _ => destruct u; cbn in H0; try discriminate end
  | H : i70_eq_u8 ?t = true |- _ => unfold i70_eq_u8 in H; destruct t; cbn in H; try discriminate; repeat match goal with H0 : match ?u with _ => _ end = true |- _ => destruct u; cbn in H0; try discriminate end
  | H : i70_eq_u32 ?t = true |- _ => unfold i70_eq_u32 in H; destruct t; cbn in H; try discriminate; repeat match goal with H0 : match ?u with _ => _ end = true |- _ => destruct u; cbn in H0; try discriminate end
  | H : i70_eq_s32 ?t = true |- _ => unfold i70_eq_s32 in H; destruct t; cbn in H; try discriminate; repeat match goal with H0 : match ?u with _ => _ end = true |- _ => destruct u; cbn in H0; try discriminate end
  end;
  subst; split; [unfold i70_cmd_next_stmt; reflexivity | split; assumption].
Qed.
Local Lemma m70_strip_norm_sound : forall s p ta tb tc,
  l70_strip_cmd_next s = Some (p, (ta, tb, tc)) -> m70_always_norm p = true ->
  forall ge e le m t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m p t1 le1 m1 Out_normal /\
      exec_stmt function_entry2 ge e le1 m1 (i70_cmd_next_stmt ta tb tc) t2 le' m' out /\ t = t1 ** t2.
Proof.
  induction s; cbn [l70_strip_cmd_next]; intros p ta tb tc Hs Han; try discriminate;
  destruct (i70_is_cmd_next s2) as [[[a b] c]|] eqn:E2.
  - inv Hs; pose proof (m70_is_cmd_next_spec _ _ _ _ E2) as [-> _];
    intros ge e le m t le' m' out Hx; inv Hx; [exists t1, t2, le1, m1; auto | exfalso; match goal with Hn : _ <> Out_normal |- _ => exact (Hn (m70_always_norm_sound _ _ _ _ _ _ _ _ _ Han ltac:(eassumption))) end].
  - destruct (l70_strip_cmd_next s2) as [[b' [[a b] c]]|] eqn:Eb; [| discriminate]; inv Hs;
    cbn [m70_always_norm] in Han; apply andb_prop in Han as [Han1 Han2];
    intros ge e le m t le' m' out Hx; inv Hx;
    [ destruct (IHs2 b' ta tb tc eq_refl Han2 ge e le1 m1 t2 le' m' out ltac:(eassumption)) as (t2a & t2b & le2 & m2 & Hb' & Hnx & ->);
      exists (t1 ** t2a), t2b, le2, m2; split; [eapply exec_Sseq_1; eassumption | split; [exact Hnx | symmetry; apply Eapp_assoc]]
    | exfalso; match goal with Hn : _ <> Out_normal |- _ => exact (Hn (m70_always_norm_sound _ _ _ _ _ _ _ _ _ Han1 ltac:(eassumption))) end ].
Qed.

(* 6. Theorem 1: ALL 28/28 `l70_ro_handlers_28` Full `eval_funcall` Closure *)
Theorem op_full70_ro28_handlers_preserve :
  forall lp sb b_save bm b_pool m_init m op id_h fh p ta tb tc b_cmd o_cmd op_b t m' vres,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    LS70ScriptBlocksMatch (globalenv lp) sb -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In (op, id_h, fh) l70_ro_handlers_28 ->
    l70_strip_cmd_next (fn_body fh) = Some (p, (ta, tb, tc)) ->
    m70_rom_state_inv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op_b) ->
    m70_nonrom_prot_ok (globalenv lp) m ->
    (forall e1 le1 m1 t1 le2 m2 out1, exec_stmt function_entry2 (globalenv lp) e1 le1 m1 p t1 le2 m2 out1 -> m70_rom_unch (globalenv lp) m1 m2) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fh) nil t m' vres ->
    m70_nonrom_prot_post (globalenv lp) [level_script._sCurrentCmd] m m' /\
    m70_rom_unch (globalenv lp) m m' /\
    exists addr', Mem.load Mptr m' (lsb_curcmd sb) 0 = Some addr' /\
      m70_rom_state_inv (globalenv lp) sb m_init m' addr'.
Proof.
  intros lp sb b_save bm b_pool m_init m op id_h fh p ta tb tc b_cmd o_cmd op_b t m' vres
         H70 Hinit Hsb Habi Hinh Hsp Hinv Hcc Hop Hprot Hrom_pre Hfc.
  destruct m70_static_audits as (H28 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hin_cc & _ & Hnr_cc & _).
  assert (Hnr_cc' : ~ In level_script._sCurrentCmd ls70_linked_rom_script_ids)
    by (exact (m70_priv10_not_rom level_script._sCurrentCmd (or_intror (or_introl eq_refl)))).
  pose proof (proj1 (forallb_forall _ _) H28 (op, id_h, fh) Hinh) as Hok; unfold m70_ro28_handler_ok in Hok; rewrite Hsp in Hok.
  destruct (fn_params fh) eqn:Eps; [| discriminate Hok];
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
  match goal with H : negb (Pos.eqb ta tb) = true |- _ => apply negb_true_iff, Pos.eqb_neq in H; rename H into Hab end;
  match goal with H : negb (Pos.eqb ta tc) = true |- _ => apply negb_true_iff, Pos.eqb_neq in H; rename H into Hac end.
  rename H2 into Han; rename H1 into Hvc; rename H0 into Hvcc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst; clear Hfe end;
  rewrite Eps in *; match goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e0 ?ma, Hfr : Mem.free_list ?mc (blocks_of_env _ ?e0) = Some ?mf |- _ =>
    rename Hal into Hav; rename Hfr into Hfrl; rename e0 into e; rename ma into m0; rename mc into m2; rename mf into m' end.
  destruct (m70_alloc_vars_ok _ _ _ _ _ _ Hav) as (He_map & Hv_al & Hm_al & Hni_al).
  assert (Hns_c : forall id, l70_pt_c ! id = Some tt -> e ! id = None)
    by (intros id Hmc; rewrite Hni_al; [apply PTree.gempty | intro Hin; apply in_map_iff in Hin as ([k ty] & Ek & Hkv); cbn in Ek; subst k; pose proof (proj1 (forallb_forall _ _) Hvc (id, ty) Hkv) as Hq; cbn in Hq; unfold k70_mem in Hq; rewrite Hmc in Hq; discriminate Hq]).
  assert (Hne_cc : e ! level_script._sCurrentCmd = None)
    by (rewrite Hni_al; [apply PTree.gempty | intro Hin; apply in_map_iff in Hin as ([k ty] & Ek & Hkv); cbn [fst] in Ek; rewrite Ek in Hkv; pose proof (proj1 (forallb_forall _ _) Hvcc (level_script._sCurrentCmd, ty) Hkv) as Hq; change (negb (Pos.eqb level_script._sCurrentCmd level_script._sCurrentCmd) = true) in Hq; rewrite Pos.eqb_refl in Hq; discriminate Hq]).
  assert (He_nb : forall b0, Mem.valid_block m b0 -> env_no_blk b0 e)
    by (intros b0 Hv id b ty Eg; destruct (He_map id b ty Eg) as [H0 | [Hnv _]]; [rewrite PTree.gempty in H0; discriminate | intro E; subst; exact (Hnv Hv)]).
  destruct (m70_strip_norm_sound _ _ _ _ _ Hsp Han _ _ _ _ _ _ _ _ ltac:(eassumption)) as (t1 & t2 & le1 & m1 & Hp & Hnx & _).
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs).
  destruct (m70_exec_cmd_next_env _ co (lsb_curcmd sb) ta tb tc e le1 m1 _ le2 m2 _ Eco Hft Hfs (proj1 Hsb) Hne_cc Hab Hac Hnx)
    as (_ & _ & bc2 & oc2 & sz & Lcc1 & Lsz1 & Hst2).
  assert (Hpre : m70_nonrom_prot_post (globalenv lp) nil m m1).
  { intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hprot id0 b0 Hid0 Hnr0 Hs0) as [Hv0 Hm0];
    destruct (Hv_al b0 Hv0) as [Hv1 Hu1]; pose proof (Hm_al b0 Hm0) as Hm1;
    destruct (op_full70_ro28_prefix_preserve lp b_save bm b_pool id0 b0 op id_h fh p ta tb tc e _ m0 t1 le1 m1 Out_normal
                H70 Habi Hid0 Hs0 Hinh Hsp Hns_c Hp Hv1 Hm1 (He_nb b0 Hv0) (m70_undef_temps_no_blk b0 _)) as (Hv2 & Hm2 & _ & Hu2).
    exact (conj Hv2 (conj Hm2 (fun _ => Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))). }
  assert (Hrom_0 : m70_rom_unch (globalenv lp) m_init m) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Hinv))))))))))).
  assert (Hrom_01 : m70_rom_unch (globalenv lp) m m1)
    by (intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_trans _ _ _ _ (proj2 (Hv_al b_scr (m70_rom_valid lp m_init m id gv b_scr Hinit Hi Hs Hrom_0))) (Hrom_pre _ _ _ _ _ _ _ Hp id gv b_scr Hi Hs))).
  assert (Hcmd_rom : m70_is_rom_script_ptr (globalenv lp) m_init m (Vptr b_cmd o_cmd)) by exact (m70_cmd_is_rom _ _ _ _ _ _ _ Hinv Hop).
  assert (Hcc1 : Mem.load Mptr m1 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd))
    by (eapply Mem.load_unchanged_on; [exact (proj2 (proj2 (Hpre _ _ Hin_cc Hnr_cc' (proj1 Hsb))) (fun H => H)) | intros; reflexivity | exact Hcc]).
  rewrite Hcc1 in Lcc1; inv Lcc1.
  assert (Hop1 : Mem.load Mint8unsigned m1 bc2 (Ptrofs.unsigned oc2) = Some (Vint op_b))
    by (destruct Hcmd_rom as (id & gv & b0 & o0 & _ & _ & Hi & Hs & _ & Ev & _); injection Ev as <- <-;
        eapply Mem.load_unchanged_on; [exact (Hrom_01 id gv bc2 Hi Hs) | intros; reflexivity | exact Hop]).
  assert (Hinv1 : m70_rom_state_inv (globalenv lp) sb m_init m1 (Vptr bc2 oc2)).
  { eapply m70_rom_inv_of_unch; [exact Hinv | exact Hcmd_rom | | exact Hrom_01 | |].
    - exact (m70_priv10_lookup _ _ _ Hsb (fun id0 b Hi Hs =>
        proj2 (proj2 (Hpre id0 b (match Hi with or_introl E0 => eq_ind level_script._sStack (fun z => In z k70_prot_save_ids) (or_intror (or_introl eq_refl)) id0 E0 | or_intror Hi' => ltac:(unfold k70_prot_save_ids, k70_prot_ids; right; right; apply in_or_app; left; exact Hi') end) (m70_priv10_not_rom id0 Hi) Hs)) (fun H => H))).
    - intros b0 Hb0; destruct (m70_prot_in_priv9 _ _ _ b0 Hsb (fun id0 b1 Hi Hn Hs => conj (proj1 (Hpre id0 b1 Hi Hn Hs)) (proj1 (proj2 (Hpre id0 b1 Hi Hn Hs)))) Hb0) as [A B]; exact (conj A B).
    - exact (proj1 (Hpre level_script._sStack _ (or_intror (or_introl eq_refl)) (m70_priv10_not_rom _ (or_introl eq_refl)) (proj1 (proj2 (proj2 (proj2 Hsb)))))). }
  destruct (m70_cmd_next_preserves_m70_inv lp sb m_init m1 m2 bc2 oc2 op_b sz H70 Hinit Hsb Hinv1 Hcc1 Hop1 Lsz1 Hst2)
    as (Hinv2 & Hu_cc & Enb2).
  assert (Hfr_ne : forall b0, Mem.valid_block m b0 -> forall b lo hi, In (b, lo, hi) (blocks_of_env (globalenv lp) e) -> b <> b0).
  { intros b0 Hv0 b lo hi Hin E; subst b; apply in_map_iff in Hin as ([id [bx ty]] & E1 & E2);
    unfold block_of_binding in E1; cbn in E1; inv E1; apply PTree.elements_complete in E2;
    destruct (He_map id b0 ty E2) as [H0 | [Hnv _]]; [rewrite PTree.gempty in H0; discriminate | exact (Hnv Hv0)]. }
  destruct (m70_free_list_ok _ _ _ Hfrl) as (Hfr_u & Hfr_m).
  assert (Hpost : m70_nonrom_prot_post (globalenv lp) [level_script._sCurrentCmd] m m').
  { intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hprot id0 b0 Hid0 Hnr0 Hs0) as [Hv0 _];
    destruct (Hpre id0 b0 Hid0 Hnr0 Hs0) as (Hv1 & Hm1 & Hu1);
    assert (Hv2 : Mem.valid_block m2 b0) by (unfold Mem.valid_block; rewrite Enb2; exact Hv1);
    destruct (Hfr_u b0 (Hfr_ne b0 Hv0) Hv2) as [Hv' Hu_f];
    assert (Hb_cmd_ne : b0 <> bc2) by (destruct Hcmd_rom as (id & gv & b1 & o1 & _ & _ & Hi & Hs & _ & Ev & _); injection Ev as <- <-; eapply Genv.global_addresses_distinct; [intro E; rewrite E in Hnr0; exact (Hnr0 (in_map fst ls70_linked_rom_scripts (id, gv) Hi)) | exact Hs0 | exact Hs]);
    assert (Hm2 : mem_no_blk_ptr b0 m2) by (eapply (osr_mem_store_no_blk b0 Mptr m1 (lsb_curcmd sb) 0 (Vptr bc2 (Ptrofs.add oc2 (Ptrofs.repr (Int.unsigned sz)))) _ Hm1 (not_eq_sym Hb_cmd_ne) Hst2));
    split; [exact Hv' | split; [exact (Hfr_m b0 Hm2) | intro Hnex; assert (Hne_cc0 : b0 <> lsb_curcmd sb) by (eapply Genv.global_addresses_distinct; [intro E; apply Hnex; left; exact (eq_sym E) | exact Hs0 | exact (proj1 Hsb)]);
      exact (Mem.unchanged_on_trans (fun b _ => b = b0) m m1 m' (Hu1 (fun H => H)) (Mem.unchanged_on_trans (fun b _ => b = b0) m1 m2 m' (Mem.unchanged_on_implies (fun b _ => b <> lsb_curcmd sb) (fun b _ => b = b0) m1 m2 Hu_cc (fun bx _ E _ => eq_ind_r (fun z => z <> lsb_curcmd sb) Hne_cc0 E)) Hu_f))]]. }
  assert (Hrom_fin : m70_rom_unch (globalenv lp) m m').
  { intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_trans; [exact (Hrom_01 id gv b_scr Hi Hs) |];
    assert (Hv1 : Mem.valid_block m1 b_scr) by (exact (m70_rom_valid lp m_init m1 id gv b_scr Hinit Hi Hs (fun i g b H1 H2 => Mem.unchanged_on_trans _ _ _ _ (Hrom_0 i g b H1 H2) (Hrom_01 i g b H1 H2))));
    assert (Hv2 : Mem.valid_block m2 b_scr) by (unfold Mem.valid_block; rewrite Enb2; exact Hv1);
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_cc | intros bx _ -> _; exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct _ _ Hsb) (lsb_curcmd sb) id gv b_scr (or_intror (or_introl eq_refl)) Hi Hs))] |];
    exact (proj2 (Hfr_u b_scr (Hfr_ne b_scr (m70_rom_valid lp m_init m id gv b_scr Hinit Hi Hs Hrom_0)) Hv2)). }
  assert (Hfr_rom : m70_rom_unch (globalenv lp) m2 m').
  { intros id gv b_scr Hi Hs;
    assert (Hv2 : Mem.valid_block m2 b_scr) by (unfold Mem.valid_block; rewrite Enb2; exact (m70_rom_valid lp m_init m1 id gv b_scr Hinit Hi Hs (fun i g b H1 H2 => Mem.unchanged_on_trans _ _ _ _ (Hrom_0 i g b H1 H2) (Hrom_01 i g b H1 H2))));
    exact (proj2 (Hfr_u b_scr (Hfr_ne b_scr (m70_rom_valid lp m_init m id gv b_scr Hinit Hi Hs Hrom_0)) Hv2)). }
  assert (Hfr_priv : forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.unchanged_on (fun bx _ => bx = b) m2 m')
    by (exact (m70_priv10_lookup _ _ _ Hsb (fun id0 b Hi Hs =>
        let Hid := match Hi with or_introl E0 => eq_ind level_script._sStack (fun z => In z k70_prot_save_ids) (or_intror (or_introl eq_refl)) id0 E0 | or_intror Hi' => ltac:(unfold k70_prot_save_ids, k70_prot_ids; right; right; apply in_or_app; left; exact Hi') end in
        let Hnr := m70_priv10_not_rom id0 Hi in
        proj2 (Hfr_u b (Hfr_ne b (proj1 (Hprot id0 b Hid Hnr Hs))) ltac:(unfold Mem.valid_block; rewrite Enb2; exact (proj1 (Hpre id0 b Hid Hnr Hs))))))).
  split; [exact Hpost | split; [exact Hrom_fin |]].
  eexists; split; [eapply Mem.load_unchanged_on; [exact (Hfr_priv (lsb_curcmd sb) (or_intror (or_introl eq_refl))) | intros; reflexivity | exact (Mem.load_store_same _ _ _ _ _ _ Hst2)] |].
  assert (Hfr_vp : forall v, ls70_valid_script_ptr (globalenv lp) m_init m2 v -> ls70_valid_script_ptr (globalenv lp) m_init m' v).
  { intros v [Hr | (bx & ox & Ev & Hff & Hnp)].
    - left; exact (m70_rom_ptr_of_unch _ _ _ _ _ Hfr_rom Hr).
    - right; exists bx, ox; refine (conj Ev (conj Hff (fun k p hp => Hnp k p _)));
      clear - Hfrl hp; revert m2 Hfrl hp; induction (blocks_of_env (globalenv lp) e) as [| [[bf lo] hi] r IH]; intros m2 Hfr hp; cbn in Hfr;
      [inv Hfr; exact hp | destruct (Mem.free m2 bf lo hi) as [m3|] eqn:Ef; [| discriminate]; exact (Mem.perm_free_3 _ _ _ _ _ Ef _ _ _ _ (IH m3 Hfr hp))]. }
  assert (Hfr_fm : forall fs sp ob, ls70_frames_match (globalenv lp) m_init m2 (lsb_stack sb) fs sp ob -> m70_frames_rom_only (globalenv lp) m_init m2 fs ->
                   ls70_frames_match (globalenv lp) m_init m' (lsb_stack sb) fs sp ob /\ m70_frames_rom_only (globalenv lp) m_init m' fs)
    by (intros fs sp ob Hfm Hrf; exact (m70_frames_rom_of_unch _ _ _ _ _ fs sp ob (Hfr_priv _ (or_introl eq_refl)) Hfr_rom Hfm Hrf)).
  destruct Hinv2 as ((Hvp2 & [st2 Hst_2] & [reg2 Hreg2] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & _ & Hpr2 & _ & Hna2 & Hrom2) & fs2 & sp2 & ob2 & Rsp2 & Htop2 & Hbase2 & Hfm2 & Hrf2).
  assert (Hld_f : forall ch b o v, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.load ch m2 b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hin Hl; eapply Mem.load_unchanged_on; [exact (Hfr_priv b Hin) | intros; reflexivity | exact Hl]).
  destruct (Hfr_fm fs2 sp2 ob2 Hfm2 Hrf2) as [Hfm' Hrf'].
  assert (Htop' : Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp2)))) by (eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Htop2]).
  assert (Hbase' : Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob2)) by (eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hbase2]).
  split; [unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [ exact (Hfr_vp _ Hvp2)
    | exists st2; eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hst_2]
    | exists reg2; eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hreg2]
    | exists d1, d2; split; [eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hd1] | eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hd2]]
    | exists sai; split; [eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hsai] | exact Rsai]
    | exists lpv; eapply Hld_f; [unfold ls70_priv9_blocks; m70_in10 | exact Hlpv]
    | exists fs2, sp2, ob2; exact (conj Rsp2 (conj Htop' (conj Hbase' Hfm')))
    | intros b0 Hb0; destruct (m70_prot_in_priv9 _ _ _ b0 Hsb (fun id0 b1 Hi Hn Hs => conj (proj1 (Hpost id0 b1 Hi Hn Hs)) (proj1 (proj2 (Hpost id0 b1 Hi Hn Hs)))) Hb0) as [A B]; destruct (Hpr2 b0 Hb0) as (_ & _ & C); exact (conj A (conj B C))
    | destruct (Hpost level_script._sStack (lsb_stack sb) (or_intror (or_introl eq_refl)) (m70_priv10_not_rom _ (or_introl eq_refl)) (proj1 (proj2 (proj2 (proj2 Hsb))))) as [Hv' _]; exact Hv'
    | exact Hna2
    | intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_trans _ _ _ _ (Hrom2 id gv b_scr Hi Hs) (Hfr_rom id gv b_scr Hi Hs)) ]
  | exists fs2, sp2, ob2; exact (conj Rsp2 (conj Htop' (conj Hbase' (conj Hfm' Hrf')))) ].
Qed.

(* 7. Theorem 2: `0x1D` `level_cmd_alloc_level_pool` (0 callee/indirect/perm hyps!) *)
Local Ltac m70_inv_nil Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac m70_call_94 lp b_save bm b_pool id_f f m vargs t m' vres H70 Habi Hcal Hfc Hprot Hnr_ex :=
  assert (forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids ->
            Genv.find_symbol (globalenv lp) id0 = Some b0 ->
            Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m').

Local Lemma m70_sub_u32_no_blk : forall (ge : genv) b0 u1 u2 m0 vr,
  sem_binary_operation ge Osub u1 tuint u2 tuint m0 = Some vr -> val_no_blk b0 vr.
Proof.
  intros ge b0 u1 u2 m0 vr H;
  destruct u1, u2; cbn [sem_binary_operation sem_sub classify_sub sem_binarith sem_cast classify_cast typeconv remove_attributes classify_binarith] in H;
    try discriminate; inv H; exact I.
Qed.
Theorem op_full70_cmd_alloc_level_pool :
  forall lp sb b_save bm b_pool m_init m b_cmd o_cmd op_b t m' vres,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    LS70ScriptBlocksMatch (globalenv lp) sb -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    m70_rom_state_inv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op_b) ->
    m70_nonrom_prot_ok (globalenv lp) m ->
    (forall m1 t1 v1, eval_funcall function_entry2 (globalenv lp) m (Internal memory.f_main_pool_available) nil t1 m1 v1 -> m70_rom_unch (globalenv lp) m m1) ->
    (forall m1 a1 m2 t2 v2, eval_funcall function_entry2 (globalenv lp) m1 (Internal memory.f_alloc_only_pool_init) [a1; Vint Int.zero] t2 m2 v2 -> m70_rom_unch (globalenv lp) m1 m2) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_alloc_level_pool) nil t m' vres ->
    m70_nonrom_prot_post (globalenv lp) [level_script._sCurrentCmd; level_script._sLevelPool] m m' /\
    m70_rom_unch (globalenv lp) m m' /\
    exists addr', Mem.load Mptr m' (lsb_curcmd sb) 0 = Some addr' /\
      m70_rom_state_inv (globalenv lp) sb m_init m' addr'.
Proof.
  intros lp sb b_save bm b_pool m_init m b_cmd o_cmd op_b t m' vres H70 Hinit Hsb Habi Hinv Hcc Hop Hprot Hr1 Hr2 Hfc.
  destruct m70_static_audits as (_ & Dmpa & Daopi & _ & _ & Empa & Eaopi & _ & _ & Impa & Iaopi & _ & _ & Hin_cc & Hin_lp & Hnr_cc & Hnr_lp).
  apply Pos.eqb_eq in Empa; apply Pos.eqb_eq in Eaopi.
  destruct (ls70_LO_mem lp H70) as [LOm _];
  destruct (linkorder_resolves_funct _ _ _ _ (ls70_LO_mem lp H70) Dmpa) as (b_mpa & Hsmpa & Hfmpa);
  destruct (linkorder_resolves_funct _ _ _ _ (ls70_LO_mem lp H70) Daopi) as (b_aopi & Hsaopi & Hfaopi).
  assert (Hcmd_rom : m70_is_rom_script_ptr (globalenv lp) m_init m (Vptr b_cmd o_cmd)) by exact (m70_cmd_is_rom _ _ _ _ _ _ _ Hinv Hop).
  assert (Hnr_cc' : ~ In level_script._sCurrentCmd ls70_linked_rom_script_ids)
    by (exact (m70_priv10_not_rom level_script._sCurrentCmd (or_intror (or_introl eq_refl)))).
  assert (Hnr_lp' : ~ In level_script._sLevelPool ls70_linked_rom_script_ids)
    by (exact (m70_priv10_not_rom level_script._sLevelPool ltac:(unfold ls70_priv9_ids; cbn; tauto))).
  unfold level_script.f_level_cmd_alloc_level_pool in Hfc; m70_inv_nil Hfc.
  lazymatch goal with Hx : exec_stmt _ _ _ _ ?m0 (Ssequence _ _) _ _ _ _ |- _ => rename m0 into m; rename Hx into Hexec end.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hx; eapply m70_always_norm_sound; [| exact Hx]; reflexivity].
  destruct Hexec as (t1 & t2 & le1 & m1 & Hif & Hnx & _).
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs).
  destruct (m70_exec_cmd_next_env _ co (lsb_curcmd sb) level_script._t'3 level_script._t'4 level_script._t'5 empty_env le1 m1 _ _ m' _ Eco Hft Hfs (proj1 Hsb) (PTree.gempty _ _) ltac:(apply Pos.eqb_neq; vm_compute; reflexivity) ltac:(apply Pos.eqb_neq; vm_compute; reflexivity) Hnx)
    as (_ & _ & bc2 & oc2 & sz & Lcc1 & Lsz1 & Hst2).
  assert (Hpre : m70_nonrom_prot_post (globalenv lp) [level_script._sLevelPool] m m1 /\ m70_rom_unch (globalenv lp) m m1 /\ m70_rom_state_inv (globalenv lp) sb m_init m1 (Vptr b_cmd o_cmd)).
  { eapply ls_exec_seq_norm in Hif; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hif as (? & ? & ? & ? & Hs6 & Hbr & _); inv Hs6.
    inv Hbr; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?b0 then _ else Sskip) _ _ _ _ |- _ => destruct b0; [rename Hb into Hthen | inv Hb; split; [intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hprot id0 b0 Hid0 Hnr0 Hs0) as [Hv Hm]; exact (conj Hv (conj Hm (fun _ => Mem.unchanged_on_refl _ _))) | split; [intros id1 gv1 bs1 _ _; apply Mem.unchanged_on_refl | exact Hinv]]] end.
    eapply ls_exec_seq_norm in Hthen; [| intros ? ? ? ? Hx; eapply m70_always_norm_sound; [| exact Hx]; reflexivity]; destruct Hthen as (? & ? & ? & ma & Hcs & Has & _).
    eapply ls_exec_seq_norm in Hcs; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hcs as (? & ? & ? & mb & Hc1 & Hc2 & _).
    inv Hc1; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Empa in Hef; eapply ls_eval_global_funct_eq in Hef; [| exact Hsmpa | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfmpa in Hff; inv Hff end;
    lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
    inv Hc2; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Eaopi in Hef; eapply ls_eval_global_funct_eq in Hef; [| exact Hsaopi | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfaopi in Hff; inv Hff end;
    match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hal; match goal with Hal2 : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hal2; match goal with Hal3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal3 end end end.
    match goal with Hc1 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hc1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hc2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc2; subst end.
    lazymatch goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
    lazymatch goal with Hfc2 : eval_funcall _ _ _ (Internal memory.f_alloc_only_pool_init) [?a1; ?a2] _ _ ?vr2 |- _ =>
      rename a1 into va1; rename a2 into va2; rename vr2 into vres_p; rename Hfc2 into Hfc_aopi end.
    lazymatch goal with Hsc2 : sem_cast (Vint (Int.repr 0)) _ _ _ = Some va2 |- _ =>
      assert (Ha2_eq : va2 = Vint Int.zero)
        by (cbn [typeof] in Hsc2; unfold sem_cast, classify_cast in Hsc2; change Archi.ptr64 with false in Hsc2; cbn in Hsc2; inv Hsc2; reflexivity);
      rewrite Ha2_eq in Hfc_aopi end.
    lazymatch goal with Hfc1 : eval_funcall _ _ ?m0 (Internal memory.f_main_pool_available) nil _ _ ?vr0 |- _ =>
      rename Hfc1 into Hfc_mpa; rename m0 into m_in; rename vr0 into vres_mpa end.
    assert (Hmem_tu : In memory.prog jrb_full_tus) by (unfold jrb_full_tus; cbn [In app]; repeat first [left; reflexivity | right]).
    assert (Hmb_ok : forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
              Mem.valid_block mb b0 /\ mem_no_blk_ptr b0 mb /\ val_no_blk b0 vres_mpa /\ Mem.unchanged_on (fun b _ => b = b0) m_in mb).
    { intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hprot id0 b0 Hid0 Hnr0 Hs0) as [Hv0 Hm0].
      exact (op_full70_zero_ind_callees_preserve lp b_save bm b_pool id0 b0 memory._main_pool_available memory.f_main_pool_available m_in nil _ mb _
               H70 Habi Hid0 Hs0 Impa (ex_intro _ memory.prog (conj Hmem_tu (in_prog_defmap _ _ Dmpa))) Hfc_mpa Hv0 Hm0 (Forall_nil _)). }
    assert (Harg_nb : forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 -> val_no_blk b0 va1 /\ val_no_blk b0 (Vint Int.zero)).
    { intros id0 b0 Hid0 Hnr0 Hs0; split; [| exact I].
      lazymatch goal with Hsc1 : sem_cast ?u1 _ _ _ = Some va1 |- _ => eapply osr_sem_cast_no_blk; [| exact Hsc1] end.
      lazymatch goal with Hbo : sem_binary_operation _ Osub ?vl _ ?vr _ _ = Some _ |- _ => exact (m70_sub_u32_no_blk _ b0 _ _ _ _ Hbo) end. }
    assert (Hma_ok : forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
              Mem.valid_block ma b0 /\ mem_no_blk_ptr b0 ma /\ val_no_blk b0 vres_p /\ Mem.unchanged_on (fun b _ => b = b0) m_in ma).
    { intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hmb_ok id0 b0 Hid0 Hnr0 Hs0) as (Hv1 & Hm1 & _ & Hu1).
      destruct (Harg_nb id0 b0 Hid0 Hnr0 Hs0) as [Ha1 Ha2].
      destruct (op_full70_zero_ind_callees_preserve lp b_save bm b_pool id0 b0 memory._alloc_only_pool_init memory.f_alloc_only_pool_init mb [va1; Vint Int.zero] _ ma vres_p
                  H70 Habi Hid0 Hs0 Iaopi (ex_intro _ memory.prog (conj Hmem_tu (in_prog_defmap _ _ Daopi))) Hfc_aopi Hv1 Hm1 (Forall_cons _ Ha1 (Forall_cons _ Ha2 (Forall_nil _)))) as (Hv2 & Hm2 & Hvr & Hu2).
      exact (conj Hv2 (conj Hm2 (conj Hvr (Mem.unchanged_on_trans (fun b _ => b = b0) m_in mb ma Hu1 Hu2)))). }
    pose proof Hsb as (Scc0 & _ & _ & _ & _ & _ & _ & _ & _ & Slp0 & _).
    eapply ls_exec_global_assign in Has; [| exact Slp0 | reflexivity].
    destruct Has as (vt0 & vst & Het0 & Hct0 & Hst_lp & -> & -> & _); apply ls_eval_temp_eq in Het0; cbn [set_opttemp] in Het0; rewrite PTree.gss in Het0; inv Het0.
    assert (Hrom_ma : m70_rom_unch (globalenv lp) m_in ma) by (intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_trans (fun b _ => b = b_scr) m_in mb ma (Hr1 _ _ _ Hfc_mpa id gv b_scr Hi Hs) (Hr2 _ _ _ _ _ Hfc_aopi id gv b_scr Hi Hs))).
    assert (Hst_nb : forall id0 b0, In id0 k70_prot_save_ids -> ~ In id0 ls70_linked_rom_script_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 -> val_no_blk b0 vst)
      by (intros id0 b0 Hid0 Hnr0 Hs0; exact (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (proj2 (proj2 (Hma_ok id0 b0 Hid0 Hnr0 Hs0)))) Hct0)).
    assert (Hst_priv : forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 vst).
    { intros b0 Hb0; refine (m70_priv10_lookup _ _ (fun bx => bx = b0 -> spec_val_no_blk b0 vst) Hsb _ b0 (or_intror Hb0) eq_refl).
      intros id0 bx Hi Hs E; subst bx; apply spec_val_no_blk_iff; eapply Hst_nb;
      [ exact (match Hi with or_introl E0 => eq_ind level_script._sStack (fun z => In z k70_prot_save_ids) (or_intror (or_introl eq_refl)) id0 E0 | or_intror Hi' => ltac:(unfold k70_prot_save_ids, k70_prot_ids; right; right; apply in_or_app; left; exact Hi') end)
      | exact (m70_priv10_not_rom id0 Hi) | exact Hs ]. }
    assert (Hinv_ma : m70_rom_state_inv (globalenv lp) sb m_init ma (Vptr b_cmd o_cmd)).
    { eapply m70_rom_inv_of_unch; [exact Hinv | exact Hcmd_rom | | exact Hrom_ma | |].
      - exact (m70_priv10_lookup _ _ _ Hsb (fun id0 b Hi Hs =>
          proj2 (proj2 (proj2 (Hma_ok id0 b (match Hi with or_introl E0 => eq_ind level_script._sStack (fun z => In z k70_prot_save_ids) (or_intror (or_introl eq_refl)) id0 E0 | or_intror Hi' => ltac:(unfold k70_prot_save_ids, k70_prot_ids; right; right; apply in_or_app; left; exact Hi') end) (m70_priv10_not_rom id0 Hi) Hs))))).
      - intros b0 Hb0; exact (m70_prot_in_priv9 _ _ _ b0 Hsb (fun id0 b1 Hi Hn Hs => conj (proj1 (Hma_ok id0 b1 Hi Hn Hs)) (proj1 (proj2 (Hma_ok id0 b1 Hi Hn Hs)))) Hb0).
      - exact (proj1 (Hma_ok level_script._sStack (lsb_stack sb) (or_intror (or_introl eq_refl)) (m70_priv10_not_rom _ (or_introl eq_refl)) (proj1 (proj2 (proj2 (proj2 Hsb)))))). }
    split; [intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hma_ok id0 b0 Hid0 Hnr0 Hs0) as (Hv2 & Hm2 & _ & Hu2);
            split; [exact (Mem.store_valid_block_1 _ _ _ _ _ _ Hst_lp _ Hv2) | split; [eapply (osr_mem_store_no_blk b0 Mptr ma (lsb_lvl_pool sb) 0 vst _ Hm2 (Hst_nb id0 b0 Hid0 Hnr0 Hs0) Hst_lp) | intro Hn; assert (Hne_lp : b0 <> lsb_lvl_pool sb) by (eapply Genv.global_addresses_distinct; [intro E; apply Hn; left; exact (eq_sym E) | exact Hs0 | exact Slp0]); exact (Mem.unchanged_on_trans (fun b _ => b = b0) m_in ma m1 Hu2 (ltac:(eapply Mem.store_unchanged_on; [exact Hst_lp | intros i _ E; exact (Hne_lp (eq_sym E))])))]]
    | split; [intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_trans; [exact (Hrom_ma id gv b_scr Hi Hs) | eapply Mem.store_unchanged_on; [exact Hst_lp | intros i _ E; exact (proj2 (ls70e_priv_blocks_distinct _ _ Hsb) (lsb_lvl_pool sb) id gv b_scr ltac:(unfold ls70_priv9_blocks; m70_in10) Hi Hs E)]]
    | eapply m70_rom_inv_of_store_lvl_pool; [exact Hsb | exact Hinv_ma | exact Hst_lp | exact Hst_priv] ]]. }
  destruct Hpre as (Hpre_p & Hrom_1 & Hinv1).
  assert (Hcc1 : Mem.load Mptr m1 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd))
    by (eapply Mem.load_unchanged_on; [exact (proj2 (proj2 (Hpre_p _ _ Hin_cc Hnr_cc' (proj1 Hsb))) ltac:(cbn; intros [E | []]; discriminate)) | intros; reflexivity | exact Hcc]).
  rewrite Hcc1 in Lcc1; inv Lcc1.
  assert (Hop1 : Mem.load Mint8unsigned m1 bc2 (Ptrofs.unsigned oc2) = Some (Vint op_b))
    by (destruct Hcmd_rom as (id & gv & b0 & o0 & _ & _ & Hi & Hs & _ & Ev & _); injection Ev as <- <-; eapply Mem.load_unchanged_on; [exact (Hrom_1 id gv bc2 Hi Hs) | intros; reflexivity | exact Hop]).
  destruct (m70_cmd_next_preserves_m70_inv lp sb m_init m1 m' bc2 oc2 op_b sz H70 Hinit Hsb Hinv1 Hcc1 Hop1 Lsz1 Hst2) as (Hinv2 & Hu_cc & Enb2).
  split; [| split; [intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_trans; [exact (Hrom_1 id gv b_scr Hi Hs) | eapply Mem.unchanged_on_implies; [exact Hu_cc | intros bx _ -> _; exact (not_eq_sym (proj2 (ls70e_priv_blocks_distinct _ _ Hsb) (lsb_curcmd sb) id gv b_scr (or_intror (or_introl eq_refl)) Hi Hs))]] | exists (Vptr bc2 (Ptrofs.add oc2 (Ptrofs.repr (Int.unsigned sz)))); exact (conj (Mem.load_store_same _ _ _ _ _ _ Hst2) Hinv2)]].
  intros id0 b0 Hid0 Hnr0 Hs0; destruct (Hpre_p id0 b0 Hid0 Hnr0 Hs0) as (Hv1 & Hm1 & Hu1);
  assert (Hb_cmd_ne : b0 <> bc2) by (destruct Hcmd_rom as (id & gv & b1 & o1 & _ & _ & Hi & Hs & _ & Ev & _); injection Ev as <- <-; eapply Genv.global_addresses_distinct; [intro E; rewrite E in Hnr0; exact (Hnr0 (in_map fst ls70_linked_rom_scripts (id, gv) Hi)) | exact Hs0 | exact Hs]);
  split; [unfold Mem.valid_block; rewrite Enb2; exact Hv1 | split; [eapply (osr_mem_store_no_blk b0 Mptr m1 (lsb_curcmd sb) 0 (Vptr bc2 (Ptrofs.add oc2 (Ptrofs.repr (Int.unsigned sz)))) _ Hm1 (not_eq_sym Hb_cmd_ne) Hst2) | intro Hn; assert (Hne_cc0 : b0 <> lsb_curcmd sb) by (eapply Genv.global_addresses_distinct; [intro E; apply Hn; left; exact (eq_sym E) | exact Hs0 | exact (proj1 Hsb)]); exact (Mem.unchanged_on_trans (fun b _ => b = b0) m m1 m' (Hu1 (fun Hin => Hn (or_intror Hin))) (Mem.unchanged_on_implies (fun b _ => b <> lsb_curcmd sb) (fun b _ => b = b0) m1 m' Hu_cc (fun bx _ E _ => eq_ind_r (fun z => z <> lsb_curcmd sb) Hne_cc0 E)))]].
Qed.
