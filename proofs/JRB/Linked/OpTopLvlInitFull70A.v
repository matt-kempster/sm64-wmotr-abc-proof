  (* OpTopLvlInitFull70A.v -- LvlUpdExtInv, 70-TU init_mem, DMA/save, audits *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file math_util area surface_collision
  level_script interaction level_main_scripts level_update game_init debug main.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFile40OnFull70
  OpUnified0xAInvariant OpTopActionClosureRawA.
Local Open Scope Z_scope.

(* 1. Extended Global Blocks & Record-Independent Invariants *)
Record LvlUpdExtBlocks : Type := mkLvlUpdExtBlocks {
  lb_mode : block; lb_demo : block; lb_curarea : block; lb_wdest : block;
  lb_tupd : block; lb_ttmr : block; lb_spawn0 : block; lb_dbgsel : block;
  lb_cred : block; lb_menu : block; lb_dbgtxt : block; lb_dwop : block;
  lb_basic : block; lb_hud : block
}.
Definition LvlUpdExtBlocksMatch (ge : genv) (lg : LvlUpdExtBlocks) : Prop :=
  Genv.find_symbol ge level_update._sCurrPlayMode = Some (lb_mode lg) /\
  Genv.find_symbol ge level_update._gCurrDemoInput = Some (lb_demo lg) /\
  Genv.find_symbol ge level_update._gCurrentArea = Some (lb_curarea lg) /\
  Genv.find_symbol ge level_update._sWarpDest = Some (lb_wdest lg) /\
  Genv.find_symbol ge level_update._sTransitionUpdate = Some (lb_tupd lg) /\
  Genv.find_symbol ge level_update._sTransitionTimer = Some (lb_ttmr lg) /\
  Genv.find_symbol ge level_update._gPlayerSpawnInfos = Some (lb_spawn0 lg) /\
  Genv.find_symbol ge debug._gDebugLevelSelect = Some (lb_dbgsel lg) /\
  Genv.find_symbol ge level_update._gCurrCreditsEntry = Some (lb_cred lg) /\
  Genv.find_symbol ge level_update._gMenuOptSelectIndex = Some (lb_menu lg) /\
  Genv.find_symbol ge game_init._gShowDebugText = Some (lb_dbgtxt lg) /\
  Genv.find_symbol ge level_update._sDelayedWarpOp = Some (lb_dwop lg) /\
  Genv.find_symbol ge level_update._basic_update = Some (lb_basic lg) /\
  Genv.find_symbol ge level_update._gHudDisplay = Some (lb_hud lg).

Definition is_valid_play_mode (m : int) : Prop :=
  let z := Int.signed m in z = 0 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5.
Definition is_valid_tupd (lg : LvlUpdExtBlocks) (v : val) : Prop :=
  v = Vint Int.zero \/ v = Vint (Int.repr (-1)) \/ v = Vptr (lb_basic lg) Ptrofs.zero.

Record LvlUpdExtInv (b_save b_ctrl : block) (lg : LvlUpdExtBlocks) (m : mem) : Prop := {
  lui_mode_ok : exists mode, Mem.load Mint16signed m (lb_mode lg) 0 = Some (Vint mode) /\ is_valid_play_mode mode;
  lui_demo_null : Mem.load Mptr m (lb_demo lg) 0 = Some (Vint Int.zero);
  lui_dbgtxt_zero : Mem.load Mint8signed m (lb_dbgtxt lg) 0 = Some (Vint Int.zero);
  lui_dbgsel_zero : Mem.load Mint8signed m (lb_dbgsel lg) 0 = Some (Vint Int.zero);
  lui_cred_null : Mem.load Mptr m (lb_cred lg) 0 = Some (Vint Int.zero);
  lui_dwop_nocred : exists op, Mem.load Mint16signed m (lb_dwop lg) 0 = Some (Vint op) /\ Int.signed op <> 23 /\ Int.signed op <> 24;
  lui_tupd_ok : exists vtu, Mem.load Mptr m (lb_tupd lg) 0 = Some vtu /\ is_valid_tupd lg vtu;
  lui_ttmr_ok : exists tmr, Mem.load Mint16signed m (lb_ttmr lg) 0 = Some (Vint tmr);
  lui_curarea_ok : exists va, Mem.load Mptr m (lb_curarea lg) 0 = Some va /\
    (va = Vint Int.zero \/ exists ba oa, va = Vptr ba oa /\ ba <> b_save /\ ba <> b_ctrl);
  lui_wdest_ok : exists wt wl wa wn,
    Mem.load Mint8unsigned m (lb_wdest lg) 0 = Some (Vint wt) /\
    Mem.load Mint8unsigned m (lb_wdest lg) 1 = Some (Vint wl) /\
    Mem.load Mint8unsigned m (lb_wdest lg) 2 = Some (Vint wa) /\
    Mem.load Mint8unsigned m (lb_wdest lg) 3 = Some (Vint wn) /\
    (Int.unsigned wt <> 0 -> Int.unsigned wl = 12 -> Int.unsigned wa = 1 -> Int.unsigned wn = 10);
  lui_spawn0_ok : exists ai, Mem.load Mint8signed m (lb_spawn0 lg) 12 = Some (Vint ai);
  lui_menu_ok : exists mo, Mem.load Mint16signed m (lb_menu lg) 0 = Some (Vint mo);
  lui_z4_vb : Mem.valid_block m (lb_dbgtxt lg) /\ Mem.valid_block m (lb_dbgsel lg) /\
    Mem.valid_block m (lb_cred lg) /\ Mem.valid_block m (lb_demo lg);
  lui_z4_nb : spec_mem_no_blk (lb_dbgtxt lg) m /\ spec_mem_no_blk (lb_dbgsel lg) m /\
    spec_mem_no_blk (lb_cred lg) m /\ spec_mem_no_blk (lb_demo lg) m
}.

Definition lu_bounds_inv (b_sfn b_crs b_lvl b_area b_camcoll b_bm b_ctrl : block) (m : mem) : Prop :=
  (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) /\
  (exists crs lvl, Mem.load Mint16signed m b_crs 0 = Some (Vint crs) /\
     Mem.load Mint16signed m b_lvl 0 = Some (Vint lvl) /\
     0 <= Int.signed crs <= 25 /\ (Int.signed crs = 3 <-> Int.signed lvl = 12)) /\
  Mem.load Mint8signed m b_camcoll 0 = Some (Vint Int.zero) /\
  (forall area_idx, Mem.load Mint16signed m b_area 0 = Some (Vint area_idx) ->
     Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) ->
     Mem.load Mptr m b_bm 156 = Some (Vptr b_ctrl Ptrofs.zero)).

Definition lu_a1_active_inv (b_crs b_area b_bm b_pool b_ctrl b_save : block) (m : mem) : Prop :=
  Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) ->
  Mem.load Mint16signed m b_area 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m b_bm 12 = Some (Vint act) /\ R_noA_JRB_ext act) /\
  (exists py, Mem.load Mfloat32 m b_bm 64 = Some (Vsingle py) /\
     Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) /\
  (exists bmobj_p omobj istat,
     Mem.load Mptr m b_bm 136 = Some (Vptr bmobj_p omobj) /\
     bmobj_p = b_pool /\ bmobj_p <> b_bm /\ bmobj_p <> b_ctrl /\ bmobj_p <> b_save /\
     Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\
     Int.and istat (Int.repr 19) = Int.zero) /\
  (exists s : JRBUnifiedState, us_mem s = m /\
     (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
        jrb_unified_invariant b_bm b_save (112 * fi + 56 * cp + 14) s)).

Record LvlUpdGlobalInv (b_save b_ctrl : block) (lg : LvlUpdExtBlocks) (CoreInv : mem -> Prop) (m : mem) : Prop := {
  lgi_core : CoreInv m; lgi_ext : LvlUpdExtInv b_save b_ctrl lg m
}.

(* 2. Generalized 70-TU `Init_space k` & `Init_int32 0` Resolution *)
Local Lemma lu_link_chain_space_k : forall id0 sz l p lp,
  tu_gvar_space_or_ext id0 sz p = true -> forallb (tu_gvar_space_or_ext id0 sz) l = true ->
  link_chain p l = Some lp -> tu_gvar_space_or_ext id0 sz lp = true.
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog Linker_def Linker_vardef Linker_varinit.
  assert (Hstep : forall id0 sz (p1 p2 p : Clight.program),
    tu_gvar_space_or_ext id0 sz p1 = true -> tu_gvar_space_or_ext id0 sz p2 = true ->
    link p1 p2 = Some p -> tu_gvar_space_or_ext id0 sz p = true).
  { intros id0 sz p1 p2 p H1 H2 Hlk.
    assert (D : forall q, tu_gvar_space_or_ext id0 sz q = true -> forall gd, (prog_defmap q) ! id0 = Some gd ->
      match gd with Gvar gv => match gvar_init gv with [] => true | [Init_space s] => Z.eqb s sz | _ => false end | _ => false end = true)
      by (intros q Hq gd Hg; pose proof (in_prog_defmap _ _ Hg) as Hin; unfold tu_gvar_space_or_ext in Hq;
          rewrite forallb_forall in Hq; specialize (Hq _ Hin); cbn in Hq; rewrite Pos.eqb_refl in Hq; exact Hq).
    unfold tu_gvar_space_or_ext; apply forallb_forall; intros [id gd] Hin.
    destruct (Pos.eqb_spec id id0) as [-> | _]; [| reflexivity].
    unfold link in Hlk; cbn in Hlk; unfold Ctypes.link_program in Hlk.
    repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end.
    inv Hlk; match goal with Ho : link _ _ = Some _ |- _ =>
      unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
      inv Ho; cbn [prog_defs AST.prog_defs program_of_program] in Hin;
      apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity end.
    unfold link_prog_merge in Hin; destruct ((prog_defmap p1) ! id0) as [g1|] eqn:E1; destruct ((prog_defmap p2) ! id0) as [g2|] eqn:E2; cbn in Hin; try discriminate.
    - pose proof (D p1 H1 _ E1) as Q1; pose proof (D p2 H2 _ E2) as Q2.
      destruct g1 as [| v1]; [discriminate Q1 |]; destruct g2 as [| v2]; [discriminate Q2 |].
      unfold link_def, link, Linker_vardef, link_vardef in Hin; destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
      destruct (link (gvar_init v1) (gvar_init v2)) as [init|] eqn:Ei; [| discriminate].
      destruct (eqb (gvar_readonly v1) (gvar_readonly v2) && eqb (gvar_volatile v1) (gvar_volatile v2)); [inv Hin | discriminate].
      cbn in Q1, Q2 |- *; unfold link, Linker_varinit, link_varinit in Ei.
      destruct (gvar_init v1) as [| [| | | | | | |] [|]]; try discriminate Q1; destruct (gvar_init v2) as [| [| | | | | | |] [|]]; try discriminate Q2;
        cbn in Ei, Q1, Q2; repeat (match goal with H : context [if ?c then _ else _] |- _ => destruct c end; try discriminate Ei);
        inv Ei; cbn; try exact Q1; try exact Q2; reflexivity.
    - inv Hin; exact (D p1 H1 _ E1). - inv Hin; exact (D p2 H2 _ E2). }
  intros id0 sz; induction l as [| q l' IH]; intros p lp Hp Hl Hch; cbn [forallb link_chain] in Hl, Hch; [inv Hch; exact Hp |].
  apply andb_true_iff in Hl as [Hq Hl']; destruct (link p q) as [pq|] eqn:Hpq; [| discriminate Hch]; exact (IH pq lp (Hstep id0 sz p q pq Hp Hq Hpq) Hl' Hch).
Qed.

Local Lemma lu_resolves_gvar_space_k : forall (tu lp : Clight.program) id sz gv,
  0 <= sz -> jrb_linked_full_70 lp -> forallb (tu_gvar_space_or_ext id sz) jrb_full_70_tus = true ->
  linkorder tu lp -> (prog_defmap tu) ! id = Some (Gvar gv) -> gvar_init gv = [Init_space sz] ->
  exists b gv', Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_var_info (globalenv lp) b = Some gv' /\
    gvar_init gv' = [Init_space sz] /\ gvar_volatile gv' = gvar_volatile gv.
Proof.
  Local Transparent Linker_vardef Linker_varinit.
  intros tu lp id sz gv Hsz H70 Hall [LO_ast _] Hdm Hgi; rewrite forallb_forall in Hall.
  assert (Hlp_ok : tu_gvar_space_or_ext id sz lp = true)
    by (apply (lu_link_chain_space_k id sz (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp);
        [exact (Hall mario.prog (or_introl eq_refl)) | apply forallb_forall; intros q Hq; exact (Hall q (or_intror Hq)) | exact H70]).
  destruct (prog_defmap_linkorder _ _ _ _ LO_ast Hdm) as (gd' & Hlp & Hlg); inversion Hlg as [| ? gv' Hgv]; subst.
  destruct (Genv.find_def_symbol (program_of_program lp) id (Gvar gv')) as [Hfd _]; destruct (Hfd Hlp) as (b & Hsym & Hdef).
  exists b, gv'; split; [exact Hsym | split; [exact (proj2 (Genv.find_var_info_iff (globalenv lp) b gv') Hdef) |]].
  pose proof (in_prog_defmap _ _ Hlp) as Hin; unfold tu_gvar_space_or_ext in Hlp_ok; rewrite forallb_forall in Hlp_ok.
  specialize (Hlp_ok _ Hin); cbn in Hlp_ok; rewrite Pos.eqb_refl in Hlp_ok.
  destruct Hgv as [? ? i1 i2 ? ? _ Hi]; cbn in Hgi, Hlp_ok |- *; split; [| reflexivity].
  rewrite Hgi in Hi; inversion Hi; subst; [reflexivity |].
  destruct i2 as [| [| | | | | | |] [|]]; try contradiction; try discriminate Hlp_ok;
    cbn [init_data_list_size init_data_size] in *; apply Z.eqb_eq in Hlp_ok; f_equal; f_equal; lia.
Qed.

Local Lemma lu_link_chain_norepet : forall lp, jrb_linked_full_70 lp -> list_norepet (prog_defs_names lp).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  assert (Hnr : forall p1 p2 p : Clight.program, link p1 p2 = Some p -> list_norepet (prog_defs_names p))
    by (intros p1 p2 p H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
        repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
        inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
        lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
          clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
          repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
          inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end).
  assert (Hch : forall l p lp, l <> [] -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp))
    by (induction l as [| q r IH]; intros p lp Hne Hc; [contradiction |]; cbn [link_chain] in Hc;
        destruct (link p q) as [pq|] eqn:Hpq; [| discriminate]; destruct r; [inv Hc; exact (Hnr _ _ _ Hpq) | exact (IH _ _ ltac:(discriminate) Hc)]).
  intros lp H70; unfold jrb_linked_full_70 in H70; exact (Hch (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp ltac:(intro E; apply (f_equal (@List.length Clight.program)) in E; rewrite !app_length in E; cbn in E; lia) H70).
Qed.

Local Lemma lu_load_init_space_zeros : forall (lp : Clight.program) m_init b (gv : globvar type) sz,
  Genv.init_mem (program_of_program lp) = Some m_init -> Genv.find_var_info (globalenv lp) b = Some gv ->
  gvar_init gv = [Init_space sz] -> gvar_volatile gv = false -> 0 <= sz ->
  Mem.loadbytes m_init b 0 sz = Some (repeat (Byte Byte.zero) (Z.to_nat sz)).
Proof.
  intros lp m_init b gv sz Hinit Hvi Hgi Hnv Hsz.
  pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as [_ [_ [_ Hlb]]].
  specialize (Hlb Hnv); rewrite Hgi in Hlb; cbn [init_data_list_size init_data_size] in Hlb.
  rewrite Z.max_l in Hlb by lia; rewrite Z.add_0_r in Hlb.
  cbn [Genv.bytes_of_init_data_list Genv.bytes_of_init_data] in Hlb; rewrite app_nil_r in Hlb; exact Hlb.
Qed.

Local Lemma lu_load_space_slice_zero : forall m b sz ch ofs,
  Mem.loadbytes m b 0 sz = Some (repeat (Byte Byte.zero) (Z.to_nat sz)) ->
  0 <= ofs -> ofs + size_chunk ch <= sz -> (align_chunk ch | ofs) ->
  decode_val ch (repeat (Byte Byte.zero) (Z.to_nat (size_chunk ch))) = Vint Int.zero ->
  Mem.load ch m b ofs = Some (Vint Int.zero).
Proof.
  intros m b sz ch ofs Hlb Ho Hhi Hal Hdec; pose proof (size_chunk_pos ch) as Hsp.
  assert (Hlb1 : Mem.loadbytes m b 0 (ofs + (sz - ofs)) = Some (repeat (Byte Byte.zero) (Z.to_nat sz)))
    by (replace (ofs + (sz - ofs)) with sz by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ ofs (sz - ofs) _ Hlb1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & E1).
  assert (Hlb2 : Mem.loadbytes m b ofs (size_chunk ch + (sz - ofs - size_chunk ch)) = Some b2)
    by (replace (size_chunk ch + (sz - ofs - size_chunk ch)) with (sz - ofs) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ (size_chunk ch) (sz - ofs - size_chunk ch) _ Hlb2 ltac:(lia) ltac:(lia)) as (bm & b3 & Hbm & _ & E2).
  assert (Hrep : bm = repeat (Byte Byte.zero) (Z.to_nat (size_chunk ch))).
  { assert (Hnr : forall (A : Type) (x d : A) n k, (k < n)%nat -> nth k (repeat x n) d = x)
      by (intros A x d; induction n; intros k Hk; [lia | destruct k; [reflexivity | exact (IHn k ltac:(lia))]]).
    apply nth_ext with (d := Undef) (d' := Undef); [rewrite (Mem.loadbytes_length _ _ _ _ _ Hbm), repeat_length; reflexivity |].
    intros k Hk; rewrite (Mem.loadbytes_length _ _ _ _ _ Hbm) in Hk; pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as Lb1.
    assert (Ek : nth k bm Undef = nth (Z.to_nat ofs + k) (repeat (Byte Byte.zero) (Z.to_nat sz)) Undef)
      by (rewrite E1, E2, app_nth2 by (rewrite Lb1; lia); rewrite app_nth1 by (rewrite (Mem.loadbytes_length _ _ _ _ _ Hbm); lia); rewrite Lb1; f_equal; lia).
    rewrite Ek, !Hnr by lia; reflexivity. }
  subst bm; pose proof (Mem.loadbytes_load ch m b ofs _ Hbm Hal) as Hl; rewrite Hdec in Hl; exact Hl.
Qed.

Local Lemma lu_load_init_int32_zero_mptr : forall (lp : Clight.program) m_init b (gv : globvar type),
  Genv.init_mem (program_of_program lp) = Some m_init -> Genv.find_var_info (globalenv lp) b = Some gv ->
  gvar_init gv = [Init_int32 Int.zero] -> gvar_volatile gv = false -> Mem.load Mptr m_init b 0 = Some (Vint Int.zero).
Proof.
  intros lp m_init b gv Hinit Hvi Hgi Hnv; pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as [_ [_ [Hld _]]].
  specialize (Hld Hnv); rewrite Hgi in Hld; cbn [Genv.load_store_init_data] in Hld; exact (proj1 Hld).
Qed.

Local Lemma lu_load_init_int8_zero : forall (lp : Clight.program) m_init b (gv : globvar type),
  Genv.init_mem (program_of_program lp) = Some m_init -> Genv.find_var_info (globalenv lp) b = Some gv ->
  gvar_init gv = [Init_int8 Int.zero] -> gvar_volatile gv = false -> Mem.load Mint8signed m_init b 0 = Some (Vint Int.zero).
Proof.
  intros lp m_init b gv Hinit Hvi Hgi Hnv; pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as [_ [_ [Hld _]]].
  specialize (Hld Hnv); rewrite Hgi in Hld; cbn [Genv.load_store_init_data] in Hld; destruct Hld as [Hl _].
  pose proof (Mem.load_int8_signed_unsigned m_init b 0) as Hsu; rewrite Hl in Hsu; exact Hsu.
Qed.
Local Definition lu_space_specs : list (ident * Z) :=
  [(level_update._sCurrPlayMode, 2); (level_update._sTransitionTimer, 2);
   (level_update._sTransitionUpdate, 4); (level_update._sWarpDest, 8);
   (level_update._sDelayedWarpOp, 2); (area._gPlayerSpawnInfos, 32);
   (area._gMenuOptSelectIndex, 2)].
Lemma full70_lu_space_globals_ok :
  forallb (fun '(id, sz) => forallb (tu_gvar_space_or_ext id sz) jrb_full_70_tus) lu_space_specs = true.
Proof. vm_compute; reflexivity. Qed.

Local Ltac lu_in_70 :=
  unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; apply in_or_app; left;
  repeat lazymatch goal with |- In ?x (?y :: ?tl) => first [constr_eq x y; apply in_eq | apply in_cons] end.
Local Ltac lu_in_ng37 :=
  unfold jrb_full_70_tus, jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; left; apply in_or_app; right; cbn [map snd];
  repeat lazymatch goal with |- In ?x (?y :: ?tl) => first [constr_eq x y; apply in_eq | apply in_cons] end.
Local Ltac lu_res_sp H70 Hsp LO tu id sz gv b gv' S V G N :=
  destruct (lu_resolves_gvar_space_k tu _ id sz gv ltac:(lia) H70 (Hsp (_, _) ltac:(simpl; tauto)) LO ltac:(vm_compute; reflexivity) eq_refl)
    as (b & gv' & S & V & G & N).
Local Ltac lu_ld0 ch ofs Zs :=
  exact (lu_load_space_slice_zero _ _ _ ch ofs Zs ltac:(lia) ltac:(unfold Mptr; cbn [size_chunk Archi.ptr64]; lia)
           ltac:(unfold Mptr; cbn [align_chunk Archi.ptr64]; apply Z.mod_divide; [lia | reflexivity]) ltac:(vm_compute; reflexivity)).

(* 3. Concrete 70-TU `Genv.init_mem` Proof for `LvlUpdExtInv` *)
Theorem full70_init_mem_ext_inv :
  forall lp b_save b_ctrl m_init,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    exists lg : LvlUpdExtBlocks, LvlUpdExtBlocksMatch (globalenv lp) lg /\ LvlUpdExtInv b_save b_ctrl lg m_init.
Proof.
  intros lp b_save b_ctrl m_init H70 Hinit.
  pose proof (lu_link_chain_norepet lp H70) as Hnr; pose proof full70_lu_space_globals_ok as Hsp; rewrite forallb_forall in Hsp.
  assert (LO_lu : linkorder level_update.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | lu_in_70]);
  assert (LO_ar : linkorder area.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | lu_in_70]);
  assert (LO_gi : linkorder game_init.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | lu_in_ng37]);
  assert (LO_mn : linkorder main.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | lu_in_ng37]).
  lu_res_sp H70 Hsp LO_lu level_update.prog level_update._sCurrPlayMode 2 level_update.v_sCurrPlayMode b_mode gv_m Smode Vim Gim Nvm;
  lu_res_sp H70 Hsp LO_lu level_update.prog level_update._sTransitionTimer 2 level_update.v_sTransitionTimer b_ttmr gv_tt Sttmr Vitt Gitt Nvtt;
  lu_res_sp H70 Hsp LO_lu level_update.prog level_update._sTransitionUpdate 4 level_update.v_sTransitionUpdate b_tupd gv_tu Stupd Vitu Gitu Nvtu;
  lu_res_sp H70 Hsp LO_lu level_update.prog level_update._sWarpDest 8 level_update.v_sWarpDest b_wdest gv_w Swdest Viw Giw Nvw;
  lu_res_sp H70 Hsp LO_lu level_update.prog level_update._sDelayedWarpOp 2 level_update.v_sDelayedWarpOp b_dwop gv_dw Sdwop Vidw Gidw Nvdw;
  lu_res_sp H70 Hsp LO_ar area.prog area._gPlayerSpawnInfos 32 area.v_gPlayerSpawnInfos b_spawn0 gv_sp Ssp0 Visp Gisp Nvsp;
  lu_res_sp H70 Hsp LO_ar area.prog area._gMenuOptSelectIndex 2 area.v_gMenuOptSelectIndex b_menu gv_mn Smenu Vimn Gimn Nvmn.
  Local Ltac lu_def_res tu id gv Hnr LO b gv' S V G N := destruct (lo_resolves_gvar_init_def tu _ id gv Hnr LO ltac:(vm_compute; reflexivity) ltac:(discriminate) ltac:(intros ? H; discriminate H)) as (b & gv' & S & V & G & N).
  lu_def_res main.prog main._gShowDebugText main.v_gShowDebugText Hnr LO_mn b_dbgtxt gv_dt Sdt Vidt Gidt Nvdt;
  lu_def_res main.prog main._gDebugLevelSelect main.v_gDebugLevelSelect Hnr LO_mn b_dbgsel gv_ds Sds Vids Gids Nvds;
  lu_def_res game_init.prog game_init._gCurrDemoInput game_init.v_gCurrDemoInput Hnr LO_gi b_demo gv_dm Sdemo Vidm Gidm Nvdm;
  lu_def_res area.prog area._gCurrentArea area.v_gCurrentArea Hnr LO_ar b_ca gv_ca Sca Vica Gica Nvca;
  lu_def_res area.prog area._gCurrCreditsEntry area.v_gCurrCreditsEntry Hnr LO_ar b_cr gv_cr Scr Vicr Gicr Nvcr;
  destruct (lo_resolves_symbol level_update.prog lp level_update._basic_update (Gfun (Internal level_update.f_basic_update)) LO_lu ltac:(vm_compute; reflexivity)) as [b_basic Sbas];
  destruct (lo_resolves_symbol level_update.prog lp level_update._gHudDisplay (Gvar level_update.v_gHudDisplay) LO_lu ltac:(vm_compute; reflexivity)) as [b_hud Shud].
  pose proof full70_ro4_and_z4_no_init_addrof as Hna; rewrite forallb_forall in Hna;
  destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init game_init._gShowDebugText b_dbgtxt H70 (Hna _ ltac:(simpl; tauto)) Sdt Hinit) as [Vdt Ndt];
  destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init debug._gDebugLevelSelect b_dbgsel H70 (Hna _ ltac:(simpl; tauto)) Sds Hinit) as [Vds Nds];
  destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init level_update._gCurrCreditsEntry b_cr H70 (Hna _ ltac:(simpl; tauto)) Scr Hinit) as [Vcr Ncr];
  destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init level_update._gCurrDemoInput b_demo H70 (Hna _ ltac:(simpl; tauto)) Sdemo Hinit) as [Vdm Ndm];
  pose proof (lu_load_init_space_zeros _ _ _ _ 2 Hinit Vim Gim Nvm ltac:(lia)) as Zm; pose proof (lu_load_init_space_zeros _ _ _ _ 2 Hinit Vitt Gitt Nvtt ltac:(lia)) as Ztt;
  pose proof (lu_load_init_space_zeros _ _ _ _ 4 Hinit Vitu Gitu Nvtu ltac:(lia)) as Ztu; pose proof (lu_load_init_space_zeros _ _ _ _ 8 Hinit Viw Giw Nvw ltac:(lia)) as Zw;
  pose proof (lu_load_init_space_zeros _ _ _ _ 2 Hinit Vidw Gidw Nvdw ltac:(lia)) as Zdw; pose proof (lu_load_init_space_zeros _ _ _ _ 32 Hinit Visp Gisp Nvsp ltac:(lia)) as Zsp;
  pose proof (lu_load_init_space_zeros _ _ _ _ 2 Hinit Vimn Gimn Nvmn ltac:(lia)) as Zmn.
  exists (mkLvlUpdExtBlocks b_mode b_demo b_ca b_wdest b_tupd b_ttmr b_spawn0 b_dbgsel b_cr b_menu b_dbgtxt b_dwop b_basic b_hud).
  split; [repeat split; assumption | constructor; cbn].
  - exists Int.zero; split; [lu_ld0 Mint16signed 0 Zm | left; reflexivity].
  - exact (lu_load_init_int32_zero_mptr _ _ _ _ Hinit Vidm Gidm Nvdm).
  - exact (lu_load_init_int8_zero _ _ _ _ Hinit Vidt Gidt Nvdt).
  - exact (lu_load_init_int8_zero _ _ _ _ Hinit Vids Gids Nvds).
  - exact (lu_load_init_int32_zero_mptr _ _ _ _ Hinit Vicr Gicr Nvcr).
  - exists Int.zero; split; [lu_ld0 Mint16signed 0 Zdw | split; change (Int.signed Int.zero) with 0; lia].
  - exists (Vint Int.zero); split; [lu_ld0 Mptr 0 Ztu | left; reflexivity]. - exists Int.zero; lu_ld0 Mint16signed 0 Ztt.
  - exists (Vint Int.zero); split; [exact (lu_load_init_int32_zero_mptr _ _ _ _ Hinit Vica Gica Nvca) | left; reflexivity].
  - exists Int.zero, Int.zero, Int.zero, Int.zero; repeat split; try (lu_ld0 Mint8unsigned 0 Zw); try (lu_ld0 Mint8unsigned 1 Zw); try (lu_ld0 Mint8unsigned 2 Zw); try (lu_ld0 Mint8unsigned 3 Zw); intro Hz; exfalso; exact (Hz eq_refl).
  - exists Int.zero; lu_ld0 Mint8signed 12 Zsp.
  - exists Int.zero; lu_ld0 Mint16signed 0 Zmn. - exact (conj Vdt (conj Vds (conj Vcr Vdm))). - exact (conj Ndt (conj Nds (conj Ncr Ndm))).
Qed.

(* 4. Preservation Under Controller DMA & `save_file_erase` / `save_file_copy` *)
Lemma lvl_upd_ctrl_dma_preserves_ext_inv :
  forall (ge : genv) b_save b_ctrl lg m m_in,
    Genv.find_symbol ge mario._gControllers = Some b_ctrl -> LvlUpdExtBlocksMatch ge lg ->
    Mem.unchanged_on (fun b _ => b <> b_ctrl) m m_in -> Mem.nextblock m_in = Mem.nextblock m ->
    (forall ofs bs, Mem.loadbytes m_in b_ctrl ofs 1 = Some bs -> Mem.loadbytes m b_ctrl ofs 1 <> Some bs -> exists by0 : byte, bs = [Byte by0]) ->
    LvlUpdExtInv b_save b_ctrl lg m -> LvlUpdExtInv b_save b_ctrl lg m_in.
Proof.
  intros ge b_save b_ctrl lg m m_in Sctrl Hm Hu Enb Hdiff Hi.
  destruct Hm as (Sm & Sdm & Sca & Swd & Stu & Stt & Ssp & Sds & Scr & Smn & Sdt & Sdw & _).
  assert (Hne : forall id b, Genv.find_symbol ge id = Some b -> id <> mario._gControllers -> b <> b_ctrl)
    by (intros id b Hs Hid; eapply Genv.global_addresses_distinct; [exact Hid | exact Hs | exact Sctrl]).
  assert (Hld : forall ch b o v, b <> b_ctrl -> Mem.load ch m b o = Some v -> Mem.load ch m_in b o = Some v)
    by (intros ch b o v Hnb Hl; eapply Mem.load_unchanged_on; [exact Hu | intros; exact Hnb | exact Hl]).
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m_in b)
    by (intros b Hv; unfold Mem.valid_block; rewrite Enb; exact Hv).
  assert (Hnb : forall b0, b0 <> b_ctrl -> spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m_in).
  { intros b0 Hne0 Hnb0 b o n bs mv Hlb Hin; destruct (In_nth bs mv Undef Hin) as (k & Hk & <-); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
    assert (Hsp1 : Mem.loadbytes m_in b o (Z.of_nat k + (n - Z.of_nat k)) = Some bs) by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
    destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hsp1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & E1).
    assert (Hsp2 : Mem.loadbytes m_in b (o + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2) by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
    destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hsp2 ltac:(lia) ltac:(lia)) as (bm & b3 & Hbm & _ & E2).
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
    destruct bm as [| m0 [|]]; cbn in Lm; try lia.
    replace (nth k bs Undef) with m0 by (rewrite E1, E2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity).
    destruct (peq b b_ctrl) as [-> | Hnb'].
    - destruct (classic (Mem.loadbytes m b_ctrl (o + Z.of_nat k) 1 = Some [m0])) as [Hs | Hd];
        [exact (Hnb0 _ _ _ _ _ Hs (or_introl eq_refl)) | destruct (Hdiff _ _ Hbm Hd) as [by0 E0]; inv E0; exact I].
    - assert (Hrp' : Mem.range_perm m_in b (o + Z.of_nat k) (o + Z.of_nat k + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hbm).
      assert (Hv0 : Mem.valid_block m b) by (unfold Mem.valid_block; rewrite <- Enb; exact (Mem.perm_valid_block _ _ _ _ _ (Hrp' (o + Z.of_nat k) ltac:(lia)))).
      assert (Hrp : Mem.range_perm m b (o + Z.of_nat k) (o + Z.of_nat k + 1) Cur Readable)
        by (intros x Hx; replace x with (o + Z.of_nat k) by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b _ Cur Readable Hnb' Hv0) (Hrp' (o + Z.of_nat k) ltac:(lia)))).
      destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs0 Hlb0].
      assert (Hlb0' : Mem.loadbytes m_in b (o + Z.of_nat k) 1 = Some bs0) by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros; exact Hnb' | exact Hlb0]).
      rewrite Hbm in Hlb0'; inv Hlb0'; exact (Hnb0 _ _ _ _ _ Hlb0 (or_introl eq_refl)). }
  Local Ltac ne_c Hne S := exact (Hne _ _ S ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)).
  assert (Hdt : lb_dbgtxt lg <> b_ctrl) by ne_c Hne Sdt; assert (Hds : lb_dbgsel lg <> b_ctrl) by ne_c Hne Sds.
  assert (Hcr : lb_cred lg <> b_ctrl) by ne_c Hne Scr; assert (Hdm : lb_demo lg <> b_ctrl) by ne_c Hne Sdm.
  destruct Hi as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor.
  - destruct I1 as (md & Hl & Hp); exists md; split; [exact (Hld _ _ _ _ (Hne _ _ Sm ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl) | exact Hp].
  - exact (Hld _ _ _ _ Hdm I2). - exact (Hld _ _ _ _ Hdt I3). - exact (Hld _ _ _ _ Hds I4). - exact (Hld _ _ _ _ Hcr I5).
  - destruct I6 as (op & Hl & Hp); exists op; split; [exact (Hld _ _ _ _ (Hne _ _ Sdw ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl) | exact Hp].
  - destruct I7 as (v & Hl & Hp); exists v; split; [exact (Hld _ _ _ _ (Hne _ _ Stu ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl) | exact Hp].
  - destruct I8 as (t & Hl); exists t; exact (Hld _ _ _ _ (Hne _ _ Stt ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl). - destruct I9 as (v & Hl & Hp); exists v; split; [exact (Hld _ _ _ _ (Hne _ _ Sca ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl) | exact Hp].
  - destruct I10 as (wt & wl & wa & wn & L0 & L1 & L2 & L3 & Hp); pose proof (Hne _ _ Swd ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) as Hw; exists wt, wl, wa, wn; exact (conj (Hld _ _ _ _ Hw L0) (conj (Hld _ _ _ _ Hw L1) (conj (Hld _ _ _ _ Hw L2) (conj (Hld _ _ _ _ Hw L3) Hp)))).
  - destruct I11 as (a & Hl); exists a; exact (Hld _ _ _ _ (Hne _ _ Ssp ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl). - destruct I12 as (o & Hl); exists o; exact (Hld _ _ _ _ (Hne _ _ Smn ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)) Hl).
  - exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))). - exact (conj (Hnb _ Hdt N1) (conj (Hnb _ Hds N2) (conj (Hnb _ Hcr N3) (Hnb _ Hdm N4)))).
Qed.

Lemma lvl_upd_save_erase_copy_preserves_ext_inv :
  forall lp b_save b_ctrl bm b_pool lg m_in m' eep eep' t vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save -> LvlUpdExtBlocksMatch (globalenv lp) lg ->
    Mem.valid_block m_in b_save -> spec_all4_jrb_star3_bit0 b_save m_in ->
    spec_eeprom_jrb_star3_bit0 eep -> spec_eeprom_trace eep t eep' ->
    (forall id b, Genv.find_symbol (globalenv lp) id = Some b -> Mem.valid_block m_in b) ->
    LvlUpdExtInv b_save b_ctrl lg m_in ->
    ((exists fi : int, 0 <= Int.signed fi < 4 /\ eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_erase) [Vint fi] t m' vres) \/
     (exists src dst : int, 0 <= Int.signed src < 4 /\ 0 <= Int.signed dst < 4 /\ eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_copy) [Vint src; Vint dst] t m' vres)) ->
    LvlUpdExtInv b_save b_ctrl lg m' /\ spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep'.
Proof.
  intros lp b_save b_ctrl bm b_pool lg m_in m' eep eep' t vres H70 Habi Ssv Hm Vsv Hst Hep Htr Hvbs Hi Hcase.
  destruct (jrb_full70_find_save_globals lp H70) as (_ & (b_sfm & Ssfm) & (b_mmm & Smmm) & _).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2)
    by (intros; eapply Genv.global_addresses_distinct; eassumption).
  Local Ltac lu_sf_ne := apply Pos.eqb_neq; vm_compute; reflexivity.
  pose proof (op_full70_erase_copy_preserves_sf70 lp b_save b_sfm b_mmm bm b_pool m_in m' eep eep' t vres H70 Habi (Hne _ _ _ _ Ssfm Ssv ltac:(lu_sf_ne)) (Hne _ _ _ _ Smmm Ssv ltac:(lu_sf_ne)) Vsv Ssv Ssfm Smmm Hst Hep Htr Hcase) as Hsf70.
  assert (Hld : forall id b ch o, Genv.find_symbol (globalenv lp) id = Some b -> id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> id <> save_file._gMainMenuDataModified -> Mem.load ch m' b o = Mem.load ch m_in b o)
    by (intros id b ch o Hs H1 H2 H3; eapply sf70_load_unchanged_both; [exact Hsf70 | exact (Hne _ _ _ _ Hs Ssv H1) | exact (Hne _ _ _ _ Hs Ssfm H2) | exact (Hne _ _ _ _ Hs Smmm H3) | exact (Hvbs _ _ Hs)]).
  assert (Hvb : forall b, Mem.valid_block m_in b -> Mem.valid_block m' b) by (intros b Hv; exact (Plt_Ple_trans _ _ _ Hv (sfi_ple _ _ _ _ _ _ Hsf70))).
  destruct Hm as (Sm & Sdm & Sca & Swd & Stu & Stt & Ssp & Sds & Scr & Smn & Sdt & Sdw & _); destruct Hi as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]].
  Local Ltac lu_sf Hld Hs := rewrite (Hld _ _ _ _ Hs ltac:(lu_sf_ne) ltac:(lu_sf_ne) ltac:(lu_sf_ne)).
  split; [| exact (conj (sfi_st _ _ _ _ _ _ Hsf70) (sfi_ep _ _ _ _ _ _ Hsf70))]; constructor;
    [ destruct I1 as (md & Hl & Hp); exists md; split; [lu_sf Hld Sm; exact Hl | exact Hp] | lu_sf Hld Sdm; exact I2 | lu_sf Hld Sdt; exact I3 | lu_sf Hld Sds; exact I4 | lu_sf Hld Scr; exact I5
    | destruct I6 as (op & Hl & Hp); exists op; split; [lu_sf Hld Sdw; exact Hl | exact Hp] | destruct I7 as (v & Hl & Hp); exists v; split; [lu_sf Hld Stu; exact Hl | exact Hp]
    | destruct I8 as (tm & Hl); exists tm; lu_sf Hld Stt; exact Hl | destruct I9 as (v & Hl & Hp); exists v; split; [lu_sf Hld Sca; exact Hl | exact Hp]
    | destruct I10 as (wt & wl & wa & wn & L0 & L1 & L2 & L3 & Hp); exists wt, wl, wa, wn; repeat split; try (lu_sf Hld Swd; assumption); exact Hp
    | destruct I11 as (a & Hl); exists a; lu_sf Hld Ssp; exact Hl | destruct I12 as (o & Hl); exists o; lu_sf Hld Smn; exact Hl
    | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) | exact (conj (sfi_noblk _ _ _ _ _ _ Hsf70 _ N1) (conj (sfi_noblk _ _ _ _ _ _ Hsf70 _ N2) (conj (sfi_noblk _ _ _ _ _ _ Hsf70 _ N3) (sfi_noblk _ _ _ _ _ _ Hsf70 _ N4)))) ].
Qed.

(* 5. `level_update.prog` Writer & `level_set_transition` Argument Audit *)
Fixpoint lu_stmt_no_wr (id0 : ident) (s : statement) : bool :=
  match s with Sassign (Evar id _) _ => negb (Pos.eqb id id0) | Ssequence a b | Sifthenelse _ a b | Sloop a b => lu_stmt_no_wr id0 a && lu_stmt_no_wr id0 b
  | Sswitch _ ls => lu_ls_no_wr id0 ls | Slabel _ a => lu_stmt_no_wr id0 a | _ => true end
with lu_ls_no_wr (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => lu_stmt_no_wr id0 a && lu_ls_no_wr id0 r end.
Fixpoint lu_stmt_lst_args_ok (s : statement) : bool :=
  match s with Scall _ (Evar fn _) (_ :: arg2 :: _) => if Pos.eqb fn level_update._level_set_transition then match arg2 with Ecast (Econst_int i _) (Tpointer Tvoid _) => Int.eq i Int.zero | Evar g _ => Pos.eqb g level_update._basic_update | _ => false end else true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => lu_stmt_lst_args_ok a && lu_stmt_lst_args_ok b | Sswitch _ ls => lu_ls_lst_args_ok ls | Slabel _ a => lu_stmt_lst_args_ok a | _ => true end
with lu_ls_lst_args_ok (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => lu_stmt_lst_args_ok a && lu_ls_lst_args_ok r end.
Definition lu_all_fns : list (ident * Clight.function) :=
  flat_map (fun '(id, gd) => match gd with Gfun (Internal f) => [(id, f)] | _ => [] end) (prog_defs level_update.prog).
Theorem lu70_z4_and_lst_audit :
  forallb (fun nf => lu_stmt_no_wr game_init._gShowDebugText (fn_body (snd nf)) && lu_stmt_no_wr debug._gDebugLevelSelect (fn_body (snd nf)) &&
                     lu_stmt_no_wr level_update._gCurrDemoInput (fn_body (snd nf)) && lu_stmt_lst_args_ok (fn_body (snd nf))) lu_all_fns = true /\
  map fst (filter (fun nf => negb (lu_stmt_no_wr level_update._gCurrCreditsEntry (fn_body (snd nf)))) lu_all_fns) = [level_update._initiate_delayed_warp; level_update._lvl_init_from_save_file] /\
  existsb (Pos.eqb (ident_of_string "play_mode_unused")) (map fst lu_all_fns) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
