(* ======================================================================= *)
(* OpTopPartitionAndObjsC.v -- Helper C for Stub #7 (`OpTopPartitionAndObjs`*)
(*   1. Record-independent mirrors of `JRBTopAssembly.v` predicates        *)
(*      (`POGlobalBlocks*`, `POGlobalBoundsInv`, `POA1ActiveInv`,          *)
(*       `POExecMarioActionRegionHyp` with corrected `*gMarioObject` arg). *)
(*   2. `Mem.unchanged_on` framing combinators for `POGlobalBoundsInv`     *)
(*      and `POA1ActiveInv` (reusing `OpMarioHitboxSync.jrb_unified_       *)
(*      invariant_preserved_by_unchanged`).                                *)
(*   3. Full 70-TU `ClightBigstep` decomposition of `bhv_mario_update`     *)
(*      wiring `POExecMarioActionRegionHyp` + `oMarioParticleFlags@244`    *)
(*      framing + `copy_mario_state_to_object` call.                       *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith Reals List String Lia PArith.BinPos.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util interaction level_script level_main_scripts
  object_list_processor surface_load surface_collision platform_displacement
  object_collision debug object_helpers.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpUnified0xAInvariant OpMarioHitboxSync OpTopPartitionAndObjsA OpTopPartitionAndObjsB.
Local Open Scope Z_scope.

(* 1. Record-Independent Mirrors of `JRBTopAssembly.v` Predicates *)

Record POGlobalBlocks : Type := mkPOGlobalBlocks {
  po_gm : block; po_bm : block; po_cur : block; po_mobj : block; po_pool : block;
  po_save : block; po_ctrl : block; po_main : block;
  po_collect : block; po_set_sf : block; po_sin : block;
  po_sfn : block; po_crs : block; po_lvl : block; po_area : block; po_camcoll : block;
  po_tbl_crs : block; po_tbl_int : block; po_tbl_ls : block
}.

Definition POGlobalBlocksMatch (ge : genv) (g : POGlobalBlocks) : Prop :=
  Genv.find_symbol ge mario._gMarioState = Some (po_gm g) /\
  Genv.find_symbol ge object_list_processor._gMarioStates = Some (po_bm g) /\
  Genv.find_symbol ge object_list_processor._gCurrentObject = Some (po_cur g) /\
  Genv.find_symbol ge object_list_processor._gMarioObject = Some (po_mobj g) /\
  Genv.find_symbol ge object_list_processor._gObjectPool = Some (po_pool g) /\
  Genv.find_symbol ge save_file._gSaveBuffer = Some (po_save g) /\
  Genv.find_symbol ge mario._gControllers = Some (po_ctrl g) /\
  Genv.find_symbol ge level_main_scripts._level_main_scripts_entry = Some (po_main g) /\
  Genv.find_symbol ge save_file._save_file_collect_star_or_key = Some (po_collect g) /\
  Genv.find_symbol ge save_file._save_file_set_star_flags = Some (po_set_sf g) /\
  Genv.find_symbol ge math_util._gSineTable = Some (po_sin g) /\
  Genv.find_symbol ge area._gCurrSaveFileNum = Some (po_sfn g) /\
  Genv.find_symbol ge area._gCurrCourseNum = Some (po_crs g) /\
  Genv.find_symbol ge area._gCurrLevelNum = Some (po_lvl g) /\
  Genv.find_symbol ge area._gCurrAreaIndex = Some (po_area g) /\
  Genv.find_symbol ge surface_collision._gCheckingSurfaceCollisionsForCamera = Some (po_camcoll g) /\
  Genv.find_symbol ge save_file._gLevelToCourseNumTable = Some (po_tbl_crs g) /\
  Genv.find_symbol ge interaction._sInteractionHandlers = Some (po_tbl_int g) /\
  Genv.find_symbol ge level_script._LevelScriptJumpTable = Some (po_tbl_ls g).

Definition POGlobalBoundsInv (g : POGlobalBlocks) (m : mem) : Prop :=
  (exists sfn, Mem.load Mint16signed m (po_sfn g) 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) /\
  (exists crs lvl,
     Mem.load Mint16signed m (po_crs g) 0 = Some (Vint crs) /\
     Mem.load Mint16signed m (po_lvl g) 0 = Some (Vint lvl) /\
     0 <= Int.signed crs <= 25 /\ (Int.signed crs = 3 <-> Int.signed lvl = 12)) /\
  Mem.load Mint8signed m (po_camcoll g) 0 = Some (Vint Int.zero) /\
  (forall area_idx,
     Mem.load Mint16signed m (po_area g) 0 = Some (Vint area_idx) ->
     Mem.load Mint16signed m (po_crs g) 0 = Some (Vint (Int.repr 3)) ->
     Mem.load Mptr m (po_bm g) 156 = Some (Vptr (po_ctrl g) Ptrofs.zero)).

Definition POA1ActiveInv (g : POGlobalBlocks) (m : mem) : Prop :=
  Mem.load Mint16signed m (po_crs g) 0 = Some (Vint (Int.repr 3)) ->
  Mem.load Mint16signed m (po_area g) 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m (po_bm g) 12 = Some (Vint act) /\ R_noA_JRB act) /\
  (exists py, Mem.load Mfloat32 m (po_bm g) 64 = Some (Vsingle py) /\
     Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) /\
  (exists bmobj_p omobj istat,
     Mem.load Mptr m (po_bm g) 136 = Some (Vptr bmobj_p omobj) /\
     bmobj_p <> po_bm g /\ bmobj_p <> po_ctrl g /\ bmobj_p <> po_save g /\
     Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\
     Int.and istat (Int.repr 19) = Int.zero) /\
  (exists s : OpUnified0xAInvariant.JRBUnifiedState,
     OpUnified0xAInvariant.us_mem s = m /\
     (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
        OpUnified0xAInvariant.jrb_unified_invariant (po_bm g) (po_save g) (112 * fi + 56 * cp + 14) s)).

(** Corrected `ExecMarioActionRegionHyp` parameterized over the dereferenced
    Mario object pointer `v_mobj` (`*gMarioObject`, NOT `&gMarioObject` — see
    honest audit of `JRBTopAssembly.v:397,407`!). *)
Definition POExecMarioActionRegionHyp (lp : Clight.program) (g : POGlobalBlocks) : Prop :=
  forall v_mobj m_in m' t vres,
    Mem.load Mptr m_in (po_mobj g) 0 = Some v_mobj ->
    POGlobalBoundsInv g m_in -> POA1ActiveInv g m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [v_mobj] t m' vres ->
    POA1ActiveInv g m' /\ POGlobalBoundsInv g m'.

Definition POGlobalHygiene (g : POGlobalBlocks) (m : mem) : Prop :=
  forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
    Mem.valid_block m b /\ mem_no_blk_ptr b m.

Definition POUnch7 (g : POGlobalBlocks) (m1 m2 : mem) : Prop :=
  forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
    Mem.unchanged_on (fun bx _ => bx = b) m1 m2.

(* 2. `Mem.unchanged_on` Framing Combinators for Bounds & A1 Active Inv *)

Lemma po_unch_load_eq : forall ch b o m1 m2,
  Mem.valid_block m1 b -> Mem.unchanged_on (fun bx _ => bx = b) m1 m2 -> Mem.load ch m2 b o = Mem.load ch m1 b o.
Proof.
  intros ch b o m1 m2 Hvb Hu; destruct (Mem.load ch m1 b o) as [v1|] eqn:E1;
  [ exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu (fun _ _ => eq_refl) E1) |].
  destruct (Mem.load ch m2 b o) as [v2|] eqn:E2; [| reflexivity].
  exfalso; destruct (Mem.load_valid_access _ _ _ _ _ E2) as [Hrp Hal].
  assert (Hva : Mem.valid_access m1 ch b o Readable)
    by (split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable eq_refl Hvb) (Hrp x Hx)) | exact Hal]).
  destruct (Mem.valid_access_load _ _ _ _ Hva) as [v0 Hv0]; rewrite Hv0 in E1; discriminate.
Qed.

Lemma po_unch7_preserves_bounds : forall g m1 m2,
  POGlobalHygiene g m1 -> POUnch7 g m1 m2 -> POGlobalBoundsInv g m1 -> POGlobalBoundsInv g m2.
Proof.
  intros g m1 m2 Hhy Hu ((sfn & Ls & Hs) & (crs & lvl & Lc & Ll & Hc & Hiff) & Lcam & Hmc).
  assert (Hld : forall ch b o, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
    Mem.load ch m2 b o = Mem.load ch m1 b o)
    by (intros ch b o Hin; exact (po_unch_load_eq ch b o m1 m2 (proj1 (Hhy b Hin)) (Hu b Hin))).
  repeat split.
  - exists sfn; rewrite Hld by (cbn; tauto); exact (conj Ls Hs).
  - exists crs, lvl; rewrite !Hld by (cbn; tauto); exact (conj Lc (conj Ll (conj Hc Hiff))).
  - rewrite Hld by (cbn; tauto); exact Lcam.
  - intros aidx La Lcr; rewrite Hld in La, Lcr by (cbn; tauto); rewrite Hld by (cbn; tauto); exact (Hmc aidx La Lcr).
Qed.

Lemma po_unch_bm_save_preserves_unified : forall g m1 m2 s,
  OpUnified0xAInvariant.us_mem s = m1 ->
  Mem.unchanged_on (fun bx _ => bx = po_bm g) m1 m2 ->
  Mem.unchanged_on (fun bx _ => bx = po_save g) m1 m2 ->
  (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
     OpUnified0xAInvariant.jrb_unified_invariant (po_bm g) (po_save g) (112 * fi + 56 * cp + 14) s) ->
  exists s', OpUnified0xAInvariant.us_mem s' = m2 /\
    (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
       OpUnified0xAInvariant.jrb_unified_invariant (po_bm g) (po_save g) (112 * fi + 56 * cp + 14) s').
Proof.
  intros g m1 m2 s Hsm Hub Hus Hinv.
  assert (Hu2 : Mem.unchanged_on (fun bx _ => bx = po_bm g \/ bx = po_save g) m1 m2).
  { split; [exact (Mem.unchanged_on_nextblock _ _ _ Hub) | | ].
    - intros b o k p [-> | ->] Hv;
      [ exact (Mem.unchanged_on_perm _ _ _ Hub _ o k p eq_refl Hv)
      | exact (Mem.unchanged_on_perm _ _ _ Hus _ o k p eq_refl Hv) ].
    - intros b o [-> | ->] Hp;
      [ exact (Mem.unchanged_on_contents _ _ _ Hub _ o eq_refl Hp)
      | exact (Mem.unchanged_on_contents _ _ _ Hus _ o eq_refl Hp) ]. }
  exists (unified_state_with_mem s m2); split; [reflexivity |].
  intros fi cp Hfi Hcp; eapply jrb_unified_invariant_preserved_by_unchanged;
  [ exact (Hinv fi cp Hfi Hcp) | rewrite Hsm; exact Hu2 | intro; left; reflexivity | intro; right; reflexivity ].
Qed.

Lemma po_unch7_preserves_a1 : forall g m1 m2,
  POGlobalHygiene g m1 -> POUnch7 g m1 m2 ->
  (forall bmobj_p omobj istat,
     Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bmobj_p omobj) ->
     Mem.load Mint32 m1 bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
     Mem.load Mint32 m2 bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat)) ->
  POA1ActiveInv g m1 -> POA1ActiveInv g m2.
Proof.
  intros g m1 m2 Hhy Hu Hist Ha Lc2 La2.
  assert (Hld : forall ch b o, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
    Mem.load ch m2 b o = Mem.load ch m1 b o)
    by (intros ch b o Hin; exact (po_unch_load_eq ch b o m1 m2 (proj1 (Hhy b Hin)) (Hu b Hin))).
  rewrite Hld in Lc2, La2 by (cbn; tauto).
  destruct (Ha Lc2 La2) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bo & oo & ist & Lmobj & N1 & N2 & N3 & List & Hist0) & (s & Hsm & Hinv)).
  repeat split.
  - exists act; rewrite Hld by (cbn; tauto); exact (conj Lact HR).
  - exists py; rewrite Hld by (cbn; tauto); exact (conj Lpy Hpy).
  - exists bo, oo, ist; rewrite Hld by (cbn; tauto); repeat split; try assumption; exact (Hist bo oo ist Lmobj List).
  - exact (po_unch_bm_save_preserves_unified g m1 m2 s Hsm (Hu (po_bm g) (ltac:(cbn; tauto))) (Hu (po_save g) (ltac:(cbn; tauto))) Hinv).
Qed.

Lemma po_unch_nonblk_preserves_hyg : forall g m1 m2 (P : block -> Z -> Prop),
  (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> forall o, P b o) ->
  Mem.unchanged_on P m1 m2 -> POGlobalHygiene g m1 ->
  POUnch7 g m1 m2 /\ (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> Mem.valid_block m2 b).
Proof.
  intros g m1 m2 P HP Hu Hhy; split; intros b Hin;
  [ eapply Mem.unchanged_on_implies; [exact Hu | intros bx o -> _; exact (HP b Hin o)]
  | eapply Mem.valid_block_unchanged_on; [exact Hu | exact (proj1 (Hhy b Hin))] ].
Qed.

(* 3. 70-TU `bhv_mario_update` Decomposition + `ExecMarioActionRegionHyp` Wiring *)

Definition po_cenv_has_olp_rawdata (ge : genv) : Prop :=
  (exists co, (genv_cenv ge) ! object_list_processor._Object = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) object_list_processor._rawData (co_members co) = OK (136, Full)) /\
  (exists co, (genv_cenv ge) ! object_list_processor.__727 = Some co /\ co_su co = Union /\
    union_field_offset (genv_cenv ge) object_list_processor._asS32 (co_members co) = OK (0, Full)).

Local Lemma po_cenv_olp_rawdata_from_check : forall (ce : composite_env),
  match ce ! object_list_processor._Object, ce ! object_list_processor.__727 with
  | Some c1, Some c2 =>
      match co_su c1, co_su c2, field_offset ce object_list_processor._rawData (co_members c1),
            union_field_offset ce object_list_processor._asS32 (co_members c2) with
      | Struct, Union, OK (z1, Full), OK (z2, Full) =>
          Z.eqb z1 136 && Z.eqb z2 0 && complete_members ce (co_members c1) &&
          forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members c2)
      | _, _, _, _ => false end
  | _, _ => false end = true ->
  (exists c1, ce ! object_list_processor._Object = Some c1 /\ co_su c1 = Struct /\
     field_offset ce object_list_processor._rawData (co_members c1) = OK (136, Full) /\ complete_members ce (co_members c1) = true) /\
  (exists c2, ce ! object_list_processor.__727 = Some c2 /\ co_su c2 = Union /\
     union_field_offset ce object_list_processor._asS32 (co_members c2) = OK (0, Full) /\
     forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members c2) = true).
Proof.
  intros ce Hchk; destruct (ce ! object_list_processor._Object) as [c1|] eqn:E1; [| discriminate];
  destruct (ce ! object_list_processor.__727) as [c2|] eqn:E2; [| discriminate];
  destruct (co_su c1) eqn:S1; [| discriminate]; destruct (co_su c2) eqn:S2; [discriminate |];
  destruct (field_offset ce object_list_processor._rawData (co_members c1)) as [[z1 [|]]|] eqn:F1; try discriminate;
  destruct (union_field_offset ce object_list_processor._asS32 (co_members c2)) as [[z2 [|]]|] eqn:F2; try discriminate;
  apply andb_prop in Hchk as [Hchk Hpl2]; apply andb_prop in Hchk as [Hchk Hcm1]; apply andb_prop in Hchk as [Hz1 Hz2];
  apply Z.eqb_eq in Hz1; subst z1; apply Z.eqb_eq in Hz2; subst z2;
  split; [exists c1; auto | exists c2; auto].
Qed.

Lemma po70_cenv_has_olp_rawdata : forall lp, jrb_linked_full_70 lp -> po_cenv_has_olp_rawdata (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_olp lp H70) as Lo.
  destruct (po_cenv_olp_rawdata_from_check (prog_comp_env object_list_processor.prog) (ltac:(vm_compute; reflexivity)))
    as [(c1 & E1 & S1 & F1 & Hcm1) (c2 & E2 & S2 & F2 & Hpl2)]; split.
  - exists c1; repeat split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lo E1) | exact S1 | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm1); exact F1].
  - exists c2; repeat split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lo E2) | exact S2 |].
    revert Hpl2 F2; induction (co_members c2) as [| [idm tm | ] r IH]; cbn [union_field_offset forallb]; [discriminate | | discriminate].
    intros Hpl F2; cbn [name_member layout_field andb] in *; destruct (ident_eq object_list_processor._asS32 idm); [| exact (IH Hpl F2)].
    assert (Hb : bitalignof (genv_cenv (globalenv lp)) tm > 0) by (unfold bitalignof; pose proof (alignof_pos (genv_cenv (globalenv lp)) tm); lia).
    unfold align; rewrite Z.add_0_l, (Z.div_small (bitalignof (genv_cenv (globalenv lp)) tm - 1)) by lia; reflexivity.
Qed.

Local Fixpoint bmu_straight (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => bmu_straight a && bmu_straight b
  | _ => false
  end.

Local Lemma bmu_straight_normal : forall (ge : genv) e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> bmu_straight s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H; induction H; cbn [bmu_straight]; intro Hs; try reflexivity; try discriminate;
  apply andb_prop in Hs as [Hst1 Hst2]; [exact (IHexec_stmt2 Hst2) | exfalso; exact (H0 (IHexec_stmt Hst1)) | destruct b; [exact (IHexec_stmt Hst1) | exact (IHexec_stmt Hst2)]].
Qed.

Local Lemma bmu_seq_norm : forall (ge : genv) e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out -> bmu_straight s1 = true ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hs1; inv H;
  [ eexists _, _, _, _; repeat split; eauto
  | exfalso; match goal with Hn : _ <> Out_normal, He : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => exact (Hn (bmu_straight_normal _ _ _ _ _ _ _ _ _ He Hs1)) end ].
Qed.

Theorem op_full70_bhv_mario_update_wires_exec_mario_action :
  forall lp g m0 b_obj t m_end vres,
    jrb_linked_full_70 lp -> POGlobalBlocksMatch (globalenv lp) g ->
    POExecMarioActionRegionHyp lp g ->
    Mem.load Mptr m0 (po_cur g) 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mptr m0 (po_mobj g) 0 = Some (Vptr b_obj Ptrofs.zero) ->
    POGlobalBoundsInv g m0 -> POA1ActiveInv g m0 ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal object_list_processor.f_bhv_mario_update) nil t m_end vres ->
    exists t1 t2 t3 m1 m2 m3 pf v_cp,
      eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t1 m1 pf /\
      POA1ActiveInv g m1 /\ POGlobalBoundsInv g m1 /\
      (forall b_c1, Mem.load Mptr m1 (po_cur g) 0 = Some (Vptr b_c1 Ptrofs.zero) ->
         Mem.unchanged_on (fun b o => b <> b_c1 \/ o < 244 \/ 248 <= o) m1 m2) /\
      eval_funcall function_entry2 (globalenv lp) m2 (Internal object_list_processor.f_copy_mario_state_to_object) nil t2 m3 v_cp /\
      t = t1 ** t2 ** t3.
Proof.
  intros lp g m0 b_obj t m_end vres H70 Hmatch Hexec Hcur Hmo Hb0 Ha0 Hfc.
  destruct Hmatch as (_ & _ & Scur & _).
  pose proof (po70_pipeline_resolved lp H70) as Hres; destruct (pr_ema _ Hres) as [be [Se Fe]]; destruct (pr_copy _ Hres) as [bc [Sc Fc]].
  destruct (po70_cenv_has_olp_rawdata lp H70) as [(co1 & C1 & Su1 & Fo1) (co2 & C2 & Su2 & Fo2)]; clear H70 Hres.
  inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [object_list_processor.f_bhv_mario_update fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end.
  Local Ltac bmu_split H H1 H2 :=
    eapply bmu_seq_norm in H; [destruct H as (? & ? & ? & ? & H1 & H2 & ->) | reflexivity].
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    bmu_split H Hs0 Hrest0; inv Hs0;
    bmu_split Hrest0 Hema_blk Hrest1;
    bmu_split Hema_blk Hema_call Hs_pf; inv Hs_pf;
    bmu_split Hema_call Hs_t8 Hcall_ema; inv Hs_t8;
    bmu_split Hrest1 Hpf_blk Hrest2;
    bmu_split Hpf_blk Hs_t7 Hass_pf;
    bmu_split Hrest2 Hcall_cp Hloop end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ => inv He end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate | rewrite Scur in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end end.
  lazymatch goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hlv; rewrite Ptrofs.unsigned_zero, Hcur in Hlv; injection Hlv as <-; clear Hlv end.
  inv Hcall_ema;
  lazymatch goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end;
  lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._execute_mario_action _) _ |- _ =>
    inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate | rewrite Se in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end end;
  lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fe in Hf; let Ef := fresh in injection Hf as Ef; rewrite <- Ef in *; clear Hf Ef end;
  lazymatch goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hal; lazymatch goal with Hal2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal2 end;
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; clear E end;
    lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hca; unfold sem_cast, classify_cast, tptr in Hca; cbn in Hca; inv Hca end end.
  lazymatch goal with Hfc1 : eval_funcall _ _ _ (Internal mario.f_execute_mario_action) _ _ _ _ |- _ =>
    destruct (Hexec _ _ _ _ _ Hmo Hb0 Ha0 Hfc1) as [Ha1 Hb1] end.
  inv Hcall_cp;
  lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._copy_mario_state_to_object _) _ |- _ =>
    inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate | rewrite Sc in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end end;
  lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fc in Hf; let Ef := fresh in injection Hf as Ef; rewrite <- Ef in *; clear Hf Ef end;
  lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  inv Hs_t7; inv Hass_pf; repeat first [rewrite E0_left | rewrite E0_right | rewrite app_assoc];
  do 8 eexists; split; [eassumption | split; [exact Ha1 | split; [exact Hb1 | split; [| split; [eassumption | reflexivity]]]]].
  intros b_c1 Hlc1.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate | rewrite Scur in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end end;
    lazymatch goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hlv; rewrite Ptrofs.unsigned_zero, Hlc1 in Hlv; injection Hlv as <-; clear Hlv end end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  lazymatch goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  lazymatch goal with Hf1 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf1; lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl1; cbn [typeof] in *; try discriminate; lazymatch goal with E : Tunion _ _ = Tunion _ _ |- _ => inv E end end end.
  rewrite C2 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite Fo2 in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  lazymatch goal with Hf2 : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ => inv Hf2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl2; cbn [typeof] in *; try discriminate; lazymatch goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end end.
  rewrite C1 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite Fo1 in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; clear E end.
  repeat lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr tint tuint] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  lazymatch goal with Hci : eval_expr _ _ _ _ (Econst_int (Int.repr 27) _) _ |- _ => inv Hci; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_add, classify_add, typeconv, remove_attributes, sem_add_ptr_int in Hbo; cbn in Hbo; inv Hbo end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cbn [typeof access_mode tint] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end end.
  lazymatch goal with Hsv : Mem.storev Mint32 _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hsv; replace (Ptrofs.unsigned _) with 244 in Hsv by (vm_compute; reflexivity);
    eapply Mem.store_unchanged_on; [exact Hsv | intros i Hi [Hne | [Hlo | Hhi]]; cbn [size_chunk] in Hi; [exact (Hne eq_refl) | lia | lia]] end.
Qed.
