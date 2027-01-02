(* OpCoreHelpersB1.v -- Pure Pre-State 70-TU Dischargers for `mario_get_floor_class`
   (default/not-slippery), `mario_floor_is_slope` (flat `ny >= 0.966`), and
   Flocq `approach_f32(fv0, 0, decel, decel)` progress/contraction helper.
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpCoreHelpersA OpCoreHelpersB0.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. `MarioState._area` (@144) & `Area._terrainType` (@2) Cenv + Not-Slippery Floor *)
Definition check_ms_area_cenv (ce : composite_env) : bool :=
  match ce ! mario._MarioState, ce ! mario._Area with
  | Some cm, Some ca =>
      let eq_ok (r : res (Z * bitfield)) (z : Z) := match r with OK (o, Full) => Z.eqb o z | _ => false end in
      complete_members ce (co_members cm) && complete_members ce (co_members ca) &&
      eq_ok (field_offset ce mario._area (co_members cm)) 144 &&
      eq_ok (field_offset ce mario._terrainType (co_members ca)) 2
  | _, _ => false
  end.
Local Lemma check_ms_area_cenv_true : check_ms_area_cenv (prog_comp_env mario.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma check_ms_area_cenv_elim : forall ce ce',
  (forall id co, ce ! id = Some co -> ce' ! id = Some co) -> check_ms_area_cenv ce = true ->
  exists cm ca, ce' ! mario._MarioState = Some cm /\ field_offset ce' mario._area (co_members cm) = OK (144, Full) /\
    ce' ! mario._Area = Some ca /\ field_offset ce' mario._terrainType (co_members ca) = OK (2, Full).
Proof.
  intros ce ce' Hext Hc; unfold check_ms_area_cenv in Hc;
  destruct (ce ! mario._MarioState) as [cm|] eqn:Ecm; try discriminate;
  destruct (ce ! mario._Area) as [ca|] eqn:Eca; try discriminate;
  rewrite !Bool.andb_true_iff in Hc; destruct Hc as [[[Hcm_c Hca_c] Hfa] Hft];
  destruct (field_offset ce mario._area (co_members cm)) as [[oa []]|] eqn:Efa; try discriminate;
  destruct (field_offset ce mario._terrainType (co_members ca)) as [[ot []]|] eqn:Eft; try discriminate;
  rewrite !Z.eqb_eq in Hfa, Hft; subst oa ot; exists cm, ca; repeat split;
  [exact (Hext _ _ Ecm) | rewrite (field_offset_stable ce ce' Hext _ _ Hcm_c); exact Efa | exact (Hext _ _ Eca) | rewrite (field_offset_stable ce ce' Hext _ _ Hca_c); exact Eft].
Qed.
Lemma jrb_70_has_area_cenv : forall lp, jrb_linked_full_70 lp ->
  exists cm ca, (genv_cenv (globalenv lp)) ! mario._MarioState = Some cm /\
    field_offset (genv_cenv (globalenv lp)) mario._area (co_members cm) = OK (144, Full) /\
    (genv_cenv (globalenv lp)) ! mario._Area = Some ca /\
    field_offset (genv_cenv (globalenv lp)) mario._terrainType (co_members ca) = OK (2, Full).
Proof.
  intros lp H70; eapply check_ms_area_cenv_elim; [intros id co H; exact (linkorder_genv_cenv_extends lp mario.prog id co (jrb_70_LO_core lp _ H70 jrb_core_LO_mario) H) | exact check_ms_area_cenv_true].
Qed.

Lemma hsp_eval_ushort_field_read : forall ge le m tid sid fid bm om co delta s,
  (genv_cenv ge) ! sid = Some co -> field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
  0 <= delta <= 256 -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> le ! tid = Some (Vptr bm om) ->
  Mem.load Mint16unsigned m bm (Ptrofs.unsigned om + delta) = Some (Vint s) ->
  forall v, eval_expr ge empty_env le m (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid tushort) v -> v = Vint s.
Proof.
  intros ge le m tid sid fid bm om co delta s Hco Hfo Hd Hom Hle Hld v He;
  inv He; destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->);
  lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0; [lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end | cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate] end;
  cbn [Mem.loadv] in *; rewrite hsp_ptrofs_add_small in * by lia; rewrite Hld in *; congruence.
Qed.
Definition jrb_floor_not_slippery (ftype : int) : Prop :=
  ~ In (Int.unsigned ftype) [19; 20; 42; 46; 53; 54; 115; 116; 117; 120; 121].
Lemma hsp_sem_and_tushort_tint : forall ge a b m,
  sem_binary_operation ge Oand (Vint a) tushort (Vint b) tint m = Some (Vint (Int.and a b)).
Proof. intros; reflexivity. Qed.
(* 2. Pure Pre-State Dischargers for `mario_get_floor_class` & `mario_floor_is_slope` *)
Theorem op_70_mario_get_floor_class_default :
  forall lp m bm om ba oa tt bf ofl ftype t m' vr,
    jrb_linked_full_70 lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned oa + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa) ->
    Mem.load Mint16unsigned m ba (Ptrofs.unsigned oa + 2) = Some (Vint tt) ->
    Int.eq (Int.and tt (Int.repr 7)) (Int.repr 6) = false ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_not_slippery ftype ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) [Vptr bm om] t m' vr ->
    m' = m /\ (vr = Vint Int.zero \/ vr = Vint (Int.repr 21)).
Proof.
  intros lp m bm om ba oa tt bf ofl ftype t m' vr H70 Hom Hoa Hofl Harea Htt Htt_ne Hfl Hft Hns Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & cs & _ & Hcm & _&_&_&_&_&_&_&_&_&_& Hfo_fl & _ & Hcs & Hfo_ty & _).
  destruct (jrb_70_has_area_cenv lp H70) as (cm' & ca & Hcm' & Hfo_ar & Hca & Hfo_tt); change mario._MarioState with mario_actions_moving._MarioState in Hcm'; rewrite Hcm in Hcm'; inv Hcm'.
  destruct (op_70_hspeed_helpers_readonly lp H70) as (_&_&_&_&_&_& Hro_fc & _); pose proof (Hro_fc _ _ _ _ _ Hfc) as ->; split; [reflexivity |].
  destruct (eval_funcall_no_vars_ret _ _ mario.f_mario_get_floor_class _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & Hret); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario.f_mario_get_floor_class] in Hex, Hret; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hlm0 : le0 ! mario._m = Some (Vptr bm om)) by reflexivity.
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hs1 & Hex1) | [Hn Hs1]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs1]; reflexivity].
  assert (Hm1 : m1 = m /\ le1 ! mario._m = Some (Vptr bm om) /\ le1 ! mario._floorClass = Some (Vint Int.zero)).
  { destruct (exec_seq_inv Hs1) as [(?&?&?&?& _ & S9 & R1) | [Hn S9]]; [| destruct (exec_set_inv S9) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S9) as (v9 & Hv9 & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_ar ltac:(lia) Hom Hlm0 Harea _ Hv9) as ->;
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S10 & Hif0) | [Hn S10]]; [| destruct (exec_set_inv S10) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S10) as (v10 & Hv10 & _ & -> & -> & _); pose proof (hsp_eval_ushort_field_read _ _ _ _ _ _ _ _ _ _ _ Hca Hfo_tt ltac:(lia) Hoa (PTree.gss _ _ _) Htt _ Hv10) as ->;
    destruct (exec_if_inv Hif0) as (?&bc&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario._t'10 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_and_tushort_tint in Hs; inv Hs end end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tint_tint, Htt_ne in Hs; inv Hs end;
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc;
    destruct (exec_set_inv Hbr) as (v0 & Hv0 & _ & -> & -> & _); inv Hv0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm0 | apply PTree.gss]. }
  destruct Hm1 as (-> & Hm_le1 & Hfc_le1).
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hs2 & Hex2) | [Hn Hs2]]; [| exfalso; apply Hn; eapply stmt_is_normal_sw_sound; [| exact Hs2]; reflexivity].
  assert (Hm2 : m2 = m /\ (le2 ! mario._floorClass = Some (Vint Int.zero) \/ le2 ! mario._floorClass = Some (Vint (Int.repr 21)))).
  { destruct (exec_seq_inv Hs2) as [(?&?&?&?& _ & S6 & Hif1) | [Hn S6]]; [| destruct (exec_set_inv S6) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S6) as (v6&_&_&->&->&_); destruct (exec_if_inv Hif1) as (?&[]&_&_&Hb1);
    [| destruct (exec_skip_inv Hb1) as (_&->&->&_); split; [reflexivity | left; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfc_le1]];
    assert (Hm_s6 : (PTree.set mario._t'6 v6 le1) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le1);
    destruct (exec_seq_inv Hb1) as [(?&?&?&?& _ & S7 & R7) | [Hn S7]]; [| destruct (exec_set_inv S7) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S7) as (v7 & Hv7 & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom Hm_s6 Hfl _ Hv7) as ->;
    destruct (exec_seq_inv R7) as [(?&?&?&?& _ & S8 & Hsw) | [Hn S8]]; [| destruct (exec_set_inv S8) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S8) as (v8 & Hv8 & _ & -> & -> & _); pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hofl (PTree.gss _ _ _) Hft _ Hv8) as ->;
    inv Hsw; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario._t'8 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn [tshort typeof sem_switch_arg classify_switch] in Hs; inv Hs end;
    unfold select_switch in *; cbn [select_switch_case select_switch_default] in *;
    repeat match goal with H : context [zeq ?K (Int.unsigned ftype)] |- _ => destruct (zeq K (Int.unsigned ftype)) as [Ek|]; [try (exfalso; apply Hns; rewrite <- Ek; cbn; tauto) |] end;
    cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
    repeat match goal with
    | Hexs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ =>
      destruct (exec_skip_inv Hexs) as (_&->&->&_); split; [reflexivity | left; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hfc_le1]
    | Hexs : exec_stmt _ _ _ _ _ (Ssequence Sskip _) _ _ _ _ |- _ =>
      destruct (exec_seq_inv Hexs) as [(?&?&?&?& _ & Hsk & ?) | [Hn Hsk]]; [destruct (exec_skip_inv Hsk) as (_&->&->&_); clear Hexs Hsk | destruct (exec_skip_inv Hsk) as (_&_&_&Ho); exact (False_ind _ (Hn Ho))]
    | Hexs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) Sbreak) _) _ _ _ _ |- _ =>
      destruct (exec_seq_inv Hexs) as [(?&?&?&?& _ & Hsb & _) | [Hn Hsb]]; [destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & _ & Hbr) | [Hn1 Hs0]]; [inv Hbr | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))] | destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & Hs0 & Hbr) | [Hn1 Hs0]]; [destruct (exec_set_inv Hs0) as (v21 & Hv21 & _ & -> & -> & _); inv Hv21; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; inv Hbr; split; [reflexivity | right; apply PTree.gss] | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))]]
    end. }
  destruct Hm2 as (-> & Hfc_le2).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hs3 & Hret_s) | [Hn Hs3]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs3]; reflexivity].
  assert (Hm3 : m3 = m /\ (le3 ! mario._floorClass = Some (Vint Int.zero) \/ le3 ! mario._floorClass = Some (Vint (Int.repr 21)))).
  { destruct (exec_seq_inv Hs3) as [(?&le3a&m3a&?& _ & Hcond & Hif3) | [Hn Hcond]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcond]; reflexivity].
    assert (H3a : m3a = m /\ (le3a ! mario._floorClass = Some (Vint Int.zero) \/ le3a ! mario._floorClass = Some (Vint (Int.repr 21)))).
    { destruct (exec_seq_inv Hcond) as [(?&le3b&m3b&?& _ & Hc1 & Hc2) | [Hn Hc1]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc1]; reflexivity].
      assert (H3b : m3b = m /\ (le3b ! mario._floorClass = Some (Vint Int.zero) \/ le3b ! mario._floorClass = Some (Vint (Int.repr 21)))).
      { destruct (exec_seq_inv Hc1) as [(?&?&?&?& _ & S3 & Hif_a) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
        destruct (exec_set_inv S3) as (?&_&_&->&->&_); destruct (exec_if_inv Hif_a) as (?&[]&_&_&Hba);
        [destruct (exec_seq_inv Hba) as [(?&?&?&?& _ & S4 & R4) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S4) as (?&_&_&->&->&_);
         destruct (exec_seq_inv R4) as [(?&?&?&?& _ & S5 & S1) | [Hn S5]]; [| destruct (exec_set_inv S5) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S5) as (?&_&_&->&->&_); destruct (exec_set_inv S1) as (?&_&_&->&->&_);
         split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hfc_le2]
        |destruct (exec_set_inv Hba) as (?&_&_&->&->&_); split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hfc_le2]]. }
      destruct H3b as (-> & Hfc_3b); destruct (exec_if_inv Hc2) as (?&[]&_&_&Hbc2);
      (destruct (exec_set_inv Hbc2) as (?&_&_&->&->&_); split; [reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfc_3b]). }
    destruct H3a as (-> & Hfc_3a); destruct (exec_if_inv Hif3) as (?&[]&_&_&Hb3);
    [destruct (exec_set_inv Hb3) as (v21 & Hv21 & _ & -> & -> & _); inv Hv21; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; split; [reflexivity | right; apply PTree.gss]
    |destruct (exec_skip_inv Hb3) as (_&->&->&_); split; [reflexivity | exact Hfc_3a]]. }
  destruct Hm3 as (-> & Hfc_le3); inv Hret_s; inv Hret;
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario._floorClass _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  destruct Hfc_le3 as [E|E]; rewrite E in *; lazymatch goal with Eq : Some _ = Some _ |- _ => inv Eq end;
  lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; [left | right]; reflexivity.
Qed.
Local Lemma hsp_f32_slope_normY_consts :
  f32_fin (Float32.of_bits (Int.repr 1064781546)) /\ (f32_R (Float32.of_bits (Int.repr 1064781546)) < 966 / 1000)%R /\
  f32_fin (Float32.of_bits (Int.repr 1064341426)) /\ (f32_R (Float32.of_bits (Int.repr 1064341426)) < 966 / 1000)%R.
Proof. Local Transparent Float32.of_bits. repeat split; vm_compute; try reflexivity; lra. Local Opaque Float32.of_bits. Qed.
Theorem op_70_mario_floor_is_slope_flat :
  forall lp m bm om ba oa tt bf ofl ftype ny t m' vr,
    jrb_linked_full_70 lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned oa + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa) ->
    Mem.load Mint16unsigned m ba (Ptrofs.unsigned oa + 2) = Some (Vint tt) ->
    Int.eq (Int.and tt (Int.repr 7)) (Int.repr 6) = false ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_not_slippery ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 32) = Some (Vsingle ny) ->
    f32_fin ny -> (966 / 1000 <= f32_R ny)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_floor_is_slope) [Vptr bm om] t m' vr ->
    m' = m /\ vr = Vint Int.zero.
Proof.
  intros lp m bm om ba oa tt bf ofl ftype ny t m' vr H70 Hom Hoa Hofl Harea Htt Htt_ne Hfl Hft Hns Hny Hfny Hny_fl Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & cs & cv & Hcm & _&_&_&_&_&_&_&_&_&_& Hfo_fl & _ & Hcs & _ & Hfo_n & Hcv & _ & Hfo_ny & _).
  destruct (jrb_70_has_area_cenv lp H70) as (cm' & ca & Hcm' & Hfo_ar & Hca & Hfo_tt); change mario._MarioState with mario_actions_moving._MarioState in Hcm'; rewrite Hcm in Hcm'; inv Hcm'.
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hr_gfc & _).
  destruct (op_70_hspeed_helpers_readonly lp H70) as (_&_&_&_&_&_&_& Hro_fis); pose proof (Hro_fis _ _ _ _ _ Hfc) as ->; split; [reflexivity |].
  pose proof (fun t0 m0 vr0 => op_70_mario_get_floor_class_default lp m bm om ba oa tt bf ofl ftype t0 m0 vr0 H70 Hom Hoa Hofl Harea Htt Htt_ne Hfl Hft Hns) as Hgfc_d.
  clear H70; destruct (eval_funcall_no_vars_ret _ _ mario.f_mario_floor_is_slope _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & Hret); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario.f_mario_floor_is_slope] in Hex, Hret; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hlm0 : le0 ! mario._m = Some (Vptr bm om)) by reflexivity.
  assert (H1 : forall t1 le1 m1 out1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Ssequence (Ssequence (Sset mario._t'5 (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._area (tptr (Tstruct mario._Area noattr)))) (Ssequence (Sset mario._t'6 (Efield (Ederef (Etempvar mario._t'5 (tptr (Tstruct mario._Area noattr))) (Tstruct mario._Area noattr)) mario._terrainType tushort)) (Sifthenelse (Ebinop Oeq (Ebinop Oand (Etempvar mario._t'6 tushort) (Econst_int (Int.repr 7) tint) tint) (Econst_int (Int.repr 6) tint) tint) (Ssequence (Sset mario._t'7 (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr)))) (Ssequence (Sset mario._t'8 (Efield (Efield (Ederef (Etempvar mario._t'7 (tptr (Tstruct mario._Surface noattr))) (Tstruct mario._Surface noattr)) mario._normal (Tstruct mario.__732 noattr)) mario._y tfloat)) (Sset mario._t'1 (Ecast (Ebinop Olt (Etempvar mario._t'8 tfloat) (Econst_single (Float32.of_bits (Int.repr 1065350661)) tfloat) tint) tbool)))) (Sset mario._t'1 (Econst_int (Int.repr 0) tint))))) (Sifthenelse (Etempvar mario._t'1 tint) (Sreturn (Some (Econst_int (Int.repr 1) tint))) Sskip)) t1 le1 m1 out1 -> out1 = Out_normal /\ m1 = m /\ le1 ! mario._m = Some (Vptr bm om)).
  { intros t1 le1 m1 out1 Hs1; destruct (exec_seq_inv Hs1) as [(?&?&?&?& _ & Ha & Hif1) | [Hn Ha]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Ha]; reflexivity];
    destruct (exec_seq_inv Ha) as [(?&?&?&?& _ & S5 & R5) | [Hn S5]]; [| destruct (exec_set_inv S5) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S5) as (v5 & Hv5 & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_ar ltac:(lia) Hom Hlm0 Harea _ Hv5) as ->;
    destruct (exec_seq_inv R5) as [(?&?&?&?& _ & S6 & Hif0) | [Hn S6]]; [| destruct (exec_set_inv S6) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv S6) as (v6 & Hv6 & _ & -> & -> & _); pose proof (hsp_eval_ushort_field_read _ _ _ _ _ _ _ _ _ _ _ Hca Hfo_tt ltac:(lia) Hoa (PTree.gss _ _ _) Htt _ Hv6) as ->;
    destruct (exec_if_inv Hif0) as (?&bc&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1a : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => inv H1a; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario._t'6 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_and_tushort_tint in Hs; inv Hs end end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tint_tint, Htt_ne in Hs; inv Hs end;
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc;
    destruct (exec_set_inv Hbr) as (v1 & Hv1 & _ & -> & -> & _); inv Hv1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    destruct (exec_if_inv Hif1) as (?&bc1&Hec1&Hbc1&Hbr1); inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_true in Hbc1; inv Hbc1; destruct (exec_skip_inv Hbr1) as (_&->&->&->);
    repeat match goal with |- _ /\ _ => split end; [reflexivity | reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm0]. }
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hs1 & Hex1) | [Hn Hs1]]; [| destruct (H1 _ _ _ _ Hs1) as (Ho & _); exact (False_ind _ (Hn Ho))]; destruct (H1 _ _ _ _ Hs1) as (_ & -> & Hm_le1).
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hs2 & Hex2) | [Hn Hs2]]; [| exfalso; apply Hn; eapply stmt_is_normal_sw_sound; [| exact Hs2]; reflexivity].
  pose proof hsp_f32_slope_normY_consts as Hny_consts.
  assert (Hm2 : m2 = m /\ le2 ! mario._m = Some (Vptr bm om) /\ exists nyc : float32, le2 ! mario._normY = Some (Vsingle nyc) /\ f32_fin nyc /\ (f32_R nyc < 966 / 1000)%R).
  { destruct (exec_seq_inv Hs2) as [(?&?&?&?& _ & Hc & Hsw) | [Hn Hc]]; [| destruct (exec_call_inv Hc) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_call_inv Hc) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_gfc Ha Hff) as ->;
    inv Hargs; lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv H2; [rewrite Hm_le1 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hca0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hca0; inv Hca0 end;
    destruct (Hgfc_d _ _ _ Hfc0) as [-> [-> | ->]]; cbn [set_opttemp] in Hsw;
    inv Hsw; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario._t'2 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn [tint typeof sem_switch_arg classify_switch] in Hs; inv Hs end;
    unfold select_switch in *; rewrite ?Int.unsigned_zero, ?Int.unsigned_repr in * by (destruct ose_int_bounds as (?&?&?); lia); cbn [select_switch_case select_switch_default] in *; repeat match goal with H : context [zeq ?A ?B] |- _ => destruct (zeq A B); try lia end; cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
    lazymatch goal with Hexs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Econst_single ?C tfloat)) Sbreak) _) _ _ _ _ |- _ =>
      destruct (exec_seq_inv Hexs) as [(?&?&?&?& _ & Hsb & _) | [Hn Hsb]]; [destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & _ & Hbr) | [Hn1 Hs0]]; [inv Hbr | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))] | destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & Hs0 & Hbr) | [Hn1 Hs0]]; [destruct (exec_set_inv Hs0) as (vc & Hvc & _ & -> & -> & _); inv Hvc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; inv Hbr; repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1 | exists C; repeat match goal with |- _ /\ _ => split end; [apply PTree.gss | tauto | tauto]] | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))]] end. }
  destruct Hm2 as (-> & Hm_le2 & nyc & Hnyc & Hfnyc & Hnyc_lt).
  destruct (exec_seq_inv Hex2) as [(?&?&?&?& _ & S3 & R3) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
  destruct (exec_set_inv S3) as (v3 & Hv3 & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom Hm_le2 Hfl _ Hv3) as ->;
  destruct (exec_seq_inv R3) as [(?&?&?&?& _ & S4 & Hret_s) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
  destruct (exec_set_inv S4) as (v4 & Hv4 & _ & -> & -> & _);
  assert (E4 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 4)) = Some v4) by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_ny | lia | exact Hofl | apply PTree.gss | exact Hv4]); replace (28 + 4) with 32 in E4 by lia; rewrite Hny in E4; inv E4;
  inv Hret_s; inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Ole _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario._t'4 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario._normY _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite Hnyc in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hs : sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ole Cle) in Hs by auto; inv Hs end;
  assert (Hcmp : Float32.cmp Cle ny nyc = false) by (destruct (Float32.cmp Cle ny nyc) eqn:Ec; [pose proof (proj1 (f32_cmp_iff_R Cle ny nyc Hfny Hfnyc) Ec); lra | reflexivity]);
  rewrite Hcmp in *; lazymatch goal with Hca0 : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hca0; inv Hca0 end; reflexivity.
Qed.
(* 3. Flocq `approach_f32(fv0, 0, decel, decel)` Progress & Contraction Helper *)
Lemma hsp_approach_f32_zero_bounds : forall fv0 decel fv1 : float32,
  f32_fin fv0 -> (Rabs (f32_R fv0) <= 350)%R -> f32_fin decel -> (0 <= f32_R decel <= 32)%R ->
  ((f32_R fv0 < 0)%R -> fv1 = if Float32.cmp Cgt (Float32.add fv0 decel) Float32.zero then Float32.zero else Float32.add fv0 decel) ->
  ((0 <= f32_R fv0)%R -> fv1 = if Float32.cmp Clt (Float32.sub fv0 decel) Float32.zero then Float32.zero else Float32.sub fv0 decel) ->
  f32_fin fv1 /\ (Rabs (f32_R fv1) <= Rabs (f32_R fv0))%R /\ (f32_R fv1 = 0%R \/ (Rabs (f32_R fv1) <= Rabs (f32_R fv0) - f32_R decel + / 16384)%R).
Proof.
  intros fv0 decel fv1 Hfv0 Hbfv0 Hfd Hbd Hlt Hge; assert (Hzf : f32_fin Float32.zero) by reflexivity; assert (Hzr : f32_R Float32.zero = 0%R) by reflexivity; destruct (Rabs_le_inv _ _ Hbfv0).
  destruct (Rlt_le_dec (f32_R fv0) 0%R) as [Hneg | Hpos].
  - rewrite (Hlt Hneg); destruct (hsp_f32_add_err_512 fv0 decel Hfv0 Hfd ltac:(apply Rabs_le; lra)) as [Hfa Hea]; destruct (Rabs_le_inv _ _ Hea).
    destruct (Float32.cmp Cgt (Float32.add fv0 decel) Float32.zero) eqn:Ec; [repeat match goal with |- _ /\ _ => split end; [exact Hzf | rewrite Hzr, Rabs_R0; apply Rabs_pos | left; exact Hzr] |].
    assert (Hle0 : (f32_R (Float32.add fv0 decel) <= 0)%R) by (destruct (Rle_lt_dec (f32_R (Float32.add fv0 decel)) 0%R); [assumption | pose proof (proj2 (f32_cmp_iff_R Cgt _ _ Hfa Hzf) ltac:(lra)); rewrite Ec in *; discriminate]).
    assert (Hmono : (f32_R fv0 <= f32_R (Float32.add fv0 decel))%R).
    { Local Transparent Float32.add. pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv0 decel Hfv0 Hfd) as Hbp;
      set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0 + f32_R decel)%R) in Hbp;
      assert (Hltb : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (hsp_f32_round_NE_err_any (f32_R fv0 + f32_R decel)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er; assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= 1)%R) by (eapply Rle_trans with (r2 := bpow radix2 0); [apply bpow_le; lia | compute; lra]); rewrite H24 in Er; destruct (Rabs_le_inv _ _ Er); unfold Rabs in *; destruct (Rcase_abs (f32_R fv0 + f32_R decel)); destruct (Rcase_abs r); lra);
      rewrite Hltb in Hbp; destruct Hbp as (Hb2r & _); assert (Heq : f32_R (Float32.add fv0 decel) = r) by exact Hb2r; rewrite Heq;
      rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0) (Binary.generic_format_B2R 24 128 fv0)); unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]. Local Opaque Float32.add. }
    repeat match goal with |- _ /\ _ => split end; [exact Hfa | rewrite !Rabs_left1 by lra; lra | right; rewrite !Rabs_left1 by lra; lra].
  - rewrite (Hge Hpos); destruct (hsp_f32_sub_err_512 fv0 decel Hfv0 Hfd ltac:(apply Rabs_le; lra)) as [Hfs Hes]; destruct (Rabs_le_inv _ _ Hes).
    destruct (Float32.cmp Clt (Float32.sub fv0 decel) Float32.zero) eqn:Ec; [repeat match goal with |- _ /\ _ => split end; [exact Hzf | rewrite Hzr, Rabs_R0; apply Rabs_pos | left; exact Hzr] |].
    assert (Hge0 : (0 <= f32_R (Float32.sub fv0 decel))%R) by (destruct (Rle_lt_dec 0%R (f32_R (Float32.sub fv0 decel))); [assumption | pose proof (proj2 (f32_cmp_iff_R Clt _ _ Hfs Hzf) ltac:(lra)); rewrite Ec in *; discriminate]).
    assert (Hmono : (f32_R (Float32.sub fv0 decel) <= f32_R fv0)%R).
    { Local Transparent Float32.sub. pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv0 decel Hfv0 Hfd) as Hbm;
      set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0 - f32_R decel)%R) in Hbm;
      assert (Hltb : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (hsp_f32_round_NE_err_any (f32_R fv0 - f32_R decel)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er; assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= 1)%R) by (eapply Rle_trans with (r2 := bpow radix2 0); [apply bpow_le; lia | compute; lra]); rewrite H24 in Er; destruct (Rabs_le_inv _ _ Er); unfold Rabs in *; destruct (Rcase_abs (f32_R fv0 - f32_R decel)); destruct (Rcase_abs r); lra);
      rewrite Hltb in Hbm; destruct Hbm as (Hb2r & _); assert (Heq : f32_R (Float32.sub fv0 decel) = r) by exact Hb2r; rewrite Heq;
      rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0) (Binary.generic_format_B2R 24 128 fv0)); unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]. Local Opaque Float32.sub. }
    repeat match goal with |- _ /\ _ => split end; [exact Hfs | rewrite !Rabs_pos_eq by lra; lra | right; rewrite !Rabs_pos_eq by lra; lra].
Qed.
