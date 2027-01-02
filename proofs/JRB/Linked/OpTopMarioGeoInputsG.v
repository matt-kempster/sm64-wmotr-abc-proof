(* OpTopMarioGeoInputsG.v — Reusable memory-frame, struct-offset, and
   `MarioState` field/input helpers for `f_update_mario_geometry_inputs`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario mario_step math_util surface_collision level_update area audio_external sound_init.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpOutsideSaveCore OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge OpClightMarioInputs OpTopMarioInputs0xA
  OpTopMarioInputsPure OpTopMarioInputsGas OpTopMarioInputsBtnJoy OpTopMarioInputsJoy OpTopMarioInputsFull
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopMarioGeoInputsF.

Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog sound_init.prog prog_comp_env.
Module M := mario. Module MS := mario_step. Module MU := math_util.
Module SC := surface_collision. Module LU := level_update.
Module AR := area. Module AE := audio_external. Module SI := sound_init.

Definition tmi_geo_W_nopos (bm b_dbg bmobj_p b_env : block) (omobj : ptrofs) (m0 : mem)
  (b : block) (o : Z) : Prop :=
  (b = bm /\ (o = 2 \/ o = 3 \/ 136 <= o < 140)) \/ (b = b_dbg /\ o = 0) \/
  (b = bmobj_p /\ Ptrofs.unsigned omobj + 308 <= o < Ptrofs.unsigned omobj + 312) \/
  (b = bmobj_p /\ Ptrofs.unsigned omobj + 36 <= o < Ptrofs.unsigned omobj + 40) \/
  (b = b_env /\ 0 <= o < 4) \/
  (exists b_er o_er, Mem.load Mptr m0 b_env 0 = Some (Vptr b_er o_er) /\ b = b_er).

Definition tmi_geo_W (bm b_dbg bmobj_p b_env : block) (omobj : ptrofs) (m0 : mem)
  (b : block) (o : Z) : Prop :=
  tmi_geo_W_nopos bm b_dbg bmobj_p b_env omobj m0 b o \/ (b = bm /\ 64 <= o < 68).

Definition tmi_geo_all_globals_disj (ge : genv) (m0 : mem) (bm b_dbg bmobj_p b_env : block) : Prop :=
  forall id b, In id (tmi_geo_write_globals ++ tmi_audio_write_globals) ->
    Genv.find_symbol ge id = Some b ->
    b <> bm /\ b <> b_dbg /\ b <> bmobj_p /\ b <> b_env /\
    (forall b_er o_er, Mem.load Mptr m0 b_env 0 = Some (Vptr b_er o_er) -> b <> b_er).

Lemma tmi_geo_disj_from_all : forall ge m0 bm b_dbg bmobj_p b_env omobj,
  tmi_geo_all_globals_disj ge m0 bm b_dbg bmobj_p b_env ->
  tmi_geo_globals_disj ge (tmi_geo_W bm b_dbg bmobj_p b_env omobj m0) /\
  tmi_audio_globals_disj ge (tmi_geo_W bm b_dbg bmobj_p b_env omobj m0) /\
  tmi_geo_globals_disj ge (tmi_geo_W_nopos bm b_dbg bmobj_p b_env omobj m0).
Proof.
  intros ge m0 bm b_dbg bmobj_p b_env omobj Hall.
  assert (Hnp : forall id b, In id (tmi_geo_write_globals ++ tmi_audio_write_globals) ->
                  Genv.find_symbol ge id = Some b -> forall o, ~ tmi_geo_W bm b_dbg bmobj_p b_env omobj m0 b o)
    by (intros id b Hi Hs o Hw; destruct (Hall id b Hi Hs) as (H1 & H2 & H3 & H4 & H5);
        destruct Hw as [[[-> _] | [[-> _] | [[-> _] | [[-> _] | [[-> _] | (ber & oer & Hld & ->)]]]]] | [-> _]];
        try congruence; exact (H5 ber oer Hld eq_refl)).
  repeat split; intros id b Hi Hs o Hw;
    [exact (Hnp id b (in_or_app _ _ _ (or_introl Hi)) Hs o Hw)
    | exact (Hnp id b (in_or_app _ _ _ (or_intror Hi)) Hs o Hw)
    | exact (Hnp id b (in_or_app _ _ _ (or_introl Hi)) Hs o (or_introl Hw))].
Qed.

Lemma tmi_geo_W_valid : forall m bm b_dbg bmobj_p b_env omobj istat py_gfx py,
  tmi_input_no1410 bm m -> Mem.load Mint8signed m b_dbg 0 = Some (Vint Int.zero) ->
  Mem.load Mptr m bm 136 = Some (Vptr bmobj_p omobj) ->
  Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
  Mem.load Mfloat32 m bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx) ->
  Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
  env_regions_no_poison_gas m b_env ->
  forall b o, tmi_geo_W bm b_dbg bmobj_p b_env omobj m b o -> Mem.valid_block m b.
Proof.
  intros m bm b_dbg bmobj_p b_env omobj istat py_gfx py Hn Hdbg Hmo Hi Hgx Hy Hgas b o Hw.
  destruct Hn as (inp & Hinp & _).
  assert (Hv : forall ch b0 o0 v, Mem.load ch m b0 o0 = Some v -> Mem.valid_block m b0)
    by (intros ch b0 o0 v Hl; eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hl) o0 (ltac:(pose proof (size_chunk_pos ch); lia)))).
  destruct Hw as [[[-> _] | [[-> _] | [[-> _] | [[-> _] | [[-> _] | (ber & oer & Hld & ->)]]]]] | [-> _]];
    [eapply Hv; exact Hinp | eapply Hv; exact Hdbg | eapply Hv; exact Hi | eapply Hv; exact Hgx | | | eapply Hv; exact Hy].
  - destruct Hgas as [Hn0 | (b0 & o0 & nr & Hp & _)]; [eapply Hv; exact Hn0 | eapply Hv; exact Hp].
  - destruct Hgas as [Hn0 | (b0 & o0 & nr & Hp & _ & _ & Hl & _)];
      [rewrite Hn0 in Hld; discriminate | rewrite Hp in Hld; inv Hld; eapply Hv; exact Hl].
Qed.

Lemma tmi_env_gas_lift : forall m m' bm b_dbg bmobj_p b_env omobj,
  Mem.unchanged_on (tmi_geo_W_nopos bm b_dbg bmobj_p b_env omobj m) m m' ->
  env_regions_no_poison_gas m b_env -> env_regions_no_poison_gas m' b_env.
Proof.
  intros m m' bm b_dbg bmobj_p b_env omobj Hu Hgas.
  assert (Hld : forall v, Mem.load Mptr m b_env 0 = Some v -> Mem.load Mptr m' b_env 0 = Some v)
    by (intros v Hl; eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; right; right; right; right; left; split; [reflexivity | unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; lia] | exact Hl]).
  destruct Hgas as [Hn | (ber & oer & nr & Hp & Hnn & Hbd & Hl & Hk)]; [left; exact (Hld _ Hn) |].
  right; exists ber, oer, nr; repeat split; try assumption; [exact (Hld _ Hp)
  | eapply Mem.load_unchanged_on; [exact Hu | intros x _; do 5 right; eauto | exact Hl]
  | intros k Hkr; destruct (Hk k Hkr) as (vid & Hv & Hc); exists vid; split; [eapply Mem.load_unchanged_on; [exact Hu | intros x _; do 5 right; eauto | exact Hv] | exact Hc]].
Qed.

Lemma tmi_geo_offsets_lp : forall (lp : Clight.program),
  linkorder M.prog lp -> linkorder SC.prog lp ->
  exists ms_co ob_co on_co gn_co wcd_co,
    (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co /\ co_su ms_co = Struct /\
    field_offset (genv_cenv (globalenv lp)) M._input (co_members ms_co) = Errors.OK (2, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._terrainSoundAddend (co_members ms_co) = Errors.OK (20, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._invincTimer (co_members ms_co) = Errors.OK (38, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._pos (co_members ms_co) = Errors.OK (60, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._ceil (co_members ms_co) = Errors.OK (100, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._floor (co_members ms_co) = Errors.OK (104, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._ceilHeight (co_members ms_co) = Errors.OK (108, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._floorHeight (co_members ms_co) = Errors.OK (112, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._floorAngle (co_members ms_co) = Errors.OK (116, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._waterLevel (co_members ms_co) = Errors.OK (118, Full) /\
    field_offset (genv_cenv (globalenv lp)) M._marioObj (co_members ms_co) = Errors.OK (136, Full) /\
    (genv_cenv (globalenv lp)) ! M._Object = Some ob_co /\ co_su ob_co = Struct /\
    field_offset (genv_cenv (globalenv lp)) M._header (co_members ob_co) = Errors.OK (0, Full) /\
    (genv_cenv (globalenv lp)) ! M._ObjectNode = Some on_co /\ co_su on_co = Struct /\
    field_offset (genv_cenv (globalenv lp)) M._gfx (co_members on_co) = Errors.OK (0, Full) /\
    (genv_cenv (globalenv lp)) ! M._GraphNodeObject = Some gn_co /\ co_su gn_co = Struct /\
    field_offset (genv_cenv (globalenv lp)) M._pos (co_members gn_co) = Errors.OK (32, Full) /\
    (genv_cenv (globalenv lp)) ! SC._WallCollisionData = Some wcd_co /\ co_su wcd_co = Struct /\
    field_offset (genv_cenv (globalenv lp)) SC._x (co_members wcd_co) = Errors.OK (0, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._y (co_members wcd_co) = Errors.OK (4, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._z (co_members wcd_co) = Errors.OK (8, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._offsetY (co_members wcd_co) = Errors.OK (12, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._radius (co_members wcd_co) = Errors.OK (16, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._numWalls (co_members wcd_co) = Errors.OK (22, Full) /\
    field_offset (genv_cenv (globalenv lp)) SC._walls (co_members wcd_co) = Errors.OK (24, Full).
Proof.
  intros lp HloM HloSC. set (ge := globalenv lp) in *.
  assert (Hfo : forall q (Hlo : linkorder q lp) s f ofs,
            check_field_ce (prog_comp_env q) s f ofs None = true ->
            match (prog_comp_env q) ! s with Some c => co_su c = Struct | None => False end ->
            exists co, (genv_cenv ge) ! s = Some co /\ co_su co = Struct /\
                       field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full)).
  { intros q Hlo s f ofs Hchk Hsu; destruct (check_field_ce_decode _ _ _ _ _ Hchk) as (co & Hco & Hcp & Hf).
    rewrite Hco in Hsu; exists co; split; [exact (linkorder_genv_cenv_extends lp q s co Hlo Hco) | split; [exact Hsu |]].
    unfold ge; rewrite (linkorder_field_offset_agree_ge lp q f (co_members co) Hlo Hcp); exact Hf. }
  assert (Hsame : forall (q : Clight.program) (Hlo : linkorder q lp) s f ofs co, (genv_cenv ge) ! s = Some co ->
            check_field_ce (prog_comp_env q) s f ofs None = true ->
            match (prog_comp_env q) ! s with Some c => co_su c = Struct | None => False end ->
            field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full)).
  { intros q Hlo s f ofs co Hc Hchk Hsu; destruct (Hfo q Hlo s f ofs Hchk Hsu) as (c' & Hc' & _ & Hf); rewrite Hc in Hc'; inv Hc'; exact Hf. }
  destruct (Hfo M.prog HloM M._MarioState M._input 2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (ms_co & Hms & Hmsu & Hf_in).
  destruct (Hfo M.prog HloM M._Object M._header 0 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (ob_co & Hob & Hobu & Hf_hd).
  destruct (Hfo M.prog HloM M._ObjectNode M._gfx 0 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (on_co & Hon & Honu & Hf_gx).
  destruct (Hfo M.prog HloM M._GraphNodeObject M._pos 32 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (gn_co & Hgn & Hgnu & Hf_gp).
  destruct (Hfo SC.prog HloSC SC._WallCollisionData SC._x 0 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (wcd_co & Hwcd & Hwcdu & Hf_wx).
  exists ms_co, ob_co, on_co, gn_co, wcd_co.
  repeat split; try assumption;
    first [eapply (Hsame M.prog HloM _ _ _ _ Hms); vm_compute; reflexivity
          | eapply (Hsame SC.prog HloSC _ _ _ _ Hwcd); vm_compute; reflexivity].
Qed.

Lemma tmi_geo_assign_ms_field : forall ge le m bm ms_co fld ofs ty ch rhs tr le' m' out (W : block -> Z -> Prop),
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) ->
  access_mode ty = By_value ch -> 0 <= ofs <= Ptrofs.max_unsigned ->
  (forall j, ofs <= j < ofs + size_chunk ch -> ~ W bm j) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m
    (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld ty) rhs)
    tr le' m' out ->
  out = Out_normal /\ le' = le /\ Mem.unchanged_on W m m'.
Proof.
  intros ge le m bm ms_co fld ofs ty ch rhs tr le' m' out W Hms Hmsu Hf Ham Hbd Hdisj Hm Hex.
  inv Hex; split; [reflexivity | split; [reflexivity |]].
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv ge empty_env _ m bm Ptrofs.zero ms_co fld ofs ty _ _ _ Hm Hms Hmsu Hf Hlv) as (-> & -> & ->) end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rewrite Ptrofs.add_zero_l in Has; cbn [typeof] in Has; inv Has; [| rewrite Ham in *; discriminate] end.
  rewrite Ham in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_repr in Hst by lia;
    eapply Mem.store_unchanged_on; [exact Hst | intros j Hj Hw; exact (Hdisj j Hj Hw)] end.
Qed.

Lemma tmi_geo_or_input_safe : forall ge le m bm ms_co tid k tr le' m' out,
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) M._input (co_members ms_co) = Errors.OK (2, Full) ->
  tid <> M._m -> In k tmi_safe_input_bits -> le ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m ->
  exec_stmt function_entry2 ge empty_env le m
    (Ssequence (Sset tid (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
               (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort)
                        (Ebinop Oor (Etempvar tid tushort) (Econst_int (Int.repr k) tint) tint)))
    tr le' m' out ->
  out = Out_normal /\ le' ! M._m = Some (Vptr bm Ptrofs.zero) /\
  tmi_input_no1410 bm m' /\ Mem.unchanged_on (fun b o => b <> bm \/ o < 2 \/ 4 <= o) m m'.
Proof.
  intros ge le m bm ms_co tid k tr le' m' out Hms Hmsu Hf_in Hne Hk Hm Hno Hseq.
  inv Hseq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ M._input _) _ |- _ => inv He end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._input _) _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._input 2 tushort _ _ _ Hm Hms Hmsu Hf_in Hlv) as (-> & -> & ->) end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  cbn [tushort access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Hl : Mem.loadv Mint16unsigned _ _ = Some ?vv |- _ =>
    rewrite Ptrofs.add_zero_l in Hl; unfold Mem.loadv in Hl; change (Ptrofs.unsigned (Ptrofs.repr 2)) with 2 in Hl; rename Hl into Hld;
    assert (Hm1 : (PTree.set tid vv le) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm) end.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    eapply tmi_assign_ms_input_or_safe in Has;
      [destruct Has as (-> & Ho & -> & Hn' & Hu' & _); exact (conj Ho (conj Hm1 (conj Hn' Hu')))
      | exact Hms | exact Hmsu | exact Hf_in | exact Hk | intros x Hx; rewrite PTree.gss in Hx; inv Hx; exact Hld
      | intros x Hx; cbn in Hx; intuition lia | exact Hm1 | exact Hno] end.
Qed.

Lemma tmi_eval_obj_gfx_pos : forall ge le m bmobj_p omobj ob_co on_co gn_co t45,
  (genv_cenv ge) ! M._Object = Some ob_co -> co_su ob_co = Struct ->
  field_offset (genv_cenv ge) M._header (co_members ob_co) = Errors.OK (0, Full) ->
  (genv_cenv ge) ! M._ObjectNode = Some on_co -> co_su on_co = Struct ->
  field_offset (genv_cenv ge) M._gfx (co_members on_co) = Errors.OK (0, Full) ->
  (genv_cenv ge) ! M._GraphNodeObject = Some gn_co -> co_su gn_co = Struct ->
  field_offset (genv_cenv ge) M._pos (co_members gn_co) = Errors.OK (32, Full) ->
  le ! t45 = Some (Vptr bmobj_p omobj) ->
  forall v, eval_expr ge empty_env le m
    (Efield (Efield (Efield (Ederef (Etempvar t45 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr))
      M._header (Tstruct M._ObjectNode noattr)) M._gfx (Tstruct M._GraphNodeObject noattr)) M._pos (tarray tfloat 3)) v ->
  v = Vptr bmobj_p (Ptrofs.add omobj (Ptrofs.repr 32)).
Proof.
  intros ge le m bmobj_p omobj ob_co on_co gn_co t45 Hob Hobu Hf_hd Hon Honu Hf_gx Hgn Hgnu Hf_gp Ht v He.
  inv He; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._pos _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *; repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  match goal with H : _ ! M._GraphNodeObject = Some _ |- _ => rewrite Hgn in H; inv H end;
  match goal with H : field_offset _ M._pos _ = Errors.OK _ |- _ => rewrite Hf_gp in H; inv H end.
  match goal with He : eval_expr _ _ _ _ (Efield _ M._gfx _) _ |- _ => inv He end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._gfx _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *; repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  match goal with H : _ ! M._ObjectNode = Some _ |- _ => rewrite Hon in H; inv H end;
  match goal with H : field_offset _ M._gfx _ = Errors.OK _ |- _ => rewrite Hf_gx in H; inv H end.
  match goal with He : eval_expr _ _ _ _ (Efield _ M._header _) _ |- _ => inv He end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._header _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *; repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  match goal with H : _ ! M._Object = Some _ |- _ => rewrite Hob in H; inv H end;
  match goal with H : field_offset _ M._header _ = Errors.OK _ |- _ => rewrite Hf_hd in H; inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  all: try (match goal with H : Tstruct _ _ = Tunion _ _ |- _ => discriminate end).
  all: try (match goal with H : _ ! M._GraphNodeObject = Some _ |- _ => rewrite Hgn in H; inv H; rewrite Hgnu in *; discriminate end);
       try (match goal with H : _ ! M._ObjectNode = Some _ |- _ => rewrite Hon in H; inv H; rewrite Honu in *; discriminate end);
       try (match goal with H : _ ! M._Object = Some _ |- _ => rewrite Hob in H; inv H; rewrite Hobu in *; discriminate end).
  all: try (match goal with H : _ ! _ = Some _, H0 : co_su _ = Union |- _ => congruence end).
  all: try (cbn [typeof] in *; congruence).
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end;
  rewrite Ht in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end;
  change (Ptrofs.repr 0) with Ptrofs.zero; repeat rewrite Ptrofs.add_zero; reflexivity.
Qed.

Lemma tmi_eval_ms_pos_add : forall ge le m bm ms_co k v,
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) M._pos (co_members ms_co) = Errors.OK (60, Full) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  eval_expr ge empty_env le m
    (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3))
            (Econst_int (Int.repr k) tint) (tptr tfloat)) v ->
  v = Vptr bm (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))).
Proof.
  intros ge le m bm ms_co k v Hms Hmsu Hf_p Hm He.
  inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hf : eval_expr _ _ _ _ (Efield _ M._pos _) _ |- _ => inv Hf end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._pos _) _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._pos 60 _ _ _ _ Hm Hms Hmsu Hf_p Hl) as (-> & -> & _) end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Ptrofs.add_zero_l in *; match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs; reflexivity end.
Qed.

Lemma tmi_resolve_fun : forall q (lp : Clight.program) fid fid' fn b fv,
  linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) ->
  fid' = fid -> Genv.find_symbol (globalenv lp) fid' = Some b ->
  Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fv -> fv = Internal fn.
Proof. intros q lp fid fid' fn b fv Hlo Hdm -> Hs Hfp; pose proof (tmi_linkorder_fun q lp fid fn Hlo Hdm b Hs) as Hfd; rewrite Hfd in Hfp; inv Hfp; reflexivity. Qed.

Ltac tmi_gres q lp fid fn Hlo :=
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ (Evar _ _) _) _ _ _ _ |- _ => inv Hc end;
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
  match goal with Hfp : Genv.find_funct _ (Vptr ?bl Ptrofs.zero) = Some ?fv, Hs : Genv.find_symbol _ ?id0 = Some ?bl |- _ =>
    let Heq := fresh "Heq" in assert (Heq : fv = Internal fn) by (eapply (tmi_resolve_fun q lp fid id0 fn bl fv Hlo); [vm_compute; reflexivity | reflexivity | exact Hs | exact Hfp]); subst fv end.

Lemma tmi_geo_preserves_state : forall m m' bm b_dbg bmobj_p b_env omobj istat py,
  Mem.unchanged_on (tmi_geo_W bm b_dbg bmobj_p b_env omobj m) m m' ->
  Mem.load Mint8signed m b_dbg 0 = Some (Vint Int.zero) ->
  Mem.load Mptr m bm 136 = Some (Vptr bmobj_p omobj) ->
  Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
  Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
  Mem.load Mint8signed m' b_dbg 0 = Some (Vint Int.zero) /\
  Mem.load Mptr m' bm 136 = Some (Vptr bmobj_p omobj) /\
  Mem.load Mint32 m' bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\
  Mem.load Mfloat32 m' bm 64 = Some (Vsingle py).
Proof.
  intros m m' bm b_dbg bmobj_p b_env omobj istat py Hu Hdbg Hmo Hi Hpy; repeat split;
    eapply Mem.load_unchanged_on; try exact Hu; try eassumption; intros x Hx; cbn [size_chunk Mptr Archi.ptr64] in Hx;
    [left; right; left; lia | left; left; split; [reflexivity | lia] | left; right; right; left; split; [reflexivity | lia] | right; split; [reflexivity | lia]].
Qed.

Lemma tmi_geo_input_no1410_unch : forall m m' bm b_dbg bmobj_p b_env omobj,
  Mem.unchanged_on (tmi_geo_W_nopos bm b_dbg bmobj_p b_env omobj m) m m' ->
  tmi_input_no1410 bm m -> tmi_input_no1410 bm m'.
Proof.
  intros m m' bm b_dbg bmobj_p b_env omobj Hu (inp & Hl & Hz); exists inp; split; [| exact Hz].
  eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; left; split; [reflexivity | cbn [size_chunk] in Hx; lia] | exact Hl].
Qed.
