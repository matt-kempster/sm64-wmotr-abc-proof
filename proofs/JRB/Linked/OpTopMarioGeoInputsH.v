(* OpTopMarioGeoInputsH.v — Post-floor branch of
   `mario.f_update_mario_geometry_inputs` via a compact generic
   safe-input + pure-callee + safe-field checker + gas guard discharge.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario math_util surface_collision level_update area audio_external sound_init.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClightMarioInputs OpTopMarioInputs0xA
  OpTopMarioInputsPure OpTopMarioInputsGas OpTopMarioInputsBtnJoy
  OpTopMarioInputsJoy OpTopMarioInputsFull
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopMarioGeoInputsF
  OpTopMarioGeoInputsG.

Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog sound_init.prog prog_comp_env.
Module M := mario. Module MU := math_util. Module SC := surface_collision.
Module LU := level_update. Module AR := area.
Module AE := audio_external. Module SI := sound_init.

Definition tmi_ty_eqb (t1 t2 : type) : bool := if type_eq t1 t2 then true else false.
Definition tmi_ms_ptr : type := tptr (Tstruct M._MarioState noattr).
Definition tmi_ms_st : type := Tstruct M._MarioState noattr.

Definition tmi_is_safe_or_input (s : statement) : bool :=
  match s with
  | Ssequence (Sset tid (Efield (Ederef (Etempvar m1 tm1) ts1) f1 tf1))
      (Sassign (Efield (Ederef (Etempvar m2 tm2) ts2) f2 tf2)
        (Ebinop Oor (Etempvar tid' tt') (Econst_int k tk) to_)) =>
      Pos.eqb m1 M._m && Pos.eqb m2 M._m && Pos.eqb f1 M._input && Pos.eqb f2 M._input &&
      Pos.eqb tid tid' && negb (Pos.eqb tid M._m) && negb (Pos.eqb tid M._gasLevel) &&
      tmi_ty_eqb tm1 tmi_ms_ptr && tmi_ty_eqb tm2 tmi_ms_ptr &&
      tmi_ty_eqb ts1 tmi_ms_st && tmi_ty_eqb ts2 tmi_ms_st &&
      tmi_ty_eqb tf1 tushort && tmi_ty_eqb tf2 tushort &&
      tmi_ty_eqb tt' tushort && tmi_ty_eqb tk tint && tmi_ty_eqb to_ tint &&
      existsb (Z.eqb (Int.unsigned k)) tmi_safe_input_bits
  | _ => false
  end.

Fixpoint tmi_geo_safe_stmt (s : statement) : bool :=
  if tmi_is_safe_or_input s then true
  else match s with
  | Sskip => true
  | Sset id _ => negb (Pos.eqb id M._m) && negb (Pos.eqb id M._gasLevel)
  | Sassign (Efield (Ederef (Etempvar m1 tm1) ts1) f1 tf1) _ =>
      Pos.eqb m1 M._m && tmi_ty_eqb tm1 tmi_ms_ptr && tmi_ty_eqb ts1 tmi_ms_st &&
      ((Pos.eqb f1 M._floorAngle && tmi_ty_eqb tf1 tshort) ||
       (Pos.eqb f1 M._terrainSoundAddend && tmi_ty_eqb tf1 tuint))
  | Scall (Some id) (Evar fid (Tfunction _ _ _)) _ =>
      negb (Pos.eqb id M._m) && negb (Pos.eqb id M._gasLevel) &&
      (Pos.eqb fid M._atan2s || Pos.eqb fid M._mario_get_terrain_sound_addend || Pos.eqb fid M._mario_floor_is_slippery)
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => tmi_geo_safe_stmt s1 && tmi_geo_safe_stmt s2
  | _ => false
  end.

Local Lemma tmi_exec_geo_safe_stmt :
  forall (lp : Clight.program) le m s t le' m' out bm ms_co (W : block -> Z -> Prop),
    linkorder M.prog lp -> linkorder MU.prog lp ->
    (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv (globalenv lp)) M._input (co_members ms_co) = Errors.OK (2, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._terrainSoundAddend (co_members ms_co) = Errors.OK (20, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._floorAngle (co_members ms_co) = Errors.OK (116, Full) ->
    (forall j, j = 2 \/ j = 3 -> W bm j) ->
    (forall j, (20 <= j < 24) \/ (116 <= j < 118) -> ~ W bm j) ->
    tmi_geo_safe_stmt s = true ->
    le ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m s t le' m' out ->
    out = Out_normal /\ le' ! M._m = Some (Vptr bm Ptrofs.zero) /\
    le' ! M._gasLevel = le ! M._gasLevel /\
    tmi_input_no1410 bm m' /\ Mem.unchanged_on (fun b o => W b o /\ ~ (b = bm /\ (o = 2 \/ o = 3))) m m'.
Proof.
  intros lp le m s t le' m' out bm ms_co W HloM HloMU Hms Hmsu Hf_in Hf_ts Hf_fa HW2 Hdisj Hok Hm Hno Hex.
  set (ge := globalenv lp) in *.
  set (W0 := fun b o => W b o /\ ~ (b = bm /\ (o = 2 \/ o = 3))).
  assert (Hinp_W0 : forall m1 m2, Mem.unchanged_on (fun b o => b <> bm \/ o < 2 \/ 4 <= o) m1 m2 -> Mem.unchanged_on W0 m1 m2)
    by (intros m1 m2 Hu; eapply Mem.unchanged_on_implies; [exact Hu | intros b o [_ Hn] _; destruct (peq b bm) as [-> | Hne]; [right; intuition lia | left; exact Hne]]).
  assert (Hor_ok : forall le0 m0 s0 t0 le1 m1 o0, tmi_is_safe_or_input s0 = true ->
            le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m0 ->
            exec_stmt function_entry2 ge empty_env le0 m0 s0 t0 le1 m1 o0 ->
            o0 = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\
            le1 ! M._gasLevel = le0 ! M._gasLevel /\ tmi_input_no1410 bm m1 /\ Mem.unchanged_on W0 m0 m1).
  { intros le0 m0 s0 t0 le1 m1 o0 Hor Hm0 Hn0 Hs0.
    destruct s0; cbn [tmi_is_safe_or_input] in Hor; try discriminate.
    repeat match type of Hor with context [match ?x with _ => _ end] => destruct x; try discriminate end.
    repeat match goal with Hx : _ && _ = true |- _ => apply andb_true_iff in Hx as [? ?] end.
    repeat match goal with Hx : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hx; subst end.
    repeat match goal with Hx : tmi_ty_eqb _ _ = true |- _ => unfold tmi_ty_eqb in Hx; destruct (type_eq _ _); [subst | discriminate] end.
    repeat match goal with Hx : negb _ = true |- _ => apply negb_true_iff in Hx end.
    match goal with Nm : Pos.eqb ?t M._m = false, Ng : Pos.eqb ?t M._gasLevel = false, Hex_k : existsb _ _ = true |- _ =>
      apply Pos.eqb_neq in Nm; apply Pos.eqb_neq in Ng;
      apply existsb_exists in Hex_k as (k & Hkin & Hkeq); apply Z.eqb_eq in Hkeq;
      rename Nm into Nm'; rename Ng into Ng'; rename t into tid_v end.
    match goal with Hk0 : Int.unsigned ?kv = k |- _ => replace kv with (Int.repr k) in Hs0 by (rewrite <- Hk0; apply Int.repr_unsigned)
                    | Hk0 : k = Int.unsigned ?kv |- _ => replace kv with (Int.repr k) in Hs0 by (rewrite Hk0; apply Int.repr_unsigned) end.
    assert (Hgl : le1 ! M._gasLevel = le0 ! M._gasLevel).
    { inv Hs0; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
      rewrite PTree.gso by (exact (not_eq_sym Ng')); reflexivity. }
    unfold tmi_ms_ptr, tmi_ms_st in Hs0.
    destruct (tmi_geo_or_input_safe ge le0 m0 bm ms_co tid_v k t0 le1 m1 o0 Hms Hmsu Hf_in Nm' Hkin Hm0 Hn0 Hs0) as (Ho & Hm1 & Hn1 & Hu).
    exact (conj Ho (conj Hm1 (conj Hgl (conj Hn1 (Hinp_W0 _ _ Hu))))). }
  assert (Hgen : forall e le0 m0 s0 t0 le1 m1 o0, exec_stmt function_entry2 ge e le0 m0 s0 t0 le1 m1 o0 ->
            e = empty_env -> tmi_geo_safe_stmt s0 = true ->
            le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> tmi_input_no1410 bm m0 ->
            o0 = Out_normal /\ le1 ! M._m = Some (Vptr bm Ptrofs.zero) /\
            le1 ! M._gasLevel = le0 ! M._gasLevel /\ tmi_input_no1410 bm m1 /\ Mem.unchanged_on W0 m0 m1).
  { intros e0 le0 m0 s0 t0 le1 m1 o0 Hexec.
    induction Hexec; intros He_eq Hok0 Hm0 Hno0; subst e;
      try (destruct (tmi_is_safe_or_input _) eqn:Hoi; [exact (Hor_ok _ _ _ _ _ _ _ Hoi Hm0 Hno0 ltac:(econstructor; eassumption)) |]);
      cbn [tmi_geo_safe_stmt] in Hok0; try (rewrite Hoi in Hok0); try discriminate.
  - exact (conj eq_refl (conj Hm0 (conj eq_refl (conj Hno0 (Mem.unchanged_on_refl _ _))))).
  - destruct a1; try discriminate; destruct a1; try discriminate; destruct a1; try discriminate.
    cbn [tmi_is_safe_or_input] in Hok0.
    repeat match goal with H0 : _ && _ = true |- _ => apply andb_true_iff in H0 as [? ?] end.
    repeat match goal with H0 : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H0; subst end.
    repeat match goal with H0 : tmi_ty_eqb _ _ = true |- _ => unfold tmi_ty_eqb in H0; destruct (type_eq _ _); [subst | discriminate] end.
    unfold tmi_ms_ptr, tmi_ms_st in *.
    match goal with Ho_b : orb _ _ = true |- _ => apply orb_true_iff in Ho_b as [Hb_ | Hb_] end.
    + apply andb_true_iff in Hb_ as [Hf1 Ht1]; apply Pos.eqb_eq in Hf1; subst; unfold tmi_ty_eqb in Ht1; destruct (type_eq _ _); [subst | discriminate].
      destruct (tmi_geo_assign_ms_field ge _ _ bm ms_co M._floorAngle 116 tshort Mint16signed _ _ _ _ _ W Hms Hmsu Hf_fa eq_refl ltac:(change Ptrofs.max_unsigned with 4294967295; lia) (fun j Hj Hw => Hdisj j (or_intror Hj) Hw) Hm0 ltac:(eapply exec_Sassign; eassumption)) as (_ & _ & Hu).
      split; [reflexivity | split; [exact Hm0 | split; [reflexivity | split; [destruct Hno0 as (inp & Hl & Hz); exists inp; split; [eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; apply HW2; cbn [size_chunk] in Hx; lia | exact Hl] | exact Hz] | eapply Mem.unchanged_on_implies; [exact Hu | intros b o [Hw _] _; exact Hw]]]]].
    + apply andb_true_iff in Hb_ as [Hf1 Ht1]; apply Pos.eqb_eq in Hf1; subst; unfold tmi_ty_eqb in Ht1; destruct (type_eq _ _); [subst | discriminate].
      destruct (tmi_geo_assign_ms_field ge _ _ bm ms_co M._terrainSoundAddend 20 tuint Mint32 _ _ _ _ _ W Hms Hmsu Hf_ts eq_refl ltac:(change Ptrofs.max_unsigned with 4294967295; lia) (fun j Hj Hw => Hdisj j (or_introl Hj) Hw) Hm0 ltac:(eapply exec_Sassign; eassumption)) as (_ & _ & Hu).
      split; [reflexivity | split; [exact Hm0 | split; [reflexivity | split; [destruct Hno0 as (inp & Hl & Hz); exists inp; split; [eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; apply HW2; cbn [size_chunk] in Hx; lia | exact Hl] | exact Hz] | eapply Mem.unchanged_on_implies; [exact Hu | intros b o [Hw _] _; exact Hw]]]]].
  - apply andb_true_iff in Hok0 as [N1 N2]; apply negb_true_iff, Pos.eqb_neq in N1, N2.
    split; [reflexivity | split; [rewrite PTree.gso by (exact (not_eq_sym N1)); exact Hm0 | split; [rewrite PTree.gso by (exact (not_eq_sym N2)); reflexivity | exact (conj Hno0 (Mem.unchanged_on_refl _ _))]]].
  - destruct optid; try discriminate; destruct a; try discriminate; destruct t1; try discriminate.
    apply andb_true_iff in Hok0 as [Hns Hfid]; apply andb_true_iff in Hns as [N1 N2]; apply negb_true_iff, Pos.eqb_neq in N1, N2.
    inv H0; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    assert (Hm_eq : m'0 = m0).
    { assert (Hfp_ptr : forall q fid fn b, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) ->
                Genv.find_symbol ge fid = Some b -> Genv.find_funct_ptr ge b = Some (Internal fn))
        by (intros q fid fn b Hlo Hdm Hs; pose proof (tmi_linkorder_fun q lp fid fn Hlo Hdm b Hs) as Hfd;
            unfold Genv.find_funct in Hfd; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Hfd | congruence]).
      apply orb_true_iff in Hfid as [Hf12 | Hf3]; [apply orb_true_iff in Hf12 as [Hf1 | Hf2] |].
      - apply Pos.eqb_eq in Hf1; subst i0.
        match goal with Hfp : Genv.find_funct _ (Vptr ?bl Ptrofs.zero) = Some ?fv, Hs : Genv.find_symbol _ _ = Some ?bl |- _ =>
          assert (fv = Internal MU.f_atan2s) by (eapply (tmi_resolve_fun MU.prog lp MU._atan2s M._atan2s MU.f_atan2s bl fv HloMU); [vm_compute; reflexivity | reflexivity | exact Hs | exact Hfp]); subst fv end.
        match goal with Hfc : eval_funcall _ _ _ (Internal MU.f_atan2s) _ _ _ _ |- _ =>
          exact (proj1 (tmi_atan2s_pure ge m0 _ _ _ _ (fun b Hs => Hfp_ptr MU.prog MU._atan2_lookup MU.f_atan2_lookup b HloMU ltac:(vm_compute; reflexivity) Hs) Hfc)) end.
      - apply Pos.eqb_eq in Hf2; subst i0.
        match goal with Hfp : Genv.find_funct _ (Vptr ?bl Ptrofs.zero) = Some ?fv, Hs : Genv.find_symbol _ _ = Some ?bl |- _ =>
          assert (fv = Internal M.f_mario_get_terrain_sound_addend) by (eapply (tmi_resolve_fun M.prog lp M._mario_get_terrain_sound_addend M._mario_get_terrain_sound_addend M.f_mario_get_terrain_sound_addend bl fv HloM); [vm_compute; reflexivity | reflexivity | exact Hs | exact Hfp]); subst fv end.
        match goal with Hfc : eval_funcall _ _ _ (Internal M.f_mario_get_terrain_sound_addend) _ _ _ _ |- _ =>
          exact (proj1 (eval_funcall_pure_no_mem ge m0 M.f_mario_get_terrain_sound_addend _ _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hfc)) end.
      - apply Pos.eqb_eq in Hf3; subst i0.
        match goal with Hfp : Genv.find_funct _ (Vptr ?bl Ptrofs.zero) = Some ?fv, Hs : Genv.find_symbol _ _ = Some ?bl |- _ =>
          assert (fv = Internal M.f_mario_floor_is_slippery) by (eapply (tmi_resolve_fun M.prog lp M._mario_floor_is_slippery M._mario_floor_is_slippery M.f_mario_floor_is_slippery bl fv HloM); [vm_compute; reflexivity | reflexivity | exact Hs | exact Hfp]); subst fv end.
        match goal with Hfc : eval_funcall _ _ _ (Internal M.f_mario_floor_is_slippery) _ _ _ _ |- _ =>
          exact (proj1 (tmi_mario_floor_is_slippery_pure ge m0 _ _ _ _ (fun b Hs => Hfp_ptr M.prog M._mario_get_floor_class M.f_mario_get_floor_class b HloM ltac:(vm_compute; reflexivity) Hs) Hfc)) end. }
    subst m'0; cbn [set_opttemp]; split; [reflexivity | split; [rewrite PTree.gso by (exact (not_eq_sym N1)); exact Hm0 | split; [rewrite PTree.gso by (exact (not_eq_sym N2)); reflexivity | exact (conj Hno0 (Mem.unchanged_on_refl _ _))]]].
  - destruct (tmi_is_safe_or_input (Ssequence s1 s2)) eqn:Hoi;
      [exact (Hor_ok _ _ _ _ _ _ _ Hoi Hm0 Hno0 ltac:(eapply exec_Sseq_1; eassumption)) |].
    apply andb_true_iff in Hok0 as [H1 H2]; destruct (IHHexec1 eq_refl H1 Hm0 Hno0) as (_ & Hm1 & Hg1 & Hn1 & Hu1).
    destruct (IHHexec2 eq_refl H2 Hm1 Hn1) as (Ho2 & Hm2 & Hg2 & Hn2 & Hu2).
    exact (conj Ho2 (conj Hm2 (conj (eq_trans Hg2 Hg1) (conj Hn2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
  - destruct (tmi_is_safe_or_input (Ssequence s1 s2)) eqn:Hoi;
      [exact (Hor_ok _ _ _ _ _ _ _ Hoi Hm0 Hno0 ltac:(eapply exec_Sseq_2; eassumption)) |].
    apply andb_true_iff in Hok0 as [H1 _]; destruct (IHHexec eq_refl H1 Hm0 Hno0) as [Ho _]; congruence.
  - apply andb_true_iff in Hok0 as [H1 H2]; destruct b; [exact (IHHexec eq_refl H1 Hm0 Hno0) | exact (IHHexec eq_refl H2 Hm0 Hno0)].
  }
  exact (Hgen _ _ _ _ _ _ _ _ Hex eq_refl Hok Hm Hno).
Qed.

(** Check that the entire prefix of `if (m->floor != NULL)` before the poison-gas
    check satisfies `tmi_geo_safe_stmt`. *)
Lemma tmi_geo_safe_prefix_check :
  match fn_body M.f_update_mario_geometry_inputs with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence _ (Sifthenelse _ (Ssequence a (Ssequence b (Ssequence c (Ssequence d (Ssequence e (Ssequence f _)))))) _)))))))) =>
    tmi_geo_safe_stmt a && tmi_geo_safe_stmt b && tmi_geo_safe_stmt c &&
    tmi_geo_safe_stmt d && tmi_geo_safe_stmt e && tmi_geo_safe_stmt f
  | _ => false end = true.
Proof. vm_compute; reflexivity. Qed.

(** Discharges `if (m->pos[1] < gasLevel - 100.0f) m->input |= 256;`! *)
Local Lemma tmi_geo_gas_guard_skip :
  forall (ge : genv) le m bm ms_co py tr le' m' out,
    (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv ge) M._pos (co_members ms_co) = Errors.OK (60, Full) ->
    le ! M._m = Some (Vptr bm Ptrofs.zero) ->
    le ! M._gasLevel = Some (Vsingle pg_neg11000) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset M._t'13 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
        (Sifthenelse (Ebinop Olt (Etempvar M._t'13 tfloat) (Ebinop Osub (Etempvar M._gasLevel tfloat) (Econst_single (Float32.of_bits (Int.repr 1120403456)) tfloat) tfloat) tint)
          (Ssequence (Sset M._t'14 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort))
            (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._input tushort) (Ebinop Oor (Etempvar M._t'14 tushort) (Econst_int (Int.repr 256) tint) tint))) Sskip))
      tr le' m' out ->
    m' = m /\ out = Out_normal.
Proof.
  intros ge le m bm ms_co py tr le' m' out Hms Hmsu Hf_pos Hm Hgas Hpy Hpy_ge Hex.
  inv Hex; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'13 _) _ _ _ _ |- _ => inv Hs; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'13 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    pose proof (tmi_eval_ms_pos_add ge le _ bm ms_co 1 _ Hms Hmsu Hf_pos Hm He) as Hpa; inv Hpa end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Hl : Mem.loadv Mfloat32 _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hl; replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1))))) with 64 in Hl by (vm_compute; reflexivity);
    rewrite Hpy in Hl; inv Hl end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar M._t'13 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hs : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hs; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar M._gasLevel _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gso in * by discriminate; rewrite Hgas in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_sub, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast in Hs; cbn [typeof Archi.ptr64] in Hs; cbn in Hs; inv Hs end.
  rewrite tmi_gas_threshold_exact in *.
  match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast in Hs; cbn [typeof Archi.ptr64] in Hs; cbn in Hs; inv Hs end.
  cbn [typeof bool_val classify_bool Archi.ptr64 Val.of_bool] in *.
  rewrite Hpy_ge in *; destruct b; [change (Int.eq Int.zero Int.zero) with true in *; discriminate |].
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; split; reflexivity end.
Qed.

Lemma tmi_geo_post_floor_branch :
  forall (lp : Clight.program) le m m' tr le' out bm ms_co py (W : block -> Z -> Prop),
    linkorder M.prog lp -> linkorder MU.prog lp -> linkorder LU.prog lp ->
    linkorder AR.prog lp -> linkorder AE.prog lp -> linkorder SI.prog lp ->
    (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv (globalenv lp)) M._input (co_members ms_co) = Errors.OK (2, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._terrainSoundAddend (co_members ms_co) = Errors.OK (20, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._invincTimer (co_members ms_co) = Errors.OK (38, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._pos (co_members ms_co) = Errors.OK (60, Full) ->
    field_offset (genv_cenv (globalenv lp)) M._floorAngle (co_members ms_co) = Errors.OK (116, Full) ->
    le ! M._m = Some (Vptr bm Ptrofs.zero) ->
    le ! M._gasLevel = Some (Vsingle pg_neg11000) ->
    tmi_input_no1410 bm m ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall j, j = 2 \/ j = 3 -> W bm j) ->
    (forall j, 64 <= j < 68 -> W bm j) ->
    (forall j, (20 <= j < 24) \/ (38 <= j < 40) \/ (116 <= j < 118) -> ~ W bm j) ->
    tmi_geo_globals_disj (globalenv lp) W ->
    tmi_audio_globals_disj (globalenv lp) W ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (match fn_body M.f_update_mario_geometry_inputs with
       | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ b_if)))))) => b_if
       | _ => Sskip end)
      tr le' m' out ->
    tmi_input_no1410 bm m' /\ Mem.unchanged_on (fun b o => W b o /\ ~ (b = bm /\ (o = 2 \/ o = 3))) m m'.
Proof.
  intros lp le m m' tr le' out bm ms_co py W
    HloM HloMU HloLU HloAR HloAE HloSI Hms Hmsu Hf_in Hf_ts Hf_inv Hf_pos Hf_fa
    Hm Hgas Hno Hpy Hpy_ge Hval HW2 HW64 Hdisj_bm Hgd Hag Hex.
  set (ge := globalenv lp) in *.
  set (W0 := fun b o => W b o /\ ~ (b = bm /\ (o = 2 \/ o = 3))).
  cbn [fn_body M.f_update_mario_geometry_inputs] in Hex;
  inv Hex; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'12 _) _ _ _ _ |- _ => inv Hs; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'12 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - (* `m->floor != NULL`: run 6 safe steps via `tmi_exec_geo_safe_stmt`, then skip poison gas *)
    assert (Hchk := tmi_geo_safe_prefix_check); cbn [fn_body M.f_update_mario_geometry_inputs] in Hchk.
    repeat match goal with H0 : _ && _ = true |- _ => apply andb_true_iff in H0 as [? ?] end.
    assert (Hstep : forall m_s le0 m0 s0 s1 tr0 le1 m1 o0, tmi_geo_safe_stmt s0 = true ->
              le0 ! M._m = Some (Vptr bm Ptrofs.zero) -> le0 ! M._gasLevel = Some (Vsingle pg_neg11000) ->
              tmi_input_no1410 bm m0 -> Mem.unchanged_on W0 m_s m0 ->
              exec_stmt function_entry2 ge empty_env le0 m0 (Ssequence s0 s1) tr0 le1 m1 o0 ->
              exists t2 la ma, la ! M._m = Some (Vptr bm Ptrofs.zero) /\ la ! M._gasLevel = Some (Vsingle pg_neg11000) /\
                tmi_input_no1410 bm ma /\ Mem.unchanged_on W0 m_s ma /\ exec_stmt function_entry2 ge empty_env la ma s1 t2 le1 m1 o0).
    { intros m_s le0 m0 s0 s1 tr0 le1 m1_ o0 Hs0 Hm0 Hg0 Hn0 Hu0 Hsq;
      assert (Hsafe : forall t0 l0 mm0 oo0, exec_stmt function_entry2 ge empty_env le0 m0 s0 t0 l0 mm0 oo0 ->
                oo0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ l0 ! M._gasLevel = Some (Vsingle pg_neg11000) /\
                tmi_input_no1410 bm mm0 /\ Mem.unchanged_on W0 m0 mm0)
        by (intros t0 l0 mm0 oo0 He0; pose proof (tmi_exec_geo_safe_stmt lp le0 m0 s0 t0 l0 mm0 oo0 bm ms_co W HloM HloMU Hms Hmsu Hf_in Hf_ts Hf_fa HW2 (fun j Hj => Hdisj_bm j (match Hj with or_introl h => or_introl h | or_intror h => or_intror (or_intror h) end)) Hs0 Hm0 Hn0 He0) as (a & b0 & c & d & e); rewrite Hg0 in c; exact (conj a (conj b0 (conj c (conj d e)))));
      inv Hsq; [match goal with Ha : exec_stmt _ _ _ _ _ s0 _ _ _ _, Hb : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
                  destruct (Hsafe _ _ _ _ Ha) as (_ & Hm1' & Hg1' & Hn1' & Hu1'); eexists; eexists; eexists;
                  exact (conj Hm1' (conj Hg1' (conj Hn1' (conj (Mem.unchanged_on_trans _ _ _ _ Hu0 Hu1') Hb)))) end
               | match goal with Ha : exec_stmt _ _ _ _ _ s0 _ _ _ _ |- _ => destruct (Hsafe _ _ _ _ Ha) as [Ho _]; congruence end]. }
    assert (Hm1 : (PTree.set M._t'12 v le) ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by discriminate; exact Hm).
    assert (Hg1 : (PTree.set M._t'12 v le) ! M._gasLevel = Some (Vsingle pg_neg11000)) by (rewrite PTree.gso by discriminate; exact Hgas).
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply Hstep in Hx; [| eassumption | exact Hm1 | exact Hg1 | exact Hno | apply Mem.unchanged_on_refl];
      destruct Hx as (? & ? & ? & Hm2 & Hg2 & Hn2 & Hu2 & Hr2);
      eapply Hstep in Hr2; [| eassumption | exact Hm2 | exact Hg2 | exact Hn2 | exact Hu2];
      destruct Hr2 as (? & ? & ? & Hm3 & Hg3 & Hn3 & Hu3 & Hr3);
      eapply Hstep in Hr3; [| eassumption | exact Hm3 | exact Hg3 | exact Hn3 | exact Hu3];
      destruct Hr3 as (? & ? & ? & Hm4 & Hg4 & Hn4 & Hu4 & Hr4);
      eapply Hstep in Hr4; [| eassumption | exact Hm4 | exact Hg4 | exact Hn4 | exact Hu4];
      destruct Hr4 as (? & ? & ? & Hm5 & Hg5 & Hn5 & Hu5 & Hr5);
      eapply Hstep in Hr5; [| eassumption | exact Hm5 | exact Hg5 | exact Hn5 | exact Hu5];
      destruct Hr5 as (? & ? & ? & Hm6 & Hg6 & Hn6 & Hu6 & Hr6);
      eapply Hstep in Hr6; [| eassumption | exact Hm6 | exact Hg6 | exact Hn6 | exact Hu6];
      destruct Hr6 as (? & ? & ? & Hm7 & Hg7 & Hn7 & Hu7 & Hr7) end.
    assert (Hpy7 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact Hu7 | intros xo Hx; split; [apply HW64; cbn [size_chunk] in Hx; lia | intros [_ H2_]; cbn [size_chunk] in Hx; lia] | exact Hpy]).
    destruct (tmi_geo_gas_guard_skip ge _ _ bm ms_co py _ _ _ _ Hms Hmsu Hf_pos Hm7 Hg7 Hpy7 Hpy_ge Hr7) as [-> _].
    exact (conj Hn7 Hu7).
  - (* `m->floor == NULL`: `level_trigger_warp(m, 18)` *)
    tmi_gres LU.prog lp LU._level_trigger_warp LU.f_level_trigger_warp HloLU.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
    match goal with Hevl : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hevl; match goal with He1 : eval_exprlist _ _ _ _ _ _ _ |- _ => inv He1; match goal with He0 : eval_exprlist _ _ _ _ [] _ _ |- _ => inv He0 end end end.
    repeat match goal with He : eval_expr _ _ _ _ (Etempvar M._m _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite PTree.gso in * by discriminate; rewrite Hm in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
    repeat match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hsc; inv Hsc end.
    match goal with Hfc : eval_funcall _ _ _ (Internal LU.f_level_trigger_warp) _ _ _ _ |- _ =>
      pose proof (tmi_level_trigger_warp_18_frame lp _ bm _ m' _ ms_co W HloAR HloAE HloSI Hms Hmsu Hf_inv Hval Hgd Hag ltac:(intros j Hj; apply (Hdisj_bm j); right; left; exact Hj) Hfc) as Hu end.
    split; [destruct Hno as (inp & Hl & Hz); exists inp; split; [eapply Mem.load_unchanged_on; [exact Hu | intros x Hx; apply HW2; cbn [size_chunk] in Hx; lia | exact Hl] | exact Hz]
           | eapply Mem.unchanged_on_implies; [exact Hu | intros b o [Hw _] _; exact Hw]].
Qed.
