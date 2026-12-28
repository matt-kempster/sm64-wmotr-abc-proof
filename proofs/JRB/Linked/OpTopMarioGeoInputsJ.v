(* OpTopMarioGeoInputsJ.v — Closes Stub #4: discharges
   `OpTopMarioInputsFull.tmi_geometry_inputs_step_hyp` and exports the
   top-level `tmi_update_mario_inputs_0xA_and_hazards_closed` theorem.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario mario_step math_util surface_collision level_update area audio_external sound_init.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClightMarioInputs OpTopMarioInputs0xA
  OpTopMarioInputsPure OpTopMarioInputsGas OpTopMarioInputsBtnJoy
  OpTopMarioInputsJoy OpTopMarioInputsFull OpTopMarioInputsWrap
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopMarioGeoInputsC
  OpTopMarioGeoInputsD OpTopMarioGeoInputsE OpTopMarioGeoInputsF
  OpTopMarioGeoInputsG OpTopMarioGeoInputsH OpTopMarioGeoInputsI.

Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog sound_init.prog prog_comp_env.
Module M := mario. Module MS := mario_step. Module MU := math_util.
Module SC := surface_collision. Module LU := level_update.
Module AR := area. Module AE := audio_external. Module SI := sound_init.

Theorem tmi_geometry_inputs_step_at :
  forall (lp : Clight.program) bm b_dbg bmobj_p omobj istat m_in m' t vres,
    linkorder M.prog lp -> linkorder MU.prog lp -> linkorder SC.prog lp ->
    linkorder LU.prog lp -> linkorder AR.prog lp -> linkorder AE.prog lp -> linkorder SI.prog lp ->
    b_dbg <> bm -> bmobj_p <> bm -> Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus ->
    (forall b_env,
       Genv.find_symbol (globalenv lp) SC._gEnvironmentRegions = Some b_env ->
       b_env <> bm /\
       (exists py_gfx, Mem.load Mfloat32 m_in bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx) /\
          Float32.cmp Clt py_gfx (Float32.of_int (Int.repr (-11100))) = false) /\
       tmi_geo_all_globals_disj (globalenv lp) m_in bm b_dbg bmobj_p b_env /\
       Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m_in)) ->
    tmi_input_no1410 bm m_in ->
    (exists py, Mem.load Mfloat32 m_in bm 64 = Some (Vsingle py) /\
       Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) ->
    (exists b_env,
       Genv.find_symbol (globalenv lp) SC._gEnvironmentRegions = Some b_env /\
       env_regions_no_poison_gas m_in b_env /\
       (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm)) ->
    Mem.load Mint8signed m_in b_dbg 0 = Some (Vint Int.zero) ->
    Mem.load Mptr m_in bm 136 = Some (Vptr bmobj_p omobj) ->
    Mem.load Mint32 m_in bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal M.f_update_mario_geometry_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    tmi_input_no1410 bm m' /\
    Mem.load Mint8signed m' b_dbg 0 = Some (Vint Int.zero) /\
    Mem.load Mptr m' bm 136 = Some (Vptr bmobj_p omobj) /\
    Mem.load Mint32 m' bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat).
Proof.
  intros lp bm b_dbg bmobj_p omobj istat m_in m' t vres HloM HloMU HloSC HloLU HloAR HloAE HloSI Hdbg_ne Hmo_ne Hom_mod Hpre
    Hn0 (py0 & Hpy0 & Hpy0_ge) (b_env & Hsym_env & Hgas0 & Henv_disj) Hdbg0 Hmo0 Histat0 Hfc.
  set (ge := globalenv lp) in *.
  destruct (Hpre b_env Hsym_env) as (Henv_ne & (py_gfx & Hpy_gfx & Hpy_gfx_ge) & Hall_gd & Hple0).
  set (W_np := tmi_geo_W_nopos bm b_dbg bmobj_p b_env omobj m_in).
  set (W := tmi_geo_W bm b_dbg bmobj_p b_env omobj m_in).
  destruct (tmi_geo_disj_from_all ge m_in bm b_dbg bmobj_p b_env omobj Hall_gd) as (Hgd_W & Hag_W & Hgd_np).
  assert (Hval0 : forall b o, W b o -> Mem.valid_block m_in b)
    by exact (tmi_geo_W_valid m_in bm b_dbg bmobj_p b_env omobj istat py_gfx py0 Hn0 Hdbg0 Hmo0 Histat0 Hpy_gfx Hpy0 Hgas0).
  assert (Hval0_np : forall b o, W_np b o -> Mem.valid_block m_in b) by (intros b o Hw; exact (Hval0 b o (or_introl Hw))).
  assert (Hdisj_bm : forall j, (20 <= j < 24) \/ (38 <= j < 40) \/ (60 <= j < 72) \/ (100 <= j < 120) -> ~ W_np bm j).
  { intros j Hj Hw; destruct Hw as [[_ [-> | [-> | H136]]] | [[Heq _] | [[Heq _] | [[Heq _] | [[Heq _] | (ber & oer & Hld & Heq)]]]]];
      try lia; try congruence; exact (Henv_disj ber oer Hld (eq_sym Heq)). }
  assert (Hdisj_W : forall j, (20 <= j < 24) \/ (38 <= j < 40) \/ (100 <= j < 120) -> ~ W bm j).
  { intros j Hj [Hnp | [_ H64]]; [apply (Hdisj_bm j); [intuition lia | exact Hnp] | intuition lia]. }
  assert (Hval_np : forall m1, Mem.unchanged_on W_np m_in m1 -> forall b o, W_np b o -> Mem.valid_block m1 b)
    by (intros m1 Hu b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu (Hval0_np b o Hw))).
  assert (Hval_W : forall m1, Mem.unchanged_on W_np m_in m1 -> forall b o, W b o -> Mem.valid_block m1 b)
    by (intros m1 Hu b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu (Hval0 b o Hw))).
  assert (Hple_u : forall m1, Mem.unchanged_on W_np m_in m1 -> Ple (Genv.genv_next ge) (Mem.nextblock m1))
    by (intros m1 Hu; exact (Pos.le_trans _ _ _ Hple0 (Mem.unchanged_on_nextblock _ _ _ Hu))).
  assert (HW_to_np : forall m1 m2, Mem.unchanged_on W m1 m2 -> Mem.unchanged_on W_np m1 m2)
    by (intros m1 m2 Hu; eapply Mem.unchanged_on_implies; [exact Hu | intros b o Hw _; exact (or_introl Hw)]).
  destruct (tmi_geo_offsets_lp lp HloM HloSC) as
    (ms_co & ob_co & on_co & gn_co & wcd_co & Hms & Hmsu & Hf_in & Hf_ts & Hf_inv & Hf_pos & Hf_c & Hf_f & Hf_ch & Hf_fh & Hf_fa & Hf_wl & Hf_mo &
     Hob & Hobu & Hf_hd & Hon & Honu & Hf_gx & Hgn & Hgnu & Hf_gp & Hwcd & Hwcdu & Hfx & Hfy & Hfz & Hfoff & Hfrad & Hfnw & Hfw).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars M.f_update_mario_geometry_inputs] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params M.f_update_mario_geometry_inputs bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body M.f_update_mario_geometry_inputs] in Hb; rename Hb into Hb0 end.
  match goal with H : tmi_input_no1410 bm ?mi |- _ => rename mi into m_in end.
  set (le0 := PTree.set M._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps M.f_update_mario_geometry_inputs))).
  assert (Hm0 : le0 ! M._m = Some (Vptr bm Ptrofs.zero)) by (unfold le0; rewrite PTree.gss; reflexivity).
  (* Step 1: f32_find_wall_collision(pos, 60, 50) *)
  assert (Hfwc_disj : forall j, 60 <= j < 72 -> ~ W_np bm j) by (intros j Hj; exact (Hdisj_bm j (or_intror (or_intror (or_introl Hj))))).
  inv Hb0; [| match goal with H : exec_stmt _ _ _ _ _ (Scall None (Evar M._f32_find_wall_collision _) _) _ _ _ _ |- _ =>
    eapply tmi_fwc_call_step in H; [destruct H as [Ho _]; congruence | exact HloSC | exact Hms | exact Hmsu | exact Hf_pos | exact Hwcd | exact Hwcdu | exact Hfx | exact Hfy | exact Hfz | exact Hfoff | exact Hfrad | exact Hfnw | exact Hfw | exact Hm0 | exact Hval0_np | exact Hple0 | exact Hgd_np | exact Hfwc_disj | exact Hpy0] end].
  match goal with H : exec_stmt _ _ _ _ _ (Scall None (Evar M._f32_find_wall_collision _) _) _ _ _ _ |- _ =>
    eapply tmi_fwc_call_step in H; [destruct H as (_ & -> & Hu1 & Hpy1) | exact HloSC | exact Hms | exact Hmsu | exact Hf_pos | exact Hwcd | exact Hwcdu | exact Hfx | exact Hfy | exact Hfz | exact Hfoff | exact Hfrad | exact Hfnw | exact Hfw | exact Hm0 | exact Hval0_np | exact Hple0 | exact Hgd_np | exact Hfwc_disj | exact Hpy0] end.
  (* Step 2: f32_find_wall_collision(pos, 30, 24) *)
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv Hx; [| match goal with H : exec_stmt _ _ _ _ _ (Scall None (Evar M._f32_find_wall_collision _) _) _ _ _ _ |- _ =>
      eapply tmi_fwc_call_step in H; [destruct H as [Ho _]; congruence | exact HloSC | exact Hms | exact Hmsu | exact Hf_pos | exact Hwcd | exact Hwcdu | exact Hfx | exact Hfy | exact Hfz | exact Hfoff | exact Hfrad | exact Hfnw | exact Hfw | exact Hm0 | exact (Hval_np _ Hu1) | exact (Hple_u _ Hu1) | exact Hgd_np | exact Hfwc_disj | exact Hpy1] end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Scall None (Evar M._f32_find_wall_collision _) _) _ _ _ _ |- _ =>
    eapply tmi_fwc_call_step in H; [destruct H as (_ & -> & Hu2_0 & Hpy2) | exact HloSC | exact Hms | exact Hmsu | exact Hf_pos | exact Hwcd | exact Hwcdu | exact Hfx | exact Hfy | exact Hfz | exact Hfoff | exact Hfrad | exact Hfnw | exact Hfw | exact Hm0 | exact (Hval_np _ Hu1) | exact (Hple_u _ Hu1) | exact Hgd_np | exact Hfwc_disj | exact Hpy1] end.
  assert (Hu2 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2_0]).
  (* Step 3: m->floorHeight = find_floor(pos, &m->floor) *)
  assert (Hff_d1 : forall j, 104 <= j < 108 -> ~ W bm j) by (intros j Hj; apply (Hdisj_W j); right; right; lia).
  assert (Hff_d2 : forall j, 112 <= j < 116 -> ~ W bm j) by (intros j Hj; apply (Hdisj_W j); right; right; lia).
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv Hx; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
      eapply tmi_find_floor_step in H; [destruct H as [Ho _]; congruence | exact HloSC | exact Hms | exact Hmsu | exact Hf_f | exact Hf_fh | exact Hm0 | discriminate | discriminate | discriminate | discriminate | exact (Hval_W _ Hu2) | exact Hgd_W | exact Hff_d1 | exact Hff_d2] end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
    eapply tmi_find_floor_step in H; [destruct H as (_ & Hm3 & Hu3_w) | exact HloSC | exact Hms | exact Hmsu | exact Hf_f | exact Hf_fh | exact Hm0 | discriminate | discriminate | discriminate | discriminate | exact (Hval_W _ Hu2) | exact Hgd_W | exact Hff_d1 | exact Hff_d2] end.
  assert (Hu3 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu2 | exact (HW_to_np _ _ Hu3_w)]).
  assert (Hpy3 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py0)) by (eapply Mem.load_unchanged_on; [exact Hu3_w | intros xo Hx; right; cbn [size_chunk] in Hx; lia | exact Hpy2]).
  (* Step 4: if (m->floor == NULL) { vec3f_copy(m->pos, marioObj->header.gfx.pos); m->floorHeight = find_floor(...); } *)
  assert (Hst4 : forall le_a m_a tr_a le_b m_b o_a,
            le_a ! M._m = Some (Vptr bm Ptrofs.zero) -> Mem.unchanged_on W_np m_in m_a ->
            Mem.load Mfloat32 m_a bm 64 = Some (Vsingle py0) ->
            exec_stmt function_entry2 ge empty_env le_a m_a
              (match fn_body M.f_update_mario_geometry_inputs with
               | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s4 _))) => s4 | _ => Sskip end)
              tr_a le_b m_b o_a ->
            o_a = Out_normal /\ le_b ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W_np m_a m_b /\
            exists py, Mem.load Mfloat32 m_b bm 64 = Some (Vsingle py) /\ Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false).
  { intros le_a m_a tr_a le_b m_b o_a Hma Hua Hpya Hs4; cbn [fn_body M.f_update_mario_geometry_inputs] in Hs4.
    inv Hs4; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'41 _) _ _ _ _ |- _ => inv H; congruence end].
    match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'41 _) _ _ _ _ |- _ => inv H end.
    match goal with Hif : exec_stmt _ _ _ ?le1 _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      assert (Hma' : le1 ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by discriminate; exact Hma);
      inv Hif end.
    destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj eq_refl (conj Hma' (conj (Mem.unchanged_on_refl _ _) (ex_intro _ py0 (conj Hpya Hpy0_ge))))) end].
    assert (Hcp : forall l0 m0 t0 l1 m1 o0, l0 ! M._m = Some (Vptr bm Ptrofs.zero) -> Mem.unchanged_on W_np m_in m0 ->
              exec_stmt function_entry2 ge empty_env l0 m0
                (Ssequence (Sset M._t'45 (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._marioObj (tptr (Tstruct M._Object noattr))))
                  (Scall None (Evar M._vec3f_copy (Tfunction [tptr tfloat; tptr tfloat] (tptr tvoid) cc_default))
                    [Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3);
                     Efield (Efield (Efield (Ederef (Etempvar M._t'45 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr)) M._header (Tstruct M._ObjectNode noattr)) M._gfx (Tstruct M._GraphNodeObject noattr)) M._pos (tarray tfloat 3)])) t0 l1 m1 o0 ->
              o0 = Out_normal /\ l1 ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W_np m0 m1 /\ Mem.load Mfloat32 m1 bm 64 = Some (Vsingle py_gfx)).
    { intros lc0 mc0 tc0 lc1 mc1 oc0 Hl0 Hu0 Hcp0;
      inv Hcp0; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'45 _) _ _ _ _ |- _ => inv H; congruence end].
      match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'45 _) _ _ _ _ |- _ => inv H end.
      match goal with He : eval_expr _ _ _ _ (Efield _ M._marioObj _) _ |- _ => inv He end.
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._marioObj _) _ _ _ |- _ =>
        pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._marioObj 136 _ _ _ _ Hl0 Hms Hmsu Hf_mo Hl) as (-> & -> & ->) end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| cbn [access_mode] in *; discriminate | cbn [access_mode] in *; discriminate] end.
      cbn [tptr access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
      match type of Hu0 with Mem.unchanged_on _ _ ?mm => rename mm into mc0 end.
      assert (Hmo_m0 : Mem.load Mptr mc0 bm 136 = Some (Vptr bmobj_p omobj))
        by (eapply Mem.load_unchanged_on; [exact Hu0 | intros xo Hx; left; split; [reflexivity | right; right; unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; lia] | exact Hmo0]).
      match goal with Hlv : Mem.loadv Mptr _ _ = Some _ |- _ =>
        rewrite Ptrofs.add_zero_l in Hlv; unfold Mem.loadv in Hlv; change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in Hlv; rewrite Hmo_m0 in Hlv; inv Hlv end.
      match goal with Hcall : exec_stmt _ _ _ ?le1 _ (Scall None (Evar M._vec3f_copy _) _) _ _ _ _ |- _ =>
        assert (Hl45 : le1 ! M._t'45 = Some (Vptr bmobj_p omobj)) by (rewrite PTree.gss; reflexivity);
        assert (Hl0m : le1 ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by discriminate; exact Hl0) end.
      tmi_gres MU.prog lp MU._vec3f_copy MU.f_vec3f_copy HloMU.
      match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
      repeat match goal with Hev : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hev end;
      match goal with He0 : eval_exprlist _ _ _ _ [] _ _ |- _ => inv He0 end.
      match goal with He_d : eval_expr _ _ _ _ (Efield (Ederef (Etempvar M._m _) _) M._pos _) _ |- _ =>
        inv He_d; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
        match goal with Hl : eval_lvalue _ _ _ _ (Efield _ M._pos _) _ _ _ |- _ =>
          pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co M._pos 60 _ _ _ _ Hl0m Hms Hmsu Hf_pos Hl) as (-> & -> & _) end; rewrite Ptrofs.add_zero_l in * end.
      match goal with He_s : eval_expr _ _ _ _ (Efield (Efield (Efield _ M._header _) M._gfx _) M._pos _) _ |- _ =>
        pose proof (tmi_eval_obj_gfx_pos ge _ mc0 bmobj_p omobj ob_co on_co gn_co M._t'45 Hob Hobu Hf_hd Hon Honu Hf_gx Hgn Hgnu Hf_gp Hl45 _ He_s) as -> end.
      repeat match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc0; cbn [typeof Archi.ptr64 tptr tfloat] in Hsc0; inv Hsc0 end.
      assert (Hbm_val : Mem.valid_block mc0 bm) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hmo_m0) 136 (ltac:(unfold Mptr; cbn [size_chunk Archi.ptr64]; lia)))).
      assert (Hpy_gx_m0 : Mem.load Mfloat32 mc0 bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx))
        by (eapply Mem.load_unchanged_on; [exact Hu0 | intros xo Hx; right; right; right; left; split; [reflexivity | cbn [size_chunk] in Hx; lia] | exact Hpy_gfx]).
      assert (Hmod_s : Ptrofs.unsigned (Ptrofs.add omobj (Ptrofs.repr 32)) + 12 <= Ptrofs.modulus)
        by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr 32) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range omobj); change Ptrofs.max_unsigned with 4294967295; change Ptrofs.modulus with 4294967296 in Hom_mod; lia); lia).
      assert (Ho_s4 : Ptrofs.unsigned (Ptrofs.add omobj (Ptrofs.repr 32)) + 4 = Ptrofs.unsigned omobj + 36)
        by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr 32) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range omobj); change Ptrofs.max_unsigned with 4294967295; change Ptrofs.modulus with 4294967296 in Hom_mod; lia); lia).
      assert (Hmod_d : Ptrofs.unsigned (Ptrofs.repr 60) + 12 <= Ptrofs.modulus)
        by (change (Ptrofs.unsigned (Ptrofs.repr 60)) with 60; change Ptrofs.modulus with 4294967296; lia).
      assert (Hdisj_cp : forall xo, Ptrofs.unsigned (Ptrofs.repr 60) <= xo < Ptrofs.unsigned (Ptrofs.repr 60) + 12 -> ~ W_np bm xo)
        by (intros xo Hx; apply Hdisj_bm; right; right; left; change (Ptrofs.unsigned (Ptrofs.repr 60)) with 60 in Hx; lia).
      match goal with Hfc0 : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ _ _ |- _ =>
        destruct (tmi_vec3f_copy_frame ge mc0 bm (Ptrofs.repr 60) bmobj_p (Ptrofs.add omobj (Ptrofs.repr 32)) _ mc1 _ W_np
                    Hmod_d Hmod_s Hbm_val (Hval_np _ Hu0) Hdisj_cp Hfc0) as [Hu_cp Hcp_y] end.
      cbn [set_opttemp]; split; [reflexivity | split; [exact Hl0m | split; [exact Hu_cp |]]].
      specialize (Hcp_y py_gfx (or_introl (not_eq_sym Hmo_ne)) ltac:(rewrite Ho_s4; exact Hpy_gx_m0)); change (Ptrofs.unsigned (Ptrofs.repr 60) + 4) with 64 in Hcp_y; exact Hcp_y. }
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx; [| match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'45 _) _) _ _ _ _ |- _ => destruct (Hcp _ _ _ _ _ _ Hma' Hua H0) as [Ho _]; congruence end] end.
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'45 _) _) _ _ _ _ |- _ => destruct (Hcp _ _ _ _ _ _ Hma' Hua H0) as (_ & Hmc & Huc & Hpyc) end.
    assert (Hu_mc : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hua | exact Huc]).
    match goal with Hff : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
      destruct (tmi_find_floor_step lp _ _ bm ms_co W M._t'42 M._t'43 M._t'44 M._t'2 _ _ _ _ HloSC Hms Hmsu Hf_f Hf_fh Hmc ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) (Hval_W _ Hu_mc) Hgd_W Hff_d1 Hff_d2 Hff) as (Ho & Hmf & Huf_w) end.
    split; [exact Ho | split; [exact Hmf | split; [eapply Mem.unchanged_on_trans; [exact Huc | exact (HW_to_np _ _ Huf_w)] | exists py_gfx; split; [eapply Mem.load_unchanged_on; [exact Huf_w | intros xo Hx; right; cbn [size_chunk] in Hx; lia | exact Hpyc] | exact Hpy_gfx_ge]]]]. }
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv Hx; [| match goal with H0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (Hst4 _ _ _ _ _ _ Hm3 Hu3 Hpy3 H0) as [Ho _]; congruence end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'41 _) _) _ _ _ _ |- _ => destruct (Hst4 _ _ _ _ _ _ Hm3 Hu3 Hpy3 H0) as (_ & Hm4 & Hu4_0 & (py4 & Hpy4 & Hpy4_ge)) end.
  assert (Hu4 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu3 | exact Hu4_0]).
  (* Step 5: m->ceilHeight = vec3f_find_ceil(m->pos, m->floorHeight, &m->ceil) *)
  assert (Hst5 : forall le_a m_a tr_a le_b m_b o_a, le_a ! M._m = Some (Vptr bm Ptrofs.zero) -> Mem.unchanged_on W_np m_in m_a ->
            exec_stmt function_entry2 ge empty_env le_a m_a
              (match fn_body M.f_update_mario_geometry_inputs with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s5 _)))) => s5 | _ => Sskip end)
              tr_a le_b m_b o_a -> o_a = Out_normal /\ le_b ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W m_a m_b).
  { intros le_a m_a tr_a le_b m_b o_a Hma Hua Hs5; cbn [fn_body M.f_update_mario_geometry_inputs] in Hs5.
    assert (Hck : forall t5c l5c m5c o5c, exec_stmt function_entry2 ge empty_env le_a m_a
              (match fn_body M.f_update_mario_geometry_inputs with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence s5c _) _)))) => s5c | _ => Sskip end)
              t5c l5c m5c o5c ->
              o5c = Out_normal /\ l5c ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W m_a m5c).
    { intros t5c l5c m5c o5c Hc; cbn [fn_body M.f_update_mario_geometry_inputs] in Hc.
      inv Hc; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'40 _) _ _ _ _ |- _ => inv H; congruence end].
      match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'40 _) _ _ _ _ |- _ => inv H end.
      match goal with Hcall : exec_stmt _ _ _ ?le1 _ (Scall (Some M._t'3) (Evar M._vec3f_find_ceil _) _) _ _ _ _ |- _ =>
        assert (Hma' : le1 ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by discriminate; exact Hma) end.
      tmi_gres M.prog lp M._vec3f_find_ceil M.f_vec3f_find_ceil HloM.
      match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
      repeat match goal with Hev : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hev end.
      match goal with He0 : eval_exprlist _ _ _ _ [] _ _ |- _ => inv He0 end.
      match goal with Ha : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => pose proof (tmi_eval_addrof_ms_fld ge _ _ bm ms_co M._ceil 100 _ _ Hms Hmsu Hf_c Hma' Ha) as -> end.
      repeat match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc0; cbn [typeof Archi.ptr64 tptr tfloat] in Hsc0; inv Hsc0 end.
      assert (HresC : forall b, Genv.find_symbol ge M._find_ceil = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_ceil))
        by (intros b Hs; exact (tmi_linkorder_fun SC.prog lp SC._find_ceil SC.f_find_ceil HloSC ltac:(vm_compute; reflexivity) b Hs)).
      assert (HresL : forall b, Genv.find_symbol ge SC._find_ceil_from_list = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_ceil_from_list))
        by (intros b Hs; exact (tmi_linkorder_fun SC.prog lp SC._find_ceil_from_list SC.f_find_ceil_from_list HloSC ltac:(vm_compute; reflexivity) b Hs)).
      assert (Hceil_d : forall i, Ptrofs.unsigned (Ptrofs.repr 100) <= i < Ptrofs.unsigned (Ptrofs.repr 100) + 4 -> ~ W bm i)
        by (intros i Hi; apply Hdisj_W; right; right; change (Ptrofs.unsigned (Ptrofs.repr 100)) with 100 in Hi; lia).
      match goal with Hfc0 : eval_funcall _ _ _ (Internal M.f_vec3f_find_ceil) _ _ _ _ |- _ =>
        pose proof (tmi_vec3f_find_ceil_frame ge _ _ _ bm (Ptrofs.repr 100) _ m5c _ W (Hval_W _ Hua) Hgd_W Hceil_d HresC HresL Hfc0) as Hu end.
      cbn [set_opttemp]; split; [reflexivity | split; [rewrite PTree.gso by discriminate; exact Hma' | exact Hu]]. }
    inv Hs5; [| match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'40 _) _) _ _ _ _ |- _ => destruct (Hck _ _ _ _ H0) as [Ho _]; congruence end].
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'40 _) _) _ _ _ _ |- _ => destruct (Hck _ _ _ _ H0) as (_ & Hmc & Huc) end.
    assert (Hch_d : forall j, 108 <= j < 108 + size_chunk Mfloat32 -> ~ W bm j) by (intros j Hj; apply Hdisj_W; right; right; cbn [size_chunk] in Hj; lia).
    assert (Hch_bd : 0 <= 108 <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; lia).
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => rename Ha into Hsa end.
    destruct (tmi_geo_assign_ms_field ge _ _ bm ms_co M._ceilHeight 108 tfloat Mfloat32 _ _ _ _ _ W Hms Hmsu Hf_ch eq_refl Hch_bd Hch_d Hmc Hsa) as (Ho & -> & Hu5a).
    exact (conj Ho (conj Hmc (Mem.unchanged_on_trans _ _ _ _ Huc Hu5a))). }
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx; [| match goal with H0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (Hst5 _ _ _ _ _ _ Hm4 Hu4 H0) as [Ho _]; congruence end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => destruct (Hst5 _ _ _ _ _ _ Hm4 Hu4 H0) as (_ & Hm5 & Hu5_w) end.
  assert (Hu5 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu4 | exact (HW_to_np _ _ Hu5_w)]).
  assert (Hpy5 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py4)) by (eapply Mem.load_unchanged_on; [exact Hu5_w | intros xo Hx; right; cbn [size_chunk] in Hx; lia | exact Hpy4]).
  (* Step 6: gasLevel = find_poison_gas_level(pos[0], pos[2]) *)
  match type of Hu5 with Mem.unchanged_on _ _ ?m5 =>
    assert (Hgas5 : env_regions_no_poison_gas m5 b_env) by
      (assert (Hld : forall v, Mem.load Mptr m_in b_env 0 = Some v -> Mem.load Mptr m5 b_env 0 = Some v)
         by (intros v Hl; eapply Mem.load_unchanged_on; [exact Hu5 | intros xo Hx; right; right; right; right; left; split; [reflexivity | unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; lia] | exact Hl]);
       destruct Hgas0 as [Hn | (ber & oer & nr & Hp & Hnn & Hbd & Hl & Hk)]; [left; exact (Hld _ Hn) |];
       right; exists ber, oer, nr; repeat split; try assumption; [exact (Hld _ Hp)
       | eapply Mem.load_unchanged_on; [exact Hu5 | intros xo _; do 5 right; eauto | exact Hl]
       | intros k Hkr; destruct (Hk k Hkr) as (vid & Hv & Hc); exists vid; split; [eapply Mem.load_unchanged_on; [exact Hu5 | intros xo _; do 5 right; eauto | exact Hv] | exact Hc]]) end.
  assert (Hst6 : forall le_a m_a tr_a le_b m_b o_a, le_a ! M._m = Some (Vptr bm Ptrofs.zero) -> Mem.unchanged_on W_np m_in m_a ->
            env_regions_no_poison_gas m_a b_env ->
            exec_stmt function_entry2 ge empty_env le_a m_a
              (match fn_body M.f_update_mario_geometry_inputs with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s6 _))))) => s6 | _ => Sskip end)
              tr_a le_b m_b o_a ->
            o_a = Out_normal /\ le_b ! M._m = Some (Vptr bm Ptrofs.zero) /\ le_b ! M._gasLevel = Some (Vsingle pg_neg11000) /\ Mem.unchanged_on W m_a m_b).
  { intros le_a m_a tr_a le_b m_b o_a Hma Hua Hga Hs6; cbn [fn_body M.f_update_mario_geometry_inputs] in Hs6.
    inv Hs6; [|
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'38 _) _) _ _ _ _ |- _ =>
        inv H0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset M._t'38 _) _ _ _ _ |- _ => inv Ha; congruence end] end;
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'39 _) _) _ _ _ _ |- _ =>
        inv H0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset M._t'39 _) _ _ _ _ |- _ => inv Ha; congruence end] end;
      match goal with H0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H0; congruence end].
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'38 _) _) _ _ _ _ |- _ => inv H0; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'38 _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'38 _) _ _ _ _ |- _ => inv H end.
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'39 _) _) _ _ _ _ |- _ => inv H0; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'39 _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'39 _) _ _ _ _ |- _ => inv H end.
    tmi_gres SC.prog lp SC._find_poison_gas_level SC.f_find_poison_gas_level HloSC.
    match goal with Hfc0 : eval_funcall _ _ _ (Internal SC.f_find_poison_gas_level) _ _ _ _ |- _ =>
      destruct (tmi_find_poison_gas_level_neg11000 ge _ b_env _ _ _ _ Hsym_env Hga Hfc0) as (-> & _ & Hu_pg & _) end.
    match goal with Hset : exec_stmt _ _ _ _ _ (Sset M._gasLevel _) _ _ _ _ |- _ => inv Hset end.
    match goal with He : eval_expr _ _ _ _ (Etempvar M._t'4 _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    cbn [set_opttemp] in *; rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
    split; [reflexivity | split; [rewrite !PTree.gso by discriminate; exact Hma | split; [reflexivity | eapply Mem.unchanged_on_implies; [exact Hu_pg | intros b o Hw _; exact (Hval_W _ Hua b o Hw)]]]]. }
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx; [| match goal with H0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (Hst6 _ _ _ _ _ _ Hm5 Hu5 Hgas5 H0) as [Ho _]; congruence end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => destruct (Hst6 _ _ _ _ _ _ Hm5 Hu5 Hgas5 H0) as (_ & Hm6 & Hg6 & Hu6_w) end.
  assert (Hu6 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu5 | exact (HW_to_np _ _ Hu6_w)]).
  assert (Hpy6 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py4)) by (eapply Mem.load_unchanged_on; [exact Hu6_w | intros xo Hx; right; cbn [size_chunk] in Hx; lia | exact Hpy5]).
  (* Step 7: m->waterLevel = find_water_level(pos[0], pos[2]) *)
  assert (Hst7 : forall le_a m_a tr_a le_b m_b o_a, le_a ! M._m = Some (Vptr bm Ptrofs.zero) -> le_a ! M._gasLevel = Some (Vsingle pg_neg11000) ->
            exec_stmt function_entry2 ge empty_env le_a m_a
              (match fn_body M.f_update_mario_geometry_inputs with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s7 _)))))) => s7 | _ => Sskip end)
              tr_a le_b m_b o_a ->
            o_a = Out_normal /\ le_b ! M._m = Some (Vptr bm Ptrofs.zero) /\ le_b ! M._gasLevel = Some (Vsingle pg_neg11000) /\ Mem.unchanged_on W m_a m_b).
  { intros le_a m_a tr_a le_b m_b o_a Hma Hga Hs7; cbn [fn_body M.f_update_mario_geometry_inputs] in Hs7.
    inv Hs7; [|
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'36 _) _) _ _ _ _ |- _ =>
        inv H0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset M._t'36 _) _ _ _ _ |- _ => inv Ha; congruence end] end;
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'37 _) _) _ _ _ _ |- _ =>
        inv H0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset M._t'37 _) _ _ _ _ |- _ => inv Ha; congruence end] end;
      match goal with H0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H0; congruence end].
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'36 _) _) _ _ _ _ |- _ => inv H0; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'36 _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'36 _) _ _ _ _ |- _ => inv H end.
    match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'37 _) _) _ _ _ _ |- _ => inv H0; [| match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'37 _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset M._t'37 _) _ _ _ _ |- _ => inv H end.
    tmi_gres SC.prog lp SC._find_water_level SC.f_find_water_level HloSC.
    match goal with Hfc0 : eval_funcall _ _ _ (Internal SC.f_find_water_level) _ _ _ _ |- _ =>
      destruct (eval_funcall_pure_no_mem ge _ SC.f_find_water_level _ _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hfc0) as [-> _] end.
    assert (Hwl_d : forall j, 118 <= j < 118 + size_chunk Mint16signed -> ~ W bm j) by (intros j Hj; apply Hdisj_W; right; right; cbn [size_chunk] in Hj; lia).
    assert (Hwl_bd : 0 <= 118 <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; lia).
    cbn [set_opttemp].
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => rename Ha into Hsa end.
    cbn [set_opttemp] in Hsa.
    match type of Hsa with exec_stmt _ _ _ ?le1 _ _ _ _ _ _ =>
      assert (Hmc : le1 ! M._m = Some (Vptr bm Ptrofs.zero)) by (rewrite !PTree.gso by discriminate; exact Hma);
      assert (Hgc : le1 ! M._gasLevel = Some (Vsingle pg_neg11000)) by (rewrite !PTree.gso by discriminate; exact Hga) end.
    destruct (tmi_geo_assign_ms_field ge _ _ bm ms_co M._waterLevel 118 tshort Mint16signed _ _ _ _ _ W Hms Hmsu Hf_wl eq_refl Hwl_bd Hwl_d Hmc Hsa) as (Ho & -> & Hu7a).
    exact (conj Ho (conj Hmc (conj Hgc Hu7a))). }
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx; [| match goal with H0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (Hst7 _ _ _ _ _ _ Hm6 Hg6 H0) as [Ho _]; congruence end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => destruct (Hst7 _ _ _ _ _ _ Hm6 Hg6 H0) as (_ & Hm7 & Hg7 & Hu7_w) end.
  assert (Hu7 : Mem.unchanged_on W_np m_in _) by (eapply Mem.unchanged_on_trans; [exact Hu6 | exact (HW_to_np _ _ Hu7_w)]).
  assert (Hpy7 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py4)) by (eapply Mem.load_unchanged_on; [exact Hu7_w | intros xo Hx; right; cbn [size_chunk] in Hx; lia | exact Hpy6]).
  assert (Hn7 : tmi_input_no1410 bm _) by exact (tmi_geo_input_no1410_unch _ _ _ _ _ _ _ Hu7 Hn0).
  (* Step 8: post-floor branch *)
  assert (H8_in : forall j, j = 2 \/ j = 3 -> W bm j) by (intros j Hj; left; left; split; [reflexivity | destruct Hj; lia]).
  assert (H8_p : forall j, 64 <= j < 68 -> W bm j) by (intros j Hj; right; split; [reflexivity | exact Hj]).
  assert (H8_d : forall j, (20 <= j < 24) \/ (38 <= j < 40) \/ (116 <= j < 118) -> ~ W bm j) by (intros j Hj; apply Hdisj_W; intuition lia).
  match goal with H8 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (tmi_geo_post_floor_branch lp _ _ m' _ _ _ bm ms_co py4 W HloM HloMU HloLU HloAR HloAE HloSI Hms Hmsu Hf_in Hf_ts Hf_inv Hf_pos Hf_fa
                Hm7 Hg7 Hn7 Hpy7 Hpy4_ge (Hval_W _ Hu7) H8_in H8_p H8_d Hgd_W Hag_W H8) as [Hn_out Hu8_0] end.
  assert (Hu_all : Mem.unchanged_on (fun b o => W_np b o /\ ~ (b = bm /\ (o = 2 \/ o = 3))) m_in m')
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu7 | intros b o [Hw _] _; exact Hw]
                                       | eapply Mem.unchanged_on_implies; [exact Hu8_0 | intros b o [Hw Hn] _; exact (conj (or_introl Hw) Hn)]]).
  split; [exact Hn_out | split; [| split]].
  - eapply Mem.load_unchanged_on; [exact Hu_all | | exact Hdbg0].
    intros xo Hx; split; [right; left; split; [reflexivity | cbn [size_chunk] in Hx; lia] | intros [Heq _]; congruence].
  - eapply Mem.load_unchanged_on; [exact Hu_all | | exact Hmo0].
    intros xo Hx; split; [left; split; [reflexivity | right; right; unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; lia] | intros [_ H23]; unfold Mptr in Hx; cbn [size_chunk Archi.ptr64] in Hx; lia].
  - eapply Mem.load_unchanged_on; [exact Hu_all | | exact Histat0].
    intros xo Hx; split; [right; right; left; split; [reflexivity | cbn [size_chunk] in Hx; lia] | intros [Heq _]; congruence].
Qed.

Theorem tmi_geometry_inputs_step :
  forall (lp : Clight.program) bm b_dbg bmobj_p omobj istat,
    linkorder M.prog lp -> linkorder MU.prog lp -> linkorder SC.prog lp ->
    linkorder LU.prog lp -> linkorder AR.prog lp -> linkorder AE.prog lp -> linkorder SI.prog lp ->
    b_dbg <> bm -> bmobj_p <> bm -> Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus ->
    (forall m_in b_env,
       Genv.find_symbol (globalenv lp) SC._gEnvironmentRegions = Some b_env ->
       b_env <> bm /\
       (exists py_gfx, Mem.load Mfloat32 m_in bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx) /\
          Float32.cmp Clt py_gfx (Float32.of_int (Int.repr (-11100))) = false) /\
       tmi_geo_all_globals_disj (globalenv lp) m_in bm b_dbg bmobj_p b_env /\
       Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m_in)) ->
    tmi_geometry_inputs_step_hyp lp bm b_dbg bmobj_p omobj istat.
Proof.
  intros lp bm b_dbg bmobj_p omobj istat H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Hpre m_in m' t vres.
  exact (tmi_geometry_inputs_step_at lp bm b_dbg bmobj_p omobj istat m_in m' t vres H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 (Hpre m_in)).
Qed.

(** Top-level closed theorem for Stub #4 (`Remaining_4_UpdateMarioInputs_Hardware0xA_And_Hazards`). *)
Theorem tmi_update_mario_inputs_0xA_and_hazards_closed :
  forall (lp : Clight.program) bm bc b_env b_dbg bmobj_p omobj bd bp istat m_in m' t vres,
    linkorder M.prog lp -> linkorder MU.prog lp -> linkorder MS.prog lp ->
    linkorder SC.prog lp -> linkorder LU.prog lp -> linkorder AR.prog lp ->
    linkorder AE.prog lp -> linkorder SI.prog lp ->
    bc <> bm -> b_env <> bm -> b_dbg <> bm -> bmobj_p <> bm ->
    (forall b_cam, Genv.find_symbol (globalenv lp) M._gCameraMovementFlags = Some b_cam -> b_cam <> bm /\ b_cam <> bmobj_p) ->
    Mem.load Mptr m_in bm 156 = Some (Vptr bc Ptrofs.zero) ->
    Mem.load Mint16unsigned m_in bc 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in bc 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Genv.find_symbol (globalenv lp) SC._gEnvironmentRegions = Some b_env ->
    env_regions_no_poison_gas m_in b_env ->
    (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm) ->
    Genv.find_symbol (globalenv lp) M._gShowDebugText = Some b_dbg ->
    Mem.load Mint8signed m_in b_dbg 0 = Some (Vint Int.zero) ->
    (exists py, Mem.load Mfloat32 m_in bm 64 = Some (Vsingle py) /\ Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) ->
    Mem.load Mptr m_in bm 136 = Some (Vptr bmobj_p omobj) ->
    Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus ->
    Mem.load Mint32 m_in bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
    Int.and istat (Int.repr 19) = Int.zero ->
    (forall m_k b_e,
       Genv.find_symbol (globalenv lp) SC._gEnvironmentRegions = Some b_e ->
       b_e <> bm /\
       (exists py_gfx, Mem.load Mfloat32 m_k bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx) /\
          Float32.cmp Clt py_gfx (Float32.of_int (Int.repr (-11100))) = false) /\
       tmi_geo_all_globals_disj (globalenv lp) m_k bm b_dbg bmobj_p b_e /\
       Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m_k)) ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal M.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    exists inp, Mem.load Mint16unsigned m' bm 2 = Some (Vint inp) /\ Int.and inp (Int.repr 130) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.
Proof.
  intros lp bm bc b_env b_dbg bmobj_p omobj bd bp istat m_in m' t vres
    HloM HloMU HloMS HloSC HloLU HloAR HloAE HloSI Hbc_ne Henv_ne Hdbg_ne Hmo_ne Hcam_disj
    Hctrl Hbd Hbp Hbd0 Hbp0 Hsym_env Hgas Henv_disj Hsym_dbg Hdbg0 Hpy Hmo Hom_mod Histat Histat0 Hgeo_pre Hcall.
  eapply tmi_update_mario_inputs_0xA_and_hazards;
    [exact HloM | exact HloMU | exact HloMS | exact Hbc_ne | exact Henv_ne | exact Hdbg_ne | exact Hmo_ne | exact Hcam_disj
    | exact Hctrl | exact Hbd | exact Hbp | exact Hbd0 | exact Hbp0 | exact Hsym_env | exact Hgas | exact Henv_disj
    | exact Hsym_dbg | exact Hdbg0 | exact Hpy | exact Hmo | change Ptrofs.max_unsigned with 4294967295; change Ptrofs.modulus with 4294967296 in Hom_mod; lia
    | exact Histat | exact Histat0
    | exact (tmi_geometry_inputs_step lp bm b_dbg bmobj_p omobj istat HloM HloMU HloSC HloLU HloAR HloAE HloSI Hdbg_ne Hmo_ne Hom_mod Hgeo_pre)
    | exact Hcall].
Qed.
