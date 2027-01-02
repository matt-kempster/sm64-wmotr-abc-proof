(* OpTopMarioGeoInputsI.v — Call-step wrappers for `f32_find_wall_collision`
   and `find_floor` used by `OpTopMarioGeoInputsJ`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario surface_collision.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClightMarioInputs OpTopMarioGeoInputsB
  OpTopMarioGeoInputsC OpTopMarioGeoInputsE OpTopMarioGeoInputsG.

Local Open Scope Z_scope.
Local Opaque mario.prog surface_collision.prog prog_comp_env.
Module M := mario. Module SC := surface_collision.

Lemma tmi_eval_addrof_ms_fld : forall ge le m bm ms_co fld ofs ty v,
  (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  eval_expr ge empty_env le m
    (Eaddrof (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) fld ty) (tptr ty)) v ->
  v = Vptr bm (Ptrofs.repr ofs).
Proof.
  intros ge le m bm ms_co fld ofs ty v Hms Hmsu Hf Hm He.
  inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    pose proof (eval_ms_field_lval_inv _ _ _ _ bm Ptrofs.zero ms_co fld ofs ty _ _ _ Hm Hms Hmsu Hf Hl) as (-> & -> & _) end.
  rewrite Ptrofs.add_zero_l; reflexivity.
Qed.

Lemma tmi_fwc_call_step : forall (lp : Clight.program) le m bm ms_co wcd_co W_np py voff vrad tr le' m' out,
  linkorder SC.prog lp ->
  (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv (globalenv lp)) M._pos (co_members ms_co) = Errors.OK (60, Full) ->
  (genv_cenv (globalenv lp)) ! SC._WallCollisionData = Some wcd_co -> co_su wcd_co = Struct ->
  field_offset (genv_cenv (globalenv lp)) SC._x (co_members wcd_co) = Errors.OK (0, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._y (co_members wcd_co) = Errors.OK (4, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._z (co_members wcd_co) = Errors.OK (8, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._offsetY (co_members wcd_co) = Errors.OK (12, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._radius (co_members wcd_co) = Errors.OK (16, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._numWalls (co_members wcd_co) = Errors.OK (22, Full) ->
  field_offset (genv_cenv (globalenv lp)) SC._walls (co_members wcd_co) = Errors.OK (24, Full) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) ->
  (forall b o, W_np b o -> Mem.valid_block m b) ->
  Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m) ->
  tmi_geo_globals_disj (globalenv lp) W_np ->
  (forall j, 60 <= j < 72 -> ~ W_np bm j) ->
  Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m
    (Scall None (Evar M._f32_find_wall_collision (Tfunction [tptr tfloat; tptr tfloat; tptr tfloat; tfloat; tfloat] tint cc_default))
      [Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 0) tint) (tptr tfloat);
       Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat);
       Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 2) tint) (tptr tfloat);
       Econst_single voff tfloat; Econst_single vrad tfloat]) tr le' m' out ->
  out = Out_normal /\ le' = le /\ Mem.unchanged_on W_np m m' /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle py).
Proof.
  intros lp le m bm ms_co wcd_co W_np py voff vrad tr le' m' out
    HloSC Hms Hmsu Hf_pos Hwcd Hwcdu Hfx Hfy Hfz Hfoff Hfrad Hfnw Hfw Hm Hval Hple Hgd Hdisj Hpy Hsc.
  set (ge := globalenv lp) in *.
  tmi_gres SC.prog lp SC._f32_find_wall_collision SC.f_f32_find_wall_collision HloSC.
  match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
  repeat match goal with Hev : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hev end.
  match goal with He0 : eval_exprlist _ _ _ _ [] _ _ |- _ => inv He0 end.
  match goal with H0 : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
    pose proof (tmi_eval_ms_pos_add ge le m bm ms_co 0 _ Hms Hmsu Hf_pos Hm H0) as -> end.
  match goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ =>
    pose proof (tmi_eval_ms_pos_add ge le m bm ms_co 1 _ Hms Hmsu Hf_pos Hm H1) as -> end.
  match goal with H2 : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _ |- _ =>
    pose proof (tmi_eval_ms_pos_add ge le m bm ms_co 2 _ Hms Hmsu Hf_pos Hm H2) as -> end.
  repeat match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc0; cbn [typeof Archi.ptr64 tptr tfloat] in Hsc0; inv Hsc0 end.
  assert (Hbm_val : Mem.valid_block m bm) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hpy) 64 (ltac:(cbn [size_chunk]; lia)))).
  assert (HresW : forall b, Genv.find_symbol ge SC._find_wall_collisions = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_wall_collisions))
    by (intros b Hs; exact (tmi_linkorder_fun SC.prog lp SC._find_wall_collisions SC.f_find_wall_collisions HloSC ltac:(vm_compute; reflexivity) b Hs)).
  assert (HresL : forall b, Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_wall_collisions_from_list))
    by (intros b Hs; exact (tmi_linkorder_fun SC.prog lp SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list HloSC ltac:(vm_compute; reflexivity) b Hs)).
  replace (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 0)))) with (Ptrofs.repr 60) in * by (vm_compute; reflexivity).
  replace (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))) with (Ptrofs.repr 64) in * by (vm_compute; reflexivity).
  replace (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 2)))) with (Ptrofs.repr 68) in * by (vm_compute; reflexivity).
  match goal with Hfc : eval_funcall _ _ _ (Internal SC.f_f32_find_wall_collision) _ _ _ _ |- _ =>
    destruct (tmi_f32_find_wall_collision_frame ge m bm (Ptrofs.repr 60) bm (Ptrofs.repr 64) bm (Ptrofs.repr 68) _ _ _ m' _ wcd_co W_np
                Hwcd Hwcdu Hfx Hfy Hfz Hfoff Hfrad Hfnw Hfw Hval Hple Hgd
                (fun j Hj => Hdisj j (ltac:(change (Ptrofs.unsigned (Ptrofs.repr 60)) with 60 in Hj; lia)))
                (fun j Hj => Hdisj j (ltac:(change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64 in Hj; lia)))
                (fun j Hj => Hdisj j (ltac:(change (Ptrofs.unsigned (Ptrofs.repr 68)) with 68 in Hj; lia)))
                HresW HresL Hfc) as [Hu Hpy_k] end.
  assert (Hpy_m : Mem.load Mfloat32 m' bm 64 = Some (Vsingle py)).
  { specialize (Hpy_k py Hbm_val Hbm_val);
    change (Ptrofs.unsigned (Ptrofs.repr 60)) with 60 in Hpy_k;
    change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64 in Hpy_k;
    change (Ptrofs.unsigned (Ptrofs.repr 68)) with 68 in Hpy_k;
    apply Hpy_k; [right; left; lia | right; right; lia | exact Hpy]. }
  exact (conj eq_refl (conj eq_refl (conj Hu Hpy_m))).
Qed.

Lemma tmi_find_floor_step : forall (lp : Clight.program) le m bm ms_co W t_x t_y t_z t_r tr le' m' out,
  linkorder SC.prog lp ->
  (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
  field_offset (genv_cenv (globalenv lp)) M._floor (co_members ms_co) = Errors.OK (104, Full) ->
  field_offset (genv_cenv (globalenv lp)) M._floorHeight (co_members ms_co) = Errors.OK (112, Full) ->
  le ! M._m = Some (Vptr bm Ptrofs.zero) -> t_x <> M._m -> t_y <> M._m -> t_z <> M._m -> t_r <> M._m ->
  (forall b o, W b o -> Mem.valid_block m b) -> tmi_geo_globals_disj (globalenv lp) W ->
  (forall j, 104 <= j < 108 -> ~ W bm j) -> (forall j, 112 <= j < 116 -> ~ W bm j) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m
    (Ssequence
      (Ssequence (Sset t_x (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 0) tint) (tptr tfloat)) tfloat))
        (Ssequence (Sset t_y (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
          (Ssequence (Sset t_z (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 2) tint) (tptr tfloat)) tfloat))
            (Scall (Some t_r) (Evar M._find_floor (Tfunction [tfloat; tfloat; tfloat; tptr (tptr (Tstruct M._Surface noattr))] tfloat cc_default))
              [Etempvar t_x tfloat; Etempvar t_y tfloat; Etempvar t_z tfloat;
               Eaddrof (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._floor (tptr (Tstruct M._Surface noattr))) (tptr (tptr (Tstruct M._Surface noattr)))]))))
      (Sassign (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._floorHeight tfloat) (Etempvar t_r tfloat)))
    tr le' m' out ->
  out = Out_normal /\ le' ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W m m'.
Proof.
  intros lp le m bm ms_co W t_x t_y t_z t_r tr le' m' out
    HloSC Hms Hmsu Hf_f Hf_fh Hm Nx Ny Nz Nr Hval Hgd Hd_f Hd_fh Hseq.
  set (ge := globalenv lp) in *.
  assert (Hck : forall t0 l0 mm0 o0,
            exec_stmt function_entry2 ge empty_env le m
              (Ssequence (Sset t_x (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 0) tint) (tptr tfloat)) tfloat))
                (Ssequence (Sset t_y (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
                  (Ssequence (Sset t_z (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._pos (tarray tfloat 3)) (Econst_int (Int.repr 2) tint) (tptr tfloat)) tfloat))
                    (Scall (Some t_r) (Evar M._find_floor (Tfunction [tfloat; tfloat; tfloat; tptr (tptr (Tstruct M._Surface noattr))] tfloat cc_default))
                      [Etempvar t_x tfloat; Etempvar t_y tfloat; Etempvar t_z tfloat;
                       Eaddrof (Efield (Ederef (Etempvar M._m (tptr (Tstruct M._MarioState noattr))) (Tstruct M._MarioState noattr)) M._floor (tptr (Tstruct M._Surface noattr))) (tptr (tptr (Tstruct M._Surface noattr)))])))) t0 l0 mm0 o0 ->
            o0 = Out_normal /\ l0 ! M._m = Some (Vptr bm Ptrofs.zero) /\ Mem.unchanged_on W m mm0).
  { intros t0 l0 mm0 o0 Hc.
    inv Hc; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc0 : exec_stmt _ _ _ ?l3 _ (Scall _ _ _) _ _ _ _ |- _ =>
      assert (Hm3 : l3 ! M._m = Some (Vptr bm Ptrofs.zero))
        by (rewrite PTree.gso by (exact (not_eq_sym Nz)); rewrite PTree.gso by (exact (not_eq_sym Ny)); rewrite PTree.gso by (exact (not_eq_sym Nx)); exact Hm) end.
    tmi_gres SC.prog lp SC._find_floor SC.f_find_floor HloSC.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
    repeat match goal with Hev : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hev end.
    match goal with He0 : eval_exprlist _ _ _ _ [] _ _ |- _ => inv He0 end.
    match goal with Ha : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => pose proof (tmi_eval_addrof_ms_fld ge _ _ bm ms_co M._floor 104 _ _ Hms Hmsu Hf_f Hm3 Ha) as -> end.
    repeat match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc0; cbn [typeof Archi.ptr64 tptr tfloat] in Hsc0; inv Hsc0 end.
    assert (HresL : forall b, Genv.find_symbol ge SC._find_floor_from_list = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_floor_from_list))
      by (intros b Hs; exact (tmi_linkorder_fun SC.prog lp SC._find_floor_from_list SC.f_find_floor_from_list HloSC ltac:(vm_compute; reflexivity) b Hs)).
    match goal with Hfc : eval_funcall _ _ _ (Internal SC.f_find_floor) _ _ _ _ |- _ =>
      pose proof (tmi_find_floor_frame ge _ _ _ _ bm (Ptrofs.repr 104) _ mm0 _ W Hval Hgd (fun i Hi => Hd_f i (ltac:(change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hi; lia))) HresL Hfc) as Hu end.
    cbn [set_opttemp]; split; [reflexivity | split; [rewrite PTree.gso by (exact (not_eq_sym Nr)); exact Hm3 | exact Hu]]. }
  inv Hseq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => destruct (Hck _ _ _ _ H0) as [Ho _]; congruence end].
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => destruct (Hck _ _ _ _ H0) as (_ & Hm1 & Hu1) end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    destruct (tmi_geo_assign_ms_field ge _ _ bm ms_co M._floorHeight 112 tfloat Mfloat32 _ _ _ _ _ W Hms Hmsu Hf_fh eq_refl ltac:(change Ptrofs.max_unsigned with 4294967295; lia) Hd_fh Hm1 Ha) as (Ho & -> & Hu2) end.
  exact (conj Ho (conj Hm1 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))).
Qed.
