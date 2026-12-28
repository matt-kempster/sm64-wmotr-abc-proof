(* OpTopTrueSpeedInvB.v -- Part B: MarioState field-disjoint preservation engine,
   `update_air_without_turn` `0.0 deg` yaw turn + 11-handler zero-`faceAngle`-write audit,
   `mario_set_forward_vel(m,0)` & `stationary_ground_step` zero `fwd`. 0 Admitted, <= 400L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step mario_actions_stationary mario_actions_moving mario_actions_airborne mario_actions_object math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_step.prog mario_actions_stationary.prog mario_actions_moving.prog mario_actions_airborne.prog mario_actions_object.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
(* 1. Generic `MarioState` Field-Disjoint Preservation Engine *)
Definition ms_scalar_ty_le4 (t : type) : bool := match t with Tfloat F32 _ | Tint _ _ _ => true | _ => false end.
Definition ms_lhs_fields_in (m_id : ident) (af_sc af_vec3 : list ident) (lhs : expr) : bool :=
  match lhs with
  | Efield (Ederef (Etempvar t _) (Tstruct s _)) f ty => Pos.eqb t m_id && Pos.eqb s mario._MarioState && ms_scalar_ty_le4 ty && existsb (Pos.eqb f) af_sc
  | Ederef (Ebinop Oadd (Efield (Ederef (Etempvar t _) (Tstruct s _)) f (Tarray (Tfloat F32 _) sz _)) (Econst_int k (Tint I32 Signed _)) _) (Tfloat F32 _) =>
      Pos.eqb t m_id && Pos.eqb s mario._MarioState && Z.eqb sz 3 && (0 <=? Int.signed k) && (Int.signed k <? 3) && existsb (Pos.eqb f) af_vec3
  | _ => false end.
Fixpoint ms_stmt_writes_only (m_id : ident) (af_sc af_vec3 ac : list ident) (s : statement) : bool :=
  match s with Sskip | Sbreak | Scontinue | Sreturn _ => true | Sset id _ => negb (Pos.eqb id m_id) | Sassign lhs _ => ms_lhs_fields_in m_id af_sc af_vec3 lhs
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => ms_stmt_writes_only m_id af_sc af_vec3 ac a && ms_stmt_writes_only m_id af_sc af_vec3 ac b
  | Sswitch _ ls => ms_ls_writes_only m_id af_sc af_vec3 ac ls | Slabel _ a => ms_stmt_writes_only m_id af_sc af_vec3 ac a
  | Scall optid (Evar fid (Tfunction _ _ _)) _ => match optid with Some id => negb (Pos.eqb id m_id) | None => true end && existsb (Pos.eqb fid) ac | _ => false end
with ms_ls_writes_only (m_id : ident) (af_sc af_vec3 ac : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => ms_stmt_writes_only m_id af_sc af_vec3 ac a && ms_ls_writes_only m_id af_sc af_vec3 ac r end.

Local Lemma ms_lhs_fields_in_inv : forall m_id afs afv lhs,
  ms_lhs_fields_in m_id afs afv lhs = true ->
  (exists f ty t0 a0, lhs = Efield (Ederef (Etempvar m_id t0) (Tstruct mario._MarioState a0)) f ty /\ ms_scalar_ty_le4 ty = true /\ In f afs) \/
  (exists f k t0 a0 a1 a2 a3 a4 t_add, lhs = Ederef (Ebinop Oadd (Efield (Ederef (Etempvar m_id t0) (Tstruct mario._MarioState a0)) f (Tarray (Tfloat F32 a1) 3 a2)) (Econst_int k (Tint I32 Signed a3)) t_add) (Tfloat F32 a4) /\ 0 <= Int.signed k < 3 /\ In f afv).
Proof.
  intros m_id afs afv lhs H; unfold ms_lhs_fields_in in H.
  destruct lhs; try discriminate.
  - destruct lhs; try discriminate; destruct b; try discriminate; destruct lhs1; try discriminate; destruct lhs1; try discriminate; destruct lhs1; try discriminate.
    destruct t2; try discriminate; destruct t1; try discriminate; destruct t1; try discriminate; destruct f; try discriminate.
    destruct lhs2; try discriminate; destruct t1; try discriminate; destruct i3; try discriminate; destruct s; try discriminate.
    destruct t; try discriminate; destruct f; try discriminate.
    repeat (apply andb_true_iff in H as [H ?]); apply Pos.eqb_eq in H; subst;
    match goal with H1 : Pos.eqb _ mario._MarioState = true, Hz : Z.eqb _ 3 = true, H2 : (0 <=? _)%Z = true, H3 : (_ <? 3)%Z = true, H4 : existsb _ afv = true |- _ =>
      apply Pos.eqb_eq in H1; apply Z.eqb_eq in Hz; subst; apply Z.leb_le in H2; apply Z.ltb_lt in H3; apply existsb_exists in H4 as (f0 & Hinf & Ef); apply Pos.eqb_eq in Ef; subst f0 end;
    right; repeat eexists; try assumption; lia.
  - destruct lhs; try discriminate; destruct lhs; try discriminate; destruct t0; try discriminate.
    repeat (apply andb_true_iff in H as [H ?]); apply Pos.eqb_eq in H; subst;
    match goal with H1 : Pos.eqb _ mario._MarioState = true, H2 : ms_scalar_ty_le4 _ = true, H3 : existsb _ afs = true |- _ =>
      apply Pos.eqb_eq in H1; subst; apply existsb_exists in H3 as (f0 & Hinf & Ef); apply Pos.eqb_eq in Ef; subst f0 end;
    left; repeat eexists; assumption.
Qed.

Local Lemma ms_select_switch_writes_only : forall m_id afs afv ac n ls,
  ms_ls_writes_only m_id afs afv ac ls = true ->
  ms_stmt_writes_only m_id afs afv ac (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros m_id afs afv ac n ls H; assert (Hseq : forall ls', ms_ls_writes_only m_id afs afv ac ls' = true -> ms_stmt_writes_only m_id afs afv ac (seq_of_labeled_statement ls') = true)
    by (induction ls'; cbn; intro Hl; [reflexivity | apply andb_true_iff in Hl as [H1 H2]; rewrite H1, (IHls' H2); reflexivity]).
  apply Hseq; unfold select_switch; destruct (select_switch_case n ls) eqn:Hc.
  - revert l Hc H; induction ls; cbn; intros l0 Heq Hp; [discriminate |]; apply andb_true_iff in Hp as [H1 H2];
    destruct o; [destruct (zeq z n); [inv Heq; cbn; rewrite H1, H2; reflexivity |] |]; exact (IHls l0 Heq H2).
  - clear Hc; induction ls; cbn in *; [reflexivity |]; apply andb_true_iff in H as [H1 H2]; destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity].
Qed.

Lemma ms_stmt_writes_only_preserves_W :
  forall (ge : genv) (W : block -> Z -> Prop) le m s t le' m' out bm om m_id afs afv ac,
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    ms_stmt_writes_only m_id afs afv ac s = true ->
    le ! m_id = Some (Vptr bm om) ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    (forall f co ofs bf, In f afs -> (genv_cenv ge) ! mario._MarioState = Some co ->
       field_offset (genv_cenv ge) f (co_members co) = OK (ofs, bf) ->
       bf = Full /\ 0 <= ofs <= 200 /\ forall i, Ptrofs.unsigned om + ofs <= i < Ptrofs.unsigned om + ofs + 4 -> ~ W bm i) ->
    (forall f co ofs bf, In f afv -> (genv_cenv ge) ! mario._MarioState = Some co ->
       field_offset (genv_cenv ge) f (co_members co) = OK (ofs, bf) ->
       bf = Full /\ 0 <= ofs <= 200 /\ forall i, Ptrofs.unsigned om + ofs <= i < Ptrofs.unsigned om + ofs + 12 -> ~ W bm i) ->
    (forall fid b fd vargs t0 m0 m1 vr, In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m0 fd vargs t0 m1 vr ->
       Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m' /\ le' ! m_id = Some (Vptr bm om).
Proof.
  intros ge W le m s t le' m' out bm om m_id afs afv ac Hex; remember empty_env as e0 eqn:He0; revert He0; induction Hex; intros He0 Hok Hm Hom Hfs Hfv Hcal; subst;
    cbn [ms_stmt_writes_only] in Hok; try discriminate; try (split; [apply Mem.unchanged_on_refl | exact Hm]).
  - assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity); assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
    assert (Hdisj : exists chunk, bf = Full /\ access_mode (typeof a1) = By_value chunk /\ forall i, Ptrofs.unsigned ofs <= i < Ptrofs.unsigned ofs + size_chunk chunk -> ~ W loc i).
    { destruct (ms_lhs_fields_in_inv _ _ _ _ Hok) as [(fld & ty & t0 & a0 & -> & Hty & Hinf) | (fld & k & t0 & a0 & a1_ & a2_ & a3_ & a4_ & t_add & -> & Hk_rng & Hinf)].
      - inv H; [| cbn [typeof] in *; discriminate];
          lazymatch goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr; match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => inv Hd2; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end;
            match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end;
            match goal with Htv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Htv; [rewrite Hm in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl3 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl3 end] end end.
        lazymatch goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
        lazymatch goal with Hc : (genv_cenv ge) ! mario._MarioState = Some ?co, Hfo : field_offset _ fld _ = OK (?d, ?bf0) |- _ =>
          destruct (Hfs fld co d bf0 Hinf Hc Hfo) as (-> & Hrng & Hdj);
          assert (Hch : exists ch, access_mode ty = By_value ch /\ size_chunk ch <= 4)
            by (destruct ty; cbn in Hty; try discriminate; try (destruct i; destruct s); try (destruct f; try discriminate); (eexists; split; [reflexivity | cbn; lia]));
          destruct Hch as (ch & Hcm & Hsz); exists ch; repeat split; [exact Hcm |];
          intros j Hj; apply Hdj; lazymatch type of Hom with Ptrofs.unsigned ?o + _ <= _ => pose proof (Ptrofs.unsigned_range o) end; rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d), Ptrofs.unsigned_repr in Hj by (rewrite Hmax in *; rewrite Hmod in *; lia); lia end.
      - inv H; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hf; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end;
            match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end;
            match goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr; match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => inv Hd2; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end;
              match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end;
              match goal with Htv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Htv; [rewrite Hm in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl3 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl3 end] end end end.
        lazymatch goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
        lazymatch goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof Archi.ptr64] in Hop; inv Hop end.
        lazymatch goal with Hc : (genv_cenv ge) ! mario._MarioState = Some ?co, Hfo : field_offset _ fld _ = OK (?d, ?bf0) |- _ =>
          destruct (Hfv fld co d bf0 Hinf Hc Hfo) as (_ & Hrng & Hdj); exists Mfloat32; repeat split;
          intros j Hj; apply Hdj; lazymatch type of Hom with Ptrofs.unsigned ?o + _ <= _ => pose proof (Ptrofs.unsigned_range o) end;
          assert (Hmul : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints k)) = 4 * Int.signed k)
            by (unfold Ptrofs.mul, Ptrofs.of_ints; rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr (Int.signed k)), Ptrofs.unsigned_repr by (rewrite Hmax; lia); reflexivity);
          rewrite !Ptrofs.add_unsigned, Hmul in Hj; rewrite (Ptrofs.unsigned_repr d) in Hj by (rewrite Hmax in *; lia);
          lazymatch type of Hom with Ptrofs.unsigned ?o + _ <= _ =>
            rewrite (Ptrofs.unsigned_repr (Ptrofs.unsigned o + d)) in Hj by (rewrite Hmax in *; lia);
            rewrite (Ptrofs.unsigned_repr (Ptrofs.unsigned o + d + 4 * Int.signed k)) in Hj by (rewrite Hmax in *; lia) end;
          cbn [size_chunk] in Hj; lia end. }
    destruct Hdisj as (ch & -> & Hcm & Hdj); inv H2; try congruence;
      rewrite Hcm in *; inv H3; cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | exact Hdj] | exact Hm].
  - split; [apply Mem.unchanged_on_refl | apply negb_true_iff in Hok; rewrite PTree.gso; [exact Hm | intro E; subst; rewrite Pos.eqb_refl in Hok; discriminate]].
  - destruct a; try discriminate; destruct t0; try discriminate.
    apply andb_true_iff in Hok as [Hopt Hfid]; apply existsb_exists in Hfid as (f0 & Hinf & Ef); apply Pos.eqb_eq in Ef; subst f0.
    inv H0; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (cbn [typeof access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    split; [eapply Hcal; [exact Hinf | eassumption | eassumption | eassumption] |]; destruct optid; cbn [set_opttemp];
      [apply negb_true_iff in Hopt; rewrite PTree.gso; [exact Hm | intro E; subst; rewrite Pos.eqb_refl in Hopt; discriminate] | exact Hm].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHex1 eq_refl H1 Hm Hom Hfs Hfv Hcal) as [U1 Hm1]; destruct (IHHex2 eq_refl H2 Hm1 Hom Hfs Hfv Hcal) as [U2 Hm2]; exact (conj (Mem.unchanged_on_trans _ _ _ _ U1 U2) Hm2).
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHex eq_refl H1 Hm Hom Hfs Hfv Hcal).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHex eq_refl H1 Hm Hom Hfs Hfv Hcal) | exact (IHHex eq_refl H2 Hm Hom Hfs Hfv Hcal)].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHex eq_refl H1 Hm Hom Hfs Hfv Hcal).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHex1 eq_refl H1 Hm Hom Hfs Hfv Hcal) as [U1 Hm1]; destruct (IHHex2 eq_refl H2 Hm1 Hom Hfs Hfv Hcal) as [U2 Hm2]; exact (conj (Mem.unchanged_on_trans _ _ _ _ U1 U2) Hm2).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHex1 eq_refl H1 Hm Hom Hfs Hfv Hcal) as [U1 Hm1]; destruct (IHHex2 eq_refl H2 Hm1 Hom Hfs Hfv Hcal) as [U2 Hm2]; destruct (IHHex3 eq_refl ltac:(cbn; rewrite H1, H2; reflexivity) Hm2 Hom Hfs Hfv Hcal) as [U3 Hm3]; exact (conj (Mem.unchanged_on_trans _ _ _ _ U1 (Mem.unchanged_on_trans _ _ _ _ U2 U3)) Hm3).
  - exact (IHHex eq_refl (ms_select_switch_writes_only m_id afs afv ac n sl Hok) Hm Hom Hfs Hfv Hcal).
Qed.
(* 2. `ACT_FREEFALL` / `update_air_without_turn`: `faceAngle[1]' = faceAngle[1]` *)
Theorem op_update_air_without_turn_preserves_faceAngle_y :
  forall lp m bm om bf ofl ftype yaw t m' vres,
    jrb_linked_core lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> Int.eq ftype (Int.repr 44) = false ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_update_air_without_turn) [Vptr bm om] t m' vres ->
    Mem.unchanged_on (fun b o => b = bm /\ Ptrofs.unsigned om + 44 <= o < Ptrofs.unsigned om + 50) m m' /\
    Mem.load Mint16signed m' bm (Ptrofs.unsigned om + 46) = Some (Vint yaw).
Proof.
  intros lp m bm om bf ofl ftype yaw t m' vres Hcore Hom Hofl Hfl Hft Hft_ne Lyaw Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & _ & _ & Hcm & _ & _ & _ & _ & _ & _ & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & Hr_app & _ & _ & _ & _ & _ & _ & _ & Hr_chw & _).
  destruct (op_hspeed_helpers_readonly lp Hcore) as (_ & Hro_app & _).
  pose proof (op_check_horizontal_wind_no_wind lp m bm om bf ofl ftype) as Hchw.
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_airborne.f_update_air_without_turn _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_airborne.f_update_air_without_turn] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs0 & Hex1) | [Hn Hs0]]; [| destruct (exec_set_inv Hs0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs0) as (? & _ & _ & -> & -> & _).
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hcw & Hex2) | [Hn Hcw]]; [| destruct (exec_call_inv Hcw) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hcw) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_w & -> & _).
  cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_chw Ha Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (Hchw _ _ _ Hcore Hom Hofl Hfl Hft Hft_ne Hfc_w) as [-> _].
  assert (Hu : Mem.unchanged_on (fun b o => b = bm /\ Ptrofs.unsigned om + 44 <= o < Ptrofs.unsigned om + 50) m m').
  { eapply proj1, (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m _ _ _ _ _ bm om mario_actions_airborne._m
      [mario_actions_moving._forwardVel; mario_actions_moving._slideVelX; mario_actions_moving._slideVelZ] [mario_actions_moving._vel] [math_util._approach_f32] Hex2).
    - vm_cast_no_check (eq_refl true).
    - cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); reflexivity.
    - exact Hom.
    - intros f co ofs bf0 Hin Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; cbn [In] in Hin; destruct Hin as [<- | [<- | [<- | []]]];
        first [rewrite Hfo_fv in Hfo | rewrite Hfo_svx in Hfo | rewrite Hfo_svz in Hfo]; inv Hfo; repeat split; try lia; intros i Hi [_ Hw]; lia.
    - intros f co ofs bf0 Hin Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; cbn [In] in Hin; destruct Hin as [<- | []]; rewrite Hfo_vel in Hfo; inv Hfo; repeat split; try lia; intros i Hi [_ Hw]; lia.
    - intros fid b fd0 vargs0 t0 m0 m1 vr0 Hin Hs Hf Hfc0; cbn [In] in Hin; destruct Hin as [<- | []];
        destruct Hr_app as (b0 & Hs0_a & Hf0_a); rewrite Hs0_a in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hf; rewrite Hf0_a in Hf; inv Hf; rewrite (Hro_app _ _ _ _ _ Hfc0); apply Mem.unchanged_on_refl. }
  split; [exact Hu | eapply Mem.load_unchanged_on; [exact Hu | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lyaw]].
Qed.
Fixpoint expr_mentions_field (f : ident) (e : expr) : bool :=
  match e with Efield a i _ => Pos.eqb i f || expr_mentions_field f a | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ => expr_mentions_field f a | Ebinop _ a b _ => expr_mentions_field f a || expr_mentions_field f b | _ => false end.
Fixpoint stmt_no_assign_field (f : ident) (s : statement) : bool :=
  match s with Sassign l _ => negb (expr_mentions_field f l) | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_no_assign_field f a && stmt_no_assign_field f b
  | Sswitch _ ls => ls_no_assign_field f ls | Slabel _ a => stmt_no_assign_field f a | _ => true end
with ls_no_assign_field (f : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_assign_field f a && ls_no_assign_field f r end.

Theorem zero_yaw_turn_handlers_no_faceAngle_assign :
  forallb (fun s => stmt_no_assign_field mario._faceAngle s)
    [fn_body mario_actions_airborne.f_update_air_without_turn; fn_body mario_actions_airborne.f_act_freefall;
     fn_body mario_actions_moving.f_act_move_punching; fn_body mario_actions_moving.f_act_braking;
     fn_body mario_actions_moving.f_act_decelerating; fn_body mario_actions_moving.f_apply_slope_decel;
     fn_body mario_actions_moving.f_apply_slope_accel; fn_body mario_actions_moving.f_update_decelerating_speed;
     fn_body mario_actions_object.f_mario_update_punch_sequence; fn_body mario_step.f_perform_ground_step;
     fn_body mario_step.f_perform_air_step] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* 3. `mario_set_forward_vel(m, 0.0f)` & `stationary_ground_step` Zero `fwd` *)
Theorem op_mario_set_forward_vel_zero_full :
  forall lp m bm om bsin t m' vres,
    jrb_linked_core lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_set_forward_vel)
      [Vptr bm om; Vsingle (Float32.of_bits (Int.repr 0))] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_R fv' = 0%R /\ f32_fin vx' /\ f32_R vx' = 0%R /\ f32_fin vz' /\ f32_R vz' = 0%R /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m'.
Proof.
  intros lp m bm om bsin t m' vres Hcore Hsym Hne Hom Hsin Hfc.
  destruct (op_mario_set_forward_vel_zero lp m bm om bsin t m' vres Hcore Hsym Hne Hom Hsin Hfc) as (vx' & vz' & Lx & Lz & Hfx & Hrx & Hfz & Hrz).
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & _ & _ & Hcm & _ & _ & _ & _ & _ & _ & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (eval_funcall_no_vars_ret _ _ mario.f_mario_set_forward_vel _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario.f_mario_set_forward_vel] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Ha1 & Hex1) | [Hn Ha1]]; [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_assign_inv Ha1) as (b1 & o1 & bf1 & v1a & v1b & Hl1 & Hr1 & Hc1 & Has1 & _ & -> & _).
  assert (Hlm : (PTree.set mario._forwardVel (Vsingle (Float32.of_bits (Int.repr 0))) (PTree.set mario._m (Vptr bm om) (PTree.set mario._t'8 Vundef (PTree.set mario._t'7 Vundef (PTree.set mario._t'6 Vundef (PTree.set mario._t'5 Vundef (PTree.set mario._t'4 Vundef (PTree.set mario._t'3 Vundef (PTree.set mario._t'2 Vundef (PTree.set mario._t'1 Vundef (PTree.empty val))))))))))) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); apply PTree.gss).
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hlm Hl1) as (-> & -> & ->).
  inv Hr1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  cbn [typeof] in Hc1, Has1; rewrite hsp_sem_cast_f32 in Hc1; inv Hc1; inv Has1;
    lazymatch goal with E : access_mode tfloat = By_value _ |- _ => cbn [access_mode] in E; inv E | E : access_mode tfloat = By_copy |- _ => cbn [access_mode] in E; discriminate end;
    lazymatch goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; rewrite hsp_ptrofs_add_small in Hst by lia; rename Hst into Hst1 end.
  assert (Lfv1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.of_bits (Int.repr 0)))) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity).
  assert (Hu1 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o \/ (Ptrofs.unsigned om + 84 <= o < Ptrofs.unsigned om + 88)) m1 m').
  { eapply proj1, (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m1 _ _ _ _ _ bm om mario._m [mario_actions_moving._slideVelX; mario_actions_moving._slideVelZ] [mario_actions_moving._vel] [] Hex1);
      [vm_cast_no_check (eq_refl true) | exact Hlm | exact Hom
      | intros f co ofs bf0 Hin Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; cbn [In] in Hin; destruct Hin as [<- | [<- | []]]; [rewrite Hfo_svx in Hfo | rewrite Hfo_svz in Hfo]; inv Hfo; repeat split; try lia; intros i Hi [Hne0 | [Hlo0 | [Hhi0 | Hmid]]]; try (exact (Hne0 eq_refl)); lia
      | intros f co ofs bf0 Hin Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; cbn [In] in Hin; destruct Hin as [<- | []]; rewrite Hfo_vel in Hfo; inv Hfo; repeat split; try lia; intros i Hi [Hne0 | [Hlo0 | [Hhi0 | Hmid]]]; try (exact (Hne0 eq_refl)); lia
      | intros ? ? ? ? ? ? ? ? []]. }
  assert (Hf0 : f32_fin (Float32.of_bits (Int.repr 0))) by (vm_compute; reflexivity).
  assert (Hr0 : f32_R (Float32.of_bits (Int.repr 0)) = 0%R) by (change (Float32.of_bits (Int.repr 0)) with (Binary.B754_zero 24 128 false); reflexivity).
  exists (Float32.of_bits (Int.repr 0)), vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption.
  - eapply Mem.load_unchanged_on; [exact Hu1 | intros i Hi; cbn [size_chunk] in Hi; right; right; right; lia | exact Lfv1].
  - eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne0 | [Hlo0 | Hhi0]]; [exact (Hne0 eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]
    | eapply Mem.unchanged_on_implies; [exact Hu1 | intros b o [H0 | [H0 | H0]] _; auto]].
Qed.
Lemma vec3_ptr_arg_unchanged_other :
  forall (ge : genv) fn m b_d o_d vrest t m' vres bm,
    (fn = math_util.f_vec3f_copy \/ fn = math_util.f_vec3s_set) ->
    b_d <> bm -> Mem.valid_block m bm -> Mem.valid_block m b_d ->
    eval_funcall function_entry2 ge m (Internal fn) (Vptr b_d o_d :: vrest) t m' vres ->
    Mem.unchanged_on (fun b _ => b = bm) m m'.
Proof.
  intros ge fn m b_d o_d vrest t m' vres bm Hfn Hne Hvbm Hvbd Hfc; inv Hfc;
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hwr : forall mA bl leA mB tB leB oB tid1 idx e_rhs, bl <> bm -> bl <> b_d -> Mem.load Mptr mA bl 0 = Some (Vptr b_d o_d) ->
    exec_stmt function_entry2 ge (PTree.set math_util._dest (bl, tptr tshort) empty_env) leA mA
      (Ssequence (Sset tid1 (Evar math_util._dest (tptr tshort))) (Sassign (Ederef (Ebinop Oadd (Etempvar tid1 (tptr tshort)) (Econst_int idx tint) (tptr tshort)) tshort) e_rhs)) tB leB mB oB ->
    oB = Out_normal /\ Mem.load Mptr mB bl 0 = Some (Vptr b_d o_d) /\ Mem.unchanged_on (fun b _ => b = bm) mA mB).
  { intros mA bl leA mB tB leB oB tid1 idx e_rhs Hlb Hld Lbl Hx.
    destruct (exec_seq_inv Hx) as [(?&?&?&?& _ & Hs & Ha) | [Hn Hs]]; [| destruct (exec_set_inv Hs) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs) as (v1 & Hv1 & _ & -> & -> & _); inv Hv1;
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar math_util._dest _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite PTree.gss in *; discriminate] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode tptr Mem.loadv] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end);
        repeat lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; lazymatch goal with Hld0 : Mem.load _ mA _ (Ptrofs.unsigned Ptrofs.zero) = Some v1 |- _ => rewrite Ptrofs.unsigned_zero in Hld0; change Mptr with Mint32 in Lbl; change Mptr with Mint32 in Hld0; rewrite Lbl in Hld0; inv Hld0; change Mint32 with Mptr in Lbl end end.
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & ->);
      inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Htv : eval_expr _ _ _ _ (Etempvar tid1 _) _ |- _ => inv Htv; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof Archi.ptr64] in Hop; destruct v2; try discriminate; inv Hop end;
      cbn [typeof] in Hasa; inv Hasa; cbn [access_mode tshort Mem.storev] in *; try discriminate;
      repeat lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end;
      lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => split; [reflexivity | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Lbl | left; exact Hld] | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (Hne eq_refl)]]] end. }
  assert (Hwr2 : forall mA bl leA mB tB leB oB tid1 tid2 idx, bl <> bm -> bl <> b_d -> Mem.load Mptr mA bl 0 = Some (Vptr b_d o_d) ->
    exec_stmt function_entry2 ge (PTree.set math_util._dest (bl, tptr tfloat) empty_env) leA mA
      (Ssequence (Sset tid1 (Evar math_util._dest (tptr tfloat))) (Ssequence (Sset tid2 (Ederef (Ebinop Oadd (Etempvar math_util._src (tptr tfloat)) (Econst_int idx tint) (tptr tfloat)) tfloat))
          (Sassign (Ederef (Ebinop Oadd (Etempvar tid1 (tptr tfloat)) (Econst_int idx tint) (tptr tfloat)) tfloat) (Etempvar tid2 tfloat)))) tB leB mB oB ->
    tid1 <> tid2 -> oB = Out_normal /\ Mem.load Mptr mB bl 0 = Some (Vptr b_d o_d) /\ Mem.unchanged_on (fun b _ => b = bm) mA mB).
  { intros mA bl leA mB tB leB oB tid1 tid2 idx Hlb Hld Lbl Hx N12.
    destruct (exec_seq_inv Hx) as [(?&?&?&?& _ & Hs1 & R1) | [Hn Hs1]]; [| destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs1) as (v1 & Hv1 & _ & -> & -> & _); inv Hv1;
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar math_util._dest _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite PTree.gss in *; discriminate] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode tptr Mem.loadv] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end);
        repeat lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; lazymatch goal with Hld0 : Mem.load _ mA _ (Ptrofs.unsigned Ptrofs.zero) = Some v1 |- _ => rewrite Ptrofs.unsigned_zero in Hld0; change Mptr with Mint32 in Lbl; change Mptr with Mint32 in Hld0; rewrite Lbl in Hld0; inv Hld0; change Mint32 with Mptr in Lbl end end.
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & Hs2 & Ha) | [Hn Hs2]]; [| destruct (exec_set_inv Hs2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs2) as (v2 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & ->);
      inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Htv : eval_expr _ _ _ _ (Etempvar tid1 _) _ |- _ => inv Htv; [rewrite PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hop : sem_binary_operation _ Oadd _ _ ?vi _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof Archi.ptr64] in Hop; destruct vi; try discriminate; inv Hop end;
      cbn [typeof] in Hasa; inv Hasa; cbn [access_mode tfloat Mem.storev] in *; try discriminate;
      repeat lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end;
      lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => split; [reflexivity | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Lbl | left; exact Hld] | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (Hne eq_refl)]]] end. }
  destruct Hfn as [-> | ->]; cbn [fn_vars fn_params fn_temps fn_body math_util.f_vec3f_copy math_util.f_vec3s_set] in *;
    (match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end);
    (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => destruct vrest as [| ? [| ? [| ? []]]]; cbn in Hb; try discriminate; inv Hb end);
    (match goal with Halc : Mem.alloc m _ _ = (?mA, ?bl) |- _ =>
      assert (Hbl : bl <> bm) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc Hvbm));
      assert (Hld : bl <> b_d) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc Hvbd));
      pose proof (Mem.unchanged_on_implies (fun b _ => Mem.valid_block m b) (fun b _ => b = bm) m mA (Mem.alloc_unchanged_on _ _ _ _ _ _ Halc) ltac:(intros b _ -> _; exact Hvbm)) as HuA end);
    (match goal with Hfr : Mem.free_list _ _ = Some m' |- _ =>
      assert (Hel : forall A (x : A), PTree.elements (PTree.set math_util._dest x (PTree.empty A)) = [(math_util._dest, x)]) by (intros; vm_compute; reflexivity);
      unfold blocks_of_env, empty_env in Hfr; rewrite Hel in Hfr; cbn [map block_of_binding Mem.free_list] in Hfr;
      eapply Mem.unchanged_on_trans; [exact HuA | eapply Mem.unchanged_on_trans; [| match type of Hfr with context [Mem.free ?mB ?bl 0 ?hi] => destruct (Mem.free mB bl 0 hi) as [mf|] eqn:Ef; [inv Hfr; eapply Mem.free_unchanged_on; [exact Ef | intros ? _ ->; exact (Hbl eq_refl)] | discriminate] end]] end);
    (match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar math_util._dest _) _) _) _ _ _ _ |- _ =>
      destruct (exec_seq_inv Hq) as [(?&?&m1a&?& _ & Ha0 & Hq1) | [Hn Ha0]]; [| destruct (exec_assign_inv Ha0) as (?&?&?&?&?& _&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
      destruct (exec_assign_inv Ha0) as (b0&o0&bf0&va0&vb0&Hl0&Hr0&Hc0&Has0&_&->&_);
      inv Hl0; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite PTree.gss in *; discriminate];
      inv Hr0; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      cbn [typeof sem_cast classify_cast] in Hc0; rewrite ?(eq_refl : Archi.ptr64 = false) in Hc0; cbn in Hc0; inv Hc0;
      cbn [typeof] in Has0; inv Has0; cbn [access_mode tptr Mem.storev] in *; try discriminate;
      repeat lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end;
      lazymatch goal with Hst0 : Mem.store _ ?mA ?b0 (Ptrofs.unsigned Ptrofs.zero) _ = Some m1a |- _ => rewrite Ptrofs.unsigned_zero in Hst0;
        assert (Lbl1 : Mem.load Mptr m1a b0 0 = Some (Vptr b_d o_d)) by (change Mptr with Mint32 in Hst0; change Mptr with Mint32; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0); reflexivity);
        assert (Hu0 : Mem.unchanged_on (fun b _ => b = bm) mA m1a) by (eapply Mem.store_unchanged_on; [exact Hst0 | intros ? _ ->; exact (Hbl eq_refl)]) end;
      eapply Mem.unchanged_on_trans; [exact Hu0 |] end);
    [destruct (exec_seq_inv Hq1) as [(?&?&m2a&?& _ & W1 & Hq2) | [Hn W1]]; [| destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl1 W1 ltac:(apply Pos.eqb_neq; reflexivity)) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl1 W1 ltac:(apply Pos.eqb_neq; reflexivity)) as (_ & Lbl2 & Hu1);
     destruct (exec_seq_inv Hq2) as [(?&?&m3a&?& _ & W2 & Hq3) | [Hn W2]]; [| destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl2 W2 ltac:(apply Pos.eqb_neq; reflexivity)) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl2 W2 ltac:(apply Pos.eqb_neq; reflexivity)) as (_ & Lbl3 & Hu2);
     destruct (exec_seq_inv Hq3) as [(?&?&m4a&?& _ & W3 & Hret) | [Hn W3]]; [| destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl3 W3 ltac:(apply Pos.eqb_neq; reflexivity)) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr2 _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl3 W3 ltac:(apply Pos.eqb_neq; reflexivity)) as (_ & _ & Hu3); inv Hret;
     exact (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3))
    |destruct (exec_seq_inv Hq1) as [(?&?&m2a&?& _ & W1 & Hq2) | [Hn W1]]; [| destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl1 W1) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl1 W1) as (_ & Lbl2 & Hu1);
     destruct (exec_seq_inv Hq2) as [(?&?&m3a&?& _ & W2 & Hq3) | [Hn W2]]; [| destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl2 W2) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl2 W2) as (_ & Lbl3 & Hu2);
     destruct (exec_seq_inv Hq3) as [(?&?&m4a&?& _ & W3 & Hret) | [Hn W3]]; [| destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl3 W3) as (Ho & _); exact (False_ind _ (Hn Ho))];
     destruct (Hwr _ _ _ _ _ _ _ _ _ _ Hbl Hld Lbl3 W3) as (_ & _ & Hu3); inv Hret;
     exact (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3))].
Qed.
Definition check_ms_mo_pos (ce : composite_env) : bool :=
  match ce ! mario_actions_moving._MarioState with
  | Some c0 => complete_members ce (co_members c0) &&
      (match field_offset ce mario_step._marioObj (co_members c0) with OK (o, Full) => Z.eqb o 136 | _ => false end) &&
      (match field_offset ce mario_step._pos (co_members c0) with OK (o, Full) => Z.eqb o 60 | _ => false end)
  | None => false end.
Lemma check_ms_mo_pos_true : check_ms_mo_pos (prog_comp_env mario_actions_moving.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma check_ms_mo_pos_elim : forall ce ce' cm,
  (forall id co, ce ! id = Some co -> ce' ! id = Some co) -> check_ms_mo_pos ce = true ->
  ce' ! mario_actions_moving._MarioState = Some cm ->
  field_offset ce' mario_step._marioObj (co_members cm) = OK (136, Full) /\ field_offset ce' mario_step._pos (co_members cm) = OK (60, Full).
Proof.
  intros ce ce' cm Hext Hchk Hcm; unfold check_ms_mo_pos in Hchk; destruct (ce ! mario_actions_moving._MarioState) as [c0|] eqn:Ec0; [| discriminate];
    pose proof (Hext _ _ Ec0) as Hc0; rewrite Hcm in Hc0; inv Hc0; apply andb_true_iff in Hchk as [Hchk Hp]; apply andb_true_iff in Hchk as [Hcomp Hm];
    destruct (field_offset ce mario_step._marioObj (co_members c0)) as [[o1 [|]]|] eqn:E1; try discriminate; apply Z.eqb_eq in Hm; subst o1;
    destruct (field_offset ce mario_step._pos (co_members c0)) as [[o2 [|]]|] eqn:E2; try discriminate; apply Z.eqb_eq in Hp; subst o2;
    split; rewrite (field_offset_stable ce ce' Hext _ _ Hcomp); assumption.
Qed.
