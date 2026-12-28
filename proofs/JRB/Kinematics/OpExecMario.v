(* ======================================================================= *)
(* OpExecMario.v -- Real Operational CompCert ClightBigstep Proofs         *)
(* (eval_funcall & exec_stmt over CompCert Mem.mem) for the lifted         *)
(* -DVERSION_JP=1 Mario kinematic functions:                               *)
(*   1. mario.f_update_mario_joystick_inputs                               *)
(*   2. mario_actions_moving.f_update_walking_speed                        *)
(*   3. mario_actions_moving.f_apply_slope_accel                           *)
(*   4. mario_actions_moving.f_update_sliding_angle                        *)
(*                                                                         *)
(* Zero syntactic grep: every footprint and value theorem is proved        *)
(* operationally by induction/inversion on ClightBigstep.exec_stmt and     *)
(* ClightBigstep.eval_funcall directly over CompCert Mem.mem.              *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving.
From SM64.Proofs.Kinematics Require Import JRBKinematics.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact MarioState Composite Layout (vm_compute on lifted mario.prog)  *)
(* ----------------------------------------------------------------------- *)

Definition tyMS : type := Tstruct mario._MarioState noattr.
Definition tyMSp : type := tptr tyMS.

Definition mario_ce : composite_env := prog_comp_env mario.prog.
Arguments mario_ce : simpl never.

Definition mario_state_members : members :=
  match mario_ce ! mario._MarioState with
  | Some co => co_members co
  | None => nil
  end.
Arguments mario_state_members : simpl never.

Definition cenv_has_mario (ge : Clight.genv) : Prop :=
  exists co,
    (genv_cenv ge) ! mario._MarioState = Some co /\
    co_members co = mario_state_members /\
    forall fld d,
      field_offset mario_ce fld mario_state_members = OK (d, Full) ->
      field_offset (genv_cenv ge) fld mario_state_members = OK (d, Full).

Lemma mario_state_is_some :
  match mario_ce ! mario._MarioState with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma genv_cenv_globalenv : forall p, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

Lemma genv_cenv_mario : genv_cenv (globalenv mario.prog) = mario_ce.
Proof. exact (genv_cenv_globalenv mario.prog). Qed.

Lemma cenv_has_mario_self : cenv_has_mario (globalenv mario.prog).
Proof.
  pose proof mario_state_is_some as H.
  destruct (mario_ce ! mario._MarioState) as [co|] eqn:E; [| discriminate H].
  exists co. repeat split.
  - rewrite genv_cenv_mario. exact E.
  - unfold mario_state_members. rewrite E. reflexivity.
  - intros fld d Hf. rewrite genv_cenv_mario. exact Hf.
Qed.

(* Concrete offsets in MarioState, vm-checked against lifted VERSION_JP mario.prog *)
Lemma ms_offsets_exact :
  field_offset mario_ce mario._input       mario_state_members = OK (2, Full)   /\
  field_offset mario_ce mario._action      mario_state_members = OK (12, Full)  /\
  field_offset mario_ce mario._intendedMag mario_state_members = OK (32, Full)  /\
  field_offset mario_ce mario._intendedYaw mario_state_members = OK (36, Full)  /\
  field_offset mario_ce mario._faceAngle   mario_state_members = OK (44, Full)  /\
  field_offset mario_ce mario._slideYaw    mario_state_members = OK (56, Full)  /\
  field_offset mario_ce mario._pos         mario_state_members = OK (60, Full)  /\
  field_offset mario_ce mario._vel         mario_state_members = OK (72, Full)  /\
  field_offset mario_ce mario._forwardVel  mario_state_members = OK (84, Full)  /\
  field_offset mario_ce mario._slideVelX   mario_state_members = OK (88, Full)  /\
  field_offset mario_ce mario._slideVelZ   mario_state_members = OK (92, Full)  /\
  field_offset mario_ce mario._floor       mario_state_members = OK (104, Full) /\
  field_offset mario_ce mario._waterLevel  mario_state_members = OK (118, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Global Opaque mario_ce mario_state_members.

(* ----------------------------------------------------------------------- *)
(* 2. Operational ClightBigstep Footprint Engine for m-Rooted Bodies       *)
(* ----------------------------------------------------------------------- *)

(* Byte-range predicates on MarioState block bm. *)
Definition in_range (lo sz o : Z) : Prop := lo <= o < lo + sz.

Definition in_ranges (W : list (Z * Z)) (o : Z) : Prop :=
  Exists (fun p => in_range (fst p) (snd p) o) W.

Definition outside_m_ranges (bm : block) (W : list (Z * Z)) (b : block) (o : Z) : Prop :=
  b <> bm \/ ~ in_ranges W o.

Definition range_subset_b (lo sz : Z) (W : list (Z * Z)) : bool :=
  existsb (fun p => (fst p <=? lo) && (lo + sz <=? fst p + snd p)) W.

Lemma range_subset_b_sound :
  forall lo sz W o,
    range_subset_b lo sz W = true ->
    lo <= o < lo + sz ->
    in_ranges W o.
Proof.
  intros lo sz W o Hsub Ho.
  unfold range_subset_b in Hsub.
  apply existsb_exists in Hsub as [[a s] [Hin Hb]].
  apply andb_prop in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  apply Exists_exists. exists (a, s). split; [exact Hin | unfold in_range; cbn in *; lia].
Qed.

(* Fast ident -> offset lookup backed by ms_offsets_exact (avoids unfolding
   mario_ce inside vm_compute on large Clight function bodies). *)
Definition ms_field_offset_fast (fld : ident) : option Z :=
  if Pos.eqb fld mario._input then Some 2
  else if Pos.eqb fld mario._action then Some 12
  else if Pos.eqb fld mario._intendedMag then Some 32
  else if Pos.eqb fld mario._intendedYaw then Some 36
  else if Pos.eqb fld mario._faceAngle then Some 44
  else if Pos.eqb fld mario._slideYaw then Some 56
  else if Pos.eqb fld mario._pos then Some 60
  else if Pos.eqb fld mario._vel then Some 72
  else if Pos.eqb fld mario._forwardVel then Some 84
  else if Pos.eqb fld mario._slideVelX then Some 88
  else if Pos.eqb fld mario._slideVelZ then Some 92
  else if Pos.eqb fld mario._floor then Some 104
  else if Pos.eqb fld mario._waterLevel then Some 118
  else None.

Lemma ms_field_offset_fast_sound :
  forall fld delta,
    ms_field_offset_fast fld = Some delta ->
    field_offset mario_ce fld mario_state_members = OK (delta, Full) /\ 0 <= delta.
Proof.
  intros fld delta H.
  destruct ms_offsets_exact as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13).
  unfold ms_field_offset_fast in H.
  repeat match goal with
  | H : (if Pos.eqb fld ?id then Some ?d else _) = Some delta |- _ =>
      destruct (Pos.eqb fld id) eqn:Heqb;
      [ apply Pos.eqb_eq in Heqb; subst fld; inv H; split; [assumption | lia] | clear Heqb ]
  end.
  discriminate H.
Qed.

(* Extract the exact (offset, byte_size) of a scalar store through _m:
     Case 1: m->fld               (scalar field)
     Case 2: m->arr[idx]          (scalar element of a MarioState array field) *)
Definition m_lhs_range (a : expr) : option (Z * Z) :=
  match a with
  | Efield (Ederef (Etempvar p pty) sty) fld fty =>
      if Pos.eqb p mario._m
         && proj_sumbool (type_eq pty tyMSp)
         && proj_sumbool (type_eq sty tyMS)
      then match ms_field_offset_fast fld, access_mode fty with
           | Some delta, By_value ch => Some (delta, size_chunk ch)
           | _, _ => None
           end
      else None
  | Ederef
      (Ebinop Oadd
         (Efield (Ederef (Etempvar p pty) sty) fld (Tarray ety _ _))
         (Econst_int n ity)
         (Tpointer ety2 _))
      ety3 =>
      if Pos.eqb p mario._m
         && proj_sumbool (type_eq pty tyMSp)
         && proj_sumbool (type_eq sty tyMS)
         && proj_sumbool (type_eq ity tint)
         && proj_sumbool (type_eq ety ety2)
         && proj_sumbool (type_eq ety ety3)
      then match ms_field_offset_fast fld, access_mode ety with
           | Some delta, By_value ch =>
               let sz := size_chunk ch in
               let idx := Int.signed n in
               if (0 <=? idx) && (idx <? 16) then Some (delta + sz * idx, sz) else None
           | _, _ => None
           end
      else None
  | _ => None
  end.

(* Sound per-statement footprint checker:
   - Every Sassign writes to an m-rooted scalar range inside W;
   - No Sset or Scall overwrites _m;
   - Every Scall targets a direct global ident in allowed_callees;
   - No Sbuiltin. *)
Fixpoint stmt_m_ok (W : list (Z * Z)) (callees_ok : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id mario._m)
  | Sassign lhs _ =>
      match m_lhs_range lhs with
      | Some (lo, sz) => range_subset_b lo sz W
      | None => false
      end
  | Scall optid (Evar fid (Tfunction _ _ _)) _ =>
      (match optid with Some id => negb (Pos.eqb id mario._m) | None => true end)
      && existsb (Pos.eqb fid) callees_ok
  | Scall _ _ _ => false
  | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_m_ok W callees_ok s1 && stmt_m_ok W callees_ok s2
  | Slabel _ s1 => stmt_m_ok W callees_ok s1
  | Sswitch _ ls => ls_m_ok W callees_ok ls
  | Sgoto _ => false
  end
with ls_m_ok (W : list (Z * Z)) (callees_ok : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_m_ok W callees_ok s && ls_m_ok W callees_ok rest
  end.

(* ---- Operational eval_lvalue / assign_loc inversion bricks ---- *)

Lemma eval_expr_Etempvar_inv :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v ->
    le ! id = Some v.
Proof.
  intros ge e le m id ty v H. inv H; [assumption | inv H0].
Qed.

Lemma eval_lvalue_mfield_exact :
  forall ge e le m bm fld fty delta loc ofs bf,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset mario_ce fld mario_state_members = OK (delta, Full) ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld fty) loc ofs bf ->
    loc = bm /\ Ptrofs.unsigned ofs = delta /\ bf = Full.
Proof.
  intros ge e le m bm fld fty delta loc ofs bf Hce Hlem Hfo Hrng Hlv.
  destruct Hce as (co & Hco & Hmem & Hfo_agree).
  inv Hlv; [| cbn [typeof] in *; unfold tyMS in *; congruence].
  match goal with Hb : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hb end.
  match goal with Hlv0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_expr_Etempvar_inv in Ht; rewrite Hlem in Ht; inv Ht end.
  match goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0 end;
    try (match goal with H : access_mode _ = _ |- _ => unfold tyMS in H; cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; unfold tyMS in H; inv H end.
  assert (co0 = co) by congruence. subst co0.
  rewrite Hmem in *.
  rewrite (Hfo_agree fld delta Hfo) in *.
  match goal with H1 : OK _ = OK _ |- _ => inv H1 end.
  rewrite Ptrofs.add_zero_l.
  rewrite Ptrofs.unsigned_repr by exact Hrng.
  auto.
Qed.

Lemma int_bounds_exact : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647.
Proof. vm_compute. split; reflexivity. Qed.

Lemma ptrofs_max_unsigned_exact : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma eval_lvalue_marray_exact :
  forall ge e le m bm fld ety n a1 a2 idx delta ch loc ofs bf,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset mario_ce fld mario_state_members = OK (delta, Full) ->
    access_mode ety = By_value ch ->
    0 <= delta -> 0 <= idx < 16 ->
    delta + size_chunk ch * idx <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld (Tarray ety n a1))
            (Econst_int (Int.repr idx) tint) (Tpointer ety a2))
         ety) loc ofs bf ->
    loc = bm /\ Ptrofs.unsigned ofs = delta + size_chunk ch * idx /\ bf = Full.
Proof.
  intros ge e le m bm fld ety n a1 a2 idx delta ch loc ofs bf Hce Hlem Hfo Ham Hd Hidx Hmax Hlv.
  inv Hlv.
  match goal with
  | He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He1 end.
  assert (Hdelta_max : 0 <= delta <= Ptrofs.max_unsigned) by (pose proof (size_chunk_pos ch); nia).
  match goal with
  | Hlvf : eval_lvalue _ _ _ _ (Efield _ _ _) ?lb ?ob ?bfb |- _ =>
      pose proof (eval_lvalue_mfield_exact ge e le m bm fld (Tarray ety n a1) delta
                    lb ob bfb Hce Hlem Hfo Hdelta_max Hlvf) as (Hlb & Hob & Hbfb);
      rewrite Hlb, Hbfb in *;
      replace ob with (Ptrofs.repr delta) in * by (rewrite <- (Ptrofs.repr_unsigned ob), Hob; reflexivity);
      clear Hlb Hob Hbfb
  end.
  match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hdf; try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end)
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hs;
    cbn [typeof classify_add] in Hs;
    unfold sem_add_ptr_int in Hs;
    cbn [Archi.ptr64] in Hs;
    inv Hs
  end.
  assert (Hsz : sizeof (genv_cenv ge) ety = size_chunk ch).
  { destruct ety; try destruct i; try destruct s; try destruct f; cbn in Ham; inv Ham; reflexivity. }
  rewrite Hsz.
  replace (Ptrofs.of_ints (Int.repr idx)) with (Ptrofs.repr idx).
  2:{ unfold Ptrofs.of_ints. f_equal. rewrite Int.signed_repr; [reflexivity |].
      destruct int_bounds_exact as [Hmin Hmax_i]. rewrite Hmin, Hmax_i. lia. }
  unfold Ptrofs.add, Ptrofs.mul.
  assert (Hch_le : 0 < size_chunk ch <= 8) by (destruct ch; cbn; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch)) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr delta) by (rewrite ptrofs_max_unsigned_exact in *; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch * idx)) by (rewrite ptrofs_max_unsigned_exact in *; nia).
  rewrite Ptrofs.unsigned_repr by (rewrite ptrofs_max_unsigned_exact in *; nia).
  auto.
Qed.

Lemma assign_loc_scalar_unchanged_on :
  forall ge ty m bm ofs v m' P ch,
    access_mode ty = By_value ch ->
    assign_loc ge ty m bm ofs Full v m' ->
    (forall o, Ptrofs.unsigned ofs <= o < Ptrofs.unsigned ofs + size_chunk ch -> ~ P bm o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge ty m bm ofs v m' P ch Ham Hal Hdisj.
  inv Hal; try (rewrite Ham in *; discriminate).
  rewrite Ham in *. inv H.
  eapply Mem.store_unchanged_on; [exact H0 |].
  intros i Hi Hp. exact (Hdisj i Hi Hp).
Qed.

Lemma m_lhs_range_inv :
  forall a lo sz,
    m_lhs_range a = Some (lo, sz) ->
    (exists fld fty ch,
        a = Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld fty /\
        ms_field_offset_fast fld = Some lo /\
        access_mode fty = By_value ch /\
        sz = size_chunk ch) \/
    (exists fld ety n a1 a2 idx_i delta ch,
        a = Ederef (Ebinop Oadd
                      (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld (Tarray ety n a1))
                      (Econst_int idx_i tint) (Tpointer ety a2)) ety /\
        ms_field_offset_fast fld = Some delta /\
        access_mode ety = By_value ch /\
        0 <= Int.signed idx_i < 16 /\
        lo = delta + size_chunk ch * Int.signed idx_i /\
        sz = size_chunk ch).
Proof.
  intros a lo sz H.
  unfold m_lhs_range in H.
  destruct a; try discriminate H.
  - (* Ederef -> array case *)
    destruct a; try discriminate H.
    destruct b; try discriminate H.
    destruct a1; try discriminate H.
    destruct a1; try discriminate H.
    destruct a1; try discriminate H.
    destruct t1; try discriminate H.
    destruct a2; try discriminate H.
    destruct t0; try discriminate H.
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?; [| discriminate H]
    end.
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
    | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
    | H : proj_sumbool _ = true |- _ => apply proj_sumbool_true in H; subst
    end.
    match goal with
    | H : (match ms_field_offset_fast ?fld with _ => _ end) = Some _ |- _ =>
        destruct (ms_field_offset_fast fld) as [delta|] eqn:Hfast; [| discriminate H];
        match goal with
        | H1 : (match access_mode ?ety with _ => _ end) = Some _ |- _ =>
            destruct (access_mode ety) as [ch| | |] eqn:Ham; [| discriminate H1 | discriminate H1 | discriminate H1];
            match goal with
            | H2 : (if ?c then _ else _) = Some _ |- _ =>
                destruct c eqn:Hidx; [| discriminate H2];
                apply andb_prop in Hidx as [Hi0 Hi16];
                apply Z.leb_le in Hi0; apply Z.ltb_lt in Hi16;
                inv H2;
                right; exists fld, ety; repeat eexists; eauto
            end
        end
    end.
  - (* Efield -> scalar field case *)
    destruct a; try discriminate H.
    destruct a; try discriminate H.
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?; [| discriminate H]
    end.
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
    | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
    | H : proj_sumbool _ = true |- _ => apply proj_sumbool_true in H; subst
    end.
    match goal with
    | H : (match ms_field_offset_fast ?fld with _ => _ end) = Some _ |- _ =>
        destruct (ms_field_offset_fast fld) as [delta|] eqn:Hfast; [| discriminate H];
        match goal with
        | H1 : (match access_mode ?fty with _ => _ end) = Some _ |- _ =>
            destruct (access_mode fty) as [ch| | |] eqn:Ham; [| discriminate H1 | discriminate H1 | discriminate H1];
            inv H1; left; exists fld, fty, ch; auto
        end
    end.
Qed.

Lemma m_lhs_range_assign_unchanged_on :
  forall ge e le m bm lhs rhs t le' m' out W lo sz,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    m_lhs_range lhs = Some (lo, sz) ->
    range_subset_b lo sz W = true ->
    0 <= lo /\ lo + sz <= 1024 ->
    exec_stmt function_entry2 ge e le m (Sassign lhs rhs) t le' m' out ->
    Mem.unchanged_on (outside_m_ranges bm W) m m' /\ le' = le.
Proof.
  intros ge e le m bm lhs rhs t le' m' out W lo sz Hce Hlem Hrng Hsub Hbd Hexec.
  inv Hexec.
  split; [| reflexivity].
  assert (Hptmax : 1024 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  destruct (m_lhs_range_inv lhs lo sz Hrng)
    as [(fld & fty & ch & Heqa & Hfast & Ham & Heqsz)
      | (fld & ety & arrlen & arrattr & pattr & idx_i & delta & ch & Heqa & Hfast & Ham & Hidx & Heqlo & Heqsz)];
    subst.
  - destruct (ms_field_offset_fast_sound fld lo Hfast) as [Hfo _].
    match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
    pose proof (eval_lvalue_mfield_exact ge e le' m bm fld fty lo _ _ _
                  Hce Hlem Hfo (ltac:(pose proof (size_chunk_pos ch); lia)) Hlv0) as (Hloc & Hofs & Hbf).
    rewrite Hloc, Hbf in Hal0.
    cbn [typeof] in Hal0.
    eapply assign_loc_scalar_unchanged_on; [exact Ham | exact Hal0 |].
    intros o Ho [Hne | Hnot]; [exact (Hne eq_refl) |].
    apply Hnot. rewrite Hofs in Ho.
    eapply range_subset_b_sound; [exact Hsub | exact Ho].
  - destruct (ms_field_offset_fast_sound fld delta Hfast) as [Hfo Hdelta_nn].
    match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
    replace idx_i with (Int.repr (Int.signed idx_i)) in Hlv0 by (apply Int.repr_signed).
    pose proof (eval_lvalue_marray_exact ge e le' m bm fld ety arrlen arrattr pattr
                  (Int.signed idx_i) delta ch _ _ _ Hce Hlem Hfo Ham Hdelta_nn
                  Hidx (ltac:(pose proof (size_chunk_pos ch); lia)) Hlv0)
      as (Hloc & Hofs & Hbf).
    rewrite Hloc, Hbf in Hal0.
    cbn [typeof] in Hal0.
    eapply assign_loc_scalar_unchanged_on; [exact Ham | exact Hal0 |].
    intros o Ho [Hne | Hnot]; [exact (Hne eq_refl) |].
    apply Hnot. rewrite Hofs in Ho.
    eapply range_subset_b_sound; [exact Hsub | exact Ho].
Qed.

(* Callee preservation contract for Scall inside a footprint-checked body. *)
Definition callees_preserve (ge : Clight.genv) (P : block -> Z -> Prop)
    (ids : list ident) : Prop :=
  forall fid b fd m0 vargs t m1 vres,
    existsb (Pos.eqb fid) ids = true ->
    Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m0 fd vargs t m1 vres ->
    Mem.unchanged_on P m0 m1.

(* Check all offsets in W are in [0, 1024]. *)
Definition ranges_bounded (W : list (Z * Z)) : bool :=
  forallb (fun p => (0 <=? fst p) && (0 <=? snd p) && (fst p + snd p <=? 1024)) W.

Lemma range_subset_bounded :
  forall lo sz W,
    ranges_bounded W = true ->
    range_subset_b lo sz W = true ->
    0 <= sz ->
    0 <= lo /\ lo + sz <= 1024.
Proof.
  intros lo sz W Hrb Hsub Hsz.
  unfold range_subset_b in Hsub.
  apply existsb_exists in Hsub as [[a s] [Hin Hb]].
  apply andb_prop in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  unfold ranges_bounded in Hrb.
  rewrite forallb_forall in Hrb.
  specialize (Hrb (a, s) Hin).
  apply andb_prop in Hrb as [Hrb1 Hrb2].
  apply andb_prop in Hrb1 as [Ha Hs].
  apply Z.leb_le in Ha. apply Z.leb_le in Hs. apply Z.leb_le in Hrb2.
  cbn in *. lia.
Qed.

Lemma m_lhs_range_size_pos :
  forall lhs lo sz, m_lhs_range lhs = Some (lo, sz) -> 0 <= sz.
Proof.
  intros lhs lo sz H.
  destruct (m_lhs_range_inv lhs lo sz H)
    as [(_ & _ & ch & _ & _ & _ & ->) | (_ & _ & _ & _ & _ & _ & _ & ch & _ & _ & _ & _ & _ & ->)];
    pose proof (size_chunk_pos ch); lia.
Qed.

Lemma ls_m_ok_select_switch :
  forall W cids n ls,
    ls_m_ok W cids ls = true ->
    stmt_m_ok W cids (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros W cids n ls H.
  assert (Hseq : forall sl, ls_m_ok W cids sl = true ->
                            stmt_m_ok W cids (seq_of_labeled_statement sl) = true).
  { induction sl; intros Hsl; cbn in *; [reflexivity |].
    apply andb_prop in Hsl as [Hs Hrest].
    rewrite Hs, (IHsl Hrest). reflexivity. }
  apply Hseq.
  unfold select_switch.
  assert (Hcase : forall sl sl', ls_m_ok W cids sl = true ->
                                 select_switch_case n sl = Some sl' ->
                                 ls_m_ok W cids sl' = true).
  { induction sl; intros sl' Hsl Hsc; [cbn in Hsc; discriminate Hsc |].
    cbn in Hsl. apply andb_prop in Hsl as [Hs Hrest].
    cbn [select_switch_case] in Hsc.
    destruct o; [destruct (zeq z n); [inv Hsc; cbn; rewrite Hs, Hrest; reflexivity | exact (IHsl _ Hrest Hsc)]
                | exact (IHsl _ Hrest Hsc)]. }
  assert (Hdef : forall sl, ls_m_ok W cids sl = true ->
                            ls_m_ok W cids (select_switch_default sl) = true).
  { induction sl; intros Hsl; [exact Hsl |].
    cbn in Hsl. apply andb_prop in Hsl as [Hs Hrest].
    cbn [select_switch_default].
    destruct o; [exact (IHsl Hrest) | cbn; rewrite Hs, Hrest; reflexivity]. }
  destruct (select_switch_case n ls) as [sl'|] eqn:Ec.
  - exact (Hcase ls sl' H Ec).
  - exact (Hdef ls H).
Qed.

(* MAIN OPERATIONAL INDUCTION ON ClightBigstep.exec_stmt:
   Any operational execution of a stmt_m_ok statement in empty_env preserves
   every memory byte outside W on block bm (and every byte on other blocks)
   and preserves le ! _m = Some (Vptr bm Ptrofs.zero). *)
Theorem exec_stmt_m_footprint :
  forall ge bm W cids,
    cenv_has_mario ge ->
    ranges_bounded W = true ->
    callees_preserve ge (outside_m_ranges bm W) cids ->
    forall e le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      e = empty_env ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      stmt_m_ok W cids s = true ->
      Mem.unchanged_on (outside_m_ranges bm W) m m' /\
      le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros ge bm W cids Hce Hrb Hcal e le m s t le' m' out Hexec.
  induction Hexec; intros He Hlem Hok; subst; cbn [stmt_m_ok] in Hok;
    try discriminate Hok;
    try (split; [apply Mem.unchanged_on_refl | exact Hlem]).
  - (* Sassign *)
    destruct (m_lhs_range a1) as [[lo sz]|] eqn:Hrng; [| discriminate Hok].
    pose proof (range_subset_bounded lo sz W Hrb Hok (m_lhs_range_size_pos _ _ _ Hrng)) as Hbd.
    assert (Hex : exec_stmt function_entry2 ge empty_env le m (Sassign a1 a2) E0 le m' Out_normal)
      by (eapply exec_Sassign; eauto).
    pose proof (m_lhs_range_assign_unchanged_on ge empty_env le m bm a1 a2 E0 le m' Out_normal
                  W lo sz Hce Hlem Hrng Hok Hbd Hex) as [Hu _].
    split; [exact Hu | exact Hlem].
  - (* Sset *)
    apply negb_true_iff in Hok. apply Pos.eqb_neq in Hok.
    split; [apply Mem.unchanged_on_refl | rewrite PTree.gso; auto].
  - (* Scall *)
    destruct a; try discriminate Hok.
    destruct t0; try discriminate Hok.
    apply andb_prop in Hok as [Hopt Hmem].
    assert (Hvf : exists b, Genv.find_symbol ge i = Some b /\ vf = Vptr b Ptrofs.zero).
    { match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv end.
      - unfold empty_env in *.
        match goal with Hg : (PTree.empty _) ! _ = Some _ |- _ => rewrite PTree.gempty in Hg; discriminate Hg end.
      - match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
        try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
        match goal with Hsym : Genv.find_symbol _ i = Some ?loc |- _ =>
          exists loc; split; [exact Hsym | reflexivity]
        end. }
    destruct Hvf as (b & Hsym & Hvf_eq). subst vf.
    assert (Hu : Mem.unchanged_on (outside_m_ranges bm W) m m') by (eapply Hcal; eauto).
    split; [exact Hu |].
    destruct optid as [id|]; cbn [set_opttemp]; [| exact Hlem].
    apply negb_true_iff in Hopt. apply Pos.eqb_neq in Hopt.
    rewrite PTree.gso; auto.
  - (* Ssequence normal *)
    apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 eq_refl Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 eq_refl Hm1 H2) as [Hu2 Hm2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hm2].
  - (* Ssequence abnormal *)
    apply andb_prop in Hok as [H1 _].
    exact (IHHexec eq_refl Hlem H1).
  - (* Sifthenelse *)
    apply andb_prop in Hok as [H1 H2].
    destruct b; [exact (IHHexec eq_refl Hlem H1) | exact (IHHexec eq_refl Hlem H2)].
  - (* Sloop exit 1 *)
    apply andb_prop in Hok as [H1 _].
    exact (IHHexec eq_refl Hlem H1).
  - (* Sloop exit 2 *)
    apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 eq_refl Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 eq_refl Hm1 H2) as [Hu2 Hm2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hm2].
  - (* Sloop iter *)
    apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 eq_refl Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 eq_refl Hm1 H2) as [Hu2 Hm2].
    assert (Hloop : stmt_m_ok W cids (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    destruct (IHHexec3 eq_refl Hm2 Hloop) as [Hu3 Hm3].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | exact Hm3].
  - (* Sswitch *)
    exact (IHHexec eq_refl Hlem (ls_m_ok_select_switch W cids n sl Hok)).
Qed.

(* Lift exec_stmt_m_footprint through ClightBigstep.eval_funcall for fn_vars = nil. *)
Theorem eval_funcall_m_footprint :
  forall ge bm W cids (f : Clight.function) vargs_tail m t m' vres,
    cenv_has_mario ge ->
    ranges_bounded W = true ->
    callees_preserve ge (outside_m_ranges bm W) cids ->
    fn_vars f = nil ->
    (match fn_params f with (id, _) :: _ => Pos.eqb id mario._m | _ => false end) = true ->
    stmt_m_ok W cids (fn_body f) = true ->
    eval_funcall function_entry2 ge m (Internal f) (Vptr bm Ptrofs.zero :: vargs_tail) t m' vres ->
    Mem.unchanged_on (outside_m_ranges bm W) m m'.
Proof.
  intros ge bm W cids f vargs_tail m t m' vres Hce Hrb Hcal Hvars Hpar Hok Hevf.
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  rewrite Hvars in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  assert (Hlem : le1 ! mario._m = Some (Vptr bm Ptrofs.zero)).
  { destruct (fn_params f) as [| [pid pty] ps]; try discriminate Hpar.
    apply Pos.eqb_eq in Hpar. subst pid.
    cbn in *.
    inv H3.
    assert (Hpres : forall ps' vs' t0 t1,
              ~ In mario._m (map fst ps') ->
              bind_parameter_temps ps' vs' t0 = Some t1 ->
              t1 ! mario._m = t0 ! mario._m).
    { induction ps' as [| [q qt] qs IH]; intros vs' t0 t1 Hnin Hbt;
        destruct vs'; cbn in *; try discriminate Hbt;
        [inv Hbt; reflexivity |].
      rewrite (IH _ _ _ (fun hin => Hnin (or_intror hin)) Hbt).
      rewrite PTree.gso; [reflexivity | intro Heq; apply Hnin; left; exact (eq_sym Heq)]. }
    unfold var_names in *.
    rewrite (Hpres ps vargs_tail _ le1 H8 H7).
    rewrite PTree.gss. reflexivity. }
  destruct (exec_stmt_m_footprint ge bm W cids Hce Hrb Hcal _ _ _ _ _ _ _ _ H1 eq_refl Hlem Hok)
    as [Hu _].
  assert (Hblk : blocks_of_env ge empty_env = nil) by reflexivity.
  rewrite Hblk in H4. cbn in H4. inv H4.
  exact Hu.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational ClightBigstep.eval_funcall Footprint Theorems (All 4)    *)
(* ----------------------------------------------------------------------- *)

(* Helper: unchanged_on implies Mem.load preservation for any disjoint byte range. *)
Lemma unchanged_on_preserves_load :
  forall bm W m m' ch ofs,
    Mem.unchanged_on (outside_m_ranges bm W) m m' ->
    (forall o, ofs <= o < ofs + size_chunk ch -> ~ in_ranges W o) ->
    Mem.valid_block m bm ->
    Mem.load ch m' bm ofs = Mem.load ch m bm ofs.
Proof.
  intros bm W m m' ch ofs Hu Hdisj Hvb.
  destruct (Mem.load ch m bm ofs) eqn:Hl.
  - eapply Mem.load_unchanged_on; [exact Hu | | exact Hl].
    intros i Hi. right. exact (Hdisj i Hi).
  - destruct (Mem.load ch m' bm ofs) eqn:Hl'; [| reflexivity].
    exfalso.
    pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as Hva'.
    assert (Hva : Mem.valid_access m ch bm ofs Readable).
    { destruct Hva' as [Hperm Hal]. split; [| exact Hal].
      intros i Hi.
      destruct (Mem.unchanged_on_perm _ _ _ Hu bm i Cur Readable (or_intror (Hdisj i Hi)) Hvb)
        as [_ Himp].
      exact (Himp (Hperm i Hi)). }
    destruct (Mem.valid_access_load m ch bm ofs Hva) as [v0 Hv].
    congruence.
Qed.

(* (1) mario.f_update_mario_joystick_inputs:
   Writes ONLY {input@2..3, intendedMag@32..35, intendedYaw@36..37}. *)
Definition W_joystick : list (Z * Z) := [(2, 2); (32, 4); (36, 2)].
Definition C_joystick : list ident := [mario._atan2s].

Theorem op_update_mario_joystick_inputs_footprint :
  forall ge bm m t m' vres,
    cenv_has_mario ge ->
    callees_preserve ge (outside_m_ranges bm W_joystick) C_joystick ->
    eval_funcall function_entry2 ge m
      (Internal mario.f_update_mario_joystick_inputs)
      [Vptr bm Ptrofs.zero] t m' vres ->
    Mem.unchanged_on (outside_m_ranges bm W_joystick) m m'.
Proof.
  intros ge bm m t m' vres Hce Hcal Hevf.
  eapply (eval_funcall_m_footprint ge bm W_joystick C_joystick
            mario.f_update_mario_joystick_inputs nil m t m' vres Hce);
    try exact Hcal; try exact Hevf; vm_compute; reflexivity.
Qed.

(* (2) mario_actions_moving.f_apply_slope_accel:
   Writes ONLY {slideYaw@56..57, vel[0..2]@72..83, forwardVel@84..87,
                slideVelX@88..91, slideVelZ@92..95}. *)
Definition W_slope_accel : list (Z * Z) := [(56, 2); (72, 12); (84, 12)].
Definition C_slope_accel : list ident :=
  [ mario_actions_moving._sqrtf
  ; mario_actions_moving._mario_floor_is_slope
  ; mario_actions_moving._mario_get_floor_class
  ; mario_actions_moving._mario_update_moving_sand
  ; mario_actions_moving._mario_update_windy_ground ].

Theorem op_apply_slope_accel_footprint :
  forall ge bm m t m' vres,
    cenv_has_mario ge ->
    callees_preserve ge (outside_m_ranges bm W_slope_accel) C_slope_accel ->
    eval_funcall function_entry2 ge m
      (Internal mario_actions_moving.f_apply_slope_accel)
      [Vptr bm Ptrofs.zero] t m' vres ->
    Mem.unchanged_on (outside_m_ranges bm W_slope_accel) m m'.
Proof.
  intros ge bm m t m' vres Hce Hcal Hevf.
  eapply (eval_funcall_m_footprint ge bm W_slope_accel C_slope_accel
            mario_actions_moving.f_apply_slope_accel nil m t m' vres Hce);
    try exact Hcal; try exact Hevf; vm_compute; reflexivity.
Qed.

(* (3) mario_actions_moving.f_update_walking_speed:
   Writes ONLY {faceAngle[1]@46..47, slideYaw@56..57, vel[0..2]@72..83,
                forwardVel@84..87, slideVelX@88..91, slideVelZ@92..95}. *)
Definition W_walking : list (Z * Z) := [(46, 2); (56, 2); (72, 12); (84, 12)].
Definition C_walking : list ident :=
  [ mario_actions_moving._approach_s32
  ; mario_actions_moving._apply_slope_accel ].

Theorem op_update_walking_speed_footprint :
  forall ge bm m t m' vres,
    cenv_has_mario ge ->
    callees_preserve ge (outside_m_ranges bm W_walking) C_walking ->
    eval_funcall function_entry2 ge m
      (Internal mario_actions_moving.f_update_walking_speed)
      [Vptr bm Ptrofs.zero] t m' vres ->
    Mem.unchanged_on (outside_m_ranges bm W_walking) m m'.
Proof.
  intros ge bm m t m' vres Hce Hcal Hevf.
  eapply (eval_funcall_m_footprint ge bm W_walking C_walking
            mario_actions_moving.f_update_walking_speed nil m t m' vres Hce);
    try exact Hcal; try exact Hevf; vm_compute; reflexivity.
Qed.

(* (4) mario_actions_moving.f_update_sliding_angle:
   Writes ONLY {faceAngle[1]@46..47, slideYaw@56..57, vel[0..2]@72..83,
                forwardVel@84..87, slideVelX@88..91, slideVelZ@92..95}. *)
Definition W_sliding_angle : list (Z * Z) := W_walking.
Definition C_sliding_angle : list ident :=
  [ mario_actions_moving._sqrtf
  ; mario_actions_moving._atan2s
  ; mario_actions_moving._mario_update_moving_sand
  ; mario_actions_moving._mario_update_windy_ground ].

Theorem op_update_sliding_angle_footprint :
  forall ge bm m accel lossFactor t m' vres,
    cenv_has_mario ge ->
    callees_preserve ge (outside_m_ranges bm W_sliding_angle) C_sliding_angle ->
    eval_funcall function_entry2 ge m
      (Internal mario_actions_moving.f_update_sliding_angle)
      [Vptr bm Ptrofs.zero; Vsingle accel; Vsingle lossFactor] t m' vres ->
    Mem.unchanged_on (outside_m_ranges bm W_sliding_angle) m m'.
Proof.
  intros ge bm m accel lossFactor t m' vres Hce Hcal Hevf.
  eapply (eval_funcall_m_footprint ge bm W_sliding_angle C_sliding_angle
            mario_actions_moving.f_update_sliding_angle
            [Vsingle accel; Vsingle lossFactor] m t m' vres Hce);
    try exact Hcal; try exact Hevf; vm_compute; reflexivity.
Qed.

(* Immediate operational corollary: ALL FOUR functions preserve Mario's action@12
   and pos[0..2]@60..71 (and walking/slope_accel/sliding_angle also preserve
   input@2 and waterLevel@118). *)
Corollary op_all_four_preserve_action_and_pos :
  forall bm W m m',
    (W = W_joystick \/ W = W_slope_accel \/ W = W_walking) ->
    Mem.unchanged_on (outside_m_ranges bm W) m m' ->
    Mem.valid_block m bm ->
    Mem.load Mint32   m' bm 12 = Mem.load Mint32   m bm 12 /\
    Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60 /\
    Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 /\
    Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68.
Proof.
  intros bm W m m' HW Hu Hvb.
  repeat split;
    eapply unchanged_on_preserves_load; try exact Hu; try exact Hvb;
    intros o Ho Hin;
    destruct HW as [-> | [-> | ->]];
    unfold W_joystick, W_slope_accel, W_walking, in_ranges in Hin;
    repeat (apply Exists_cons in Hin; destruct Hin as [Hin | Hin]);
    try (apply Exists_nil in Hin; exact Hin);
    unfold in_range in Hin; cbn in *; lia.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact Operational ClightBigstep.exec_stmt Value-Step Theorems        *)
(* ----------------------------------------------------------------------- *)

Ltac neq_disc := let H := fresh in intro H; discriminate H.
Ltac kill_am := match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end.

(* Generic operational load/store helpers for MarioState scalar fields. *)
Lemma eval_mfield_load_exact :
  forall ge e le m bm fld fty delta ch v,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset mario_ce fld mario_state_members = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld fty) v ->
    Mem.load ch m bm delta = Some v.
Proof.
  intros ge e le m bm fld fty delta ch v Hce Hlem Hfo Ham Hrng Hev.
  inv Hev.
  pose proof (eval_lvalue_mfield_exact ge e le m bm fld fty delta loc ofs bf
                Hce Hlem Hfo Hrng H) as (Hloc & Hofs & Hbf).
  subst loc bf.
  cbn [typeof] in H0.
  inv H0; try (match goal with H1 : access_mode _ = _ |- _ => rewrite Ham in H1; discriminate H1 end).
  rewrite Ham in *. inv H1.
  unfold Mem.loadv in H2. exact H2.
Qed.

(* Clean operational inversion bricks for Section 4 value-step theorems. *)
Lemma eval_Econst_int_inv :
  forall ge e le m n ty v,
    eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
Proof. intros ge e le m n ty v H. inv H; [reflexivity | inv H0]. Qed.

Lemma eval_Econst_single_inv :
  forall ge e le m f ty v,
    eval_expr ge e le m (Econst_single f ty) v -> v = Vsingle f.
Proof. intros ge e le m f ty v H. inv H; [reflexivity | inv H0]. Qed.

Lemma eval_Eunop_inv :
  forall ge e le m op a ty v,
    eval_expr ge e le m (Eunop op a ty) v ->
    exists v1,
      eval_expr ge e le m a v1 /\
      sem_unary_operation op v1 (typeof a) m = Some v.
Proof. intros ge e le m op a ty v H. inv H; [eauto | inv H0]. Qed.

Lemma eval_Ebinop_inv :
  forall ge e le m op a1 a2 ty v,
    eval_expr ge e le m (Ebinop op a1 a2 ty) v ->
    exists v1 v2,
      eval_expr ge e le m a1 v1 /\
      eval_expr ge e le m a2 v2 /\
      sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof. intros ge e le m op a1 a2 ty v H. inv H; [eauto | inv H0]. Qed.

Lemma eval_Ecast_inv :
  forall ge e le m a ty v,
    eval_expr ge e le m (Ecast a ty) v ->
    exists v1,
      eval_expr ge e le m a v1 /\
      sem_cast v1 (typeof a) ty m = Some v.
Proof. intros ge e le m a ty v H. inv H; [eauto | inv H0]. Qed.

Lemma exec_Sset_inv :
  forall ge e le m id a t le' m' out,
    exec_stmt function_entry2 ge e le m (Sset id a) t le' m' out ->
    exists v,
      eval_expr ge e le m a v /\
      t = E0 /\ le' = PTree.set id v le /\ m' = m /\ out = Out_normal.
Proof. intros ge e le m id a t le' m' out H. inv H. exists v; auto. Qed.

Lemma exec_Ssequence_Sset_inv :
  forall ge e le m id a s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Ssequence (Sset id a) s2) t le' m' out ->
    exists v,
      eval_expr ge e le m a v /\
      exec_stmt function_entry2 ge e (PTree.set id v le) m s2 t le' m' out.
Proof.
  intros ge e le m id a s2 t le' m' out H.
  inv H.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs) as (v & Hev & Ht1 & Hle1 & Hm1 & _);
      subst; rewrite E0_left; exists v; split; assumption
    end.
  - match goal with
    | Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _,
      Hn : ?o <> Out_normal |- _ =>
        destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs) as (_ & _ & _ & _ & _ & Ho);
        exact (False_rect _ (Hn Ho))
    end.
Qed.

Lemma exec_Sifthenelse_inv :
  forall ge e le m c s1 s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Sifthenelse c s1 s2) t le' m' out ->
    exists v b,
      eval_expr ge e le m c v /\
      bool_val v (typeof c) m = Some b /\
      exec_stmt function_entry2 ge e le m (if b then s1 else s2) t le' m' out.
Proof. intros ge e le m c s1 s2 t le' m' out H. inv H. exists v1, b; auto. Qed.

Lemma exec_Sassign_mfield_inv :
  forall ge e le m bm fld fty delta ch rhs t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset mario_ce fld mario_state_members = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) fld fty) rhs)
      t le' m' out ->
    exists v2 v,
      eval_expr ge e le m rhs v2 /\
      sem_cast v2 (typeof rhs) fty m = Some v /\
      Mem.store ch m bm delta v = Some m' /\
      t = E0 /\ le' = le /\ out = Out_normal.
Proof.
  intros ge e le m bm fld fty delta ch rhs t le' m' out Hce Hlem Hfo Ham Hbd Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
  match goal with Hev : eval_expr _ _ _ _ rhs _ |- _ => rename Hev into Hev0 end.
  match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rename Hca into Hca0 end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  pose proof (eval_lvalue_mfield_exact ge e le' m bm fld fty delta _ _ _
                Hce Hlem Hfo Hbd Hlv0) as (Hloc & Hofs & Hbf).
  rewrite Hloc, Hbf in Hal0.
  cbn [typeof] in Hca0, Hal0.
  inv Hal0;
    try (match goal with Hm : access_mode _ = _ |- _ => rewrite Ham in Hm; discriminate Hm end).
  match goal with
  | Hm : access_mode fty = By_value ?ch0,
    Hs : Mem.storev ?ch0 m (Vptr bm ?ofs0) ?v = Some m' |- _ =>
      rewrite Ham in Hm; inv Hm;
      unfold Mem.storev in Hs;
      eexists _, _; repeat split; try exact Hev0; try exact Hca0; try exact Hs; reflexivity
  end.
Qed.

(* ---- Value Theorem 4.1: f_update_mario_joystick_inputs `m->input |= 1`
        operationally preserves INPUT_A_PRESSED == 0 /\ INPUT_A_DOWN == 0 ---- *)
Definition stmt_joystick_or_input : statement :=
  Ssequence
    (Sset mario._t'4
       (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._input tushort))
    (Sassign
       (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._input tushort)
       (Ebinop Oor (Etempvar mario._t'4 tushort)
          (Econst_int (Int.repr 1) tint) tint)).

(* Inductive structural containment in a Clight statement AST. *)
Inductive sub_stmt : statement -> statement -> Prop :=
| sub_refl  : forall s, sub_stmt s s
| sub_seq_l : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Ssequence s1 s2)
| sub_seq_r : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Ssequence s1 s2)
| sub_if_t  : forall s c s1 s2, sub_stmt s s1 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_if_e  : forall s c s1 s2, sub_stmt s s2 -> sub_stmt s (Sifthenelse c s1 s2).

Lemma joystick_contains_or_input :
  sub_stmt stmt_joystick_or_input
    (fn_body mario.f_update_mario_joystick_inputs).
Proof.
  unfold mario.f_update_mario_joystick_inputs, fn_body, stmt_joystick_or_input, tyMSp, tyMS.
  apply sub_seq_r. apply sub_seq_r. apply sub_seq_r. apply sub_seq_r.
  apply sub_if_t. apply sub_seq_r. apply sub_refl.
Qed.

(* Mask 130 = 2 | 128 = INPUT_A_PRESSED | INPUT_A_DOWN. *)
Definition A_BITS_MASK : int := Int.repr 130.

Theorem op_exec_joystick_input_or_preserves_a_clear :
  forall ge e le m bm v0 t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint v0) ->
    Int.and v0 A_BITS_MASK = Int.zero ->
    exec_stmt function_entry2 ge e le m stmt_joystick_or_input t le' m' out ->
    exists v1,
      Mem.load Mint16unsigned m' bm 2 = Some (Vint v1) /\
      Int.and v1 A_BITS_MASK = Int.zero /\
      out = Out_normal.
Proof.
  intros ge e le m bm v0 t le' m' out Hce Hlem Hl0 Hclear Hexec.
  assert (Hfo : field_offset mario_ce mario._input mario_state_members = OK (2, Full))
    by (destruct ms_offsets_exact as [H _]; exact H).
  assert (Hbd : 0 <= 2 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  unfold stmt_joystick_or_input in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (vt4 & Hevt4 & Hexec2).
  pose proof (eval_mfield_load_exact ge e le m bm mario._input tushort 2 Mint16unsigned vt4
                Hce Hlem Hfo eq_refl Hbd Hevt4) as Hl.
  rewrite Hl0 in Hl. inv Hl.
  assert (Hlem1 : (PTree.set mario._t'4 (Vint v0) le) ! mario._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem | neq_disc]).
  destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._input tushort 2 Mint16unsigned _ _ _ _ _
              Hce Hlem1 Hfo eq_refl Hbd Hexec2) as (v2 & v & Hev2 & Hcast & Hst & _ & _ & ->).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (va & vb & Heva & Hevb & Hbin).
  apply eval_expr_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  apply eval_Econst_int_inv in Hevb. subst vb.
  cbn [typeof sem_binary_operation sem_or sem_binarith classify_binarith binarith_type
       sem_cast classify_cast cast_int_int] in Hbin. inv Hbin.
  cbn [typeof sem_cast classify_cast cast_int_int] in Hcast. inv Hcast.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
  cbn [Val.load_result cast_int_int] in Hl'.
  eexists. split; [exact Hl' |]. split; [| reflexivity].
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and, Int.bits_zero by exact Hi.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 16); [| cbn; reflexivity].
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 16); [| cbn; reflexivity].
  rewrite Int.bits_or by exact Hi.
  pose proof (f_equal (fun x => Int.testbit x i) Hclear) as Hci.
  cbn beta in Hci.
  rewrite Int.bits_and, Int.bits_zero in Hci by exact Hi.
  unfold A_BITS_MASK in *.
  assert (H1 : Int.testbit (Int.repr 1) i && Int.testbit (Int.repr 130) i = false).
  { rewrite <- Int.bits_and by exact Hi.
    replace (Int.and (Int.repr 1) (Int.repr 130)) with Int.zero by (vm_compute; reflexivity).
    rewrite Int.bits_zero by exact Hi. reflexivity. }
  destruct (Int.testbit (Int.repr 130) i) eqn:Eb; cbn; [| rewrite Bool.andb_false_r; reflexivity].
  rewrite Bool.andb_true_r in Hci, H1.
  rewrite Hci, H1. reflexivity.
Qed.

(* ---- Value Theorem 4.2: f_update_walking_speed `if (forwardVel <= 0.0f)`
        operationally stores `v0 + 1.1f` into m->forwardVel (@84) ---- *)
Definition stmt_walk_neg_if : statement :=
  match fn_body mario_actions_moving.f_update_walking_speed with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s _))) => s
  | _ => Sskip
  end.

Definition stmt_walk_clamp_48 : statement :=
  match fn_body mario_actions_moving.f_update_walking_speed with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s _)))) => s
  | _ => Sskip
  end.

Lemma walking_neg_branch_shape :
  exists else_br,
    stmt_walk_neg_if =
    Ssequence
      (Sset mario_actions_moving._t'8
         (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
      (Sifthenelse
         (Ebinop Ole (Etempvar mario_actions_moving._t'8 tfloat)
            (Econst_single F32_0_0 tfloat) tint)
         (Ssequence
            (Sset mario_actions_moving._t'15
               (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
            (Sassign
               (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat)
               (Ebinop Oadd (Etempvar mario_actions_moving._t'15 tfloat)
                  (Econst_single F32_1_1 tfloat) tfloat)))
         else_br).
Proof.
  unfold stmt_walk_neg_if, mario_actions_moving.f_update_walking_speed, fn_body,
         tyMSp, tyMS, F32_0_0, F32_1_1, f32_bits, F32_1_1_BITS.
  eexists. reflexivity.
Qed.

Lemma walking_clamp_48_shape :
  stmt_walk_clamp_48 =
  Ssequence
    (Sset mario_actions_moving._t'7
       (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_moving._t'7 tfloat)
          (Econst_single (f32_bits F32_48_0_BITS) tfloat) tint)
       (Sassign
          (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat)
          (Econst_single (f32_bits F32_48_0_BITS) tfloat))
       Sskip).
Proof.
  unfold stmt_walk_clamp_48, mario_actions_moving.f_update_walking_speed, fn_body,
         tyMSp, tyMS, f32_bits, F32_48_0_BITS.
  reflexivity.
Qed.

Theorem op_exec_walking_neg_branch :
  forall ge e le m bm v0 t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle v0) ->
    Float32.cmp Cle v0 F32_0_0 = true ->
    exec_stmt function_entry2 ge e le m stmt_walk_neg_if t le' m' out ->
    Mem.load Mfloat32 m' bm 84 = Some (Vsingle (Float32.add v0 F32_1_1)) /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero) /\
    out = Out_normal.
Proof.
  intros ge e le m bm v0 t le' m' out Hce Hlem Hl0 Hle0 Hexec.
  assert (Hfo : field_offset mario_ce mario._forwardVel mario_state_members = OK (84, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]; exact H).
  assert (Hbd : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  destruct walking_neg_branch_shape as [else_br Hsh].
  rewrite Hsh in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (vt8 & Hevt8 & Hif).
  pose proof (eval_mfield_load_exact ge e le m bm mario._forwardVel tfloat 84 Mfloat32 vt8
                Hce Hlem Hfo eq_refl Hbd Hevt8) as Hl.
  rewrite Hl0 in Hl. inv Hl.
  assert (Hlem1 : (PTree.set mario_actions_moving._t'8 (Vsingle v0) le) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem | neq_disc]).
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif) as (vc & b & Hevc & Hbv & Hbr).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
  apply eval_expr_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  apply eval_Econst_single_inv in Hevb. subst vb.
  cbn in Hbin.
  rewrite Hle0 in Hbin. inv Hbin.
  cbn in Hbv. rewrite Int.eq_false in Hbv by neq_disc. inv Hbv.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hbr) as (vt15 & Hevt15 & Hass).
  pose proof (eval_mfield_load_exact ge e _ m bm mario._forwardVel tfloat 84 Mfloat32 vt15
                Hce Hlem1 Hfo eq_refl Hbd Hevt15) as Hl2.
  rewrite Hl0 in Hl2. inv Hl2.
  assert (Hlem2 : (PTree.set mario_actions_moving._t'15 (Vsingle v0)
                     (PTree.set mario_actions_moving._t'8 (Vsingle v0) le)) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem1 | neq_disc]).
  destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._forwardVel tfloat 84 Mfloat32 _ _ _ _ _
              Hce Hlem2 Hfo eq_refl Hbd Hass) as (v2 & v & Hev2 & Hcast & Hst & _ & -> & ->).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (va2 & vb2 & Heva2 & Hevb2 & Hbin2).
  apply eval_expr_Etempvar_inv in Heva2. rewrite PTree.gss in Heva2. inv Heva2.
  apply eval_Econst_single_inv in Hevb2. subst vb2.
  cbn [typeof sem_binary_operation sem_add sem_binarith classify_add classify_binarith
       binarith_type sem_cast classify_cast] in Hbin2. inv Hbin2.
  cbn [typeof sem_cast classify_cast] in Hcast. inv Hcast.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
  cbn [Val.load_result] in Hl'.
  repeat split; [exact Hl' | exact Hlem2].
Qed.

(* ---- Value Theorem 4.3: f_update_walking_speed `if (forwardVel > 48.0f)`
        operationally clamps to 48.0f when > 48.0f, and is a NO-OP when <= 48.0f ---- *)
Theorem op_exec_walking_upper_clamp_48 :
  forall ge e le m bm v0 t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle v0) ->
    exec_stmt function_entry2 ge e le m stmt_walk_clamp_48 t le' m' out ->
    (Float32.cmp Cgt v0 (f32_bits F32_48_0_BITS) = true ->
       Mem.load Mfloat32 m' bm 84 = Some (Vsingle (f32_bits F32_48_0_BITS))) /\
    (Float32.cmp Cgt v0 (f32_bits F32_48_0_BITS) = false ->
       m' = m) /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero) /\
    out = Out_normal.
Proof.
  intros ge e le m bm v0 t le' m' out Hce Hlem Hl0 Hexec.
  assert (Hfo : field_offset mario_ce mario._forwardVel mario_state_members = OK (84, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]; exact H).
  assert (Hbd : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite walking_clamp_48_shape in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (vt7 & Hevt7 & Hif).
  pose proof (eval_mfield_load_exact ge e le m bm mario._forwardVel tfloat 84 Mfloat32 vt7
                Hce Hlem Hfo eq_refl Hbd Hevt7) as Hl.
  rewrite Hl0 in Hl. inv Hl.
  assert (Hlem1 : (PTree.set mario_actions_moving._t'7 (Vsingle v0) le) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem | neq_disc]).
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif) as (vc & b & Hevc & Hbv & Hbr).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
  apply eval_expr_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  apply eval_Econst_single_inv in Hevb. subst vb.
  cbn in Hbin. inv Hbin.
  destruct (Float32.cmp Cgt v0 (f32_bits F32_48_0_BITS)) eqn:Hgt;
    cbn in Hbv.
  - inv Hbv.
    destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._forwardVel tfloat 84 Mfloat32 _ _ _ _ _
                Hce Hlem1 Hfo eq_refl Hbd Hbr) as (v2 & v & Hev2 & Hcast & Hst & _ & -> & ->).
    apply eval_Econst_single_inv in Hev2. subst v2.
    cbn [typeof sem_cast classify_cast] in Hcast. inv Hcast.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
    cbn [Val.load_result] in Hl'.
    split; [intros _; exact Hl' | split; [intro Heq; discriminate Heq | split; [exact Hlem1 | reflexivity]]].
  - rewrite Int.eq_true in Hbv. inv Hbv.
    inv Hbr.
    split; [intro Heq; discriminate Heq | split; [intros _; reflexivity | split; [exact Hlem1 | reflexivity]]].
Qed.

(* ---- Value Theorem 4.4: f_apply_slope_accel uphill / exact-contour branch
        operationally stores `fv - slopeAccel * steepness` into m->forwardVel ---- *)
Definition stmt_slope_sign_branch : statement :=
  Ssequence
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_moving._floorDYaw tshort)
          (Eunop Oneg (Econst_int (Int.repr 16384) tint) tint) tint)
       (Sset mario_actions_moving._t'4
          (Ecast
             (Ebinop Olt (Etempvar mario_actions_moving._floorDYaw tshort)
                (Econst_int (Int.repr 16384) tint) tint) tbool))
       (Sset mario_actions_moving._t'4 (Econst_int (Int.repr 0) tint)))
    (Sifthenelse (Etempvar mario_actions_moving._t'4 tint)
       (Ssequence
          (Sset mario_actions_moving._t'16
             (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
          (Sassign
             (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat)
             (Ebinop Oadd (Etempvar mario_actions_moving._t'16 tfloat)
                (Ebinop Omul (Etempvar mario_actions_moving._slopeAccel tfloat)
                   (Etempvar mario_actions_moving._steepness tfloat) tfloat) tfloat)))
       (Ssequence
          (Sset mario_actions_moving._t'15
             (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
          (Sassign
             (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat)
             (Ebinop Osub (Etempvar mario_actions_moving._t'15 tfloat)
                (Ebinop Omul (Etempvar mario_actions_moving._slopeAccel tfloat)
                   (Etempvar mario_actions_moving._steepness tfloat) tfloat) tfloat)))).

Lemma apply_slope_accel_contains_sign_branch :
  sub_stmt stmt_slope_sign_branch
    (fn_body mario_actions_moving.f_apply_slope_accel).
Proof.
  unfold mario_actions_moving.f_apply_slope_accel, fn_body, stmt_slope_sign_branch, tyMSp, tyMS.
  apply sub_seq_r. apply sub_seq_r. apply sub_seq_r. apply sub_seq_r.
  apply sub_seq_l. apply sub_seq_r. apply sub_if_t.
  apply sub_seq_r. apply sub_seq_r. apply sub_seq_r. apply sub_refl.
Qed.

Lemma int_neg_16384 : Int.signed (Int.neg (Int.repr 16384)) = -16384.
Proof. vm_compute. reflexivity. Qed.

Lemma int_16384 : Int.signed (Int.repr 16384) = 16384.
Proof. vm_compute. reflexivity. Qed.

Lemma sem_binop_Ogt_short_int :
  forall ce dyaw n m vc,
    sem_binary_operation ce Ogt (Vint dyaw) tshort (Vint n) tint m = Some vc ->
    vc = Val.of_bool (Int.lt n dyaw).
Proof.
  intros ce dyaw n m vc H.
  unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast in H.
  cbn in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma sem_binop_Olt_short_int :
  forall ce dyaw n m vc,
    sem_binary_operation ce Olt (Vint dyaw) tshort (Vint n) tint m = Some vc ->
    vc = Val.of_bool (Int.lt dyaw n).
Proof.
  intros ce dyaw n m vc H.
  unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast in H.
  cbn in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma sem_cast_false_tbool :
  forall m vr,
    sem_cast (Val.of_bool false) tint tbool m = Some vr ->
    vr = Vint Int.zero.
Proof.
  intros m vr H.
  unfold sem_cast in H.
  cbn [classify_cast Val.of_bool Vfalse] in H.
  rewrite Int.eq_true in H. inv H. reflexivity.
Qed.

Theorem op_exec_slope_accel_uphill_branch :
  forall ge e le m bm fv slopeAccel steepness dyaw t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_actions_moving._slopeAccel = Some (Vsingle slopeAccel) ->
    le ! mario_actions_moving._steepness  = Some (Vsingle steepness) ->
    le ! mario_actions_moving._floorDYaw  = Some (Vint dyaw) ->
    (Int.signed dyaw <= -16384 \/ Int.signed dyaw >= 16384) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    exec_stmt function_entry2 ge e le m stmt_slope_sign_branch t le' m' out ->
    Mem.load Mfloat32 m' bm 84 =
      Some (Vsingle (Float32.sub fv (Float32.mul slopeAccel steepness))) /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero) /\
    out = Out_normal.
Proof.
  intros ge e le m bm fv slopeAccel steepness dyaw t le' m' out
         Hce Hlem Hsa Hst Hdy Huphill Hlfv Hexec.
  assert (Hfo : field_offset mario_ce mario._forwardVel mario_state_members = OK (84, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]; exact H).
  assert (Hbd : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  unfold stmt_slope_sign_branch in Hexec.
  assert (Hstep1 :
    forall t0 le0 m0 out0,
      exec_stmt function_entry2 ge e le m
        (Sifthenelse
           (Ebinop Ogt (Etempvar mario_actions_moving._floorDYaw tshort)
              (Eunop Oneg (Econst_int (Int.repr 16384) tint) tint) tint)
           (Sset mario_actions_moving._t'4
              (Ecast
                 (Ebinop Olt (Etempvar mario_actions_moving._floorDYaw tshort)
                    (Econst_int (Int.repr 16384) tint) tint) tbool))
           (Sset mario_actions_moving._t'4 (Econst_int (Int.repr 0) tint)))
        t0 le0 m0 out0 ->
      le0 = PTree.set mario_actions_moving._t'4 (Vint Int.zero) le /\
      m0 = m /\ out0 = Out_normal).
  { intros t0 le0 m0 out0 Hif0.
    destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif0) as (vc & b & Hevc & Hbv & Hbr).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
    apply eval_expr_Etempvar_inv in Heva. rewrite Hdy in Heva. inv Heva.
    destruct (eval_Eunop_inv _ _ _ _ _ _ _ _ Hevb) as (vc1 & Hevc1 & Hun).
    apply eval_Econst_int_inv in Hevc1. subst vc1.
    cbn [typeof sem_unary_operation sem_neg classify_neg] in Hun. inv Hun.
    cbn [typeof] in Hbin. apply sem_binop_Ogt_short_int in Hbin. subst vc.
    unfold Int.lt in Hbv. rewrite int_neg_16384 in Hbv.
    destruct (zlt (-16384) (Int.signed dyaw)) eqn:Hlt1;
      cbn in Hbv.
    - inv Hbv.
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (vr & Hevr & _ & -> & -> & ->).
      destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hevr) as (vlt & Hevlt & Hca).
      destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevlt) as (va2 & vb2 & Heva2 & Hevb2 & Hbin2).
      apply eval_expr_Etempvar_inv in Heva2. rewrite Hdy in Heva2. inv Heva2.
      apply eval_Econst_int_inv in Hevb2. subst vb2.
      cbn [typeof] in Hbin2. apply sem_binop_Olt_short_int in Hbin2. subst vlt.
      unfold Int.lt in Hca. rewrite int_16384 in Hca.
      destruct (zlt (Int.signed dyaw) 16384) eqn:Hlt2; [lia |].
      cbn [typeof] in Hca. apply sem_cast_false_tbool in Hca. subst vr. auto.
    - rewrite Int.eq_true in Hbv. inv Hbv.
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (vr & Hevr & _ & -> & -> & ->).
      apply eval_Econst_int_inv in Hevr. subst vr. auto. }
  inv Hexec.
  2:{ match goal with
      | Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _,
        Hn : ?o <> Out_normal |- _ =>
          destruct (Hstep1 _ _ _ _ Hs) as (_ & _ & Ho);
          exact (False_rect _ (Hn Ho))
      end. }
  match goal with
  | Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _,
    Hs2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar _ _) _ _) _ _ _ _ |- _ =>
      destruct (Hstep1 _ _ _ _ Hs1) as (Hle1 & Hm1 & _);
      subst; rename Hs2 into Hif2
  end.
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif2) as (vc & b & Hevc & Hbv & Hbr).
  apply eval_expr_Etempvar_inv in Hevc. rewrite PTree.gss in Hevc. inv Hevc.
  cbn in Hbv. rewrite Int.eq_true in Hbv. inv Hbv.
  assert (Hlem1 : (PTree.set mario_actions_moving._t'4 (Vint Int.zero) le) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem | neq_disc]).
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hbr) as (vt15 & Hevt15 & Hass).
  pose proof (eval_mfield_load_exact ge e _ m bm mario._forwardVel tfloat 84 Mfloat32 vt15
                Hce Hlem1 Hfo eq_refl Hbd Hevt15) as Hl.
  rewrite Hlfv in Hl. inv Hl.
  assert (Hlem2 : (PTree.set mario_actions_moving._t'15 (Vsingle fv)
                     (PTree.set mario_actions_moving._t'4 (Vint Int.zero) le)) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem1 | neq_disc]).
  destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._forwardVel tfloat 84 Mfloat32 _ _ _ _ _
              Hce Hlem2 Hfo eq_refl Hbd Hass) as (v2 & v & Hev2 & Hcast & Hst_m & _ & -> & ->).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (va & vb & Heva & Hevb & Hsub).
  apply eval_expr_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevb) as (vm1 & vm2 & Hevm1 & Hevm2 & Hmul).
  apply eval_expr_Etempvar_inv in Hevm1. rewrite !PTree.gso in Hevm1 by neq_disc.
  rewrite Hsa in Hevm1. inv Hevm1.
  apply eval_expr_Etempvar_inv in Hevm2. rewrite !PTree.gso in Hevm2 by neq_disc.
  rewrite Hst in Hevm2. inv Hevm2.
  unfold sem_binary_operation, sem_mul, sem_binarith, sem_cast in Hmul. cbn in Hmul. inv Hmul.
  unfold sem_binary_operation, sem_sub, sem_binarith, sem_cast in Hsub. cbn in Hsub. inv Hsub.
  unfold sem_cast in Hcast. cbn in Hcast. inv Hcast.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_m) as Hl'.
  cbn [Val.load_result] in Hl'.
  repeat split; [exact Hl' | exact Hlem2].
Qed.

(* ---- Operational HSW Composition:
        Real ClightBigstep execution of f_update_walking_speed (<= 0 branch + > 48 clamp)
        followed by f_apply_slope_accel (uphill/contour branch on SURFACE_DEFAULT 1.7f)
        operationally writes `f32_walk_neg_step steepness v0` into Mem.mem! ---- *)
Theorem op_exec_hsw_composition_exact :
  forall ge e le0 le1 le2 le3 m0 m1 m2 m3 bm v0 steepness dyaw t1 t2 t3 out1 out2 out3,
    cenv_has_mario ge ->
    le0 ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle v0) ->
    Float32.cmp Cle v0 F32_0_0 = true ->
    Float32.cmp Cgt (Float32.add v0 F32_1_1) (f32_bits F32_48_0_BITS) = false ->
    exec_stmt function_entry2 ge e le0 m0 stmt_walk_neg_if t1 le1 m1 out1 ->
    exec_stmt function_entry2 ge e le1 m1 stmt_walk_clamp_48 t2 le2 m2 out2 ->
    le2 ! mario_actions_moving._slopeAccel = Some (Vsingle F32_1_7) ->
    le2 ! mario_actions_moving._steepness  = Some (Vsingle steepness) ->
    le2 ! mario_actions_moving._floorDYaw  = Some (Vint dyaw) ->
    (Int.signed dyaw <= -16384 \/ Int.signed dyaw >= 16384) ->
    exec_stmt function_entry2 ge e le2 m2 stmt_slope_sign_branch t3 le3 m3 out3 ->
    Mem.load Mfloat32 m3 bm 84 = Some (Vsingle (f32_walk_neg_step steepness v0)).
Proof.
  intros ge e le0 le1 le2 le3 m0 m1 m2 m3 bm v0 steepness dyaw t1 t2 t3 out1 out2 out3
         Hce Hlem0 Hl0 Hle0 Hle48 Hex1 Hex2 Hsa Hst Hdy Hup Hex3.
  destruct (op_exec_walking_neg_branch ge e le0 m0 bm v0 t1 le1 m1 out1 Hce Hlem0 Hl0 Hle0 Hex1)
    as (Hl1 & Hlem1 & _).
  destruct (op_exec_walking_upper_clamp_48 ge e le1 m1 bm (Float32.add v0 F32_1_1)
              t2 le2 m2 out2 Hce Hlem1 Hl1 Hex2) as (_ & Hnoop & Hlem2 & _).
  specialize (Hnoop Hle48). subst m2.
  destruct (op_exec_slope_accel_uphill_branch ge e le2 m1 bm (Float32.add v0 F32_1_1)
              F32_1_7 steepness dyaw t3 le3 m3 out3 Hce Hlem2 Hsa Hst Hdy Hup Hl1 Hex3)
    as (Hl3 & _ & _).
  exact Hl3.
Qed.

(* ---- Value Theorem 4.5: f_update_sliding_angle `if (forwardVel > 100.0f)`
        operationally rescales m->slideVelX (@88) and m->slideVelZ (@92) by 100.0f / fv ---- *)
Definition stmt_sliding_cap_100 : statement :=
  Ssequence
    (Sset mario_actions_moving._t'15
       (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_moving._t'15 tfloat)
          (Econst_single (f32_bits F32_100_0_BITS) tfloat) tint)
       (Ssequence
          (Ssequence
             (Sset mario_actions_moving._t'18
                (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat))
             (Ssequence
                (Sset mario_actions_moving._t'19
                   (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
                (Sassign
                   (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat)
                   (Ebinop Odiv
                      (Ebinop Omul (Etempvar mario_actions_moving._t'18 tfloat)
                         (Econst_single (f32_bits F32_100_0_BITS) tfloat) tfloat)
                      (Etempvar mario_actions_moving._t'19 tfloat) tfloat))))
          (Ssequence
             (Sset mario_actions_moving._t'16
                (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelZ tfloat))
             (Ssequence
                (Sset mario_actions_moving._t'17
                   (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
                (Sassign
                   (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelZ tfloat)
                   (Ebinop Odiv
                      (Ebinop Omul (Etempvar mario_actions_moving._t'16 tfloat)
                         (Econst_single (f32_bits F32_100_0_BITS) tfloat) tfloat)
                      (Etempvar mario_actions_moving._t'17 tfloat) tfloat)))))
       Sskip).

Lemma update_sliding_angle_contains_cap_100 :
  sub_stmt stmt_sliding_cap_100
    (fn_body mario_actions_moving.f_update_sliding_angle).
Proof.
  unfold mario_actions_moving.f_update_sliding_angle, fn_body, stmt_sliding_cap_100,
         tyMSp, tyMS, f32_bits, F32_100_0_BITS.
  do 19 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

Theorem op_exec_sliding_angle_cap_100 :
  forall ge e le m bm fv sx sz t le' m' out,
    cenv_has_mario ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    Mem.load Mfloat32 m bm 88 = Some (Vsingle sx) ->
    Mem.load Mfloat32 m bm 92 = Some (Vsingle sz) ->
    Float32.cmp Cgt fv (f32_bits F32_100_0_BITS) = true ->
    exec_stmt function_entry2 ge e le m stmt_sliding_cap_100 t le' m' out ->
    Mem.load Mfloat32 m' bm 88 =
      Some (Vsingle (Float32.div (Float32.mul sx (f32_bits F32_100_0_BITS)) fv)) /\
    Mem.load Mfloat32 m' bm 92 =
      Some (Vsingle (Float32.div (Float32.mul sz (f32_bits F32_100_0_BITS)) fv)) /\
    out = Out_normal.
Proof.
  intros ge e le m bm fv sx sz t le' m' out Hce Hlem Hlfv Hlsx Hlsz Hgt Hexec.
  assert (Hfofv : field_offset mario_ce mario._forwardVel mario_state_members = OK (84, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]; exact H).
  assert (Hfosx : field_offset mario_ce mario._slideVelX mario_state_members = OK (88, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]]; exact H).
  assert (Hfosz : field_offset mario_ce mario._slideVelZ mario_state_members = OK (92, Full))
    by (destruct ms_offsets_exact as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]]]; exact H).
  assert (Hbd84 : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd88 : 0 <= 88 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd92 : 0 <= 92 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  unfold stmt_sliding_cap_100 in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (vt15 & Hevt15 & Hif).
  pose proof (eval_mfield_load_exact ge e le m bm mario._forwardVel tfloat 84 Mfloat32 vt15
                Hce Hlem Hfofv eq_refl Hbd84 Hevt15) as Hl.
  rewrite Hlfv in Hl. inv Hl.
  assert (Hlem1 : (PTree.set mario_actions_moving._t'15 (Vsingle fv) le) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem | neq_disc]).
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif) as (vc & b & Hevc & Hbv & Hbr).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
  apply eval_expr_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  apply eval_Econst_single_inv in Hevb. subst vb.
  cbn in Hbin.
  rewrite Hgt in Hbin. inv Hbin.
  cbn in Hbv. rewrite Int.eq_false in Hbv by neq_disc. inv Hbv.
  (* Helper for the first rescaling block (slideVelX) *)
  assert (HblkX :
    forall t1 le1 m1 out1,
      exec_stmt function_entry2 ge e (PTree.set mario_actions_moving._t'15 (Vsingle fv) le) m
        (Ssequence
           (Sset mario_actions_moving._t'18
              (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat))
           (Ssequence
              (Sset mario_actions_moving._t'19
                 (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
              (Sassign
                 (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat)
                 (Ebinop Odiv
                    (Ebinop Omul (Etempvar mario_actions_moving._t'18 tfloat)
                       (Econst_single (f32_bits F32_100_0_BITS) tfloat) tfloat)
                    (Etempvar mario_actions_moving._t'19 tfloat) tfloat))))
        t1 le1 m1 out1 ->
      Mem.store Mfloat32 m bm 88
        (Vsingle (Float32.div (Float32.mul sx (f32_bits F32_100_0_BITS)) fv)) = Some m1 /\
      le1 ! mario._m = Some (Vptr bm Ptrofs.zero) /\
      out1 = Out_normal).
  { intros t1 le1 m1 out1 Hx.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hx) as (vt18 & Hevt18 & Hx1).
    pose proof (eval_mfield_load_exact ge e _ m bm mario._slideVelX tfloat 88 Mfloat32 vt18
                  Hce Hlem1 Hfosx eq_refl Hbd88 Hevt18) as Hlx.
    rewrite Hlsx in Hlx. inv Hlx.
    assert (Hlem2 : (PTree.set mario_actions_moving._t'18 (Vsingle sx)
                       (PTree.set mario_actions_moving._t'15 (Vsingle fv) le)) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso; [exact Hlem1 | neq_disc]).
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hx1) as (vt19 & Hevt19 & Hx2).
    pose proof (eval_mfield_load_exact ge e _ m bm mario._forwardVel tfloat 84 Mfloat32 vt19
                  Hce Hlem2 Hfofv eq_refl Hbd84 Hevt19) as Hlf2.
    rewrite Hlfv in Hlf2. inv Hlf2.
    assert (Hlem3 : (PTree.set mario_actions_moving._t'19 (Vsingle fv)
                       (PTree.set mario_actions_moving._t'18 (Vsingle sx)
                          (PTree.set mario_actions_moving._t'15 (Vsingle fv) le))) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso; [exact Hlem2 | neq_disc]).
    destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._slideVelX tfloat 88 Mfloat32 _ _ _ _ _
                Hce Hlem3 Hfosx eq_refl Hbd88 Hx2) as (v2 & v & Hev2 & Hcast & HstX & _ & -> & ->).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (vnum & vden & Hevnum & Hevden & Hdiv).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevnum) as (vm1 & vm2 & Hevm1 & Hevm2 & Hmul).
    apply eval_expr_Etempvar_inv in Hevm1. rewrite PTree.gso in Hevm1 by neq_disc.
    rewrite PTree.gss in Hevm1. inv Hevm1.
    apply eval_Econst_single_inv in Hevm2. subst vm2.
    unfold sem_binary_operation, sem_mul, sem_binarith, sem_cast in Hmul. cbn in Hmul. inv Hmul.
    apply eval_expr_Etempvar_inv in Hevden. rewrite PTree.gss in Hevden. inv Hevden.
    unfold sem_binary_operation, sem_div, sem_binarith, sem_cast in Hdiv. cbn in Hdiv. inv Hdiv.
    unfold sem_cast in Hcast. cbn in Hcast. inv Hcast.
    repeat split; [exact HstX | exact Hlem3]. }
  cbn in Hbr. inv Hbr.
  2:{ match goal with
      | Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'18 _) _) _ _ _ _ |- _ =>
          pose proof (HblkX _ _ _ _ Hs) as (_ & _ & Ho)
      end.
      contradiction. }
  match goal with
  | HsX : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'18 _) _) _ ?le1 ?m1 _,
    HsZ : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'16 _) _) _ _ _ _ |- _ =>
      destruct (HblkX _ _ _ _ HsX) as (HstX & Hlem3 & _);
      rename HsZ into Hz
  end.
  (* After storing slideVelX @ 88, loads at 84 (fv) and 92 (sz) are unchanged *)
  assert (Hlfv1 : Mem.load Mfloat32 m1 bm 84 = Some (Vsingle fv)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ HstX); [exact Hlfv | right; left; cbn; lia]. }
  assert (Hlsz1 : Mem.load Mfloat32 m1 bm 92 = Some (Vsingle sz)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ HstX); [exact Hlsz | right; right; cbn; lia]. }
  (* Second rescaling block (slideVelZ) *)
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hz) as (vt16 & Hevt16 & Hz1).
  pose proof (eval_mfield_load_exact ge e _ m1 bm mario._slideVelZ tfloat 92 Mfloat32 vt16
                Hce Hlem3 Hfosz eq_refl Hbd92 Hevt16) as Hlz.
  rewrite Hlsz1 in Hlz. inv Hlz.
  assert (Hlem4 : (PTree.set mario_actions_moving._t'16 (Vsingle sz) le1) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem3 | neq_disc]).
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hz1) as (vt17 & Hevt17 & Hz2).
  pose proof (eval_mfield_load_exact ge e _ m1 bm mario._forwardVel tfloat 84 Mfloat32 vt17
                Hce Hlem4 Hfofv eq_refl Hbd84 Hevt17) as Hlf3.
  rewrite Hlfv1 in Hlf3. inv Hlf3.
  assert (Hlem5 : (PTree.set mario_actions_moving._t'17 (Vsingle fv)
                     (PTree.set mario_actions_moving._t'16 (Vsingle sz) le1)) ! mario._m
                  = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso; [exact Hlem4 | neq_disc]).
  destruct (exec_Sassign_mfield_inv _ _ _ _ bm mario._slideVelZ tfloat 92 Mfloat32 _ _ _ _ _
              Hce Hlem5 Hfosz eq_refl Hbd92 Hz2) as (v2 & v & Hev2 & Hcast & HstZ & _ & -> & ->).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (vnum & vden & Hevnum & Hevden & Hdiv).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevnum) as (vm1 & vm2 & Hevm1 & Hevm2 & Hmul).
  apply eval_expr_Etempvar_inv in Hevm1. rewrite PTree.gso in Hevm1 by neq_disc.
  rewrite PTree.gss in Hevm1. inv Hevm1.
  apply eval_Econst_single_inv in Hevm2. subst vm2.
  unfold sem_binary_operation, sem_mul, sem_binarith, sem_cast in Hmul. cbn in Hmul. inv Hmul.
  apply eval_expr_Etempvar_inv in Hevden. rewrite PTree.gss in Hevden. inv Hevden.
  unfold sem_binary_operation, sem_div, sem_binarith, sem_cast in Hdiv. cbn in Hdiv. inv Hdiv.
  unfold sem_cast in Hcast. cbn in Hcast. inv Hcast.
  repeat split.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ HstZ); [| right; left; cbn; lia].
    pose proof (Mem.load_store_same _ _ _ _ _ _ HstX) as Hx'.
    cbn [Val.load_result] in Hx'. exact Hx'.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ HstZ) as Hz'.
    cbn [Val.load_result] in Hz'. exact Hz'.
Qed.
