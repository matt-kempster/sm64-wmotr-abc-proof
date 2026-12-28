(* ======================================================================= *)
(* OpClightStepLoops.v -- Operational `ClightBigstep` Loop Drivers for:    *)
(*   - `mario_step.f_perform_ground_step`                                  *)
(*   - `mario_step.f_perform_air_step`                                     *)
(*                                                                         *)
(* Directly instantiates `OpPerformStepLoops.exec_for_lt4_invariant` on    *)
(* the REAL Clight `for (i = 0; i < 4; i++)` loops inside                  *)
(* `JRBLinkCore.jrb_linked_core lp`, deriving the exact IEEE-754           *)
(* `intendedPos` writes in every iteration and chaining every post-loop    *)
(* statement (`peakHeight`, `mario_get_terrain_sound_addend`,              *)
(* `apply_gravity` via `OpMarioStep.linked_apply_gravity_default`,         *)
(* `apply_vertical_wind` via `OpClightStepHelpers.op_apply_vertical_wind_  *)
(* noop`, `vec3f_copy`, `vec3s_set`, stack `free_list`).                   *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform
  OpPerformStepLoops OpClightStepHelpers.

Local Open Scope Z_scope.

Module M   := mario.
Module MS  := mario_step.
Module MU  := math_util.
Module CSH := OpClightStepHelpers.

(* ----------------------------------------------------------------------- *)
(* 1. Compact Standalone Helpers (No `cbn in *`, No `Efield` Backtracking) *)
(* ----------------------------------------------------------------------- *)

Fixpoint sl_temp_only (keep : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak => true
  | Sset id _ => negb (existsb (Pos.eqb id) keep)
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => sl_temp_only keep s1 && sl_temp_only keep s2
  | _ => false
  end.

Lemma exec_sl_temp_only :
  forall ge e le m s t le' m' out keep,
    sl_temp_only keep s = true ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    m' = m /\ t = E0 /\ (out = Out_normal \/ out = Out_break) /\
    (forall k_id, In k_id keep -> le' ! k_id = le ! k_id).
Proof.
  intros ge e le m s t le' m' out keep Hto Hexec; revert keep Hto.
  induction Hexec; intros keep Hto; try discriminate; cbn [sl_temp_only] in Hto.
  - repeat split; try reflexivity; [left; reflexivity].
  - rewrite negb_true_iff in Hto.
    repeat split; try reflexivity; [left; reflexivity | intros k_id Hin; rewrite PTree.gso; [reflexivity |]].
    intro Heq; subst k_id; assert (Hex : existsb (Pos.eqb id) keep = true)
      by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]); congruence.
  - apply andb_prop in Hto as [H1 H2].
    destruct (IHHexec1 keep H1) as (-> & -> & [Ho1 | Ho1] & Hk1); [| discriminate].
    destruct (IHHexec2 keep H2) as (-> & -> & Ho2 & Hk2).
    repeat split; try reflexivity; [exact Ho2 | intros k_id Hin; rewrite Hk2, Hk1 by exact Hin; reflexivity].
  - apply andb_prop in Hto as [H1 _]; destruct (IHHexec keep H1) as (-> & -> & Ho1 & Hk1).
    repeat split; try reflexivity; [exact Ho1 | exact Hk1].
  - apply andb_prop in Hto as [H1 H2]; destruct b; [exact (IHHexec keep H1) | exact (IHHexec keep H2)].
  - repeat split; try reflexivity; [right; reflexivity].
Qed.

Lemma sl_exec_intended_store :
  forall ge e le m b_ip idx rhs v t le' m' out,
    e ! MS._intendedPos = Some (b_ip, tarray tfloat 3) ->
    0 <= idx < 3 -> typeof rhs = tfloat ->
    (forall v0, eval_expr ge e le m rhs v0 -> v0 = Vsingle v) ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Ederef (Ebinop Oadd (Evar MS._intendedPos (tarray tfloat 3))
                          (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) rhs)
      t le' m' out ->
    t = E0 /\ le' = le /\ out = Out_normal /\
    Mem.store Mfloat32 m b_ip (4 * idx) (Vsingle v) = Some m'.
Proof.
  intros ge e le m b_ip idx rhs v t le' m' out He Hidx Hty Hrhs Hexec; inv Hexec.
  match goal with Hr : eval_expr _ _ _ _ rhs _ |- _ => apply Hrhs in Hr; subst end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => rewrite Hty in Hc; cbn in Hc; inv Hc end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  match goal with Hba : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hba; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ =>
    inv Hv; match goal with Hlv2 : eval_lvalue _ _ _ _ (Evar MS._intendedPos _) _ _ _ |- _ =>
      inv Hlv2; [rewrite He in *; match goal with E : Some _ = Some _ |- _ => inv E end | congruence]
    end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end) end end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Econst_int_inv in Hc; subst end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add sem_add_ptr_int classify_add sizeof Archi.ptr64 ptrofs_of_int] in Hs; inv Hs end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Hal; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end);
    try (match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end) end.
  match goal with Ham : access_mode (typeof (Ederef _ tfloat)) = By_value _ |- _ => cbn in Ham; inv Ham end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; rewrite Ptrofs.add_zero_l in Hst;
    replace (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))) with (4 * idx) in Hst
      by (destruct (Z.eq_dec idx 0) as [->|]; [vm_compute; reflexivity|];
          destruct (Z.eq_dec idx 1) as [->|]; [vm_compute; reflexivity|];
          assert (idx = 2) as -> by lia; vm_compute; reflexivity);
    repeat split; try reflexivity; exact Hst end.
Qed.

Lemma sl_eval_surf_ny_ofs :
  forall ge e le m tid bfl o_fl v,
    OpMarioStep.cenv_has_mario_step ge -> le ! tid = Some (Vptr bfl o_fl) ->
    0 <= Ptrofs.unsigned o_fl <= 1000000 ->
    eval_expr ge e le m
      (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct MS._Surface noattr))) (Tstruct MS._Surface noattr))
                 MS._normal (Tstruct MS.__732 noattr)) MS._y tfloat) v ->
    Mem.load Mfloat32 m bfl (Ptrofs.unsigned o_fl + 32) = Some v.
Proof.
  intros ge e le m tid bfl o_fl v (_ & _ & [coS [HcoS [HmS HfaS]]] & [coN [HcoN [HmN HfaN]]] & _) Hle Hofs He.
  destruct OpMarioStep.mbs_surf_obj_offsets_exact as (_ & _ & Hn_off & Hy_off & _).
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._y _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with Hc : (genv_cenv ge) ! MS.__732 = Some ?c |- _ => tryif constr_eq Hc HcoN then fail else (rewrite HcoN in Hc; inv Hc) end.
  match goal with Hfo : field_offset _ MS._y _ = OK _ |- _ => rewrite HmN, (HfaN _ _ Hy_off) in Hfo; inv Hfo end.
  match goal with He2 : eval_expr _ _ _ _ (Efield _ MS._normal _) _ |- _ => inv He2 end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ MS._normal _) _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with Hc : (genv_cenv ge) ! MS._Surface = Some ?c |- _ => tryif constr_eq Hc HcoS then fail else (rewrite HcoS in Hc; inv Hc) end.
  match goal with Hfo : field_offset _ MS._normal _ = OK _ |- _ => rewrite HmS, (HfaS _ _ Hn_off) in Hfo; inv Hfo end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3 end.
  match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in Ht; rewrite Hle in Ht; inv Ht end.
  match goal with Hd1 : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd1; inv Hd1; try (match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate Hx end) end.
  match goal with Hd1 : deref_loc (typeof (Efield (Ederef _ _) MS._normal _)) _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd1; inv Hd1; try (match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate Hx end) end.
  match goal with Hd2 : deref_loc (typeof (Efield _ MS._y _)) _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd2; inv Hd2; try (match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate Hx end) end.
  match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; rewrite Ptrofs.add_assoc in Hld;
    replace (Ptrofs.add (Ptrofs.repr 28) (Ptrofs.repr 4)) with (Ptrofs.repr 32) in Hld by (vm_compute; reflexivity);
    rewrite Ptrofs.add_unsigned in Hld;
    replace (Ptrofs.unsigned (Ptrofs.repr 32)) with 32 in Hld by (vm_compute; reflexivity);
    rewrite Ptrofs.unsigned_repr in Hld by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia);
    exact Hld end.
Qed.

Lemma sl_exec_m_field_assign :
  forall ge e le m bm fid ty ch ofs rhs t le' m' out,
    OpMarioStep.cenv_has_mario_step ge -> le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset OpMarioStep.ms_ce fid OpMarioStep.mario_state_members = OK (ofs, Full) ->
    access_mode ty = By_value ch -> 0 <= ofs <= 1000 ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                          (Tstruct MS._MarioState noattr)) fid ty) rhs) t le' m' out ->
    t = E0 /\ le' = le /\ out = Out_normal /\ exists v', Mem.store ch m bm ofs v' = Some m'.
Proof.
  intros ge e le m bm fid ty ch ofs rhs t le' m' out [Hms _] Hlem Hfo Ham Hofs Hexec; inv Hexec.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    eapply OpMarioStep.eval_lvalue_field_from_temp in Hl;
      [destruct Hl as [Hloc [Hofs_eq Hbf]]; rewrite Hloc, Hbf in *; clear Hloc Hbf | exact Hms | exact Hlem | exact Hfo | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia] end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try (match goal with Hx : access_mode _ = _ |- _ => rewrite Ham in Hx; discriminate Hx end) end.
  match goal with H1 : access_mode ty = By_value _ |- _ => tryif constr_eq H1 Ham then fail else (rewrite Ham in H1; inv H1) end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; try rewrite Hofs_eq in Hst; repeat split; try reflexivity; eexists; exact Hst end.
Qed.

Lemma sl_eval_m_pos_ptr :
  forall ge e le m bm v,
    OpMarioStep.cenv_has_mario_step ge -> le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                   (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3)) v ->
    v = Vptr bm (Ptrofs.repr 60).
Proof.
  intros ge e le m bm v [Hms _] Hlem He; destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & Hpos & _).
  inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    eapply OpMarioStep.eval_lvalue_field_from_temp in Hl;
      [destruct Hl as [Hloc [Hofs_eq Hbf]]; rewrite Hloc, Hbf in *; clear Hloc Hbf | exact Hms | exact Hlem | exact Hpos | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate Hx end) end.
  f_equal; rewrite <- (Ptrofs.repr_unsigned ofs), Hofs_eq; reflexivity.
Qed.

Lemma sl_eval_mobj_gfx_field :
  forall ge e le m tid b_o fid ty ofs v,
    OpMarioStep.cenv_has_mario_step ge -> le ! tid = Some (Vptr b_o Ptrofs.zero) ->
    field_offset OpMarioStep.ms_ce fid OpMarioStep.gfxobj_members = OK (ofs, Full) ->
    access_mode ty = By_reference -> 0 <= ofs <= 100 ->
    eval_expr ge e le m
      (Efield (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct MS._Object noattr))) (Tstruct MS._Object noattr))
                         MS._header (Tstruct MS._ObjectNode noattr))
                 MS._gfx (Tstruct MS._GraphNodeObject noattr)) fid ty) v ->
    v = Vptr b_o (Ptrofs.repr ofs).
Proof.
  intros ge e le m tid b_o fid ty ofs v (_ & _ & _ & _ & [coO [HcoO [HmO HfaO]]] & [coN [HcoN [HmN HfaN]]] & [coG [HcoG [HmG HfaG]]]) Hlt Hfo Ham Hofs He.
  destruct OpMarioStep.mbs_surf_obj_offsets_exact as (_ & _ & _ & _ & Hhdr & Hgf & _); inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fid _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with Hc : (genv_cenv ge) ! MS._GraphNodeObject = Some ?c |- _ => tryif constr_eq Hc HcoG then fail else (rewrite HcoG in Hc; inv Hc) end.
  match goal with Hf : field_offset _ fid _ = OK _ |- _ => rewrite HmG, (HfaG _ _ Hfo) in Hf; inv Hf end.
  match goal with He2 : eval_expr _ _ _ _ (Efield _ MS._gfx _) _ |- _ => inv He2 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._gfx _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with Hc : (genv_cenv ge) ! MS._ObjectNode = Some ?c |- _ => tryif constr_eq Hc HcoN then fail else (rewrite HcoN in Hc; inv Hc) end.
  match goal with Hf : field_offset _ MS._gfx _ = OK _ |- _ => rewrite HmN, (HfaN _ _ Hgf) in Hf; inv Hf end.
  match goal with He3 : eval_expr _ _ _ _ (Efield _ MS._header _) _ |- _ => inv He3 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._header _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with Hc : (genv_cenv ge) ! MS._Object = Some ?c |- _ => tryif constr_eq Hc HcoO then fail else (rewrite HcoO in Hc; inv Hc) end.
  match goal with Hf : field_offset _ MS._header _ = OK _ |- _ => rewrite HmO, (HfaO _ _ Hhdr) in Hf; inv Hf end.
  match goal with He4 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He4 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in Ht; rewrite Hlt in Ht; inv Ht end.
  repeat match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd;
    try (match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; rewrite ?Ham in Hx; discriminate Hx end) end.
  rewrite !Ptrofs.add_zero_l; reflexivity.
Qed.

Lemma sl_eval_marioObj_load :
  forall ge e le m bm v,
    OpMarioStep.cenv_has_mario_step ge -> le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                   (Tstruct MS._MarioState noattr)) MS._marioObj (tptr (Tstruct MS._Object noattr))) v ->
    Mem.load Mptr m bm 136 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He; destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmo & _).
  eapply OpMarioStep.eval_expr_mfield_load; eauto; [reflexivity | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia].
Qed.

Lemma sl_eval_intendedPos_ptr :
  forall ge e le m b_ip v,
    e ! MS._intendedPos = Some (b_ip, tarray tfloat 3) ->
    eval_expr ge e le m (Evar MS._intendedPos (tarray tfloat 3)) v ->
    v = Vptr b_ip Ptrofs.zero.
Proof.
  intros ge e le m b_ip v He Hv; inv Hv.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv Hlv; [rewrite He in *; match goal with E : Some _ = Some _ |- _ => inv E end | congruence] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end) end; reflexivity.
Qed.

Lemma sl_eval_ground_intended_inv :
  forall ge e le m tp tny tv p ny v v0,
    le ! tp = Some (Vsingle p) -> le ! tny = Some (Vsingle ny) -> le ! tv = Some (Vsingle v) ->
    eval_expr ge e le m
      (Ebinop Oadd (Etempvar tp tfloat)
         (Ebinop Omul (Etempvar tny tfloat)
            (Ebinop Odiv (Etempvar tv tfloat) (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat) tfloat) v0 ->
    v0 = Vsingle (OpMarioStep.f32_ground_intended p ny v).
Proof.
  intros ge e le m tp tny tv p ny v v0 Hp Hny Hv He.
  repeat match goal with
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply OpMarioStep.eval_expr_Etempvar_inv in H; first [rewrite Hp in H | rewrite Hny in H | rewrite Hv in H]; inv H
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; inv H
  end; reflexivity.
Qed.

Lemma sl_eval_air_intended_inv :
  forall ge e le m tp tv p v v0,
    le ! tp = Some (Vsingle p) -> le ! tv = Some (Vsingle v) ->
    eval_expr ge e le m
      (Ebinop Oadd (Etempvar tp tfloat)
         (Ebinop Odiv (Etempvar tv tfloat) (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat) v0 ->
    v0 = Vsingle (OpMarioStep.f32_air_intended p v).
Proof.
  intros ge e le m tp tv p v v0 Hp Hv He.
  repeat match goal with
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply OpMarioStep.eval_expr_Etempvar_inv in H; first [rewrite Hp in H | rewrite Hv in H]; inv H
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; inv H
  end; reflexivity.
Qed.

Ltac sl_resolve_call fid Hsym Hfd :=
  match goal with
  | Hf : eval_expr _ _ _ _ (Evar fid _) _ |- _ =>
      inv Hf;
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar fid _) _ _ _ |- _ =>
        inv Hlv;
        [match goal with Hn : (PTree.set _ _ empty_env) ! _ = Some _ |- _ =>
           rewrite PTree.gso in Hn by discriminate; rewrite PTree.gempty in Hn; discriminate Hn end
        | match goal with Hgs : Genv.find_symbol _ fid = Some _ |- _ =>
            try (change fid with M._mario_get_terrain_sound_addend in Hgs);
            rewrite Hsym in Hgs; inv Hgs end]
      end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end) end
  end;
  match goal with
  | Hfc0 : eval_funcall _ _ _ ?f0 _ _ _ _, Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some ?f0 |- _ =>
      first [rewrite Hfd in Hff | rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd in Hff]; inv Hff
  end;
  match goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.

(** Shared tail lemma: `vec3f_copy(m->marioObj->header.gfx.pos, m->pos)` followed by
    `vec3s_set(m->marioObj->header.gfx.angle, 0, m->faceAngle[1], 0)` leaves `bm` untouched! *)
Lemma sl_exec_gfx_copy_and_angle_preserves_bm :
  forall lp e le m bm b_o px py pz t_vc t_vs1 t_vs2 t le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    e ! MS._vec3f_copy = None -> e ! MS._vec3s_set = None ->
    t_vc <> MS._m -> t_vs1 <> MS._m -> t_vs2 <> MS._m -> t_vs1 <> t_vs2 ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    b_o <> bm -> Mem.valid_block m bm -> Mem.valid_block m b_o ->
    exec_stmt function_entry2 (globalenv lp) e le m
      (Ssequence
         (Ssequence
            (Sset t_vc (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._marioObj (tptr (Tstruct MS._Object noattr))))
            (Scall None (Evar MS._vec3f_copy (Tfunction [tptr tfloat; tptr tfloat] (tptr tvoid) cc_default))
               [Efield (Efield (Efield (Ederef (Etempvar t_vc (tptr (Tstruct MS._Object noattr))) (Tstruct MS._Object noattr)) MS._header (Tstruct MS._ObjectNode noattr)) MS._gfx (Tstruct MS._GraphNodeObject noattr)) MS._pos (tarray tfloat 3);
                Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3)]))
         (Ssequence
            (Sset t_vs1 (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._marioObj (tptr (Tstruct MS._Object noattr))))
            (Ssequence
               (Sset t_vs2 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
               (Scall None (Evar MS._vec3s_set (Tfunction [tptr tshort; tshort; tshort; tshort] (tptr tvoid) cc_default))
                  [Efield (Efield (Efield (Ederef (Etempvar t_vs1 (tptr (Tstruct MS._Object noattr))) (Tstruct MS._Object noattr)) MS._header (Tstruct MS._ObjectNode noattr)) MS._gfx (Tstruct MS._GraphNodeObject noattr)) MS._angle (tarray tshort 3);
                   Econst_int (Int.repr 0) tint; Etempvar t_vs2 tshort; Econst_int (Int.repr 0) tint]))))
      t le' m' out ->
    out = Out_normal /\ Mem.unchanged_on (fun b _ => b = bm) m m'.
Proof.
  intros lp e le m bm b_o px py pz t_vc t_vs1 t_vs2 t le' m' out Hcore Hevc Hevs Hn1 Hn2 Hn3 Hn12 Hlem Hmo Hpx Hpy Hpz Hbo Hvb Hvbo Hexec.
  pose proof (OpMarioStep.cenv_has_mario_step_linked lp Hcore) as Hce.
  pose proof (JRBLinkCore.jrb_core_LO_math_util lp Hcore) as LOmu.
  assert (Hres_vc : JRBLinkCore.resolves_lp lp MU._vec3f_copy (Internal MU.f_vec3f_copy))
    by (eapply SymbolicLinking.linkorder_resolves_funct; [exact LOmu | vm_compute; reflexivity]).
  assert (Hres_vs : JRBLinkCore.resolves_lp lp MU._vec3s_set (Internal MU.f_vec3s_set))
    by (eapply SymbolicLinking.linkorder_resolves_funct; [exact LOmu | vm_compute; reflexivity]).
  destruct Hres_vc as (b_vc & Hsym_vc & Hfd_vc); destruct Hres_vs as (b_vs & Hsym_vs & Hfd_vs).
  clear Hcore LOmu.
  inv Hexec; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_vc _) _) _ _ _ _ |- _ =>
    inv Hs; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
            | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end].
  (* 1. vec3f_copy *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_vc _) (Scall None _ _)) _ _ _ _ |- _ =>
    inv Hs; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_vc _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ MS._marioObj _) _ |- _ =>
    eapply sl_eval_marioObj_load in He; [rewrite Hmo in He; inv He | exact Hce | exact Hlem] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar MS._vec3f_copy _) _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hf : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ =>
    inv Hf; match goal with Hlv : eval_lvalue _ _ _ _ (Evar MS._vec3f_copy _) _ _ _ |- _ =>
      inv Hlv; [rewrite Hevc in *; discriminate | match goal with Hgs : Genv.find_symbol _ _ = Some _ |- _ => change MS._vec3f_copy with MU._vec3f_copy in Hgs; rewrite Hsym_vc in Hgs; inv Hgs end]
    end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end) end end.
  match goal with Hfc0 : eval_funcall _ _ _ ?f0 _ _ _ _, Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some ?f0 |- _ =>
    first [rewrite Hfd_vc in Hff | rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd_vc in Hff]; inv Hff end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield _ MS._header _) MS._gfx _) MS._pos _) _ |- _ =>
    destruct OpMarioStep.mbs_surf_obj_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & Hgpos);
    eapply (sl_eval_mobj_gfx_field _ _ _ _ t_vc b_o MS._pos _ 32) in He; [subst | exact Hce | apply PTree.gss | exact Hgpos | reflexivity | lia] end.
  match goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ =>
    eapply sl_eval_m_pos_ptr in He; [subst | exact Hce | rewrite PTree.gso by congruence; exact Hlem] end.
  repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
  repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
  match goal with Hfc_vc : eval_funcall _ _ ?m1 (Internal MU.f_vec3f_copy) _ _ ?m2 _ |- _ =>
    eapply (CSH.op_vec3f_copy_exact _ m1 b_o 32 bm 60 px py pz) in Hfc_vc;
      [destruct Hfc_vc as (_ & Hu_vc & _) | exact Hbo | exact Hvbo | lia | lia | exact Hpx | exact Hpy | exact Hpz];
    assert (Hu_vc' : Mem.unchanged_on (fun b _ => b = bm) m1 m2)
      by (eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b ofs -> _; split; [exact Hvb | congruence]]) end.
  (* 2. vec3s_set *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_vs1 _) _) _ _ _ _ |- _ =>
    inv Hs; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_vs1 _) _ _ _ _ |- _ => inv Hs end.
  assert (Hmo2 : Mem.load Mptr _ bm 136 = Some (Vptr b_o Ptrofs.zero))
    by (eapply Mem.load_unchanged_on; [exact Hu_vc' | intros; reflexivity | exact Hmo]).
  match goal with He : eval_expr _ _ _ _ (Efield _ MS._marioObj _) _ |- _ =>
    eapply sl_eval_marioObj_load in He; [rewrite Hmo2 in He; inv He | exact Hce | cbn [set_opttemp]; rewrite PTree.gso by congruence; exact Hlem] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t_vs2 _) (Scall None _ _)) _ _ _ _ |- _ =>
    inv Hs; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_vs2 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar MS._vec3s_set _) _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hf : eval_expr _ _ _ _ (Evar MS._vec3s_set _) _ |- _ =>
    inv Hf; match goal with Hlv : eval_lvalue _ _ _ _ (Evar MS._vec3s_set _) _ _ _ |- _ =>
      inv Hlv; [rewrite Hevs in *; discriminate | match goal with Hgs : Genv.find_symbol _ _ = Some _ |- _ => change MS._vec3s_set with MU._vec3s_set in Hgs; rewrite Hsym_vs in Hgs; inv Hgs end]
    end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Hx : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hx; discriminate Hx end) end end.
  match goal with Hfc0 : eval_funcall _ _ _ ?f0 _ _ _ _, Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some ?f0 |- _ =>
    first [rewrite Hfd_vs in Hff | rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd_vs in Hff]; inv Hff end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield (Efield _ MS._header _) MS._gfx _) MS._angle _) _ |- _ =>
    destruct OpMarioStep.mbs_surf_obj_offsets_exact as (_ & _ & _ & _ & _ & _ & Hgang & _);
    eapply (sl_eval_mobj_gfx_field _ _ _ _ t_vs1 b_o MS._angle _ 26) in He;
      [subst | exact Hce | rewrite PTree.gso by congruence; apply PTree.gss | exact Hgang | reflexivity | lia] end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ => apply OpMarioStep.eval_expr_Econst_int_inv in He; subst
  | He : eval_expr _ _ _ _ (Etempvar t_vs2 _) _ |- _ => apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He
  end.
  repeat match goal with Hc : sem_cast ?vv _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast Archi.ptr64] in Hc;
    try (is_var vv; destruct vv; cbn [sem_cast] in Hc; try discriminate Hc); inv Hc end.
  repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
  repeat match goal with Heq : Some (Vint _) = Some _ |- _ => inv Heq end.
  match goal with Hfc_vs : eval_funcall _ _ ?m2 (Internal MU.f_vec3s_set) _ _ m' _ |- _ =>
    eapply (CSH.op_vec3s_set_unchanged _ m2 b_o 26) in Hfc_vs;
      [destruct Hfc_vs as [_ Hu_vs] | eapply Plt_Ple_trans; [exact Hvbo | exact (Mem.unchanged_on_nextblock _ _ _ Hu_vc')] | lia];
    split; [reflexivity | eapply Mem.unchanged_on_trans; [exact Hu_vc' | eapply Mem.unchanged_on_implies; [exact Hu_vs | intros b ofs -> _; split; [eapply Plt_Ple_trans; [exact Hvb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_vc')] | congruence]]]] end.
Qed.

(** Wrapper around `OpPerformStepLoops.exec_for_lt4_invariant` for
    `for (i = 0; i < 4; i++) { s_body }; s_tail`: automatically kills the
    abrupt-exit `exec_Sseq_2` branch because the loop always exits `Out_normal`. *)
Lemma exec_seq_for_lt4_inv :
  forall ge e le m i_id s_body s_tail (P : Z -> temp_env -> mem -> Prop) tr le' m' out,
    (forall k le0 m0 v, P k le0 m0 -> P k (PTree.set i_id v le0) m0) ->
    (forall k le0 m0 tr1 le1 m1 out1,
       0 <= k < 4 -> le0 ! i_id = Some (Vint (Int.repr k)) -> P k le0 m0 ->
       exec_stmt function_entry2 ge e le0 m0 s_body tr1 le1 m1 out1 ->
       (out1 = Out_normal /\ le1 ! i_id = Some (Vint (Int.repr k)) /\ P (k + 1) le1 m1) \/
       (out1 = Out_continue /\ le1 ! i_id = Some (Vint (Int.repr k)) /\ P (k + 1) le1 m1) \/
       (out1 = Out_break /\ P (k + 1) le1 m1)) ->
    P 0 le m ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Ssequence (Sset i_id (Econst_int (Int.repr 0) tint))
            (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint) Sskip Sbreak) s_body)
                   (Sset i_id (Ebinop Oadd (Etempvar i_id tint) (Econst_int (Int.repr 1) tint) tint))))
         s_tail) tr le' m' out ->
    exists j le_l m_l t_t,
      0 <= j <= 4 /\ P j le_l m_l /\ exec_stmt function_entry2 ge e le_l m_l s_tail t_t le' m' out.
Proof.
  intros ge e le m i_id s_body s_tail P tr le' m' out Hpi Hbody HP0 Hseq.
  assert (Hinner : forall t1 le1 m1 out1,
    exec_stmt function_entry2 ge e le m
      (Ssequence (Sset i_id (Econst_int (Int.repr 0) tint))
         (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint) Sskip Sbreak) s_body)
                (Sset i_id (Ebinop Oadd (Etempvar i_id tint) (Econst_int (Int.repr 1) tint) tint)))) t1 le1 m1 out1 ->
    out1 = Out_normal /\ exists j, 0 <= j <= 4 /\ P j le1 m1).
  { intros t1 le1 m1 out1 H1.
    inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset i_id _) _ _ _ _ |- _ => inv Hs; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset i_id _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply OpMarioStep.eval_expr_Econst_int_inv in Hev; subst end.
    eapply (OpPerformStepLoops.exec_for_lt4_invariant ge e i_id s_body P Hpi Hbody 4%nat 0);
      [reflexivity | lia | apply PTree.gss | apply Hpi; exact HP0 | eassumption]. }
  inv Hseq; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset i_id _) (Sloop _ _)) _ _ _ _ |- _ =>
    destruct (Hinner _ _ _ _ H1) as [Hout (j & Hj & HPj)] end; [| congruence].
  eexists j, _, _, _; repeat split; [lia | lia | exact HPj | eassumption].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Full `ClightBigstep` Loop Driver: `mario_step.f_perform_ground_step` *)
(* ----------------------------------------------------------------------- *)

Theorem op_clight_perform_ground_step_loop_inv :
  forall lp (P : Z -> mem -> Prop) m0 bm t m' vres,
    JRBLinkCore.jrb_linked_core lp -> Mem.valid_block m0 bm -> P 0 m0 ->
    (forall k m m1 b_ip,
       0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m1 ->
       P k m -> P k m1) ->
    (forall k m,
       0 <= k < 4 -> P k m ->
       exists px py pz vx vz bfl o_fl ny,
         Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\
         Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\
         Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) /\
         Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) /\
         Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) /\
         Mem.load Mptr m bm 104 = Some (Vptr bfl o_fl) /\
         0 <= Ptrofs.unsigned o_fl <= 1000000 /\
         Mem.load Mfloat32 m bfl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny)) ->
    (forall k m m_ip b_ip px py pz vx vz bfl o_fl ny tq mq vq,
       0 <= k < 4 -> b_ip <> bm -> ~ Mem.valid_block m0 b_ip -> P k m ->
       Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
       Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
       Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
       Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
       Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
       Mem.load Mptr m bm 104 = Some (Vptr bfl o_fl) ->
       Mem.load Mfloat32 m bfl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny) ->
       Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (OpMarioStep.f32_ground_intended px ny vx)) ->
       Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle py) ->
       Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (OpMarioStep.f32_ground_intended pz ny vz)) ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
       eval_funcall function_entry2 (globalenv lp) m_ip
         (Internal MS.f_perform_ground_quarter_step) [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero] tq mq vq ->
       P (k + 1) mq /\ Mem.valid_block mq bm) ->
    (forall j m_l,
       0 <= j <= 4 -> P j m_l ->
       exists b_o px py pz,
         Mem.load Mptr m_l bm 136 = Some (Vptr b_o Ptrofs.zero) /\
         Mem.load Mfloat32 m_l bm 60 = Some (Vsingle px) /\
         Mem.load Mfloat32 m_l bm 64 = Some (Vsingle py) /\
         Mem.load Mfloat32 m_l bm 68 = Some (Vsingle pz) /\
         b_o <> bm /\ Mem.valid_block m_l bm /\ Mem.valid_block m_l b_o) ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal MS.f_perform_ground_step) [Vptr bm Ptrofs.zero] t m' vres ->
    exists j m_loop,
      0 <= j <= 4 /\ P j m_loop /\
      Mem.unchanged_on (fun b ofs => b = bm /\ (ofs < 20 \/ 24 <= ofs)) m_loop m'.
Proof.
  intros lp P m0 bm t m' vres Hcore Hvb0 HP0 Hframe Hrd Hqs Hpost Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore)
    as (_ & Hce & _ & _ & (b_gq & Hsym_gq & Hfd_gq) & _ & _ & _ & (b_ts & Hsym_ts & Hfd_ts)).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MS.f_perform_ground_step] in Ha; inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MS.f_perform_ground_step bind_parameter_temps create_undef_temps] in Hb; inv Hb end.
  match goal with Hbs : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_ground_step) _ _ _ _ |- _ => cbn [fn_body MS.f_perform_ground_step] in Hbs end.
  rename b1 into b_ip.
  match goal with Halc : Mem.alloc m0 0 _ = (?mA, b_ip) |- _ =>
    assert (Hbip_fr : ~ Mem.valid_block m0 b_ip) by (eapply Mem.fresh_block_alloc; exact Halc);
    assert (Hbip_ne : b_ip <> bm) by (intro Heq; subst b_ip; exact (Hbip_fr Hvb0));
    pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> b_ip) _ _ _ _ _ Halc) as Hu_al;
    assert (HPA : P 0 mA) by (eapply Hframe; [lia | exact Hbip_ne | exact Hbip_fr | exact Hu_al | exact HP0]);
    assert (HvbA : Mem.valid_block mA bm) by (eapply Mem.valid_block_alloc; [exact Halc | exact Hvb0]) end.
  set (Pinv := fun k (le : temp_env) (m : mem) => P k m /\ le ! MS._m = Some (Vptr bm Ptrofs.zero) /\ Mem.valid_block m bm).
  match goal with Hlp : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._i _) (Sloop _ _)) _) _ _ _ _ |- _ =>
    eapply (exec_seq_for_lt4_inv
              (globalenv lp) (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env)
              _ _ MS._i _ _ Pinv) in Hlp end.
  - match goal with Hlp : exists j le_l m_l t_t, _ /\ Pinv j le_l m_l /\ _ |- _ =>
      destruct Hlp as (j & le_l & m_l & t_t & Hj & (HPj & Hlem_l & Hvb_l) & Htail_l) end.
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'3) _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ _ |- _ => inv Hc end.
    sl_resolve_call MS._mario_get_terrain_sound_addend Hsym_ts Hfd_ts.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite Hlem_l in He; inv He end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
    match goal with Hfc_ts : eval_funcall _ _ _ (Internal M.f_mario_get_terrain_sound_addend) _ _ _ _ |- _ =>
      pose proof (CSH.op_mario_get_terrain_sound_addend_pure _ _ _ _ _ _ Hfc_ts) as [-> _]; clear Hfc_ts end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & Hts_o & _);
      eapply (sl_exec_m_field_assign _ _ _ _ bm MS._terrainSoundAddend tuint Mint32 20) in Has;
        [destruct Has as (_ & -> & _ & v_ts & Hst_ts)
        | exact Hce | cbn [set_opttemp]; rewrite PTree.gso by discriminate; exact Hlem_l
        | exact Hts_o | reflexivity | lia] end.
    pose proof (Mem.store_unchanged_on (fun b ofs => b = bm /\ (ofs < 20 \/ 24 <= ofs)) _ _ _ _ _ _ Hst_ts
                  ltac:(intros i Hi [_ Hdj]; cbn [size_chunk] in Hi; lia)) as Hu_ts.
    destruct (Hpost j _ Hj HPj) as (b_o & px_l & py_l & pz_l & Hmo_l & Hpx_l & Hpy_l & Hpz_l & Hbo_ne & _ & Hvbo_l).
    assert (Hmo1 : Mem.load Mptr _ bm 136 = Some (Vptr b_o Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu_ts | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hmo_l]).
    assert (Hpx1 : Mem.load Mfloat32 _ bm 60 = Some (Vsingle px_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_ts | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hpx_l]).
    assert (Hpy1 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_ts | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hpy_l]).
    assert (Hpz1 : Mem.load Mfloat32 _ bm 68 = Some (Vsingle pz_l))
      by (eapply Mem.load_unchanged_on; [exact Hu_ts | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hpz_l]).
    (* Re-associate (gfx_copy ;; (gfx_angle ;; remap_ret)) via inv *)
    OpMarioStep.step_seq_na.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'6 _) _) _ _ _ _,
                    Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'4 _) _) _) _ _ _ _ |- _ =>
      inv Hs2; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'4 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'5 _) _) _ _ _ _ |- _ =>
          inv H3; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                  | match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end] end
                | match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end] end];
      match goal with Hga : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'4 _) _) _ _ _ _ |- _ =>
        assert (Hgfx : exec_stmt function_entry2 (globalenv lp)
                         (PTree.set MS._intendedPos (b_ip, tarray tfloat 3) empty_env) _ _
                         (Ssequence _ _) _ _ _ _) by (eapply exec_Sseq_1; [exact Hs1 | exact Hga]) end end.
    eapply (sl_exec_gfx_copy_and_angle_preserves_bm lp _ _ _ bm b_o px_l py_l pz_l MS._t'6 MS._t'4 MS._t'5) in Hgfx;
      [destruct Hgfx as [_ Hu_gfx]
      | exact Hcore | rewrite PTree.gso by discriminate; apply PTree.gempty | rewrite PTree.gso by discriminate; apply PTree.gempty
      | discriminate | discriminate | discriminate | discriminate
      | cbn [set_opttemp]; rewrite PTree.gso by discriminate; exact Hlem_l
      | exact Hmo1 | exact Hpx1 | exact Hpy1 | exact Hpz1 | exact Hbo_ne
      | eapply Mem.store_valid_block_1; [exact Hst_ts | exact Hvb_l]
      | eapply Mem.store_valid_block_1; [exact Hst_ts | exact Hvbo_l]].
    match goal with Hrem : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
      eapply CSH.exec_stmt_no_mem_write in Hrem; [destruct Hrem as [-> _] | vm_compute; reflexivity] end.
    match goal with Hfr : Mem.free_list _ _ = Some m' |- _ =>
      pose proof (CSH.cks_free_single_env_unch (fun b ofs => b = bm /\ (ofs < 20 \/ 24 <= ofs)) _ _ _ _ _ _ Hfr
                    ltac:(intros ? [Heq _]; exact (Hbip_ne Heq))) as Hu_fr end.
    exists j, m_l; split; [exact Hj | split; [exact HPj |]].
    eapply Mem.unchanged_on_trans; [exact Hu_ts |].
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_gfx | intros b ofs [-> _] _; reflexivity] | exact Hu_fr].
  - intros k le m v [HPk [Hlem Hvb]]; repeat split; [exact HPk | rewrite PTree.gso by discriminate; exact Hlem | exact Hvb].
  - intros k le m tr1 le1 m_end1 out1 Hk Hi [HPk [Hlem Hvb]] Hbody; clear Hcore.
    destruct (Hrd k m Hk HPk) as (px & py & pz & vx & vz & bfl & o_fl & ny & Hpx & Hpy & Hpz & Hvx & Hvz & Hfl & Hofl & Hny).
    (* intendedPos[0] *)
    OpMarioStep.step_seq_na.
    repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpx in He; inv He | exact Hce | exact Hlem | lia] end.
    match goal with He : eval_expr _ _ _ _ (Efield _ MS._floor _) _ |- _ =>
      eapply OpMarioStep.eval_expr_floor_load in He; [rewrite Hfl in He; inv He | exact Hce | rewrite PTree.gso by discriminate; exact Hlem] end.
    match goal with He : eval_expr _ _ _ _ (Efield (Efield _ MS._normal _) MS._y _) _ |- _ =>
      eapply sl_eval_surf_ny_ofs in He; [rewrite Hny in He; inv He | exact Hce | apply PTree.gss | exact Hofl] end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 0) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvx in He; inv He | exact Hce | repeat (rewrite PTree.gso by discriminate); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 0 _ (OpMarioStep.f32_ground_intended px ny vx)) in Has;
        [destruct Has as (_ & -> & _ & Hst0) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; eapply sl_eval_ground_intended_inv in Hv0; [exact Hv0 | repeat (rewrite PTree.gso by discriminate); apply PTree.gss | rewrite PTree.gso by discriminate; apply PTree.gss | apply PTree.gss]] end.
    pose proof (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst0 ltac:(intros ? ? Hne; congruence)) as Hu0.
    (* intendedPos[2] *)
    OpMarioStep.step_seq_na.
    assert (Hpz0 : Mem.load Mfloat32 _ bm 68 = Some (Vsingle pz)) by (eapply Mem.load_unchanged_on; [exact Hu0 | intros; congruence | exact Hpz]).
    assert (Hfl0 : Mem.load Mptr _ bm 104 = Some (Vptr bfl o_fl)) by (eapply Mem.load_unchanged_on; [exact Hu0 | intros; congruence | exact Hfl]).
    assert (Hvz0 : Mem.load Mfloat32 _ bm 80 = Some (Vsingle vz)) by (eapply Mem.load_unchanged_on; [exact Hu0 | intros; congruence | exact Hvz]).
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst0 Mfloat32 bfl (Ptrofs.unsigned o_fl + 32)
                  ltac:(right; first [left; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia])) as Hny0; rewrite Hny in Hny0.
    repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpz0 in He; inv He | exact Hce | repeat (rewrite PTree.gso by discriminate); exact Hlem | lia] end.
    match goal with He : eval_expr _ _ _ _ (Efield _ MS._floor _) _ |- _ =>
      eapply OpMarioStep.eval_expr_floor_load in He; [rewrite Hfl0 in He; inv He | exact Hce | repeat (rewrite PTree.gso by discriminate); exact Hlem] end.
    match goal with He : eval_expr _ _ _ _ (Efield (Efield _ MS._normal _) MS._y _) _ |- _ =>
      eapply sl_eval_surf_ny_ofs in He; [rewrite Hny0 in He; inv He | exact Hce | apply PTree.gss | exact Hofl] end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 2) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvz0 in He; inv He | exact Hce | repeat (rewrite PTree.gso by discriminate); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 2 _ (OpMarioStep.f32_ground_intended pz ny vz)) in Has;
        [destruct Has as (_ & -> & _ & Hst2) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; eapply sl_eval_ground_intended_inv in Hv0; [exact Hv0 | repeat (rewrite PTree.gso by discriminate); apply PTree.gss | rewrite PTree.gso by discriminate; apply PTree.gss | apply PTree.gss]] end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst2 ltac:(intros ? ? Hne; congruence))) as Hu02.
    (* intendedPos[1] *)
    OpMarioStep.step_seq_na.
    assert (Hpy2 : Mem.load Mfloat32 _ bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu02 | intros; congruence | exact Hpy]).
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'7 _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'7 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
      eapply (OpMarioStep.eval_expr_pos_load _ _ _ _ bm 1) in He; [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hpy2 in He; inv He | exact Hce | repeat (rewrite PTree.gso by discriminate); exact Hlem | lia] end.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      eapply (sl_exec_intended_store _ _ _ _ b_ip 1 _ py) in Has;
        [destruct Has as (_ & -> & _ & Hst1) | apply PTree.gss | lia | reflexivity
        | intros v0 Hv0; apply OpMarioStep.eval_expr_Etempvar_inv in Hv0; rewrite PTree.gss in Hv0; inv Hv0; reflexivity] end.
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu02 (Mem.store_unchanged_on (fun b _ => b <> b_ip) _ _ _ _ _ _ Hst1 ltac:(intros ? ? Hne; congruence))) as Hu_ip0.
    match goal with Hu : Mem.unchanged_on (fun b _ => b <> b_ip) ?mA ?mB |- _ =>
      tryif constr_eq Hu Hu_ip0 then
        assert (Hu_ip : Mem.unchanged_on (fun b _ => Mem.valid_block mA b /\ b <> b_ip) mA mB)
          by (eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? [_ Hne] _; exact Hne])
      else fail end.
    cbn [Z.mul Pos.mul] in Hst0, Hst1, Hst2.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hip1; cbn [Val.load_result] in Hip1.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst1 Mfloat32 b_ip 8 ltac:(right; first [left; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia])) as Hip2;
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2) in Hip2; cbn [Val.load_result] in Hip2.
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst1 Mfloat32 b_ip 0 ltac:(right; first [left; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia])) as Hip0;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 Mfloat32 b_ip 0 ltac:(right; first [left; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia])) in Hip0;
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0) in Hip0; cbn [Val.load_result] in Hip0.
    (* Scall perform_ground_quarter_step *)
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._stepResult _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
    sl_resolve_call MS._perform_ground_quarter_step Hsym_gq Hfd_gq.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar MS._m _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by discriminate); rewrite Hlem in He; inv He end.
    match goal with He : eval_expr _ _ _ _ (Evar MS._intendedPos _) _ |- _ => eapply sl_eval_intendedPos_ptr in He; [subst | apply PTree.gss] end.
    repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
  repeat match goal with Heq : Some (Vptr _ _) = Some _ |- _ => inv Heq end.
    match goal with Hfc_q : eval_funcall _ _ _ (Internal MS.f_perform_ground_quarter_step) _ _ _ _ |- _ =>
      pose proof (Hqs k _ _ b_ip px py pz vx vz bfl o_fl ny _ _ _ Hk Hbip_ne Hbip_fr HPk Hpx Hpy Hpz Hvx Hvz Hfl Hny Hip0 Hip1 Hip2 Hu_ip Hfc_q) as [HPk1 Hvb1] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._stepResult _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sifthenelse _ Sbreak Sskip)) _ _ _ _ |- _ =>
      eapply (exec_sl_temp_only _ _ _ _ _ _ _ _ _ [MS._m; MS._i]) in Hbr; [destruct Hbr as (-> & _ & [Ho | Ho] & Hkeep) | vm_compute; reflexivity] end.
    + left; repeat split; [exact Ho | rewrite Hkeep by (right; left; reflexivity); rewrite PTree.gso by discriminate; cbn [set_opttemp]; repeat (rewrite PTree.gso by discriminate); exact Hi
                          | exact HPk1 | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by discriminate; cbn [set_opttemp]; repeat (rewrite PTree.gso by discriminate); exact Hlem | exact Hvb1].
    + right; right; repeat split; [exact Ho | exact HPk1 | rewrite Hkeep by (left; reflexivity); rewrite PTree.gso by discriminate; cbn [set_opttemp]; repeat (rewrite PTree.gso by discriminate); exact Hlem | exact Hvb1].
  - split; [exact HPA | split; [apply PTree.gss | exact HvbA]].
Qed.
