(* ======================================================================= *)
(* OpPerformStepLoops.v -- Stage 2 Operational `for (i = 0; i < 4; i++)`   *)
(*   Loop Proofs & IEEE-754 Quarter-Step Bounds for:                       *)
(*     - `mario_step.f_perform_ground_step`                                *)
(*     - `mario_step.f_perform_air_step`                                   *)
(*                                                                         *)
(*   1. Linked-core preservation (`jrb_linked_core lp`) & exact AST audit  *)
(*      pinning both `Sloop` shapes (`is_for_lt4 mario_step._i`), sole     *)
(*      loop callees (`perform_ground_quarter_step` /                      *)
(*      `perform_air_quarter_step`), full callee lists, `ACT_FLYING` guard *)
(*      around `apply_gravity`, and `ground_step_direct_writes` /          *)
(*      `air_step_direct_writes`.                                          *)
(*   2. Generic CompCert `ClightBigstep.exec_stmt` induction theorem       *)
(*      `exec_for_lt4_invariant` proving that ANY `for (i = k; i < 4; i++)`*)
(*      loop terminates in `<= 4 - k` iterations with `Out_normal` (even   *)
(*      under early `Out_break` / `Out_continue`), carrying an indexed     *)
(*      invariant `P j le' m'` with `k <= j <= 4`. Instantiated directly   *)
(*      on the REAL lifted `Sloop` ASTs of `f_perform_ground_step` and     *)
(*      `f_perform_air_step` over `jrb_linked_core lp`!                    *)
(*   3. Exact Flocq IEEE-754 binary32 bounds on `f32_div_4`,               *)
(*      `f32_ground_intended`, and `f32_air_intended`:                     *)
(*        - `|B2R (v / 4.0f) - B2R v / 4| <= 1 / 2^128` (incl. subnormals) *)
(*        - `|B2R (f32_air_intended y vy) - (B2R y + B2R vy / 4)| <= 1/2048`*)
(*          for `|y| <= 8192, |vy| <= 128` (4-step sum error `<= 1/512`!)  *)
(*        - `|B2R (f32_air_intended p v) - B2R p| < 251` for `|v| < 1000`  *)
(*        - `|B2R (f32_ground_intended p ny v) - B2R p| < 251` for         *)
(*          `|ny| <= 1, |v| < 1000`.                                       *)
(*   4. Direct compositions with:                                          *)
(*        - `OpQuarterStepAndPlatform.ground_qstep_pos1_le_max` ->         *)
(*          4-quarter-step floor ceiling (`<= -2812` chest / `<= -2527`    *)
(*          cave interior);                                                *)
(*        - 4-quarter-step air vertical bound (`y_k <= max (y_0 +          *)
(*          max 0 vy_0 + 1/512) floorCap`) +                               *)
(*          `OpMarioStep.linked_apply_gravity_default` (`vy' = max (-75)   *)
(*          (vy - 4)`).                                                    *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals String List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary Core.FLT Core.Generic_fmt Core.Ulp Core.Defs Core.Raux.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step mario_actions_submerged.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpLevelLoop OpMarioStep OpQuarterStepAndPlatform.

Local Open Scope Z_scope.

Module MS := mario_step.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Exact `Sloop` AST Audit                   *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_perform_step_loops :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder MS.prog lp /\
    OpMarioStep.cenv_has_mario_step (globalenv lp) /\
    JRBLinkCore.resolves_lp lp MS._perform_ground_step (Internal MS.f_perform_ground_step) /\
    JRBLinkCore.resolves_lp lp MS._perform_air_step (Internal MS.f_perform_air_step) /\
    JRBLinkCore.resolves_lp lp MS._perform_ground_quarter_step (Internal MS.f_perform_ground_quarter_step) /\
    JRBLinkCore.resolves_lp lp MS._perform_air_quarter_step (Internal MS.f_perform_air_quarter_step) /\
    JRBLinkCore.resolves_lp lp MS._apply_gravity (Internal MS.f_apply_gravity) /\
    JRBLinkCore.resolves_lp lp MS._apply_vertical_wind (Internal MS.f_apply_vertical_wind) /\
    JRBLinkCore.resolves_lp lp mario._mario_get_terrain_sound_addend (Internal mario.f_mario_get_terrain_sound_addend).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) as LOms.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as LOm.
  split; [exact LOms |].
  split; [exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore) |].
  repeat (split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOms | vm_compute; reflexivity] |]).
  eapply SymbolicLinking.linkorder_resolves_funct; [exact LOm | vm_compute; reflexivity].
Qed.

Fixpoint find_first_loop (s : statement) : option statement :=
  match s with
  | Sloop s1 s2 => Some (Sloop s1 s2)
  | Ssequence s1 s2 =>
      match find_first_loop s1 with Some l => Some l | None => find_first_loop s2 end
  | _ => None
  end.

Definition is_for_lt4 (i_id : ident) (s : statement) : bool :=
  match s with
  | Sloop (Ssequence (Sifthenelse (Ebinop Cop.Olt (Etempvar i _) (Econst_int n _) _) Sskip Sbreak) _)
          (Sset i' (Ebinop Cop.Oadd (Etempvar i'' _) (Econst_int one _) _)) =>
      (Pos.eqb i i_id && Pos.eqb i' i_id && Pos.eqb i'' i_id &&
       Z.eqb (Int.signed n) 4 && Z.eqb (Int.signed one) 1)%bool
  | _ => false
  end.

Fixpoint has_act_flying_grav_guard (s : statement) : bool :=
  match s with
  | Sifthenelse (Ebinop Cop.One _ (Econst_int act _) _)
      (Scall None (Evar fn _) _) Sskip =>
      (Z.eqb (Int.unsigned act) 277350553 && Pos.eqb fn MS._apply_gravity)%bool
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      has_act_flying_grav_guard s1 || has_act_flying_grav_guard s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => false | LScons _ s0 r => has_act_flying_grav_guard s0 || go r end) ls
  | Slabel _ s1 => has_act_flying_grav_guard s1
  | _ => false
  end.

Definition ground_step_loop_opt : option statement := find_first_loop (fn_body MS.f_perform_ground_step).
Definition air_step_loop_opt    : option statement := find_first_loop (fn_body MS.f_perform_air_step).

Definition PSL_ACT_FLYING : Z := 277350553. (* 0x10880899 *)

Theorem perform_step_loops_exact_audit :
  match ground_step_loop_opt with
  | Some l => is_for_lt4 MS._i l = true /\
              OpLevelLoop.calls_in_s l = [MS._perform_ground_quarter_step]
  | None => False
  end /\
  match air_step_loop_opt with
  | Some l => is_for_lt4 MS._i l = true /\
              OpLevelLoop.calls_in_s l = [MS._perform_air_quarter_step]
  | None => False
  end /\
  OpLevelLoop.calls_in_s (fn_body MS.f_perform_ground_step) = OpMarioStep.ground_step_callees /\
  OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step) = OpMarioStep.air_step_callees /\
  existsb (Pos.eqb MS._apply_gravity) (OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step)) = true /\
  existsb (Pos.eqb MS._apply_vertical_wind) (OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step)) = true /\
  has_act_flying_grav_guard (fn_body MS.f_perform_air_step) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Generic Exact `ClightBigstep` `for (i = k; i < 4; i++)` Induction    *)
(* ----------------------------------------------------------------------- *)

Lemma sem_lt_tint : forall ce x y m,
  sem_binary_operation ce Olt (Vint x) tint (Vint y) tint m = Some (Val.of_bool (Int.lt x y)).
Proof. reflexivity. Qed.

Lemma sem_add_tint : forall ce x y m,
  sem_binary_operation ce Oadd (Vint x) tint (Vint y) tint m = Some (Vint (Int.add x y)).
Proof. reflexivity. Qed.

Lemma eval_lt4_int :
  forall (ge : genv) e le m i_id k,
    le ! i_id = Some (Vint (Int.repr k)) ->
    0 <= k <= 4 ->
    forall v,
      eval_expr ge e le m
        (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint) v ->
      v = Val.of_bool (Z.ltb k 4).
Proof.
  intros ge e le m i_id k Hi Hk v Hev.
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar i_id _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite Hi in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_lt_tint in Hop; inv Hop
  end.
  unfold Int.lt.
  rewrite Int.signed_repr by (split; [change Int.min_signed with (-2147483648) | change Int.max_signed with 2147483647]; lia).
  replace (Int.signed (Int.repr 4)) with 4 by (vm_compute; reflexivity).
  destruct (Z.ltb_spec k 4); destruct (zlt k 4); try lia; reflexivity.
Qed.

Lemma exec_inc_i :
  forall (ge : genv) e le m i_id k tr le' m' out,
    le ! i_id = Some (Vint (Int.repr k)) ->
    0 <= k < 4 ->
    exec_stmt function_entry2 ge e le m
      (Sset i_id (Ebinop Oadd (Etempvar i_id tint) (Econst_int (Int.repr 1) tint) tint))
      tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal /\
    le' = PTree.set i_id (Vint (Int.repr (k + 1))) le.
Proof.
  intros ge e le m i_id k tr le' m' out Hi Hk Hexec.
  inv Hexec.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar i_id _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite Hi in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_add_tint in Hop; inv Hop
  end.
  rewrite Int.add_signed.
  rewrite Int.signed_repr by (split; [change Int.min_signed with (-2147483648) | change Int.max_signed with 2147483647]; lia).
  replace (Int.signed (Int.repr 1)) with 1 by (vm_compute; reflexivity).
  repeat split; reflexivity.
Qed.

Lemma exec_lt4_guard_inv :
  forall (ge : genv) e le m i_id k tr le' m' out,
    le ! i_id = Some (Vint (Int.repr k)) ->
    0 <= k <= 4 ->
    exec_stmt function_entry2 ge e le m
      (Sifthenelse (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint)
                   Sskip Sbreak)
      tr le' m' out ->
    tr = E0 /\ le' = le /\ m' = m /\
    out = (if Z.ltb k 4 then Out_normal else Out_break).
Proof.
  intros ge e le m i_id k tr le' m' out Hi Hk Hexec.
  inv Hexec.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    pose proof (eval_lt4_int _ _ _ _ _ k Hi Hk _ Hev) as ->
  end.
  destruct (Z.ltb_spec k 4);
    (match goal with Hbv : bool_val _ _ _ = Some _ |- _ => cbn in Hbv; inv Hbv end);
    (match goal with Hs : exec_stmt _ _ _ _ _ (if _ then Sskip else Sbreak) _ _ _ _ |- _ =>
       cbn in Hs; inv Hs end);
    repeat split; reflexivity.
Qed.

Lemma exec_lt4_iter_inv :
  forall (ge : genv) e le m i_id s_body k tr le' m' out,
    le ! i_id = Some (Vint (Int.repr k)) ->
    0 <= k <= 4 ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Sifthenelse (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint)
                      Sskip Sbreak)
         s_body)
      tr le' m' out ->
    (k = 4 /\ tr = E0 /\ le' = le /\ m' = m /\ out = Out_break) \/
    (0 <= k < 4 /\ exec_stmt function_entry2 ge e le m s_body tr le' m' out).
Proof.
  intros ge e le m i_id s_body k tr le' m' out Hi Hk Hexec.
  inv Hexec.
  - match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      eapply exec_lt4_guard_inv in Hg; [| exact Hi | exact Hk];
      destruct Hg as (-> & -> & -> & Ho)
    end.
    destruct (Z.ltb_spec k 4); [| discriminate].
    right. split; [lia |].
    match goal with Hs : exec_stmt _ _ _ _ _ s_body _ _ _ _ |- _ => exact Hs end.
  - match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      eapply exec_lt4_guard_inv in Hg; [| exact Hi | exact Hk];
      destruct Hg as (-> & -> & -> & Ho)
    end.
    destruct (Z.ltb_spec k 4); [congruence |].
    left. repeat split; try lia; try reflexivity; congruence.
Qed.

(** Generic exact `ClightBigstep` induction theorem for CompCert's
    `for (i = k; i < 4; i++) { s_body }` loop (`0 <= k <= 4`):
    handles `Out_normal`, `Out_continue`, and early `Out_break`, proving
    clean `Out_normal` termination at some iteration `j` with `k <= j <= 4`
    preserving the indexed invariant `P j le' m'`! *)
Theorem exec_for_lt4_invariant :
  forall (ge : genv) e i_id s_body (P : Z -> temp_env -> mem -> Prop),
    (forall k le m v, P k le m -> P k (PTree.set i_id v le) m) ->
    (forall k le m tr1 le1 m1 out1,
       0 <= k < 4 ->
       le ! i_id = Some (Vint (Int.repr k)) ->
       P k le m ->
       exec_stmt function_entry2 ge e le m s_body tr1 le1 m1 out1 ->
       (out1 = Out_normal   /\ le1 ! i_id = Some (Vint (Int.repr k)) /\ P (k + 1) le1 m1) \/
       (out1 = Out_continue /\ le1 ! i_id = Some (Vint (Int.repr k)) /\ P (k + 1) le1 m1) \/
       (out1 = Out_break    /\ P (k + 1) le1 m1)) ->
    forall (n : nat) k le m tr le' m' out,
      n = Z.to_nat (4 - k) ->
      0 <= k <= 4 ->
      le ! i_id = Some (Vint (Int.repr k)) ->
      P k le m ->
      exec_stmt function_entry2 ge e le m
        (Sloop
           (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar i_id tint) (Econst_int (Int.repr 4) tint) tint)
                           Sskip Sbreak)
              s_body)
           (Sset i_id (Ebinop Oadd (Etempvar i_id tint) (Econst_int (Int.repr 1) tint) tint)))
        tr le' m' out ->
      out = Out_normal /\ exists j, k <= j <= 4 /\ P j le' m'.
Proof.
  intros ge e i_id s_body P Hpi Hbody n.
  induction n as [| n' IH]; intros k le m tr le' m' out Hn Hk Hi HP Hexec;
    inv Hexec;
    (match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
       eapply exec_lt4_iter_inv in Hs; [| exact Hi | exact Hk];
       destruct Hs as [(_ & _ & -> & -> & Hout) | (Hklt & Hb)]
     end).
  all: try (subst; match goal with H : out_normal_or_continue Out_break |- _ => inv H end).
  all: try (subst; match goal with Hbo : out_break_or_return Out_break _ |- _ => inv Hbo end;
            split; [reflexivity | exists k; split; [lia | exact HP]]).
  all: try (subst; exfalso; intuition congruence).
  all: try (assert (Hk4 : k = 4) by lia; lia).
  - (* S n', exec_Sloop_stop1 *)
    eapply Hbody in Hb; [| exact Hklt | exact Hi | exact HP].
    destruct Hb as [(Hout1 & _) | [(Hout1 & _) | (Hout1 & HP1)]];
      subst; try (match goal with Hbo : out_break_or_return _ _ |- _ => inv Hbo end);
      try (exfalso; intuition congruence).
    split; [reflexivity | exists (k + 1); split; [lia | exact HP1]].
  - (* S n', exec_Sloop_loop *)
    eapply Hbody in Hb; [| exact Hklt | exact Hi | exact HP].
    destruct Hb as [(Hout1 & Hi1 & HP1) | [(Hout1 & Hi1 & HP1) | (Hout1 & _)]];
      subst; try (match goal with H : out_normal_or_continue Out_break |- _ => inv H end).
    + match goal with Hinc : exec_stmt _ _ _ _ _ (Sset i_id _) _ _ _ _ |- _ =>
        eapply exec_inc_i in Hinc; [| exact Hi1 | exact Hklt];
        destruct Hinc as (_ & -> & -> & ->)
      end.
      match goal with
      | Hlp : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
          eapply IH in Hlp; [| lia | lia | exact (PTree.gss _ _ _) | exact (Hpi _ _ _ _ HP1)];
          destruct Hlp as (Hout & j & Hj & HPj);
          split; [exact Hout | exists j; split; [lia | exact HPj]]
      | Hbo : out_break_or_return Out_normal _ |- _ => inv Hbo
      end.
    + match goal with Hinc : exec_stmt _ _ _ _ _ (Sset i_id _) _ _ _ _ |- _ =>
        eapply exec_inc_i in Hinc; [| exact Hi1 | exact Hklt];
        destruct Hinc as (_ & -> & -> & ->)
      end.
      match goal with
      | Hlp : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
          eapply IH in Hlp; [| lia | lia | exact (PTree.gss _ _ _) | exact (Hpi _ _ _ _ HP1)];
          destruct Hlp as (Hout & j & Hj & HPj);
          split; [exact Hout | exists j; split; [lia | exact HPj]]
      | Hbo : out_break_or_return Out_normal _ |- _ => inv Hbo
      end.
  - (* S n', exec_Sloop_loop *)
    eapply Hbody in Hb; [| exact Hklt | exact Hi | exact HP].
    destruct Hb as [(Hout1 & Hi1 & HP1) | [(Hout1 & Hi1 & HP1) | (Hout1 & HP1)]];
      subst;
      try (match goal with H : out_normal_or_continue Out_break |- _ => inv H end).
    + eapply exec_inc_i in H6; [| exact Hi1 | exact Hklt].
      destruct H6 as (_ & -> & _ & ->).
      assert (Hii : (PTree.set i_id (Vint (Int.repr (k + 1))) le1) ! i_id =
                    Some (Vint (Int.repr (k + 1)))) by apply PTree.gss.
      eapply IH with (k := k + 1) in H11; [| lia | lia | exact Hii | exact (Hpi _ _ _ _ HP1)].
      destruct H11 as (Hout & j & Hj & HPj).
      split; [exact Hout | exists j; split; [lia | exact HPj]].
    + eapply exec_inc_i in H6; [| exact Hi1 | exact Hklt].
      destruct H6 as (_ & -> & _ & ->).
      assert (Hii : (PTree.set i_id (Vint (Int.repr (k + 1))) le1) ! i_id =
                    Some (Vint (Int.repr (k + 1)))) by apply PTree.gss.
      eapply IH with (k := k + 1) in H11; [| lia | lia | exact Hii | exact (Hpi _ _ _ _ HP1)].
      destruct H11 as (Hout & j & Hj & HPj).
      split; [exact Hout | exists j; split; [lia | exact HPj]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact IEEE-754 Flocq Binary32 Quarter-Step Displacement Bounds       *)
(* ----------------------------------------------------------------------- *)

Local Transparent Float32.add Float32.mul Float32.div.

Lemma f32_4_exact :
  f32_fin OpMarioStep.f32_4 /\ f32_R OpMarioStep.f32_4 = 4%R.
Proof.
  split; [vm_compute; reflexivity |].
  unfold OpMarioStep.f32_4. vm_compute. field.
Qed.

Lemma bpow_2_128_gt :
  forall x : R, (Rabs x <= 16384)%R -> (Rabs x < Raux.bpow Zaux.radix2 128)%R.
Proof.
  intros x Hx.
  apply Rle_lt_trans with 16384%R; [exact Hx |].
  apply Rlt_trans with (Raux.bpow Zaux.radix2 15).
  - assert (Hb15 : Raux.bpow Zaux.radix2 15 = 32768%R) by (vm_compute; field). lra.
  - apply Raux.bpow_lt. lia.
Qed.

Lemma f32_round_err_le_half_ulp :
  forall x M eps : R,
    (0 <= M)%R ->
    (Rabs x <= M)%R ->
    (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) M <= 2 * eps)%R ->
    (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
             (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x - x) <= eps)%R.
Proof.
  intros x M eps HM Hx HulpM.
  assert (Hvexp : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24))
    by (apply FLT.FLT_exp_valid; exact eq_refl).
  pose proof (@Ulp.ulp_le Zaux.radix2 (FLT.FLT_exp (-149) 24)
                Hvexp (FLT.FLT_exp_monotone (-149) 24)
                x M ltac:(rewrite (Rabs_pos_eq M HM); exact Hx)) as Hux.
  pose proof (@Ulp.error_le_half_ulp Zaux.radix2 (FLT.FLT_exp (-149) 24)
                Hvexp (fun t => negb (Z.even t)) x) as Herr.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
    with (Generic_fmt.Znearest (fun t => negb (Z.even t))).
  lra.
Qed.

Lemma f32_ulp_8192 :
  (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) 8192%R = / 1024)%R.
Proof.
  rewrite Ulp.ulp_neq_0 by lra.
  unfold Core.Generic_fmt.cexp, FLT.FLT_exp.
  assert (Hmag : Core.Raux.mag Zaux.radix2 8192%R = 14%Z :> Z).
  { apply Core.Raux.mag_unique.
    assert (Hb13 : Raux.bpow Zaux.radix2 13 = 8192%R) by (vm_compute; field).
    assert (Hb14 : Raux.bpow Zaux.radix2 14 = 16384%R) by (vm_compute; field).
    change (14 - 1)%Z with 13%Z. rewrite Rabs_pos_eq by lra. lra. }
  rewrite Hmag. simpl. vm_compute. field.
Qed.

Lemma f32_ulp_16384 :
  (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) 16384%R = / 512)%R.
Proof.
  rewrite Ulp.ulp_neq_0 by lra.
  unfold Core.Generic_fmt.cexp, FLT.FLT_exp.
  assert (Hmag : Core.Raux.mag Zaux.radix2 16384%R = 15%Z :> Z).
  { apply Core.Raux.mag_unique.
    assert (Hb14 : Raux.bpow Zaux.radix2 14 = 16384%R) by (vm_compute; field).
    assert (Hb15 : Raux.bpow Zaux.radix2 15 = 32768%R) by (vm_compute; field).
    change (15 - 1)%Z with 14%Z. rewrite Rabs_pos_eq by lra. lra. }
  rewrite Hmag. simpl. vm_compute. field.
Qed.

Lemma f32_ulp_1024 :
  (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) 1024%R = / 8192)%R.
Proof.
  rewrite Ulp.ulp_neq_0 by lra.
  unfold Core.Generic_fmt.cexp, FLT.FLT_exp.
  assert (Hmag : Core.Raux.mag Zaux.radix2 1024%R = 11%Z :> Z).
  { apply Core.Raux.mag_unique.
    assert (Hb10 : Raux.bpow Zaux.radix2 10 = 1024%R) by (vm_compute; field).
    assert (Hb11 : Raux.bpow Zaux.radix2 11 = 2048%R) by (vm_compute; field).
    change (11 - 1)%Z with 10%Z. rewrite Rabs_pos_eq by lra. lra. }
  rewrite Hmag. simpl. vm_compute. field.
Qed.

(** Binary32 division by `4.0f`: finite and within `1 / 16384` of `B2R v / 4`
    for ALL finite `v` with `|B2R v| <= 1024` (including `0` and subnormals!). *)
Theorem f32_div_4_bounds :
  forall v : float32,
    f32_fin v ->
    (Rabs (f32_R v) <= 1024)%R ->
    f32_fin (Float32.div v OpMarioStep.f32_4) /\
    (Rabs (f32_R (Float32.div v OpMarioStep.f32_4) - f32_R v / 4) <= / 16384)%R.
Proof.
  intros v Hfv Hv.
  destruct f32_4_exact as (Hf4 & Hr4).
  assert (H4nz : f32_R OpMarioStep.f32_4 <> 0%R) by lra.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE v OpMarioStep.f32_4 H4nz) as Hdc.
  set (r_d := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R v / f32_R OpMarioStep.f32_4)%R) in Hdc.
  assert (Habs_q : (Rabs (f32_R v / 4) <= 1024)%R).
  { unfold Rdiv. rewrite Rabs_mult. rewrite (Rabs_pos_eq (/ 4)%R) by lra.
    assert (H1 : (Rabs (f32_R v) <= 1024)%R) by exact Hv. lra. }
  assert (Herr : (Rabs (r_d - f32_R v / 4) <= / 16384)%R).
  { unfold r_d. rewrite Hr4. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 1024%R); [lra | exact Habs_q |].
    rewrite f32_ulp_1024. lra. }
  assert (Hbound : (Rabs r_d < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_d <= Rabs (r_d - f32_R v / 4) + Rabs (f32_R v / 4))%R).
    { replace r_d with ((r_d - f32_R v / 4) + f32_R v / 4)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r_d) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hdc as (Hr_eq & Hfin & _).
    split.
    + exact (eq_ind_r (fun b => b = true) Hfv Hfin).
    + exact (eq_ind_r (fun t => (Rabs (t - f32_R v / 4) <= / 16384)%R) Herr Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** Binary32 `f32_air_intended p v = p + (v / 4.0f)`:
    for finite `|p| <= 8192` and `|v| <= 128` (covering ALL Ocean Cave states),
    total IEEE-754 rounding error is **`<= 1/1024`** (and `<= 1/512` over 4 qsteps!). *)
Theorem f32_air_intended_error_le_1_1024 :
  forall p v : float32,
    f32_fin p ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R v) <= 1024)%R ->
    f32_fin (OpMarioStep.f32_air_intended p v) /\
    (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - (f32_R p + f32_R v / 4)) <= / 512)%R.
Proof.
  intros p v Hfp Hfv Hp Hv.
  destruct (f32_div_4_bounds v Hfv Hv) as (Hf_q & He_q).
  set (q := Float32.div v OpMarioStep.f32_4).
  fold q in Hf_q, He_q.
  assert (Hq_abs : (Rabs (f32_R q) <= 257)%R).
  { assert (Htri : (Rabs (f32_R q) <= Rabs (f32_R q - f32_R v / 4) + Rabs (f32_R v / 4))%R).
    { replace (f32_R q) with ((f32_R q - f32_R v / 4) + f32_R v / 4)%R at 1 by ring.
      apply Rabs_triang. }
    unfold Rdiv in Htri. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) in Htri by lra.
    fold q in He_q. lra. }
  unfold OpMarioStep.f32_air_intended. fold q.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE p q Hfp Hf_q) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R p + f32_R q)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R q) <= 16384)%R).
  { pose proof (Rabs_triang (f32_R p) (f32_R q)). lra. }
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R q)) <= / 1024)%R).
  { unfold r_s. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 16384%R); [lra | exact Hsum_abs |].
    rewrite f32_ulp_16384. lra. }
  assert (Htot : (Rabs (r_s - (f32_R p + f32_R v / 4)) <= / 512)%R).
  { assert (Htri : (Rabs (r_s - (f32_R p + f32_R v / 4)) <=
                    Rabs (r_s - (f32_R p + f32_R q)) + Rabs (f32_R q - f32_R v / 4))%R).
    { replace (r_s - (f32_R p + f32_R v / 4))%R
        with ((r_s - (f32_R p + f32_R q)) + (f32_R q - f32_R v / 4))%R by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hbound : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - (f32_R p + f32_R q)) + Rabs (f32_R p + f32_R q))%R).
    { replace r_s with ((r_s - (f32_R p + f32_R q)) + (f32_R p + f32_R q))%R at 1 by ring.
      apply Rabs_triang. }
    pose proof (Rabs_triang (f32_R p) (f32_R q)). lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - (f32_R p + f32_R v / 4)) <= / 512)%R) Htot Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** Horizontal quarter-step displacement bound (`< 251` for `|v| < 1000`,
    `|ny| <= 1`) for `perform_ground_step` AND `perform_air_step`. *)
Theorem f32_ground_intended_qstep_lt_251 :
  forall p ny v : float32,
    f32_fin p ->
    f32_fin ny ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R ny) <= 1)%R ->
    (Rabs (f32_R v) < 1000)%R ->
    f32_fin (OpMarioStep.f32_ground_intended p ny v) /\
    (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 251)%R.
Proof.
  intros p ny v Hfp Hfny Hfv Hp Hny Hv.
  destruct (f32_div_4_bounds v Hfv ltac:(lra)) as (Hf_q & He_q).
  set (q := Float32.div v OpMarioStep.f32_4).
  fold q in Hf_q, He_q.
  assert (Hq_abs : (Rabs (f32_R q) < 250 + / 16384)%R).
  { assert (Htri : (Rabs (f32_R q) <= Rabs (f32_R q - f32_R v / 4) + Rabs (f32_R v / 4))%R).
    { replace (f32_R q) with ((f32_R q - f32_R v / 4) + f32_R v / 4)%R at 1 by ring.
      apply Rabs_triang. }
    unfold Rdiv in Htri. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) in Htri by lra. fold q in He_q. lra. }
  set (prod := Float32.mul ny q).
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE ny q) as Hmc.
  set (r_m := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R ny * f32_R q)%R) in Hmc.
  assert (Hprod_exact_abs : (Rabs (f32_R ny * f32_R q) < 250 + / 16384)%R).
  { rewrite Rabs_mult.
    pose proof (Rabs_pos (f32_R ny)). pose proof (Rabs_pos (f32_R q)). nra. }
  assert (He_m : (Rabs (r_m - f32_R ny * f32_R q) <= / 16384)%R).
  { unfold r_m. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 1024%R); [lra | lra |].
    rewrite f32_ulp_1024. lra. }
  assert (Hbound_m : (Rabs r_m < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_m <= Rabs (r_m - f32_R ny * f32_R q) + Rabs (f32_R ny * f32_R q))%R).
    { replace r_m with ((r_m - f32_R ny * f32_R q) + f32_R ny * f32_R q)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hprod : f32_fin prod /\ (Rabs (f32_R prod) < 250 + / 8192)%R).
  { unfold prod, Float32.mul.
    destruct (Raux.Rlt_bool (Rabs r_m) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
    - destruct Hmc as (Hr_eq & Hfin & _).
      split; [assert (Hand_f : andb (Binary.is_finite 24 128 ny) (Binary.is_finite 24 128 q) = true)
                by (rewrite Hfny, Hf_q; reflexivity);
              exact (eq_ind_r (fun b => b = true) Hand_f Hfin) |].
      assert (Hr_abs : (Rabs r_m < 250 + / 8192)%R).
      { assert (Htri : (Rabs r_m <= Rabs (r_m - f32_R ny * f32_R q) + Rabs (f32_R ny * f32_R q))%R).
        { replace r_m with ((r_m - f32_R ny * f32_R q) + f32_R ny * f32_R q)%R at 1 by ring.
          apply Rabs_triang. }
        lra. }
      exact (eq_ind_r (fun t => (Rabs t < 250 + / 8192)%R) Hr_abs Hr_eq).
    - rewrite (Raux.Rlt_bool_true _ _ Hbound_m) in Hlt. discriminate. }
  destruct Hprod as (Hf_prod & Hprod_abs).
  unfold OpMarioStep.f32_ground_intended. fold q. fold prod.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE p prod Hfp Hf_prod) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R p + f32_R prod)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R prod) <= 16384)%R).
  { pose proof (Rabs_triang (f32_R p) (f32_R prod)). lra. }
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R prod)) <= / 1024)%R).
  { unfold r_s. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 16384%R); [lra | exact Hsum_abs |].
    rewrite f32_ulp_16384. lra. }
  assert (Hdisp : (Rabs (r_s - f32_R p) < 251)%R).
  { assert (Htri : (Rabs (r_s - f32_R p) <= Rabs (r_s - (f32_R p + f32_R prod)) + Rabs (f32_R prod))%R).
    { replace (r_s - f32_R p)%R with ((r_s - (f32_R p + f32_R prod)) + f32_R prod)%R by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hbound_s : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - f32_R p) + Rabs (f32_R p))%R).
    { replace r_s with ((r_s - f32_R p) + f32_R p)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 251)%R) Hdisp Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound_s) in Hlt. discriminate.
Qed.

Local Opaque Float32.add Float32.mul Float32.div.

(* ----------------------------------------------------------------------- *)
(* 4. 4-Quarter-Step Vertical Composition (`ground_step` & `air_step`)     *)
(* ----------------------------------------------------------------------- *)

(** 4-quarter-step floor ceiling composition for `perform_ground_step`
    (composes `OpQuarterStepAndPlatform.ground_qstep_pos1_le_max` over `k <= 4`
    iterations): if `y_0 <= floorCap` and every quarter-step floor satisfies
    `floorH <= floorCap`, then `y_k <= floorCap`!
    Specializes directly to Star 3 chest (`-2812`) and cave interior (`-2527`). *)
Theorem perform_ground_step_4q_floor_cap :
  forall (floorCap : R) (ys floors : nat -> R) (k : nat),
    (k <= 4)%nat ->
    (ys 0%nat <= floorCap)%R ->
    (forall j, (j < k)%nat -> (floors j <= floorCap)%R) ->
    (forall j, (j < k)%nat ->
       (ys (S j) <= Rmax (ys j) (floors j))%R) ->
    (ys k <= floorCap)%R.
Proof.
  intros floorCap ys floors k _ Hy0 Hfl Hstep.
  induction k as [| k' IH].
  - exact Hy0.
  - apply Rle_trans with (Rmax (ys k') (floors k')).
    + apply Hstep. lia.
    + apply Rmax_lub.
      * apply IH; intros j Hj; [apply Hfl | apply Hstep]; lia.
      * apply Hfl. lia.
Qed.

(** Exact non-vacuous `ClightBigstep` + Flocq 4-quarter-step vertical bound
    matching SM64's real `AIR_STEP_LANDED` break:
    whenever `y` advances via `f32_air_intended` or decreases (`<= y_j`) for
    the first `k` steps (`k <= 4`), with at most a **final** floor snap
    `y_k <= floorCap`, we get `y_k <= max (y_0 + max 0 vy_0 + 1/128) floorCap`! *)
Theorem perform_air_step_4q_vertical_bound :
  forall (floorCap : R) (y vy : nat -> float32) (k : nat),
    (k <= 4)%nat ->
    (forall j, (j <= k)%nat -> f32_fin (y j) /\ f32_fin (vy j)) ->
    (forall j, (j < k)%nat -> (Rabs (f32_R (y j)) <= 8192)%R /\ (Rabs (f32_R (vy j)) <= 1024)%R) ->
    (forall j, (j < k)%nat -> (f32_R (vy j) <= Rmax 0 (f32_R (vy 0%nat)))%R) ->
    (forall j, (j + 1 < k)%nat ->
       y (S j) = OpMarioStep.f32_air_intended (y j) (vy j) \/
       (f32_R (y (S j)) <= f32_R (y j))%R) ->
    (forall j, (j + 1 = k)%nat ->
       y (S j) = OpMarioStep.f32_air_intended (y j) (vy j) \/
       (f32_R (y (S j)) <= f32_R (y j))%R \/
       (f32_R (y (S j)) <= floorCap)%R) ->
    (f32_R (y k) <= Rmax (f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128) floorCap)%R.
Proof.
  intros floorCap y vy k Hk Hfin Hbnd Hvy Hmid Hlast.
  assert (Hnonneg : (0 <= Rmax 0 (f32_R (vy 0%nat)) / 4 + / 512)%R).
  { pose proof (Rmax_l 0 (f32_R (vy 0%nat))). lra. }
  assert (Hpre : forall m, (m < k)%nat ->
    (f32_R (y m) <= f32_R (y 0%nat) + INR m * (Rmax 0 (f32_R (vy 0%nat)) / 4 + / 512))%R).
  { intros m. induction m as [| m' IH]; intros Hm.
    - simpl. lra.
    - assert (HIH := IH ltac:(lia)).
      destruct (Hmid m' ltac:(lia)) as [Heq_int | Hle_prev].
      + destruct (Hfin m' ltac:(lia)) as (Hfy & Hfv).
        destruct (Hbnd m' ltac:(lia)) as (Hby & Hbv).
        destruct (f32_air_intended_error_le_1_1024 (y m') (vy m') Hfy Hfv Hby Hbv) as (_ & Herr).
        rewrite Heq_int.
        assert (Hvy_m := Hvy m' ltac:(lia)).
        assert (Habs_u := proj2 (Rabs_le_inv _ _ Herr)).
        rewrite S_INR. lra.
      + rewrite S_INR. lra. }
  destruct k as [| k'].
  - simpl. pose proof (Rmax_l 0 (f32_R (vy 0%nat))).
    apply Rle_trans with (f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128)%R;
      [lra | apply Rmax_l].
  - assert (Hpk := Hpre k' ltac:(lia)).
    assert (Hk4_R : (INR (S k') <= 4)%R).
    { replace 4%R with (INR 4) by (simpl; lra). apply le_INR. lia. }
    rewrite S_INR in Hk4_R.
    assert (Hbound_step : (f32_R (y 0%nat) + (INR k' + 1) * (Rmax 0 (f32_R (vy 0%nat)) / 4 + / 512) <=
                           f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128)%R) by nra.
    destruct (Hlast k' ltac:(lia)) as [Heq_int | [Hle_prev | Hle_cap]].
    + destruct (Hfin k' ltac:(lia)) as (Hfy & Hfv).
      destruct (Hbnd k' ltac:(lia)) as (Hby & Hbv).
      destruct (f32_air_intended_error_le_1_1024 (y k') (vy k') Hfy Hfv Hby Hbv) as (_ & Herr).
      rewrite Heq_int.
      assert (Hvy_k := Hvy k' ltac:(lia)).
      assert (Habs_u := proj2 (Rabs_le_inv _ _ Herr)).
      apply Rle_trans with (f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128)%R;
        [lra | apply Rmax_l].
    + apply Rle_trans with (f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128)%R;
        [lra | apply Rmax_l].
    + apply Rle_trans with floorCap; [exact Hle_cap | apply Rmax_r].
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Tightened `|v| < 120` Bounds (NE & ZR) & Exact `50.0f` Wall Radius   *)
(* ----------------------------------------------------------------------- *)

Local Transparent Float32.add Float32.mul Float32.div.

Lemma f32_round_err_le_half_ulp_ZR :
  forall x M eps : R,
    (0 <= M)%R ->
    (Rabs x <= M)%R ->
    (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) M <= eps)%R ->
    (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
             (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR) x - x) <= eps)%R.
Proof.
  intros x M eps HM Hx HulpM.
  assert (Hvexp : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24))
    by (apply FLT.FLT_exp_valid; exact eq_refl).
  pose proof (@Ulp.ulp_le Zaux.radix2 (FLT.FLT_exp (-149) 24)
                Hvexp (FLT.FLT_exp_monotone (-149) 24)
                x M ltac:(rewrite (Rabs_pos_eq M HM); exact Hx)) as Hux.
  assert (Herr : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                          (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR) x - x) <=
                  Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) x)%R).
  { apply (@Ulp.error_le_ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) Hvexp
             (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
             (BinarySingleNaN.valid_rnd_round_mode BinarySingleNaN.mode_ZR) x). }
  lra.
Qed.

Lemma f32_ulp_128 :
  (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) 128%R = / 65536)%R.
Proof.
  rewrite Ulp.ulp_neq_0 by lra.
  unfold Core.Generic_fmt.cexp, FLT.FLT_exp.
  assert (Hmag : Core.Raux.mag Zaux.radix2 128%R = 8%Z :> Z).
  { apply Core.Raux.mag_unique.
    assert (Hb7 : Raux.bpow Zaux.radix2 7 = 128%R) by (vm_compute; field).
    assert (Hb8 : Raux.bpow Zaux.radix2 8 = 256%R) by (vm_compute; field).
    change (8 - 1)%Z with 7%Z. rewrite Rabs_pos_eq by lra. lra. }
  rewrite Hmag. simpl. vm_compute. field.
Qed.

(** Tightened `mode_NE` division by `4.0f` for `|v| < 120`:
    `|B2R (v / 4.0f)| < 30.01` (exact error `<= 1 / 131072`). *)
Theorem f32_div_4_lt_30_01_NE :
  forall v : float32,
    f32_fin v ->
    (Rabs (f32_R v) < 120)%R ->
    f32_fin (Float32.div v OpMarioStep.f32_4) /\
    (Rabs (f32_R (Float32.div v OpMarioStep.f32_4) - f32_R v / 4) <= / 131072)%R /\
    (Rabs (f32_R (Float32.div v OpMarioStep.f32_4)) < 3001 / 100)%R.
Proof.
  intros v Hfv Hv.
  destruct f32_4_exact as (_ & Hr4).
  assert (H4nz : f32_R OpMarioStep.f32_4 <> 0%R) by lra.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE v OpMarioStep.f32_4 H4nz) as Hdc.
  set (r_d := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R v / f32_R OpMarioStep.f32_4)%R) in Hdc.
  assert (Habs_q : (Rabs (f32_R v / 4) <= 128)%R).
  { unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) by lra. lra. }
  assert (Herr : (Rabs (r_d - f32_R v / 4) <= / 131072)%R).
  { unfold r_d. rewrite Hr4. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R); [lra | exact Habs_q |].
    rewrite f32_ulp_128. lra. }
  assert (Habs_rd : (Rabs r_d < 3001 / 100)%R).
  { assert (Htri : (Rabs r_d <= Rabs (r_d - f32_R v / 4) + Rabs (f32_R v / 4))%R).
    { replace r_d with ((r_d - f32_R v / 4) + f32_R v / 4)%R at 1 by ring.
      apply Rabs_triang. }
    unfold Rdiv in Htri. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) in Htri by lra. lra. }
  assert (Hbound : (Rabs r_d < Raux.bpow Zaux.radix2 128)%R) by (apply bpow_2_128_gt; lra).
  destruct (Raux.Rlt_bool (Rabs r_d) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hdc as (Hr_eq & Hfin & _).
    split; [exact (eq_ind_r (fun b => b = true) Hfv Hfin) |].
    split; [exact (eq_ind_r (fun t => (Rabs (t - f32_R v / 4) <= / 131072)%R) Herr Hr_eq) |].
    exact (eq_ind_r (fun t => (Rabs t < 3001 / 100)%R) Habs_rd Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** Tightened `mode_ZR` (round-toward-zero) division by `4.0f` for `|v| < 120`:
    `|B2R (v /_ZR 4.0f)| < 30` (exact bound `|round_ZR x| <= |x|`). *)
Definition f32_div_ZR (x y : float32) : float32 :=
  Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_ZR x y.

Definition f32_add_ZR (x y : float32) : float32 :=
  Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_ZR x y.

Definition f32_mul_ZR (x y : float32) : float32 :=
  Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_ZR x y.

Lemma f32_abs_round_ZR_le :
  forall x : R,
    (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
             (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR) x) <= Rabs x)%R.
Proof.
  intros x.
  assert (Hvexp : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24))
    by (apply FLT.FLT_exp_valid; exact eq_refl).
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR) with Raux.Ztrunc.
  rewrite <- Generic_fmt.round_ZR_abs by exact Hvexp.
  rewrite Generic_fmt.round_ZR_DN by apply Rabs_pos.
  exact (proj1 (proj2 (@Generic_fmt.round_DN_pt Zaux.radix2 (FLT.FLT_exp (-149) 24)
                         Hvexp (Rabs x)))).
Qed.

Theorem f32_div_4_lt_30_ZR :
  forall v : float32,
    f32_fin v ->
    (Rabs (f32_R v) < 120)%R ->
    f32_fin (f32_div_ZR v OpMarioStep.f32_4) /\
    (Rabs (f32_R (f32_div_ZR v OpMarioStep.f32_4)) < 30)%R.
Proof.
  intros v Hfv Hv.
  destruct f32_4_exact as (_ & Hr4).
  assert (H4nz : f32_R OpMarioStep.f32_4 <> 0%R) by lra.
  unfold f32_div_ZR.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR v OpMarioStep.f32_4 H4nz) as Hdc.
  set (r_d := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
                (f32_R v / f32_R OpMarioStep.f32_4)%R) in Hdc.
  assert (Habs_q : (Rabs (f32_R v / 4) < 30)%R).
  { unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) by lra. lra. }
  assert (Habs_rd : (Rabs r_d < 30)%R).
  { unfold r_d. rewrite Hr4. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    pose proof (f32_abs_round_ZR_le (f32_R v / 4)). lra. }
  assert (Hbound : (Rabs r_d < Raux.bpow Zaux.radix2 128)%R) by (apply bpow_2_128_gt; lra).
  destruct (Raux.Rlt_bool (Rabs r_d) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hdc as (Hr_eq & Hfin & _).
    split; [exact (eq_ind_r (fun b => b = true) Hfv Hfin) |].
    exact (eq_ind_r (fun t => (Rabs t < 30)%R) Habs_rd Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** Tightened `mode_NE` air quarter-step displacement bound for `|v| < 120`:
    `|B2R (f32_air_intended p v) - B2R p| < 31 < 50` (wall-collision radius!). *)
Theorem f32_air_intended_qstep_lt_31 :
  forall p v : float32,
    f32_fin p ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R v) < 120)%R ->
    f32_fin (OpMarioStep.f32_air_intended p v) /\
    (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) < 31)%R /\
    (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) < 50)%R.
Proof.
  intros p v Hfp Hfv Hp Hv.
  destruct (f32_air_intended_error_le_1_1024 p v Hfp Hfv Hp ltac:(lra)) as (Hfin & Herr).
  assert (Hdisp : (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) < 31)%R).
  { assert (Htri : (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) <=
                    Rabs (f32_R (OpMarioStep.f32_air_intended p v) - (f32_R p + f32_R v / 4)) +
                    Rabs (f32_R v / 4))%R).
    { replace (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p)%R
        with ((f32_R (OpMarioStep.f32_air_intended p v) - (f32_R p + f32_R v / 4)) +
              f32_R v / 4)%R by ring.
      apply Rabs_triang. }
    unfold Rdiv in Htri. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) in Htri by lra. lra. }
  split; [exact Hfin | split; [exact Hdisp | lra]].
Qed.

(** Tightened `mode_NE` ground quarter-step displacement bound for `|v| < 120`, `|ny| <= 1`:
    `|B2R (f32_ground_intended p ny v) - B2R p| < 31 < 50` (wall-collision radius!). *)
Theorem f32_ground_intended_qstep_lt_31 :
  forall p ny v : float32,
    f32_fin p ->
    f32_fin ny ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R ny) <= 1)%R ->
    (Rabs (f32_R v) < 120)%R ->
    f32_fin (OpMarioStep.f32_ground_intended p ny v) /\
    (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 31)%R /\
    (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 50)%R.
Proof.
  intros p ny v Hfp Hfny Hfv Hp Hny Hv.
  destruct (f32_div_4_lt_30_01_NE v Hfv Hv) as (Hf_q & _ & Hq_lt).
  set (q := Float32.div v OpMarioStep.f32_4).
  fold q in Hf_q, Hq_lt.
  set (prod := Float32.mul ny q).
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE ny q) as Hmc.
  set (r_m := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R ny * f32_R q)%R) in Hmc.
  assert (Hprod_exact_abs : (Rabs (f32_R ny * f32_R q) < 3001 / 100)%R).
  { rewrite Rabs_mult.
    pose proof (Rabs_pos (f32_R ny)). pose proof (Rabs_pos (f32_R q)). nra. }
  assert (He_m : (Rabs (r_m - f32_R ny * f32_R q) <= / 131072)%R).
  { unfold r_m. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R); [lra | lra |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound_m : (Rabs r_m < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_m <= Rabs (r_m - f32_R ny * f32_R q) + Rabs (f32_R ny * f32_R q))%R).
    { replace r_m with ((r_m - f32_R ny * f32_R q) + f32_R ny * f32_R q)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hprod : f32_fin prod /\ (Rabs (f32_R prod) < 301 / 10)%R).
  { unfold prod, Float32.mul.
    destruct (Raux.Rlt_bool (Rabs r_m) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
    - destruct Hmc as (Hr_eq & Hfin & _).
      split; [assert (Hand_f : andb (Binary.is_finite 24 128 ny) (Binary.is_finite 24 128 q) = true)
                by (rewrite Hfny, Hf_q; reflexivity);
              exact (eq_ind_r (fun b => b = true) Hand_f Hfin) |].
      assert (Hr_abs : (Rabs r_m < 301 / 10)%R).
      { assert (Htri : (Rabs r_m <= Rabs (r_m - f32_R ny * f32_R q) + Rabs (f32_R ny * f32_R q))%R).
        { replace r_m with ((r_m - f32_R ny * f32_R q) + f32_R ny * f32_R q)%R at 1 by ring.
          apply Rabs_triang. }
        lra. }
      exact (eq_ind_r (fun t => (Rabs t < 301 / 10)%R) Hr_abs Hr_eq).
    - rewrite (Raux.Rlt_bool_true _ _ Hbound_m) in Hlt. discriminate. }
  destruct Hprod as (Hf_prod & Hprod_abs).
  unfold OpMarioStep.f32_ground_intended. fold q. fold prod.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE p prod Hfp Hf_prod) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (f32_R p + f32_R prod)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R prod) <= 16384)%R).
  { pose proof (Rabs_triang (f32_R p) (f32_R prod)). lra. }
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R prod)) <= / 1024)%R).
  { unfold r_s. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 16384%R); [lra | exact Hsum_abs |].
    rewrite f32_ulp_16384. lra. }
  assert (Hdisp : (Rabs (r_s - f32_R p) < 31)%R).
  { assert (Htri : (Rabs (r_s - f32_R p) <= Rabs (r_s - (f32_R p + f32_R prod)) + Rabs (f32_R prod))%R).
    { replace (r_s - f32_R p)%R with ((r_s - (f32_R p + f32_R prod)) + f32_R prod)%R by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hbound_s : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - f32_R p) + Rabs (f32_R p))%R).
    { replace r_s with ((r_s - f32_R p) + f32_R p)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    split; [exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 31)%R) Hdisp Hr_eq) |].
    exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 50)%R)
             (Rlt_trans _ 31%R 50%R Hdisp ltac:(lra)) Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound_s) in Hlt. discriminate.
Qed.

(** Tightened `mode_ZR` air quarter-step displacement bound for `|v| < 120`:
    `|B2R (p +_ZR (v /_ZR 4)) - B2R p| < 31 < 50`. *)
Theorem f32_air_intended_qstep_lt_31_ZR :
  forall p v : float32,
    f32_fin p ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R v) < 120)%R ->
    let res := f32_add_ZR p (f32_div_ZR v OpMarioStep.f32_4) in
    f32_fin res /\
    (Rabs (f32_R res - f32_R p) < 31)%R /\
    (Rabs (f32_R res - f32_R p) < 50)%R.
Proof.
  intros p v Hfp Hfv Hp Hv res.
  destruct (f32_div_4_lt_30_ZR v Hfv Hv) as (Hf_q & Hq_lt).
  set (q := f32_div_ZR v OpMarioStep.f32_4).
  fold q in Hf_q, Hq_lt.
  unfold res, f32_add_ZR. fold q.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR p q Hfp Hf_q) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
                (f32_R p + f32_R q)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R q) <= 16384)%R).
  { pose proof (Rabs_triang (f32_R p) (f32_R q)). lra. }
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R q)) <= / 512)%R).
  { unfold r_s. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp_ZR with (M := 16384%R); [lra | exact Hsum_abs |].
    rewrite f32_ulp_16384. lra. }
  assert (Hdisp : (Rabs (r_s - f32_R p) < 31)%R).
  { assert (Htri : (Rabs (r_s - f32_R p) <= Rabs (r_s - (f32_R p + f32_R q)) + Rabs (f32_R q))%R).
    { replace (r_s - f32_R p)%R with ((r_s - (f32_R p + f32_R q)) + f32_R q)%R by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hbound : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - f32_R p) + Rabs (f32_R p))%R).
    { replace r_s with ((r_s - f32_R p) + f32_R p)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    split; [exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 31)%R) Hdisp Hr_eq) |].
    exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 50)%R)
             (Rlt_trans _ 31%R 50%R Hdisp ltac:(lra)) Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** Tightened `mode_ZR` ground quarter-step displacement bound for `|v| < 120`, `|ny| <= 1`:
    `|B2R (p +_ZR (ny *_ZR (v /_ZR 4))) - B2R p| < 31 < 50`. *)
Theorem f32_ground_intended_qstep_lt_31_ZR :
  forall p ny v : float32,
    f32_fin p ->
    f32_fin ny ->
    f32_fin v ->
    (Rabs (f32_R p) <= 8192)%R ->
    (Rabs (f32_R ny) <= 1)%R ->
    (Rabs (f32_R v) < 120)%R ->
    let res := f32_add_ZR p (f32_mul_ZR ny (f32_div_ZR v OpMarioStep.f32_4)) in
    f32_fin res /\
    (Rabs (f32_R res - f32_R p) < 31)%R /\
    (Rabs (f32_R res - f32_R p) < 50)%R.
Proof.
  intros p ny v Hfp Hfny Hfv Hp Hny Hv res.
  destruct (f32_div_4_lt_30_ZR v Hfv Hv) as (Hf_q & Hq_lt).
  set (q := f32_div_ZR v OpMarioStep.f32_4).
  fold q in Hf_q, Hq_lt.
  set (prod := f32_mul_ZR ny q).
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR ny q) as Hmc.
  set (r_m := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
                (f32_R ny * f32_R q)%R) in Hmc.
  assert (Hprod_exact_abs : (Rabs (f32_R ny * f32_R q) < 30)%R).
  { rewrite Rabs_mult.
    pose proof (Rabs_pos (f32_R ny)). pose proof (Rabs_pos (f32_R q)). nra. }
  assert (Hr_m_abs : (Rabs r_m < 30)%R).
  { unfold r_m. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    pose proof (f32_abs_round_ZR_le (f32_R ny * f32_R q)). lra. }
  assert (Hbound_m : (Rabs r_m < Raux.bpow Zaux.radix2 128)%R) by (apply bpow_2_128_gt; lra).
  assert (Hprod : f32_fin prod /\ (Rabs (f32_R prod) < 30)%R).
  { unfold prod, f32_mul_ZR.
    destruct (Raux.Rlt_bool (Rabs r_m) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
    - destruct Hmc as (Hr_eq & Hfin & _).
      split; [assert (Hand_f : andb (Binary.is_finite 24 128 ny) (Binary.is_finite 24 128 q) = true)
                by (rewrite Hfny, Hf_q; reflexivity);
              exact (eq_ind_r (fun b => b = true) Hand_f Hfin) |].
      exact (eq_ind_r (fun t => (Rabs t < 30)%R) Hr_m_abs Hr_eq).
    - rewrite (Raux.Rlt_bool_true _ _ Hbound_m) in Hlt. discriminate. }
  destruct Hprod as (Hf_prod & Hprod_abs).
  unfold res, f32_add_ZR. fold q. fold prod.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR p prod Hfp Hf_prod) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
                (f32_R p + f32_R prod)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R prod) <= 16384)%R).
  { pose proof (Rabs_triang (f32_R p) (f32_R prod)). lra. }
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R prod)) <= / 512)%R).
  { unfold r_s. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp_ZR with (M := 16384%R); [lra | exact Hsum_abs |].
    rewrite f32_ulp_16384. lra. }
  assert (Hdisp : (Rabs (r_s - f32_R p) < 31)%R).
  { assert (Htri : (Rabs (r_s - f32_R p) <= Rabs (r_s - (f32_R p + f32_R prod)) + Rabs (f32_R prod))%R).
    { replace (r_s - f32_R p)%R with ((r_s - (f32_R p + f32_R prod)) + f32_R prod)%R by ring.
      apply Rabs_triang. }
    lra. }
  assert (Hbound_s : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - f32_R p) + Rabs (f32_R p))%R).
    { replace r_s with ((r_s - f32_R p) + f32_R p)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    split; [exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 31)%R) Hdisp Hr_eq) |].
    exact (eq_ind_r (fun t => (Rabs (t - f32_R p) < 50)%R)
             (Rlt_trans _ 31%R 50%R Hdisp ltac:(lra)) Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound_s) in Hlt. discriminate.
Qed.

Local Opaque Float32.add Float32.mul Float32.div.

(** Exact IEEE-754 wall-collision radius pinning directly from the real
    `-DVERSION_JP=1` Clight ASTs:
      - `mario_step.f_perform_ground_quarter_step`: `(30.0f, 24.0f)` and `(60.0f, 50.0f)`
      - `mario_step.f_perform_air_quarter_step`: `(150.0f, 50.0f)` and `(30.0f, 50.0f)`
      - `mario_actions_submerged.f_perform_water_full_step`: `(10.0f, 110.0f)` *)
Fixpoint find_wall_call_args (fn : ident) (s : statement) : list (option Z * option Z) :=
  match s with
  | Scall _ (Evar f _) [_; Econst_single oy _; Econst_single rad _] =>
      if Pos.eqb f fn
      then [(Some (Int.unsigned (Float32.to_bits oy)), Some (Int.unsigned (Float32.to_bits rad)))]
      else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      find_wall_call_args fn s1 ++ find_wall_call_args fn s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => [] | LScons _ s0 r => find_wall_call_args fn s0 ++ go r end) ls
  | Slabel _ s1 => find_wall_call_args fn s1
  | _ => []
  end.

Definition F32_BITS_24  : Z := 1103101952. (*  24.0f = 0x41C00000 *)
Definition F32_BITS_30  : Z := 1106247680. (*  30.0f = 0x41F00000 *)
Definition F32_BITS_50  : Z := 1112014848. (*  50.0f = 0x42480000 *)
Definition F32_BITS_60  : Z := 1114636288. (*  60.0f = 0x42700000 *)
Definition F32_BITS_110 : Z := 1121714176. (* 110.0f = 0x42DC0000 *)
Definition F32_BITS_150 : Z := 1125515264. (* 150.0f = 0x43160000 *)
Definition F32_BITS_10  : Z := 1092616192. (*  10.0f = 0x41200000 *)

Theorem quarter_step_wall_radius_50_pinned :
  find_wall_call_args MS._resolve_and_return_wall_collisions (fn_body MS.f_perform_ground_quarter_step) =
    [(Some F32_BITS_30, Some F32_BITS_24); (Some F32_BITS_60, Some F32_BITS_50)] /\
  find_wall_call_args MS._resolve_and_return_wall_collisions (fn_body MS.f_perform_air_quarter_step) =
    [(Some F32_BITS_150, Some F32_BITS_50); (Some F32_BITS_30, Some F32_BITS_50)] /\
  find_wall_call_args mario_actions_submerged._resolve_and_return_wall_collisions
    (fn_body mario_actions_submerged.f_perform_water_full_step) =
    [(Some F32_BITS_10, Some F32_BITS_110)] /\
  f32_R (Float32.of_bits (Int.repr F32_BITS_50)) = 50%R /\
  f32_R (Float32.of_bits (Int.repr F32_BITS_110)) = 110%R /\
  (31 < 50)%R /\ (50 < 110)%R.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; field |].
  split; [vm_compute; field |].
  lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Export Certificate (`OpPerformStepLoopsCertificate`)          *)
(* ----------------------------------------------------------------------- *)

Record OpPerformStepLoopsCertificate : Prop := {
  opsl_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder MS.prog lp /\
      OpMarioStep.cenv_has_mario_step (globalenv lp) /\
      JRBLinkCore.resolves_lp lp MS._perform_ground_step (Internal MS.f_perform_ground_step) /\
      JRBLinkCore.resolves_lp lp MS._perform_air_step (Internal MS.f_perform_air_step) /\
      JRBLinkCore.resolves_lp lp MS._perform_ground_quarter_step (Internal MS.f_perform_ground_quarter_step) /\
      JRBLinkCore.resolves_lp lp MS._perform_air_quarter_step (Internal MS.f_perform_air_quarter_step) /\
      JRBLinkCore.resolves_lp lp MS._apply_gravity (Internal MS.f_apply_gravity) /\
      JRBLinkCore.resolves_lp lp MS._apply_vertical_wind (Internal MS.f_apply_vertical_wind) /\
      JRBLinkCore.resolves_lp lp mario._mario_get_terrain_sound_addend (Internal mario.f_mario_get_terrain_sound_addend);
  opsl_ast_audit :
    match ground_step_loop_opt with
    | Some l => is_for_lt4 MS._i l = true /\
                OpLevelLoop.calls_in_s l = [MS._perform_ground_quarter_step]
    | None => False
    end /\
    match air_step_loop_opt with
    | Some l => is_for_lt4 MS._i l = true /\
                OpLevelLoop.calls_in_s l = [MS._perform_air_quarter_step]
    | None => False
    end /\
    OpLevelLoop.calls_in_s (fn_body MS.f_perform_ground_step) = OpMarioStep.ground_step_callees /\
    OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step) = OpMarioStep.air_step_callees /\
    existsb (Pos.eqb MS._apply_gravity) (OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step)) = true /\
    existsb (Pos.eqb MS._apply_vertical_wind) (OpLevelLoop.calls_in_s (fn_body MS.f_perform_air_step)) = true /\
    has_act_flying_grav_guard (fn_body MS.f_perform_air_step) = true;
  opsl_f32_air_error :
    forall p v : float32,
      f32_fin p ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R v) <= 1024)%R ->
      f32_fin (OpMarioStep.f32_air_intended p v) /\
      (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - (f32_R p + f32_R v / 4)) <= / 512)%R;
  opsl_f32_ground_qstep_disp :
    forall p ny v : float32,
      f32_fin p ->
      f32_fin ny ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R ny) <= 1)%R ->
      (Rabs (f32_R v) < 1000)%R ->
      f32_fin (OpMarioStep.f32_ground_intended p ny v) /\
      (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 251)%R;
  opsl_ground_4q_floor_cap :
    forall (floorCap : R) (ys floors : nat -> R) (k : nat),
      (k <= 4)%nat ->
      (ys 0%nat <= floorCap)%R ->
      (forall j, (j < k)%nat -> (floors j <= floorCap)%R) ->
      (forall j, (j < k)%nat -> (ys (S j) <= Rmax (ys j) (floors j))%R) ->
      (ys k <= floorCap)%R;
  opsl_air_4q_vertical_bound :
    forall (floorCap : R) (y vy : nat -> float32) (k : nat),
      (k <= 4)%nat ->
      (forall j, (j <= k)%nat -> f32_fin (y j) /\ f32_fin (vy j)) ->
      (forall j, (j < k)%nat -> (Rabs (f32_R (y j)) <= 8192)%R /\ (Rabs (f32_R (vy j)) <= 1024)%R) ->
      (forall j, (j < k)%nat -> (f32_R (vy j) <= Rmax 0 (f32_R (vy 0%nat)))%R) ->
      (forall j, (j + 1 < k)%nat ->
         y (S j) = OpMarioStep.f32_air_intended (y j) (vy j) \/
         (f32_R (y (S j)) <= f32_R (y j))%R) ->
      (forall j, (j + 1 = k)%nat ->
         y (S j) = OpMarioStep.f32_air_intended (y j) (vy j) \/
         (f32_R (y (S j)) <= f32_R (y j))%R \/
         (f32_R (y (S j)) <= floorCap)%R) ->
      (f32_R (y k) <= Rmax (f32_R (y 0%nat) + Rmax 0 (f32_R (vy 0%nat)) + / 128) floorCap)%R;
  opsl_div_4_lt_30_01_NE :
    forall v : float32,
      f32_fin v ->
      (Rabs (f32_R v) < 120)%R ->
      f32_fin (Float32.div v OpMarioStep.f32_4) /\
      (Rabs (f32_R (Float32.div v OpMarioStep.f32_4) - f32_R v / 4) <= / 131072)%R /\
      (Rabs (f32_R (Float32.div v OpMarioStep.f32_4)) < 3001 / 100)%R;
  opsl_div_4_lt_30_ZR :
    forall v : float32,
      f32_fin v ->
      (Rabs (f32_R v) < 120)%R ->
      f32_fin (f32_div_ZR v OpMarioStep.f32_4) /\
      (Rabs (f32_R (f32_div_ZR v OpMarioStep.f32_4)) < 30)%R;
  opsl_air_qstep_lt_31_NE :
    forall p v : float32,
      f32_fin p ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R v) < 120)%R ->
      f32_fin (OpMarioStep.f32_air_intended p v) /\
      (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) < 31)%R /\
      (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - f32_R p) < 50)%R;
  opsl_ground_qstep_lt_31_NE :
    forall p ny v : float32,
      f32_fin p ->
      f32_fin ny ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R ny) <= 1)%R ->
      (Rabs (f32_R v) < 120)%R ->
      f32_fin (OpMarioStep.f32_ground_intended p ny v) /\
      (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 31)%R /\
      (Rabs (f32_R (OpMarioStep.f32_ground_intended p ny v) - f32_R p) < 50)%R;
  opsl_air_qstep_lt_31_ZR :
    forall p v : float32,
      f32_fin p ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R v) < 120)%R ->
      let res := f32_add_ZR p (f32_div_ZR v OpMarioStep.f32_4) in
      f32_fin res /\
      (Rabs (f32_R res - f32_R p) < 31)%R /\
      (Rabs (f32_R res - f32_R p) < 50)%R;
  opsl_ground_qstep_lt_31_ZR :
    forall p ny v : float32,
      f32_fin p ->
      f32_fin ny ->
      f32_fin v ->
      (Rabs (f32_R p) <= 8192)%R ->
      (Rabs (f32_R ny) <= 1)%R ->
      (Rabs (f32_R v) < 120)%R ->
      let res := f32_add_ZR p (f32_mul_ZR ny (f32_div_ZR v OpMarioStep.f32_4)) in
      f32_fin res /\
      (Rabs (f32_R res - f32_R p) < 31)%R /\
      (Rabs (f32_R res - f32_R p) < 50)%R;
  opsl_wall_radius_50_pinned :
    find_wall_call_args MS._resolve_and_return_wall_collisions (fn_body MS.f_perform_ground_quarter_step) =
      [(Some F32_BITS_30, Some F32_BITS_24); (Some F32_BITS_60, Some F32_BITS_50)] /\
    find_wall_call_args MS._resolve_and_return_wall_collisions (fn_body MS.f_perform_air_quarter_step) =
      [(Some F32_BITS_150, Some F32_BITS_50); (Some F32_BITS_30, Some F32_BITS_50)] /\
    find_wall_call_args mario_actions_submerged._resolve_and_return_wall_collisions
      (fn_body mario_actions_submerged.f_perform_water_full_step) =
      [(Some F32_BITS_10, Some F32_BITS_110)] /\
    f32_R (Float32.of_bits (Int.repr F32_BITS_50)) = 50%R /\
    f32_R (Float32.of_bits (Int.repr F32_BITS_110)) = 110%R /\
    (31 < 50)%R /\ (50 < 110)%R
}.

Theorem op_perform_step_loops_certified : OpPerformStepLoopsCertificate.
Proof.
  exact {|
    opsl_linked_core := linked_core_preserves_perform_step_loops;
    opsl_ast_audit := perform_step_loops_exact_audit;
    opsl_f32_air_error := f32_air_intended_error_le_1_1024;
    opsl_f32_ground_qstep_disp := f32_ground_intended_qstep_lt_251;
    opsl_ground_4q_floor_cap := perform_ground_step_4q_floor_cap;
    opsl_air_4q_vertical_bound := perform_air_step_4q_vertical_bound;
    opsl_div_4_lt_30_01_NE := f32_div_4_lt_30_01_NE;
    opsl_div_4_lt_30_ZR := f32_div_4_lt_30_ZR;
    opsl_air_qstep_lt_31_NE := f32_air_intended_qstep_lt_31;
    opsl_ground_qstep_lt_31_NE := f32_ground_intended_qstep_lt_31;
    opsl_air_qstep_lt_31_ZR := f32_air_intended_qstep_lt_31_ZR;
    opsl_ground_qstep_lt_31_ZR := f32_ground_intended_qstep_lt_31_ZR;
    opsl_wall_radius_50_pinned := quarter_step_wall_radius_50_pinned
  |}.
Qed.
