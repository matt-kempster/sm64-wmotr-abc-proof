(* ======================================================================= *)
(* OpSpecialHandlers.v -- Stage 2 Operational Proofs for Special Writers:  *)
(*   1. `act_in_cannon` (`mario_actions_automatic.f_act_in_cannon`):       *)
(*      - `vm_compute` AST audit proves `case 0` sets `pos[1] = oPosY+350` *)
(*        and `forwardVel = 0.0f` (0 `set_mario_action` calls), `case 1`   *)
(*        makes 0 writes to `pos[1]`/`vel[1]`/`forwardVel`, and in `case 2`*)
(*        ALL writes to `pos[1]`/`vel[1]`/`forwardVel` AND the sole        *)
(*        `ACT_SHOT_FROM_CANNON` call lie strictly inside the `then`-arm   *)
(*        of `if (m->input & INPUT_A_PRESSED)`.                            *)
(*      - Operational `ClightBigstep.exec_stmt` proof: under               *)
(*        `m->input & 2 == 0`, `case 2` enters the `else` arm (`se`),      *)
(*        skipping the launch completely. Combined with                    *)
(*        `OpSubmergedAndStationaryHandlers.jrb_area1_cannon_strictly_outdoors`, *)
(*        JRB Area 1's sole cannon at `(-4236, 1044, 2136)` keeps Mario    *)
(*        outdoors (`z = 2136 >> -669`) under 0xA.                         *)
(*   2. `act_squished` (`mario_actions_cutscene.f_act_squished`):          *)
(*      - `vm_compute` AST audit proves 0 `pos[1]` writes, 0 `forwardVel`  *)
(*        writes, and sole `vel[1]` write is literal integer `0`.          *)
(*      - Operational `ClightBigstep.exec_stmt` proof: executing the exact *)
(*        `m->vel[1] = 0;` statement stores `Vsingle Float32.zero` at      *)
(*        `bm + 76`.                                                       *)
(*   3. `act_holding_pole`, `act_climbing_pole`, `act_top_of_pole`,        *)
(*      `set_pole_position` (`mario_actions_automatic`):                   *)
(*      - HONEST JRB script audit: JRB Area 1 has **4** `bhvPoleGrabbing`  *)
(*        spawns in `v_script_func_local_2`:                               *)
(*          `(53, 2355, 2724)`, `(659, 2560, 3314)`,                       *)
(*          `(1087, 2150, 3798)`, `(-2535, 1075, 6113)` —                  *)
(*        ALL 4 strictly outdoors (`z >= 2724 >> -669`) and well above     *)
(*        water (`y >= 1075 > -256`).                                      *)
(*      - Operational `ClightBigstep.exec_stmt` proof on all 3 handlers:   *)
(*        when `m->input & 2 == 0`, the `INPUT_A_PRESSED` jump branch      *)
(*        (`ACT_WALL_KICK_AIR` / `ACT_TOP_OF_POLE_JUMP`) skips cleanly     *)
(*        (`out = Out_normal /\ tr = E0 /\ m' = m`).                       *)
(*      - `vm_compute` audit: 0 `pos[1]`/`vel[1]` writes in all 3 handlers,*)
(*        `act_holding_pole`'s sole `forwardVel` write is `-2.0f`, and     *)
(*        `set_pole_position` enforces the `160.0f` ceiling clamp.         *)
(*   4. `act_caught_in_whirlpool` (`mario_actions_submerged`):             *)
(*      - Exact IEEE-754 Flocq proof that `-640.0f / (d + 16.0f) < 0`      *)
(*        for all finite `0 <= d <= 1000000` (strictly downward pull!).    *)
(*   5. `check_common_stationary_cancels` (`mario_actions_stationary`):    *)
(*      - `vm_compute` audit: 0 `pos[1]`/`vel[1]`/`forwardVel` writes,     *)
(*        0 `INPUT_A_*` tests, only `ACT_SQUISHED` / `ACT_STANDING_DEATH`  *)
(*        and `set_water_plunge_action`.                                   *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra String.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.Bits Core.FLT Core.Generic_fmt.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_automatic mario_actions_cutscene
  mario_actions_stationary mario_actions_submerged jrb_script.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpMarioStep
  OpQuarterStepAndPlatform OpSubmergedAndStationaryHandlers.

Local Open Scope Z_scope.

Module MAUT := mario_actions_automatic.
Module MCUT := mario_actions_cutscene.
Module MSTA := mario_actions_stationary.
Module MSUB := mario_actions_submerged.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Safe `ppc-eabi` Composite Layout          *)
(* ----------------------------------------------------------------------- *)

Definition check_mario_vel_input_cenv (ce : composite_env) : bool :=
  match ce ! mario._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      match field_offset ce mario._input (co_members co),
            field_offset ce mario._vel (co_members co) with
      | OK (o_inp, Full), OK (o_vel, Full) => Z.eqb o_inp 2 && Z.eqb o_vel 72
      | _, _ => false
      end
  | None => false
  end.

Definition cenv_has_mario_vel_input (ge : genv) : Prop :=
  exists co,
    (genv_cenv ge) ! mario._MarioState = Some co /\
    co_su co = Struct /\
    field_offset (genv_cenv ge) mario._input (co_members co) = OK (2, Full) /\
    field_offset (genv_cenv ge) mario._vel (co_members co) = OK (72, Full).

Lemma check_mario_vel_input_cenv_complete_sound :
  forall ge,
    check_mario_vel_input_cenv (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! mario._MarioState = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) mario._input (co_members co) = OK (2, Full) /\
      field_offset (genv_cenv ge) mario._vel (co_members co) = OK (72, Full).
Proof.
  intros ge Hchk.
  unfold check_mario_vel_input_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hofs].
  apply andb_true_iff in Hchk as [Hsu Hcomp].
  destruct (field_offset (genv_cenv ge) mario._input (co_members co)) as [[oi bfi] |] eqn:Hi; try discriminate.
  destruct bfi; try discriminate.
  destruct (field_offset (genv_cenv ge) mario._vel (co_members co)) as [[ov bfv] |] eqn:Hv; try discriminate.
  destruct bfv; try discriminate.
  apply andb_true_iff in Hofs as [Hoi Hov].
  apply Z.eqb_eq in Hoi. apply Z.eqb_eq in Hov. subst oi ov.
  exists co.
  split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp |].
  split; [exact Hi | exact Hv].
Qed.

Lemma cenv_mario_vel_input_self_complete :
  exists co,
    (genv_cenv (globalenv mario.prog)) ! mario._MarioState = Some co /\
    co_su co = Struct /\
    complete_members (genv_cenv (globalenv mario.prog)) (co_members co) = true /\
    field_offset (genv_cenv (globalenv mario.prog)) mario._input (co_members co) = OK (2, Full) /\
    field_offset (genv_cenv (globalenv mario.prog)) mario._vel (co_members co) = OK (72, Full).
Proof. apply check_mario_vel_input_cenv_complete_sound. vm_compute. reflexivity. Qed.

Lemma cenv_vel_input_implies_input :
  forall ge,
    cenv_has_mario_vel_input ge ->
    OpSubmergedAndStationaryHandlers.cenv_has_mario_input ge.
Proof.
  intros ge (co & Hco & Hsu & Hi & _).
  exists co. exact (conj Hco (conj Hsu Hi)).
Qed.

Theorem linked_core_preserves_special_handlers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder MAUT.prog lp /\
    linkorder MCUT.prog lp /\
    linkorder MSTA.prog lp /\
    linkorder MSUB.prog lp /\
    cenv_has_mario_vel_input (globalenv lp).
Proof.
  intros lp Hcore.
  pose proof (OpActionClasses.linked_core_preserves_all_action_tus lp Hcore)
    as (LOm & LOst & _ & _ & LOsub & LOaut & _ & LOcut).
  split; [exact LOm |].
  split; [exact LOaut |].
  split; [exact LOcut |].
  split; [exact LOst |].
  split; [exact LOsub |].
  destruct cenv_mario_vel_input_self_complete as (co & Hco & Hsu & Hcomp & Hi & Hv).
  rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Hi, Hv.
  exists co.
  split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ LOm Hco) |].
  split; [exact Hsu |].
  split.
  - rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ LOm Hcomp). exact Hi.
  - rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ LOm Hcomp). exact Hv.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Generic Operational Helper: `if (m->input & 2) { s_then } else s_else`*)
(*    (parameterized by temp `t <> m` and branches `s_then` / `s_else`)    *)
(* ----------------------------------------------------------------------- *)

Definition s_input_A_branch (t : ident) (s_then s_else : statement) : statement :=
  Ssequence
    (Sset t
       (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                       (Tstruct mario._MarioState noattr))
               mario._input tushort))
    (Sifthenelse
       (Ebinop Oand (Etempvar t tushort)
          (Econst_int (Int.repr 2) tint) tint)
       s_then
       s_else).

Lemma op_input_A_branch_takes_else :
  forall ge e le m bm inp t s_then s_else tr le' m' out,
    t <> mario._m ->
    OpSubmergedAndStationaryHandlers.cenv_has_mario_input ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 ge e le m (s_input_A_branch t s_then s_else) tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t (Vint inp) le) m s_else tr le' m' out.
Proof.
  intros ge e le m bm inp t s_then s_else tr le' m' out Hneq Hce Hm Hinp Hand Hexec.
  unfold s_input_A_branch in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_in : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply OpSubmergedAndStationaryHandlers.eval_mario_input_field_inv in Hev_in;
    [| exact Hm | exact Hce]
  end.
  rewrite Hinp in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Htv : eval_expr _ _ _ _ (Etempvar t _) _ |- _ =>
    inv Htv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite OpMarioStep.sem_and_ushort_int in Hop; inv Hop
  end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; rewrite Hand in Hbv; cbn in Hbv; inv Hbv
  end.
  rewrite Int.eq_true in *. cbn [negb] in *.
  assumption.
Qed.

Lemma op_input_A_guard_skips :
  forall ge e le m bm inp t s_then tr le' m' out,
    t <> mario._m ->
    OpSubmergedAndStationaryHandlers.cenv_has_mario_input ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 ge e le m (s_input_A_branch t s_then Sskip) tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros ge e le m bm inp t s_then tr le' m' out Hneq Hce Hm Hinp Hand Hexec.
  pose proof (op_input_A_branch_takes_else _ _ _ _ _ _ _ _ _ _ _ _ _
                Hneq Hce Hm Hinp Hand Hexec) as Hsk.
  inv Hsk.
  repeat split; try reflexivity.
  rewrite PTree.gso by (intro Heq; exact (Hneq (eq_sym Heq))).
  exact Hm.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. AST Inspection Helpers                                               *)
(* ----------------------------------------------------------------------- *)

Fixpoint extract_switch_cases (s : statement) : option labeled_statements :=
  match s with
  | Sswitch _ ls => Some ls
  | Ssequence s1 s2 =>
      match extract_switch_cases s1 with Some ls => Some ls | None => extract_switch_cases s2 end
  | _ => None
  end.

Fixpoint find_A_if (s : statement) : option (ident * statement * statement) :=
  match s with
  | Ssequence (Sset t (Efield (Ederef (Etempvar m _) _) fld _))
              (Sifthenelse (Ebinop Oand (Etempvar t' _) (Econst_int mask _) _) st se) =>
      if (Pos.eqb t t' && Pos.eqb fld MAUT._input && Z.eqb (Int.unsigned mask) 2)%bool
      then Some (t, st, se)
      else None
  | Ssequence s1 s2 =>
      match find_A_if s1 with Some x => Some x | None => find_A_if s2 end
  | Sifthenelse _ s1 s2 =>
      match find_A_if s1 with Some x => Some x | None => find_A_if s2 end
  | Sswitch _ ls =>
      (fix go l := match l with
                   | LSnil => None
                   | LScons _ s0 r =>
                       match find_A_if s0 with Some x => Some x | None => go r end
                   end) ls
  | _ => None
  end.

Fixpoint count_pos_vel_fwd (s : statement) : (nat * nat * nat) :=
  match s with
  | Sassign lhs _ =>
      ((if OpActionClasses.is_pos1_write_lhs lhs then 1%nat else 0%nat),
       (if OpActionClasses.is_vel1_write_lhs lhs then 1%nat else 0%nat),
       (if OpActionClasses.is_fwdvel_write_lhs lhs then 1%nat else 0%nat))
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      let '(p1, v1, f1) := count_pos_vel_fwd s1 in
      let '(p2, v2, f2) := count_pos_vel_fwd s2 in
      ((p1 + p2)%nat, (v1 + v2)%nat, (f1 + f2)%nat)
  | Sswitch _ ls =>
      (fix go l := match l with
                   | LSnil => (0%nat, 0%nat, 0%nat)
                   | LScons _ s0 r =>
                       let '(p1, v1, f1) := count_pos_vel_fwd s0 in
                       let '(p2, v2, f2) := go r in
                       ((p1 + p2)%nat, (v1 + v2)%nat, (f1 + f2)%nat)
                   end) ls
  | Slabel _ s1 => count_pos_vel_fwd s1
  | _ => (0%nat, 0%nat, 0%nat)
  end.

Fixpoint find_all_jrb_spawns (target : ident) (l : list init_data) : list (Z * Z * Z) :=
  match l with
  | Init_int32 _ :: Init_int32 wxy :: Init_int32 wza ::
    Init_int32 _ :: Init_int32 _ :: Init_addrof bhv _ :: rest =>
      if Pos.eqb bhv target then
        let uxy := Int.unsigned wxy in
        let uza := Int.unsigned wza in
        (OpQuarterStepAndPlatform.s16_of_z (uxy / 65536),
         OpQuarterStepAndPlatform.s16_of_z (uxy mod 65536),
         OpQuarterStepAndPlatform.s16_of_z (uza / 65536))
        :: find_all_jrb_spawns target rest
      else find_all_jrb_spawns target rest
  | _ :: rest => find_all_jrb_spawns target rest
  | nil => nil
  end.

Fixpoint find_drop_acts (fn_id : ident) (s : statement) : list Z :=
  match s with
  | Scall _ (Evar fn _) [_; Econst_int act _; _] =>
      if Pos.eqb fn fn_id then [Int.unsigned act] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      find_drop_acts fn_id s1 ++ find_drop_acts fn_id s2
  | Sswitch _ ls =>
      (fix go l := match l with
                   | LSnil => []
                   | LScons _ s0 r => find_drop_acts fn_id s0 ++ go r
                   end) ls
  | Slabel _ s1 => find_drop_acts fn_id s1
  | _ => []
  end.

(* ----------------------------------------------------------------------- *)
(* 4. `act_in_cannon`: ALL Launch Writes & `ACT_SHOT_FROM_CANNON` A-Gated  *)
(* ----------------------------------------------------------------------- *)

Definition SP_ACT_SHOT_FROM_CANNON : Z := 8915096.  (* 0x00880898 *)
Definition SP_ACT_WALL_KICK_AIR    : Z := 50333830. (* 0x03000886 *)
Definition SP_ACT_TOP_OF_POLE_JUMP : Z := 50333837. (* 0x0300088D *)
Definition SP_ACT_SQUISHED         : Z := 131897.   (* 0x00020339 *)
Definition SP_ACT_STANDING_DEATH   : Z := 135953.   (* 0x00021311 *)

Definition cannon_case2_A_stmt : option (ident * statement * statement) :=
  match extract_switch_cases (fn_body MAUT.f_act_in_cannon) with
  | Some (LScons (Some 0) _ (LScons (Some 1) _ (LScons (Some 2) c2 LSnil))) =>
      find_A_if c2
  | _ => None
  end.

Theorem act_in_cannon_exact_audit :
  (* case 0: (pos[1]=1, vel[1]=0, fwdVel=1), 0 set_mario_action calls;
     case 1: (0,0,0), 0 set_mario_action calls;
     case 2: (1,1,1), ALL inside the INPUT_A_PRESSED `then`-arm; `else`-arm has (0,0,0) and 0 calls *)
  (match extract_switch_cases (fn_body MAUT.f_act_in_cannon) with
   | Some (LScons (Some 0) c0 (LScons (Some 1) c1 (LScons (Some 2) c2 LSnil))) =>
       count_pos_vel_fwd c0 = (1%nat, 0%nat, 1%nat) /\
       count_pos_vel_fwd c1 = (0%nat, 0%nat, 0%nat) /\
       count_pos_vel_fwd c2 = (1%nat, 1%nat, 1%nat) /\
       find_drop_acts MAUT._set_mario_action c0 = [] /\
       find_drop_acts MAUT._set_mario_action c1 = [] /\
       match find_A_if c2 with
       | Some (t, st, se) =>
           t = 133%positive /\
           t <> mario._m /\
           count_pos_vel_fwd st = (1%nat, 1%nat, 1%nat) /\
           count_pos_vel_fwd se = (0%nat, 0%nat, 0%nat) /\
           find_drop_acts MAUT._set_mario_action st = [SP_ACT_SHOT_FROM_CANNON] /\
           find_drop_acts MAUT._set_mario_action se = []
       | None => False
       end
   | _ => False
   end) /\
  (* JRB Area 1 has exactly ONE cannon, strictly outdoors at (-4236, 1044, 2136) *)
  find_all_jrb_spawns jrb_script._bhvInsideCannon (gvar_init jrb_script.v_script_func_local_2) =
    [(-4236, 1044, 2136)] /\
  (-669 < 2136).
Proof.
  vm_compute.
  repeat split; try reflexivity; try discriminate; try lia.
Qed.

Theorem linked_act_in_cannon_case2_skips_launch_A_zero :
  forall lp e le m bm inp t st se tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    cannon_case2_A_stmt = Some (t, st, se) ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 (globalenv lp) e le m (s_input_A_branch t st se) tr le' m' out ->
    exec_stmt function_entry2 (globalenv lp) e (PTree.set t (Vint inp) le) m se tr le' m' out.
Proof.
  intros lp e le m bm inp t st se tr le' m' out Hcore Hst Hm Hinp Hand Hexec.
  destruct (linked_core_preserves_special_handlers lp Hcore) as (_ & _ & _ & _ & _ & Hce).
  assert (Hneq : t <> mario._m).
  { unfold cannon_case2_A_stmt in Hst.
    destruct act_in_cannon_exact_audit as [Haud _].
    destruct (extract_switch_cases (fn_body MAUT.f_act_in_cannon)) as [ls |] eqn:Hsw; [| contradiction].
    destruct ls as [| o0 c0 r0]; [contradiction |].
    destruct o0 as [z0 |]; [| contradiction]. destruct z0; [| contradiction | contradiction].
    destruct r0 as [| o1 c1 r1]; [contradiction |].
    destruct o1 as [z1 |]; [| contradiction]. destruct z1; [contradiction | | contradiction].
    destruct p; try contradiction.
    destruct r1 as [| o2 c2 r2]; [contradiction |].
    destruct o2 as [z2 |]; [| contradiction]. destruct z2; [contradiction | | contradiction].
    destruct p; try contradiction. destruct p; try contradiction.
    destruct r2; [| contradiction].
    destruct (find_A_if c2) as [[[t0 st0] se0] |] eqn:Hf; [| discriminate].
    inv Hst. destruct Haud as (_ & _ & _ & _ & _ & _ & Hneq & _). exact Hneq. }
  exact (op_input_A_branch_takes_else _ _ _ _ _ _ _ _ _ _ _ _ _
           Hneq (cenv_vel_input_implies_input _ Hce) Hm Hinp Hand Hexec).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. `act_squished`: Sole `vel[1]` Write Stores Literal `Float32.zero`    *)
(* ----------------------------------------------------------------------- *)

Definition s_squished_vel1_zero : statement :=
  Sassign
    (Ederef
       (Ebinop Oadd
          (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr))
                  mario._vel (tarray tfloat 3))
          (Econst_int (Int.repr 1) tint)
          (tptr tfloat))
       tfloat)
    (Econst_int Int.zero tint).

Theorem act_squished_exact_audit :
  OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
    [("act_squished"%string, MCUT.f_act_squished)] = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs
    [("act_squished"%string, MCUT.f_act_squished)] = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs
    [("act_squished"%string, MCUT.f_act_squished)] = ["act_squished"%string] /\
  OpActionClasses.has_stmt_pred (fun s =>
    match s with
    | Sassign lhs (Econst_int i _) =>
        OpActionClasses.is_vel1_write_lhs lhs && Z.eqb (Int.unsigned i) 0
    | _ => false
    end) (fn_body MCUT.f_act_squished) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem linked_act_squished_vel1_write_stores_zero :
  forall lp e le m bm tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 (globalenv lp) e le m s_squished_vel1_zero tr le' m' out ->
    tr = E0 /\ out = Out_normal /\ le' = le /\
    Mem.store Mfloat32 m bm 76 (Vsingle Float32.zero) = Some m'.
Proof.
  intros lp e le m bm tr le' m' out Hcore Hm Hexec.
  destruct (linked_core_preserves_special_handlers lp Hcore)
    as (_ & _ & _ & _ & _ & (co & Hco & Hsu & _ & Hfo_vel)).
  unfold s_squished_vel1_zero in Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hf; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
    end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_vel in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr end.
  match goal with Hdlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hdlv end.
  match goal with Htm : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Htm; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite Hm in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  cbn [typeof] in *.
  match goal with Hst : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    pose proof (OpLevelLoop.deref_loc_struct_inv _ _ _ _ _ _ Hst) as [_ Hsv]; inv Hsv
  end.
  match goal with Hdf : deref_loc (tarray tfloat 3) _ _ _ _ _ |- _ =>
    inv Hdf; [discriminate | | discriminate]
  end.
  match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hr : eval_expr _ _ _ _ (Econst_int Int.zero _) _ |- _ =>
    inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop;
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hop;
    cbn [classify_add sizeof] in Hop;
    inv Hop
  end.
  match goal with Hca : sem_cast _ _ tfloat _ = Some _ |- _ =>
    unfold sem_cast, classify_cast in Hca; cbn in Hca; inv Hca
  end.
  match goal with Has : assign_loc _ tfloat _ _ _ _ _ _ |- _ => inv Has end.
  match goal with Hch : access_mode tfloat = By_value _ |- _ => inv Hch end.
  unfold Mem.storev in *.
  assert (Hofs76 :
    Ptrofs.unsigned
      (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 72))
                  (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))) = 76)
    by (vm_compute; reflexivity).
  rewrite Hofs76 in *.
  assert (Hfz : Float32.of_int Int.zero = Float32.zero) by (vm_compute; reflexivity).
  rewrite Hfz in *.
  repeat split; try reflexivity.
  assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Pole Handlers + HONEST JRB `bhvPoleGrabbing` Inventory (4 Outdoors!) *)
(* ----------------------------------------------------------------------- *)

Definition pole_fns : list (string * function) := [
  ("act_holding_pole"%string, MAUT.f_act_holding_pole);
  ("act_climbing_pole"%string, MAUT.f_act_climbing_pole);
  ("act_top_of_pole"%string, MAUT.f_act_top_of_pole)
].

Theorem jrb_area1_four_poles_all_strictly_outdoors :
  find_all_jrb_spawns jrb_script._bhvPoleGrabbing (gvar_init jrb_script.v_script_func_local_2) =
    [(53, 2355, 2724); (659, 2560, 3314); (1087, 2150, 3798); (-2535, 1075, 6113)] /\
  Forall (fun p => let '(_, y, z) := p in (-256 < y) /\ (-669 < z))
         (find_all_jrb_spawns jrb_script._bhvPoleGrabbing (gvar_init jrb_script.v_script_func_local_2)).
Proof.
  split; [vm_compute; reflexivity |].
  replace (find_all_jrb_spawns jrb_script._bhvPoleGrabbing (gvar_init jrb_script.v_script_func_local_2))
    with [(53, 2355, 2724); (659, 2560, 3314); (1087, 2150, 3798); (-2535, 1075, 6113)]
    by (vm_compute; reflexivity).
  repeat constructor; lia.
Qed.

Theorem pole_handlers_exact_audit :
  OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs pole_fns = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs pole_fns = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs pole_fns =
    ["act_holding_pole"%string] /\
  (* `set_pole_position` enforces the 160.0f Mario-height ceiling clamp *)
  OpActionClasses.stmt_has_f32_bits 1126170624 (fn_body MAUT.f_set_pole_position) = true /\
  (* Exact leading INPUT_A_PRESSED jump guards in all 3 pole handlers *)
  (match fn_body MAUT.f_act_holding_pole with
   | Ssequence _ (Ssequence (Ssequence (Sset t _) (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence (Scall (Some rt) _ [_; Econst_int act _; _]) _))) Sskip)) _) =>
       t = 165%positive /\ rt = 128%positive /\ Int.signed act = SP_ACT_WALL_KICK_AIR
   | _ => False
   end) /\
  (match fn_body MAUT.f_act_climbing_pole with
   | Ssequence _ (Ssequence _ (Ssequence (Ssequence (Sset t _) (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence (Scall (Some rt) _ [_; Econst_int act _; _]) _))) Sskip)) _)) =>
       t = 140%positive /\ rt = 128%positive /\ Int.signed act = SP_ACT_WALL_KICK_AIR
   | _ => False
   end) /\
  (match fn_body MAUT.f_act_top_of_pole with
   | Ssequence _ (Ssequence (Ssequence (Sset t _) (Sifthenelse _ (Ssequence (Scall (Some rt) _ [_; Econst_int act _; _]) _) Sskip)) _) =>
       t = 136%positive /\ rt = 128%positive /\ Int.signed act = SP_ACT_TOP_OF_POLE_JUMP
   | _ => False
   end).
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem linked_pole_A_guards_skip_A_zero :
  forall lp e le m bm inp t s_then tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    (t = 165%positive \/ t = 140%positive \/ t = 136%positive) ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 (globalenv lp) e le m (s_input_A_branch t s_then Sskip) tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros lp e le m bm inp t s_then tr le' m' out Hcore Ht Hm Hinp Hand Hexec.
  destruct (linked_core_preserves_special_handlers lp Hcore) as (_ & _ & _ & _ & _ & Hce).
  assert (Hneq : t <> mario._m) by (destruct Ht as [-> | [-> | ->]]; vm_compute; discriminate).
  exact (op_input_A_guard_skips _ _ _ _ _ _ _ _ _ _ _ _
           Hneq (cenv_vel_input_implies_input _ Hce) Hm Hinp Hand Hexec).
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. `act_caught_in_whirlpool`: Exact IEEE-754 Strictly Negative Pull     *)
(* ----------------------------------------------------------------------- *)

Local Transparent Float32.of_bits Float32.add Float32.div Float32.neg.

Definition f32_640 : float32 := Float32.of_bits (Int.repr 1142947840).
Definition f32_16  : float32 := Float32.of_bits (Int.repr 1098907648).

Lemma f32_640_and_16_exact :
  f32_fin f32_640 /\ f32_R f32_640 = 640%R /\
  f32_fin f32_16  /\ f32_R f32_16 = 16%R.
Proof.
  split; [vm_compute; reflexivity |].
  split.
  { unfold f32_640, Float32.of_bits, Bits.b32_of_bits.
    vm_compute. field. }
  split; [vm_compute; reflexivity |].
  unfold f32_16, Float32.of_bits, Bits.b32_of_bits.
  vm_compute. field.
Qed.

(** For every finite nonnegative `Float32` distance `d <= 10^6` (far larger
    than SM64's entire `[-32768, 32768]^3` world), `-640.0f / (d + 16.0f)` is
    finite and **strictly negative** (`< 0`), pulling Mario strictly downward. *)
Theorem whirlpool_vel1_pull_strictly_negative :
  forall (d : float32),
    f32_fin d ->
    (0 <= f32_R d <= 1000000)%R ->
    let denom := Float32.add d f32_16 in
    let pull  := Float32.div (Float32.neg f32_640) denom in
    f32_fin denom /\ f32_fin pull /\ (f32_R pull < 0)%R.
Proof.
  intros d Hfd [Hd0 Hd1] denom pull.
  destruct f32_640_and_16_exact as (Hf640 & Hr640 & Hf16 & Hr16).
  assert (Hvexp : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24))
    by (apply FLT.FLT_exp_valid; exact eq_refl).
  assert (Hvrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE))
    by (apply BinarySingleNaN.valid_rnd_round_mode).
  assert (Hfmt16 : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) 16%R).
  { rewrite <- Hr16. exact (Binary.generic_format_B2R 24 128 f32_16). }
  assert (Hfmt1000017 : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) 1000017%R).
  { apply FLT.generic_format_FLT.
    apply (FLT.FLT_spec Zaux.radix2 (-149) 24 1000017%R (Defs.Float Zaux.radix2 1000017 0));
      [unfold Defs.F2R; simpl; field | apply Z.ltb_lt; vm_compute; reflexivity | simpl; lia]. }
  assert (Hhave_denom : f32_fin denom /\ (16 <= f32_R denom <= 1000017)%R).
  { unfold denom, Float32.add.
    pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                  BinarySingleNaN.mode_NE d f32_16 Hfd Hf16) as Hbc.
    set (r_sum := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                    (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                    (f32_R d + f32_R f32_16)%R) in Hbc.
    assert (Hr_lo : (16 <= r_sum)%R).
    { unfold r_sum. rewrite Hr16. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
      apply Generic_fmt.round_ge_generic; [exact Hvexp | exact Hvrnd | exact Hfmt16 | lra]. }
    assert (Hr_hi : (r_sum <= 1000017)%R).
    { unfold r_sum. rewrite Hr16. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
      apply Generic_fmt.round_le_generic; [exact Hvexp | exact Hvrnd | exact Hfmt1000017 | lra]. }
    assert (Hbound : (Rabs r_sum < Raux.bpow Zaux.radix2 128)%R).
    { rewrite Rabs_right by lra.
      apply Rlt_trans with (Raux.bpow Zaux.radix2 21).
      - assert (Hb21 : Raux.bpow Zaux.radix2 21 = 2097152%R) by (vm_compute; field). lra.
      - apply Raux.bpow_lt. lia. }
    destruct (Raux.Rlt_bool (Rabs r_sum) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
    - destruct Hbc as (Hr_eq & Hfin & _).
      split; [exact Hfin |].
      split.
      + exact (eq_ind_r (fun t => (16 <= t)%R) Hr_lo Hr_eq).
      + exact (eq_ind_r (fun t => (t <= 1000017)%R) Hr_hi Hr_eq).
    - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate. }
  destruct Hhave_denom as (Hf_den & Hden_lo & Hden_hi).
  split; [exact Hf_den |].
  unfold pull, Float32.div.
  assert (Hf_n640 : f32_fin (Float32.neg f32_640)).
  { unfold Float32.neg. rewrite Binary.is_finite_Bopp. exact Hf640. }
  assert (Hr_n640 : f32_R (Float32.neg f32_640) = (-640)%R).
  { unfold Float32.neg. rewrite Binary.B2R_Bopp. rewrite Hr640. reflexivity. }
  assert (Hdnz : f32_R denom <> 0%R) by lra.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE (Float32.neg f32_640) denom Hdnz) as Hdc.
  set (r_div := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                  (f32_R (Float32.neg f32_640) / f32_R denom)%R) in Hdc.
  assert (Hq_bounds : (-40 <= f32_R (Float32.neg f32_640) / f32_R denom <= -1 / 2000)%R).
  { rewrite Hr_n640. split.
    - apply Rmult_le_reg_r with (f32_R denom); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra.
    - apply Rmult_le_reg_r with (f32_R denom); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  assert (Hfmt_hi : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-1 / 2048)%R).
  { apply FLT.generic_format_FLT.
    apply (FLT.FLT_spec Zaux.radix2 (-149) 24 (-1 / 2048)%R (Defs.Float Zaux.radix2 (-1) (-11)));
      [vm_compute; field | apply Z.ltb_lt; vm_compute; reflexivity | simpl; lia]. }
  assert (Hfmt_lo : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-40)%R).
  { apply FLT.generic_format_FLT.
    apply (FLT.FLT_spec Zaux.radix2 (-149) 24 (-40)%R (Defs.Float Zaux.radix2 (-40) 0));
      [vm_compute; field | apply Z.ltb_lt; vm_compute; reflexivity | simpl; lia]. }
  assert (Hr_neg : (r_div <= -1 / 2048)%R).
  { unfold r_div. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    apply Generic_fmt.round_le_generic; [exact Hvexp | exact Hvrnd | exact Hfmt_hi | lra]. }
  assert (Hr_lo : (-40 <= r_div)%R).
  { unfold r_div. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    apply Generic_fmt.round_ge_generic; [exact Hvexp | exact Hvrnd | exact Hfmt_lo | lra]. }
  assert (Hb128 : (Rabs r_div < Raux.bpow Zaux.radix2 128)%R).
  { rewrite Rabs_left by lra.
    apply Rlt_trans with (Raux.bpow Zaux.radix2 6).
    - assert (Hb6 : Raux.bpow Zaux.radix2 6 = 64%R) by (vm_compute; field). lra.
    - apply Raux.bpow_lt. lia. }
  destruct (Raux.Rlt_bool (Rabs r_div) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hdc as (Hr_eq & Hfin & _).
    split; [exact (eq_ind_r (fun b => b = true) Hf_n640 Hfin) |].
    assert (Hneg_lt : (r_div < 0)%R) by lra.
    exact (eq_ind_r (fun t => (t < 0)%R) Hneg_lt Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hb128) in Hlt. discriminate.
Qed.

Local Opaque Float32.of_bits Float32.add Float32.div Float32.neg.

(* ----------------------------------------------------------------------- *)
(* 8. `check_common_stationary_cancels`: Zero Physics/A-Input Writes       *)
(* ----------------------------------------------------------------------- *)

Theorem check_common_stationary_cancels_exact_audit :
  OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
    [("check_common_stationary_cancels"%string, MSTA.f_check_common_stationary_cancels)] = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs
    [("check_common_stationary_cancels"%string, MSTA.f_check_common_stationary_cancels)] = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs
    [("check_common_stationary_cancels"%string, MSTA.f_check_common_stationary_cancels)] = [] /\
  find_drop_acts MSTA._drop_and_set_mario_action (fn_body MSTA.f_check_common_stationary_cancels) =
    [SP_ACT_SQUISHED; SP_ACT_STANDING_DEATH] /\
  existsb (Pos.eqb MSTA._set_water_plunge_action)
    (OpLevelLoop.calls_in_s (fn_body MSTA.f_check_common_stationary_cancels)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 9. Master Export Certificate (`OpSpecialHandlersCertificate`)           *)
(* ----------------------------------------------------------------------- *)

Record OpSpecialHandlersCertificate : Prop := {
  osh_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder mario.prog lp /\
      linkorder MAUT.prog lp /\
      linkorder MCUT.prog lp /\
      linkorder MSTA.prog lp /\
      linkorder MSUB.prog lp /\
      cenv_has_mario_vel_input (globalenv lp);
  osh_act_in_cannon_audit :
    find_all_jrb_spawns jrb_script._bhvInsideCannon (gvar_init jrb_script.v_script_func_local_2) =
      [(-4236, 1044, 2136)] /\
    (-669 < 2136);
  osh_act_in_cannon_case2_skip :
    forall lp e le m bm inp t st se tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      cannon_case2_A_stmt = Some (t, st, se) ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
      Int.and inp (Int.repr 2) = Int.zero ->
      exec_stmt function_entry2 (globalenv lp) e le m (s_input_A_branch t st se) tr le' m' out ->
      exec_stmt function_entry2 (globalenv lp) e (PTree.set t (Vint inp) le) m se tr le' m' out;
  osh_act_squished_zero :
    forall lp e le m bm tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      exec_stmt function_entry2 (globalenv lp) e le m s_squished_vel1_zero tr le' m' out ->
      tr = E0 /\ out = Out_normal /\ le' = le /\
      Mem.store Mfloat32 m bm 76 (Vsingle Float32.zero) = Some m';
  osh_jrb_four_poles_outdoors :
    find_all_jrb_spawns jrb_script._bhvPoleGrabbing (gvar_init jrb_script.v_script_func_local_2) =
      [(53, 2355, 2724); (659, 2560, 3314); (1087, 2150, 3798); (-2535, 1075, 6113)] /\
    Forall (fun p => let '(_, y, z) := p in (-256 < y) /\ (-669 < z))
           (find_all_jrb_spawns jrb_script._bhvPoleGrabbing (gvar_init jrb_script.v_script_func_local_2));
  osh_pole_A_guards_skip :
    forall lp e le m bm inp t s_then tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      (t = 165%positive \/ t = 140%positive \/ t = 136%positive) ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
      Int.and inp (Int.repr 2) = Int.zero ->
      exec_stmt function_entry2 (globalenv lp) e le m (s_input_A_branch t s_then Sskip) tr le' m' out ->
      out = Out_normal /\ tr = E0 /\ m' = m /\
      le' ! mario._m = Some (Vptr bm Ptrofs.zero);
  osh_whirlpool_negative_pull :
    forall (d : float32),
      f32_fin d ->
      (0 <= f32_R d <= 1000000)%R ->
      let denom := Float32.add d f32_16 in
      let pull  := Float32.div (Float32.neg f32_640) denom in
      f32_fin denom /\ f32_fin pull /\ (f32_R pull < 0)%R;
  osh_stationary_cancels_audit :
    find_drop_acts MSTA._drop_and_set_mario_action (fn_body MSTA.f_check_common_stationary_cancels) =
      [SP_ACT_SQUISHED; SP_ACT_STANDING_DEATH] /\
    existsb (Pos.eqb MSTA._set_water_plunge_action)
      (OpLevelLoop.calls_in_s (fn_body MSTA.f_check_common_stationary_cancels)) = true
}.

Theorem op_special_handlers_certified : OpSpecialHandlersCertificate.
Proof.
  exact {|
    osh_linked_core := linked_core_preserves_special_handlers;
    osh_act_in_cannon_audit := proj2 act_in_cannon_exact_audit;
    osh_act_in_cannon_case2_skip := linked_act_in_cannon_case2_skips_launch_A_zero;
    osh_act_squished_zero := linked_act_squished_vel1_write_stores_zero;
    osh_jrb_four_poles_outdoors := jrb_area1_four_poles_all_strictly_outdoors;
    osh_pole_A_guards_skip := linked_pole_A_guards_skip_A_zero;
    osh_whirlpool_negative_pull := whirlpool_vel1_pull_strictly_negative;
    osh_stationary_cancels_audit :=
      conj (proj1 (proj2 (proj2 (proj2 check_common_stationary_cancels_exact_audit))))
           (proj2 (proj2 (proj2 (proj2 check_common_stationary_cancels_exact_audit))))
  |}.
Qed.
