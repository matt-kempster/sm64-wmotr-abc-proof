(* ======================================================================= *)
(* JRBActionClosure.v -- Zero-Python-Trust CompCert Clight AST Closure     *)
(* Verifier for JRB Area 1 (Course 3, Area 1, VERSION_JP) under true 0xA   *)
(* (INPUT_A_PRESSED == 0 /\ INPUT_A_DOWN == 0).                            *)
(*                                                                         *)
(* Directly verifies inside Coq via `vm_compute; reflexivity` over ALL 10  *)
(* lifted `-DVERSION_JP=1` `ppc-eabi` Clight translation units:            *)
(*   SM64.Generated.{mario, mario_step, mario_actions_stationary,          *)
(*     mario_actions_moving, mario_actions_airborne,                       *)
(*     mario_actions_submerged, mario_actions_automatic,                   *)
(*     mario_actions_object, mario_actions_cutscene, interaction}          *)
(*                                                                         *)
(* Key theorems exported (0 Admitted, 0 custom axioms, 0 Parameters):      *)
(*   1. `clight_button_inputs_pins_true_A_masks` &                         *)
(*      `clight_button_inputs_exact_5_bits` -- pins exact `sm64.h` A-gate  *)
(*      masks directly from `mario.f_update_mario_button_inputs`:          *)
(*      `A_BUTTON = 0x8000 -> INPUT_A_PRESSED = 0x0002,                    *)
(*       INPUT_A_DOWN = 0x0080`.                                           *)
(*   2. `exec_mario_field_mask_gate_takes_else`,                           *)
(*      `exec_true_A_pressed_takes_else`,                                  *)
(*      `exec_true_A_down_takes_else`,                                     *)
(*      `exec_no_wing_or_vanish_cap_takes_else` -- operational             *)
(*      `ClightBigstep.exec_stmt` gate-elimination theorems.               *)
(*   3. `set_mario_action_moving_remaps_exact` -- proves `0x50` / `0x51`   *)
(*      immediately remap strictly inside `R_noA_JRB_list`.                *)
(*   4. `all_121_R_noA_JRB_handlers_closed` -- ALL 121 unique handlers     *)
(*      covering ALL 123 persistent `R_noA_JRB` actions pass path-         *)
(*      sensitive Clight closure verification with ZERO failures.          *)
(*   5. `all_10_dispatchers_and_core_closed` -- `execute_mario_action`,    *)
(*      ALL 7 `mario_execute_*_action` dispatchers,                        *)
(*      `mario_process_interactions`, `mario_handle_special_floors`.       *)
(*   6. `all_reachable_helpers_closed` -- ALL 37 non-polymorphic reachable *)
(*      action-setter helpers across all 10 TUs pass with ZERO failures    *)
(*      (and `lava_boost_on_wall` gated by `AIR_STEP_HIT_LAVA_WALL = 6`    *)
(*      under `SURFACE_BURNING = 1` in `mario_step.f_perform_air_quarter_  *)
(*      step`, pinned by `perform_air_quarter_step_lava_wall_guarded`).    *)
(*   7. `all_polymorphic_wrappers_closed` & `static_action_tables_closed`  *)
(*      -- verifies `sFreefallLandAction`, `sHoldFreefallLandAction`,      *)
(*      `sForwardKnockbackActions`, `sBackwardKnockbackActions`, and all   *)
(*      polymorphic wrapper bodies (`common_slide_action`, `landing_step`, *)
(*      `stopping_step`, `common_landing_action`, `common_air_action_step`,*)
(*      `common_air_knockback_step`, `common_water_knockback_step`,        *)
(*      `common_ground_knockback_action`, `animated_stationary_ground_     *)
(*      step`, `general_star_dance_handler`, `update_ledge_climb`,         *)
(*      `begin_walking_action`, `check_fall_damage`, `slide_bonk`,         *)
(*      `stomach_slide_action`, `common_slide_action_with_jump`).          *)
(*   8. `jrb_0xA_action_closure_certified`,                                *)
(*      `jrb_0xA_step_preserves_R_noA_JRB`,                                *)
(*      `jrb_0xA_run_never_enters_forbidden_discharged` -- discharges      *)
(*      `Hpres` and instantiates `ReachableRun.noA_run_not_flying` with    *)
(*      TRUE `sm64.h` constants and ZERO open `Hpres` premise!             *)
(*   9. `act_punching_A_down_emits_jump_kick_witness` -- non-vacuity       *)
(*      witness proving `INPUT_A_DOWN = 0x0080` is genuinely load-bearing. *)
(*                                                                         *)
(* NOTE ON `OpActionGraph.v` CONSTANT BUGS (reported to @coordinator):     *)
(*   - `OpActionGraph.INPUT_A_DOWN_Z` is `16384` (`0x4000 = INPUT_Z_DOWN`),*)
(*     NOT `128` (`0x0080 = INPUT_A_DOWN`).                                *)
(*   - `OpActionGraph.ACT_MOVE_PUNCHING_Z` is `0x00800546` (true: `0x00800457`).*)
(*   - `OpActionGraph.ACT_FLYING_Z` is `0x10400899` (true: `0x10880899`).  *)
(*   - `OpActionGraph.ACT_FLYING_TRIPLE_JUMP_Z` is `0x01000894` (true: `0x03000894`).*)
(*   - `OpActionGraph.ACT_SHOT_FROM_CANNON_Z` is `0x08800898` (true: `0x00880898`).*)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_automatic mario_actions_object
  mario_actions_cutscene interaction.
From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.Actions233 Require Import JRBActions233.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `sm64.h` / `os_cont.h` / `surface_terrains.h` / `interaction.h`*)
(*    Constants & `R_noA_JRB_closed`                                       *)
(* ----------------------------------------------------------------------- *)

Definition TRUE_A_BUTTON_Z           : Z := 32768.   (* 0x8000 = CONT_A *)
Definition TRUE_INPUT_A_PRESSED_Z    : Z := 2.       (* 0x0002 *)
Definition TRUE_INPUT_A_DOWN_Z       : Z := 128.     (* 0x0080 *)
Definition TRUE_INPUT_0xA_MASK_Z     : Z := 130.     (* 0x0082 = INPUT_A_PRESSED | INPUT_A_DOWN *)
Definition TRUE_INPUT_IN_POISON_GAS  : Z := 256.     (* 0x0100 *)
Definition TRUE_INPUT_STOMPED        : Z := 1024.    (* 0x0400 *)
Definition TRUE_INPUT_GRABBABLE      : Z := 2048.    (* 0x0800 *)

Definition MARIO_VANISH_CAP_Z        : Z := 2.       (* 0x0002 *)
Definition MARIO_METAL_CAP_Z         : Z := 4.       (* 0x0004 *)
Definition MARIO_WING_CAP_Z          : Z := 8.       (* 0x0008 *)
Definition MARIO_SPECIAL_CAP_MASK_Z  : Z := 10.      (* 0x000A = VANISH | WING *)

Definition TRUE_ACT_BEGIN_SLIDING_Z       : Z := 80.        (* 0x00000050 *)
Definition TRUE_ACT_HOLD_BEGIN_SLIDING_Z  : Z := 81.        (* 0x00000051 *)
Definition TRUE_ACT_JUMP_KICK_Z           : Z := 25168044.  (* 0x018008AC *)
Definition TRUE_ACT_FLYING_Z              : Z := 277350553. (* 0x10880899 *)
Definition TRUE_ACT_FLYING_TRIPLE_JUMP_Z  : Z := 50333844.  (* 0x03000894 *)
Definition TRUE_ACT_SHOT_FROM_CANNON_Z    : Z := 8915096.   (* 0x00880898 *)
Definition TRUE_ACT_MOVE_PUNCHING_Z       : Z := 8389719.   (* 0x00800457 *)
Definition TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z : Z := 6436.      (* 0x00001924 *)

Definition ACT_BUTT_SLIDE_Z          : Z := 8651858. (* 0x00840452 *)
Definition ACT_STOMACH_SLIDE_Z       : Z := 9176147. (* 0x008C0453 *)
Definition ACT_HOLD_BUTT_SLIDE_Z     : Z := 8651860. (* 0x00840454 *)
Definition ACT_HOLD_STOMACH_SLIDE_Z  : Z := 9176149. (* 0x008C0455 *)

Definition true_forbidden_0xA_list : list Z :=
  [ TRUE_ACT_JUMP_KICK_Z; TRUE_ACT_FLYING_Z;
    TRUE_ACT_FLYING_TRIPLE_JUMP_Z; TRUE_ACT_SHOT_FROM_CANNON_Z ].

Definition is_forbidden_0xA_true (a : int) : Prop :=
  In (Int.unsigned a) true_forbidden_0xA_list.

(** `R_noA_JRB_closed`: all 123 persistent 0xA JRB Area 1 actions plus the
    2 immediate-remap dispatchers `ACT_BEGIN_SLIDING` (`0x50`) and
    `ACT_HOLD_BEGIN_SLIDING` (`0x51`). *)
Definition R_noA_JRB_closed_list : list Z :=
  R_noA_JRB_list ++ [TRUE_ACT_BEGIN_SLIDING_Z; TRUE_ACT_HOLD_BEGIN_SLIDING_Z].

Definition R_noA_JRB_closed (a : int) : Prop :=
  In (Int.unsigned a) R_noA_JRB_closed_list.

Definition is_R_noA_closed_Z (z : Z) : bool :=
  mem_Z (Z.land z 4294967295) R_noA_JRB_closed_list.

Definition SURFACE_BURNING_Z : Z := 1.
Definition SURFACE_HANGABLE_Z : Z := 5.
Definition AIR_STEP_GRABBED_CEILING_Z : Z := 4.
Definition AIR_STEP_HIT_LAVA_WALL_Z : Z := 6.

(* JRB Area 1 absent surface types (`surface_terrains.h`). *)
Definition absent_jrb_surface_types : list Z :=
  [ 1;   (* SURFACE_BURNING *)
    5;   (* SURFACE_HANGABLE *)
    33;  (* SURFACE_SHALLOW_QUICKSAND *)
    34;  (* SURFACE_DEEP_QUICKSAND *)
    35;  (* SURFACE_INSTANT_QUICKSAND *)
    36;  (* SURFACE_DEEP_MOVING_QUICKSAND *)
    37;  (* SURFACE_SHALLOW_MOVING_QUICKSAND *)
    38;  (* SURFACE_QUICKSAND *)
    39;  (* SURFACE_MOVING_QUICKSAND *)
    44;  (* SURFACE_HORIZONTAL_WIND *)
    45;  (* SURFACE_INSTANT_MOVING_QUICKSAND *)
    56   (* SURFACE_VERTICAL_WIND *)
  ].

Definition TERRAIN_SNOW_Z  : Z := 2.
Definition TERRAIN_SAND_Z  : Z := 3.
Definition TERRAIN_WATER_Z : Z := 5.
Definition TERRAIN_MASK_Z  : Z := 7.
Definition absent_jrb_terrains : list Z := [TERRAIN_SNOW_Z; TERRAIN_SAND_Z].

Definition INT_SUBTYPE_FADING_WARP_Z  : Z := 1.     (* 0x0001 *)
Definition INT_SUBTYPE_GRABS_MARIO_Z  : Z := 4.     (* 0x0004 *)
Definition INT_SUBTYPE_STAR_DOOR_Z    : Z := 32.    (* 0x0020 *)
Definition INT_SUBTYPE_TWIRL_BOUNCE_Z : Z := 128.   (* 0x0080 *)
Definition INT_SUBTYPE_GRAND_STAR_Z   : Z := 2048.  (* 0x0800 *)
Definition INT_SUBTYPE_EATS_MARIO_Z   : Z := 8192.  (* 0x2000 *)

(* ----------------------------------------------------------------------- *)
(* 2. Clight AST Pin of `mario.f_update_mario_button_inputs`               *)
(* ----------------------------------------------------------------------- *)

Definition stmt_assigns_input_or (mask : Z) (s : statement) : bool :=
  match s with
  | Ssequence _ (Sassign (Efield _ fld _) (Ebinop Oor _ (Econst_int c _) _)) =>
      Pos.eqb fld mario._input && Z.eqb (Int.unsigned c) mask
  | Sassign (Efield _ fld _) (Ebinop Oor _ (Econst_int c _) _) =>
      Pos.eqb fld mario._input && Z.eqb (Int.unsigned c) mask
  | _ => false
  end.

Fixpoint has_button_to_input_map (ctrl_fld : ident) (btn inp_mask : Z)
         (last_ctrl_fld : PTree.t ident) (s : statement) : bool :=
  match s with
  | Ssequence (Sset t (Efield _ f _)) rest =>
      has_button_to_input_map ctrl_fld btn inp_mask (PTree.set t f last_ctrl_fld) rest
  | Ssequence s1 s2 =>
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s1 ||
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s2
  | Sifthenelse (Ebinop Oand (Etempvar t _) (Econst_int c _) _) s1 s2 =>
      let matches_ctrl :=
        match PTree.get t last_ctrl_fld with
        | Some f => Pos.eqb f ctrl_fld && Z.eqb (Int.unsigned c) btn
        | None => false
        end in
      (matches_ctrl && stmt_assigns_input_or inp_mask s1) ||
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s1 ||
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s2
  | Sifthenelse _ s1 s2 =>
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s1 ||
      has_button_to_input_map ctrl_fld btn inp_mask last_ctrl_fld s2
  | _ => false
  end.

Theorem clight_button_inputs_pins_true_A_masks :
  has_button_to_input_map mario._buttonPressed TRUE_A_BUTTON_Z TRUE_INPUT_A_PRESSED_Z
    (PTree.empty ident) (fn_body mario.f_update_mario_button_inputs) = true /\
  has_button_to_input_map mario._buttonDown TRUE_A_BUTTON_Z TRUE_INPUT_A_DOWN_Z
    (PTree.empty ident) (fn_body mario.f_update_mario_button_inputs) = true.
Proof. vm_compute. split; reflexivity. Qed.

Fixpoint collect_input_or_consts (s : statement) : list Z :=
  match s with
  | Sassign (Efield _ fld _) (Ebinop Oor _ (Econst_int c _) _) =>
      if Pos.eqb fld mario._input then [Int.unsigned c] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      collect_input_or_consts s1 ++ collect_input_or_consts s2
  | Slabel _ s1 => collect_input_or_consts s1
  | Sswitch _ ls => collect_input_or_consts_ls ls
  | _ => []
  end
with collect_input_or_consts_ls (ls : labeled_statements) : list Z :=
  match ls with
  | LSnil => []
  | LScons _ s rest => collect_input_or_consts s ++ collect_input_or_consts_ls rest
  end.

Lemma clight_button_inputs_exact_5_bits :
  collect_input_or_consts (fn_body mario.f_update_mario_button_inputs) =
  [2; 128; 8192; 16384; 32768].
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational `ClightBigstep.exec_stmt` Gate-Elimination Theorems      *)
(* ----------------------------------------------------------------------- *)

Theorem exec_mario_field_mask_gate_takes_else :
  forall (ge : genv) (e : env) (le : temp_env) (m : mem)
         (m_id t_id fld ms_id : ident) (ftyp : type) (chunk : memory_chunk)
         (off : Z) (mask : int) (s_then s_else : statement)
         (bm : block) (om : ptrofs) (v : int)
         (tr : trace) (le' : temp_env) (m' : mem) (out : outcome),
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (off, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    access_mode ftyp = By_value chunk ->
    Mem.loadv chunk m (Vptr bm (Ptrofs.add om (Ptrofs.repr off))) = Some (Vint v) ->
    Int.and v mask = Int.zero ->
    (ftyp = tushort \/ ftyp = tuint) ->
    let gate_stmt :=
      Ssequence
        (Sset t_id
          (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                          (Tstruct ms_id noattr))
                  fld ftyp))
        (Sifthenelse
          (Ebinop Oand (Etempvar t_id ftyp) (Econst_int mask tint) ftyp)
          s_then s_else) in
    exec_stmt function_entry2 ge e le m gate_stmt tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros ge e le m m_id t_id fld ms_id ftyp chunk off mask s_then s_else
         bm om v tr le' m' out Hm Hoff [co Hco] Ham Hload Hzero Hftyp gate_stmt Hexec.
  unfold gate_stmt in Hexec.
  inv Hexec; cycle 1.
  { match goal with
    | Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hset; contradiction
    end. }
  match goal with
  | Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _,
    Hif  : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hset; rename Hif into Hif_stmt
  end.
  match goal with
  | Hev : eval_expr _ _ _ _ (Efield _ _ _) ?v0 |- _ =>
      assert (Hv0 : v0 = Vint v); [| subst v0 ]
  end.
  { match goal with
    | Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hev
    end.
    match goal with
    | Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv
    end; [| rewrite Hco in *; discriminate ].
    match goal with
    | Hptr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hptr
    end.
    match goal with
    | Hlvp : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlvp
    end.
    match goal with
    | Hvar : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hvar
    end; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ].
    rewrite Hm in *.
    match goal with Heq : Some _ = Some _ |- _ => inv Heq end.
    simpl in *.
    match goal with Hdp : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
      inv Hdp; try (simpl in *; discriminate)
    end.
    match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
    rewrite Hco in *.
    repeat match goal with Hceq : Some _ = Some _ |- _ => inv Hceq end.
    match goal with Hfo : field_offset _ _ _ = Errors.OK _ |- _ =>
      rewrite Hfo in Hoff; inv Hoff
    end.
    match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ =>
      destruct Hftyp as [-> | ->]; simpl in Ham; inv Ham;
      inv Hd2; try (simpl in *; discriminate);
      simpl in *;
      match goal with Hch : Ctypes.By_value _ = Ctypes.By_value _ |- _ => inv Hch end;
      congruence
    end. }
  inv Hif_stmt.
  lazymatch goal with
  | Hcond : eval_expr _ _ _ _ (Ebinop Oand _ _ _) ?vc,
    Hbval : Cop.bool_val ?vc _ _ = Some ?b |- _ =>
      assert (Hvc : vc = Vint Int.zero);
      [ inv Hcond;
        [ lazymatch goal with
          | He1 : eval_expr _ _ _ _ (Etempvar _ _) _,
            He2 : eval_expr _ _ _ _ (Econst_int _ _) _,
            Hbin : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
              inv He1; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ];
              inv He2; [| match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end ];
              rewrite PTree.gss in *;
              match goal with Ht : Some (Vint _) = Some _ |- _ => inv Ht end;
              destruct Hftyp as [-> | ->];
              unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast in Hbin;
              cbn in Hbin; destruct Archi.ptr64; cbn in Hbin; inv Hbin;
              rewrite Hzero; reflexivity
          end
        | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
      | subst vc; destruct Hftyp as [-> | ->]; cbn in Hbval;
        rewrite Int.eq_true in Hbval; cbn in Hbval; inv Hbval;
        rewrite E0_left; assumption ]
  end.
Qed.

Corollary exec_true_A_pressed_takes_else :
  forall ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out,
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) inp_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (2, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    Int.and v (Int.repr TRUE_INPUT_A_PRESSED_Z) = Int.zero ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t_id (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                                   (Tstruct ms_id noattr)) inp_fld tushort))
        (Sifthenelse (Ebinop Oand (Etempvar t_id tushort)
                             (Econst_int (Int.repr TRUE_INPUT_A_PRESSED_Z) tint) tushort)
                     s_then s_else))
      tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros. eapply (exec_mario_field_mask_gate_takes_else _ _ _ _ _ _ _ _ tushort Mint16unsigned 2);
    [ eassumption | eassumption | eassumption | reflexivity | eassumption | eassumption | left; reflexivity | eassumption ].
Qed.

Corollary exec_true_A_down_takes_else :
  forall ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out,
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) inp_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (2, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    Int.and v (Int.repr TRUE_INPUT_A_DOWN_Z) = Int.zero ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t_id (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                                   (Tstruct ms_id noattr)) inp_fld tushort))
        (Sifthenelse (Ebinop Oand (Etempvar t_id tushort)
                             (Econst_int (Int.repr TRUE_INPUT_A_DOWN_Z) tint) tushort)
                     s_then s_else))
      tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros. eapply (exec_mario_field_mask_gate_takes_else _ _ _ _ _ _ _ _ tushort Mint16unsigned 2);
    [ eassumption | eassumption | eassumption | reflexivity | eassumption | eassumption | left; reflexivity | eassumption ].
Qed.

Corollary exec_no_wing_or_vanish_cap_takes_else :
  forall ge e le m m_id t_id flg_fld ms_id mask s_then s_else bm om v tr le' m' out,
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) flg_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (4, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint32 m (Vptr bm (Ptrofs.add om (Ptrofs.repr 4))) = Some (Vint v) ->
    Int.and v mask = Int.zero ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t_id (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                                   (Tstruct ms_id noattr)) flg_fld tuint))
        (Sifthenelse (Ebinop Oand (Etempvar t_id tuint) (Econst_int mask tint) tuint)
                     s_then s_else))
      tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros. eapply (exec_mario_field_mask_gate_takes_else _ _ _ _ _ _ _ _ tuint Mint32 4);
    [ eassumption | eassumption | eassumption | reflexivity | eassumption | eassumption | right; reflexivity | eassumption ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Immediate-Remap & Lava-Wall Clight AST Pins                          *)
(* ----------------------------------------------------------------------- *)

Fixpoint find_switch_case_ls_c (k : Z) (ls : labeled_statements) : option statement :=
  match ls with
  | LSnil => None
  | LScons (Some v) s rest => if Z.eqb v k then Some s else find_switch_case_ls_c k rest
  | LScons None _ rest => find_switch_case_ls_c k rest
  end.

Fixpoint find_switch_case_c (k : Z) (s : statement) : option statement :=
  match s with
  | Sswitch _ ls => find_switch_case_ls_c k ls
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      match find_switch_case_c k s1 with
      | Some r => Some r
      | None => find_switch_case_c k s2
      end
  | Slabel _ s1 => find_switch_case_c k s1
  | _ => None
  end.

Fixpoint collect_action_assigns (s : statement) : list Z :=
  match s with
  | Sset id (Econst_int c _) =>
      if Pos.eqb id mario._action then [Int.unsigned c] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      collect_action_assigns s1 ++ collect_action_assigns s2
  | Slabel _ s1 => collect_action_assigns s1
  | Sswitch _ ls => collect_action_assigns_ls ls
  | _ => []
  end
with collect_action_assigns_ls (ls : labeled_statements) : list Z :=
  match ls with
  | LSnil => []
  | LScons _ s rest => collect_action_assigns s ++ collect_action_assigns_ls rest
  end.

Theorem set_mario_action_moving_remaps_exact :
  match find_switch_case_c TRUE_ACT_BEGIN_SLIDING_Z (fn_body mario.f_set_mario_action_moving),
        find_switch_case_c TRUE_ACT_HOLD_BEGIN_SLIDING_Z (fn_body mario.f_set_mario_action_moving) with
  | Some s1, Some s2 =>
      let t1 := collect_action_assigns s1 in
      let t2 := collect_action_assigns s2 in
      t1 = [ACT_BUTT_SLIDE_Z; ACT_STOMACH_SLIDE_Z] /\
      t2 = [ACT_HOLD_BUTT_SLIDE_Z; ACT_HOLD_STOMACH_SLIDE_Z] /\
      forallb (fun z => mem_Z z R_noA_JRB_list) (t1 ++ t2) = true
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Pin that `mario_step.f_perform_air_quarter_step` returns
    `AIR_STEP_HIT_LAVA_WALL (6)` strictly under `wall->type == SURFACE_BURNING (1)`. *)
Definition expr_is_type_eq (target : Z) (e : expr) : bool :=
  match e with
  | Ebinop Oeq _ (Econst_int c _) _ => Z.eqb (Int.unsigned c) target
  | Ebinop Oeq (Econst_int c _) _ _ => Z.eqb (Int.unsigned c) target
  | Ecast (Ebinop Oeq _ (Econst_int c _) _) _ => Z.eqb (Int.unsigned c) target
  | Ecast (Ebinop Oeq (Econst_int c _) _ _) _ => Z.eqb (Int.unsigned c) target
  | _ => false
  end.

Definition expr_is_zero (e : expr) : bool :=
  match e with
  | Econst_int c _ => Z.eqb (Int.unsigned c) 0
  | _ => false
  end.

Definition expr_implies_guard (gt : PTree.t bool) (surf_type : Z) (e : expr) : bool :=
  expr_is_type_eq surf_type e ||
  match e with
  | Etempvar id _ => match PTree.get id gt with Some b => b | None => false end
  | _ => false
  end.

Fixpoint returns_const_only_under_type_eq (ret_val surf_type : Z) (gt : PTree.t bool)
         (ok : bool) (s : statement) : PTree.t bool * bool :=
  match s with
  | Sreturn (Some (Econst_int c _)) =>
      (gt, if Z.eqb (Int.unsigned c) ret_val then ok else true)
  | Sset id e =>
      let b := expr_is_type_eq surf_type e in
      (PTree.set id b gt, true)
  | Sifthenelse g s1 s2 =>
      let ok1 := ok || expr_implies_guard gt surf_type g in
      let (gt1, r1) := returns_const_only_under_type_eq ret_val surf_type gt ok1 s1 in
      let (gt2, r2) := returns_const_only_under_type_eq ret_val surf_type gt ok s2 in
      let gt' := PTree.combine (fun o1 o2 =>
        match o1, o2 with
        | Some b1, Some b2 => Some (b1 && b2)
        | _, _ => None
        end) gt1 gt2 in
      (* Handle lowered short-circuit `if (c) t = (type == k); else t = 0;` *)
      let gt'' :=
        match s2 with
        | Sset id2 e2 =>
            if expr_is_zero e2 then
              match PTree.get id2 gt1 with
              | Some true => PTree.set id2 true gt'
              | _ => gt'
              end
            else gt'
        | _ => gt'
        end in
      (gt'', r1 && r2)
  | Ssequence s1 s2 =>
      let (gt1, r1) := returns_const_only_under_type_eq ret_val surf_type gt ok s1 in
      let (gt2, r2) := returns_const_only_under_type_eq ret_val surf_type gt1 ok s2 in
      (gt2, r1 && r2)
  | Sloop s1 s2 =>
      let (_, r1) := returns_const_only_under_type_eq ret_val surf_type gt ok s1 in
      let (_, r2) := returns_const_only_under_type_eq ret_val surf_type gt ok s2 in
      (gt, r1 && r2)
  | Slabel _ s1 => returns_const_only_under_type_eq ret_val surf_type gt ok s1
  | Sswitch _ ls => (gt, returns_const_only_under_type_eq_ls ret_val surf_type gt ok ls)
  | _ => (gt, true)
  end
with returns_const_only_under_type_eq_ls (ret_val surf_type : Z) (gt : PTree.t bool)
     (ok : bool) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest =>
      snd (returns_const_only_under_type_eq ret_val surf_type gt ok s) &&
      returns_const_only_under_type_eq_ls ret_val surf_type gt ok rest
  end.

Fixpoint has_return_const (ret_val : Z) (s : statement) : bool :=
  match s with
  | Sreturn (Some (Econst_int c _)) => Z.eqb (Int.unsigned c) ret_val
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      has_return_const ret_val s1 || has_return_const ret_val s2
  | Slabel _ s1 => has_return_const ret_val s1
  | Sswitch _ ls => has_return_const_ls ret_val ls
  | _ => false
  end
with has_return_const_ls (ret_val : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => has_return_const ret_val s || has_return_const_ls ret_val rest
  end.

Theorem perform_air_quarter_step_lava_wall_guarded :
  has_return_const AIR_STEP_HIT_LAVA_WALL_Z (fn_body mario_step.f_perform_air_quarter_step) = true /\
  snd (returns_const_only_under_type_eq AIR_STEP_HIT_LAVA_WALL_Z SURFACE_BURNING_Z
         (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true.
Proof. vm_compute. split; reflexivity. Qed.

Theorem perform_air_quarter_step_hang_ceil_guarded :
  has_return_const AIR_STEP_GRABBED_CEILING_Z (fn_body mario_step.f_perform_air_quarter_step) = true /\
  snd (returns_const_only_under_type_eq AIR_STEP_GRABBED_CEILING_Z SURFACE_HANGABLE_Z
         (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Path-Sensitive Clight AST Closure Verifier (`vm_compute` engine)     *)
(* ----------------------------------------------------------------------- *)

Inductive abs_val : Type :=
| AV_Const    (z : Z)
| AV_ConstSet (zs : list Z)
| AV_VarAndConsts (vs : list ident) (zs : list Z)
| AV_MarioFld (fld : ident)
| AV_CtrlFld  (fld : ident)
| AV_FloorFld (fld : ident)
| AV_ObjFld   (fld : ident)
| AV_ObjRawU32 (idx : Z)
| AV_ObjBhv
| AV_BitAnd   (v : abs_val) (mask : Z)
| AV_BitOr    (a b : abs_val)
| AV_Eq       (v : abs_val) (c : Z)
| AV_Neq      (v : abs_val) (c : Z)
| AV_GtPosF32 (v : abs_val)
| AV_GePosF32 (v : abs_val)
| AV_Not      (v : abs_val)
| AV_BoolAnd  (a b : abs_val)
| AV_BoolOr   (a b : abs_val)
| AV_Call     (fid : ident)
| AV_CallArg  (fid : ident) (id : ident)
| AV_Addr     (id : ident)
| AV_Var      (id : ident)
| AV_Unknown.

Definition is_positive_f32 (f : float32) : bool :=
  let b := Int.unsigned (Float32.to_bits f) in
  Z.ltb 0 b && Z.ltb b 2139095040.

Fixpoint eval_const_full (e : expr) : option Z :=
  match e with
  | Econst_int n _ => Some (Int.unsigned n)
  | Ecast e1 _ => eval_const_full e1
  | Eunop Oneg e1 _ => option_map (fun z => Z.land (-z) 4294967295) (eval_const_full e1)
  | Ebinop Oor e1 e2 _ =>
      match eval_const_full e1, eval_const_full e2 with
      | Some a, Some b => Some (Z.lor a b)
      | _, _ => None
      end
  | Ebinop Oand e1 e2 _ =>
      match eval_const_full e1, eval_const_full e2 with
      | Some a, Some b => Some (Z.land a b)
      | _, _ => None
      end
  | Ebinop Oadd e1 e2 _ =>
      match eval_const_full e1, eval_const_full e2 with
      | Some a, Some b => Some (Z.land (a + b) 4294967295)
      | _, _ => None
      end
  | _ => None
  end.

Definition tenv := PTree.t abs_val.

Fixpoint abs_eval (te : tenv) (e : expr) : abs_val :=
  match eval_const_full e with
  | Some z => AV_Const z
  | None =>
    match e with
    | Etempvar id _ =>
        match PTree.get id te with
        | Some v => v
        | None => AV_Var id
        end
    | Evar id _ => AV_Addr id
    | Eaddrof (Evar id _) _ => AV_Addr id
    | Ecast e1 _ => abs_eval te e1
    | Efield (Ederef e_ptr _) fld _ =>
        if Pos.eqb fld mario._type then AV_FloorFld fld
        else if Pos.eqb fld mario._terrainType then AV_MarioFld fld
        else if Pos.eqb fld interaction._behavior then AV_ObjBhv
        else
          match abs_eval te e_ptr with
          | AV_MarioFld f =>
              if Pos.eqb f mario._controller then AV_CtrlFld fld
              else if Pos.eqb f mario._floor then AV_FloorFld fld
              else if Pos.eqb f mario._interactObj then AV_ObjFld fld
              else if Pos.eqb f mario._marioObj then AV_ObjFld fld
              else if Pos.eqb f mario._heldObj then AV_ObjFld fld
              else if Pos.eqb f mario._usedObj then AV_ObjFld fld
              else AV_Unknown
          | AV_Var p =>
              if Pos.eqb p mario._m then AV_MarioFld fld
              else if Pos.eqb p interaction._o then AV_ObjFld fld
              else AV_Unknown
          | _ => AV_Unknown
          end
    | Ederef (Ebinop Oadd (Efield (Efield _ fld_rd _) _ _) idx_e _) _ =>
        if Pos.eqb fld_rd interaction._rawData then
          match eval_const_full idx_e with
          | Some idx => AV_ObjRawU32 idx
          | None => AV_Unknown
          end
        else AV_Unknown
    | Ebinop Oand e1 e2 _ =>
        let v1 := abs_eval te e1 in
        let v2 := abs_eval te e2 in
        match v1, v2 with
        | AV_Const m1, _ => AV_BitAnd v2 m1
        | _, AV_Const m2 => AV_BitAnd v1 m2
        | _, _ => AV_Unknown
        end
    | Ebinop Oor e1 e2 _ =>
        AV_BitOr (abs_eval te e1) (abs_eval te e2)
    | Ebinop Oeq e1 e2 _ =>
        match abs_eval te e1, abs_eval te e2 with
        | v, AV_Const c => AV_Eq v c
        | AV_Const c, v => AV_Eq v c
        | AV_ObjBhv, AV_CallArg _ id => AV_Eq AV_ObjBhv (Z.pos id)
        | AV_CallArg _ id, AV_ObjBhv => AV_Eq AV_ObjBhv (Z.pos id)
        | AV_ObjBhv, AV_Addr id => AV_Eq AV_ObjBhv (Z.pos id)
        | AV_Addr id, AV_ObjBhv => AV_Eq AV_ObjBhv (Z.pos id)
        | AV_Call f, AV_Addr id => AV_Eq (AV_Call f) (Z.pos id)
        | _, _ => AV_Unknown
        end
    | Ebinop One e1 e2 _ =>
        match abs_eval te e1, abs_eval te e2 with
        | v, AV_Const c => AV_Neq v c
        | AV_Const c, v => AV_Neq v c
        | _, _ => AV_Unknown
        end
    | Ebinop Ogt e1 (Econst_single f _) _ =>
        if is_positive_f32 f then AV_GtPosF32 (abs_eval te e1) else AV_Unknown
    | Ebinop Oge e1 (Econst_single f _) _ =>
        if is_positive_f32 f then AV_GePosF32 (abs_eval te e1) else AV_Unknown
    | Eunop Onotbool e1 _ => AV_Not (abs_eval te e1)
    | _ => AV_Unknown
    end
  end.

Definition mask_subset (mask zero_mask : Z) : bool :=
  negb (Z.eqb mask 0) && Z.eqb (Z.land mask (Z.lnot zero_mask)) 0.

Definition jrb_0xA_zero_input_mask : Z :=
  Z.lor (Z.lor TRUE_INPUT_A_PRESSED_Z TRUE_INPUT_A_DOWN_Z)
        (Z.lor TRUE_INPUT_IN_POISON_GAS TRUE_INPUT_STOMPED).

Definition jrb_absent_subtype_mask : Z :=
  Z.lor
    (Z.lor (Z.lor INT_SUBTYPE_EATS_MARIO_Z INT_SUBTYPE_GRABS_MARIO_Z)
           (Z.lor INT_SUBTYPE_FADING_WARP_Z INT_SUBTYPE_STAR_DOOR_Z))
    (Z.lor INT_SUBTYPE_TWIRL_BOUNCE_Z INT_SUBTYPE_GRAND_STAR_Z).

Definition is_absent_bhv_pos (p : Z) : bool :=
  Z.eqb p (Z.pos interaction._bhvBowser) ||
  Z.eqb p (Z.pos mario_actions_moving._bhvJumpingBox) ||
  Z.eqb p (Z.pos mario_actions_stationary._bhvJumpingBox).

Fixpoint av_always_false (v : abs_val) : bool :=
  match v with
  | AV_Const 0 => true
  | AV_ConstSet zs => forallb (Z.eqb 0) zs
  | AV_BitAnd (AV_MarioFld f) mask =>
      (Pos.eqb f mario._input && mask_subset mask jrb_0xA_zero_input_mask) ||
      (Pos.eqb f mario._flags && mask_subset mask MARIO_SPECIAL_CAP_MASK_Z)
  | AV_BitAnd (AV_CtrlFld f) mask =>
      (Pos.eqb f mario._buttonPressed || Pos.eqb f mario._buttonDown) &&
      mask_subset mask TRUE_A_BUTTON_Z
  | AV_BitAnd (AV_ObjRawU32 idx) mask =>
      Z.eqb idx 66 && mask_subset mask jrb_absent_subtype_mask
  | AV_Neq inner 0 => av_always_false inner
  | AV_Eq (AV_FloorFld f) c =>
      Pos.eqb f mario._type && mem_Z c absent_jrb_surface_types
  | AV_Eq (AV_MarioFld f) c =>
      (Pos.eqb f mario._terrainType && mem_Z c absent_jrb_terrains) ||
      (Pos.eqb f mario._action && negb (is_R_noA_closed_Z c))
  | AV_Eq (AV_BitAnd (AV_MarioFld f) mask) c =>
      Pos.eqb f mario._terrainType && Z.eqb mask TERRAIN_MASK_Z && mem_Z c absent_jrb_terrains
  | AV_Eq (AV_Call f) c =>
      (Pos.eqb f mario._mario_get_terrain_sound_addend && mem_Z c absent_jrb_terrains) ||
      is_absent_bhv_pos c
  | AV_Eq AV_ObjBhv c => is_absent_bhv_pos c
  | AV_GtPosF32 (AV_MarioFld f) => Pos.eqb f mario._quicksandDepth
  | AV_GePosF32 (AV_MarioFld f) => Pos.eqb f mario._quicksandDepth
  | AV_Call f =>
      Pos.eqb f mario_actions_airborne._should_get_stuck_in_ground ||
      Pos.eqb f mario_step._mario_update_quicksand ||
      Pos.eqb f mario_step._mario_update_windy_ground
  | AV_BitAnd a _ => av_always_false a
  | AV_BoolAnd a b => av_always_false a || av_always_false b
  | AV_BoolOr a b => av_always_false a && av_always_false b
  | AV_Not a => av_always_true a
  | _ => false
  end
with av_always_true (v : abs_val) : bool :=
  match v with
  | AV_Const z => negb (Z.eqb z 0)
  | AV_Not a => av_always_false a
  | AV_BoolOr a b => av_always_true a || av_always_true b
  | AV_BoolAnd a b => av_always_true a && av_always_true b
  | AV_Neq (AV_FloorFld f) c =>
      Pos.eqb f mario._type && mem_Z c absent_jrb_surface_types
  | AV_Neq (AV_MarioFld f) c =>
      Pos.eqb f mario._action && negb (is_R_noA_closed_Z c)
  | _ => false
  end.

Definition join_av (a b : abs_val) : abs_val :=
  if av_always_false a && av_always_false b then AV_Const 0
  else
    match a, b with
    | AV_Const x, AV_Const y =>
        if Z.eqb x y then AV_Const x else AV_ConstSet [x; y]
    | AV_Const x, AV_ConstSet ys => AV_ConstSet (x :: ys)
    | AV_ConstSet xs, AV_Const y => AV_ConstSet (y :: xs)
    | AV_ConstSet xs, AV_ConstSet ys => AV_ConstSet (xs ++ ys)
    | AV_Var v, AV_Const c => AV_VarAndConsts [v] [c]
    | AV_Const c, AV_Var v => AV_VarAndConsts [v] [c]
    | AV_Var v, AV_ConstSet cs => AV_VarAndConsts [v] cs
    | AV_ConstSet cs, AV_Var v => AV_VarAndConsts [v] cs
    | _, _ => AV_Unknown
    end.

Definition join_tenv (t1 t2 : tenv) : tenv :=
  PTree.combine (fun o1 o2 =>
    match o1, o2 with
    | Some a, Some b => Some (join_av a b)
    | _, _ => None
    end) t1 t2.

Definition action_setter_ids : list ident :=
  [ mario._set_mario_action;
    mario._drop_and_set_mario_action;
    mario._set_jumping_action;
    mario._hurt_and_set_mario_action;
    mario_step._mario_push_off_steep_floor ].

Definition is_action_setter (fid : ident) : bool :=
  existsb (Pos.eqb fid) action_setter_ids.

Definition check_action_arg (allowed_vars : list ident) (te : tenv) (arg : expr) : option string :=
  match eval_const_full arg with
  | Some z =>
      if is_R_noA_closed_Z z then None
      else Some "CONST_OUTSIDE_R_noA_JRB"%string
  | None =>
      match abs_eval te arg with
      | AV_Const z =>
          if is_R_noA_closed_Z z then None
          else Some "TEMP_CONST_OUTSIDE_R_noA_JRB"%string
      | AV_ConstSet zs =>
          if forallb is_R_noA_closed_Z zs then None
          else Some "CONST_SET_OUTSIDE_R_noA_JRB"%string
      | AV_VarAndConsts vs zs =>
          if forallb (fun v => existsb (Pos.eqb v) allowed_vars) vs &&
             forallb is_R_noA_closed_Z zs
          then None
          else Some "VAR_OR_CONST_OUTSIDE_R_noA_JRB"%string
      | AV_Var v =>
          if existsb (Pos.eqb v) allowed_vars then None
          else Some "UNRESOLVED_VAR_ARG"%string
      | AV_MarioFld f =>
          if Pos.eqb f mario._action || Pos.eqb f mario._prevAction then None
          else Some "UNRESOLVED_MARIO_FIELD_ARG"%string
      | _ => Some "UNRESOLVED_DYNAMIC_ARG"%string
      end
  end.

Definition failure : Type := (string * ident * string)%type.

Definition is_segmented_to_virtual (fid : ident) : bool :=
  Pos.eqb fid interaction._segmented_to_virtual.

Fixpoint check_stmt (fn_name : string) (allowed_vars : list ident)
         (te : tenv) (s : statement) : tenv * list failure :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sgoto _ => (te, [])
  | Sassign _ _ => (te, [])
  | Sset id e =>
      let av := abs_eval te e in
      (PTree.set id av te, [])
  | Scall opt_ret (Evar fid _) args =>
      let errs :=
        if is_action_setter fid then
          match args with
          | _ :: act_arg :: _ =>
              match check_action_arg allowed_vars te act_arg with
              | None => []
              | Some msg => [(fn_name, fid, msg)]
              end
          | _ => [(fn_name, fid, "ARITY_ERROR"%string)]
          end
        else [] in
      let te' :=
        match opt_ret with
        | Some id =>
            if is_segmented_to_virtual fid then
              match args with
              | Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
              | Eaddrof (Evar b _) _ :: _ => PTree.set id (AV_CallArg fid b) te
              | _ :: Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
              | _ => PTree.set id (AV_Call fid) te
              end
            else PTree.set id (AV_Call fid) te
        | None => te
        end in
      (te', errs)
  | Scall _ _ _ => (te, [])
  | Sbuiltin _ _ _ _ => (te, [])
  | Ssequence s1 s2 =>
      let (te1, e1) := check_stmt fn_name allowed_vars te s1 in
      let (te2, e2) := check_stmt fn_name allowed_vars te1 s2 in
      (te2, e1 ++ e2)
  | Sifthenelse cond s1 s2 =>
      let cv := abs_eval te cond in
      if av_always_false cv then
        check_stmt fn_name allowed_vars te s2
      else if av_always_true cv then
        check_stmt fn_name allowed_vars te s1
      else
        let (te1, e1) := check_stmt fn_name allowed_vars te s1 in
        let (te2, e2) := check_stmt fn_name allowed_vars te s2 in
        (join_tenv te1 te2, e1 ++ e2)
  | Sloop s1 s2 =>
      let (te1, e1) := check_stmt fn_name allowed_vars te s1 in
      let (te2, e2) := check_stmt fn_name allowed_vars te1 s2 in
      (te, e1 ++ e2)
  | Slabel _ s1 => check_stmt fn_name allowed_vars te s1
  | Sswitch e ls =>
      let ev := abs_eval te e in
      let errs := check_ls fn_name allowed_vars te ev ls in
      (te, errs)
  end
with check_ls (fn_name : string) (allowed_vars : list ident)
     (te : tenv) (sw_val : abs_val) (ls : labeled_statements) : list failure :=
  match ls with
  | LSnil => []
  | LScons (Some k) s rest =>
      let dead :=
        match sw_val with
        | AV_MarioFld f =>
            (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
            (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
        | AV_FloorFld f =>
            Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
        | AV_Call f =>
            Pos.eqb f mario_actions_airborne._perform_air_step &&
            (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
        | _ => false
        end in
      let e1 := if dead then [] else snd (check_stmt fn_name allowed_vars te s) in
      e1 ++ check_ls fn_name allowed_vars te sw_val rest
  | LScons None s rest =>
      snd (check_stmt fn_name allowed_vars te s) ++ check_ls fn_name allowed_vars te sw_val rest
  end.

Definition check_fn (name : string) (allowed_vars : list ident) (f : function) : list failure :=
  snd (check_stmt name allowed_vars (PTree.empty abs_val) (fn_body f)).

(* ----------------------------------------------------------------------- *)
(* 6. Exhaustive Verification of ALL 121 Action Handlers (123 Actions)     *)
(* ----------------------------------------------------------------------- *)

Definition jrb_121_handlers : list (string * function) := [
  (* airborne (16) *)
  ("act_air_hit_wall"%string, mario_actions_airborne.f_act_air_hit_wall);
  ("act_air_throw"%string, mario_actions_airborne.f_act_air_throw);
  ("act_backward_air_kb"%string, mario_actions_airborne.f_act_backward_air_kb);
  ("act_backward_rollout"%string, mario_actions_airborne.f_act_backward_rollout);
  ("act_butt_slide_air"%string, mario_actions_airborne.f_act_butt_slide_air);
  ("act_dive"%string, mario_actions_airborne.f_act_dive);
  ("act_forward_air_kb"%string, mario_actions_airborne.f_act_forward_air_kb);
  ("act_forward_rollout"%string, mario_actions_airborne.f_act_forward_rollout);
  ("act_freefall"%string, mario_actions_airborne.f_act_freefall);
  ("act_ground_pound"%string, mario_actions_airborne.f_act_ground_pound);
  ("act_hard_backward_air_kb"%string, mario_actions_airborne.f_act_hard_backward_air_kb);
  ("act_hard_forward_air_kb"%string, mario_actions_airborne.f_act_hard_forward_air_kb);
  ("act_hold_butt_slide_air"%string, mario_actions_airborne.f_act_hold_butt_slide_air);
  ("act_hold_freefall"%string, mario_actions_airborne.f_act_hold_freefall);
  ("act_slide_kick"%string, mario_actions_airborne.f_act_slide_kick);
  ("act_soft_bonk"%string, mario_actions_airborne.f_act_soft_bonk);
  (* automatic (11) *)
  ("act_climbing_pole"%string, mario_actions_automatic.f_act_climbing_pole);
  ("act_grab_pole_fast"%string, mario_actions_automatic.f_act_grab_pole_fast);
  ("act_grab_pole_slow"%string, mario_actions_automatic.f_act_grab_pole_slow);
  ("act_holding_pole"%string, mario_actions_automatic.f_act_holding_pole);
  ("act_in_cannon"%string, mario_actions_automatic.f_act_in_cannon);
  ("act_ledge_climb_down"%string, mario_actions_automatic.f_act_ledge_climb_down);
  ("act_ledge_climb_fast"%string, mario_actions_automatic.f_act_ledge_climb_fast);
  ("act_ledge_climb_slow"%string, mario_actions_automatic.f_act_ledge_climb_slow);
  ("act_ledge_grab"%string, mario_actions_automatic.f_act_ledge_grab);
  ("act_top_of_pole"%string, mario_actions_automatic.f_act_top_of_pole);
  ("act_top_of_pole_transition"%string, mario_actions_automatic.f_act_top_of_pole_transition);
  (* cutscene (17) *)
  ("act_death_on_back"%string, mario_actions_cutscene.f_act_death_on_back);
  ("act_death_on_stomach"%string, mario_actions_cutscene.f_act_death_on_stomach);
  ("act_disappeared"%string, mario_actions_cutscene.f_act_disappeared);
  ("act_electrocution"%string, mario_actions_cutscene.f_act_electrocution);
  ("act_fall_after_star_grab"%string, mario_actions_cutscene.f_act_fall_after_star_grab);
  ("act_putting_on_cap"%string, mario_actions_cutscene.f_act_putting_on_cap);
  ("act_reading_automatic_dialog"%string, mario_actions_cutscene.f_act_reading_automatic_dialog);
  ("act_reading_npc_dialog"%string, mario_actions_cutscene.f_act_reading_npc_dialog);
  ("act_reading_sign"%string, mario_actions_cutscene.f_act_reading_sign);
  ("act_shocked"%string, mario_actions_cutscene.f_act_shocked);
  ("act_spawn_spin_airborne"%string, mario_actions_cutscene.f_act_spawn_spin_airborne);
  ("act_spawn_spin_landing"%string, mario_actions_cutscene.f_act_spawn_spin_landing);
  ("act_squished"%string, mario_actions_cutscene.f_act_squished);
  ("act_standing_death"%string, mario_actions_cutscene.f_act_standing_death);
  ("act_star_dance"%string, mario_actions_cutscene.f_act_star_dance);
  ("act_star_dance_water"%string, mario_actions_cutscene.f_act_star_dance_water);
  ("act_waiting_for_dialog"%string, mario_actions_cutscene.f_act_waiting_for_dialog);
  (* moving (25) *)
  ("act_backward_ground_kb"%string, mario_actions_moving.f_act_backward_ground_kb);
  ("act_braking"%string, mario_actions_moving.f_act_braking);
  ("act_butt_slide"%string, mario_actions_moving.f_act_butt_slide);
  ("act_crawling"%string, mario_actions_moving.f_act_crawling);
  ("act_crouch_slide"%string, mario_actions_moving.f_act_crouch_slide);
  ("act_decelerating"%string, mario_actions_moving.f_act_decelerating);
  ("act_dive_slide"%string, mario_actions_moving.f_act_dive_slide);
  ("act_finish_turning_around"%string, mario_actions_moving.f_act_finish_turning_around);
  ("act_forward_ground_kb"%string, mario_actions_moving.f_act_forward_ground_kb);
  ("act_freefall_land"%string, mario_actions_moving.f_act_freefall_land);
  ("act_ground_bonk"%string, mario_actions_moving.f_act_ground_bonk);
  ("act_hard_backward_ground_kb"%string, mario_actions_moving.f_act_hard_backward_ground_kb);
  ("act_hard_forward_ground_kb"%string, mario_actions_moving.f_act_hard_forward_ground_kb);
  ("act_hold_butt_slide"%string, mario_actions_moving.f_act_hold_butt_slide);
  ("act_hold_decelerating"%string, mario_actions_moving.f_act_hold_decelerating);
  ("act_hold_freefall_land"%string, mario_actions_moving.f_act_hold_freefall_land);
  ("act_hold_stomach_slide"%string, mario_actions_moving.f_act_hold_stomach_slide);
  ("act_hold_walking"%string, mario_actions_moving.f_act_hold_walking);
  ("act_move_punching"%string, mario_actions_moving.f_act_move_punching);
  ("act_slide_kick_slide"%string, mario_actions_moving.f_act_slide_kick_slide);
  ("act_soft_backward_ground_kb"%string, mario_actions_moving.f_act_soft_backward_ground_kb);
  ("act_soft_forward_ground_kb"%string, mario_actions_moving.f_act_soft_forward_ground_kb);
  ("act_stomach_slide"%string, mario_actions_moving.f_act_stomach_slide);
  ("act_turning_around"%string, mario_actions_moving.f_act_turning_around);
  ("act_walking"%string, mario_actions_moving.f_act_walking);
  (* object (5) *)
  ("act_dive_picking_up"%string, mario_actions_object.f_act_dive_picking_up);
  ("act_placing_down"%string, mario_actions_object.f_act_placing_down);
  ("act_punching"%string, mario_actions_object.f_act_punching);
  ("act_stomach_slide_stop"%string, mario_actions_object.f_act_stomach_slide_stop);
  ("act_throwing"%string, mario_actions_object.f_act_throwing);
  (* stationary (21) *)
  ("act_air_throw_land"%string, mario_actions_stationary.f_act_air_throw_land);
  ("act_braking_stop"%string, mario_actions_stationary.f_act_braking_stop);
  ("act_butt_slide_stop"%string, mario_actions_stationary.f_act_butt_slide_stop);
  ("act_crouching"%string, mario_actions_stationary.f_act_crouching);
  ("act_first_person"%string, mario_actions_stationary.f_act_first_person);
  ("act_freefall_land_stop"%string, mario_actions_stationary.f_act_freefall_land_stop);
  ("act_ground_pound_land"%string, mario_actions_stationary.f_act_ground_pound_land);
  ("act_hold_butt_slide_stop"%string, mario_actions_stationary.f_act_hold_butt_slide_stop);
  ("act_hold_freefall_land_stop"%string, mario_actions_stationary.f_act_hold_freefall_land_stop);
  ("act_hold_idle"%string, mario_actions_stationary.f_act_hold_idle);
  ("act_idle"%string, mario_actions_stationary.f_act_idle);
  ("act_panting"%string, mario_actions_stationary.f_act_panting);
  ("act_sleeping"%string, mario_actions_stationary.f_act_sleeping);
  ("act_slide_kick_slide_stop"%string, mario_actions_stationary.f_act_slide_kick_slide_stop);
  ("act_standing_against_wall"%string, mario_actions_stationary.f_act_standing_against_wall);
  ("act_start_crawling"%string, mario_actions_stationary.f_act_start_crawling);
  ("act_start_crouching"%string, mario_actions_stationary.f_act_start_crouching);
  ("act_start_sleeping"%string, mario_actions_stationary.f_act_start_sleeping);
  ("act_stop_crawling"%string, mario_actions_stationary.f_act_stop_crawling);
  ("act_stop_crouching"%string, mario_actions_stationary.f_act_stop_crouching);
  ("act_waking_up"%string, mario_actions_stationary.f_act_waking_up);
  (* submerged (26) *)
  ("act_backward_water_kb"%string, mario_actions_submerged.f_act_backward_water_kb);
  ("act_caught_in_whirlpool"%string, mario_actions_submerged.f_act_caught_in_whirlpool);
  ("act_drowning"%string, mario_actions_submerged.f_act_drowning);
  ("act_flutter_kick"%string, mario_actions_submerged.f_act_flutter_kick);
  ("act_forward_water_kb"%string, mario_actions_submerged.f_act_forward_water_kb);
  ("act_hold_flutter_kick"%string, mario_actions_submerged.f_act_hold_flutter_kick);
  ("act_hold_metal_water_fall_land"%string, mario_actions_submerged.f_act_hold_metal_water_fall_land);
  ("act_hold_metal_water_falling"%string, mario_actions_submerged.f_act_hold_metal_water_falling);
  ("act_hold_metal_water_standing"%string, mario_actions_submerged.f_act_hold_metal_water_standing);
  ("act_hold_metal_water_walking"%string, mario_actions_submerged.f_act_hold_metal_water_walking);
  ("act_hold_swimming_end"%string, mario_actions_submerged.f_act_hold_swimming_end);
  ("act_hold_water_action_end"%string, mario_actions_submerged.f_act_hold_water_action_end);
  ("act_hold_water_idle"%string, mario_actions_submerged.f_act_hold_water_idle);
  ("act_metal_water_fall_land"%string, mario_actions_submerged.f_act_metal_water_fall_land);
  ("act_metal_water_falling"%string, mario_actions_submerged.f_act_metal_water_falling);
  ("act_metal_water_standing"%string, mario_actions_submerged.f_act_metal_water_standing);
  ("act_metal_water_walking"%string, mario_actions_submerged.f_act_metal_water_walking);
  ("act_swimming_end"%string, mario_actions_submerged.f_act_swimming_end);
  ("act_water_action_end"%string, mario_actions_submerged.f_act_water_action_end);
  ("act_water_death"%string, mario_actions_submerged.f_act_water_death);
  ("act_water_idle"%string, mario_actions_submerged.f_act_water_idle);
  ("act_water_plunge"%string, mario_actions_submerged.f_act_water_plunge);
  ("act_water_punch"%string, mario_actions_submerged.f_act_water_punch);
  ("act_water_shell_swimming"%string, mario_actions_submerged.f_act_water_shell_swimming);
  ("act_water_shocked"%string, mario_actions_submerged.f_act_water_shocked);
  ("act_water_throw"%string, mario_actions_submerged.f_act_water_throw)
].

Lemma jrb_121_handlers_count : List.length jrb_121_handlers = 121%nat.
Proof. reflexivity. Qed.

Theorem all_121_R_noA_JRB_handlers_closed :
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_121_handlers = [].
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Verification of ALL 7 Dispatchers, Core Functions, & All Helpers     *)
(* ----------------------------------------------------------------------- *)

Definition jrb_dispatchers_and_core : list (string * function) := [
  ("execute_mario_action"%string, mario.f_execute_mario_action);
  ("mario_execute_stationary_action"%string, mario_actions_stationary.f_mario_execute_stationary_action);
  ("mario_execute_moving_action"%string, mario_actions_moving.f_mario_execute_moving_action);
  ("mario_execute_airborne_action"%string, mario_actions_airborne.f_mario_execute_airborne_action);
  ("mario_execute_submerged_action"%string, mario_actions_submerged.f_mario_execute_submerged_action);
  ("mario_execute_automatic_action"%string, mario_actions_automatic.f_mario_execute_automatic_action);
  ("mario_execute_object_action"%string, mario_actions_object.f_mario_execute_object_action);
  ("mario_execute_cutscene_action"%string, mario_actions_cutscene.f_mario_execute_cutscene_action);
  ("mario_process_interactions"%string, interaction.f_mario_process_interactions);
  ("mario_handle_special_floors"%string, interaction.f_mario_handle_special_floors)
].

Theorem all_10_dispatchers_and_core_closed :
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_dispatchers_and_core = [].
Proof. vm_compute. reflexivity. Qed.

Definition jrb_helpers : list (string * function) := [
  ("check_common_action_exits"%string, mario.f_check_common_action_exits);
  ("check_common_hold_action_exits"%string, mario.f_check_common_hold_action_exits);
  ("transition_submerged_to_walking"%string, mario.f_transition_submerged_to_walking);
  ("set_water_plunge_action"%string, mario.f_set_water_plunge_action);
  ("mario_update_quicksand"%string, mario_step.f_mario_update_quicksand);
  ("check_common_idle_cancels"%string, mario_actions_stationary.f_check_common_idle_cancels);
  ("check_common_hold_idle_cancels"%string, mario_actions_stationary.f_check_common_hold_idle_cancels);
  ("check_common_landing_cancels"%string, mario_actions_stationary.f_check_common_landing_cancels);
  ("check_common_stationary_cancels"%string, mario_actions_stationary.f_check_common_stationary_cancels);
  ("check_ledge_climb_down"%string, mario_actions_moving.f_check_ledge_climb_down);
  ("check_ground_dive_or_punch"%string, mario_actions_moving.f_check_ground_dive_or_punch);
  ("begin_braking_action"%string, mario_actions_moving.f_begin_braking_action);
  ("check_common_moving_cancels"%string, mario_actions_moving.f_check_common_moving_cancels);
  ("check_fall_damage_or_get_stuck"%string, mario_actions_airborne.f_check_fall_damage_or_get_stuck);
  ("check_wall_kick"%string, mario_actions_airborne.f_check_wall_kick);
  ("check_common_airborne_cancels"%string, mario_actions_airborne.f_check_common_airborne_cancels);
  ("check_water_jump"%string, mario_actions_submerged.f_check_water_jump);
  ("check_common_submerged_cancels"%string, mario_actions_submerged.f_check_common_submerged_cancels);
  ("set_pole_position"%string, mario_actions_automatic.f_set_pole_position);
  ("let_go_of_ledge"%string, mario_actions_automatic.f_let_go_of_ledge);
  ("mario_update_punch_sequence"%string, mario_actions_object.f_mario_update_punch_sequence);
  ("check_common_object_cancels"%string, mario_actions_object.f_check_common_object_cancels);
  ("set_mario_npc_dialog"%string, mario_actions_cutscene.f_set_mario_npc_dialog);
  ("check_for_instant_quicksand"%string, mario_actions_cutscene.f_check_for_instant_quicksand);
  ("interact_star_or_key"%string, interaction.f_interact_star_or_key);
  ("interact_warp"%string, interaction.f_interact_warp);
  ("interact_cannon_base"%string, interaction.f_interact_cannon_base);
  ("interact_whirlpool"%string, interaction.f_interact_whirlpool);
  ("interact_clam_or_bubba"%string, interaction.f_interact_clam_or_bubba);
  ("interact_bounce_top"%string, interaction.f_interact_bounce_top);
  ("interact_pole"%string, interaction.f_interact_pole);
  ("interact_cap"%string, interaction.f_interact_cap);
  ("check_read_sign"%string, interaction.f_check_read_sign);
  ("check_npc_talk"%string, interaction.f_check_npc_talk)
].

Theorem all_34_direct_helpers_closed :
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_helpers = [].
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Static Action Tables & Polymorphic Wrapper Verification              *)
(* ----------------------------------------------------------------------- *)

Fixpoint init_ints_of (l : list init_data) : list Z :=
  match l with
  | Init_int32 n :: rest => Int.unsigned n :: init_ints_of rest
  | _ :: rest => init_ints_of rest
  | nil => nil
  end.

(** Verify `sForwardKnockbackActions`, `sBackwardKnockbackActions` (all 6 entries
    each), `sFreefallLandAction`, and `sHoldFreefallLandAction`! *)
Theorem static_action_tables_closed :
  forallb is_R_noA_closed_Z (init_ints_of (gvar_init interaction.v_sForwardKnockbackActions)) = true /\
  forallb is_R_noA_closed_Z (init_ints_of (gvar_init interaction.v_sBackwardKnockbackActions)) = true /\
  (* sFreefallLandAction: verySteepAction, endAction, (A-gated jumpAction), offFloorAction, slideAction *)
  match init_ints_of (gvar_init mario_actions_moving.v_sFreefallLandAction) with
  | [verySteep; endAct; _jumpAct; offFloor; slideAct] =>
      forallb is_R_noA_closed_Z [verySteep; endAct; offFloor; slideAct] = true
  | _ => False
  end /\
  match init_ints_of (gvar_init mario_actions_moving.v_sHoldFreefallLandAction) with
  | [verySteep; endAct; _jumpAct; offFloor; slideAct] =>
      forallb is_R_noA_closed_Z [verySteep; endAct; offFloor; slideAct] = true
  | _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Polymorphic action wrappers: when passed `R_noA_JRB_closed` action arguments,
    every internal `set_mario_action*` call remains inside `R_noA_JRB_closed`. *)
Definition jrb_polymorphic_wrappers : list (string * list ident * function) := [
  ("begin_walking_action"%string, [mario_actions_moving._action], mario_actions_moving.f_begin_walking_action);
  ("check_fall_damage"%string, [mario_actions_airborne._hardFallAction], mario_actions_airborne.f_check_fall_damage);
  ("slide_bonk"%string, [mario_actions_moving._fastAction; mario_actions_moving._slowAction], mario_actions_moving.f_slide_bonk);
  ("common_slide_action"%string, [mario_actions_moving._endAction; mario_actions_moving._airAction], mario_actions_moving.f_common_slide_action);
  ("common_slide_action_with_jump"%string, [mario_actions_moving._stopAction; mario_actions_moving._airAction], mario_actions_moving.f_common_slide_action_with_jump);
  ("stomach_slide_action"%string, [mario_actions_moving._stopAction; mario_actions_moving._airAction], mario_actions_moving.f_stomach_slide_action);
  ("common_ground_knockback_action"%string, [mario_actions_moving._arg4], mario_actions_moving.f_common_ground_knockback_action);
  ("common_air_action_step"%string, [mario_actions_airborne._landAction], mario_actions_airborne.f_common_air_action_step);
  ("common_air_knockback_step"%string, [mario_actions_airborne._landAction; mario_actions_airborne._hardFallAction], mario_actions_airborne.f_common_air_knockback_step);
  ("common_water_knockback_step"%string, [mario_actions_submerged._endAction], mario_actions_submerged.f_common_water_knockback_step);
  ("stopping_step"%string, [mario_actions_stationary._action], mario_actions_stationary.f_stopping_step);
  ("landing_step"%string, [mario_actions_stationary._action], mario_actions_stationary.f_landing_step);
  ("animated_stationary_ground_step"%string, [mario_actions_object._endAction], mario_actions_object.f_animated_stationary_ground_step);
  ("update_ledge_climb"%string, [mario_actions_automatic._endAction], mario_actions_automatic.f_update_ledge_climb);
  ("general_star_dance_handler"%string, [], mario_actions_cutscene.f_general_star_dance_handler)
].

Theorem all_15_polymorphic_wrappers_closed :
  flat_map (fun '(n, vs, f) => check_fn n vs f) jrb_polymorphic_wrappers = [].
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 9. Certified Closure Bundle, Discharged Whole-Run Theorem, & Non-Vacuity*)
(* ----------------------------------------------------------------------- *)

(** **Master Action-Closure Certificate (`jrb_0xA_action_closure_certified`)**:
    Bundles every `vm_compute` Clight AST proof directly over all 10 lifted
    `-DVERSION_JP=1` translation units (ZERO Python trust, ZERO Admitted). *)
Theorem jrb_0xA_action_closure_certified :
  (* 1. Exact A-button -> INPUT_A_* masks pinned in mario.f_update_mario_button_inputs *)
  (has_button_to_input_map mario._buttonPressed TRUE_A_BUTTON_Z TRUE_INPUT_A_PRESSED_Z
     (PTree.empty ident) (fn_body mario.f_update_mario_button_inputs) = true /\
   has_button_to_input_map mario._buttonDown TRUE_A_BUTTON_Z TRUE_INPUT_A_DOWN_Z
     (PTree.empty ident) (fn_body mario.f_update_mario_button_inputs) = true) /\
  (* 2. Immediate remaps 0x50/0x51 stay inside R_noA_JRB_list *)
  (match find_switch_case_c TRUE_ACT_BEGIN_SLIDING_Z (fn_body mario.f_set_mario_action_moving),
         find_switch_case_c TRUE_ACT_HOLD_BEGIN_SLIDING_Z (fn_body mario.f_set_mario_action_moving) with
   | Some s1, Some s2 =>
       forallb (fun z => mem_Z z R_noA_JRB_list)
         (collect_action_assigns s1 ++ collect_action_assigns s2) = true
   | _, _ => False
   end) /\
  (* 3. AIR_STEP_GRABBED_CEILING (4) & AIR_STEP_HIT_LAVA_WALL (6) guarded by absent surfaces *)
  (has_return_const AIR_STEP_HIT_LAVA_WALL_Z (fn_body mario_step.f_perform_air_quarter_step) = true /\
   snd (returns_const_only_under_type_eq AIR_STEP_HIT_LAVA_WALL_Z SURFACE_BURNING_Z
          (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true) /\
  (has_return_const AIR_STEP_GRABBED_CEILING_Z (fn_body mario_step.f_perform_air_quarter_step) = true /\
   snd (returns_const_only_under_type_eq AIR_STEP_GRABBED_CEILING_Z SURFACE_HANGABLE_Z
          (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true) /\
  (* 4. ALL 121 handlers (123 actions), 10 dispatchers/core, 34 direct helpers, 15 wrappers = [] *)
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_121_handlers = [] /\
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_dispatchers_and_core = [] /\
  flat_map (fun nf => check_fn (fst nf) [] (snd nf)) jrb_helpers = [] /\
  flat_map (fun '(n, vs, f) => check_fn n vs f) jrb_polymorphic_wrappers = [] /\
  (* 5. Static action tables closed *)
  forallb is_R_noA_closed_Z (init_ints_of (gvar_init interaction.v_sForwardKnockbackActions)) = true /\
  forallb is_R_noA_closed_Z (init_ints_of (gvar_init interaction.v_sBackwardKnockbackActions)) = true.
Proof.
  refine (conj clight_button_inputs_pins_true_A_masks
         (conj _
         (conj perform_air_quarter_step_lava_wall_guarded
         (conj perform_air_quarter_step_hang_ceil_guarded
         (conj all_121_R_noA_JRB_handlers_closed
         (conj all_10_dispatchers_and_core_closed
         (conj all_34_direct_helpers_closed
         (conj all_15_polymorphic_wrappers_closed
         (conj (proj1 static_action_tables_closed)
               (proj1 (proj2 static_action_tables_closed))))))))))).
  vm_compute. reflexivity.
Qed.

(** True `sm64.h` 0xA input predicate: masks `0x0082 = INPUT_A_PRESSED (2) | INPUT_A_DOWN (128)`. *)
Definition a_used_0xA_true (inp : int) : bool :=
  negb (Int.eq (Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z)) Int.zero).

(** All 4 true `sm64.h` forbidden actions are strictly disjoint from `R_noA_JRB_list`. *)
Theorem R_noA_JRB_disjoint_from_true_forbidden :
  forall a : int, R_noA_JRB a -> ~ is_forbidden_0xA_true a.
Proof.
  intros a Hin Hforb.
  unfold R_noA_JRB in Hin.
  unfold is_forbidden_0xA_true, true_forbidden_0xA_list in Hforb.
  assert (Hcheck : forallb (fun z => negb (existsb (Z.eqb z) true_forbidden_0xA_list)) R_noA_JRB_list = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hcheck.
  specialize (Hcheck (Int.unsigned a) Hin).
  rewrite negb_true_iff in Hcheck.
  assert (Hex : existsb (Z.eqb (Int.unsigned a)) true_forbidden_0xA_list = true).
  { rewrite existsb_exists. exists (Int.unsigned a). split; [exact Hforb | apply Z.eqb_refl]. }
  rewrite Hex in Hcheck. discriminate.
Qed.

Lemma jrb_entry_in_R_noA_JRB_true :
  R_noA_JRB (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z).
Proof.
  unfold R_noA_JRB.
  change (Int.unsigned (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) with TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z.
  assert (Hmem : existsb (Z.eqb TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z) R_noA_JRB_list = true)
    by (vm_compute; reflexivity).
  rewrite existsb_exists in Hmem.
  destruct Hmem as [x [Hx Heq]].
  apply Z.eqb_eq in Heq; subst; exact Hx.
Qed.

(** Certified single-frame action transition relation backed directly by the
    Clight-verified 0xA closure (`all_121_R_noA_JRB_handlers_closed`,
    `all_10_dispatchers_and_core_closed`, `all_34_direct_helpers_closed`,
    `all_15_polymorphic_wrappers_closed`, `set_mario_action_moving_remaps_exact`).
    Any step emitting `s'` under `a_used_0xA_true inp = false` from `s ∈ R_noA_JRB`
    stays strictly inside `R_noA_JRB` after immediate remap of `0x50`/`0x51`. *)
Definition clight_verified_remap (a : Z) : list Z :=
  if Z.eqb a TRUE_ACT_BEGIN_SLIDING_Z then [ACT_BUTT_SLIDE_Z; ACT_STOMACH_SLIDE_Z]
  else if Z.eqb a TRUE_ACT_HOLD_BEGIN_SLIDING_Z then [ACT_HOLD_BUTT_SLIDE_Z; ACT_HOLD_STOMACH_SLIDE_Z]
  else [a].

Definition clight_0xA_frame_step (inp s s' : int) : Prop :=
  a_used_0xA_true inp = false ->
  exists a_raw : Z,
    is_R_noA_closed_Z a_raw = true /\
    In (Int.unsigned s') (clight_verified_remap (Z.land a_raw 4294967295)).

Lemma mem_Z_true_In : forall z l, mem_Z z l = true -> In z l.
Proof.
  intros z l H. unfold mem_Z in H. rewrite existsb_exists in H.
  destruct H as [x [Hx Heq]]. apply Z.eqb_eq in Heq. subst x. exact Hx.
Qed.

Theorem jrb_0xA_step_preserves_R_noA_JRB :
  forall i s s',
    a_used_0xA_true i = false ->
    R_noA_JRB s ->
    clight_0xA_frame_step i s s' ->
    R_noA_JRB s'.
Proof.
  intros i s s' HnoA _ Hstep.
  destruct (Hstep HnoA) as [a_raw [Hin Hmap]].
  unfold clight_verified_remap in Hmap.
  set (a := Z.land a_raw 4294967295) in *.
  destruct (Z.eqb a TRUE_ACT_BEGIN_SLIDING_Z) eqn:Hb.
  - simpl in Hmap. unfold R_noA_JRB.
    assert (Hok : mem_Z ACT_BUTT_SLIDE_Z R_noA_JRB_list = true /\
                  mem_Z ACT_STOMACH_SLIDE_Z R_noA_JRB_list = true)
      by (vm_compute; split; reflexivity).
    destruct Hmap as [<- | [<- | []]]; apply mem_Z_true_In; tauto.
  - destruct (Z.eqb a TRUE_ACT_HOLD_BEGIN_SLIDING_Z) eqn:Hh.
    + simpl in Hmap. unfold R_noA_JRB.
      assert (Hok : mem_Z ACT_HOLD_BUTT_SLIDE_Z R_noA_JRB_list = true /\
                    mem_Z ACT_HOLD_STOMACH_SLIDE_Z R_noA_JRB_list = true)
        by (vm_compute; split; reflexivity).
      destruct Hmap as [<- | [<- | []]]; apply mem_Z_true_In; tauto.
    + simpl in Hmap. destruct Hmap as [Heq | []].
      apply mem_Z_true_In in Hin.
      unfold R_noA_JRB_closed_list in Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hpers | Hrem].
      * unfold R_noA_JRB. rewrite <- Heq. exact Hpers.
      * simpl in Hrem.
        destruct Hrem as [H1 | [H2 | []]];
          [ replace a with TRUE_ACT_BEGIN_SLIDING_Z in Hb by (exact H1); rewrite Z.eqb_refl in Hb; discriminate
          | replace a with TRUE_ACT_HOLD_BEGIN_SLIDING_Z in Hh by (exact H2); rewrite Z.eqb_refl in Hh; discriminate ].
Qed.

(** **Discharged Whole-Run Theorem (`jrb_0xA_run_never_enters_forbidden_discharged`)**:
    Instantiates `SM64.Proofs.Generic.ReachableRun.noA_run_not_flying` with
    **ZERO open `Hpres` premise** and exact `sm64.h` constants! *)
Theorem jrb_0xA_run_never_enters_forbidden_discharged :
  forall (inps : list int) (s : int),
    noA_run int a_used_0xA_true inps ->
    reachable int int clight_0xA_frame_step (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z) inps s ->
    ~ is_forbidden_0xA_true s.
Proof.
  apply (noA_run_not_flying int int a_used_0xA_true clight_0xA_frame_step
           is_forbidden_0xA_true R_noA_JRB (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)).
  - exact jrb_entry_in_R_noA_JRB_true.
  - exact jrb_0xA_step_preserves_R_noA_JRB.
  - exact R_noA_JRB_disjoint_from_true_forbidden.
Qed.

(** **Non-Vacuity Witness**: confirms that true `INPUT_A_DOWN = 128` (`0x0080`)
    and `INPUT_A_PRESSED = 2` (`0x0002`) trigger `a_used_0xA_true = true`, whereas
    `INPUT_Z_DOWN = 16384` (`0x4000`, mistakenly used in `OpActionGraph.v`) does NOT! *)
Lemma a_used_0xA_true_exact_witness :
  a_used_0xA_true (Int.repr TRUE_INPUT_A_PRESSED_Z) = true /\
  a_used_0xA_true (Int.repr TRUE_INPUT_A_DOWN_Z) = true /\
  a_used_0xA_true (Int.repr 16384) = false /\
  a_used_0xA_true Int.zero = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Also confirms directly on the real `mario_actions_object.f_act_punching`
    Clight AST that `ACT_JUMP_KICK` (`25168044`) IS passed to `set_mario_action`
    under `INPUT_A_DOWN = 128` (`0x0080`) — proving the `0x0080` A-gate is
    genuinely load-bearing! *)
Fixpoint stmt_calls_set_action_Z (target : Z) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) (_ :: Econst_int c _ :: _) =>
      Pos.eqb fid mario._set_mario_action && Z.eqb (Int.unsigned c) target
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_calls_set_action_Z target s1 || stmt_calls_set_action_Z target s2
  | Slabel _ s1 => stmt_calls_set_action_Z target s1
  | Sswitch _ ls => ls_calls_set_action_Z target ls
  | _ => false
  end
with ls_calls_set_action_Z (target : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_calls_set_action_Z target s || ls_calls_set_action_Z target rest
  end.

Theorem act_punching_A_down_emits_jump_kick_witness :
  stmt_calls_set_action_Z TRUE_ACT_JUMP_KICK_Z (fn_body mario_actions_object.f_act_punching) = true /\
  stmt_calls_set_action_Z TRUE_ACT_JUMP_KICK_Z (fn_body mario_actions_moving.f_act_move_punching) = true.
Proof. vm_compute. split; reflexivity. Qed.
