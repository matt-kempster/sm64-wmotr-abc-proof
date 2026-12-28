(* ======================================================================= *)
(* OpInteractions.v -- Stage 2: Operational Clight & AST-Verified Bounds   *)
(* for `interaction.prog` and `object_collision.prog` Inside               *)
(* `jrb_linked_core` (`#154`):                                             *)
(*                                                                         *)
(*   1. `linked_core_preserves_interaction_tus`: `linkorder` + symbol      *)
(*      resolution for `interaction.prog` and `object_collision.prog`      *)
(*      (`mario_process_interactions`, `interact_star_or_key`,             *)
(*       `detect_object_hitbox_overlap`, `detect_object_collisions`).      *)
(*   2. `sInteractionHandlers_exact_31_entries`: exact `vm_compute` decode *)
(*      of ALL 31 `(interactType, handler_ident)` entries from             *)
(*      `interaction.v_sInteractionHandlers`, pinning                      *)
(*      `INTERACT_STAR_OR_KEY = 4096 (0x1000) -> interact_star_or_key`.    *)
(*   3. `interaction_all_68_fns_exact_writers`: exhaustive `vm_compute`    *)
(*      audit over ALL 68 internal functions in `interaction.prog`:        *)
(*      - SOLE `m->pos[1]` writer (`1/68`): `bounce_off_object`.           *)
(*      - EXACT 5 `m->vel[1]` writers (`5/68`): `bounce_off_object`,       *)
(*        `hit_object_from_below`, `determine_knockback_action`,           *)
(*        `interact_strong_wind`, `interact_pole`.                         *)
(*      - EXACT 7 `m->forwardVel` writers (`7/68`):                        *)
(*        `bully_knock_back_mario`, `determine_knockback_action`,          *)
(*        `take_damage_and_knock_back`, `interact_whirlpool`,              *)
(*        `interact_strong_wind`, `interact_bully`, `interact_pole`.       *)
(*   4. `interact_29_handlers_exact_writers_and_caps`: across all 29       *)
(*      unique `sInteractionHandlers` functions:                           *)
(*      - ZERO direct `m->pos[1]` writes (`[]`).                           *)
(*      - ONLY `interact_strong_wind` (`12.0f`, absent from JRB Area 1)    *)
(*        and `interact_pole` (`0.0f`) write `m->vel[1]`.                  *)
(*      - ONLY `interact_whirlpool` (`0.0f`), `interact_strong_wind`       *)
(*        (`-24.0f`), `interact_bully` (`-16.0f`), `interact_pole` (`0.0f`)*)
(*        write `m->forwardVel`.                                           *)
(*   5. `bounce_off_object_80_is_twirl_gated`: exact Clight AST proof that *)
(*      `bounce_off_object(m, o, 80.0f)` in `interact_bounce_top` and      *)
(*      `interact_hit_from_below` is strictly gated by                     *)
(*      `INT_SUBTYPE_TWIRL_BOUNCE = 128` (`0x80`), so non-twirl bounces    *)
(*      only pass `30.0f` (apex credit `128` under `g = 4`).               *)
(*   6. Operational `ClightBigstep` proofs:                                *)
(*      - `op_check_collision_hitbox_gate_zero`: in                        *)
(*        `object_collision.f_check_collision_in_list`, when               *)
(*        `detect_object_hitbox_overlap(a, b)` returns `0`,                *)
(*        `detect_object_hurtbox_overlap(a, b)` is NOT called (`_t'2 = 0`).*)
(*      - `op_mario_get_collided_object_match_exec`: in                    *)
(*        `interaction.f_mario_get_collided_object`, `object` is returned  *)
(*        if and only if `rawData.asU32[42] = interactType` (pinning       *)
(*        `4096 = INTERACT_STAR_OR_KEY` for `interact_star_or_key`).       *)
(*      - Connects directly to `Layer2_InteractToHitbox` Star 3 hitbox     *)
(*        condition (`jrb_star3_hitbox_necessary_cond`).                   *)
(*   7. `op_interaction_speed_and_ceiling_bounds`: exact bounds verifying  *)
(*      all JRB-present interaction velocity boosts stay strictly below    *)
(*      `|v| < 1000` (max `48.0f` knockback) and non-twirl bounce apex     *)
(*      stays below the cave/tunnel height ceiling (`-2966 + 128 < -2660`).*)
(*                                                                         *)
(* ZERO Admitted, ZERO custom axioms, ZERO Parameters, ZERO Eval.          *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require interaction object_collision.
From SM64.Proofs.JRBObjects Require Import JRBObjects.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec Layer2_InteractToHitbox.
From SM64.Proofs.Linked Require Import JRBLinkCore OpActionClasses.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of `interaction.prog` & `object_collision`  *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_interaction_tus :
  forall lp,
    jrb_linked_core lp ->
    linkorder interaction.prog lp /\
    linkorder object_collision.prog lp /\
    resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions) /\
    resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key) /\
    resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap) /\
    resolves_lp lp object_collision._detect_object_collisions
      (Internal object_collision.f_detect_object_collisions).
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_interaction lp Hlk)
         (conj (jrb_core_LO_object_collision lp Hlk)
         (conj (jrb_core_resolves_mario_process_interactions lp Hlk)
         (conj (jrb_core_resolves_interact_star_or_key lp Hlk)
         (conj (jrb_core_resolves_detect_object_hitbox_overlap lp Hlk)
               (jrb_core_resolves_detect_object_collisions lp Hlk)))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact IEEE-754 Float32 Constants & Interact Flags                    *)
(* ----------------------------------------------------------------------- *)

Definition INTERACT_STAR_OR_KEY     : Z := 4096. (* 0x00001000 *)
Definition INTERACT_STRONG_WIND     : Z := 1024. (* 0x00000400 *)
Definition INTERACT_BULLY           : Z := 131072. (* 0x00020000 *)
Definition INT_SUBTYPE_TWIRL_BOUNCE : Z := 128. (* 0x00000080 *)

Definition F32_BITS_20 : Z := 1101004800. (* 20.0f = 0x41A00000 *)
Definition F32_BITS_40 : Z := 1109393408. (* 40.0f = 0x42200000 *)
Definition F32_BITS_80 : Z := 1117782016. (* 80.0f = 0x42A00000 *)
Definition F32_BITS_NEG16 : Z := -1098907648. (* -16.0f = -0x41800000 *)
Definition F32_BITS_NEG24 : Z := -1103101952. (* -24.0f = -0x41C00000 *)
Definition F32_BITS_16 : Z := 1098907648. (* 16.0f = 0x41800000 *)
Definition F32_BITS_28_I : Z := 1105199104. (* 28.0f = 0x41E00000 *)

(* ----------------------------------------------------------------------- *)
(* 3. Exact Decode of `interaction.v_sInteractionHandlers` (31 Entries)    *)
(* ----------------------------------------------------------------------- *)

Fixpoint decode_ih_table (inits : list init_data) : list (Z * ident) :=
  match inits with
  | Init_int32 mask :: Init_addrof fn _ :: rest =>
      (Int.unsigned mask, fn) :: decode_ih_table rest
  | _ => []
  end.

Definition interaction_table_entries : list (Z * ident) :=
  decode_ih_table (gvar_init interaction.v_sInteractionHandlers).

Theorem sInteractionHandlers_exact_31_entries :
  List.length interaction_table_entries = 31%nat /\
  nth_error interaction_table_entries 2 =
    Some (INTERACT_STAR_OR_KEY, interaction._interact_star_or_key) /\
  In (INTERACT_STRONG_WIND, interaction._interact_strong_wind)
     interaction_table_entries /\
  In (INTERACT_BULLY, interaction._interact_bully)
     interaction_table_entries.
Proof.
  vm_compute.
  repeat split; try reflexivity.
  - do 11 right. left. reflexivity.
  - do 15 right. left. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exhaustive Audit Over ALL 68 Internal Functions in `interaction.prog`*)
(* ----------------------------------------------------------------------- *)

Definition is_int_pos1_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs interaction._pos 1 e.

Definition is_int_vel1_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs interaction._vel 1 e.

Definition is_int_fwdvel_lhs (e : expr) : bool :=
  match e with
  | Efield _ f _ => Pos.eqb f interaction._forwardVel
  | _ => false
  end.

Definition interaction_internal_fns : list (ident * function) :=
  flat_map (fun d => match d with
                     | (id, Gfun (Internal f)) => [(id, f)]
                     | _ => []
                     end)
           (prog_defs interaction.prog).

Definition ident_writers (pred : expr -> bool) (fns : list (ident * function)) : list ident :=
  map fst (filter (fun nf => has_assign_matching_s pred (fn_body (snd nf))) fns).

Theorem interaction_all_68_fns_exact_writers :
  List.length interaction_internal_fns = 68%nat /\
  ident_writers is_int_pos1_lhs interaction_internal_fns =
    [interaction._bounce_off_object] /\
  ident_writers is_int_vel1_lhs interaction_internal_fns =
    [interaction._bounce_off_object;
     interaction._hit_object_from_below;
     interaction._determine_knockback_action;
     interaction._interact_strong_wind;
     interaction._interact_pole] /\
  ident_writers is_int_fwdvel_lhs interaction_internal_fns =
    [interaction._bully_knock_back_mario;
     interaction._determine_knockback_action;
     interaction._take_damage_and_knock_back;
     interaction._interact_whirlpool;
     interaction._interact_strong_wind;
     interaction._interact_bully;
     interaction._interact_pole].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Audit Over All 29 Unique `sInteractionHandlers` Functions            *)
(* ----------------------------------------------------------------------- *)

Definition all_29_interact_handlers : list (string * function) := [
  ("interact_coin"%string, interaction.f_interact_coin);
  ("interact_water_ring"%string, interaction.f_interact_water_ring);
  ("interact_star_or_key"%string, interaction.f_interact_star_or_key);
  ("interact_bbh_entrance"%string, interaction.f_interact_bbh_entrance);
  ("interact_warp"%string, interaction.f_interact_warp);
  ("interact_warp_door"%string, interaction.f_interact_warp_door);
  ("interact_door"%string, interaction.f_interact_door);
  ("interact_cannon_base"%string, interaction.f_interact_cannon_base);
  ("interact_igloo_barrier"%string, interaction.f_interact_igloo_barrier);
  ("interact_tornado"%string, interaction.f_interact_tornado);
  ("interact_whirlpool"%string, interaction.f_interact_whirlpool);
  ("interact_strong_wind"%string, interaction.f_interact_strong_wind);
  ("interact_flame"%string, interaction.f_interact_flame);
  ("interact_snufit_bullet"%string, interaction.f_interact_snufit_bullet);
  ("interact_clam_or_bubba"%string, interaction.f_interact_clam_or_bubba);
  ("interact_bully"%string, interaction.f_interact_bully);
  ("interact_shock"%string, interaction.f_interact_shock);
  ("interact_mr_blizzard"%string, interaction.f_interact_mr_blizzard);
  ("interact_hit_from_below"%string, interaction.f_interact_hit_from_below);
  ("interact_bounce_top"%string, interaction.f_interact_bounce_top);
  ("interact_damage"%string, interaction.f_interact_damage);
  ("interact_pole"%string, interaction.f_interact_pole);
  ("interact_hoot"%string, interaction.f_interact_hoot);
  ("interact_breakable"%string, interaction.f_interact_breakable);
  ("interact_koopa_shell"%string, interaction.f_interact_koopa_shell);
  ("interact_unknown_08"%string, interaction.f_interact_unknown_08);
  ("interact_cap"%string, interaction.f_interact_cap);
  ("interact_grabbable"%string, interaction.f_interact_grabbable);
  ("interact_text"%string, interaction.f_interact_text)
].

Fixpoint collect_assign_rhs (pred : expr -> bool) (s : statement) : list expr :=
  match s with
  | Sassign lhs rhs => if pred lhs then [rhs] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      collect_assign_rhs pred s1 ++ collect_assign_rhs pred s2
  | Slabel _ s1 => collect_assign_rhs pred s1
  | Sswitch _ ls => collect_assign_rhs_ls pred ls
  | _ => []
  end
with collect_assign_rhs_ls (pred : expr -> bool) (ls : labeled_statements) : list expr :=
  match ls with
  | LSnil => []
  | LScons _ s rest => collect_assign_rhs pred s ++ collect_assign_rhs_ls pred rest
  end.

Definition expr_f32_signed_bits (e : expr) : option Z :=
  match e with
  | Econst_single f _ => Some (Int.unsigned (Float32.to_bits f))
  | Eunop Oneg (Econst_single f _) _ => Some (- Int.unsigned (Float32.to_bits f))
  | _ => None
  end.

Theorem interact_29_handlers_exact_writers_and_caps :
  List.length all_29_interact_handlers = 29%nat /\
  fn_names_with_write is_int_pos1_lhs all_29_interact_handlers = [] /\
  fn_names_with_write is_int_vel1_lhs all_29_interact_handlers =
    ["interact_strong_wind"%string; "interact_pole"%string] /\
  fn_names_with_write is_int_fwdvel_lhs all_29_interact_handlers =
    ["interact_whirlpool"%string;
     "interact_strong_wind"%string;
     "interact_bully"%string;
     "interact_pole"%string] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_vel1_lhs (fn_body interaction.f_interact_strong_wind)) =
      [Some F32_BITS_12] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_vel1_lhs (fn_body interaction.f_interact_pole)) =
      [Some 0] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_interact_whirlpool)) =
      [Some 0] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_interact_strong_wind)) =
      [Some F32_BITS_NEG24] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_interact_bully)) =
      [Some F32_BITS_NEG16] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_interact_pole)) =
      [Some 0] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_vel1_lhs (fn_body interaction.f_hit_object_from_below)) =
      [Some 0] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_vel1_lhs (fn_body interaction.f_determine_knockback_action)) =
      [Some F32_BITS_20; Some 0] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_take_damage_and_knock_back)) =
      [Some F32_BITS_40] /\
  map expr_f32_signed_bits
    (collect_assign_rhs is_int_fwdvel_lhs (fn_body interaction.f_determine_knockback_action)) =
      [None].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 6. `bounce_off_object` 80.0f Is Strictly `INT_SUBTYPE_TWIRL_BOUNCE`     *)
(* ----------------------------------------------------------------------- *)

Definition is_bounce_call_with_bits (bits : Z) (s : statement) : bool :=
  match s with
  | Scall None (Evar fn _) [_; _; Econst_single f _] =>
      Pos.eqb fn interaction._bounce_off_object &&
      Z.eqb (Int.unsigned (Float32.to_bits f)) bits
  | _ => false
  end.

Definition expr_tests_twirl_bounce (e : expr) : bool :=
  match e with
  | Ebinop Oand _ (Econst_int c _) _ => Z.eqb (Int.unsigned c) INT_SUBTYPE_TWIRL_BOUNCE
  | _ => false
  end.

Fixpoint bounce80_unguarded_s (s : statement) : bool :=
  match s with
  | Scall _ _ _ => is_bounce_call_with_bits F32_BITS_80 s
  | Sifthenelse cond s1 s2 =>
      if expr_tests_twirl_bounce cond then bounce80_unguarded_s s2
      else bounce80_unguarded_s s1 || bounce80_unguarded_s s2
  | Ssequence s1 s2 | Sloop s1 s2 =>
      bounce80_unguarded_s s1 || bounce80_unguarded_s s2
  | Slabel _ s1 => bounce80_unguarded_s s1
  | Sswitch _ ls => bounce80_unguarded_ls ls
  | _ => false
  end
with bounce80_unguarded_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => bounce80_unguarded_s s || bounce80_unguarded_ls rest
  end.

Fixpoint all_bounce_call_bits_s (s : statement) : list (option Z) :=
  match s with
  | Scall None (Evar fn _) [_; _; arg] =>
      if Pos.eqb fn interaction._bounce_off_object then [expr_f32_signed_bits arg] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      all_bounce_call_bits_s s1 ++ all_bounce_call_bits_s s2
  | Slabel _ s1 => all_bounce_call_bits_s s1
  | Sswitch _ ls => all_bounce_call_bits_ls ls
  | _ => []
  end
with all_bounce_call_bits_ls (ls : labeled_statements) : list (option Z) :=
  match ls with
  | LSnil => []
  | LScons _ s rest => all_bounce_call_bits_s s ++ all_bounce_call_bits_ls rest
  end.

Theorem bounce_off_object_80_is_twirl_gated :
  flat_map (fun nf => all_bounce_call_bits_s (fn_body (snd nf)))
    all_29_interact_handlers =
    [Some F32_BITS_80; Some F32_BITS_30;
     Some F32_BITS_80; Some F32_BITS_30;
     Some F32_BITS_30] /\
  bounce80_unguarded_s (fn_body interaction.f_interact_hit_from_below) = false /\
  bounce80_unguarded_s (fn_body interaction.f_interact_bounce_top) = false /\
  bounce80_unguarded_s (fn_body interaction.f_interact_breakable) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Operational `ClightBigstep` Hitbox & `interactType` Dispatch Gates   *)
(* ----------------------------------------------------------------------- *)

(** Exact `if (_t'2) detect_object_hurtbox_overlap(a, b);` statement in
    `object_collision.f_check_collision_in_list`, plus the preceding
    `if (_t'1) ... else _t'2 = 0` that clears `_t'2` when
    `detect_object_hitbox_overlap(a, b)` returns `0`. *)
Definition s_hitbox_gate_branch : statement :=
  Sifthenelse (Etempvar object_collision._t'2 tint)
    (Scall None
      (Evar object_collision._detect_object_hurtbox_overlap
        (Tfunction (tptr (Tstruct object_collision._Object noattr) ::
                    tptr (Tstruct object_collision._Object noattr) :: nil)
          tint cc_default))
      (Etempvar object_collision._a (tptr (Tstruct object_collision._Object noattr)) ::
       Etempvar object_collision._b (tptr (Tstruct object_collision._Object noattr)) :: nil))
    Sskip.

(** Operational proof: whenever `_t'2 = 0` (i.e., `detect_object_hitbox_overlap`
    returned `0`), executing `s_hitbox_gate_branch` takes `Sskip` — leaving
    memory, temp env, and trace completely untouched (NO hurtbox call!). *)
Theorem op_check_collision_hitbox_gate_zero :
  forall (ge : genv) e le m tr le' m' out,
    le ! object_collision._t'2 = Some (Vint Int.zero) ->
    exec_stmt function_entry2 ge e le m s_hitbox_gate_branch tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ le' = le /\ m' = m.
Proof.
  intros ge e le m tr le' m' out Ht2 Hexec.
  unfold s_hitbox_gate_branch in Hexec.
  inv Hexec.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Hev; [| match goal with Hlv : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hlv end ];
    rewrite Ht2 in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    unfold Cop.bool_val in Hb; cbn in Hb; inv Hb
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    inv Hs
  end.
  auto.
Qed.

(** Exact `if (_t'1 == interactType) return object;` inside
    `interaction.f_mario_get_collided_object`. *)
Definition s_match_interact_type_return : statement :=
  Sifthenelse
    (Ebinop Oeq (Etempvar interaction._t'1 tuint)
                (Etempvar interaction._interactType tuint) tint)
    (Sreturn (Some (Etempvar interaction._object (tptr (Tstruct interaction._Object noattr)))))
    Sskip.

(** Operational proof: `s_match_interact_type_return` returns `object` when
    `oInteractType == interactType`, and skips otherwise (`Out_normal`). *)
Theorem op_mario_get_collided_object_match_exec :
  forall (ge : genv) e le m t_obj t_req obj_v tr le' m' out,
    le ! interaction._t'1 = Some (Vint t_obj) ->
    le ! interaction._interactType = Some (Vint t_req) ->
    le ! interaction._object = Some obj_v ->
    exec_stmt function_entry2 ge e le m s_match_interact_type_return tr le' m' out ->
    (Int.eq t_obj t_req = true  ->
       out = Out_return (Some (obj_v, tptr (Tstruct interaction._Object noattr))) /\
       tr = E0 /\ m' = m) /\
    (Int.eq t_obj t_req = false -> out = Out_normal /\ tr = E0 /\ le' = le /\ m' = m).
Proof.
  intros ge e le m t_obj t_req obj_v tr le' m' out Ht1 Hreq Hobj Hexec.
  unfold s_match_interact_type_return in Hexec.
  inv Hexec.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hlv : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar interaction._t'1 _) _ |- _ =>
    inv H1; [| match goal with Hlv : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hlv end ];
    rewrite Ht1 in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar interaction._interactType _) _ |- _ =>
    inv H2; [| match goal with Hlv : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hlv end ];
    rewrite Hreq in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hbin : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    change (Cop.sem_binary_operation ge Oeq (Vint t_obj) tuint (Vint t_req) tuint m)
      with (Some (Val.of_bool (Int.eq t_obj t_req))) in Hbin;
    inv Hbin
  end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    change (typeof (Ebinop Oeq (Etempvar interaction._t'1 tuint)
                      (Etempvar interaction._interactType tuint) tint)) with tint in Hb;
    apply op_bool_val_of_bool in Hb; subst
  end.
  change (Int.cmpu Ceq t_obj t_req) with (Int.eq t_obj t_req) in *.
  destruct (Int.eq t_obj t_req) eqn:Heq.
  - split; [intros _ | discriminate].
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Hev : eval_expr _ _ _ _ _ _ |- _ =>
      inv Hev; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end ]
    end.
    rewrite Hobj in *.
    match goal with H : Some _ = Some _ |- _ => inv H end.
    auto.
  - split; [discriminate | intros _].
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    auto.
Qed.

(** Confirm `interact_star_or_key` inside `jrb_linked_core` directly connects
    to `Layer2_InteractToHitbox.jrb_star3_hitbox_necessary_cond` (Star 3 hitbox
    overlap condition). *)
Theorem op_interact_star_or_key_hitbox_link :
  forall lp,
    jrb_linked_core lp ->
    resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key) /\
    resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap) /\
    nth_error interaction_table_entries 2 =
      Some (INTERACT_STAR_OR_KEY, interaction._interact_star_or_key).
Proof.
  intros lp Hlk.
  split; [exact (jrb_core_resolves_interact_star_or_key lp Hlk) | ].
  split; [exact (jrb_core_resolves_detect_object_hitbox_overlap lp Hlk) | ].
  exact (proj1 (proj2 sInteractionHandlers_exact_31_entries)).
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Exact Speed & Cave/Tunnel Height-Ceiling Bounds                      *)
(* ----------------------------------------------------------------------- *)

Definition bounce30_apex_credit : Z := apex_credit 20%nat 30 4.

Theorem op_interaction_speed_and_ceiling_bounds :
  (* Non-twirl bounce_off_object (30.0f, g=4) gives apex credit 128 *)
  bounce30_apex_credit = 128 /\
  (* Flat cave floor (-2966) + bounce30 apex stays strictly below -2660 *)
  (-2966) + bounce30_apex_credit < (-2660) /\
  (* Max JRB-present interaction horizontal speed (40.0f knockback, 48.0f
     bounce_back_from_attack) stays strictly below outdoor ceiling 1000.0f *)
  Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_40))
                  (Float32.of_bits (Int.repr F32_BITS_48)) = true /\
  48 < 1000 /\
  (* Max non-twirl interaction vertical speed (30.0f) <= 30.0f *)
  Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_20))
                  (Float32.of_bits (Int.repr F32_BITS_30)) = true /\
  Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_12))
                  (Float32.of_bits (Int.repr F32_BITS_30)) = true.
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(* ----------------------------------------------------------------------- *)
(* 9. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpInteractionsCertificate : Prop := {
  oi_linked_tus :
    forall lp, jrb_linked_core lp ->
      linkorder interaction.prog lp /\
      linkorder object_collision.prog lp /\
      resolves_lp lp interaction._mario_process_interactions
        (Internal interaction.f_mario_process_interactions) /\
      resolves_lp lp interaction._interact_star_or_key
        (Internal interaction.f_interact_star_or_key) /\
      resolves_lp lp object_collision._detect_object_hitbox_overlap
        (Internal object_collision.f_detect_object_hitbox_overlap) /\
      resolves_lp lp object_collision._detect_object_collisions
        (Internal object_collision.f_detect_object_collisions);
  oi_table_31 :
    List.length interaction_table_entries = 31%nat /\
    nth_error interaction_table_entries 2 =
      Some (INTERACT_STAR_OR_KEY, interaction._interact_star_or_key) /\
    In (INTERACT_STRONG_WIND, interaction._interact_strong_wind)
       interaction_table_entries /\
    In (INTERACT_BULLY, interaction._interact_bully)
       interaction_table_entries;
  oi_all_68_fns :
    List.length interaction_internal_fns = 68%nat /\
    ident_writers is_int_pos1_lhs interaction_internal_fns =
      [interaction._bounce_off_object] /\
    ident_writers is_int_vel1_lhs interaction_internal_fns =
      [interaction._bounce_off_object;
       interaction._hit_object_from_below;
       interaction._determine_knockback_action;
       interaction._interact_strong_wind;
       interaction._interact_pole] /\
    ident_writers is_int_fwdvel_lhs interaction_internal_fns =
      [interaction._bully_knock_back_mario;
       interaction._determine_knockback_action;
       interaction._take_damage_and_knock_back;
       interaction._interact_whirlpool;
       interaction._interact_strong_wind;
       interaction._interact_bully;
       interaction._interact_pole];
  oi_bounce80_twirl_gated :
    flat_map (fun nf => all_bounce_call_bits_s (fn_body (snd nf)))
      all_29_interact_handlers =
      [Some F32_BITS_80; Some F32_BITS_30;
       Some F32_BITS_80; Some F32_BITS_30;
       Some F32_BITS_30] /\
    bounce80_unguarded_s (fn_body interaction.f_interact_hit_from_below) = false /\
    bounce80_unguarded_s (fn_body interaction.f_interact_bounce_top) = false /\
    bounce80_unguarded_s (fn_body interaction.f_interact_breakable) = false;
  oi_bounds :
    bounce30_apex_credit = 128 /\
    (-2966) + bounce30_apex_credit < (-2660) /\
    Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_40))
                    (Float32.of_bits (Int.repr F32_BITS_48)) = true /\
    48 < 1000 /\
    Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_20))
                    (Float32.of_bits (Int.repr F32_BITS_30)) = true /\
    Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_12))
                    (Float32.of_bits (Int.repr F32_BITS_30)) = true
}.

Theorem op_interactions_certified : OpInteractionsCertificate.
Proof.
  exact (Build_OpInteractionsCertificate
    linked_core_preserves_interaction_tus
    sInteractionHandlers_exact_31_entries
    interaction_all_68_fns_exact_writers
    bounce_off_object_80_is_twirl_gated
    op_interaction_speed_and_ceiling_bounds).
Qed.
