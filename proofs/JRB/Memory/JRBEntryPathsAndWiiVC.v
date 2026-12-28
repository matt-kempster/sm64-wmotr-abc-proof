(* ======================================================================= *)
(* JRBEntryPathsAndWiiVC.v -- Formal Rocq / CompCert ClightBigstep Proofs  *)
(* for ALL Jolly Roger Bay (LEVEL_JRB = 12) Entry Paths & the Wii VC       *)
(* NULL-Pointer-Skipping / Teleporter Wrong Warp Boundary (-DVERSION_JP=1) *)
(*                                                                         *)
(* Directly verified over lifted -DVERSION_JP=1 ppc-eabi CompCert 3.15     *)
(* Clight ASTs:                                                            *)
(*   SM64.Generated.{level_update, area, jrb_script, main,                 *)
(*                   save_file, interaction, mario, debug, game_init}      *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter. Proves:                     *)
(*   1. Exact decode of jrb_script.v_level_jrb_entry & local Area 2 scripts*)
(*      via vm_compute: exact 2 areas (1, 2), exact 4 Area 1 WARP_NODEs    *)
(*      {0x0A, 0xF3, 0xF0, 0xF1}, exact 1 Area 1 warp object               *)
(*      (bhvSpinAirborneWarp @ (-6750, 2126, 1482), yaw=90, bparam2=0x0A), *)
(*      exact 3 Area 2 WARP_NODEs {0x0A, 0xF0, 0xF1} (ZERO return to Area 1*)
(*      and ZERO Star 3 object), MARIO_POS(1, 90, -6750, 1126, 1482),      *)
(*      and ZERO PAINTING_WARP_NODE / INSTANT_WARP commands in JRB.        *)
(*   2. All 5 JRB entry paths operationally verified via ClightBigstep:    *)
(*      (A) Castle Painting -> op_initiate_warp_castle_to_jrb +            *)
(*          op_area_get_warp_node_found on Area 1 WARP_NODE_0A.            *)
(*      (B) Internal Warps (WARP_NODE_WARP_FLOOR 0xF3 -> Area 2) ->        *)
(*          op_initiate_warp_jrb_area1_to_area2 + Area 2 one-way isolation.*)
(*      (C) End Credits (sCreditsSequence[3] = credits03, LEVEL_JRB=12) -> *)
(*          credits_sequence_jrb_unique (vm_compute) +                     *)
(*          op_warp_credits_switch_intangible (ACT_CREDITS_CUTSCENE has    *)
(*          ACT_FLAG_INTANGIBLE) +                                         *)
(*          op_mario_process_interactions_intangible_skips_loop (zero      *)
(*          interaction handler calls!) +                                  *)
(*          op_save_file_get_flags_credits_or_demo_zero.                   *)
(*      (D) Debug Level Select (gDebugLevelSelect) ->                      *)
(*          debug_level_select_init_zero (main.v) +                        *)
(*          debug_level_select_never_written_core (vm_compute across 8     *)
(*          lifted core TUs).                                              *)
(*      (E) Title-Screen Demo (gCurrDemoInput / jrb.bin) boundary ->       *)
(*          op_save_file_get_flags_credits_or_demo_zero +                  *)
(*          op_initiate_delayed_warp_demo_bypasses_default (every delayed  *)
(*          warp under gCurrDemoInput <> NULL routes to warp_special(-8)   *)
(*          or warp_special(-2), never normal warp-node lookup).           *)
(*   3. Wii VC NULL-pointer-skipping & Teleporter Wrong Warp boundary:     *)
(*      - op_area_get_warp_node_missing_null: FULL eval_funcall on         *)
(*        area.f_area_get_warp_node returns Vnullptr (Vint 0) for any      *)
(*        missing warp node id (including any id notin {0x0A,0xF3,0xF0,    *)
(*        0xF1} in JRB Area 1 or notin {0x0A,0xF0,0xF1} in JRB Area 2).    *)
(*      - op_tww_null_warpNode_stuck (level_update.c:875, pinned via       *)
(*        sub_stmt to f_initiate_delayed_warp): dereferencing              *)
(*        warpNode->node.destLevel when warpNode = NULL has NO             *)
(*        ClightBigstep execution (strictly stuck in CompCert C).          *)
(*      - op_init_mario_after_warp_null_spawnNode_stuck (level_update.c:   *)
(*        369, pinned via sub_stmt) & op_get_mario_spawn_type_null_stuck   *)
(*        (FULL eval_funcall on area.f_get_mario_spawn_type(NULL)):        *)
(*        BOTH spawnNode = NULL AND spawnNode->object = NULL (which holds  *)
(*        for JRB WARP_NODE_{WARP_FLOOR,SUCCESS,DEATH}) are strictly stuck *)
(*        in CompCert C.                                                   *)
(*      - op_warp_credits_null_entry_stuck (level_update.c:506, pinned via *)
(*        sub_stmt): dereferencing gCurrCreditsEntry->marioPos[0] when     *)
(*        gCurrCreditsEntry = NULL is strictly stuck in CompCert C.        *)
(*      - Explicitly separates standard N64/CompCert C semantics (where    *)
(*        every non-stuck JRB Area 1 warp_level entry MUST land on         *)
(*        WARP_NODE_0A) from Wii VC's non-standard NULL-load-skipping JIT. *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require level_update area jrb_script main save_file
  interaction mario debug game_init.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 0. Shared Tactics, Substatement Pinning, and Verified Struct Offsets    *)
(* ----------------------------------------------------------------------- *)

Inductive sub_stmt : statement -> statement -> Prop :=
| sub_refl   : forall s, sub_stmt s s
| sub_seq_l  : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Ssequence s1 s2)
| sub_seq_r  : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Ssequence s1 s2)
| sub_if_t   : forall s c s1 s2, sub_stmt s s1 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_if_e   : forall s c s1 s2, sub_stmt s s2 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_loop_1 : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Sloop s1 s2)
| sub_loop_2 : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Sloop s1 s2)
| sub_sw     : forall s e ls, sub_ls s ls -> sub_stmt s (Sswitch e ls)
with sub_ls : statement -> labeled_statements -> Prop :=
| sub_ls_hd  : forall s lbl st ls, sub_stmt s st -> sub_ls s (LScons lbl st ls)
| sub_ls_tl  : forall s lbl st ls, sub_ls s ls -> sub_ls s (LScons lbl st ls).

Ltac kill_out_ne :=
  match goal with
  | H : Out_normal <> Out_normal |- _ => exfalso; exact (H eq_refl)
  | H : ?x <> ?x |- _ => exfalso; exact (H eq_refl)
  end.

Ltac fast_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac solve_le :=
  repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity.

Ltac resolve_temp_lookup :=
  match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      repeat (rewrite PTree.gso in E by fast_id_neq);
      rewrite PTree.gss in E;
      injection E as <-; clear E
  end.

Ltac clean_typeof :=
  repeat match goal with
  | H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : typeof _ = Tunion _ _  |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : deref_loc (typeof _) _ _ _ _ _ |- _ => cbn [typeof] in H
  end.

Ltac inv_deref H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  end.

Ltac inv_assign H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  end.

Section Target32Helpers.
  Lemma ep_ptr64_false : Archi.ptr64 = false.
  Proof. reflexivity. Qed.

  Lemma ep_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
  Proof. vm_compute. reflexivity. Qed.

  Lemma ep_ptrofs_add_unsigned : forall o z,
      0 <= Ptrofs.unsigned o + z <= Ptrofs.max_unsigned ->
      0 <= z <= Ptrofs.max_unsigned ->
      Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr z)) = Ptrofs.unsigned o + z.
  Proof.
    intros o z Hsum Hz. unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr z Hz).
    apply Ptrofs.unsigned_repr. exact Hsum.
  Qed.

  Lemma ep_bool_val_of_bool : forall c m bv,
      bool_val (Val.of_bool c) tint m = Some bv -> bv = c.
  Proof.
    intros [] m bv H; cbn in H; injection H as <-; reflexivity.
  Qed.

  Lemma ep_sem_ge_short_int : forall a b m,
      sem_cmp Cge (Vint a) tshort (Vint b) tint m = Some (Val.of_bool (negb (Int.lt a b))).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_ne_short_short : forall a b m,
      sem_cmp Cne (Vint a) tshort (Vint b) tshort m = Some (Val.of_bool (negb (Int.eq a b))).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_ne_short_schar : forall a b m,
      sem_cmp Cne (Vint a) tshort (Vint b) tschar m = Some (Val.of_bool (negb (Int.eq a b))).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_eq_uchar_uchar : forall a b m,
      sem_cmp Ceq (Vint a) tuchar (Vint b) tuchar m = Some (Val.of_bool (Int.eq a b)).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_ne_ptr_null_ptr : forall b o ty m,
      Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = true ->
      sem_cmp Cne (Vptr b o) (tptr ty) (Vint Int.zero) (tptr tvoid) m = Some (Val.of_bool true).
  Proof.
    intros b o ty m Hvp.
    unfold sem_cmp, classify_cmp, cmp_ptr.
    rewrite ep_ptr64_false.
    unfold Val.cmpu, Val.cmpu_bool, Mem.weak_valid_pointer in *.
    rewrite Int.eq_true, Hvp. reflexivity.
  Qed.

  Lemma ep_sem_ne_null_null : forall ty m,
      sem_cmp Cne (Vint Int.zero) (tptr ty) (Vint Int.zero) (tptr tvoid) m = Some (Val.of_bool false).
  Proof.
    intros ty m.
    unfold sem_cmp, classify_cmp, cmp_ptr.
    rewrite ep_ptr64_false.
    unfold Val.cmpu, Val.cmpu_bool.
    rewrite Int.eq_true. reflexivity.
  Qed.

  Lemma ep_sem_and_uint_int : forall a b m,
      sem_and (Vint a) tuint (Vint b) tint m = Some (Vint (Int.and a b)).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_shl_int_int : forall a n,
      Int.ltu n Int.iwordsize = true ->
      sem_shl (Vint a) tint (Vint n) tint = Some (Vint (Int.shl a n)).
  Proof.
    intros a n H. unfold sem_shl, sem_shift. cbn [classify_shift]. rewrite H. reflexivity.
  Qed.

  Lemma ep_sem_notbool_int : forall a m,
      sem_notbool (Vint a) tuint m = Some (Val.of_bool (Int.eq a Int.zero)).
  Proof.
    intros a m. unfold sem_notbool, bool_val. cbn [classify_bool].
    destruct (Int.eq a Int.zero); reflexivity.
  Qed.

  Lemma ep_sem_neg_int : forall a,
      sem_neg (Vint a) tint = Some (Vint (Int.neg a)).
  Proof. intros; reflexivity. Qed.

  Lemma ep_sem_cast_int_int : forall a m,
      sem_cast (Vint a) tint tint m = Some (Vint a).
  Proof. intros; reflexivity. Qed.

  Lemma ep_vnullptr_is_zero : Vnullptr = Vint Int.zero.
  Proof. unfold Vnullptr. rewrite ep_ptr64_false. reflexivity. Qed.
End Target32Helpers.

(* Composite environments and verified offsets *)
Definition LU_CE  : composite_env := prog_comp_env level_update.prog.
Definition AR_CE  : composite_env := prog_comp_env area.prog.
Definition INT_CE : composite_env := prog_comp_env interaction.prog.

Lemma co_field_check_ok : forall ce fid ms ofs,
    match field_offset ce fid ms with
    | OK (z, Full) => Z.eqb z ofs
    | _ => false
    end = true ->
    field_offset ce fid ms = OK (ofs, Full).
Proof.
  intros ce fid ms ofs H.
  destruct (field_offset ce fid ms) as [[z [|]]|] eqn:E; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Definition WD_TYPE_OFF     : Z := 0.
Definition WD_LEVEL_OFF    : Z := 1.
Definition WD_AREA_OFF     : Z := 2.
Definition WD_NODE_OFF     : Z := 3.
Definition WD_ARG_OFF      : Z := 4.

Definition AREA_INDEX_OFF  : Z := 0.
Definition AREA_WNODES_OFF : Z := 20.

Definition OWN_NODE_OFF    : Z := 0.
Definition OWN_OBJECT_OFF  : Z := 4.
Definition OWN_NEXT_OFF    : Z := 8.
Definition WN_ID_OFF       : Z := 0.

Definition MS_ACTION_OFF   : Z := 12.

Lemma lu_warpdest_co : exists co,
    LU_CE ! level_update._WarpDest = Some co /\
    field_offset LU_CE level_update._type     (co_members co) = OK (WD_TYPE_OFF, Full) /\
    field_offset LU_CE level_update._levelNum (co_members co) = OK (WD_LEVEL_OFF, Full) /\
    field_offset LU_CE level_update._areaIdx  (co_members co) = OK (WD_AREA_OFF, Full) /\
    field_offset LU_CE level_update._nodeId   (co_members co) = OK (WD_NODE_OFF, Full) /\
    field_offset LU_CE level_update._arg      (co_members co) = OK (WD_ARG_OFF, Full).
Proof.
  assert (H : match LU_CE ! level_update._WarpDest with
              | Some co =>
                  (match field_offset LU_CE level_update._type     (co_members co) with OK (z, Full) => Z.eqb z WD_TYPE_OFF  | _ => false end) &&
                  (match field_offset LU_CE level_update._levelNum (co_members co) with OK (z, Full) => Z.eqb z WD_LEVEL_OFF | _ => false end) &&
                  (match field_offset LU_CE level_update._areaIdx  (co_members co) with OK (z, Full) => Z.eqb z WD_AREA_OFF  | _ => false end) &&
                  (match field_offset LU_CE level_update._nodeId   (co_members co) with OK (z, Full) => Z.eqb z WD_NODE_OFF  | _ => false end) &&
                  (match field_offset LU_CE level_update._arg      (co_members co) with OK (z, Full) => Z.eqb z WD_ARG_OFF   | _ => false end)
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (LU_CE ! level_update._WarpDest) as [co|] eqn:E; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as ((((H1 & H2) & H3) & H4) & H5).
  exists co. repeat split; try apply co_field_check_ok; assumption.
Qed.

Lemma lu_area_co : exists co,
    LU_CE ! level_update._Area = Some co /\
    field_offset LU_CE level_update._index (co_members co) = OK (AREA_INDEX_OFF, Full).
Proof.
  assert (H : match LU_CE ! level_update._Area with
              | Some co => match field_offset LU_CE level_update._index (co_members co) with OK (z, Full) => Z.eqb z AREA_INDEX_OFF | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (LU_CE ! level_update._Area) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma ar_area_co : exists co,
    AR_CE ! area._Area = Some co /\
    field_offset AR_CE area._warpNodes (co_members co) = OK (AREA_WNODES_OFF, Full).
Proof.
  assert (H : match AR_CE ! area._Area with
              | Some co => match field_offset AR_CE area._warpNodes (co_members co) with OK (z, Full) => Z.eqb z AREA_WNODES_OFF | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (AR_CE ! area._Area) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma ar_own_co : exists co,
    AR_CE ! area._ObjectWarpNode = Some co /\
    field_offset AR_CE area._node (co_members co) = OK (OWN_NODE_OFF, Full) /\
    field_offset AR_CE area._next (co_members co) = OK (OWN_NEXT_OFF, Full).
Proof.
  assert (H : match AR_CE ! area._ObjectWarpNode with
              | Some co =>
                  (match field_offset AR_CE area._node (co_members co) with OK (z, Full) => Z.eqb z OWN_NODE_OFF | _ => false end) &&
                  (match field_offset AR_CE area._next (co_members co) with OK (z, Full) => Z.eqb z OWN_NEXT_OFF | _ => false end)
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (AR_CE ! area._ObjectWarpNode) as [co|] eqn:E; [ | discriminate H ].
  rewrite andb_true_iff in H. destruct H as [H1 H2].
  exists co. repeat split; try apply co_field_check_ok; assumption.
Qed.

Lemma ar_wn_co : exists co,
    AR_CE ! area._WarpNode = Some co /\
    field_offset AR_CE area._id (co_members co) = OK (WN_ID_OFF, Full).
Proof.
  assert (H : match AR_CE ! area._WarpNode with
              | Some co => match field_offset AR_CE area._id (co_members co) with OK (z, Full) => Z.eqb z WN_ID_OFF | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (AR_CE ! area._WarpNode) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma int_ms_action_co : exists co,
    INT_CE ! interaction._MarioState = Some co /\
    field_offset INT_CE interaction._action (co_members co) = OK (MS_ACTION_OFF, Full).
Proof.
  assert (H : match INT_CE ! interaction._MarioState with
              | Some co => match field_offset INT_CE interaction._action (co_members co) with OK (z, Full) => Z.eqb z MS_ACTION_OFF | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (INT_CE ! interaction._MarioState) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Opaque LU_CE AR_CE INT_CE.

(* Core SM64 constants *)
Definition LEVEL_CASTLE_ID : Z := 6.
Definition LEVEL_JRB_ID    : Z := 12.
Definition WARP_NODE_0A_ID         : Z := 10.   (* 0x0A *)
Definition WARP_NODE_SUCCESS_ID    : Z := 240.  (* 0xF0 *)
Definition WARP_NODE_DEATH_ID      : Z := 241.  (* 0xF1 *)
Definition WARP_NODE_WARP_FLOOR_ID : Z := 243.  (* 0xF3 *)
Definition WARP_NODE_CREDITS_MIN_ID   : Z := 248. (* 0xF8 *)
Definition WARP_NODE_CREDITS_START_ID : Z := 248. (* 0xF8 *)
Definition WARP_NODE_CREDITS_NEXT_ID  : Z := 249. (* 0xF9 *)
Definition WARP_NODE_CREDITS_END_ID   : Z := 250. (* 0xFA *)
Definition WARP_TYPE_CHANGE_LEVEL_ID  : Z := 1.
Definition WARP_TYPE_CHANGE_AREA_ID   : Z := 2.
Definition WARP_TYPE_SAME_AREA_ID     : Z := 3.

Definition ACT_FLAG_INTANGIBLE_MASK   : Z := 4096. (* 1 << 12 = 0x1000 *)
Definition ACT_END_PEACH_CUTSCENE_ID  : Z := 6424. (* 0x1918 *)
Definition ACT_CREDITS_CUTSCENE_ID    : Z := 4889. (* 0x1319 *)
Definition ACT_END_WAVING_CUTSCENE_ID : Z := 4890. (* 0x131A *)

(* ----------------------------------------------------------------------- *)
(* 1. Exact Decode of jrb_script.v_level_jrb_entry & Area 2 Local Scripts  *)
(* ----------------------------------------------------------------------- *)

Record DecodedWarpNode : Type := mkDecodedWarpNode {
  dwn_id        : Z;
  dwn_destLevel : Z;
  dwn_destArea  : Z;
  dwn_destNode  : Z;
}.

Definition init_int32_opt (d : init_data) : option Z :=
  match d with
  | Init_int32 i => Some (Int.unsigned i)
  | _ => None
  end.

Definition init_addrof_opt (d : init_data) : option ident :=
  match d with
  | Init_addrof id _ => Some id
  | _ => None
  end.

Definition cmd_opcode (w : Z) : Z := Z.shiftr w 24.
Definition cmd_byte2  (w : Z) : Z := Z.land (Z.shiftr w 8) 255.
Definition cmd_byte3  (w : Z) : Z := Z.land w 255.
Definition cmd_byte0  (w : Z) : Z := Z.land (Z.shiftr w 24) 255.
Definition cmd_byte1  (w : Z) : Z := Z.land (Z.shiftr w 16) 255.

(* Parse a LevelScript init_data stream step-by-step by instruction byte-size (sz/4 words). *)
Fixpoint parse_jrb_script_aux (fuel : nat) (cur_area : Z) (ds : list init_data)
  : (list Z * list (Z * DecodedWarpNode) * list (Z * ident * Z) * Z * Z) :=
  (* Returns: (areas, (area, warpNode) list, (area, objBhv, bparam2) list,
               count of PAINTING_WARP_NODE (0x27), count of INSTANT_WARP (0x28)) *)
  match fuel, ds with
  | O, _ => (nil, nil, nil, 0, 0)
  | S fuel', nil => (nil, nil, nil, 0, 0)
  | S fuel', d0 :: rest =>
      match init_int32_opt d0 with
      | None => parse_jrb_script_aux fuel' cur_area rest
      | Some w0 =>
          let op := cmd_opcode w0 in
          let sz := Z.land (Z.shiftr w0 16) 255 in
          let nwords := Z.to_nat (Z.div sz 4) in
          let tail := skipn (nwords - 1) rest in
          if Z.eqb op 31 (* 0x1F = AREA *) then
            let aidx := cmd_byte2 w0 in
            let '(ars, wns, objs, npw, niw) := parse_jrb_script_aux fuel' aidx tail in
            (aidx :: ars, wns, objs, npw, niw)
          else if Z.eqb op 32 (* 0x20 = END_AREA *) then
            parse_jrb_script_aux fuel' 0 tail
          else if Z.eqb op 38 (* 0x26 = WARP_NODE *) then
            let w1 := match rest with d1 :: _ => match init_int32_opt d1 with Some z => z | None => 0 end | nil => 0 end in
            let wn := mkDecodedWarpNode (cmd_byte2 w0) (cmd_byte3 w0) (cmd_byte0 w1) (cmd_byte1 w1) in
            let '(ars, wns, objs, npw, niw) := parse_jrb_script_aux fuel' cur_area tail in
            (ars, (cur_area, wn) :: wns, objs, npw, niw)
          else if Z.eqb op 36 (* 0x24 = OBJECT_WITH_ACTS *) then
            let bp := match skipn 3 rest with db :: _ => match init_int32_opt db with Some z => z | None => 0 end | nil => 0 end in
            let bparam2 := Z.land (Z.shiftr bp 16) 255 in
            let bhv_opt := match skipn 4 rest with db :: _ => init_addrof_opt db | nil => None end in
            let '(ars, wns, objs, npw, niw) := parse_jrb_script_aux fuel' cur_area tail in
            match bhv_opt with
            | Some bhv => (ars, wns, (cur_area, bhv, bparam2) :: objs, npw, niw)
            | None => (ars, wns, objs, npw, niw)
            end
          else if Z.eqb op 39 (* 0x27 = PAINTING_WARP_NODE *) then
            let '(ars, wns, objs, npw, niw) := parse_jrb_script_aux fuel' cur_area tail in
            (ars, wns, objs, npw + 1, niw)
          else if Z.eqb op 40 (* 0x28 = INSTANT_WARP *) then
            let '(ars, wns, objs, npw, niw) := parse_jrb_script_aux fuel' cur_area tail in
            (ars, wns, objs, npw, niw + 1)
          else
            parse_jrb_script_aux fuel' cur_area tail
      end
  end.

Definition jrb_script_parsed :=
  parse_jrb_script_aux 200 0 (gvar_init jrb_script.v_level_jrb_entry).

Definition jrb_expected_warp_nodes : list (Z * DecodedWarpNode) :=
  [ (1, mkDecodedWarpNode WARP_NODE_0A_ID         LEVEL_JRB_ID    1 WARP_NODE_0A_ID);
    (1, mkDecodedWarpNode WARP_NODE_WARP_FLOOR_ID LEVEL_JRB_ID    2 WARP_NODE_0A_ID);
    (1, mkDecodedWarpNode WARP_NODE_SUCCESS_ID    LEVEL_CASTLE_ID 1 53);   (* 0x35 *)
    (1, mkDecodedWarpNode WARP_NODE_DEATH_ID      LEVEL_CASTLE_ID 1 103);  (* 0x67 *)
    (2, mkDecodedWarpNode WARP_NODE_0A_ID         LEVEL_JRB_ID    2 WARP_NODE_0A_ID);
    (2, mkDecodedWarpNode WARP_NODE_SUCCESS_ID    LEVEL_CASTLE_ID 1 53);
    (2, mkDecodedWarpNode WARP_NODE_DEATH_ID      LEVEL_CASTLE_ID 1 103) ].

Definition jrb_expected_top_objects : list (Z * ident * Z) :=
  [ (1, jrb_script._bhvSpinAirborneWarp, WARP_NODE_0A_ID);
    (2, jrb_script._bhvSwimmingWarp,     WARP_NODE_0A_ID) ].

(** **THEOREM 1a (`jrb_script_structure_verified`)**:
    Exact `vm_compute` decode of `jrb_script.v_level_jrb_entry`:
    - Exactly 2 areas (`[1; 2]`).
    - Exact 4 Area 1 `WARP_NODE`s (`0x0A -> (12,1,0x0A)`, `0xF3 -> (12,2,0x0A)`,
      `0xF0 -> (6,1,0x35)`, `0xF1 -> (6,1,0x67)`) and exact 3 Area 2 `WARP_NODE`s
      (`0x0A -> (12,2,0x0A)`, `0xF0 -> (6,1,0x35)`, `0xF1 -> (6,1,0x67)`).
    - Exact top-level warp objects: `bhvSpinAirborneWarp` (`bparam2 = 0x0A`) in
      Area 1 and `bhvSwimmingWarp` (`bparam2 = 0x0A`) in Area 2.
    - ZERO `PAINTING_WARP_NODE` (`0x27`) and ZERO `INSTANT_WARP` (`0x28`) commands. *)
Theorem jrb_script_structure_verified :
  jrb_script_parsed =
    ([1; 2], jrb_expected_warp_nodes, jrb_expected_top_objects, 0, 0).
Proof.
  vm_compute. reflexivity.
Qed.

(** **THEOREM 1b (`jrb_area2_no_return_to_area1`)**:
    No `WARP_NODE` in JRB Area 2 targets `(LEVEL_JRB, area=1)`. *)
Theorem jrb_area2_no_return_to_area1 :
  forall wn,
    In (2, wn) jrb_expected_warp_nodes ->
    ~ (wn.(dwn_destLevel) = LEVEL_JRB_ID /\ wn.(dwn_destArea) = 1).
Proof.
  intros wn Hin [Hlvl Harea].
  cbn [jrb_expected_warp_nodes In] in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]];
    inversion E; subst; try lia;
    cbn [dwn_destLevel dwn_destArea] in Hlvl, Harea;
    unfold LEVEL_JRB_ID, LEVEL_CASTLE_ID in *; lia.
Qed.

(** **THEOREM 1c (`jrb_area2_local_scripts_no_star3`)**:
    Area 2's local object scripts (`v_script_func_local_4`, `v_script_func_local_5`)
    spawn ONLY `bhvTreasureChestsShip` (`bparam2 = 0`, Star 1) and ZERO
    `bhvTreasureChestsJRB` (`STAR_INDEX_ACT_3`) or warp objects. *)
Theorem jrb_area2_local_scripts_no_star3 :
  parse_jrb_script_aux 50 2 (gvar_init jrb_script.v_script_func_local_4) =
    ([], [], [(2, jrb_script._bhvTreasureChestsShip, 0)], 0, 0) /\
  parse_jrb_script_aux 50 2 (gvar_init jrb_script.v_script_func_local_5) =
    ([], [], [], 0, 0).
Proof.
  vm_compute. split; reflexivity.
Qed.

(** **THEOREM 1d (`jrb_mario_pos_exact`)**:
    `MARIO_POS` at words `[123..125]` of `jrb_script.v_level_jrb_entry` encodes
    `area = 1`, `yaw = 90`, `pos = (-6750, 1126, 1482)`. *)
Theorem jrb_mario_pos_exact :
  nth_error (gvar_init jrb_script.v_level_jrb_entry) 123 = Some (Init_int32 (Int.repr 722206976)) /\
  nth_error (gvar_init jrb_script.v_level_jrb_entry) 124 = Some (Init_int32 (Int.repr 5957026)) /\
  nth_error (gvar_init jrb_script.v_level_jrb_entry) 125 = Some (Init_int32 (Int.repr 73795018)) /\
  (* Opcode 0x2B, sz=12, area=1 *)
  cmd_opcode 722206976 = 43 /\ cmd_byte2 722206976 = 1 /\
  (* yaw = 90, x = -6750 (0xE5A2 = 58786 = 65536 - 6750), y = 1126 (0x0466), z = 1482 (0x05CA) *)
  Z.shiftr 5957026 16 = 90 /\ Z.land 5957026 65535 = 65536 - 6750 /\
  Z.shiftr 73795018 16 = 1126 /\ Z.land 73795018 65535 = 1482.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. End Credits (sCreditsSequence[3] = credits03) & Debug Level Select   *)
(* ----------------------------------------------------------------------- *)

(* Decode all 23 struct CreditsEntry records from level_update.v_sCreditsSequence.
   Each entry has 9 init_data items:
   [Init_int8 levelNum; Init_int8 areaIndex; Init_int8 unk02; Init_int8 angle;
    Init_int16 posX; Init_int16 posY; Init_int16 posZ; Init_space 2; ptr]. *)
Fixpoint decode_credits_entries (idx : Z) (ds : list init_data)
  : list (Z * Z * Z * Z * Z * Z * Z * option ident) :=
  match ds with
  | Init_int8 lv :: Init_int8 ar :: Init_int8 u2 :: Init_int8 ang ::
    Init_int16 px :: Init_int16 py :: Init_int16 pz :: Init_space 2 :: p :: rest =>
      let sym := match p with Init_addrof id _ => Some id | _ => None end in
      (idx, Int.unsigned lv, Int.unsigned ar, Int.unsigned u2, Int.signed ang,
       Int.signed px, Int.signed py, sym)
      :: decode_credits_entries (idx + 1) rest
  | _ => nil
  end.

Definition credits_jrb_entries :=
  filter (fun e => match e with (_, lv, _, _, _, _, _, _) => Z.eqb lv LEVEL_JRB_ID end)
         (decode_credits_entries 0 (gvar_init level_update.v_sCreditsSequence)).

(** **THEOREM 2a (`credits_sequence_jrb_unique`)**:
    Across all 23 entries of `level_update.v_sCreditsSequence`, entry `#3`
    (`credits03`) is the UNIQUE `LEVEL_JRB (12)` entry, with `area = 1`,
    `unk02 = 18` (`act = 2`), `marioAngle = 22`, `posX = 3800`, `posY = -4840`. *)
Theorem credits_sequence_jrb_unique :
  List.length (decode_credits_entries 0 (gvar_init level_update.v_sCreditsSequence)) = 23%nat /\
  credits_jrb_entries = [(3, LEVEL_JRB_ID, 1, 18, 22, 3800, -4840, Some level_update._credits03)].
Proof.
  vm_compute. split; reflexivity.
Qed.

(* Syntactic write-freedom check for gDebugLevelSelect across lifted core TUs. *)
Fixpoint stmt_assigns_var (v : ident) (s : statement) : bool :=
  match s with
  | Sassign (Evar id _) _ => Pos.eqb id v
  | Ssequence s1 s2 => stmt_assigns_var v s1 || stmt_assigns_var v s2
  | Sifthenelse _ s1 s2 => stmt_assigns_var v s1 || stmt_assigns_var v s2
  | Sloop s1 s2 => stmt_assigns_var v s1 || stmt_assigns_var v s2
  | Sswitch _ ls => ls_assigns_var v ls
  | Slabel _ s1 => stmt_assigns_var v s1
  | _ => false
  end
with ls_assigns_var (v : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_assigns_var v s || ls_assigns_var v rest
  end.

Definition prog_assigns_var (v : ident) (p : Clight.program) : bool :=
  existsb (fun gd =>
    match gd with
    | (_, Gfun (Internal f)) => stmt_assigns_var v (fn_body f)
    | _ => false
    end) (prog_defs p).

(** **THEOREM 2b (`debug_level_select_init_zero_and_readonly`)**:
    `main.v_gDebugLevelSelect` is initialized to `0` (`FALSE`), and NONE of the
    8 lifted core runtime TUs (`main`, `level_update`, `area`, `mario`, `debug`,
    `game_init`, `save_file`, `interaction`) ever assigns to `gDebugLevelSelect`. *)
Theorem debug_level_select_init_zero_and_readonly :
  gvar_init main.v_gDebugLevelSelect = [Init_int8 (Int.repr 0)] /\
  prog_assigns_var main._gDebugLevelSelect main.prog = false /\
  prog_assigns_var main._gDebugLevelSelect level_update.prog = false /\
  prog_assigns_var main._gDebugLevelSelect area.prog = false /\
  prog_assigns_var main._gDebugLevelSelect mario.prog = false /\
  prog_assigns_var main._gDebugLevelSelect debug.prog = false /\
  prog_assigns_var main._gDebugLevelSelect game_init.prog = false /\
  prog_assigns_var main._gDebugLevelSelect save_file.prog = false /\
  prog_assigns_var main._gDebugLevelSelect interaction.prog = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational ClightBigstep Proofs for JRB Entry Paths                 *)
(* ----------------------------------------------------------------------- *)

(* Helper: exact post-state of sWarpDest after level_update.f_initiate_warp *)
Definition warp_dest_in_mem (m : mem) (bwd : block) (ty lvl ar nd : Z) (arg : int) : Prop :=
  Mem.load Mint8unsigned m bwd WD_TYPE_OFF  = Some (Vint (Int.zero_ext 8 (Int.repr ty))) /\
  Mem.load Mint8unsigned m bwd WD_LEVEL_OFF = Some (Vint (Int.zero_ext 8 (Int.repr lvl))) /\
  Mem.load Mint8unsigned m bwd WD_AREA_OFF  = Some (Vint (Int.zero_ext 8 (Int.repr ar))) /\
  Mem.load Mint8unsigned m bwd WD_NODE_OFF  = Some (Vint (Int.zero_ext 8 (Int.repr nd))) /\
  Mem.load Mint32        m bwd WD_ARG_OFF   = Some (Vint arg).

(* Helper: invert the 4 trailing field stores of f_initiate_warp *)
Lemma exec_initiate_warp_tail :
  forall (ge : genv) le m bwd ty destLevel destArea destNode arg t le' m' out,
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sassign (Efield (Evar level_update._sWarpDest (Tstruct level_update._WarpDest noattr))
                         level_update._levelNum tuchar)
                 (Etempvar level_update._destLevel tshort))
        (Ssequence
          (Sassign (Efield (Evar level_update._sWarpDest (Tstruct level_update._WarpDest noattr))
                           level_update._areaIdx tuchar)
                   (Etempvar level_update._destArea tshort))
          (Ssequence
            (Sassign (Efield (Evar level_update._sWarpDest (Tstruct level_update._WarpDest noattr))
                             level_update._nodeId tuchar)
                     (Etempvar level_update._destWarpNode tshort))
            (Sassign (Efield (Evar level_update._sWarpDest (Tstruct level_update._WarpDest noattr))
                             level_update._arg tuint)
                     (Etempvar level_update._arg3 tint)))))
      t le' m' out ->
    genv_cenv ge = LU_CE ->
    Genv.find_symbol ge level_update._sWarpDest = Some bwd ->
    le ! level_update._destLevel    = Some (Vint (Int.repr destLevel)) ->
    le ! level_update._destArea     = Some (Vint (Int.repr destArea)) ->
    le ! level_update._destWarpNode = Some (Vint (Int.repr destNode)) ->
    le ! level_update._arg3         = Some (Vint arg) ->
    Mem.load Mint8unsigned m bwd WD_TYPE_OFF = Some (Vint (Int.zero_ext 8 (Int.repr ty))) ->
    t = E0 /\ out = Out_normal /\
    warp_dest_in_mem m' bwd ty destLevel destArea destNode arg.
Proof.
  intros ge le m bwd ty destLevel destArea destNode arg t le' m' out
         Hx Hce Hswd Hdl Hda Hdn Harg Hty.
  destruct lu_warpdest_co as (coWD & HcoWD & _ & HfoLvl & HfoAr & HfoNd & HfoArg).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  (* Step 1: sWarpDest.levelNum = destLevel *)
  inv Hx; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end; kill_out_ne ].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._levelNum _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._levelNum _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._levelNum _ = OK _ |- _ => rewrite Hce, HfoLvl in E; injection E as <- <-; clear E end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destLevel _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with E : _ ! level_update._destLevel = Some _ |- _ =>
    first [ constr_eq E Hdl; fail 1 | rewrite Hdl in E; injection E as <-; clear E ] end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint8unsigned _ (Vptr _ _) _ = Some ?m1 |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_LEVEL_OFF in Hm; rewrite (Ptrofs.unsigned_repr 1) in Hm by lia;
    rename Hm into Hst1 end.
  (* Step 2: sWarpDest.areaIdx = destArea *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ level_update._areaIdx _) _) _) _ _ _ _ |- _ => rename H into Hx2 end.
  inv Hx2; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end; kill_out_ne ].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._areaIdx _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._areaIdx _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._areaIdx _ = OK _ |- _ => rewrite Hce, HfoAr in E; injection E as <- <-; clear E end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destArea _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    match goal with E : _ ! level_update._destArea = Some _ |- _ =>
      first [ constr_eq E Hda; fail 1 | rewrite Hda in E; injection E as <-; clear E ] end end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint8unsigned _ (Vptr _ _) _ = Some ?m2 |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_AREA_OFF in Hm; rewrite (Ptrofs.unsigned_repr 2) in Hm by lia;
    rename Hm into Hst2 end.
  (* Step 3: sWarpDest.nodeId = destWarpNode *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ level_update._nodeId _) _) _) _ _ _ _ |- _ => rename H into Hx3 end.
  inv Hx3; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end; kill_out_ne ].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._nodeId _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._nodeId _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._nodeId _ = OK _ |- _ => rewrite Hce, HfoNd in E; injection E as <- <-; clear E end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destWarpNode _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    match goal with E : _ ! level_update._destWarpNode = Some _ |- _ =>
      first [ constr_eq E Hdn; fail 1 | rewrite Hdn in E; injection E as <-; clear E ] end end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint8unsigned _ (Vptr _ _) _ = Some ?m3 |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_NODE_OFF in Hm; rewrite (Ptrofs.unsigned_repr 3) in Hm by lia;
    rename Hm into Hst3 end.
  (* Step 4: sWarpDest.arg = arg3 *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._arg _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._arg _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._arg _ = OK _ |- _ => rewrite Hce, HfoArg in E; injection E as <- <-; clear E end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._arg3 _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    match goal with E : _ ! level_update._arg3 = Some _ |- _ =>
      first [ constr_eq E Harg; fail 1 | rewrite Harg in E; injection E as <-; clear E ] end end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint32 _ (Vptr _ _) _ = Some ?m4 |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_ARG_OFF in Hm; rewrite (Ptrofs.unsigned_repr 4) in Hm by lia;
    rename Hm into Hst4 end.
  split; [ reflexivity | split; [ reflexivity | ] ].
  unfold warp_dest_in_mem, WD_TYPE_OFF, WD_LEVEL_OFF, WD_AREA_OFF, WD_NODE_OFF, WD_ARG_OFF.
  repeat split.
  - erewrite Mem.load_store_other; [ | exact Hst4 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst3 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst2 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst1 | right; left; cbn [size_chunk]; lia ].
    exact Hty.
  - erewrite Mem.load_store_other; [ | exact Hst4 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst3 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst2 | right; left; cbn [size_chunk]; lia ].
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1). cbn.
    rewrite Int.zero_ext_idem by lia. reflexivity.
  - erewrite Mem.load_store_other; [ | exact Hst4 | right; left; cbn [size_chunk]; lia ].
    erewrite Mem.load_store_other; [ | exact Hst3 | right; left; cbn [size_chunk]; lia ].
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). cbn.
    rewrite Int.zero_ext_idem by lia. reflexivity.
  - erewrite Mem.load_store_other; [ | exact Hst4 | right; left; cbn [size_chunk]; lia ].
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3). cbn.
    rewrite Int.zero_ext_idem by lia. reflexivity.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst4). reflexivity.
Qed.

(** **OPERATIONAL THEOREM 3a (`op_initiate_warp_castle_to_jrb`)**:
    FULL `ClightBigstep.eval_funcall` of `level_update.f_initiate_warp(12, 1, 10, 0)`
    from Castle (`gCurrLevelNum = 6 <> 12`): sets `sWarpDest` to
    `{ type = WARP_TYPE_CHANGE_LEVEL (1), levelNum = 12, areaIdx = 1, nodeId = 10, arg = 0 }`. *)
Theorem op_initiate_warp_castle_to_jrb :
  forall (ge : genv) m bwd blvl currLvl t m' vres,
    genv_cenv ge = LU_CE ->
    Genv.find_symbol ge level_update._sWarpDest = Some bwd ->
    Genv.find_symbol ge level_update._gCurrLevelNum = Some blvl ->
    Mem.load Mint16signed m blvl 0 = Some (Vint (Int.repr currLvl)) ->
    Int.eq (Int.repr LEVEL_JRB_ID) (Int.repr currLvl) = false ->
    eval_funcall function_entry2 ge m
      (Internal level_update.f_initiate_warp)
      [Vint (Int.repr LEVEL_JRB_ID); Vint (Int.repr 1); Vint (Int.repr WARP_NODE_0A_ID); Vint Int.zero]
      t m' vres ->
    t = E0 /\
    warp_dest_in_mem m' bwd WARP_TYPE_CHANGE_LEVEL_ID LEVEL_JRB_ID 1 WARP_NODE_0A_ID Int.zero.
Proof.
  intros ge m bwd blvl currLvl t m' vres Hce Hswd Hlvl HldLvl HneLvl Hevf.
  destruct lu_warpdest_co as (coWD & HcoWD & HfoTy & _).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [level_update.f_initiate_warp fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [level_update.f_initiate_warp fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [level_update.f_initiate_warp fn_body] in H; rename H into Hb end.
  inv Hb; [ |
    exfalso;
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv;
      [ inv Hbr; kill_out_ne
      | inv Hbr; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
        match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end;
        match goal with Hbr2 : exec_stmt _ _ _ _ _ (if ?bv2 then _ else _) _ _ _ _ |- _ =>
          destruct bv2;
          [ inv Hbr2; kill_out_ne
          | inv Hbr2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
            match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
              inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
              match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif3 end;
              match goal with Hbr3 : exec_stmt _ _ _ _ _ (if ?bv3 then _ else _) _ _ _ _ |- _ =>
                destruct bv3; inv Hbr3; kill_out_ne end end ] end ] end ].
  (* Outer if: destWarpNode (10) >= 248 is false! *)
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destWarpNode _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 248) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_ge_short_int in Hs;
    assert (Hlt10 : negb (Int.lt (Int.repr WARP_NODE_0A_ID) (Int.repr 248)) = false) by (vm_compute; reflexivity);
    rewrite Hlt10 in Hs; injection Hs as <-; clear Hs Hlt10 end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
  (* Else branch: _t'1 = gCurrLevelNum; if (destLevel != _t'1) sWarpDest.type = 1 *)
  match goal with Hel : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'1 _) _) _ _ _ _ |- _ =>
    inv Hel; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'1 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._gCurrLevelNum _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._gCurrLevelNum = Some _ |- _ => rewrite Hlvl in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc tshort _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mint16signed _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldLvl in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destLevel _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'1 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_ne_short_short, HneLvl in Hs; cbn [negb] in Hs;
    injection Hs as <-; clear Hs end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool true) in Hbv; subst end.
  (* sWarpDest.type = 1 *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._type _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._type _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._type _ = OK _ |- _ => rewrite Hce, HfoTy in E; injection E as <- <-; clear E end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint8unsigned _ (Vptr ?bb _) _ = Some ?m_ty |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_TYPE_OFF in Hm; rewrite (Ptrofs.unsigned_repr 0) in Hm by lia;
    assert (HldTy : Mem.load Mint8unsigned m_ty bb WD_TYPE_OFF =
                    Some (Vint (Int.zero_ext 8 (Int.repr WARP_TYPE_CHANGE_LEVEL_ID))))
      by (unfold WD_TYPE_OFF, WARP_TYPE_CHANGE_LEVEL_ID;
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hm); cbn;
          rewrite Int.zero_ext_idem by lia; reflexivity) end.
  (* Remaining 4 field stores via exec_initiate_warp_tail *)
  match goal with Htail : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ level_update._levelNum _) _) _) _ _ _ _ |- _ =>
    destruct (exec_initiate_warp_tail ge _ _ _ WARP_TYPE_CHANGE_LEVEL_ID
                LEVEL_JRB_ID 1 WARP_NODE_0A_ID Int.zero _ _ _ _ Htail
                Hce Hswd ltac:(solve_le) ltac:(solve_le) ltac:(solve_le) ltac:(solve_le)
                HldTy) as (Ht & _ & Hwd) end.
  subst. split; [ reflexivity | exact Hwd ].
Qed.

(** **OPERATIONAL THEOREM 3b (`op_initiate_warp_jrb_area1_to_area2`)**:
    FULL `ClightBigstep.eval_funcall` of `level_update.f_initiate_warp(12, 2, 10, 0)`
    from JRB Area 1 (`gCurrLevelNum = 12`, `gCurrentArea->index = 1`): sets
    `sWarpDest` to `{ type = WARP_TYPE_CHANGE_AREA (2), levelNum = 12, areaIdx = 2, nodeId = 10, arg = 0 }`. *)
Theorem op_initiate_warp_jrb_area1_to_area2 :
  forall (ge : genv) m bwd blvl bca ba oa t m' vres,
    genv_cenv ge = LU_CE ->
    Genv.find_symbol ge level_update._sWarpDest = Some bwd ->
    Genv.find_symbol ge level_update._gCurrLevelNum = Some blvl ->
    Genv.find_symbol ge level_update._gCurrentArea = Some bca ->
    Mem.load Mint16signed m blvl 0 = Some (Vint (Int.repr LEVEL_JRB_ID)) ->
    Mem.load Mptr m bca 0 = Some (Vptr ba oa) ->
    Mem.load Mint8signed m ba (Ptrofs.unsigned oa) = Some (Vint (Int.repr 1)) ->
    eval_funcall function_entry2 ge m
      (Internal level_update.f_initiate_warp)
      [Vint (Int.repr LEVEL_JRB_ID); Vint (Int.repr 2); Vint (Int.repr WARP_NODE_0A_ID); Vint Int.zero]
      t m' vres ->
    t = E0 /\
    warp_dest_in_mem m' bwd WARP_TYPE_CHANGE_AREA_ID LEVEL_JRB_ID 2 WARP_NODE_0A_ID Int.zero.
Proof.
  intros ge m bwd blvl bca ba oa t m' vres Hce Hswd Hlvl Hca HldLvl HldCa HldIdx Hevf.
  destruct lu_warpdest_co as (coWD & HcoWD & HfoTy & _).
  destruct lu_area_co as (coAr & HcoAr & HfoIdx).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [level_update.f_initiate_warp fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [level_update.f_initiate_warp fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [level_update.f_initiate_warp fn_body] in H; rename H into Hb end.
  inv Hb; [ |
    exfalso;
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv;
      [ inv Hbr; kill_out_ne
      | inv Hbr; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
        match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end;
        match goal with Hbr2 : exec_stmt _ _ _ _ _ (if ?bv2 then _ else _) _ _ _ _ |- _ =>
          destruct bv2;
          [ inv Hbr2; kill_out_ne
          | inv Hbr2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
            match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
              inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
              match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif3 end;
              match goal with Hbr3 : exec_stmt _ _ _ _ _ (if ?bv3 then _ else _) _ _ _ _ |- _ =>
                destruct bv3; inv Hbr3; kill_out_ne end end ] end ] end ].
  (* 10 >= 248 is false *)
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destWarpNode _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 248) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_ge_short_int in Hs;
    assert (Hlt10 : negb (Int.lt (Int.repr WARP_NODE_0A_ID) (Int.repr 248)) = false) by (vm_compute; reflexivity);
    rewrite Hlt10 in Hs; injection Hs as <-; clear Hs Hlt10 end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
  (* destLevel (12) != gCurrLevelNum (12) is false *)
  match goal with Hel : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'1 _) _) _ _ _ _ |- _ =>
    inv Hel; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'1 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._gCurrLevelNum _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._gCurrLevelNum = Some _ |- _ => rewrite Hlvl in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc tshort _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mint16signed _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldLvl in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One (Etempvar level_update._destLevel _) _ _) _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop One (Etempvar level_update._destLevel _) _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destLevel _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'1 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_ne_short_short in Hs;
    rewrite Int.eq_true in Hs; cbn [negb] in Hs;
    injection Hs as <-; clear Hs end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
  (* _t'2 = gCurrentArea; _t'3 = _t'2->index; if (destArea (2) != _t'3 (1)) sWarpDest.type = 2 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'2 _) _) _ _ _ _ |- _ =>
    inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'2 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._gCurrentArea _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._gCurrentArea = Some _ |- _ => rewrite Hca in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldCa in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'3 _) _) _ _ _ _ |- _ =>
    inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'3 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ level_update._index _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._index _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv Hd; clean_typeof;
      match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'2 _) _ |- _ =>
      inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
      resolve_temp_lookup end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with E : (genv_cenv ge) ! level_update._Area = Some _ |- _ => rewrite Hce, HcoAr in E; injection E as <-; clear E end;
    match goal with E : field_offset _ level_update._index _ = OK _ |- _ => rewrite Hce, HfoIdx in E; injection E as <- <-; clear E end;
    match goal with Hd : deref_loc tschar _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mint8signed _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; unfold AREA_INDEX_OFF in Hm;
      change (Ptrofs.repr 0) with Ptrofs.zero in Hm; rewrite Ptrofs.add_zero in Hm;
      rewrite HldIdx in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One (Etempvar level_update._destArea _) _ _) _ _) _ _ _ _ |- _ => inv Hif3 end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop One (Etempvar level_update._destArea _) _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._destArea _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'3 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_ne_short_schar in Hs;
    assert (Hne21 : negb (Int.eq (Int.repr 2) (Int.repr 1)) = true) by (vm_compute; reflexivity);
    rewrite Hne21 in Hs; injection Hs as <-; clear Hs Hne21 end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool true) in Hbv; subst end.
  (* sWarpDest.type = 2 *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ level_update._type _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._type _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end.
  match goal with E : field_offset _ level_update._type _ = OK _ |- _ => rewrite Hce, HfoTy in E; injection E as <- <-; clear E end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <-; clear Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  match goal with Hm : Mem.storev Mint8unsigned _ (Vptr ?bb _) _ = Some ?m_ty |- _ =>
    unfold Mem.storev in Hm; rewrite Ptrofs.add_zero_l in Hm;
    unfold WD_TYPE_OFF in Hm; rewrite (Ptrofs.unsigned_repr 0) in Hm by lia;
    assert (HldTy : Mem.load Mint8unsigned m_ty bb WD_TYPE_OFF =
                    Some (Vint (Int.zero_ext 8 (Int.repr WARP_TYPE_CHANGE_AREA_ID))))
      by (unfold WD_TYPE_OFF, WARP_TYPE_CHANGE_AREA_ID;
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hm); cbn;
          rewrite Int.zero_ext_idem by lia; reflexivity) end.
  match goal with Htail : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ level_update._levelNum _) _) _) _ _ _ _ |- _ =>
    destruct (exec_initiate_warp_tail ge _ _ _ WARP_TYPE_CHANGE_AREA_ID
                LEVEL_JRB_ID 2 WARP_NODE_0A_ID Int.zero _ _ _ _ Htail
                Hce Hswd ltac:(solve_le) ltac:(solve_le) ltac:(solve_le) ltac:(solve_le)
                HldTy) as (Ht & _ & Hwd) end.
  subst. split; [ reflexivity | exact Hwd ].
Qed.

(** **OPERATIONAL THEOREM 3c (`op_warp_credits_switch_intangible`)**:
    Operational `ClightBigstep.exec_stmt` of the exact `switch (sWarpDest.nodeId)`
    in `level_update.f_warp_credits` (pinned via `sub_stmt`): for every credits
    node `{0xF8 (248), 0xF9 (249), 0xFA (250)}`, `_marioAction` is bound to an
    action with `ACT_FLAG_INTANGIBLE (0x1000)` set (`Int.and act (Int.repr 4096) <> Int.zero`),
    specifically `ACT_CREDITS_CUTSCENE (4889)` for JRB `credits03` (`nodeId = 249`). *)
Definition s_warp_credits_switch : statement :=
  Ssequence
    (Sset level_update._t'22
      (Efield (Evar level_update._sWarpDest (Tstruct level_update._WarpDest noattr))
        level_update._nodeId tuchar))
    (Sswitch (Etempvar level_update._t'22 tuchar)
      (LScons (Some 248)
        (Ssequence (Sset level_update._marioAction (Econst_int (Int.repr 6424) tint)) Sbreak)
        (LScons (Some 249)
          (Ssequence (Sset level_update._marioAction (Econst_int (Int.repr 4889) tint)) Sbreak)
          (LScons (Some 250)
            (Ssequence (Sset level_update._marioAction (Econst_int (Int.repr 4890) tint)) Sbreak)
            LSnil)))).

Lemma s_warp_credits_switch_pinned :
  sub_stmt s_warp_credits_switch (fn_body level_update.f_warp_credits).
Proof.
  unfold level_update.f_warp_credits, fn_body, s_warp_credits_switch.
  apply sub_seq_l. apply sub_refl.
Qed.

Theorem op_warp_credits_switch_intangible :
  forall (ge : genv) le m bwd nid t le' m' out,
    genv_cenv ge = LU_CE ->
    Genv.find_symbol ge level_update._sWarpDest = Some bwd ->
    Mem.load Mint8unsigned m bwd WD_NODE_OFF = Some (Vint (Int.repr nid)) ->
    (nid = WARP_NODE_CREDITS_START_ID \/ nid = WARP_NODE_CREDITS_NEXT_ID \/ nid = WARP_NODE_CREDITS_END_ID) ->
    exec_stmt function_entry2 ge empty_env le m s_warp_credits_switch t le' m' out ->
    m' = m /\ out = Out_normal /\
    exists act,
      le' ! level_update._marioAction = Some (Vint act) /\
      Int.and act (Int.repr ACT_FLAG_INTANGIBLE_MASK) <> Int.zero /\
      (nid = WARP_NODE_CREDITS_NEXT_ID -> act = Int.repr ACT_CREDITS_CUTSCENE_ID).
Proof.
  intros ge le m bwd nid t le' m' out Hce Hswd HldNd Hnid Hx.
  destruct lu_warpdest_co as (coWD & HcoWD & _ & _ & _ & HfoNd & _).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  unfold s_warp_credits_switch in Hx.
  inv Hx; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'22 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ level_update._nodeId _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._nodeId _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hv : eval_expr _ _ _ _ (Evar level_update._sWarpDest _) _ |- _ =>
      inv Hv; clean_typeof;
      match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ level_update._sWarpDest = Some _ |- _ => rewrite Hswd in E; injection E as <-; clear E end;
      match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end;
    match goal with E : (genv_cenv ge) ! level_update._WarpDest = Some _ |- _ => rewrite Hce, HcoWD in E; injection E as <-; clear E end;
    match goal with E : field_offset _ level_update._nodeId _ = OK _ |- _ => rewrite Hce, HfoNd in E; injection E as <- <-; clear E end;
    match goal with Hd : deref_loc tuchar _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mint8unsigned _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; rewrite Ptrofs.add_zero_l in Hm;
      unfold WD_NODE_OFF in Hm; rewrite (Ptrofs.unsigned_repr 3) in Hm by lia;
      unfold WD_NODE_OFF in HldNd; rewrite HldNd in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'22 _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    resolve_temp_lookup end.
  match goal with Hcs : sem_switch_arg _ _ = Some _ |- _ =>
    cbn [typeof sem_switch_arg] in Hcs; injection Hcs as <-; clear Hcs end.
  destruct Hnid as [-> | [-> | ->]];
    (unfold WARP_NODE_CREDITS_START_ID, WARP_NODE_CREDITS_NEXT_ID, WARP_NODE_CREDITS_END_ID in *;
     match goal with Hsel : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
       rewrite (Int.unsigned_repr _) in Hsel by (change Int.max_unsigned with 4294967295; lia);
       cbn [select_switch select_switch_case select_switch_default seq_of_labeled_statement zeq Z.eq_dec Pos.eq_dec] in Hsel;
       inv Hsel;
       [ exfalso;
         match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) Sbreak) _ _ _ _ |- _ =>
           inv Hs;
           [ match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end; discriminate
           | match goal with Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hset end; kill_out_ne ] end
       | match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) Sbreak) _ _ _ _ |- _ =>
           inv Hs;
           [ match goal with Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hset end;
             match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
               inv Hk; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end;
             match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end
           | match goal with Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hset end; kill_out_ne ] end ] end;
     split; [ reflexivity | split; [ reflexivity | ] ];
     eexists;
     split; [ rewrite PTree.gss; reflexivity
            | split; [ intro Hzero; vm_compute in Hzero; discriminate Hzero
                     | intro E; try reflexivity; discriminate E ] ]).
Qed.

(** **OPERATIONAL THEOREM 3d (`op_mario_process_interactions_intangible_skips_loop`)**:
    Operational `ClightBigstep.exec_stmt` of the exact `if (!(m->action & ACT_FLAG_INTANGIBLE) && ...)`
    interaction-dispatch block inside `interaction.f_mario_process_interactions`
    (pinned via `sub_stmt`): whenever `Int.and act (Int.repr 4096) <> Int.zero`
    (which holds for ALL credits actions including `ACT_CREDITS_CUTSCENE`!),
    the entire interaction handler loop is skipped (`Sskip`) — ZERO handler calls
    (never invokes `interact_star_or_key`), `m' = m`, `t = E0`! *)
Definition s_process_interactions_guard : statement :=
  match fn_body interaction.f_mario_process_interactions with
  | Ssequence _ (Ssequence _ (Ssequence s_guard _)) => s_guard
  | _ => Sskip
  end.

Lemma s_process_interactions_guard_pinned :
  sub_stmt s_process_interactions_guard (fn_body interaction.f_mario_process_interactions).
Proof.
  unfold s_process_interactions_guard, interaction.f_mario_process_interactions, fn_body.
  apply sub_seq_r, sub_seq_r, sub_seq_l, sub_refl.
Qed.

Theorem op_mario_process_interactions_intangible_skips_loop :
  forall (ge : genv) le m bm om act t le' m' out,
    genv_cenv ge = INT_CE ->
    le ! interaction._m = Some (Vptr bm om) ->
    Ptrofs.unsigned om + MS_ACTION_OFF <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + MS_ACTION_OFF) = Some (Vint act) ->
    Int.and act (Int.repr ACT_FLAG_INTANGIBLE_MASK) <> Int.zero ->
    exec_stmt function_entry2 ge empty_env le m s_process_interactions_guard t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros ge le m bm om act t le' m' out Hce Hlm Hmax HldAct Hintang Hx.
  destruct int_ms_action_co as (coMS & HcoMS & HfoAct).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  unfold s_process_interactions_guard in Hx.
  cbn [interaction.f_mario_process_interactions fn_body] in Hx.
  inv Hx; [ |
    exfalso;
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'18 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
        destruct bv;
        [ inv Hbr; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
                   | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ]
        | inv Hbr; kill_out_ne ] end end ].
  (* Step 1: _t'18 = m->action *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'18 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'18 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ interaction._action _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ interaction._action _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv Hd; clean_typeof;
      match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._m _) ?v |- _ =>
      inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
      match goal with E : le ! interaction._m = Some v |- _ => rewrite Hlm in E; injection E as <- <-; clear E end end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with E : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ => rewrite Hce, HcoMS in E; injection E as <-; clear E end;
    match goal with E : field_offset _ interaction._action _ = OK _ |- _ => rewrite Hce, HfoAct in E; injection E as <- <-; clear E end;
    match goal with Hd : deref_loc tuint _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mint32 _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm;
      match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
        rewrite ep_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo); unfold MS_ACTION_OFF in *; lia) end;
      rewrite HldAct in Hm; injection Hm as <-; clear Hm end end.
  (* Step 2: if (!(_t'18 & (1 << 12))) ... else _t'4 = 0 *)
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hu : eval_expr _ _ _ _ (Eunop Onotbool _ _) _ |- _ =>
    inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hand : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Hand; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'18 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 12) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    assert (Hlt12 : Int.ltu (Int.repr 12) Int.iwordsize = true) by (vm_compute; reflexivity);
    rewrite (ep_sem_shl_int_int _ _ Hlt12) in Hs;
    assert (H4096 : Int.shl (Int.repr 1) (Int.repr 12) = Int.repr ACT_FLAG_INTANGIBLE_MASK) by (vm_compute; reflexivity);
    rewrite H4096 in Hs; injection Hs as <-; clear Hs Hlt12 H4096 end.
  match goal with Hs : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite ep_sem_and_uint_int in Hs; injection Hs as <-; clear Hs end.
  match goal with Hsn : sem_unary_operation Onotbool _ _ _ = Some _ |- _ =>
    cbn [typeof sem_unary_operation] in Hsn;
    rewrite ep_sem_notbool_int in Hsn;
    assert (Hneq0 : Int.eq (Int.and act (Int.repr ACT_FLAG_INTANGIBLE_MASK)) Int.zero = false)
      by (destruct (Int.eq (Int.and act (Int.repr ACT_FLAG_INTANGIBLE_MASK)) Int.zero) eqn:E;
          [ exfalso; apply Hintang; apply Int.same_if_eq; exact E | reflexivity ]);
    rewrite Hneq0 in Hsn; injection Hsn as <-; clear Hsn Hneq0 end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
  (* Else branch sets _t'4 = 0 *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'4 (Econst_int (Int.repr 0) _)) _ _ _ _ |- _ => inv Hs end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  (* Outer if (_t'4) { ... loop ... } else Sskip takes Sskip! *)
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar interaction._t'4 _) _ Sskip) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'4 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv;
    change (Int.repr 0) with Int.zero in Hbv;
    change (Vint Int.zero) with (Val.of_bool false) in Hbv;
    apply (ep_bool_val_of_bool false) in Hbv; subst end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  repeat split; reflexivity.
Qed.

(** **OPERATIONAL THEOREM 3e (`op_save_file_get_flags_credits_or_demo_zero`)**:
    FULL `ClightBigstep.eval_funcall` of `save_file.f_save_file_get_flags`:
    whenever `gCurrCreditsEntry <> NULL` OR `gCurrDemoInput <> NULL` (valid pointer),
    returns `Vint Int.zero`, leaves memory unchanged (`m' = m`), emits `E0`. *)
Theorem op_save_file_get_flags_credits_or_demo_zero :
  forall (ge : genv) m bcred bdemo t m' vres,
    Genv.find_symbol ge save_file._gCurrCreditsEntry = Some bcred ->
    Genv.find_symbol ge save_file._gCurrDemoInput = Some bdemo ->
    ((exists bc oc,
        Mem.load Mptr m bcred 0 = Some (Vptr bc oc) /\
        Mem.weak_valid_pointer m bc (Ptrofs.unsigned oc) = true) \/
     (Mem.load Mptr m bcred 0 = Some Vnullptr /\
      exists bd od,
        Mem.load Mptr m bdemo 0 = Some (Vptr bd od) /\
        Mem.weak_valid_pointer m bd (Ptrofs.unsigned od) = true)) ->
    eval_funcall function_entry2 ge m
      (Internal save_file.f_save_file_get_flags) nil t m' vres ->
    t = E0 /\ m' = m /\ vres = Vint Int.zero.
Proof.
  intros ge m bcred bdemo t m' vres Hsc Hsd Hcase Hevf.
  assert (Hearly : forall le0 t0 le1 m1 out1,
    exec_stmt function_entry2 ge empty_env le0 m
      (Ssequence
        (Ssequence
          (Sset save_file._t'4 (Evar save_file._gCurrCreditsEntry (tptr (Tstruct save_file._CreditsEntry noattr))))
          (Sifthenelse (Ebinop One (Etempvar save_file._t'4 (tptr (Tstruct save_file._CreditsEntry noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
            (Sset save_file._t'1 (Econst_int (Int.repr 1) tint))
            (Ssequence
              (Sset save_file._t'5 (Evar save_file._gCurrDemoInput (tptr (Tstruct save_file._DemoInput noattr))))
              (Sset save_file._t'1
                (Ecast (Ebinop One (Etempvar save_file._t'5 (tptr (Tstruct save_file._DemoInput noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool)))))
        (Sifthenelse (Etempvar save_file._t'1 tint)
          (Sreturn (Some (Econst_int (Int.repr 0) tint))) Sskip))
      t0 le1 m1 out1 ->
    t0 = E0 /\ m1 = m /\ out1 = Out_return (Some (Vint Int.zero, tint))).
  { intros le0 t0 le1 m1 out1 Hx.
    inv Hx; [ |
      exfalso;
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'4 _) _) _ _ _ _ |- _ =>
        inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
          destruct bv;
          [ inv Hbr; kill_out_ne
          | inv Hbr; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
                     | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] ] end end ].
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'4 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'4 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar save_file._gCurrCreditsEntry _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ save_file._gCurrCreditsEntry = Some _ |- _ => rewrite Hsc in E; injection E as <-; clear E end;
      match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'4 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end.
    match goal with Hca : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
      inv Hca; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_cast classify_cast] in Hsc0; injection Hsc0 as <-; clear Hsc0 end end.
    destruct Hcase as [(bc & oc & HldC & HvpC) | (HldC & bd & od & HldD & HvpD)].
    - (* gCurrCreditsEntry <> NULL *)
      match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldC in Hm; injection Hm as <-; clear Hm end.
      match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        change (Int.repr 0) with Int.zero in Hs;
        rewrite (ep_sem_ne_ptr_null_ptr _ _ _ _ HvpC) in Hs; injection Hs as <-; clear Hs end.
      match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply (ep_bool_val_of_bool true) in Hbv; subst end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'1 (Econst_int (Int.repr 1) _)) _ _ _ _ |- _ => inv Hs end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar save_file._t'1 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'1 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end.
      match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; change (Int.repr 1) with Int.one in Hbv;
        change (Vint Int.one) with (Val.of_bool true) in Hbv;
        apply (ep_bool_val_of_bool true) in Hbv; subst end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      repeat split; reflexivity.
    - (* gCurrCreditsEntry = NULL, gCurrDemoInput <> NULL *)
      rewrite ep_vnullptr_is_zero in HldC.
      match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldC in Hm; injection Hm as <-; clear Hm end.
      match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        change (Int.repr 0) with Int.zero in Hs;
        rewrite ep_sem_ne_null_null in Hs; injection Hs as <-; clear Hs end.
      match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'5 _) _) _ _ _ _ |- _ =>
        inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'5 _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Evar save_file._gCurrDemoInput _) _ |- _ =>
        inv He; clean_typeof;
        match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
        [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
        match goal with E : Genv.find_symbol _ save_file._gCurrDemoInput = Some _ |- _ => rewrite Hsd in E; injection E as <-; clear E end;
        match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
        match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
          unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldD in Hm; injection Hm as <-; clear Hm end end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'1 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hca : eval_expr _ _ _ _ (Ecast (Ebinop One _ _ _) tbool) _ |- _ =>
        inv Hca; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hc : eval_expr _ _ _ _ (Ebinop One (Etempvar save_file._t'5 _) _ _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'5 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end.
      match goal with Hca0 : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
        inv Hca0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
          inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_cast classify_cast] in Hsc0; injection Hsc0 as <-; clear Hsc0 end end.
      match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        change (Int.repr 0) with Int.zero in Hs;
        rewrite (ep_sem_ne_ptr_null_ptr _ _ _ _ HvpD) in Hs; injection Hs as <-; clear Hs end.
      match goal with Hsc1 : sem_cast _ _ tbool _ = Some _ |- _ =>
        cbn [typeof sem_cast classify_cast bool_val] in Hsc1;
        unfold Val.of_bool in Hsc1; cbn in Hsc1; injection Hsc1 as <-; clear Hsc1 end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar save_file._t'1 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'1 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end.
      match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; change (Vint Int.one) with (Val.of_bool true) in Hbv;
        apply (ep_bool_val_of_bool true) in Hbv; subst end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      repeat split; reflexivity. }
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [save_file.f_save_file_get_flags fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [save_file.f_save_file_get_flags fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [save_file.f_save_file_get_flags fn_body] in H; rename H into Hb end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [save_file.f_save_file_get_flags fn_return] in Ho; rename Ho into Hout end.
  inv Hb.
  - exfalso.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset save_file._t'4 _) _) _) _ _ _ _ |- _ =>
      destruct (Hearly _ _ _ _ _ H1) as (_ & _ & Eout); discriminate Eout end.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset save_file._t'4 _) _) _) _ _ _ _ |- _ =>
      destruct (Hearly _ _ _ _ _ H1) as (Ht & Hm & Eout) end.
    subst. cbn [outcome_result_value tuint] in Hout.
    destruct Hout as (_ & Hc). cbn [typeof sem_cast classify_cast] in Hc. injection Hc as <-.
    repeat split; reflexivity.
Qed.

(** **OPERATIONAL THEOREM 3f (`op_initiate_delayed_warp_demo_bypasses_default`)**:
    Operational `ClightBigstep.exec_stmt` of the `if (gCurrDemoInput != NULL) { ... } else { switch ... }`
    dispatch inside `level_update.f_initiate_delayed_warp` (pinned via `sub_stmt`):
    under Title-Screen Demo (`gCurrDemoInput <> NULL`), EVERY delayed warp executes
    ONLY `warp_special(-8)` (`WARP_OP_DEMO_END`) or `warp_special(-2)` (back to
    title screen), NEVER entering the `else { switch (sDelayedWarpOp) { ... default: area_get_warp_node(...) } }`! *)
Definition s_delayed_warp_demo_if : statement :=
  match fn_body level_update.f_initiate_delayed_warp with
  | Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ (Sifthenelse _ _ s_demo_if))) _) => s_demo_if
  | _ => Sskip
  end.

Lemma s_delayed_warp_demo_if_pinned :
  sub_stmt s_delayed_warp_demo_if (fn_body level_update.f_initiate_delayed_warp).
Proof.
  unfold s_delayed_warp_demo_if, level_update.f_initiate_delayed_warp, fn_body.
  apply sub_seq_r, sub_if_t, sub_seq_r, sub_seq_r, sub_if_e, sub_refl.
Qed.

Theorem op_initiate_delayed_warp_demo_bypasses_default :
  forall (ge : genv) le m bdemo bd od bop op bws fd t le' m' out,
    Genv.find_symbol ge level_update._gCurrDemoInput = Some bdemo ->
    Genv.find_symbol ge level_update._sDelayedWarpOp = Some bop ->
    Genv.find_symbol ge level_update._warp_special = Some bws ->
    Genv.find_funct ge (Vptr bws Ptrofs.zero) = Some fd ->
    Mem.load Mptr m bdemo 0 = Some (Vptr bd od) ->
    Mem.weak_valid_pointer m bd (Ptrofs.unsigned od) = true ->
    Mem.load Mint16signed m bop 0 = Some (Vint op) ->
    exec_stmt function_entry2 ge empty_env le m s_delayed_warp_demo_if t le' m' out ->
    exists vres arg,
      (arg = Int.repr (-8) \/ arg = Int.repr (-2)) /\
      eval_funcall function_entry2 ge m fd [Vint arg] t m' vres.
Proof.
  intros ge le m bdemo bd od bop op bws fd t le' m' out
         Hsd Hsop Hsws Hff HldD HvpD HldOp Hx.
  unfold s_delayed_warp_demo_if in Hx.
  cbn [level_update.f_initiate_delayed_warp fn_body] in Hx.
  inv Hx; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'5 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar level_update._gCurrDemoInput _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ level_update._gCurrDemoInput = Some _ |- _ => rewrite Hsd in E; injection E as <-; clear E end;
    match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
    match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
      unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldD in Hm; injection Hm as <-; clear Hm end end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar level_update._t'5 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hca : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
    inv Hca; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with Hsc0 : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_cast classify_cast] in Hsc0; injection Hsc0 as <-; clear Hsc0 end end.
  match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    change (Int.repr 0) with Int.zero in Hs;
    rewrite (ep_sem_ne_ptr_null_ptr _ _ _ _ HvpD) in Hs; injection Hs as <-; clear Hs end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (ep_bool_val_of_bool true) in Hbv; subst end.
  (* Inside demo THEN branch: _t'26 = sDelayedWarpOp; if (_t'26 == 16) warp_special(-8) else warp_special(-2) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'26 _) _) _ _ _ _ |- _ =>
    inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset level_update._t'26 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
    destruct bv; inv Hbr end.
  - (* warp_special(-8) *)
    match goal with Hf : eval_expr _ _ _ _ (Evar level_update._warp_special _) _ |- _ =>
      inv Hf; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ level_update._warp_special = Some _ |- _ => rewrite Hsws in E; injection E as <-; clear E end;
      match goal with Hd : deref_loc (Tfunction _ _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
    match goal with Hff0 : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
      first [ constr_eq Hff0 Hff; fail 1 | rewrite Hff in Hff0; injection Hff0 as <-; clear Hff0 ] end.
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with Hargs2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs2 end.
    match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
      inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 8) _) _ |- _ =>
      inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hsn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
      cbn [typeof sem_unary_operation] in Hsn; rewrite ep_sem_neg_int in Hsn; injection Hsn as <-; clear Hsn end.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ =>
      cbn [typeof classify_fun] in Hcf; injection Hcf as <- <- <-; clear Hcf end.
    match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite ep_sem_cast_int_int in Hsc; injection Hsc as <-; clear Hsc end.
    match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
      eexists _, (Int.repr (-8)); split; [ left; reflexivity | ];
      assert (Hneg8 : Int.neg (Int.repr 8) = Int.repr (-8)) by (vm_compute; reflexivity);
      rewrite Hneg8 in Hfc; exact Hfc end.
  - (* warp_special(-2) *)
    match goal with Hf : eval_expr _ _ _ _ (Evar level_update._warp_special _) _ |- _ =>
      inv Hf; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ level_update._warp_special = Some _ |- _ => rewrite Hsws in E; injection E as <-; clear E end;
      match goal with Hd : deref_loc (Tfunction _ _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
    match goal with Hff0 : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
      first [ constr_eq Hff0 Hff; fail 1 | rewrite Hff in Hff0; injection Hff0 as <-; clear Hff0 ] end.
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs;
      match goal with Hargs2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs2 end;
      match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
        inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
          inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Hsn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
          cbn [typeof sem_unary_operation] in Hsn; rewrite ep_sem_neg_int in Hsn; injection Hsn as <-; clear Hsn end end;
      match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ =>
        cbn [typeof classify_fun] in Hcf; injection Hcf as <- <- <-; clear Hcf end;
      match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite ep_sem_cast_int_int in Hsc; injection Hsc as <-; clear Hsc end end.
    match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
      eexists _, (Int.repr (-2)); split; [ right; reflexivity | ];
      assert (Hneg2 : Int.neg (Int.repr 2) = Int.repr (-2)) by (vm_compute; reflexivity);
      rewrite Hneg2 in Hfc; exact Hfc end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Operational area_get_warp_node & Wii VC NULL-Skipping Boundary       *)
(* ----------------------------------------------------------------------- *)

(* Inductive CompCert memory representation of gCurrentArea->warpNodes linked list *)
Inductive warp_node_list_in_mem (m : mem) : val -> list (Z * val) -> Prop :=
| wn_list_nil :
    warp_node_list_in_mem m Vnullptr nil
| wn_list_cons : forall b o nid next_v rest,
    0 <= nid <= 255 ->
    Ptrofs.unsigned o + OWN_NEXT_OFF <= Ptrofs.max_unsigned ->
    Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = true ->
    Mem.load Mint8unsigned m b (Ptrofs.unsigned o + OWN_NODE_OFF + WN_ID_OFF) = Some (Vint (Int.repr nid)) ->
    Mem.load Mptr          m b (Ptrofs.unsigned o + OWN_NEXT_OFF)             = Some next_v ->
    warp_node_list_in_mem m next_v rest ->
    warp_node_list_in_mem m (Vptr b o) ((nid, Vptr b o) :: rest).

Fixpoint assoc_warp_node (id : Z) (nodes : list (Z * val)) : val :=
  match nodes with
  | nil => Vnullptr
  | (nid, p) :: rest => if Z.eqb nid id then p else assoc_warp_node id rest
  end.

(* Inductive loop lemma for area.f_area_get_warp_node's Sloop *)
Definition s_area_get_warp_node_loop : statement :=
  match fn_body area.f_area_get_warp_node with
  | Ssequence _ (Ssequence (Ssequence _ s_loop) _) => s_loop
  | _ => Sskip
  end.

Lemma exec_area_get_warp_node_loop :
  forall (ge : genv) m nodes head_v id le t le' m' out,
    genv_cenv ge = AR_CE ->
    0 <= id <= 255 ->
    warp_node_list_in_mem m head_v nodes ->
    le ! area._id = Some (Vint (Int.repr id)) ->
    le ! area._node = Some head_v ->
    exec_stmt function_entry2 ge empty_env le m s_area_get_warp_node_loop t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    le' ! area._node = Some (assoc_warp_node id nodes).
Proof.
  intros ge m nodes.
  induction nodes as [| [nid p] rest IH];
    intros head_v id le t le' m' out Hce Hid Hmem Hlid Hlnode Hx.
  - (* Empty list: head_v = Vnullptr -> loop breaks immediately *)
    inv Hmem.
    unfold s_area_get_warp_node_loop in Hx.
    cbn [area.f_area_get_warp_node fn_body] in Hx.
    assert (Hbody_brk : forall le0 t0 le1 m1 out1,
      le0 ! area._node = Some Vnullptr ->
      exec_stmt function_entry2 ge empty_env le0 m
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset area._t'1
              (Efield (Efield (Ederef (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                      (Tstruct area._ObjectWarpNode noattr))
                              area._node (Tstruct area._WarpNode noattr))
                      area._id tuchar))
            (Sifthenelse (Ebinop Oeq (Etempvar area._t'1 tuchar) (Etempvar area._id tuchar) tint)
              Sbreak Sskip))) t0 le1 m1 out1 ->
      t0 = E0 /\ le1 = le0 /\ m1 = m /\ out1 = Out_break).
    { intros le0 t0 le1 m1 out1 Hn0 Hb0.
      assert (Hif_brk : forall t_i le_i m_i out_i,
        exec_stmt function_entry2 ge empty_env le0 m
          (Sifthenelse (Ebinop One (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
            Sskip Sbreak) t_i le_i m_i out_i ->
        t_i = E0 /\ le_i = le0 /\ m_i = m /\ out_i = Out_break).
      { intros t_i le_i m_i out_i Hif.
        inv Hif.
        match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
          inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar area._node _) ?v |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
          match goal with E : le0 ! area._node = Some v |- _ => rewrite Hn0, ep_vnullptr_is_zero in E; injection E as <-; clear E end end.
        match goal with Hca : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
          inv Hca; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
          match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
            inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
          match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
            cbn [typeof tint sem_cast classify_cast] in Hsc; injection Hsc as <-; clear Hsc end end.
        match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_binary_operation] in Hs;
          change (Int.repr 0) with Int.zero in Hs;
          rewrite ep_sem_ne_null_null in Hs; injection Hs as <-; clear Hs end.
        match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hbv; apply (ep_bool_val_of_bool false) in Hbv; subst end.
        match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
        repeat split; reflexivity. }
      inv Hb0.
      - exfalso. destruct (Hif_brk _ _ _ _ ltac:(eassumption)) as (_ & _ & _ & E). discriminate E.
      - eapply Hif_brk; eassumption. }
    inv Hx.
    + destruct (Hbody_brk _ _ _ _ _ Hlnode ltac:(eassumption)) as (Ht & Hle & Hm & Hout).
      subst.
      match goal with H : out_break_or_return Out_break _ |- _ => inv H end.
      repeat split; try reflexivity; exact Hlnode.
    + exfalso. destruct (Hbody_brk _ _ _ _ _ Hlnode ltac:(eassumption)) as (_ & _ & _ & E).
      subst. match goal with H : out_normal_or_continue Out_break |- _ => inv H end.
    + exfalso. destruct (Hbody_brk _ _ _ _ _ Hlnode ltac:(eassumption)) as (_ & _ & _ & E).
      subst. match goal with H : out_normal_or_continue Out_break |- _ => inv H end.
  - (* Cons node: head_v = Vptr b o *)
    inv Hmem.
    destruct ar_own_co as (coOWN & HcoOWN & HfoNode & HfoNext).
    destruct ar_wn_co  as (coWN  & HcoWN  & HfoId).
    assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
    unfold s_area_get_warp_node_loop in Hx.
    cbn [area.f_area_get_warp_node fn_body] in Hx.
    assert (Hbody : forall t0 le1 m1 out1,
      exec_stmt function_entry2 ge empty_env le m
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset area._t'1
              (Efield (Efield (Ederef (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                      (Tstruct area._ObjectWarpNode noattr))
                              area._node (Tstruct area._WarpNode noattr))
                      area._id tuchar))
            (Sifthenelse (Ebinop Oeq (Etempvar area._t'1 tuchar) (Etempvar area._id tuchar) tint)
              Sbreak Sskip))) t0 le1 m1 out1 ->
      t0 = E0 /\ m1 = m /\
      le1 = PTree.set area._t'1 (Vint (Int.repr nid)) le /\
      out1 = if Z.eqb nid id then Out_break else Out_normal).
    { intros t0 le1 m1 out1 Hb0.
      assert (Hif1 : forall t_i le_i m_i out_i,
        exec_stmt function_entry2 ge empty_env le m
          (Sifthenelse (Ebinop One (Etempvar area._node (tptr (Tstruct area._ObjectWarpNode noattr)))
                                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
            Sskip Sbreak) t_i le_i m_i out_i ->
        t_i = E0 /\ le_i = le /\ m_i = m /\ out_i = Out_normal).
      { intros t_i le_i m_i out_i Hif.
        inv Hif.
        match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
          inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar area._node _) ?v |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
          match goal with E : le ! area._node = Some v |- _ => rewrite Hlnode in E; injection E as <-; clear E end end.
        match goal with Hca : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
          inv Hca; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
          match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
            inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
          match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
            cbn [typeof tint sem_cast classify_cast] in Hsc; injection Hsc as <-; clear Hsc end end.
        match goal with
        | Hvp : Mem.weak_valid_pointer m _ _ = true,
          Hs  : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_binary_operation] in Hs;
          change (Int.repr 0) with Int.zero in Hs;
          rewrite (ep_sem_ne_ptr_null_ptr _ _ _ _ Hvp) in Hs; injection Hs as <-; clear Hs end.
        match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hbv; apply (ep_bool_val_of_bool true) in Hbv; subst end.
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        repeat split; reflexivity. }
      inv Hb0; [ | exfalso; destruct (Hif1 _ _ _ _ ltac:(eassumption)) as (_ & _ & _ & E); subst; kill_out_ne ].
      destruct (Hif1 _ _ _ _ ltac:(eassumption)) as (-> & -> & -> & _).
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset area._t'1 _) _) _ _ _ _ |- _ =>
        inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._t'1 _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Efield _ area._id _) _ |- _ =>
        inv He; clean_typeof;
        match goal with Hl : eval_lvalue _ _ _ _ (Efield _ area._id _) _ _ _ |- _ => inv Hl end; clean_typeof;
        match goal with Hf : eval_expr _ _ _ _ (Efield _ area._node _) _ |- _ => inv Hf; clean_typeof end;
        match goal with Hl : eval_lvalue _ _ _ _ (Efield _ area._node _) _ _ _ |- _ => inv Hl end; clean_typeof;
        match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
          inv Hd; clean_typeof;
          match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar area._node _) ?v |- _ =>
          inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
          match goal with E : le ! area._node = Some v |- _ => rewrite Hlnode in E; injection E as <- <-; clear E end end;
        match goal with Hd : deref_loc (Tstruct area._ObjectWarpNode _) _ _ _ _ _ |- _ => inv_deref Hd end;
        match goal with E : (genv_cenv ge) ! area._ObjectWarpNode = Some _ |- _ => rewrite Hce, HcoOWN in E; injection E as <-; clear E end;
        match goal with E : field_offset _ area._node _ = OK _ |- _ => rewrite Hce, HfoNode in E; injection E as <- <-; clear E end;
        match goal with Hd : deref_loc (Tstruct area._WarpNode _) _ _ _ _ _ |- _ => inv_deref Hd end;
        match goal with E : (genv_cenv ge) ! area._WarpNode = Some _ |- _ => rewrite Hce, HcoWN in E; injection E as <-; clear E end;
        match goal with E : field_offset _ area._id _ = OK _ |- _ => rewrite Hce, HfoId in E; injection E as <- <-; clear E end;
        match goal with Hd : deref_loc tuchar _ _ _ _ _ |- _ => inv_deref Hd end;
        match goal with Hm : Mem.loadv Mint8unsigned _ _ = Some _ |- _ =>
          unfold Mem.loadv in Hm; unfold OWN_NODE_OFF, WN_ID_OFF in *;
          change (Ptrofs.repr 0) with Ptrofs.zero in Hm; rewrite !Ptrofs.add_zero in Hm;
          match goal with HldN : Mem.load Mint8unsigned _ _ (_ + 0 + 0) = Some _ |- _ =>
            rewrite Z.add_0_r, Z.add_0_r in HldN; rewrite HldN in Hm; injection Hm as <-; clear Hm end end end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Hc : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar area._t'1 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar area._id _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with E : (PTree.set _ _ _) ! area._id = Some _ |- _ =>
          rewrite PTree.gso in E by fast_id_neq; rewrite Hlid in E; injection E as <-; clear E end end.
      match goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite ep_sem_eq_uchar_uchar in Hs;
        assert (Heq_iff : Int.eq (Int.repr nid) (Int.repr id) = Z.eqb nid id)
          by (unfold Int.eq; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia);
              destruct (zeq nid id) as [->|Hne]; [ rewrite Z.eqb_refl; reflexivity | apply Z.eqb_neq in Hne; rewrite Hne; reflexivity ]);
        rewrite Heq_iff in Hs; injection Hs as <-; clear Hs Heq_iff end.
      match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply ep_bool_val_of_bool in Hbv; subst end.
      destruct (Z.eqb nid id).
      - match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
        repeat split; reflexivity.
      - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        repeat split; reflexivity. }
    cbn [assoc_warp_node].
    destruct (Z.eqb nid id) eqn:Heqid.
    + (* Found! Loop breaks immediately and keeps le' ! _node = Some (Vptr b o) *)
      inv Hx.
      * destruct (Hbody _ _ _ _ ltac:(eassumption)) as (-> & -> & -> & ->).
        match goal with H : out_break_or_return Out_break _ |- _ => inv H end.
        repeat split; try reflexivity.
        rewrite PTree.gso by fast_id_neq. exact Hlnode.
      * exfalso. destruct (Hbody _ _ _ _ ltac:(eassumption)) as (_ & _ & _ & E).
        subst. match goal with H : out_normal_or_continue Out_break |- _ => inv H end.
      * exfalso. destruct (Hbody _ _ _ _ ltac:(eassumption)) as (_ & _ & _ & E).
        subst. match goal with H : out_normal_or_continue Out_break |- _ => inv H end.
    + (* Not found at this node -> advance _node = _node->next and apply IH! *)
      inv Hx.
      * exfalso. destruct (Hbody _ _ _ _ ltac:(eassumption)) as (_ & _ & _ & E).
        subst. match goal with H : out_break_or_return Out_normal _ |- _ => inv H end.
      * exfalso.
        destruct (Hbody _ _ _ _ ltac:(eassumption)) as (_ & -> & -> & _).
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._node _) _ _ _ _ |- _ => inv Hs end.
        match goal with H : out_break_or_return Out_normal _ |- _ => inv H end.
      * destruct (Hbody _ _ _ _ ltac:(eassumption)) as (-> & -> & -> & _).
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._node _) _ _ _ _ |- _ => inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Efield _ area._next _) _ |- _ =>
          inv He; clean_typeof;
          match goal with Hl : eval_lvalue _ _ _ _ (Efield _ area._next _) _ _ _ |- _ => inv Hl end; clean_typeof;
          match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
            inv Hd; clean_typeof;
            match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar area._node _) _ |- _ =>
            inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
            match goal with E : (PTree.set _ _ _) ! area._node = Some _ |- _ =>
              rewrite PTree.gso in E by fast_id_neq; rewrite Hlnode in E; injection E as <- <-; clear E end end;
          match goal with Hd : deref_loc (Tstruct area._ObjectWarpNode _) _ _ _ _ _ |- _ => inv_deref Hd end;
          match goal with E : (genv_cenv ge) ! area._ObjectWarpNode = Some _ |- _ => rewrite Hce, HcoOWN in E; injection E as <-; clear E end;
          match goal with E : field_offset _ area._next _ = OK _ |- _ => rewrite Hce, HfoNext in E; injection E as <- <-; clear E end;
          match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
          match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
            unfold Mem.loadv in Hm;
            match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
              rewrite ep_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo); unfold OWN_NEXT_OFF in *; lia) end;
            match goal with HldNx : Mem.load Mptr _ _ (_ + OWN_NEXT_OFF) = Some next_v |- _ =>
              rewrite HldNx in Hm; injection Hm as <-; clear Hm end end end.
        match goal with
        | Hwn_rest : warp_node_list_in_mem _ next_v rest,
          Hrec     : exec_stmt _ _ _ ?le_n _ (Sloop _ _) _ _ _ _ |- _ =>
          destruct (IH next_v id le_n _ _ _ _ Hce Hid Hwn_rest
                       ltac:(rewrite !PTree.gso by fast_id_neq; exact Hlid)
                       ltac:(rewrite PTree.gss; reflexivity) Hrec) as (-> & -> & -> & Hres) end.
        repeat split; try reflexivity; exact Hres.
Qed.

(** **OPERATIONAL THEOREM 4a (`op_area_get_warp_node_exact`)**:
    FULL `ClightBigstep.eval_funcall` of `area.f_area_get_warp_node(id)`:
    returns `assoc_warp_node id nodes` (`p` if `(id, p) ∈ nodes`, and
    **`Vnullptr` (`Vint Int.zero`)** if `id` is NOT in `gCurrentArea->warpNodes`!). *)
Theorem op_area_get_warp_node_exact :
  forall (ge : genv) m bca ba oa head_v nodes id t m' vres,
    genv_cenv ge = AR_CE ->
    Genv.find_symbol ge area._gCurrentArea = Some bca ->
    Mem.load Mptr m bca 0 = Some (Vptr ba oa) ->
    Ptrofs.unsigned oa + AREA_WNODES_OFF <= Ptrofs.max_unsigned ->
    Mem.load Mptr m ba (Ptrofs.unsigned oa + AREA_WNODES_OFF) = Some head_v ->
    warp_node_list_in_mem m head_v nodes ->
    0 <= id <= 255 ->
    eval_funcall function_entry2 ge m
      (Internal area.f_area_get_warp_node) [Vint (Int.repr id)] t m' vres ->
    t = E0 /\ m' = m /\ vres = assoc_warp_node id nodes.
Proof.
  intros ge m bca ba oa head_v nodes id t m' vres
         Hce Hca HldCa HmaxA HldHead Hmem Hid Hevf.
  destruct ar_area_co as (coAr & HcoAr & HfoWN).
  assert (Hpm : Ptrofs.max_unsigned = 4294967295) by exact ep_ptrofs_max_unsigned.
  assert (Hsetup_loop : forall le0 t0 le1 m1 out1,
    le0 ! area._id = Some (Vint (Int.repr id)) ->
    exec_stmt function_entry2 ge empty_env le0 m
      (Ssequence
        (Ssequence
          (Sset area._t'2 (Evar area._gCurrentArea (tptr (Tstruct area._Area noattr))))
          (Sset area._node
            (Efield (Ederef (Etempvar area._t'2 (tptr (Tstruct area._Area noattr))) (Tstruct area._Area noattr))
                    area._warpNodes (tptr (Tstruct area._ObjectWarpNode noattr)))))
        s_area_get_warp_node_loop) t0 le1 m1 out1 ->
    t0 = E0 /\ m1 = m /\ out1 = Out_normal /\
    le1 ! area._node = Some (assoc_warp_node id nodes)).
  { intros le0 t0 le1 m1 out1 Hlid Hx.
    inv Hx; [ |
      exfalso;
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset area._t'2 _) (Sset area._node _)) _ _ _ _ |- _ =>
        inv H1; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end ].
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset area._t'2 _) (Sset area._node _)) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._t'2 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar area._gCurrentArea _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ area._gCurrentArea = Some _ |- _ => rewrite Hca in E; injection E as <-; clear E end;
      match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
      match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, HldCa in Hm; injection Hm as <-; clear Hm end end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._node _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ area._warpNodes _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ area._warpNodes _) _ _ _ |- _ => inv Hl end; clean_typeof;
      match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
        inv Hd; clean_typeof;
        match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar area._t'2 _) _ |- _ =>
        inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
        resolve_temp_lookup end;
      match goal with Hd : deref_loc (Tstruct area._Area _) _ _ _ _ _ |- _ => inv_deref Hd end;
      match goal with E : (genv_cenv ge) ! area._Area = Some _ |- _ => rewrite Hce, HcoAr in E; injection E as <-; clear E end;
      match goal with E : field_offset _ area._warpNodes _ = OK _ |- _ => rewrite Hce, HfoWN in E; injection E as <- <-; clear E end;
      match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ => inv_deref Hd end;
      match goal with Hm : Mem.loadv Mptr _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm;
        match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
          rewrite ep_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo); unfold AREA_WNODES_OFF in *; lia) end;
        rewrite HldHead in Hm; injection Hm as <-; clear Hm end end.
    match goal with Hlp : exec_stmt _ _ _ ?le_lp _ s_area_get_warp_node_loop _ _ _ _ |- _ =>
      destruct (exec_area_get_warp_node_loop ge _ nodes head_v id le_lp _ _ _ _
                  Hce Hid Hmem
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hlid)
                  ltac:(rewrite PTree.gss; reflexivity) Hlp) as (-> & -> & -> & Hres);
      repeat split; try reflexivity; exact Hres end. }
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [area.f_area_get_warp_node fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [area.f_area_get_warp_node fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [area.f_area_get_warp_node fn_body] in H; rename H into Hb end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [area.f_area_get_warp_node fn_return] in Ho; rename Ho into Hout end.
  (* _node = NULL *)
  inv Hb; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset area._node _) _ _ _ _ |- _ => inv Hs end.
  (* _t'2 = gCurrentArea; _node = _t'2->warpNodes; Sloop; return _node *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset area._t'2 _) _) _) (Sreturn _)) _ _ _ _ |- _ =>
    rename H into Hb2 end.
  inv Hb2.
  - match goal with H1 : exec_stmt _ _ _ ?le_s _ (Ssequence (Ssequence (Sset area._t'2 _) _) _) _ _ _ _ |- _ =>
      destruct (Hsetup_loop le_s _ _ _ _ ltac:(solve_le) H1) as (-> & -> & _ & Hres) end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar area._node _) ?v |- _ =>
      inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
      match goal with E : _ ! area._node = Some v |- _ => rewrite Hres in E; injection E as <-; clear E end end.
    cbn [outcome_result_value] in Hout.
    destruct Hout as (_ & Hc). cbn [typeof sem_cast classify_cast] in Hc.
    (* sem_cast pointer-to-pointer preserves Vptr and Vint (including Vnullptr)! *)
    assert (Hpt : assoc_warp_node id nodes = Vnullptr \/ exists b o, assoc_warp_node id nodes = Vptr b o).
    { clear -Hmem. induction Hmem; cbn [assoc_warp_node].
      - left. reflexivity.
      - destruct (Z.eqb nid id); [ right; eexists _, _; reflexivity | exact IHHmem ]. }
    destruct Hpt as [Hnull | (b0 & o0 & Hptr)]; rewrite Hnull in Hc || rewrite Hptr in Hc.
    + rewrite ep_vnullptr_is_zero in Hc. cbn in Hc. injection Hc as <-.
      rewrite Hnull, ep_vnullptr_is_zero. repeat split; reflexivity.
    + cbn in Hc. injection Hc as <-.
      rewrite Hptr. repeat split; reflexivity.
  - exfalso.
    match goal with H1 : exec_stmt _ _ _ ?le_s _ (Ssequence (Ssequence (Sset area._t'2 _) _) _) _ _ _ _ |- _ =>
      destruct (Hsetup_loop le_s _ _ _ _ ltac:(solve_le) H1) as (_ & _ & E & _); subst; kill_out_ne end.
Qed.

(** **OPERATIONAL COROLLARY 4b (`op_area_get_warp_node_jrb_area1_missing_null`)**:
    In JRB Area 1 (warp node ids `[0x0A; 0xF3; 0xF0; 0xF1]`), ANY lookup with
    `id ∉ {10, 243, 240, 241}` operationally returns **`Vnullptr`** (`Vint Int.zero`). *)
Corollary op_area_get_warp_node_jrb_area1_missing_null :
  forall (ge : genv) m bca ba oa head_v p0A pF3 pF0 pF1 id t m' vres,
    genv_cenv ge = AR_CE ->
    Genv.find_symbol ge area._gCurrentArea = Some bca ->
    Mem.load Mptr m bca 0 = Some (Vptr ba oa) ->
    Ptrofs.unsigned oa + AREA_WNODES_OFF <= Ptrofs.max_unsigned ->
    Mem.load Mptr m ba (Ptrofs.unsigned oa + AREA_WNODES_OFF) = Some head_v ->
    warp_node_list_in_mem m head_v
      [(WARP_NODE_0A_ID, p0A); (WARP_NODE_WARP_FLOOR_ID, pF3);
       (WARP_NODE_SUCCESS_ID, pF0); (WARP_NODE_DEATH_ID, pF1)] ->
    0 <= id <= 255 ->
    id <> WARP_NODE_0A_ID ->
    id <> WARP_NODE_WARP_FLOOR_ID ->
    id <> WARP_NODE_SUCCESS_ID ->
    id <> WARP_NODE_DEATH_ID ->
    eval_funcall function_entry2 ge m
      (Internal area.f_area_get_warp_node) [Vint (Int.repr id)] t m' vres ->
    t = E0 /\ m' = m /\ vres = Vnullptr.
Proof.
  intros ge m bca ba oa head_v p0A pF3 pF0 pF1 id t m' vres
         Hce Hca HldCa HmaxA HldHead Hmem Hid H0A HF3 HF0 HF1 Hevf.
  destruct (op_area_get_warp_node_exact ge m bca ba oa head_v _ id t m' vres
              Hce Hca HldCa HmaxA HldHead Hmem Hid Hevf) as (Ht & Hm & Hv).
  cbn [assoc_warp_node] in Hv.
  assert (E1 : Z.eqb WARP_NODE_0A_ID id = false) by (apply Z.eqb_neq; congruence).
  assert (E2 : Z.eqb WARP_NODE_WARP_FLOOR_ID id = false) by (apply Z.eqb_neq; congruence).
  assert (E3 : Z.eqb WARP_NODE_SUCCESS_ID id = false) by (apply Z.eqb_neq; congruence).
  assert (E4 : Z.eqb WARP_NODE_DEATH_ID id = false) by (apply Z.eqb_neq; congruence).
  rewrite E1, E2, E3, E4 in Hv.
  repeat split; assumption.
Qed.

(* Generic ClightBigstep lemma: dereferencing a NULL tempvar is strictly stuck! *)
Lemma eval_deref_null_temp_impossible :
  forall ge e le m id ty_ptr ty_ptee v,
    le ! id = Some Vnullptr ->
    ~ eval_expr ge e le m (Ederef (Etempvar id ty_ptr) ty_ptee) v.
Proof.
  intros ge e le m id ty_ptr ty_ptee v Hnull He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    match goal with E : le ! id = Some _ |- _ =>
      rewrite Hnull, ep_vnullptr_is_zero in E; discriminate E end end.
Qed.

(** **OPERATIONAL THEOREM 4c (`op_tww_null_warpNode_stuck` — `level_update.c:875`)**:
    Teleporter Wrong Warp boundary: on the exact Clight statement
    `_t'8 = warpNode->node.destLevel` inside `level_update.f_initiate_delayed_warp`
    (pinned via `sub_stmt`), whenever `warpNode = Vnullptr` (NULL returned by
    `area_get_warp_node`), CompCert `ClightBigstep` has **NO execution**
    (strictly stuck / UB in C & N64; non-crashing stale-register reads occur
    ONLY under Wii VC's non-standard NULL-load-skipping PowerPC JIT!). *)
Definition s_tww_deref_warpNode : statement :=
  Sset level_update._t'8
    (Efield
      (Efield
        (Ederef (Etempvar level_update._warpNode (tptr (Tstruct level_update._ObjectWarpNode noattr)))
          (Tstruct level_update._ObjectWarpNode noattr))
        level_update._node (Tstruct level_update._WarpNode noattr))
      level_update._destLevel tuchar).

Lemma s_tww_deref_warpNode_pinned :
  sub_stmt s_tww_deref_warpNode (fn_body level_update.f_initiate_delayed_warp).
Proof.
  unfold s_tww_deref_warpNode, level_update.f_initiate_delayed_warp, fn_body.
  apply sub_seq_r, sub_if_t, sub_seq_r, sub_seq_r, sub_if_e, sub_seq_r, sub_if_e, sub_seq_r, sub_sw.
  apply sub_ls_tl, sub_ls_tl, sub_ls_tl, sub_ls_tl, sub_ls_tl, sub_ls_hd.
  apply sub_seq_r, sub_seq_l, sub_seq_l, sub_refl.
Qed.

(** **OPERATIONAL THEOREM 4c' (`op_music_changed_null_warpNode_stuck` — `level_update.c:569`, Site B)**:
    On the exact Clight statement `_t'16 = warpNode->node.destLevel` inside
    `level_update.f_music_changed_through_warp` (pinned via `sub_stmt`),
    whenever `warpNode = Vnullptr`, CompCert `ClightBigstep` is strictly stuck! *)
Definition s_music_deref_warpNode : statement :=
  Sset level_update._t'16
    (Efield
      (Efield
        (Ederef (Etempvar level_update._warpNode (tptr (Tstruct level_update._ObjectWarpNode noattr)))
          (Tstruct level_update._ObjectWarpNode noattr))
        level_update._node (Tstruct level_update._WarpNode noattr))
      level_update._destLevel tuchar).

Lemma s_music_deref_warpNode_pinned :
  sub_stmt s_music_deref_warpNode (fn_body level_update.f_music_changed_through_warp).
Proof.
  unfold s_music_deref_warpNode, level_update.f_music_changed_through_warp, fn_body.
  apply sub_seq_r, sub_seq_l, sub_seq_l, sub_refl.
Qed.

Theorem op_music_changed_null_warpNode_stuck :
  forall (ge : genv) e le m,
    le ! level_update._warpNode = Some Vnullptr ->
    ~ exists t le' m' out,
        exec_stmt function_entry2 ge e le m s_music_deref_warpNode t le' m' out.
Proof.
  intros ge e le m Hnull (t & le' & m' & out & Hx).
  inv Hx.
  match goal with He : eval_expr _ _ _ _ (Efield _ level_update._destLevel _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._destLevel _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hf : eval_expr _ _ _ _ (Efield _ level_update._node _) _ |- _ => inv Hf; clean_typeof end;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._node _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef (Etempvar level_update._warpNode _) _) _ |- _ =>
      exact (eval_deref_null_temp_impossible _ _ _ _ _ _ _ _ Hnull Hd) end end.
Qed.

Theorem op_tww_null_warpNode_stuck :
  forall (ge : genv) e le m,
    le ! level_update._warpNode = Some Vnullptr ->
    ~ exists t le' m' out,
        exec_stmt function_entry2 ge e le m s_tww_deref_warpNode t le' m' out.
Proof.
  intros ge e le m Hnull (t & le' & m' & out & Hx).
  inv Hx.
  match goal with He : eval_expr _ _ _ _ (Efield _ level_update._destLevel _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._destLevel _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hf : eval_expr _ _ _ _ (Efield _ level_update._node _) _ |- _ => inv Hf; clean_typeof end;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._node _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef (Etempvar level_update._warpNode _) _) _ |- _ =>
      exact (eval_deref_null_temp_impossible _ _ _ _ _ _ _ _ Hnull Hd) end end.
Qed.

(** **OPERATIONAL THEOREM 4d (`op_init_mario_after_warp_null_spawnNode_stuck` — `level_update.c:369`)**:
    On the exact statement `_t'40 = spawnNode->object` inside
    `level_update.f_init_mario_after_warp` (pinned via `sub_stmt`), whenever
    `spawnNode = Vnullptr`, CompCert `ClightBigstep` is strictly stuck! *)
Definition s_spawnNode_deref_object : statement :=
  Sset level_update._t'40
    (Efield
      (Ederef (Etempvar level_update._spawnNode (tptr (Tstruct level_update._ObjectWarpNode noattr)))
        (Tstruct level_update._ObjectWarpNode noattr))
      level_update._object (tptr (Tstruct level_update._Object noattr))).

Lemma s_spawnNode_deref_object_pinned :
  sub_stmt s_spawnNode_deref_object (fn_body level_update.f_init_mario_after_warp).
Proof.
  unfold s_spawnNode_deref_object, level_update.f_init_mario_after_warp, fn_body.
  apply sub_seq_r, sub_seq_l, sub_seq_l, sub_seq_l, sub_refl.
Qed.

Theorem op_init_mario_after_warp_null_spawnNode_stuck :
  forall (ge : genv) e le m,
    le ! level_update._spawnNode = Some Vnullptr ->
    ~ exists t le' m' out,
        exec_stmt function_entry2 ge e le m s_spawnNode_deref_object t le' m' out.
Proof.
  intros ge e le m Hnull (t & le' & m' & out & Hx).
  inv Hx.
  match goal with He : eval_expr _ _ _ _ (Efield _ level_update._object _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._object _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef (Etempvar level_update._spawnNode _) _) _ |- _ =>
      exact (eval_deref_null_temp_impossible _ _ _ _ _ _ _ _ Hnull Hd) end end.
Qed.

(** **OPERATIONAL THEOREM 4e (`op_get_mario_spawn_type_null_stuck` — `area.c:139`)**:
    FULL `ClightBigstep.eval_funcall` of `area.f_get_mario_spawn_type(NULL)`:
    when `spawnNode->object = Vnullptr` (which holds for JRB `WARP_NODE_WARP_FLOOR`,
    `WARP_NODE_SUCCESS`, `WARP_NODE_DEATH` since no warp object has those `bparam2`),
    `get_mario_spawn_type(NULL)` is strictly stuck in CompCert C! *)
Theorem op_get_mario_spawn_type_null_stuck :
  forall (ge : genv) m,
    ~ exists t m' vres,
        eval_funcall function_entry2 ge m
          (Internal area.f_get_mario_spawn_type) [Vnullptr] t m' vres.
Proof.
  intros ge m (t & m' & vres & Hevf).
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [area.f_get_mario_spawn_type fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [area.f_get_mario_spawn_type fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [area.f_get_mario_spawn_type fn_body] in H; rename H into Hb end.
  assert (Hfirst_stuck : forall le0 m_in t0 le1 m0 out0,
    le0 ! area._o = Some Vnullptr ->
    ~ exec_stmt function_entry2 ge empty_env le0 m_in
        (Sset area._t'4
          (Efield (Ederef (Etempvar area._o (tptr (Tstruct area._Object noattr))) (Tstruct area._Object noattr))
                  area._behavior (tptr tuint))) t0 le1 m0 out0).
  { intros le0 m_in t0 le1 m0 out0 Ho0 Hs. inv Hs.
    match goal with He : eval_expr _ _ _ _ (Efield _ area._behavior _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ area._behavior _) _ _ _ |- _ => inv Hl end; clean_typeof;
      match goal with Hd : eval_expr _ _ _ _ (Ederef (Etempvar area._o _) _) _ |- _ =>
        exact (eval_deref_null_temp_impossible _ _ _ _ _ _ _ _ Ho0 Hd) end end. }
  inv Hb;
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset area._t'4 _) _) _) _ _ _ _ |- _ =>
      inv H1;
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset area._t'4 _) _) _ _ _ _ |- _ =>
        inv H2; (eapply Hfirst_stuck; [ rewrite PTree.gss; reflexivity | eassumption ]) end end.
Qed.

(** **OPERATIONAL THEOREM 4f (`op_warp_credits_null_entry_stuck` — `level_update.c:506`)**:
    On the exact statement `_t'15 = gCurrCreditsEntry->marioPos[0]` inside
    `level_update.f_warp_credits` (pinned via `sub_stmt`), whenever
    `gCurrCreditsEntry = Vnullptr` (e.g. a hypothetical wrong warp with
    `nodeId >= 0xF8` outside End Credits), CompCert `ClightBigstep` is strictly stuck! *)
Definition s_warp_credits_deref_pos0 : statement :=
  Sset level_update._t'15
    (Ederef
      (Ebinop Oadd
        (Efield
          (Ederef (Etempvar level_update._t'14 (tptr (Tstruct level_update._CreditsEntry noattr)))
            (Tstruct level_update._CreditsEntry noattr))
          level_update._marioPos (tarray tshort 3))
        (Econst_int (Int.repr 0) tint) (tptr tshort))
      tshort).

Lemma s_warp_credits_deref_pos0_pinned :
  sub_stmt s_warp_credits_deref_pos0 (fn_body level_update.f_warp_credits).
Proof.
  unfold s_warp_credits_deref_pos0, level_update.f_warp_credits, fn_body.
  apply sub_seq_r, sub_seq_r, sub_seq_r, sub_seq_l, sub_seq_r, sub_seq_l, sub_refl.
Qed.

Theorem op_warp_credits_null_entry_stuck :
  forall (ge : genv) e le m,
    le ! level_update._t'14 = Some Vnullptr ->
    ~ exists t le' m' out,
        exec_stmt function_entry2 ge e le m s_warp_credits_deref_pos0 t le' m' out.
Proof.
  intros ge e le m Hnull (t & le' & m' & out & Hx).
  inv Hx.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tshort) _ _ _ |- _ => inv Hl end;
    match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Ha; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end;
    match goal with Hf : eval_expr _ _ _ _ (Efield _ level_update._marioPos _) _ |- _ => inv Hf; clean_typeof end;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ level_update._marioPos _) _ _ _ |- _ => inv Hl end; clean_typeof;
    match goal with Hd : eval_expr _ _ _ _ (Ederef (Etempvar level_update._t'14 _) _) _ |- _ =>
      exact (eval_deref_null_temp_impossible _ _ _ _ _ _ _ _ Hnull Hd) end end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Exported Master Certificate for Capstone.v                           *)
(* ----------------------------------------------------------------------- *)

Record JRBEntryPathsAndWiiVCCertificate : Prop := mkJRBEntryPathsAndWiiVCCert {
  ep_cert_jrb_script_structure :
    jrb_script_parsed = ([1; 2], jrb_expected_warp_nodes, jrb_expected_top_objects, 0, 0);
  ep_cert_area2_no_return :
    forall wn, In (2, wn) jrb_expected_warp_nodes ->
      ~ (wn.(dwn_destLevel) = LEVEL_JRB_ID /\ wn.(dwn_destArea) = 1);
  ep_cert_area2_no_star3 :
    parse_jrb_script_aux 50 2 (gvar_init jrb_script.v_script_func_local_4) =
      ([], [], [(2, jrb_script._bhvTreasureChestsShip, 0)], 0, 0) /\
    parse_jrb_script_aux 50 2 (gvar_init jrb_script.v_script_func_local_5) =
      ([], [], [], 0, 0);
  ep_cert_mario_pos :
    nth_error (gvar_init jrb_script.v_level_jrb_entry) 123 = Some (Init_int32 (Int.repr 722206976)) /\
    nth_error (gvar_init jrb_script.v_level_jrb_entry) 124 = Some (Init_int32 (Int.repr 5957026)) /\
    nth_error (gvar_init jrb_script.v_level_jrb_entry) 125 = Some (Init_int32 (Int.repr 73795018));
  ep_cert_credits_jrb_unique :
    List.length (decode_credits_entries 0 (gvar_init level_update.v_sCreditsSequence)) = 23%nat /\
    credits_jrb_entries = [(3, LEVEL_JRB_ID, 1, 18, 22, 3800, -4840, Some level_update._credits03)];
  ep_cert_debug_level_select_readonly :
    gvar_init main.v_gDebugLevelSelect = [Init_int8 (Int.repr 0)] /\
    prog_assigns_var main._gDebugLevelSelect main.prog = false /\
    prog_assigns_var main._gDebugLevelSelect level_update.prog = false /\
    prog_assigns_var main._gDebugLevelSelect area.prog = false /\
    prog_assigns_var main._gDebugLevelSelect mario.prog = false /\
    prog_assigns_var main._gDebugLevelSelect debug.prog = false /\
    prog_assigns_var main._gDebugLevelSelect game_init.prog = false /\
    prog_assigns_var main._gDebugLevelSelect save_file.prog = false /\
    prog_assigns_var main._gDebugLevelSelect interaction.prog = false;
  ep_cert_tww_pinned :
    sub_stmt s_tww_deref_warpNode (fn_body level_update.f_initiate_delayed_warp);
  ep_cert_music_pinned :
    sub_stmt s_music_deref_warpNode (fn_body level_update.f_music_changed_through_warp);
  ep_cert_spawnNode_pinned :
    sub_stmt s_spawnNode_deref_object (fn_body level_update.f_init_mario_after_warp);
  ep_cert_credits_deref_pinned :
    sub_stmt s_warp_credits_deref_pos0 (fn_body level_update.f_warp_credits);
  ep_cert_tww_null_stuck :
    forall ge e le m, le ! level_update._warpNode = Some Vnullptr ->
      ~ exists t le' m' out, exec_stmt function_entry2 ge e le m s_tww_deref_warpNode t le' m' out;
  ep_cert_music_null_stuck :
    forall ge e le m, le ! level_update._warpNode = Some Vnullptr ->
      ~ exists t le' m' out, exec_stmt function_entry2 ge e le m s_music_deref_warpNode t le' m' out;
  ep_cert_spawnNode_null_stuck :
    forall ge e le m, le ! level_update._spawnNode = Some Vnullptr ->
      ~ exists t le' m' out, exec_stmt function_entry2 ge e le m s_spawnNode_deref_object t le' m' out;
  ep_cert_spawn_type_null_stuck :
    forall ge m,
      ~ exists t m' vres,
          eval_funcall function_entry2 ge m (Internal area.f_get_mario_spawn_type) [Vnullptr] t m' vres;
  ep_cert_credits_null_entry_stuck :
    forall ge e le m, le ! level_update._t'14 = Some Vnullptr ->
      ~ exists t le' m' out, exec_stmt function_entry2 ge e le m s_warp_credits_deref_pos0 t le' m' out;
  ep_cert_intangible_skips_interactions :
    forall ge le m bm om act t le' m' out,
      genv_cenv ge = INT_CE ->
      le ! interaction._m = Some (Vptr bm om) ->
      Ptrofs.unsigned om + MS_ACTION_OFF <= Ptrofs.max_unsigned ->
      Mem.load Mint32 m bm (Ptrofs.unsigned om + MS_ACTION_OFF) = Some (Vint act) ->
      Int.and act (Int.repr ACT_FLAG_INTANGIBLE_MASK) <> Int.zero ->
      exec_stmt function_entry2 ge empty_env le m s_process_interactions_guard t le' m' out ->
      t = E0 /\ m' = m /\ out = Out_normal;
}.

Theorem jrb_entry_paths_and_wiivc_certified : JRBEntryPathsAndWiiVCCertificate.
Proof.
  refine (mkJRBEntryPathsAndWiiVCCert
    jrb_script_structure_verified
    jrb_area2_no_return_to_area1
    jrb_area2_local_scripts_no_star3
    _
    credits_sequence_jrb_unique
    debug_level_select_init_zero_and_readonly
    s_tww_deref_warpNode_pinned
    s_music_deref_warpNode_pinned
    s_spawnNode_deref_object_pinned
    s_warp_credits_deref_pos0_pinned
    op_tww_null_warpNode_stuck
    op_music_changed_null_warpNode_stuck
    op_init_mario_after_warp_null_spawnNode_stuck
    op_get_mario_spawn_type_null_stuck
    op_warp_credits_null_entry_stuck
    op_mario_process_interactions_intangible_skips_loop).
  destruct jrb_mario_pos_exact as (H1 & H2 & H3 & _).
  exact (conj H1 (conj H2 H3)).
Qed.
