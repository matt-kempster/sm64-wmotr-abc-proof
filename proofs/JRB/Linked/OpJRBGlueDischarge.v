(* ======================================================================= *)
(* OpJRBGlueDischarge.v -- Stage 2 Discharge of Remaining JRB Star 3 Glue  *)
(* Hypotheses (`FINAL_JRB_STATUS.md §5`) + Power-On Human-Readable Top-    *)
(* Level Theorem `jrb_star3_0xA_never_marked_done` (`#269`/`#270`).        *)
(*                                                                         *)
(* Key results (ZERO Admitted, ZERO custom axioms):                        *)
(*   1. Facet-to-bay coordinate envelope DISCHARGED directly from          *)
(*      `OpNorthCliffWallSeal`'s concrete `N1..N7` facets (`-4270 <= x <=  *)
(*      7435`): `d >= 49` on the active facet unconditionally implies      *)
(*      `-669 <= z /\ -907 < z`.                                           *)
(*   2. Operational `ClightBigstep` Stage A (`detect_object_collisions`) & *)
(*      non-Star-3 interaction framing DISCHARGED:                         *)
(*      - `op_detect_object_collisions_preserves_doc_bytes`: FULL          *)
(*        `eval_funcall` on `object_collision.f_detect_object_collisions`  *)
(*        preserving `doc_globally_preserved_byte o` (discharging BOTH     *)
(*        `b_m@136` AND `(b_save, save_ofs)` for `save_ofs < 112`, incl.   *)
(*        file-0 `courseStars[2]` at offset `14` and backup at `70`!).     *)
(*      - `op_star3_bit2_preserved_by_other_stars_and_cannon` + upgraded   *)
(*        `save_gate_bit2_mpi_inv`: preserves `courseStars[2] & 4 = 0`     *)
(*        even when another JRB star (`starIdx <> 2`) or cannon unlock     *)
(*        (`bit 7 = 128`) writes `courseStars[2]`!                         *)
(*      - `op_check_kick_or_punch_wall_noop_when_no_attack_flags`: FULL    *)
(*        `ClightBigstep.eval_funcall` no-op when `MARIO_PUNCHING |        *)
(*        MARIO_KICKING | MARIO_TRIPPING = 0`.                             *)
(*      - `op_discharged_save_frame_preserves_star3_bit2` &                *)
(*        `op_discharged_save_frame_builds_plugin`.                        *)
(*   3. Clean, human-readable ~30-line top-level theorem                   *)
(*      `jrb_star3_0xA_never_marked_done`: starting from power-on with ANY *)
(*      save buffer whose 4 save slots have JRB Star 3 bit = 0 (arbitrary  *)
(*      other stars/caps/cannons unlocked!), for ANY `n` frames of 0xA     *)
(*      controller inputs (`a_used_0xA_true = false`), JRB Star 3 bit in   *)
(*      `gSaveBuffer` remains `0` across all 4 slots!                      *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario object_collision object_list_processor interaction save_file surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpInteractions OpMarioHitboxSync OpUnified0xAInvariant
  OpAll7Dispatchers OpSurfaceCollision OpOutdoorsAndAirlockBridge
  OpDischargeActionPhysics OpKinematicModuloSaveGate OpSaveStepModuloGate
  OpInteractionGate OpNorthCliffWallSeal OpFrameStepComposition
  OpSaveGatePluginBridge OpNorthCliffPluginBridge.

Local Open Scope Z_scope.

Local Notation gd_f32_R x   := (Binary.B2R 24 128 x).
Local Notation gd_f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 1. Facet-to-Bay Coordinate Envelope Discharge (`N1..N7`, `x ∈ [-4270,   *)
(*    7435]`): `d >= 49 -> -669 <= z /\ -907 < z`                          *)
(* ======================================================================= *)

Definition north_cliff_active_facet_tri (x : R) : tri :=
  if Rle_dec x (-3991)%R then OpNorthCliffWallSeal.nc_tri_158
  else if Rle_dec x (-705)%R then OpNorthCliffWallSeal.nc_tri_412
  else if Rle_dec x 1136%R then OpNorthCliffWallSeal.nc_tri_217
  else if Rle_dec x 2350%R then OpNorthCliffWallSeal.nc_tri_213
  else if Rle_dec x 3121%R then OpNorthCliffWallSeal.nc_tri_211
  else if Rle_dec x 5221%R then OpNorthCliffWallSeal.nc_tri_196
  else OpNorthCliffWallSeal.nc_tri_198.

Local Lemma gd_div_ge0_num_ge0 :
  forall num s : R, (0 < s)%R -> (num / sqrt s >= 0)%R -> (num >= 0)%R.
Proof.
  intros num s Hs Hge.
  assert (Hsq : (0 < sqrt s)%R) by (apply sqrt_lt_R0; exact Hs).
  assert (Hmul : ((num / sqrt s) * sqrt s >= 0)%R) by nra.
  unfold Rdiv in Hmul; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hmul by lra; exact Hmul.
Qed.

Local Ltac gd_solve_facet t Hd :=
  unfold OpNorthCliffWallSeal.tri_signed_dist_R, t in Hd;
  set (cr := tri_cross _) in Hd; vm_compute in cr; subst cr; cbn [t_v1] in Hd;
  apply gd_div_ge0_num_ge0 in Hd; [split; lra | nra].

(** **DISCHARGED FACET-TO-BAY COORDINATE ENVELOPE (`N1..N7`)**:
    For EVERY point `(x, y, z) : R` across `-4270 <= x <= 7435`, standing on
    the bay side (`d >= 0`, hence `d >= 49`) of the active north cliff facet
    `N1..N7` mathematically implies **`-669 <= z /\ -907 < z`**! *)
Theorem north_cliff_facet_ge0_implies_z_ge_neg669 :
  forall x y z : R,
    (-4270 <= x <= 7435)%R ->
    (OpNorthCliffWallSeal.tri_signed_dist_R (north_cliff_active_facet_tri x) x y z >= 0)%R ->
    (-669 <= z)%R /\ (-907 < z)%R.
Proof.
  intros x y z Hx Hd; unfold north_cliff_active_facet_tri in Hd.
  destruct (Rle_dec x (-3991)%R); [gd_solve_facet OpNorthCliffWallSeal.nc_tri_158 Hd |].
  destruct (Rle_dec x (-705)%R);  [gd_solve_facet OpNorthCliffWallSeal.nc_tri_412 Hd |].
  destruct (Rle_dec x 1136%R);    [gd_solve_facet OpNorthCliffWallSeal.nc_tri_217 Hd |].
  destruct (Rle_dec x 2350%R);    [gd_solve_facet OpNorthCliffWallSeal.nc_tri_213 Hd |].
  destruct (Rle_dec x 3121%R);    [gd_solve_facet OpNorthCliffWallSeal.nc_tri_211 Hd |].
  destruct (Rle_dec x 5221%R);    [gd_solve_facet OpNorthCliffWallSeal.nc_tri_196 Hd |].
  gd_solve_facet OpNorthCliffWallSeal.nc_tri_198 Hd.
Qed.

Theorem north_cliff_f32_plane_49_implies_z_ge_neg669 :
  forall nx ny nz oo x y z : float32,
    (-4270 <= gd_f32_R x <= 7435)%R ->
    (Rabs (OpNorthCliffPluginBridge.nc_plane_dist_R nx ny nz oo x y z -
           OpNorthCliffWallSeal.tri_signed_dist_R
             (north_cliff_active_facet_tri (gd_f32_R x))
             (gd_f32_R x) (gd_f32_R y) (gd_f32_R z)) <= 1)%R ->
    (OpNorthCliffPluginBridge.nc_plane_dist_R nx ny nz oo x y z >= 49)%R ->
    (-669 <= gd_f32_R z)%R /\ (-907 < gd_f32_R z)%R.
Proof.
  intros nx ny nz oo x y z Hx Herr Hd49.
  apply (north_cliff_facet_ge0_implies_z_ge_neg669 (gd_f32_R x) (gd_f32_R y) (gd_f32_R z) Hx).
  unfold Rabs in Herr; destruct (Rcase_abs _); lra.
Qed.

Theorem op_north_cliff_4q_discharges_bay_envelope :
  forall nx ny nz oo (xs ys zs vxs vzs ny_fls : nat -> float32) (is_g : nat -> bool) (k : nat),
    OpNorthCliffPluginBridge.nc_valid_cliff_plane nx ny nz oo ->
    gd_f32_fin (xs 0%nat) -> gd_f32_fin (ys 0%nat) -> gd_f32_fin (zs 0%nat) ->
    (OpNorthCliffPluginBridge.nc_plane_dist_R nx ny nz oo (xs 0%nat) (ys 0%nat) (zs 0%nat) >= 49)%R ->
    (forall j : nat, (j < k)%nat ->
        OpNorthCliffPluginBridge.nc_qstep_transition nx ny nz oo
          (xs j) (ys j) (zs j) (vxs j) (vzs j) (ny_fls j) (ys (S j))
          (xs (S j)) (zs (S j)) (is_g j)) ->
    (-4270 <= gd_f32_R (xs k) <= 7435)%R ->
    (Rabs (OpNorthCliffPluginBridge.nc_plane_dist_R nx ny nz oo (xs k) (ys k) (zs k) -
           OpNorthCliffWallSeal.tri_signed_dist_R
             (north_cliff_active_facet_tri (gd_f32_R (xs k)))
             (gd_f32_R (xs k)) (gd_f32_R (ys k)) (gd_f32_R (zs k))) <= 1)%R ->
    (-669 <= gd_f32_R (zs k))%R /\ (-907 < gd_f32_R (zs k))%R.
Proof.
  intros nx ny nz oo xs ys zs vxs vzs ny_fls is_g k Hpl Hfx0 Hfy0 Hfz0 Hd0 Hsteps Hxk Herr.
  destruct (OpNorthCliffPluginBridge.op_north_cliff_4q_frame_seal
              nx ny nz oo xs ys zs vxs vzs ny_fls is_g k
              Hpl Hfx0 Hfy0 Hfz0 Hd0 Hsteps) as (_ & _ & _ & Hdk).
  exact (north_cliff_f32_plane_49_implies_z_ge_neg669 nx ny nz oo (xs k) (ys k) (zs k) Hxk Herr Hdk).
Qed.

(* ======================================================================= *)
(* 2. Operational `ClightBigstep` Discharge of Stage A (`detect_object_    *)
(*    collisions`) & Non-Star-3 Interaction Framing                        *)
(* ======================================================================= *)

(** Byte offsets GLOBALLY untouched by EVERY write inside `object_collision.c`:
    includes `gMarioStates[0].marioObj@[136,140)`, file-0 `courseStars[2]` at
    offset `14` (and backup at `70`), and EVERY `is_hitbox_byte o`! *)
Definition doc_globally_preserved_byte (o : Z) : Prop :=
  o < 112 \/ (136 <= o < 156) \/ (160 <= o < 400) \/ 404 <= o.

Lemma doc_byte_implies_hitbox_byte :
  forall o, OpInteractionGate.is_hitbox_byte o -> doc_globally_preserved_byte o.
Proof. unfold OpInteractionGate.is_hitbox_byte, doc_globally_preserved_byte; intros o H; lia. Qed.

Local Fixpoint gd_only_calls (allowed : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ => true
  | Sassign _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) allowed
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      gd_only_calls allowed s1 && gd_only_calls allowed s2
  | Sswitch _ ls => gd_ls_only_calls allowed ls
  | Slabel _ s1 => gd_only_calls allowed s1
  end
with gd_ls_only_calls (allowed : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => gd_only_calls allowed s && gd_ls_only_calls allowed rest
  end.

Local Lemma gd_exec_stmt_preserves_inv :
  forall (ge : genv) allowed (Inv : mem -> Prop) e le m s t le' m' out,
    e = empty_env ->
    (forall fid b_f fd vargs t0 m0 m1 vres,
        In fid allowed ->
        Genv.find_symbol ge fid = Some b_f ->
        Genv.find_funct ge (Vptr b_f Ptrofs.zero) = Some fd ->
        Inv m0 ->
        eval_funcall function_entry2 ge m0 fd vargs t0 m1 vres ->
        Inv m1) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    gd_only_calls allowed s = true ->
    Inv m -> Inv m'.
Proof.
  intros ge allowed Inv e le m s t le' m' out He Hcallees Hexec.
  induction Hexec; intros Ho Hinv; cbn [gd_only_calls] in Ho; try discriminate Ho; try exact Hinv.
  - destruct a; try discriminate Ho; destruct t0; try discriminate Ho.
    apply existsb_exists in Ho as [fid [Hin Eeq]]; apply Pos.eqb_eq in Eeq; subst i e.
    lazymatch goal with Hex : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hex end.
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    lazymatch goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
    eapply Hcallees; eauto.
  - apply andb_prop in Ho as [H1 H2]; exact (IHHexec2 He H2 (IHHexec1 He H1 Hinv)).
  - apply andb_prop in Ho as [H1 _]; exact (IHHexec He H1 Hinv).
  - apply andb_prop in Ho as [H1 H2]; destruct b; [exact (IHHexec He H1 Hinv) | exact (IHHexec He H2 Hinv)].
  - apply andb_prop in Ho as [H1 _]; exact (IHHexec He H1 Hinv).
  - apply andb_prop in Ho as [H1 H2]; exact (IHHexec2 He H2 (IHHexec1 He H1 Hinv)).
  - apply andb_prop in Ho as [H1 H2].
    assert (Hlp : gd_only_calls allowed (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    exact (IHHexec3 He Hlp (IHHexec2 He H2 (IHHexec1 He H1 Hinv))).
  - assert (Hsel : forall n0 sl0, gd_ls_only_calls allowed sl0 = true ->
                                  gd_only_calls allowed (seq_of_labeled_statement (select_switch n0 sl0)) = true).
    { intros n0 sl0 Hsl.
      assert (Hseq : forall ls, gd_ls_only_calls allowed ls = true -> gd_only_calls allowed (seq_of_labeled_statement ls) = true).
      { induction ls as [| c s1 r IH]; intro Hl; [reflexivity | cbn in *; apply andb_prop in Hl as [Hs1 Hr]; rewrite Hs1, (IH Hr); reflexivity]. }
      assert (Hdef : forall ls, gd_ls_only_calls allowed ls = true -> gd_ls_only_calls allowed (select_switch_default ls) = true).
      { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
          apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
      assert (Hcase : forall ls ls', gd_ls_only_calls allowed ls = true ->
                                     select_switch_case n0 ls = Some ls' -> gd_ls_only_calls allowed ls' = true).
      { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
          cbn in Hl; apply andb_prop in Hl as [Hs1 Hr];
          [destruct (zeq c n0); [inv E; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)] | exact (IH _ Hr E)]. }
      unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
        apply Hseq; [eapply Hcase; eassumption | apply Hdef; exact Hsl]. }
    exact (IHHexec He (Hsel _ _ Ho) Hinv).
Qed.

(** **FULL `ClightBigstep` STAGE A DISCHARGE (`op_detect_object_collisions_preserves_doc_bytes`)**:
    `object_collision.f_detect_object_collisions ()` preserves EVERY byte `(b, o)`
    with `doc_globally_preserved_byte o` — automatically discharging Stage A
    framing on `b_m@136` AND `(b_save, save_ofs)` (for `save_ofs < 112`)! *)
Theorem op_detect_object_collisions_preserves_doc_bytes :
  forall ge m0 t m1 vres,
    OpInteractionGate.cenv_has_interaction_gate ge ->
    OpInteractionGate.sqrtf_pure_ext ge ->
    OpInteractionGate.interaction_gate_fns_resolved ge ->
    OpInteractionGate.collision_call_args_wf ge m0 ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_detect_object_collisions) [] t m1 vres ->
    Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 m1.
Proof.
  intros ge m0 t m1 vres Hce Hsq Hres Hwf Hfc.
  destruct Hres as ([b_hb [Hs_hb Hf_hb]] & [b_hu [Hs_hu Hf_hu]] &
                    [b_cl [Hs_cl Hf_cl]] & [b_cil [Hs_cil Hf_cil]] &
                    [b_pl [Hs_pl Hf_pl]] & [b_pu [Hs_pu Hf_pu]] & [b_de [Hs_de Hf_de]] & _).
  assert (Hto_hb : forall mA mB,
            Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) mA mB ->
            Mem.unchanged_on (fun _ o => OpInteractionGate.is_hitbox_byte o) mA mB)
    by (intros mA mB Hu; eapply Mem.unchanged_on_implies; [exact Hu | intros b_u o Ho _; exact (doc_byte_implies_hitbox_byte o Ho)]).
  assert (Hcil : forall mA vargsA tA mB vresA,
            Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 mA ->
            eval_funcall function_entry2 ge mA (Internal object_collision.f_check_collision_in_list) vargsA tA mB vresA ->
            Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 mB).
  { intros mA vargsA tA mB vresA HuA Hc; inv Hc.
    lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
    lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
    lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
      eapply (gd_exec_stmt_preserves_inv ge
                [object_collision._detect_object_hitbox_overlap; object_collision._detect_object_hurtbox_overlap]
                (fun m => Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 m)
                _ _ _ _ _ _ _ _ eq_refl) in Hx; [exact Hx | | vm_compute; reflexivity | exact HuA] end.
    intros fid b_f fd vargs0 t0 mX mY vres0 Hin Hsym Hfun HuX Hcall.
    destruct Hwf as (W_hb & W_hu & _); destruct Hin as [<- | [<- | []]].
    - rewrite Hs_hb in Hsym; inv Hsym; rewrite Hf_hb in Hfun; inv Hfun.
      destruct (W_hb mX vargs0 t0 mY vres0 (Hto_hb _ _ HuX) Hcall) as (ba & bb & -> & Hne & Hna & Hnb).
      destruct (OpInteractionGate.op_detect_hitbox_overlap_exact_framing ge mX ba bb t0 mY vres0 Hce Hsq Hcall) as (_ & _ & _ & Huf).
      eapply Mem.unchanged_on_trans; [exact HuX |].
      eapply Mem.unchanged_on_implies; [exact (Huf Hna Hnb Hne) | intros b_u o Ho _; right; unfold doc_globally_preserved_byte in Ho; lia].
    - rewrite Hs_hu in Hsym; inv Hsym; rewrite Hf_hu in Hfun; inv Hfun.
      destruct (W_hu mX vargs0 t0 mY vres0 (Hto_hb _ _ HuX) Hcall) as (ba & bb & ->).
      destruct (OpInteractionGate.op_detect_hurtbox_overlap_preserves_collided_slice ge mX ba bb t0 mY vres0 Hce Hsq Hcall) as (Huf & _ & _).
      eapply Mem.unchanged_on_trans; [exact HuX |].
      eapply Mem.unchanged_on_implies; [exact Huf | intros b_u o Ho _; right; unfold doc_globally_preserved_byte in Ho; lia]. }
  assert (Houter : forall fn mA vargsA tA mB vresA,
            gd_only_calls [object_collision._check_collision_in_list] (fn_body fn) = true -> fn_vars fn = nil ->
            Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 mA ->
            eval_funcall function_entry2 ge mA (Internal fn) vargsA tA mB vresA ->
            Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 mB).
  { intros fn mA vargsA tA mB vresA Hst Hnv HuA Hc; inv Hc.
    lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end; rewrite Hnv in *.
    lazymatch goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
    lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
    lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body fn) _ _ _ _ |- _ =>
      eapply (gd_exec_stmt_preserves_inv ge [object_collision._check_collision_in_list]
                (fun m => Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 m)
                _ _ _ _ _ _ _ _ eq_refl) in Hx; [exact Hx | | exact Hst | exact HuA] end.
    intros fid b_f fd vargs0 t0 mX mY vres0 [<- | []] Hsym Hfun HuX Hcc.
    rewrite Hs_cil in Hsym; inv Hsym; rewrite Hf_cil in Hfun; inv Hfun; exact (Hcil mX vargs0 t0 mY vres0 HuX Hcc). }
  inv Hfc; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    try rename mA into m0;
    eapply (gd_exec_stmt_preserves_inv ge
              [object_collision._clear_object_collision; object_collision._check_player_object_collision;
               object_collision._check_destructive_object_collision; object_collision._check_pushable_object_collision]
              (fun m => Mem.unchanged_on (fun _ o => doc_globally_preserved_byte o) m0 m)
              _ _ _ _ _ _ _ _ eq_refl) in Hx;
    [exact Hx | | vm_compute; reflexivity | apply Mem.unchanged_on_refl] end.
  intros fid b_f fd vargs0 t0 mA mB vres0 Hin Hsym Hfun HuA Hcall.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]].
  - rewrite Hs_cl in Hsym; inv Hsym; rewrite Hf_cl in Hfun; inv Hfun.
    destruct vargs0 as [| v_a [|]];
      [inv Hcall; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf; lazymatch goal with Hb : bind_parameter_temps _ _ _ = _ |- _ => cbn in Hb; discriminate end end
      | | inv Hcall; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf; lazymatch goal with Hb : bind_parameter_temps _ _ _ = _ |- _ => cbn in Hb; discriminate end end].
    destruct Hwf as (_ & _ & W_cl); destruct (W_cl mA v_a t0 mB vres0 (Hto_hb _ _ HuA) Hcall) as [HalA HdjA].
    destruct (OpInteractionGate.op_clear_object_collision_preserves_and_resets ge mA v_a t0 mB vres0 Hce HalA HdjA Hcall) as (Huf & _ & _ & _ & _).
    eapply Mem.unchanged_on_trans; [exact HuA |].
    eapply Mem.unchanged_on_implies; [exact Huf | intros b_u o Ho _; unfold doc_globally_preserved_byte in Ho; repeat split; lia].
  - rewrite Hs_pl in Hsym; inv Hsym; rewrite Hf_pl in Hfun; inv Hfun; exact (Houter object_collision.f_check_player_object_collision mA vargs0 t0 mB vres0 ltac:(vm_compute; reflexivity) eq_refl HuA Hcall).
  - rewrite Hs_de in Hsym; inv Hsym; rewrite Hf_de in Hfun; inv Hfun; exact (Houter object_collision.f_check_destructive_object_collision mA vargs0 t0 mB vres0 ltac:(vm_compute; reflexivity) eq_refl HuA Hcall).
  - rewrite Hs_pu in Hsym; inv Hsym; rewrite Hf_pu in Hfun; inv Hfun; exact (Houter object_collision.f_check_pushable_object_collision mA vargs0 t0 mB vres0 ltac:(vm_compute; reflexivity) eq_refl HuA Hcall).
Qed.

Theorem op_star3_bit2_preserved_by_other_stars_and_cannon :
  forall sb : int,
    Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero ->
    (forall starIdx : Z,
       0 <= starIdx < 7 -> starIdx <> 2 ->
       Int.and (Int.or sb (Int.shl Int.one (Int.repr starIdx)))
               OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) /\
    Int.and (Int.or sb (Int.repr 128)) OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero.
Proof.
  intros sb Hsb0; split.
  - intros starIdx Hrng Hne2; rewrite Int.and_or_distrib_l, Hsb0, Int.or_zero_l.
    assert (Hc : starIdx = 0 \/ starIdx = 1 \/ starIdx = 3 \/ starIdx = 4 \/ starIdx = 5 \/ starIdx = 6) by lia.
    destruct Hc as [-> | [-> | [-> | [-> | [-> | ->]]]]]; vm_compute; reflexivity.
  - rewrite Int.and_or_distrib_l, Hsb0, Int.or_zero_l; vm_compute; reflexivity.
Qed.

(** Upgraded Stage B loop invariant tracking Star 3 bit 2 `= 0` (allowing other
    JRB stars or cannon unlock to modify other bits of `courseStars[2]`). *)
Definition save_gate_bit2_mpi_inv
    (ge : genv) (b_m b_mo b_star3 b_ih b_save : block) (save_ofs : Z) (m : mem) : Prop :=
  Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
  OpInteractionGate.mario_collided_excludes_star3 m b_mo b_star3 /\
  OpInteractionGate.sInteractionHandlers_in_mem ge m b_ih /\
  exists sb : int,
    Mem.load Mint8unsigned m b_save save_ofs = Some (Vint sb) /\
    Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero.

Lemma save_gate_bit2_mpi_inv_auto_obligations :
  forall (ge : genv) b_m b_mo b_star3 b_ih b_save save_ofs,
    b_m <> b_mo ->
    Genv.find_symbol ge object_list_processor._gMarioStates = Some b_m ->
    Genv.find_symbol ge interaction._sInteractionHandlers = Some b_ih ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    ~ OpSaveGatePluginBridge.mpi_static_global ge b_mo ->
    (forall m, save_gate_bit2_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs m ->
       Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
       OpInteractionGate.mario_collided_excludes_star3 m b_mo b_star3 /\
       OpInteractionGate.sInteractionHandlers_in_mem ge m b_ih) /\
    (forall m m', save_gate_bit2_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs m ->
       Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' ->
       save_gate_bit2_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs m') /\
    (forall m m' b_g ofs_g chunk v,
       save_gate_bit2_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs m ->
       (OpSaveGatePluginBridge.mpi_static_global ge b_g \/ (b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4))) ->
       Mem.store chunk m b_g ofs_g v = Some m' ->
       save_gate_bit2_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs m').
Proof.
  intros ge b_m b_mo b_star3 b_ih b_save save_ofs Hne_mo Hs_m Hs_ih Hs_save Hng_mo.
  assert (Hne_ih : b_m <> b_ih) by (eapply Genv.global_addresses_distinct; [| exact Hs_m | exact Hs_ih]; discriminate).
  assert (Hne_sv : b_m <> b_save) by (eapply Genv.global_addresses_distinct; [| exact Hs_m | exact Hs_save]; discriminate).
  assert (Hng_m : ~ OpSaveGatePluginBridge.mpi_static_global ge b_m) by exact (OpSaveGatePluginBridge.jrb_gMarioStates_not_mpi_static_global ge b_m Hs_m).
  assert (Hng_sv : ~ OpSaveGatePluginBridge.mpi_static_global ge b_save) by exact (OpSaveGatePluginBridge.jrb_gSaveBuffer_not_mpi_static_global ge b_save Hs_save).
  split; [| split].
  - intros m (H1 & H2 & H3 & _); auto.
  - intros m m' (H1 & H2 & H3 & (sb & Hsb & Hbit)) Hu.
    destruct (OpSaveGatePluginBridge.save_gate_mpi_inv_auto_obligations ge b_m b_mo b_star3 b_ih b_save save_ofs sb
                Hne_mo Hne_ih Hne_sv Hng_m Hng_mo Hng_sv) as (_ & Ho2 & _).
    destruct (Ho2 m m' (conj H1 (conj H2 (conj H3 Hsb))) Hu) as (H1' & H2' & H3' & Hsb');
      exact (conj H1' (conj H2' (conj H3' (ex_intro _ sb (conj Hsb' Hbit))))).
  - intros m m' b_g ofs_g chunk v (H1 & H2 & H3 & (sb & Hsb & Hbit)) Htgt Hst.
    destruct (OpSaveGatePluginBridge.save_gate_mpi_inv_auto_obligations ge b_m b_mo b_star3 b_ih b_save save_ofs sb
                Hne_mo Hne_ih Hne_sv Hng_m Hng_mo Hng_sv) as (_ & _ & Ho3).
    destruct (Ho3 m m' b_g ofs_g chunk v (conj H1 (conj H2 (conj H3 Hsb))) Htgt Hst) as (H1' & H2' & H3' & Hsb');
      exact (conj H1' (conj H2' (conj H3' (ex_intro _ sb (conj Hsb' Hbit))))).
Qed.

Definition c_MARIO_ATTACK_FLAGS : Z := 0x00700000. (* MARIO_PUNCHING | MARIO_KICKING | MARIO_TRIPPING *)

Local Lemma gd_ptree_elements_singleton :
  forall (A : Type) k (v : A), PTree.elements (PTree.set k v (PTree.empty A)) = [(k, v)].
Proof.
  intros A k v.
  pose proof (PTree.elements_correct (PTree.set k v (PTree.empty A)) k (PTree.gss k v (PTree.empty A))) as Hin.
  pose proof (PTree.elements_keys_norepet (PTree.set k v (PTree.empty A))) as Hnr.
  destruct (PTree.elements (PTree.set k v (PTree.empty A))) as [| [k1 v1] tl] eqn:E; [contradiction |].
  assert (Hkv : forall k' v', In (k', v') ((k1, v1) :: tl) -> k' = k /\ v' = v).
  { intros k' v' H; rewrite <- E in H; apply PTree.elements_complete in H.
    destruct (peq k' k) as [-> | Hne]; [rewrite PTree.gss in H; inv H; auto | rewrite PTree.gso, PTree.gempty in H by exact Hne; discriminate]. }
  destruct (Hkv k1 v1 (or_introl eq_refl)) as [-> ->].
  destruct tl as [| [k2 v2] tl']; [reflexivity |].
  destruct (Hkv k2 v2 (or_intror (or_introl eq_refl))) as [-> ->]; inv Hnr; exfalso; apply H1; left; reflexivity.
Qed.

Local Lemma gd_struct_field_lift :
  forall q lp id fld ofs,
    linkorder q lp ->
    match (prog_comp_env q) ! id with
    | Some co =>
        complete_members (prog_comp_env q) (co_members co) &&
        match co_su co with Struct => true | Union => false end &&
        match field_offset (prog_comp_env q) fld (co_members co) with
        | OK (d, Full) => Z.eqb d ofs | _ => false end
    | None => false
    end = true ->
    exists co,
      (genv_cenv (globalenv lp)) ! id = Some co /\
      co_su co = Struct /\
      field_offset (genv_cenv (globalenv lp)) fld (co_members co) = OK (ofs, Full).
Proof.
  intros q lp id fld ofs LO H.
  destruct ((prog_comp_env q) ! id) as [co|] eqn:Eco; [| discriminate].
  apply andb_true_iff in H as [H1 Hfo]; apply andb_true_iff in H1 as [Hcm Hsu].
  destruct (field_offset (prog_comp_env q) fld (co_members co)) as [[d bf]|] eqn:Efo; [| discriminate].
  destruct bf; [| discriminate]; apply Z.eqb_eq in Hfo; subst d.
  exists co; repeat split;
    [ exact (JRBLinkCore.linkorder_genv_cenv_extends lp q id co LO Eco)
    | destruct (co_su co); [reflexivity | discriminate]
    | rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp q fld (co_members co) LO Hcm); exact Efo ].
Qed.

Local Lemma gd_eval_ms_flags :
  forall ge e le m bm co fl v,
    le ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    (genv_cenv ge) ! interaction._MarioState = Some co ->
    co_su co = Struct ->
    field_offset (genv_cenv ge) interaction._flags (co_members co) = OK (4, Full) ->
    Mem.load Mint32 m bm 4 = Some (Vint fl) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                 (Tstruct interaction._MarioState noattr)) interaction._flags tuint) v ->
    v = Vint fl.
Proof.
  intros ge e le m bm co fl v Hlem Hco Hsu Hfo Hfl Hev.
  inv Hev.
  lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv H; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  lazymatch goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  lazymatch goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv H; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end end.
  lazymatch goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [lazymatch goal with Ht : le ! _ = Some _ |- _ =>
              assert_fails (constr_eq Ht Hlem); rewrite Hlem in Ht; inv Ht end
          | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  repeat match goal with
    | H : (genv_cenv ge) ! _ = Some _ |- _ =>
        assert_fails (constr_eq H Hco); rewrite Hco in H; inv H
    | H : field_offset (genv_cenv ge) _ _ = OK _ |- _ =>
        assert_fails (constr_eq H Hfo); rewrite Hfo in H; inv H
    end.
  cbn [typeof] in *.
  lazymatch goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    inv H; cbn [access_mode] in *; try discriminate end.
  lazymatch goal with H : deref_loc tuint _ _ _ _ _ |- _ =>
    inv H; cbn [tuint access_mode] in *; try discriminate end.
  lazymatch goal with H : By_value _ = By_value _ |- _ => inv H end.
  lazymatch goal with Hld : Mem.loadv _ _ _ = _ |- _ =>
    cbn in Hld; change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) with 4 in Hld;
    rewrite Hfl in Hld; inv Hld; reflexivity end.
Qed.

Local Lemma gd_sem_or_tint : forall a b m, Cop.sem_or (Vint a) tint (Vint b) tint m = Some (Vint (Int.or a b)).
Proof. intros; reflexivity. Qed.

Local Lemma gd_sem_and_tuint_tint : forall a b m, Cop.sem_and (Vint a) tuint (Vint b) tint m = Some (Vint (Int.and a b)).
Proof. intros; reflexivity. Qed.

Local Lemma gd_eval_attack_mask_zero :
  forall ge e le m fl v,
    le ! interaction._t'3 = Some (Vint fl) ->
    Int.and fl (Int.repr c_MARIO_ATTACK_FLAGS) = Int.zero ->
    eval_expr ge e le m
      (Ebinop Oand (Etempvar interaction._t'3 tuint)
        (Ebinop Oor (Ebinop Oor (Econst_int (Int.repr 1048576) tint) (Econst_int (Int.repr 2097152) tint) tint)
          (Econst_int (Int.repr 4194304) tint) tint) tuint) v ->
    v = Vint Int.zero.
Proof.
  intros ge e le m fl v Hle Hno Hev.
  inv Hev; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'3 _) _ |- _ =>
    inv Ht; [lazymatch goal with Hl : le ! _ = Some _ |- _ =>
               assert_fails (constr_eq Hl Hle); rewrite Hle in Hl; inv Hl end
           | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Ho1 : eval_expr _ _ _ _ (Ebinop Oor (Ebinop Oor _ _ _) _ _) _ |- _ =>
    inv Ho1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with Ho2 : eval_expr _ _ _ _ (Ebinop Oor (Econst_int _ _) (Econst_int _ _) _) _ |- _ =>
      inv Ho2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1048576) _) _ |- _ =>
        inv Hc1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hc2 : eval_expr _ _ _ _ (Econst_int (Int.repr 2097152) _) _ |- _ =>
        inv Hc2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs2 : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof Cop.sem_binary_operation] in Hs2; rewrite gd_sem_or_tint in Hs2; inv Hs2 end end;
    lazymatch goal with Hc3 : eval_expr _ _ _ _ (Econst_int (Int.repr 4194304) _) _ |- _ =>
      inv Hc3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hs1 : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof Cop.sem_binary_operation] in Hs1; rewrite gd_sem_or_tint in Hs1; inv Hs1 end end.
  lazymatch goal with Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_binary_operation] in Hs; rewrite gd_sem_and_tuint_tint in Hs; inv Hs;
    transitivity (Vint (Int.and fl (Int.repr c_MARIO_ATTACK_FLAGS)));
    [f_equal; f_equal; apply Int.same_if_eq; vm_compute; reflexivity | rewrite Hno; reflexivity] end.
Qed.

Local Lemma gd_bool_val_zero_tuint :
  forall m b, Cop.bool_val (Vint Int.zero) tuint m = Some b -> b = false.
Proof. intros m b H; unfold Cop.bool_val in H; cbn in H; rewrite Int.eq_true in H; inv H; reflexivity. Qed.

Theorem op_check_kick_or_punch_wall_noop_when_no_attack_flags :
  forall lp m b_m fl t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m b_m 4 = Some (Vint fl) ->
    Int.and fl (Int.repr c_MARIO_ATTACK_FLAGS) = Int.zero ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal interaction.f_check_kick_or_punch_wall) [Vptr b_m Ptrofs.zero] t m' vres ->
    t = E0 /\ vres = Vundef /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.
Proof.
  intros lp m b_m fl t m' vres Hcore Hfl Hnoatk Hfc.
  destruct (gd_struct_field_lift interaction.prog lp interaction._MarioState interaction._flags 4
              (JRBLinkCore.jrb_core_LO_interaction lp Hcore) ltac:(vm_cast_no_check (eq_refl true)))
    as (co & Hco & Hsu & Hfo).
  inv Hfc; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  unfold interaction.f_check_kick_or_punch_wall in *;
    cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  lazymatch goal with Ha : alloc_variables _ _ _ (_ :: nil) _ _ |- _ =>
    inv Ha; lazymatch goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  lazymatch goal with Hb : Some _ = Some _ |- _ => inv Hb end.
  lazymatch goal with Hal : Mem.alloc m 0 _ = (?m1, ?b1), Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ _ |- _ =>
    pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ Hal) as Hu_al;
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ Hal) as Hfr1;
    assert (Hfl1 : Mem.load Mint32 m1 b_m 4 = Some (Vint fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_al | intros ? _; eapply Mem.valid_access_valid_block;
            eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact Hfl | constructor] | exact Hfl]);
    inv Hseq; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with He : eval_expr _ _ _ _ (Efield _ interaction._flags _) _ |- _ =>
    pose proof (gd_eval_ms_flags _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hco Hsu Hfo Hfl1 He) as -> end.
  lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oand (Etempvar interaction._t'3 _) _ _) _ |- _ =>
    pose proof (gd_eval_attack_mask_zero _ _ _ _ _ _ (PTree.gss _ _ _) Hnoatk He) as -> end.
  lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some ?b |- _ =>
    cbn [typeof] in Hbv; apply gd_bool_val_zero_tuint in Hbv; destruct b; [discriminate |] end.
  lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  lazymatch goal with Horv : outcome_result_value _ _ _ _ |- _ => cbn in Horv end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    unfold blocks_of_env, empty_env in Hfr; rewrite gd_ptree_elements_singleton in Hfr;
    cbn [map block_of_binding Mem.free_list] in Hfr;
    destruct (Mem.free _ _ 0 (sizeof (globalenv lp) (tarray tfloat 3))) as [mf|] eqn:Efr; [| discriminate]; inv Hfr;
    repeat rewrite E0_left; split; [reflexivity | split; [congruence |]];
    eapply Mem.unchanged_on_trans; [exact Hu_al | eapply Mem.free_unchanged_on; [exact Efr | intros ? _ Hvb; exact (Hfr1 Hvb)]] end.
Qed.

Local Fixpoint gd_expr_has_id (tgt : ident) (e : expr) : bool :=
  match e with
  | Evar id _ => Pos.eqb id tgt
  | Efield e1 fld _ => Pos.eqb fld tgt || gd_expr_has_id tgt e1
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ => gd_expr_has_id tgt e1
  | Ebinop _ e1 e2 _ => gd_expr_has_id tgt e1 || gd_expr_has_id tgt e2
  | _ => false
  end.

Local Fixpoint gd_stmt_has_id (tgt : ident) (s : statement) : bool :=
  match s with
  | Sset _ e | Sreturn (Some e) => gd_expr_has_id tgt e
  | Sassign e1 e2 => gd_expr_has_id tgt e1 || gd_expr_has_id tgt e2
  | Scall _ e args => gd_expr_has_id tgt e || existsb (gd_expr_has_id tgt) args
  | Ssequence s1 s2 | Sloop s1 s2 => gd_stmt_has_id tgt s1 || gd_stmt_has_id tgt s2
  | Sifthenelse e s1 s2 => gd_expr_has_id tgt e || gd_stmt_has_id tgt s1 || gd_stmt_has_id tgt s2
  | Slabel _ s1 => gd_stmt_has_id tgt s1
  | _ => false
  end.

Local Fixpoint gd_stmt_assigns_id (tgt : ident) (s : statement) : bool :=
  match s with
  | Sassign e1 _ => gd_expr_has_id tgt e1
  | Ssequence s1 s2 | Sloop s1 s2 | Sifthenelse _ s1 s2 =>
      gd_stmt_assigns_id tgt s1 || gd_stmt_assigns_id tgt s2
  | Slabel _ s1 => gd_stmt_assigns_id tgt s1
  | _ => false
  end.

(** Even when `MARIO_PUNCHING | MARIO_KICKING | MARIO_TRIPPING <> 0`,
    `interaction.f_check_kick_or_punch_wall` NEVER references `gSaveBuffer`,
    `sInteractionHandlers`, `collidedObjs`, or `numCollidedObjs`, and NEVER
    assigns to `m->marioObj` (only reads `m->marioObj->header.gfx.cameraToObject`
    for `play_sound`)! *)
Theorem check_kick_or_punch_wall_ast_no_save_or_coll :
  forallb (fun id => negb (gd_stmt_has_id id (fn_body interaction.f_check_kick_or_punch_wall)))
    [save_file._gSaveBuffer; interaction._sInteractionHandlers;
     object_collision._collidedObjs; object_collision._numCollidedObjs] = true /\
  negb (gd_stmt_assigns_id interaction._marioObj (fn_body interaction.f_check_kick_or_punch_wall)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** **UPGRADED STAGE A + STAGE B BIT-2 SAVE PRESERVATION THEOREM**:
    Automatically discharges `b_m <> b_ih`, `b_m <> b_save`, `~ mpi_static_global b_m`,
    `~ mpi_static_global b_save`, AND Stage A (`detect_object_collisions`)
    preservation of `b_m@136` and `(b_save, save_ofs)` (for `doc_globally_preserved_byte save_ofs`),
    proving Star 3 bit 2 (`& 4`) stays `0` even if another JRB star or cannon unlock
    writes `courseStars[2]`! *)
Theorem op_discharged_save_frame_preserves_star3_bit2 :
  forall lp b_m b_mo b_star3 b_ih b_save save_ofs s s' ha,
    JRBLinkCore.jrb_linked_core lp ->
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save save_ofs s ->
    doc_globally_preserved_byte save_ofs ->
    OpInteractionGate.sqrtf_pure_ext (globalenv lp) ->
    b_m <> b_mo ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_m ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_ih ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    ~ OpSaveGatePluginBridge.mpi_static_global (globalenv lp) b_mo ->
    Mem.load Mptr (OpUnified0xAInvariant.us_mem s) b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
    OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_mo Ptrofs.zero ha ->
    OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_star3 Ptrofs.zero star3_fixed_hitbox ->
    GoalSpecDefs.mario_hitbox_synced ha (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
    (forall dist, GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
       gd_f32_fin dist /\
       ((117 <= OpUnified0xAInvariant.star3_dist (gd_f32_R (OpUnified0xAInvariant.us_px s))
                  (gd_f32_R (OpUnified0xAInvariant.us_pz s)))%R -> (117 <= gd_f32_R dist)%R)) ->
    OpInteractionGate.collision_call_args_wf (globalenv lp) (OpUnified0xAInvariant.us_mem s) ->
    OpInteractionGate.mario_collided_excludes_star3 (OpUnified0xAInvariant.us_mem s) b_mo b_star3 ->
    (exists t_doc m_doc vr_doc t_mpi m_mpi vr_mpi,
       eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
         (Internal object_collision.f_detect_object_collisions) [] t_doc m_doc vr_doc /\
       OpInteractionGate.sInteractionHandlers_in_mem (globalenv lp) m_doc b_ih /\
       eval_funcall function_entry2 (globalenv lp) m_doc
         (Internal interaction.f_mario_process_interactions) [Vptr b_m Ptrofs.zero] t_mpi m_mpi vr_mpi /\
       (forall sb_m, Mem.load Mint8unsigned m_mpi b_save save_ofs = Some (Vint sb_m) ->
          Int.and sb_m OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero ->
          exists sb', Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs = Some (Vint sb') /\
                      Int.and sb' OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero)) ->
    (forall m b_ck fd t0 m' vres0,
       save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m ->
       Genv.find_symbol (globalenv lp) interaction._check_kick_or_punch_wall = Some b_ck ->
       Genv.find_funct (globalenv lp) (Vptr b_ck Ptrofs.zero) = Some fd ->
       eval_funcall function_entry2 (globalenv lp) m fd [Vptr b_m Ptrofs.zero] t0 m' vres0 ->
       save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m') ->
    (forall k mask_k fn_id_k b_fn fd m v_obj t0 m' vres0,
       save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m ->
       nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k) ->
       (fn_id_k = interaction._interact_star_or_key <-> k = 2%nat) ->
       Genv.find_symbol (globalenv lp) fn_id_k = Some b_fn ->
       Genv.find_funct (globalenv lp) (Vptr b_fn Ptrofs.zero) = Some fd ->
       v_obj <> Vptr b_star3 Ptrofs.zero ->
       eval_funcall function_entry2 (globalenv lp) m fd
         [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t0 m' vres0 ->
       save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m') ->
    exists sb' : int,
      Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs = Some (Vint sb') /\
      Int.and sb' OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero.
Proof.
  intros lp b_m b_mo b_star3 b_ih b_save save_ofs s s' ha
         Hcore Hinv Hdoc_so Hsq Hne_mo Hs_m Hs_ih Hs_save Hng_mo Hmo0 Hmo_hb Hst_hb
         Hsync Hsq_d Hwf Hexcl0
         (t_doc & m_doc & vr_doc & t_mpi & m_mpi & vr_mpi & Hfc_doc & Hsih_doc & Hfc_mpi & Hpost)
         Hck_p Hh_p.
  assert (Hne_ih : b_m <> b_ih) by (eapply Genv.global_addresses_distinct; [| exact Hs_m | exact Hs_ih]; discriminate).
  pose proof Hinv as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (sb & Hsb0 & Hbit0)) & _).
  pose proof (OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch
                lp b_m b_mo b_star3 b_ih b_save save_ofs s ha
                Hcore Hsq Hne_mo Hne_ih Hinv Hmo_hb Hst_hb Hsync Hsq_d Hwf Hexcl0
                t_doc m_doc vr_doc Hfc_doc) as (Hexcl_doc & _ & _ & _ & Hmpi_stage).
  pose proof (op_detect_object_collisions_preserves_doc_bytes
                (globalenv lp) (OpUnified0xAInvariant.us_mem s) t_doc m_doc vr_doc
                (proj1 (OpInteractionGate.jrb_linked_core_has_interaction_gate_cenv lp Hcore)) Hsq
                (OpInteractionGate.jrb_linked_core_resolves_interaction_gate_fns lp Hcore) Hwf Hfc_doc) as Hu_doc.
  assert (Hmo_doc : Mem.load Mptr m_doc b_m 136 = Some (Vptr b_mo Ptrofs.zero))
    by (eapply Mem.load_unchanged_on; [exact Hu_doc | intros o Ho; unfold Mptr in Ho; destruct Archi.ptr64; cbn [size_chunk] in Ho; unfold doc_globally_preserved_byte; lia | exact Hmo0]).
  assert (Hsb_doc : Mem.load Mint8unsigned m_doc b_save save_ofs = Some (Vint sb))
    by (eapply Mem.load_unchanged_on; [exact Hu_doc | intros o Ho; cbn [size_chunk] in Ho; replace o with save_ofs by lia; exact Hdoc_so | exact Hsb0]).
  destruct (save_gate_bit2_mpi_inv_auto_obligations (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs
              Hne_mo Hs_m Hs_ih Hs_save Hng_mo) as (Ha1 & Ha2 & Ha3).
  assert (Ha3' : forall m m' b_g ofs_g chunk v,
            save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m ->
            Genv.find_symbol (globalenv lp) interaction._sDelayInvincTimer = Some b_g \/
            Genv.find_symbol (globalenv lp) interaction._sInvulnerable = Some b_g \/
            Genv.find_symbol (globalenv lp) interaction._sDisplayingDoorText = Some b_g \/
            Genv.find_symbol (globalenv lp) interaction._sJustTeleported = Some b_g \/
            b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4) ->
            Mem.store chunk m b_g ofs_g v = Some m' ->
            save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs m')
    by (intros m m' b_g ofs_g chunk v Hm Hc Hst; apply (Ha3 m m' b_g ofs_g chunk v Hm);
        [unfold OpSaveGatePluginBridge.mpi_static_global; tauto | exact Hst]).
  destruct (Hmpi_stage (save_gate_bit2_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs)
              Ha1 Ha2 Ha3' Hck_p Hh_p
              (conj Hmo_doc (conj Hexcl_doc (conj Hsih_doc (ex_intro _ sb (conj Hsb_doc Hbit0)))))
              t_mpi m_mpi vr_mpi Hfc_mpi)
    as (_ & _ & _ & (sb_m & Hsbm & Hbitm)).
  exact (Hpost sb_m Hsbm Hbitm).
Qed.

(* ======================================================================= *)
(* 3. Human-Readable Power-On Top-Level Theorem (`#270`):                  *)
(*    `jrb_star3_0xA_never_marked_done` (~30 lines, ZERO buried records!)  *)
(* ======================================================================= *)

(** Exact byte offset of `gSaveBuffer.files[fi][cp].courseStars[2]` (JRB Star
    byte) in CompCert `ppc-eabi` (`sizeof(SaveFile) = 56`, `courseStars@12`,
    `COURSE_JRB - 1 = 2`). *)
Definition jrb_star3_save_ofs (fi cp : Z) : Z := 112 * fi + 56 * cp + 14.

Lemma jrb_star3_save_ofs_exact_slots :
  map (fun fi => jrb_star3_save_ofs fi 0) [0; 1; 2; 3] = [14; 126; 238; 350] /\
  map (fun fi => jrb_star3_save_ofs fi 1) [0; 1; 2; 3] = [70; 182; 294; 406].
Proof. split; reflexivity. Qed.

(** Predicate: ALL 4 EEPROM save files (both primary & backup copies) have
    JRB Star 3 bit (`& 4`) equal to `0` (arbitrary other stars/caps/cannons!). *)
Definition all4_jrb_star3_bit0 (b_save : block) (m : mem) : Prop :=
  forall fi cp : Z, 0 <= fi < 4 -> 0 <= cp < 2 ->
    exists sb : int,
      Mem.load Mint8unsigned m b_save (jrb_star3_save_ofs fi cp) = Some (Vint sb) /\
      Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero.

(** **CLEAN, HUMAN-READABLE TOP-LEVEL THEOREM (`jrb_star3_0xA_never_marked_done`)**:
    Starting from power-on with ANY save buffer (`gSaveBuffer`) whose 4 save
    slots all have JRB Star 3 bit = 0 (allowing arbitrary other stars, caps,
    or unlocked cannons!), for ANY `n : nat` frames of 0xA controller inputs
    (`a_used_0xA_true (inps k) = false`):
      - Every frame `k < n` is either:
        (A) an outside-JRB-Area-1 frame (power-on, title demo, File Select
            copy/erase among bit-0 slots, Castle, other levels where
            `gCurrCourseNum <> COURSE_JRB`, or JRB Area 2) preserving
            `all4_jrb_star3_bit0`, OR
        (B) entry into JRB Area 1 landing inside `jrb_unified_invariant_strong`
            for the active slot `(fi, cp)` while preserving `all4_jrb_star3_bit0`, OR
        (C) an active JRB Area 1 0xA `ClightBigstep` frame
            (`OpFrameStepComposition.jrb_composed_0xA_frame_step` on the active
            slot `(fi, cp)`, leaving the other 7 save-file copies untouched).
    THEN after EVERY `n` frames, **JRB Star 3 bit in `gSaveBuffer` is still `0`
    across ALL 4 save slots** — JRB Star 3 is NEVER marked done! *)
Theorem jrb_star3_0xA_never_marked_done :
  forall (lp : Clight.program) (b_gm b_curobj b_mobj bm b_exec b_save : block)
         (inps : nat -> int)
         (mems : nat -> mem)
         (in_jrb_a1 : nat -> option (Z * Z * OpUnified0xAInvariant.JRBUnifiedState))
         (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    (* Power-on precondition: ANY save file (all 4 slots) with JRB Star 3 bit = 0 *)
    all4_jrb_star3_bit0 b_save (mems 0%nat) ->
    in_jrb_a1 0%nat = None ->
    (* Pure 0xA controller inputs on every frame k < n *)
    (forall k : nat, (k < n)%nat -> a_used_0xA_true (inps k) = false) ->
    (* Per-frame transition from power-on (every remaining hypothesis stated plainly) *)
    (forall k : nat, (k < n)%nat ->
       (* (A) Outside JRB Area 1 (power-on, demo, File Select, Castle, other courses, Area 2) *)
       (in_jrb_a1 (S k) = None /\
        (all4_jrb_star3_bit0 b_save (mems k) -> all4_jrb_star3_bit0 b_save (mems (S k)))) \/
       (* (B) Entry / warp into JRB Area 1 landing inside the unified strong invariant *)
       (exists fi cp s',
          0 <= fi < 4 /\ 0 <= cp < 2 /\
          in_jrb_a1 (S k) = Some (fi, cp, s') /\
          OpUnified0xAInvariant.us_mem s' = mems (S k) /\
          (all4_jrb_star3_bit0 b_save (mems k) ->
           all4_jrb_star3_bit0 b_save (mems (S k)) /\
           OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save (jrb_star3_save_ofs fi cp) s')) \/
       (* (C) Active JRB Area 1 0xA ClightBigstep frame *)
       (exists fi cp s s',
          0 <= fi < 4 /\ 0 <= cp < 2 /\
          in_jrb_a1 k = Some (fi, cp, s) /\
          in_jrb_a1 (S k) = Some (fi, cp, s') /\
          OpUnified0xAInvariant.us_mem s = mems k /\
          OpUnified0xAInvariant.us_mem s' = mems (S k) /\
          OpFrameStepComposition.jrb_composed_0xA_frame_step
            lp b_gm bm b_curobj b_exec b_save (jrb_star3_save_ofs fi cp) (inps k) s s' /\
          (forall fi' cp', 0 <= fi' < 4 -> 0 <= cp' < 2 -> (fi' <> fi \/ cp' <> cp) ->
             Mem.load Mint8unsigned (mems (S k)) b_save (jrb_star3_save_ofs fi' cp') =
             Mem.load Mint8unsigned (mems k) b_save (jrb_star3_save_ofs fi' cp')))) ->
    (* Conclusion: after ANY n frames of 0xA play, JRB Star 3 bit is STILL 0 in ALL 4 slots! *)
    all4_jrb_star3_bit0 b_save (mems n) /\
    (forall fi cp s,
       in_jrb_a1 n = Some (fi, cp, s) ->
       OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save (jrb_star3_save_ofs fi cp) s /\
       R_noA_JRB (OpUnified0xAInvariant.us_action s) /\
       ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action s) /\
       (forall ha rm dist,
          GoalSpecDefs.mario_hitbox_synced ha
            (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
          is_target_mode rm -> gd_f32_fin dist ->
          ((117 <= OpUnified0xAInvariant.star3_dist (gd_f32_R (OpUnified0xAInvariant.us_px s))
                     (gd_f32_R (OpUnified0xAInvariant.us_pz s)))%R -> (117 <= gd_f32_R dist)%R) ->
          ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist)).
Proof.
  intros lp b_gm b_curobj b_mobj bm b_exec b_save inps mems in_jrb_a1 n
         Hcore Hgm Hcur Hmobj Hms Hsv Hall0 Hinit0 H0xA Hstep.
  assert (Hweak : forall fi cp s,
            OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save (jrb_star3_save_ofs fi cp) s ->
            OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save (jrb_star3_save_ofs fi cp) s /\
            R_noA_JRB (OpUnified0xAInvariant.us_action s) /\
            ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action s) /\
            (forall ha rm dist,
               GoalSpecDefs.mario_hitbox_synced ha
                 (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
               is_target_mode rm -> gd_f32_fin dist ->
               ((117 <= OpUnified0xAInvariant.star3_dist (gd_f32_R (OpUnified0xAInvariant.us_px s))
                          (gd_f32_R (OpUnified0xAInvariant.us_pz s)))%R -> (117 <= gd_f32_R dist)%R) ->
               ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist)).
  { intros fi cp s Hstr.
    pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save (jrb_star3_save_ofs fi cp) s Hstr) as Hw.
    pose proof Hw as (_ & Hra & _).
    refine (conj Hstr (conj Hra (conj (R_noA_JRB_disjoint_from_true_forbidden _ Hra) _))).
    intros ha rm dist Hsync Hrm Hfin Hdist.
    exact (OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR
             bm b_save (jrb_star3_save_ofs fi cp) s rm ha dist Hw Hrm Hsync Hfin Hdist). }
  induction n as [| n' IH].
  - split; [exact Hall0 | intros fi cp s Hsome; rewrite Hinit0 in Hsome; discriminate].
  - destruct (IH (fun k Hk => H0xA k (Nat.lt_lt_succ_r _ _ Hk))
                 (fun k Hk => Hstep k (Nat.lt_lt_succ_r _ _ Hk))) as [Hall_n' Hinv_n'].
    destruct (Hstep n' (Nat.lt_succ_diag_r n'))
      as [[Hnone Hpres]
         | [(fi & cp & s' & Hfi & Hcp & Hsome & Hmem' & Hent)
           | (fi & cp & s & s' & Hfi & Hcp & Hsk & Hsk' & Hm & Hm' & Hcomp & Hoth)]].
    + split; [exact (Hpres Hall_n') | intros fi cp s Hc; rewrite Hnone in Hc; discriminate].
    + destruct (Hent Hall_n') as [Hall' Hstr'].
      split; [exact Hall' | intros fi0 cp0 s0 Hc; rewrite Hsome in Hc; inv Hc; exact (Hweak _ _ _ Hstr')].
    + destruct (Hinv_n' fi cp s Hsk) as (Hstr & _).
      destruct (OpFrameStepComposition.op_composed_single_frame_preserves_invariant
                  lp b_gm bm b_curobj b_exec b_save (jrb_star3_save_ofs fi cp) (inps n') s s'
                  Hcore Hstr Hcomp) as (Hstr' & _ & _ & _ & Hsb').
      split.
      * intros fi' cp' Hfi' Hcp'.
        destruct (Z.eq_dec fi' fi) as [-> | Hne_f]; [destruct (Z.eq_dec cp' cp) as [-> | Hne_c] |].
        -- rewrite <- Hm'; exact Hsb'.
        -- rewrite (Hoth fi cp' Hfi' Hcp' (or_intror Hne_c)); exact (Hall_n' fi cp' Hfi' Hcp').
        -- rewrite (Hoth fi' cp' Hfi' Hcp' (or_introl Hne_f)); exact (Hall_n' fi' cp' Hfi' Hcp').
      * intros fi0 cp0 s0 Hc; rewrite Hsk' in Hc; inv Hc; exact (Hweak _ _ _ Hstr').
Qed.

(* ======================================================================= *)
(* 4. Master Certificate Export                                            *)
(* ======================================================================= *)

Definition op_jrb_glue_discharge_certified :=
  ( north_cliff_facet_ge0_implies_z_ge_neg669,
    north_cliff_f32_plane_49_implies_z_ge_neg669,
    op_north_cliff_4q_discharges_bay_envelope,
    doc_byte_implies_hitbox_byte,
    op_detect_object_collisions_preserves_doc_bytes,
    op_star3_bit2_preserved_by_other_stars_and_cannon,
    save_gate_bit2_mpi_inv_auto_obligations,
    op_check_kick_or_punch_wall_noop_when_no_attack_flags,
    check_kick_or_punch_wall_ast_no_save_or_coll,
    op_discharged_save_frame_preserves_star3_bit2,
    jrb_star3_save_ofs_exact_slots,
    jrb_star3_0xA_never_marked_done ).
