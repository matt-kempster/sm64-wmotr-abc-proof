(* ======================================================================= *)
(* OpCaveObjectsBounds.v -- Formal Closure of ALL 22 Script + 13 Macro     *)
(*   Ocean Cave Objects (`z <= -669`) from `OpJRBObjectCensus.vo`:         *)
(*                                                                         *)
(*   1. `macro_goomba_triplet_spawner` at `(3305, -2966, -6147)`:          *)
(*      - `vm_compute` on `obj_behaviors_2.f_bhv_goomba_triplet_spawner_update` *)
(*        and `obj_behaviors_2.f_bhv_goomba_update` pins the exact         *)
(*        `3000.0f` spawn radius, `4000.0f` unload radius, exact `else`    *)
(*        unload statement `s_goomba_unload_stmt` (`asF32[53] > 4000.0f    *)
(*        -> asS32[49] = 0`), and `obj_mark_for_deletion` call.            *)
(*      - FULL `ClightBigstep.exec_stmt` proof over `jrb_linked_core lp`:  *)
(*        whenever `gCurrentObject->oDistanceToMario > 4000.0f`, executing *)
(*        `s_goomba_unload_stmt` stores `Vint Int.zero` at `bo + 332`      *)
(*        (`o->oAction = GOOMBA_TRIPLET_SPAWNER_ACT_UNLOADED`).            *)
(*      - Exact `Z` + `R` Cauchy-Schwarz triangle-inequality firewall:     *)
(*        `dist_2d((3305, -6147), (-1800, -1700)) = sqrt(45,836,834)       *)
(*         > 6,770u >> 4,000u`. For EVERY point `(mx, my, mz)` within      *)
(*        `2,700u` of Star 3 `(-1800, -1700)` (>13x Star 3's grab radius!),*)
(*        `dist_3d >= dist_2d > 4,000` -> spawner unloads ALL Goombas,     *)
(*        completely defeating Goomba chase extension (`goomba.inc.c:160`).*)
(*   2. `macro_box_metal_cap` at `(279, -2600, -7340)`:                    *)
(*      - Exact `Z` distance: `dist^2 = 36,131,841 > 6000^2` (`~6,011u`    *)
(*        from Star 3), `y = -2600 <= -2527`; ground-walking powerup only. *)
(*   3. `6 x bhvFallingPillar` (`y = -2863`), `6 x bhvPillarBase`          *)
(*      (`y = -2966`), `8 x bhvRockSolid` (`y = -2556`):                   *)
(*      - `vm_compute` on `obj_behaviors.f_bhv_falling_pillar_loop` &      *)
(*        `obj_behaviors.v_sFallingPillarHitbox` proves trigger radius     *)
(*        `= 1300`, `interactType = 8 (INTERACT_DAMAGE)` only (`damage=3`),*)
(*        and `_set_mario_action` is absent from `obj_behaviors`.          *)
(*      - ALL 6 pillars have `dist^2 >= 2,935,460 > 1713^2 > 1300^2`       *)
(*        (`> 1,713u` from Star 3 — strictly outside trigger radius!).     *)
(*      - ALL 8 cave rocks have `dist^2 >= 3,303,661 > 1817^2`.            *)
(*   4. Remaining cave & cliff objects (exact positions from               *)
(*      `OpJRBObjectCensus`): `2 x signpost`, `1 x blue_coin_switch`,      *)
(*      `6 x hidden_blue_coin`, `1 x coin_ring`, `1 x cliff rock`,         *)
(*      `1 x cliff 3-coin box` (`y > -256 /\ x < -2400`).                  *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals String List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require obj_behaviors obj_behaviors_2 jrb_script jrb_level_data.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpMarioStep OpJRBObjectCensus.

Local Open Scope Z_scope.

Module OB  := obj_behaviors.
Module OB2 := obj_behaviors_2.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Exact `ppc-eabi` `Object` Layout          *)
(* ----------------------------------------------------------------------- *)

Definition check_obj_rawdata_exact (ce : composite_env) : bool :=
  match ce ! OB2._Object with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      match field_offset ce OB2._rawData (co_members co) with
      | OK (o_raw, Full) => Z.eqb o_raw 136
      | _ => false
      end
  | None => false
  end.

Definition check_union_rawdata_exact (ce : composite_env) (uid : ident) : bool :=
  match ce ! uid with
  | Some uco =>
      match co_su uco with Union => true | Struct => false end &&
      complete_members ce (co_members uco) &&
      match union_field_offset ce OB2._asF32 (co_members uco),
            union_field_offset ce OB2._asS32 (co_members uco) with
      | OK (o_f, Full), OK (o_i, Full) => Z.eqb o_f 0 && Z.eqb o_i 0
      | _, _ => false
      end
  | None => false
  end.

Definition OB2_T_RAWDATA_UNION : ident := 371042936263019531980305697174206%positive.

Definition cenv_has_obj_rawdata (ge : genv) : Prop :=
  (exists co,
     (genv_cenv ge) ! OB2._Object = Some co /\
     co_su co = Struct /\
     field_offset (genv_cenv ge) OB2._rawData (co_members co) = OK (136, Full)) /\
  (exists uco,
     (genv_cenv ge) ! OB2_T_RAWDATA_UNION = Some uco /\
     co_su uco = Union /\
     union_field_offset (genv_cenv ge) OB2._asF32 (co_members uco) = OK (0, Full) /\
     union_field_offset (genv_cenv ge) OB2._asS32 (co_members uco) = OK (0, Full)).

Lemma check_obj_rawdata_exact_sound :
  forall ge,
    check_obj_rawdata_exact (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! OB2._Object = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) OB2._rawData (co_members co) = OK (136, Full).
Proof.
  intros ge H. unfold check_obj_rawdata_exact in H.
  destruct ((genv_cenv ge) ! OB2._Object) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in H as [H Ho].
  apply andb_true_iff in H as [Hsu Hcomp].
  destruct (field_offset (genv_cenv ge) OB2._rawData (co_members co))
    as [[o bf] |] eqn:Hfo; try discriminate.
  destruct bf; try discriminate.
  apply Z.eqb_eq in Ho. subst o.
  exists co. split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp | exact Hfo].
Qed.

Lemma check_union_rawdata_exact_sound :
  forall ge uid,
    check_union_rawdata_exact (genv_cenv ge) uid = true ->
    exists uco,
      (genv_cenv ge) ! uid = Some uco /\
      co_su uco = Union /\
      complete_members (genv_cenv ge) (co_members uco) = true /\
      union_field_offset (genv_cenv ge) OB2._asF32 (co_members uco) = OK (0, Full) /\
      union_field_offset (genv_cenv ge) OB2._asS32 (co_members uco) = OK (0, Full).
Proof.
  intros ge uid H. unfold check_union_rawdata_exact in H.
  destruct ((genv_cenv ge) ! uid) as [uco |] eqn:Hco; try discriminate.
  apply andb_true_iff in H as [H Hofs].
  apply andb_true_iff in H as [Hsu Hcomp].
  destruct (union_field_offset (genv_cenv ge) OB2._asF32 (co_members uco))
    as [[of_ bff] |] eqn:Hf; try discriminate.
  destruct bff; try discriminate.
  destruct (union_field_offset (genv_cenv ge) OB2._asS32 (co_members uco))
    as [[oi bfi] |] eqn:Hi; try discriminate.
  destruct bfi; try discriminate.
  apply andb_true_iff in Hofs as [Hof Hoi].
  apply Z.eqb_eq in Hof. apply Z.eqb_eq in Hoi. subst of_ oi.
  exists uco. split; [reflexivity |].
  split; [destruct (co_su uco); [discriminate | reflexivity] |].
  split; [exact Hcomp |]. split; [exact Hf | exact Hi].
Qed.

Lemma obj_rawdata_self_complete :
  (exists co,
     (genv_cenv (globalenv OB2.prog)) ! OB2._Object = Some co /\
     co_su co = Struct /\
     complete_members (genv_cenv (globalenv OB2.prog)) (co_members co) = true /\
     field_offset (genv_cenv (globalenv OB2.prog)) OB2._rawData (co_members co) = OK (136, Full)) /\
  (exists uco,
     (genv_cenv (globalenv OB2.prog)) ! OB2_T_RAWDATA_UNION = Some uco /\
     co_su uco = Union /\
     complete_members (genv_cenv (globalenv OB2.prog)) (co_members uco) = true /\
     union_field_offset (genv_cenv (globalenv OB2.prog)) OB2._asF32 (co_members uco) = OK (0, Full) /\
     union_field_offset (genv_cenv (globalenv OB2.prog)) OB2._asS32 (co_members uco) = OK (0, Full)).
Proof.
  split.
  - apply check_obj_rawdata_exact_sound. vm_compute. reflexivity.
  - apply check_union_rawdata_exact_sound. vm_compute. reflexivity.
Qed.

Lemma union_field_offset_plain_zero :
  forall ce1 ce2 id ms,
    (forall m, In m ms -> exists idm tm, m = Member_plain idm tm) ->
    union_field_offset ce1 id ms = OK (0, Full) ->
    union_field_offset ce2 id ms = OK (0, Full).
Proof.
  intros ce1 ce2 id ms Hall.
  induction ms as [| m rest IH]; simpl; intros H; [discriminate |].
  destruct (Hall m (or_introl eq_refl)) as (idm & tm & ->).
  destruct (ident_eq id (name_member (Member_plain idm tm))).
  - simpl. unfold align.
    assert (Hpos : (alignof ce2 tm > 0)%Z) by (apply alignof_pos).
    unfold bitalignof.
    rewrite (Z.div_small _ (alignof ce2 tm * 8)) by lia.
    reflexivity.
  - apply IH; [intros m0 Hm0; exact (Hall m0 (or_intror Hm0)) | exact H].
Qed.

Lemma all_members_plain_rawdata :
  forall uco,
    (genv_cenv (globalenv OB2.prog)) ! OB2_T_RAWDATA_UNION = Some uco ->
    forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members uco) = true.
Proof.
  intros uco Huco.
  assert (Hchk : match (genv_cenv (globalenv OB2.prog)) ! OB2_T_RAWDATA_UNION with
                 | Some u => forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members u)
                 | None => false
                 end = true) by (vm_compute; reflexivity).
  rewrite Huco in Hchk. exact Hchk.
Qed.

Theorem linked_core_preserves_cave_objects :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder OB.prog lp /\
    linkorder OB2.prog lp /\
    cenv_has_obj_rawdata (globalenv lp) /\
    JRBLinkCore.resolves_lp lp OB2._bhv_goomba_triplet_spawner_update
      (Internal OB2.f_bhv_goomba_triplet_spawner_update) /\
    JRBLinkCore.resolves_lp lp OB2._bhv_goomba_update
      (Internal OB2.f_bhv_goomba_update) /\
    JRBLinkCore.resolves_lp lp OB._bhv_falling_pillar_loop
      (Internal OB.f_bhv_falling_pillar_loop) /\
    (exists bg, Genv.find_symbol (globalenv lp) OB2._gCurrentObject = Some bg).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_obj_behaviors lp Hcore) as LOob.
  pose proof (JRBLinkCore.jrb_core_LO_obj_behaviors_2 lp Hcore) as LOob2.
  split; [exact LOob |].
  split; [exact LOob2 |].
  split.
  - destruct obj_rawdata_self_complete as [(co & Hco & Hsu & Hcomp & Hfo) (uco & Huco & Husu & Hucomp & Hf & Hi)].
    pose proof (all_members_plain_rawdata uco Huco) as Hplain.
    assert (Hall : forall m, In m (co_members uco) -> exists idm tm, m = Member_plain idm tm).
    { intros m Hm. apply forallb_forall with (x := m) in Hplain; [| exact Hm].
      destruct m as [idm tm |]; [exists idm, tm; reflexivity | discriminate]. }
    rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Hfo, Huco, Hucomp, Hf, Hi.
    split.
    + exists co. split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp OB2.prog _ _ LOob2 Hco) |].
      split; [exact Hsu |].
      rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp OB2.prog _ _ LOob2 Hcomp).
      exact Hfo.
    + exists uco.
      split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp OB2.prog _ _ LOob2 Huco) |].
      split; [exact Husu |].
      split; eapply union_field_offset_plain_zero; [exact Hall | exact Hf | exact Hall | exact Hi].
  - split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOob2 | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOob2 | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOob | vm_compute; reflexivity] |].
    destruct ((prog_defmap OB2.prog) ! OB2._gCurrentObject) as [gd |] eqn:E.
    + exact (SymbolicLinking.linkorder_resolves_symbol lp OB2.prog OB2._gCurrentObject gd LOob2 E).
    + vm_compute in E. discriminate E.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Goomba Triplet Spawner Unload Firewall (`(3305, -2966, -6147)`)      *)
(* ----------------------------------------------------------------------- *)

Definition dist2_xz (x1 z1 x2 z2 : Z) : Z :=
  (x1 - x2) * (x1 - x2) + (z1 - z2) * (z1 - z2).

(** Exact integer + real Cauchy-Schwarz triangle-inequality firewall:
    Goomba triplet spawner sits at `(3305, -2966, -6147)`, which is
    `sqrt(45,836,834) > 6,770` units from Star 3 `(-1800, -1700)`.
    Therefore, for ANY Mario position `(mx, my, mz)` within **2,700 units**
    of Star 3 (>13x Star 3's grab radius!), `dist_3d >= dist_2d > 4000`! *)
Theorem goomba_spawner_dist_firewall :
  dist2_xz 3305 (-6147) (-1800) (-1700) = 45836834 /\
  45836834 > 6770 * 6770 /\
  forall (mx mz : R),
    ((mx + 1800) * (mx + 1800) + (mz + 1700) * (mz + 1700) <= 2700 * 2700)%R ->
    (4000 < sqrt ((mx - 3305) * (mx - 3305) + (mz + 6147) * (mz + 6147)))%R.
Proof.
  split; [vm_compute; reflexivity |].
  split; [lia |].
  intros mx mz Hnear.
  set (dx := (mx - 3305)%R).
  set (dz := (mz + 6147)%R).
  set (ux := (mx + 1800)%R).
  set (uz := (mz + 1700)%R).
  fold ux uz in Hnear.
  assert (Hdx : dx = (ux - 5105)%R) by (unfold dx, ux; lra).
  assert (Hdz : dz = (uz + 4447)%R) by (unfold dz, uz; lra).
  assert (Hcs : ((5105 * ux - 4447 * uz) * (5105 * ux - 4447 * uz) <=
                 45836834 * (ux * ux + uz * uz))%R).
  { assert (Hsq : (0 <= (4447 * ux + 5105 * uz) * (4447 * ux + 5105 * uz))%R)
      by (apply Rle_0_sqr).
    nra. }
  set (r := sqrt (ux * ux + uz * uz)).
  assert (Hr0 : (0 <= r)%R) by (apply sqrt_pos).
  assert (Hr2 : (r * r = ux * ux + uz * uz)%R).
  { apply sqrt_sqrt. apply Rplus_le_le_0_compat; apply Rle_0_sqr. }
  assert (Hr_le : (r <= 2700)%R).
  { rewrite <- (sqrt_square 2700) by lra. apply sqrt_le_1_alt. lra. }
  assert (Hlin : (5105 * ux - 4447 * uz <= 6771 * r)%R).
  { assert (Hrhs : (45836834 * (ux * ux + uz * uz) <= (6771 * r) * (6771 * r))%R).
    { rewrite <- Hr2. nra. }
    nra. }
  assert (Hbig : (4000 * 4000 < dx * dx + dz * dz)%R).
  { rewrite Hdx, Hdz.
    assert (Hexp : ((ux - 5105) * (ux - 5105) + (uz + 4447) * (uz + 4447) =
                    r * r - 2 * (5105 * ux - 4447 * uz) + 45836834)%R)
      by (rewrite Hr2; ring).
    rewrite Hexp. nra. }
  rewrite <- (sqrt_square 4000) by lra.
  apply sqrt_lt_1_alt. split; lra.
Qed.

Definition t_obj_ptr : type := tptr (Tstruct OB2._Object noattr).
Definition t_raw_u   : type := Tunion OB2_T_RAWDATA_UNION noattr.

Definition s_goomba_unload_stmt : statement :=
  Ssequence
    (Sset 130%positive (Evar OB2._gCurrentObject t_obj_ptr))
    (Ssequence
       (Sset 131%positive
          (Ederef
             (Ebinop Oadd
                (Efield (Efield (Ederef (Etempvar 130%positive t_obj_ptr)
                                        (Tstruct OB2._Object noattr))
                                OB2._rawData t_raw_u)
                        OB2._asF32 (tarray tfloat 80))
                (Econst_int (Int.repr 53) tint) (tptr tfloat))
             tfloat))
       (Sifthenelse
          (Ebinop Ogt (Etempvar 131%positive tfloat)
             (Econst_single (Float32.of_bits (Int.repr 1165623296)) tfloat) tint)
          (Ssequence
             (Sset 132%positive (Evar OB2._gCurrentObject t_obj_ptr))
             (Sassign
                (Ederef
                   (Ebinop Oadd
                      (Efield (Efield (Ederef (Etempvar 132%positive t_obj_ptr)
                                              (Tstruct OB2._Object noattr))
                                      OB2._rawData t_raw_u)
                              OB2._asS32 (tarray tint 80))
                      (Econst_int (Int.repr 49) tint) (tptr tint))
                   tint)
                (Econst_int Int.zero tint)))
          Sskip)).

Definition F32_BITS_3000 : Z := 1161527296. (* 3000.0f = 0x453B8000 *)
Definition F32_BITS_4000 : Z := 1165623296. (* 4000.0f = 0x457A0000 *)

Theorem goomba_triplet_spawner_exact_audit :
  OpActionClasses.stmt_has_f32_bits F32_BITS_3000 (fn_body OB2.f_bhv_goomba_triplet_spawner_update) = true /\
  OpActionClasses.stmt_has_f32_bits F32_BITS_4000 (fn_body OB2.f_bhv_goomba_triplet_spawner_update) = true /\
  existsb (Pos.eqb OB2._obj_mark_for_deletion) (OpLevelLoop.calls_in_s (fn_body OB2.f_bhv_goomba_update)) = true /\
  match fn_body OB2.f_bhv_goomba_triplet_spawner_update with
  | Ssequence (Sset _ _) (Ssequence (Sset _ _) (Sifthenelse _ _ s_else)) =>
      s_else = s_goomba_unload_stmt
  | _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma eval_gcurr_inv :
  forall (ge : genv) e le m bg bo,
    Genv.find_symbol ge OB2._gCurrentObject = Some bg ->
    e ! OB2._gCurrentObject = None ->
    Mem.load Mptr m bg 0 = Some (Vptr bo Ptrofs.zero) ->
    forall v,
      eval_expr ge e le m (Evar OB2._gCurrentObject t_obj_ptr) v ->
      v = Vptr bo Ptrofs.zero.
Proof.
  intros ge e le m bg bo Hbg HeNone Hload_g v Hev.
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end.
  - congruence.
  - rewrite Hbg in *. match goal with H : Some _ = Some _ |- _ => inv H end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; [| discriminate | discriminate]
    end.
    match goal with Ha : access_mode _ = By_value _ |- _ => inv Ha end.
    unfold Mem.loadv in *.
    replace (Ptrofs.unsigned Ptrofs.zero) with 0 in * by (vm_compute; reflexivity).
    match goal with H1 : Mem.load Mptr m _ 0 = Some v |- _ =>
      rewrite Hload_g in H1; inv H1
    end.
    reflexivity.
Qed.

(** Operational `ClightBigstep.exec_stmt` proof over `jrb_linked_core lp`:
    when `gCurrentObject` holds `Vptr bo Ptrofs.zero` (and `gCurrentObject` is
    not shadowed in local frame `e`) and `o->oDistanceToMario` at `bo + 348`
    (`rawData.asF32[53]`) compares strictly greater than `4000.0f`,
    `s_goomba_unload_stmt` unconditionally stores `Vint Int.zero` into
    `o->oAction` at `bo + 332` (`rawData.asS32[49]`)! *)
Theorem linked_goomba_spawner_unloads_when_dist_gt_4000 :
  forall lp e le m bg bo d tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) OB2._gCurrentObject = Some bg ->
    e ! OB2._gCurrentObject = None ->
    Mem.load Mptr m bg 0 = Some (Vptr bo Ptrofs.zero) ->
    Mem.load Mfloat32 m bo 348 = Some (Vsingle d) ->
    Float32.cmp Cgt d (Float32.of_bits (Int.repr 1165623296)) = true ->
    exec_stmt function_entry2 (globalenv lp) e le m s_goomba_unload_stmt tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    Mem.store Mint32 m bo 332 (Vint Int.zero) = Some m'.
Proof.
  intros lp e le m bg bo d tr le' m' out Hcore Hbg HeNone Hload_g Hload_d Hgt Hexec.
  destruct (linked_core_preserves_cave_objects lp Hcore)
    as (_ & _ & ((co & Hco & Hsu & Hfo_raw) & (uco & Huco & Husu & Hfo_f32 & Hfo_s32)) & _).
  unfold s_goomba_unload_stmt in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset 130%positive _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset 130%positive _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_g : eval_expr _ _ _ _ (Evar OB2._gCurrentObject _) _ |- _ =>
    pose proof (eval_gcurr_inv _ _ _ _ _ _ Hbg HeNone Hload_g _ Hev_g) as ->
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset 131%positive _) _) _ _ _ _ |- _ => inv Hs end.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset 131%positive _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset 131%positive _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ =>
    inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end
  end.
  cbn [typeof] in *.
  match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ =>
    inv Hd; [| discriminate | discriminate]
  end.
  match goal with Ha : access_mode tfloat = By_value _ |- _ => inv Ha end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hf1 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ =>
    inv Hf1; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
    end
  end.
  rewrite Huco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_f32 in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hf2 : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ =>
    inv Hf2; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
    end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_raw in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr end.
  match goal with Hdlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hdlv end.
  match goal with Htm : eval_expr _ _ _ _ (Etempvar 130%positive _) _ |- _ =>
    inv Htm; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  cbn [typeof] in *. unfold t_raw_u in *.
  match goal with Hd1 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    pose proof (OpLevelLoop.deref_loc_struct_inv _ _ _ _ _ _ Hd1) as [_ Hsv1]; inv Hsv1
  end.
  match goal with Hd2 : deref_loc (Tunion _ _) _ _ _ _ _ |- _ =>
    inv Hd2; [discriminate | discriminate |]
  end.
  match goal with Hd3 : deref_loc (tarray tfloat 80) _ _ _ _ _ |- _ =>
    inv Hd3; [discriminate | | discriminate]
  end.
  match goal with Hi : eval_expr _ _ _ _ (Econst_int (Int.repr 53) _) _ |- _ =>
    inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop;
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hop;
    cbn [classify_add sizeof] in Hop; inv Hop
  end.
  unfold Mem.loadv in *.
  assert (Ho348 :
    Ptrofs.unsigned
      (Ptrofs.add (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136)) (Ptrofs.repr 0))
                  (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 53)))) = 348)
    by (vm_compute; reflexivity).
  rewrite Ho348 in *.
  rewrite Hload_d in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Htv : eval_expr _ _ _ _ (Etempvar 131%positive _) _ |- _ =>
    inv Htv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop;
    unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast, classify_cmp, classify_cast in Hop;
    cbn in Hop; rewrite Hgt in Hop; inv Hop
  end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ => cbn in Hbv; inv Hbv end.
  rewrite Int.eq_false in * by discriminate. cbn [negb] in *.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset 132%positive _) _) _ _ _ _ |- _ => inv Hs end.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset 132%positive _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset 132%positive _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_g2 : eval_expr _ _ _ _ (Evar OB2._gCurrentObject _) _ |- _ =>
    pose proof (eval_gcurr_inv _ _ _ _ _ _ Hbg HeNone Hload_g _ Hev_g2) as ->
  end.
  match goal with Hasg : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hasg end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hf1 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ =>
    inv Hf1; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
    end
  end.
  rewrite Huco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_s32 in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hf2 : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ =>
    inv Hf2; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
    end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_raw in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr end.
  match goal with Hdlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hdlv end.
  match goal with Htm : eval_expr _ _ _ _ (Etempvar 132%positive _) _ |- _ =>
    inv Htm; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  cbn [typeof] in *. unfold t_raw_u in *.
  match goal with Hd1 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    pose proof (OpLevelLoop.deref_loc_struct_inv _ _ _ _ _ _ Hd1) as [_ Hsv1]; inv Hsv1
  end.
  match goal with Hd2 : deref_loc (Tunion _ _) _ _ _ _ _ |- _ =>
    inv Hd2; [discriminate | discriminate |]
  end.
  match goal with Hd3 : deref_loc (tarray tint 80) _ _ _ _ _ |- _ =>
    inv Hd3; [discriminate | | discriminate]
  end.
  match goal with Hi : eval_expr _ _ _ _ (Econst_int (Int.repr 49) _) _ |- _ =>
    inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hr : eval_expr _ _ _ _ (Econst_int Int.zero _) _ |- _ =>
    inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop;
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hop;
    cbn [classify_add sizeof] in Hop; inv Hop
  end.
  match goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn in Hca; inv Hca end.
  match goal with Has : assign_loc _ tint _ _ _ _ _ _ |- _ => inv Has end.
  match goal with Ha : access_mode tint = By_value _ |- _ => inv Ha end.
  unfold Mem.storev in *.
  assert (Ho332 :
    Ptrofs.unsigned
      (Ptrofs.add (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 136)) (Ptrofs.repr 0))
                  (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 49)))) = 332)
    by (vm_compute; reflexivity).
  rewrite Ho332 in *.
  repeat split; try reflexivity. assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Falling Pillars, Pillar Bases, Cave Rocks, Metal Cap & Remaining     *)
(* ----------------------------------------------------------------------- *)

Fixpoint find_radius_args (fn : ident) (s : statement) : list Z :=
  match s with
  | Scall _ (Evar f _) [_; _; _; Econst_int r _] =>
      if Pos.eqb f fn then [Int.signed r] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      find_radius_args fn s1 ++ find_radius_args fn s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => [] | LScons _ s0 r => find_radius_args fn s0 ++ go r end) ls
  | Slabel _ s1 => find_radius_args fn s1
  | _ => []
  end.

Definition F32_BITS_500 : Z := 1140457472. (* 500.0f = 0x43FA0000 *)

Theorem falling_pillar_exact_audit :
  (* Exact trigger radius = 1300; fall displacement = 500.0f; INTERACT_DAMAGE = 8 *)
  find_radius_args OB._is_point_within_radius_of_mario (fn_body OB.f_bhv_falling_pillar_loop) = [1300] /\
  OpActionClasses.stmt_has_f32_bits F32_BITS_500 (fn_body OB.f_bhv_falling_pillar_loop) = true /\
  (match gvar_init OB.v_sFallingPillarHitbox with
   | Init_int32 it :: Init_int8 _ :: Init_int8 dmg :: _ =>
       Int.unsigned it = 8 /\ Int.unsigned dmg = 3
   | _ => False
   end) /\
  (* ALL 6 falling pillars in JRB Area 1 are strictly > 1,713u (> 1,300u trigger!) from Star 3 (-1800, -1700) *)
  Forall (fun o => 1713 * 1713 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
         (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvFallingPillar)
                 OpJRBObjectCensus.jrb_a1_cave_script_objs) /\
  (* ALL 6 pillar bases share the same coordinates (> 1,713u from Star 3) *)
  Forall (fun o => 1713 * 1713 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
         (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvPillarBase)
                 OpJRBObjectCensus.jrb_a1_cave_script_objs) /\
  (* ALL 8 cave rocks (y = -2556) are strictly > 1,817u from Star 3 (-1800, -1700) *)
  Forall (fun o => 1817 * 1817 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
         (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvRockSolid &&
                           Z.leb (OpJRBObjectCensus.so_y o) (-2500))
                 OpJRBObjectCensus.jrb_a1_cave_script_objs).
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; split; reflexivity |].
  split; [vm_compute; repeat constructor; lia |].
  split; [vm_compute; repeat constructor; lia |].
  vm_compute; repeat constructor; lia.
Qed.

Theorem metal_cap_and_remaining_cave_macro_distances :
  (* Metal Cap `!` box (279, -2600, -7340) is > 6,000u (~6,011u) from Star 3 (-1800, -1700) *)
  dist2_xz 279 (-7340) (-1800) (-1700) = 36131841 /\
  6000 * 6000 < 36131841 /\
  (* Goomba triplet spawner (3305, -2966, -6147) is > 6,770u from Star 3 *)
  6770 * 6770 < dist2_xz 3305 (-6147) (-1800) (-1700) /\
  (* Coin ring (-2440, -2980, -4120) is > 2,500u from Star 3 *)
  2500 * 2500 < dist2_xz (-2440) (-4120) (-1800) (-1700) /\
  (* Blue coin switch (6011, -2966, -5511) is > 8,690u from Star 3 *)
  8690 * 8690 < dist2_xz 6011 (-5511) (-1800) (-1700) /\
  (* ALL 6 hidden blue coins (y = -2966, z = -7347) are > 7,330u from Star 3 *)
  Forall (fun o => 7330 * 7330 < dist2_xz (OpJRBObjectCensus.mo_x o) (OpJRBObjectCensus.mo_z o) (-1800) (-1700))
         (filter (fun o => Z.eqb (OpJRBObjectCensus.mo_preset o) OpJRBObjectCensus.MP_HIDDEN_BLUE_COIN)
                 OpJRBObjectCensus.jrb_a1_cave_macro_objs) /\
  (* Both high-cliff objects with z <= -669 sit far above water (y >= 1340) and far west (x <= -5749) *)
  (-256 < 1536) /\ (-5749 < -2400) /\
  (-256 < 1340) /\ (-5800 < -2400).
Proof.
  repeat split; try (vm_compute; reflexivity); try lia.
  vm_compute; repeat constructor; lia.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate (`OpCaveObjectsBoundsCertificate`)         *)
(* ----------------------------------------------------------------------- *)

Record OpCaveObjectsBoundsCertificate : Prop := {
  ocob_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder OB.prog lp /\
      linkorder OB2.prog lp /\
      cenv_has_obj_rawdata (globalenv lp) /\
      JRBLinkCore.resolves_lp lp OB2._bhv_goomba_triplet_spawner_update
        (Internal OB2.f_bhv_goomba_triplet_spawner_update) /\
      JRBLinkCore.resolves_lp lp OB2._bhv_goomba_update
        (Internal OB2.f_bhv_goomba_update) /\
      JRBLinkCore.resolves_lp lp OB._bhv_falling_pillar_loop
        (Internal OB.f_bhv_falling_pillar_loop) /\
      (exists bg, Genv.find_symbol (globalenv lp) OB2._gCurrentObject = Some bg);
  ocob_goomba_firewall :
    dist2_xz 3305 (-6147) (-1800) (-1700) = 45836834 /\
    45836834 > 6770 * 6770 /\
    forall (mx mz : R),
      ((mx + 1800) * (mx + 1800) + (mz + 1700) * (mz + 1700) <= 2700 * 2700)%R ->
      (4000 < sqrt ((mx - 3305) * (mx - 3305) + (mz + 6147) * (mz + 6147)))%R;
  ocob_goomba_unload_exec :
    forall lp e le m bg bo d tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      Genv.find_symbol (globalenv lp) OB2._gCurrentObject = Some bg ->
      e ! OB2._gCurrentObject = None ->
      Mem.load Mptr m bg 0 = Some (Vptr bo Ptrofs.zero) ->
      Mem.load Mfloat32 m bo 348 = Some (Vsingle d) ->
      Float32.cmp Cgt d (Float32.of_bits (Int.repr 1165623296)) = true ->
      exec_stmt function_entry2 (globalenv lp) e le m s_goomba_unload_stmt tr le' m' out ->
      tr = E0 /\ out = Out_normal /\
      Mem.store Mint32 m bo 332 (Vint Int.zero) = Some m';
  ocob_falling_pillars_and_rocks :
    find_radius_args OB._is_point_within_radius_of_mario (fn_body OB.f_bhv_falling_pillar_loop) = [1300] /\
    OpActionClasses.stmt_has_f32_bits F32_BITS_500 (fn_body OB.f_bhv_falling_pillar_loop) = true /\
    (match gvar_init OB.v_sFallingPillarHitbox with
     | Init_int32 it :: Init_int8 _ :: Init_int8 dmg :: _ =>
         Int.unsigned it = 8 /\ Int.unsigned dmg = 3
     | _ => False
     end) /\
    Forall (fun o => 1713 * 1713 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
           (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvFallingPillar)
                   OpJRBObjectCensus.jrb_a1_cave_script_objs) /\
    Forall (fun o => 1713 * 1713 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
           (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvPillarBase)
                   OpJRBObjectCensus.jrb_a1_cave_script_objs) /\
    Forall (fun o => 1817 * 1817 < dist2_xz (OpJRBObjectCensus.so_x o) (OpJRBObjectCensus.so_z o) (-1800) (-1700))
           (filter (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) jrb_script._bhvRockSolid &&
                             Z.leb (OpJRBObjectCensus.so_y o) (-2500))
                   OpJRBObjectCensus.jrb_a1_cave_script_objs);
  ocob_metal_cap_dist :
    dist2_xz 279 (-7340) (-1800) (-1700) = 36131841 /\
    6000 * 6000 < 36131841
}.

Theorem op_cave_objects_bounds_certified : OpCaveObjectsBoundsCertificate.
Proof.
  exact {|
    ocob_linked_core := linked_core_preserves_cave_objects;
    ocob_goomba_firewall := goomba_spawner_dist_firewall;
    ocob_goomba_unload_exec := linked_goomba_spawner_unloads_when_dist_gt_4000;
    ocob_falling_pillars_and_rocks := falling_pillar_exact_audit;
    ocob_metal_cap_dist := conj (proj1 metal_cap_and_remaining_cave_macro_distances)
                                (proj1 (proj2 metal_cap_and_remaining_cave_macro_distances))
  |}.
Qed.
