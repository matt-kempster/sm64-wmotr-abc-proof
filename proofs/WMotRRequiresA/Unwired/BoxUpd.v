(* ======================================================================= *)
(* BoxUpd.v -- the exclamation box's own code keeps its place (LidPlace,     *)
(* box_at_home).  Only oPosY changes, in actions 2 and 3.                    *)
(*   vel_run    cur_obj_compute_vel_xz with oForwardVel = 0: oVelX, oVelZ 0  *)
(*   mvg_run    cur_obj_move_using_vel_and_gravity: x and z stay in their    *)
(*              unit, y and oVelY by the bounds of oGravity                  *)
(*   act3_run   exclamation_box_act_3: one update of the hit box             *)
(* THE TABLE (vendor behaviors/exclamation_box.inc.c; H = oHomeY = the       *)
(* spawn y; clause = LidPlace.boxs).  Every action first runs                *)
(* cur_obj_scale(2.0), so the scale is 2 whenever the mesh loads.            *)
(*  script  first run only: oFlags |= 0, 3; collisionData; oHomeX/Y/Z = oPos *)
(*          (so oHomeY = H, asked once the saved command is the loop, 32)    *)
(*  act 0   no place cell; next action 1 or 2, y = H                         *)
(*  act 1   no place cell; timer 0 spawns the mark (another slot); y = H     *)
(*  act 2   timer 0: oPosY = oHomeY (so y = H from timer 1 on, and whatever  *)
(*          y action 5 left, inside H - 64 .. H + 240, is forgotten);        *)
(*          obj_set_hitbox: oFlags |= 30; hit: oVelY = 30, oGravity = -8,    *)
(*          action 3; then the load, at scale 2, y inside the range          *)
(*  act 3   timers 0 .. 7: velY += gravity, y += velY: -8 .. +30 a frame, 8  *)
(*          frames; velY < 0 clears velY and gravity; x, z += 0 because      *)
(*          oForwardVel = 0 (never written by the box); scale squashed (no   *)
(*          load); action 4 at timer 7                                       *)
(*  act 4   spawns (other slots); oFlags |= 14; action 5 or deleted; y stays *)
(*  act 5   no place cell; action 2 after 300 frames                         *)
(*  tail    oFlags bits 1, 2, 4, 9, 11 are 0, so it moves nothing; bit 3     *)
(*          turns the face angle, which scale 2 surfaces do not ask about    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers math_util.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlace LidStep LidMove.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).
Module BA := behavior_actions.
Module OH := object_helpers.

(* the slot's cells P, as a region *)
Definition Rg (Ob : block) (oo : Z) (P : Z -> Prop) : reg := fun b z => b = Ob /\ P (z - oo).
Definition Pv (d : Z) : Prop := 172 <= d < 176 \/ 180 <= d < 184.          (* oVelX, oVelZ *)
Definition Pm (d : Z) : Prop := 160 <= d < 172 \/ 176 <= d < 180.          (* oPosX/Y/Z, oVelY *)
(* action 3: scale, those, oGraphYOffset, oGravity, the box's three cells, oAction *)
Definition P3 (d : Z) : Prop := 44 <= d < 56 \/ 160 <= d < 184 \/ 220 <= d < 224 \/ 228 <= d < 232 \/ 244 <= d < 256 \/ 332 <= d < 336.
Lemma zero_mul : forall f s, fin 0 0 f -> fb 1 s -> fin 0 0 (Float32.mul f s).
Proof.
  intros f s F S. apply (fb_fin 0). apply (mul_fb 0 1); [ lia | | exact S ]. apply (fb_fin 0). exact F.
Qed.
Lemma fin_le : forall a b c d f, c <= a -> b <= d -> fin a b f -> fin c d f.
Proof. intros a b c d f H1 H2 (F & A & B). split; [ exact F | ]. apply IZR_le in H1, H2. split; lra. Qed.
(* fixed cells of the slot *)
Definition cel (m : mem) (Ob : block) (z lo hi : Z) : Prop := exists f, Mem.load Mfloat32 m Ob z = Some (Vsingle f) /\ fin lo hi f.

Ltac stk := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg, Pv, Pm, P3; intros; split; [ reflexivity | num ] ] ]); clear F end end; clear S; evs.
Lemma bop_ptrn : forall ge m sg a t1 b o v (K : val -> Prop), (exists n, t1 = Tarray (Tfloat F32 a) n a) \/ t1 = Tpointer (Tfloat F32 a) a ->
  (forall o', K (Vptr b o')) -> bop ge m Oadd t1 (Tint I32 sg a) (Vptr b o) v K.
Proof.
  intros ge m sg a t1 b o v K T H. unfold bop.
  assert (G : forall v0, sem_binary_operation ge Oadd (Vptr b o) t1 v (Tint I32 sg a) m = Some v0 -> K v0).
  { intros v0 E. destruct T as [(n & ->) | ->]; destruct v; cbn in E; try discriminate E; injection E as <-; apply H. }
  destruct T as [(n & ->) | ->]; cbn [classify_add typeconv remove_attributes change_attributes]; destruct sg; destruct v; try exact G;
    cbn; try apply H; destruct (szT _); auto.
Qed.
(* one sine read: the index is not looked at *)
Ltac sinr Sn := intros ? _; evs; stps; let b0 := fresh "b0" in let Eb := fresh "Eb" in intros b0 Eb; evs; apply cst_any; intros; apply bop_any; intros;
  repeat (apply bop_ptrn; [ first [ left; eexists; reflexivity | right; reflexivity ] | intros ? ]); evs;
  let w := fresh "w" in let Lw := fresh "Lw" in intros w Lw;
  let f := fresh "f" in let Bf := fresh "Bf" in destruct (proj1 (proj2 (Sn _ Eb)) _ _ Lw) as (f & -> & Bf); clear Lw; evs.
Ltac gk := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fop | (split; [ reflexivity | ]) | stk ]; rewrite ?add_repr; cbn [Z.add]; evs).

(* a sine whose value is not looked at *)
Ltac sny := let b0 := fresh "b0" in intros b0 _; apply cst_any; intros ?; apply bop_any; intros ?;
  repeat (apply bop_ptrn; [ first [ left; eexists; reflexivity | right; reflexivity ] | intros ? ]).
Ltac gu := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | sny | ldk | ldu | fop | (split; [ reflexivity | ]) | stk | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
Local Transparent Float32.cmp Float32.compare.
Lemma ge0 : forall f hi lo, Float32.cmp Clt f (Float32.of_bits (Int.repr 0)) = false -> fin lo hi f -> 0 <= hi -> fin 0 hi f.
Proof.
  intros f hi lo H (F & L & R) Hh. split; [ exact F | split; [ | exact R ] ]. unfold Float32.cmp, Float32.compare in H.
  rewrite Binary.Bcompare_correct in H by (try exact F; reflexivity).
  destruct (Raux.Rcompare_spec (R2 f) (R2 (Float32.of_bits (Int.repr 0)))) as [A | A | A]; cbn in H; try discriminate H.
  all: change (R2 (Float32.of_bits (Int.repr 0))) with 0%R in A; lra.
Qed.
Lemma fz : fin 0 0 (Float32.of_bits (Int.repr 0)).
Proof. split; [ reflexivity | ]. change (Binary.B2R 24 128 (Float32.of_bits (Int.repr 0))) with 0%R. lra. Qed.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis SinO : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Lemma cel_fr : forall P m m' z lo hi, fr (RG P) m m' -> (forall i, z <= i < z + 4 -> ~ P (i - oo)) -> cel m Ob z lo hi -> cel m' Ob z lo hi.
Proof. intros P m m' z lo hi F N (f & L & B). exists f. split; [ | exact B ]. apply (fr_keep _ _ _ _ _ _ _ F L). intros i Hi (_ & K). exact (N i Hi K). Qed.
Lemma ld_fr : forall P ch m m' z v, fr (RG P) m m' -> (forall i, z <= i < z + size_chunk ch -> ~ P (i - oo)) -> Mem.load ch m Ob z = Some v -> Mem.load ch m' Ob z = Some v.
Proof. intros P ch m m' z v F N L. apply (fr_keep _ _ _ _ _ _ _ F L). intros i Hi (_ & K). exact (N i Hi K). Qed.
Lemma cur_fr : forall P m m', fr (RG P) m m' -> cur m -> cur m'.
Proof. intros P m m' F L. apply (fr_keep _ _ _ _ _ _ _ F L). intros i Hi (K & _). exact (Nco K). Qed.
Lemma sin_fr : forall P m m', fr (RG P) m m' -> sine_ok ge m -> sine_ok ge m'.
Proof. intros P m m' F S. apply (sine_keep _ _ _ _ F); [ | exact S ]. intros b z E (K & _). exact (SinO b E K). Qed.

Theorem vel_run : forall m t m' vr, cur m -> sine_ok ge m -> cel m Ob (oo + 184) 0 0 ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_compute_vel_xz) [] t m' vr ->
  fr (RG Pv) m m' /\ cel m' Ob (oo + 172) 0 0 /\ cel m' Ob (oo + 180) 0 0.
Proof.
  intros m t m' vr Lc Sn (fv & Lf & Bf0) H. pose proof (fr_refl (RG Pv) m) as F.
  fstart OH.f_cur_obj_compute_vel_xz. gk. sinr Sn. gk.
  match goal with F1 : fr _ m ?mm |- _ => pose proof (sin_fr _ _ _ F1 Sn) as Sn' end.
  sinr Sn'. gk. unfold Post; evs. split; [ assumption | ].
  split; eexists; (split; [ kept | apply zero_mul; assumption ]).
Qed.
(* it reads only *)
Theorem bnd_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_within_12k_bounds) [] t m' vr -> m' = m.
Proof.
  intros m t m' vr Lc H. fstart OH.f_cur_obj_within_12k_bounds.
  repeat (first [ stp | gl | ldk | ldu | (split; [ reflexivity | ]) | progress anyv | apply cond_any ]; evs).
  all: unfold Post; evs; reflexivity.
Qed.

Hypothesis Fbnd : is_fn ge OH._cur_obj_within_12k_bounds OH.f_cur_obj_within_12k_bounds.
Hypothesis Fvel : is_fn ge OH._cur_obj_compute_vel_xz OH.f_cur_obj_compute_vel_xz.
Hypothesis Fmvg : is_fn ge OH._cur_obj_move_using_vel_and_gravity OH.f_cur_obj_move_using_vel_and_gravity.
Hypothesis Fmfg : is_fn ge OH._cur_obj_move_using_fvel_and_gravity OH.f_cur_obj_move_using_fvel_and_gravity.

Theorem mvg_run : forall m t m' vr x c d z, -20000 <= x <= 20000 -> -30000 <= c -> d <= 30000 -> -20000 <= z <= 20000 -> cur m ->
  cel m Ob (oo + 160) x (x + 1) -> cel m Ob (oo + 164) c d -> cel m Ob (oo + 168) z (z + 1) ->
  cel m Ob (oo + 172) 0 0 -> cel m Ob (oo + 180) 0 0 -> cel m Ob (oo + 176) 0 30 -> cel m Ob (oo + 228) (-8) 0 ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_move_using_vel_and_gravity) [] t m' vr ->
  fr (RG Pm) m m' /\ cel m' Ob (oo + 160) x (x + 1) /\ cel m' Ob (oo + 164) (c - 8) (d + 30) /\ cel m' Ob (oo + 168) z (z + 1)
    /\ cel m' Ob (oo + 176) (-8) 30.
Proof.
  intros m t m' vr x c d z Hx Hc Hd Hz Lc (f0 & L0 & B0) (f1 & L1 & B1) (f2 & L2 & B2) (g0 & G0 & C0) (g2 & G2 & C2) (g1 & G1 & C1) (gr & G3 & C3) H.
  pose proof (fr_refl (RG Pm) m) as F. fstart OH.f_cur_obj_move_using_vel_and_gravity.
  stps. callee Fbnd m1 EV1. apply (bnd_run _ _ _ _ Lc) in EV1. subst m1. evs. stp. apply cond_any.
  - gk. unfold Post; evs. split; [ assumption | ].
    split; [ eexists; split; [ kept | ] | split; [ eexists; split; [ kept | ] | split; eexists; (split; [ kept | ]) ] ].
    + replace x with (x + 0) by lia. replace (x + 0 + 1) with (x + 1 + 0) by lia. apply add_fin; try lia; assumption.
    + replace (c - 8) with (c + (0 + -8)) by lia. replace (d + 30) with (d + (30 + 0)) by lia. apply add_fin; try lia; [ exact B1 | apply add_fin; try lia; assumption ].
    + replace z with (z + 0) by lia. replace (z + 0 + 1) with (z + 1 + 0) by lia. apply add_fin; try lia; assumption.
    + apply (add_fin 0 30 (-8) 0); try lia; assumption.
  - gk. unfold Post; evs. split; [ assumption | ].
    split; [ exists f0; auto | split; [ exists f1 | split; [ exists f2; auto | exists g1 ] ] ]; (split; [ assumption | ]).
    + eapply fin_le; [ | | exact B1 ]; lia.
    + eapply fin_le; [ | | exact C1 ]; lia.
Qed.
Theorem mfg_run : forall m t m' vr x c d z, -20000 <= x <= 20000 -> -30000 <= c -> d <= 30000 -> -20000 <= z <= 20000 -> cur m -> sine_ok ge m ->
  cel m Ob (oo + 160) x (x + 1) -> cel m Ob (oo + 164) c d -> cel m Ob (oo + 168) z (z + 1) ->
  cel m Ob (oo + 184) 0 0 -> cel m Ob (oo + 176) 0 30 -> cel m Ob (oo + 228) (-8) 0 ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_move_using_fvel_and_gravity) [] t m' vr ->
  fr (RG P3) m m' /\ cel m' Ob (oo + 160) x (x + 1) /\ cel m' Ob (oo + 164) (c - 8) (d + 30) /\ cel m' Ob (oo + 168) z (z + 1)
    /\ cel m' Ob (oo + 176) (-8) 30 /\ fr (RG (fun d => Pv d \/ Pm d)) m m'.
Proof.
  intros m t m' vr x c d z Hx Hc Hd Hz Lc Sn B0 B1 B2 Bf Bv Bg H. fstart OH.f_cur_obj_move_using_fvel_and_gravity.
  stps. callee Fvel m1 EV1. destruct (vel_run _ _ _ _ Lc Sn Bf EV1) as (F1 & V0 & V2). evs.
  stps. callee Fmvg m2 EV2. unfold Post; evs.
  assert (Cl : forall a lo hi, a = 160 \/ a = 164 \/ a = 168 \/ a = 176 \/ a = 228 -> cel m Ob (oo + a) lo hi -> cel m1 Ob (oo + a) lo hi).
  { intros a lo hi Ha. apply (cel_fr _ _ _ _ _ _ F1). unfold Pv. intros. lia. }
  destruct (mvg_run _ _ _ _ x c d z Hx Hc Hd Hz (cur_fr _ _ _ F1 Lc) (Cl 160 _ _ ltac:(auto) B0) (Cl 164 _ _ ltac:(auto) B1) (Cl 168 _ _ ltac:(auto) B2)
    V0 V2 (Cl 176 _ _ ltac:(auto) Bv) (Cl 228 _ _ ltac:(auto 6) Bg) EV2) as (F2 & R).
  assert (Fc : fr (RG (fun d => Pv d \/ Pm d)) m m2).
  { eapply fr_trans; [ refine (fr_impl _ _ _ _ _ F1) | refine (fr_impl _ _ _ _ _ F2) ]; intros b i _ (E & K); (split; [ exact E | tauto ]). }
  destruct R as (R1 & R2' & R3 & R4). split; [ | exact (conj R1 (conj R2' (conj R3 (conj R4 Fc)))) ].
  refine (fr_impl _ _ _ _ _ Fc). intros b i _ (E & K). split; [ exact E | unfold Pv, Pm, P3 in *; lia ].
Qed.

(* one update of the hit box: x and z stay; y moves by -8 .. 30 *)
Theorem act3_run : forall m t0 m' vr x c d z t, -20000 <= x <= 20000 -> -30000 <= c -> d <= 30000 -> -20000 <= z <= 20000 ->
  at_lid Ob bco oo m 3 t -> 0 <= t <= 7 -> sine_ok ge m ->
  cel m Ob (oo + 160) x (x + 1) -> cel m Ob (oo + 164) c d -> cel m Ob (oo + 168) z (z + 1) ->
  cel m Ob (oo + 184) 0 0 -> cel m Ob (oo + 176) 0 30 -> cel m Ob (oo + 228) (-8) 0 ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_3) [] t0 m' vr ->
  fr (RG P3) m m' /\ at_lid Ob bco oo m' (if t =? 7 then 4 else 3) t
    /\ cel m' Ob (oo + 160) x (x + 1) /\ cel m' Ob (oo + 164) (c - 8) (d + 30) /\ cel m' Ob (oo + 168) z (z + 1)
    /\ cel m' Ob (oo + 184) 0 0 /\ cel m' Ob (oo + 176) 0 30 /\ cel m' Ob (oo + 228) (-8) 0.
Proof.
  intros m t0 m' vr x c d z t Hx Hc Hd Hz (Lc & La & Lt) Ht Sn B0 B1 B2 Bf Bv Bg H.
  assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  fstartv BA.f_exclamation_box_act_3.
  match goal with A : Mem.alloc m 0 _ = (?ma, ?bl) |- _ => rename A into Al, ma into ma0, bl into b end.
  assert (AK : forall ch b' q v, Mem.load ch m b' q = Some v -> Mem.load ch ma0 b' q = Some v) by (intros; eapply alloc_keep; eassumption).
  assert (AC : forall q lo hi, cel m Ob q lo hi -> cel ma0 Ob q lo hi) by (intros q lo hi (f & L & B); exists f; auto).
  assert (Nb1 : Ob <> b) by (intros E; apply load_valid in La; rewrite E in La; exact (Mem.fresh_block_alloc _ _ _ _ _ Al La)).
  assert (Nb2 : bco <> b) by (intros E; apply load_valid in Lc; rewrite E in Lc; exact (Mem.fresh_block_alloc _ _ _ _ _ Al Lc)).
  stps. callee Fmfg m2 EV2.
  destruct (mfg_run _ _ _ _ x c d z Hx Hc Hd Hz (AK _ _ _ _ Lc) (sine_alloc ge _ _ _ _ Al Sn) (AC _ _ _ B0) (AC _ _ _ B1) (AC _ _ _ B2) (AC _ _ _ Bf) (AC _ _ _ Bv) (AC _ _ _ Bg) EV2)
    as (F & (f0 & L0 & C0) & (f1 & L1 & C1) & (f2 & L2 & C2) & (g & Lg & Cg) & F0).
  assert (Mk : forall ch a v, a = 184 \/ a = 228 \/ a = 332 \/ a = 340 -> size_chunk ch = 4 -> Mem.load ch m Ob (oo + a) = Some v -> Mem.load ch m2 Ob (oo + a) = Some v).
  { intros ch a v Ha Sz L. apply (ld_fr _ _ _ _ _ _ F0); [ rewrite Sz; unfold Pv, Pm; intros; lia | exact (AK _ _ _ _ L) ]. }
  destruct Bf as (fv & Lf & Cf). destruct Bg as (gr & Lr & Cr).
  apply Mk in Lf; [ | lia | reflexivity ]. apply Mk in Lr; [ | lia | reflexivity ]. apply Mk in La; [ | lia | reflexivity ]. apply Mk in Lt; [ | lia | reflexivity ].
  apply (AK Mint32) in Lc. apply (cur_fr _ _ _ F) in Lc. apply (sine_alloc ge _ _ _ _ Al) in Sn. apply (sin_fr _ _ _ F) in Sn.
  clear Mk F0 B0 B1 B2 Bv EV2 AC. evs. gk.
  intros vb Ev. change (Some (Val.of_bool (Float32.cmp Clt g (Float32.of_bits (Int.repr 0)))) = Some vb) in Ev.
  destruct (Float32.cmp Clt g _) eqn:Cz; injection Ev as <-; unfold Val.of_bool, Vtrue, Vfalse; evs; gu.
  all: rewrite ?eq_repr by lia; destruct (t =? 7) eqn:E7; gu.
  all: unfold Post; evs; intros mf Fr; rewrite ?E7; unfold blocks_of_env, block_of_binding in Fr; cbn [PTree.elements] in Fr.
  all: match type of Fr with Mem.free_list ?mm _ = _ => match goal with Ff : fr _ ?mz mm |- _ => change (Mem.free_list mm [(b, 0, sizeof ge (tarray tuchar 4))] = Some mf) in Fr;
    assert (FF : fr (RG P3) m mf) by (refine (fr_local _ _ _ _ _ _ _ Al _ Fr); refine (fr_impl _ _ _ _ _ Ff); intros; left; assumption);
    assert (KF : forall ch b' q v, b' <> b -> Mem.load ch mm b' q = Some v -> Mem.load ch mf b' q = Some v)
      by (intros ch b' q v' Nb Lq; cbn [Mem.free_list] in Fr; destruct (Mem.free mm b 0 _) as [mg|] eqn:Eg; [ | discriminate Fr ]; injection Fr as <-;
          rewrite (Mem.load_free _ _ _ _ _ Eg) by (left; exact Nb); exact Lq) end end.
  all: split; [ exact FF | ].
  all: split; [ split; [ | split ]; apply KF; try assumption; kept | ].
  all: repeat split; eexists; (split; [ apply KF; [ exact Nb1 | kept ] | first [ assumption | exact fz | (apply (fin_le 0 0); [ lia | lia | exact fz ])
    | eapply ge0; [ eassumption | eassumption | lia ] ] ]).
Qed.
End B.
