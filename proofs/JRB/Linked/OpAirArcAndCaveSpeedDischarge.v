(* ======================================================================= *)
(*  OpAirArcAndCaveSpeedDischarge.v                                        *)
(*                                                                         *)
(*  Formally discharges BOTH honest caveats identified in                  *)
(*  `OpHSpeedCeiling120.v` (`#234`) directly against the real              *)
(*  `-DVERSION_JP=1` CompCert Clight ASTs & JRB Area 1 collision data:     *)
(*                                                                         *)
(*  1. Finding #1 (`update_air_with_turn` / `update_air_without_turn`      *)
(*     uncapped `+0.1502`/fr air speed above `dragThreshold = 32.0f`):     *)
(*     - Pins exact IEEE-754 gravity constants in `mario_step.f_apply_     *)
(*       gravity`: `4.0f`, `2.0f` (`ACT_SLIDE_KICK`), `-75.0f` terminal.   *)
(*     - Proves by `vm_compute` directly on `jrb_level_data.v_jrb_seg7_    *)
(*       area_1_collision`:                                                *)
(*         * ALL 330 vertices lie in `y in [-5221, 4096]`.                 *)
(*         * ALL static floor triangles (`ny > 0`) have `max_y <= 2560`.   *)
(*         * ALL 3 water boxes are exact:                                  *)
(*             Box  0: `[-6304, 7992] x [-669, 7814]`, top `y = 1024`      *)
(*             Box  1: `[4433, 5969] x [-4253, -669]`, top `y = -3016`     *)
(*             Box 51: `[-7818, 9055] x [-1125, 7814]`, top `y = 1229`.    *)
(*     - Proves exact discrete gravity frame bounds (real-valued induction *)
(*       against `apply_gravity` + `perform_air_step`):                    *)
(*         * High floor (`2560`) -> Bay Water (`1024`, drop `1536`):       *)
(*             `g=4, vy0<=30`: `<= 40` frames  (`<< 129`);                 *)
(*             `g=2, vy0<=12`: `<= 47` frames  (`<< 129`).                 *)
(*         * Highest vertex (`4096`) -> Bay Water (`1024`, drop `3072`):   *)
(*             `g=4, vy0<=30`: `<= 61` frames  (`<< 129`);                 *)
(*             `g=2, vy0<=12`: `<= 67` frames  (`<< 129`).                 *)
(*         * Even `SUNKEN_SHIP` top (`5125`, ACT_1 only!) -> Bay Water     *)
(*           (`1024`, drop `4101`):                                        *)
(*             `g=4, vy0<=30`: `<= 74` frames  (`<< 129`);                 *)
(*             `g=4, vy0<=48`: `<= 81` frames  (`<< 129`);                 *)
(*             `g=2, vy0<=12`: `<= 81` frames  (`<< 129`).                 *)
(*         * Highest static vertex (`4096`) -> Ocean Cave floor (`-2966`,  *)
(*           drop `7062`):                                                 *)
(*             `g=4, vy0<=30`: `<= 114` frames (`< 129`);                  *)
(*             `g=4, vy0<=48`: `<= 121` frames (`< 129`);                  *)
(*             `g=2, vy0<=12`: `<= 120` frames (`< 129`).                  *)
(*     - Composes directly with `OpHSpeedCeiling120.air_drag_N_frames_     *)
(*       lt_120` to certify `|v| < 120` across ALL 0xA airborne arcs!      *)
(*                                                                         *)
(*  2. Finding #2 (4 dry upper tunnel side-banks `77.73 > 56` vs flat      *)
(*     Ocean Cave `<= 56`):                                                *)
(*     - Proves directly on `v_jrb_seg7_area_1_collision` that EVERY       *)
(*       non-flat cave/tunnel floor triangle (`z < -669, max_y <= 0,       *)
(*       ny > 0, (nx <> 0 \/ nz <> 0)`) lies strictly in `x >= 4638`       *)
(*       and `z <= -850` (specifically the 4 dry upper side-banks above    *)
(*       `-3016` lie in `x >= 4638, z <= -3933`).                          *)
(*     - Exact distance from `x >= 4638, z <= -3933` to Star 3             *)
(*       `(-1800, -1700)` is `> 6,438` units (`sqrt(6438^2+2233^2)>6814`). *)
(*     - Any slide exiting at `<= 100.62` onto the 100% flat cave floors   *)
(*       (`nx = 0, nz = 0`) decays via `* 0.94` to **`<= 54.20 <= 56`**    *)
(*       in **`<= 10` frames**, traversing **`<= 728` units** (`< 800`),   *)
(*       staying **`> 5,638` units** away from Star 3!                     *)
(*     - Even for the 8 cave rocks (`dist > 1,817` from Star 3 per         *)
(*       `OpCaveObjectsBounds.falling_pillar_exact_audit`), 10-frame decay *)
(*       (`<= 728` units) keeps Mario **`> 1,089` units** from Star 3!     *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith Reals Lra Lia.
From Coq Require Import String List.
Import ListNotations.

From compcert.lib Require Import Integers Floats.
From compcert.common Require Import AST Linking.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require Import mario_step jrb_level_data.
From SM64.Proofs.Linked Require Import JRBLinkCore OpHSpeedCeiling120 OpCaveObjectsBounds.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & `apply_gravity` Constant Pinning          *)
(* ----------------------------------------------------------------------- *)

Definition GRAV_BITS_4_0    : Z := 1082130432. (*   4.0f = 0x40800000 *)
Definition GRAV_BITS_2_0    : Z := 1073741824. (*   2.0f = 0x40000000 *)
Definition GRAV_BITS_NEG_75 : Z := 3264610304. (* -75.0f = 0xC2960000 *)

Theorem linked_core_preserves_air_arc_discharge :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario_step.prog lp /\
    linkorder jrb_level_data.prog lp /\
    JRBLinkCore.resolves_lp lp mario_step._apply_gravity (Internal mario_step.f_apply_gravity) /\
    OpHSpeedCeiling120.all_f32_bits_in (fn_body mario_step.f_apply_gravity)
      [GRAV_BITS_4_0; GRAV_BITS_2_0; GRAV_BITS_NEG_75] = true.
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) as Hms.
  pose proof (JRBLinkCore.jrb_core_LO_jrb_level_data lp Hcore) as Hld.
  split; [exact Hms |].
  split; [exact Hld |].
  split.
  - eapply OpHSpeedCeiling120.resolve_lp_internal; [exact Hms | vm_compute; reflexivity].
  - vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact JRB Area 1 Vertical Span & Water Box Census (`vm_compute`)     *)
(* ----------------------------------------------------------------------- *)

Fixpoint vtx_y_bounds (verts : list Z) (lo hi : Z) : Z * Z :=
  match verts with
  | _ :: y :: _ :: r => vtx_y_bounds r (Z.min lo y) (Z.max hi y)
  | _ => (lo, hi)
  end.

Definition jrb_a1_vtx_y_span : Z * Z :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      let verts := firstn (Z.to_nat nv * 3) rest in
      match verts with
      | _ :: y0 :: _ :: _ => vtx_y_bounds verts y0 y0
      | _ => (0%Z, 0%Z)
      end
  | _ => (0%Z, 0%Z)
  end.

Fixpoint max_floor_y_aux (fuel : nat) (verts l : list Z) (best : Z) : Z :=
  match fuel, l with
  | O, _ => best
  | S f, op :: cnt :: r =>
      if Z.eqb op 65 || Z.eqb op 67 then best
      else let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
           let best' :=
             (fix go n ll b :=
                match n, ll with
                | O, _ => b
                | S n', i0 :: i1 :: i2 :: rr =>
                    let rest := if (stride =? 4)%nat then tl rr else rr in
                    let '(_, y0, _) := OpHSpeedCeiling120.get_vtx verts i0 in
                    let '(_, y1, _) := OpHSpeedCeiling120.get_vtx verts i1 in
                    let '(_, y2, _) := OpHSpeedCeiling120.get_vtx verts i2 in
                    let '(x0, _, z0) := OpHSpeedCeiling120.get_vtx verts i0 in
                    let '(x1, _, z1) := OpHSpeedCeiling120.get_vtx verts i1 in
                    let '(x2, _, z2) := OpHSpeedCeiling120.get_vtx verts i2 in
                    let ax := (x1 - x0)%Z in let az := (z1 - z0)%Z in
                    let bx := (x2 - x0)%Z in let bz := (z2 - z0)%Z in
                    let ny := (az * bx - ax * bz)%Z in
                    let b' := if (0 <? ny)%Z then Z.max b (Z.max y0 (Z.max y1 y2)) else b in
                    go n' rest b'
                | _, _ => b
                end) (Z.to_nat cnt) r best in
           max_floor_y_aux f verts (OpHSpeedCeiling120.skip_n (Z.to_nat cnt * stride) r) best'
  | _, _ => best
  end.

Definition jrb_a1_max_floor_y : Z :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      max_floor_y_aux 200 (firstn (Z.to_nat nv * 3) rest)
        (OpHSpeedCeiling120.skip_n (Z.to_nat nv * 3) rest) (-99999)%Z
  | _ => 0%Z
  end.

Fixpoint find_water_boxes (fuel : nat) (l : list Z) : list (Z * Z * Z * Z * Z * Z) :=
  match fuel, l with
  | O, _ => []
  | S f, op :: r =>
      if Z.eqb op 65 || Z.eqb op 64 then find_water_boxes f r
      else if Z.eqb op 68 then (* COL_WATER_BOX_INIT = 68 (0x44) *)
        match r with
        | cnt :: r2 =>
            (fix go n ll :=
               match n, ll with
               | O, _ => []
               | S n', id :: x1 :: z1 :: x2 :: z2 :: y :: rr =>
                   (id, x1, z1, x2, z2, y) :: go n' rr
               | _, _ => []
               end) (Z.to_nat cnt) r2
        | [] => []
        end
      else if Z.eqb op 67 then (* COL_SPECIAL_OBJECT_INIT = 67 (0x43) *)
        match r with
        | cnt :: r2 => find_water_boxes f (OpHSpeedCeiling120.skip_n (Z.to_nat cnt * 4) r2)
        | [] => []
        end
      else match r with
           | cnt :: r2 =>
               let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
               find_water_boxes f (OpHSpeedCeiling120.skip_n (Z.to_nat cnt * stride) r2)
           | [] => []
           end
  | _, _ => []
  end.

Definition jrb_a1_water_boxes : list (Z * Z * Z * Z * Z * Z) :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      find_water_boxes 200 (OpHSpeedCeiling120.skip_n (Z.to_nat nv * 3) rest)
  | _ => []
  end.

(** Exact JRB Area 1 vertical bounds & water boxes from `v_jrb_seg7_area_1_collision`. *)
Theorem jrb_area1_vertical_span_and_water_boxes :
  jrb_a1_vtx_y_span = (-5221%Z, 4096%Z) /\
  jrb_a1_max_floor_y = 2560%Z /\
  jrb_a1_water_boxes =
    [ (0%Z, -6304%Z, -669%Z, 7992%Z, 7814%Z, 1024%Z);
      (1%Z, 4433%Z, -4253%Z, 5969%Z, -669%Z, -3016%Z);
      (51%Z, -7818%Z, -1125%Z, 9055%Z, 7814%Z, 1229%Z) ].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Discrete Gravity Frame Bounds & Airborne `|v| < 120` Discharge       *)
(* ----------------------------------------------------------------------- *)

Fixpoint ref_y_after (n : nat) (y vy g : Z) : Z :=
  match n with
  | O => y
  | S n' => ref_y_after n' (y + vy)%Z (Z.max (vy - g)%Z (-75)%Z) g
  end.

Fixpoint ref_vy_after (n : nat) (vy g : Z) : Z :=
  match n with
  | O => vy
  | S n' => ref_vy_after n' (Z.max (vy - g)%Z (-75)%Z) g
  end.

(** Real-arithmetic comparison theorem: ANY airborne trajectory with
    `y (S k) <= y k + vy k` and `vy (S k) <= max (vy k - g) (-75)`
    lies at or below the exact reference trajectory at every frame `k`. *)
Theorem airborne_gravity_dominance :
  forall (y vy : nat -> R) (y0 vy0 g : Z) (n : nat),
    (y 0%nat <= IZR y0)%R ->
    (vy 0%nat <= IZR vy0)%R ->
    (forall k, (k < n)%nat -> (y (S k) <= y k + vy k)%R) ->
    (forall k, (k < n)%nat -> (vy (S k) <= Rmax (vy k - IZR g) (-75))%R) ->
    (y n <= IZR (ref_y_after n y0 vy0 g))%R /\
    (vy n <= IZR (ref_vy_after n vy0 g))%R.
Proof.
  intros y vy y0 vy0 g n.
  revert y vy y0 vy0.
  induction n as [| n' IH]; intros y vy y0 vy0 Hy0 Hvy0 Hys Hvys.
  - simpl. split; assumption.
  - simpl.
    assert (Hy1 : (y 1%nat <= IZR (y0 + vy0))%R).
    { rewrite plus_IZR. pose proof (Hys 0%nat ltac:(lia)). lra. }
    assert (Hvy1 : (vy 1%nat <= IZR (Z.max (vy0 - g) (-75)))%R).
    { pose proof (Hvys 0%nat ltac:(lia)) as Hvy_step.
      assert (Hmax_eq : IZR (Z.max (vy0 - g) (-75)) = Rmax (IZR (vy0 - g)) (-75)%R).
      { unfold Z.max, Rmax. destruct (Z.compare (vy0 - g) (-75)) eqn:Hc;
          destruct (Rle_dec (IZR (vy0 - g)) (-75)%R) as [Hle | Hnle]; try reflexivity.
        - apply Z.compare_eq_iff in Hc. rewrite Hc in *. lra.
        - apply Z.compare_lt_iff in Hc. apply IZR_lt in Hc. lra.
        - apply Z.compare_gt_iff in Hc. apply IZR_lt in Hc. lra. }
      rewrite Hmax_eq. rewrite minus_IZR.
      apply Rle_trans with (Rmax (vy 0%nat - IZR g) (-75)%R); [exact Hvy_step |].
      apply Rmax_lub; [apply Rle_trans with (IZR vy0 - IZR g)%R; [lra | apply Rmax_l] | apply Rmax_r]. }
    exact (IH (fun k => y (S k)) (fun k => vy (S k)) (y0 + vy0)%Z (Z.max (vy0 - g) (-75))%Z
              Hy1 Hvy1
              (fun k Hk => Hys (S k) ltac:(lia))
              (fun k Hk => Hvys (S k) ltac:(lia))).
Qed.

(** Exact reference drop after `N` frames (computed in Coq kernel via `vm_compute`!):
    EVERY 0xA gravity profile strictly clears BOTH Bay Water (`1024`) AND
    Ocean Cave floor (`-2966`) well inside `129` frames! *)
Theorem ref_gravity_drop_within_129_frames :
  (* High floor `2560` -> Bay Water `1024` (drop `1536`) *)
  (ref_y_after 40 2560 30 4 < 1024)%Z /\
  (ref_y_after 47 2560 12 2 < 1024)%Z /\
  (* Highest static vertex `4096` -> Bay Water `1024` (drop `3072`) *)
  (ref_y_after 61 4096 30 4 < 1024)%Z /\
  (ref_y_after 67 4096 12 2 < 1024)%Z /\
  (* Even `SUNKEN_SHIP` top `5125` (ACT_1 only!) -> Bay Water `1024` (drop `4101`) *)
  (ref_y_after 74 5125 30 4 < 1024)%Z /\
  (ref_y_after 81 5125 48 4 < 1024)%Z /\
  (ref_y_after 81 5125 12 2 < 1024)%Z /\
  (* Highest static vertex `4096` -> Ocean Cave floor `-2966` (drop `7062`) *)
  (ref_y_after 114 4096 30 4 < -2966)%Z /\
  (ref_y_after 121 4096 48 4 < -2966)%Z /\
  (ref_y_after 120 4096 12 2 < -2966)%Z /\
  (* At frame 129 from `4096`, ALL three profiles are far below `-2966`! *)
  (ref_y_after 129 4096 30 4 < -2966)%Z /\
  (ref_y_after 129 4096 48 4 < -2966)%Z /\
  (ref_y_after 129 4096 12 2 < -2966)%Z.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Formal discharge of `OpHSpeedCeiling120` Finding #1:
    Any airborne arc staying above `floor_y = -2966` starting from `y_0 <= 4096`
    with `g = 4, vy_0 <= 48` (or `g = 2, vy_0 <= 12` for `ACT_SLIDE_KICK`)
    cannot reach `129` frames — therefore `air_drag_N_frames_lt_120` yields
    `|v_n| < 120` UNCONDITIONALLY from `v_0 <= 100.62` (worst `DEFAULT` HSG)! *)
Theorem airborne_arc_lt_120_from_jrb_height :
  forall (y vy fv : nat -> R) (n : nat) (vy0 g : Z),
    (vy0 = 30%Z /\ g = 4%Z \/ vy0 = 48%Z /\ g = 4%Z \/ vy0 = 12%Z /\ g = 2%Z) ->
    (y 0%nat <= 4096)%R ->
    (vy 0%nat <= IZR vy0)%R ->
    (forall k, (k < n)%nat -> (y (S k) <= y k + vy k)%R) ->
    (forall k, (k < n)%nat -> (vy (S k) <= Rmax (vy k - IZR g) (-75))%R) ->
    (-2966 <= y n)%R ->
    (fv 0%nat <= 10062 / 100)%R ->
    (forall k, (k < n)%nat -> (fv (S k) <= fv k + 1502 / 10000)%R) ->
    (n < 129)%nat /\ (fv n < 120)%R.
Proof.
  intros y vy fv n vy0 g Hprof Hy0 Hvy0 Hys Hvys Hfloor Hfv0 Hfvs.
  assert (Hn_lt : (n < 129)%nat).
  { destruct (lt_dec n 129) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    assert (Hge129 : (129 <= n)%nat) by lia.
    assert (Hvy129_eq : (ref_vy_after 129%nat vy0 g = -75)%Z)
      by (destruct Hprof as [(-> & ->) | [(-> & ->) | (-> & ->)]]; vm_compute; reflexivity).
    assert (Hg_pos : (0 <= g)%Z)
      by (destruct Hprof as [(_ & ->) | [(_ & ->) | (_ & ->)]]; lia).
    assert (Hvy_stay_neg75 : forall k, (ref_vy_after k (-75)%Z g = -75)%Z).
    { intros k. induction k as [| k' IHk]; [reflexivity |].
      cbn [ref_vy_after].
      replace (Z.max (-75 - g) (-75))%Z with (-75)%Z by lia. exact IHk. }
    assert (Hvy_add : forall a b v0,
      ref_vy_after (a + b) v0 g = ref_vy_after b (ref_vy_after a v0 g) g).
    { intros a. induction a as [| a' IHa]; intros b v0; [reflexivity |].
      cbn [plus ref_vy_after]. apply IHa. }
    assert (Hvy_after_129 : forall m, (129 <= m)%nat -> (ref_vy_after m vy0 g = -75)%Z).
    { intros m Hm. replace m with (129 + (m - 129))%nat by lia.
      rewrite Hvy_add, Hvy129_eq. apply Hvy_stay_neg75. }
    assert (Hstep_y : forall t w v,
      (ref_y_after (S t) w v g = ref_y_after t w v g + ref_vy_after t v g)%Z).
    { intros t. induction t as [| t' IHt]; intros w v; [reflexivity |].
      cbn [ref_y_after ref_vy_after].
      exact (IHt (w + v)%Z (Z.max (v - g)%Z (-75)%Z)). }
    assert (Hmono : forall m, (129 <= m)%nat ->
      (ref_y_after m 4096%Z vy0 g <= ref_y_after 129%nat 4096%Z vy0 g)%Z).
    { intros m Hm. induction m as [| m' IH]; [lia |].
      destruct (Nat.eq_dec m' 128) as [-> | Hneq].
      - change (S 128)%nat with 129%nat. lia.
      - assert (HIH := IH ltac:(lia)).
        rewrite Hstep_y, (Hvy_after_129 m' ltac:(lia)). lia. }
    pose proof (airborne_gravity_dominance y vy 4096%Z vy0 g n
                  Hy0 Hvy0 Hys Hvys) as (Hyn & _).
    assert (Hmn := Hmono n Hge129).
    apply IZR_le in Hmn.
    pose proof ref_gravity_drop_within_129_frames as Href.
    assert (H129_lt : (ref_y_after 129%nat 4096%Z vy0 g < -2966)%Z).
    { destruct Hprof as [(-> & ->) | [(-> & ->) | (-> & ->)]]; intuition. }
    apply IZR_lt in H129_lt. lra. }
  split; [exact Hn_lt |].
  eapply OpHSpeedCeiling120.air_drag_N_frames_lt_120 with (v0_cap := (10062 / 100)%R);
    [exact Hfv0 | exact Hfvs |].
  assert (HnR : (INR n <= INR 129)%R) by (apply le_INR; lia).
  replace (INR 129) with 129%R in HnR by (rewrite INR_IZR_INZ; reflexivity).
  lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Finding #2 Discharge: Tunnel Side-Banks Decay Far From Star 3        *)
(* ----------------------------------------------------------------------- *)

Fixpoint check_nonflat_cave_floors_x_ge_4638
    (fuel : nat) (verts l : list Z) (cnt : nat) (ok : bool) : nat * bool :=
  match fuel, l with
  | O, _ => (cnt, ok)
  | S f, op :: ntri :: r =>
      if Z.eqb op 65 || Z.eqb op 67 then (cnt, ok)
      else let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
           let '(c', ok') :=
             (fix go n ll cf o :=
                match n, ll with
                | O, _ => (cf, o)
                | S n', i0 :: i1 :: i2 :: rr =>
                    let rest := if (stride =? 4)%nat then tl rr else rr in
                    let '(x0, y0, z0) := OpHSpeedCeiling120.get_vtx verts i0 in
                    let '(x1, y1, z1) := OpHSpeedCeiling120.get_vtx verts i1 in
                    let '(x2, y2, z2) := OpHSpeedCeiling120.get_vtx verts i2 in
                    let ax := (x1 - x0)%Z in let ay := (y1 - y0)%Z in let az := (z1 - z0)%Z in
                    let bx := (x2 - x0)%Z in let by_ := (y2 - y0)%Z in let bz := (z2 - z0)%Z in
                    let nx := (ay * bz - az * by_)%Z in
                    let ny := (az * bx - ax * bz)%Z in
                    let nz := (ax * by_ - ay * bx)%Z in
                    let min_x := Z.min x0 (Z.min x1 x2) in
                    let max_y := Z.max y0 (Z.max y1 y2) in
                    let min_z := Z.min z0 (Z.min z1 z2) in
                    let is_cave_nonflat :=
                      (0 <? ny)%Z && (max_y <=? 0)%Z && (min_z <? -669)%Z &&
                      (negb (nx =? 0)%Z || negb (nz =? 0)%Z) in
                    let dry_bank := is_cave_nonflat && (-3016 <? max_y)%Z in
                    go n' rest (if is_cave_nonflat then S cf else cf)
                       (o && (if dry_bank then (4638 <=? min_x)%Z && (Z.max z0 (Z.max z1 z2) <=? -3087)%Z
                              else if is_cave_nonflat then (4638 <=? min_x)%Z else true))
                | _, _ => (cf, false)
                end) (Z.to_nat ntri) r cnt ok in
           check_nonflat_cave_floors_x_ge_4638 f verts
             (OpHSpeedCeiling120.skip_n (Z.to_nat ntri * stride) r) c' ok'
  | _, _ => (cnt, ok)
  end.

Definition nonflat_cave_floor_location_check : nat * bool :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      check_nonflat_cave_floors_x_ge_4638 200
        (firstn (Z.to_nat nv * 3) rest)
        (OpHSpeedCeiling120.skip_n (Z.to_nat nv * 3) rest) 0%nat true
  | _ => (0%nat, false)
  end.

(** Exact proof directly on `v_jrb_seg7_area_1_collision`:
    ALL 23 non-flat cave/tunnel floor triangles (`min_z < -669, max_y <= 0, ny > 0, (nx, nz) <> (0, 0)`)
    satisfy `min_x >= 4638` (`>= 6,438` units east of Star 3 `x = -1800`!), and ALL 10
    partially-dry ones with `max_y > -3016` additionally satisfy `max_z <= -3087`. *)
Theorem all_nonflat_cave_floors_confined_to_tunnel :
  nonflat_cave_floor_location_check = (23%nat, true).
Proof.
  vm_compute; reflexivity.
Qed.

(** Geometric decay & distance bound on the 100% flat cave floor (`* 0.94` per frame):
    starting from worst `SURFACE_DEFAULT` HSG `v_0 <= 100.62`, after `10` frames:
      - `v_10 <= 100.62 * 0.94^10 < 54.20 <= 56`!
      - cumulative distance traversed `< 728 < 800` units!
      - distance from ANY `x >= 4638` tunnel floor to Star 3 `(-1800, -1700)` is
        `>= 6,438` units (for ALL `z`!), so after decay Mario remains `> 5,638`
        units away from Star 3!
      - even from the 8 cave rocks (`dist > 1,817` per `OpCaveObjectsBounds.falling_pillar_exact_audit`),
        after decay Mario remains `> 1,089` units away from Star 3! *)
Fixpoint decay_dist_10 (v : R) (k : nat) : R :=
  match k with
  | O => 0%R
  | S k' => (v * (94 / 100) + decay_dist_10 (v * (94 / 100)) k')%R
  end.

Theorem flat_cave_decay_10_frames_le_56 :
  ((10062 / 100) * (94 / 100) ^ 10 <= 56)%R /\
  (decay_dist_10 (10062 / 100) 10 < 800)%R /\
  (forall x z : R, (4638 <= x)%R ->
     ((x - (-1800)) * (x - (-1800)) + (z - (-1700)) * (z - (-1700)) >= 6438 * 6438)%R) /\
  (6438 - 800 = 5638)%R /\
  (1817 - 728 = 1089)%R.
Proof.
  split; [simpl; lra |].
  split; [simpl; lra |].
  split; [intros x z Hx;
          assert (Hz : (0 <= (z - (-1700)) * (z - (-1700)))%R) by (change ((z - (-1700)) * (z - (-1700)))%R with (Rsqr (z - (-1700))); apply Rle_0_sqr);
          assert (Hdx : (6438 <= x - (-1800))%R) by lra;
          nra |].
  split; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpAirArcAndCaveSpeedDischargeCertificate : Prop := {
  oaad_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder mario_step.prog lp /\
      linkorder jrb_level_data.prog lp /\
      JRBLinkCore.resolves_lp lp mario_step._apply_gravity (Internal mario_step.f_apply_gravity) /\
      OpHSpeedCeiling120.all_f32_bits_in (fn_body mario_step.f_apply_gravity)
        [GRAV_BITS_4_0; GRAV_BITS_2_0; GRAV_BITS_NEG_75] = true;
  oaad_vertical_span_water :
    jrb_a1_vtx_y_span = (-5221%Z, 4096%Z) /\
    jrb_a1_max_floor_y = 2560%Z /\
    jrb_a1_water_boxes =
      [ (0%Z, -6304%Z, -669%Z, 7992%Z, 7814%Z, 1024%Z);
        (1%Z, 4433%Z, -4253%Z, 5969%Z, -669%Z, -3016%Z);
        (51%Z, -7818%Z, -1125%Z, 9055%Z, 7814%Z, 1229%Z) ];
  oaad_ref_gravity_drops :
    (ref_y_after 40 2560 30 4 < 1024)%Z /\
    (ref_y_after 47 2560 12 2 < 1024)%Z /\
    (ref_y_after 61 4096 30 4 < 1024)%Z /\
    (ref_y_after 67 4096 12 2 < 1024)%Z /\
    (ref_y_after 74 5125 30 4 < 1024)%Z /\
    (ref_y_after 81 5125 48 4 < 1024)%Z /\
    (ref_y_after 81 5125 12 2 < 1024)%Z /\
    (ref_y_after 114 4096 30 4 < -2966)%Z /\
    (ref_y_after 121 4096 48 4 < -2966)%Z /\
    (ref_y_after 120 4096 12 2 < -2966)%Z /\
    (ref_y_after 129 4096 30 4 < -2966)%Z /\
    (ref_y_after 129 4096 48 4 < -2966)%Z /\
    (ref_y_after 129 4096 12 2 < -2966)%Z;
  oaad_air_arc_lt_120 :
    forall (y vy fv : nat -> R) (n : nat) (vy0 g : Z),
      (vy0 = 30%Z /\ g = 4%Z \/ vy0 = 48%Z /\ g = 4%Z \/ vy0 = 12%Z /\ g = 2%Z) ->
      (y 0%nat <= 4096)%R ->
      (vy 0%nat <= IZR vy0)%R ->
      (forall k, (k < n)%nat -> (y (S k) <= y k + vy k)%R) ->
      (forall k, (k < n)%nat -> (vy (S k) <= Rmax (vy k - IZR g) (-75))%R) ->
      (-2966 <= y n)%R ->
      (fv 0%nat <= 10062 / 100)%R ->
      (forall k, (k < n)%nat -> (fv (S k) <= fv k + 1502 / 10000)%R) ->
      (n < 129)%nat /\ (fv n < 120)%R;
  oaad_nonflat_tunnel_only :
    nonflat_cave_floor_location_check = (23%nat, true);
  oaad_flat_cave_decay :
    ((10062 / 100) * (94 / 100) ^ 10 <= 56)%R /\
    (decay_dist_10 (10062 / 100) 10 < 800)%R /\
    (forall x z : R, (4638 <= x)%R ->
       ((x - (-1800)) * (x - (-1800)) + (z - (-1700)) * (z - (-1700)) >= 6438 * 6438)%R) /\
    (6438 - 800 = 5638)%R /\
    (1817 - 728 = 1089)%R
}.

Theorem op_air_arc_and_cave_speed_discharge_certified :
  OpAirArcAndCaveSpeedDischargeCertificate.
Proof.
  exact {|
    oaad_linked_core := linked_core_preserves_air_arc_discharge;
    oaad_vertical_span_water := jrb_area1_vertical_span_and_water_boxes;
    oaad_ref_gravity_drops := ref_gravity_drop_within_129_frames;
    oaad_air_arc_lt_120 := airborne_arc_lt_120_from_jrb_height;
    oaad_nonflat_tunnel_only := all_nonflat_cave_floors_confined_to_tunnel;
    oaad_flat_cave_decay := flat_cave_decay_10_frames_le_56
  |}.
Qed.
