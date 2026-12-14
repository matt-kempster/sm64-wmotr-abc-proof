(** Transport from the finish-room mouth through the ordinary uphill
    corridor. The geometry below is continuous. A quarter-step jump
    across a cut need not itself expose an intermediate floor. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Core.
From compcert Require Import AST Clight Floats Integers.
From LessThanOneAPress.Generated Require us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate FrontData InsideRail ChargeLimit AxisSpeed SlideSpeed.
Import ListNotations PSSMesh.

Module Transport1042.
Local Open Scope Z_scope.

Record cut := Cut {
  fixed_z : bool; location : Z; ymin : Z; ymax : Z; bound : Z; sign : Z
}.
Definition section_axis g (p : point) := if fixed_z g then snd p else fst (fst p).
Definition free_axis g (p : point) := if fixed_z g then fst (fst p) else snd p.
Definition delta g p := section_axis g p - location g.
Definition excess g p := sign g * (free_axis g p - bound g).
Definition y (p : point) := snd (fst p).

Definition relevant g (t : triangle) :=
  let '(a,b,c) := t in
  (0 <? y (normal t)) &&
  (Z.min (y a) (Z.min (y b) (y c)) <=? ymax g) &&
  (ymin g <=? Z.max (y a) (Z.max (y b) (y c))) &&
  (Z.min (delta g a) (Z.min (delta g b) (delta g c)) <=? 0) &&
  (0 <=? Z.max (delta g a) (Z.max (delta g b) (delta g c))).

Definition cuts := [
  Cut true (-1778) (-4500) (-3500) (-5740) 1;
  Cut true (-2610) (-4500) (-3500) (-5716) 1;
  Cut true (-3173) (-4500) (-3500) (-5548) 1;
  Cut false (-5267) (-4100) (-3200) (-3493) 1;
  Cut false (-4716) (-4000) (-3200) (-3712) 1;
  Cut false (-2003) (-3440) (-2800) (-4217) (-1);
  Cut false (-31) (-3200) (-2100) (-5634) 1;
  Cut false 308 (-3200) (-2100) (-5717) 1;
  Cut false 620 (-3200) (-2100) (-5702) 1;
  (* Optional upper-road cuts used for the direct approach to 1185.
     The original on_road predicate below still uses just the first nine. *)
  Cut false 919 (-2700) (-1800) (-5544) 1;
  Cut false 1184 (-2700) (-1800) (-5235) 1 ].

(** A rational separator through the boundary of the slice. The
    numerator/denominator are chosen separately for each triangle. *)
Definition slope g p :=
  if delta g p <? 0 then (-excess g p, -delta g p) else (excess g p, delta g p).
Definition below g (h : Z*Z) p := snd h * excess g p <=? fst h * delta g p.
Definition separator g (t : triangle) :=
  let '(a,b,c) := t in
  existsb (fun h => (0 <? snd h) && below g h a && below g h b && below g h c)
          [(0,1);slope g a;slope g b;slope g c].
Definition faces d := flat_map (InsideRail.at_index d) InsideRail.all_offsets.
Definition section_ok ts g :=
  let local := filter (relevant g) ts in
  negb (Nat.eqb (length local) 0) && forallb (separator g) local.

(** The exact call at the start of update_decelerating_speed. *)
Definition unit_loss (m f call : ident) (s : statement) : bool :=
  match s with
  | Ssequence (Sset a (Efield (Ederef (Etempvar var _) _) field _))
    (Scall (Some _) (Evar funid _)
       [Etempvar a' _; Econst_single zero _; Econst_single down _; Econst_single up _]) =>
      Pos.eqb a a' && Pos.eqb var m && Pos.eqb field f && Pos.eqb funid call &&
      FrontData.same zero (single_int 0) && FrontData.same down (single_int 1) &&
      FrontData.same up (single_int 1)
  | _ => false
  end.
Definition code :=
  occurs (unit_loss us_mario_actions_moving._m us_mario_actions_moving._forwardVel
                    us_mario_actions_moving._approach_f32)
         (fn_body us_mario_actions_moving.f_update_decelerating_speed) &&
  occurs (unit_loss jp_mario_actions_moving._m jp_mario_actions_moving._forwardVel
                    jp_mario_actions_moving._approach_f32)
         (fn_body jp_mario_actions_moving.f_update_decelerating_speed).
Definition data d :=
  let ts := faces d in
  headers d && Nat.eqb (length ts) 1126 &&
  (match face d 777, face d 1042 with
  | Some (_,(_,_,4067),(_,_,4067)),
    Some ((993,-2369,-5614),(1280,-2177,-5272),(1280,-2280,-5272)) =>
      true
  | _,_ => false
  end) && forallb (section_ok ts) cuts.
Definition maps := data InsideRail.us && data InsideRail.jp.
Lemma maps_checked : maps = true.
Proof. vm_compute. reflexivity. Qed.
Lemma code_checked : code = true.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
(** An actual point in the XZ projection of one of the triangles
    crossing this cut. Keeping the whole triangle when its vertical
    range overlaps the specified band relaxes the membership test. *)
Definition at_cut d g r : Prop :=
  exists a b c u v w,
    In (a,b,c) (filter (relevant g) (faces d)) /\
    0 <= u /\ 0 <= v /\ 0 <= w /\ u+v+w = 1 /\
    u*IZR (delta g a) + v*IZR (delta g b) + w*IZR (delta g c) = 0 /\
    r = u*IZR (free_axis g a) + v*IZR (free_axis g b) + w*IZR (free_axis g c).

Lemma one_vertex g h p u :
  below g h p = true -> 0 <= u ->
  IZR (snd h) * (IZR (sign g) * (u*IZR (free_axis g p) - u*IZR (bound g))) <=
  IZR (fst h) * (u*IZR (delta g p)).
Proof.
  unfold below, excess. rewrite Z.leb_le. intros H Hu.
  apply IZR_le in H. rewrite !mult_IZR, minus_IZR in H.
  apply Rmult_le_compat_l with (r:=u) in H; [|exact Hu].
  apply Rle_trans with (r2:=u * (IZR (fst h) * IZR (delta g p))); [|right; ring].
  eapply Rle_trans; [|exact H]. right; ring.
Qed.

Lemma gate_bound d g r :
  forallb (section_ok (faces d)) cuts = true -> In g cuts ->
  at_cut d g r -> IZR (sign g) * (r - IZR (bound g)) <= 0.
Proof.
  intros H G (a&b&c&u&v&w&P&U&V&W&K&D&T).
  apply (proj1 (forallb_forall _ _) H) in G.
  unfold section_ok in G. apply andb_true_iff in G as [_ G].
  apply (proj1 (forallb_forall _ _) G) in P.
  unfold separator in P. apply existsb_exists in P as [h [_ S]].
  repeat rewrite andb_true_iff in S. destruct S as [[[B A] E] C].
  apply Z.ltb_lt in B. apply IZR_lt in B.
  pose proof (one_vertex _ _ _ _ A U) as A1.
  pose proof (one_vertex _ _ _ _ E V) as B1.
  pose proof (one_vertex _ _ _ _ C W) as C1.
  apply Rmult_le_reg_l with (IZR (snd h)); [exact B|].
  rewrite T, Rmult_0_r.
  replace 0 with (IZR (fst h) * (u*IZR (delta g a) + v*IZR (delta g b) + w*IZR (delta g c)))
    by (rewrite D; ring).
  replace (u*IZR (free_axis g a) + v*IZR (free_axis g b) + w*IZR (free_axis g c) - IZR (bound g))
    with (u*IZR (free_axis g a) + v*IZR (free_axis g b) + w*IZR (free_axis g c)
          - (u+v+w)*IZR (bound g)) by (rewrite K; ring).
  nra.
Qed.

Definition chord (x z : R) := sqrt (x*x+z*z).
Lemma project (x z a b : R) : a*a+b*b <= 100000*100000 ->
  a*x+b*z <= 100000*chord x z.
Proof.
  intro S. unfold chord.
  assert (H : 0 <= x*x+z*z) by nra.
  pose proof (Rsqr_sqrt _ H) as E. unfold Rsqr in E.
  pose proof (sqrt_pos (x*x+z*z)) as P.
  pose proof (Rle_0_sqr (a*z-b*x)) as Q. unfold Rsqr in Q.
  pose proof (Rmult_le_compat_r (x*x+z*z) _ _ H S) as B.
  assert (F : (a*x+b*z)*(a*x+b*z) <=
              (100000*sqrt (x*x+z*z))*(100000*sqrt (x*x+z*z))) by nra.
  nra.
Qed.

Definition slice (i : nat) := nth i cuts (Cut true 0 0 0 0 0).
Definition on_road d mx x z distance :=
  exists x1 x2 x3 z4 z5 z6 z7 z8 z9,
    at_cut d (slice 0) x1 /\
    at_cut d (slice 1) x2 /\
    at_cut d (slice 2) x3 /\
    at_cut d (slice 3) z4 /\
    at_cut d (slice 4) z5 /\
    at_cut d (slice 5) z6 /\
    at_cut d (slice 6) z7 /\
    at_cut d (slice 7) z8 /\
    at_cut d (slice 8) z9 /\
    chord (x1 - (mx)) (-1778 - (4067)) +
    chord (x2 - (x1)) (-2610 - (-1778)) +
    chord (x3 - (x2)) (-3173 - (-2610)) +
    chord (-5267 - (x3)) (z4 - (-3173)) +
    chord (-4716 - (-5267)) (z5 - (z4)) +
    chord (-2003 - (-4716)) (z6 - (z5)) +
    chord (-31 - (-2003)) (z7 - (z6)) +
    chord (308 - (-31)) (z8 - (z7)) +
    chord (620 - (308)) (z9 - (z8)) +
    chord (x - (620)) (z - (z9)) <= distance.

(** Support each chord with a rational vector of norm <= 1. The
    shared endpoint terms telescope with the sign of each cut. *)
Lemma length_bound d mx x z distance :
  data d = true -> on_road d mx x z distance ->
  14132 * 100000 + 97609 * (x-620) + 21735 * (z+5702) <= 100000 * distance.
Proof.
  intros H (x1&x2&x3&z4&z5&z6&z7&z8&z9&G1&G2&G3&G4&G5&G6&G7&G8&G9&L).
  unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 0) _ T ltac:(cbn [slice cuts nth In]; tauto) G1) as K1.
  change (1 * (x1 - (-5740)) <= 0) in K1.
  pose proof (gate_bound d (slice 1) _ T ltac:(cbn [slice cuts nth In]; tauto) G2) as K2.
  change (1 * (x2 - (-5716)) <= 0) in K2.
  pose proof (gate_bound d (slice 2) _ T ltac:(cbn [slice cuts nth In]; tauto) G3) as K3.
  change (1 * (x3 - (-5548)) <= 0) in K3.
  pose proof (gate_bound d (slice 3) _ T ltac:(cbn [slice cuts nth In]; tauto) G4) as K4.
  change (1 * (z4 - (-3493)) <= 0) in K4.
  pose proof (gate_bound d (slice 4) _ T ltac:(cbn [slice cuts nth In]; tauto) G5) as K5.
  change (1 * (z5 - (-3712)) <= 0) in K5.
  pose proof (gate_bound d (slice 5) _ T ltac:(cbn [slice cuts nth In]; tauto) G6) as K6.
  change ((-1) * (z6 - (-4217)) <= 0) in K6.
  pose proof (gate_bound d (slice 6) _ T ltac:(cbn [slice cuts nth In]; tauto) G7) as K7.
  change (1 * (z7 - (-5634)) <= 0) in K7.
  pose proof (gate_bound d (slice 7) _ T ltac:(cbn [slice cuts nth In]; tauto) G8) as K8.
  change (1 * (z8 - (-5717)) <= 0) in K8.
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K9.
  change (1 * (z9 - (-5702)) <= 0) in K9.
  pose proof (project (x1 - (mx)) (-1778 - (4067)) (0) (-100000) ltac:(lra)) as P1.
  pose proof (project (x2 - (x1)) (-2610 - (-1778)) (2883) (-99958) ltac:(lra)) as P2.
  pose proof (project (x3 - (x2)) (-3173 - (-2610)) (28594) (-95824) ltac:(lra)) as P3.
  pose proof (project (-5267 - (x3)) (z4 - (-3173)) (65983) (-75141) ltac:(lra)) as P4.
  pose proof (project (-4716 - (-5267)) (z5 - (z4)) (92928) (-36935) ltac:(lra)) as P5.
  pose proof (project (-2003 - (-4716)) (z6 - (z5)) (98311) (-18299) ltac:(lra)) as P6.
  pose proof (project (-31 - (-2003)) (z7 - (z6)) (81208) (-58353) ltac:(lra)) as P7.
  pose proof (project (308 - (-31)) (z8 - (z7)) (97131) (-23781) ltac:(lra)) as P8.
  pose proof (project (620 - (308)) (z9 - (z8)) (99884) (4802) ltac:(lra)) as P9.
  pose proof (project (x - (620)) (z - (z9)) (97609) (21735) ltac:(lra)) as P10.
  lra.
Qed.

(** Count the entire step crossing Z=4067, a deliberate allowance.
    v is its magnitude, s the magnitude on the last step. An extra
    budget e accounts for any travel beyond the per-step speeds.
    This is conditional on losing at least one each later update. *)
Inductive steps : R -> R -> R -> R -> Prop :=
| last_step : forall v l e, 0 <= v -> 0 <= e -> 0 <= l <= v+e ->
    steps v v l e
| first_step : forall v w s l e l' e', w <= v-1 -> 0 <= e ->
    0 <= l <= v+e -> steps w s l' e' -> steps v s (l+l') (e+e').

Lemma allowance v s l e : steps v s l e ->
  exists n : Z, (0 <= n)%Z /\ s <= v - IZR n /\
    l <= (IZR n + 1)*(v - IZR n/2) + e.
Proof.
  intro H. induction H as [v l e V E L|v w s l e l' e' W E L P IH].
  - exists 0%Z. split; [lia|lra].
  - destruct IH as [n [N [S B]]]. exists (n+1)%Z. split; [lia|].
    rewrite plus_IZR. assert (0 <= IZR n) by (apply IZR_le; lia).
    split; [lra|]. nra.
Qed.

(** Uniform bound on a whole range of final speeds. No claim that the
    376.803 initial ceiling holds for other ways through the finish room. *)
Lemma at_most v s l e (m : Z) (cap : R) :
  steps v s l e -> v <= cap -> IZR m + 1 <= cap ->
  cap - IZR m - 1 < s ->
  l <= (IZR m+1) * (cap - IZR m/2) + e.
Proof.
  intros H V M S. destruct (allowance _ _ _ _ H) as [n [N [A B]]].
  assert (Hnm : (n < m+1)%Z).
  { apply lt_IZR. rewrite plus_IZR. lra. }
  assert (0 <= IZR n) by (apply IZR_le; lia).
  assert (IZR n <= IZR m) by (apply IZR_le; lia).
  assert (0 <= (IZR m - IZR n)*(cap - (IZR m+IZR n+1)/2)) by (apply Rmult_le_pos; lra).
  assert (0 <= (IZR n + 1)*(cap-v)) by (apply Rmult_le_pos; lra).
  nra.
Qed.

Definition transport d :=
  forall mx x z v s l e, on_road d mx x z l -> steps v s l e ->
    (1590 <= x -> -5486 <= z -> 336896/1000 <= s ->
       (v <= 376803/1000 -> 833 < e) /\ (e = 0 -> 378896/1000 <= v)) /\
    (1325 <= x -> -5296 <= z -> 335896/1000 <= s ->
       (v <= 376803/1000 -> 279 < e) /\ (e = 0 -> 376896/1000 <= v)) /\
    (1525 <= x -> -5496 <= z -> 335119/1000 <= s ->
       v <= 376803/1000 -> 95 < e) /\
    (v <= 376803/1000 -> e = 0 ->
      (1590 <= x -> -5486 <= z -> s <= 334803/1000) /\
      (1200 <= x -> -5400 <= z -> s <= 335803/1000) /\
      (993 <= x -> -5680 <= z -> s <= 336803/1000)).

Theorem route d : data d = true -> transport d.
Proof.
  intros H mx x z v s l e R S. pose proof (length_bound _ _ _ _ _ H R) as B.
  split.
  - intros X Zs U. split.
    + intro V. pose proof (at_most _ _ _ _ 39 _ S V ltac:(lra) ltac:(lra)). lra.
    + intro E. apply Rnot_lt_le. intro V.
      destruct (allowance _ _ _ _ S) as [n [N [A D]]].
      assert ((n < 42)%Z) by (apply lt_IZR; lra).
      assert (0 <= IZR n <= 41) by (split; apply IZR_le; lia).
        assert (0 <= (41 - IZR n)*(v - (41+IZR n+1)/2)) by (apply Rmult_le_pos; lra). nra.
  - split.
    + intros X Zs U. split.
      * intro V. pose proof (at_most _ _ _ _ 40 _ S V ltac:(lra) ltac:(lra)). lra.
      * intro E. apply Rnot_lt_le. intro V.
        destruct (allowance _ _ _ _ S) as [n [N [A D]]].
        assert ((n < 41)%Z) by (apply lt_IZR; lra).
        assert (0 <= IZR n <= 40) by (split; apply IZR_le; lia).
        assert (0 <= (40 - IZR n)*(v - (40+IZR n+1)/2)) by (apply Rmult_le_pos; lra). nra.
    + split.
      * intros X Zs U V. pose proof (at_most _ _ _ _ 41 _ S V ltac:(lra) ltac:(lra)). lra.
      * intros V E. split.
        -- intros X Zs. apply Rnot_lt_le. intro U.
           pose proof (at_most _ _ _ _ 41 _ S V ltac:(lra) ltac:(lra)). lra.
        -- split; intros X Zs; apply Rnot_lt_le; intro U.
           ++ pose proof (at_most _ _ _ _ 40 _ S V ltac:(lra) ltac:(lra)). lra.
           ++ pose proof (at_most _ _ _ _ 39 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Exact dyadic observations for the close42 route. Allow any path
    satisfying the nine sections, including one shorter than the replay.
    This takes the measured mouth speed as a ceiling, independently of
    how Mario got there. The last number compares with the supplied exit. *)
Definition close42 d :=
  forall mx v s l, on_road d mx (1357269/1024) (-10845415/2048) l ->
    steps v s l 0 -> v <= 5886085/16384 ->
    s <= 5165189/16384 /\ 676263/32768 <= 11006641/32768 - s.

Lemma close42_bound d : data d = true -> close42 d.
Proof.
  intros H mx v s l R S V.
  pose proof (length_bound _ _ _ _ _ H R) as B.
  assert (M : s <= 5165189/16384).
  { apply Rnot_lt_le. intro U.
    pose proof (at_most _ _ _ _ 43 _ S V ltac:(lra) ltac:(lra)). lra. }
  split; lra.
Qed.

(** The schedule inequality is a hypothesis, taken from the 19-update
    rear flight in instrumentation/early-east/budget.py. Neither the
    flight schedule nor the steering estimates are derived from Clight. *)
Definition rear_budget m :=
  m - 19 * (235/100) +
  (3/2) * (sqrt ((15*10001/10000)*(15*10001/10000) - (6/5)*(6/5))
             + 4*10001/10000) - 8099/1000.

Lemma rear_cost m : rear_budget m < m - 24318/1000.
Proof.
  unfold rear_budget.
  set (k := (15*10001/10000)*(15*10001/10000) - (6/5)*(6/5)).
  pose proof (Rsqr_sqrt k ltac:(unfold k; lra)) as K.
  unfold Rsqr in K.
  assert (B : sqrt k < 14953428/1000000) by (unfold k in *; nra).
  lra.
Qed.

Lemma rear_cap m : m < ChargeLimit.narrow ChargeLimit.East ->
  rear_budget m < 376808/1000.
Proof. unfold ChargeLimit.narrow. pose proof (rear_cost m). lra. Qed.

Definition from_982 d :=
  forall rx rz a b si co loss mx x z v s l e,
    ChargeLimit.reset rx rz -> Rabs (real32 rx) <= 1 ->
    ChargeLimit.regular rx rz a b si co loss ->
    v <= rear_budget (real32 (ChargeLimit.release ChargeLimit.East rx rz a b si co loss)) ->
    on_road d mx x z l -> steps v s l e ->
    v < 376808/1000 /\
    (1325 <= x -> -5296 <= z -> 335808/1000 < s -> 279 < e).

Lemma east_bound d : data d = true -> from_982 d.
Proof.
  intros H rx rz a b si co loss mx x z v s l e A X G F R S.
  pose proof (ChargeLimit.release_checked ChargeLimit.East rx rz a b si co loss
                A ltac:(lra) G) as T.
  pose proof (rear_cap _ (proj2 T X)) as U.
  assert (V : v <= 376808/1000) by lra.
  split; [lra|]. intros P Q L.
  pose proof (length_bound _ _ _ _ _ H R) as B.
  pose proof (at_most _ _ _ _ 40 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Inverting the travel and release limits gives a necessary
    sideways component at the preceding air return. *)
Lemma sideways rx rz a b si co loss :
    ChargeLimit.reset rx rz -> ChargeLimit.regular rx rz a b si co loss ->
    let m := real32 (ChargeLimit.release ChargeLimit.East rx rz a b si co loss) in
    (Rabs (real32 rx) <= 2827/100 -> m < 402124/1000) /\
    (Rabs (real32 rx) <= 845/100 -> m < 401214/1000).
Proof.
  intros [Fx [Fz [N P]]] G m.
  destruct (axis_speed_maximum Lower) as [_ [_ [_ U]]].
  specialize (U _ Fz P). unfold ceiling in U.
  assert (W : Rabs (real32 rx) <= 2827/100 ->
    m < 402124/1000 /\ (Rabs (real32 rx) <= 845/100 -> m < 401214/1000)).
  { intro R. apply Rabs_le_inv in R.
    assert (X : small_speed rx) by (split; [exact Fx|lra]).
    assert (Zs : small_speed rz) by (split; [exact Fz|lra]).
    pose proof (ChargeLimit.speed_err _ _ X Zs) as E.
    cbn zeta in E. unfold ChargeLimit.squares in E.
    assert (B : real32 (speed32 rx rz) <= 401) by nra.
    pose proof (ChargeLimit.final_bound ChargeLimit.East _ _ _ _ _ _ _ G B) as L.
    fold m in L. unfold ChargeLimit.gain_cap in L. split; [lra|].
    intro T. apply Rabs_le_inv in T.
    assert (C : real32 (speed32 rx rz) <= 40009/100) by nra. lra. }
  split; intro X; [exact (proj1 (W X))|exact (proj2 (W ltac:(lra)) X)].
Qed.

Definition rear_requirements d :=
  forall rx rz a b si co loss mx x z v s l,
    ChargeLimit.reset rx rz -> ChargeLimit.regular rx rz a b si co loss ->
    let m := real32 (ChargeLimit.release ChargeLimit.East rx rz a b si co loss) in
    v <= rear_budget m -> on_road d mx x z l -> steps v s l 0 ->
    (1590 <= x -> -5486 <= z -> 336896/1000 <= s ->
       403214/1000 < m /\ 2827/100 < Rabs (real32 rx)) /\
    (1325 <= x -> -5296 <= z -> 335896/1000 <= s ->
       401214/1000 < m /\ 845/100 < Rabs (real32 rx)).

Lemma rear_checked d : data d = true -> rear_requirements d.
Proof.
  intros H rx rz a b si co loss mx x z v s l A G m V R S.
  destruct (route _ H _ _ _ _ _ _ _ R S) as [P [Q _]].
  pose proof (rear_cost m) as C.
  pose proof (sideways _ _ _ _ _ _ _ A G) as T. fold m in T.
  destruct T as [T U]. split; intros X Zs B.
  - pose proof (proj2 (P X Zs B) eq_refl).
    split; [lra|]. apply Rnot_le_lt. intro K. specialize (T K). lra.
  - pose proof (proj2 (Q X Zs B) eq_refl).
    split; [lra|]. apply Rnot_le_lt. intro K. specialize (U K). lra.
Qed.

Definition boundary := code = true /\ maps = true /\
                       transport InsideRail.us /\ transport InsideRail.jp /\
                       close42 InsideRail.us /\ close42 InsideRail.jp /\
                       from_982 InsideRail.us /\ from_982 InsideRail.jp /\
                       rear_requirements InsideRail.us /\ rear_requirements InsideRail.jp.
Theorem checked : boundary.
Proof.
  pose proof maps_checked as M. refine (conj code_checked (conj M _)).
  unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (route _ U) (conj (route _ J)
         (conj (close42_bound _ U) (conj (close42_bound _ J)
         (conj (east_bound _ U) (conj (east_bound _ J)
         (conj (rear_checked _ U) (rear_checked _ J)))))))).
Qed.

End Transport1042.
