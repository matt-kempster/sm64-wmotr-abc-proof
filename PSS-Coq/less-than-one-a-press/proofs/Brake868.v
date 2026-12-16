(** A height-aware separation certificate for the static PSS transfer
    to and from face 868. No game state or action is posited reachable. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving
    jp_surface_collision us_surface_collision.
From PSS.Proofs Require Import Source Mesh RailGate GroundSource EarlyGround FastReset.
Import PSSMesh ListNotations.
Local Open Scope Z_scope.

Module Brake868.
Module E := EarlyGround.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.

(** Zero-based index in the collision data, skipping the two words of
    each group header. All six groups use three words per triangle. *)
Definition first i :=
  first_group + 3*i +
    (if i <? 968 then 2 else if i <? 970 then 4 else
     if i <? 972 then 6 else if i <? 974 then 8 else
     if i <? 1094 then 10 else 12).
Definition decode d i :=
  match words3 d (first i) with
  | Some (a,b,c) =>
    match vertex d a,vertex d b,vertex d c with
    | Some p,Some q,Some r => Some (p,q,r)
    | _,_,_ => None
    end
  | None => None
  end.
Definition target : triangle :=
  ((-4057,4137,3312),(-3930,3523,1674),(-3930,4137,1059)).

Definition px (p : point) := fst (fst p).
Definition y := E.py.
Definition z := E.pz.
Definition tilt q p := 4*px p + 3*z p + q*y p.
Definition high (f : point -> Z) (t : triangle) :=
  let '(a,b,c) := t in Z.max (f a) (Z.max (f b) (f c)).
Definition low (f : point -> Z) (t : triangle) :=
  let '(a,b,c) := t in Z.min (f a) (Z.min (f b) (f c)).
Definition far dz distance t :=
  (high y t + dz <? low y target) ||
  (high z t + distance <=? low z target) ||
  existsb (fun q => (0 <=? q) &&
    (high (tilt q) t + q*dz + 5*distance <=? low (tilt q) target))
    [19;20;29].

(** For a fall from rest, the support must also pay for the height lost
    during travel. Each row supplies a horizontal direction of length at
    most 5*k at rate 160 or 4*k at rate 200, with k one of two slopes
    under the descent curve. In each case the product is 800*k. *)
Definition score a b p := a*px p + b*z p + 800*y p.
Definition scale (fast : bool) : Z := if fast then 4 else 5.
Definition rate (fast : bool) : Z := if fast then 200 else 160.
Definition ray fast t a b k intercept :=
  let w := scale fast * k in
  (a*a+b*b <=? w*w) &&
  (high (score a b) t + 800*(80+intercept) + w*(rate fast+200) <? low (score a b) target).
Definition directions (fast : bool) :=
  if fast then
    [(197,226);(236,185);(137,82);(254,159);(159,254);(151,52);
     (149,-57);(124,101);(219,205);(159,-17);(-185,236);(159,14)]
  else flat_map (fun p => let '(a,b) := p in [(40*a,40*b);(75*a,75*b)])
                [(4,3);(3,4);(0,5);(-3,4);(-4,3)].
Definition separated_at fast t :=
  (high y t + 80 <? low y target) ||
  existsb (fun w =>
    let '(a,b) := w in ray fast t a b 40 221 || ray fast t a b 75 741)
    (directions fast).
Definition separated := separated_at false.

(** The high flat surfaces in the entrance room keep the old rate.
    For a nonhorizontal support, the tighter rate also applies. *)
Definition sloping t :=
  negb ((px (normal t) =? 0) && (z (normal t) =? 0)).
Definition fast_row d n :=
  let i := Z.of_nat n in
  match decode d i with
  | Some t => (i =? 185) || (y (normal t) <=? 0) ||
              negb (sloping t) || separated_at true t
  | None => false
  end.
Definition fast_map d := forallb (fast_row d) (seq 0 1126).
Lemma fast_jp : fast_map E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma fast_us : fast_map E.us = true. Proof. vm_compute. reflexivity. Qed.

Definition check_one d n :=
  let i := Z.of_nat n in
  match decode d i with
  | None => false
  | Some t =>
    (i =? 185) || (y (normal t) <=? 0) ||
    ((far 80 1911 t && far 102 1820 t) && separated t)
  end.

Definition inventory d :=
  headers d && pair_at d (first 1126) 65 67 &&
  forallb (check_one d) (seq 0 1126).

Lemma jp_ok : inventory E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_ok : inventory E.us = true. Proof. vm_compute. reflexivity. Qed.

Lemma select_row d i t :
  inventory d = true -> 0 <= i < 1126 -> i <> 185 ->
  decode d i = Some t -> 0 < y (normal t) ->
  (far 80 1911 t = true /\ far 102 1820 t = true) /\ separated t = true.
Proof.
  unfold inventory. rewrite andb_true_iff. intros [_ H] Range Other T F.
  rewrite forallb_forall in H. specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
  unfold check_one in H. rewrite Z2Nat.id in H by lia. rewrite T in H.
  rewrite !orb_true_iff, !andb_true_iff, Z.eqb_eq, Z.leb_le in H. intuition lia.
Qed.

(** Locate the float constants on the floor acceptance and braking
    paths, including the actual normal.y read and ACT_BRAKING target. *)
Definition tolerance s :=
  match s with
  | Sifthenelse (Ebinop Olt (Ebinop Osub (Etempvar a _)
      (Ebinop Oadd (Etempvar h _) (Eunop Oneg (Econst_single k _) _) _) _)
        (Econst_single zero _) _) Scontinue Sskip =>
      Pos.eqb a jp_surface_collision._y && Pos.eqb h jp_surface_collision._height &&
      Int.eq (Float32.to_bits k) (Float32.to_bits (single_int 78)) &&
      Int.eq (Float32.to_bits zero) Int.zero
  | _ => false
  end.

Definition cutoff := word 1043452116.
Definition normal_test s :=
  match s with
  | Ssequence (Sset floor (Efield _ f _))
     (Ssequence (Sset tmp (Efield (Efield (Ederef (Etempvar floor' _) _) n _) axis _))
      (Sset _ (Ecast (Ebinop Oge (Etempvar tmp' _) (Econst_single k _) _) _))) =>
      Pos.eqb floor floor' && Pos.eqb f J._floor && Pos.eqb n J._normal &&
      Pos.eqb axis J._y && Pos.eqb tmp tmp' &&
      Int.eq (Float32.to_bits k) (Float32.to_bits cutoff)
  | _ => false
  end.
Definition entry f := occurs normal_test (fn_body f) &&
    occurs (FastReset.changes_to 67109957) (fn_body f).
Definition sources :=
  occurs tolerance (fn_body jp_surface_collision.f_find_floor_from_list) &&
  occurs tolerance (fn_body us_surface_collision.f_find_floor_from_list) &&
  entry J.f_begin_braking_action && entry U.f_begin_braking_action.

Definition face_check d :=
  decode d 185 = Some target /\ face d 868 = Some target.
Definition threshold :=
  sources = true /\ ground_source = true /\
  face_check E.jp /\ face_check E.us /\
  Float32.to_bits (normal_y (normal target)) = Int.repr 1030129719 /\
  Float32.cmp Cge (normal_y (normal target)) cutoff = false.
Lemma threshold_ok : threshold.
Proof.
  unfold threshold,face_check. repeat split; vm_compute; reflexivity.
Qed.
Local Open Scope R_scope.

Definition value (f : point -> Z) (t : triangle) a b c :=
  E.mix f t a b c.
Lemma linear_bounds (f : point -> Z) t a b c :
  0 <= a -> 0 <= b -> 0 <= c -> a+b+c=1 ->
  IZR (low f t) <= value f t a b c <= IZR (high f t).
Proof.
  destruct t as [[p r] s]. intros A B C S.
  assert (L : forall v, v=p \/ v=r \/ v=s ->
    IZR (low f (p,r,s)) <= IZR (f v) <= IZR (high f (p,r,s))).
  { intros v V. split; apply IZR_le; unfold low,high; destruct V as [-> | [-> | ->]]; lia. }
  destruct (L p (or_introl eq_refl)) as [P P'].
  destruct (L r (or_intror (or_introl eq_refl))) as [Q Q'].
  destruct (L s (or_intror (or_intror eq_refl))) as [R0 R'].
  clear L. unfold value,E.mix.
  pose proof (f_equal (fun w => w * IZR (low f (p,r,s))) S).
  pose proof (f_equal (fun w => w * IZR (high f (p,r,s))) S).
  pose proof (Rmult_le_compat_l _ _ _ A P).
  pose proof (Rmult_le_compat_l _ _ _ B Q).
  pose proof (Rmult_le_compat_l _ _ _ C R0).
  pose proof (Rmult_le_compat_l _ _ _ A P').
  pose proof (Rmult_le_compat_l _ _ _ B Q').
  pose proof (Rmult_le_compat_l _ _ _ C R').
  lra.
Qed.

Lemma tilted t a b c q :
  value (tilt q) t a b c = 4 * value px t a b c +
    3 * value z t a b c + IZR q * value y t a b c.
Proof.
  destruct t as [[p r] s]. unfold value,E.mix,tilt.
  rewrite !plus_IZR,!mult_IZR. ring.
Qed.

Definition reach (d : Z) (x z0 : R) :=
  IZR d * IZR d <= x*x + z0*z0.

Lemma distance d x z0 : (0 <= d)%Z ->
  (IZR d <= z0 \/ 5*IZR d <= 4*x + 3*z0) -> reach d x z0.
Proof.
  unfold reach. intros D [H|H]; apply IZR_le in D.
  - pose proof (Rle_0_sqr x). nra.
  - assert (M : 5*IZR d*(5*IZR d) <= (4*x+3*z0)*(4*x+3*z0)).
    { apply Rmult_le_compat; lra. }
    pose proof (Rle_0_sqr (3*x-4*z0)) as Sq. unfold Rsqr in Sq. nra.
Qed.

Lemma from_pair dz d t x1 y1 z1 x2 y2 z2 :
  far dz d t = true -> (0 <= d)%Z ->
  E.projected t x1 y1 z1 -> E.projected target x2 y2 z2 ->
  y2 - y1 <= IZR dz -> reach d (x2-x1) (z2-z1).
Proof.
  intros F D (a&b&c&A&B&C&S&X&Y&Z0) (r&s&v&R0&S0&V&T&X'&Y'&Z') Gap.
  assert (L : forall f, value f t a b c <= IZR (high f t))
    by (intro f; exact (proj2 (linear_bounds _ _ _ _ _ A B C S))).
  assert (U0 : forall f, IZR (low f target) <= value f target r s v)
    by (intro f; exact (proj1 (linear_bounds _ _ _ _ _ R0 S0 V T))).
  fold px in X,X'. fold y in Y,Y'. fold z in Z0,Z'.
  change (value px t a b c = x1) in X. change (value px target r s v = x2) in X'.
  change (value y t a b c = y1) in Y. change (value y target r s v = y2) in Y'.
  change (value z t a b c = z1) in Z0. change (value z target r s v = z2) in Z'.
  apply distance; [exact D|]. unfold far in F.
  rewrite !orb_true_iff,Z.ltb_lt,Z.leb_le in F.
  destruct F as [[H|H]|H].
  - apply IZR_lt in H. rewrite plus_IZR in H.
    specialize (L y). specialize (U0 y). lra.
  - apply IZR_le in H. rewrite plus_IZR in H.
    specialize (L z). specialize (U0 z). left. lra.
  - apply existsb_exists in H as [q [_ H]].
    rewrite andb_true_iff,!Z.leb_le in H. destruct H as [Q H].
    apply IZR_le in H. rewrite !plus_IZR,!mult_IZR in H.
    specialize (L (tilt q)). specialize (U0 (tilt q)).
    rewrite tilted in L,U0. apply IZR_le in Q.
    pose proof (Rmult_le_compat_l _ _ _ Q Gap). right. nra.
Qed.
(** A bound on total horizontal movement including all pushes can be
    split into a motion budget and a correction budget. *)
Definition length_at_most (dx dz limit : R) :=
  0 <= limit /\ dx*dx+dz*dz <= limit*limit.

Lemma add_bounds a b c d p q :
  length_at_most a b p -> length_at_most c d q ->
  length_at_most (a+c) (b+d) (p+q).
Proof.
  intros [P B] [Q D]. split; [lra|].
  assert (H : (a*a+b*b)*(c*c+d*d) <= p*p*(q*q)).
  { apply Rmult_le_compat; nra. }
  assert (L : a*c+b*d <= p*q).
  { pose proof (Rle_0_sqr (a*d-b*c)) as T. unfold Rsqr in T.
    assert (K : 0 <= p*q) by (apply Rmult_le_pos; auto).
    nra. }
  nra.
Qed.

Definition required d dx dz :=
  forall u v p q, length_at_most u v p -> length_at_most (dx-u) (dz-v) q ->
  IZR d <= p+q.

Lemma budget d dx dz : reach d dx dz -> required d dx dz.
Proof.
  unfold reach, required. intros H u v p q U Q.
  destruct (add_bounds _ _ _ _ _ _ U Q) as [S B]. nra.
Qed.

Definition transfers data :=
  forall i t x1 y1 z1 x2 y2 z2,
    (0 <= i < 1126)%Z -> i <> 185%Z ->
    decode data i = Some t -> (0 < y (normal t))%Z ->
    E.projected t x1 y1 z1 -> E.projected target x2 y2 z2 ->
    (y2-y1 <= 80 -> required 1911 (x2-x1) (z2-z1)) /\
    (y2-y1 <= 102 -> required 1820 (x1-x2) (z1-z2)).

Lemma separate data : inventory data = true -> transfers data.
Proof.
  intros H i t x1 y1 z1 x2 y2 z2 I N T F P Q.
  destruct (select_row _ _ _ H I N T F) as [[A B] _].
  split; intro D; apply budget.
  - exact (from_pair _ _ _ _ _ _ _ _ _ A ltac:(lia) P Q D).
  - pose proof (from_pair _ _ _ _ _ _ _ _ _ B ltac:(lia) P Q D) as R0.
    unfold reach in *. nra.
Qed.

(** Direct access from another static floor by a fall from rest.
    The budget adds 200 units for all corrections, as well as one
    complete 160-unit movement beyond the n full updates. *)
Definition descent n :=
  if Rle_dec n 19 then 2*n*(n-1) else 75*n-741.
Lemma lines n : 0 <= n ->
  40*n-221 <= descent n /\ 75*n-741 <= descent n.
Proof.
  unfold descent. intros H. destruct Rle_dec; [|split; lra].
  pose proof (Rle_0_sqr (2*n-21)) as S. unfold Rsqr in S.
  assert (T : 0 <= (19-n)*(39-2*n)) by (apply Rmult_le_pos;lra).
  split; nra.
Qed.

Lemma score_value a b t r s h :
  value (score a b) t r s h =
    IZR a * value px t r s h + IZR b * value z t r s h + 800 * value y t r s h.
Proof.
  destruct t as [[p q] u]. unfold value,E.mix,score.
  rewrite !plus_IZR,!mult_IZR. ring.
Qed.

Lemma axis a b k dx dz d :
  0 <= k -> a*a+b*b <= k*k ->
  length_at_most dx dz d -> a*dx+b*dz <= k*d.
Proof.
  intros K A [D L].
  assert (M : (a*a+b*b)*(dx*dx+dz*dz) <= k*k*(d*d)).
  { apply Rmult_le_compat; nra. }
  assert (N : 0 <= k*d) by (apply Rmult_le_pos;auto).
  pose proof (Rle_0_sqr (a*dz-b*dx)) as T. unfold Rsqr in T. nra.
Qed.

Definition blocked_at fast t :=
  forall x1 y1 z1 x2 y2 z2 n,
  E.projected t x1 y1 z1 -> E.projected target x2 y2 z2 ->
  0 <= n -> y2-y1 <= 80 -> descent n <= y1-y2+80 ->
  ~ length_at_most (x2-x1) (z2-z1) (IZR (rate fast)*(n+1)+200).
Definition blocked := blocked_at false.

Lemma access_limit fast t : separated_at fast t = true -> blocked_at fast t.
Proof.
  unfold separated_at,blocked_at. rewrite orb_true_iff,Z.ltb_lt.
  intros Cert x1 y1 z1 x2 y2 z2 n
    (a&b&c&A&B&C&S&X&Y&Z0) (r&s&h&D&F&G&T&X'&Y'&Z') N Gap Fall Len.
  assert (L : forall f, value f t a b c <= IZR (high f t))
    by (intro f; exact (proj2 (linear_bounds _ _ _ _ _ A B C S))).
  assert (U0 : forall f, IZR (low f target) <= value f target r s h)
    by (intro f; exact (proj1 (linear_bounds _ _ _ _ _ D F G T))).
  change (value px t a b c = x1) in X. change (value px target r s h = x2) in X'.
  change (value y t a b c = y1) in Y. change (value y target r s h = y2) in Y'.
  change (value z t a b c = z1) in Z0. change (value z target r s h = z2) in Z'.
  destruct Cert as [H | H].
  - apply IZR_lt in H. rewrite plus_IZR in H.
    specialize (L y). specialize (U0 y). lra.
  - apply existsb_exists in H as [[u v] [_ H]]. rewrite orb_true_iff in H.
    assert (Q : forall i j k m, (0<=k)%Z -> ray fast t i j k m = true ->
               IZR k*n-IZR m <= descent n -> False).
    { intros i j k m K R0 M.
      unfold ray in R0. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in R0.
      destruct R0 as [R0 B0]. apply IZR_le in R0,K. apply IZR_lt in B0.
      rewrite !plus_IZR,!mult_IZR in R0. rewrite !plus_IZR,!mult_IZR,!plus_IZR in B0.
      specialize (L (score i j)). specialize (U0 (score i j)).
      rewrite score_value,X,Y,Z0 in L. rewrite score_value,X',Y',Z' in U0.
      assert (P : 0 <= IZR (scale fast)) by (destruct fast; cbn [scale]; lra).
      pose proof (axis _ _ _ _ _ _ (Rmult_le_pos _ _ P K) R0 Len).
      destruct fast; cbn [scale rate] in *; nra. }
    destruct (lines _ N) as [M1 M2]. destruct H as [H|H].
    + exact (Q _ _ 40%Z 221%Z ltac:(lia) H M1).
    + exact (Q _ _ 75%Z 741%Z ltac:(lia) H M2).
Qed.

Definition inbound data :=
  forall i t, (0 <= i < 1126)%Z -> i <> 185%Z ->
    decode data i = Some t -> (0 < y (normal t))%Z -> blocked t.
Lemma inbound_ok data : inventory data = true -> inbound data.
Proof.
  intros H i t I N T F. apply access_limit.
  exact (proj2 (select_row _ _ _ H I N T F)).
Qed.

Definition faster_inbound data :=
  forall i t, (0 <= i < 1126)%Z -> i <> 185%Z ->
    decode data i = Some t -> (0 < y (normal t))%Z ->
    sloping t = true -> blocked_at true t.
Lemma faster_ok data : fast_map data = true -> faster_inbound data.
Proof.
  unfold fast_map. rewrite forallb_forall.
  intros H i t I N T F S. apply access_limit.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  unfold fast_row in H. rewrite Z2Nat.id in H by lia. rewrite T,S in H.
  rewrite !orb_true_iff, Z.eqb_eq, Z.leb_le in H. intuition (lia || discriminate).
Qed.

(** A separate conditional estimate for a direct descent to the T11
    launch floor. The hypotheses describe a flight trace and are not a
    claim about every execution of the airborne actions. *)
Definition landing : triangle :=
  ((1375,-2280,-5309),(1142,-2369,-5755),(993,-2369,-5614))%Z.

Lemma axis_limit dx dz u v :
  -5432 <= dx <= 5432 -> -9067 <= dz <= 9067 ->
  u*u+v*v <= 1 -> u*dx+v*dz <= 10600.
Proof.
  intros X Z0 H.
  assert (A : dx*dx+dz*dz <= 10600*10600) by nra.
  assert (B : (u*u+v*v)*(dx*dx+dz*dz) <= 1*(10600*10600)).
  { apply Rmult_le_compat; nra. }
  pose proof (Rle_0_sqr (v*dx-u*dz)) as T. unfold Rsqr in T. nra.
Qed.

Lemma flight_box x1 y1 z1 x2 y2 z2 u v :
  E.projected target x1 y1 z1 -> E.projected landing x2 y2 z2 ->
  u*u+v*v <= 1 -> 5803 <= y1-y2 /\ u*(x2-x1)+v*(z2-z1) <= 10600.
Proof.
  intros (a&b&c&A&B&C&S&X&Y&Z0) (r&s&h&D&F&G&T&X'&Y'&Z') N.
  assert (L : forall f, IZR (low f target) <= E.mix f target a b c <= IZR (high f target))
    by (intro f; exact (linear_bounds _ _ _ _ _ A B C S)).
  assert (U0 : forall f, IZR (low f landing) <= E.mix f landing r s h <= IZR (high f landing))
    by (intro f; exact (linear_bounds _ _ _ _ _ D F G T)).
  fold px in X,X'. fold y in Y,Y'. fold z in Z0,Z'.
  split.
  - specialize (L y). specialize (U0 y). rewrite Y in L. rewrite Y' in U0.
    change (3523 <= y1 <= 4137) in L. change (-2369 <= y2 <= -2280) in U0. lra.
  - apply axis_limit; [| | exact N].
    + specialize (L px). specialize (U0 px). rewrite X in L. rewrite X' in U0.
      change (-4057 <= x1 <= -3930) in L. change (993 <= x2 <= 1375) in U0. lra.
    + specialize (L z). specialize (U0 z). rewrite Z0 in L. rewrite Z' in U0.
      change (1059 <= z1 <= 3312) in L. change (-5755 <= z2 <= -5309) in U0. lra.
Qed.

Definition count (n : nat) := IZR (Z.of_nat n).
Lemma next_count n : count (S n) = count n + 1.
Proof. unfold count. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite plus_IZR. reflexivity. Qed.

(** From a supplied +35, a straight run has limited room to accelerate.
    Speed zero is the initial sample, and sample S n is the exit. *)
Definition run (speed travel : nat -> R) n :=
  speed O = 35 /\ travel O = 0 /\
  forall j, (j < n)%nat ->
    489/100 <= speed (S j)-speed j <= 489161/100000 /\
    (562/10000)*speed (S j)-1/100 <= travel (S j)-travel j.

Lemma progress s d n : run s d n ->
  35+(489/100)*count n <= s n <= 35+(489161/100000)*count n /\
  (562/10000)*(35*count n + (489/200)*count n*(count n+1))-count n/100 <= d n.
Proof.
  induction n as [|n IH].
  - change (count O) with 0. intros [A [B _]]. repeat split; lra.
  - rewrite next_count. intros [A [B F]].
    destruct IH as [[P Q] D].
    { split; [exact A|split; [exact B|intros j J; apply F; lia]]. }
    destruct (F n ltac:(lia)) as [[M N] T]. repeat split; nra.
Qed.

Definition charge :=
  forall x1 y1 z1 x2 y2 z2 u v s d n,
    E.projected target x1 y1 z1 -> E.projected target x2 y2 z2 ->
    u*u+v*v <= 1 -> run s d n ->
    d n <= u*(x2-x1)+v*(z2-z1)+3 ->
    s (S n)-s n <= 489161/100000 ->
    (n <= 120)%nat /\ s (S n) <= 62688481/100000.

Lemma extent x0 y0 z0 : E.projected target x0 y0 z0 ->
  -4057 <= x0 <= -3930 /\ 1059 <= z0 <= 3312.
Proof.
  intros (a&b&c&A&B&C&S&X&Y&Z0).
  pose proof (linear_bounds px target a b c A B C S) as RX.
  pose proof (linear_bounds z target a b c A B C S) as RZ.
  unfold value in RX,RZ. fold px in X. fold z in Z0. rewrite X in RX. rewrite Z0 in RZ.
  split; [exact RX|exact RZ].
Qed.

Lemma charge_limit : charge.
Proof.
  intros x1 y1 z1 x2 y2 z2 u v s d n P Q N R0 Bound Exit.
  destruct (extent _ _ _ P) as [X Z0]. destruct (extent _ _ _ Q) as [X' Z'].
  assert (K : length_at_most (x2-x1) (z2-z1) 2257) by (split; nra).
  pose proof (axis u v 1 _ _ _ ltac:(lra) ltac:(lra) K) as M.
  destruct (progress _ _ _ R0) as [[V V'] D].
  assert (L : (n <= 120)%nat).
  { destruct (le_dec n 120) as [H|H]; [exact H|].
    assert (B : 121 <= count n) by (apply IZR_le; lia). nra. }
  assert (U0 : count n <= 120) by (apply IZR_le; lia).
  split; [exact L|lra].
Qed.

(** Index zero is arrival. Speed k is k updates before arrival.
    Travel k is the cumulative projection of those k full preceding
    steps on the same axis. The landing step itself is not counted. *)
Definition tail_bounds (speed travel : nat -> R) (n : nat) :=
  travel O = 0 /\
  forall k, (k<n)%nat ->
   (100 <= speed k -> speed k <= speed (S k) + 16/100) /\
   speed (S k) - 1 <= travel (S k) - travel k.

Lemma tail_min speed travel n goal :
  197 <= goal ->
  count n <= 57 -> tail_bounds speed travel n ->
  goal <= speed O ->
  goal - count n * (16/100) <= speed n /\
  count n * (goal-1) - (8/100)*count n*(count n+1) <= travel n.
Proof.
  intro Floor. induction n as [|n IH].
  - change (count O) with 0. intros _ [H _] V. split; lra.
  - rewrite next_count. intros C [H F] V.
    destruct IH as [A B]; [lra|split; [exact H|intros k K;apply F;lia]|exact V|].
    destruct (F n ltac:(lia)) as [G M].
    specialize (G ltac:(lra)). split; nra.
Qed.

(** The first two inequalities allow 2 units of vertical slack, 75 per
    update, and at most 684 descent over the first 19 updates. The final
    inequality gives 300 units to all adverse projection outside the tail. *)
Definition direct :=
  forall x1 y1 z1 x2 y2 z2 u v full speed travel,
  E.projected target x1 y1 z1 -> E.projected landing x2 y2 z2 ->
  u*u+v*v <= 1 ->
  y1-y2 <= 2+75*(count full+1) ->
  (18 <= count full -> y1-y2 <= 2+684+75*(count full-18)) ->
  tail_bounds speed travel (full-30)%nat ->
  travel 57%nat <= u*(x2-x1)+v*(z2-z1)+300 ->
  (87<=full)%nat /\ speed O < 197.

Lemma flight : direct.
Proof.
  intros x1 y1 z1 x2 y2 z2 u v n s d P Q U Fall First Bounds Limit.
  destruct (flight_box _ _ _ _ _ _ _ _ P Q U) as [DY DX].
  specialize (First ltac:(lra)).
  assert (N : (87<=n)%nat).
  { destruct (le_dec 87 n) as [K|K]; [exact K|].
    assert (B : count n <= 86) by (apply IZR_le; lia). lra. }
  split; [exact N|].
  destruct (Rlt_le_dec (s O) 197) as [V|V]; [exact V|].
  assert (T : tail_bounds s d 57).
  { destruct Bounds as [H F]. split; [exact H|intros k K; apply F; lia]. }
  pose proof (proj2 (tail_min s d 57%nat 197 ltac:(lra) ltac:(change (57<=57); lra) T V)) as L.
  change (count 57) with 57 in L. lra.
Qed.

(** Even an arbitrary start to the last 57 steps within map bounds
    cannot deliver +306 to this face with these travel and speed limits.
    This variant needs no restriction on the first part of the flight.
    Up to 200 units can be lost in the final partial step and corrections. *)
Definition map_tail :=
  forall x z0 x2 y2 z2 u v speed travel,
    -8192 <= x <= 8192 -> -8192 <= z0 <= 8192 ->
    E.projected landing x2 y2 z2 -> u*u+v*v <= 1 ->
    tail_bounds speed travel 57 ->
    travel 57%nat <= u*(x2-x)+v*(z2-z0)+200 ->
    speed O < 306.

Lemma map_limit : map_tail.
Proof.
  intros x z0 x2 y2 z2 u v s d X Z0 (a&b&c&A&B&C&S&X'&Y'&Z') N T L.
  fold px in X'. fold z in Z'.
  pose proof (linear_bounds px landing _ _ _ A B C S) as RX.
  pose proof (linear_bounds z landing _ _ _ A B C S) as RZ.
  unfold value in RX,RZ. rewrite X' in RX. rewrite Z' in RZ.
  change (993 <= x2 <= 1375) in RX. change (-5755 <= z2 <= -5309) in RZ.
  assert (H : u*(x2-x)+v*(z2-z0) <= 16914).
  { set (p := x2-x). set (q := z2-z0).
    assert (P : -9567 <= p <= 9567) by (unfold p;lra).
    assert (Q : -13947 <= q <= 13947) by (unfold q;lra).
    assert (K : p*p+q*q <= 16914*16914) by nra.
    assert (M : (u*u+v*v)*(p*p+q*q) <= 1*(16914*16914)).
    { apply Rmult_le_compat; nra. }
    pose proof (Rle_0_sqr (v*p-u*q)) as G. unfold Rsqr in G. nra. }
  destruct (Rlt_le_dec (s O) 306) as [V|V]; [exact V|].
  pose proof (proj2 (tail_min s d 57%nat 306 ltac:(lra) ltac:(change (57<=57); lra) T V)) as D.
  change (count 57) with 57 in D. lra.
Qed.

Definition boundary :=
  threshold /\ inventory E.jp = true /\ inventory E.us = true /\
  faster_inbound E.jp /\ faster_inbound E.us /\
  transfers E.jp /\ transfers E.us /\ inbound E.jp /\ inbound E.us /\
  face E.jp 1510 = Some landing /\ face E.us 1510 = Some landing /\ direct /\ map_tail /\ charge.

Theorem checked : boundary.
Proof.
  unfold boundary. refine (conj threshold_ok (conj jp_ok (conj us_ok
    (conj (faster_ok _ fast_jp) (conj (faster_ok _ fast_us)
    (conj (separate _ jp_ok) (conj (separate _ us_ok) (conj (inbound_ok _ jp_ok) (conj (inbound_ok _ us_ok) (conj _ (conj _ (conj flight (conj map_limit charge_limit)))))))))))));
    vm_compute; reflexivity.
Qed.
End Brake868.
