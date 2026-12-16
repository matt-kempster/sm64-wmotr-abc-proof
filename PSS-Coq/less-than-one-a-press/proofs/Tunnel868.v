(** A flight crossing the tunnel opening before a later 868 floor query.
    The bound uses the last position with headroom. It does not require
    868 to be selected on the very next quarter. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source Mesh EarlyGround Brake868 FastReset.
Import PSSMesh ListNotations.
Local Open Scope Z_scope.

Module Tunnel868.
Module B := Brake868.
Module E := EarlyGround.
Module M := jp_mario_step.
Module J := jp_mario_actions_moving.

(** The position check in perform_air_quarter_step, after the separate
    landing path. An accepted landing need not pass this test. *)
Definition room s :=
  match s with
  | Ssequence (Sset t (Ederef (Ebinop Oadd (Evar p _)
      (Econst_int i _) _) _))
      (Sifthenelse (Ebinop Ogt (Ebinop Oadd (Etempvar t' _)
        (Econst_single k _) _) (Etempvar ceil _) _) _ _) =>
    Pos.eqb p M._nextPos && Int.eq i Int.one && Pos.eqb t t' &&
    Pos.eqb ceil M._ceilHeight &&
    Int.eq (Float32.to_bits k) (Float32.to_bits (single_int 160))
  | _ => false end.

(** Tie the switch to the return value of perform_ground_step. *)
Definition departure s :=
  match s with
  | Ssequence (Scall (Some r) (Evar f _) [Etempvar m _])
      (Sswitch (Etempvar r' _) (LScons (Some 0) (Ssequence call Sbreak) _)) =>
    Pos.eqb f J._perform_ground_step && Pos.eqb m J._m &&
    Pos.eqb r r' && FastReset.changes_to 16779404 call
  | _ => false end.
Definition guards :=
  B.sources &&
  occurs room (fn_body M.f_perform_air_quarter_step) &&
  occurs room (fn_body us_mario_step.f_perform_air_quarter_step) &&
  occurs departure (fn_body J.f_act_braking) &&
  occurs departure (fn_body us_mario_actions_moving.f_act_braking).
Lemma guards_ok : guards = true. Proof. vm_compute. reflexivity. Qed.

Definition north : triangle :=
  ((-3930,3523,1674),(-4057,3523,2698),(-5095,3697,2438)).
Definition south : triangle :=
  ((-3930,3523,1674),(-5095,3697,2438),(-4701,3666,1481)).
Definition matched d :=
  face d 708 = Some north /\ face d 709 = Some south /\ face d 868 = Some B.target.
Lemma jp_ok : matched E.jp. Proof. vm_compute. auto. Qed.
Lemma us_ok : matched E.us. Proof. vm_compute. auto. Qed.

Local Open Scope R_scope.
Definition cover d x y z :=
  exists t, (face d 708 = Some t \/ face d 709 = Some t) /\ E.projected t x y z.
Definition mouth u v :=
  exists r, 0 <= r <= 1 /\ u = -3930-127*r /\ v = 1674+1024*r.

(** Bound the height of either ceiling by a linear function measured
    from any point of the mouth. The first normal is perpendicular to
    the mouth in XZ. The second is rounded outwards at both vertices. *)
Lemma ceiling d : matched d ->
  forall x y z u v dist, cover d x y z -> mouth u v ->
    B.length_at_most (u-x) (v-z) dist -> y <= 3523 + 18/100 * dist.
Proof.
  intros (N&S&_) x y z u v dist (t&T&(a&b&c&A&C&D&F&X&Y&Z0)) (r&H&U&V) L.
  rewrite N,S in T. destruct T as [T|T]; injection T as T; subst t.
  - cbn [north E.mix E.py E.pz fst snd] in X,Y,Z0.
    pose proof (B.axis 1024 127 1080 _ _ _ ltac:(lra) ltac:(lra) L).
    lra.
  - cbn [south E.mix E.py E.pz fst snd] in X,Y,Z0.
    pose proof (B.axis 3510 797 3600 _ _ _ ltac:(lra) ltac:(lra) L).
    lra.
Qed.

(** The allowance is a parameter. 78 gives the nominal real bound.
    At 80, two additional units are available for slack. Dist includes
    wall displacement and any coordinate truncation used in the premises. *)
Definition required d :=
  forall x y z u v dist before X Y Z0 query allowance target,
    cover d x y z -> mouth u v -> B.length_at_most (u-x) (v-z) dist ->
    before + 160 <= y ->
    face d 868 = Some target -> E.projected target X Y Z0 ->
    Y <= query + allowance ->
    160 - allowance - 18/100*dist <= query-before.
Lemma lift d : matched d -> required d.
Proof.
  intros H x y z u v dist before X Y Z0 query allowance t P Q L R T G K.
  pose proof (ceiling _ H _ _ _ _ _ _ P Q L).
  rewrite (proj2 (proj2 H)) in T. injection T as T. subst t.
  destruct G as (a&b&c&A&C&D&F&X0&Y0&Z1).
  cbn [B.target E.mix E.py fst snd] in Y0. lra.
Qed.

(** At 200 horizontal units per update, even the full 50-unit
    quarter plus 100 extra units of movement leaves a deficit. *)
Definition crossing d :=
  forall x y z u v dist before X Y Z0 query target,
    cover d x y z -> mouth u v -> B.length_at_most (u-x) (v-z) dist ->
    before + 160 <= y ->
    face d 868 = Some target -> E.projected target X Y Z0 ->
    Y <= query + 80 ->
    (dist <= 34 -> 7388/100 <= query-before) /\
    (dist <= 50 -> 71 <= query-before) /\
    (dist <= 150 -> 53 <= query-before) /\
    (query <= before -> 4000/9 <= dist).
Lemma deficits d : required d -> crossing d.
Proof.
  intros F x y z u v s b X Y Z0 q t P Q L R T G K.
  pose proof (F _ _ _ _ _ _ _ _ _ _ _ _ _ P Q L R T G K). repeat split; lra.
Qed.

(** Give a launch the full 128 units gained by a +30 rollout
    (30+26+...+2), then allow it to fall from rest after eight
    updates. This is a height envelope, not a movement recurrence. *)
Local Open Scope Z_scope.
Definition east t :=
  B.high (B.score 160 0) t + 800*208 + 160*1340 <?
  B.low (B.score 160 0) B.target.
Definition short_row d j :=
  let i := Z.of_nat j in
  match B.decode d i with
  | None => false
  | Some t => (i =? 185) || (B.y (normal t) <=? 0) ||
              B.far 208 1341 t || east t
  end.
Definition short_map d := forallb (short_row d) (seq 0 1126).
Lemma short_jp : short_map E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma short_us : short_map E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Lemma short d : short_map d = true ->
  forall i t x y z X Y Z0, (0 <= i < 1126)%Z -> i <> 185%Z ->
    B.decode d i = Some t -> (0 < B.y (normal t))%Z ->
    E.projected t x y z -> E.projected B.target X Y Z0 ->
    Y-y <= 208 -> ~B.length_at_most (X-x) (Z0-z) 1340.
Proof.
  unfold short_map. rewrite forallb_forall.
  intros H i t x y z X Y Z0 I N T F P Q L Len.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  unfold short_row in H. rewrite Z2Nat.id in H by lia. rewrite T in H.
  rewrite !orb_true_iff,Z.eqb_eq,Z.leb_le in H.
  destruct H as [[[H|H]|A]|A]; [lia|lia| |].
  - pose proof (B.from_pair _ _ _ _ _ _ _ _ _ A ltac:(lia) P Q L) as D.
    unfold B.reach in D. destruct Len. lra.
  - unfold east in A. apply Z.ltb_lt in A. apply IZR_lt in A.
    rewrite !plus_IZR,!mult_IZR in A.
    destruct P as (a&b&c&C&D&G&S&X1&Y1&Z1).
    destruct Q as (r&s&u&R0&S0&U&M&X2&Y2&Z2).
    pose proof (proj2 (B.linear_bounds (B.score 160 0) t _ _ _ C D G S)) as L1.
    pose proof (proj1 (B.linear_bounds (B.score 160 0) B.target _ _ _ R0 S0 U M)) as L2.
    change (B.value B.px t a b c = x) in X1.
    change (B.value B.px B.target r s u = X) in X2.
    change (B.value B.y t a b c = y) in Y1.
    change (B.value B.y B.target r s u = Y) in Y2.
    rewrite B.score_value,X1,Y1 in L1. rewrite B.score_value,X2,Y2 in L2.
    pose proof (B.axis 160 0 160 _ _ _ ltac:(lra) ltac:(lra) Len). lra.
Qed.

(** From update 19 on, dropping four updates from the fall time
    accounts for more than the rollout's entire initial gain. *)
Lemma catch_up n : 19 <= n ->
  128 + B.descent (n-12) <= B.descent (n-8) /\ 0 <= B.descent (n-12).
Proof.
  intro N. unfold B.descent.
  destruct Rle_dec as [A|A]; destruct Rle_dec as [C|C].
  - split; nra.
  - assert (Pos : 0 <= (n-27)*(31-n)) by (apply Rmult_le_pos; lra).
    split; nra.
  - lra.
  - split; nra.
Qed.
Definition rollout d :=
  forall i t x y z X Y Z0 (ticks : Z), (0 <= i < 1126)%Z -> i <> 185%Z ->
    B.decode d i = Some t -> (0 < B.y (normal t))%Z ->
    E.projected t x y z -> E.projected B.target X Y Z0 ->
    let n := IZR ticks in
    0 <= n -> Y <= y+128+80 ->
    (8 <= n -> B.descent (n-8) <= y+128+80-Y) ->
    ~ B.length_at_most (X-x) (Z0-z) (60*(n+1)+200).
Lemma flight d : short_map d = true -> B.inbound d -> rollout d.
Proof.
  intros H J i t x y z X Y Z0 ticks I N T F P Q n K L Fall Len.
  destruct (Z_le_gt_dec ticks 18) as [A|A].
  - apply IZR_le in A. apply (short _ H _ _ _ _ _ _ _ _ I N T F P Q ltac:(lra)).
    destruct Len as [Pos D]. unfold n in *. split; nra.
  - assert (V : 19 <= n) by (apply IZR_le; lia).
    destruct (catch_up _ V) as [M R0]. specialize (Fall ltac:(lra)).
    specialize (J _ _ I N T F). unfold B.blocked,B.blocked_at in J.
    apply (J _ _ _ _ _ _ (n-12) P Q ltac:(lra) ltac:(lra) ltac:(lra)).
    change (B.length_at_most (X-x) (Z0-z) (160*(n-12+1)+200)).
    destruct Len as [Pos D]. split; nra.
Qed.
Definition boundary :=
  rollout E.jp /\ rollout E.us /\
  guards = true /\ matched E.jp /\ matched E.us /\
  required E.jp /\ required E.us /\ crossing E.jp /\ crossing E.us.
Theorem checked : boundary.
Proof.
  unfold boundary.
  split; [exact (flight _ short_jp (B.inbound_ok _ B.jp_ok))|].
  split; [exact (flight _ short_us (B.inbound_ok _ B.us_ok))|].
  pose proof (lift _ jp_ok) as J. pose proof (lift _ us_ok) as U.
  exact (conj guards_ok (conj jp_ok (conj us_ok
    (conj J (conj U (conj (deficits _ J) (deficits _ U))))))).
Qed.
End Tunnel868.
