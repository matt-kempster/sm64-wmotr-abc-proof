(** Minimum forward speed magnitude for a direct last quarter-step
    with velocity components set by the game's facing table. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary.
From compcert Require Import AST Clight Cop Ctypes Floats Integers.
From LessThanOneAPress.Generated Require us_math_util jp_math_util us_mario jp_mario
  us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed ChargeLimit T11Ground T11Pair T11Post.
Import ListNotations.
Module T11Facing.
Import T11Ground.
Local Open Scope Z_scope.

Definition table_base (table : ident) (cosine : bool) (e : expr) :=
  match e with
  | Evar t _ => negb cosine && Pos.eqb t table
  | Ebinop Oadd (Evar t _) (Econst_int k _) _ =>
      cosine && Pos.eqb t table && Int.eq k (Int.repr 1024)
  | _ => false
  end.

Definition component m face table fwd dest cosine (s : statement) :=
  match s with
  | Ssequence
      (Sset a (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) field _)
        (Econst_int i _) _) _))
      (Ssequence
        (Sset b (Ederef (Ebinop Oadd arr
          (Ebinop Oshr (Ecast (Etempvar a' _) (Tint I16 Unsigned _))
          (Econst_int j _) _) _) _))
        (Ssequence (Sset c (Efield (Ederef (Etempvar q _) _) v _))
          (Sassign (Efield (Ederef (Etempvar r _) _) dst _)
            (Ebinop Omul (Etempvar b' _) (Etempvar c' _) _)))) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb r m && Pos.eqb field face &&
    Int.eq i Int.one && Int.eq j (Int.repr 4) && table_base table cosine arr &&
    Pos.eqb a a' && Pos.eqb b b' && Pos.eqb c c' && Pos.eqb v fwd && Pos.eqb dst dest
  | _ => false
  end.

Definition transfer m src vel idx (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield (Ederef (Etempvar p _) _) f _))
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar q _) _) v _)
        (Econst_int i _) _) _) (Ecast (Etempvar b _) _)) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb f src && Pos.eqb v vel &&
    Int.eq i (Int.repr idx) && Pos.eqb a b
  | _ => false
  end.

Definition setter m face table fwd sx sz vel body :=
  occurs (component m face table fwd sx false) body &&
  occurs (component m face table fwd sz true) body &&
  occurs (transfer m sx vel 0) body && occurs (transfer m sz vel 2) body.
Definition called m fwd setv (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield (Ederef (Etempvar p _) _) f _))
      (Scall None (Evar fn _) [Etempvar q _; Etempvar b _]) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb f fwd && Pos.eqb fn setv && Pos.eqb a b
  | _ => false
  end.
Module USCode.
Import us_mario.
Definition body := setter _m _faceAngle _gSineTable _forwardVel _slideVelX _slideVelZ _vel
  (fn_body f_mario_set_forward_vel).
Import us_mario_actions_moving.
Definition caller := occurs (called _m _forwardVel _mario_set_forward_vel)
  (fn_body f_update_decelerating_speed).
End USCode.
Module JPCode.
Import jp_mario.
Definition body := setter _m _faceAngle _gSineTable _forwardVel _slideVelX _slideVelZ _vel
  (fn_body f_mario_set_forward_vel).
Import jp_mario_actions_moving.
Definition caller := occurs (called _m _forwardVel _mario_set_forward_vel)
  (fn_body f_update_decelerating_speed).
End JPCode.

Definition code := USCode.body && USCode.caller && JPCode.body && JPCode.caller.
Lemma code_ok : code = true.
Proof. vm_compute. reflexivity. Qed.

(** Four rectangles cover the table. In each rectangle the most
    favorable X and Z can be taken independently at the previous
    speed. The corner still fails one of the two necessary tests. *)
Definition road_boxes :=
  [(word 3212562765,single_int 1);(single_int (-1),word 1043170401);
   (word 3212589864,word 1043677336);(word 3212567379,word 1043778640)].
Definition corner_boxes :=
  [(word 3212504375,single_int 1);(single_int (-1),word 1044284734);
   (word 3212539114,word 1044891074);(word 3212509454,word 1044992024)].
Definition road_exit :=
  [(word 3212558112,single_int 1); (single_int (-1),word 1043879916)].
Definition corner_exit :=
  [(word 3212499258,single_int 1); (single_int (-1),word 1045092943)].
Definition us := gvar_init us_math_util.v_gSineTable.
Definition jp := gvar_init jp_math_util.v_gSineTable.
Definition dirs (d : list init_data) := combine (firstn 4096 d) (skipn 1024 d).
Definition cover boxes a b :=
  existsb (fun r => negb (Float32.cmp Clt a (fst r) || Float32.cmp Clt (snd r) b)) boxes.
Definition both a b :=
  cover road_boxes a b && cover corner_boxes a b &&
  cover road_exit a b && cover corner_exit a b.
Definition bounded t :=
  is_finite 24 128 t && negb (Float32.cmp Clt t (single_int (-1)) ||
    Float32.cmp Clt (single_int 1) t).
Definition check (entry : init_data * init_data) :=
  match entry with
  | (Init_float32 a, Init_float32 b) =>
      bounded a && bounded b && both a b && both (Float32.neg a) (Float32.neg b)
  | _ => false
  end.
Definition complete d :=
  Nat.eqb (length (dirs d)) 4096 && forallb check (dirs d).
Definition cutoff := word 3316581254.
Definition rejects (exit : bool) p q v (r : float32 * float32) :=
  let a := fst r in let b := snd r in
  bounded a && bounded b &&
  negb (Float32.cmp Clt (single_int 0) a || Float32.cmp Clt b (single_int 0)) &&
  (negb (gate p q (Float32.mul a v) (Float32.mul b v)) ||
    (exit && Float32.cmp Clt (coord q (Float32.mul b v)) cutoff)).

Local Open Scope R_scope.

Lemma no_lt a b : finite32 a -> finite32 b ->
    Float32.cmp Clt a b = false -> real32 b <= real32 a.
Proof.
  intros A B L. apply Rnot_lt_le. intro C.
  apply (proj2 (lt_float _ _ A B)) in C. congruence.
Qed.

Lemma unit t : bounded t = true -> finite32 t /\ -1 <= real32 t <= 1.
Proof.
  unfold bounded. rewrite andb_true_iff, negb_true_iff, orb_false_iff.
  intros [F [L H]]. split; [exact F|].
  destruct (exact_int (-1) ltac:(lia)) as [Rm Fm].
  destruct (exact_int 1 ltac:(lia)) as [Rp Fp].
  pose proof (no_lt _ _ F Fm L). pose proof (no_lt _ _ Fp F H). lra.
Qed.

Lemma product a s :
  finite32 a -> -1 <= real32 a <= 1 -> small_speed s ->
  small_speed (Float32.mul a s) /\
  real32 (Float32.mul a s) = rn (real32 a * real32 s).
Proof.
  intros A X [F S].
  assert (B : -512 <= real32 a * real32 s <= 512).
  { destruct (Rle_dec 0 (real32 s)); nra. }
  destruct (ChargeLimit.mult _ _ A F ltac:(lra)) as [H J].
  split; [split; [exact H|]|exact J].
  rewrite J. destruct (exact_int (-512) ltac:(lia)) as [M _].
  destruct (exact_int 512 ltac:(lia)) as [P _].
  pose proof (rn_le (real32 (single_int (-512))) (real32 a * real32 s) ltac:(lra)) as L.
  pose proof (rn_le (real32 a * real32 s) (real32 (single_int 512)) ltac:(lra)) as K.
  rewrite rn_repr in L, K. lra.
Qed.

Lemma entry_data boxes d a b :
  complete d = true -> In (Init_float32 a, Init_float32 b) (dirs d) ->
  (boxes = road_boxes \/ boxes = corner_boxes \/ boxes = road_exit \/ boxes = corner_exit) ->
  bounded a = true /\ bounded b = true /\
  cover boxes a b = true /\ cover boxes (Float32.neg a) (Float32.neg b) = true.
Proof.
  intros H D E. unfold complete in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. specialize (H _ D).
  change (bounded a && bounded b && both a b &&
    both (Float32.neg a) (Float32.neg b) = true) in H.
  unfold both in H. repeat rewrite andb_true_iff in H.
  destruct E as [E|[E|[E|E]]]; subst boxes; tauto.
Qed.

Lemma choose_box boxes a b s :
  bounded a = true -> bounded b = true -> small_speed s ->
  cover boxes a b = true -> cover boxes (Float32.neg a) (Float32.neg b) = true ->
  exists u w, cover boxes u w = true /\ finite32 u /\ finite32 w /\
    real32 (Float32.mul a s) = rn (real32 u * Rabs (real32 s)) /\
    real32 (Float32.mul b s) = rn (real32 w * Rabs (real32 s)).
Proof.
  intros A B S C D. apply unit in A as [Fa X]. apply unit in B as [Fb Y].
  pose proof (proj2 (product _ _ Fa X S)) as U.
  pose proof (proj2 (product _ _ Fb Y S)) as W.
  destruct (Rle_dec 0 (real32 s)) as [L|L].
  - exists a,b. rewrite Rabs_right by lra. tauto.
  - exists (Float32.neg a), (Float32.neg b).
    rewrite !neg_value, Rabs_left by lra. rewrite !Rmult_opp_opp.
    exact (conj D (conj (neg_finite _ Fa) (conj (neg_finite _ Fb) (conj U W)))).
Qed.

Lemma failed exit p q v boxes px pz a b s :
  finite_position p -> finite_position q -> 993 <= real32 p -> real32 q <= -5614 ->
  small_speed v -> forallb (rejects exit p q v) boxes = true ->
  finite_position px -> finite_position pz -> real32 p <= real32 px -> real32 pz <= real32 q ->
  bounded a = true -> bounded b = true -> small_speed s ->
  cover boxes a b = true -> cover boxes (Float32.neg a) (Float32.neg b) = true ->
  gate px pz (Float32.mul a s) (Float32.mul b s) = true ->
  (exit = true -> -560044/100 < real32 (coord pz (Float32.mul b s))) ->
  Rabs (real32 s) <= real32 v -> False.
Proof.
  intros P Q L R V T X Zs I J A B S C D H Zmin G.
  destruct (choose_box _ _ _ _ A B S C D) as [u [w [U [Fu [Fw [Y Y']]]]]].
  apply existsb_exists in U as [[lo hi] [E K]].
  rewrite forallb_forall in T. specialize (T _ E).
  unfold rejects in T. cbn [fst snd] in T, K.
  rewrite !andb_true_iff, negb_true_iff, orb_false_iff in T.
  destruct T as [[[M N] [M0 N0]] Bad].
  apply unit in M as [Fm M]. apply unit in N as [Fn N].
  destruct (exact_int 0 ltac:(lia)) as [O F].
  apply (no_lt _ _ F Fm) in M0. apply (no_lt _ _ Fn F) in N0.
  rewrite negb_true_iff, orb_false_iff in K. destruct K as [K1 K2].
  apply (no_lt _ _ Fu Fm) in K1. apply (no_lt _ _ Fn Fw) in K2.
  destruct (product _ _ Fm M V) as [Sm Em].
  destruct (product _ _ Fn N V) as [Sn En].
  apply unit in A as [Fa A]. apply unit in B as [Fb B].
  pose proof (proj1 (product _ _ Fa A S)) as Sa.
  pose proof (proj1 (product _ _ Fb B S)) as Sb.
  pose proof (Rabs_pos (real32 s)).
  assert (D1 : real32 (Float32.mul lo v) <= real32 (Float32.mul a s)).
  { rewrite Em, Y. apply rn_le. nra. }
  assert (D2 : real32 (Float32.mul b s) <= real32 (Float32.mul hi v)).
  { rewrite En, Y'. apply rn_le. nra. }
  destruct (limits _ _ _ _ X Zs Sa Sb ltac:(lra) ltac:(lra) H) as [[_ XX] _].
  apply orb_true_iff in Bad as [Bad|Bad].
  2: { apply andb_true_iff in Bad as [E' Bad].
       assert (Yc : real32 cutoff = -11469702/2048) by reflexivity.
       pose proof (coord_order _ _ _ _ Zs Q (proj1 Sb) (proj1 Sn) J D2).
       assert (Fc : finite32 cutoff) by (vm_compute; reflexivity).
       apply (proj1 (lt_float _ _ (proj1 (coord_value _ _ Q (proj1 Sn))) Fc)) in Bad.
       specialize (Zmin E'). lra. }
  apply negb_true_iff in Bad. unfold gate in Bad.
  apply negb_false_iff in Bad. apply orb_true_iff in Bad as [W|W].
  - pose proof (coord_order _ _ _ _ P X (proj1 Sm) (proj1 Sa) I D1).
    destruct (exact_int 919 ltac:(lia)) as [R9 F9].
    apply (proj1 (lt_float _ _ F9 (proj1 (coord_value _ _ P (proj1 Sm))))) in W. lra.
  - pose proof (north _ _ _ _ _ _ _ _ P Q Sm Sn L R W X Zs Sa Sb I J H XX D1). lra.
Qed.

Definition corrected p q vx vz :=
  let x := coord p vx in let z := coord q vz in
  T11Pair.push x nx T11Pair.ix (distance x z) (T11Pair.inner_distance x z).

Definition target (exit : bool) p q vx vz h :=
  T11Pair.pair p q vx vz h = true /\
  (exit = true -> 919 <= real32 (corrected p q vx vz)).

Lemma needs_z exit p q vx vz h :
  finite_position p -> finite_position q -> small_speed vx -> small_speed vz ->
  993 <= real32 p -> real32 q <= -5614 -> target exit p q vx vz h ->
  gate p q vx vz = true /\ (exit = true -> -560044/100 < real32 (coord q vz)).
Proof.
  intros P Q V W A B [H E].
  unfold T11Pair.pair in H. cbv zeta in H. do 10 (apply andb_true_iff in H as [H _]).
  split; [exact H|]. intro K. specialize (E K).
  apply Rnot_le_lt. intro J.
  destruct (limits _ _ _ _ P Q V W A B H) as [[L R] _].
  destruct (coordinate _ _ P V) as [Fx _].
  destruct (coordinate _ _ Q W) as [Fz [M _]].
  destruct V as [_ V]. destruct W as [_ W]. destruct Q as [_ Q].
  unfold expected, rate, err in L,M.
  pose proof (T11Post.west_of_edge _ _ Fx Fz ltac:(lra) ltac:(lra)) as C.
  unfold corrected in E. cbv zeta in E. lra.
Qed.

Definition bound exit d p q best :=
  forall px pz h a b s, In (Init_float32 a, Init_float32 b) (dirs d) ->
    finite_position px -> finite_position pz -> small_speed s ->
    real32 p <= real32 px -> real32 pz <= real32 q ->
    target exit px pz (Float32.mul a s) (Float32.mul b s) h ->
    real32 best <= Rabs (real32 s).

Lemma prove_bound exit d p q best pred boxes :
  complete d = true ->
  (boxes = road_boxes \/ boxes = corner_boxes \/ boxes = road_exit \/ boxes = corner_exit) ->
  finite_position p -> finite_position q -> 993 <= real32 p -> real32 q <= -5614 ->
  small_speed pred -> finite32 (PSSGround.following pred) ->
  real32 (PSSGround.following pred) = real32 best ->
  forallb (rejects exit p q pred) boxes = true -> bound exit d p q best.
Proof.
  intros D E P Q L R V F G T px pz h a b s I X Zs S U W J.
  destruct (entry_data _ _ _ _ D I E) as [A [B [C N]]].
  pose proof (unit _ A) as [Fa Y]. pose proof (unit _ B) as [Fb Y'].
  destruct (needs_z _ _ _ _ _ _ X Zs (proj1 (product _ _ Fa Y S))
    (proj1 (product _ _ Fb Y' S)) ltac:(lra) ltac:(lra) J) as [H K].
  assert (Z : real32 pred < Rabs (real32 s)).
  { apply Rnot_le_lt. exact (failed _ _ _ _ _ _ _ _ _ _ P Q L R V T X Zs U W A B S C N H K). }
  rewrite <- G. destruct (Rle_dec 0 (real32 s)) as [R'|R'].
  - rewrite Rabs_right in * by lra. exact (PSSGround.successor _ _ (proj1 V) F Z).
  - rewrite Rabs_left in * by lra. rewrite <- neg_value in Z |- *.
    exact (PSSGround.successor _ _ (proj1 V) F Z).
Qed.

Definition minimum_speed exit d p q h s i a b :=
  finite_position p /\ finite_position q /\ finite_position h /\ small_speed s /\
  0 <= real32 s /\
  nth_error (dirs d) i = Some (Init_float32 a, Init_float32 b) /\
  target exit p q (Float32.mul a s) (Float32.mul b s) h /\
  bound exit d p q s.

Definition cases d :=
  minimum_speed false d (single_int 993) (single_int (-5614)) (single_int (-2369))
    (word 1134099148) 3190 (word 3212562765) (word 1043879916) /\
  minimum_speed false d (word 1148731393) (word 3316609025) (word 3306426369)
    (word 1134099156) 3190 (word 3212562765) (word 1043879916) /\
  minimum_speed false d (word 1148768191) (word 3316612844) (word 3306425881)
    (word 1134440124) 3202 (word 3212504375) (word 1045092943) /\
  minimum_speed true d (single_int 993) (single_int (-5614)) (single_int (-2369))
    (word 1134101976) 3191 (word 3212558112) (word 1043981164) /\
  minimum_speed true d (word 1148768191) (word 3316612844) (word 3306425881)
    (word 1134443351) 3203 (word 3212499258) (word 1045193831) /\
  minimum_speed true d (word 1148731393) (word 3316609025) (word 3306426369)
    (word 1134101984) 3191 (word 3212558112) (word 1043981164).

Definition matching d i a b :=
  match nth_error (dirs d) i with
  | Some (Init_float32 u,Init_float32 w) => FrontData.same u a && FrontData.same w b
  | _ => false
  end.
Lemma match_ok d i a b : matching d i a b = true ->
  nth_error (dirs d) i = Some (Init_float32 a,Init_float32 b).
Proof.
  unfold matching. destruct (nth_error (dirs d) i) as [[u w]|]; try discriminate.
  destruct u,w; try discriminate. rewrite andb_true_iff. intros [A B].
  rewrite (ChargeLimit.bits_eq _ _ A), (ChargeLimit.bits_eq _ _ B). reflexivity.
Qed.

Definition entries d :=
  matching d 3190 (word 3212562765) (word 1043879916) = true /\
  matching d 3202 (word 3212504375) (word 1045092943) = true /\
  matching d 3191 (word 3212558112) (word 1043981164) = true /\
  matching d 3203 (word 3212499258) (word 1045193831) = true.

Lemma finite_between t a b :
  (-8192 <= a <= 8192)%Z -> (-8192 <= b <= 8192)%Z ->
  finite32 t -> Float32.cmp Clt t (single_int a) = false ->
  Float32.cmp Clt (single_int b) t = false -> IZR a <= real32 t <= IZR b.
Proof.
  intros A B F X Y. destruct (exact_int _ A) as [I L]. destruct (exact_int _ B) as [J R].
  rewrite <- I, <- J. split; now apply no_lt.
Qed.
Lemma fpos t : finite32 t -> Float32.cmp Clt t (single_int (-7000)) = false ->
    Float32.cmp Clt (single_int 7000) t = false -> finite_position t.
Proof.
  intros F A B. split; [exact F|]. exact (finite_between _ (-7000) 7000 ltac:(lia) ltac:(lia) F A B).
Qed.
Lemma small t : finite32 t -> Float32.cmp Clt t (single_int (-512)) = false ->
    Float32.cmp Clt (single_int 512) t = false -> small_speed t.
Proof.
  intros F A B. split; [exact F|]. exact (finite_between _ (-512) 512 ltac:(lia) ltac:(lia) F A B).
Qed.
Lemma above t a : (-8192 <= a <= 8192)%Z ->
  finite32 t -> Float32.cmp Clt t (single_int a) = false -> IZR a <= real32 t.
Proof.
  intros A F X. destruct (exact_int _ A) as [I L]. rewrite <- I. now apply no_lt.
Qed.
Lemma below t a : (-8192 <= a <= 8192)%Z ->
  finite32 t -> Float32.cmp Clt (single_int a) t = false -> real32 t <= IZR a.
Proof.
  intros A F X. destruct (exact_int _ A) as [I L]. rewrite <- I. now apply no_lt.
Qed.

Ltac calc := vm_compute; reflexivity.
Ltac certify_case D J v rects :=
  unfold minimum_speed;
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj (match_ok _ _ _ _ J) (conj _ _)))))));
    [apply fpos; calc | apply fpos; calc | apply fpos; calc | apply small; calc
    |apply (above _ 0 ltac:(lia)); calc
    |split; [calc|intro; first [discriminate|apply (above _ 919 ltac:(lia)); calc]]
    |apply prove_bound with (pred:=v) (boxes:=rects);
      [exact D | solve [auto 5] |apply fpos; calc|apply fpos; calc
      |apply (above _ 993 ltac:(lia)); calc|apply (below _ (-5614) ltac:(lia)); calc
      |apply small; calc|calc|apply f_equal; apply ChargeLimit.bits_eq; calc|calc]].

Lemma certified d : complete d = true -> entries d -> cases d.
Proof.
  intros D [A [B [C E]]]. unfold cases.
  split; [certify_case D A (word 1134099147) road_boxes|].
  split; [certify_case D A (word 1134099155) road_boxes|].
  split; [certify_case D B (word 1134440123) corner_boxes|].
  split; [certify_case D C (word 1134101975) road_exit|].
  split; [certify_case D E (word 1134443350) corner_exit|].
  certify_case D C (word 1134101983) road_exit.
Qed.

Lemma us_ok : complete us = true.
Proof. vm_compute. reflexivity. Qed.
Lemma jp_ok : complete jp = true.
Proof. vm_compute. reflexivity. Qed.
Lemma entries_us : entries us.
Proof. unfold entries. repeat split; calc. Qed.
Lemma entries_jp : entries jp.
Proof. unfold entries. repeat split; calc. Qed.
Definition boundary := code = true /\ complete us = true /\ complete jp = true /\
  cases us /\ cases jp.
Theorem checked : boundary.
Proof.
  exact (conj code_ok (conj us_ok (conj jp_ok
    (conj (certified _ us_ok entries_us) (certified _ jp_ok entries_jp))))).
Qed.
End T11Facing.
