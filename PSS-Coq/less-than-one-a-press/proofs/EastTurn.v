(** Conditional exclusion for the 1140, 1001, 1198, 1189 return.
    The heading hypotheses concern ordinary turning hits only. We do
    not infer contacts, control or positions from a prior game state. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  EarlyGround Transfer1042 T11Ground T11Facing.
Import ListNotations PSSMesh T11Ground.
Module EastTurn.
Local Open Scope Z_scope.

(** The nonnegative difference branch of the ground quarter and
    the in-place facing update in the reflection routine. *)
Definition glancing d s :=
  match s with
  | Ssequence
      (Sifthenelse (Ebinop Oge (Etempvar p _) (Econst_int lo _) _)
        (Sset t (Ecast (Ebinop Ole (Etempvar q _) (Econst_int hi _) _) _))
        (Sset u (Econst_int zero _)))
      (Sifthenelse (Etempvar v _) (Sreturn (Some (Econst_int k _))) Sskip) =>
      Pos.eqb p d && Pos.eqb q d && Pos.eqb t u && Pos.eqb u v &&
      Int.eq lo (Int.repr 10922) && Int.eq hi (Int.repr 21845) &&
      Int.eq zero Int.zero && Int.eq k Int.one
  | _ => false end.
Definition reflect m face wall s :=
  match s with
  | Ssequence
      (Sset a (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) f _)
        (Econst_int i _) _) _))
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar q _) _) g _)
        (Econst_int j _) _) _)
        (Ebinop Osub (Etempvar w _)
          (Ecast (Ebinop Osub (Etempvar b _) (Etempvar u _) _) _) _)) =>
      Pos.eqb p m && Pos.eqb q m && Pos.eqb f face && Pos.eqb g face &&
      Int.eq i Int.one && Int.eq j Int.one && Pos.eqb a b &&
      Pos.eqb w wall && Pos.eqb u wall
  | _ => false end.
Module JP.
Import jp_mario_step.
Definition code :=
  occurs (glancing _wallDYaw) (fn_body f_perform_ground_quarter_step) &&
  occurs (reflect _m _faceAngle _wallAngle) (fn_body f_mario_bonk_reflection).
End JP.
Module US.
Import us_mario_step.
Definition code :=
  occurs (glancing _wallDYaw) (fn_body f_perform_ground_quarter_step) &&
  occurs (reflect _m _faceAngle _wallAngle) (fn_body f_mario_bonk_reflection).
End US.

(** The horizontal heading of a wall. Keep the small Y component in
    the normalization, including on nonvertical walls in the mesh scan. *)
Definition surface_yaw table tri :=
    let '(x,y,z) := normal tri in
    let sq := fun n => Float32.mul (single_int n) (single_int n) in
    let mag := Float32.sqrt (Float32.add (Float32.add (sq x) (sq y)) (sq z)) in
    let scale := Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single mag)) in
    let unit := fun n => Float32.mul (single_int n) scale in
    let u := Z.abs x in let v := Z.abs z in
    let ratio := Float32.div (unit (Z.min u v)) (unit (Z.max u v)) in
    let ix := Float32.add (Float32.mul ratio (single_int 1024)) (word 1056964608) in
    match Float32.to_int ix with
    | Some k =>
      match nth_error table (Z.to_nat (Int.signed k)) with
      | Some (Init_int16 t) =>
        let a := if u <=? v then Int.signed t else 16384 - Int.signed t in
        let b := if z <? 0 then 32768 - a else a in
        if 0 <? u+v then Some (if x <? 0 then -b else b) else None
      | _ => None end
    | _ => None end.

(** The named turns below additionally require vertical faces. *)
Definition yaw data table i :=
  match face data i with
  | None => None
  | Some tri =>
    let '(_,y,_) := normal tri in
    if y =? 0 then surface_yaw table tri else None
  end.
Definition normals data table :=
  map (yaw data table) [1139;1140;997;1001;1197;1198;1189;1190] =
  map (@Some Z) [3307;3307;-27572;-27572;7037;7037;-10825;-10825].
Lemma normals_jp : normals EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable).
Proof. vm_compute. reflexivity. Qed.
Lemma normals_us : normals EarlyGround.us (gvar_init us_math_util.v_gArctanTable).
Proof. vm_compute. reflexivity. Qed.

(** Negative speed, moving east toward decreasing Z. The normal
    difference is already a nonnegative signed short. Reflections are
    calculated modulo 65536, so inner short casts do not affect the
    final unsigned result. *)
Definition approach h :=
  -16384 <= h <= 0 /\ ~ (10922 <= 3307-h <= 21845).
Definition turn n h := n - (h - n).
Definition first h := turn 3307 h.
Definition last h := turn (-10825) (turn 7037 (turn (-27572) (first h))) mod 65536.
Lemma directions h : approach h ->
  -7614 <= h /\ 6614 <= first h <= 14228 /\ last h = 40204 - first h /\
  1623 <= last h / 16 <= 2099.
Proof.
  unfold approach, last, first, turn. intros H.
  replace (-10825 - (7037 - (-27572 - (3307 - (h - 3307) - -27572) - 7037) - -10825))
    with (40204 - (3307 - (h - 3307)) + (-2)*65536) by lia.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
  split; [lia|]. split; [lia|]. split; [reflexivity|]. split.
  - apply Z.div_le_lower_bound; lia.
  - apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
Qed.

Definition factor := word 1058755259.
Definition check e :=
  match e with
  | Init_float32 a => T11Facing.bounded a && negb (Float32.cmp Clt factor a)
  | _ => false end.
Definition sector d := forallb check (firstn 477 (skipn 1623 d)).
Lemma bins_jp : sector T11Facing.jp = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bins_us : sector T11Facing.us = true.
Proof. vm_compute. reflexivity. Qed.

Lemma member (d:list init_data) start width i e :
  (start <= i < start + width)%nat -> nth_error d i = Some e ->
  In e (firstn width (skipn start d)).
Proof.
  revert d i. induction start as [|k IH]; intros d i I H.
  - simpl. revert d i I H. induction width as [|w IH]; intros d i I H; [lia|].
    destruct d as [|a d]; destruct i; simpl in *; try discriminate.
    + left. congruence.
    + right. apply IH with i; [lia|exact H].
  - destruct d as [|a d]; destruct i; try lia; simpl in *; try discriminate.
    apply IH with i; [lia|exact H].
Qed.

Local Open Scope R_scope.
Definition exclusion d := forall h a s p,
  approach h ->
  nth_error d (Z.to_nat (last h / 16)) = Some (Init_float32 a) ->
  finite32 s -> -496 <= real32 s <= 0 ->
  finite_position p -> 993 <= real32 p ->
  919 < real32 (coord p (Float32.mul a s)).
Lemma miss_entry a s p :
  check (Init_float32 a) = true ->
  finite32 s -> -496 <= real32 s <= 0 ->
  finite_position p -> 993 <= real32 p ->
  919 < real32 (coord p (Float32.mul a s)).
Proof.
  intros D F V P X.
  change (T11Facing.bounded a && negb (Float32.cmp Clt factor a) = true) in D.
  rewrite andb_true_iff, negb_true_iff in D. destruct D as [U L].
  apply T11Facing.unit in U as [Fa U].
  assert (B : T11Facing.bounded factor = true) by (vm_compute; reflexivity).
  apply T11Facing.unit in B as [Fb B].
  apply (T11Facing.no_lt _ _ Fb Fa) in L.
  assert (N : 0 <= real32 factor).
  { apply (T11Facing.above _ 0 ltac:(lia) Fb). vm_compute. reflexivity. }
  destruct (exact_int (-496) ltac:(lia)) as [R4 F4].
  destruct (exact_int 993 ltac:(lia)) as [R9 F9].
  destruct (exact_int 919 ltac:(lia)) as [R1 F1].
  change (real32 (single_int (-496)) = -496) in R4.
  change (real32 (single_int 993) = 993) in R9.
  change (real32 (single_int 919) = 919) in R1.
  assert (P9 : finite_position (single_int 993)) by (split; [exact F9|lra]).
  destruct (T11Facing.product _ s Fa U ltac:(split; [exact F|lra])) as [[Fx _] M].
  destruct (T11Facing.product _ (single_int (-496)) Fb B ltac:(split; [exact F4|lra])) as [[Fy _] W].
  assert (C : Float32.cmp Clt (single_int 919)
    (coord (single_int 993) (Float32.mul factor (single_int (-496)))) = true)
    by (vm_compute; reflexivity).
  apply (proj1 (lt_float _ _ F1 (proj1 (coord_value _ _ P9 Fy)))) in C.
  rewrite <- R1. eapply Rlt_le_trans; [exact C|].
  apply coord_order; try assumption; [lra|].
  rewrite W,M,R4. apply rn_le. nra.
Qed.

Lemma miss d : sector d = true -> exclusion d.
Proof.
  intros D h a s p H A F V P X.
  destruct (directions h H) as [_ [_ [_ J]]].
  unfold sector in D. apply forallb_forall with (x:=Init_float32 a) in D.
  2: { apply member with (i:=Z.to_nat (last h / 16)); [lia|exact A]. }
  exact (miss_entry _ _ _ D F V P X).
Qed.

(** Check that the table actually supplies an entry in both sectors.
    The first turn's cosine is positive, pointing toward increasing Z. *)
Definition cosine_floor := word 1045597065.
Definition zcheck e :=
  match e with
  | Init_float32 a => T11Facing.bounded a && negb (Float32.cmp Clt a cosine_floor)
  | _ => false end.
Definition table_ok (d:list init_data) := (2100 <= length d)%nat /\
    forallb zcheck (firstn 477 (skipn 1437 d)) = true.
Lemma table_jp : table_ok T11Facing.jp.
Proof. split; [vm_compute; lia|vm_compute; reflexivity]. Qed.
Lemma table_us : table_ok T11Facing.us.
Proof. split; [vm_compute; lia|vm_compute; reflexivity]. Qed.

Lemma entries d h : table_ok d -> sector d = true -> approach h ->
  exists a b,
    nth_error d (Z.to_nat (last h / 16)) = Some (Init_float32 a) /\
    nth_error d (Z.to_nat (1024 + first h / 16)) = Some (Init_float32 b) /\
    finite32 b /\ (real32 cosine_floor <= real32 b)%R.
Proof.
  intros [Len C] D H. destruct (directions h H) as [_ [I [_ J]]].
  assert (K : (413 <= first h / 16 <= 889)%Z).
  { split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia. }
  assert (A : nth_error d (Z.to_nat (last h / 16)) <> None)
    by (apply nth_error_Some; lia).
  assert (B : nth_error d (Z.to_nat (1024 + first h / 16)) <> None)
    by (apply nth_error_Some; lia).
  destruct (nth_error d (Z.to_nat (last h / 16))) as [x|] eqn:X; [|contradiction].
  destruct (nth_error d (Z.to_nat (1024 + first h / 16))) as [z|] eqn:Zp; [|contradiction].
  unfold sector in D. apply forallb_forall with (x:=x) in D.
  2: { eapply member; [|exact X]. lia. }
  apply forallb_forall with (x:=z) in C.
  2: { eapply member; [|exact Zp]. lia. }
  destruct x; try discriminate. destruct z; try discriminate.
  eexists; eexists; split; [reflexivity|]. split; [reflexivity|].
  unfold zcheck in C. rewrite andb_true_iff, negb_true_iff in C.
  destruct C as [U L]. apply T11Facing.unit in U as [F _].
  split; [exact F|]. apply T11Facing.no_lt; [exact F|vm_compute; reflexivity|exact L].
Qed.

Definition combined d := forall h, approach h ->
  exists a b,
    nth_error d (Z.to_nat (last h / 16)) = Some (Init_float32 a) /\
    nth_error d (Z.to_nat (1024 + first h / 16)) = Some (Init_float32 b) /\
    finite32 b /\ real32 cosine_floor <= real32 b /\
    forall s p, finite32 s -> -496 <= real32 s <= 0 ->
      finite_position p -> 993 <= real32 p ->
      919 < real32 (coord p (Float32.mul a s)).
Lemma close d : table_ok d -> sector d = true -> combined d.
Proof.
  intros T D h H.
  destruct (entries d h T D H) as [a [b [A [B [F L]]]]].
  exists a,b. exact (conj A (conj B (conj F (conj L (fun s p => miss d D h a s p H A))))).
Qed.

Definition boundary :=
  JP.code = true /\ US.code = true /\ T11Facing.code = true /\
  Transfer1042.code = true /\ T11Ground.source = true /\
  normals EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  normals EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  (forall h, approach h -> (-7614 <= h /\ 6614 <= first h <= 14228 /\
    last h = 40204 - first h /\ 1623 <= last h / 16 <= 2099)%Z) /\
  combined T11Facing.jp /\ combined T11Facing.us.
Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  exact (conj T11Facing.code_ok (conj Transfer1042.code_checked
    (conj T11Ground.source_checked (conj normals_jp (conj normals_us
       (conj directions (conj (close _ table_jp bins_jp) (close _ table_us bins_us)))))))).
Qed.
End EastTurn.
