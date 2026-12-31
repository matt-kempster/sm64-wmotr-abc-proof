(** Alternating a free update with a west-wall reflection and then
    holding a fixed facing at 785/1130. These results concern the heading
    tests of ordinary sliding. Entering the state, obtaining the
    required slide velocities and hitting or missing the wall on
    schedule are separate obligations. *)
From Coq Require Import Bool List ZArith Lia.
From compcert Require Import AST Clight Clightdefs Floats Cop Ctypes Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source EarlyGround EastTurn SecondTurn
  YawControl YawCosts RoryCosine Uphill ClimbBarrier SlideOffset GlanceExit.
Import ListNotations SecondTurn YawControl.
Module WestRhythm.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Module B := ClimbBarrier.
Local Open Scope Z_scope.

(** Check the slide-yaw store, including the 16-bit cast and half turn,
    in case 2 of the generated movement routine. This is a syntax
    check, distinct from SlideOffset's execution of the facing fragment. *)
Definition store m yaw wall s :=
 match s with
 | Ssequence
    (Sset v (Efield (Ederef (Etempvar p _) _) f (Tint I16 Signed _)))
    (Sassign (Efield (Ederef (Etempvar q _) _) g (Tint I16 Signed _))
     (Ebinop Oadd
       (Ebinop Osub (Etempvar w _)
         (Ecast (Ebinop Osub (Etempvar t _) (Etempvar u _) _) (Tint I16 Signed _)) _)
       (Econst_int k _) _)) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb f yaw && Pos.eqb g yaw &&
    Pos.eqb w wall && Pos.eqb u wall && Pos.eqb t v && Int.eq k (Int.repr 32768)
 | _ => false end.
Definition wall_case m yaw wall s :=
 match s with
 | Sswitch _ (LScons (Some 0) _ (LScons (Some 1) _ (LScons (Some 2) body _))) =>
    occurs (store m yaw wall) body
 | _ => false end.
Definition source :=
 occurs (wall_case J._m J._slideYaw J._wallAngle) (fn_body J.f_common_slide_action) &&
 occurs (wall_case U._m U._slideYaw U._wallAngle) (fn_body U.f_common_slide_action) &&
 EastTurn.JP.code && EastTurn.US.code && SecondTurn.guards && YawCosts.slide_calls &&
 YawControl.JP.code && YawControl.US.code && Uphill.source.
Lemma source_ok : source=true.
Proof. vm_compute;reflexivity. Qed.

Definition normals d arc :=
 map (EastTurn.yaw d arc) [779;772;785;1130] = map (@Some Z) [16384;16384;16099;16099].
Lemma maps : normals EarlyGround.jp B.aj /\ normals EarlyGround.us B.au.
Proof. split;vm_compute;reflexivity. Qed.

(** Yaws at pi are written unwrapped. a is the magnitude of the
    offset on the bend. b is the eastward offset on the missed beat,
    c the westward offset on the return. *)
Definition facing a := 16384-a.
Definition range_a a := 1<=a<=285.
Definition pair a b c := a<b<=1024 /\ 512-a<c<=1024.
Lemma right d : -16384<d<= -512 -> adjusted d=d+512.
Proof.
 intros D. unfold adjusted.
 rewrite (proj2 (Z.ltb_ge (0) (d)) ltac:(lia) : (0 <? d)=false),
         (proj2 (Z.ltb_lt (-16384) (d)) ltac:(lia) : (-16384 <? d)=true),
         (proj2 (Z.ltb_lt (d) (0)) ltac:(lia) : (d <? 0)=true).
 cbn [andb]. lia.
Qed.
Lemma left d : -32256<=d< -16384 -> adjusted d=d-512.
Proof.
 intros D. unfold adjusted.
 rewrite (proj2 (Z.ltb_ge (0) (d)) ltac:(lia) : (0 <? d)=false),
         (proj2 (Z.ltb_ge (-16384) (d)) ltac:(lia) : (-16384 <? d)=false),
         (proj2 (Z.ltb_ge (16384) (d)) ltac:(lia) : (16384 <? d)=false),
         (proj2 (Z.ltb_lt (-32768) (d)) ltac:(lia) : (-32768 <? d)=true),
         (proj2 (Z.ltb_lt (d) (-16384)) ltac:(lia) : (d <? -16384)=true).
 cbn [andb]. lia.
Qed.
Lemma first a b : range_a a -> a<b<=1024 ->
 slide (facing a) (32768-b)=facing a+512.
Proof.
 unfold range_a,slide,facing. intros A B0.
 rewrite (small (16384-a-(32768-b))) by lia.
 rewrite right by lia. rewrite small by lia. lia.
Qed.
Lemma second a c : range_a a -> 512-a<c<=1024 ->
 slide (facing a+512) (32768+c)=facing a.
Proof.
 unfold range_a,slide,facing. intros A C.
 rewrite (small (16384-a+512-(32768+c))) by lia.
 rewrite left by lia. rewrite small by lia. lia.
Qed.
Definition straight a b c :=
 slide (facing a) (32768-b)=facing a+512 /\
 slide (facing a+512) (32768+c)=facing a /\
 passes 16384 (facing a+512) /\ passes 16384 (facing a) /\
 GlanceExit.reflected 16384 (32768+c)=32768-c.
Lemma straight_ok a b c : range_a a -> pair a b c -> straight a b c.
Proof.
 intros A [H K]. split;[exact (first _ _ A H)|].
 split;[exact (second _ _ A K)|].
 unfold passes,facing,GlanceExit.reflected,range_a in *.
 rewrite (small (32768+c-16384)) by lia.
 repeat rewrite small by lia. lia.
Qed.
Definition bend a :=
 slide (facing a) (32768-a)=facing a /\
 passes 16099 (facing a) /\
 GlanceExit.reflected 16099 (32768-a)=32198+a.
Lemma bend_ok a : range_a a -> bend a.
Proof.
 unfold range_a,bend,passes,facing,slide,GlanceExit.reflected. intros A.
 replace (16384-a-(32768-a)) with (-16384) by lia.
 change (adjusted (short (-16384))) with (-16384).
 rewrite (small (32768-a-16099)) by lia.
 repeat rewrite small by lia. lia.
Qed.

Fixpoint run_pairs l h :=
 match l with
 | [] => h
 | (b,c)::tail => run_pairs tail (slide (slide h (32768-b)) (32768+c))
 end.
Lemma repeat_ok a l : range_a a -> Forall (fun p => pair a (fst p) (snd p)) l ->
 run_pairs l (facing a)=facing a.
Proof.
 intros A P. induction P as [|[b c] tail [H K] _ IH];[reflexivity|].
 cbn [run_pairs]. rewrite (first a b A H),(second a c A K). exact IH.
Qed.

(** Exact table check. Trying instead to hold an exact sideways
    alignment into the straight wall, then switching to the required
    785 alignment by full 512 turns, would need a+c divisible by 512.
    No pair of the indicated offsets has this property. *)
Definition no_partner arc i :=
 let a := Z.of_nat i in
 negb (YawCosts.octant arc (32768-a) && YawCosts.octant arc (32768+(512-a))).
Definition gap arc := forallb (no_partner arc) (seq 1 285).
Definition switch_blocked arc := forall a c, range_a a -> 1<=c<=512 ->
 YawCosts.octant arc (32768-a)=true -> YawCosts.octant arc (32768+c)=true ->
 forall k, 16384+c + 512*k <> facing a.
Lemma conflict arc : gap arc=true -> switch_blocked arc.
Proof.
 unfold gap,switch_blocked,range_a,facing. rewrite forallb_forall.
 intros T a c A C H K k E.
 assert (P:c=512-a) by lia. subst c.
 specialize (T (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold no_partner in T. rewrite Z2Nat.id in T by lia.
 rewrite H,K in T. discriminate.
Qed.

(** A nonempty family of alternating offsets supported by both
    arctangent tables. Table membership does not imply that the
    corresponding differing velocity ratios are mutually reachable. *)
Definition example arc :=
 (forall b c, (b=194 \/ b=204) -> (c=397 \/ c=407) -> pair 183 b c) /\
 YawCosts.octant arc (32768-183)=true /\
 YawCosts.octant arc (32768-194)=true /\
 YawCosts.octant arc (32768-204)=true /\
 YawCosts.octant arc (32768+397)=true /\
 YawCosts.octant arc (32768+407)=true.
Lemma tables : gap B.aj=true /\ gap B.au=true /\ example B.aj /\ example B.au.
Proof.
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split.
 - split;[unfold pair;intros;lia|repeat split;vm_compute;reflexivity].
 - split;[unfold pair;intros;lia|repeat split;vm_compute;reflexivity].
Qed.

(** The 397 straight-wall offset and the 183 bend offset yield
    different reflected headings but the very same sine-table bin. *)
Definition components dirs h x z :=
 match nth_error dirs (RoryCosine.bin h) with
 | Some (Init_float32 sx,Init_float32 cz) =>
    Int.eq (Float32.to_bits (Float32.mul Uphill.four sx)) (Int.repr x) &&
    Int.eq (Float32.to_bits (Float32.mul Uphill.four cz)) (Int.repr z)
 | _ => false end.
Definition vectors dirs :=
 components dirs (GlanceExit.reflected 16384 (32768+407)) 1042502091 3229600738 &&
 components dirs (GlanceExit.reflected 16384 (32768+397)) 1042090632 3229601745 &&
 components dirs (GlanceExit.reflected 16099 (32768-183)) 1042090632 3229601745.
Lemma vectors_ok : vectors B.dj=true /\ vectors B.du=true.
Proof. split;vm_compute;reflexivity. Qed.

Definition boundary :=
 SlideOffset.boundary /\ source=true /\
 normals EarlyGround.jp B.aj /\ normals EarlyGround.us B.au /\
 switch_blocked B.aj /\ switch_blocked B.au /\ example B.aj /\ example B.au /\
 (vectors B.dj=true /\ vectors B.du=true) /\
 (forall a b c, range_a a -> pair a b c -> straight a b c) /\
 (forall a l, range_a a -> Forall (fun p => pair a (fst p) (snd p)) l ->
   run_pairs l (facing a)=facing a) /\
 (forall a, range_a a -> bend a).
Theorem checked : boundary.
Proof.
 destruct tables as [T [U0 [J0 U1]]].
 split;[exact slide_offset_checked|]. split;[exact source_ok|].
 split;[exact (proj1 maps)|]. split;[exact (proj2 maps)|].
 split;[exact (conflict _ T)|]. split;[exact (conflict _ U0)|].
 split;[exact J0|]. split;[exact U1|]. split;[exact vectors_ok|].
 split;[exact straight_ok|].
 split;[exact repeat_ok|exact bend_ok].
Qed.
End WestRhythm.
Theorem west_rhythm_checked : WestRhythm.boundary.
Proof. exact WestRhythm.checked. Qed.
