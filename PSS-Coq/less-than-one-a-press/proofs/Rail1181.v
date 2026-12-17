(** The last eight hypothetical ground quarters into the X=1700
    approach to 1044. Use the local generated terrain, direction table
    and transfer arithmetic of Rail1177. The two directions after the
    drop are a separate air-control question. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
  jp_mario_step us_mario_step jp_surface_collision us_surface_collision jp_surface_load us_surface_load.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  InsideRail SlideSpeed T11Ground T11Facing Before1190 Rail1177.
Import PSSMesh Rail1177 ListNotations.
Module Rail1181.
Local Open Scope Z_scope.

Definition entry := Aim (-19890) (10580656,10580656)
  ((13926400,13926400),(-35186688,-35112960)) 8.
Definition local (t : triangle) :=
  let '((a,b,c),(d,e,f),(g,h,i)) := t in
  (0 <? snd (fst (normal t))) &&
  (Z.min a (Z.min d g) <=? 2307) && (1699 <=? Z.max a (Z.max d g)) &&
  (Z.min b (Z.min e h) <=? -1900) && (-2250 <=? Z.max b (Z.max e h)) &&
  (Z.min c (Z.min f i) <=? -4060) && (-4300 <=? Z.max c (Z.max f i)).
Definition nearby d := filter local (flat_map (InsideRail.at_index d) InsideRail.all_offsets).
Definition rim : triangle := ((2275,-1996,-4043),(2378,-1996,-4044),(2352,-2088,-4825)).
Definition road : triangle := ((2275,-2098,-4043),(1844,-2190,-4763),(1410,-2190,-4710)).
Definition wall1 : triangle := ((1410,-2190,-4710),(1410,-2088,-4710),(1449,-1996,-4029)).
Definition wall2 : triangle := ((1410,-2190,-4710),(1449,-1996,-4029),(1449,-2098,-4029)).
Definition bound := word 1121045440.
Definition forced t p u r :=
  (if tri_eq t rim then true else false) &&
  (if tri_eq u road then true else false) &&
  guard t p u r &&
  Float32.cmp Cge (Float32.sub (height t p) (height u r)) bound &&
  Float32.cmp Cge (height t p) (single_int (-2001)).
Definition missing : observation := fun t p u r =>
  ~ (t=rim /\ u=road /\ guard t p u r = true /\
     Float32.cmp Cge (Float32.sub (height t p) (height u r)) bound = true /\
     Float32.cmp Cge (height t p) (single_int (-2001)) = true).
Definition check table fs :=
  match dir table entry with
  | Some (Init_float32 x, Init_float32 z) =>
    match scaled x, scaled z with
    | Some dx, Some dz => reject_for forced fs entry dx dz 8 0 (region entry)
        ((0,0,0),(0,0,0),(0,0,0))
    | _,_ => false end
  | _ => false end.
Definition absence fs table (test : observation) :=
  forall ax az, dir table entry = Some (Init_float32 ax, Init_float32 az) ->
  forall x z, inside (region entry) x z ->
  ~ suffix test fs entry ax az 8 0 x z ((0,0,0),(0,0,0),(0,0,0)).
Lemma eliminate fs table : check table fs = true ->
  absence fs table ground /\ absence fs table missing.
Proof.
  unfold check. intro C.
  assert (K : forall (stop : observation),
    (forall t p u r, forced t p u r = true -> ~ stop t p u r) -> absence fs table stop).
  { intros stop H ax az E x z I. rewrite E in C.
    destruct (scaled ax) as [dx|] eqn:A; [|discriminate].
    destruct (scaled az) as [dz|] eqn:B; [|discriminate].
    exact (sound_for forced _ _ _ _ _ _ stop H A B _ _ _ _ _ _ C I). }
  split; apply K; intros t p u r D G; unfold forced in D;
    repeat rewrite andb_true_iff in D; destruct D as [[[[T U] Guard] Drop] Y].
  - unfold ground in G. congruence.
  - apply G. destruct (tri_eq t rim); [|discriminate].
    destruct (tri_eq u road); [|discriminate]. auto.
Qed.

Definition data d table :=
  face d 1181 = Some rim /\ face d 1517 = Some road /\
  face d 1044 = Some wall1 /\ face d 1049 = Some wall2 /\
  length (nearby d) = 5%nat /\ check table (nearby d) = true.
Lemma jp_data : data InsideRail.jp T11Facing.jp.
Proof. do 5 (split; [vm_compute; reflexivity|]). vm_compute; reflexivity. Qed.
Lemma us_data : data InsideRail.us T11Facing.us.
Proof. do 5 (split; [vm_compute; reflexivity|]). vm_compute; reflexivity. Qed.
Definition ceiling (t : triangle) :=
  let '((_,a,_),(_,b,_),(_,c,_)) := t in Z.max a (Z.max b c) + 5.

Local Open Scope R_scope.

(** In normal freefall with initial vertical speed zero the first
    three updates have speeds 0,-4,-8. Allow up to thirteen units
    total descent before the wall query, including rounding. *)
Definition over := forall t y offset,
  (t = wall1 \/ t = wall2) -> finite32 y ->
  -2001 - 13 <= real32 y <= 0 ->
  (offset = 30%Z \/ offset = 150%Z) ->
  IZR (ceiling t) < real32 (Float32.add y (single_int offset)).
Lemma over_checked : over.
Proof.
  intros t y offset T F Y O.
  assert (W : IZR (ceiling t) = -1991) by (destruct T as [T|T]; subst t; reflexivity).
  assert (L : (30 <= offset <= 150)%Z) by lia.
  destruct (exact_int offset ltac:(lia)) as [A B].
  assert (S : 30 <= real32 (single_int offset) <= 150).
  { rewrite A. split; apply IZR_le; lia. }
  destruct (T11Ground.plus13 _ _ F B ltac:(lra)) as [_ [_ E]]. lra.
Qed.

Definition edition d table := data d table /\
  absence (nearby d) table ground /\ absence (nearby d) table missing.
Lemma confirm d table : data d table -> edition d table.
Proof. intro E. split; [exact E|]. destruct E as [_ [_ [_ [_ [_ C]]]]]. exact (eliminate _ _ C). Qed.
Definition boundary :=
  probe_source (single_int 4) (single_int 50) = true /\
  Before1190.US.drop = true /\ Before1190.JP.drop = true /\
  Before1190.US.height = true /\ Before1190.JP.height = true /\
  real32 bound = 429662/4096 /\ over /\
  edition InsideRail.jp T11Facing.jp /\ edition InsideRail.us T11Facing.us.
Theorem checked : boundary.
Proof.
  split; [exact pss_source_checked|].
  do 4 (split; [vm_compute; reflexivity|]).
  split; [change (13749184 * /131072 = 429662/4096); field|].
  split; [exact over_checked|].
  exact (conj (confirm _ _ jp_data) (confirm _ _ us_data)).
Qed.
End Rail1181.

Theorem rail1181_checked : Rail1181.boundary.
Proof. exact Rail1181.checked. Qed.
