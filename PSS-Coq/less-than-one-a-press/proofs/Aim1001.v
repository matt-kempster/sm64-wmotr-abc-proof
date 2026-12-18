(** The two heading changes on the fast 1001 approach.
    Headings are conditional on the listed actions and ordinary turns.
    No input history or wall contact is assumed to exist by the program checks. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Cop Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source Mesh InsideRail EastTurn SecondTurn LipTurns WallOrders.
Import ListNotations EastTurn SecondTurn WallOrders.
Module Aim1001.
Local Open Scope Z_scope.

(** Locate the sidestep storage, restore and walking turn increment. *)
Definition member m field e :=
  match e with
  | Efield (Ederef (Etempvar p _) _) f _ => Pos.eqb p m && Pos.eqb f field
  | _ => false end.
Definition store m state arg wall s :=
  match s with
  | Ssequence (Sassign x (Econst_int one _))
      (Ssequence (Sassign y (Ebinop Oadd (Etempvar w _) (Econst_int v _) _)) _) =>
    member m state x && member m arg y && Pos.eqb w wall &&
    Int.eq one Int.one && Int.eq v (Int.repr 32768)
  | _ => false end.
Definition restore m state arg face set s :=
  match s with
  | Ssequence (Sset k a)
      (Sifthenelse (Ebinop Oeq (Etempvar k' _) (Econst_int one _) _)
        (Ssequence (Ssequence (Sset v b)
          (Sassign (Ederef (Ebinop Oadd z (Econst_int idx _) _) _) (Etempvar t _)))
          (Ssequence (Scall _ (Evar f _) [Etempvar p _; Econst_int st _; Econst_int zero _]) _)) _) =>
    member m state a && member m arg b && member m face z &&
    Pos.eqb k k' && Pos.eqb t v && Int.eq one Int.one && Int.eq idx Int.one &&
    Pos.eqb f set && Pos.eqb p m && Int.eq st (Int.repr 205521417) && Int.eq zero Int.zero
  | _ => false end.
Definition rate approach s :=
  match s with
  | Scall _ (Evar f _) [Ecast (Ebinop Osub _ _ _) _; Econst_int zero _;
                         Econst_int a _; Econst_int b _] =>
    Pos.eqb f approach && Int.eq zero Int.zero &&
    Int.eq a (Int.repr 2048) && Int.eq b (Int.repr 2048)
  | _ => false end.
Module JP.
Import jp_mario_actions_moving.
Definition code :=
  occurs (store _m _actionState _actionArg _wallAngle) (fn_body f_push_or_sidle_wall) &&
  occurs (restore _m _actionState _actionArg _faceAngle _set_mario_action)
    (fn_body f_begin_braking_action) &&
  occurs (rate _approach_s32) (fn_body f_update_walking_speed).
End JP.
Module US.
Import us_mario_actions_moving.
Definition code :=
  occurs (store _m _actionState _actionArg _wallAngle) (fn_body f_push_or_sidle_wall) &&
  occurs (restore _m _actionState _actionArg _faceAngle _set_mario_action)
    (fn_body f_begin_braking_action) &&
  occurs (rate _approach_s32) (fn_body f_update_walking_speed).
End US.

Definition rear (t : PSSMesh.triangle) :=
  let '((x,y,z),(a,b,c),(p,q,r)) := t in
  (-7800 <=? Z.max x (Z.max a p)) && (Z.min x (Z.min a p) <=? -5000) &&
  (-4800 <=? Z.max y (Z.max b q)) && (Z.min y (Z.min b q) <=? -4000) &&
  (-1000 <=? Z.max z (Z.max c r)).
Definition east (t : PSSMesh.triangle) :=
  let '((x,_,_),(a,_,_),(p,_,_)) := t in
  WallOrders.near t && (682 <=? Z.max x (Z.max a p)).
Definition east_normals :=
  [-15794;-14002;-8991;-5070;18591;31471;26640;21965;16730;27556;23664;
   18756;16984;-16058;-14177;-10825;-6135;-1297].
Definition grid h := exists k, h = 16384*k.
Definition faces d table :=
  map (yaw d table) [735;1186;1185;1183;890] =
    map (@Some Z) [32768;-16058;-16058;-16384;-16384] /\
  length (filter rear (LipTurns.all_walls d)) = 54%nat /\
  (forall t, In t (filter rear (LipTurns.all_walls d)) ->
    exists n k, surface_yaw table t = Some n /\ n = 8192*k) /\
  (forall t, In t (filter east (LipTurns.all_walls d)) ->
    exists n, surface_yaw table t = Some n /\ In n east_normals).
Definition verify d table :=
  forallb (fun t => match surface_yaw table t with
      | Some n => n mod 8192 =? 0 | _ => false end) (filter rear (LipTurns.all_walls d)) &&
  forallb (fun t => match surface_yaw table t with
      | Some n => existsb (Z.eqb n) east_normals | _ => false end)
      (filter east (LipTurns.all_walls d)).
Lemma maps d table : verify d table = true ->
  map (yaw d table) [735;1186;1185;1183;890] =
    map (@Some Z) [32768;-16058;-16058;-16384;-16384] ->
  length (filter rear (LipTurns.all_walls d)) = 54%nat -> faces d table.
Proof.
  unfold verify. rewrite andb_true_iff. intros [A B] X Y.
  split; [exact X|]. split; [exact Y|]. split; intros t H.
  - apply (proj1 (forallb_forall _ _) A) in H.
    destruct (surface_yaw table t) as [n|] eqn:E; [|discriminate].
    apply Z.eqb_eq in H. exists n, (n/8192).
    split; [reflexivity|]. pose proof (Z.div_mod n 8192 ltac:(lia)). lia.
  - apply (proj1 (forallb_forall _ _) B) in H.
    destruct (surface_yaw table t) as [n|] eqn:E; [|discriminate].
    apply existsb_exists in H as [m [M R]]. apply Z.eqb_eq in R. subst m.
    exists n. auto.
Qed.

(** Coasts and glancing contacts may be omitted. Any number of
    sign-changing reflections on rear-room directions stays axial. *)
Lemma axial ns h r : sequence ns h r ->
  Forall (fun n => exists k, n = 8192*k) ns -> grid h -> grid r.
Proof.
  intro S. induction S as [h|n ns a b c [_ E] S IH]; [auto|].
  intros N [i I]. inversion N as [|? ? [k K] T]; subst.
  apply IH; [exact T|]. unfold grid, bounce, turn.
  destruct (short_spec (8192*k - (16384*i - 8192*k))) as [_ [p P]].
  exists (k-i+4*p). lia.
Qed.
Lemma cannot_aim ns h :
  Forall (fun n => exists k, n = 8192*k) ns ->
  sequence ns (short (32768+32768)) h ->
  ~ (-5824 <= h <= -5504) /\ ~ (-5824 <= h-32768 <= -5504).
Proof.
  intros N S. destruct (axial _ _ _ S N (ex_intro _ 0 eq_refl)) as [k K]. lia.
Qed.

(** Even without the sidestep, bounded consecutive walking changes
    from the landing yaw need at least fourteen updates. *)
Lemma walk ds h : Forall (fun d => -2048 <= d <= 2048) ds ->
  h = short (-32768 + fold_right Z.add 0 ds) ->
  -5824 <= h <= -5504 -> (14 <= length ds)%nat.
Proof.
  intros D E H.
  assert (B : -2048*Z.of_nat (length ds) <= fold_right Z.add 0 ds <=
              2048*Z.of_nat (length ds)).
  { clear E H. induction D; [simpl; lia|].
    cbn [length fold_right]. rewrite Nat2Z.inj_succ. lia. }
  destruct (short_spec (-32768 + fold_right Z.add 0 ds)) as [_ [k K]]. lia.
Qed.
Lemma glance h n b :
  (-32768 <= h <= -27306 \/ 27633 <= h <= 32767) ->
  (n = -16058 \/ n = -16384) -> ~ turns n h b.
Proof.
  intros H N [G _]. apply G. destruct (short_spec (n-h)) as [U [k K]]. lia.
Qed.

Lemma source : JP.code = true /\ US.code = true /\
    faces InsideRail.jp jp_atan /\ faces InsideRail.us us_atan.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; apply maps; vm_compute; reflexivity.
Qed.

(** Negative after 1191. Odd numbers of turns give positive speed,
    so reverse the facing for the comparison. Track complete yaw bins. *)
Definition miss (positive:bool) r :=
  let a := if positive then r-32768 else r in (a <? -7328) || (-7313 <? a).
Fixpoint avoid (fuel:nat) ns (positive:bool) h :=
  miss positive h &&
  match fuel with
  | O => true
  | S n => forallb (fun w => negb (accepted w h) ||
                     avoid n ns (negb positive) (bounce w h)) ns
  end.
Definition gap (fuel:nat) ns :=
  forall xs r, Forall (fun n => In n ns) xs -> (length xs <= fuel)%nat ->
    sequence xs (-28809) r ->
    ~ (-7328 <= (if Nat.odd (length xs) then r-32768 else r) <= -7313).

Lemma sound fuel ns h r pos xs :
  avoid fuel ns pos h = true -> Forall (fun n => In n ns) xs ->
  (length xs <= fuel)%nat -> sequence xs h r ->
  miss (xorb pos (Nat.odd (length xs))) r = true.
Proof.
  intros C F L S. revert fuel pos C F L.
  induction S as [h|a xs h b r [G B] T IH]; intros k p C F L.
  - change (miss (xorb p false) h = true). rewrite xorb_false_r.
    destruct k; cbn [avoid] in C; apply andb_true_iff in C; tauto.
  - destruct k as [|k]; [cbn [length] in L; lia|].
    inversion F as [|? ? A N]; subst. cbn [avoid] in C.
    apply andb_true_iff in C as [_ C].
    apply (proj1 (forallb_forall _ _) C) in A.
    apply guard in G. rewrite G in A. cbn [negb orb] in A.
    specialize (IH k (negb p) A N ltac:(cbn [length] in L; lia)).
    cbn [length]. rewrite Nat.odd_succ, <- Nat.negb_odd.
    destruct p, (Nat.odd (length xs)); exact IH.
Qed.

Lemma verify_gap k ns : avoid k ns false (-28809) = true -> gap k ns.
Proof.
  intros C xs r N L S.
  pose proof (sound _ _ _ _ _ _ C N L S) as A.
  rewrite xorb_false_l in A. unfold miss in A. cbv zeta in A.
  rewrite orb_true_iff, !Z.ltb_lt in A. lia.
Qed.

Definition late :=
  gap 2 (headings InsideRail.jp jp_atan) /\
  gap 2 (headings InsideRail.us us_atan) /\
  gap 3 local_normals /\ gap 4 east_normals /\
  sequence [8026;-14002] (-28809) (-7329) /\
  sequence [10909;16984;21965;-6135] (-28809) (-7323).

Lemma late_checked : late.
Proof.
  assert (J : gap 2 (headings InsideRail.jp jp_atan))
    by (apply verify_gap; vm_compute; reflexivity).
  split; [exact J|]. split.
  - destruct both_checked as [_ [_ [W T]]]. unfold headings. rewrite <- W, <- T. exact J.
  - split; [apply verify_gap; vm_compute; reflexivity|].
    split; [apply verify_gap; vm_compute; reflexivity|].
    split; apply forward_checked; vm_compute; reflexivity.
Qed.

(** The three extra turns of the alternative JP preparation can give
    exactly the desired heading. The earlier ordinary 1198 cannot feed
    that family in either sign, even allowing arbitrary coasts. *)
Definition alternate :=
  sequence [-6135;23664;-10825;23664] (-4832) (-7328) /\
  forall f i j k l r h, turns 7037 f i -> turns (-6135) i j ->
    turns 23664 j k -> turns (-10825) k l -> turns 23664 l r ->
    -17304 <= h <= -6382 -> r <> h /\ r <> h+32768.
Lemma alternate_checked : alternate.
Proof.
  split; [apply forward_checked; vm_compute; reflexivity|].
  intros f i j k l r h A [_ B] [_ C] [_ D] [_ E] H.
  pose proof (LipTurns.outgoing _ _ _ A) as G.
  destruct A as [_ I]. unfold bounce,turn in I,B,C,D,E.
  destruct (short_spec (7037-(f-7037))) as [U _].
  destruct (short_spec (-6135-(i- -6135))) as [_ [p P]].
  destruct (short_spec (23664-(j-23664))) as [_ [q Q]].
  destruct (short_spec (-10825-(k- -10825))) as [_ [s S]].
  destruct (short_spec (23664-(l-23664))) as [_ [t T]].
  assert (M : r = i - 2496 + 65536*(2-p+q-s+t)) by lia.
  split; intro N; apply G; lia.
Qed.

Definition boundary :=
  JP.code = true /\ US.code = true /\
  faces InsideRail.jp jp_atan /\ faces InsideRail.us us_atan /\
  (forall ns h, Forall (fun n => exists k, n = 8192*k) ns ->
    sequence ns (short (32768+32768)) h ->
    ~ (-5824 <= h <= -5504) /\ ~ (-5824 <= h-32768 <= -5504)) /\
  (forall ds h, Forall (fun d => -2048 <= d <= 2048) ds ->
    h = short (-32768 + fold_right Z.add 0 ds) ->
    -5824 <= h <= -5504 -> (14 <= length ds)%nat) /\
  (forall h n b, (-32768 <= h <= -27306 \/ 27633 <= h <= 32767) ->
    (n = -16058 \/ n = -16384) -> ~ turns n h b) /\
  alternate /\ late.

Theorem checked : boundary.
Proof.
  destruct source as [J [U [X Y]]].
  exact (conj J (conj U (conj X (conj Y (conj cannot_aim
    (conj walk (conj glance (conj alternate_checked late_checked)))))))).
Qed.
End Aim1001.
