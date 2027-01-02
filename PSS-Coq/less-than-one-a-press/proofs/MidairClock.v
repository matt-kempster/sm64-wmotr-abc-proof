(** Ordinary airborne butt slide to freefall before the 1033 landing.
    Generated statement tests and exact local binary32 recurrences. The
    arithmetic intentionally permits an early release of inherited A.
    Floor/wall queries and reachability of the starting flight are separate. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_step us_mario_step.
From PSS.Proofs Require Import Source RailGate GroundSpeed T11Ground Aim1001
 Landing1494 LiftEntry BounceClock BounceLift Height1021 Flight1191 Plane32
 FreeRail T11Facing.
Import ListNotations.
Module MidairClock.
Module L:=BounceLift.
Module D:=Landing1494.
Module P:=Plane32.
Local Open Scope Z_scope.

(** Neither action selects an upward impulse. The common tail stores
    peak height, enables the ascent flag and returns the action. *)
Definition setair m action pos peak flags fn :=
 match fn_body fn with
 | Ssequence _
   (Ssequence (Sswitch (Etempvar a _) cases)
     (Ssequence (Ssequence (Sset k src) (Sassign dst (Etempvar k' _)))
       (Ssequence
          (Ssequence (Sset i fl)
             (Sassign fl' (Ebinop Oor (Etempvar i' _) (Econst_int mask _) _)))
          (Sreturn (Some (Etempvar a' _)))))) =>
   Pos.eqb action a && Pos.eqb action a' &&
   (match select_switch 50333838 cases, select_switch 16779404 cases with
    | LSnil,LSnil=>true | _,_=>false end) &&
   D.yslot m pos src && Aim1001.member m peak dst && Pos.eqb k k' &&
   Aim1001.member m flags fl && Aim1001.member m flags fl' &&
   Pos.eqb i i' && D.int_eq mask 256
 | _=>false end.

(** The step applies gravity before returning to the landing switch.
    The two named actions both pass the "not flying" comparison. *)
Definition after m action gravity wind s :=
 match s with
 | Ssequence
   (Ssequence (Sset i a)
      (Sifthenelse (Ebinop One (Etempvar i' _) (Econst_int k _) _)
         (Scall None (Evar g _) [Etempvar p _]) Sskip))
   (Ssequence (Scall None (Evar w _) [Etempvar r _]) _) =>
   Aim1001.member m action a && Pos.eqb i i' && Pos.eqb g gravity &&
   Pos.eqb w wind && Pos.eqb p m && Pos.eqb r m &&
   negb (D.int_eq k 50333838) && negb (D.int_eq k 16779404)
 | _=>false end.

Module JP.
Import jp_mario.
Definition init:=setair _m _action _pos _peakHeight _flags f_set_mario_action_airborne.
Import jp_mario_step.
Definition order:=occurs (after _m _action _apply_gravity _apply_vertical_wind)
 (fn_body f_perform_air_step).
End JP.
Module US.
Import us_mario.
Definition init:=setair _m _action _pos _peakHeight _flags f_set_mario_action_airborne.
Import us_mario_step.
Definition order:=occurs (after _m _action _apply_gravity _apply_vertical_wind)
 (fn_body f_perform_air_step).
End US.

Definition code := JP.init=true /\ US.init=true /\ JP.order=true /\ US.order=true /\
 Z.testbit 50333838 25=true /\ Z.testbit 16779404 25=false /\
 Z.land 50333838 (2^12 + 2^17)=0.
Lemma source_ok : code.
Proof. unfold code. repeat split;vm_compute;reflexivity. Qed.

(** Encode vertical speed in eighths. A terminal-speed landing rebounds
    to 37.5. Releasing A at that point can change it to 9.375. *)
Definition f n:=Float32.div (single_int n) (single_int 8).
Definition eqv (x y:float32):=Int.eq (Float32.to_bits x) (Float32.to_bits y).
Definition valid x:=-600<=x<=300.
Definition fall x n:=Z.max (-600) (x-32*n).
Definition lift j:=Z.min 300 (16*j).
Definition cut j r:=Z.min 75 (4*j)-8*r.
Definition rising v:=Float32.cmp Cgt v (single_int 20).
Definition quarter v:=Float32.div v (single_int 4).

Definition row x :=
 eqv (L.tick (f x)) (f (fall x 1)) &&
 Bool.eqb (rising (f x)) (160 <? x) &&
 (match P.fixed35 (quarter (f x)) with
  | Some y=> y =? x * 1073741824
  | None=>false end) &&
 (negb ((160 <? x) && (x mod 4 =? 0)) ||
   eqv (quarter (f x)) (f (x/4))).
Lemma rows : forallb (fun i=>row (Z.of_nat i-600)) (seq 0 901)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma arithmetic x : valid x ->
 L.tick (f x)=f (fall x 1) /\
 (rising (f x)=true <-> 160<x) /\
 P.fixed35 (quarter (f x))=Some (x*1073741824) /\
 (160<x -> x mod 4=0 -> quarter (f x)=f (x/4)).
Proof.
 unfold valid. intro A. pose proof rows as C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat (x+600)) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in C by lia. replace (x+600-600) with x in C by lia.
 unfold row in C. rewrite !andb_true_iff in C.
 destruct C as [[[E T] Q] H]. split;[apply L.same;exact E|].
 apply Bool.eqb_prop in T. rewrite T,Z.ltb_lt. split;[tauto|]. split.
 - destruct (P.fixed35 (quarter (f x))) as [z|];[apply Z.eqb_eq in Q; now rewrite Q|discriminate].
 - intros V M. apply Z.ltb_lt in V. rewrite V,M in H. apply L.same. exact H.
Qed.
Lemma advance n x : valid x -> L.drop n (f x)=f (fall x (Z.of_nat n)).
Proof.
 intro A. induction n as [|n IH].
 - replace (fall x (Z.of_nat 0)) with x by (unfold fall,valid in *;lia). reflexivity.
 - cbn [L.drop]. rewrite IH,(proj1 (arithmetic (fall x (Z.of_nat n)) ltac:(unfold fall,valid in *;lia))).
   rewrite Nat2Z.inj_succ. f_equal. unfold valid,fall in *. lia.
Qed.

Lemma jump j : (1<=j)%nat -> L.rebound j (single_int 0)=f (lift (Z.of_nat j)).
Proof.
 intro J. unfold L.rebound.
 assert (O:single_int 0=f 0) by (apply L.same;vm_compute;reflexivity).
 rewrite O,advance by (unfold valid;lia).
 assert (C:forallb (fun i=>let k:=Z.of_nat i in
      eqv (Float32.div (Float32.neg (f (fall 0 k))) (single_int 2))
          (f (lift k))) (seq 1 19)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in C.
 destruct (le_dec j 19) as [B|B].
 - apply L.same. apply (C j). apply in_seq;lia.
 - replace (fall 0 (Z.of_nat j)) with (-600) by (unfold fall;lia).
   replace (lift (Z.of_nat j)) with 300 by (unfold lift;lia).
   apply L.same;vm_compute;reflexivity.
Qed.

(** j counts completed airborne slide updates through the first rebound.
    k counts later completed updates before testing the timer. Grant the
    special gravity branch on any eligible update if release is permitted. *)
Inductive post (release:bool) (j:nat) : nat -> float32 -> Prop :=
| first : post release j 0 (L.rebound j (single_int 0))
| more k v : post release j k v -> post release j (S k) (L.tick v)
| shorten k v : post release j k v -> release=true -> rising v=true ->
     post release j (S k) (quarter v).

Definition ordinary j k:=fall (lift j) k.
Definition reduced j k r:=fall (cut j r) (k-r-1).
Definition eligible j k r:=0<=r<k /\ 160<lift j-32*r.
Definition options b j k v:=
 v=f (ordinary j k) \/
 (b=true /\ exists r, eligible j k r /\ v=f (reduced j k r)).

Lemma bounds j k r : 1<=j -> 0<=k -> eligible j k r ->
 0<=r<=4 /\ valid (reduced j k r) /\ reduced j k r<=75.
Proof. unfold eligible,valid,reduced,fall,cut,lift. lia. Qed.

Lemma double j k : 1<=j -> 0<=k -> valid (ordinary j k).
Proof. unfold ordinary,valid,fall,lift. lia. Qed.

Lemma classify b j k v : (1<=j)%nat -> post b j k v ->
 options b (Z.of_nat j) (Z.of_nat k) v.
Proof.
 intros J H. induction H as [|k v _ IH|k v _ IH A B].
 - left. rewrite jump by lia. f_equal. unfold ordinary,fall,lift. lia.
 - rewrite Nat2Z.inj_succ.
   destruct IH as [->|[R [r [T ->]]]].
   + left. rewrite (proj1 (arithmetic _ (double (Z.of_nat j) (Z.of_nat k) ltac:(lia) ltac:(lia)))).
     f_equal. unfold ordinary,fall. lia.
   + right. split;[assumption|]. exists r. split;[unfold eligible in *;lia|].
     destruct (bounds (Z.of_nat j) (Z.of_nat k) r ltac:(lia) ltac:(lia) T) as [_ [V _]].
     rewrite (proj1 (arithmetic _ V)). f_equal. unfold reduced,fall. lia.
 - rewrite Nat2Z.inj_succ.
   destruct IH as [E|[_ [r [T E]]]]; subst v.
   + destruct (arithmetic _ (double (Z.of_nat j) (Z.of_nat k) ltac:(lia) ltac:(lia))) as [_ [H [_ Q]]].
     apply H in B. right. split;[assumption|]. exists (Z.of_nat k). split.
     * unfold eligible,ordinary,fall in *. lia.
     * assert (U:ordinary (Z.of_nat j) (Z.of_nat k)=4*cut (Z.of_nat j) (Z.of_nat k))
         by (unfold ordinary,fall,lift,cut in *;lia).
     assert (M:ordinary (Z.of_nat j) (Z.of_nat k) mod 4=0).
     { rewrite U,Z.mul_comm. apply Z.mod_mul;lia. }
     rewrite (Q B M). f_equal. rewrite U,Z.mul_comm,Z.div_mul by lia.
     unfold reduced,fall. lia.
   + destruct (bounds (Z.of_nat j) (Z.of_nat k) r ltac:(lia) ltac:(lia) T) as [_ [V M]].
     apply (proj1 (proj1 (proj2 (arithmetic _ V)))) in B. lia.
Qed.

(** Time saturation is arithmetic only. No claim that a given bounce
    floor exists. At j>=30 the lift and the clock permission are constant.
    At k>=29 even the strongest lift has reached terminal speed again. *)
Definition per_age (b:bool) j k : list Z :=
 if 30<=?j+k then ordinary j k ::
  (if b then
   flat_map (fun i=>let r:=Z.of_nat i in
    if (r<?k) && (160<?lift j-32*r) then [reduced j k r] else []) (seq 0 5)
   else [])
 else [].
Definition catalogue b :=
 nodup Z.eq_dec ((-600)::flat_map (fun i=>
  flat_map (fun t=>per_age b (Z.of_nat i) (Z.of_nat t)) (seq 0 30)) (seq 1 30)).
Lemma counts : length (catalogue false)=61%nat /\ length (catalogue true)=198%nat.
Proof. split;vm_compute;reflexivity. Qed.

Lemma table b j k v : 1<=j -> 0<=k -> 30<=j+k -> options b j k v ->
 exists x, In x (catalogue b) /\ valid x /\ v=f x.
Proof.
 intros J K N U.
 assert (A: 1<=Z.min j 30<=30) by lia.
 assert (Y:lift j=lift (Z.min j 30)) by (unfold lift;lia).
 assert (T:forall x, valid x -> v=f x ->
    (x= -600 \/ (k<30 /\ In x (per_age b (Z.min j 30) k))) ->
    exists r, In r (catalogue b) /\ valid r /\ v=f r).
 { intros x X E B. exists x. split;[|tauto]. unfold catalogue. rewrite nodup_In.
   destruct B as [->|[L H]];[left;reflexivity|right].
   apply in_flat_map. exists (Z.to_nat (Z.min j 30)). split;[apply in_seq;lia|].
   apply in_flat_map. exists (Z.to_nat k). split;[apply in_seq;lia|].
   rewrite !Z2Nat.id by lia. exact H. }
 assert (G:(30<=?Z.min j 30+k)=true) by (apply Z.leb_le;lia).
 destruct U as [E|[-> [r [R E]]]].
 - apply (T _ (double j k J K) E). destruct (Z_lt_ge_dec k 30) as [B|B].
   + right. split;[lia|]. unfold per_age. rewrite G. left. unfold ordinary. now rewrite Y.
   + left. unfold ordinary,fall,lift. lia.
 - destruct (bounds _ _ _ J K R) as [V [W _]].
   apply (T _ W E). destruct (Z_lt_ge_dec k 30) as [B|B].
   + right. split;[lia|]. unfold per_age. rewrite G. right.
     apply in_flat_map. exists (Z.to_nat r). split;[apply in_seq;lia|].
     rewrite Z2Nat.id by lia. rewrite <-Y.
     destruct R as [[_ F] H]. apply Z.ltb_lt in F,H. rewrite F,H.
     left. unfold reduced,cut,fall. lia.
   + left. unfold reduced,fall,cut. lia.
Qed.

(** The transition is tested before steering. The guard sees the timer
    increment for the prospective movement, but neither gravity nor an
    extra airborne slide movement has yet been applied. *)
Definition history b n used v :=
 (used=0 /\ v=L.drop n (single_int 0)) \/
 (used=1 /\ exists j k, (1<=j /\ j+k=n)%nat /\ post b j k v).

Definition transition b n t used v y h :=
 BounceClock.segment (Z.of_nat n) t used /\
 30 < (t+1) mod 65536 /\
 Float32.cmp Cgt (Float32.sub y h) (single_int 500)=true /\
 history b n used v.

Lemma switch b n t used v y h : transition b n t used v y h ->
 (30<=n)%nat /\ (used=0 -> v=single_int (-75)) /\
 exists x, In x (catalogue b) /\ valid x /\ v=f x.
Proof.
 intros [C [R [_ H]]]. destruct (BounceClock.count _ _ _ C) as [_ [E _]].
 assert (N:(30<=n)%nat).
 { destruct (le_dec 30 n) as [N|N];[exact N|].
   rewrite Z.mod_small in E by lia. rewrite Z.mod_small in R by lia. lia. }
 split;[exact N|]. destruct H as [[U ->]|[U [j [k [[A B] V]]]]].
 - assert (O:single_int 0=f 0) by (apply L.same;vm_compute;reflexivity).
   rewrite O,advance by (unfold valid;lia).
   replace (fall 0 (Z.of_nat n)) with (-600) by (unfold fall;lia).
   split;[intros;apply L.same;vm_compute;reflexivity|].
   exists (-600). split;[unfold catalogue;rewrite nodup_In;left;reflexivity|].
   split;[unfold valid;lia|reflexivity].
 - split;[lia|]. apply (table b (Z.of_nat j) (Z.of_nat k) v);try lia.
   exact (classify _ _ _ _ A V).
Qed.

Lemma terminal v x n : valid x -> v=f x -> (29<=n)%nat ->
 L.drop n v=single_int (-75).
Proof.
 intros X -> N. rewrite advance by exact X.
 replace (fall x (Z.of_nat n)) with (-600) by (unfold fall,valid in *;lia).
 apply L.same;vm_compute;reflexivity.
Qed.

(** Rounding allowance for every accepted quarter. The end of this
    trace is the proposed foot height before the game snaps to a floor.
    Distances in 'rise' are in units of 1/32. *)
Fixpoint rise x (q:nat) := match q with
 | O=>0 | S k=>rise x k + fall x (Z.of_nat (k/4)) end.
Local Open Scope R_scope.
Inductive trace (v y:float32) : nat -> float32 -> Prop :=
 | start : trace v y O y
 | moved k a : trace v y k a -> finite32 a -> -8170<=real32 a<=8170 ->
    trace v y (S k) (Flight1191.air a (L.drop (k/4) v)).
Lemma invert v y q a x : valid x -> v=f x -> trace v y q a ->
 -IZR (Z.of_nat q)/2048 <= real32 y-(real32 a-IZR (rise x q)/32)
                          <= IZR (Z.of_nat q)/2048.
Proof.
 intros X -> T. induction T as [|k p _ H F W].
 - change (IZR (rise x 0)) with 0. change (IZR (Z.of_nat 0)) with 0. lra.
 - rewrite advance by exact X.
   pose (u:=fall x (Z.of_nat (k/4))).
   assert (B:valid u) by (unfold valid,u,fall in *;lia).
   destruct (P.fixed_value _ _ (proj1 (proj2 (proj2 (arithmetic _ B))))) as [Q S].
   rewrite mult_IZR in S. unfold P.den,quarter in S.
   destruct B as [M N]. apply IZR_le in M,N.
   destruct (T11Ground.plus13 _ _ F Q ltac:(unfold quarter;lra)) as [_ [_ D0]].
   unfold Flight1191.air. cbn [rise]. rewrite plus_IZR,Nat2Z.inj_succ,succ_IZR.
   fold u. unfold quarter in D0. lra.
Qed.

Definition window := forall b n t used v y h, transition b n t used v y h ->
 (30<=n)%nat /\ (used=0%Z -> v=single_int (-75)) /\
 exists x, In x (catalogue b) /\ valid x /\ v=f x /\
 (forall i, (29<=i)%nat -> L.drop i v=single_int (-75)) /\
 (forall q a, trace v y q a ->
 -IZR (Z.of_nat q)/2048 <= real32 y-(real32 a-IZR (rise x q)/32)
                          <= IZR (Z.of_nat q)/2048).
Lemma window_ok : window.
Proof.
 intros b n t used v y h H.
 destruct (switch _ _ _ _ _ _ _ H) as [N [U [x [I [B E]]]]].
 split;[assumption|]. split;[assumption|]. exists x.
 split;[assumption|]. split;[assumption|]. split;[assumption|].
 split;[intros i K;exact (terminal _ _ _ B E K)|].
 intros q a T. exact (invert _ _ _ _ _ B E T).
Qed.

Definition boundary := code /\ BounceClock.boundary /\ LiftEntry.source /\
 L.source=true /\ FreeRail.boundary /\
 length (catalogue false)=61%nat /\ length (catalogue true)=198%nat /\ window.
Theorem checked : boundary.
Proof.
 exact (conj source_ok (conj bounce_clock_checked (conj LiftEntry.source_ok
   (conj L.source_ok (conj free_rail_checked
     (conj (proj1 counts) (conj (proj2 counts) window_ok))))))).
Qed.
End MidairClock.
Theorem midair_clock_checked : MidairClock.boundary.
Proof. exact MidairClock.checked. Qed.
