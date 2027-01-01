(** The reported seven-air-update approach to a particular 1509 tile.
    Its real triangle is read from the two collision initializers. The
    timing test allows any horizontal movement and any upward snap.
    Vertical speeds are the ordinary one-rebound schedule, conditional
    on no wind, cancellation, extra lift, stale floor or other action. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Source Mesh RailGate EarlyGround Plane32
  T11Ground Flight1191.
Import ListNotations PSSMesh.
Module RailSeven.
Module P := Plane32.
Local Open Scope Z_scope.

Definition road : triangle :=
 ((1704,-2257,-5438),(1142,-2369,-5755),(1375,-2280,-5309)).
Definition height x z := P.at_height (P.make road) x z.
Definition below x z :=
 match P.fixed35 (height x z) with
 | Some n => 100*n <? -229510*P.scale
 | _ => false end.
Definition columns := forallb (fun i =>
 forallb (fun j => below (1488+Z.of_nat i) (-5552+Z.of_nat j)) (seq 0 16))
 (seq 0 16).
Lemma tile : columns=true.
Proof. vm_compute. reflexivity. Qed.

(** b is the number of the first contact update, counted from one.
    Its gravity has already been applied when -v/2 is written. *)
Definition inbound (i:nat) := -4*Z.of_nat i.
Definition onward (b i:nat) := 2*Z.of_nat b-4*Z.of_nat i.
Definition complete (v:Z) := repeat v 4.
Definition speeds (b q r:nat) :=
 flat_map (fun i => complete (inbound i)) (seq 0 (b-1)) ++
 repeat (inbound (b-1)) q ++
 flat_map (fun i => complete (onward b i)) (seq 0 (6-b)) ++
 repeat (onward b (6-b)) r.
Definition total (vs:list Z) := fold_right Z.add 0 vs.
Lemma worst b q r :
 (1<=b<=6)%nat -> (1<=q<=4)%nat -> (1<=r<=4)%nat ->
 -228<=total (speeds b q r) /\ Z.of_nat (length (speeds b q r))<=28.
Proof.
 assert (H:forallb (fun i => forallb (fun j => forallb (fun k =>
   let s:=speeds i j k in (-228<=?total s) && (Z.of_nat (length s)<=?28))
   (seq 1 4)) (seq 1 4)) (seq 1 6)=true) by (vm_compute;reflexivity).
 intros B Q R0. rewrite forallb_forall in H. specialize (H b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H. specialize (H q ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H. specialize (H r ltac:(apply in_seq;lia)).
 now rewrite andb_true_iff,!Z.leb_le in H.
Qed.

Local Open Scope R_scope.
Lemma upper x z :
 (1488<=x<=1503)%Z -> (-5552<=z<= -5537)%Z ->
 real32 (height x z)< -229510/100.
Proof.
 intros X Z0. pose proof tile as T. unfold columns in T.
 rewrite forallb_forall in T. specialize (T (Z.to_nat (x-1488)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in T. specialize (T (Z.to_nat (z+5552)) ltac:(apply in_seq;lia)).
 replace (1488+Z.of_nat (Z.to_nat (x-1488)))%Z with x in T by lia.
 replace (-5552+Z.of_nat (Z.to_nat (z+5552)))%Z with z in T by lia.
 unfold below in T. destruct (P.fixed35 (height x z)) as [n|] eqn:E;try discriminate.
 apply Z.ltb_lt in T. unfold P.scale in T. apply IZR_lt in T.
 rewrite !mult_IZR in T. rewrite (proj2 (P.fixed_value _ _ E)).
 unfold P.den. lra.
Qed.

(** A lower bound on a real binary32 position update. The right side
    permits additional height on any quarter, including both landings. *)
Inductive path : list Z -> float32 -> float32 -> Prop :=
| end_here : forall y, path [] y y
| step : forall v vs y u z,
    (-24<=v<=12)%Z -> finite32 y -> -4000<=real32 y<=4000 ->
    real32 (Flight1191.air y (single_int v)) <= real32 u ->
    path vs u z -> path (v::vs) y z.

Lemma sum vs y z : path vs y z ->
 real32 y + IZR (total vs)/4 - IZR (Z.of_nat (length vs))/1900 <= real32 z.
Proof.
 intro S. induction S as [y|v vs y u z V F B H _ IH].
 - change (real32 y+0/4-0/1900<=real32 y). lra.
 - destruct (exact_int v ltac:(lia)) as [I K].
   destruct (quarter _ K) as [U [Q _]].
   destruct V as [A C]. apply IZR_le in A,C.
   pose proof (T11Ground.round8 (real32 (single_int v)/4)
     ltac:(rewrite I; lra)) as D.
   rewrite I in D,Q.
   destruct (T11Ground.plus13 y _ F U ltac:(lra)) as [_ [_ L]].
   unfold Flight1191.air in H.
   change (real32 y+IZR (v+total vs)/4-IZR (Z.of_nat (S (length vs)))/1900<=real32 z).
   rewrite Nat2Z.inj_succ,plus_IZR,succ_IZR. lra.
Qed.
Definition excludes (t:triangle) := forall x z b q r y u,
 (1488<=x<=1503)%Z -> (-5552<=z<= -5537)%Z ->
 (1<=b<=6)%nat -> (1<=q<=4)%nat -> (1<=r<=4)%nat ->
 -223808/100<=real32 y -> path (speeds b q r) y u ->
 real32 (P.at_height (P.make t) x z)<real32 u.
Lemma miss : excludes road.
Proof.
 intros x z b q r y u X Z0 B Q R0 Y T.
 pose proof (upper _ _ X Z0) as A. unfold height in A.
 destruct (worst _ _ _ B Q R0) as [D L]. apply IZR_le in D,L.
 pose proof (sum _ _ _ T). lra.
Qed.
Definition check d := exists t, face d 1509=Some t /\ excludes t.
Definition boundary := check EarlyGround.jp /\ check EarlyGround.us.
End RailSeven.
Theorem rail_seven_checked : RailSeven.boundary.
Proof.
 split;exists RailSeven.road;split;try exact RailSeven.miss;vm_compute;reflexivity.
Qed.
