(** Simultaneous lower contacts at three bends. The first wall
    projects on X,Y, the second on Y,Z. Reflect axes so positive
    coordinates in the local frame point back out onto the road. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
  SlideCorner Brake868 SkipPinData.
Import PSSMesh ListNotations.
Module HoldPairs.
Import SkipPinData.
Local Open Scope Z_scope.

Definition call (fn:function) resolve next :=
 occurs (SlideCorner.upper resolve next 1106247680 (single_int 24)) (fn_body fn).
Definition source := SlideCorner.source &&
 call jp_mario_step.f_perform_ground_quarter_step
      jp_mario_step._resolve_and_return_wall_collisions jp_mario_step._nextPos &&
 call us_mario_step.f_perform_ground_quarter_step
      us_mario_step._resolve_and_return_wall_collisions us_mario_step._nextPos.
Lemma source_ok : source=true.
Proof. unfold source. rewrite SlideCorner.syntax. vm_compute. reflexivity. Qed.

Record bend := Bend { w1:Z; w2:Z; cx:Z; cz:Z; sx:Z; sz:Z }.
Definition bends :=
 [Bend 1155 1195 (-1940) (-4136) 1 1;
  Bend 828 829 (-5233) 1164 (-1) 1;
  Bend 840 852 (-5097) (-4685) (-1) (-1)].
Definition floors := [1458;1466;1467;826;830;851;855].
Definition unit t :=
 let '(a,b,c):=normal t in
 let sq := fun u => Float32.mul (single_int u) (single_int u) in
 let mag:=Float32.sqrt (Float32.add (Float32.add (sq a) (sq b)) (sq c)) in
 let scale:=Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single mag)) in
 (Float32.mul (single_int a) scale,Float32.mul (single_int c) scale).
Definition on_axis p t (b:bool) :=
 let v:= if b then (fun q=>sx p*(B.px q-cx p)) else (fun q=>sz p*(B.z q-cz p)) in
 let '(x,y,z):=t in
 (B.y (normal t) =? 0) && (B.high v t <=? 0) &&
 existsb (fun q=> (B.px q =? cx p) && (B.z q =? cz p)) [x;y;z].
Definition coeffs d p a b c e :=
 exists u v, face d (w1 p)=Some u /\ face d (w2 p)=Some v /\
 unit u=(a,b) /\ unit v=(c,e).
Definition S0 := 17179869184.
Definition product x z a b := x*a+z*b.
Definition good q := (1881*S0*S0<=?1000*q) && (1000*q<=?1955*S0*S0).
Definition check p a b c e :=
 match fixed a,fixed b,fixed c,fixed e with
 | Some i,Some j,Some k,Some l =>
   (0<?sx p*i) && (0<?sz p*j) && (0<?sx p*k) && (0<?sz p*l) &&
   (1000*Z.abs i <? 707*S0) && (707*S0 <? 1000*Z.abs k) &&
   good (product (i+k) (j+l) i j) && good (product (i+k) (j+l) k l) &&
   (10*product (i+k) (j+l) (i+k) (j+l) <=? 39*S0*S0)
 | _,_,_,_ => false end.
Definition row d p :=
 match face d (w1 p),face d (w2 p) with
 | Some t,Some r =>
   let '(a,b):=unit t in let '(c,e):=unit r in
   on_axis p t true && on_axis p r false && check p a b c e
 | _,_ => false end.
Definition high k := if 1400 <=? k then 977 else 986.
Definition grade d k := match face d k with
 | Some t => match fixed (normal_y (normal t)) with
   | Some i => (94*S0<=?100*i)&&(1000*i<=?high k*S0)
   | _ => false end
 | _ => false end.
Definition inventory d := forallb (row d) bends && forallb (grade d) floors.
Lemma jp : inventory E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : inventory E.us=true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition horizontal d := forall k t, In k floors -> face d k=Some t ->
 94/100<=real32 (normal_y (normal t))<=IZR (high k)/1000.
Lemma levels d : inventory d=true -> horizontal d.
Proof.
 intros H k t K0 E0. unfold inventory in H. apply andb_true_iff in H as [_ G].
 rewrite forallb_forall in G. specialize (G k K0).
 unfold grade in G. rewrite E0 in G.
 destruct (fixed (normal_y (normal t))) as [i|] eqn:M; try discriminate.
 apply andb_true_iff in G as [A B0]. apply Z.leb_le in A,B0. apply IZR_le in A,B0.
 unfold S0 in *. rewrite !mult_IZR in A,B0. rewrite (exact_fixed _ _ M). lra.
Qed.
Definition dot a b c e := a*c+b*e.
Definition between u := 1881/1000<=u<=1955/1000.
Lemma good_value i j k l :
 good (product i j k l)=true ->
 between (dot (IZR i/17179869184) (IZR j/17179869184)
              (IZR k/17179869184) (IZR l/17179869184)).
Proof.
 unfold good,product,S0,between,dot. rewrite andb_true_iff,!Z.leb_le.
 intros [U V]. apply IZR_le in U,V. rewrite !mult_IZR,!plus_IZR,!mult_IZR in U,V. lra.
Qed.
Definition vectors d := forall p a b c e, In p bends -> coeffs d p a b c e ->
 let x := real32 a + real32 c in let z := real32 b + real32 e in
 0<IZR (sx p)*real32 a /\ 0<IZR (sz p)*real32 b /\
 0<IZR (sx p)*real32 c /\ 0<IZR (sz p)*real32 e /\
 between (dot x z (real32 a) (real32 b)) /\
 between (dot x z (real32 c) (real32 e)) /\ x*x+z*z<=39/10.
Lemma bound d : inventory d=true -> vectors d.
Proof.
 intros H p a b c e I (t&r&T&R&A&B0). cbn zeta.
 unfold inventory in H. apply andb_true_iff in H as [H _].
 rewrite forallb_forall in H. specialize (H p I). unfold row in H.
 rewrite T,R,A,B0 in H. apply andb_true_iff in H as [_ H]. unfold check in H.
 destruct (fixed a) as [i|] eqn:G; try discriminate.
 destruct (fixed b) as [j|] eqn:J; try discriminate.
 destruct (fixed c) as [k|] eqn:K0; try discriminate.
 destruct (fixed e) as [l|] eqn:L; try discriminate.
 rewrite !andb_true_iff,!Z.ltb_lt,Z.leb_le in H.
 destruct H as [[[[[[[[P Q] U] V] _] _] W] X] D].
 apply good_value in W,X. apply IZR_lt in P,Q,U,V.
 unfold product,S0 in D.
 apply IZR_le in D. rewrite !mult_IZR in P,Q,U,V.
 repeat rewrite mult_IZR in D. repeat rewrite plus_IZR in D. repeat rewrite mult_IZR in D. repeat rewrite plus_IZR in D.
 rewrite !plus_IZR in W,X. unfold between,dot in *.
 rewrite (exact_fixed _ _ G),(exact_fixed _ _ J),(exact_fixed _ _ K0),(exact_fixed _ _ L).
 repeat split; nra.
Qed.
Definition boundary := source=true /\ inventory E.jp=true /\ inventory E.us=true /\
 horizontal E.jp /\ horizontal E.us /\ vectors E.jp /\ vectors E.us.
Theorem checked : boundary.
Proof.
 exact (conj source_ok (conj jp (conj us (conj (levels _ jp)
  (conj (levels _ us) (conj (bound _ jp) (bound _ us))))))).
Qed.
End HoldPairs.
Theorem hold_pairs_checked : HoldPairs.boundary.
Proof. exact HoldPairs.checked. Qed.
