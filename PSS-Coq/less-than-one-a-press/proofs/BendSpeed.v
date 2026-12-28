(** How fast can two successive quarter-steps keep both lower contacts?
    Positions and directions are in HoldPairs' reflected corner axes.
    Model the same proposed point for both pushes. Allow 0.05 per offset
    and 0.02 per axis in the net change to the next proposed point. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate GroundSource T11Facing
  RorySteering SkipPinData HoldPairs HoldCadence.
Import ListNotations PSSMesh.
Module BendSpeed.
Import SkipPinData.
Module H := HoldPairs.
Local Open Scope Z_scope.
Inductive site := Lower | Upper | Tunnel.
Definition pair s := match s with
 | Lower => H.Bend 1155 1195 (-1940) (-4136) 1 1
 | Upper => H.Bend 828 829 (-5233) 1164 (-1) 1
 | Tunnel => H.Bend 840 852 (-5097) (-4685) (-1) (-1) end.
Definition road s := match s with
 | Lower => [1458;1466;1467] | Upper => [826;830] | Tunnel => [851;855] end.
Definition grade s k := match s with
 | Lower => if k =? 1466 then 9765 else 9459
 | Upper => 9743 | Tunnel => 9782 end.
Definition check_grade d s k := match face d k with
 | Some t => match fixed (normal_y (normal t)) with
   | Some i => grade s k * H.S0 <=? 10000*i
   | _ => false end
 | _ => false end.
Definition raw s := match s with
 | Lower => (7417035264,15496305664,13855499264,10157412352)
 | Upper => (-8794052608,14758473728,-14290026496,9536405504)
 | Tunnel => (-8629800960,-14855114752,-12842273792,-11411569664) end.
Definition data d s :=
 let p:=pair s in
 match face d (H.w1 p),face d (H.w2 p) with
 | Some t,Some r =>
   let '(a,b):=H.unit t in let '(c,e):=H.unit r in
   (fixed a,fixed b,fixed c,fixed e)
 | _,_ => (None,None,None,None) end.
Definition expected s := let '(a,b,c,e):=raw s in (Some a,Some b,Some c,Some e).
Definition mesh d := forall s, data d s=expected s /\ forallb (check_grade d s) (road s)=true /\
 In (pair s) H.bends.
Lemma jp_mesh : mesh E.jp.
Proof. intros []; repeat split; first [simpl; tauto|vm_compute;reflexivity].
Qed.
Lemma us_mesh : mesh E.us.
Proof. intros []; repeat split; first [simpl; tauto|vm_compute;reflexivity].
Qed.

Definition unit_row (p:init_data*init_data) :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match fixed a,fixed c with
   | Some i,Some j => 999999*17179869184*17179869184 <=? 1000000*(i*i+j*j)
   | _,_ => false end
 | _ => false end.
Definition circle table := forallb unit_row (F.dirs table).
Lemma jp_circle : circle F.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us_circle : circle F.us=true. Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.
Lemma length_ok table y a c : circle table=true -> K.lookup table y a c ->
 999999/1000000<=real32 a*real32 a + real32 c*real32 c.
Proof.
 intros H0 L. unfold circle in H0. rewrite forallb_forall in H0.
 specialize (H0 _ (nth_error_In _ _ L)). cbn [unit_row] in H0.
 destruct (fixed a) as [i|] eqn:A; try discriminate.
 destruct (fixed c) as [j|] eqn:C; try discriminate.
 apply Z.leb_le in H0. apply IZR_le in H0. rewrite !mult_IZR, plus_IZR, !mult_IZR in H0.
 rewrite (exact_fixed _ _ A),(exact_fixed _ _ C). lra.
Qed.
Lemma slope d s k t : mesh d -> In k (road s) -> face d k = Some t ->
 IZR (grade s k)/10000<=real32 (normal_y (normal t)).
Proof.
 intros D I L. destruct (D s) as [_ [G _]]. rewrite forallb_forall in G.
 specialize (G k I). unfold check_grade in G. rewrite L in G.
 destruct (fixed (normal_y (normal t))) as [i|] eqn:C; try discriminate.
 apply Z.leb_le in G. apply IZR_le in G. unfold H.S0 in G.
 rewrite !mult_IZR in G. rewrite (exact_fixed _ _ C). lra.
Qed.

(** x,z are the reflected inward displacement components between queries,
    excluding the first pair of wall pushes. i,j and u,v are reflected
    query coordinates relative to the shared vertex. *)
Definition travel a b c e x z :=
 exists i j u v:R, i<=0 /\ j<=0 /\ u<=0 /\ v<=0 /\
 -481/20<=a*i+b*j /\ -481/20<=c*i+e*j /\
 -481/20<=a*u+b*v /\ -481/20<=c*u+e*v /\
 -1/50<=x-(i+a*(24-(a*i+b*j))+c*(24-(c*i+e*j))-u)<=1/50 /\
 -1/50<=z-(j+b*(24-(a*i+b*j))+e*(24-(c*i+e*j))-v)<=1/50.

Definition strip s x z := match s with
 | Lower => 248/10<=x<=827/10 /\ 0<=z /\
      479*x+1000*z<=100300 /\ 1364*x+1000*z<=153000
 | Upper => 308/10<=x<=865/10 /\ 0<=z /\
      596*x+1000*z<=106500 /\ 1498*x+1000*z<=164750
 | Tunnel => 2389/100<=x<=8809/100 /\ 0<=z /\
      581*x+1000*z<=108400 /\ 1125*x+1000*z<=141080 end.

Definition reflected s a b c e x z :=
 let X:=IZR (H.sx (pair s)) in let Z0:=IZR (H.sz (pair s)) in
 travel (X*real32 a) (Z0*real32 b) (X*real32 c) (Z0*real32 e) x z.
Lemma enclosure d s a b c e x z : mesh d -> H.coeffs d (pair s) a b c e ->
 reflected s a b c e x z -> strip s x z.
Proof.
 intros M (u&v&U&V&A&B0) T. pose proof (proj1 (M s)) as G.
 unfold data in G. cbn zeta in G. rewrite U,V,A,B0 in G.
 clear M U V A B0 u v.
 destruct s; cbn [expected raw] in G;
 injection G as P Q R0 S;
 unfold reflected in T; cbn [pair H.sx H.sz] in T;
 rewrite (exact_fixed _ _ P),(exact_fixed _ _ Q),(exact_fixed _ _ R0),(exact_fixed _ _ S) in T;
 destruct T as (i&j&k&l&I&J&K0&L&D&E0&F0&G&X&Y);
 cbn [strip]; repeat split; lra.
Qed.

Definition radius s := match s with
 | Lower => 933/10 | Upper => 94 | Tunnel => 977/10 end.
Lemma inside s x z : strip s x z -> x*x+z*z<=radius s*radius s.
Proof.
 destruct s; cbn [strip radius]; intros [[A B0] [C [D E0]]].
 - destruct (Rle_dec x (595/10)).
   + assert (G:z<=1003/10-479/1000*x) by lra.
     assert (T:z*z<=(1003/10-479/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-248/10) (595/10-x) ltac:(lra) ltac:(lra)). nra.
   + assert (G:z<=153-1364/1000*x) by lra.
     assert (T:z*z<=(153-1364/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-595/10) (827/10-x) ltac:(lra) ltac:(lra)). nra.
 - destruct (Rle_dec x (646/10)).
   + assert (G:z<=1065/10-596/1000*x) by lra.
     assert (T:z*z<=(1065/10-596/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-308/10) (646/10-x) ltac:(lra) ltac:(lra)). nra.
   + assert (G:z<=16475/100-1498/1000*x) by lra.
     assert (T:z*z<=(16475/100-1498/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-646/10) (865/10-x) ltac:(lra) ltac:(lra)). nra.
 - destruct (Rle_dec x (601/10)).
   + assert (G:z<=1084/10-581/1000*x) by lra.
     assert (T:z*z<=(1084/10-581/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-2389/100) (601/10-x) ltac:(lra) ltac:(lra)). nra.
   + assert (G:z<=14108/100-1125/1000*x) by lra.
     assert (T:z*z<=(14108/100-1125/1000*x)^2) by nra.
     pose proof (Rmult_le_pos (x-601/10) (8809/100-x) ltac:(lra) ltac:(lra)). nra.
Qed.

Definition cap s k := match s with
 | Lower => if Z.eqb k 1466 then 383 else 395
 | Upper => 386 | Tunnel => 3996/10 end.
Lemma speed s k v n :
 0<=v -> IZR (grade s k)/10000<=n ->
 999999/1000000*(n*v/4)^2<=radius s*radius s -> v<cap s k.
Proof.
 intros A B0 C. destruct (Rlt_dec v (cap s k)); [assumption|].
 assert (D:0<=IZR (grade s k)/10000).
 { destruct s; cbn [grade]; try destruct (k =? 1466)%Z; lra. }
 assert (E:IZR (grade s k)/10000 * cap s k <= n*v) by nra.
 destruct s; cbn [cap grade radius] in *; try destruct (k =? 1466)%Z; nra.
Qed.

Definition limit d table := forall s k t a b c e y si co v,
 H.coeffs d (pair s) a b c e -> In k (road s) -> face d k=Some t ->
 K.lookup table y si co -> 0<=v ->
 let dist:=real32 (normal_y (normal t))*v/4 in
 reflected s a b c e (-IZR (H.sx (pair s))*real32 si*dist)
                     (-IZR (H.sz (pair s))*real32 co*dist) ->
 v < cap s k.
Lemma limit_ok d table : mesh d -> circle table=true -> limit d table.
Proof.
 intros M C s k t a b c e y si co v H0 K0 T L V dist R.
 pose proof (inside _ _ _ (enclosure _ _ _ _ _ _ _ _ M H0 R)) as D.
 apply (speed _ _ _ _ V (slope _ _ _ _ M K0 T)). fold dist.
 pose proof (length_ok _ _ _ _ C L) as Q.
 pose proof (Rmult_le_compat_r (dist^2) _ _ (pow2_ge_0 dist) Q) as J.
 eapply Rle_trans; [exact J|].
 eapply Rle_trans; [|exact D]. destruct s; cbn [pair H.sx H.sz]; apply Req_le; ring.
Qed.
Definition boundary := H.boundary /\ limit E.jp F.jp /\ limit E.us F.us.
Theorem checked : boundary.
Proof.
 exact (conj H.checked (conj (limit_ok _ _ jp_mesh jp_circle)
                             (limit_ok _ _ us_mesh us_circle))).
Qed.
End BendSpeed.
Theorem bend_speed_checked : BendSpeed.boundary.
Proof. exact BendSpeed.checked. Qed.
