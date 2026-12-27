(** Relate the oriented integer edge tests to actual convex points.
    The casting and the caller's choice of surface remain input conditions. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Integers.
From LessThanOneAPress.Generated Require jp_surface_collision us_surface_collision.
From PSS.Proofs Require Import Source Mesh FloorWindow EarlyGround Brake868 SkipPinData.
Import PSSMesh ListNotations.
Module MeshCasts.
Import SkipPinData.
Module P := PSSWindow.
Local Open Scope Z_scope.
Definition rejects (x z ax az bx bz : ident) (s : statement) :=
  match s with
  | Sifthenelse (Ebinop Ogt
      (Ebinop Osub
        (Ebinop Omul (Ebinop Osub (Etempvar a _) (Etempvar b _) _)
                     (Ebinop Osub (Etempvar c _) (Etempvar d _) _) _)
        (Ebinop Omul (Ebinop Osub (Etempvar e _) (Etempvar f _) _)
                     (Ebinop Osub (Etempvar g _) (Etempvar h _) _) _) _)
      (Econst_int k _) _) Scontinue Sskip =>
      Pos.eqb a az && Pos.eqb b z && Pos.eqb c bx && Pos.eqb d ax &&
      Pos.eqb e ax && Pos.eqb f x && Pos.eqb g bz && Pos.eqb h az &&
      Int.eq k Int.zero
  | _ => false
  end.

Definition guards (x z a b c d e f : ident) (s : statement) :=
  occurs (rejects x z a b c d) s &&
  occurs (rejects x z c d e f) s &&
  occurs (rejects x z e f a b) s.

Module US.
Import us_surface_collision.
Definition ok := guards _x _z _x1 _z1 _x2 _z2 _x3 _z3
                        (fn_body f_find_ceil_from_list).
End US.
Module JP.
Import jp_surface_collision.
Definition ok := guards _x _z _x1 _z1 _x2 _z2 _x3 _z3
                        (fn_body f_find_ceil_from_list).
End JP.


Definition inside x z (t:triangle) :=
 let '(a,b,c):=t in
 P.det x z a b<=0 /\ P.det x z b c<=0 /\ P.det x z c a<=0.
Definition here n := -8192<=n<=8192.
Definition small p := here (B.px p) /\ here (B.z p).
Definition vertex_ok p :=
 (-8192 <=? B.px p) && (B.px p <=? 8192) &&
 (-8192 <=? B.z p) && (B.z p <=? 8192).
Definition survey d :=
 forallb (fun n => match B.decode d (Z.of_nat n) with
 | Some (a,b,c)=> vertex_ok a && vertex_ok b && vertex_ok c
 | _=>false end) (seq 0 1126).
Lemma vertex p : vertex_ok p=true -> small p.
Proof. unfold vertex_ok,small,here. rewrite !andb_true_iff,!Z.leb_le. tauto. Qed.
Lemma bounds x z a b : here x -> here z -> small a -> small b ->
 -2147483648<=P.det x z a b<=2147483647.
Proof.
 destruct a as [[u r] v], b as [[w s] h].
 unfold small,here,B.px,B.z,E.pz,P.det. cbn [fst snd]. intros X Z0 A B0.
 assert (R:forall i j, -16384<=i<=16384 -> -16384<=j<=16384 ->
   -268435456<=i*j<=268435456) by (intros;nia).
 pose proof (R (v-z) (w-u) ltac:(lia) ltac:(lia)).
 pose proof (R (u-x) (h-v) ltac:(lia) ltac:(lia)). lia.
Qed.
Definition safe d := forall i t x z, 0<=i<1126 -> B.decode d i=Some t ->
 here x -> here z -> P.fits x z t.
Lemma safe_ok d : survey d=true -> safe d.
Proof.
 intros H i [[a b] c] x z I T X Z0. unfold survey in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)). rewrite Z2Nat.id,T in H by lia.
 change (vertex_ok a && vertex_ok b && vertex_ok c=true) in H.
 rewrite !andb_true_iff in H. destruct H as [[A B0] C].
 apply vertex in A,B0,C. unfold P.fits. split; [apply bounds;assumption|]. split; apply bounds;assumption.
Qed.

Definition area t := B.y (normal t).
Lemma weights x z a b c :
 let i:=P.det x z b c in let j:=P.det x z c a in let k:=P.det x z a b in
 let d:=area (a,b,c) in i+j+k=d /\
 i*B.px a+j*B.px b+k*B.px c=d*x /\
 i*B.z a+j*B.z b+k*B.z c=d*z.
Proof.
 destruct a as [[p q] r],b as [[s t] u],c as [[v w] y].
 unfold area,P.det,B.px,B.z,B.y,E.pz,E.py,normal. cbn [fst snd].
 repeat split;ring.
Qed.
Definition accepts x z t :=
 (0<area t /\ P.passes x z t) \/ (area t<0 /\ inside x z t).
Local Open Scope R_scope.
Lemma ratio a n : ((0<n /\ 0<=a) \/ (n<0 /\ a<=0))%Z ->
 0<=IZR a/IZR n.
Proof.
 intros [[N A]|[N A]]; apply IZR_lt in N; apply IZR_le in A.
 - unfold Rdiv. apply Rmult_le_pos; [lra|left;apply Rinv_0_lt_compat;lra].
 - replace (IZR a/IZR n) with ((-IZR a)/(-IZR n)) by (field;lra).
   unfold Rdiv. apply Rmult_le_pos; [lra|left;apply Rinv_0_lt_compat;lra].
Qed.
Lemma projected x z t : accepts x z t ->
 exists y, E.projected t (IZR x) y (IZR z).
Proof.
 destruct t as [[a b] c]. unfold accepts,P.passes,inside.
 set (i:=P.det x z b c). set (j:=P.det x z c a). set (k:=P.det x z a b).
 set (d:=area (a,b,c)). intro H.
 destruct (weights x z a b c) as [S [X Z0]].
 fold i j k d in S,X,Z0.
 assert (N:IZR d<>0) by (intro Y; apply eq_IZR in Y;lia).
 apply (f_equal IZR) in S,X,Z0. rewrite !plus_IZR in S,X,Z0.
 rewrite !mult_IZR in X,Z0.
 exists (E.mix E.py (a,b,c) (IZR i/IZR d) (IZR j/IZR d) (IZR k/IZR d)).
 exists (IZR i/IZR d),(IZR j/IZR d),(IZR k/IZR d).
 split; [apply ratio;lia|]. split;[apply ratio;lia|]. split;[apply ratio;lia|].
 split.
 - apply (Rmult_eq_reg_r (IZR d)); [|exact N].
   transitivity (IZR i+IZR j+IZR k);[field;exact N|lra].
 -

   split.
   + change (IZR i/IZR d*IZR (B.px a)+IZR j/IZR d*IZR (B.px b)+IZR k/IZR d*IZR (B.px c)=IZR x).
   apply (Rmult_eq_reg_r (IZR d)); [|exact N].
     transitivity (IZR i*IZR (B.px a)+IZR j*IZR (B.px b)+IZR k*IZR (B.px c)); [field;exact N|nra].
   + split;[reflexivity|].
   change (IZR i/IZR d*IZR (B.z a)+IZR j/IZR d*IZR (B.z b)+IZR k/IZR d*IZR (B.z c)=IZR z).
   apply (Rmult_eq_reg_r (IZR d)); [|exact N].
     transitivity (IZR i*IZR (B.z a)+IZR j*IZR (B.z b)+IZR k*IZR (B.z c)); [field;exact N|nra].
Qed.
Definition boundary := P.JP.ok=true /\ P.US.ok=true /\ JP.ok=true /\ US.ok=true /\
 safe E.jp /\ safe E.us /\
 (forall x z t, accepts x z t -> exists y,E.projected t (IZR x) y (IZR z)).
Theorem checked : boundary.
Proof.
 unfold boundary. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
 split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
 split;[apply safe_ok;vm_compute;reflexivity|].
 split;[apply safe_ok;vm_compute;reflexivity|exact projected].
Qed.
End MeshCasts.
Theorem mesh_casts_checked : MeshCasts.boundary. Proof. exact MeshCasts.checked. Qed.
