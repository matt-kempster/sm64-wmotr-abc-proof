(** Ledge grabs have their own floor query. A successful height
    comparison at one of these two cells does not arrange an air
    action, a lower-only wall contact, or floor selection. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate EarlyGround
 FrontData Plane32 T11Ground Headroom.
Import ListNotations PSSMesh.
Module ClimbLedge.
Module E := EarlyGround.
Module P := Plane32.
Module W := PSSWindow.
Module J := jp_mario_step.
Module U := us_mario_step.
Local Open Scope Z_scope.

Definition offset s := match s with
 | Sassign _ (Ebinop Osub _ (Ebinop Omul _ (Econst_single k _) _) _) =>
     Headroom.number k 60
 | _ => false end.
Definition probe id s := match s with
 | Scall _ (Evar v _) (_::Ebinop Oadd _ (Econst_single k _) _::_::_::[]) =>
   Pos.eqb id v && Headroom.number k 160
 | _ => false end.
Definition test s := match s with
 | Sifthenelse (Ebinop Ole (Ebinop Osub _ _ _) (Econst_single k _) _)
     (Sreturn (Some (Econst_int v _))) Sskip =>
    Headroom.number k 100 && Int.eq v Int.zero
 | _ => false end.
Definition handler id f :=
 let body:=fn_body f in
 occurs offset body && occurs (probe id) body && occurs test body.
Definition source :=
 handler J._find_floor J.f_check_ledge_grab && handler U._find_floor U.f_check_ledge_grab.
Lemma source_ok : source=true.
Proof. vm_compute;reflexivity. Qed.

Definition surface t x z a b h :=
 match Float32.to_int x,Float32.to_int z with
 | Some i, Some j =>
    let edge := fun p q => Z.leb 0 (W.det a b p q) in
    let '(p,q,r) := t in
    (Int.signed i=?a) && (Int.signed j=?b) && edge p q && edge q r && edge r p &&
    FrontData.same (P.at_height (P.make t) a b) (word h)
 | _,_=>false end.
Definition shift v n := Float32.sub (word v) (Float32.mul n (single_int 60)).
Definition spot d wall low high x z a b c e base top :=
 match face d wall, face d low, face d high with
 | Some w,Some t,Some u =>
   let p:=P.make w in
   surface t (word x) (word z) a b base &&
   surface u (shift x (P.cx p)) (shift z (P.cz p)) c e top
 | _,_,_=>false end.
Definition east d := spot d 783 1409 981 3317137567 3307404904
 (-5872) (-2607) (-5812) (-2606) 3312870931 3312448487.
Definition west d := spot d 785 1408 1133 3319073727 3303350647
 (-6817) (-1833) (-6877) (-1834) 3313214372 3312792979.
Lemma cells : east E.jp=true /\ west E.jp=true /\ east E.us=true /\ west E.us=true.
Proof. repeat split;vm_compute;reflexivity. Qed.

(** The vertical slice is open at the road. Check the subtraction
    after rounding, also beyond the top of the admissible interval.
    The few thousandths left between the bounds need no classification. *)
Local Open Scope R_scope.
Definition gate (lo hi:float32) a b :=
 forall y, finite32 y -> real32 lo<real32 y<=real32 hi ->
 (real32 y-real32 lo<=a -> 100<real32 (Float32.sub hi y)) /\
 (b<=real32 y-real32 lo -> real32 (Float32.sub hi y)<=100).
Lemma window lo hi a b :
 finite32 hi -> 0<real32 hi-real32 lo<200 ->
 100+a+1/2048<real32 hi-real32 lo<100+b-1/2048 -> gate lo hi a b.
Proof.
 intros H D K y F B.
 pose proof (T11Ground.round13 (real32 hi-real32 y) ltac:(lra)) as R.
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE hi y H F) as C.
 assert (G:Rabs (rn (real32 hi-real32 y))<huge)
    by (apply Rabs_lt;pose proof huge_size;lra).
 fold rn in C. rewrite Rlt_bool_true in C by exact G.
 destruct C as [T _]. change (real32 (Float32.sub hi y)=rn (real32 hi-real32 y)) in T.
 split;intro;lra.
Qed.
Definition boundary := source=true /\ east E.jp=true /\ west E.jp=true /\
 east E.us=true /\ west E.us=true /\
 gate (word 3312870931) (word 3312448487) (3135/1000) (3137/1000) /\
 gate (word 3313214372) (word 3312792979) (2878/1000) (2880/1000).
Lemma checked : boundary.
Proof.
 destruct cells as [A [B [C D]]].
 refine (conj source_ok (conj A (conj B (conj C (conj D (conj _ _)))))).
 - assert (H: real32 (word 3312870931)= -16147987/4096) by reflexivity.
   assert (K: real32 (word 3312448487)= -15725543/4096) by reflexivity.
   apply window;[vm_compute;reflexivity|lra|lra].
 - assert (H: real32 (word 3313214372)= -16491428/4096) by reflexivity.
   assert (K: real32 (word 3312792979)= -16070035/4096) by reflexivity.
   apply window;[vm_compute;reflexivity|lra|lra].
Qed.
End ClimbLedge.
Theorem climb_ledge_checked : ClimbLedge.boundary.
Proof. exact ClimbLedge.checked. Qed.
