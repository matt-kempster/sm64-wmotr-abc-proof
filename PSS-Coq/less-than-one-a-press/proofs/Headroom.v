(** Air landing clearance. A floor and ceiling returned at a common
    horizontal query must pass both the integer edge tests and the
    binary32 tolerance checks. No assumption about list priority. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Ctypes Cop Integers Floats IEEE754_extra.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_step us_mario_step
 jp_surface_collision us_surface_collision.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
 Brake868 Height868 FloorWindow T11Floor Outer975 Return1191
 SkipPinData StaticGap Plane32 MeshCasts.
Import PSSMesh ListNotations.
Module Headroom.
Import SkipPinData.
Module D := StaticGap.
Module P := Plane32.
Module C := MeshCasts.
Module Q := jp_surface_collision.

Definition number k n := Int.eq (Float32.to_bits k) (Float32.to_bits (single_int n)).
Definition accepts_roof s :=
 match s with
 | Sifthenelse (Ebinop Ogt (Ebinop Osub (Etempvar a _)
     (Ebinop Osub (Etempvar h _) (Eunop Oneg (Econst_single k _) _) _) _)
       (Econst_single zero _) _) Scontinue Sskip =>
     Pos.eqb a Q._y && Pos.eqb h Q._height && number k 78 && number zero 0
 | _ => false end.
Definition cast_y s :=
 match s with
 | Sset i (Ecast (Ecast (Etempvar u _) (Ctypes.Tint Ctypes.I16 Ctypes.Signed _))
     (Ctypes.Tint Ctypes.I16 Ctypes.Signed _)) => Pos.eqb i Q._y && Pos.eqb u Q._posY
 | _ => false end.
Definition above f h s :=
 match s with
 | Scall _ (Evar g _) [_;Ebinop Oadd (Etempvar j _) (Econst_single k _) _;_;_] =>
   Pos.eqb f g && Pos.eqb j h && number k 80
 | _=>false end.
Definition reads_ceiling f h s :=
 match s with
 | Scall _ (Evar g _) [_;Etempvar j _;_] => Pos.eqb g f && Pos.eqb j h
 | _=>false end.
Definition clearance hi lo s :=
 match s with
 | Sifthenelse (Ebinop Ogt (Ebinop Osub (Etempvar u _) (Etempvar v _) _)
     (Econst_single k _) _) _ Sskip =>
    Pos.eqb hi u && Pos.eqb lo v && number k 160
 | _=>false end.
Module JP.
Import jp_mario_step.
Definition air := occurs (reads_ceiling _vec3f_find_ceil _floorHeight)
 (fn_body f_perform_air_quarter_step) &&
 occurs (clearance _ceilHeight _floorHeight) (fn_body f_perform_air_quarter_step).
Import jp_mario.
Definition offset := occurs (above _find_ceil _height) (fn_body f_vec3f_find_ceil).
End JP.
Module US.
Import us_mario_step.
Definition air := occurs (reads_ceiling _vec3f_find_ceil _floorHeight)
 (fn_body f_perform_air_quarter_step) &&
 occurs (clearance _ceilHeight _floorHeight) (fn_body f_perform_air_quarter_step).
Import us_mario.
Definition offset := occurs (above _find_ceil _height) (fn_body f_vec3f_find_ceil).
End US.

Definition code := JP.air=true /\ US.air=true /\ JP.offset=true /\ US.offset=true /\
 occurs accepts_roof (fn_body Q.f_find_ceil_from_list)=true /\
 occurs accepts_roof (fn_body us_surface_collision.f_find_ceil_from_list)=true /\
 occurs B.tolerance (fn_body Q.f_find_floor_from_list)=true /\
 occurs B.tolerance (fn_body us_surface_collision.f_find_floor_from_list)=true /\
 occurs cast_y (fn_body Q.f_find_ceil)=true /\
 occurs cast_y (fn_body us_surface_collision.f_find_ceil)=true /\
 Height868.execution Q.f_find_floor_from_list /\
 Height868.execution us_surface_collision.f_find_floor_from_list /\
 Height868.execution Q.f_find_ceil_from_list /\
 Height868.execution us_surface_collision.f_find_ceil_from_list.
Lemma code_ok : code.
Proof.
 unfold code. do 10 (split;[vm_compute;reflexivity|]).
 split;[apply Height868.execute;reflexivity|].
 split;[apply Height868.execute;reflexivity|].
 split;apply Height868.execute;reflexivity.
Qed.

Local Open Scope R_scope.
Definition height a x z := P.at_height (P.make a) x z.
Definition ask f := Float32.add f (single_int 80).
Definition accepted f g :=
 Float32.cmp Cgt (Float32.sub (single_int (T11Floor.index (ask f)))
  (Float32.sub g (Float32.neg (single_int 78)))) (single_int 0)=false.
Definition enough f g :=
 Float32.cmp Cgt (Float32.sub g f) (single_int 160)=true.
Local Transparent Float32.of_int.
Lemma large_exact z : (-16384<=z<=16384)%Z ->
 real32 (single_int z)=IZR z /\ finite32 (single_int z).
Proof.
 intros Hz. unfold single_int,real32,finite32,Float32.of_int.
 rewrite Int.signed_repr by (change (-2147483648<=z<=2147483647)%Z;lia).
 destruct (BofZ_exact 24 128 eq_refl eq_refl z) as [H [F0 _]]; [lia|auto].
Qed.
Local Transparent Float32.cmp Float32.compare.
Lemma gt a b : finite32 a -> finite32 b -> real32 b<real32 a ->
 Float32.cmp Cgt a b=true.
Proof.
 intros A B0 X. unfold Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by exact X. reflexivity.
Qed.
Lemma positive f g :
 finite32 f -> finite32 g ->
 -8193<=real32 f<=8193 -> -8193<=real32 g<=8193 ->
 accepted f g -> 9/10<real32 g-real32 f.
Proof.
 intros A B0 X Y E. destruct (exact_int 80 ltac:(lia)) as [I F1].
 destruct (exact_int 78 ltac:(lia)) as [U F2].
 destruct (exact_int 0 ltac:(lia)) as [N F3].
 destruct (P.plus15 _ _ A F1 ltac:(lra)) as [H J].
 pose proof (Outer975.trunc (ask f)) as T. fold (ask f) in J.
 assert (L:(-16384<=T11Floor.index (ask f)<=16384)%Z).
 { split;apply le_IZR;lra. }
 destruct (large_exact _ L) as [V O].
 pose proof (neg_value (single_int 78)) as D.
 destruct (Return1191.minus18 _ _ B0 (neg_finite _ F2) ltac:(lra)) as [G M].
 destruct (Return1191.minus18 _ _ O G ltac:(lra)) as [K R].
 destruct (Rlt_le_dec (9/10) (real32 g-real32 f));[assumption|].
 unfold accepted in E. rewrite (gt _ _ K F3 ltac:(lra)) in E. discriminate.
Qed.

(** A bound on a single accepted floor snap, relative to the Y that
    went into find_floor, after any ordinary movement for this quarter. *)
Definition accepts_floor y f :=
 Float32.cmp Clt (Float32.sub (single_int (T11Floor.index y))
   (Float32.add f (Float32.neg (single_int 78)))) (single_int 0)=false.
Definition rise := forall y f,
 -8192<=real32 y<=8192 -> finite32 f -> -8193<=real32 f<=8193 ->
 accepts_floor y f -> real32 f-real32 y<=7902/100.
Lemma rise_ok : rise.
Proof.
 intros y f Y F0 U E. pose proof (Outer975.trunc y) as T.
 assert (L:(-16384<=T11Floor.index y<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (large_exact _ L) as [V O]. destruct (exact_int 78 ltac:(lia)) as [A B0].
 destruct (exact_int 0 ltac:(lia)) as [N F3]. pose proof (neg_value (single_int 78)).
 destruct (P.plus15 _ _ F0 (neg_finite _ B0) ltac:(lra)) as [G M].
 destruct (Return1191.minus18 _ _ O G ltac:(lra)) as [K R].
 destruct (Rle_dec (real32 f-real32 y) (7902/100));[assumption|].
 unfold accepts_floor,Float32.cmp,Float32.compare in E.
 rewrite Bcompare_correct in E by assumption. rewrite Rcompare_Lt in E by (fold real32;lra).
 discriminate.
Qed.

Definition result d := forall i j a b x z,
 D.is_face D.upward d i a -> D.is_face D.downward d j b ->
 C.here x -> C.here z -> PSSWindow.passes x z a -> C.inside x z b ->
 accepted (height a x z) (height b x z) ->
 387<real32 (Float32.sub (height b x z) (height a x z)) /\
 enough (height a x z) (height b x z).
Lemma result_ok d : D.lower d -> P.all_faces d -> result d.
Proof.
 intros S T i j a b x z A B0 X Z0 L M R.
 pose proof A as [I [J U]]. pose proof B0 as [K [N V]].
 unfold D.upward in U. unfold D.downward in V.
 rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in U,V.
 destruct (C.projected x z a (or_introl (conj (proj1 U) L))) as [y Y].
 destruct (C.projected x z b (or_intror (conj (proj1 V) M))) as [h H].
 destruct (T _ _ I J (proj2 U)) as [GA PA]. destruct (T _ _ K N (proj2 V)) as [GB PB].
 destruct (P.fit _ _ GA _ _ _ Y) as [Y0 _]. destruct (P.fit _ _ GB _ _ _ H) as [H0 _].
 destruct (PA _ _ _ X Z0 Y) as [F0 W]. destruct (PB _ _ _ X Z0 H) as [F1 Q0].
 fold (height a x z) in F0,W. fold (height b x z) in F1,Q0.
 pose proof (positive _ _ F0 F1 ltac:(lra) ltac:(lra) R) as G.
 pose proof (S _ _ _ _ _ _ _ _ A B0 Y H ltac:(lra)) as D0. unfold D.minimum in D0.
 destruct (Return1191.minus18 _ _ F1 F0 ltac:(lra)) as [D1 D2].
 destruct (exact_int 160 ltac:(lia)) as [D3 D4].
 split; [lra|exact (gt _ _ D1 D4 ltac:(lra))].
Qed.
Definition boundary := code /\ C.boundary /\ D.boundary /\ P.boundary /\
 rise /\ result E.jp /\ result E.us.
Theorem checked : boundary.
Proof.
 destruct D.checked as [_ [_ [J [U _]]]]. destruct P.checked as [A B0].
 exact (conj code_ok (conj C.checked (conj D.checked (conj P.checked
  (conj rise_ok (conj (result_ok _ J A) (result_ok _ U B0))))))).
Qed.
End Headroom.
Theorem headroom_checked : Headroom.boundary. Proof. exact Headroom.checked. Qed.
