(** The limiting direct ground steps reach both triangles. This checks
    the geometry at one upper query, without assuming the game visits
    the two walls or that Mario returns after their corrections. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_surface_collision jp_surface_collision.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed T11Ground.
Import ListNotations.

Module T11Pair.
Import T11Ground.
Local Open Scope Z_scope.

(** Both normals select XY projection. Match the six signed edge
    tests, including their rejection branches and operand order. *)
Definition edge_code (positive : bool) (px y w1 y1 w2 y2 : ident) (s : statement) :=
  match s with
  | Sifthenelse (Ebinop op (Ebinop Osub
      (Ebinop Omul (Ebinop Osub (Etempvar a _) (Etempvar b _) _)
                   (Ebinop Osub (Etempvar c _) (Etempvar d _) _) _)
      (Ebinop Omul (Ebinop Osub (Etempvar e _) (Etempvar f _) _)
                   (Ebinop Osub (Etempvar g _) (Etempvar h _) _) _) _)
      (Econst_single k _) _) Scontinue Sskip =>
    (match op with Ogt => positive | Olt => negb positive | _ => false end) &&
    Pos.eqb a y1 && Pos.eqb b y && Pos.eqb c w2 && Pos.eqb d w1 &&
    Pos.eqb e w1 && Pos.eqb f px && Pos.eqb g y2 && Pos.eqb h y1 &&
    FrontData.same k (single_int 0)
  | _ => false
  end.

Definition push_code (buf surf normal axis radius off : ident) (s : statement) :=
  match s with
  | Ssequence (Sset p (Efield (Ederef (Etempvar d _) _) i _))
      (Ssequence (Sset q (Efield (Efield (Ederef (Etempvar t _) _) n _) j _))
        (Sassign (Efield (Ederef (Etempvar d' _) _) k _)
          (Ebinop Oadd (Etempvar a _)
            (Ebinop Omul (Etempvar b _)
              (Ebinop Osub (Etempvar r _) (Etempvar o _) _) _) _))) =>
    Pos.eqb d buf && Pos.eqb d' buf && Pos.eqb t surf && Pos.eqb n normal &&
    Pos.eqb i axis && Pos.eqb j axis && Pos.eqb k axis &&
    Pos.eqb p a && Pos.eqb q b && Pos.eqb r radius && Pos.eqb o off
  | _ => false
  end.

Definition query_code buf surf normal x y z px w1 y1 w2 y2 w3 y3 radius off body :=
  occurs (dot_offset off x y z) body && occurs (rejects_outside off radius) body &&
  forallb (fun sign =>
    occurs (edge_code sign px y w1 y1 w2 y2) body &&
    occurs (edge_code sign px y w2 y2 w3 y3) body &&
    occurs (edge_code sign px y w3 y3 w1 y1) body) [true;false] &&
  occurs (push_code buf surf normal x radius off) body &&
  occurs (push_code buf surf normal z radius off) body.

Module USC.
Import us_surface_collision.
Definition checked_code := query_code _data _surf _normal _x _y _z _px
  _w1 _y1 _w2 _y2 _w3 _y3 _radius _offset (fn_body f_find_wall_collisions_from_list).
End USC.
Module JPC.
Import jp_surface_collision.
Definition checked_code := query_code _data _surf _normal _x _y _z _px
  _w1 _y1 _w2 _y2 _w3 _y3 _radius _offset (fn_body f_find_wall_collisions_from_list).
End JPC.

Definition ix := word 1056267247.
Definition iz := word 3210784950.
Definition inner_origin := word 3316177408.
Definition walls d :=
  match PSSMesh.face d 903, PSSMesh.face d 1034 with
  | Some ((620,-2357,-5702),(919,-3291,-5544),(919,-2267,-5544)),
    Some ((656,-2459,-5798),(656,-2357,-5798),(993,-2267,-5614)) =>
      FrontData.coefficients d 903 nx nz origin &&
      FrontData.coefficients d 1034 ix iz inner_origin
  | _, _ => false
  end.
Definition inputs :=
  USC.checked_code && JPC.checked_code &&
  walls (gvar_init us_pss_collision.v_pss_seg7_collision) &&
  walls (gvar_init jp_pss_collision.v_pss_seg7_collision).

Lemma inputs_checked : inputs = true.
Proof. vm_compute. reflexivity. Qed.

Definition edge (positive : bool) x y (a b c d : Z) :=
  let w1 := single_int a in let y1 := single_int b in
  let w2 := single_int c in let y2 := single_int d in
  let delta := Float32.sub
    (Float32.mul (Float32.sub y1 y) (Float32.sub w2 w1))
    (Float32.mul (Float32.sub w1 x) (Float32.sub y2 y1)) in
  negb (Float32.cmp (if positive then Cgt else Clt) delta (single_int 0)).
Definition band v a b :=
  negb (Float32.cmp Clt v (single_int a) || Float32.cmp Cgt v (single_int b)).
Definition inner_distance x z :=
  Float32.add (Float32.add (Float32.mul ix x) (Float32.mul iz z)) inner_origin.

(** Keep the explicit right-edge test of T11Ground. Both walls are
    vertical, so the plane tests use only X and Z. The Y windows use
    the raw vertex ranges, without the game's extra padding. *)
Definition pair p q a b h :=
  let x := coord p a in let z := coord q b in
  let y := Float32.add h (single_int 60) in
  gate p q a b &&
  band (distance x z) (-50) 50 && band (inner_distance x z) (-50) 50 &&
  band y (-3291) (-2267) && band y (-2459) (-2267) &&
  edge true x y 620 (-2357) 919 (-3291) &&
  edge true x y 919 (-3291) 919 (-2267) &&
  edge true x y 919 (-2267) 620 (-2357) &&
  edge false x y 656 (-2459) 656 (-2357) &&
  edge false x y 656 (-2357) 993 (-2267) &&
  edge false x y 993 (-2267) 656 (-2459).

Definition push p u v d1 d2 :=
  Float32.add (Float32.add p (Float32.mul u (Float32.sub (single_int 50) d1)))
              (Float32.mul v (Float32.sub (single_int 50) d2)).

Definition contact p q a b :=
  let x := coord p a in let z := coord q b in
  let d := distance x z in let e := inner_distance x z in
  FrontData.same x (single_int 919) && FrontData.same z (word 3316581482) &&
  FrontData.same d (single_int (-50)) && FrontData.same e (word 3258781696) &&
  FrontData.same (push x nx ix d e) (word 1147517182) &&
  FrontData.same (push z nz iz d e) (word 3316575246).

Local Open Scope R_scope.
Definition paired_minimum p q a b h :=
  finite_position p /\ finite_position q /\ small_speed a /\ small_speed b /\
  finite_position h /\ pair p q a b h = true /\ contact p q a b = true /\
  forall px pz vx vz py, finite_position px -> finite_position pz ->
    small_speed vx -> small_speed vz -> real32 p <= real32 px -> real32 pz <= real32 q ->
    pair px pz vx vz py = true ->
    real32 vx <= real32 a /\ magnitude a b <= magnitude vx vz.

Lemma lift p q a b h : minimum p q a b -> finite_position h ->
  pair p q a b h = true -> contact p q a b = true -> paired_minimum p q a b h.
Proof.
  intros [P [Q [A [B [_ M]]]]] H J C.
  refine (conj P (conj Q (conj A (conj B (conj H (conj J (conj C _))))))).
  intros px pz vx vz py X Zs V W U L T.
  apply (M px pz vx vz X Zs V W U L).
  unfold pair in T. cbv zeta in T.
  do 10 (apply andb_true_iff in T as [T _]). exact T.
Qed.

Definition boundary :=
  inputs = true /\
  paired_minimum (single_int 993) (single_int (-5614)) (word 3281419001)
    (word 1113245228) (single_int (-2369)) /\
  paired_minimum (word 1148768191) (word 3316612844) (word 3281718327)
    (word 1115233847) (word 3306425881).
Theorem checked : boundary.
Proof.
  split; [exact inputs_checked|]. split.
  - apply lift; [exact road_exact| |vm_compute; reflexivity|vm_compute; reflexivity].
    destruct (exact_int (-2369) ltac:(lia)) as [V F]. split; [exact F|rewrite V; lra].
  - apply lift; [exact corner_exact| |vm_compute; reflexivity|vm_compute; reflexivity].
    split; [vm_compute; reflexivity|].
    assert (Y : real32 (word 3306425881) = -9702937/4096) by reflexivity.
    rewrite Y; lra.
Qed.
End T11Pair.
