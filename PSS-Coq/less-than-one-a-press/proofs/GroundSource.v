(** Ground velocity and floor-normal expressions in the two Clight builds. *)
From Coq Require Import List Bool ZArith.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step
  us_surface_load jp_surface_load.
From PSS.Proofs Require Import Source Mesh.
Import ListNotations.
Local Open Scope Z_scope.

Definition ground_store_at (test : int -> bool)
    (pos vel intended floor normal y : ident) (s : statement) :=
  match s with
  | Ssequence (Sset a p)
    (Ssequence (Sset b (Efield _ f _))
    (Ssequence (Sset c (Efield (Efield (Ederef (Etempvar b' _) _) n _) yy _))
    (Ssequence (Sset d v)
      (Sassign (Ederef (Ebinop Oadd (Evar out _) (Econst_int i _) _) _)
        (Ebinop Oadd (Etempvar a' _)
          (Ebinop Omul (Etempvar c' _)
            (Ebinop Odiv (Etempvar d' _) (Econst_single k _) _) _) _))))) =>
    reads_axis test pos p && reads_axis test vel v && Pos.eqb intended out && test i &&
    Pos.eqb floor f && Pos.eqb n normal && Pos.eqb y yy &&
    Pos.eqb a a' && Pos.eqb b b' && Pos.eqb c c' && Pos.eqb d d' &&
    Int.eq (Float32.to_bits k) (Float32.to_bits (single_int 4))
  | _ => false
  end.

Definition ground_store := ground_store_at idx2.

Definition square_of (i : ident) (e : expr) :=
  match e with
  | Ebinop Omul (Etempvar a _) (Etempvar b _) _ => Pos.eqb a i && Pos.eqb b i
  | _ => false
  end.

Definition magnitude (root x y z mag : ident) (s : statement) :=
  match s with
  | Ssequence (Scall (Some a) (Evar f _)
      [Ebinop Oadd (Ebinop Oadd xx yy _) zz _]) (Sset m (Etempvar b _)) =>
    Pos.eqb a b && Pos.eqb f root && Pos.eqb m mag &&
    square_of x xx && square_of y yy && square_of z zz
  | _ => false
  end.

Definition reciprocal (mag : ident) (s : statement) :=
  match s with
  | Sset dst (Ecast (Ebinop Odiv (Econst_float k _) (Etempvar m _) _) _) =>
      Pos.eqb dst mag && Pos.eqb m mag &&
      Int64.eq (Float.to_bits k) (Int64.repr 4607182418800017408)
  | _ => false
  end.

Definition normalize_y (y mag : ident) (s : statement) :=
  match s with
  | Sset dst (Ebinop Omul (Etempvar u _) (Etempvar v _) _) =>
    Pos.eqb dst y && Pos.eqb u y && Pos.eqb v mag
  | _ => false
  end.

Module GroundUS.
Import us_mario_step.
Definition store := occurs (ground_store _pos _vel _intendedPos _floor _normal _y)
                           (fn_body f_perform_ground_step).
Import us_surface_load.
Definition load :=
  let s := fn_body f_read_surface_data in
  occurs (magnitude _sqrtf _nx _ny _nz _mag) s &&
  occurs (reciprocal _mag) s && occurs (normalize_y _ny _mag) s.
End GroundUS.

Module GroundJP.
Import jp_mario_step.
Definition store := occurs (ground_store _pos _vel _intendedPos _floor _normal _y)
                           (fn_body f_perform_ground_step).
Import jp_surface_load.
Definition load :=
  let s := fn_body f_read_surface_data in
  occurs (magnitude _sqrtf _nx _ny _nz _mag) s &&
  occurs (reciprocal _mag) s && occurs (normalize_y _ny _mag) s.
End GroundJP.

Definition ground_source := GroundUS.store && GroundUS.load && GroundJP.store && GroundJP.load.
Lemma ground_source_checked : ground_source = true.
Proof. vm_compute. reflexivity. Qed.

(** Conditional on sqrtf returning the correctly rounded square root.
    CompCert uses double precision for the reciprocal before casting. *)
Definition normal_y (p : PSSMesh.point) : float32 :=
  let '(x,y,z) := p in
  let sq := fun a => Float32.mul (single_int a) (single_int a) in
  let mag := Float32.sqrt (Float32.add (Float32.add (sq x) (sq y)) (sq z)) in
  let inv := Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single mag)) in
  Float32.mul (single_int y) inv.
