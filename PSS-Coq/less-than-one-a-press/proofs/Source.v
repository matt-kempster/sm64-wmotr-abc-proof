(** Source expressions for the PSS wall probe.
    Inspect individual Clight statements, never the linked program.
    These facts establish syntax, not that a particular call executes. *)
From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step
  us_surface_collision jp_surface_collision
  us_mario_actions_airborne jp_mario_actions_airborne.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint occurs (test : statement -> bool) (s : statement) : bool :=
  test s ||
  match s with
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => occurs test a || occurs test b
  | _ => false
  end.

Definition idx2 (n : int) := Int.eq n (Int.repr 2).
Definition reads_axis (test : int -> bool) (field : ident) (e : expr) :=
  match e with
  | Ederef (Ebinop Oadd (Efield _ f _) (Econst_int i _) _) _ =>
      Pos.eqb f field && test i
  | _ => false
  end.
Definition reads_z := reads_axis idx2.

(** Match the two Z reads AND the store fed directly from their temporaries. *)
Definition air_store (pos vel intended : ident) (d : float32) (s : statement) :=
  match s with
  | Ssequence (Sset a p) (Ssequence (Sset b v)
    (Sassign (Ederef (Ebinop Oadd (Evar out _) (Econst_int i _) _) _)
       (Ebinop Oadd (Etempvar a' _)
          (Ebinop Odiv (Etempvar b' _) (Econst_single k _) _) _))) =>
      reads_z pos p && reads_z vel v && Pos.eqb intended out && idx2 i &&
      Pos.eqb a a' && Pos.eqb b b' && Int.eq (Float32.to_bits d) (Float32.to_bits k)
  | _ => false
  end.

Definition wall_call (resolve next : ident) (height : Z) (r : float32) (s : statement) :=
  match s with
  | Scall _ (Evar id _) [Evar buf _; Econst_single h _; Econst_single radius _] =>
      Pos.eqb id resolve && Pos.eqb buf next &&
      Int.eq (Float32.to_bits h) (Int.repr height) &&
      Int.eq (Float32.to_bits radius) (Float32.to_bits r)
  | _ => false
  end.

Definition rejects_outside (off rad : ident) (s : statement) :=
  match s with
  | Ssequence
      (Sifthenelse (Ebinop Olt (Etempvar a _) (Eunop Oneg (Etempvar b _) _) _)
        (Sset t (Econst_int k _))
        (Sset u (Ecast (Ebinop Ogt (Etempvar c _) (Etempvar d _) _) _)))
      (Sifthenelse (Etempvar v _) Scontinue Sskip) =>
      Pos.eqb a off && Pos.eqb c off && Pos.eqb b rad && Pos.eqb d rad &&
      Pos.eqb t u && Pos.eqb u v && Int.eq k Int.one
  | _ => false
  end.

Definition dot_offset (off x y z : ident) (s : statement) :=
  match s with
  | Sset dst
      (Ebinop Oadd
        (Ebinop Oadd
          (Ebinop Oadd (Ebinop Omul _ (Etempvar a _) _)
                       (Ebinop Omul _ (Etempvar b _) _) _)
          (Ebinop Omul _ (Etempvar c _) _) _) (Etempvar _ _) _) =>
      Pos.eqb dst off && Pos.eqb a x && Pos.eqb b y && Pos.eqb c z
  | _ => false
  end.

(** The positive peak in a backward air knockback must be interpreted
    with the next action in mind. The wall-kick branch can return early. *)
Definition kb_call (helper : ident) (s : statement) :=
  match s with
  | Scall _ (Evar f _) [_;_;_;_;Eunop Oneg (Econst_single k _) _] =>
      Pos.eqb f helper && Int.eq (Float32.to_bits k) (Int.repr 1098907648)
  | _ => false
  end.
Definition kb_starts (setter speed : ident) (s : statement) :=
  match s with
  | Ssequence (Scall _ (Evar f _) [_;Etempvar v _]) _ =>
      Pos.eqb f setter && Pos.eqb v speed
  | _ => false
  end.

Definition probe_source (divisor radius : float32) : bool :=
  occurs (air_store us_mario_step._pos us_mario_step._vel
    us_mario_step._intendedPos divisor) (fn_body us_mario_step.f_perform_air_step) &&
  forallb (fun h => occurs
    (wall_call us_mario_step._resolve_and_return_wall_collisions
       us_mario_step._nextPos h radius) (fn_body us_mario_step.f_perform_air_quarter_step))
    [1125515264;1106247680] &&
  occurs (rejects_outside us_surface_collision._offset us_surface_collision._radius)
    (fn_body us_surface_collision.f_find_wall_collisions_from_list) &&
  occurs (dot_offset us_surface_collision._offset us_surface_collision._x
    us_surface_collision._y us_surface_collision._z)
    (fn_body us_surface_collision.f_find_wall_collisions_from_list) &&
  occurs (kb_call us_mario_actions_airborne._common_air_knockback_step)
    (fn_body us_mario_actions_airborne.f_act_backward_air_kb) &&
  kb_starts us_mario_actions_airborne._mario_set_forward_vel us_mario_actions_airborne._speed
    (fn_body us_mario_actions_airborne.f_common_air_knockback_step) &&
  occurs (air_store jp_mario_step._pos jp_mario_step._vel
    jp_mario_step._intendedPos divisor) (fn_body jp_mario_step.f_perform_air_step) &&
  forallb (fun h => occurs
    (wall_call jp_mario_step._resolve_and_return_wall_collisions
       jp_mario_step._nextPos h radius) (fn_body jp_mario_step.f_perform_air_quarter_step))
    [1125515264;1106247680] &&
  occurs (rejects_outside jp_surface_collision._offset jp_surface_collision._radius)
    (fn_body jp_surface_collision.f_find_wall_collisions_from_list) &&
  occurs (dot_offset jp_surface_collision._offset jp_surface_collision._x
    jp_surface_collision._y jp_surface_collision._z)
    (fn_body jp_surface_collision.f_find_wall_collisions_from_list) &&
  occurs (kb_call jp_mario_actions_airborne._common_air_knockback_step)
    (fn_body jp_mario_actions_airborne.f_act_backward_air_kb) &&
  kb_starts jp_mario_actions_airborne._mario_set_forward_vel jp_mario_actions_airborne._speed
    (fn_body jp_mario_actions_airborne.f_common_air_knockback_step).

Definition single_int (z : Z) := Float32.of_int (Int.repr z).
Lemma pss_source_checked : probe_source (single_int 4) (single_int 50) = true.
Proof. vm_compute. reflexivity. Qed.
