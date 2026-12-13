(* Static geometry for the ten rows retained by hsg/upper-alternatives/
   mesh-survey.py. Source-line labels below refer to the pinned collision.inc.c.
   These are integer geometry checks on the initializers, without a claim that
   the engine loads, selects or reaches a given triangle. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Integers AST.
From PSS.Generated Require us_pss_collision jp_pss_collision.
Import ListNotations.
Local Open Scope Z_scope.

Module PSSMesh.

Definition point := (Z * Z * Z)%type.
Definition triangle := (point * point * point)%type.

(* Reject a wrong constructor, a truncated read or a value outside the
   signed 16-bit range. The generated initializers use signed Int.repr. *)
Definition words3 (d : list init_data) (offset : Z) : option point :=
  match skipn (Z.to_nat offset) d with
  | Init_int16 a :: Init_int16 b :: Init_int16 c :: _ =>
      let p := (Int.signed a, Int.signed b, Int.signed c) in
      if forallb (fun n => (-32768 <=? n) && (n <=? 32767))
                 [Int.signed a; Int.signed b; Int.signed c]
      then Some p else None
  | _ => None
  end.

Definition pair_at (d : list init_data) (offset a b : Z) : bool :=
  match skipn (Z.to_nat offset) d with
  | Init_int16 x :: Init_int16 y :: _ =>
      (Int.signed x =? a) && (Int.signed y =? b)
  | _ => false
  end.

(* Starting after 677 vertices, each group begins with its surface
   type and triangle count. All groups preceding the two selected
   ranges have three indices per triangle. *)
Definition first_group := 2 + 3 * 677.
Definition next_group (i n : Z) := i + 2 + 3 * n.
Definition death_group := next_group first_group 968.
Definition start_group := next_group death_group 2.
Definition end_group := next_group start_group 2.
Definition camera_group := next_group end_group 2.

Definition headers (d : list init_data) :=
  pair_at d 0 64 677 &&
  pair_at d first_group 0 968 &&
  pair_at d death_group 10 2 &&
  pair_at d start_group 51 2 &&
  pair_at d end_group 52 2 &&
  pair_at d camera_group 118 120 &&
  pair_at d (next_group camera_group 120) 121 32.

Definition vertex (d : list init_data) (i : Z) :=
  if (0 <=? i) && (i <? 677) then words3 d (2 + 3 * i) else None.

Definition face (d : list init_data) (line : Z) : option triangle :=
  let indices :=
    if (683 <=? line) && (line <? 683 + 968) then
      words3 d (first_group + 2 + 3 * (line - 683))
    else if (1661 <=? line) && (line <? 1661 + 120) then
      words3 d (camera_group + 2 + 3 * (line - 1661))
    else None in
  match indices with
  | Some (i,j,k) =>
      match vertex d i, vertex d j, vertex d k with
      | Some a, Some b, Some c => Some (a,b,c)
      | _, _, _ => None
      end
  | None => None
  end.

Definition normal (t : triangle) : point :=
  let '((a,b,c),(d,e,f),(g,h,i)) := t in
  ((e-b)*(i-c) - (f-c)*(h-b),
   (f-c)*(g-a) - (d-a)*(i-c),
   (d-a)*(h-b) - (e-b)*(g-a)).

(* Wall plane nx*x + nz*z = k, oriented in the direction (nx,0,nz).
   xmin and xmax are the extrema of the triangle's three X coordinates. *)
Record front := Front { nx : Z; nz : Z; k : Z; xmin : Z; xmax : Z }.

Definition front_ok (w : front) (t : triangle) : bool :=
  let '((a,b,c),(d,e,f),(g,h,i)) := t in
  let '(x,y,z) := normal t in
  (y =? 0) && (x * nz w =? z * nx w) && (0 <? x * nx w + z * nz w) &&
  (a * nx w + c * nz w =? k w) &&
  (d * nx w + f * nz w =? k w) &&
  (g * nx w + i * nz w =? k w) &&
  (Z.min a (Z.min d g) =? xmin w) &&
  (Z.max a (Z.max d g) =? xmax w).

(* The geometric downhill projection onto the front normal must be
   positive and at least 2/25. Square after checking the sign, using
   exact integer cross products before normalization. *)
Definition floor_ok (w : front) (n : point) : bool :=
  let '(x,y,z) := n in
  let dot := -(x * nx w + z * nz w) in
  let len2 := x*x + y*y + z*z in
  let wall2 := nx w * nx w + nz w * nz w in
  (0 <? y) && (100 * y * y >=? 9 * len2) &&
  (0 <? dot) && (625 * dot * dot >=? 4 * len2 * wall2).

Record site := Site {
  floor_line : Z; raw_normal : point;
  wall_a : Z; wall_b : Z; plane : front
}.

Definition sites : list site :=
  let lowerW := Front 0 (-1) 1778 (-7688) (-6869) in
  let lowerE := Front 0 (-1) 1778 (-5845) (-5026) in
  [Site 981  (-1656,84446,9292)   768 769 lowerE;
   Site 982  (-92,83152,9384)     768 769 lowerE;
   Site 1131 (-2574,103661,14443) 766 767 lowerW;
   Site 1133 (-2288,105405,14729) 766 767 lowerW;
   Site 1220 (0,1091727,-108927) 893 894 (Front 0 1 (-2810) 1354 1456);
   Site 1220 (0,1091727,-108927) 1687 1688 (Front 0 1 (-1668) 1405 1456);
   Site 1408 (0,416771,58896) 766 767 lowerW;
   Site 1409 (-1767,84469,9393) 768 769 lowerE;
   Site 1541 (0,1091727,-108927) 881 882 (Front 1 103 (-287155) 2275 2378);
   Site 1541 (0,1091727,-108927) 1667 1671 (Front 0 1 (-1668) 2275 2327)].

Definition site_ok (d : list init_data) (r : site) : bool :=
  match face d (floor_line r), face d (wall_a r), face d (wall_b r) with
  | Some floor, Some a, Some b =>
      let '(x,y,z) := normal floor in
      let '(u,v,w) := raw_normal r in
      (x =? u) && (y =? v) && (z =? w) &&
      floor_ok (plane r) (x,y,z) &&
      front_ok (plane r) a && front_ok (plane r) b
  | _, _, _ => false
  end.

Definition checked (d : list init_data) := headers d && forallb (site_ok d) sites.

End PSSMesh.

Definition pss_mesh_boundary : Prop :=
  PSSMesh.checked (gvar_init us_pss_collision.v_pss_seg7_collision) = true /\
  PSSMesh.checked (gvar_init jp_pss_collision.v_pss_seg7_collision) = true.

Theorem pss_mesh_checked : pss_mesh_boundary.
Proof. split; vm_compute; reflexivity. Qed.
