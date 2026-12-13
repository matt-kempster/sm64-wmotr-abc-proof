(** Integer floor windows at the nominal front-wall returns. Coordinates
    are the query integers after conversion, not the original floats.
    The extra span check applies only when the integer X of that query
    stays within the vertices' X bounds. A different push can leave it. *)
From Coq Require Import ZArith Bool List Lia.
From compcert Require Import AST Clight Cop Integers.
From LessThanOneAPress.Generated Require us_surface_collision jp_surface_collision.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh Source.
Import PSSMesh.
Local Open Scope Z_scope.

Module PSSWindow.

(* Check each reject-and-continue expression, including the orientation,
   vertex order, subtraction order and strict comparison to zero. *)
Definition rejects (x z ax az bx bz : ident) (s : statement) :=
  match s with
  | Sifthenelse (Ebinop Olt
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
                        (fn_body f_find_floor_from_list).
End US.
Module JP.
Import jp_surface_collision.
Definition ok := guards _x _z _x1 _z1 _x2 _z2 _x3 _z3
                        (fn_body f_find_floor_from_list).
End JP.

Definition det (x z : Z) (a b : point) :=
  let '(ax,_,az) := a in let '(bx,_,bz) := b in
  (az-z)*(bx-ax) - (ax-x)*(bz-az).

Definition passes (x z : Z) (t : triangle) : Prop :=
  let '(a,b,c) := t in
  0 <= det x z a b /\ 0 <= det x z b c /\ 0 <= det x z c a.

Definition fits (x z : Z) (t : triangle) : Prop :=
  let '(a,b,c) := t in
  -2147483648 <= det x z a b <= 2147483647 /\
  -2147483648 <= det x z b c <= 2147483647 /\
  -2147483648 <= det x z c a <= 2147483647.

Definition spans (x : Z) (t : triangle) : Prop :=
  let '((a,_,_),(b,_,_),(c,_,_)) := t in
  Z.min a (Z.min b c) <= x <= Z.max a (Z.max b c).

(* At the given Z, all three final determinants fit signed 32 bits for
   every signed 16-bit X. Both the full floor window and its intersection
   with either front's integer X extent are characterized in both directions. *)
Definition window (data : list init_data) (line w1 w2 z lo hi : Z)
                  (clipped : Z -> Prop) : Prop :=
  exists t a b,
    face data line = Some t /\ face data w1 = Some a /\ face data w2 = Some b /\
    forall x, -32768 <= x <= 32767 ->
      fits x z t /\
      (passes x z t <-> lo <= x <= hi) /\
      ((passes x z t /\ (spans x a \/ spans x b)) <-> clipped x).

Definition windows (data : list init_data) : Prop :=
  window data 981 768 769 (-1828) (-5843) (-5838) (fun x => -5843 <= x <= -5838) /\
  window data 982 768 769 (-1828) (-5837) (-5742) (fun x => -5837 <= x <= -5742) /\
  window data 1131 766 767 (-1828) (-6971) (-6968) (fun x => -6971 <= x <= -6968) /\
  window data 1133 766 767 (-1828) (-6967) (-6868) (fun x => -6967 <= x <= -6869) /\
  window data 1408 766 767 (-1828) (-6867) (-6479) (fun _ => False) /\
  window data 1409 768 769 (-1828) (-5849) (-5844) (fun x => -5845 <= x <= -5844) /\
  window data 1220 893 894 (-2760) 1456 1486 (fun x => x = 1456) /\
  window data 1220 1687 1688 (-1618) 1456 2188 (fun x => x = 1456) /\
  window data 1541 881 882 (-2760) 1487 2275 (fun x => x = 2275) /\
  window data 1541 881 882 (-2759) 1488 2275 (fun x => x = 2275) /\
  window data 1541 1667 1671 (-1618) 2189 2275 (fun x => x = 2275).

Ltac check_window :=
  unfold window;
  do 3 eexists;
  do 3 (split; [vm_compute; reflexivity|]);
  intros x H;
  cbv beta iota zeta delta [fits passes spans det];
  cbn [Z.min Z.max Z.compare Pos.compare Pos.compare_cont];
  lia.

End PSSWindow.

Definition pss_floor_window_boundary : Prop :=
  PSSWindow.US.ok = true /\ PSSWindow.JP.ok = true /\
  PSSWindow.windows (gvar_init us_pss_collision.v_pss_seg7_collision) /\
  PSSWindow.windows (gvar_init jp_pss_collision.v_pss_seg7_collision).

Theorem pss_floor_window_checked : pss_floor_window_boundary.
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; unfold PSSWindow.windows; repeat split; PSSWindow.check_window.
Qed.
