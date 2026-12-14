(** A necessary geometry test for landing back on the inside rail
    with a single final radius-24 or radius-50 wall push.
    Uses integer floor queries and an enlarged post-push slab. *)
From Coq Require Import ZArith List Bool Lia.
From compcert Require Import AST Integers.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh FloorWindow.
Import PSSMesh ListNotations.
Local Open Scope Z_scope.

Module InsideRail.

(** Read every triangle in the six groups. Counting the successful
    decodes below makes a missing vertex or malformed record a failure. *)
Definition offsets (base count : Z) :=
  map (fun i => base + 2 + 3 * Z.of_nat i) (seq 0 (Z.to_nat count)).
Definition all_offsets :=
  offsets first_group 968 ++ offsets death_group 2 ++
  offsets start_group 2 ++ offsets end_group 2 ++
  offsets camera_group 120 ++ offsets (next_group camera_group 120) 32.
Definition at_index (d : list init_data) i :=
  match words3 d i with
  | Some (a,b,c) =>
      match vertex d a, vertex d b, vertex d c with
      | Some u, Some v, Some w => [ (u,v,w) ]
      | _, _, _ => []
      end
  | _ => []
  end.
Definition rail_indices := [1023;1033;1032;1029].
Definition tops d := flat_map
  (fun i => match face d i with Some t => [t] | None => [] end) rail_indices.

(** The inequalities are a geometry envelope, not a claim about all
    floating-point executions. A wall has |normal.y| at most .01 in
    the mesh calculation. The box expands the four floors' X/Z range
    by 181 units in each direction, well beyond a single 100-unit push. *)
Definition wall (t : triangle) :=
  let '(u,v,w) := normal t in 10000*v*v <=? u*u+v*v+w*w.
Definition vertical (t : triangle) :=
  let '(_,v,_) := normal t in v =? 0.
Definition near (t : triangle) :=
  let '((a,_,p),(b,_,q),(c,_,r)) := t in
  (Z.min a (Z.min b c) <=? 1365) && (119 <=? Z.max a (Z.max b c)) &&
  (Z.min p (Z.min q r) <=? -5054) && (-6000 <=? Z.max p (Z.max q r)).

(** Signed horizontal distance scaled by the integer plane normal.
    Use Z projection when |normal.x| > .707. The transverse shift
    due to an isolated displacement of up to 100 is then at most 71.
    Allow 75 in that direction and 2 in the reverse direction.
    Enlarge the desired distances of 24 and 50 to [22,52], rounding outward
    again with floor(sqrt) and its successor. *)
Record window := Window {
  ax : Z; az : Z; lower : Z; upper : Z;
  use_z : bool; left : Z; right : Z
}.

Definition project (t : triangle) :=
  let '((a,_,p),(b,_,q),(c,_,r)) := t in
  let '(u,_,w) := normal t in
  let k := a*u + p*w in
  let n := u*u + w*w in
  let l := Z.sqrt n in
  let useZ := 499849*n <? 1000000*u*u in
  let '(lo,hi,v) := if useZ then (Z.min p (Z.min q r),Z.max p (Z.max q r),w)
                    else (Z.min a (Z.min b c),Z.max a (Z.max b c),u) in
  Window u w (k+22*l) (k+52*(l+1)) useZ
    (lo - (if v <? 0 then 75 else 2)) (hi + (if 0 <? v then 75 else 2)).

Definition accepts (g : window) (x z : Z) : Prop :=
  lower g <= ax g * x + az g * z <= upper g /\
  left g <= (if use_z g then z else x) <= right g.

Definition inventory d :=
  let ts := flat_map (at_index d) all_offsets in
  let ws := filter wall ts in
  let local := filter near ws in
  (headers d && Nat.eqb (length ts) 1126 && Nat.eqb (length ws) 606 &&
   Nat.eqb (length local) 28 && forallb vertical local,
   tops d, map project local).

Definition excludes (ts : list triangle) (gs : list window) : Prop :=
  forall t, In t ts -> forall x z, PSSWindow.passes x z t ->
  forall g, In g gs -> ~ accepts g x z.

Definition no_reset d : Prop :=
  let '(ok,ts,gs) := inventory d in
  ok = true /\ length ts = 4%nat /\ excludes ts gs.

Definition us := gvar_init us_pss_collision.v_pss_seg7_collision.
Definition jp := gvar_init jp_pss_collision.v_pss_seg7_collision.
(** Positive control from the controller charge. This test uses the
    same integer floor and wall conditions on the lower east edge. *)
Definition lower_control d : Prop :=
  match face d 982, face d 768 with
  | Some t, Some w =>
      PSSWindow.passes (-5742) (-1828) t /\ wall w = true /\
      vertical w = true /\ accepts (project w) (-5742) (-1828)
  | _,_ => False
  end.
Definition boundary :=
  no_reset us /\ no_reset jp /\ lower_control us /\ lower_control jp.

Lemma same : inventory jp = inventory us.
Proof. vm_compute. reflexivity. Qed.

Lemma exclusion : no_reset us.
Proof.
  unfold no_reset.
  let r := eval vm_compute in (inventory us) in
  assert (Hr : inventory us = r) by (vm_compute; reflexivity).
  rewrite Hr. clear Hr. split; [reflexivity|]. split; [reflexivity|].
  unfold excludes. intros t H x z P g G.
  cbn [In] in H, G.
  repeat (destruct H as [H|H]; [subst t|]); try contradiction;
    cbv beta iota zeta delta [PSSWindow.passes PSSWindow.det] in P;
    repeat (destruct G as [G|G]; [subst g|]); try contradiction;
    cbv beta iota zeta delta [accepts lower upper ax az left right use_z]; lia.
Qed.

Theorem checked : boundary.
Proof.
  split; [exact exclusion|]. split.
  - unfold no_reset. rewrite same. exact exclusion.
  - vm_compute. intuition congruence.
Qed.

End InsideRail.
