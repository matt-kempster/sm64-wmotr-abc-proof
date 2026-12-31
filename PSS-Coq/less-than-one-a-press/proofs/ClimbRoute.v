(** Maximum altitude for the ordinary slow return family. Does not
    classify all actions. A path may make arbitrarily many attempts,
    including turns back down the slope and re-entry at the other wall. *)
From Coq Require Import Bool ZArith Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Plane32
 ChargeLimit Oblique982 Uphill ClimbPeak ClimbBarrier ClimbBand ClimbLimit
 ClimbTrip.
Import PSSMesh.
Module ClimbRoute.
Module M := ClimbBarrier.
Module E := EarlyGround.
Module H := ClimbBand.
Module O := Oblique982.
Module L := ClimbLimit.
Module T := ClimbTrip.
Local Open Scope R_scope.

Record sample := at_road { x:R; y:R; z:R; vx:R; vz:R }.
Definition w p q (east:bool) := if east then H.east p q else H.west p q.
Definition read a := T.here (z a) (-vz a)
 (fun east => if east then H.de (x a) (z a) else H.dw (x a) (z a))
 (w (vx a) (vz a)).
Definition speed a := L.disk (vx a) (vz a).

Lemma small a : speed a -> T.small (read a).
Proof.
 intro S. split.
 - change (-vz a<=9/2). unfold speed,L.disk in S. nra.
 - intros [|];cbn [read T.inward w].
   + pose proof (L.projection (563/580) (137/580) _ _ ltac:(unfold L.axis;split;lra) S).
     unfold H.east. lra.
   + pose proof (L.projection (-964/1003) (-277/1003) _ _ ltac:(unfold L.axis;split;lra) S).
     unfold H.west. lra.
Qed.

(** All controller directions in the normalized stick disc. Mechanical
    rounding allowance of .001 per axis before multiplying by friction.
    The normalization ratio r and these residuals are explicit inputs. *)
Definition slide a gx gz p q :=
 exists m t f r ex ez,
 O.stick m t f /\ 998/1000<=r<=1002/1000 /\
 -1/1000<=ex<=1/1000 /\ -1/1000<=ez<=1/1000 /\
 let k:=real32 m*real32 t/20 in
 let loss:=real32 (O.factor m f) in
 p=((vx a+vz a*k)*r+gx+ex)*loss /\
 q=((vz a-(vx a+vz a*k)*k)*r+gz+ez)*loss.
Lemma controls a gx gz p q : slide a gx gz p q ->
 exists t r f, L.update (vx a) (vz a) gx gz t r f p q.
Proof.
 intros (m&t&f&r&ex&ez&S&R&X&Z0&V).
 pose proof (O.friction _ _ _ S) as F.
 destruct S as [_ [B [_ [_ D]]]]. unfold ChargeLimit.squares in D.
 exists (real32 m*real32 t/20),r,(real32 (O.factor m f)).
 split.
 - assert (-10001/10000<=real32 t<=10001/10000) by nra. nra.
 - split;[exact R|]. split;[nra|]. exists ex,ez. exact (conj X (conj Z0 V)).
Qed.

Lemma projections a gx gz p q : speed a -> slide a gx gz p q ->
 L.drift (-vz a) (-gz) (-q) /\
 forall s, L.drift (w (vx a) (vz a) s) (w gx gz s) (w p q s).
Proof.
 intros S C. destruct (controls _ _ _ _ _ C) as [t [r [f U]]].
 assert (A:forall c d, -1<=c<=1 -> L.axis c d ->
   L.drift (c*vx a+d*vz a) (c*gx+d*gz) (c*p+d*q)).
 { intros c d B D. exact (L.steering _ _ _ _ _ _ _ _ _ _ _ B D S U). }
 split.
 - specialize (A 0 (-1) ltac:(lra) ltac:(unfold L.axis;split;lra)).
   replace (0*vx a+ -1*vz a) with (-vz a) in A by ring.
   replace (0*gx+ -1*gz) with (-gz) in A by ring.
   replace (0*p+ -1*q) with (-q) in A by ring. exact A.
 - intros [|];unfold w,H.east,H.west.
   + replace ((563*vx a+137*vz a)/580) with (563/580*vx a+137/580*vz a) by field.
     replace ((563*gx+137*gz)/580) with (563/580*gx+137/580*gz) by field.
     replace ((563*p+137*q)/580) with (563/580*p+137/580*q) by field.
     apply A;[lra|unfold L.axis;split;lra].
   + replace (-(964*vx a+277*vz a)/1003) with (-964/1003*vx a+ -277/1003*vz a) by field.
     replace (-(964*gx+277*gz)/1003) with (-964/1003*gx+ -277/1003*gz) by field.
     replace (-(964*p+277*q)/1003) with (-964/1003*p+ -277/1003*q) by field.
     apply A;[lra|unfold L.axis;split;lra].
Qed.

(** Movement inequalities concern the corrected position and velocity
    in one poll. No assumption about the number or spacing of contacts. *)
Definition local_step arc dirs t a b :=
 speed a /\ speed b /\ exists gx gz p q,
 M.push arc dirs t=Some (gx,gz) /\ slide a (real32 gx) (real32 gz) p q /\
 (z a-z b<=0 \/ z a-z b<= -q+27/20) /\
 (forall s,T.gap (read a) s-T.gap (read b) s<=13/2) /\
 T.response (read a) (read b) (-q) (w p q).
Lemma progress arc dirs t a b : H.force arc dirs t (x a) (z a) ->
 local_step arc dirs t a b -> T.advance (read a) (read b).
Proof.
 intros (gx&gz&P&_&_&G&DE&DW)
        [A [B [g [h [p [q [Q [C [U [V K]]]]]]]]]].
 rewrite P in Q. inversion Q;subst g h.
 destruct (projections _ _ _ _ _ A C) as [N W].
 pose proof (small a A) as R.
 split;[exact R|]. split;[exact (small b B)|]. exists (-q),(w p q).
 split;[exact (L.slow _ _ _ N ltac:(lra) (proj1 R))|].
 split;[exact U|]. split;[|exact K].
 intro s. split;[apply V|]. intro D.
 apply (L.decrease _ _ _ (W s));[destruct s;[exact (DE D)|exact (DW D)]|exact (proj2 R s)].
Qed.

(** Outside this band nothing in the theorem forces a particular
    action, direction or speed. Crossing in one leap can escape it.
    Height changes are measured between successive ground samples. *)
Definition crossed a b := -2925<z a /\ z b<= -2925.
Definition step arc dirs t a b :=
 y b<=y a+100 /\
 (crossed a b -> -5861/2<=z b /\ speed b) /\
 (-2960<=z a<= -2925 -> local_step arc dirs t a b).
Definition surface d a t := H.support d (x a) (y a) (z a) t.
Inductive route d arc dirs : sample -> triangle -> Prop :=
 | start a t : surface d a t -> -2925<z a -> y a<= -3101 -> route d arc dirs a t
 | next a t b u : route d arc dirs a t -> step arc dirs t a b -> surface d b u ->
      route d arc dirs b u.

Definition ceiling d arc dirs := forall a t, route d arc dirs a t ->
 -2960<=z a /\ y a<= -30915/8.
Lemma limit d arc dirs : H.result d arc dirs -> ceiling d arc dirs.
Proof.
 intros C a t Q.
 assert (I:T.stays (read a) /\ y a<= -3101 /\ surface d a t).
 { induction Q as [a t J K Y|a t b u Q [I [Y J]] [R [F L0]] S].
   - split;[left;exact K|auto].
   - assert (Z0:-2960<=z a) by exact (T.barrier _ I).
     destruct (C _ _ _ _ J Y Z0) as [A B].
     split;[|split;[lra|exact S]].
     destruct (Rlt_dec (-2925) (z a)) as [D|D].
     + destruct (Rlt_dec (-2925) (z b)) as [E0|E0];[left;exact E0|].
       destruct (F ltac:(unfold crossed;lra)) as [K W]. exact (T.enter (read b) K (small _ W)).
     + apply (T.preserve (read a) (read b) I ltac:(change (z a<= -2925);lra)).
       apply (progress arc dirs t a b);[apply (proj2 (B ltac:(lra)))|apply L0;lra]. }
 destruct I as [I [Y J]].
 assert (Z0:-2960<=z a) by exact (T.barrier _ I).
 exact (conj Z0 (proj1 (C _ _ _ _ J Y Z0))).
Qed.

Definition butt := word 3314494374.
Definition belly := word 3314496919.
Definition crest := word 3312865263.
Definition rises :=
 real32 crest-real32 butt=2623325/4096 /\
 real32 crest-real32 belly=2628415/4096 /\
 -30915/8-real32 crest=313839/4096.
Local Transparent Float32.of_bits.
Lemma heights : rises.
Proof.
 unfold rises,butt,belly,crest.
 assert (A:real32 (word 3314494374)= -9382822/2048) by reflexivity.
 assert (B:real32 (word 3314496919)= -9385367/2048) by reflexivity.
 assert (C:real32 (word 3312865263)= -16142319/4096) by reflexivity.
 rewrite A,B,C. repeat split;lra.
Qed.
Definition boundary :=
 Uphill.source=true /\ O.code=true /\ M.walls E.jp=true /\ M.walls E.us=true /\
 ClimbPeak.peak E.jp /\ ClimbPeak.peak E.us /\ rises /\
 ceiling E.jp M.aj M.dj /\ ceiling E.us M.au M.du.
Lemma checked : boundary.
Proof.
 destruct Plane32.checked as [J U].
 exact (conj Uphill.source_ok (conj O.code_checked
  (conj (proj1 (proj1 (andb_true_iff _ _) M.jp)) (conj (proj1 (proj1 (andb_true_iff _ _) M.us))
  (conj (proj1 ClimbPeak.peaks) (conj (proj2 ClimbPeak.peaks)
  (conj heights (conj (limit _ _ _ (H.checked _ _ _ M.jp J))
                     (limit _ _ _ (H.checked _ _ _ M.us U)))))))))).
Qed.
End ClimbRoute.
Theorem climb_route_checked : ClimbRoute.boundary.
Proof. exact ClimbRoute.checked. Qed.
