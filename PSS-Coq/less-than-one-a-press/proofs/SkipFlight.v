(** How fast must a charge be to fly directly past the pin?
    Join with-turn and without-turn steps in any order. Grant instant
    reorientation and the best possible side drift on every step.
    All collision displacement and component rounding are separate. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate ChargeLimit RorySteering
  SkipPinData SkipPin SkipDistance Lift1021 Drift.
Import PSSMesh.
Module SkipFlight.
Import SkipPinData.
Local Open Scope R_scope.

Definition leg table s u r :=
 (exists j w, K.tick table j s w u /\ r=0) \/
 (exists side, Drift.fast table s u side /\ r=real32 side) \/
 (-40<=real32 u<=40 /\ -10<=r<=10).

Inductive mixed (table:list init_data) (v:float32) :
 Z -> float32 -> R -> R -> Prop :=
| start : mixed table v 0%Z v 0 0
| advance : forall n s x z u r h a c f,
    mixed table v n s x z -> leg table s u r ->
    K.lookup table h a c -> 0<=f<=1 ->
    mixed table v (n+1)%Z u (x+f*(real32 u*real32 a+r*real32 c))
                            (z+f*(real32 u*real32 c-r*real32 a)).

Definition radius V t := (1000001/1000000)*((V+5/4)*t+(2/25)*t*(t+1)).
Lemma motion table v n s x z V :
 K.costs table -> Drift.high table -> Drift.almost table ->
 40<=V -> real32 v<=V -> mixed table v n s x z ->
 0<=IZR n /\ real32 s<=V+4/25*IZR n /\ ChargeLimit.disc x z (radius V (IZR n)).
Proof.
 intros C H T BV A L. induction L as [|n s x z u r h a c f L IH P D F0].
 - unfold ChargeLimit.disc,radius. repeat split;try lra. intros; lra.
 - destruct IH as [N [B R]].
   set (W:=V+4/25*(IZR n+1)).
   assert (Q:40<=W) by (unfold W;lra).
   assert (E:-W<=real32 u<=W /\ -10<=r<=10).
   { destruct P as [(j&w&T0&->)|[(side&G&->)|P]].
     - destruct (C _ _ _ _ T0) as [_ [U [_ [M _]]]]. unfold W. lra.
     - destruct (H _ _ _ G) as [U M]. unfold W. lra.
     - lra. }
   rewrite plus_IZR. split; [lra|]. split; [exact (proj2 (proj1 E))|].
   intros b d J. specialize (R _ _ J).
   pose proof (Drift.projection _ _ _ _ _ _ b d Q (proj1 E) (proj2 E) F0 (T _ _ _ D) J) as U.
   unfold radius, Drift.span, W in *. nra.
Qed.

(** From rest, allowing +80 on the final query. The one-rebound case
    additionally allows +80 on the intermediate query and rebound +37.5.
    Entering ordinary freefall before that rebound only gets the first leg. *)
Definition ceiling (b:bool) := if b then 7314 else 5483.
Definition allowed (b:bool) y Y n :=
 if b then SkipDistance.heights y Y n
 else (1<=n)%Z /\ Y<=y+80-IZR (SkipPin.drop (n-1)).
Lemma time b y Y n :
 allowed b y Y n -> -4587<=Y -> 75*IZR n<=y+ceiling b.
Proof.
 destruct b; cbn [allowed ceiling]; [apply Lift1021.time_bound|].
 intros [N D] L. destruct (SkipPin.gravity (n-1) ltac:(lia)) as [_ [_ [_ [G _]]]].
 apply IZR_le in G. rewrite !minus_IZR,!mult_IZR,!minus_IZR in G. lra.
Qed.

(** A generous approach rectangle, 385 east and 370 short of the box.
    Grant 500 units of net west and 500 units of net downhill correction.
    These include every change in position beyond the ideal velocity sum. *)
Definition reaches table v x y z b :=
 exists n s dx dz X Y Z0,
  mixed table v n s dx dz /\ allowed b y Y n /\
  X<= -6000 /\ 5400<=Z0 /\ -4587<=Y /\ x+dx-500<=X /\ Z0<=z+dz+500.
Definition limit table := forall v x y z b V N,
 40<=V -> real32 v<=V -> (0<=N)%Z -> y+ceiling b<75*IZR (N+1) ->
 -5500<=x -> z<=4900 -> reaches table v x y z b ->
 ChargeLimit.squares (x+5500) (4900-z) <= radius V (IZR N)*radius V (IZR N).
Lemma cap table : K.costs table -> Drift.high table -> Drift.almost table ->
 limit table.
Proof.
 intros C H T v x y z b V N B A P D I J (n&s&dx&dz&X&Y&Z0&M&F0&G&L&R&U&W).
 pose proof (time _ _ _ _ F0 R) as Z1.
 destruct (motion _ _ _ _ _ _ _ C H T B A M) as [K0 [_ S]].
 assert (P0:IZR n<IZR (N+1)) by lra.
 apply lt_IZR in P0. assert (P1:IZR n<=IZR N) by (apply IZR_le;lia).
 assert (S1:radius V (IZR n)<=radius V (IZR N)).
 { unfold radius. nra. }
 assert (S2:ChargeLimit.disc dx dz (radius V (IZR N))).
 { intros h j E0. specialize (S _ _ E0). lra. }
 pose proof (ChargeLimit.disc_inv _ _ _ S2) as R0.
 unfold ChargeLimit.squares in *. nra.
Qed.

Definition necessary table x y z b V := forall v X Y Z0,
 x<=X -> Y<=y -> Z0<=z -> reaches table v X Y Z0 b -> V<real32 v.
Lemma test table x y z b V N :
 limit table -> 40<=V -> (0<=N)%Z -> y+ceiling b<75*IZR (N+1) ->
 -5500<=x -> z<=4900 ->
 radius V (IZR N)*radius V (IZR N)<ChargeLimit.squares (x+5500) (4900-z) ->
 necessary table x y z b V.
Proof.
 intros L B P D I J S v X Y Z0 A E G T.
 destruct (Rle_dec (real32 v) V) as [H|H]; [|lra].
 pose proof (L v X Y Z0 b V N B H P ltac:(lra) ltac:(lra) ltac:(lra) T) as R0.
 unfold ChargeLimit.squares in *. nra.
Qed.

Definition results table :=
 limit table /\
 necessary table (-116) (-2547) (-5707) false (30054/100) /\
 necessary table (-116) (-2547) (-5707) true (18243/100) /\
 necessary table 1506 (-1923) (-2864) false (21740/100) /\
 necessary table 1506 (-1923) (-2864) true (14027/100) /\
 necessary table 1455 (-1911) (-2508) false (21110/100) /\
 necessary table 1455 (-1911) (-2508) true (13403/100) /\
 necessary table 1290 (-2166) (-5238) false (27246/100) /\
 necessary table 1290 (-2166) (-5238) true (17266/100).
Ltac launch_case L n :=
 apply (test _ _ _ _ _ _ n L);
 cbn [ceiling]; unfold radius, ChargeLimit.squares;
 try rewrite plus_IZR; first [lia|lra].
Lemma results_ok table : limit table -> results table.
Proof.
 intro L. split; [exact L|].
 split; [launch_case L 39%Z|]. split; [launch_case L 63%Z|].
 split; [launch_case L 47%Z|]. split; [launch_case L 71%Z|].
 split; [launch_case L 47%Z|]. split; [launch_case L 72%Z|].
 split; [launch_case L 44%Z|]. launch_case L 68%Z.
Qed.

Definition boundary := Drift.boundary /\ results F.jp /\ results F.us.
Theorem checked : boundary.
Proof.
 split; [exact Drift.checked|].
 destruct K.checked as [[_ [J _]] [_ [U _]]].
 destruct Drift.checked as [_ [A [B [C [D _]]]]].
 exact (conj (results_ok _ (cap _ J C A)) (results_ok _ (cap _ U D B))).
Qed.
End SkipFlight.

Theorem skip_flight_checked : SkipFlight.boundary.
Proof. exact SkipFlight.checked. Qed.
