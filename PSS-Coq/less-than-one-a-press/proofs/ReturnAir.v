(** Connect the JP and US speed/turn tradeoff to the particular 1510
    touchdown. The origin is arbitrary. Each step can use a new stick.
    Thirty is the chosen horizon, not an unconditional timer expiry. *)
From Coq Require Import Reals Lra ZArith Lia List.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import RailGate T11Facing RorySteering FreshAir.

Module ReturnAir.
Local Open Scope R_scope.
Definition gap (y:Z) := RorySteering.dist (y+14216)%Z.
Inductive flight (table:list init_data) (a:Z) (s:float32) : Z -> Z -> float32 -> Prop :=
| start : flight table a s 0%Z a s
| step : forall n y v w u, flight table a s n y v ->
    RorySteering.tick table y v w u -> flight table a s (n+1)%Z w u.

Definition budget table := forall a s n y v, flight table a s n y v ->
 real32 v + IZR (gap a)/256 <= real32 s + IZR (gap y)/256 + 29/25*IZR n.
Lemma budget_ok table : RorySteering.costs table -> budget table.
Proof.
 intros H a s n y v P. induction P as [|n y v w u P IH T].
 - lra.
 - destruct (H _ _ _ _ T) as [_ [_ [_ [_ J]]]].
   pose proof (RorySteering.lipschitz (y+14216)%Z (w+14216)%Z) as Y.
   change (gap y - gap w <= Z.abs (y+14216-(w+14216)))%Z in Y.
   replace (Z.abs (y+14216-(w+14216))) with (Z.abs (w-y)) in Y by lia.
   apply IZR_le in Y. rewrite minus_IZR in Y. rewrite plus_IZR. lra.
Qed.

Definition window table := forall a s n y v, flight table a s n y v ->
 (n<=30)%Z -> real32 s<=1217/4 -> real32 FreshAir.landing<=real32 v ->
 (gap a <= gap y + 8040)%Z.
Lemma window_ok table : budget table -> window table.
Proof.
 intros H a s n y v P N S V. specialize (H _ _ _ _ _ P).
 change (10080763 * /32768 <= real32 v) in V.
 apply IZR_le in N. destruct (Z_le_gt_dec (gap a) (gap y+8040)) as [L|L]; [exact L|].
 assert (W:(gap y+8041<=gap a)%Z) by lia.
 apply IZR_le in W. rewrite plus_IZR in W. lra.
Qed.

(** All high departures in the relaxed grid lie in this interval.
    The interval exclusion itself does not depend on that enumeration. *)
Definition excluded table := forall a s n y v, flight table a s n y v ->
 (-5400<=a<=9000)%Z -> (n<=30)%Z -> real32 s<=1217/4 ->
 (gap y<=512)%Z -> real32 v < real32 FreshAir.landing.
Lemma excluded_ok table : window table -> excluded table.
Proof.
 intros H a s n y v P Y N S G.
 destruct (Rlt_dec (real32 v) (real32 FreshAir.landing)) as [L|L]; [exact L|].
 specialize (H _ _ _ _ _ P N S (Rnot_lt_le _ _ L)).
 assert (K:gap a=(a+14216)%Z).
 { unfold gap,RorySteering.dist. rewrite Z.mod_small by lia. lia. }
 lia.
Qed.

Definition result table := budget table /\ window table /\ excluded table.
Lemma result_ok table : RorySteering.costs table -> result table.
Proof.
 intro H. pose proof (budget_ok _ H) as B. pose proof (window_ok _ B) as W.
 exact (conj B (conj W (excluded_ok _ W))).
Qed.
Definition boundary := result T11Facing.jp /\ result T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct RorySteering.checked as [[_ [J _]] [_ [U _]]].
 exact (conj (result_ok _ J) (result_ok _ U)).
Qed.
End ReturnAir.
Theorem return_air_checked : ReturnAir.boundary.
Proof. exact ReturnAir.checked. Qed.
