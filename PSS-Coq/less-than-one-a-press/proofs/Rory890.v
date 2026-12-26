(** What does the next quarter do after a lower-body 894/1050 catch?
    Use the generated turns, sine/cosine entries, floor normal and all static
    triangles. The query assumptions below are local bounds, not a claim
    that the controller reaches the corner or that all actions use this step. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed SlideSpeed T11Ground T11Facing EarlyGround Rail1177 Brake868
  EastTurn SecondTurn RoryThird.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
Import PSSMesh ListNotations.

Module Rory890.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module T := RoryThird.
Local Open Scope Z_scope.

Definition deck : triangle :=
 ((2275,-1812,-1477),(2275,-1945,-2810),(1456,-1945,-2810)).
Definition grade := normal_y (normal deck).
Definition facts d tab :=
 face d 1541 = Some deck /\
 EastTurn.yaw d tab 890 = Some (-16384) /\
 EastTurn.yaw d tab 1183 = Some (-16384).
Lemma jp_facts : facts E.jp (gvar_init jp_math_util.v_gArctanTable).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma us_facts : facts E.us (gvar_init us_math_util.v_gArctanTable).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A westward outgoing velocity with nonnegative Z uses one of these
    signed yaw intervals. The guard removes all nearly tangent returns.
    Preserve table truncation before correcting for backward travel. *)
Definition west (b:Z) := -16384 <= b < 0 \/ 16384 <= b <= 32767.
Definition sector k :=
 ((1024 <=? k) && (k <=? 1706)) || ((3072 <=? k) && (k <=? 3754)).
Lemma sector_ok a b : SecondTurn.turns (-16384) a b ->
 west b -> sector (T.slot b) = true.
Proof.
 intros H W. destruct (T.guards _ _ _ H) as [_ [_ G]].
 pose proof (G 0). pose proof (G 1).
 unfold sector, T.slot, west in *. rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le.
 pose proof (Z.div_mod (65536+b) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (65536+b) 16 ltac:(lia)).
 pose proof (Z.div_mod b 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound b 16 ltac:(lia)).
 destruct (b <? 0) eqn:C; [apply Z.ltb_lt in C|apply Z.ltb_ge in C]; lia.
Qed.

Definition verify k (p:init_data * init_data) :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
    match Rail1177.scaled a with
    | Some n => (1000*T.orient k n <=? -499*67108864) &&
      negb (if k <? 2048 then Float32.cmp Clt (single_int 0) c
            else Float32.cmp Clt c (single_int 0))
    | _ => false end
 | _ => false end.
Fixpoint scan k (table:list (init_data*init_data)) :=
 match table with
 | [] => true
 | p::r => (negb (sector k) || verify k p) && scan (k+1) r
 end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma scanned d i k p :
 scan k d = true -> nth_error d i = Some p ->
 sector (k + Z.of_nat i) = true -> verify (k + Z.of_nat i) p = true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T0 W; try discriminate.
 - simpl in T0. inversion T0; subst q. rewrite Z.add_0_r in W |- *.
   apply andb_true_iff in H as [H _]. rewrite W in H. exact H.
 - apply andb_true_iff in H as [_ H].
   replace (k + Z.of_nat (S i)) with (k+1+Z.of_nat i) in W |- * by lia.
   exact (IH _ _ H T0 W).
Qed.

(** Static walls. Use a conservative wall slope test, bounding boxes
    and the oblique height cut 10*y-z. The latter separates 1051. *)
Definition cut p := 10*B.y p - B.z p.
Definition steep t :=
 10*Z.abs (B.y (normal t)) <= Z.abs (B.px (normal t)) + Z.abs (B.z (normal t)).
Definition side t := 2*Z.abs (B.z (normal t)) < Z.abs (B.px (normal t)).
Definition straight t :=
 (B.px (normal t) =? 0) && (B.y (normal t) =? 0) &&
 (0 <? B.z (normal t)) && (B.high B.px t <=? 1456) &&
 (B.high B.z t =? -2810) && (B.low B.z t =? -2810).
Definition filter_wall t :=
 (Z.abs (B.px (normal t)) + Z.abs (B.z (normal t)) <? 10*Z.abs (B.y (normal t))) ||
 (B.high B.y t <? -1915) || (-1880 <? B.low B.y t) ||
 (B.high B.px t <? 1280) || (1561 <? B.low B.px t) ||
 (B.high B.z t <? -2870) || (-2520 <? B.low B.z t) ||
 ((2*Z.abs (B.z (normal t)) <? Z.abs (B.px (normal t))) && (B.high B.z t <? -2791)) ||
 (B.high cut t <? -16630) || straight t.
Definition survey d := forallb (fun i =>
 match B.decode d (Z.of_nat i) with
 | Some t => filter_wall t
 | None => false end) (seq 0 1126).
Lemma jp_survey : survey E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_survey : survey E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition area x z := 1360 <= x <= 1481 /\ -2790 <= z <= -2600.

(** The projected point of an accepted hit is within 80 on the other
    horizontal coordinate (radius at most 50). Retain one unit of slack
    on the coordinate used by the triangle test for near-axis faces. *)
Definition contact d x z t :=
 exists i u h v, (0 <= i < 1126)%Z /\ B.decode d i = Some t /\
 steep t /\ E.projected t u h v /\
 -1915 <= h <= -1880 /\ x-80 <= u <= x+80 /\ z-80 <= v <= z+80 /\
 (side t -> z-1 <= v <= z+1) /\
 (B.px (normal t) = 0%Z -> x-1 <= u <= x+1).
Definition only_end d := forall x z t, area x z -> contact d x z t ->
 straight t = true /\ x <= 1457.
Lemma only_end_ok d : survey d = true -> only_end d.
Proof.
 intros S x z t [[X1 X2] [Z1 Z2]]
  (i&u&h&v&I&D&N&(a&b&c&A&M&C&Sum&U&H&V)&L&Q&W&P&G).
 unfold survey in S. rewrite forallb_forall in S.
 specialize (S (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, D in S by lia.
 pose proof (B.linear_bounds B.px t _ _ _ A M C Sum) as BX.
 pose proof (B.linear_bounds B.y t _ _ _ A M C Sum) as BY.
 pose proof (B.linear_bounds B.z t _ _ _ A M C Sum) as BZ.
 pose proof (B.linear_bounds cut t _ _ _ A M C Sum) as BC.
 change (B.value B.px t a b c = u) in U.
 change (B.value B.y t a b c = h) in H.
 change (B.value B.z t a b c = v) in V.
 assert (J : B.value cut t a b c = 10*h-v).
 { rewrite <- H, <- V. destruct t as [[p q] r]. unfold B.value,E.mix,cut.
   rewrite !minus_IZR,!mult_IZR. ring. }
 rewrite U in BX. rewrite H in BY. rewrite V in BZ. rewrite J in BC.
 unfold filter_wall in S. rewrite !orb_true_iff, andb_true_iff, !Z.ltb_lt in S.
 destruct S as [[[[[[[[[S|S]|S]|S]|S]|S]|S]|[K S]]|S]|S].
 - unfold steep in N. lia.
 - apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - specialize (P K). apply IZR_lt in S. lra.
 - apply IZR_lt in S. lra.
 - split; [exact S|]. unfold straight in S.
   rewrite !andb_true_iff, !Z.eqb_eq, Z.leb_le in S.
   destruct S as [[[[[R _] _] Hx] _] _]. specialize (G R).
   apply IZR_le in Hx. lra.
Qed.

(** Local contact bounds for one query. At Z >= -2788, a radius <= 50
    can add at most 28 to Z from the plane at -2810 before rounding.
    Allow 30 per face. Multiple hits in one query use the same projected
    point. Each static face can appear once in one cell's wall list.
    No response law for a sloping face is needed. *)
Definition push d x z dx dz :=
 exists t, contact d x z t /\
   (straight t = true -> dx = 0 /\ 0 <= dz <= 30).
Definition resolve d x z u v :=
 (u=x /\ v=z) \/
 (exists dx dz, push d x z dx dz /\ u=x+dx /\ v=z+dz) \/
 (exists dx dz ex ez, push d x z dx dz /\ push d x z ex ez /\
   u=x+dx+ex /\ v=z+dz+ez).
Lemma bounds d x z u v : only_end d -> area x z ->
 resolve d x z u v -> u=x /\ z <= v <= z+60 /\ (1457 < x -> v=z).
Proof.
 intros O A R0.
 assert (H:forall dx dz, push d x z dx dz -> dx=0 /\ 0<=dz<=30 /\ x<=1457).
 { intros dx dz (t&C&P). destruct (O _ _ _ A C) as [S Q].
   specialize (P S). tauto. }
 destruct R0 as [[U V]|[(a&b&P&U&V)|(a&b&c&e&P&Q&U&V)]].
 - subst. intuition lra.
 - specialize (H _ _ P). intuition lra.
 - pose proof (H _ _ P). pose proof (H _ _ Q). intuition lra.
Qed.
Definition zone x z := 1478 <= x <= 1481 /\ -2787 <= z <= -2785.
Lemma clean d x z u v : only_end d -> zone x z -> resolve d x z u v ->
 u=x /\ v=z.
Proof.
 intros O A R0. unfold zone in A.
 destruct (bounds d x z u v O ltac:(unfold area; lra) R0) as [H [_ K]].
 split; [exact H|apply K; lra].
Qed.

Definition aimed b s := if (T.slot b <? 2048)%Z
 then -420 <= real32 s <= -204 else 204 <= real32 s <= 420.

Lemma heading table i a c :
 scan 0 (F.dirs table) = true -> sector (Z.of_nat i) = true ->
 nth_error (F.dirs table) i = Some (Init_float32 a, Init_float32 c) ->
 finite32 c ->
 T.signed (Z.of_nat i) a <= -499/1000 /\ 0 <= T.signed (Z.of_nat i) c.
Proof.
 intros S W M C.
 pose proof (scanned _ _ _ _ S M ltac:(rewrite Z.add_0_l;exact W)) as J.
 rewrite Z.add_0_l in J. unfold verify in J.
 destruct (Rail1177.scaled a) as [m|] eqn:U; [|discriminate].
 rewrite andb_true_iff, Z.leb_le, negb_true_iff in J. destruct J as [X Z0].
 split.
 - rewrite (T.component _ _ _ U). apply IZR_le in X. rewrite !mult_IZR in X. lra.
 - destruct (exact_int 0 ltac:(lia)) as [H F0].
   unfold T.signed. destruct (Z.of_nat i <? 2048)%Z.
   + pose proof (F.no_lt _ _ F0 C Z0). lra.
   + pose proof (F.no_lt _ _ C F0 Z0). lra.
Qed.

Lemma grade_ok : finite32 grade /\ 995/1000 <= real32 grade <= 1.
Proof.
 split; [vm_compute;reflexivity|].
 assert (S:Rail1177.scaled grade = Some 66777304%Z) by (vm_compute;reflexivity).
 rewrite (Rail1177.scaled_exact _ _ S). lra.
Qed.

Lemma step_axis p a s :
 T11Ground.finite_position p -> finite32 a -> -1 <= real32 a <= 1 ->
 small_speed s ->
 let r := real32 (Rail1177.advance p grade a s) in
 -/1024 <= r-real32 p-real32 a*real32 grade*real32 s/4 <= /1024.
Proof.
 intros P A B0 V. destruct grade_ok as [F0 G].
 assert (Ax: Rail1177.axis p grade a s (Rail1177.advance p grade a s)).
 { unfold Rail1177.axis. split; [exact P|]. split; [exact F0|]. split; [lra|].
   split; [exact A|]. split; [exact B0|]. lra. }
 pose proof (Rail1177.error _ _ _ _ _ Ax V). lra.
Qed.

Definition direction table b a c :=
 nth_error (F.dirs table) (Z.to_nat (T.slot b)) =
 Some (Init_float32 a,Init_float32 c).

Lemma intended table j b a c s x z :
 scan 0 (F.dirs table) = true -> F.complete table = true ->
 SecondTurn.turns (-16384) j b -> west b -> aimed b s -> finite32 s ->
 direction table b a c ->
 finite32 x -> finite32 z -> zone (real32 x) (real32 z) ->
 let u := real32 (Rail1177.advance x grade a s) in
 let v := real32 (Rail1177.advance z grade c s) in
 1360 <= u < 1456 /\ -2788 <= v <= -2679.
Proof.
 intros S C H W V Fs D Fx Fz P. unfold direction in D.
 pose proof (sector_ok _ _ H W) as K.
 assert (B0: (0<=T.slot b)%Z).
 { unfold sector in K. rewrite orb_true_iff,!andb_true_iff,!Z.leb_le in K. lia. }
 destruct (F.entry_data F.road_boxes _ _ _ C (nth_error_In _ _ D)
   (or_introl eq_refl)) as [A [L _]].
 apply F.unit in A as [Fa U]. apply F.unit in L as [Fc Y].
 destruct (heading table (Z.to_nat (T.slot b)) a c S ltac:(rewrite Z2Nat.id by lia;exact K) D Fc) as [J Q].
 rewrite Z2Nat.id in J,Q by lia.
 unfold T.signed in J,Q. unfold aimed in V.
 assert (M:small_speed s).
 { split; [exact Fs|]. destruct (T.slot b <? 2048)%Z; lra. }
 unfold zone in P.
 assert (Xok:T11Ground.finite_position x) by (split; [exact Fx|lra]).
 assert (Zok:T11Ground.finite_position z) by (split; [exact Fz|lra]).
 pose proof (step_axis x a s Xok Fa U M) as X.
 pose proof (step_axis z c s Zok Fc Y M) as Z0.
 destruct grade_ok as [_ G].
 assert (R0:-420 <= real32 a * real32 s <= -204*(499/1000) /\
           0 <= real32 c * real32 s <= 420).
 { destruct (T.slot b <? 2048)%Z; split; nra. }
 assert (R1:-420 <= real32 a * real32 s * real32 grade <= -101 /\
           0 <= real32 c * real32 s * real32 grade <= 420) by (split;nra).
 lra.
Qed.

Definition loss d table := forall j b a c s x z x1 z1 x2 z2 ix iy iz,
 SecondTurn.turns (-16384) j b -> west b -> aimed b s -> finite32 s ->
 direction table b a c ->
 finite32 x -> finite32 z -> zone (real32 x) (real32 z) ->
 resolve d (real32 (Rail1177.advance x grade a s))
           (real32 (Rail1177.advance z grade c s)) x1 z1 ->
 resolve d x1 z1 x2 z2 ->
 ix <= x2 < ix+1 -> iz-1 < z2 <= iz ->
 x2 < 1456 /\ -2810 < iz < -1719 /\ ~ T.live d ix iy iz.
Lemma loss_ok d table :
 T.floors d = true -> only_end d -> scan 0 (F.dirs table) = true ->
 F.complete table = true -> loss d table.
Proof.
 intros F0 O S C j b a c s x z x1 z1 x2 z2 ix iy iz H W V Fs D Fx Fz Z0 R1 R2 I J.
 pose proof (intended _ _ _ _ _ _ _ _ S C H W V Fs D Fx Fz Z0) as P.
 destruct (bounds d (real32 (Rail1177.advance x grade a s)) (real32 (Rail1177.advance z grade c s)) x1 z1 O ltac:(unfold area;lra) R1) as [U [L _]].
 destruct (bounds d x1 z1 x2 z2 O ltac:(unfold area;lra) R2) as [U2 [L2 _]].
 split; [lra|]. split; [lra|]. intro T0.
 pose proof (T.support _ F0 _ _ _ T0 ltac:(lra) ltac:(lra)). lra.
Qed.

Definition result d table :=
 only_end d /\
 (forall x z u v, zone x z -> resolve d x z u v -> u=x /\ v=z) /\
 loss d table.
Lemma result_ok d table :
 survey d = true -> T.floors d = true -> scan 0 (F.dirs table) = true ->
 F.complete table = true -> result d table.
Proof.
 intros S F0 D C. pose proof (only_end_ok _ S) as O.
 split; [exact O|]. split; [intros; eapply clean; eauto|].
 exact (loss_ok _ _ F0 O D C).
Qed.
Definition boundary :=
 facts E.jp (gvar_init jp_math_util.v_gArctanTable) /\
 facts E.us (gvar_init us_math_util.v_gArctanTable) /\
 result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 exact (conj jp_facts (conj us_facts
   (conj (result_ok _ _ jp_survey T.jp_floors jp_scan F.jp_ok)
         (result_ok _ _ us_survey T.us_floors us_scan F.us_ok)))).
Qed.
End Rory890.
