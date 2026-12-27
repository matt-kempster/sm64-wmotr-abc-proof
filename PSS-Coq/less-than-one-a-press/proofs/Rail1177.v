(** The last uninterrupted ground quarters before four positive PSS arrivals.
    The discrete search runs backwards. Bounds are integer multiples of 1/8192,
    including the negative Z coordinate. Speed endpoints use 1/32768 units.
    We check floor probes on the generated mesh, without assuming their IDs. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed FloorWindow GroundSource
  GroundSpeed FrontData InsideRail SlideSpeed T11Ground T11Facing Before1190.
Import PSSMesh ListNotations.
Module Rail1177.
Local Open Scope Z_scope.

Definition interval := (Z * Z)%type.
Definition box := (interval * interval)%type.
Record aim := Aim { yaw : Z; speed : interval; region : box; count : nat }.
Definition a79 := Aim (-13952) (10343301,10345349)
  ((10599262,10603358),(-46606504,-46602408)) 9.
Definition a74 := Aim (-14000) (10364477,10366526)
  ((9992929,9997026),(-46432093,-46427996)) 10.
Definition a04 := Aim (-13562) (11338342,11340391)
  ((10864058,10868154),(-46804224,-46800128)) 8.
(** The direct-14485 assisted endpoint. All 16 yaws -14032 through
    -14017 share one table entry. This tests access, not the pickup. *)
Definition direct14485 := Aim (-14032) (10372914,10374962)
  ((10004659,10008755),(-46426324,-46422228)) 10.

(** Exact conversion for the binades used by these sines, cosines and grades.
    Reject anything outside the supported exponent range. *)
Definition scaled (v : float32) : option Z :=
  match v with
  | B754_finite _ _ s m e _ =>
    let i := if s then Z.neg m else Z.pos m in
    if e =? -24 then Some (i*4) else if e =? -25 then Some (i*2)
    else if e =? -26 then Some i else if e =? -23 then Some (i*8) else None
  | _ => None
  end.

Lemma scaled_exact f n : scaled f = Some n ->
  real32 f = (IZR n / 67108864)%R.
Proof.
  destruct f as [| | |s m e H]; try discriminate.
  unfold scaled.
  repeat match goal with
  | |- context [if ?e =? ?k then _ else _] =>
    destruct (e =? k) eqn:E; [apply Z.eqb_eq in E; subst e | clear E]
  end; try discriminate; intro K; inversion K; subst n;
    destruct s; try rewrite mult_IZR; try rewrite neg_IZR;
    cbn [real32 B2R]; unfold F2R; cbn [Fnum Fexp];
    unfold SpecFloat.cond_Zopp; cbn [Z.opp];
    first [change (bpow radix2 (-24)) with (/16777216)%R
          | idtac];
    repeat match goal with
    | |- context [bpow radix2 (-25)] => change (bpow radix2 (-25)) with (/33554432)%R
    | |- context [bpow radix2 (-26)] => change (bpow radix2 (-26)) with (/67108864)%R
    | |- context [bpow radix2 (-23)] => change (bpow radix2 (-23)) with (/8388608)%R
    end; field.
Qed.

Definition local (t : triangle) :=
  let '((a,b,c),(d,e,f),(g,h,i)) := t in
  (0 <? snd (fst (normal t))) &&
  (Z.min a (Z.min d g) <=? 2150) && (1100 <=? Z.max a (Z.max d g)) &&
  (Z.min b (Z.min e h) <=? -1900) && (-2700 <=? Z.max b (Z.max e h)) &&
  (Z.min c (Z.min f i) <=? -5500) && (-6000 <=? Z.max c (Z.max f i)).
Definition faces d := filter local (flat_map (InsideRail.at_index d) InsideRail.all_offsets).
Definition scale := 8192.
Definition unit := 67108864.
Definition denom := 16 * unit * unit.
Definition srange a q :=
  let n := 32768 * (q/4) in (fst (speed a)+n,snd (speed a)+n).
Definition back (p : interval) (r : interval) (d g : Z) :=
  let l := d*g*fst r in let h := d*g*snd r in
  (fst p - Z.max l h / denom - 9, snd p - Z.min l h / denom + 8).
Definition range (p : interval) :=
  let i := fst p / scale in let j := snd p / scale in
  map (fun k => i + Z.of_nat k) (seq 0 (Z.to_nat (j-i+1))).
Definition mirror (p : interval) := (-snd p,-fst p).
Definition probes (b : box) (t : triangle) :=
  filter (fun p => Before1190.in_floor t (fst p) (snd p))
    (list_prod (range (fst b)) (map Z.opp (range (mirror (snd b))))).
Definition grade t := normal_y (normal t).
Definition dir table a :=
  nth_error (T11Facing.dirs table) (Z.to_nat ((65536+yaw a)/16)).

Definition height t p := Before1190.height_at t (fst p) (snd p).
Definition rail : triangle := ((2085,-2129,-5586),(2180,-2129,-5624),(1757,-2170,-6338)).
Definition deck : triangle := ((2085,-2231,-5586),(1683,-2272,-6267),(1388,-2325,-5988)).
Definition tri_eq (x y : triangle) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition minimum a :=
  word (if yaw a =? -13952 then 1121502016
        else if yaw a =? -14000 then 1121491744
        else if yaw a =? -14032 then 1121469152 else 1121033664).
Definition guard t p u r :=
  Float32.cmp Cgt (height t p) (Float32.add (height u r) (single_int 100)).
Definition drops a t p u r :=
  let hi := height t p in let lo := height u r in
  guard t p u r &&
  (if tri_eq t rail then true else false) &&
  (if tri_eq u deck then true else false) &&
  Float32.cmp Cge (Float32.sub hi lo) (minimum a).
Definition backwards a q dx dz b g :=
  (back (fst b) (srange a q) dx g, back (snd b) (srange a q) dz g).

(** Each predecessor has to be on a projected floor, including at the
    start of the segment. Only the last two sets of probes need heights. *)
Definition test_pair := triangle -> (Z * Z)%type -> triangle -> (Z * Z)%type -> bool.
Fixpoint reject_for (accept : test_pair) (fs : list triangle) a dx dz (k : nat) q b (u : triangle) :=
  match k with
  | O => false
  | S n =>
    forallb (fun t =>
      match scaled (grade t) with
      | None => false
      | Some g =>
        let old := backwards a q dx dz b g in
        match probes old t with
        | [] => true
        | ps => match n with
          | O => forallb (fun p => forallb (accept t p u) (probes b u)) ps
          | S _ => reject_for accept fs a dx dz n (q+1) old t
          end
        end
      end) fs
  end.

Definition reject fs a := reject_for (drops a) fs a.
Definition verify fs table a :=
  match dir table a with
  | Some (Init_float32 x, Init_float32 z) =>
    match scaled x, scaled z with
    | Some dx, Some dz => reject fs a dx dz (count a) 0 (region a)
                               ((0,0,0),(0,0,0),(0,0,0))
    | _,_ => false
    end
  | _ => false
  end.
Definition batch d table :=
  let fs := faces d in
  (Z.of_nat (length fs), map (verify fs table) [a79;a74;a04;direct14485]).
Local Open Scope R_scope.

Definition within (p : interval) x :=
  IZR (fst p) <= 8192*x <= IZR (snd p).
Definition inside (b : box) x z :=
  within (fst b) (real32 x) /\ within (snd b) (real32 z).
Definition query (v : R) (i : Z) := IZR i <= v < IZR i + 1.
Definition support t x z (p : Z * Z) :=
  query (real32 x) (fst p) /\ query (-real32 z) (- snd p)%Z /\
  Before1190.in_floor t (fst p) (snd p) = true.
Definition allowed (r : interval) v :=
  small_speed v /\ IZR (fst r) <= 32768*real32 v <= IZR (snd r).

Lemma quotient n d : (0 < d)%Z ->
  IZR (n/d) * IZR d <= IZR n < (IZR (n/d) + 1) * IZR d.
Proof.
  intro H. rewrite <- plus_IZR, <- !mult_IZR.
  pose proof (Z.div_mod n d ltac:(lia)).
  pose proof (Z.mod_pos_bound n d H). split; [apply IZR_le|apply IZR_lt]; nia.
Qed.

Lemma in_range b v i : within b v -> query v i -> In i (range b).
Proof.
  unfold within, query, range, scale. intros B Q.
  assert (I : (fst b / 8192 <= i <= snd b / 8192)%Z).
  { pose proof (quotient (fst b) 8192 ltac:(lia)).
    pose proof (quotient (snd b) 8192 ltac:(lia)).
    assert (IZR (fst b / 8192) < IZR (i+1)) by (rewrite plus_IZR; lra).
    assert (IZR i < IZR (snd b / 8192 + 1)) by (rewrite plus_IZR; lra).
    apply lt_IZR in H1. apply lt_IZR in H2. lia. }
  apply in_map_iff. exists (Z.to_nat (i-fst b/8192)). split; [lia|].
  apply in_seq. lia.
Qed.

Lemma covers b t x z p : inside b x z -> support t x z p ->
  In p (probes b t).
Proof.
  intros [X Zs] [A [B C]]. unfold probes. apply filter_In. split; [|exact C].
  destruct p as [i j]. apply in_prod.
  - exact (in_range _ _ _ X A).
  - apply in_map_iff. exists (-j)%Z. split; [lia|].
    apply (in_range _ (- real32 z)); [|exact B].
    unfold within,mirror in *. cbn [fst snd]. rewrite !opp_IZR. lra.
Qed.

(** Reproduce the binary32 arithmetic of one component, including
    the game table lookup, multiply by forward speed, division, grade
    and addition. Leave 1/4096 of extra room for net horizontal correction. *)
Definition advance p g a v := Float32.add p
  (Float32.mul g (Float32.div (Float32.mul a v) (single_int 4))).
Definition axis p g a v w :=
  T11Ground.finite_position p /\ finite32 g /\ 0 <= real32 g <= 1 /\
  finite32 a /\ -1 <= real32 a <= 1 /\
  - /4096 <= real32 w - real32 (advance p g a v) <= /4096.

Lemma error p g a v w : axis p g a v w -> small_speed v ->
  -8 <= 8192 * (real32 w - real32 p - real32 a * real32 g * real32 v / 4) <= 8.
Proof.
  intros [[Fp P] [Fg [G [Fa [A W]]]]] [Fv V].
  destruct (T11Ground.mul13 a v Fa Fv ltac:(nra)) as [Fu [_ U]].
  destruct (quarter _ Fu) as [Fq [Q _]].
  pose proof (T11Ground.round8 (real32 (Float32.mul a v)/4) ltac:(nra)) as D.
  rewrite <- Q in D.
  assert (B : -130 <= real32 (Float32.div (Float32.mul a v) (single_int 4)) <= 130)
    by nra.
  destruct (T11Ground.mul13 g (Float32.div (Float32.mul a v) (single_int 4))
    Fg Fq ltac:(nra)) as [Ft [T _]].
  pose proof (T11Ground.round8 (real32 g * real32 (Float32.div (Float32.mul a v)
    (single_int 4))) ltac:(nra)) as Y. rewrite <- T in Y.
  unfold advance in W.
  destruct (T11Ground.plus13 p _ Fp Ft ltac:(nra)) as [_ [_ R]].
  assert (H : - /65536 - /8192 <= real32 (Float32.div (Float32.mul a v) (single_int 4))
                 - real32 a * real32 v / 4 <= /65536 + /8192) by lra.
  destruct H as [L K].
  apply Rmult_le_compat_l with (r := real32 g) in L, K; lra.
Qed.

Lemma span r d g v :
  IZR (fst r) <= 32768*v <= IZR (snd r) ->
  IZR (Z.min (d*g*fst r) (d*g*snd r)) <= IZR d * IZR g * (32768*v) <=
  IZR (Z.max (d*g*fst r) (d*g*snd r)).
Proof.
  intro H.
  pose proof (Z.le_min_l (d*g*fst r) (d*g*snd r)) as L.
  pose proof (Z.le_min_r (d*g*fst r) (d*g*snd r)) as M.
  pose proof (Z.le_max_l (d*g*fst r) (d*g*snd r)) as U.
  pose proof (Z.le_max_r (d*g*fst r) (d*g*snd r)) as W.
  apply IZR_le in L,M,U,W. rewrite !mult_IZR in L,M,U,W.
  destruct (Rle_dec 0 (IZR d*IZR g)); nra.
Qed.

Lemma enclosure b r d g p h a v w : within b (real32 w) ->
  scaled a = Some d -> scaled h = Some g -> axis p h a v w ->
  allowed r v -> within (back b r d g) (real32 p).
Proof.
  intros B A G M [V S].
  pose proof (error _ _ _ _ _ M V) as E.
  rewrite (scaled_exact _ _ A),(scaled_exact _ _ G) in E.
  pose proof (span r d g _ S) as L.
  pose proof (quotient (Z.min (d*g*fst r) (d*g*snd r)) denom ltac:(unfold denom,unit; lia)).
  pose proof (quotient (Z.max (d*g*fst r) (d*g*snd r)) denom ltac:(unfold denom,unit; lia)).
  unfold within in *. unfold back. cbn [fst snd].
  rewrite !plus_IZR, !minus_IZR. change (IZR denom) with 72057594037927936 in *.
  lra.
Qed.

(** A possible ground suffix in reverse order. Each old support is
    chosen freely from the local mesh. It must pass the integer query.
    The oldest quarter cannot complete if the drop guard fires. *)
Definition observation := triangle -> (Z * Z)%type -> triangle -> (Z * Z)%type -> Prop.
Fixpoint suffix (stop : observation) fs a ax az (k : nat) (q : Z) x z (u : triangle) : Prop :=
  match k with
  | O => True
  | S n => exists t p i j v,
    In t fs /\ support t i j p /\ allowed (srange a q) v /\
    axis i (grade t) ax v x /\ axis j (grade t) az v z /\
    match n with
    | O => exists r, support u x z r /\ stop t p u r
    | S _ => suffix stop fs a ax az n (q+1)%Z i j t
    end
  end.

Lemma sound_for (accept : test_pair) fs a ax az dx dz (stop : observation) :
  (forall t p u r, accept t p u r = true -> ~ stop t p u r) ->
  scaled ax = Some dx -> scaled az = Some dz ->
  forall k q b u x z, reject_for accept fs a dx dz k q b u = true ->
  inside b x z -> ~ suffix stop fs a ax az k q x z u.
Proof.
  intros Bad A D k. induction k as [|n IH]; intros q b u x z Check I H.
  - discriminate.
  - cbn [reject_for] in Check. cbn [suffix] in H.
    destruct H as [t [p [i [j [v [T [P [V [X [Zs L]]]]]]]]]].
    rewrite forallb_forall in Check. specialize (Check _ T).
    destruct (scaled (grade t)) as [g|] eqn:G; [|discriminate].
    set (prior := backwards a q dx dz b g) in *.
    assert (Old : inside prior i j).
    { split.
      - exact (enclosure _ _ _ _ _ _ _ _ _ (proj1 I) A G X V).
      - exact (enclosure _ _ _ _ _ _ _ _ _ (proj2 I) D G Zs V). }
    pose proof (covers _ _ _ _ _ Old P) as U.
    destruct (probes prior t) as [|h rest]; [contradiction|].
    destruct n as [|m].
    + destruct L as [r [R Guard]]. cbn beta iota zeta in Check.
      rewrite forallb_forall in Check. specialize (Check _ U).
      rewrite forallb_forall in Check. specialize (Check _ (covers _ _ _ _ _ I R)).
      exact (Bad _ _ _ _ Check Guard).
    + exact (IH _ _ _ _ _ Check Old L).
Qed.

Definition distinct d :=
  face d 1177 = Some rail /\ face d 1507 = Some deck /\
  length (faces d) = 17%nat.
Definition ground : observation := fun t p u r => guard t p u r = false.
Definition other a : observation := fun t p u r =>
  ~ (t = rail /\ u = deck /\ guard t p u r = true /\
     Float32.cmp Cge (Float32.sub (height t p) (height u r)) (minimum a) = true).

(** Any candidate with the specified final position and direction bin
    either cannot supply all predecessor queries, or must traverse the
    exact rail/deck pair with the indicated minimum binary32 drop. *)
Definition excluded d table a (test : observation) :=
  forall ax az, dir table a = Some (Init_float32 ax, Init_float32 az) ->
  forall x z, inside (region a) x z ->
  ~ suffix test (faces d) a ax az (count a) 0%Z x z ((0,0,0),(0,0,0),(0,0,0))%Z.
Definition restriction d table a :=
  excluded d table a ground /\ excluded d table a (other a).

Lemma restrict d table a :
  verify (faces d) table a = true -> restriction d table a.
Proof.
  unfold verify. intro H.
  assert (K : forall (test : observation),
    (forall t p u r, drops a t p u r = true -> ~ test t p u r) ->
    excluded d table a test).
  { intros test N ax az E x z I. rewrite E in H.
    destruct (scaled ax) as [dx|] eqn:X; [|discriminate].
    destruct (scaled az) as [dz|] eqn:Zs; [|discriminate].
    exact (sound_for (drops a) _ _ _ _ _ _ test N X Zs _ _ _ _ _ _ H I). }
  split; apply K; intros t p u r C G;
    unfold drops in C; repeat rewrite andb_true_iff in C;
    destruct C as [[[Guard T] U] L].
  - unfold ground in G. congruence.
  - apply G. destruct (tri_eq t rail); [|discriminate].
    destruct (tri_eq u deck); [|discriminate]. auto.
Qed.

Definition edition d table := distinct d /\
  restriction d table a79 /\ restriction d table a74 /\ restriction d table a04 /\
  restriction d table direct14485.
Lemma confirm d table : distinct d ->
  batch d table = (17,[true;true;true;true])%Z -> edition d table.
Proof.
  intros D B. unfold batch in B. cbn [map] in B.
  injection B as _ A C F G. split; [exact D|].
  exact (conj (restrict d table a79 A)
           (conj (restrict d table a74 C)
             (conj (restrict d table a04 F) (restrict d table direct14485 G)))).
Qed.

Definition boundary :=
  ground_source = true /\ T11Facing.code = true /\
  Before1190.US.drop = true /\ Before1190.JP.drop = true /\
  Before1190.US.height = true /\ Before1190.JP.height = true /\
  real32 (minimum a79) = 443930 / 4096 /\
  real32 (minimum a74) = 443609 / 4096 /\
  real32 (minimum a04) = 429294 / 4096 /\
  real32 (minimum direct14485) = 442903 / 4096 /\
  edition InsideRail.us T11Facing.us /\ edition InsideRail.jp T11Facing.jp.

Theorem checked : boundary.
Proof.
  split; [exact ground_source_checked|]. split; [exact T11Facing.code_ok|].
  do 4 (split; [vm_compute;reflexivity|]).
  split; [change (14205760 * /131072 = 443930 / 4096); field|].
  split; [change (14195488 * /131072 = 443609 / 4096); field|].
  split; [change (13737408 * /131072 = 429294 / 4096); field|].
  split; [change (14172896 * /131072 = 442903 / 4096); field|].
  split; apply confirm; [unfold distinct; repeat split| |unfold distinct; repeat split|];
    vm_compute; reflexivity.
Qed.
End Rail1177.
