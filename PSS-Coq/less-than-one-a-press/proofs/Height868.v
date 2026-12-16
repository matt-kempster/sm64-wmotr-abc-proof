(** Gaining height on the tunnel road and the separate height condition
    for 868. Every static face comes from the JP or US initializer. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes Events
  Floats Integers Maps Memory Values Smallstep.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving us_mario_actions_moving jp_surface_collision
  us_surface_collision jp_surface_load us_surface_load jp_mario_step us_mario_step.
From PSS.Proofs Require Import Source Mesh RailGate GroundSource EarlyGround Brake868 FastReset.
Import PSSMesh ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module Height868.
Module B := Brake868.
Module E := EarlyGround.
Module M := jp_mario.

(** Check the regular dry slide test in mario_floor_is_slippery. *)
Definition slide_test s :=
  match s with
  | Sifthenelse (Ebinop Oeq (Ebinop Oand (Etempvar terrain _)
       (Econst_int mask _) _) (Econst_int slide _) _)
       (Ssequence (Sset floor (Efield _ f _))
          (Ssequence (Sset tmp (Efield (Efield (Ederef (Etempvar floor' _) _) n _) axis _))
            (Sset _ (Ecast (Ebinop Olt (Etempvar tmp' _) (Econst_single k _) _) _)))) _ =>
      Int.eq mask (Int.repr 7) && Int.eq slide (Int.repr 6) &&
      Pos.eqb floor floor' && Pos.eqb f M._floor && Pos.eqb n M._normal &&
      Pos.eqb axis M._y && Pos.eqb tmp tmp' &&
      Int.eq (Float32.to_bits k) (Int.repr 1065350661)
  | _ => false end.

Definition slippery t :=
  Float32.cmp Clt (normal_y (normal t)) (word 1065350661).
Definition exceptions := [5;6;1109;1110].
Definition dry i t :=
  if existsb (Z.eqb i) exceptions then
    (3072 <=? B.low B.px t) && (B.high B.z t <=? -4095) && negb (slippery t)
  else slippery t.

(** One additional separating plane across the exit road. *)
Definition west p := 5*B.px p + 26*B.y p.
Definition local_gap t :=
  (B.high B.y t <=? 3113) || B.far 410 530 t ||
  (B.high west t + 26*410 + 5*530 <=? B.low west B.target).
Definition row data j :=
  let i := Z.of_nat j in
  match B.decode data i with
  | None => false
  | Some t => (B.y (normal t) <=? 0) ||
      (((B.high B.y t <=? 0) || dry i t) && ((i =? 185) || local_gap t))
  end.
Definition inventory data :=
  headers data && pair_at data (B.first 1126) 65 67 && forallb (row data) (seq 0 1126).
Lemma jp_ok : inventory E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_ok : inventory E.us = true. Proof. vm_compute. reflexivity. Qed.
Lemma rows data i t :
  inventory data = true -> 0 <= i < 1126 ->
  B.decode data i = Some t -> 0 < B.y (normal t) ->
  (0 < B.high B.y t -> dry i t = true) /\
  (i <> 185 -> local_gap t = true).
Proof.
  unfold inventory. rewrite andb_true_iff. intros [_ L] I T F.
  rewrite forallb_forall in L. specialize (L (Z.to_nat i) ltac:(apply in_seq;lia)).
  unfold row in L. rewrite Z2Nat.id in L by lia. rewrite T in L.
  rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!Z.leb_le,Z.eqb_eq in L.
  intuition lia.
Qed.

Local Open Scope R_scope.
Lemma across t a b c :
  B.value west t a b c = 5*B.value B.px t a b c + 26*B.value B.y t a b c.
Proof.
  destruct t as [[u v] w]. unfold B.value,E.mix,west. rewrite !plus_IZR,!mult_IZR. ring.
Qed.

Definition near t :=
  forall x1 y1 z1 x2 y2 z2,
    E.projected t x1 y1 z1 -> E.projected B.target x2 y2 z2 ->
    (x2-x1)*(x2-x1)+(z2-z1)*(z2-z1) < 530*530 ->
    410 <= y2-y1.

Lemma separate t : local_gap t = true -> near t.
Proof.
  intros H x1 y1 z1 x2 y2 z2 P Q N.
  destruct (Rle_lt_dec 410 (y2-y1)) as [A|A]; [exact A|].
  unfold local_gap in H. rewrite !orb_true_iff,!Z.leb_le in H.
  destruct H as [[L|L]|L].
  - destruct P as (a&b&c&D&F&G&S&X&Y&Z0).
    pose proof (proj2 (B.linear_bounds B.y t a b c D F G S)) as V.
    change (B.value B.y t a b c = y1) in Y. apply IZR_le in L.
    destruct Q as (r&s&h&J&K&O0&T&X'&Y'&Z').
    pose proof (proj1 (B.linear_bounds B.y B.target r s h J K O0 T)) as W.
    change (B.value B.y B.target r s h = y2) in Y'.
    change (3523 <= B.value B.y B.target r s h) in W. lra.
  - pose proof (B.from_pair 410%Z 530%Z _ _ _ _ _ _ _ L ltac:(lia) P Q ltac:(lra)) as V.
    unfold B.reach in V. lra.
  - destruct P as (a&b&c&D&F&G&S&X&Y&Z0).
    destruct Q as (r&s&h&J&K&O0&T&X'&Y'&Z').
    pose proof (proj2 (B.linear_bounds west t a b c D F G S)) as V.
    pose proof (proj1 (B.linear_bounds west B.target r s h J K O0 T)) as W.
    change (B.value B.px t a b c = x1) in X. change (B.value B.y t a b c = y1) in Y.
    change (B.value B.px B.target r s h = x2) in X'.
    change (B.value B.y B.target r s h = y2) in Y'.
    rewrite across,X,Y in V. rewrite across,X',Y' in W.
    apply IZR_le in L. rewrite !plus_IZR,!mult_IZR in L.
    assert (D0 : 530 <= x2-x1) by lra.
    assert (D1 : 530*530 <= (x2-x1)*(x2-x1)) by (apply Rmult_le_compat; lra).
    pose proof (Rle_0_sqr (z2-z1)) as S0. unfold Rsqr in S0. lra.
Qed.

Definition supports data :=
  forall i t, (0 <= i < 1126)%Z ->
  B.decode data i = Some t -> (0 < B.y (normal t))%Z ->
  ((0 < B.high B.y t)%Z -> dry i t = true) /\
  (i <> 185%Z -> near t).
Lemma inspect data : inventory data = true -> supports data.
Proof.
  intros H i t I T F. destruct (rows _ _ _ H I T F) as [D L].
  split; [exact D|intro N;exact (separate t (L N))].
Qed.

Definition guards :=
  occurs slide_test (fn_body M.f_mario_floor_is_slippery) &&
  occurs slide_test (fn_body us_mario.f_mario_floor_is_slippery).
Lemma guards_ok : guards = true. Proof. vm_compute. reflexivity. Qed.


Local Open Scope Z_scope.
Module S := jp_surface_collision.
Module L := jp_surface_load.

(** Extract the assignment that evaluates the plane in find_floor_from_list. *)
Fixpoint find_set (id : ident) (s : statement) : option statement :=
  match s with
  | Sset k _ => if Pos.eqb k id then Some s else None
  | Ssequence a b | Sloop a b | Sifthenelse _ a b =>
      match find_set id a with Some u => Some u | None => find_set id b end
  | _ => None end.
Definition clause :=
  Sset S._height
    (Ebinop Odiv
      (Eunop Oneg
        (Ebinop Oadd
          (Ebinop Oadd
            (Ebinop Omul (Etempvar S._x tint) (Etempvar S._nx tfloat) tfloat)
            (Ebinop Omul (Etempvar S._nz tfloat) (Etempvar S._z tint) tfloat) tfloat)
          (Etempvar S._oo tfloat) tfloat) tfloat)
      (Etempvar S._ny tfloat) tfloat).
Definition extract (f : function) := find_set S._height (fn_body f).
Lemma jp_height : extract S.f_find_floor_from_list = Some clause.
Proof. reflexivity. Qed.
Lemma us_height : extract us_surface_collision.f_find_floor_from_list = Some clause.
Proof. reflexivity. Qed.

Definition height x z nx ny nz oo :=
  Float32.div (Float32.neg (Float32.add
      (Float32.add (Float32.mul (single_int x) nx) (Float32.mul nz (single_int z))) oo)) ny.
Definition binds (le : temp_env) x z nx ny nz oo :=
  le ! S._x = Some (Vint (Int.repr x)) /\ le ! S._z = Some (Vint (Int.repr z)) /\
  le ! S._nx = Some (Vsingle nx) /\ le ! S._ny = Some (Vsingle ny) /\
  le ! S._nz = Some (Vsingle nz) /\ le ! S._oo = Some (Vsingle oo).
Definition execution f :=
  extract f = Some clause /\
  forall ge e le m x z nx ny nz oo, binds le x z nx ny nz oo ->
    exec_stmt function_entry2 ge e le m clause E0
      (PTree.set S._height (Vsingle (height x z nx ny nz oo)) le) m Out_normal.

Lemma execute f : extract f = Some clause -> execution f.
Proof.
  intro H. split; [exact H|]. intros ge e le m x z nx ny nz oo (X&Z0&A&D&C&O0).
  unfold clause,height. apply exec_Sset.
  eapply eval_Ebinop with (v2:=Vsingle ny)
    (v1:=Vsingle (Float32.neg (Float32.add
      (Float32.add (Float32.mul (single_int x) nx) (Float32.mul nz (single_int z))) oo)));
    [|apply eval_Etempvar;exact D|reflexivity].
  eapply eval_Eunop with (v1:=Vsingle (Float32.add
      (Float32.add (Float32.mul (single_int x) nx) (Float32.mul nz (single_int z))) oo));
    [|reflexivity].
  eapply eval_Ebinop with (v1:=Vsingle
    (Float32.add (Float32.mul (single_int x) nx) (Float32.mul nz (single_int z))))
    (v2:=Vsingle oo); [|apply eval_Etempvar;exact O0|reflexivity].
  eapply eval_Ebinop with (v1:=Vsingle (Float32.mul (single_int x) nx))
    (v2:=Vsingle (Float32.mul nz (single_int z))); [| |reflexivity].
  - eapply eval_Ebinop with (v1:=Vint (Int.repr x)) (v2:=Vsingle nx);
    [apply eval_Etempvar;exact X|apply eval_Etempvar;exact A|reflexivity].
  - eapply eval_Ebinop with (v1:=Vsingle nz) (v2:=Vint (Int.repr z));
    [apply eval_Etempvar;exact C|apply eval_Etempvar;exact Z0|reflexivity].
Qed.

Definition origin s :=
  match s with
  | Sassign (Efield _ fld _) (Eunop Oneg (Ebinop Oadd
      (Ebinop Oadd (Ebinop Omul (Etempvar a _) (Etempvar x _) _)
                   (Ebinop Omul (Etempvar b _) (Etempvar y _) _) _)
      (Ebinop Omul (Etempvar c _) (Etempvar z _) _) _) _) =>
      Pos.eqb fld L._originOffset && Pos.eqb a L._nx && Pos.eqb b L._ny && Pos.eqb c L._nz &&
      Pos.eqb x L._x1 && Pos.eqb y L._y1 && Pos.eqb z L._z1
  | _ => false end.
Definition grounded s :=
  match s with
  | Scall _ (Evar fn _) [Efield _ p _;_;Etempvar h _;_] =>
    Pos.eqb fn jp_mario_step._vec3f_set && Pos.eqb p jp_mario_step._pos &&
    Pos.eqb h jp_mario_step._floorHeight
  | _ => false end.
Definition wiring := ground_source &&
  occurs origin (fn_body L.f_read_surface_data) &&
  occurs origin (fn_body us_surface_load.f_read_surface_data) &&
  occurs grounded (fn_body jp_mario_step.f_perform_ground_quarter_step) &&
  occurs grounded (fn_body us_mario_step.f_perform_ground_quarter_step).
Lemma wiring_ok : wiring = true. Proof. vm_compute. reflexivity. Qed.

Definition sample t x z :=
  let '(a,b,c) := normal t in
  let sq := fun n => Float32.mul (single_int n) (single_int n) in
  let mag := Float32.sqrt (Float32.add (Float32.add (sq a) (sq b)) (sq c)) in
  let scale := Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single mag)) in
  let unit := fun n => Float32.mul (single_int n) scale in
  let '(u,v,w) := fst (fst t) in
  let dot := fun n k => Float32.mul (unit n) (single_int k) in
  let oo := Float32.neg (Float32.add (Float32.add (dot a u) (dot b v)) (dot c w)) in
  height x z (unit a) (unit b) (unit c) oo.

Definition reading data id x z bits :=
  match face data id with
  | Some t => E.inside x z t && Int.eq (Float32.to_bits (sample t x z)) (Int.repr bits)
  | None => false end.

Definition probes data :=
  reading data 1581 (-3983) 2317 1161554812 &&
  reading data 820 (-3967) 1716 1161594445 &&
  reading data 868 (-3983) 2317 1164884975 &&
  reading data 868 (-3967) 1716 1166099225 &&
  reading data 1580 (-3847) 2641 1161446655 &&
  reading data 1523 (-4773) 2465 1162068397.
Lemma jp_probes : probes E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_probes : probes E.us = true. Proof. vm_compute. reflexivity. Qed.

(** The seven road faces under the footprint, distinct from the rail
    tops. Take their exact plane heights over all real points common
    to the two projections, independent of the controller path. *)
Definition roads := [819;820;1519;1523;1571;1580;1581].
Definition road_shapes : list triangle :=
  [((-4896,3169,1954),(-3930,3011,1674),(-4701,3154,1481));
   ((-4896,3169,1954),(-3993,3011,2182),(-3930,3011,1674));
   ((-4896,3169,1954),(-5095,3185,2438),(-3993,3011,2182));
   ((-5095,3185,2438),(-4057,3011,2698),(-3993,3011,2182));
   ((-3930,3011,1674),(-3993,3011,2182),(-2731,2819,1675));
   ((-4057,3011,2698),(-2736,2817,2699),(-2731,2819,1675));
   ((-3993,3011,2182),(-4057,3011,2698),(-2731,2819,1675))].
Definition matched d := map (face d) roads = map (@Some triangle) road_shapes.
Lemma road_jp : matched E.jp. Proof. vm_compute. reflexivity. Qed.
Lemma road_us : matched E.us. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition under data x y z :=
  exists t upper, In (Some t) (map (face data) roads) /\
    E.projected t x y z /\ E.projected B.target x upper z.
Lemma road_band d : matched d ->
  forall x y z, under d x y z -> 300366/100 <= y <= 301735/100.
Proof.
  intros Match x y z (t&top&H&(a&b&c&A&B0&C&S0&X&Y&Z0)&(r&s&h&D&F&G&T&X'&Y'&Z')).
  unfold matched in Match. rewrite Match in H.
  apply in_map_iff in H as (t'&Eq&I). injection Eq as Eq. subst t'.
  cbn [B.target E.mix E.pz E.py fst snd] in X',Z'.
  cbn [road_shapes In] in I.
  destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    cbn [E.mix E.pz E.py fst snd] in X,Y,Z0; split; lra.
Qed.
Definition spread d :=
  forall x1 y1 z1 x2 y2 z2, under d x1 y1 z1 -> under d x2 y2 z2 ->
    y2-y1 <= 1369/100.
Lemma width d : matched d -> spread d.
Proof.
  intros H x1 y1 z1 x2 y2 z2 P Q. pose proof (road_band d H _ _ _ P).
  pose proof (road_band d H _ _ _ Q). lra.
Qed.

(** Construct the local inputs to the assignment, independent of
    whether the engine selects this triangle on any playthrough. *)
Definition locals x z nx ny nz oo :=
  PTree.set S._x (Vint (Int.repr x)) (PTree.set S._z (Vint (Int.repr z))
   (PTree.set S._nx (Vsingle nx) (PTree.set S._ny (Vsingle ny)
     (PTree.set S._nz (Vsingle nz) (PTree.set S._oo (Vsingle oo) (PTree.empty val)))))).
Definition at_query f d id x z out :=
  exists t, face d id = Some t /\ E.inside x z t = true /\ sample t x z = out /\
  exists le, forall ge e m, extract f = Some clause /\
    exec_stmt function_entry2 ge e le m clause E0 (PTree.set S._height (Vsingle out) le) m Out_normal.
Lemma reading_runs f d id x z bits : execution f -> reading d id x z bits = true ->
  at_query f d id x z (word bits).
Proof.
  intros [H Exec] L0. unfold reading in L0. destruct (face d id) as [t|] eqn:R0; [|discriminate].
  rewrite andb_true_iff in L0. destruct L0 as [I V].
  assert (W : sample t x z = word bits).
  { apply Int.same_if_eq in V. unfold word. rewrite <- V. symmetry. apply Float32.of_to_bits. }
  exists t. split; [exact R0|]. split; [exact I|]. split; [exact W|].
  rewrite <- W. unfold sample. destruct (normal t) as [[a b] c]. destruct (fst (fst t)) as [[u v] w].
  match goal with
  | |- context [height _ _ ?nx ?ny ?nz ?oo] => exists (locals x z nx ny nz oo)
  end.
  intros ge e m. split; [exact H|]. apply Exec. unfold binds,locals. repeat split; reflexivity.
Qed.

Definition gains f d :=
  exists a b c h,
    at_query f d 1581 (-3983)%Z 2317 a /\ at_query f d 820 (-3967)%Z 1716 b /\
    at_query f d 1580 (-3847)%Z 2641 c /\ at_query f d 1523 (-4773)%Z 2465 h /\
    real32 b-real32 a = 39633/4096 /\ real32 h-real32 c = 621742/4096.
Lemma rises f d : execution f -> probes d = true -> gains f d.
Proof.
  intros E0' H. unfold probes in H. rewrite !andb_true_iff in H.
  destruct H as [[[[[A B0] _] _] C] D].
  exists (word 1161554812), (word 1161594445), (word 1161446655), (word 1162068397).
  refine (conj (reading_runs _ _ _ _ _ _ E0' A) (conj (reading_runs _ _ _ _ _ _ E0' B0)
          (conj (reading_runs _ _ _ _ _ _ E0' C) (conj (reading_runs _ _ _ _ _ _ E0' D) _)))).
  change (12355149 * /4096 - 12315516 * /4096 = 39633/4096 /\
          12829101 * /4096 - 12207359 * /4096 = 621742/4096). split; lra.
Qed.

(** On the two braking paths that bypass the walking normal test,
    execute the first guard from the true function body up to the
    earlier call to set_mario_action. Includes every other input bit. *)
Module F := FastReset.
Module J := jp_mario_actions_moving.
Definition above := Int.repr 8.
Definition test tmp :=
  Ebinop Oand (Etempvar tmp tushort) (Econst_int above tint) tint.
Definition choose tmp ret code :=
  Ssequence (Sset tmp F.input)
    (Sifthenelse (test tmp)
      (Ssequence
         (Scall (Some ret)
             (Evar J._set_mario_action (Tfunction [F.ptr;tuint;tuint] tuint cc_default))
             [F.mario; Econst_int (Int.repr code) tint; Econst_int Int.zero tint])
         (Sreturn (Some (Etempvar ret tuint)))) Sskip).

Lemma masked raw : Int.and (Int.or raw above) above = above.
Proof.
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and, Int.bits_or by assumption.
  destruct (Int.testbit above i), (Int.testbit raw i);reflexivity.
Qed.

Definition earlier f code :=
  exists tmp ret tail,
  fn_body f = Ssequence (choose tmp ret code) tail /\
  occurs (F.changes_to 67109957) tail = true /\
  forall ge le m b raw k,
    F.layout ge -> le ! J._m = Some (Vptr b Ptrofs.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint (Int.or raw above)) ->
    @Smallstep.star _ _ Clight.step2 ge
      (State f (fn_body f) k empty_env le m) E0
      (State f
         (Scall (Some ret)
           (Evar J._set_mario_action (Tfunction [F.ptr;tuint;tuint] tuint cc_default))
           [F.mario; Econst_int (Int.repr code) tint; Econst_int Int.zero tint])
         (Kseq (Sreturn (Some (Etempvar ret tuint))) (Kseq tail k))
         empty_env (PTree.set tmp (Vint (Int.or raw above)) le) m).

Lemma first_guard f code tmp ret tail :
  fn_body f = Ssequence (choose tmp ret code) tail ->
  occurs (F.changes_to 67109957) tail = true -> earlier f code.
Proof.
  intros H T. exists tmp,ret,tail. split; [exact H|]. split; [exact T|].
  intros ge le m b raw k L P V. rewrite H. unfold choose.
  eapply star_left; [apply step_seq| |reflexivity].
  eapply star_left; [apply step_seq| |reflexivity].
  eapply star_left; [apply step_set; eapply F.read_input; eassumption| |reflexivity].
  eapply star_left; [apply step_skip_seq| |reflexivity].
  eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint above) (b:=true).
    + unfold test. eapply eval_Ebinop with (v1:=Vint (Int.or raw above)) (v2:=Vint above).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * change (Some (Vint (Int.and (Int.or raw above) above)) = Some (Vint above)).
        now rewrite masked.
    + reflexivity.
  - eapply star_left; [apply step_seq|apply star_refl|reflexivity].
  - reflexivity.
Qed.

Definition paths :=
  earlier J.f_act_turning_around 80 /\ earlier us_mario_actions_moving.f_act_turning_around 80 /\
  earlier J.f_act_crouch_slide 8651858 /\ earlier us_mario_actions_moving.f_act_crouch_slide 8651858.
Lemma paths_ok : paths.
Proof.
  unfold paths. split; [|split;[|split]].
  all: eapply first_guard; [reflexivity|vm_compute;reflexivity].
Qed.


(** The slide update sets vertical velocity to zero. The separate
    position store in the ground quarter can still gain height. *)
Definition zero_y s :=
  match s with
  | Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar m _) _) v _)
                          (Econst_int idx _) _) _) (Econst_single k _) =>
      Pos.eqb m J._m && Pos.eqb v J._vel && Int.eq idx Int.one &&
      Int.eq (Float32.to_bits k) Int.zero
  | _ => false end.
Definition slide_stores :=
  occurs zero_y (fn_body J.f_update_sliding_angle) &&
  occurs zero_y (fn_body us_mario_actions_moving.f_update_sliding_angle).
Lemma stores_ok : slide_stores = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
(** The 78-unit floor test plus two units of slack on the projected
    heights. No claim that a vertical impulse can actually be obtained. *)
Definition required_lift d :=
  (forall i t x y z X Y Z0 q,
     (0 <= i < 1126)%Z -> i <> 185%Z ->
     B.decode d i = Some t -> (0 < B.y (normal t))%Z ->
     E.projected t x y z -> E.projected B.target X Y Z0 ->
     (X-x)*(X-x)+(Z0-z)*(Z0-z) < 530*530 ->
     Y <= q+80 -> 330 <= q-y) /\
  (forall x y z X Y Z0 q,
     under d x y z -> E.projected B.target X Y Z0 ->
     Y <= q+80 -> 42565/100 <= q-y).
Lemma lift d : supports d -> matched d -> required_lift d.
Proof.
  intros H R0. split.
  - intros i t x y z X Y Z0 q I N T F P Q D L.
    pose proof (proj2 (H _ _ I T F) N _ _ _ _ _ _ P Q D). lra.
  - intros x y z X Y Z0 q U (a&b&c&A&D&C&T&G&K&Z1) L0.
    pose proof (road_band _ R0 _ _ _ U).
    pose proof (proj1 (B.linear_bounds B.y B.target a b c A D C T)) as L1.
    change (B.value B.y B.target a b c = Y) in K. rewrite K in L1.
    change (3523 <= Y) in L1. lra.
Qed.

Definition boundary := slide_stores = true /\ required_lift E.jp /\ required_lift E.us /\
  paths /\ guards = true /\ supports E.jp /\ supports E.us /\
  execution S.f_find_floor_from_list /\ execution us_surface_collision.f_find_floor_from_list /\
  wiring = true /\ probes E.jp = true /\ probes E.us = true /\
  spread E.jp /\ spread E.us /\ gains S.f_find_floor_from_list E.jp /\
  gains us_surface_collision.f_find_floor_from_list E.us.
Theorem checked : boundary.
Proof.
  pose proof (execute _ jp_height) as J. pose proof (execute _ us_height) as U.
  unfold boundary. split; [exact stores_ok|].
  split; [exact (lift _ (inspect _ jp_ok) road_jp)|].
  split; [exact (lift _ (inspect _ us_ok) road_us)|].
  split; [exact paths_ok|].
  exact (conj guards_ok (conj (inspect _ jp_ok) (conj (inspect _ us_ok)
    (conj J (conj U (conj wiring_ok (conj jp_probes (conj us_probes
     (conj (width _ road_jp) (conj (width _ road_us)
      (conj (rises _ _ J jp_probes) (rises _ _ U us_probes)))))))))))).
Qed.
End Height868.
