(** BBMaths' target. Fixed horizontal coordinates from the press through
    pickup. The Clight checks identify local expressions, not execution
    of the object scheduler. See docs/box-star.md for the clock premise. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers IEEE754_extra.
From LessThanOneAPress.Generated Require jp_behavior_actions jp_behavior_data
  jp_mario_actions_airborne jp_object_collision
  us_behavior_actions us_behavior_data us_mario_actions_airborne us_object_collision.
From PSS.Proofs Require Import Source RailGate T11Ground.
Import ListNotations.
Module BoxStar.
Local Open Scope Z_scope.
Definition hitbox kind offset radius height (data:list init_data) :=
 match data with
 | [Init_int32 k;Init_int8 o;_;_;_;Init_int16 r;Init_int16 h;_;_] =>
   Int.eq k (Int.repr kind) && Int.eq o (Int.repr offset) &&
   Int.eq r (Int.repr radius) && Int.eq h (Int.repr height)
 | _=>false end.
Definition mario (data:list init_data) :=
 match data with
 | _::_::_::_::Init_int32 op::Init_int32 rh::_ =>
   Int.eq op (Int.repr 587202560) && Int.eq rh (Int.repr (37*65536+160))
 | _=>false end.
Definition child id (data:list init_data) :=
 match skipn 40 data with
 | Init_int8 kind::Init_int8 index::_::_::Init_addrof f _::_ =>
   Int.eq kind (Int.repr 8) && Int.eq index Int.zero && Pos.eqb id f
 | _ => false end.
Definition command data :=
 match nth_error data 2 with
 | Some (Init_int32 v)=> Int.eq v (Int.repr 271515649)
 | _=>false end.
Definition scaled scale s :=
 match s with
 | Scall None (Evar f _) [Econst_single k _] =>
    Pos.eqb scale f && Int.eq (Float32.to_bits k) (Int.repr 1073741824)
 | _=>false end.
Definition offset timer out s :=
 match s with
 | Ssequence (Sset a (Efield _ t _))
     (Sset b (Ecast (Ebinop Osub (Econst_int u _)
       (Ebinop Omul (Econst_int v _) (Etempvar c _) _) _) _)) =>
    Pos.eqb t timer && Pos.eqb b out && Pos.eqb a c &&
    Int.eq u (Int.repr 20) && Int.eq v (Int.repr 2)
 | _=>false end.
Definition timer_test timer s :=
 match s with
 | Ssequence (Sset a (Efield _ t _))
   (Sifthenelse (Ebinop Olt (Etempvar b _) (Econst_int k _) _) _ _) =>
    Pos.eqb a b && Pos.eqb timer t && Int.eq k (Int.repr 10)
 | _=>false end.
Definition norm root x z s :=
 match s with
 | Scall _ (Evar f _) [Ebinop Oadd
       (Ebinop Omul (Etempvar a _) (Etempvar b _) _)
       (Ebinop Omul (Etempvar c _) (Etempvar d _) _) _] =>
     Pos.eqb root f && Pos.eqb a x && Pos.eqb b x && Pos.eqb c z && Pos.eqb d z
 | _=>false end.
Definition test (op:binary_operation) x z s :=
 match s with
 | Sifthenelse (Ebinop o (Etempvar a _) (Etempvar b _) _) _ _ =>
    (match op,o with Ogt,Ogt | Olt,Olt => true | _,_=>false end)
    && Pos.eqb a x && Pos.eqb b z
 | _=>false end.

Module JP.
Module B := jp_behavior_actions.
Module D := jp_behavior_data.
Module M := jp_mario_actions_airborne.
Module O := jp_object_collision.
Definition code :=
 hitbox 512 5 40 30 (gvar_init B.v_sExclamationBoxHitbox) &&
 hitbox 4096 0 80 50 (gvar_init B.v_sSparkleSpawnStarHitbox) &&
 child B._bhvSpawnedStar (gvar_init B.v_sExclamationBoxContents) &&
 command (gvar_init D.v_bhvSpawnedStar) && mario (gvar_init D.v_bhvMario) &&
 occurs (scaled B._cur_obj_scale) (fn_body B.f_bhv_exclamation_box_loop) &&
 occurs (offset M._actionTimer M._yOffset) (fn_body M.f_act_ground_pound) &&
 occurs (timer_test M._actionTimer) (fn_body M.f_act_ground_pound) &&
 occurs (norm O._sqrtf O._dx O._dz) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Ogt O._collisionRadius O._distance) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Ogt O._sp3C O._sp1C) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Olt O._sp20 O._sp38) (fn_body O.f_detect_object_hitbox_overlap).
Lemma verified : code=true.
Proof. vm_compute. reflexivity. Qed.
End JP.

Module US.
Module B := us_behavior_actions.
Module D := us_behavior_data.
Module M := us_mario_actions_airborne.
Module O := us_object_collision.
Definition code :=
 hitbox 512 5 40 30 (gvar_init B.v_sExclamationBoxHitbox) &&
 hitbox 4096 0 80 50 (gvar_init B.v_sSparkleSpawnStarHitbox) &&
 child B._bhvSpawnedStar (gvar_init B.v_sExclamationBoxContents) &&
 command (gvar_init D.v_bhvSpawnedStar) && mario (gvar_init D.v_bhvMario) &&
 occurs (scaled B._cur_obj_scale) (fn_body B.f_bhv_exclamation_box_loop) &&
 occurs (offset M._actionTimer M._yOffset) (fn_body M.f_act_ground_pound) &&
 occurs (timer_test M._actionTimer) (fn_body M.f_act_ground_pound) &&
 occurs (norm O._sqrtf O._dx O._dz) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Ogt O._collisionRadius O._distance) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Ogt O._sp3C O._sp1C) (fn_body O.f_detect_object_hitbox_overlap) &&
 occurs (test Olt O._sp20 O._sp38) (fn_body O.f_detect_object_hitbox_overlap).
Lemma verified : code=true.
Proof. vm_compute. reflexivity. Qed.
End US.

(** The box takes eight movement steps. Apply gravity before position,
    stop both velocity and gravity after the first negative velocity. *)
Fixpoint box_steps (fuel:nat) y v g :=
 match fuel with
 | O=>y
 | S n=> let w:=v+g in
   if w <? 0 then box_steps n (y+w) 0 0 else box_steps n (y+w) w g
 end.
Definition home := box_steps 8 (-4200) 30 (-8).
(** Check for the first descent below home before the next movement.
    The second arc has a pre-gravity velocity floor of -4. *)
Fixpoint arc (fuel:nat) (second:bool) (i y v:Z) : option (Z*Z) :=
 if (v <? 0) && (y <? home) then Some (i,y) else
 match fuel with
 | O=>None
 | S n=>let w:=if second then Z.max (-4) v - 1 else v-4 in
       arc n second (i+1) (y+w) w
 end.
Definition motion :=
 home = -4160 /\ arc 32 false 0 home 50 = Some (25,-4210) /\
 arc 60 true 0 (-4210) 20 = Some (51,-4165).
Lemma motion_ok : motion.
Proof. vm_compute. repeat split;reflexivity. Qed.

Local Open Scope R_scope.
(** Round each operation in the hitbox distance, assuming finite local
    coordinates and correctly rounded sqrtf. *)
Definition sq x := rn (rn x * rn x).
Definition radius_test x z :=
 rn (sqrt (rn (sq (x+6385) + sq (z-5770)))) < 37+80.
Lemma integral (k:Z) : (-32768<=k<=32768)%Z -> rn (IZR k)=IZR k.
Proof.
 intro K. destruct (BofZ_exact 24 128 eq_refl eq_refl k) as [A _];[lia|].
 transitivity (rn (real32 (BofZ 24 128 eq_refl eq_refl k))).
 - unfold real32. rewrite A. reflexivity.
 - rewrite rn_repr. exact A.
Qed.
Lemma square_max u (k:Z) : (0<=k<=117)%Z -> -IZR k<=u<=IZR k ->
 0<=sq u<=IZR k*IZR k.
Proof.
 intros K [A B]. pose proof (rn_le _ _ A) as L. pose proof (rn_le _ _ B) as H.
 rewrite <- opp_IZR,integral,opp_IZR in L by lia. rewrite integral in H by lia.
 unfold sq. split.
 - rewrite <- (integral 0 ltac:(lia)) at 1. apply rn_le. nra.
 - rewrite <- mult_IZR. rewrite <- (integral (k*k) ltac:(nia)).
   apply rn_le. rewrite mult_IZR. nra.
Qed.
Lemma inside d : d<=13688 -> rn (sqrt (rn d)) < 37+80.
Proof.
 intro L. pose proof (rn_le _ _ L) as A.
 rewrite (integral 13688 ltac:(lia)) in A.
 assert (K:sqrt (rn d)<=116999/1000).
 { replace (116999/1000) with (sqrt (Rsqr (116999/1000))) at 1
    by (rewrite sqrt_Rsqr; lra).
   apply sqrt_le_1_alt. unfold Rsqr. lra. }
 pose proof (rn_le _ _ K). pose proof (T11Ground.round13 (116999/1000) ltac:(lra)). lra.
Qed.
Lemma outside d : 13689<=d -> 37+80<=rn (sqrt (rn d)).
Proof.
 intro L. pose proof (rn_le _ _ L) as A.
 rewrite (integral 13689 ltac:(lia)) in A.
 assert (K:117<=sqrt (rn d)).
 { replace 117 with (sqrt (Rsqr 117)) at 1 by (rewrite sqrt_Rsqr; lra).
   apply sqrt_le_1_alt. unfold Rsqr. lra. }
 pose proof (rn_le _ _ K) as H. rewrite (integral 117 ltac:(lia)) in H. lra.
Qed.
Definition inner x z :=
 (-6467<=x<= -6303 /\ 5687<=z<=5853) \/
 (-6468<=x<= -6302 /\ 5688<=z<=5852).
Definition outer x z := -6502<x< -6268 /\ 5653<z<5887.
Lemma inner_ok x z : inner x z -> radius_test x z.
Proof.
 intro T. apply inside. destruct T as [[X Z0]|[X Z0]].
 - pose proof (square_max (x+6385) 82 ltac:(lia) ltac:(lra)).
   pose proof (square_max (z-5770) 83 ltac:(lia) ltac:(lra)). lra.
 - pose proof (square_max (x+6385) 83 ltac:(lia) ltac:(lra)).
   pose proof (square_max (z-5770) 82 ltac:(lia) ltac:(lra)). lra.
Qed.
Lemma axis u : 0<=sq u /\ (sq u<13689 -> -117<u<117).
Proof.
 unfold sq. split.
 - rewrite <- (integral 0 ltac:(lia)) at 1. apply rn_le. nra.
 - intro S. assert (K:rn u*rn u<13689).
   { apply Rnot_le_lt. intro G. apply rn_le in G.
     rewrite (integral 13689 ltac:(lia)) in G. lra. }
   split;apply Rnot_le_lt;intro L;apply rn_le in L.
   + replace (-117) with (IZR (-117)) in L by lra.
     rewrite (integral (-117) ltac:(lia)) in L. nra.
   + rewrite (integral 117 ltac:(lia)) in L. nra.
Qed.
Lemma outer_ok x z : radius_test x z -> outer x z.
Proof.
 unfold radius_test,outer. intro H.
 assert (S:sq (x+6385)+sq (z-5770)<13689)
   by (apply Rnot_le_lt;intro F;apply outside in F;lra).
 destruct (axis (x+6385)) as [U X]. destruct (axis (z-5770)) as [W Z0].
 specialize (X ltac:(lra)). specialize (Z0 ltac:(lra)). lra.
Qed.
Lemma corner : ~radius_test (-6302) 5853.
Proof.
 unfold radius_test,sq.
 replace (-6302+6385) with 83 by lra. replace (5853-5770) with 83 by lra.
 rewrite (integral 83 ltac:(lia)). replace (83*83) with 6889 by lra.
 rewrite (integral 6889 ltac:(lia)). apply Rle_not_lt. apply outside. lra.
Qed.
(** Vertical coordinates refer to Mario's feet immediately BEFORE the
    first Z update. The local model assumes clear, full-height startup,
    one unit-scale star, no displacement and ordinary animation 0x3c.
    Integer offsets are exact on the local binary32 lattice. *)
Definition rise (k:Z) := IZR (k*(21-k)).
Definition box_y h := h+160>= -4200-2*5 /\ h<= -4200-2*5+2*30.
Definition star_y h := h+160>= -4165 /\ h<= -4165+50.
Definition first y k :=
 (1<=k<=10)%Z /\ y+rise (k-1)< -4370 /\ box_y (y+rise k).
Definition low y := -4424<=y< -4370.
Definition target x y z := radius_test x z /\ low y.
Definition cuboid x y z :=
 -6467<=x<= -6303 /\ -4424<=y<= -4371 /\ 5688<=z<=5852.
(** First attack at k+1. The surface responds one update later, then
    eight bounce polls, one spawn poll, one resumed player poll.
    Count player polls only. This order is a hypothesis of this model.
    If the first descent has already run, grant any lower height. *)
Definition read_after (k:Z) := (k+1+1+8+1+1)%Z.
Definition seen y k h :=
 if (read_after k <=? 11+4)%Z then h=y+rise 10 else h<=y+rise 10-50.
Definition ready x y z :=
 radius_test x z /\ exists k h, first y k /\ seen y k h /\ star_y h.
Lemma gain y k : first y k -> (k<=3)%Z -> low y /\
 y+rise (k+2)+160< -4140 /\ y+rise 10+160< -4100 /\
 (forall h, seen y k h -> star_y h) /\ seen y k (y+110).
Proof.
 unfold first,box_y,low,seen,star_y,read_after,rise.
 intros [[A B] [D E]] L. assert (k=1 \/ k=2 \/ k=3)%Z by lia.
 destruct H as [-> | [-> | ->]]; cbn in *; repeat split; intros; try lra.
 all: try (unfold IZR in *;lra).
Qed.
Lemma early y : low y -> exists k, first y k /\ (k<=3)%Z.
Proof.
 unfold low,first,box_y,rise. intro Y.
 destruct (Rle_dec (-4390) y).
 - exists 1%Z. cbn;repeat split;try lia;lra.
 - destruct (Rle_dec (-4408) y).
   + exists 2%Z. cbn;repeat split;try lia;lra.
   + exists 3%Z. cbn;repeat split;try lia;lra.
Qed.
Lemma late y k h : first y k -> (4<=k)%Z -> seen y k h ->
 y< -4424 /\ h< -4364 /\ ~star_y h.
Proof.
 unfold first,seen,star_y,read_after,rise.
 intros [K [A _]] L H.
 assert (B:(k+1+1+8+1+1<=?11+4)%Z=false) by (apply Z.leb_gt;lia).
 rewrite B in H. assert (E:54<=IZR ((k-1)*(21-(k-1)))) by (apply IZR_le;nia).
 change (h<=y+110-50) in H. lra.
Qed.
Lemma exact_target x y z : ready x y z <-> target x y z.
Proof.
 split.
 - intros [X [k [h [K [H S]]]]]. split; [exact X|].
   destruct (Z_le_gt_dec k 3) as [L|L].
   + exact (proj1 (gain _ _ K L)).
   + destruct (late _ _ _ K ltac:(lia) H) as [_ [_ F]]. contradiction.
 - intros [X Y]. split; [exact X|].
   destruct (early _ Y) as [k [K L]].
   destruct (gain _ _ K L) as [_ [_ [_ [S H]]]].
   exists k,(y+110). exact (conj K (conj H (S _ H))).
Qed.
Lemma cuboid_ok x y z : cuboid x y z -> ready x y z.
Proof.
 intros [X [Y Z0]]. apply exact_target. split.
 - apply inner_ok. left. lra.
 - unfold low. lra.
Qed.
Lemma floor_miss k : (1<=k<=10)%Z -> -4484+rise k+160<= -4214.
Proof.
 intro K. unfold rise. assert (IZR (k*(21-k))<=110) by (apply IZR_le;nia). lra.
Qed.
(** A square as wide as possible on the local 1/2048 lattice.
    One more coordinate tick in both axes fails at the corner. *)
Definition half := 169434/2048.
Definition square r x z := -r<=x+6385<=r /\ -r<=z-5770<=r.
Lemma small_round u : -128<=u<=128 -> u-1/131072<=rn u<=u+1/131072.
Proof.
 intro H. pose proof (T11Ground.round_bound _ 7 H) as B.
 change (Rabs (rn u-u)<=/2 * /65536) in B. apply Rabs_le_inv in B. lra.
Qed.
Lemma limit u : -half<=u<=half -> sq u<=6844494/1000.
Proof.
 unfold half,sq. intro U. pose proof (small_round u ltac:(lra)).
 pose proof (T11Ground.round13 (rn u*rn u) ltac:(nra)). nra.
Qed.
Lemma tight x z : square half x z -> radius_test x z.
Proof.
 intros [A B]. apply limit in A,B. unfold radius_test.
 set (d:=sq (x+6385)+sq (z-5770)).
 assert (L:d<=13688988/1000) by (unfold d;lra).
 apply rn_le in L.
 pose proof (T11Ground.round_bound (13688988/1000) 14 ltac:(change
   (-16384<=13688988/1000<=16384);lra)) as E.
 change (Rabs (rn (13688988/1000)-13688988/1000)<=/2 * /512) in E.
 apply Rabs_le_inv in E.
 assert (K:sqrt (rn d)<=11699997/100000).
 { replace (11699997/100000) with (sqrt (Rsqr (11699997/100000))) at 1
    by (rewrite sqrt_Rsqr; lra).
   apply sqrt_le_1_alt. unfold Rsqr. lra. }
 apply rn_le in K. pose proof (small_round (11699997/100000) ltac:(lra)). lra.
Qed.
Definition maximal := forall n:Z, (0<=n)%Z ->
 ((forall x z, square (IZR n/2048) x z -> radius_test x z) <-> (n<=169434)%Z).
Lemma maximal_ok : maximal.
Proof.
 intros n N. split.
 - intros G. destruct (Z_le_gt_dec n 169434) as [S|S];[exact S|].
   assert (L:169435<=IZR n) by (apply IZR_le;lia).
   set (a:=169435/2048).
   specialize (G (a-6385) (a+5770) ltac:(unfold square,a;lra)).
   unfold radius_test in G.
   replace (a-6385+6385) with a in G by lra.
   replace (a+5770-5770) with a in G by lra.
   assert (H:13689<=sq a+sq a).
   { unfold sq,a. pose proof (small_round (169435/2048) ltac:(lra)).
     pose proof (T11Ground.round13 (rn (169435/2048)*rn (169435/2048)) ltac:(nra)). nra. }
   apply outside in H. lra.
 - intros G x z H. apply tight. unfold square,half in *. apply IZR_le in G. lra.
Qed.
Definition boundary :=
 JP.code=true /\ US.code=true /\ motion /\ maximal /\
 (forall x y z, square half x z -> low y -> ready x y z) /\
 (forall x y z, ready x y z <-> target x y z) /\
 (forall x y z, cuboid x y z -> ready x y z) /\
 (forall x z, inner x z -> radius_test x z) /\
 (forall x z, radius_test x z -> outer x z) /\ ~radius_test (-6302) 5853 /\
 (forall y, low y -> exists k, first y k /\ (k<=3)%Z) /\
 (forall y k, first y k -> (k<=3)%Z ->
   y+rise (k+2)+160< -4140 /\ (forall h, seen y k h -> star_y h)) /\
 (forall y k h, first y k -> (4<=k)%Z -> seen y k h -> h< -4364 /\ ~star_y h) /\
 (forall k, (1<=k<=10)%Z -> -4484+rise k+160<= -4214).
Lemma checked : boundary.
Proof.
 split;[exact JP.verified|]. split;[exact US.verified|]. split;[exact motion_ok|].
 split;[exact maximal_ok|].
 split; [intros x y z H L;apply exact_target;exact (conj (tight _ _ H) L)|].
 split;[exact exact_target|]. split;[exact cuboid_ok|]. split;[exact inner_ok|].
 split;[exact outer_ok|]. split;[exact corner|]. split;[exact early|].
 split.
 - intros y k K L. destruct (gain _ _ K L) as [_ [A [_ [B _]]]]. exact (conj A B).
 - split;[|exact floor_miss]. intros y k h K L H. exact (proj2 (late _ _ _ K L H)).
Qed.
End BoxStar.
Theorem box_star_checked : BoxStar.boundary.
Proof. exact BoxStar.checked. Qed.
