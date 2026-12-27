(* ======================================================================= *)
(* WallOff.v -- a wall that misses every point of a rectangle, checked by   *)
(* float intervals.                                                         *)
(*   rej       the tests by which find_wall_collisions_from_list passes a    *)
(*             surface by: height, plane distance, and the edges of a wall  *)
(*             (with the "x projection" flag in z, without it in x; both    *)
(*             signs of the normal)                                         *)
(*   off_b     a boolean on the surface's fields and an x, z rectangle       *)
(*   off_ok    off_b gives rej at every point of the rectangle, at every     *)
(*             finite height and every radius up to 50 (off_b_at R: to R)   *)
(* No rounding error is counted: every float operation is monotone, so the   *)
(* code's own arithmetic on the ends of the intervals bounds it inside.      *)
(* Used by HoldMore (GAP 2 of MarioHold's plan).                            *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST Memory IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require SurfFloat.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlat LidPlace.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

(* ---- 1. the tests ---- *)
Record wf : Type := WF { w_lo : int; w_hi : int; w_fl : int; w_nx : float32; w_ny : float32; w_nz : float32; w_oo : float32;
  w_y1 : int; w_z1 : int; w_y2 : int; w_z2 : int; w_y3 : int; w_z3 : int;
  w_x1 : int; w_x2 : int; w_x3 : int }.
Definition f32i (z : int) : float32 := Float32.of_int z.
Definition nw (z : int) : float32 := f32i (Int.neg z).
Definition f0 : float32 := Float32.of_bits (Int.repr 0).
Definition plane (x y z nx ny nz oo : float32) : float32 :=
  Float32.add (Float32.add (Float32.add (Float32.mul nx x) (Float32.mul ny y)) (Float32.mul nz z)) oo.
Definition edge (y z : float32) (yi wi yj wj : float32) : float32 :=
  Float32.sub (Float32.mul (Float32.sub yi y) (Float32.sub wj wi)) (Float32.mul (Float32.sub wi (Float32.neg z)) (Float32.sub yj yi)).
Definition xproj (w : wf) : bool := negb (Int.eq (Int.and (w_fl w) (Int.repr 8)) Int.zero).
Definition some_edge (w : wf) (P : float32 -> float32 -> float32 -> float32 -> bool) : bool :=
  P (f32i (w_y1 w)) (nw (w_z1 w)) (f32i (w_y2 w)) (nw (w_z2 w))
  || P (f32i (w_y2 w)) (nw (w_z2 w)) (f32i (w_y3 w)) (nw (w_z3 w))
  || P (f32i (w_y3 w)) (nw (w_z3 w)) (f32i (w_y1 w)) (nw (w_z1 w)).
(* without the flag: the same test in x, w = x *)
Definition xedge (y x : float32) (yi wi yj wj : float32) : float32 :=
  Float32.sub (Float32.mul (Float32.sub yi y) (Float32.sub wj wi)) (Float32.mul (Float32.sub wi x) (Float32.sub yj yi)).
Definition some_xedge (w : wf) (P : float32 -> float32 -> float32 -> float32 -> bool) : bool :=
  P (f32i (w_y1 w)) (f32i (w_x1 w)) (f32i (w_y2 w)) (f32i (w_x2 w))
  || P (f32i (w_y2 w)) (f32i (w_x2 w)) (f32i (w_y3 w)) (f32i (w_x3 w))
  || P (f32i (w_y3 w)) (f32i (w_x3 w)) (f32i (w_y1 w)) (f32i (w_x1 w)).
Definition rej (w : wf) (x y z r : float32) : bool :=
  Float32.cmp Clt y (f32i (w_lo w)) || Float32.cmp Cgt y (f32i (w_hi w))
  || Float32.cmp Clt (plane x y z (w_nx w) (w_ny w) (w_nz w) (w_oo w)) (Float32.neg r)
  || Float32.cmp Cgt (plane x y z (w_nx w) (w_ny w) (w_nz w) (w_oo w)) r
  || xproj w && Float32.cmp Cgt (w_nx w) f0 && some_edge w (fun a b c d => Float32.cmp Cgt (edge y z a b c d) f0)
  || xproj w && negb (Float32.cmp Cgt (w_nx w) f0) && some_edge w (fun a b c d => Float32.cmp Clt (edge y z a b c d) f0)
  || negb (xproj w) && Float32.cmp Cgt (w_nz w) f0 && some_xedge w (fun a b c d => Float32.cmp Cgt (xedge y x a b c d) f0)
  || negb (xproj w) && negb (Float32.cmp Cgt (w_nz w) f0) && some_xedge w (fun a b c d => Float32.cmp Clt (xedge y x a b c d) f0).

Definition vi (v : option val) : option int := match v with Some (Vint i) => Some i | _ => None end.
Local Open Scope opt_scope.
Definition rd_wf (m : mem) (b : block) (o : Z) : option wf :=
  do lo <- vi (CM.load Mint16signed m b (o + 6)); do hi <- vi (CM.load Mint16signed m b (o + 8));
  do fl <- vi (CM.load Mint8signed m b (o + 4));
  do nx <- fs (CM.load Mfloat32 m b (o + 28)); do ny <- fs (CM.load Mfloat32 m b (o + 32));
  do nz <- fs (CM.load Mfloat32 m b (o + 36)); do oo <- fs (CM.load Mfloat32 m b (o + 40));
  do y1 <- vi (CM.load Mint16signed m b (o + 12)); do z1 <- vi (CM.load Mint16signed m b (o + 14));
  do y2 <- vi (CM.load Mint16signed m b (o + 18)); do z2 <- vi (CM.load Mint16signed m b (o + 20));
  do y3 <- vi (CM.load Mint16signed m b (o + 24)); do z3 <- vi (CM.load Mint16signed m b (o + 26));
  do x1 <- vi (CM.load Mint16signed m b (o + 10)); do x2 <- vi (CM.load Mint16signed m b (o + 16));
  do x3 <- vi (CM.load Mint16signed m b (o + 22));
  Some (WF lo hi fl nx ny nz oo y1 z1 y2 z2 y3 z3 x1 x2 x3).
(* the surface s of the memory m is passed by *)
Definition smiss (m : mem) (s : val) (x y z r : float32) : Prop :=
  forall b o, s = Vptr b o -> u o + 48 <= Ptrofs.max_unsigned /\ exists w, rd_wf m b (u o) = Some w /\ rej w x y z r = true.

(* ---- 2. intervals ---- *)
Definition iv : Type := (float32 * float32)%type.
Definition iadd (a b : iv) : iv := (Float32.add (fst a) (fst b), Float32.add (snd a) (snd b)).
Definition isub (a b : iv) : iv := (Float32.sub (fst a) (snd b), Float32.sub (snd a) (fst b)).
Definition ineg (a : iv) : iv := (Float32.neg (snd a), Float32.neg (fst a)).
Definition imul (c : float32) (a : iv) : iv :=
  if Float32.cmp Cle f0 c then (Float32.mul c (fst a), Float32.mul c (snd a)) else (Float32.mul c (snd a), Float32.mul c (fst a)).
Definition imur (a : iv) (c : float32) : iv :=
  if Float32.cmp Cle f0 c then (Float32.mul (fst a) c, Float32.mul (snd a) c) else (Float32.mul (snd a) c, Float32.mul (fst a) c).
Definition ic (f : float32) : iv := (f, f).
Definition iplane (x y z : iv) (nx ny nz oo : float32) : iv := iadd (iadd (iadd (imul nx x) (imul ny y)) (imul nz z)) (ic oo).
Definition iedge (y z : iv) (yi wi yj wj : float32) : iv :=
  isub (imur (isub (ic yi) y) (Float32.sub wj wi)) (imur (isub (ic wi) (ineg z)) (Float32.sub yj yi)).

(* a rectangle x0 <= x <= x1, z0 <= z <= z1 *)
Definition f50 : float32 := fi 50.
Definition sm (i : int) : bool := Z.abs (Int.signed i) <=? 20000.
Definition smz (i : int) : bool := negb (Int.eq i (Int.repr Int.min_signed)) && sm (Int.neg i).
Definition off_b_at (R x0 x1 z0 z1 : Z) (w : wf) : bool :=
  let X := (fi x0, fi x1) in let Z := (fi z0, fi z1) in let Y := (f32i (w_lo w), f32i (w_hi w)) in
  let P := iplane X Y Z (w_nx w) (w_ny w) (w_nz w) (w_oo w) in
  sm (w_lo w) && sm (w_hi w) && btw (-1) 1 (w_nx w) && btw (-1) 1 (w_ny w) && btw (-1) 1 (w_nz w) && btw (-20000) 20000 (w_oo w)
  && (Float32.cmp Cgt (fst P) (fi R) || Float32.cmp Clt (snd P) (Float32.neg (fi R))
      || sm (w_y1 w) && sm (w_y2 w) && sm (w_y3 w) && smz (w_z1 w) && smz (w_z2 w) && smz (w_z3 w) && xproj w
         && if Float32.cmp Cgt (w_nx w) f0 then some_edge w (fun a b c d => Float32.cmp Cgt (fst (iedge Y Z a b c d)) f0)
            else some_edge w (fun a b c d => Float32.cmp Clt (snd (iedge Y Z a b c d)) f0)).
Definition off_b : Z -> Z -> Z -> Z -> wf -> bool := off_b_at 50.

(* ---- 3. soundness ---- *)
Local Open Scope R_scope.
Local Transparent Float32.add Float32.sub Float32.mul Float32.neg Float32.cmp Float32.compare.
Definition bk (k : Z) (f : float32) : Prop := F32 f = true /\ Rabs (R2 f) <= bpow radix2 k.
Definition kr (k : Z) : Prop := (0 <= k <= 100)%Z.
Lemma rnd_bk : forall x k, kr k -> Rabs x <= bpow radix2 k -> Rabs (rnd x) <= bpow radix2 k.
Proof.
  intros x k K H. change fexp32 with (FLT_exp (-149) 24). apply abs_round_le_generic; [ apply FLT_exp_valid; reflexivity | apply valid_rnd_N | | exact H ].
  apply generic_format_bpow. unfold FLT_exp, kr in *. lia.
Qed.
Lemma rnd_mono : forall x y, x <= y -> rnd x <= rnd y.
Proof. intros x y H. change fexp32 with (FLT_exp (-149) 24). apply round_le; [ apply FLT_exp_valid; reflexivity | apply valid_rnd_N | exact H ]. Qed.
Lemma lt_of : forall x k, kr k -> Rabs x <= bpow radix2 k -> Rlt_bool (Rabs x) (bpow radix2 128) = true.
Proof. intros x k K H. apply Rlt_bool_true. eapply Rle_lt_trans; [ exact H | ]. apply bpow_lt. unfold kr in K. lia. Qed.
Lemma bpow_S : forall k, bpow radix2 (k + 1) = 2 * bpow radix2 k.
Proof. intros k. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.
Lemma bk_le : forall j k f, (j <= k)%Z -> bk j f -> bk k f.
Proof. intros j k f L (F & H). split; [ exact F | ]. eapply Rle_trans; [ exact H | apply bpow_le; exact L ]. Qed.

Lemma add_v : forall k f g, kr k -> kr (k + 1) -> bk k f -> bk k g -> bk (k + 1) (Float32.add f g) /\ R2 (Float32.add f g) = rnd (R2 f + R2 g).
Proof.
  intros k f g K K1 (Ff & Hf) (Fg & Hg).
  assert (S : Rabs (R2 f + R2 g) <= bpow radix2 (k + 1)) by (rewrite bpow_S; eapply Rle_trans; [ apply Rabs_triang | lra ]).
  pose proof (rnd_bk _ _ K1 S) as S'. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bplus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite (lt_of _ _ K1 S') in HB. destruct HB as (V & F & _). split; [ split; [ exact F | rewrite V; exact S' ] | exact V ].
Qed.
Lemma sub_v : forall k f g, kr k -> kr (k + 1) -> bk k f -> bk k g -> bk (k + 1) (Float32.sub f g) /\ R2 (Float32.sub f g) = rnd (R2 f - R2 g).
Proof.
  intros k f g K K1 (Ff & Hf) (Fg & Hg).
  assert (S : Rabs (R2 f - R2 g) <= bpow radix2 (k + 1)).
  { rewrite bpow_S. unfold Rminus. eapply Rle_trans; [ apply Rabs_triang | rewrite Rabs_Ropp; lra ]. }
  pose proof (rnd_bk _ _ K1 S) as S'. unfold Float32.sub.
  match goal with |- context [Binary.Bminus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bminus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite (lt_of _ _ K1 S') in HB. destruct HB as (V & F & _). split; [ split; [ exact F | rewrite V; exact S' ] | exact V ].
Qed.
Lemma mul_v : forall j k f g, kr (j + k) -> bk j f -> bk k g -> bk (j + k) (Float32.mul f g) /\ R2 (Float32.mul f g) = rnd (R2 f * R2 g).
Proof.
  intros j k f g K1 (Ff & Hf) (Fg & Hg).
  assert (S : Rabs (R2 f * R2 g) <= bpow radix2 (j + k)).
  { rewrite Rabs_mult, bpow_plus. apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  pose proof (rnd_bk _ _ K1 S) as S'. unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite (lt_of _ _ K1 S') in HB. destruct HB as (V & F & _).
  split; [ split; [ rewrite F, Ff, Fg; reflexivity | rewrite V; exact S' ] | exact V ].
Qed.
Lemma neg_v : forall k f, bk k f -> bk k (Float32.neg f) /\ R2 (Float32.neg f) = - R2 f.
Proof.
  intros k f (F & H). unfold Float32.neg. rewrite Binary.B2R_Bopp. split; [ | reflexivity ].
  split; [ rewrite Binary.is_finite_Bopp; exact F | rewrite Binary.B2R_Bopp, Rabs_Ropp; exact H ].
Qed.

Definition iin (k : Z) (i : iv) (f : float32) : Prop := bk k (fst i) /\ bk k (snd i) /\ bk k f /\ R2 (fst i) <= R2 f <= R2 (snd i).
Lemma iin_le : forall j k i f, (j <= k)%Z -> iin j i f -> iin k i f.
Proof. intros j k i f L (A & B & C & D). split; [ | split; [ | split; [ | exact D ] ] ]; eapply bk_le; eassumption. Qed.
Lemma iin_c : forall k f, bk k f -> iin k (ic f) f.
Proof. intros k f H. repeat (split; [ exact H | ]). cbn [ic fst snd]. lra. Qed.
Lemma iin_add : forall k i j f g, kr k -> kr (k + 1) -> iin k i f -> iin k j g -> iin (k + 1) (iadd i j) (Float32.add f g).
Proof.
  intros k i j f g K K1 (A & B & C & D) (A' & B' & C' & D').
  destruct (add_v k _ _ K K1 A A') as (X1 & V1), (add_v k _ _ K K1 B B') as (X2 & V2), (add_v k _ _ K K1 C C') as (X3 & V3).
  repeat (split; [ assumption | ]). cbn [iadd fst snd]. rewrite V1, V2, V3. split; apply rnd_mono; lra.
Qed.
Lemma iin_sub : forall k i j f g, kr k -> kr (k + 1) -> iin k i f -> iin k j g -> iin (k + 1) (isub i j) (Float32.sub f g).
Proof.
  intros k i j f g K K1 (A & B & C & D) (A' & B' & C' & D').
  destruct (sub_v k _ _ K K1 A B') as (X1 & V1), (sub_v k _ _ K K1 B A') as (X2 & V2), (sub_v k _ _ K K1 C C') as (X3 & V3).
  repeat (split; [ assumption | ]). cbn [isub fst snd]. rewrite V1, V2, V3. split; apply rnd_mono; lra.
Qed.
Lemma iin_neg : forall k i f, iin k i f -> iin k (ineg i) (Float32.neg f).
Proof.
  intros k i f (A & B & C & D). destruct (neg_v _ _ A) as (X1 & V1), (neg_v _ _ B) as (X2 & V2), (neg_v _ _ C) as (X3 & V3).
  repeat (split; [ assumption | ]). cbn [ineg fst snd]. rewrite V1, V2, V3. lra.
Qed.

(* comparisons of finite floats *)
Lemma cmp_R : forall c a b, F32 a = true -> F32 b = true -> Float32.cmp c a b = true <->
  match c with Ceq => R2 a = R2 b | Cne => R2 a <> R2 b | Clt => R2 a < R2 b | Cle => R2 a <= R2 b | Cgt => R2 a > R2 b | Cge => R2 a >= R2 b end.
Proof.
  intros c a b Fa Fb. unfold Float32.cmp, Float32.compare. rewrite Binary.Bcompare_correct by assumption.
  destruct (Raux.Rcompare_spec (R2 a) (R2 b)) as [L | L | L]; destruct c; cbn; split; intro; try reflexivity; try discriminate; lra.
Qed.
Lemma f0_v : F32 f0 = true /\ R2 f0 = 0.
Proof. split; reflexivity. Qed.
Lemma sign_of : forall c, F32 c = true -> if Float32.cmp Cle f0 c then 0 <= R2 c else R2 c <= 0.
Proof.
  intros c F. destruct f0_v as (F0 & V0). pose proof (cmp_R Cle f0 c F0 F) as E. cbv iota in E. rewrite V0 in E.
  destruct (Float32.cmp Cle f0 c); [ exact (proj1 E eq_refl) | ]. destruct (Rle_dec 0 (R2 c)) as [L | L]; [ discriminate (proj2 E L) | lra ].
Qed.
Lemma mono_p : forall c a b, 0 <= c -> a <= b -> c * a <= c * b.
Proof. intros. apply Rmult_le_compat_l; assumption. Qed.
Lemma mono_n : forall c a b, c <= 0 -> a <= b -> c * b <= c * a.
Proof. intros. apply Rmult_le_compat_neg_l; assumption. Qed.
Lemma iin_mul : forall j k c i f, kr (j + k) -> bk j c -> iin k i f -> iin (j + k) (imul c i) (Float32.mul c f).
Proof.
  intros j k c i f K Bc (A & B & C & (D1 & D2)). pose proof (sign_of c (proj1 Bc)) as S.
  destruct (mul_v j k _ _ K Bc A) as (X1 & V1), (mul_v j k _ _ K Bc B) as (X2 & V2), (mul_v j k _ _ K Bc C) as (X3 & V3).
  unfold imul. destruct (Float32.cmp Cle f0 c); (repeat (split; [ assumption | ])); cbn [fst snd]; rewrite V1, V2, V3;
    split; apply rnd_mono; first [ apply mono_p; assumption | apply mono_n; assumption ].
Qed.
Lemma iin_mur : forall j k c i f, kr (k + j) -> bk j c -> iin k i f -> iin (k + j) (imur i c) (Float32.mul f c).
Proof.
  intros j k c i f K Bc (A & B & C & (D1 & D2)). pose proof (sign_of c (proj1 Bc)) as S.
  destruct (mul_v k j _ _ K A Bc) as (X1 & V1), (mul_v k j _ _ K B Bc) as (X2 & V2), (mul_v k j _ _ K C Bc) as (X3 & V3).
  unfold imur. destruct (Float32.cmp Cle f0 c); (repeat (split; [ assumption | ])); cbn [fst snd]; rewrite V1, V2, V3;
    rewrite ?(Rmult_comm _ (R2 c)); split; apply rnd_mono; first [ apply mono_p; assumption | apply mono_n; assumption ].
Qed.

Ltac kk := unfold kr; lia.
Lemma iin_plane : forall X Y Z x y z nx ny nz oo, iin 15 X x -> iin 15 Y y -> iin 15 Z z -> bk 0 nx -> bk 0 ny -> bk 0 nz -> bk 15 oo ->
  iin 18 (iplane X Y Z nx ny nz oo) (plane x y z nx ny nz oo).
Proof.
  intros X Y Z x y z nx ny nz oo Hx Hy Hz Nx Ny Nz No. unfold iplane, plane.
  apply (iin_add 17); [ kk | kk | | apply (iin_le 15); [ lia | apply iin_c; exact No ] ].
  apply (iin_add 16); [ kk | kk | | apply (iin_le (0 + 15)); [ lia | apply iin_mul; [ kk | assumption | assumption ] ] ].
  apply (iin_add 15); [ kk | kk | | ]; apply (iin_mul 0 15); first [ kk | assumption ].
Qed.
Lemma iin_edge : forall Y Z y z yi wi yj wj, iin 15 Y y -> iin 15 Z z -> bk 15 yi -> bk 15 wi -> bk 15 yj -> bk 15 wj ->
  iin 33 (iedge Y Z yi wi yj wj) (edge y z yi wi yj wj).
Proof.
  intros Y Z y z yi wi yj wj Hy Hz A B C D. unfold iedge, edge.
  destruct (sub_v 15 wj wi ltac:(kk) ltac:(kk) D B) as (S1 & _). destruct (sub_v 15 yj yi ltac:(kk) ltac:(kk) C A) as (S2 & _).
  apply (iin_sub 32); [ kk | kk | | ]; apply (iin_mur 16 16); first [ kk | assumption | idtac ].
  - apply (iin_sub 15); [ kk | kk | apply iin_c; exact A | exact Hy ].
  - apply (iin_sub 15); [ kk | kk | apply iin_c; exact B | apply iin_neg; exact Hz ].
Qed.

Lemma ev15 : IZR 32768 = bpow radix2 15.
Proof. reflexivity. Qed.
Lemma sm_bk : forall i, sm i = true -> bk 15 (f32i i) /\ R2 (f32i i) = IZR (Int.signed i).
Proof.
  intros i H. unfold sm in H. apply Z.leb_le in H.
  assert (A : Rabs (IZR (Int.signed i)) <= 20000) by (rewrite <- abs_IZR; apply IZR_le; exact H).
  destruct (of_int_val i) as (V & F); [ rewrite <- abs_IZR; apply IZR_le; clear - H; lia | ].
  unfold f32i. split; [ split; [ exact F | rewrite V, <- ev15; lra ] | exact V ].
Qed.
Lemma btw_v : forall lo hi f, (Z.abs lo <= 20000)%Z -> (Z.abs hi <= 20000)%Z -> btw lo hi f = true ->
  F32 f = true /\ IZR lo <= R2 f <= IZR hi.
Proof.
  intros lo hi f A B H. apply LidPlace.finb_ok. unfold LidPlace.finb, LidPlace.small.
  rewrite (proj2 (Z.leb_le _ _) (Z.le_trans _ _ 30000 A ltac:(lia))), (proj2 (Z.leb_le _ _) (Z.le_trans _ _ 30000 B ltac:(lia))). exact H.
Qed.
Lemma fi_v : forall z, (Z.abs z <= 20000)%Z -> bk 15 (fi z) /\ R2 (fi z) = IZR z.
Proof.
  intros z H. assert (E : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; cbn; lia).
  destruct (sm_bk (Int.repr z)) as (A & B); [ unfold sm; rewrite E; apply Z.leb_le; exact H | ].
  rewrite E in B. split; assumption.
Qed.
Lemma btw_iin : forall lo hi f, (Z.abs lo <= 20000)%Z -> (Z.abs hi <= 20000)%Z -> btw lo hi f = true -> iin 15 (fi lo, fi hi) f.
Proof.
  intros lo hi f A B H. destruct (btw_v _ _ _ A B H) as (F & L & U). destruct (fi_v _ A) as (Bl & Vl), (fi_v _ B) as (Bh & Vh).
  split; [ exact Bl | split; [ exact Bh | split; [ | cbn [fst snd]; rewrite Vl, Vh; split; assumption ] ] ].
  split; [ exact F | ]. rewrite <- ev15. apply IZR_le in A, B. rewrite abs_IZR in A, B.
  apply Rabs_le_inv in A, B. apply Rabs_le. lra.
Qed.
Lemma one_bk : forall f, btw (-1) 1 f = true -> bk 0 f.
Proof. intros f H. destruct (btw_v (-1) 1 f ltac:(lia) ltac:(lia) H) as (F & B). split; [ exact F | ]. change (bpow radix2 0) with 1. apply Rabs_le. exact B. Qed.

Theorem off_ok_at : forall R x0 x1 z0 z1 w x y z r, (0 <= R <= 20000)%Z -> (Z.abs x0 <= 20000)%Z -> (Z.abs x1 <= 20000)%Z -> (Z.abs z0 <= 20000)%Z -> (Z.abs z1 <= 20000)%Z ->
  off_b_at R x0 x1 z0 z1 w = true -> btw x0 x1 x = true -> btw z0 z1 z = true -> F32 y = true ->
  F32 r = true -> Float32.cmp Cle r (fi R) = true -> rej w x y z r = true.
Proof.
  intros R x0 x1 z0 z1 w x y z r HR X0 X1 Z0 Z1 H Hx Hz Fy Fr Hr. unfold off_b_at in H.
  repeat match type of H with (?a && ?b)%bool = true => apply andb_prop in H as (H & ?) end.
  rename H into Slo. match goal with K : (_ || _)%bool = true |- _ => rename K into T end.
  match goal with K : sm (w_hi w) = true |- _ => rename K into Shi end.
  destruct (sm_bk _ Slo) as (Blo & _), (sm_bk _ Shi) as (Bhi & _).
  pose proof (btw_iin _ _ _ X0 X1 Hx) as Ix. pose proof (btw_iin _ _ _ Z0 Z1 Hz) as Iz.
  assert (Oo : bk 15 (w_oo w)) by (eapply (btw_iin (-20000) 20000); [ lia | lia | assumption ]).
  assert (Nx : bk 0 (w_nx w)) by (apply one_bk; assumption). assert (Ny : bk 0 (w_ny w)) by (apply one_bk; assumption).
  assert (Nz : bk 0 (w_nz w)) by (apply one_bk; assumption).
  unfold rej. destruct (Float32.cmp Clt y (f32i (w_lo w))) eqn:C1; [ reflexivity | ].
  destruct (Float32.cmp Cgt y (f32i (w_hi w))) eqn:C2; [ reflexivity | ]. cbn [orb].
  assert (Iy : iin 15 (f32i (w_lo w), f32i (w_hi w)) y).
  { pose proof (cmp_R Clt _ _ Fy (proj1 Blo)) as E1. pose proof (cmp_R Cgt _ _ Fy (proj1 Bhi)) as E2. rewrite C1 in E1. rewrite C2 in E2. cbv iota in E1, E2.
    assert (L : R2 (f32i (w_lo w)) <= R2 y <= R2 (f32i (w_hi w))).
    { split; apply Rnot_gt_le; intro K; [ discriminate (proj2 E1 K) | discriminate (proj2 E2 K) ]. }
    split; [ exact Blo | split; [ exact Bhi | split; [ split; [ exact Fy | ] | exact L ] ] ].
    destruct Blo as (_ & B1), Bhi as (_ & B2). apply Rabs_le_inv in B1, B2. apply Rabs_le. lra. }
  pose proof (iin_plane _ _ _ _ _ _ _ _ _ _ Ix Iy Iz Nx Ny Nz Oo) as (PL & PH & PV & PI).
  destruct (fi_v R ltac:(lia)) as (B50 & V50). assert (P50 : 0 <= IZR R) by (apply IZR_le; lia). destruct (neg_v _ _ B50) as (Bn & Vn). rewrite V50 in Vn.
  apply (cmp_R Cle _ _ Fr (proj1 B50)) in Hr. rewrite V50 in Hr.
  assert (Vr : F32 (Float32.neg r) = true /\ R2 (Float32.neg r) = - R2 r).
  { unfold Float32.neg. rewrite Binary.is_finite_Bopp, Binary.B2R_Bopp. auto. }
  apply orb_prop in T as [T | T]; [ apply orb_prop in T as [T | T] | ].
  - apply (cmp_R Cgt _ _ (proj1 PL) (proj1 B50)) in T. rewrite V50 in T.
    rewrite (proj2 (cmp_R Cgt _ r (proj1 PV) Fr)) by lra. rewrite !orb_true_r. reflexivity.
  - apply (cmp_R Clt _ _ (proj1 PH) (proj1 Bn)) in T. rewrite Vn in T.
    rewrite (proj2 (cmp_R Clt _ _ (proj1 PV) (proj1 Vr))) by (rewrite (proj2 Vr); lra). reflexivity.
  - repeat match type of T with (?a && ?b)%bool = true => apply andb_prop in T as (T & ?) end.
    match goal with K : xproj w = true |- _ => rewrite K end. cbn [andb].
    match goal with K : (if _ then _ else _) = true |- _ => rename K into E end. unfold smz in *.
    repeat match goal with K : (_ && _)%bool = true |- _ => apply andb_prop in K as (_ & K) end.
    repeat match goal with K : sm _ = true |- _ => apply sm_bk in K as (K & _) end.
    assert (GT : forall a b c d, bk 15 a -> bk 15 b -> bk 15 c -> bk 15 d ->
      Float32.cmp Cgt (fst (iedge (f32i (w_lo w), f32i (w_hi w)) (fi z0, fi z1) a b c d)) f0 = true -> Float32.cmp Cgt (edge y z a b c d) f0 = true).
    { intros a b c d A B C D K. destruct (iin_edge _ _ _ _ _ _ _ _ Iy Iz A B C D) as (EL & _ & EV & EI).
      apply (cmp_R Cgt _ _ (proj1 EL) (proj1 f0_v)) in K. apply (cmp_R Cgt _ _ (proj1 EV) (proj1 f0_v)). lra. }
    assert (LT : forall a b c d, bk 15 a -> bk 15 b -> bk 15 c -> bk 15 d ->
      Float32.cmp Clt (snd (iedge (f32i (w_lo w), f32i (w_hi w)) (fi z0, fi z1) a b c d)) f0 = true -> Float32.cmp Clt (edge y z a b c d) f0 = true).
    { intros a b c d A B C D K. destruct (iin_edge _ _ _ _ _ _ _ _ Iy Iz A B C D) as (_ & EH & EV & EI).
      apply (cmp_R Clt _ _ (proj1 EH) (proj1 f0_v)) in K. apply (cmp_R Clt _ _ (proj1 EV) (proj1 f0_v)). lra. }
    unfold some_edge in *. unfold nw in *.
    destruct (Float32.cmp Cgt (w_nx w) f0); cbn [negb andb orb]; rewrite ?orb_false_r;
      apply orb_true_iff; right; repeat rewrite orb_true_iff in E; repeat rewrite orb_true_iff;
      destruct E as [[E | E] | E]; [ left; left | left; right | right | left; left | left; right | right ]; first [ apply GT | apply LT ]; assumption.
Qed.
Theorem off_ok : forall x0 x1 z0 z1 w x y z r, (Z.abs x0 <= 20000)%Z -> (Z.abs x1 <= 20000)%Z -> (Z.abs z0 <= 20000)%Z -> (Z.abs z1 <= 20000)%Z ->
  off_b x0 x1 z0 z1 w = true -> btw x0 x1 x = true -> btw z0 z1 z = true -> F32 y = true ->
  F32 r = true -> Float32.cmp Cle r f50 = true -> rej w x y z r = true.
Proof. intros x0 x1 z0 z1 w x y z r. exact (off_ok_at 50 x0 x1 z0 z1 w x y z r ltac:(lia)). Qed.
