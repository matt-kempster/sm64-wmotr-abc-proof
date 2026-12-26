(* ===================================================================== *)
(* SurfRead (GOAL 2): read_surface_data, from its generated body          *)
(* (2026-12-25).  Either it returns NULL and changes nothing (a           *)
(* degenerate triangle), or it takes surface slot a, raises the counter,  *)
(* and leaves in the slot the three vertices it read and a normal whose   *)
(* y is +-0 when the triangle is a line seen from above.                  *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfNy.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
Import ListNotations.
Local Open Scope Z_scope.

Lemma mul_repr : forall a b, Int.mul (Int.repr a) (Int.repr b) = Int.repr (a * b).
Proof. intros. apply Int.eqm_samerepr. apply Int.eqm_mult; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.
(* whatever the value is *)
Ltac anyv := repeat first [ match goal with |- forall v : val, bop _ _ _ _ _ _ _ _ => intro | |- forall v : val, cst _ _ _ _ _ => intro end | apply bop_any; intro | apply cst_any; intro
  | match goal with |- forall v, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _ | |- forall v, sem_cast _ _ _ _ = Some v -> _ => intros ? _
      | |- forall v, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _ end ]; evs.
(* a store of a small known halfword *)
Ltac stoh := sx; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S;
  lazymatch type of S with Mem.store _ _ _ _ (Vint (Int.repr ?z)) = _ =>
  let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K; rewrite (sext_small z) in K by lia end; evs.

(* an assignment whose value is not looked at *)
Lemma wp_set_any : forall ge e x a (Q : post) L m, (forall v, Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof. intros ge e x a Q L m H le t le' m' out A X. inv X. eexists. split; [ eapply agree_up; exact A | apply H ]. Qed.
Ltac sany := apply wp_set_any; intro; evs.

Lemma cross_22 : forall K a b c d, 0 <= K <= 1000 -> - K <= a <= K -> - K <= b <= K -> - K <= c <= K -> - K <= d <= K -> B22 (a * b - c * d).
Proof.
  intros K a b c d HK A B C D. unfold B22.
  assert (P : forall x y, - K <= x <= K -> - K <= y <= K -> Z.abs (x * y) <= 1000 * 1000).
  { intros x y X Y. rewrite Z.abs_mul. apply Z.mul_le_mono_nonneg; lia. }
  pose proof (P a b A B). pose proof (P c d C D). lia.
Qed.
(* an integer normal component, as a float *)
Lemma norm_int : forall a b c d e f g h,
  Int.sub (Int.mul (Int.sub (Int.repr a) (Int.repr b)) (Int.sub (Int.repr c) (Int.repr d))) (Int.mul (Int.sub (Int.repr e) (Int.repr f)) (Int.sub (Int.repr g) (Int.repr h)))
  = Int.repr ((a - b) * (c - d) - (e - f) * (g - h)).
Proof. intros. rewrite !sub_repr, !mul_repr, sub_repr. reflexivity. Qed.
Lemma bop_sub : forall ge m a b (K : val -> Prop), K (Vint (Int.sub a b)) -> bop ge m Osub tint tint (Vint a) (Vint b) K.
Proof. intros ge m a b K H. exact H. Qed.
Lemma bop_mul : forall ge m a b (K : val -> Prop), K (Vint (Int.mul a b)) -> bop ge m Omul tint tint (Vint a) (Vint b) K.
Proof. intros ge m a b K H. exact H. Qed.
(* its assignment (in one step: evs takes 30 s on the nested operators) *)
Lemma wp_norm : forall ge, (forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  forall en x p1 p2 p3 p4 p5 p6 p7 p8 a b c d e f g h (Q : post) L m,
  fnd L p1 = Some (Vint (Int.repr a)) -> fnd L p2 = Some (Vint (Int.repr b)) -> fnd L p3 = Some (Vint (Int.repr c)) -> fnd L p4 = Some (Vint (Int.repr d)) ->
  fnd L p5 = Some (Vint (Int.repr e)) -> fnd L p6 = Some (Vint (Int.repr f)) -> fnd L p7 = Some (Vint (Int.repr g)) -> fnd L p8 = Some (Vint (Int.repr h)) ->
  Q Out_normal (up x (Vsingle (si ((a - b) * (c - d) - (e - f) * (g - h)))) L) m ->
  let t p := Etempvar p tint in
  wp ge en (Sset x (Ecast (Ebinop Osub (Ebinop Omul (Ebinop Osub (t p1) (t p2) tint) (Ebinop Osub (t p3) (t p4) tint) tint)
                                       (Ebinop Omul (Ebinop Osub (t p5) (t p6) tint) (Ebinop Osub (t p7) (t p8) tint) tint) tint) tfloat)) Q L m.
Proof.
  intros ge HC en x p1 p2 p3 p4 p5 p6 p7 p8 a b c d e f g h Q L m H1 H2 H3 H4 H5 H6 H7 H8 H t. unfold t. apply wp_set; [ exact HC | ].
  cbn [evP typeof]. rewrite H1, H2, H3, H4, H5, H6, H7, H8.
  apply bop_sub, bop_sub, bop_mul, bop_sub, bop_sub, bop_mul, bop_sub. rewrite norm_int.
  intros v E. injection E as <-. exact H.
Qed.
Ltac norm n := eapply wp_norm; [ assumption | cbn [fnd up]; clo; reflexivity .. | ];
  match goal with |- context [Vsingle (si ?z)] => set (n := z) end; evs.

Section R.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bsp bsa : block.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Hypothesis Fas : is_fn ge SL._alloc_surface SL.f_alloc_surface.
(* sqrtf changes no memory (docs/TRUST.md 3.5) *)
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
(* and returns the rounded root: FpuValue.sqrtf_value (SurfNy.sqrtf_must) *)
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).

Definition Wrd (a : Z) : wr := fun ch b z v => (b = bsa /\ ch = Mint32 /\ z = 0 /\ exists i, v = Vint i) \/ in_srf P so a ch b z v.
Definition near (c : Z -> Z) (j z : Z) : Prop := c j - 224 * c 3 <= z <= c j + 1 + 224 * c 3.
(* a stored normal y is +-0 if the triangle is a line seen from above *)
Definition flat0 (x1 z1 x2 z2 x3 z3 : Z) (ny : float32) : Prop :=
  (z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2) = 0 -> Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0)) = true.
(* the x and z coordinates in slot a *)
Definition sverts (m : mem) (a : Z) (c : Z -> Z) : Prop := exists x1 x2 x3 z1 z2 z3,
  Mem.load Mint16signed m P (S0 + 48 * a + 10) = Some (Vint (Int.repr x1)) /\
  Mem.load Mint16signed m P (S0 + 48 * a + 16) = Some (Vint (Int.repr x2)) /\
  Mem.load Mint16signed m P (S0 + 48 * a + 22) = Some (Vint (Int.repr x3)) /\
  Mem.load Mint16signed m P (S0 + 48 * a + 14) = Some (Vint (Int.repr z1)) /\
  Mem.load Mint16signed m P (S0 + 48 * a + 20) = Some (Vint (Int.repr z2)) /\
  Mem.load Mint16signed m P (S0 + 48 * a + 26) = Some (Vint (Int.repr z3)) /\
  near c 0 x1 /\ near c 0 x2 /\ near c 0 x3 /\ near c 2 z1 /\ near c 2 z2 /\ near c 2 z3 /\
  exists ny, Mem.load Mfloat32 m P (S0 + 48 * a + 32) = Some (Vsingle ny) /\ flat0 x1 z1 x2 z2 x3 z3 ny.

Theorem read_run : forall m t m' vr V C B d k1 k2 k3 nv c a, 0 <= a < OW.SP_CAP -> 0 <= nv <= 200 ->
  (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> 1 <= c 3 <= 2 -> 0 <= d -> d + 6 <= 4294967295 ->
  0 <= k1 < nv -> 0 <= k2 < nv -> 0 <= k3 < nv ->
  Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr d)) ->
  Mem.load Mint16signed m B d = Some (Vint (Int.repr k1)) -> Mem.load Mint16signed m B (d + 2) = Some (Vint (Int.repr k2)) ->
  Mem.load Mint16signed m B (d + 4) = Some (Vint (Int.repr k3)) -> verts m V nv c (224 * c 3) ->
  Mem.load Mint32 m bsp 0 = Some (Vptr P so) -> Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_read_surface_data) [Vptr V (Ptrofs.repr 0); Vptr C (Ptrofs.repr 0)] t m' vr ->
  (vr = Vint (Int.repr 0) /\ m' = m)
  \/ (vr = Vptr P (Ptrofs.repr (S0 + 48 * a)) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr (a + 1)))
      /\ chain (Wrd a) m m' /\ sverts m' a c).
Proof.
  intros m t m' vr V C B d k1 k2 k3 nv c a Ha Hnv Hc Hr Hd1 Hd2 Hk1 Hk2 Hk3 LC L1 L2 L3 VT Lsp Lsa H.
  pose proof (lay no so LY) as Hl. unfold OW.SP_CAP in Ha.
  pose proof (Hc 0 ltac:(lia)) as C0. pose proof (Hc 1 ltac:(lia)) as C1. pose proof (Hc 2 ltac:(lia)) as C2. clear Hc.
  pose proof (VT k1 0 Hk1 ltac:(lia)) as (x1 & X1 & Rx1). pose proof (VT k1 1 Hk1 ltac:(lia)) as (y1 & Y1 & Ry1). pose proof (VT k1 2 Hk1 ltac:(lia)) as (z1 & Z1 & Rz1).
  pose proof (VT k2 0 Hk2 ltac:(lia)) as (x2 & X2 & Rx2). pose proof (VT k2 1 Hk2 ltac:(lia)) as (y2 & Y2 & Ry2). pose proof (VT k2 2 Hk2 ltac:(lia)) as (z2 & Z2 & Rz2).
  pose proof (VT k3 0 Hk3 ltac:(lia)) as (x3 & X3 & Rx3). pose proof (VT k3 1 Hk3 ltac:(lia)) as (y3 & Y3 & Ry3). pose proof (VT k3 2 Hk3 ltac:(lia)) as (z3 & Z3 & Rz3).
  clear VT.
  fstart SL.f_read_surface_data.
  Ltac gr := repeat first [ stp | lds | rewrite padd_repr; repeat (rewrite Int.signed_repr by num) | rewrite mul_repr; sx ].
  do 3 (stp; stp; stp; lds; stp; stp; rewrite ?padd_repr; repeat (rewrite Int.signed_repr by num); lds; stp; rewrite mul_repr; sx).
  do 9 (stp; stp; rewrite ?padd_repr; repeat (rewrite Int.signed_repr by num); lds).
  stp; norm na. stp; norm nb. stp; norm nc.
  assert (Ba : B22 na) by (unfold na; apply (cross_22 897); lia). assert (Bb : B22 nb) by (unfold nb; apply (cross_22 897); lia).
  assert (Bc : B22 nc) by (unfold nc; apply (cross_22 897); lia).
  assert (NB : forall f, (nb = 0 -> Float32.cmp Ceq f (Float32.of_bits (Int.repr 0)) = true) -> flat0 x1 z1 x2 z2 x3 z3 f) by (intros f Hf E; exact (Hf E)).
  clearbody na nb nc. 
  stp. stp. stp. repeat fop. fold (sumsq na nb nc). intros vq m2 EV. 
  pose proof (Hsv _ _ _ _ (sq_arg na nb nc Ba Bb Bc) EV) as ->. apply Hsq in EV. subst m2.
  stp. stp. stp.
  (* the least and greatest y are not tracked *)
  set (KR := [(SL._x1, Vint (Int.repr x1)); (SL._y1, Vint (Int.repr y1)); (SL._z1, Vint (Int.repr z1)); (SL._x2, Vint (Int.repr x2)); (SL._y2, Vint (Int.repr y2));
    (SL._z2, Vint (Int.repr z2)); (SL._x3, Vint (Int.repr x3)); (SL._y3, Vint (Int.repr y3)); (SL._z3, Vint (Int.repr z3));
    (SL._ny, Vsingle (si nb)); (SL._mag, Vsingle (Float32.sqrt (sumsq na nb nc)))]).
  clear X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 L1 L2 L3 LC.
  Ltac ymid KR m := apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub KR L);
    [ stp; anyv; lazymatch goal with |- if ?c then _ else _ => destruct c | _ => apply cond_any end; stp; (split; [ reflexivity | split; [ reflexivity | unfold KR; known ] ])
    | let o := fresh "o" in let L := fresh "L" in let mm := fresh "mm" in let Sb := fresh "Sb" in
      intros o L mm (-> & -> & Sb); apply (wp_weak _ _ _ _ _ _ _ Sb); clear Sb L; unfold KR ].
  ymid KR m. ymid KR m. stp. stp. ymid KR m. ymid KR m.
  stp. stp. intros vb Eb.
  change (Some (Val.of_bool (Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq na nb nc))) dtiny)) = Some vb) in Eb. injection Eb as <-.
  destruct (Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq na nb nc))) dtiny) eqn:CB;
    [ change (Val.of_bool true) with (Vint Int.one) | change (Val.of_bool false) with (Vint Int.zero) ]; evs; stp.
  { unfold Post; evs. left. split; reflexivity. }
  stp. stp. intros v1 E1. change (Some (Vfloat (Float.div done (Float.of_single (Float32.sqrt (sumsq na nb nc))))) = Some v1) in E1. injection E1 as <-. evs.
  intros v1 E1. change (Some (Vsingle (recip (Float32.sqrt (sumsq na nb nc)))) = Some v1) in E1. injection E1 as <-. evs.
  stp. sany. stp. stp. fop.
  assert (NF : flat0 x1 z1 x2 z2 x3 z3 (Float32.mul (si nb) (recip (Float32.sqrt (sumsq na nb nc))))).
  { apply NB. intros E. revert CB. rewrite E. exact (ny_flat na nc Ba Bc). }
  clear NB. 
  revert NF. generalize (Float32.mul (si nb) (recip (Float32.sqrt (sumsq na nb nc)))) as nyf. intros nyf NF.
  stp. sany. stp. stp. stp.
  callee Fas m2 EV. apply (alloc_surface_run ge Hcenv P no so LY bsp bsa Ssp Ssa m _ m2 _ a Ha Lsp Lsa) in EV as (-> & m1 & Q1 & Ch & _).
  pose proof (Gl _ _ Ssa) as Nsa.
  assert (Lsa2 : Mem.load Mint32 m2 bsa 0 = Some (Vint (Int.repr (a + 1)))).
  { rewrite (chain_load (in_srf P so a) Mint32 bsa 0 _ _ ltac:(intros ? ? ? ? (E & _); left; congruence) Ch).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Q1). cbn [Val.load_result]. rewrite add_repr. reflexivity. }
  assert (Ch2 : chain (Wrd a) m m2).
  { eapply ch_cons; [ | exact Q1 | eapply chain_impl; [ | exact Ch ]; intros ? ? ? ? I; right; exact I ].
    left. repeat (split; [ reflexivity | ]). eexists; reflexivity. }
  unfold sverts, near in Post. unfold Wrd, in_srf in *.
  assert (Hw : 0 <= S0 + 48 * a /\ S0 + 48 * a + 48 <= 4294967295) by lia.
  subst Post. clear Q1 Ch m1 Lsp Lsa. clear - Hcenv Nsa Hw Lsa2 Ch2 Hr C0 C1 C2 Rx1 Rx2 Rx3 Ry1 Ry2 Ry3 Rz1 Rz2 Rz3 NF.
  revert Hw Ch2 Lsa2. generalize (S0 + 48 * a) as w. generalize (Vint (Int.repr (a + 1))) as sa1. intros sa1 w Hw Ch2 Lsa2.
  Ltac gw := repeat first [ stp | rewrite padd_repr; repeat (rewrite Int.signed_repr by num) | (split; [ reflexivity | ]); evs ].
  do 9 (gw; stoh). gw; anyv; stou. gw; fop; stof. do 4 (gw; anyv; stou). gw.
  right. split; [ reflexivity | split; [ assumption | split ] ].
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. eapply chain_app; [ exact Ch2 | ].
    repeat (eapply ch_cons; [ | eassumption | ]); [ .. | apply ch_nil ]; (right; split; [ reflexivity | cbn [size_chunk]; lia ]).
  - exists x1, x2, x3, z1, z2, z3. repeat (split; [ first [ kept | assumption ] | ]). exists nyf. split; [ kept | exact NF ].
Qed.
End R.
