(* ===================================================================== *)
(* SurfTov (GOAL 2): transform_object_vertices, from its generated body   *)
(* (2026-12-25): every vertex written to vertexData is within 448 units   *)
(* of the object's position; stores go to vertexData, the data pointer    *)
(* and the object's throwMatrix / transform.                              *)
(* ===================================================================== *)
From Coq Require Import Reals Lra ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTurn SurfWind.
Import ListNotations.
Local Open Scope Z_scope.

(* a store of a known 32-bit value: its load is known too *)
Ltac stov := let m1 := fresh "mm" in let S := fresh "S" in
  intros m1 S; ofs S; mv S;
  match type of S with Mem.store ?ch ?m ?b ?z ?v = _ =>
    let K := fresh "K" in assert (K : Mem.load ch m1 b z = Some v) by (rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity) end; evs.
Ltac lds := ldk; evs.
Ltac ent A i j := let f := fresh "q" in let L := fresh "L" in let B := fresh "B" in pose proof (A i j ltac:(lia) ltac:(lia)) as (f & L & B).

Ltac gor1 := first [ stp | lds | fop | rewrite padd_repr | (split; [ reflexivity | ]); evs ].
(* hides a conditional range from lia, which would split on it *)
Definition later (P : Prop) : Prop := P.
Ltac hide RR := match type of RR with ?T => change (later T) in RR end.
Ltac cst2 lo hi E z R := match type of E with sem_cast (Vsingle ?f) _ _ _ = _ => match goal with HH : ?Q -> fin ?a ?b f /\ ev ?rv f |- _ => apply (cast_ev2 Q _ _ rv lo hi a b _) in E as (z & -> & R); [ | .. | exact HH ] end end.
Ltac vtx BB KK ca VSi := let v := fresh in let E := fresh in let z := fresh "z" in let R := fresh "R" in
  intros v E; cst2 (ca - KK) (ca + 1 + KK) E z R;
    [ let RR := fresh "RR" in destruct R as (R & RR); hide RR | clear VSi; lia | clear VSi; lia
      | eapply (dot_fin _ _ _ BB KK ca (ca + 1)); [ .. | eassumption | eassumption | eassumption | eassumption ]; first [ exact VSi | clear VSi; lia ] ];
  evs; sx; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S;
  let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K; rewrite (sext_small z) in K by lia; evs.

(* the y of a vertex: vtx, and with no tilt and vertex y 0 it is the matrix's own y *)
Ltac vtxy BB KK ca VSi tt y HZ := let v := fresh in let E := fresh in let z := fresh "z" in let R := fresh "R" in let HY := fresh "HY" in
  intros v E;
  assert (HY : BB <= 1 -> y = 0 -> Some v = YY tt) by
    (let Q := fresh in let Ey := fresh in intros Q Ey; destruct (HZ Q) as (? & ?); rewrite Ey in E;
     match type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (YY f = Some v) in E end; rewrite <- E; unfold YY;
     erewrite flat_int; [ reflexivity | lia | lia | eassumption | eassumption | eassumption | match goal with B : fin _ _ tt |- _ => exact (proj1 B) end ]);
  cst2 (ca - KK) (ca + 1 + KK) E z R;
    [ let RR := fresh "RR" in destruct R as (R & RR); hide RR | clear VSi; lia | clear VSi; lia
      | eapply (dot_fin _ _ _ BB KK ca (ca + 1)); [ .. | eassumption | eassumption | eassumption | eassumption ]; first [ exact VSi | clear VSi; lia ] ];
  evs; sx; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S;
  let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K; rewrite (sext_small z) in K by lia; evs.

(* the three coordinates of a vertex under an untilted matrix *)
Lemma dots : forall (c : Z -> Z) s g x y zz q q0 q1 q2 q3 q4 q5 q6 q7 t0 t1 t2, 0 <= s <= 8 -> 1 <= c 3 <= 2 -> -20000 <= c 0 <= 20000 -> -20000 <= c 2 <= 20000 -> -20001 <= c 4 -> c 5 <= 20001 ->
  -32768 <= x < 32768 -> -32768 <= y < 32768 -> -32768 <= zz < 32768 ->
  fb (c 3 * s) q -> fb (c 3 * s) q1 -> fb (c 3 * s) q5 -> fb (c 3 * s) q7 ->
  (c 3 <= 1 -> (fb 0 q0 /\ fb 0 q6) /\ (fb 0 q2 /\ fb 0 q4) /\ fin (c 3 * s) (c 3 * s) q3) ->
  fin (c 0) (c 0 + 1) t0 -> fin (c 4) (c 5) t1 -> fin (c 2) (c 2 + 1) t2 ->
  gok s c g -> (c 3 <= 1 -> (ev (t_c g) q /\ ev (Ropp (t_s g)) q1 /\ ev (t_s g) q5 /\ ev (t_c g) q7) /\ ev (t_x g) t0 /\ ev (t_y g) t1 /\ ev (t_z g) t2) ->
  (c 3 <= 1 -> fin (c 0 - s * (Z.abs x + Z.abs zz)) (c 0 + 1 + s * (Z.abs x + Z.abs zz)) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q) (Float32.mul (Float32.of_int (Int.repr y)) q2)) (Float32.mul (Float32.of_int (Int.repr zz)) q5)) t0) /\ ev (dt (t_c g) (t_s g) (t_x g) x zz) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q) (Float32.mul (Float32.of_int (Int.repr y)) q2)) (Float32.mul (Float32.of_int (Int.repr zz)) q5)) t0))
  /\ (c 3 <= 1 -> fin (c 4 + s * y) (c 5 + s * y) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q0) (Float32.mul (Float32.of_int (Int.repr y)) q3)) (Float32.mul (Float32.of_int (Int.repr zz)) q6)) t1) /\ ev (dt (IZR s) 0 (t_y g) y 0) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q0) (Float32.mul (Float32.of_int (Int.repr y)) q3)) (Float32.mul (Float32.of_int (Int.repr zz)) q6)) t1))
  /\ (c 3 <= 1 -> fin (c 2 - s * (Z.abs x + Z.abs zz)) (c 2 + 1 + s * (Z.abs x + Z.abs zz)) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q1) (Float32.mul (Float32.of_int (Int.repr y)) q4)) (Float32.mul (Float32.of_int (Int.repr zz)) q7)) t2) /\ ev (dt (Ropp (t_s g)) (t_c g) (t_z g) x zz) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) q1) (Float32.mul (Float32.of_int (Int.repr y)) q4)) (Float32.mul (Float32.of_int (Int.repr zz)) q7)) t2)).
Proof.
  intros c s g x y zz q q0 q1 q2 q3 q4 q5 q6 q7 t0 t1 t2 Hs Hr C0 C2 H4 H5 SX SY SZ A0 A1 A5 A7 U T0 T1 T2 G SE.
  assert (E : c 3 <= 1 -> c 3 * s = s) by (intros Q; replace (c 3) with 1 by lia; lia).
  assert (TB : forall a b t, -20001 <= a -> b <= 20001 -> (IZR a <= t <= IZR b)%R -> (Rabs t <= 30000)%R).
  { intros a b t Ha Hb (L & U'). apply IZR_le in Ha, Hb. apply Rabs_le. split; lra. }
  split; [ | split ]; intros Q; destruct (U Q) as ((X0 & X2) & (Y0 & Y2) & B); rewrite (E Q) in *;
    destruct (SE Q) as ((V0 & V1 & V5 & V7) & W0 & W1 & W2); destruct (G Q) as (_ & (AC & AS) & (R0 & R1 & R2)); clear G SE U;
    (split; [ first [ apply dotx_fin | apply doty_fin ]; first [ assumption | lia ] | ]).
  - apply (evx _ _ _ _ _ _ s); try assumption. refine (TB _ _ _ _ _ R0); lia.
  - apply (evy _ _ _ _ s); try assumption. refine (TB _ _ _ _ _ R1); lia.
  - apply (evx _ _ _ _ _ _ s); try assumption; [ rewrite Rabs_Ropp; exact AS | ]. refine (TB _ _ _ _ _ R2); lia.
Qed.
(* the matrix behind g *)
Definition sees (m : mem) (b : block) (s : Z) (c : Z -> Z) (g : trn) : Prop := c 3 <= 1 -> exists f0 f2 g0 g2 t0 t1 t2,
  (Mem.load Mfloat32 m b (0 + 16 * 0 + 4 * 0) = Some (Vsingle f0) /\ Mem.load Mfloat32 m b (0 + 16 * 0 + 4 * 2) = Some (Vsingle f2)
   /\ Mem.load Mfloat32 m b (0 + 16 * 2 + 4 * 0) = Some (Vsingle g0) /\ Mem.load Mfloat32 m b (0 + 16 * 2 + 4 * 2) = Some (Vsingle g2))
  /\ (Mem.load Mfloat32 m b (0 + 48 + 4 * 0) = Some (Vsingle t0) /\ Mem.load Mfloat32 m b (0 + 48 + 4 * 1) = Some (Vsingle t1) /\ Mem.load Mfloat32 m b (0 + 48 + 4 * 2) = Some (Vsingle t2))
  /\ (ev (t_c g) f0 /\ ev (Ropp (t_s g)) f2 /\ ev (t_s g) g0 /\ ev (t_c g) g2) /\ ev (t_x g) t0 /\ ev (t_y g) t1 /\ ev (t_z g) t2.
Lemma sees_of : forall m b s c, 0 <= s -> 1 <= c 3 -> mat m b 0 (c 3 * s) c -> exists g, gok s c g /\ sees m b s c g.
Proof.
  intros m b s c Hs H1 (A & T & Z). destruct (Z_le_gt_dec (c 3) 1) as [Q | Q]; [ | exists (Trn 0 0 0 0 0); split; intros Q'; lia ].
  destruct (Z Q) as (_ & (C & S & f0 & f2 & g0 & g2 & L0 & L1 & L2 & L3 & (V0 & V2 & W0 & W2) & Bg)). assert (E : c 3 * s = s) by (replace (c 3) with 1 by lia; lia). rewrite E in *.
  destruct (T 0 ltac:(lia)) as (t0 & T0 & (F0 & B0) & _). destruct (T 1 ltac:(lia)) as (t1 & T1 & _ & B1). destruct (T 2 ltac:(lia)) as (t2 & T2 & (F2 & B2) & _). destruct (B1 eq_refl) as (F1 & B1').
  destruct (A 0 0 ltac:(lia) ltac:(lia)) as (a & La & (_ & Ba)). destruct (A 2 0 ltac:(lia) ltac:(lia)) as (d & Ld & (_ & Bd)).
  assert (a = f0) by congruence. assert (d = g0) by congruence. subst a d.
  exists (Trn C S (Binary.B2R 24 128 t0) (Binary.B2R 24 128 t1) (Binary.B2R 24 128 t2)). split; intros _; cbn [t_c t_s t_x t_y t_z].
  - split; [ exact Bg | split; [ | exact (conj B0 (conj B1' B2)) ] ]. destruct V0 as (_ & <-). destruct W0 as (_ & <-). exact (conj Ba Bd).
  - exists f0, f2, g0, g2, t0, t1, t2. exact (conj (conj L0 (conj L1 (conj L2 L3))) (conj (conj T0 (conj T1 T2)) (conj (conj V0 (conj V2 (conj W0 W2))) (conj (conj F0 eq_refl) (conj (conj F1 eq_refl) (conj F2 eq_refl)))))).
Qed.
Lemma sees_keep : forall F m m' b s c g, fr F m m' -> (forall z, ~ F b z) -> sees m b s c g -> sees m' b s c g.
Proof.
  intros F m m' b s c g H N A Q. destruct (A Q) as (f0 & f2 & g0 & g2 & t0 & t1 & t2 & (L0 & L1 & L2 & L3) & (T0 & T1 & T2) & V). exists f0, f2, g0, g2, t0, t1, t2.
  pose proof (fun z v L => fr_keep _ _ _ Mfloat32 b z v H L (fun i _ => N i)) as K.
  exact (conj (conj (K _ _ L0) (conj (K _ _ L1) (conj (K _ _ L2) (K _ _ L3)))) (conj (conj (K _ _ T0) (conj (K _ _ T1) (K _ _ T2))) V)).
Qed.
Section T.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
Hypothesis Fbld : is_fn ge SL._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
Hypothesis Fscl : is_fn ge SL._obj_apply_scale_to_matrix OH.f_obj_apply_scale_to_matrix.
Variable bco : block.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis NcO : bco <> Ob.

(* where transform_object_vertices writes *)
Definition Fxf : reg := fun b z => rng Ob (oo + 80) 4 b z \/ rng Ob (oo + 540) 64 b z.
Definition Ftov (V C : block) (nv : Z) : reg := fun b z => rng V 0 (6 * nv) b z \/ rng C 0 4 b z \/ Fxf b z.
Definition scales (m : mem) (s : Z) : Prop :=
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m Ob (oo + 44 + 4 * j) = Some (Vsingle f) /\ fin s s f.
(* nv vertices, each within 448 of the origin once scaled by s and turned by
   any matrix with entries of at most 2 *)
Definition vs1 (s x y z : Z) : Prop := 2 * s * (Z.abs x + Z.abs y + Z.abs z) <= 448.
Definition vsmall (sh : Z -> Z) (nv s : Z) : Prop := forall i, 0 <= i < nv -> vs1 s (sh (2 + 3 * i)) (sh (3 + 3 * i)) (sh (4 + 3 * i)).

(* where a vertex of an untilted mesh ends: x and z within its horizontal reach, y its own scaled y; g is one turn for all of them *)
Definition vb (s : Z) (c : Z -> Z) (g : trn) (vx vy vz x y z : Z) : Prop := c 3 <= 1 ->
  (c 0 - s * (Z.abs vx + Z.abs vz) <= x <= c 0 + 1 + s * (Z.abs vx + Z.abs vz)
  /\ c 4 + s * vy <= y <= c 5 + s * vy /\ c 2 - s * (Z.abs vx + Z.abs vz) <= z <= c 2 + 1 + s * (Z.abs vx + Z.abs vz)) /\ gok s c g /\ vt s g vx vy vz x y z.
Definition vbs (m : mem) (V : block) (nv s : Z) (sh c : Z -> Z) (g : trn) : Prop := forall i, 0 <= i < nv -> exists x y z,
  Mem.load Mint16signed m V (6 * i) = Some (Vint (Int.repr x)) /\ Mem.load Mint16signed m V (6 * i + 2) = Some (Vint (Int.repr y))
  /\ Mem.load Mint16signed m V (6 * i + 4) = Some (Vint (Int.repr z)) /\ s16 x /\ s16 y /\ s16 z
  /\ vb s c g (sh (2 + 3 * i)) (sh (3 + 3 * i)) (sh (4 + 3 * i)) x y z.
Lemma vbs_keep : forall F m m' V nv s sh c g, fr F m m' -> (forall z, ~ F V z) -> vbs m V nv s sh c g -> vbs m' V nv s sh c g.
Proof using Type.
  intros F m m' V nv s sh c g H N A i Hi. destruct (A i Hi) as (x & y & z & X & Y & Z & R). exists x, y, z.
  split; [ | split; [ | split; [ | exact R ] ] ]; (eapply fr_keep; [ exact H | eassumption | intros q _; apply N ]).
Qed.

(* after a load: throwMatrix set, and `transform` built at c *)
Definition built (m : mem) (c : Z -> Z) : Prop :=
  exists tb to, Mem.load Mint32 m Ob (oo + 80) = Some (Vptr tb to) /\ mat m Ob (oo + 540) (c 3) c.
Lemma built_keep : forall F m m' c, fr F m m' -> (forall z, oo + 80 <= z < oo + 84 \/ oo + 540 <= z < oo + 604 -> ~ F Ob z) -> built m c -> built m' c.
Proof using Type.
  intros F m m' c H N (tb & to & A & MA). exists tb, to. split.
  - apply (fr_keep _ _ _ _ _ _ _ H A). cbn [size_chunk]. intros i Hi. apply N. clear - Hi. lia.
  - apply (mat_keep _ _ _ _ _ _ _ H MA). intros i Hi. apply N. clear - Hi. lia.
Qed.

Theorem transform_run : forall m t m' vr V C B O len sh nv s c,
  0 <= s <= 8 -> 0 <= nv <= 200 -> (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) -> -20001 <= c 4 -> c 5 <= 20001 ->
  2 + 3 * nv <= len -> sh 1 = nv -> 0 <= O -> O + 2 * len <= 4294967295 -> vsmall sh nv s ->
  V <> Ob -> C <> Ob -> B <> Ob -> B <> V -> B <> C -> V <> C -> bco <> V -> bco <> C ->
  (forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> V /\ b <> C) ->
  dat m B O len sh -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr (O + 2))) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> scales m s -> xf_ok Ob oo m c -> sine_ok ge m -> Mem.valid_block m V ->
  eval_funcall function_entry2 ge m (Internal SL.f_transform_object_vertices) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  fr (Ftov V C nv) m m' /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (O + 2 * (2 + 3 * nv)))) /\ verts m' V nv c (224 * c 3) /\ built m' c
  /\ (exists Y, s16 Y /\ (c 3 * s <= 1 -> flat sh nv -> one_y m' V nv Y)) /\ exists g, vbs m' V nv s sh c g.
Proof.
  intros m t m' vr V C B O len sh nv s c Hs Hnv Hc H4 H5 Hlen Snv HO1 HO2 VS N1 N2 N3 N4 N5 N6 N7 N8 SinL DT LC LO SC XF Sn VV H.
  destruct (SC 0 ltac:(lia)) as (s0 & S0 & Bs0). destruct (SC 1 ltac:(lia)) as (s1 & S1 & Bs1). destruct (SC 2 ltac:(lia)) as (s2 & S2 & Bs2).
  pose proof (xf_r _ _ _ _ XF) as Hr. destruct (DT 1 ltac:(lia)) as (LN & _). rewrite Snv in LN.
  pose proof (load_valid _ _ _ _ _ S0) as VO. pose proof (load_valid _ _ _ _ _ LC) as VC. pose proof (load_valid _ _ _ _ _ LO) as Vco.
  pose proof (load_valid _ _ _ _ _ LN) as VB.
  assert (Snv' : sh 1 - nv = 0) by lia. clear Snv.
  fstartv SL.f_transform_object_vertices.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b) |- _ => rename b into bm; rename A1 into Al1; rename x into ma end.
  assert (Nm : ~ Mem.valid_block m bm) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (M1 : bm <> Ob /\ bm <> V /\ bm <> C /\ bm <> B /\ bm <> bco) by (repeat split; congruence). destruct M1 as (M1 & M2 & M3 & M4 & M5).
  pose proof (fr_alloc (fun _ _ => False) _ _ _ _ Al1) as F0.
  apply (alloc_keep _ _ _ _ _ _ _ _ Al1) in LC, LO, LN.
  assert (DTa : dat ma B O len sh) by (eapply dat_keep; [ exact F0 | auto | exact DT ]).
  assert (Sna : sine_ok ge ma) by (eapply sine_alloc; eassumption).
  assert (XFa : xf_ok Ob oo ma c).
  { destruct XF as [(A & PO & AN) | (tb & to & A & MA & _)]; [ left | right; exists tb, to ]; (split; [ eapply alloc_keep; eassumption | split; [ | try exact Hr ] ]).
    2: { revert AN. apply ang_impl. intros z _ L. eapply alloc_keep; eassumption. }
    - intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ eapply alloc_keep; eassumption | exact Bf ].
    - eapply mat_keep; [ exact F0 | exact MA | auto ]. }
  assert (SCa : scales ma s) by (intros j Hj; destruct (SC j Hj) as (f & L & Bf); exists f; split; [ eapply alloc_keep; eassumption | exact Bf ]).
  clear S0 S1 S2 s0 s1 s2 Bs0 Bs1 Bs2 XF Sn DT SC.
  go. rewrite ?padd_repr in *. stov.
  assert (F1 : fr (rng C 0 4) ma mm) by (eapply fr_store; [ exact S | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
  assert (NOC : forall z, ~ rng C 0 4 Ob z) by (intros z (E & _); congruence).
  assert (XFb : xf_ok Ob oo mm c).
  { destruct XFa as [(A & PO & AN) | (tb & to & A & MA & _)]; [ left | right; exists tb, to ]; (split; [ exact (fr_keep _ _ _ _ _ _ _ F1 A (fun i _ => NOC i)) | split; [ | try exact Hr ] ]).
    2: { revert AN. apply ang_impl. intros z _ L. exact (fr_keep _ _ _ _ _ _ _ F1 L (fun i _ => NOC i)). }
    - intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ exact (fr_keep _ _ _ _ _ _ _ F1 L (fun i _ => NOC i)) | exact Bf ].
    - exact (mat_keep _ _ _ _ _ _ _ F1 MA (fun i _ => NOC i)). }
  assert (SCb : scales mm s) by (intros j Hj; destruct (SCa j Hj) as (f & L & Bf); exists f; split; [ exact (fr_keep _ _ _ _ _ _ _ F1 L (fun i _ => NOC i)) | exact Bf ]).
  assert (DTb : dat mm B O len sh) by (eapply dat_keep; [ exact F1 | intros z _ (E & _); congruence | exact DTa ]).
  assert (Snb : sine_ok ge mm) by (eapply sine_keep; [ exact F1 | intros b z Es (-> & _); exact (proj2 (SinL _ Es) eq_refl) | exact Sna ]).
  clear XFa SCa DTa Sna NOC.
  stp. stp. lds. try replace (O + 2 + 2 * 1) with (O + 4) in * by lia. try replace (O + 2 + 2) with (O + 4) in * by lia.
  (* the transform is there, built now or before *)
  apply wp_mid with (R := fun o L mm2 => o = Out_normal /\ built mm2 c /\ fr Fxf mm mm2 /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._objectTransform, Vptr Ob (Ptrofs.repr (oo + 540)));
          (SL._numVertices, Vint (Int.repr nv)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4)))] L).
  { stp. stp. gl. evs. lds. stp. stp. destruct XFb as [(A & PO & AN) | (tb & to & A & MA & _)].
    - lds. stp. intros v Ev. apply oeq_00 in Ev as ->. evs. stp. stp. stp. gl. evs. lds.
      stp. split; [ reflexivity | ]. evs. stov.
      assert (F2 : fr Fxf mm mm0) by (eapply fr_store; [ eassumption | intros i Hi; left; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
      stp. stp. gl. evs. lds. stp. sx. callee Fbld m5 EV.
      apply (build_run ge Hcenv Ob oo Hoo SinOb Frot mm0 _ m5 _ c) in EV as (F3 & MA).
      + split; [ reflexivity | split; [ | split; [ | known ] ] ].
        { do 2 eexists. split; [ | exact MA ]. eapply fr_keep; [ exact F3 | match goal with S : Mem.store _ mm _ _ _ = Some mm0 |- _ => pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K9; cbn [Val.load_result] in K9; match type of K9 with Mem.load _ _ _ ?z = _ => replace (oo + 80) with z by num end; exact K9 end | ].
          cbn [size_chunk]. intros i Hi (_ & Q). lia. }
        eapply fr_trans; [ exact F2 | ].
        eapply fr_impl; [ | exact F3 ]. intros b z _ I. right. exact I.
      + eapply sine_keep; [ exact F2 | intros b z Es [(-> & _) | (-> & _)]; exact (SinOb _ Es eq_refl) | exact Snb ].
      + intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ ltac:(eassumption)); [ exact L | right; cbn [size_chunk]; lia ].
      + revert AN. apply ang_impl. intros z Hz L. rewrite (Mem.load_store_other _ _ _ _ _ _ ltac:(eassumption)); [ exact L | right; cbn [size_chunk]; lia ].
    - lds. stp. intros v Ev. apply oeq_p0 in Ev as ->. evs. stp. split; [ reflexivity | split; [ exists tb, to; exact (conj A MA) | split; [ apply fr_refl | known ] ] ]. }
  intros o L mm2 (-> & BT & F2 & Sb). assert (MA : mat mm2 Ob (oo + 540) (c 3) c) by (destruct BT as (? & ? & _ & Q); exact Q). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L XFb.
  assert (NOF : forall b z, b <> Ob -> ~ Fxf b z) by (intros b z Nb [(E & _) | (E & _)]; exact (Nb E)).
  pose proof (fr_keep _ _ _ _ _ _ _ F2 H (fun i _ => NOF B i N3)) as LN2.
  pose proof (fr_keep _ _ _ _ _ _ _ F2 H0 (fun i _ => NOF bco i NcO)) as LO2.
  pose proof (dat_keep _ _ _ _ _ _ _ F2 (fun z _ => NOF B z N3) DTb) as DT2.
  assert (SC2 : scales mm2 s).
  { intros j Hj. destruct (SCb j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ]. apply (fr_keep _ _ _ _ _ _ _ F2 L).
    cbn [size_chunk]. intros i Hi [(_ & Q) | (_ & Q)]; lia. }
  destruct (SC2 0 ltac:(lia)) as (s0 & S0 & Bs0). destruct (SC2 1 ltac:(lia)) as (s1 & S1 & Bs1). destruct (SC2 2 ltac:(lia)) as (s2 & S2 & Bs2).
  (* the scaled copy *)
  stp. stp. stp. gl. evs. lds. stp. pcast. pcast. rewrite ?padd_repr. callee Fscl m5 EV.
  apply (scale_run ge Hcenv Ob oo Hoo mm2 _ m5 _ c s bm s0 s1 s2 Hs Hr M1 MA) in EV as (F3 & MB); [ | kept | kept | kept | assumption | assumption | assumption ].
  assert (NOb : forall b z, b <> bm -> ~ rng bm 0 64 b z) by (intros b z Nb (E & _); exact (Nb E)).
  pose proof (dat_keep _ _ _ _ _ _ _ F3 (fun z _ => NOb B z (fun E => M4 (eq_sym E))) DT2) as DT5.
  assert (VV5 : Mem.valid_block m5 V).
  { apply (fr_valid _ _ _ _ F3), (fr_valid _ _ _ _ F2), (fr_valid _ _ _ _ F1), (fr_valid _ _ _ _ F0). exact VV. }
  clear S0 S1 S2 s0 s1 s2 Bs0 Bs1 Bs2 SC2 SCb DTb LN2 H H0 K DT2 LO2.
  assert (NOV : forall b z, b <> V -> ~ rng V 0 (6 * nv) b z) by (intros b z Nb (E & _); exact (Nb E)).
  pose proof MB as (_ & TM & ZM). destruct (TM 1 ltac:(lia)) as (ty & Ty & _). clear TM ZM.
  destruct (sees_of _ _ _ _ (proj1 Hs) (proj1 Hr) MB) as (gt & GO & SEE).
  set (FY := fun (mm : mem) (i : Z) => c 3 * s <= 1 -> flat sh nv -> forall i', 0 <= i' < i -> Mem.load Mint16signed mm V (6 * i' + 2 * 1) = YY ty).
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ fr (rng V 0 (6 * nv)) m5 mm /\ (verts mm V nv c (224 * c 3) /\ FY mm nv /\ vbs mm V nv s sh c gt) /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * nv)))] L).
  { apply wp_loop with (I := fun L mm => exists i, 0 <= i <= nv /\ fr (rng V 0 (6 * nv)) m5 mm /\ (verts mm V i c (224 * c 3) /\ FY mm i /\ vbs mm V i s sh c gt) /\
      lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * i))); (SL._vertexData, Vptr V (Ptrofs.repr (6 * i)));
            (SL._numVertices, Vint (Int.repr (nv - i)))] L).
    { exists 0. split; [ lia | split; [ apply fr_refl | split; [ split; [ intros i j Hi; lia | split; [ intros _ _ i' Hi; lia | intros i' Hi; lia ] ] | ] ] ].
      replace (O + 4 + 6 * 0) with (O + 4) by lia. replace (nv - 0) with nv by lia. known. }
    intros L mx (i & Hi & F4 & (VT & FYi & VBi) & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
    stp. stp. stp. stp. stp. rewrite sub_repr. stp. rewrite eq_repr0 by lia. destruct (Z.eqb_spec (nv - i) 0) as [E0 | E0].
    { stp. replace i with nv in * by lia. split; [ reflexivity | split; [ exact F4 | split; [ exact (conj VT (conj FYi VBi)) | known ] ] ]. }
    pose proof (mat_keep _ _ _ _ _ _ _ F4 MB (fun z _ => NOV bm z M2)) as (A & T & TZ).
    ent A 0 0. ent A 0 1. ent A 0 2. ent A 1 0. ent A 1 1. ent A 1 2. ent A 2 0. ent A 2 1. ent A 2 2.
    pose proof (T 0 ltac:(lia)) as (tt0 & T0 & Bt0 & _). pose proof (T 1 ltac:(lia)) as (tt1 & T1 & Bt1 & Bt1'). pose proof (T 2 ltac:(lia)) as (tt2 & T2 & Bt2 & _). specialize (Bt1' eq_refl). clear A T.
    assert (Et : tt1 = ty) by (pose proof (fr_keep _ _ _ _ _ _ _ F4 Ty (fun z _ => NOV bm z M2)); congruence). subst tt1.
    assert (HZ2 : c 3 <= 1 -> (fb 0 q0 /\ fb 0 q6) /\ (fb 0 q2 /\ fb 0 q4) /\ fin (c 3 * s) (c 3 * s) q3).
    { intros Q. destruct (TZ Q) as ((U1 & U2 & (g & G & Z)) & _).
      destruct (U1 0 (or_introl eq_refl)) as (g0 & G0 & Z0). destruct (U1 2 (or_intror eq_refl)) as (g2 & G2 & Z2).
      destruct (U2 0 (or_introl eq_refl)) as (h0 & H0 & Y0). destruct (U2 2 (or_intror eq_refl)) as (h2 & H2 & Y2). clear U1 U2.
      change (0 + 16 * 0 + 4) with (0 + 16 * 0 + 4 * 1) in G0. change (0 + 16 * 2 + 4) with (0 + 16 * 2 + 4 * 1) in G2.
      change (0 + 16 + 4 * 0) with (0 + 16 * 1 + 4 * 0) in H0. change (0 + 16 + 4 * 2) with (0 + 16 * 1 + 4 * 2) in H2.
      change (0 + 20) with (0 + 16 * 1 + 4 * 1) in G.
      assert (Eg0 : g0 = q0) by congruence. assert (Eg2 : g2 = q6) by congruence. assert (Eh0 : h0 = q2) by congruence. assert (Eh2 : h2 = q4) by congruence. assert (Eg : g = q3) by congruence.
      subst g0 g2 h0 h2 g. exact (conj (conj Z0 Z2) (conj (conj Y0 Y2) Z)). }
    assert (HZ : c 3 * s <= 1 -> fb 0 q0 /\ fb 0 q6).
    { intros Q. destruct (Z_le_gt_dec (c 3) 1) as [Q1 | Q1]; [ exact (proj1 (HZ2 Q1)) | ]. assert (Es : c 3 * s = 0) by (assert (X9 : 2 * s <= c 3 * s) by (apply Z.mul_le_mono_nonneg_r; lia); assert (s0' : s = 0) by (clear - X9 Q Hs; lia); rewrite s0'; apply Z.mul_0_r). rewrite Es in B1, B7. exact (conj B1 B7). }
    assert (HS : c 3 <= 1 -> (ev (t_c gt) q /\ ev (Ropp (t_s gt)) q1 /\ ev (t_s gt) q5 /\ ev (t_c gt) q7) /\ ev (t_x gt) tt0 /\ ev (t_y gt) ty /\ ev (t_z gt) tt2).
    { intros Q. destruct (sees_keep _ _ _ _ _ _ _ F4 (fun z => NOV bm z M2) SEE Q) as (f0 & f2 & g0 & g2 & a0 & a1 & a2 & (G0 & G2 & H0 & H2) & (I0 & I1 & I2) & EVs).
      assert (f0 = q) by congruence. assert (f2 = q1) by congruence. assert (g0 = q5) by congruence. assert (g2 = q7) by congruence.
      assert (a0 = tt0) by congruence. assert (a1 = ty) by congruence. assert (a2 = tt2) by congruence. subst f0 f2 g0 g2 a0 a1 a2. exact EVs. }
    clear TZ.
    pose proof (dat_keep _ _ _ _ _ _ _ F4 (fun z _ => NOV B z N4) DT5) as DT6.
    assert (Hi' : 0 <= i < nv) by (clear - Hi E0; lia). clear E0 Hi.
    assert (I2 : 0 <= 2 + 3 * i < len) by (clear - Hi' Hlen; lia).
    assert (I3 : 0 <= 3 + 3 * i < len) by (clear - Hi' Hlen; lia).
    assert (I4 : 0 <= 4 + 3 * i < len) by (clear - Hi' Hlen; lia).
    (* the three coordinates as variables: lia is slow on Int.repr (sh ..) *)
    assert (VX : exists x y z, Mem.load Mint16signed mx B (O + 2 * (2 + 3 * i)) = Some (Vint (Int.repr x)) /\
       Mem.load Mint16signed mx B (O + 2 * (3 + 3 * i)) = Some (Vint (Int.repr y)) /\ Mem.load Mint16signed mx B (O + 2 * (4 + 3 * i)) = Some (Vint (Int.repr z)) /\
       s16 x /\ s16 y /\ s16 z /\ vs1 s x y z /\ (sh (3 + 3 * i) = 0 -> y = 0)
       /\ (forall a b d, vb s c gt x y z a b d -> vb s c gt (sh (2 + 3 * i)) (sh (3 + 3 * i)) (sh (4 + 3 * i)) a b d)).
    { exists (sh (2 + 3 * i)), (sh (3 + 3 * i)), (sh (4 + 3 * i)). pose proof (DT6 _ I2) as (LX & SX). pose proof (DT6 _ I3) as (LY & SY).
      pose proof (DT6 _ I4) as (LZ & SZ). exact (conj LX (conj LY (conj LZ (conj SX (conj SY (conj SZ (conj (VS i Hi') (conj (fun E => E) (fun _ _ _ K => K))))))))). }
    destruct VX as (x & y & zz & LX & LY & LZ & SX & SY & SZ & VSi & Yz & VBz). clear DT6 I2 I3 I4. unfold s16 in SX, SY, SZ.
    (* one vertex, in a small context: products of variables slow lia down *)
    cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in L, L0, L1, L2, L3, L4, L5, L6, L7, T0, T1, T2.
    replace (O + 2 * (2 + 3 * i)) with (O + 4 + 6 * i) in LX by lia. replace (O + 2 * (3 + 3 * i)) with (O + 4 + 6 * i + 2) in LY by lia.
    replace (O + 2 * (4 + 3 * i)) with (O + 4 + 6 * i + 4) in LZ by lia.
    stp. apply wp_impl with (Q := fun o Lt mm' => o = Out_normal /\ exists z0 z1 z2,
      Mem.load Mint16signed mm' V (6 * i) = Some (Vint (Int.repr z0)) /\ Mem.load Mint16signed mm' V (6 * i + 2) = Some (Vint (Int.repr z1))
      /\ Mem.load Mint16signed mm' V (6 * i + 4) = Some (Vint (Int.repr z2))
      /\ c 0 - 224 * c 3 <= z0 <= c 0 + 1 + 224 * c 3 /\ c 1 - 224 * c 3 <= z1 <= c 1 + 1 + 224 * c 3 /\ c 2 - 224 * c 3 <= z2 <= c 2 + 1 + 224 * c 3
      /\ (c 3 * s <= 1 -> y = 0 -> Some (Vint (Int.repr z1)) = YY ty) /\ vb s c gt x y zz z0 z1 z2
      /\ fr (rng V (6 * i) 6) mx mm'
      /\ lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * i + 6))); (SL._vertexData, Vptr V (Ptrofs.repr (6 * i + 6)));
            (SL._numVertices, Vint (Int.repr (nv - i - 1)))] Lt).
    { assert (Hp : 0 <= O + 4 + 6 * i /\ O + 4 + 6 * i + 6 <= 4294967295) by (clear - Hi' HO1 HO2 Hlen; lia).
      assert (Hw : 0 <= 6 * i <= 1200) by (clear - Hi' Hnv; lia).
      pose proof (Hc 0 ltac:(lia)) as C0. pose proof (Hc 1 ltac:(lia)) as C1. pose proof (Hc 2 ltac:(lia)) as C2.
      clear - Hcenv Hp Hw M2 N4 L L0 L1 L2 L3 L4 L5 L6 L7 B0 B1 B2 B3 B4 B5 B6 B7 B8 T0 T1 T2 Bt0 Bt1 Bt1' Bt2 LX LY LZ SX SY SZ VSi C0 C1 C2 Hs Hr HZ HZ2 H4 H5 HS GO.
      unfold vb.
      destruct (dots c s gt x y zz _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr C0 C2 H4 H5 SX SY SZ B0 B2 B6 B8 HZ2 Bt0 Bt1' Bt2 GO HS) as (E0 & E1 & E2).
      clear HZ2 Bt1' H4 H5 HS.
      assert (HB : 0 <= c 3 * s) by nia. assert (HK : 0 <= 224 * c 3 <= 448) by lia.
      assert (VSk : c 3 * s * (Z.abs x + Z.abs y + Z.abs zz) <= 224 * c 3) by (unfold vs1 in VSi; nia). clear VSi Hr Hs.
      revert HZ HB HK VSk B0 B1 B2 B3 B4 B5 B6 B7 B8. generalize (c 3 * s) as BB. generalize (224 * c 3) as KK. intros KK BB HZ HB HK VSi B0 B1 B2 B3 B4 B5 B6 B7 B8.
      revert Hp Hw LX LY LZ. generalize (O + 4 + 6 * i) as p. generalize (6 * i) as w. generalize (nv - i) as kk. intros kk w p Hp Hw LX LY LZ.
      revert C0 C1 C2 Bt0 Bt1 Bt2 E0 E1 E2. generalize (c 0) as c0. generalize (c 1) as c1. generalize (c 2) as c2. intros c2 c1 c0 C0 C1 C2 Bt0 Bt1 Bt2 E0 E1 E2.
      repeat gor1. vtx BB KK c0 VSi.
      repeat gor1.
      vtxy BB KK c1 VSi ty y HZ.
      repeat gor1.
      vtx BB KK c2 VSi.
      split; [ reflexivity | ]. exists z, z0, z1.
      split; [ assumption | split; [ kept | split; [ kept | split; [ assumption | split; [ assumption | split; [ assumption | split; [ assumption | split; [ intros Q; unfold later in *; repeat match goal with K : c 3 <= 1 -> _ |- _ => specialize (K Q) end; match goal with Kx : _ /\ z = _, Ky : _ /\ z0 = _, Kz : _ /\ z1 = _ |- _ => exact (conj (conj (proj1 Kx) (conj (proj1 Ky) (proj1 Kz))) (conj GO (conj (proj2 Kx) (conj (proj2 Ky) (proj2 Kz))))) end | split ] ] ] ] ] ] ] ].
      { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]). }
      change (Int.signed (Int.repr 1)) with 1. replace (p + 2 * 1 + 2 * 1 + 2 * 1) with (p + 6) by lia. replace (w + 2 * 1 + 2 * 1 + 2 * 1) with (w + 6) by lia. known. }
    clear L L0 L1 L2 L3 L4 L5 L6 L7 T0 T1 T2 LX LY LZ HZ HZ2 B0 B1 B2 B3 B4 B5 B6 B7 B8 Bt0 Bt1 Bt1' Bt2 VSi SX SY SZ.
    intros o Lt mm' (-> & z0 & z1 & z2 & K0 & K1 & K2 & R0 & R1 & R2 & HY & VBn & F5 & Sb). stp. exists (i + 1). split; [ lia | ].
    split; [ eapply fr_trans; [ exact F4 | eapply fr_impl; [ | exact F5 ]; intros b z _ (-> & Hz); split; [ reflexivity | lia ] ] | ].
    split; [ split; [ | split ] | ].
    - intros i' j Hi2 Hj. destruct (Z.eq_dec i' i) as [-> | Ni].
      + revert j Hj. apply cases3; [ exists z0 | exists z1 | exists z2 ]; (split; [ | assumption ]).
        * replace (6 * i + 2 * 0) with (6 * i) by lia. exact K0.
        * exact K1.
        * exact K2.
      + destruct (VT i' j ltac:(lia) Hj) as (z & Lz & Rz). exists z. split; [ | exact Rz ].
        apply (fr_keep _ _ _ _ _ _ _ F5 Lz). cbn [size_chunk]. intros q0' Hq (_ & Q). clear - Hq Q Hj Ni Hi2. lia.
    - intros Q FL i' Hi2. destruct (Z.eq_dec i' i) as [-> | Ni].
      + rewrite <- (HY Q (Yz (FL i Hi'))). exact K1.
      + pose proof (FYi Q FL i' ltac:(lia)) as Lz. destruct (VT i' 1 ltac:(lia) ltac:(lia)) as (z & Lz' & _). rewrite Lz' in Lz. rewrite <- Lz.
        apply (fr_keep _ _ _ _ _ _ _ F5 Lz'). cbn [size_chunk]. intros q0' Hq (_ & Q'). clear - Hq Q' Ni Hi2. lia.
    - intros i' Hi2. destruct (Z.eq_dec i' i) as [-> | Ni].
      + assert (SS : s16 z0 /\ s16 z1 /\ s16 z2).
        { pose proof (Hc 0 (conj (Z.le_refl 0) eq_refl)) as C0. pose proof (Hc 1 (conj Z.le_0_1 eq_refl)) as C1. pose proof (Hc 2 (conj Z.le_0_2 eq_refl)) as C2.
          clear - C0 C1 C2 R0 R1 R2 Hr. unfold s16. repeat split; lia. }
        destruct SS as (SS0 & SS1 & SS2). exists z0, z1, z2.
        exact (conj K0 (conj K1 (conj K2 (conj SS0 (conj SS1 (conj SS2 (VBz _ _ _ VBn))))))).
      + destruct (VBi i' ltac:(lia)) as (a & b & d & La & Lb & Ld & Q). exists a, b, d.
        split; [ | split; [ | split; [ | exact Q ] ] ]; (eapply fr_keep; [ exact F5 | eassumption | ]; cbn [size_chunk]; intros q0' Hq (_ & Q'); clear - Hq Q' Ni Hi2; lia).
    - replace (O + 4 + 6 * (i + 1)) with (O + 4 + 6 * i + 6) by lia. replace (6 * (i + 1)) with (6 * i + 6) by lia.
      replace (nv - (i + 1)) with (nv - i - 1) by lia. exact Sb. }
  (* the data pointer moves past the vertices *)
  intros o L mx (-> & F4 & (VT & FYi & VBi) & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  stp. split; [ reflexivity | ]. evs. stov. unfold Post; evs. intros mf Hf. apply fr_frees in Hf. clear Post.
  assert (F5 : fr (rng C 0 4) mx mm0) by (eapply fr_store; [ eassumption | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - apply fr_new.
    eapply fr_trans; [ eapply fr_impl; [ | exact F0 ]; intros b z _ [] | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; intros b z _ I; left; right; left; exact I | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact F2 ]; intros b z _ I; left; right; right; exact I | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact F3 ]; intros b z _ (-> & _); right; exact Nm | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact F4 ]; intros b z _ I; left; left; exact I | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact F5 ]; intros b z _ I; left; right; left; exact I | ].
    eapply fr_impl; [ | exact Hf ]. intros b z _ I. inb I. subst b. right; exact Nm.
  - replace (O + 2 * (2 + 3 * nv)) with (O + 4 + 6 * nv) by lia.
    apply (fr_keep _ _ _ _ _ _ _ Hf K). intros z _ I. inb I. congruence.
  - eapply verts_keep; [ exact Hf | intros z _ I; inb I; congruence | ].
    eapply verts_keep; [ exact F5 | intros z _ (E & _); congruence | exact VT ].
  - apply (built_keep _ _ _ _ Hf); [ intros z _ I; inb I; congruence | ].
    apply (built_keep _ _ _ _ F5); [ intros z _ (E & _); congruence | ].
    apply (built_keep _ _ _ _ F4); [ intros z _ (E & _); congruence | ].
    apply (built_keep _ _ _ _ F3); [ intros z _ (E & _); congruence | exact BT ].
  - destruct (Z_lt_le_dec 0 nv) as [Np | Np]; [ | exists 0; split; [ unfold s16; lia | intros _ _ i Hi; lia ] ].
    destruct (VT 0 1 ltac:(lia) ltac:(lia)) as (Y & LY & RY). exists Y. split; [ pose proof (Hc 1 ltac:(lia)) as Hc1; unfold s16; clear - RY Hr Hc1; lia | ]. intros Q FL i Hi. destruct (VT i 1 ltac:(lia) ltac:(lia)) as (z & Lz & _).
    pose proof (FYi Q FL 0 ltac:(lia)) as E0. pose proof (FYi Q FL i Hi) as Ei. rewrite LY in E0. rewrite <- E0, Lz in Ei. rewrite <- Ei.
    eapply fr_keep; [ exact Hf | | intros z' _ I; inb I; congruence ]. eapply fr_keep; [ exact F5 | exact Lz | intros z' _ (E & _); congruence ].
  - exists gt. apply (vbs_keep _ _ _ _ _ _ _ _ _ Hf); [ intros z I; inb I; congruence | ].
    apply (vbs_keep _ _ _ _ _ _ _ _ _ F5); [ intros z (E & _); congruence | exact VBi ].
Qed.
End T.
