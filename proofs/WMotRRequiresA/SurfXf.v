(* ===================================================================== *)
(* SurfXf (GOAL 2): the object's transform and its vertices, from the     *)
(* generated bodies (2026-12-25): mtxf_rotate_zxy_and_translate,          *)
(* obj_build_transform_from_pos_and_angle, obj_apply_scale_to_matrix,     *)
(* transform_object_vertices.                                             *)
(*   fr F m m'   : outside F, every byte valid in m is as it was          *)
(*   mat m b o B c : a 4x4 matrix at b+o, rotation part within B in       *)
(*     absolute value, translation j in [c j, c j + 1].  A sine is at     *)
(*     most 1, so each entry of a rotation built by the C code is at most *)
(*     2 whatever the angles: no trigonometry is used.                    *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers math_util.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfTurn.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
Module MU := math_util.

(* ---------------------------------------------------------------------- *)
(* Frames.                                                                  *)
(* ---------------------------------------------------------------------- *)
Definition reg := block -> Z -> Prop.
Definition fr (F : reg) (m m' : mem) : Prop :=
  Ple (Mem.nextblock m) (Mem.nextblock m') /\ Mem.unchanged_on (fun b z => Mem.valid_block m b /\ ~ F b z) m m'.
Lemma fr_refl : forall F m, fr F m m.
Proof. intros. split; [ apply Ple_refl | apply Mem.unchanged_on_refl ]. Qed.
Lemma fr_impl : forall (F F' : reg) m m', (forall b z, Mem.valid_block m b -> F b z -> F' b z) -> fr F m m' -> fr F' m m'.
Proof.
  intros F F' m m' I (N & U). split; [ exact N | ]. eapply Mem.unchanged_on_implies; [ exact U | ].
  intros b z (V & H) _. split; [ exact V | intros K; exact (H (I b z V K)) ].
Qed.
Lemma fr_trans : forall F m1 m2 m3, fr F m1 m2 -> fr F m2 m3 -> fr F m1 m3.
Proof.
  intros F m1 m2 m3 (N1 & U1) (N2 & U2). split; [ eapply Ple_trans; eassumption | ].
  eapply Mem.unchanged_on_trans; [ exact U1 | ]. eapply Mem.unchanged_on_implies; [ exact U2 | ].
  intros b z (V & H) _. split; [ | exact H ]. unfold Mem.valid_block in *. eapply Plt_Ple_trans; eassumption.
Qed.
Lemma fr_store : forall (F : reg) m ch b z v m', Mem.store ch m b z v = Some m' ->
  (forall i, z <= i < z + size_chunk ch -> F b i) -> fr F m m'.
Proof.
  intros F m ch b z v m' S H. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); apply Ple_refl | ].
  eapply Mem.store_unchanged_on; [ exact S | ]. intros i Hi (_ & N). exact (N (H i Hi)).
Qed.
Lemma fr_chain : forall (W : wr) (F : reg) m m', chain W m m' ->
  (forall ch b z v i, W ch b z v -> z <= i < z + size_chunk ch -> F b i) -> fr F m m'.
Proof.
  intros W F m m' C H. split; [ rewrite (chain_next _ _ _ C); apply Ple_refl | ].
  eapply chain_unch; [ | exact C ]. intros ch b z v i Hw Hi (_ & N). exact (N (H _ _ _ _ _ Hw Hi)).
Qed.
Lemma fr_local : forall F m m1 b sz m2 m3, Mem.alloc m 0 sz = (m1, b) -> fr (fun b' z => F b' z \/ b' = b) m1 m2 ->
  Mem.free_list m2 [(b, 0, sz)] = Some m3 -> fr F m m3.
Proof.
  intros F m m1 b sz m2 m3 A (N & U) Fr. cbn [Mem.free_list] in Fr. destruct (Mem.free m2 b 0 sz) as [mf|] eqn:E; [ | discriminate Fr ].
  injection Fr as ->. split.
  - rewrite (Mem.nextblock_free _ _ _ _ _ E). rewrite (Mem.nextblock_alloc _ _ _ _ _ A) in N. eapply Ple_trans; [ apply Ple_succ | exact N ].
  - assert (Nb : forall b', Mem.valid_block m b' -> b' <> b).
    { intros b' V ->. exact (Mem.fresh_block_alloc _ _ _ _ _ A V). }
    eapply Mem.unchanged_on_trans; [ eapply Mem.alloc_unchanged_on; exact A | ].
    eapply Mem.unchanged_on_trans; [ eapply Mem.unchanged_on_implies; [ exact U | ] | ].
    + intros b' z (V & H) _. split; [ eapply Mem.valid_block_alloc; eassumption | ]. intros [K | K]; [ exact (H K) | exact (Nb _ V K) ].
    + eapply Mem.free_unchanged_on; [ exact E | ]. intros i _ (V & _). exact (Nb _ V eq_refl).
Qed.
Lemma load_valid : forall ch m b z v, Mem.load ch m b z = Some v -> Mem.valid_block m b.
Proof.
  intros ch m b z v H. apply Mem.load_valid_access in H as (H & _). eapply Mem.perm_valid_block. apply H.
  pose proof (size_chunk_pos ch). instantiate (1 := z). lia.
Qed.
Lemma fr_load : forall F m m' ch b z, fr F m m' -> Mem.valid_block m b -> (forall i, z <= i < z + size_chunk ch -> ~ F b i) ->
  Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros F m m' ch b z (_ & U) V H. eapply Mem.load_unchanged_on_1; [ exact U | exact V | ]. intros i Hi. exact (conj V (H i Hi)). Qed.
Lemma fr_keep : forall F m m' ch b z v, fr F m m' -> Mem.load ch m b z = Some v -> (forall i, z <= i < z + size_chunk ch -> ~ F b i) ->
  Mem.load ch m' b z = Some v.
Proof. intros F m m' ch b z v H L N. rewrite (fr_load _ _ _ _ _ _ H (load_valid _ _ _ _ _ L) N). exact L. Qed.
Lemma fr_valid : forall F m m' b, fr F m m' -> Mem.valid_block m b -> Mem.valid_block m' b.
Proof. intros F m m' b (N & _) V. unfold Mem.valid_block in *. eapply Plt_Ple_trans; eassumption. Qed.
Lemma alloc_keep : forall m sz m1 b ch b' z v, Mem.alloc m 0 sz = (m1, b) -> Mem.load ch m b' z = Some v -> Mem.load ch m1 b' z = Some v.
Proof. intros. eapply Mem.load_alloc_other; eassumption. Qed.
Lemma alloc_ne : forall m sz m1 b b', Mem.alloc m 0 sz = (m1, b) -> Mem.valid_block m b' -> b <> b'.
Proof. intros m sz m1 b b' A V ->. exact (Mem.fresh_block_alloc _ _ _ _ _ A V). Qed.
(* the bytes [o, o+n) of b *)
Definition rng (b0 : block) (o n : Z) : reg := fun b z => b = b0 /\ o <= z < o + n.

(* ---------------------------------------------------------------------- *)
(* Matrices.                                                                *)
(* ---------------------------------------------------------------------- *)
(* no tilt: the y row and the y column are 0 but for the scale B on the diagonal *)
Definition upright (m : mem) (b : block) (o B : Z) : Prop :=
  (forall i, i = 0 \/ i = 2 -> exists f, Mem.load Mfloat32 m b (o + 16 * i + 4) = Some (Vsingle f) /\ fb 0 f)
  /\ (forall j, j = 0 \/ j = 2 -> exists f, Mem.load Mfloat32 m b (o + 16 + 4 * j) = Some (Vsingle f) /\ fb 0 f)
  /\ exists f, Mem.load Mfloat32 m b (o + 20) = Some (Vsingle f) /\ fin B B f.
(* the translation: whole-unit c 0, c 1, c 2, and its y also within c 4 .. c 5; c 3 = 1 is pitch and roll 0 *)
Definition mat (m : mem) (b : block) (o B : Z) (c : Z -> Z) : Prop :=
  (forall i j, 0 <= i < 3 -> 0 <= j < 3 -> exists f, Mem.load Mfloat32 m b (o + 16 * i + 4 * j) = Some (Vsingle f) /\ fb B f)
  /\ (forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m b (o + 48 + 4 * j) = Some (Vsingle f) /\ fin (c j) (c j + 1) f /\ (j = 1 -> fin (c 4) (c 5) f))
  /\ (c 3 <= 1 -> upright m b o B /\ turnm m b o B).
Lemma mat_keep : forall F m m' b o B c, fr F m m' -> mat m b o B c -> (forall i, o <= i < o + 64 -> ~ F b i) -> mat m' b o B c.
Proof.
  intros F m m' b o B c H (A1 & A2 & A3) N. split; [ | split ].
  - intros i j Hi Hj. destruct (A1 i j Hi Hj) as (f & L & K). exists f. split; [ | exact K ].
    apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros x Hx. apply N. lia.
  - intros j Hj. destruct (A2 j Hj) as (f & L & K). exists f. split; [ | exact K ].
    apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros x Hx. apply N. lia.
  - intros HB. destruct (A3 HB) as ((U1 & U2 & U3) & U4). split; [ split; [ | split ] | ].
    + intros i Hi. destruct (U1 i Hi) as (f & L & K). exists f. split; [ | exact K ].
      apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros x Hx. apply N. lia.
    + intros i Hi. destruct (U2 i Hi) as (f & L & K). exists f. split; [ | exact K ].
      apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros x Hx. apply N. lia.
    + destruct U3 as (f & L & K). exists f. split; [ | exact K ].
      apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros x Hx. apply N. lia.
    + destruct U4 as (C & S & f0 & f2 & g0 & g2 & L1 & L2 & L3 & L4 & K). exists C, S, f0, f2, g0, g2.
      split; [ | split; [ | split; [ | split; [ | exact K ] ] ] ]; (eapply (fr_keep _ _ _ _ _ _ _ H); [ eassumption | ]); cbn [size_chunk]; intros x Hx; apply N; lia.
Qed.
Lemma cases3 : forall (P : Z -> Prop), P 0 -> P 1 -> P 2 -> forall j, 0 <= j < 3 -> P j.
Proof. intros P A B C j H. assert (E : j = 0 \/ j = 1 \/ j = 2) by lia. destruct E as [-> | [-> | ->]]; assumption. Qed.

(* ---------------------------------------------------------------------- *)
(* Tactics for float code.                                                  *)
(* ---------------------------------------------------------------------- *)
Ltac fop := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with
  | sem_binary_operation _ Omul (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.mul a b)) = Some v) in E
  | sem_binary_operation _ Oadd (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.add a b)) = Some v) in E
  | sem_unary_operation Oneg (Vsingle ?a) _ _ = _ => change (Some (Vsingle (Float32.neg a)) = Some v) in E
  | sem_cast (Vsingle ?a) _ ?t _ = _ => lazymatch t with tfloat => idtac | Tfloat _ _ => idtac end; change (Some (Vsingle a) = Some v) in E
  | sem_cast (Vint ?a) _ ?t _ = _ => lazymatch t with tfloat => idtac | Tfloat _ _ => idtac end; change (Some (Vsingle (Float32.of_int a)) = Some v) in E
  end; injection E as <-; evs.
Ltac fauto := repeat first [ stp | gl | ldk; evs | fop | (split; [ reflexivity | ]); evs ].
(* the known loads move over the store S; the old ones are dropped *)
Ltac mv S := match type of S with Mem.store ?ch ?m ?b ?z ?v = Some ?m' =>
  repeat match goal with K : Mem.load ?ch' m ?b' ?z' = Some ?w |- _ =>
    first [ assert (Mem.load ch' m' b' z' = Some w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | dj ]) | idtac ]; clear K end end.
(* a store of a known single; its load, and the known loads, move over it *)
Ltac stof := let m1 := fresh "mm" in let S := fresh "S" in
  intros m1 S; ofs S; mv S;
  match type of S with Mem.store Mfloat32 ?m ?b ?z (Vsingle ?f) = _ =>
    let K := fresh "K" in assert (K : Mem.load Mfloat32 m1 b z = Some (Vsingle f)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity)
  | _ => idtac end; evs.
Ltac kept := match goal with K : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some _ =>
  replace z' with z by lia; exact K end.
(* with zeros: fb 0 and fb 1 *)
Ltac fb0 := first [ assumption | apply (mul_fb 0 1); [ discriminate | fb0 | fb1 ] | apply (mul_fb 1 0); [ discriminate | fb1 | fb0 ]
  | apply (add_fb 0 0); [ discriminate | fb0 | fb0 ] | apply neg_fb; fb0 | apply z0b_fb; reflexivity ]
with fb1 := first [ assumption | apply (add_fb 1 0); [ discriminate | fb1 | fb0 ] | apply (add_fb 0 1); [ discriminate | fb0 | fb1 ]
  | apply (mul_fb 1 1); [ discriminate | fb1 | fb1 ] | apply neg_fb; fb1 | apply sb1_fb; vm_compute; reflexivity | apply (fb_le 0 1); [ discriminate | fb0 ] ].
(* exactly 1 *)
Ltac fin1 := first [ exact one_fin | apply (add_fin 1 1 0 0); [ discriminate | discriminate | fin1 | apply fb0_fin; fb0 ]
  | apply (add_fin 0 0 1 1); [ discriminate | discriminate | apply fb0_fin; fb0 | fin1 ] | apply (mul_fin 1 1); [ lia | fin1 | fin1 ] ].
(* a known value, times 1 and plus 0 *)
Ltac evt := first [ assumption | apply ev_a0r; [ evt | fb0 ] | apply ev_a0l; [ evt | fb0 ] | apply ev_m1r; [ evt | fin1 ] | apply ev_m1l; [ evt | fin1 ] | apply ev_neg; evt ].
Ltac fbt := first [ assumption
  | apply (add_fb 1 1); [ discriminate | fbt | fbt ] | apply (mul_fb 1 1); [ discriminate | fbt | fbt ]
  | apply (add_fb 1 0); [ discriminate | fbt | fbt ]
  | apply neg_fb; fbt | apply (fb_le 1 2); [ discriminate | fbt ] ].

Lemma bop_ptr : forall ge m sg a t1 b o v (K : val -> Prop), t1 = Tarray (Tfloat F32 a) 5120 a \/ t1 = Tpointer (Tfloat F32 a) a ->
  (forall o', K (Vptr b o')) -> bop ge m Oadd t1 (Tint I32 sg a) (Vptr b o) v K.
Proof.
  intros ge m sg a t1 b o v K T H. unfold bop.
  assert (G : forall v0, sem_binary_operation ge Oadd (Vptr b o) t1 v (Tint I32 sg a) m = Some v0 -> K v0).
  { intros v0 E. destruct T as [-> | ->]; destruct v; cbn in E; try discriminate E; injection E as <-; apply H. }
  destruct T as [-> | ->]; cbn [classify_add typeconv remove_attributes change_attributes]; destruct sg; destruct v; try exact G;
    cbn; try apply H; destruct (szT _); auto.
Qed.

Lemma padd_repr : forall a d, padd (Ptrofs.repr a) d = Ptrofs.repr (a + d).
Proof.
  intros a d. unfold padd. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; [ | apply Ptrofs.eqm_refl ].
  apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Section XF.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
(* sine and cosine of a table angle are not both small *)
Definition sincos (m : mem) (b : block) : Prop := forall i f g, 0 <= i < 4096 -> Mem.load Mfloat32 m b (4 * i) = Some (Vsingle f) ->
  Mem.load Mfloat32 m b (4096 + 4 * i) = Some (Vsingle g) -> big (Binary.B2R 24 128 g) 1 \/ big (Binary.B2R 24 128 f) 1.
(* the sine table holds sines; entry 0 is 0 and entry 1024 (cos 0) is 1 *)
Definition sine_ok (m : mem) : Prop := forall b, Genv.find_symbol ge MU._gSineTable = Some b ->
  Mem.valid_block m b /\ (forall z v, Mem.load Mfloat32 m b z = Some v -> exists f, v = Vsingle f /\ fb 1 f)
  /\ Mem.load Mfloat32 m b 0 = Some (Vsingle Float32.zero) /\ Mem.load Mfloat32 m b 4096 = Some (Vsingle (Float32.of_bits (Int.repr 1065353216))) /\ sincos m b.
Lemma sine_keep : forall F m m', fr F m m' -> (forall b z, Genv.find_symbol ge MU._gSineTable = Some b -> ~ F b z) -> sine_ok m -> sine_ok m'.
Proof.
  intros F m m' H N S b E. destruct (S b E) as (V & L & Z0 & Z1 & SC). split; [ exact (fr_valid _ _ _ _ H V) | split ].
  - intros z v K. rewrite (fr_load _ _ _ _ _ z H V (fun i _ => N b i E)) in K. exact (L z v K).
  - split; [ | split ]; [ rewrite (fr_load _ _ _ _ _ _ H V (fun i _ => N b i E)); assumption .. | ].
    intros i f g Hi K1 K2. rewrite (fr_load _ _ _ _ _ _ H V (fun j _ => N b j E)) in K1. rewrite (fr_load _ _ _ _ _ _ H V (fun j _ => N b j E)) in K2. exact (SC i f g Hi K1 K2).
Qed.
Lemma sine_alloc : forall m sz m1 b, Mem.alloc m 0 sz = (m1, b) -> sine_ok m -> sine_ok m1.
Proof.
  intros m sz m1 b A S b' E. destruct (S b' E) as (V & L & Z0 & Z1 & SC). split; [ eapply Mem.valid_block_alloc; eassumption | split ].
  - intros z v K. rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A _ _ _ V) in K. exact (L z v K).
  - split; [ | split ]; [ rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A _ _ _ V); assumption .. | ].
    intros i f g Hi K1 K2. rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A _ _ _ V) in K1. rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A _ _ _ V) in K2. exact (SC i f g Hi K1 K2).
Qed.

(* dest[j][3] = translate; the rest is at most 2 *)
Theorem rotate_run : forall m t m' vr D d T0 rb ro c f0 f1 f2, 0 <= d -> d + 64 <= 4294967295 -> D <> T0 -> sine_ok m ->
  Mem.load Mfloat32 m T0 0 = Some (Vsingle f0) -> Mem.load Mfloat32 m T0 4 = Some (Vsingle f1) -> Mem.load Mfloat32 m T0 8 = Some (Vsingle f2) ->
  fin (c 0) (c 0 + 1) f0 -> fin (c 1) (c 1 + 1) f1 /\ fin (c 4) (c 5) f1 -> fin (c 2) (c 2 + 1) f2 ->
  eval_funcall function_entry2 ge m (Internal MU.f_mtxf_rotate_zxy_and_translate)
    [Vptr D (Ptrofs.repr d); Vptr T0 (Ptrofs.repr 0); Vptr rb ro] t m' vr -> c 3 = 2 ->
  fr (rng D d 64) m m' /\ mat m' D d 2 c.
Proof.
  intros m t m' vr D d T0 rb ro c f0 f1 f2 Hd1 Hd2 Ne Sn L0 L1 L2 B0 (B1 & B1') B2 H C3.
  fstart MU.f_mtxf_rotate_zxy_and_translate.
  Ltac sinr Sn := stp; stp; stp; intros ? _; stp; let b0 := fresh "b0" in let Eb := fresh "Eb" in intros b0 Eb; evs; apply cst_any; intros; apply bop_any; intros;
    repeat (apply bop_ptr; [ first [ left; reflexivity | right; reflexivity ] | intros ? ]); evs;
    let w := fresh "w" in let Lw := fresh "Lw" in intros w Lw;
    let f := fresh "f" in let Bf := fresh "Bf" in destruct (proj1 (proj2 (Sn _ Eb)) _ _ Lw) as (f & -> & Bf); clear Eb Lw; evs.
  do 6 sinr Sn.
  clear Sn. fauto. do 15 (stof; fauto). stof. unfold Post; evs. clear Post. split.
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
    repeat (eapply fr_trans; [ eapply fr_store; [ eassumption | cbn [size_chunk]; intros ? ?; split; [ reflexivity | lia ] ] | ]). apply fr_refl.
  - split.
    + intros i j Hi Hj. revert i Hi. apply cases3; revert j Hj; apply cases3; eexists; (split; [ kept | fbt ]).
    + split; [ apply cases3; eexists; (split; [ kept | split; [ assumption | intros J; first [ discriminate J | assumption ] ] ]) | intros Q; clear - Q C3; lia ].
Qed.

(* the same with pitch and roll 0 (any yaw): entries at most 1, no tilt *)
Lemma cast0 : forall m v, sem_cast (Vint Int.zero) tshort (Tint I16 Unsigned noattr) m = Some v -> v = Vint (Int.repr 0).
Proof. intros m v E. change (Some (Vint (Int.zero_ext 16 Int.zero)) = Some v) in E. injection E as <-. reflexivity. Qed.
Lemma shr0 : forall m (K : val -> Prop), K (Vint (Int.repr 0)) -> bop ge m Oshr tushort tint (Vint (Int.repr 0)) (Vint (Int.repr 4)) K.
Proof.
  intros m K H. unfold bop. intros v E. change (Some (Vint (Int.shr (Int.repr 0) (Int.repr 4))) = Some v) in E. injection E as <-.
  replace (Int.shr (Int.repr 0) (Int.repr 4)) with (Int.repr 0); [ exact H | ]. apply Int.same_if_eq. vm_compute. reflexivity.
Qed.
Lemma ix_add : forall m t1 b z i (K : val -> Prop), t1 = tarray tfloat 5120 \/ t1 = tptr tfloat -> 0 <= i <= 5120 ->
  K (Vptr b (Ptrofs.repr (z + 4 * i))) -> bop ge m Oadd t1 tint (Vptr b (Ptrofs.repr z)) (Vint (Int.repr i)) K.
Proof.
  intros m t1 b z i K T Hi H.
  assert (E : padd (Ptrofs.repr z) (4 * i) = Ptrofs.repr (z + 4 * i)) by apply padd_repr.
  assert (G : forall v, sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr z)) t1 (Vint (Int.repr i)) tint m = Some v -> K v).
  { intros v Ev. assert (Q : v = Vptr b (Ptrofs.add (Ptrofs.repr z) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr i))))).
    { destruct T as [-> | ->]; cbn in Ev; injection Ev as <-; reflexivity. }
    rewrite Q. replace (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr i))) with (Ptrofs.repr (4 * i)); [ unfold padd in E; rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (4 * i)) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite E; exact H | ].
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by num. symmetry. unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity. }
  unfold bop. destruct T as [-> | ->]; first [ exact G | cbn; first [ exact G | rewrite ?Int.signed_repr by num ] ].
  all: change (K (Vptr b (padd (Ptrofs.repr z) (4 * i)))); rewrite padd_repr; exact H.
Qed.
(* the yaw's table index, as the code computes it *)
Definition yix (w : val) : Z := match w with Vint a => Int.unsigned (Int.zero_ext 16 a) / 16 | _ => 0 end.
Lemma yix_r : forall w, 0 <= yix w < 4096.
Proof.
  intros [| a | | | |]; cbn [yix]; try lia. pose proof (Int.zero_ext_range 16 a ltac:(vm_compute; split; [ discriminate | reflexivity ])) as R.
  change (two_p 16) with 65536 in R. split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ].
Qed.
Lemma yshr : forall m w v (K : val -> Prop), sem_cast w tshort (Tint I16 Unsigned noattr) m = Some v -> K (Vint (Int.repr (yix w))) ->
  bop ge m Oshr tushort tint v (Vint (Int.repr 4)) K.
Proof.
  intros m w v K E H. destruct w as [| a | | | |]; try discriminate E. change (Some (Vint (Int.zero_ext 16 a)) = Some v) in E. injection E as <-.
  unfold bop. intros v E. change (Some (Vint (Int.shr (Int.zero_ext 16 a) (Int.repr 4))) = Some v) in E. injection E as <-.
  replace (Int.shr (Int.zero_ext 16 a) (Int.repr 4)) with (Int.repr (yix (Vint a))); [ exact H | ].
  pose proof (Int.zero_ext_range 16 a ltac:(vm_compute; split; [ discriminate | reflexivity ])) as R. change (two_p 16) with 65536 in R.
  rewrite Int.shr_div_two_p. change (two_p (Int.unsigned (Int.repr 4))) with 16. cbn [yix]. rewrite Int.signed_eq_unsigned by (change Int.max_signed with 2147483647; lia). reflexivity.
Qed.
Lemma yidx : forall m w (K : val -> Prop), K (Vint (Int.repr (yix w))) -> cst m w tshort tushort (fun v => bop ge m Oshr tushort tint v (Vint (Int.repr 4)) K).
Proof.
  intros m w K H. assert (Q : forall v, sem_cast w tshort tushort m = Some v -> bop ge m Oshr tushort tint v (Vint (Int.repr 4)) K) by (intros v E; exact (yshr m w v K E H)).
  unfold cst. destruct w; try (intros v E; discriminate E); exact Q.
Qed.
Theorem rotate_run0 : forall m t m' vr D d T0 RB c f0 f1 f2, 0 <= d -> d + 64 <= 4294967295 -> D <> T0 -> sine_ok m ->
  Mem.load Mint16signed m RB 0 = Some (Vint Int.zero) -> Mem.load Mint16signed m RB 4 = Some (Vint Int.zero) ->
  Mem.load Mfloat32 m T0 0 = Some (Vsingle f0) -> Mem.load Mfloat32 m T0 4 = Some (Vsingle f1) -> Mem.load Mfloat32 m T0 8 = Some (Vsingle f2) ->
  fin (c 0) (c 0 + 1) f0 -> fin (c 1) (c 1 + 1) f1 /\ fin (c 4) (c 5) f1 -> fin (c 2) (c 2 + 1) f2 ->
  eval_funcall function_entry2 ge m (Internal MU.f_mtxf_rotate_zxy_and_translate)
    [Vptr D (Ptrofs.repr d); Vptr T0 (Ptrofs.repr 0); Vptr RB (Ptrofs.repr 0)] t m' vr -> c 3 = 1 ->
  fr (rng D d 64) m m' /\ mat m' D d 1 c.
Proof.
  intros m t m' vr D d T0 RB c f0 f1 f2 Hd1 Hd2 Ne Sn R0 R2 L0 L1 L2 B0 (B1 & B1') B2 H C3.
  fstart MU.f_mtxf_rotate_zxy_and_translate.
  Ltac sinz Sn SZ SO := stp; stp; stp; ldk; evs; stp; let b0 := fresh "b0" in let Eb := fresh "Eb" in intros b0 Eb;
    pose proof (proj1 (proj2 (proj2 (Sn _ Eb)))) as SZ; pose proof (proj1 (proj2 (proj2 (proj2 (Sn _ Eb))))) as SO; evs; repeat stp;
    let v := fresh "v" in let E := fresh "E" in
    repeat first [ apply ix_add; [ first [ left; reflexivity | right; reflexivity ] | lia | ] | apply shr0 | intros v E; apply cast0 in E; subst v | stp ];
    evs; ldk; clear SZ SO Eb; evs.
  (* sin and cos of the yaw w: the entries yix w and yix w + 1024 *)
  Ltac siny Sn w Ew fs Lf Bf b0 Eb := stp; stp; stp; intros w Ew; stp; intros b0 Eb; evs;
    pose proof (yix_r w);
    repeat first [ apply ix_add; [ first [ left; reflexivity | right; reflexivity ] | lia | ] | apply yidx | stp ];
    evs; let q := fresh "q" in intros q Lf; destruct (proj1 (proj2 (Sn _ Eb)) _ _ Lf) as (fs & -> & Bf); evs.
  do 2 sinz Sn SZ SO.
  siny Sn w1 W1 sy Ls Bs ba Ea.
  siny Sn w2 W2 cy Lc Bc bb Eb0. do 2 sinz Sn SZ SO.
  assert (Ew : w2 = w1) by congruence. subst w2. assert (Eb : bb = ba) by congruence. subst bb.
  change (Int.signed (Int.repr 1024)) with 1024 in Lc.
  assert (T1 : (0 + 4 * yix w1 <= 16380)) by lia. rewrite Ptrofs.unsigned_repr in Ls by (change Ptrofs.max_unsigned with 4294967295; lia). rewrite Ptrofs.unsigned_repr in Lc by (change Ptrofs.max_unsigned with 4294967295; lia).
  replace (0 + 4 * yix w1) with (4 * yix w1) in Ls by lia. replace (4 * 1024 + 4 * yix w1) with (4096 + 4 * yix w1) in Lc by lia.
  pose proof (proj2 (proj2 (proj2 (proj2 (Sn _ Ea)))) _ _ _ (yix_r w1) Ls Lc) as TB.
  assert (Vs : ev (Binary.B2R 24 128 sy) sy) by exact (conj (proj1 Bs) eq_refl). assert (Vc : ev (Binary.B2R 24 128 cy) cy) by exact (conj (proj1 Bc) eq_refl).
  clear T1 Ls Lc W1 W2 Ea Eb0. clear Sn R0 R2. fauto. do 15 (stof; fauto). stof. unfold Post; evs. clear Post. split.
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
    repeat (eapply fr_trans; [ eapply fr_store; [ eassumption | cbn [size_chunk]; intros ? ?; split; [ reflexivity | lia ] ] | ]). apply fr_refl.
  - split.
    + intros i j Hi Hj. revert i Hi. apply cases3; revert j Hj; apply cases3; eexists; (split; [ kept | fb1 ]).
    + split; [ apply cases3; eexists; (split; [ kept | split; [ assumption | intros J; first [ discriminate J | assumption ] ] ]) | ].
      intros _. split; [ split; [ intros i [-> | ->]; eexists; (split; [ kept | fb0 ]) | split; [ intros i [-> | ->]; eexists; (split; [ kept | fb0 ]) | ] ] | ].
      { eexists; split; [ kept | fin1 ]. }
      exists (Binary.B2R 24 128 cy), (Binary.B2R 24 128 sy). do 4 eexists. do 4 (split; [ kept | ]). split; [ | exact TB ].
      split; [ evt | split; [ evt | split; evt ] ].
Qed.
End XF.
