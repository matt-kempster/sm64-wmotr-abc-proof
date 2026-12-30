(* ======================================================================= *)
(* PoleNat.v -- the pole's two natives (bhvPoleGrabbing).                    *)
(*   init_run   bhv_pole_init: the slot's hitboxHeight := 10 * byte 2 of param*)
(*   push_no    cur_obj_push_mario_away(70) changes nothing when Mario's     *)
(*              object is beside the buddy or at the entry: every pole is    *)
(*              over 600 away in z (far_ok), and the root is over 70         *)
(*   loop_run   bhv_pole_base_loop: nothing, or PoleNative.push2 (his state  *)
(*              x and z) with Mario's object at neither place                *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_list_processor behavior_script object_helpers level_update.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FpuValue HeightFloatSteps FloorBound PoleFloat TerrainBound SurfFloat.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop PoleNative FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyCalls.
From SM64.Proofs.WMotRRequiresA Require BuddyFloat BuddyNear.
Import BuddyNear.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module BA := behavior_actions.

(* ---- 1. the distance ---- *)
Definition by_him (x z : float32) : bool := near x z || (feq x (-67) && feq z (-16)).
Definition f70 : float32 := Float32.of_bits (Int.repr 1116471296).
Definition d2 (x1 z1 x z : float32) : float32 :=
  Float32.add (Float32.mul (Float32.sub x1 x) (Float32.sub x1 x)) (Float32.mul (Float32.sub z1 z) (Float32.sub z1 z)).
Section FLT.
Local Open Scope R_scope.
Local Transparent Float32.sqrt Float32.cmp.
Lemma btw_val : forall lo hi f, (Z.abs lo <= 30000)%Z -> (Z.abs hi <= 30000)%Z -> btw lo hi f = true -> fin lo hi f.
Proof.
  intros lo hi f Hl Hh H. destruct (BuddyFloat.fi_val lo Hl) as (Vl & Fl). destruct (BuddyFloat.fi_val hi Hh) as (Vh & Fh).
  unfold btw, Float32.cmp, Float32.compare in H. apply andb_prop in H as (H1 & H2).
  assert (F : F32 f = true).
  { destruct f as [s | s | s pl e | s mm e B]; try reflexivity; exfalso.
    - destruct s; [ destruct (fi lo) as [? | ? | ? | ? ? ?]; try discriminate Fl; discriminate H1 | destruct (fi hi) as [? | ? | ? | ? ? ?]; try discriminate Fh; discriminate H2 ].
    - destruct (fi hi) as [? | ? | ? | ? ? ?]; try discriminate Fh; discriminate H2. }
  split; [ exact F | ].
  rewrite (Binary.Bcompare_correct 24 128 (fi lo) f Fl F), Vl in H1. rewrite (Binary.Bcompare_correct 24 128 f (fi hi) F Fh), Vh in H2.
  split; [ destruct (Raux.Rcompare_spec (IZR lo) (R2 f)); try discriminate H1; lra | destruct (Raux.Rcompare_spec (R2 f) (IZR hi)); try discriminate H2; lra ].
Qed.
Lemma f70_val : F32 f70 = true /\ R2 f70 = 70.
Proof.
  assert (E : exists B, f70 = Binary.B754_finite 24 128 false 9175040 (-17) B) by (vm_compute; eexists; reflexivity). destruct E as (B & ->).
  split; [ reflexivity | ]. unfold R2. cbn [Binary.B2R Zaux.cond_Zopp]. unfold Defs.F2R. cbn [Defs.Fnum Defs.Fexp].
  replace (Raux.bpow Zaux.radix2 (-17)) with (/ 131072) by (cbn; reflexivity). lra.
Qed.
Lemma root_70 : forall x, F32 x = true -> 10000 <= R2 x <= 1073741824 -> Float32.cmp Clt (Float32.sqrt x) f70 = false.
Proof.
  intros x F H. destruct f70_val as (Fb & Vb). unfold Float32.sqrt.
  match goal with |- context [Binary.Bsqrt ?p ?e ?g1 ?g2 ?nan ?md x] => pose proof (Binary.Bsqrt_correct p e g1 g2 nan md x) as (V & Fs & _) end.
  assert (R : 100 <= sqrt (R2 x)) by (rewrite <- (sqrt_square 100) by lra; apply sqrt_le_1; lra).
  match goal with |- context [Float32.cmp Clt ?s _] => set (r := s) in * end.
  assert (Fr : F32 r = true).
  { rewrite Fs. destruct x as [s | s | s pl e | s mm e B]; try discriminate F; [ reflexivity | ]. destruct s; [ exfalso | reflexivity ].
    pose proof (Float_prop.F2R_lt_0 Zaux.radix2 (Defs.Float Zaux.radix2 (Zneg mm) e) eq_refl). cbn [Binary.B2R Zaux.cond_Zopp Z.opp] in H. lra. }
  assert (Vr : 100 <= R2 r) by (rewrite V; apply (rnd_ge_int _ 100); [ lia | exact R ]).
  unfold Float32.cmp, Float32.compare. rewrite (Binary.Bcompare_correct 24 128 r _ Fr Fb), Vb, Raux.Rcompare_Gt by lra. reflexivity.
Qed.
Lemma far_ok : forall x1 z1 px pz, by_him x1 z1 = true -> F32 px = true -> Rabs (R2 px) <= 8000 -> F32 pz = true ->
  5400 <= R2 pz <= 8000 \/ -8000 <= R2 pz <= -3900 -> sqrt_in (d2 x1 z1 px pz) = true /\ Float32.cmp Clt (Float32.sqrt (d2 x1 z1 px pz)) f70 = false.
Proof.
  intros x1 z1 px pz H Fx Hx Fz Hz. apply Raux.Rabs_le_inv in Hx.
  assert (P : F32 x1 = true /\ -67 <= R2 x1 <= 3870 /\ F32 z1 = true /\ -16 <= R2 z1 <= 4840).
  { unfold by_him in H. apply orb_prop in H as [H | H]; apply andb_prop in H as (A & B).
    - apply btw_val in A as (A1 & A2 & A3); [ | lia | lia ]. apply btw_val in B as (B1 & B2 & B3); [ | lia | lia ]. repeat split; try assumption; lra.
    - apply BuddyFloat.feq_val in A as (A1 & A2); [ | lia ]. apply BuddyFloat.feq_val in B as (B1 & B2); [ | lia ]. repeat split; try assumption; lra. }
  destruct P as (F1 & V1 & F2 & V2).
  destruct (BuddyFloat.sub_ok x1 px (-13000) 13000) as (Fdx & Sx); try assumption; [ lia | lia | lra | ].
  assert (Dz : F32 (Float32.sub z1 pz) = true /\ 500 <= Rabs (R2 (Float32.sub z1 pz)) <= 13000).
  { destruct Hz as [Hz | Hz].
    - destruct (BuddyFloat.sub_ok z1 pz (-13000) (-500)) as (F & S); try assumption; [ lia | lia | lra | ]. split; [ exact F | rewrite Rabs_left1; lra ].
    - destruct (BuddyFloat.sub_ok z1 pz 500 13000) as (F & S); try assumption; [ lia | lia | lra | ]. split; [ exact F | rewrite Rabs_pos_eq; lra ]. }
  destruct Dz as (Fdz & Sz). unfold d2.
  destruct (BuddyFloat.sq_ok _ 500 13000 Fdz ltac:(lra) ltac:(lra) Sz) as (A1 & A2).
  destruct (BuddyFloat.sq_ok _ 0 13000 Fdx ltac:(lra) ltac:(lra)) as (B1 & B2); [ split; [ apply Rabs_pos | apply Rabs_le; lra ] | ].
  assert (Q : 0 <= R2 (Float32.mul (Float32.sub x1 px) (Float32.sub x1 px))).
  { destruct (f32_mul_val _ _ Fdx Fdx) as (V & _).
    - apply b30_le_b100. rewrite Rabs_mult. eapply Rle_trans; [ apply (Rmult_le_compat _ 13000 _ 13000); [ apply Rabs_pos | apply Rabs_pos | apply Rabs_le; lra | apply Rabs_le; lra ] | lra ].
    - rewrite V, <- rnd_0. apply rnd_mono. exact (Rle_0_sqr _). }
  destruct (BuddyFloat.add_ok _ _ 0 300000000 200000 300000000 B1 A1) as (E1 & E2); try lra.
  split; [ apply BuddyFloat.normal_in; [ exact E1 | lra ] | apply root_70; [ exact E1 | lra ] ].
Qed.
(* the level's poles *)
Lemma pole_far : forall x z b t, In (x, z, b, t) WMotRLevel.wmotr_pole_xz_list ->
  F32 (fi x) = true /\ Rabs (R2 (fi x)) <= 8000 /\ F32 (fi z) = true /\ (5400 <= R2 (fi z) <= 8000 \/ -8000 <= R2 (fi z) <= -3900).
Proof.
  intros x z b t I. assert (B : (Z.abs x <= 8000 /\ (5400 <= z <= 8000 \/ -8000 <= z <= -3900))%Z).
  { rewrite WMotRLevel.pole_xz_list_value in I. cbn [In] in I. repeat (destruct I as [E | I]; [ injection E as <- <- _ _; lia | ]). destruct I. }
  destruct B as (B1 & B2). destruct (BuddyFloat.fi_val x ltac:(lia)) as (V1 & F1). destruct (BuddyFloat.fi_val z ltac:(lia)) as (V2 & F2).
  rewrite V1, V2.
  split; [ exact F1 | split; [ rewrite <- abs_IZR; apply IZR_le; exact B1 | split; [ exact F2 | ] ] ].
  destruct B2 as [B2 | B2]; [ left | right ]; destruct B2 as (B2 & B3); split; apply IZR_le; assumption.
Qed.
End FLT.

(* ---- 2. the runs ---- *)
Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Hypothesis SV : sqrtf_value.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Lemma dm_ini : (prog_defmap BA.prog) ! BA._bhv_pole_init = Some (Gfun (Internal BA.f_bhv_pole_init)).
Proof. vm_compute. reflexivity. Qed.
Lemma Some_inj : forall (A : Type) (a b : A), Some a = Some b -> b = a.
Proof. intros A a b E. injection E as E. exact (eq_sym E). Qed.
Lemma byte2_int : forall p, Int.unsigned (Int.and (Int.shr p (Int.repr 16)) (Int.repr 255)) = Z.land (Z.shiftr (Int.unsigned p) 16) 255.
Proof.
  intros p. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.shiftr_spec by exact Hn. change 255 with (Z.ones 8). rewrite Z.testbit_ones_nonneg by lia.
  destruct (zlt n 32) as [L | L].
  - change (Int.testbit (Int.and (Int.shr p (Int.repr 16)) (Int.repr (Z.ones 8))) n = (Z.testbit (Int.unsigned p) (n + 16) && (n <? 8))%bool).
    rewrite Int.bits_and by (change Int.zwordsize with 32; lia). rewrite Int.bits_shr by (change Int.zwordsize with 32; lia).
    rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia). rewrite Z.testbit_ones_nonneg by lia. change (Int.unsigned (Int.repr 16)) with 16. change Int.zwordsize with 32.
    destruct (Z.ltb_spec n 8) as [B | B]; [ | rewrite !andb_false_r; reflexivity ]. rewrite zlt_true by lia. reflexivity.
  - replace (n <? 8) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. apply (Int.bits_above (Int.and _ _)). change Int.zwordsize with 32. lia.
Qed.
Lemma ten_int : forall p, Int.mul (Int.and (Int.shr p (Int.repr 16)) (Int.repr 255)) (Int.repr 10) = Int.repr (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10).
Proof. intros p. unfold Int.mul. rewrite byte2_int. reflexivity. Qed.
(* the same with nothing known of the parameter word *)
Theorem init_run0 : forall gB pool z m t m' vr, Genv.find_symbol G BA._gCurrentObject = Some gB -> 0 <= z -> z + 608 <= 4294967295 ->
  Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr z)) ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_pole_init) [] t m' vr -> exists v, Mem.store Mfloat32 m pool (z + 508) v = Some m'.
Proof.
  intros gB pool z m t m' vr Sg Z0 Z1 Lg H.
  fstart BA.f_bhv_pole_init. repeat first [ stp | gl; evs | ldk; evs | un1; evs | lazymatch goal with |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro; evs end ].
  apply cst_any. intros w m1 S. ofs S. unfold Post. evs. exists w. exact S.
Qed.
Theorem init_run : forall gB pool z p m t m' vr, Genv.find_symbol G BA._gCurrentObject = Some gB -> 0 <= z -> z + 608 <= 4294967295 ->
  Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr z)) -> Mem.load Mint32 m pool (z + 392) = Some (Vint p) ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_pole_init) [] t m' vr ->
  Mem.store Mfloat32 m pool (z + 508) (f32z (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10)) = Some m'.
Proof.
  intros gB pool z p m t m' vr Sg Z0 Z1 Lg Lp H.
  fstart BA.f_bhv_pole_init. repeat first [ stp | gl; evs | ldk; evs
    | lazymatch goal with
      | |- bop _ _ _ _ _ _ _ _ => unfold bop; cbn [classify_add]
      | |- forall v, sem_binary_operation _ Oshr (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ => intros v E; change (Some (Vint (Int.shr a b)) = Some v) in E; apply Some_inj in E; subst v; evs
      | |- forall v, sem_binary_operation _ Oand (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ => intros v E; change (Some (Vint (Int.and a b)) = Some v) in E; apply Some_inj in E; subst v; evs
      | |- forall v, sem_binary_operation _ Omul (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ => intros v E; change (Some (Vint (Int.mul a b)) = Some v) in E; apply Some_inj in E; subst v; evs
      end | fop ].
  split; [ reflexivity | ]. intros v E m1 S.
  change (Some (Vsingle (Float32.of_int (Int.mul (Int.and (Int.shr p (Int.repr 16)) (Int.repr 255)) (Int.repr 10)))) = Some v) in E.
  apply Some_inj in E. subst v. ofs S. unfold Post. evs. unfold f32z. rewrite <- ten_int. exact S.
Qed.

Section PUSH.
Variables (gB gmo pool : block) (a c : Z) (m : mem) (x1 z1 px pz : float32).
Hypothesis Sg : Genv.find_symbol G OH._gCurrentObject = Some gB.
Hypothesis Sm : Genv.find_symbol G OH._gMarioObject = Some gmo.
Hypothesis A0 : 0 <= a /\ a + 608 <= 4294967295.
Hypothesis C0 : 0 <= c /\ c + 608 <= 4294967295.
Hypothesis Lg : Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr a)).
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr c)).
Hypothesis X1 : Mem.load Mfloat32 m pool (c + 160) = Some (Vsingle x1).
Hypothesis Z1 : Mem.load Mfloat32 m pool (c + 168) = Some (Vsingle z1).
Hypothesis PX : Mem.load Mfloat32 m pool (a + 160) = Some (Vsingle px).
Hypothesis PZ : Mem.load Mfloat32 m pool (a + 168) = Some (Vsingle pz).
Hypothesis Si : sqrt_in (d2 x1 z1 px pz) = true.
Hypothesis Nl : Float32.cmp Clt (Float32.sqrt (d2 x1 z1 px pz)) f70 = false.
Lemma push_no : forall w m', calls G OH._cur_obj_push_mario_away [Vsingle f70] m w m' -> m' = m.
Proof.
  intros w m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) PoleNative.dm_push _ _ S F) in H. clear S F bl fd.
  destruct A0 as (A1 & A2). destruct C0 as (C1 & C2).
  fstart OH.f_cur_obj_push_mario_away.
  repeat first [ stp | gl; evs | rewrite add_repr; cbn [Z.add]; evs | ldk; evs | fsub | fop ].
  intros w1 m1 C. change (calls G OH._sqrtf [Vsingle (d2 x1 z1 px pz)] m w1 m1) in C. apply (sqrt_real lp H12 SV _ _ _ _ Si) in C as (-> & ->).
  repeat stp.
  intros v0 E. apply lt_f32 in E. rewrite Nl in E. subst v0. unfold Val.of_bool, Vfalse. evs. repeat stp. unfold Post. evs. reflexivity.
Qed.
Lemma loop_no : forall t m' vr, eval_funcall function_entry2 G m (Internal BA.f_bhv_pole_base_loop) [] t m' vr -> m' = m.
Proof.
  intros t m' vr H. fstart BA.f_bhv_pole_base_loop.
  repeat first [ lazymatch goal with |- forall v, sem_cast (Vsingle _) _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-; evs end
    | lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | u1 ].
  all: unfold Post; evs; try reflexivity.
  all: try (intros w1 m1 C; exact (push_no w1 m1 C)).
  all: match goal with |- ?g => idtac g end.
Qed.
End PUSH.
Theorem loop_run : forall bm gB gmo pool a c m x1 z1 px pz b h, Genv.find_symbol G level_update._gMarioStates = Some bm ->
  Genv.find_symbol G OH._gCurrentObject = Some gB -> Genv.find_symbol G OH._gMarioObject = Some gmo -> 0 <= a /\ a + 608 <= 4294967295 -> 0 <= c /\ c + 608 <= 4294967295 ->
  Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr a)) -> Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr c)) ->
  Mem.load Mfloat32 m pool (c + 160) = Some (Vsingle x1) -> Mem.load Mfloat32 m pool (c + 168) = Some (Vsingle z1) ->
  In (px, pz, b, h) WMotRLevel.wmotr_pole_xz_list -> Mem.load Mfloat32 m pool (a + 160) = Some (f32z px) -> Mem.load Mfloat32 m pool (a + 168) = Some (f32z pz) ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal BA.f_bhv_pole_base_loop) [] t m' vr ->
  m' = m \/ (PoleNative.push2 bm m m' /\ by_him x1 z1 = false).
Proof.
  intros bm gB gmo pool a c m x1 z1 px pz b h Sb Sg Sm A C Lg Lm X1 Z1 I PX PZ t m' vr Ev.
  destruct (by_him x1 z1) eqn:E.
  - left. destruct (pole_far px pz b h I) as (F1 & B1 & F2 & B2). destruct (far_ok x1 z1 (fi px) (fi pz) E F1 B1 F2 B2) as (Si & Nl).
    exact (loop_no gB gmo pool a c m x1 z1 (fi px) (fi pz) Sg Sm A C Lg Lm X1 Z1 PX PZ Si Nl t m' vr Ev).
  - destruct (PoleNative.pole_eff lp H12 Hsq bm Sb m [] t m' vr Ev) as [-> | P]; [ left; reflexivity | right; exact (conj P eq_refl) ].
Qed.
End RUN.
