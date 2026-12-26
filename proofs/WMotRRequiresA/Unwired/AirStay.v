(* ======================================================================= *)
(* AirStay.v -- perform_air_step(m, 0) in ACT_SPAWN_NO_SPIN_AIRBORNE keeps    *)
(* x and z, from the entry point with vel x, z = +-0 and no wall pushing.    *)
(*   qy_step   four quarter steps keep y finite (within 25 each)             *)
(*   as_run    the run: pos x, z are kept; what else may change is FA        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario math_util mario_step level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls QStep GravStep.
Import ListNotations.
Module MU := math_util.
Module MS := mario_step.
Module SC := surface_collision.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation f0 := (Float32.of_bits (Int.repr 0)).
Definition f4 : float32 := Float32.of_bits (Int.repr 1082130432).
Definition fq4 : float32 := Float32.of_bits (Int.repr 1048576000).

(* ---- 1. y through the quarter steps ---- *)
Definition yk (k : Z) (y : float32) : Prop := btw (-8000 - 25 * k) (8000 + 25 * k) y = true.
Definition vk (v : float32) : Prop := btw (-100) 100 v = true.
Lemma div4 : forall v, Float32.div v f4 = Float32.mul v fq4.
Proof.
  intros v. apply Float32.div_mul_inverse.
  assert (E : option_map (fun g => Int.unsigned (Float32.to_bits g)) (Float32.exact_inverse f4) = Some 1048576000) by (vm_compute; reflexivity).
  destruct (Float32.exact_inverse f4) as [g|]; [ | discriminate E ]. injection E as E. f_equal. apply bits_inj.
  rewrite <- (Int.repr_unsigned (Float32.to_bits g)), E. vm_compute. reflexivity.
Qed.
Lemma iin_btw : forall k lo hi i f, iin k i f -> F32 (fi lo) = true -> F32 (fi hi) = true ->
  Float32.cmp Cle (fi lo) (fst i) = true -> Float32.cmp Cle (snd i) (fi hi) = true -> btw lo hi f = true.
Proof.
  intros k lo hi i f ((Fa & _) & (Fb & _) & (Ff & _) & (A & B)) Fl Fh L H.
  apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle) in H; [ | assumption .. ].
  unfold btw. apply andb_true_intro. split; apply (cmp_R Cle); try assumption; lra.
Qed.
Lemma q_bk : bk 0 fq4.
Proof.
  destruct (btw_v 0 1 fq4 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)) as (F & R1 & R2). split; [ exact F | ].
  change (Raux.bpow Zaux.radix2 0) with 1%R. apply Rabs_le. lra.
Qed.
Lemma y_plus : forall lo hi l2 h2 y v, Z.abs lo <= 20000 -> Z.abs hi <= 20000 -> btw lo hi y = true -> vk v ->
  F32 (fi l2) = true -> F32 (fi h2) = true ->
  (let i := iadd (fi lo, fi hi) (imur (fi (-100), fi 100) fq4) in Float32.cmp Cle (fi l2) (fst i) && Float32.cmp Cle (snd i) (fi h2)) = true ->
  btw l2 h2 (Float32.add y (Float32.div v f4)) = true.
Proof.
  intros lo hi l2 h2 y v Al Ah Hy Hv F1 F2 C. rewrite div4. cbv zeta in C. apply andb_prop in C as (C1 & C2).
  eapply (iin_btw 16); [ | exact F1 | exact F2 | exact C1 | exact C2 ].
  apply (iin_add 15); [ unfold kr; lia | unfold kr; lia | exact (btw_iin _ _ _ Al Ah Hy) | ].
  apply (iin_mur 0 15); [ unfold kr; lia | | exact (btw_iin (-100) 100 v ltac:(lia) ltac:(lia) Hv) ].
  exact q_bk.
Qed.
Lemma qy_step : forall k y v, 0 <= k <= 3 -> yk k y -> vk v -> yk (k + 1) (Float32.add y (Float32.div v f4)).
Proof.
  intros k y v K Hy Hv. unfold yk in *.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia. destruct E as [-> | [-> | [-> | ->]]];
    (eapply y_plus; [ | | exact Hy | exact Hv | .. ]; [ lia | lia | vm_compute; reflexivity .. ]).
Qed.
Lemma yk_le : forall j k y, 0 <= j <= k -> k <= 4 -> yk j y -> yk k y.
Proof.
  intros j k y J K H. unfold yk in *. destruct (btw_v (-8000 - 25 * j) (8000 + 25 * j) y ltac:(lia) ltac:(lia) H) as (F & A & B).
  destruct (fi_v (-8000 - 25 * k) ltac:(lia)) as ((F1 & _) & V1). destruct (fi_v (8000 + 25 * k) ltac:(lia)) as ((F2 & _) & V2).
  unfold btw. apply andb_true_intro. split; apply (cmp_R Cle); try assumption; rewrite ?V1, ?V2.
  - eapply Rle_trans; [ | exact A ]. apply IZR_le. lia.
  - eapply Rle_trans; [ exact B | ]. apply IZR_le. lia.
Qed.
(* the wall tests' height is finite *)
Lemma yk_fin : forall k y c, 0 <= k <= 4 -> yk k y -> c = f150 \/ c = f30 -> F32 (Float32.add y c) = true.
Proof.
  intros k y c K H C. assert (I : iin 15 (ic c) c).
  { apply iin_c. assert (B : btw 0 200 c = true) by (destruct C as [-> | ->]; vm_compute; reflexivity).
    destruct (btw_v 0 200 c ltac:(lia) ltac:(lia) B) as (F & R1 & R2). split; [ exact F | ]. rewrite <- ev15. apply Rabs_le. lra. }
  destruct (iin_add 15 _ _ _ _ ltac:(unfold kr; lia) ltac:(unfold kr; lia) (btw_iin (-8000 - 25 * k) (8000 + 25 * k) y ltac:(lia) ltac:(lia) H) I) as (_ & _ & (F & _) & _). exact F.
Qed.
Lemma vk0 : vk f0.
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. a field path from a pointer temp ---- *)
Lemma fld_lv : forall ge e le m a sn at_ f ty b o bf d, typeof a = Tstruct sn at_ -> fo1 (prog_comp_env mario.prog) sn f d = true ->
  (forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  eval_lvalue ge e le m (Efield a f ty) b o bf -> exists o1, eval_expr ge e le m a (Vptr b o1) /\ o = Ptrofs.add o1 (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m a sn at_ f ty b o bf d T F Hcm H. inv H; [ | congruence ].
  match goal with K : typeof a = _ |- _ => rewrite T in K; injection K as <- <- end.
  match goal with C : _ ! sn = Some ?co, K : field_offset _ _ _ = OK _ |- _ => pose proof (fo1_lift _ _ _ _ _ co F Hcm C) as Fo; rewrite Fo in K; injection K as <- <- end.
  eauto.
Qed.
Lemma ev_struct : forall ge e le m a sn at_ b o, typeof a = Tstruct sn at_ -> match a with Efield _ _ _ | Ederef _ _ => True | _ => False end ->
  eval_expr ge e le m a (Vptr b o) -> exists bf, eval_lvalue ge e le m a b o bf.
Proof.
  intros ge e le m a sn at_ b o T Sh H. inv H; cbv iota in Sh; try (destruct Sh; fail). match goal with K : deref_loc _ _ _ _ _ _ |- _ => rewrite T in K; inv K end;
    try match goal with K : access_mode _ = _ |- _ => discriminate K end; try match goal with K : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv K end; eexists; eassumption.
Qed.
Lemma gfx_arg : forall ge e le m X f ty n v bo oo d,
  (forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 (prog_comp_env mario.prog) mario._GraphNodeObject f d = true -> 0 <= d <= 1000 -> 0 <= oo <= 100000000 -> le ! X = Some (Vptr bo (Ptrofs.repr oo)) ->
  eval_expr ge e le m (Efield (Efield (Efield (Ederef (Etempvar X (tptr (Tstruct MS._Object noattr))) (Tstruct MS._Object noattr)) MS._header (Tstruct MS._ObjectNode noattr))
     MS._gfx (Tstruct MS._GraphNodeObject noattr)) f (tarray ty n)) v -> v = Vptr bo (Ptrofs.repr (oo + d)).
Proof.
  intros ge e le m X f ty n v bo oo d Hcm F Rd Ro T H.
  assert (F1 : fo1 (prog_comp_env mario.prog) mario._Object MS._header 0 = true) by (vm_compute; reflexivity).
  assert (F2 : fo1 (prog_comp_env mario.prog) mario._ObjectNode MS._gfx 0 = true) by (vm_compute; reflexivity).
  eapply lv_arr with (P := fun b o => b = bo /\ o = Ptrofs.repr (oo + d)) in H; [ destruct H as (b & o & -> & -> & ->); reflexivity | reflexivity | exact I | ].
  intros b o bf K. eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ d T0 F Hcm) in K; [ | reflexivity ]; destruct K as (o1 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf1 & K). eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ 0 T0 F2 Hcm) in K; [ | reflexivity ]; destruct K as (o2 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf2 & K). eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ 0 T0 F1 Hcm) in K; [ | reflexivity ]; destruct K as (o3 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf3 & K). inv K.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le ! X = Some (Vptr b _) |- _ => rewrite T in K; injection K as <- <- end.
  split; [ reflexivity | split; [ reflexivity | ] ]. rewrite !Ptrofs.add_zero. unfold Ptrofs.add. rewrite !Ptrofs.unsigned_repr by num. reflexivity.
Qed.
