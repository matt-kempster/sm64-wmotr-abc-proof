(* ======================================================================= *)
(* CanRun.v -- what one call of bhv_cannon_base_loop does to its slot        *)
(* (GOAL 2 objects): the seven actions of cannon.inc.c, walked.              *)
(*   act_k     action k, from a trajectory state (a, p, t, d, kk)            *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Errors.
From SM64.Generated Require behavior_actions object_helpers behavior_data audio_external.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module BA := behavior_actions.
Module OH := object_helpers.
Local Opaque Float32.add Float32.mul Float32.of_int Float.sub Float.to_single Float.of_int Float32.of_bits Float.of_bits
  Float32.cmp Float32.sub Float32.of_intu Float32.of_double Float.add.

Definition CHr (i : Z) : Prop := 2 <= i < 4 \/ 156 <= i < 172 \/ 196 <= i < 204 \/ 244 <= i < 252 \/ 268 <= i < 272
  \/ 308 <= i < 312 \/ 332 <= i < 336.

Lemma div2 : forall ge t m v, sem_binary_operation ge Odiv (Vint t) tint (Vint (Int.repr 2)) tint m = Some v -> v = Vint (Int.divs t (Int.repr 2)).
Proof.
  intros ge t m v E. unfold sem_binary_operation, sem_div, sem_binarith, sem_cast in E. cbn in E.
  change (Int.eq (Int.repr 2) Int.mone) with false in E. change (Int.eq (Int.repr 2) Int.zero) with false in E.
  rewrite andb_false_r in E. cbn in E. injection E as <-. reflexivity.
Qed.

Section ACT.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge BA._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Variable Q : reg.
Hypothesis HQ : forall b z, Q b z -> b <> Ob /\ b <> bco.
Hypothesis Hsnd : forall va m v m', Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> calls ge BA._cur_obj_play_sound_2 va m v m' -> fr Q m m'.
Definition CR : reg := fun b z => (b = Ob /\ CHr (z - oo)) \/ Q b z.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).

Ltac stc := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    try (let K := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K);
    match goal with F : fr CR ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr CR m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S |
      cbn [size_chunk]; unfold CR, CHr; intros; left; split; [ reflexivity | num ] ] ]); clear F end end; clear S.
Ltac fk := match goal with
  | |- forall v : val, sem_binary_operation _ Odiv _ _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; apply div2 in E; subst v
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- end.
Ltac spl := lazymatch goal with |- _ = _ /\ _ => split; [ reflexivity | ] end.
Ltac gc := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fk | spl | stc ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* what the walk does not need: any value *)
Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => intros ? _
  | |- forall (_ : ptrofs) (_ : bitfield), _ => let bf := fresh "bf" in intros ? bf; destruct bf; unfold drf; evs
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro
  | |- cst _ _ _ _ _ => apply cst_any; intro
  | |- cond _ _ _ _ _ => apply cond_any
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- dK ?v _ => is_var v; destruct v; try exact I
  | |- fK _ _ ?v _ => is_var v; destruct v; try exact I end; evs.
Ltac gu := repeat (first [ progress gc | un1 ]).
Definition PosIs (m : mem) (x y z : float32) : Prop := Mem.load Mfloat32 m Ob (oo + 160) = Some (Vsingle x)
  /\ Mem.load Mfloat32 m Ob (oo + 164) = Some (Vsingle y) /\ Mem.load Mfloat32 m Ob (oo + 168) = Some (Vsingle z).
Definition ActIs (m : mem) (a : int) : Prop := Mem.load Mint32 m Ob (oo + 332) = Some (Vint a).
Ltac cel := match goal with L : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v' => replace z' with z by num; exact L end.
Ltac fin := match goal with P := retQ _ _ : post |- _ => unfold P end; unfold PosIs, ActIs; evs; repeat (lazymatch goal with |- _ /\ _ => split end); first [ assumption | cel ].
Notation run f m m' := (exists t0 vr, eval_funcall function_entry2 ge m (Internal f) [] t0 m' vr).

Lemma tan_ok : forall m m', cur m -> run OH.f_cur_obj_become_tangible m m' -> fr CR m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CR m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_become_tangible. gu. all: unfold Post; evs; assumption. Qed.
Lemma itn_ok : forall m m', cur m -> run OH.f_cur_obj_become_intangible m m' -> fr CR m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CR m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_become_intangible. gu. all: unfold Post; evs; assumption. Qed.
Lemma enr_ok : forall m m', cur m -> run OH.f_cur_obj_enable_rendering m m' -> fr CR m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CR m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_enable_rendering. gu. all: unfold Post; evs; assumption. Qed.
Lemma dir_ok : forall m m', cur m -> run OH.f_cur_obj_disable_rendering m m' -> fr CR m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CR m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_disable_rendering. gu. all: unfold Post; evs; assumption. Qed.

Definition HF : float := Float.of_bits (Int64.repr 4602678819172646912).
Definition jt (t : int) : float32 := Float.to_single (Float.sub (Float.of_int (Int.and (Int.divs t (Int.repr 2)) (Int.repr 1))) HF).
Definition F5 : float32 := Float32.of_bits (Int.repr 1084227584).
Definition jm (t : int) (k : float32) (x : float32) : float32 := Float32.add x (Float32.mul (jt t) k).
Definition F2i : float32 := Float32.of_int (Int.repr 2).
Definition F4i : float32 := Float32.of_int (Int.repr 4).

Lemma act4 : forall m m' (t : int) px py pz, cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) ->
  PosIs m px py pz -> ActIs m (Int.repr 4) -> run BA.f_opened_cannon_act_4 m m' -> fr CR m m' /\
  if Int.lt (Int.repr 67) t
  then ActIs m' (Int.repr 6) /\ PosIs m' (jm t F4i (jm t F2i px)) (Float32.add py F5) (jm t F4i (jm t F2i pz))
  else ActIs m' (Int.repr 4) /\ PosIs m' (jm t F2i px) (Float32.add py F5) (jm t F2i pz).
Proof.
  intros m m' t px py pz Lc Lt (Lx & Ly & Lz) La (t0 & vr & H).
  fstart BA.f_opened_cannon_act_4.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ fr Q m mm).
  { gc. destruct (Int.eq t (Int.repr 0)); evs; gu.
    - intros vr0 m1 C. spl. eapply Hsnd; eassumption.
    - apply fr_refl. }
  intros o L ms (-> & Fq).
  apply (fun Q' => q_keep Ob bco Q HQ _ _ _ _ _ _ Fq Q') in Lc, Lt, Lx, Ly, Lz, La; try (first [ left; reflexivity | right; reflexivity ]).
  assert (F : fr CR m ms) by (eapply fr_impl; [ | exact Fq ]; intros b z _ I; right; exact I).
  forget. gc.
  destruct (Int.lt (Int.repr 67) t); evs; gc; fin.
Qed.

Lemma cr_keep : forall m m1 ch b z v, fr CR m m1 -> (b = bco \/ (b = Ob /\ forall i, z <= i < z + size_chunk ch -> ~ CHr (i - oo))) ->
  Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v.
Proof.
  intros m m1 ch b z v F B L. apply (fr_keep _ _ _ _ _ _ _ F L). intros i Hi K.
  destruct K as [(E & R) | K]; [ | destruct (HQ _ _ K); destruct B as [B | (B & _)]; contradiction ].
  destruct B as [-> | (_ & B)]; [ exact (Nco E) | exact (B i Hi R) ].
Qed.
Hypothesis Ftan : is_fn ge BA._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fitn : is_fn ge BA._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Fenr : is_fn ge BA._cur_obj_enable_rendering OH.f_cur_obj_enable_rendering.
Hypothesis Fdir : is_fn ge BA._cur_obj_disable_rendering OH.f_cur_obj_disable_rendering.
Variable bsh : block.
Hypothesis Ssh : Genv.find_symbol ge BA._gMarioShotFromCannon = Some bsh.
Hypothesis Qsh : forall z, Q bsh z.
(* the callees move CR's cells only: the place and the action are not among theirs *)
Definition CP (m m1 : mem) : Prop := fr CR m m1 /\ forall ch z, 160 <= z - oo -> Mem.load ch m1 Ob z = Mem.load ch m Ob z.
End ACT.
