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
(* the four rendering / tangible callees: the node flags and oIntangibleTimer *)
Definition CQ : reg := fun b z => b = Ob /\ (2 <= z - oo < 4 \/ 156 <= z - oo < 160).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).

Ltac stc := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    try (let K := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K);
    match goal with F : fr ?RR ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr RR m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S |
      cbn [size_chunk]; unfold CR, CQ, CHr; intros; first [ left; split; [ reflexivity | num ] | split; [ reflexivity | num ] | right; solve [ auto ] ] ] ]); clear F end end; clear S.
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
Ltac fin := try match goal with P := retQ _ _ : post |- _ => unfold P end; unfold PosIs, ActIs; evs; repeat (lazymatch goal with |- _ /\ _ => split end); first [ assumption | cel | idtac ].
Notation run f m m' := (exists t0 vr, eval_funcall function_entry2 ge m (Internal f) [] t0 m' vr).

Lemma tan_ok : forall m m', cur m -> run OH.f_cur_obj_become_tangible m m' -> fr CQ m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CQ m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_become_tangible. gu. all: unfold Post; evs; assumption. Qed.
Lemma itn_ok : forall m m', cur m -> run OH.f_cur_obj_become_intangible m m' -> fr CQ m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CQ m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_become_intangible. gu. all: unfold Post; evs; assumption. Qed.
Lemma enr_ok : forall m m', cur m -> run OH.f_cur_obj_enable_rendering m m' -> fr CQ m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CQ m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_enable_rendering. gu. all: unfold Post; evs; assumption. Qed.
Lemma dir_ok : forall m m', cur m -> run OH.f_cur_obj_disable_rendering m m' -> fr CQ m m'.
Proof. intros m m' Lc (t0 & vr & H). pose proof (fr_refl CQ m) as F. pose proof Sco as Sco'. change (Genv.find_symbol ge OH._gCurrentObject = Some bco) in Sco'. fstart OH.f_cur_obj_disable_rendering. gu. all: unfold Post; evs; assumption. Qed.

Definition HF : float := Float.of_bits (Int64.repr 4602678819172646912).
Definition jt (t : int) : float32 := Float.to_single (Float.sub (Float.of_int (Int.and (Int.divs t (Int.repr 2)) (Int.repr 1))) HF).
Definition F5 : float32 := Float32.of_bits (Int.repr 1084227584).
Definition jm (t : int) (k : float32) (x : float32) : float32 := Float32.add x (Float32.mul (jt t) k).
Definition F2i : float32 := Float32.of_int (Int.repr 2).
Definition F4 : float32 := Float32.of_bits (Int.repr 1082130432).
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
Lemma cq_cr : forall m m1, fr CQ m m1 -> fr CR m m1.
Proof. intros m m1 F. eapply fr_impl; [ | exact F ]. intros b z _ (E & R). left. split; [ exact E | unfold CHr; lia ]. Qed.
Lemma cq_keep : forall m m1 ch b z v, fr CQ m m1 -> (b = bco \/ (b = Ob /\ (160 <= z - oo))) ->
  Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v.
Proof.
  intros m m1 ch b z v F B L. apply (fr_keep _ _ _ _ _ _ _ F L). intros i Hi (E & R).
  destruct B as [-> | (_ & B)]; [ exact (Nco E) | lia ].
Qed.
(* a call of one of them: the frame and the known loads move over *)
Ltac cq Fn Ok := let m2 := fresh "mc" in let EV := fresh "EV" in callee Fn m2 EV;
  match type of EV with eval_funcall _ _ ?mb _ _ ?t0 _ ?vr =>
    let K := fresh "Kc" in assert (K : fr CQ mb m2) by (apply Ok; [ assumption | exists t0, vr; exact EV ]); clear EV;
    repeat match goal with L : Mem.load ?ch mb ?b ?z = Some ?v |- _ =>
      let L' := fresh "L" in assert (L' : Mem.load ch m2 b z = Some v)
        by (apply (cq_keep mb m2 ch b z v K); [ first [ left; reflexivity | right; split; [ reflexivity | num ] ] | exact L ]); clear L end;
    match goal with F : fr CR ?m0 mb |- _ => let F' := fresh "F" in assert (F' : fr CR m0 m2) by (exact (fr_trans _ _ _ _ F (cq_cr _ _ K))); clear F end; clear K end; evs.
Ltac cqs := first [ cq Ftan tan_ok | cq Fitn itn_ok | cq Fenr enr_ok | cq Fdir dir_ok ].
Ltac ga := repeat (first [ progress gc | cqs | un1 ]).
Definition HomeIs (m : mem) (x y z : float32) : Prop := Mem.load Mfloat32 m Ob (oo + 356) = Some (Vsingle x)
  /\ Mem.load Mfloat32 m Ob (oo + 360) = Some (Vsingle y) /\ Mem.load Mfloat32 m Ob (oo + 364) = Some (Vsingle z).

(* a function whose one local is an unused 4-byte array: allocated before the body, freed after *)
Definition nov : reg := fun _ _ => False.
Lemma fn_fill : forall f m t m' vr (P : mem -> Prop), fn_vars f = [(BA._filler, tarray tuchar 4)] -> fn_params f = [] -> fn_return f = tvoid ->
  eval_funcall function_entry2 ge m (Internal f) [] t m' vr ->
  (forall m1 b1, fr nov m m1 -> (forall ch b z v, Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v) ->
     wp ge (PTree.set BA._filler (b1, tarray tuchar 4) empty_env) (fn_body f) (retQ tvoid (fun _ => P)) [] m1) ->
  exists m2, P m2 /\ Mem.nextblock m' = Mem.nextblock m2 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m2 m'.
Proof.
  intros f m t m' vr P V Np Rt H W.
  refine (fn_wpv ge f [] m t m' vr (fun _ mf => exists m2, P m2 /\ Mem.nextblock mf = Mem.nextblock m2 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m2 mf) H _).
  intros e m1 AL. rewrite V in AL. inv AL. match goal with A : alloc_variables _ _ _ [] _ _ |- _ => inv A end.
  match goal with A : Mem.alloc m 0 _ = (?ma, ?ba) |- _ => rename A into Al; rename ba into b1 end.
  rewrite Np, Rt. cbn [binds].
  assert (Fr1 : fr nov m m1).
  { split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ Al); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Al) ]. }
  assert (Ld1 : forall ch b z v, Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v)
    by (intros ch b z v L; exact (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ L)).
  refine (wp_impl ge _ _ _ _ _ _ (W m1 b1 Fr1 Ld1) _).
  assert (K : forall m2, P m2 -> forall mf, Mem.free_list m2 (blocks_of_env ge (PTree.set BA._filler (b1, tarray tuchar 4) empty_env)) = Some mf ->
     exists m0, P m0 /\ Mem.nextblock mf = Mem.nextblock m0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m0 mf).
  { intros m2 Pm mf Fl. change (blocks_of_env ge (PTree.set BA._filler (b1, tarray tuchar 4) empty_env)) with [(b1, 0, 4)] in Fl.
    cbn [Mem.free_list] in Fl. destruct (Mem.free m2 b1 0 4) as [mz |] eqn:Fz; [ | discriminate Fl ]. injection Fl as <-.
    exists m2. split; [ exact Pm | split; [ exact (Mem.nextblock_free _ _ _ _ _ Fz) | ] ].
    apply (Mem.free_unchanged_on _ _ _ _ _ _ Fz). intros i _ Vb. exact (Mem.fresh_block_alloc _ _ _ _ _ Al Vb). }
  intros o L2 m2 R. unfold retQ in *. destruct o as [ | | | [(v0, ty)|] ]; first [ exact (K m2 R) | exact R | destruct v0; intros w C; exact (K m2 (R w C)) ].
Qed.
(* act 1 and act 3 have such an array *)
Lemma fill_out : forall f m m' (P : mem -> Prop), fn_vars f = [(BA._filler, tarray tuchar 4)] -> fn_params f = [] -> fn_return f = tvoid -> run f m m' ->
  (forall m1 b1, fr CR m m1 -> (forall ch b z v, Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v) ->
     wp ge (PTree.set BA._filler (b1, tarray tuchar 4) empty_env) (fn_body f) (retQ tvoid (fun _ m2 => fr CR m m2 /\ P m2)) [] m1) ->
  Mem.valid_block m Ob ->
  (forall m2 m3, (forall ch z v, Mem.load ch m2 Ob z = Some v -> Mem.load ch m3 Ob z = Some v) -> P m2 -> P m3) -> fr CR m m' /\ P m'.
Proof.
  intros f m m' P V Np Rt (t0 & vr & H) W Vo HP.
  destruct (fn_fill f m t0 m' vr (fun m2 => fr CR m m2 /\ P m2) V Np Rt H) as (m2 & (F2 & P2) & Nb & U).
  { intros m1 b1 Fr1 Ld1. apply (W m1 b1); [ eapply fr_impl; [ | exact Fr1 ]; intros b z _ [] | exact Ld1 ]. }
  split.
  - destruct F2 as (N2 & U2). split; [ rewrite Nb; exact N2 | ]. apply (Mem.unchanged_on_trans _ _ _ _ U2).
    apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (Vb & _) _. exact Vb.
  - apply (HP m2 m'); [ | exact P2 ]. intros ch z v L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i _; exact Vo | exact L ].
Qed.
Ltac evf := repeat match goal with |- context [@PTree.get ?A ?x (PTree.set ?a ?b empty_env)] =>
  change (@PTree.get A x (PTree.set a b empty_env)) with (@None (block * type)) end; evs.
Ltac gcf := repeat (first [ stp | progress (unfold vK at 1; evs; evf) | gl | ldk | fk | spl | stc ]; rewrite ?add_repr; cbn [Z.add]; evs; evf).
Ltac gaf := repeat (first [ progress gcf | cqs | un1 ]).
Ltac ltk := unfold Int.lt in *; repeat match goal with
  | H : context [zlt ?a ?b] |- _ => destruct (zlt a b); try discriminate H
  | |- context [zlt ?a ?b] => destruct (zlt a b) end;
  repeat match goal with H : context [Int.signed (Int.repr ?n)] |- _ => change (Int.signed (Int.repr n)) with n in H end;
  first [ reflexivity | lia ].
Ltac ltg := repeat match goal with |- context [Int.lt ?a ?k] =>
  first [ replace (Int.lt a k) with true by ltk | replace (Int.lt a k) with false by ltk ] end; cbv iota.

Ltac unf := try match goal with P := retQ _ _ : post |- _ => unfold P end; unfold PosIs, ActIs; evs.
Lemma act0 : forall m m' (t : int) px py pz hx hy hz, cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) ->
  PosIs m px py pz -> HomeIs m hx hy hz -> ActIs m (Int.repr 0) -> run BA.f_opened_cannon_act_0 m m' -> fr CR m m' /\
  (ActIs m' (Int.repr 0) \/ ActIs m' (Int.repr 4)) /\
  if Int.eq t (Int.repr 0) then PosIs m' hx hy hz else PosIs m' px py pz.
Proof.
  intros m m' t px py pz hx hy hz Lc Lt (Lx & Ly & Lz) (Hx & Hy & Hz) La (t0 & vr & H). try unfold ActIs in La. pose proof (fr_refl CR m) as F.
  fstart BA.f_opened_cannon_act_0. gc.
  destruct (Int.eq t (Int.repr 0)); evs; ga; fin;
    try first [ left; cel | right; cel ].
Qed.
Lemma vOb : forall m ch z v, Mem.load ch m Ob z = Some v -> Mem.valid_block m Ob.
Proof.
  intros m ch z v L. apply (Mem.valid_access_valid_block m ch Ob z).
  apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ].
Qed.
Lemma act1 : forall m m' px py pz, cur m -> PosIs m px py pz -> ActIs m (Int.repr 1) -> run BA.f_opened_cannon_act_1 m m' -> fr CR m m' /\
  ActIs m' (Int.repr 1) /\ PosIs m' px py pz.
Proof.
  intros m m' px py pz Lc (Lx & Ly & Lz) La H. pose proof (vOb _ _ _ _ Lx) as Vo.
  apply (fill_out BA.f_opened_cannon_act_1 m m' (fun mm => ActIs mm (Int.repr 1) /\ PosIs mm px py pz) eq_refl eq_refl eq_refl H); [ | exact Vo | ].
  2: { intros m2 m3 K (A & X & Y & Z). exact (conj (K _ _ _ A) (conj (K _ _ _ X) (conj (K _ _ _ Y) (K _ _ _ Z)))). }
  intros m1 b1 F Ld. unfold ActIs in La. apply Ld in Lc, Lx, Ly, Lz, La. clear Ld. unfold BA.f_opened_cannon_act_1. cbn [fn_body]. set (Post := retQ _ _).
  gaf. idtac. fin.
Qed.
Lemma act2 : forall m m' px py pz, cur m -> PosIs m px py pz -> run BA.f_opened_cannon_act_2 m m' -> fr CR m m' /\
  ActIs m' (Int.repr 3) /\ PosIs m' px py pz.
Proof.
  intros m m' px py pz Lc (Lx & Ly & Lz) (t0 & vr & H). try unfold ActIs in La. pose proof (fr_refl CR m) as F.
  fstart BA.f_opened_cannon_act_2. ga. fin.
Qed.
Lemma act3 : forall m m' (t : int) px py pz, cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) -> PosIs m px py pz ->
  ActIs m (Int.repr 3) -> run BA.f_opened_cannon_act_3 m m' -> fr CR m m' /\
  ActIs m' (if Int.lt (Int.repr 3) t then Int.repr 0 else Int.repr 3) /\ PosIs m' px py pz.
Proof.
  intros m m' t px py pz Lc Lt (Lx & Ly & Lz) La H. pose proof (vOb _ _ _ _ Lx) as Vo.
  apply (fill_out BA.f_opened_cannon_act_3 m m' (fun mm => ActIs mm (if Int.lt (Int.repr 3) t then Int.repr 0 else Int.repr 3) /\ PosIs mm px py pz) eq_refl eq_refl eq_refl H); [ | exact Vo | ].
  2: { intros m2 m3 K (A & X & Y & Z). exact (conj (K _ _ _ A) (conj (K _ _ _ X) (conj (K _ _ _ Y) (K _ _ _ Z)))). }
  intros m1 b1 F Ld. unfold ActIs in La. apply Ld in Lc, Lx, Ly, Lz, La, Lt. clear Ld. unfold BA.f_opened_cannon_act_3. cbn [fn_body]. set (Post := retQ _ _).
  gcf. destruct (Int.lt (Int.repr 3) t); evs; gaf; fin.
Qed.
Lemma act5 : forall m m' (t : int) px py pz, cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) -> PosIs m px py pz ->
  ActIs m (Int.repr 5) -> run BA.f_opened_cannon_act_5 m m' -> fr CR m m' /\
  ActIs m' (if Int.lt t (Int.repr 25) then Int.repr 5 else Int.repr 1) /\ PosIs m' px py pz.
Proof.
  intros m m' t px py pz Lc Lt (Lx & Ly & Lz) La (t0 & vr & H).
  fstart BA.f_opened_cannon_act_5.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ fr Q m mm).
  { gc. destruct (Int.eq t (Int.repr 0)); evs; gu.
    - intros vr0 m1 C. spl. eapply Hsnd; eassumption.
    - apply fr_refl. }
  intros o L ms (-> & Fq).
  apply (fun Q' => q_keep Ob bco Q HQ _ _ _ _ _ _ Fq Q') in Lc, Lt, Lx, Ly, Lz, La; try (first [ left; reflexivity | right; reflexivity ]).
  assert (F : fr CR m ms) by (eapply fr_impl; [ | exact Fq ]; intros b z _ I; right; exact I).
  forget. gc. destruct (Int.lt t (Int.repr 4)) eqn:E4; evs; [ | gc; destruct (Int.lt t (Int.repr 20)) eqn:E20; evs; gc; [ gu | destruct (Int.lt t (Int.repr 25)) eqn:E25; evs; gc ] ]; gc; unf; ltg; fin.
Qed.
Lemma act6 : forall m m' (t : int) px py pz, cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) -> PosIs m px py pz ->
  ActIs m (Int.repr 6) -> run BA.f_opened_cannon_act_6 m m' -> fr CR m m' /\
  ActIs m' (if Int.lt t (Int.repr 26) then Int.repr 6 else Int.repr 5) /\
  if Int.lt t (Int.repr 4) then PosIs m' (jm t F4 px) py (jm t F4 pz) else PosIs m' px py pz.
Proof.
  intros m m' t px py pz Lc Lt (Lx & Ly & Lz) La (t0 & vr & H).
  fstart BA.f_opened_cannon_act_6.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ fr Q m mm).
  { gc. destruct (Int.eq t (Int.repr 0)); evs; gu.
    - intros vr0 m1 C. spl. eapply Hsnd; eassumption.
    - apply fr_refl. }
  intros o L ms (-> & Fq).
  apply (fun Q' => q_keep Ob bco Q HQ _ _ _ _ _ _ Fq Q') in Lc, Lt, Lx, Ly, Lz, La; try (first [ left; reflexivity | right; reflexivity ]).
  assert (F : fr CR m ms) by (eapply fr_impl; [ | exact Fq ]; intros b z _ I; right; exact I).
  forget. gc. destruct (Int.lt t (Int.repr 4)) eqn:E4; evs;
    [ gc | gc; destruct (Int.lt t (Int.repr 6)) eqn:E6; evs; gc; [ | destruct (Int.lt t (Int.repr 22)) eqn:E22; evs; gc; [ gu | destruct (Int.lt t (Int.repr 26)) eqn:E26; evs; gc ] ] ]; gc; unf; ltg; fin.
Qed.
End ACT.
