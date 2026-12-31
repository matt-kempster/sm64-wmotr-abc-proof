(* BoxSpawnNv.v -- BoxSpawn.act1_run and act4_run where the own writes also say what they store: numbers only (NVf), and an action     *)
(* in 0 .. 5; the deletion mark is one store of 0.  BoxSpawn's two theorems follow from these (its Row and Rdl ask less).             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers save_file behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require BhvStep BoxSpawn.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import BoxHit.
Import ListNotations.
Local Open Scope Z_scope.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Notation Pdl := (fun d : Z => 116 <= d < 118).
Notation Pow := BoxSpawn.Pow.
Notation act5 b := (exists a, Mem.load Mint32 b Ob (oo + 332) = Some (Vint (Int.repr a)) /\ 0 <= a <= 5).

Ltac nvs S := match type of S with Mem.store _ ?mc _ _ ?v = Some _ => match goal with N : NVf ?a mc |- _ =>
  let N' := fresh "Nv" in pose proof (nvf_store _ _ _ _ _ _ _ N S ltac:(first [ exact I | destruct v; exact I | cbn; exact I ])) as N' end end.
Ltac stkn := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S; nvs S; clear S; evs.
Ltac unn := lazymatch goal with |- forall v, sem_unary_operation _ (Vint _) _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; cbn in E; injection E as <-
  | |- forall v, sem_cast (Vint _) _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; cbn in E; injection E as <- end.
Ltac g2n1 := first [ stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stkn | progress anyv | apply cond_any | glu | unk | sany ].
Ltac g2n := repeat (g2n1; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem hid_nv : forall m a t m' vr, NVf a m -> cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_hide) [] t m' vr -> NVf a m'.
Proof. intros m a t m' vr N Lc H. fstart OH.f_cur_obj_hide. g2n. all: unfold Post; evs; assumption. Qed.
Theorem itn_nv : forall m a t m' vr, NVf a m -> cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_intangible) [] t m' vr -> NVf a m'.
Proof.
  intros m a t m' vr N Lc H. fstart OH.f_cur_obj_become_intangible.
  repeat (first [ unn | g2n1 ]; rewrite ?add_repr; cbn [Z.add]; evs).
  all: unfold Post; evs; assumption.
Qed.
Theorem del_st : forall m t m' vr, eval_funcall function_entry2 ge m (Internal OH.f_obj_mark_for_deletion) [Vptr Ob (Ptrofs.repr oo)] t m' vr ->
  Mem.store Mint16signed m Ob (oo + 116) (Vint Int.zero) = Some m'.
Proof.
  intros m t m' vr H. fstart OH.f_obj_mark_for_deletion.
  repeat (first [ stp | progress (unfold vK at 1; evs) | gl | (split; [ reflexivity | ]) | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
  intros mx S. ofs S. unfold Post; evs. exact S.
Qed.

Hypothesis Fitn : is_fn ge OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Fhid : is_fn ge OH._cur_obj_hide OH.f_cur_obj_hide.
Hypothesis Fdel : is_fn ge OH._obj_mark_for_deletion OH.f_obj_mark_for_deletion.
Hypothesis Fsf : is_fn ge BA._save_file_get_flags save_file.f_save_file_get_flags.
Hypothesis Rsf : forall m t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_save_file_get_flags) [] t m' vr -> m' = m.
Variables fmd fsp fcn fms ftr fsn : function.
Hypothesis Fmd : is_fn ge OH._cur_obj_set_model fmd.
Hypothesis Fsp : is_fn ge OH._spawn_object fsp.
Hypothesis Fcn : is_fn ge BA._exclamation_box_spawn_contents fcn.
Hypothesis Fms : is_fn ge BA._spawn_mist_particles_variable fms.
Hypothesis Ftr : is_fn ge BA._spawn_triangle_break_particles ftr.
Hypothesis Fsn : is_fn ge BA._create_sound_spawner fsn.

Variable I : mem -> Prop.
Variables K R : mem -> mem -> Prop.
Hypothesis Rr : forall a, R a a.
Hypothesis Rt : forall a b c, R a b -> R b c -> R a c.
Hypothesis Rk : forall a b, K a b -> R a b.
Hypothesis Row : forall a b, fr (RG Pow) a b -> NVf a b -> act5 b -> I a -> I b /\ R a b.
Hypothesis Rdl : forall a b, Mem.store Mint16signed a Ob (oo + 116) (Vint Int.zero) = Some b -> I a -> I b /\ R a b.
Hypothesis Kc : forall a b, K a b -> cur a -> cur b.
Hypothesis Kl : forall a b ch d v, K a b -> 116 <= d /\ d + size_chunk ch <= 140 \/ 144 <= d /\ d + size_chunk ch <= 392 -> Mem.load ch a Ob (oo + d) = Some v -> Mem.load ch b Ob (oo + d) = Some v.
Variables rb tb : block.
Hypothesis Srb : Genv.find_symbol ge BA._bhvRotatingExclamationMark = Some rb.
Hypothesis Stb : Genv.find_symbol ge BA._sExclamationBoxContents = Some tb.
Hypothesis Ksp : forall m i t m' vr, I m ->
  eval_funcall function_entry2 ge m (Internal fsp) [Vptr Ob (Ptrofs.repr oo); Vint i; Vptr rb Ptrofs.zero] t m' vr -> I m' /\ K m m'.
(* the box's height, told to the spawn of the contents alone *)
Variable Y : mem -> Prop.
Hypothesis Kcn : forall m v t m' vr, I m -> Y m -> (exists p, Mem.load Mint32 m Ob (oo + 324) = Some p /\ sem_cast p tint tuchar m = Some v) ->
  eval_funcall function_entry2 ge m (Internal fcn) [Vptr tb Ptrofs.zero; v] t m' vr -> I m' /\ K m m'.
Hypothesis Kms : forall m v1 v2 v3 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fms) [v1; v2; v3] t m' vr -> I m' /\ K m m'.
Hypothesis Ktr : forall m v1 i v3 v4 t m' vr, (forall b o, v4 <> Vptr b o) -> I m -> eval_funcall function_entry2 ge m (Internal ftr) [v1; Vint i; v3; v4] t m' vr -> I m' /\ K m m'.
Hypothesis Ksn : forall m i t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fsn) [Vint i] t m' vr -> I m' /\ K m m'.

Hypothesis Kmd : forall m v1 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fmd) [v1] t m' vr -> I m' /\ K m m'.

(* after a walked callee: I, R from m on, and the known loads *)
Ltac trl m0 mc mx tac := repeat match goal with L : Mem.load ?ch mc Ob ?z = Some ?v |- _ =>
    lazymatch goal with _ : Mem.load ch mx Ob z = Some v |- _ => fail | _ => assert (Mem.load ch mx Ob z = Some v) by (tac L) end end.
Ltac wk E := match type of E with I ?mx /\ K ?mc ?mx => let I' := fresh "Im" in let K' := fresh "Km" in destruct E as (I' & K');
  match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _ |- _ =>
    pose proof (Rt _ _ _ R0 (Rk _ _ K')); pose proof (Kc _ _ K' C0);
    trl m0 mc mx ltac:(fun L => apply (Kl _ _ _ _ _ K'); [ cbn [size_chunk]; lia | exact L ]); clear R0 end end; evs.
(* after an own-slot run *)
Ltac a5 F := eexists; split; [ first [ eassumption | apply (fr_keep _ _ _ _ _ _ _ F); [ eassumption | unfold Rg, Ptg, Pvs; cbn [size_chunk]; intros ? ? (? & ?); lia ] ] | lia ].
Ltac ow F NN := match type of F with fr _ ?mc ?mx => 
  match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _, I0 : I mc |- _ =>
    let I' := fresh "Im" in let K' := fresh "Rm" in let W := fresh in assert (W : fr (RG Pow) mc mx) by (refine (fr_impl _ _ _ _ _ F); unfold Rg, Ptg, Pvs, Pow; intros ? ? _ (? & ?); split; [ assumption | lia ]); destruct (Row mc mx W NN ltac:(a5 F) I0) as (I' & K'); clear W;
    pose proof (Rt _ _ _ R0 K'); pose proof (cur_fr _ _ _ Nco _ _ _ F C0);
    trl m0 mc mx ltac:(fun L => apply (fr_keep _ _ _ _ _ _ _ F L); unfold Rg, Ptg, Pvs; cbn [size_chunk]; intros ? ? (? & ?); lia); clear R0 end end; evs.
(* a store into the own slot *)
Ltac stw := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let F := fresh "F" in assert (F : fr (RG (fun d => 332 <= d < 336)) mc m1') by (eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg; intros; split; [ reflexivity | num ] ]);
    let L := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as L; cbn [Val.load_result] in L;
    replace z with (oo + 332) in L by lia;
    match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _, I0 : I mc |- _ =>
    let I' := fresh "Im" in let K' := fresh "Rm" in let W := fresh in let NN := fresh in assert (W : fr (RG Pow) mc m1') by (refine (fr_impl _ _ _ _ _ F); unfold Rg, Pow; intros ? ? _ (? & ?); split; [ assumption | lia ]); assert (NN : NVf mc m1') by (exact (nvf_store _ _ _ _ _ _ _ (conj (BhvStep.nvB_refl _ _) (Ple_refl _)) S Logic.I)); destruct (Row mc m1' W NN ltac:(a5 F) I0) as (I' & K'); clear NN; clear W;
    pose proof (Rt _ _ _ R0 K'); pose proof (cur_fr _ _ _ Nco _ _ _ F C0);
    trl m0 mc m1' ltac:(fun L => apply (fr_keep _ _ _ _ _ _ _ F L); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia); clear R0 end end; evs.
Ltac csp := lazymatch goal with |- forall v, sem_cast (Vptr ?b ?o) _ _ _ = Some v -> _ => 
  let p := fresh "p" in let E := fresh "Ep" in intros p E; change (Some (Vptr b o) = Some p) in E; injection E as <- end.
Lemma cst_sh : forall m v (Q : val -> Prop), (forall w, (forall b o, w <> Vptr b o) -> Q w) -> cst m v tint tshort Q.
Proof. intros m v Q H. unfold cst, tint, tshort. destruct v; try (intros w E; discriminate E). apply H. discriminate. Qed.
Lemma kshl : forall g a b m v, Int.ltu b Int.iwordsize = true -> sem_binary_operation g Oshl (Vint a) tuint (Vint b) tint m = Some v -> v = Vint (Int.shl a b).
Proof. intros g a b m v H E. unfold sem_binary_operation, sem_shl, sem_shift in E. cbn [classify_shift typeconv remove_attributes change_attributes tuint tint] in E. rewrite H in E. injection E as <-. reflexivity. Qed.
Lemma kor : forall g a b t m v, t = tuint \/ t = tint -> sem_binary_operation g Oor (Vint a) tuint (Vint b) t m = Some v -> v = Vint (Int.or a b).
Proof. intros g a b t m v [-> | ->] E; unfold sem_binary_operation in E; cbn in E; injection E as <-; reflexivity. Qed.
Lemma kcs : forall a m v, sem_cast (Vint a) tuint (Tint I32 Signed noattr) m = Some v -> v = Vint a.
Proof. intros a m v E. cbn in E. injection E as <-. reflexivity. Qed.
Ltac kop := try (lazymatch goal with |- bop _ _ Oor tuint _ (Vint _) (Vint _) _ => unfold bop at 1; cbn [classify_add typeconv remove_attributes change_attributes tuint tint] end);
  let v := fresh "v" in let E := fresh "E" in lazymatch goal with
  | |- forall v, sem_cast (Vint _) tuint (Tint I32 Signed noattr) _ = Some v -> _ => intros v E; apply kcs in E; subst v
  | |- forall v, sem_binary_operation _ Oshl (Vint _) tuint (Vint _) _ _ = Some v -> _ => intros v E; apply kshl in E; [ subst v | vm_compute; reflexivity ]
  | |- forall v, sem_binary_operation _ Oor (Vint _) tuint (Vint _) _ _ = Some v -> _ => intros v E; apply kor in E; [ subst v | auto ] end.
Ltac gw := repeat (first [ kop | lazymatch goal with |- forall v : val, sem_cast (Vsingle _) _ _ _ = Some v -> _ => intros ? _ end; evs | apply cst_sh; intros ? ?; evs | stp | csp | progress (unfold vK at 1; evs) | gl | ldk | ldu | orr | (split; [ reflexivity | ]) | stw | progress anyv | apply cond_any | glu | unk | match goal with |- if ?c then _ else _ => destruct c end ]; rewrite ?add_repr; cbn [Z.add]; evs).

Theorem act1_run : forall m t0 t m' vr g6, at_lid Ob bco oo m 1 t -> I m -> Mem.load Mint16signed m Ob (oo + 116) = Some g6 ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_1) [] t0 m' vr ->
  I m' /\ R m m' /\ exists a', (a' = 1 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')) /\ Mem.load Mint16signed m' Ob (oo + 116) = Some g6.
Proof.
  intros m t0 t m' vr g6 (Lc & La & Lt) HI L6 H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (Rr m) as R0. fstart BA.f_exclamation_box_act_1. gw.
  callee Fitn m1 EV1. pose proof (itn_nv _ m _ _ _ (conj (BhvStep.nvB_refl _ _) (Ple_refl _)) Lc EV1) as NN1. apply (itn_run ge Hcenv Ob bco oo Sco Hoo Nco) in EV1; [ | exact Lc ]. ow EV1 NN1. gw.
  all: try (callee Fsp m2 EV2; apply Ksp in EV2; [ | assumption ]; wk EV2; gw; callee Fmd m3 EV3; apply Kmd in EV3; [ | assumption ]; wk EV3; gw).
  all: callee Fsf m4 EV4; apply Rsf in EV4; subst m4; evs; gw.
  all: try (callee Fmd m5 EV5; apply Kmd in EV5; [ | assumption ]; wk EV5; gw).
  all: unfold Post; evs; split; [ assumption | split; [ assumption | ] ]; first [ exists 2; split; [ right; reflexivity | split; assumption ] | exists 1; split; [ left; reflexivity | split; assumption ] ].
Qed.
(* the byte's test: the load and the verdict kept *)
Ltac ldp := lazymatch goal with |- forall v, Mem.load _ _ _ _ = Some v -> _ => let p := fresh "p" in let E := fresh "Ep" in intros p E; ofs E end.
Ltac cle := match goal with |- bop _ _ Ole _ _ ?v _ _ => is_var v; destruct v; evs; try (let E := fresh in intros ? E; cbn in E; discriminate E) end.
Ltac gwp := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | ldp | cle ]; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma cst_uc : forall m v (Q : val -> Prop), (forall w, sem_cast v tint tuchar m = Some w -> Q w) -> cst m v tint tuchar Q.
Proof. intros m v Q H. unfold cst. destruct v; try exact H; try (apply H; reflexivity); intros; apply H; assumption. Qed.
Ltac cav := lazymatch goal with |- cst _ _ tint tuchar _ => let w := fresh "w" in let E := fresh "Ew" in apply cst_uc; intros w E end.
Theorem act4_run : forall m t0 t m' vr g6, at_lid Ob bco oo m 4 t -> I m -> Y m -> Mem.load Mint16signed m Ob (oo + 116) = Some g6 ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_4) [] t0 m' vr ->
  I m' /\ R m m' /\ exists a', (a' = 4 /\ (exists p, Mem.load Mint32 m' Ob (oo + 324) = Some (Vint p) /\ 3 <= Int.signed p)
      \/ a' = 5 /\ Mem.load Mint16signed m' Ob (oo + 116) = Some g6 /\ exists p, Mem.load Mint32 m' Ob (oo + 324) = Some (Vint p) /\ Int.signed p <= 2)
    /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr g6 (Lc & La & Lt) HI HY L6 H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (Rr m) as R0. fstart BA.f_exclamation_box_act_4.
  repeat (first [ stp | csp | progress (unfold vK at 1; evs) | gl | ldk | ldp | cav | (split; [ reflexivity | ]) ]; rewrite ?add_repr; cbn [Z.add]; evs).
  match goal with E : Mem.load Mint32 m Ob (oo + 136 + 0 + 4 * 47) = Some ?q |- _ => rename q into pz; replace (oo + 136 + 0 + 4 * 47) with (oo + 324) in E by lia; rename E into E8 end.
  callee Fcn m1 EV1. apply Kcn in EV1; [ | assumption | exact HY | eexists; split; eassumption ]. clear E8 Ew. wk EV1. gw.
  callee Fms m2 EV2. apply Kms in EV2; [ | assumption ]. wk EV2. gw.
  callee Ftr m3 EV3. apply Ktr in EV3; [ | first [ assumption | discriminate ] | assumption ]. wk EV3. gw.
  callee Fsn m4 EV4. apply Ksn in EV4; [ | assumption ]. wk EV4. gwp.
  match goal with E : Mem.load Mint32 m4 Ob (oo + 136 + 0 + 4 * 47) = Some (Vint ?i) |- _ => replace (oo + 136 + 0 + 4 * 47) with (oo + 324) in E by lia; rename E into Ep; rename i into p end.
  rewrite negb_involutive. destruct (Int.lt (Int.repr 2) p) eqn:El; gw.
  - assert (Pp : 3 <= Int.signed p).
    { unfold Int.lt in El. destruct (zlt (Int.signed (Int.repr 2)) (Int.signed p)) as [Q | Q]; [ | discriminate El ]. change (Int.signed (Int.repr 2)) with 2 in Q. lia. }
    callee Fdel m5 EV5. apply del_st in EV5. pose proof EV5 as G5.
    assert (F5 : fr (RG Pdl) m4 m5) by (eapply fr_store; [ exact EV5 | cbn [size_chunk]; unfold Rg; intros; split; [ reflexivity | lia ] ]).
    match goal with R0 : R m m4, I0 : I m4, L0 : Mem.load Mint32 m4 Ob (oo + 332) = _ |- _ =>
      destruct (Rdl _ _ G5 I0) as (I5 & R5); pose proof (Rt _ _ _ R0 R5) as R6;
      assert (L5 : Mem.load Mint32 m5 Ob (oo + 332) = Some (Vint (Int.repr 4))) by (apply (fr_keep _ _ _ _ _ _ _ F5 L0); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia) end.
    assert (P5 : Mem.load Mint32 m5 Ob (oo + 324) = Some (Vint p)) by (apply (fr_keep _ _ _ _ _ _ _ F5 Ep); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia).
    unfold Post; evs. split; [ assumption | split; [ assumption | exists 4; split; [ left; split; [ reflexivity | exists p; exact (conj P5 Pp) ] | assumption ] ] ].
  - assert (Pp : Int.signed p <= 2).
    { unfold Int.lt in El. destruct (zlt (Int.signed (Int.repr 2)) (Int.signed p)) as [Q | Q]; [ discriminate El | ]. change (Int.signed (Int.repr 2)) with 2 in Q. lia. }
    callee Fhid m5 EV5. match type of EV5 with eval_funcall _ _ ?mz _ _ _ _ _ => assert (Lz : cur mz) by assumption; pose proof (hid_nv _ mz _ _ _ (conj (BhvStep.nvB_refl _ _) (Ple_refl _)) Lz EV5) as NN5 end.
    apply (BoxSpawn.hid_run ge Hcenv Ob bco oo Sco Hoo Nco) in EV5; [ | assumption ]. ow EV5 NN5.
    unfold Post; evs. split; [ assumption | split; [ assumption | exists 5; split; [ right; split; [ reflexivity | split; [ assumption | exists p; split; assumption ] ] | assumption ] ] ].
Qed.
End B.
