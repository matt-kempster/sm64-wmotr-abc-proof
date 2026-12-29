(* RedVals.v -- bhvRedCoin@7: obj_set_hitbox stores no pointer *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require BhvStep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import RedRun.
Import ListNotations.
Local Open Scope Z_scope.
Notation NV := (BhvStep.nvB (fun _ => False)).

(* obj_set_hitbox's 32-bit integer stores are the ones that could hold a pointer *)
Ltac nst := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with N : NV ?m0 mc, L : Ple (Mem.nextblock ?m0) (Mem.nextblock mc) |- _ =>
    let N' := fresh "N" in let L' := fresh "L" in
    assert (N' : NV m0 m1') by (refine (BhvStep.nvB_trans _ _ _ _ N _ L); eapply BhvStep.nvB_store_c; [ exact S | exact I ]);
    assert (L' : Ple (Mem.nextblock m0) (Mem.nextblock m1')) by (rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact L); clear N L end end; clear S; evs.

Section HITV.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.

Lemma ofs_small : forall d, 0 <= d <= 14 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 0) (Ptrofs.repr d)) = d.
Proof.
  intros d H. assert (M : Ptrofs.max_unsigned = 4294967295) by reflexivity.
  rewrite Ptrofs.add_unsigned. rewrite (Ptrofs.unsigned_repr 0) by lia. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia.
Qed.
Definition cof (f : ident) (ty : type) (ch : memory_chunk) (d : Z) : Prop :=
  fo1 (prog_comp_env OH.prog) OH._ObjectHitbox f d = true /\ access_mode ty = By_value ch /\ 0 <= d <= 14.
Lemma wp_fld : forall f ty ch d x y bh d0 (Q : post) L m, cof f ty ch d -> fnd L y = Some (Vptr bh (Ptrofs.repr 0)) -> Mem.load ch m bh d = Some (Vint d0) ->
  Q Out_normal (up x (Vint d0) L) m ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar y (tptr (Tstruct OH._ObjectHitbox noattr))) (Tstruct OH._ObjectHitbox noattr)) f ty)) Q L m.
Proof.
  intros f ty ch d x y bh d0 Q L m (Fo & Am & Rd) Fy Lb H le t le' m' out A X. inv X. exists (up x (Vint d0) L). split; [ | exact H ].
  assert (E : v = Vint d0); [ | subst v; apply agree_up; exact A ].
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
    match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
  match goal with C : _ ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ Fo Hcoh C) in F; clear Fo; injection F as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le ! y = Some _ |- _ => rewrite (A _ _ Fy) in K; injection K as <- <- end.
  cbn [typeof] in *.
  repeat match goal with K : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv K; try discriminate end.
  match goal with K : deref_loc ty _ _ _ _ _ |- _ => inv K end;
    match goal with K : access_mode ty = _ |- _ => rewrite Am in K; try discriminate K; injection K as <- | _ => idtac end.
  match goal with K : Mem.loadv _ ?mm (Vptr ?b ?o) = Some v |- _ => cbn [Mem.loadv] in K;
    replace (Ptrofs.unsigned o) with d in K; [ rewrite Lb in K; injection K as <-; reflexivity | clear K ] end.
  symmetry. exact (ofs_small d Rd).
Qed.
Lemma c_it : cof OH._interactType tuint Mint32 0. Proof. split; [ vm_compute; reflexivity | split; [ reflexivity | lia ] ]. Qed.
Lemma c_dm : cof OH._damageOrCoinValue tschar Mint8signed 5. Proof. split; [ vm_compute; reflexivity | split; [ reflexivity | lia ] ]. Qed.
Lemma c_he : cof OH._health tschar Mint8signed 6. Proof. split; [ vm_compute; reflexivity | split; [ reflexivity | lia ] ]. Qed.
Lemma c_lo : cof OH._numLootCoins tschar Mint8signed 7. Proof. split; [ vm_compute; reflexivity | split; [ reflexivity | lia ] ]. Qed.
Ltac fld := lazymatch goal with
  | |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply (wp_fld _ _ _ _ _ _ _ _ _ _ _ c_it)
  | |- wp _ _ (Sset _ (Efield _ OH._damageOrCoinValue _)) _ _ _ => eapply (wp_fld _ _ _ _ _ _ _ _ _ _ _ c_dm)
  | |- wp _ _ (Sset _ (Efield _ OH._health _)) _ _ _ => eapply (wp_fld _ _ _ _ _ _ _ _ _ _ _ c_he)
  | |- wp _ _ (Sset _ (Efield _ OH._numLootCoins _)) _ _ _ => eapply (wp_fld _ _ _ _ _ _ _ _ _ _ _ c_lo) end;
  [ reflexivity | eassumption | evs ].
Lemma tan_nv : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_tangible) [] t m' vr ->
  NV m m' /\ Ple (Mem.nextblock m) (Mem.nextblock m').
Proof.
  intros m t m' vr Lc H. pose proof (BhvStep.nvB_refl (fun _ => False) m) as N. pose proof (Ple_refl (Mem.nextblock m)) as L.
  fstart OH.f_cur_obj_become_tangible.
  repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | (split; [ reflexivity | ]) | nst | glu ]; rewrite ?add_repr; cbn [Z.add]; evs).
  all: unfold Post; evs; split; assumption.
Qed.
Ltac g2n := repeat (first [ fld | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | nst | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem hit_nv : forall m bh t m' vr i0 d0 h0 l0 f, cur m -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Mem.load Mint8signed m bh 5 = Some (Vint d0) -> Mem.load Mint8signed m bh 6 = Some (Vint h0) -> Mem.load Mint8signed m bh 7 = Some (Vint l0) ->
  Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  NV m m' /\ Ple (Mem.nextblock m) (Mem.nextblock m').
Proof.
  intros m bh t m' vr i0 d0 h0 l0 f Lc Nbh Li Ld Lh Ll Lf H. pose proof (BhvStep.nvB_refl (fun _ => False) m) as N. pose proof (Ple_refl (Mem.nextblock m)) as L.
  fstart OH.f_obj_set_hitbox. g2n.
  1: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => assert (Lm : cur mz) by assumption; destruct (tan_nv mz _ _ _ Lm EV1) as (N1 & L1);
     match goal with N : NV ?ma mz, L : Ple (Mem.nextblock ?ma) (Mem.nextblock mz) |- _ =>
       pose proof (BhvStep.nvB_trans _ _ _ _ N N1 L) as N2; pose proof (Ple_trans _ _ _ L L1) as L2; clear N L N1 L1 end end.
  1: repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
  all: evs; g2n.
  all: unfold Post; evs; split; assumption.
Qed.
End HITV.
