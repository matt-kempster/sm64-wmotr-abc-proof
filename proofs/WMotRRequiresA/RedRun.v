(* RedRun.v -- the runs of bhvRedCoin@7 *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).

(* the bytes obj_set_hitbox writes: off oInteractStatus (308), which HitHole.SPW keeps *)
Definition Pr (d : Z) : Prop := 140 <= d < 160 \/ 304 <= d < 308 \/ 380 <= d < 392 \/ 400 <= d < 412 \/ 504 <= d < 524.
Ltac stk2 := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg, Pr, Ptg, Ptg; intros; split; [ reflexivity | num ] ] ]); clear F end end; clear S; evs.
Section HIT.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.

Lemma fo_dn : fo1 (prog_comp_env OH.prog) OH._ObjectHitbox OH._downOffset 4 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wp_dwn : forall x y bh d0 (Q : post) L m, fnd L y = Some (Vptr bh (Ptrofs.repr 0)) -> Mem.load Mint8unsigned m bh 4 = Some (Vint d0) ->
  Q Out_normal (up x (Vint d0) L) m ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar y (tptr (Tstruct OH._ObjectHitbox noattr))) (Tstruct OH._ObjectHitbox noattr)) OH._downOffset tuchar)) Q L m.
Proof.
  intros x y bh d0 Q L m Fy Lb H le t le' m' out A X. inv X. exists (up x (Vint d0) L). split; [ | exact H ].
  assert (E : v = Vint d0); [ | subst v; apply agree_up; exact A ].
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
    match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
  match goal with C : _ ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ fo_dn Hcoh C) in F; injection F as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le ! y = Some _ |- _ => rewrite (A _ _ Fy) in K; injection K as <- <- end.
  cbn [typeof] in *.
  repeat match goal with K : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv K; try discriminate end.
  match goal with K : deref_loc tuchar _ _ _ _ _ |- _ => inv K; try discriminate end.
  match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end.
  match goal with K : Mem.loadv _ ?mm (Vptr ?b _) = Some v |- _ => change (Mem.load Mint8unsigned mm b 4 = Some v) in K; congruence end.
Qed.
Ltac hit := match goal with |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply (wp_hit ge Hcoh); [ reflexivity | eassumption | evs ]
  | |- wp _ _ (Sset _ (Efield _ OH._downOffset _)) _ _ _ => eapply wp_dwn; [ reflexivity | first [ eassumption | kept ] | evs ] end.
Notation F1 := (Float32.of_bits (Int.repr 1065353216)).
Lemma cz_k : forall m v, sem_binary_operation ge Omul (Vsingle F1) tfloat (Vint Int.zero) tuchar m = Some v -> v = Vsingle Float32.zero.
Proof. intros m v E. cbn in E. injection E as <-. f_equal. Qed.
Ltac cz := match goal with |- forall v, sem_binary_operation _ Omul (Vsingle _) _ (Vint Int.zero) _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply cz_k in E; subst v; evs end.
Ltac g2h := repeat (first [ hit | cz | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem hit_red : forall m bh t m' vr i0 f t0, cur m -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) -> Mem.load Mint8unsigned m bh 4 = Some (Vint Int.zero) ->
  Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) -> Mem.load Mint32 m Ob (oo + 304) = Some (Vint t0) ->
  Mem.load Mfloat32 m Ob (oo + 48) = Some (Vsingle F1) ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  fr (RG Pr) m m' /\ (Mem.load Mint32 m' Ob (oo + 304) = Some (Vint t0) \/ Mem.load Mint32 m' Ob (oo + 304) = Some (Vint i0))
  /\ Mem.load Mfloat32 m' Ob (oo + 520) = Some (Vsingle Float32.zero)
  /\ (Mem.load Mint32 m' Ob (oo + 140) = Some (Vint f) \/ Mem.load Mint32 m' Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))))).
Proof.
  intros m bh t m' vr i0 f t0 Lc Nbh Li Ld Lf Lt Ls H. pose proof (fr_refl (RG Pr) m) as F. fstart OH.f_obj_set_hitbox. g2h.
  1: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => set (mz' := mz) in *;
    assert (Lm : cur mz') by assumption; assert (Fz : fr (RG Pr) m mz') by assumption;
    assert (Ldz : Mem.load Mint8unsigned mz' bh 4 = Some (Vint Int.zero)) by assumption;
    assert (Lsz : Mem.load Mfloat32 mz' Ob (oo + 48) = Some (Vsingle F1)) by kept;
    assert (Lfz : Mem.load Mint32 mz' Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))))) by kept; assert (Lz : Mem.load Mint32 mz' Ob (oo + 304) = Some (Vint i0)) by kept end.
  1: pose proof (tan_run ge Hcenv Ob bco oo Sco Hoo Nco _ _ _ _ Lm EV1) as Fg; pose proof (cur_fr _ _ _ Nco _ _ _ Fg Lm) as Lcg.
  1: assert (Ldg : Mem.load Mint8unsigned m1 bh 4 = Some (Vint Int.zero)) by (apply (fr_keep _ _ _ _ _ _ _ Fg Ldz); intros i _ (E & _); exact (Nbh E)).
  1: assert (Fm : fr (RG Pr) m m1) by (eapply fr_trans; [ exact Fz | refine (fr_impl _ _ _ _ _ Fg); intros b' i' _ (E & K'); split; [ exact E | unfold Pr, Ptg in *; lia ] ]).
  1: assert (Lfg : Mem.load Mint32 m1 Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))))
      by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lfz ]).
  1: assert (Lsg : Mem.load Mfloat32 m1 Ob (oo + 48) = Some (Vsingle F1)) by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lsz ]).
  1: assert (Lzg : Mem.load Mint32 m1 Ob (oo + 304) = Some (Vint i0)) by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lz ]).
  1: clear Fz Fg EV1; evs.
  1: repeat match goal with K : Mem.load _ ?mz _ _ = _ |- _ => lazymatch mz with m1 => fail | _ => clear K end end.
  all: g2h.
  all: unfold Post; evs; (split; [ assumption | split; [ | split ] ]).
  all: first [ left; kept | right; kept | kept ].
Qed.
End HIT.
