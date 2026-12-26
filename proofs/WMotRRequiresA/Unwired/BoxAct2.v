(* ======================================================================= *)
(* BoxAct2.v -- the exclamation box's action 2 up to its mesh load: what     *)
(* LidPlace.boxs says holds again at the load, and the frame.                *)
(*   hit_run    obj_set_hitbox: oFlags gains bit 30, the hitbox cells        *)
(*   atk_run    cur_obj_was_attacked_or_ground_pounded: oInteractStatus      *)
(*   act2_pre   exclamation_box_act_2 is one run of the loader from a state  *)
(*              mm: y is oHomeY at timer 0, else as it was; action 2, or 3   *)
(*              with oVelY = 30 and oGravity = -8                            *)
(*   scl_run    cur_obj_scale(2.0)                                           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlace LidStep LidMove BoxUpd.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).

(* what each callee, and the whole action before the load, may write *)
Definition Ph (d : Z) : Prop := 140 <= d < 160 \/ 300 <= d < 312 \/ 380 <= d < 404 \/ 504 <= d < 528.
Definition Ptg (d : Z) : Prop := 156 <= d < 160.
Definition Pvs (d : Z) : Prop := 2 <= d < 4.
Definition Pin (d : Z) : Prop := 308 <= d < 312.
Definition Psc (d : Z) : Prop := 44 <= d < 56.
Definition P2 (d : Z) : Prop := Ph d \/ Pvs d \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 220 <= d < 236 \/ 252 <= d < 256 \/ 332 <= d < 336.
Ltac stk2 := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg, P2, Ph, Ptg, Pvs, Pin, Psc; intros; split; [ reflexivity | num ] ] ]); clear F end end; clear S; evs.
Ltac g2 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma f30 : fin 0 30 (Float32.of_bits (Int.repr 1106247680)).
Proof. apply finb_ok. vm_compute. reflexivity. Qed.
Lemma fm8 : fin (-8) 0 (Float32.neg (Float32.of_bits (Int.repr 1090519040))).
Proof. apply finb_ok. vm_compute. reflexivity. Qed.
Lemma f2 : fb 2 (Float32.of_bits (Int.repr 1073741824)).
Proof. apply fb_fin. apply finb_ok. vm_compute. reflexivity. Qed.
Lemma or30 : forall f, Int.and f (Int.repr 2582) = Int.zero -> Int.and (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))) (Int.repr 2582) = Int.zero.
Proof.
  intros f H. rewrite Int.and_or_distrib_l. rewrite H.
  change (Int.and (Int.shl (Int.repr 1) (Int.repr 30)) (Int.repr 2582)) with Int.zero. apply Int.or_zero.
Qed.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).

Theorem tan_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros m t m' vr Lc H. pose proof (fr_refl (RG Ptg) m) as F. fstart OH.f_cur_obj_become_tangible. g2. all: unfold Post; evs; assumption. Qed.
Theorem itn_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_intangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros m t m' vr Lc H. pose proof (fr_refl (RG Ptg) m) as F. fstart OH.f_cur_obj_become_intangible. g2. all: unfold Post; evs; assumption. Qed.
Theorem unh_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_unhide) [] t m' vr -> fr (RG Pvs) m m'.
Proof. intros m t m' vr Lc H. pose proof (fr_refl (RG Pvs) m) as F. fstart OH.f_cur_obj_unhide. g2. all: unfold Post; evs; assumption. Qed.
Theorem gpp_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_is_mario_ground_pounding_platform) [] t m' vr -> m' = m.
Proof. intros m t m' vr H. fstart OH.f_cur_obj_is_mario_ground_pounding_platform. g2. all: unfold Post; evs; reflexivity. Qed.
Theorem scl_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_scale) [Vsingle (Float32.of_bits (Int.repr 1073741824))] t m' vr ->
  fr (RG Psc) m m' /\ scales Ob oo m' 2.
Proof.
  intros m t m' vr Lc H. pose proof (fr_refl (RG Psc) m) as F. fstart OH.f_cur_obj_scale. g2. unfold Post; evs. split; [ assumption | ].
  apply cases3; eexists; (split; [ kept | exact f2 ]).
Qed.

Hypothesis Fgpp : is_fn ge OH._cur_obj_is_mario_ground_pounding_platform OH.f_cur_obj_is_mario_ground_pounding_platform.
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fitn : is_fn ge OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Funh : is_fn ge OH._cur_obj_unhide OH.f_cur_obj_unhide.
Theorem atk_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_was_attacked_or_ground_pounded) [] t m' vr -> fr (RG Pin) m m'.
Proof.
  intros m t m' vr Lc H. pose proof (fr_refl (RG Pin) m) as F. fstart OH.f_cur_obj_was_attacked_or_ground_pounded. g2.
  all: callee Fgpp m1 EV1; apply gpp_run in EV1; subst m1; evs; g2.
  all: unfold Post; evs; assumption.
Qed.
Theorem hit_run : forall m bh oh t m' vr, cur m -> bstill m Ob oo ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh oh] t m' vr ->
  fr (RG Ph) m m' /\ bstill m' Ob oo.
Proof.
  intros m bh oh t m' vr Lc (f & Lf & Ef) H. pose proof (fr_refl (RG Ph) m) as F. pose proof (or30 f Ef) as Ef'. fstart OH.f_obj_set_hitbox. g2.
  all: unfold Post; evs; (split; [ assumption | ]).
  all: first [ exists f; split; [ kept | exact Ef ] | eexists; split; [ kept | exact Ef' ] ].
Qed.

(* the cells the clause asks of the running box, as one record *)
Record bcs (m : mem) (a t H lo hi : Z) : Prop := {
  j_cur : cur m;
  j_a : Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a));
  j_t : Mem.load Mint32 m Ob (oo + 340) = Some (Vint (Int.repr t));
  j_fl : bstill m Ob oo;
  j_y : cl m Ob (oo + 164) lo hi;
  j_h : cl m Ob (oo + 360) H H }.
Lemma cl_fr : forall P m m' a lo hi, fr (RG P) m m' -> (forall d, a <= d < a + 4 -> ~ P d) -> cl m Ob (oo + a) lo hi -> cl m' Ob (oo + a) lo hi.
Proof. intros P m m' a lo hi F N C. apply (cel_fr Ob oo P m m' _ _ _ F); [ | exact C ]. intros i Hi. apply N. lia. Qed.
Lemma bcs_fr : forall P m m' a t H lo hi, fr (RG P) m m' -> (forall d, P d -> d < 140 \/ 144 <= d < 164 \/ 220 <= d < 332) -> bcs m a t H lo hi -> bcs m' a t H lo hi.
Proof.
  intros P m m' a t H lo hi F N [J1 J2 J3 (f & J4 & J4') J5 J6].
  assert (N' : forall d, 140 <= d < 144 \/ 164 <= d < 220 \/ 332 <= d -> ~ P d) by (intros d Hd Q; apply N in Q; lia).
  constructor.
  - exact (cur_fr _ _ _ Nco _ _ _ F J1).
  - apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J2 ].
  - apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J3 ].
  - exists f. split; [ | exact J4' ]. apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J4 ].
  - apply (cl_fr P m m' _ _ _ F); [ intros; apply N'; lia | exact J5 ].
  - apply (cl_fr P m m' _ _ _ F); [ intros; apply N'; lia | exact J6 ].
Qed.
Lemma fr_p2 : forall (P : Z -> Prop) m m1 m2, (forall d, P d -> P2 d) -> fr (RG P2) m m1 -> fr (RG P) m1 m2 -> fr (RG P2) m m2.
Proof. intros P m m1 m2 S F1 F2. eapply fr_trans; [ exact F1 | refine (fr_impl _ _ _ _ _ F2) ]. intros b i _ (E & K). exact (conj E (S _ K)). Qed.

Hypothesis Fhit : is_fn ge OH._obj_set_hitbox OH.f_obj_set_hitbox.
Hypothesis Fatk : is_fn ge OH._cur_obj_was_attacked_or_ground_pounded OH.f_cur_obj_was_attacked_or_ground_pounded.
(* one run of the loader *)
Definition ldrun (mm m' : mem) : Prop := exists b fd t vr, Genv.find_symbol ge BA._load_object_collision_model = Some b /\
  Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 ge mm fd [] t m' vr.
Theorem act2_pre : forall m t0 m' vr t H lo hi, 0 <= t <= Int.max_signed -> bcs m 2 t H lo hi ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_2) [] t0 m' vr ->
  exists mm a', ldrun mm m' /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi)
    /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Proof.
  intros m t0 m' vr t H lo hi Ht J Ev. pose proof (fr_refl (RG P2) m) as F.
  assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ J) as Lc. fstart BA.f_exclamation_box_act_2.
  Show.
Abort.
End B.
