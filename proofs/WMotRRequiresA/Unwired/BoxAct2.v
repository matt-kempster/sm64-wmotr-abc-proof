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
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlace LidStep LidMove BoxUpd.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).

(* what each callee, and the whole action before the load, may write *)
Definition Ph (d : Z) : Prop := 140 <= d < 160 \/ 300 <= d < 312 \/ 380 <= d < 392 \/ 408 <= d < 412 \/ 504 <= d < 524.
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
(* a global whose address is not known *)
Ltac glu := lazymatch goal with |- forall b, Genv.find_symbol _ _ = Some b -> _ => intros ? _ end.
Lemma drf_any : forall m t b o bf (K : val -> Prop), (forall v, K v) -> drf m t b o bf K.
Proof. intros m t b o bf K H. unfold drf. destruct bf; [ destruct (access_mode t); auto | auto ]. Qed.
(* a read through a pointer that is not known *)
Ltac unk := match goal with |- dK ?v _ => is_var v; destruct v; cbn [dK]; try exact I | |- True => exact I | |- forall (_ : ptrofs) (_ : bitfield), _ => intros ? ?; apply drf_any; intros ? | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros end; evs.
(* | and << of known ints *)
Lemma shl_k : forall ge a b m v, Int.ltu b Int.iwordsize = true -> sem_binary_operation ge Oshl (Vint a) tint (Vint b) tint m = Some v -> v = Vint (Int.shl a b).
Proof. intros ge a b m v H E. unfold sem_binary_operation, sem_shl, sem_shift in E. cbn [classify_shift typeconv remove_attributes change_attributes tint] in E. rewrite H in E. injection E as <-. reflexivity. Qed.
Lemma or_k : forall ge a b m v, sem_binary_operation ge Oor (Vint a) tuint (Vint b) tint m = Some v -> v = Vint (Int.or a b).
Proof. intros ge a b m v E. unfold sem_binary_operation in E. cbn in E. injection E as <-. reflexivity. Qed.
Lemma cuu_k : forall a m v, sem_cast (Vint a) tuint (Tint I32 Unsigned noattr) m = Some v -> v = Vint a.
Proof. intros a m v E. cbn in E. injection E as <-. reflexivity. Qed.
Ltac orr := match goal with
  | |- forall v, sem_cast (Vint _) _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply cuu_k in E; subst v
  | |- forall v, sem_binary_operation _ Oor _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply or_k in E; subst v
  | |- forall v, sem_binary_operation _ Oshl _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply shl_k in E; [ subst v | reflexivity ] end.
Ltac g2 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* the same, keeping conditions *)
Ltac g3 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fop | (split; [ reflexivity | ]) | stk2 ]; rewrite ?add_repr; cbn [Z.add]; evs).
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
  unfold scales; apply cases3. all: eexists; (split; [ kept | exact f2 ]).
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
(* surface_load's composites lack ObjectHitbox: read its first field by hand *)
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Lemma fo_it : fo1 (prog_comp_env OH.prog) OH._ObjectHitbox OH._interactType 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wp_hit : forall x y bh i0 (Q : post) L m, fnd L y = Some (Vptr bh (Ptrofs.repr 0)) -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Q Out_normal (up x (Vint i0) L) m ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar y (tptr (Tstruct OH._ObjectHitbox noattr))) (Tstruct OH._ObjectHitbox noattr)) OH._interactType tuint)) Q L m.
Proof.
  intros x y bh i0 Q L m Fy Lb H le t le' m' out A X. inv X. exists (up x (Vint i0) L). split; [ | exact H ].
  assert (E : v = Vint i0); [ | subst v; apply agree_up; exact A ].
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
    match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
  match goal with C : _ ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ fo_it Hcoh C) in F; injection F as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le ! y = Some _ |- _ => rewrite (A _ _ Fy) in K; injection K as <- <- end.
  cbn [typeof] in *.
  repeat match goal with K : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv K; try discriminate end.
  match goal with K : deref_loc tuint _ _ _ _ _ |- _ => inv K; try discriminate end.
  match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end.
  match goal with K : Mem.loadv _ ?mm (Vptr ?b _) = Some v |- _ => change (Mem.load Mint32 mm b 0 = Some v) in K; congruence end.
Qed.
Ltac hit := match goal with |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply wp_hit; [ reflexivity | eassumption | evs ] end.
Ltac g2h := repeat (first [ hit | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* the type is the hitbox's own first word, or as it was *)
Theorem hit_run : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Int.and i0 (Int.repr 2052) = Int.zero -> LidPlace.nodoor m Ob oo ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  fr (RG Ph) m m' /\ bstill m' Ob oo /\ LidPlace.nodoor m' Ob oo.
Proof.
  intros m bh t m' vr i0 Lc (f & Lf & Ef) Nbh Li Ei (j0 & Lj & Ej) H. pose proof (fr_refl (RG Ph) m) as F. pose proof (or30 f Ef) as Ef'. fstart OH.f_obj_set_hitbox. g2h.
  1: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => set (mz' := mz) in *;
    assert (Lm : cur mz') by assumption; assert (Fz : fr (RG Ph) m mz') by assumption;
    assert (Lfz : Mem.load Mint32 mz' Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))))) by kept; assert (Lz : Mem.load Mint32 mz' Ob (oo + 304) = Some (Vint i0)) by kept end.
  1: pose proof (tan_run _ _ _ _ Lm EV1) as Fg; pose proof (cur_fr _ _ _ Nco _ _ _ Fg Lm) as Lcg.
  1: assert (Fm : fr (RG Ph) m m1) by (eapply fr_trans; [ exact Fz | refine (fr_impl _ _ _ _ _ Fg); intros b' i' _ (E & K'); split; [ exact E | unfold Ph, Ptg in *; lia ] ]).
  1: assert (Lfg : Mem.load Mint32 m1 Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))))
      by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lfz ]).
  1: assert (Lzg : Mem.load Mint32 m1 Ob (oo + 304) = Some (Vint i0)) by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lz ]).
  1: clear Fz F0 Fg EV1; evs.
  1: repeat match goal with K : Mem.load _ ?mz _ _ = _ |- _ => lazymatch mz with m1 => fail | _ => clear K end end.
  all: g2.
  all: unfold Post; evs; (split; [ assumption | split ]).
  all: first [ exists f; split; [ kept | exact Ef ] | exists (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))); split; [ kept | exact Ef' ]
    | exists i0; split; [ kept | exact Ei ] | exists j0; split; [ kept | exact Ej ] ].
Qed.

(* the cells the clause asks of the running box, as one record *)
Record bcs (m : mem) (a t H lo hi : Z) : Prop := {
  j_cur : cur m;
  j_a : Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a));
  j_t : Mem.load Mint32 m Ob (oo + 340) = Some (Vint (Int.repr t));
  j_fl : bstill m Ob oo;
  j_y : cl m Ob (oo + 164) lo hi;
  j_h : cl m Ob (oo + 360) H H;
  j_it : LidPlace.nodoor m Ob oo }.
Lemma cl_fr : forall P m m' a lo hi, fr (RG P) m m' -> (forall d, a <= d < a + 4 -> ~ P d) -> cl m Ob (oo + a) lo hi -> cl m' Ob (oo + a) lo hi.
Proof. intros P m m' a lo hi F N C. apply (cel_fr Ob oo P m m' _ _ _ F); [ | exact C ]. intros i Hi. apply N. lia. Qed.
Lemma bcs_fr : forall P m m' a t H lo hi, fr (RG P) m m' -> (forall d, P d -> d < 140 \/ 144 <= d < 164 \/ 220 <= d < 304 \/ 308 <= d < 332) -> bcs m a t H lo hi -> bcs m' a t H lo hi.
Proof.
  intros P m m' a t H lo hi F N [J1 J2 J3 (f & J4 & J4') J5 J6 (i & J7 & J7')].
  assert (N' : forall d, 140 <= d < 144 \/ 164 <= d < 220 \/ 304 <= d < 308 \/ 332 <= d -> ~ P d) by (intros d Hd Q; apply N in Q; lia).
  constructor.
  - exact (cur_fr _ _ _ Nco _ _ _ F J1).
  - apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J2 ].
  - apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J3 ].
  - exists f. split; [ | exact J4' ]. apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J4 ].
  - apply (cl_fr P m m' _ _ _ F); [ intros; apply N'; lia | exact J5 ].
  - apply (cl_fr P m m' _ _ _ F); [ intros; apply N'; lia | exact J6 ].
  - exists i. split; [ | exact J7' ]. apply (ld_fr Ob oo P _ m m' _ _ F); [ cbn [size_chunk]; intros; apply N'; lia | exact J7 ].
Qed.
Lemma fr_p2 : forall (P : Z -> Prop) m m1 m2, (forall d, P d -> P2 d) -> fr (RG P2) m m1 -> fr (RG P) m1 m2 -> fr (RG P2) m m2.
Proof. intros P m m1 m2 S F1 F2. eapply fr_trans; [ exact F1 | refine (fr_impl _ _ _ _ _ F2) ]. intros b i _ (E & K). exact (conj E (S _ K)). Qed.

Hypothesis Fhit : is_fn ge OH._obj_set_hitbox OH.f_obj_set_hitbox.
Hypothesis Fatk : is_fn ge OH._cur_obj_was_attacked_or_ground_pounded OH.f_cur_obj_was_attacked_or_ground_pounded.
(* one run of the loader *)
Definition ldrun (mm m' : mem) : Prop := exists b fd t vr, Genv.find_symbol ge BA._load_object_collision_model = Some b /\
  Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 ge mm fd [] t m' vr.
(* action 2 after its timer test: the hit, then the load *)
Definition tl2 : statement := match BA.f_exclamation_box_act_2.(fn_body) with Ssequence _ (Ssequence _ s) => s | _ => Sskip end.
Definition Res (m m' : mem) (t H lo hi : Z) : Prop := exists mm a', ldrun mm m' /\ fr (RG P2) m mm /\ bcs mm a' t H lo hi
  /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Lemma tl2_run : forall m mk t H lo hi L, bcs mk 2 t H lo hi -> fr (RG P2) m mk ->
  wp ge empty_env tl2 (retQ tvoid (fun _ m' => Res m m' t H lo hi)) L mk.
Proof.
  intros m mk t H lo hi L J F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ J) as Lc. unfold tl2, BA.f_exclamation_box_act_2; cbn [fn_body].
  forget. set (Post := retQ tvoid _). g3. callee Fatk m1 EV1. pose proof (atk_run _ _ _ _ Lc EV1) as F1.
  pose proof (bcs_fr Pin _ _ _ _ _ _ _ F1 ltac:(unfold Pin; intros; lia) J) as J1.
  pose proof (fr_p2 Pin _ _ _ ltac:(unfold P2, Ph, Pin; intros; lia) F F1) as F'. clear EV1 J F F1 Lc. evs. stp. apply cond_any.
  - g3. pose proof (j_cur _ _ _ _ _ _ J1) as Lc. callee Fitn m2 EV2. pose proof (itn_run _ _ _ _ Lc EV2) as F2.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F2 ltac:(unfold Ptg; intros; lia) J1) as J2.
    pose proof (fr_p2 Ptg _ _ _ ltac:(unfold P2, Ph, Ptg; intros; lia) F' F2) as F. clear EV2 J1 F' F2 Lc. evs.
    destruct J2 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    intros vl ml (bl & fdl & tl & Q1 & Q2 & EVl). unfold Post; evs. eexists; exists 3. split; [ exists bl, fdl, tl, vl; exact (conj Q1 (conj Q2 EVl)) | split; [ eassumption | split ] ].
    + constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists y; split; [ kept | exact By ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ].
    + right. split; [ reflexivity | split; eexists; (split; [ kept | first [ exact f30 | exact fm8 ] ]) ].
  - g3. intros vl ml (bl & fdl & tl & Q1 & Q2 & EVl). unfold Post; evs. exists m1, 2. split; [ exists bl, fdl, tl, vl; exact (conj Q1 (conj Q2 EVl)) | auto ].
Qed.
(* the hitbox table's first word has no door bit *)
Definition hbx (m : mem) : Prop := exists bh i, Genv.find_symbol ge BA._sExclamationBoxHitbox = Some bh /\ bh <> Ob
  /\ Mem.load Mint32 m bh 0 = Some (Vint i) /\ Int.and i (Int.repr 2052) = Int.zero.
Theorem act2_pre : forall m t0 m' vr t H lo hi, 0 <= t <= Int.max_signed -> bcs m 2 t H lo hi -> hbx m ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_2) [] t0 m' vr ->
  exists mm a', ldrun mm m' /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi)
    /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Proof.
  intros m t0 m' vr t H lo hi Ht J (bh & i0 & Sbh & Nbh & Li & Ei) Ev. pose proof (fr_refl (RG P2) m) as F.
  assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ J) as Lc. fstart BA.f_exclamation_box_act_2.
  match goal with |- wp _ _ (Ssequence ?a (Ssequence ?b ?c)) _ _ _ => change c with tl2 end.
  g2. callee Fhit m1 EV1. destruct (hit_run _ _ _ _ _ i0 Lc (j_fl _ _ _ _ _ _ J) Nbh Li Ei (j_it _ _ _ _ _ _ J) EV1) as (F1 & S1 & I1).
  assert (J1 : bcs m1 2 t H lo hi).
  { destruct J as [J1 J2 J3 J4 J5 J6 J7]. constructor; [ exact (cur_fr _ _ _ Nco _ _ _ F1 J1) | | | exact S1 | | | exact I1 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J2 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J3 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J5 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J6 ]. }
  pose proof (fr_p2 Ph _ _ _ ltac:(unfold P2; tauto) F F1) as F'. clear EV1 S1 I1 J F F1 Lc. pose proof J1 as [Lc La Lt _ _ _ _]. evs.
  g3. assert (Eq0 : Int.eq (Int.repr t) (Int.repr 0) = (t =? 0)).
  { destruct (Z.eqb_spec t 0) as [-> | N]; [ reflexivity | ]. apply Int.eq_false. intros E. apply N.
    rewrite <- (Int.signed_repr t), E by (pose proof Int.min_signed_neg; lia). reflexivity. }
  rewrite ?Eq0. clear Eq0.
  destruct (t =? 0) eqn:E0; cbn [negb]; evs; g3.
  - callee Funh m2 EV2. pose proof (unh_run _ _ _ _ Lc EV2) as F2.
    pose proof (bcs_fr Pvs _ _ _ _ _ _ _ F2 ltac:(unfold Pvs; intros; lia) J1) as J2.
    pose proof (fr_p2 Pvs _ _ _ ltac:(unfold P2; intros; tauto) F' F2) as F. clear EV2 J1 F' F2 Lc La Lt. evs. pose proof (j_cur _ _ _ _ _ _ J2) as Lc. g3.
    callee Ftan m3 EV3. pose proof (tan_run _ _ _ _ Lc EV3) as F3.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F3 ltac:(unfold Ptg; intros; lia) J2) as J3.
    pose proof (fr_p2 Ptg _ _ _ ltac:(unfold P2, Ph, Ptg; intros; lia) F F3) as F'. clear EV3 J2 F F3 Lc. evs.
    destruct J3 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    all: match goal with |- wp _ _ _ _ _ ?mk => assert (JK : bcs mk 2 t H H H);
      [ constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists h; split; [ kept | exact Bh ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ]
      | refine (tl2_run m mk t H H H _ JK _); assumption ] end.
  - refine (tl2_run m m1 t H lo hi _ J1 F').
Qed.
End B.
