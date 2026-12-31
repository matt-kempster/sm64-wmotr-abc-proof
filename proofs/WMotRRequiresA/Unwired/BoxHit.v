(* BoxHit.v -- BoxAct2.act2_pre once more, with what the type (304) and oFlags (140) hold where the mesh load starts: kept, or  *)
(* the hitbox table's own word and oFlags with bit 30.  After the hit nothing before the load writes either (Pn).                *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Definition Pn (d : Z) : Prop := Pvs d \/ Ptg d \/ Pin d \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 220 <= d < 236 \/ 252 <= d < 256 \/ 332 <= d < 336.
Ltac stk2 := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg, Pn, P2, Ph, Ptg, Pvs, Pin, Psc; intros; split; [ reflexivity | num ] ] ]); clear F end end; clear S; evs.
Ltac glu := lazymatch goal with |- forall b, Genv.find_symbol _ _ = Some b -> _ => intros ? _ end.
Ltac unk := match goal with |- dK ?v _ => is_var v; destruct v; cbn [dK]; try exact I | |- True => exact I | |- forall (_ : ptrofs) (_ : bitfield), _ => intros ? ?; apply drf_any; intros ? | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros end; evs.
Ltac orr := match goal with
  | |- forall v, sem_cast (Vint _) _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply cuu_k in E; subst v
  | |- forall v, sem_binary_operation _ Oor _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply or_k in E; subst v
  | |- forall v, sem_binary_operation _ Oshl _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply shl_k in E; [ subst v | reflexivity ] end.
Ltac g2 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* the same, keeping conditions *)
Ltac g3 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fop | (split; [ reflexivity | ]) | stk2 ]; rewrite ?add_repr; cbn [Z.add]; evs).
Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).

(* the two cells at m', against m *)
Definition tkb (i0 : int) (m m' : mem) : Prop :=
  (Mem.load Mint32 m' Ob (oo + 304) = Mem.load Mint32 m Ob (oo + 304) \/ Mem.load Mint32 m' Ob (oo + 304) = Some (Vint i0))
  /\ exists f, Mem.load Mint32 m' Ob (oo + 140) = Some (Vint f) /\ Int.and f (Int.repr 2582) = Int.zero.
Theorem tan_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros; eapply BoxAct2.tan_run; eassumption. Qed.
Theorem itn_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_intangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros; eapply BoxAct2.itn_run; eassumption. Qed.
Theorem unh_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_unhide) [] t m' vr -> fr (RG Pvs) m m'.
Proof. intros; eapply BoxAct2.unh_run; eassumption. Qed.
Hypothesis Fgpp : is_fn ge OH._cur_obj_is_mario_ground_pounding_platform OH.f_cur_obj_is_mario_ground_pounding_platform.
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fitn : is_fn ge OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Funh : is_fn ge OH._cur_obj_unhide OH.f_cur_obj_unhide.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Ltac hit := match goal with |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply (wp_hit ge Hcoh); [ reflexivity | eassumption | evs ] end.
Ltac g2h := repeat (first [ hit | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem atk_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_was_attacked_or_ground_pounded) [] t m' vr -> fr (RG Pin) m m'.
Proof. intros; eapply BoxAct2.atk_run; eassumption. Qed.
Notation bcs := (BoxAct2.bcs Ob bco oo).
Notation cl := LidPlace.cl.
Lemma cl_fr : forall P m m' a lo hi, fr (RG P) m m' -> (forall d, a <= d < a + 4 -> ~ P d) -> cl m Ob (oo + a) lo hi -> cl m' Ob (oo + a) lo hi.
Proof. intros; eapply BoxAct2.cl_fr; eassumption. Qed.
Lemma bcs_fr : forall P m m' a t H lo hi, fr (RG P) m m' -> (forall d, P d -> d < 140 \/ 144 <= d < 164 \/ 220 <= d < 304 \/ 308 <= d < 332) -> bcs m a t H lo hi -> bcs m' a t H lo hi.
Proof. intros; eapply BoxAct2.bcs_fr; eassumption. Qed.
Theorem hit_run : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) -> Int.and i0 (Int.repr 2052) = Int.zero -> LidPlace.nodoor m Ob oo -> eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr -> fr (RG Ph) m m' /\ bstill m' Ob oo /\ LidPlace.nodoor m' Ob oo.
Proof. intros; eapply BoxAct2.hit_run; eassumption. Qed.
Theorem hit_ty : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Int.and i0 (Int.repr 2052) = Int.zero -> LidPlace.nodoor m Ob oo ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  tkb i0 m m'.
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
  all: unfold Post; evs; (split; [ | first [ exists f; split; [ kept | exact Ef ] | exists (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))); split; [ kept | exact Ef' ] ] ]).
  all: first [ right; kept | left; rewrite Lj; kept ].
Qed.
Lemma fr_pn : forall (P : Z -> Prop) m m1 m2, (forall d, P d -> Pn d) -> fr (RG Pn) m m1 -> fr (RG P) m1 m2 -> fr (RG Pn) m m2.
Proof. intros P m m1 m2 S F1 F2. eapply fr_trans; [ exact F1 | refine (fr_impl _ _ _ _ _ F2) ]. intros b i _ (E & K). exact (conj E (S _ K)). Qed.
Hypothesis Fhit : is_fn ge OH._obj_set_hitbox OH.f_obj_set_hitbox.
Hypothesis Fatk : is_fn ge OH._cur_obj_was_attacked_or_ground_pounded OH.f_cur_obj_was_attacked_or_ground_pounded.
Notation ldrun := (ldrun ge).
Notation tl2 := BoxAct2.tl2.
Notation hbx := (hbx ge Ob).
Definition Rn (m m' : mem) (t H lo hi : Z) : Prop := exists mm a', ldrun mm m' /\ fr (RG Pn) m mm /\ bcs mm a' t H lo hi
  /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Lemma tl2_ty : forall m mk t H lo hi L, bcs mk 2 t H lo hi -> fr (RG Pn) m mk ->
  wp ge empty_env tl2 (retQ tvoid (fun _ m' => Rn m m' t H lo hi)) L mk.
Proof.
  intros m mk t H lo hi L J F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ _ _ _ J) as Lc. unfold BoxAct2.tl2, BA.f_exclamation_box_act_2; cbn [fn_body].
  forget. set (Post := retQ tvoid _). g3. callee Fatk m1 EV1. pose proof (atk_run _ _ _ _ Lc EV1) as F1.
  pose proof (bcs_fr Pin _ _ _ _ _ _ _ F1 ltac:(unfold Pin; intros; lia) J) as J1.
  pose proof (fr_pn Pin _ _ _ ltac:(unfold Pn, Pin; intros; lia) F F1) as F'. clear EV1 J F F1 Lc. evs. stp. apply cond_any.
  - g3. pose proof (j_cur _ _ _ _ _ _ _ _ _ J1) as Lc. callee Fitn m2 EV2. pose proof (itn_run _ _ _ _ Lc EV2) as F2.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F2 ltac:(unfold Ptg; intros; lia) J1) as J2.
    pose proof (fr_pn Ptg _ _ _ ltac:(unfold Pn, Ptg; intros; lia) F' F2) as F. clear EV2 J1 F' F2 Lc. evs.
    destruct J2 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    intros vl ml (bl & fdl & tl & Q1 & Q2 & EVl). unfold Post; evs. eexists; exists 3. split; [ exists bl, fdl, tl, vl; exact (conj Q1 (conj Q2 EVl)) | split; [ eassumption | split ] ].
    + constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists y; split; [ kept | exact By ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ].
    + right. split; [ reflexivity | split; eexists; (split; [ kept | first [ exact f30 | exact fm8 ] ]) ].
  - g3. intros vl ml (bl & fdl & tl & Q1 & Q2 & EVl). unfold Post; evs. exists m1, 2. split; [ exists bl, fdl, tl, vl; exact (conj Q1 (conj Q2 EVl)) | auto ].
Qed.
Definition hb5 (m : mem) : Prop := exists bh, Genv.find_symbol ge BA._sExclamationBoxHitbox = Some bh /\ bh <> Ob /\ Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 512)).
Theorem act2_ty : forall m t0 m' vr t H lo hi, 0 <= t <= Int.max_signed -> bcs m 2 t H lo hi -> hb5 m ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_2) [] t0 m' vr ->
  exists mm a', ldrun mm m' /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) /\ tkb (Int.repr 512) m mm
    /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Proof.
  intros m t0 m' vr t H lo hi Ht J (bh & Sbh & Nbh & Li) Ev. set (i0 := Int.repr 512) in *. assert (Ei : Int.and i0 (Int.repr 2052) = Int.zero) by (vm_compute; reflexivity). pose proof (fr_refl (RG Pn) m) as F.
  assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ _ _ _ J) as Lc. fstart BA.f_exclamation_box_act_2.
  match goal with |- wp _ _ (Ssequence ?a (Ssequence ?b ?c)) _ _ _ => change c with tl2 end.
  g2. callee Fhit m1 EV1. destruct (hit_run _ _ _ _ _ i0 Lc (j_fl _ _ _ _ _ _ _ _ _ J) Nbh Li Ei (j_it _ _ _ _ _ _ _ _ _ J) EV1) as (F1 & S1 & I1).
  assert (J1 : bcs m1 2 t H lo hi).
  { destruct J as [J1 J2 J3 J4 J5 J6 J7]. constructor; [ exact (cur_fr _ _ _ Nco _ _ _ F1 J1) | | | exact S1 | | | exact I1 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J2 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J3 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J5 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J6 ]. }
  pose proof (hit_ty _ _ _ _ _ i0 Lc (j_fl _ _ _ _ _ _ _ _ _ J) Nbh Li Ei (j_it _ _ _ _ _ _ _ _ _ J) EV1) as T1.
  eapply (wp_impl ge empty_env _ (retQ tvoid (fun _ m2 => Rn m1 m2 t H (if t =? 0 then H else lo) (if t =? 0 then H else hi)))).
  2: { subst Post. intros o L2 m2 Q. unfold retQ in *. cbn beta in *.
    assert (Z1 : Rn m1 m2 t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) -> exists mm a', ldrun mm m2 /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) /\ tkb i0 m mm
      /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0)).
    { intros (mm & a' & R1 & R2 & R3 & R4). exists mm, a'. split; [ exact R1 | split; [ | split; [ exact R3 | split; [ | exact R4 ] ] ] ].
      - eapply fr_trans; [ refine (fr_impl _ _ _ _ _ F1) | refine (fr_impl _ _ _ _ _ R2) ]; intros b i _ (E & K); (split; [ exact E | unfold P2, Pn, Ph, Pvs, Ptg, Pin in *; lia ]).
      - destruct T1 as (T1 & f1 & T2 & T3). split; [ | exists f1; split; [ | exact T3 ] ].
        + destruct T1 as [T1 | T1]; [ left | right ]; rewrite <- T1.
          * destruct (j_it _ _ _ _ _ _ _ _ _ J1) as (i1 & L1 & _). rewrite L1. apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pvs, Ptg, Pin; intros; lia | exact L1 ].
          * rewrite T1. apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pvs, Ptg, Pin; intros; lia | exact T1 ].
        + apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pvs, Ptg, Pin; intros; lia | exact T2 ]. }
    destruct o as [ | | | [[v tv]|] ]; first [ exact I | exact (Z1 Q) | destruct v; cbn [cst tvoid] in Q |- *; intros; apply Z1; eapply Q; eassumption ]. }
  clear Post. set (Post := retQ tvoid _). clear F; pose proof (fr_refl (RG Pn) m1) as F'. clear EV1 S1 I1 J Lc. pose proof J1 as [Lc La Lt _ _ _ _]. evs.
  g3. assert (Eq0 : Int.eq (Int.repr t) (Int.repr 0) = (t =? 0)).
  { destruct (Z.eqb_spec t 0) as [-> | N]; [ reflexivity | ]. apply Int.eq_false. intros E. apply N.
    rewrite <- (Int.signed_repr t), E by (pose proof Int.min_signed_neg; lia). reflexivity. }
  rewrite ?Eq0. clear Eq0.
  destruct (t =? 0) eqn:E0; cbn [negb]; evs; g3.
  - callee Funh m2 EV2. pose proof (unh_run _ _ _ _ Lc EV2) as F2.
    pose proof (bcs_fr Pvs _ _ _ _ _ _ _ F2 ltac:(unfold Pvs; intros; lia) J1) as J2.
    pose proof (fr_pn Pvs _ _ _ ltac:(unfold Pn; intros; tauto) F' F2) as F. clear EV2 J1 F' F2 Lc La Lt. evs. pose proof (j_cur _ _ _ _ _ _ _ _ _ J2) as Lc. g3.
    callee Ftan m3 EV3. pose proof (tan_run _ _ _ _ Lc EV3) as F3.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F3 ltac:(unfold Ptg; intros; lia) J2) as J3.
    pose proof (fr_pn Ptg _ _ _ ltac:(unfold Pn, Ptg; intros; lia) F F3) as F'. clear EV3 J2 F F3 Lc. evs.
    destruct J3 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    all: match goal with |- wp _ _ _ _ _ ?mk => assert (JK : bcs mk 2 t H H H);
      [ constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists h; split; [ kept | exact Bh ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ]
      | refine (tl2_ty m1 mk t H H H _ JK _); assumption ] end.
  - refine (tl2_ty m1 m1 t H lo hi _ J1 F').
Qed.
End B.
