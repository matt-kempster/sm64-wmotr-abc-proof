From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_helpers obj_behaviors behavior_script.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfRead.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OH := SM64.Generated.object_helpers.
Module OB := SM64.Generated.obj_behaviors.
Module BS := SM64.Generated.behavior_script.
Section CP.
  Variable G : genv.
  Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
  Variables (pool : block) (oc ko : Z).
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Notation own := (Vptr pool (Ptrofs.repr oc)).
  Ltac cadg := repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
  Ltac cadh S := repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b) in S; cbn [Z.add Pos.add Pos.succ] in S end.
  Hypothesis Hko : 0 <= ko /\ ko + 608 <= 4294967295.
  Hypothesis Dj : ko + 608 <= oc \/ oc + 608 <= ko.
  Ltac ld1 a := let v := fresh "v" in let E := fresh "E" in stp; stp; cadg; evs; intros v E; ofs E; match type of E with Mem.load _ _ _ ?z = _ => replace z with (oc + a) in E by lia end; stp; split; [ reflexivity | ]; evs; cadg; evs.
  Ltac st1 d := let mm := fresh "mm" in let S := fresh "S" in intros mm S; ofs S; match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (ko + d) in S by lia end.
  Ltac c1 a := ld1 a; apply cst_any; let w := fresh "w" in intros w; st1 a.
  Lemma cst_all : forall m v t K, (forall w, sem_cast v t t m = Some w -> K w) -> t = tfloat -> cst m v t t K.
  Proof. intros m v t K H ->. destruct v; exact H. Qed.
  Lemma cp_run : forall m t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos) [Vptr pool (Ptrofs.repr ko); own] t m' vr ->
    fr (rng pool (ko + 160) 12) m m' /\ Mem.valid_block m pool /\ (forall f, Mem.load Mfloat32 m pool (oc + 164) = Some (Vsingle f) -> Mem.load Mfloat32 m' pool (ko + 164) = Some (Vsingle f)).
  Proof using Hcenv Hoc Hko Dj.
    intros m t m' vr H. fstart OH.f_obj_copy_pos.
    stp. c1 160. stp. ld1 164. apply cst_all; [ | reflexivity ]. intros wy Wy. st1 164. c1 168. unfold Post; evs. split; [ | split ].
    - eapply fr_trans; [ eapply fr_trans; [ refine (fr_store _ _ _ _ _ _ _ S _) | refine (fr_store _ _ _ _ _ _ _ S0 _) ] | refine (fr_store _ _ _ _ _ _ _ S1 _) ]; intros i Hi; cbn [size_chunk] in Hi; (split; [ reflexivity | lia ]).
    - exact (load_valid _ _ _ _ _ E).
    - intros f L. rewrite (Mem.load_store_other _ _ _ _ _ _ S), L in E0 by (right; cbn [size_chunk]; lia). injection E0 as <-. injection Wy as <-.
      rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (right; cbn [size_chunk]; lia). exact (Mem.load_store_same _ _ _ _ _ _ S0).
  Qed.
  Lemma ca_run : forall m t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_angle) [Vptr pool (Ptrofs.repr ko); own] t m' vr ->
    fr (rng pool (ko + 196) 24) m m'.
  Proof using Hcenv Hoc Hko Dj.
    intros m t m' vr H. fstart OH.f_obj_copy_angle.
    stp. c1 196. stp. c1 200. stp. c1 204. stp. c1 208. stp. c1 212. c1 216. unfold Post; evs.
    repeat match goal with S : Mem.store _ ?ma _ _ _ = Some ?mb |- fr ?F m ?mb => refine (fr_trans _ _ _ _ (_ : fr F m ma) (fr_store _ _ _ _ _ _ _ S _));
      [ | intros i Hi; cbn [size_chunk] in Hi; split; [ reflexivity | lia ] ] end.
    apply fr_refl.
  Qed.
  Hypothesis Fcp : is_fn G OH._obj_copy_pos OH.f_obj_copy_pos.
  Hypothesis Fca : is_fn G OH._obj_copy_angle OH.f_obj_copy_angle.
  Lemma cpa_run : forall m t m' vr f, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos_and_angle) [Vptr pool (Ptrofs.repr ko); own] t m' vr ->
    Mem.load Mfloat32 m' pool (oc + 164) = Some (Vsingle f) -> Mem.load Mfloat32 m' pool (ko + 164) = Some (Vsingle f).
  Proof using All.
    intros m t m' vr f H L. revert L. fstart OH.f_obj_copy_pos_and_angle.
    stp. stp. evs. callee Fcp m1 E1. destruct (cp_run _ _ _ _ E1) as (F1 & V & Y). clear E1. evs.
    stp. evs. callee Fca m2 E2. apply ca_run in E2. unfold Post; evs. intros L.
    refine (fr_keep _ _ _ _ _ _ _ E2 (Y f _) _).
    - set (W := fun (b : block) z => b = pool /\ ko <= z < ko + 608).
      assert (F : fr W m m2).
      { eapply fr_trans; [ eapply fr_impl; [ | exact F1 ] | eapply fr_impl; [ | exact E2 ] ]; intros b z _ (E & R); (split; [ exact E | lia ]). }
      rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) V). cbn [size_chunk]. intros i Hi. split; [ exact V | intros (_ & R); lia ].
    - cbn [size_chunk]. intros i Hi (_ & R). lia.
  Qed.
  Hypothesis Fsoo : is_fn G OH._spawn_object_at_origin OH.f_spawn_object_at_origin.
  Hypothesis Fcpa : is_fn G OH._obj_copy_pos_and_angle OH.f_obj_copy_pos_and_angle.
  Lemma so_y : forall m mdl bsc t m' f, eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [own; Vint mdl; Vptr bsc Ptrofs.zero] t m' (Vptr pool (Ptrofs.repr ko)) ->
    Mem.load Mfloat32 m' pool (oc + 164) = Some (Vsingle f) -> Mem.load Mfloat32 m' pool (ko + 164) = Some (Vsingle f).
  Proof using All.
    intros m mdl bsc t m' f H. remember (Vptr pool (Ptrofs.repr ko)) as rv eqn:Er. revert Er. fstart OH.f_spawn_object.
    stp. stp. stp. evs. callee Fsoo m1 E1. evs. stp. evs. stp. stp. evs.
    destruct vr as [ | i | | | | b o ].
    2: evs; callee Fcpa m2 E2; evs; stp; evs; unfold Post; evs; intros Q; discriminate Q.
    5: { evs. callee Fcpa m2 E2. evs. stp. evs. unfold Post; evs. intros Q. injection Q as -> Q. subst o. exact (cpa_run _ _ _ _ _ E2). }
    all: intros w W; discriminate W.
  Qed.
End CP.
Section LOOP.
  Variable G : genv.
  Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
  Variables (go pool : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Notation cur m := (Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc))).
  Notation own := (Vptr pool (Ptrofs.repr oc)).
  Ltac cadg := repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
  Hypothesis Rad : forall va m v m', calls G OB._is_point_within_radius_of_mario va m v m' -> m' = m.
  Hypothesis Frel : is_fn G OB._spawn_object_relative OH.f_spawn_object_relative.
  Variable INV : mem -> Prop.
  Variables b1 bt : block.
  Hypothesis Hb1 : Genv.find_symbol G OB._bhvHidden1UpInPole = Some b1.
  Hypothesis Hbt : Genv.find_symbol G OB._bhvHidden1UpInPoleTrigger = Some bt.
  Hypothesis Icu : forall m, INV m -> cur m.
  Hypothesis I1 : forall m p mdl t m' vr, INV m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint (Int.repr 0); Vint (Int.repr 50); Vint (Int.repr 0); own; Vint mdl; Vptr b1 Ptrofs.zero] t m' vr -> INV m'.
  Hypothesis I2 : forall m p px py pz mdl t m' vr, INV m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint px; Vint py; Vint pz; own; Vint mdl; Vptr bt Ptrofs.zero] t m' vr -> INV m'.
  Hypothesis I3 : forall m m', INV m -> Mem.store Mint16signed m pool (oc + 116) (Vint Int.zero) = Some m' -> INV m'.
  Ltac gv Hg := unfold vK at 1; evs; let bz := fresh "bz" in let Sz := fresh "Sz" in intros bz Sz; (match type of Hg with Genv.find_symbol ?g ?x = _ => change (Genv.find_symbol g x = Some bz) in Sz end); rewrite Hg in Sz; injection Sz as <-; evs.
  Ltac gco I := gv Hgo; let vz := fresh "vz" in let Lz := fresh "Lz" in intros vz Lz; match type of Lz with Mem.load ?c ?mx ?bx _ = _ => change (Mem.load c mx bx 0 = Some vz) in Lz end; rewrite (Icu _ I) in Lz; injection Lz as <-; evs.
  Theorem loop_run : forall m t m' vr, INV m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_hidden_in_pole_spawner_loop) [] t m' vr -> INV m'.
  Proof using All.
    intros m t m' vr I H. fstart OB.f_bhv_1up_hidden_in_pole_spawner_loop.
    stp. repeat first [ sany | stp ]. evs. repeat (apply cst_any; intros ?; evs). intros vq mq C. apply Rad in C. subst mq. evs.
    apply wp_if; [ assumption | ]. evs. anyv. apply cond_any; [ | stp; unfold Post; evs; exact I ].
    stp. stp. stp. gco I. stp. evs. gv Hb1.
    pcast. callee Frel m1 E1. rewrite !sext_small in E1 by lia. pose proof (I1 _ _ _ _ _ _ I E1 : INV m1) as J. clear I E1. evs. stp. stp. stp. evs.
    apply wp_loop with (I := fun L mm => INV mm /\ exists n, lsub [(OB._i, Vint n)] L); [ split; [ exact J | eexists; known ] | ].
    clear J m1. intros L mm (I & n & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
    stp. apply wp_if; [ assumption | ]. evs. destruct (Int.lt (Int.repr 1) n); cbn [negb].
    - stp. stp. stp. gco I. stp. split; [ reflexivity | ]. evs. intros m1 S. ofs S. unfold Post; evs.
      exact (I3 _ _ I S).
    - stp. stp. stp. gco I. stp. evs.
      intros v8 U. change (Some (Vint (Int.neg (Int.repr 200))) = Some v8) in U. injection U as <-. evs. gv Hbt. pcast.
      callee Frel m1 E1. pose proof (I2 _ _ _ _ _ _ _ _ _ I E1 : INV m1) as J. evs. stp. evs. split; [ exact J | eexists; known ].
  Qed.
End LOOP.
