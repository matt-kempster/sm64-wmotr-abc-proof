(* UpNat.v -- bhv1Up@11 (bhv_1up_loop): native_res_on.  The run keeps "JSg for some ghost": play_sound's stores, Mario's life
   counter (LivesKeep), the slot's activeFlags and graph node flags *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script object_helpers behavior_data obj_behaviors audio_external surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfVerts SurfRead LidReal.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjFrame NvTab NativeBulk NativeSpawn NativeRun ObjAlloc
  ObjInv ObjCensus StepFree NativeSweep SndXc LivesKeep.
From SM64.Proofs.WMotRRequiresA Require StarKeep FreeHole CoinMid CoinStep CoinRun TrigNat FormNat.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module OB := SM64.Generated.obj_behaviors.
Module AX := SM64.Generated.audio_external.
Module SK := StarKeep.
Module FR := FreeHole.
Module CS := CoinStep.
Definition UPS : ident := behavior_data._bhv1Up.
Lemma dm_upl : (prog_defmap OB.prog) ! OB._bhv_1up_loop = Some (Gfun (Internal OB.f_bhv_1up_loop)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_upi : (prog_defmap OB.prog) ! OB._bhv_1up_interact = Some (Gfun (Internal OB.f_bhv_1up_interact)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_vis : (prog_defmap OB.prog) ! OB._set_object_visibility = Some (Gfun (Internal OB.f_set_object_visibility)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_rad : (prog_defmap OB.prog) ! OB._is_point_within_radius_of_mario = Some (Gfun (Internal OB.f_is_point_within_radius_of_mario)). Proof. vm_compute. reflexivity. Qed.
Lemma up_free : FR.free_s UPS = true. Proof. vm_compute. reflexivity. Qed.
Lemma up_plain : SK.plain UPS = true. Proof. vm_compute. reflexivity. Qed.
Lemma rad_same : forall lp, linked12 lp -> forall va m v m', calls (lp_ge lp) OB._is_point_within_radius_of_mario va m v m' -> m' = m.
Proof.
  intros lp H12 va m v m' (b & fd & t & S & F & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_rad _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (TrigNat.quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.
Lemma wp_stuck : forall ge e x tx sx f tf rhs (Q : post) L m v, fnd L x = Some v -> (forall b o, v <> Vptr b o) ->
  wp ge e (Sassign (Efield (Ederef (Etempvar x tx) sx) f tf) rhs) Q L m.
Proof.
  intros ge e x tx sx f tf rhs Q L m v Fx N le t le' m' out A X. exfalso. inv X.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
    (match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end;
     match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end;
     match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end;
     match goal with K : le ! x = Some _ |- _ => rewrite (A _ _ Fx) in K; injection K as -> end; exact (N _ _ eq_refl)).
Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (go pool bm : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Variables (J : mem -> Prop) (NEW : block -> Prop).
  Hypothesis Jcu : forall m, J m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Hypothesis Jms : forall m gb b o, J m -> Genv.find_symbol G mario._gMarioState = Some gb -> Mem.load Mint32 m gb 0 = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero.
  Hypothesis Jsn : forall m ch b z v m1, J m -> CoinMid.snd_ok lp SndXc.ps_globals AX._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> J m1.
  Hypothesis Jow : forall m d v m1, J m -> d = 2 \/ d = 116 -> Mem.store Mint16signed m pool (oc + d) v = Some m1 -> J m1.
  Hypothesis Jlv : forall m i m1, J m -> Mem.store Mint8signed m bm 173 (Vint i) = Some m1 -> J m1.
  Hypothesis Jal : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ NEW b.
  Hypothesis Jfr : forall m b lo hi m1, J m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1.

  Let Fps : is_fn G OB._play_sound AX.f_play_sound := LidReal.is_fn_of lp _ _ _ (linked12_LO_audio_external lp H12) CoinRun.dm_ps.
  Let Fint : is_fn G OB._bhv_1up_interact OB.f_bhv_1up_interact := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_upi.
  Let Fvis : is_fn G OB._set_object_visibility OB.f_set_object_visibility := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_vis.
  Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
    let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hgo) as Q; injection Q as ->; clear Hb;
    pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.

  Lemma vis_run : forall m d t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_set_object_visibility) [Vptr pool (Ptrofs.repr oc); d] t m' vr -> J m'.
  Proof using All.
    intros m d t m' vr HJ H. fstart OB.f_set_object_visibility.
    Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
    ua. intros vr0 m1 C. apply (rad_same lp H12) in C. subst m1. ua.
    all: intros m1 S; ofs S; unfold Post; evs; exact (Jow _ 2 _ _ HJ (or_introl eq_refl) S).
  Qed.
  Lemma int_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_interact) [] t m' vr -> J m'.
  Proof using All.
    intros m t m' vr HJ H.
    refine (fn_wpv G OB.f_bhv_1up_interact [] m t m' vr (fun _ m2 => J m2) H _). clear H.
    intros e m1 AL. cbn [fn_vars OB.f_bhv_1up_interact] in AL. inv AL.
    match goal with A : Mem.alloc _ _ _ = (?m2, ?b), AL : alloc_variables _ _ _ _ _ _ |- _ => inv AL; destruct (Jal _ _ _ _ _ HJ A) as (J1 & N1); clear A HJ;
      rename b into bp end.
    set (Post := retQ _ _).
    assert (PJ : forall o L m2, J m2 -> Post o L m2).
    { intros o L m2 J2. unfold Post, retQ. cbn [fn_return OB.f_bhv_1up_interact].
      destruct o as [ | | | [ [ro rt] | ] ]; try exact I; [ | apply cst_any; intros _ | ]; intros mf F; change (blocks_of_env G (PTree.set OB._filler (bp, tarray tuchar 4) empty_env)) with [(bp, 0, 4)] in F; cbn [Mem.free_list] in F;
        (destruct (Mem.free m2 bp 0 4) as [m3 |] eqn:Fr; [ injection F as <-; exact (Jfr _ _ _ _ _ J2 N1 Fr) | discriminate F ]). }
    clearbody Post. unfold OB.f_bhv_1up_interact. cbn [fn_body fn_params].
    evs. stp. stp. stp. cur (Jcu _ J1). stp. gl. ldu.
    idtac.
  Admitted.
End RUN.
