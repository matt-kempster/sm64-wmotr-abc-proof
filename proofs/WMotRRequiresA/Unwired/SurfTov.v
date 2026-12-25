(* ===================================================================== *)
(* SurfTov (GOAL 2): transform_object_vertices, from its generated body   *)
(* (2026-12-25): every vertex written to vertexData is within 448 units   *)
(* of the object's position; stores go to vertexData, the data pointer    *)
(* and the object's throwMatrix / transform.                              *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts.
Import ListNotations.
Local Open Scope Z_scope.

(* a store of a known 32-bit value: its load is known too *)
Ltac stov := let m1 := fresh "mm" in let S := fresh "S" in
  intros m1 S; ofs S; mv S;
  match type of S with Mem.store ?ch ?m ?b ?z ?v = _ =>
    let K := fresh "K" in assert (K : Mem.load ch m1 b z = Some v) by (rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity) end; evs.
Ltac lds := ldk; evs.

Section T.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
Hypothesis Fbld : is_fn ge SL._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
Hypothesis Fscl : is_fn ge SL._obj_apply_scale_to_matrix OH.f_obj_apply_scale_to_matrix.
Variable bco : block.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis NcO : bco <> Ob.

(* where transform_object_vertices writes *)
Definition Fxf : reg := fun b z => rng Ob (oo + 80) 4 b z \/ rng Ob (oo + 540) 64 b z.
Definition Ftov (V C : block) (nv : Z) : reg := fun b z => rng V 0 (6 * nv) b z \/ rng C 0 4 b z \/ Fxf b z.
Definition scales (m : mem) (s : Z) : Prop :=
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m Ob (oo + 44 + 4 * j) = Some (Vsingle f) /\ fb s f.
(* nv vertices, each within 448 of the origin once scaled by s and turned by
   any matrix with entries of at most 2 *)
Definition vsmall (sh : Z -> Z) (nv s : Z) : Prop := forall i, 0 <= i < nv ->
  2 * s * (Z.abs (sh (2 + 3 * i)) + Z.abs (sh (3 + 3 * i)) + Z.abs (sh (4 + 3 * i))) <= 448.

Theorem transform_run : forall m t m' vr V C B O len sh nv s c,
  0 <= s <= 8 -> 0 <= nv <= 200 -> (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) ->
  2 + 3 * nv <= len -> sh 1 = nv -> 0 <= O -> O + 2 * len <= 4294967295 -> vsmall sh nv s ->
  V <> Ob -> C <> Ob -> B <> Ob -> B <> V -> B <> C -> V <> C -> bco <> V -> bco <> C ->
  (forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> V /\ b <> C) ->
  dat m B O len sh -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr (O + 2))) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> scales m s -> xf_ok Ob oo m c -> sine_ok ge m -> Mem.valid_block m V ->
  eval_funcall function_entry2 ge m (Internal SL.f_transform_object_vertices) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  fr (Ftov V C nv) m m' /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (O + 2 * (2 + 3 * nv)))) /\ verts m' V nv c 448.
Proof.
  intros m t m' vr V C B O len sh nv s c Hs Hnv Hc Hlen Snv HO1 HO2 VS N1 N2 N3 N4 N5 N6 N7 N8 SinL DT LC LO SC XF Sn VV H.
  destruct (SC 0 ltac:(lia)) as (s0 & S0 & Bs0). destruct (SC 1 ltac:(lia)) as (s1 & S1 & Bs1). destruct (SC 2 ltac:(lia)) as (s2 & S2 & Bs2).
  destruct (DT 1 ltac:(lia)) as (LN & _). rewrite Snv in LN.
  pose proof (load_valid _ _ _ _ _ S0) as VO. pose proof (load_valid _ _ _ _ _ LC) as VC. pose proof (load_valid _ _ _ _ _ LO) as Vco.
  pose proof (load_valid _ _ _ _ _ LN) as VB.
  assert (Snv' : sh 1 - nv = 0) by lia. clear Snv.
  fstartv SL.f_transform_object_vertices.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b) |- _ => rename b into bm; rename A1 into Al1; rename x into ma end.
  assert (Nm : ~ Mem.valid_block m bm) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (M1 : bm <> Ob /\ bm <> V /\ bm <> C /\ bm <> B /\ bm <> bco) by (repeat split; congruence). destruct M1 as (M1 & M2 & M3 & M4 & M5).
  pose proof (fr_alloc (fun _ _ => False) _ _ _ _ Al1) as F0.
  apply (alloc_keep _ _ _ _ _ _ _ _ Al1) in LC, LO, LN.
  assert (DTa : dat ma B O len sh) by (eapply dat_keep; [ exact F0 | auto | exact DT ]).
  assert (Sna : sine_ok ge ma) by (eapply sine_alloc; eassumption).
  assert (XFa : xf_ok Ob oo ma c).
  { destruct XF as [(A & PO) | (tb & to & A & MA)]; [ left | right; exists tb, to ]; (split; [ eapply alloc_keep; eassumption | ]).
    - intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ eapply alloc_keep; eassumption | exact Bf ].
    - eapply mat_keep; [ exact F0 | exact MA | auto ]. }
  assert (SCa : scales ma s) by (intros j Hj; destruct (SC j Hj) as (f & L & Bf); exists f; split; [ eapply alloc_keep; eassumption | exact Bf ]).
  clear S0 S1 S2 s0 s1 s2 Bs0 Bs1 Bs2 XF Sn DT SC.
  go. rewrite ?padd_repr in *. stov.
  assert (F1 : fr (rng C 0 4) ma mm) by (eapply fr_store; [ exact S | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
  assert (NOC : forall z, ~ rng C 0 4 Ob z) by (intros z (E & _); congruence).
  assert (XFb : xf_ok Ob oo mm c).
  { destruct XFa as [(A & PO) | (tb & to & A & MA)]; [ left | right; exists tb, to ]; (split; [ exact (fr_keep _ _ _ _ _ _ _ F1 A (fun i _ => NOC i)) | ]).
    - intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ exact (fr_keep _ _ _ _ _ _ _ F1 L (fun i _ => NOC i)) | exact Bf ].
    - exact (mat_keep _ _ _ _ _ _ _ F1 MA (fun i _ => NOC i)). }
  assert (SCb : scales mm s) by (intros j Hj; destruct (SCa j Hj) as (f & L & Bf); exists f; split; [ exact (fr_keep _ _ _ _ _ _ _ F1 L (fun i _ => NOC i)) | exact Bf ]).
  assert (DTb : dat mm B O len sh) by (eapply dat_keep; [ exact F1 | intros z _ (E & _); congruence | exact DTa ]).
  assert (Snb : sine_ok ge mm) by (eapply sine_keep; [ exact F1 | intros b z Es (-> & _); exact (proj2 (SinL _ Es) eq_refl) | exact Sna ]).
  clear XFa SCa DTa Sna NOC.
  stp. stp. lds. try replace (O + 2 + 2 * 1) with (O + 4) in * by lia. try replace (O + 2 + 2) with (O + 4) in * by lia.
  (* the transform is there, built now or before *)
  apply wp_mid with (R := fun o L mm2 => o = Out_normal /\ mat mm2 Ob (oo + 540) 2 c /\ fr Fxf mm mm2 /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._objectTransform, Vptr Ob (Ptrofs.repr (oo + 540)));
          (SL._numVertices, Vint (Int.repr nv)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4)))] L).
  { stp. stp. gl. evs. lds. stp. stp. destruct XFb as [(A & PO) | (tb & to & A & MA)].
    - lds. stp. intros v Ev. apply oeq_00 in Ev as ->. evs. stp. stp. stp. gl. evs. lds.
      stp. split; [ reflexivity | ]. evs. stov.
      assert (F2 : fr Fxf mm mm0) by (eapply fr_store; [ eassumption | intros i Hi; left; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
      stp. stp. gl. evs. lds. stp. sx. callee Fbld m5 EV.
      apply (build_run ge Hcenv Ob oo Hoo SinOb Frot mm0 _ m5 _ c) in EV as (F3 & MA).
      + split; [ reflexivity | split; [ exact MA | split; [ | known ] ] ]. eapply fr_trans; [ exact F2 | ].
        eapply fr_impl; [ | exact F3 ]. intros b z _ I. right. exact I.
      + eapply sine_keep; [ exact F2 | intros b z Es [(-> & _) | (-> & _)]; exact (SinOb _ Es eq_refl) | exact Snb ].
      + intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ ltac:(eassumption)); [ exact L | right; cbn [size_chunk]; lia ].
    - lds. stp. intros v Ev. apply oeq_p0 in Ev as ->. evs. stp. split; [ reflexivity | split; [ exact MA | split; [ apply fr_refl | known ] ] ]. }
  intros o L mm2 (-> & MA & F2 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L XFb.
  assert (NOF : forall b z, b <> Ob -> ~ Fxf b z) by (intros b z Nb [(E & _) | (E & _)]; exact (Nb E)).
  pose proof (fr_keep _ _ _ _ _ _ _ F2 H (fun i _ => NOF B i N3)) as LN2.
  pose proof (fr_keep _ _ _ _ _ _ _ F2 H0 (fun i _ => NOF bco i NcO)) as LO2.
  pose proof (dat_keep _ _ _ _ _ _ _ F2 (fun z _ => NOF B z N3) DTb) as DT2.
  assert (SC2 : scales mm2 s).
  { intros j Hj. destruct (SCb j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ]. apply (fr_keep _ _ _ _ _ _ _ F2 L).
    cbn [size_chunk]. intros i Hi [(_ & Q) | (_ & Q)]; lia. }
  destruct (SC2 0 ltac:(lia)) as (s0 & S0 & Bs0). destruct (SC2 1 ltac:(lia)) as (s1 & S1 & Bs1). destruct (SC2 2 ltac:(lia)) as (s2 & S2 & Bs2).
  (* the scaled copy *)
  stp. stp. stp. gl. evs. lds. stp. pcast. pcast. rewrite ?padd_repr. callee Fscl m5 EV.
  apply (scale_run ge Hcenv Ob oo Hoo mm2 _ m5 _ c s bm s0 s1 s2 Hs M1 MA) in EV as (F3 & MB); [ | kept | kept | kept | assumption | assumption | assumption ].
  assert (NOb : forall b z, b <> bm -> ~ rng bm 0 64 b z) by (intros b z Nb (E & _); exact (Nb E)).
  pose proof (dat_keep _ _ _ _ _ _ _ F3 (fun z _ => NOb B z (fun E => M4 (eq_sym E))) DT2) as DT5.
  assert (VV5 : Mem.valid_block m5 V).
  { apply (fr_valid _ _ _ _ F3), (fr_valid _ _ _ _ F2), (fr_valid _ _ _ _ F1), (fr_valid _ _ _ _ F0). exact VV. }
  clear S0 S1 S2 s0 s1 s2 Bs0 Bs1 Bs2 SC2 SCb DTb LN2 H H0 K DT2 LO2.
  assert (NOV : forall b z, b <> V -> ~ rng V 0 (6 * nv) b z) by (intros b z Nb (E & _); exact (Nb E)).
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ fr (rng V 0 (6 * nv)) m5 mm /\ verts mm V nv c 448 /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * nv)))] L).
  { apply wp_loop with (I := fun L mm => exists i, 0 <= i <= nv /\ fr (rng V 0 (6 * nv)) m5 mm /\ verts mm V i c 448 /\
      lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * i))); (SL._vertexData, Vptr V (Ptrofs.repr (6 * i)));
            (SL._numVertices, Vint (Int.repr (nv - i)))] L).
    { exists 0. split; [ lia | split; [ apply fr_refl | split; [ intros i j Hi; lia | ] ] ].
      replace (O + 4 + 6 * 0) with (O + 4) by lia. replace (nv - 0) with nv by lia. known. }
    intros L mx (i & Hi & F4 & VT & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
    stp. stp. stp. stp. stp. rewrite sub_repr. stp. rewrite eq_repr0 by lia. destruct (Z.eqb_spec (nv - i) 0) as [E0 | E0].
    { stp. replace i with nv in * by lia. split; [ reflexivity | split; [ exact F4 | split; [ exact VT | known ] ] ]. }
    pose proof (mat_keep _ _ _ _ _ _ _ F4 MB (fun z _ => NOV bm z M2)) as (A & T).
    ent A 0 0. ent A 0 1. ent A 0 2. ent A 1 0. ent A 1 1. ent A 1 2. ent A 2 0. ent A 2 1. ent A 2 2.
    destruct (T 0 ltac:(lia)) as (t0 & T0 & Bt0). destruct (T 1 ltac:(lia)) as (t1 & T1 & Bt1). destruct (T 2 ltac:(lia)) as (t2 & T2 & Bt2). clear A T.
    pose proof (dat_keep _ _ _ _ _ _ _ F4 (fun z _ => NOV B z N4) DT5) as DT6.
    destruct (DT6 (2 + 3 * i) ltac:(lia)) as (LX & SX). destruct (DT6 (3 + 3 * i) ltac:(lia)) as (LY & SY). destruct (DT6 (4 + 3 * i) ltac:(lia)) as (LZ & SZ).
    pose proof (VS i ltac:(lia)) as VSi. clear DT6. unfold s16 in SX, SY, SZ.
    set (x := sh (2 + 3 * i)) in *. set (y := sh (3 + 3 * i)) in *. set (zz := sh (4 + 3 * i)) in *. clearbody x y zz.
    Ltac gor := repeat first [ stp | lds | fop | rewrite padd_repr | (split; [ reflexivity | ]); evs ].
    Ltac vtx c j Hc Hs VSi := let v := fresh in let E := fresh in let z := fresh "z" in let R := fresh "R" in
      intros v E; pose proof (Hc j ltac:(lia)); apply (cast_fin _ _ (c j - 448) (c j + 1 + 448)) in E as (z & -> & R);
        [ | lia | lia | eapply (dot_fin _ _ _ (2 * _) 448 (c j) (c j + 1)); [ .. | eassumption | eassumption | eassumption | eassumption ]; lia ];
      evs; sx; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S;
      let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K; rewrite (sext_small z) in K by lia; evs.
    gor. vtx c 0 Hc Hs VSi. Show.
Abort.
End T.
