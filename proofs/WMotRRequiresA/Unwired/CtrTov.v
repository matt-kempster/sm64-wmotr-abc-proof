(* ===================================================================== *)
(* CtrTov (GOAL 2): what transform_object_vertices writes, for ANY floats,  *)
(* position, scale, transform or sine table (2026-12-25; toward             *)
(* ObjStep.ter_ctr_row; SurfTov.transform_run without its float part).      *)
(* Stores: the vertexData block, the data pointer, the running slot's       *)
(* throwMatrix and transform.  The data pointer ends past the vertices.     *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.CtrCell.
Import ListNotations.
Local Open Scope Z_scope.

Lemma lsub_refl : forall L, lsub L L.
Proof. intros L x v H. exact H. Qed.
(* assignments whose value is not looked at, up to the next store or call *)
Ltac strt := repeat match goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Ssequence _ _) _ _ _ => stp end.
Ltac anyw := repeat first [ progress anyv | match goal with |- forall _ : val, _ => intro end ]; evs.
(* whatever is loaded for a stored value or an argument *)
Ltac anyl := repeat first [ progress anyw
  | match goal with |- Mem.load _ _ _ _ = Some _ -> _ => intros _ | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? _ end ]; evs.
Ltac asg := strt; stp; (split; [ reflexivity | ]); evs; anyl; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; evs.

Section T.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

Theorem rot_fr : forall m t m' vr D d tb to rb ro, 0 <= d -> d + 64 <= 4294967295 ->
  eval_funcall function_entry2 ge m (Internal MU.f_mtxf_rotate_zxy_and_translate) [Vptr D (Ptrofs.repr d); Vptr tb to; Vptr rb ro] t m' vr ->
  fr (rng D d 64) m m'.
Proof.
  intros m t m' vr D d tb to rb ro Hd1 Hd2 H.
  fstart MU.f_mtxf_rotate_zxy_and_translate.
  do 16 asg. unfold Post; evs. clear Post. frs; (split; [ reflexivity | lia ]).
Qed.

Theorem scl_fr : forall m t m' vr ob od D d sb sd,  0 <= d -> d + 64 <= 4294967295 ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_apply_scale_to_matrix) [Vptr ob od; Vptr D (Ptrofs.repr d); Vptr sb sd] t m' vr ->
  fr (rng D d 64) m m'.
Proof.
  intros m t m' vr ob od D d sb sd Hd1 Hd2 H.
  fstart OH.f_obj_apply_scale_to_matrix.
  do 16 asg. unfold Post; evs. clear Post. frs; (split; [ reflexivity | lia ]).
Qed.

Variables (Ob : block) (oo : Z).
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
Hypothesis Fbld : is_fn ge SL._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
Hypothesis Fscl : is_fn ge SL._obj_apply_scale_to_matrix OH.f_obj_apply_scale_to_matrix.

Theorem bld_fr : forall m t m' vr v1 v2,
  eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle) [Vptr Ob (Ptrofs.repr oo); v1; v2] t m' vr ->
  fr (rng Ob (oo + 540) 64) m m'.
Proof.
  intros m t m' vr v1 v2 H.
  fstartv OH.f_obj_build_transform_from_pos_and_angle.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b') |- _ => rename b into bt; rename b' into br; rename A1 into Al1; rename A2 into Al2; rename x into ma; rename y into mb end.
  assert (Nt : ~ Mem.valid_block m bt) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Nr : ~ Mem.valid_block m br) by (intros K; eapply (Mem.fresh_block_alloc _ _ _ _ _ Al2); eapply Mem.valid_block_alloc; eassumption).
  do 6 asg.
  strt. stp. lazymatch goal with |- context [calls] => idtac end.
  repeat first [ pcast | rewrite padd_repr ].
  intros vr0 m5 (b & fd & t0 & F1 & F2 & EV). rewrite (Frot _ _ F1 F2) in EV. clear F1 F2 b fd.
  apply rot_fr in EV; [ | lia | lia ].
  unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al1 | ]. eapply fr_trans; [ eapply fr_alloc; exact Al2 | ].
  eapply fr_trans; [ | eapply fr_trans; [ eapply fr_impl; [ | exact EV ]; intros b z _ I; left; exact I | eapply fr_impl; [ | exact Hf ]; intros b z _ I; right; inb I; subst b; assumption ] ].
  frs; right; assumption.
Qed.

Variable bco : block.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis NcO : bco <> Ob.
Definition Ftv (V C : block) : reg := fun b z => b = V \/ rng C 0 4 b z \/ Fxf Ob oo b z.

Theorem tov_fr : forall m t m' vr V C B O nv, 0 <= nv <= 200 -> 0 <= O -> O + 2 * (2 + 3 * nv) <= 4294967295 ->
  C <> Ob -> B <> Ob -> B <> V -> B <> C -> V <> C -> bco <> V -> bco <> C ->
  Mem.load Mint16signed m B (O + 2) = Some (Vint (Int.repr nv)) -> Mem.load Mint32 m C 0 = Some (Vptr B (Ptrofs.repr (O + 2))) ->
  Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> 
  eval_funcall function_entry2 ge m (Internal SL.f_transform_object_vertices) [Vptr C (Ptrofs.repr 0); Vptr V (Ptrofs.repr 0)] t m' vr ->
  fr (Ftv V C) m m' /\ Mem.load Mint32 m' C 0 = Some (Vptr B (Ptrofs.repr (O + 2 * (2 + 3 * nv)))).
Proof.
  intros m t m' vr V C B O nv Hnv HO1 HO2 N2 N3 N4 N5 N6 N7 N8 LN LC LO H.
  pose proof (load_valid _ _ _ _ _ LC) as VC. pose proof (load_valid _ _ _ _ _ LO) as Vco. pose proof (load_valid _ _ _ _ _ LN) as VB.
  fstartv SL.f_transform_object_vertices.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b) |- _ => rename b into bm; rename A1 into Al1; rename x into ma end.
  assert (Nm : ~ Mem.valid_block m bm) by (eapply Mem.fresh_block_alloc; eassumption).
  pose proof (fr_alloc (fun _ _ => False) _ _ _ _ Al1) as F0.
  apply (alloc_keep _ _ _ _ _ _ _ _ Al1) in LC, LO, LN.
  set (X := fun b z => Ftv V C b z \/ ~ Mem.valid_block m b).
  go. rewrite ?padd_repr in *. stov.
  assert (F1 : fr X m mm).
  { eapply fr_trans; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | ].
    eapply fr_store; [ exact S | intros i Hi; left; right; left; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]. }
  stp. stp. lds. try replace (O + 2 + 2 * 1) with (O + 4) in * by lia. try replace (O + 2 + 2) with (O + 4) in * by lia.
  apply wp_mid with (R := fun o L mm2 => o = Out_normal /\ fr (Fxf Ob oo) mm mm2 /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertexData, Vptr V (Ptrofs.repr 0)); (SL._objectTransform, Vptr Ob (Ptrofs.repr (oo + 540)));
          (SL._numVertices, Vint (Int.repr nv)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4)))] L).
  { stp. stp. gl. evs. lds. stp. sany. apply wp_if; [ assumption | ]. evs. anyl. apply cond_any.
    - stp. stp. stp. gl. evs. lds. stp. split; [ reflexivity | ]. evs. stov.
      assert (F2 : fr (Fxf Ob oo) mm mm0) by (eapply fr_store; [ eassumption | intros i Hi; left; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
      stp. stp. gl. evs. lds. stp. callee Fbld m5 EV. apply bld_fr in EV.
      split; [ reflexivity | split; [ | known ] ]. eapply fr_trans; [ exact F2 | ].
      eapply fr_impl; [ | exact EV ]. intros b z _ I. right. exact I.
    - stp. split; [ reflexivity | split; [ apply fr_refl | known ] ]. }
  intros o L mm2 (-> & F2 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  assert (NOF : forall b z, b <> Ob -> ~ Fxf Ob oo b z) by (intros b z Nb [(E & _) | (E & _)]; exact (Nb E)).
  assert (LO2 : Mem.load Mint32 mm2 bco 0 = Some (Vptr Ob (Ptrofs.repr oo)))
    by (match goal with K : Mem.load Mint32 mm bco 0 = _ |- _ => exact (fr_keep _ _ _ _ _ _ _ F2 K (fun i _ => NOF bco i NcO)) end).
  stp. stp. stp. gl. evs. lds. stp. repeat first [ pcast | rewrite padd_repr ]. callee Fscl m5 EV.
  apply scl_fr in EV; [ | lia | lia ].
  assert (F5 : fr X m m5).
  { eapply fr_trans; [ exact F1 | eapply fr_trans; [ eapply fr_impl; [ | exact F2 ] | eapply fr_impl; [ | exact EV ] ] ].
    - intros b z _ I. left. right. right. exact I.
    - intros b z _ (-> & _). right. exact Nm. }
  clear F1 F2 EV LO2 F0.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ fr X m mm /\
    lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * nv)))] L).
  { apply wp_loop with (I := fun L mm => exists i vo, 0 <= i <= nv /\ fr X m mm /\
      lsub [(SL._data, Vptr C (Ptrofs.repr 0)); (SL._vertices, Vptr B (Ptrofs.repr (O + 4 + 6 * i))); (SL._vertexData, Vptr V vo);
            (SL._numVertices, Vint (Int.repr (nv - i)))] L).
    { exists 0, (Ptrofs.repr 0). split; [ lia | split; [ exact F5 | ] ].
      replace (O + 4 + 6 * 0) with (O + 4) by lia. replace (nv - 0) with nv by lia. known. }
    clear F5. intros L mx (i & vo & Hi & F4 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
    stp. stp. stp. stp. stp. rewrite sub_repr. stp. rewrite eq_repr0 by lia. destruct (Z.eqb_spec (nv - i) 0) as [E0 | E0].
    { stp. replace i with nv in * by lia. split; [ reflexivity | split; [ exact F4 | known ] ]. }
    stp.
    (* a step of a tracked pointer; every other temp is dropped *)
    Ltac ptrs := repeat match goal with
      | |- wp _ _ (Ssequence _ _) _ _ _ => stp
      | |- wp _ _ (Sset ?x _) _ _ _ => first [ constr_eq x SL._vx; sany | constr_eq x SL._vy; sany | constr_eq x SL._vz; sany
          | match goal with |- wp _ _ (Sset _ (Etempvar _ _)) _ _ _ => stp | |- wp _ _ (Sset _ (Ebinop Oadd (Etempvar _ _) (Econst_int _ _) _)) _ _ _ => stp end | sany ] end.
    Ltac vst F4 X := ptrs; stp; (split; [ reflexivity | ]); evs; anyl;
      let mk := fresh "mk" in let S := fresh "S" in intros mk S;
      match type of F4 with fr _ ?m0 _ => assert (fr X m0 mk) by (eapply fr_trans; [ exact F4 | eapply fr_store; [ exact S | intros ? _; left; left; reflexivity ] ]) end;
      clear F4 S; match goal with K : fr X _ mk |- _ => rename K into F4 end; evs.
    do 3 vst F4 X. ptrs. rewrite ?padd_repr, ?sub_repr.
    eexists (i + 1), _. split; [ lia | split; [ exact F4 | ] ].
    match goal with |- lsub _ ?L => match L with context [(SL._vertices, Vptr B (Ptrofs.repr ?x))] => replace (O + 4 + 6 * (i + 1)) with x by (change (Int.signed (Int.repr 1)) with 1; lia) end end.
    replace (nv - (i + 1)) with (nv - i - 1) by lia. known. }
  intros o L mz (-> & F6 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L F5.
  stp. split; [ reflexivity | ]. evs. stov. unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  match goal with K : Mem.load Mint32 ?mq C 0 = Some _, S : Mem.store _ mz C _ _ = Some ?mq |- _ =>
    assert (F7 : fr X m mq) by (eapply fr_trans; [ exact F6 | eapply fr_store; [ exact S | intros i Hi; left; right; left; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ] ]);
    split; [ apply fr_new; eapply fr_trans; [ exact F7 | eapply fr_impl; [ | exact Hf ]; intros b z _ I; right; inb I; subst b; exact Nm ]
           | replace (O + 2 * (2 + 3 * nv)) with (O + 4 + 6 * nv) by lia; apply (fr_keep _ _ _ _ _ _ _ Hf K); intros i _ I; inb I; congruence ] end.
Qed.
End T.
