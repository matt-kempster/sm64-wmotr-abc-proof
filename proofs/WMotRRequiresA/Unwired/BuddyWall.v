(* ======================================================================= *)
(* BuddyWall.v -- object_step's wall test at the cannon buddy's place.       *)
(*   his_clean      from BuddyGeo.his_walls: no wall of his cell pushes the  *)
(*                  point (3684, 4660)                                      *)
(*   obj_wall_ok    obj_find_wall returns 1 (no wall); only gNumCalls may    *)
(*                  change.  Generic in the point, the hitbox and the cell   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision obj_behaviors.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight WallList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore WallStay BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallMiss BuddyCalls.
Import ListNotations.
Module SC := surface_collision.
Module OB := obj_behaviors.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. his place ---- *)
Lemma bud_near : forall x z, at_bud x z = true -> cell_of x z = Some C_STRIP /\ grid x z.
Proof.
  intros x z H. unfold at_bud in H. apply andb_prop in H as (A & B).
  destruct (btw_cast 3684 3684 x ltac:(lia) ltac:(lia) A) as (X & EX & RX). destruct (btw_cast 4660 4660 z ltac:(lia) ltac:(lia) B) as (Z & EZ & RZ). split.
  - unfold cell_of. rewrite EX, EZ, (div_is _ 12), (div_is _ 11) by lia. reflexivity.
  - exists X, Z. repeat (split; [ assumption | ]). lia.
Qed.
Lemma his_clean : forall ge m x y z r, his_walls ge m -> at_bud x z = true -> F32 y = true -> F32 r = true ->
  Float32.cmp Cle r f100 = true -> clean ge m x y z r.
Proof.
  intros ge m x y z r W N Fy Fr Hr c hd s C H O. rewrite (proj1 (bud_near _ _ N)) in C. injection C as <-.
  exact (W hd s x y z r H O N Fy Fr Hr).
Qed.

(* ---- 2. obj_find_wall ---- *)
Section WALL.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hob : forall id co, (prog_comp_env OB.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rfl : resolves_to ge SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list.
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Hypothesis Hnc : exists bn, Genv.find_symbol ge SC._gNumCalls = Some bn.
Variables (bco : block) (m : mem) (b : block) (o : ptrofs) (hb r x y z vx vz : float32).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Ho : u o + 608 <= Ptrofs.max_unsigned.
Hypothesis Lc : Mem.load Mint32 m bco 0 = Some (Vptr b o).
Hypothesis Lh : Mem.load Mfloat32 m b (u o + 508) = Some (Vsingle hb).
Hypothesis Lr : Mem.load Mfloat32 m b (u o + 504) = Some (Vsingle r).
Hypothesis Hr : Float32.cmp Cgt r WallMiss.c200 = false.
Hypothesis LO : lists_ok ge m.
Hypothesis Gn : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> Mem.valid_block m bn.
Hypothesis Gr : grid x z.
Definition half (f : float32) : float32 := Float32.div f (Float32.of_int (Int.repr 2)).
Hypothesis CL : clean ge m x (Float32.add y (half hb)) z r.

Lemma Rfw' : forall b' fd, Genv.find_symbol ge SC._find_wall_collisions = Some b' -> Genv.find_funct ge (Vptr b' Ptrofs.zero) = Some fd ->
  fd = Internal SC.f_find_wall_collisions.
Proof. intros b' fd S F. cbn [Genv.find_funct] in F. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [ | congruence ]. exact (Rfw b' fd S F). Qed.

Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Ltac keepst S := match type of S with Mem.store Mfloat32 _ ?b ?z (Vsingle ?f) = Some ?m' =>
    assert (Mem.load Mfloat32 m' b z = Some (Vsingle f)) by exact (Mem.load_store_same _ _ _ _ _ _ S) | _ => idtac end; carry S.
Ltac casg He d := eapply (col_asg ge HC Hcenv _ _ _ He _ _ _ _ d); [ reflexivity | lia | reflexivity | evs ];
  try fcast; let m1 := fresh "mc" in let S := fresh "S" in intros m1 S; keepst S.
Ltac fld := match goal with |- forall v, Mem.load _ _ _ _ = Some v -> _ => ldk; evs end.

Theorem obj_wall_ok : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal OB.f_obj_find_wall) [Vsingle x; Vsingle y; Vsingle z; Vsingle vx; Vsingle vz] t m' vr ->
  vr = Vint (Int.repr 1) /\ fr (numcalls ge) m m'.
Proof using All.
  intros t m' vr H. fstartv OB.f_obj_find_wall.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
    rename b1 into bF; rename A1 into Al1; rename A2 into Al2; rename A3 into Al3; rename M3 into mA end.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al1).
  assert (F0 : fr none m mA) by (eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; eapply fr_alloc; eassumption ]).
  assert (He : e ! OB._hitbox = Some (bF, wcd)) by (unfold e; rewrite !PTree.gso by discriminate; apply PTree.gss).
  assert (Hg1 : e ! OB._find_wall_collisions = None) by reflexivity. assert (Hg2 : e ! OB._gCurrentObject = None) by reflexivity.
  assert (Vb : Mem.valid_block m b) by exact (load_valid _ _ _ _ _ Lh). assert (Vc : Mem.valid_block m bco) by exact (load_valid _ _ _ _ _ Lc).
  assert (Nb : bF <> b) by (intros ->; exact (NF Vb)). assert (Nc : bF <> bco) by (intros ->; exact (NF Vc)).
  assert (Nb' : b <> bF) by congruence. assert (Nc' : bco <> bF) by congruence.
  assert (Ac : Mem.load Mint32 mA bco 0 = Some (Vptr b o)) by (rewrite (none_ld _ _ _ _ _ F0 Vc); exact Lc).
  assert (Ah : Mem.load Mfloat32 mA b (u o + 508) = Some (Vsingle hb)) by (rewrite (none_ld _ _ _ _ _ F0 Vb); exact Lh).
  assert (Ar : Mem.load Mfloat32 mA b (u o + 504) = Some (Vsingle r)) by (rewrite (none_ld _ _ _ _ _ F0 Vb); exact Lr).
  stp. casg He 0. stp. casg He 4. stp. casg He 8.
  pose proof (Ptrofs.unsigned_range o) as Po.
  Ltac rd Hg := repeat (lazymatch goal with |- wp _ _ (Sassign _ _) _ _ _ => fail | |- wp _ _ (Scall _ _ _) _ _ _ => fail | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => fail | _ => idtac end;
    first [ stp | progress (unfold vK at 1; rewrite Hg; evs) | gl; evs | fld ]).
  Ltac oset e d := eapply (BuddyCalls.wp_setl ge e _ _ Mfloat32 b (padd o d));
    [ let le := fresh "le" in let A := fresh "A" in intros le A; eapply (BuddyCalls.lv_fld ge e le _ (prog_comp_env OB.prog));
        [ apply BuddyCalls.lv_dt; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | vm_compute; reflexivity | intros id co K; exact (Hob id co K) ]
    | exact I | reflexivity | ldk; evs ].
  rd Hg2. oset e 508. rd Hg2.
  eapply (col_asg ge HC Hcenv _ _ _ He _ _ _ _ 12); [ reflexivity | lia | reflexivity | evs ].
  let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (half hb)) = Some v) in E; injection E as <-. evs. try fcast.
  let m1 := fresh "mc" in let S := fresh "S" in intros m1 S; keepst S.
  rd Hg2. oset e 504. rd Hg2. casg He 16. rd Hg2.
  stp. evs. unfold vK. try rewrite He. evs. callee Rfw' m1 EV. evs.
  match type of EV with eval_funcall _ _ ?mm _ _ _ _ _ => assert (F1 : fr none m mm) end.
  { apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | ].
    repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; right; exact NF. }
  eapply (fwc ge HC Hcenv Rfl Hnc) in EV as (-> & F2); [ | exact F1 | exact NF | exact LO | exact Gr | exact CL | eassumption .. ].
  repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
  repeat match goal with K : Mem.store _ _ _ _ _ = _ |- _ => clear K end.
  stp. evs. rewrite Int.eq_true. cbn [negb]. stp. stp. unfold Post. evs. intros mf Hf. split; [ reflexivity | ].
  apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; intros ? ? _ [] | ].
  eapply fr_trans; [ eapply fr_impl; [ | exact F2 ]; intros b' i _ [(-> & _) | N]; [ right; exact NF | left; exact N ] | ].
  apply fr_frees in Hf. eapply fr_impl; [ | exact Hf ]. intros b' i _ I. right. intros V. inb I; subst;
    first [ exact (NF V) | exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))
      | exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))) ].
Qed.
End WALL.
