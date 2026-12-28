(* ======================================================================= *)
(* TurnTab.v -- the scripts whose WHOLE UPDATE the open row is about, and   *)
(* the native call sites that stay native rows (GOAL 2 objects).            *)
(*   turn_scripts   a native of theirs needs a fact that holds only where   *)
(*                  the object's update starts (a box and a lid at home, the *)
(*                  surface counters, the display-list pool's end: P1, P3,   *)
(*                  P4), so TurnRow.turns asks the whole update from there   *)
(*   never_scripts  no listed slot runs them (ObjLists.lists_ok), so their   *)
(*                  updates never happen: no row (P10)                       *)
(*   row_sites      what is left of NativeSweep.open_sites                   *)
(* A start script outside both lists has no state of either in its family   *)
(* (tn_fam), so its update meets no site but row_sites (open_of_row).       *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjFamily BhvStep NativeSweep.
From SM64.Generated Require behavior_data.
Import ListNotations.
Module OW := ObjWorld.

Definition turn_scripts : list ident :=
  [ OW.BOXS; OW.LIDS; behavior_data._bhv1UpWalking; behavior_data._bhvHidden1UpInPole; behavior_data._bhvWingCap; OW.TEXTS;
    behavior_data._bhvMario ].
Definition never_scripts : list ident :=
  [ behavior_data._bhvNormalCap; behavior_data._bhvWaterSplash; behavior_data._bhvSmallParticle ].
Definition tn_list : list ident := turn_scripts ++ never_scripts.
Definition tn (s : ident) : bool := existsb (Pos.eqb s) tn_list.

Definition site_out (x : NativeSweep.site) : bool := negb (tn (fst (fst x))).
Definition row_sites : list NativeSweep.site := filter site_out NativeSweep.open_sites.

Lemma tn_in : forall s, tn s = true <-> In s tn_list.
Proof.
  intros s. unfold tn. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy.
  - intros H. exists s. split; [ exact H | apply Pos.eqb_refl ].
Qed.

(* a live script in the class of a script of the two lists is in the lists *)
Definition cl_chk (sp l12 lv pbc : list ident) : bool :=
  forallb (fun s => implb (ObjFamily.memi s lv && negb (tn s))
     (forallb (fun x => negb (ObjFamily.bl_eqb (ObjFamily.clsw sp l12 lv pbc x) (ObjFamily.clsw sp l12 lv pbc s))) tn_list)) lv.

Lemma bl_eqb_refl : forall a, ObjFamily.bl_eqb a a = true.
Proof. induction a as [| x a IH]; [ reflexivity | cbn; rewrite Bool.eqb_reflx; exact IH ]. Qed.

(* generic in the lists: a Qed on the computed ones unfolds them *)
Lemma cl_chk_ok : forall sp l12 lv pbc s0 s, cl_chk sp l12 lv pbc = true ->
  ObjFamily.clsw sp l12 lv pbc s = ObjFamily.clsw sp l12 lv pbc s0 -> In s lv -> tn s0 = false -> tn s = false.
Proof.
  intros sp l12 lv pbc s0 s C E Hl N. destruct (tn s) eqn:T; [ exfalso | reflexivity ].
  pose proof (proj1 (ObjFamily.g_lv sp l12 lv pbc _ _ E) Hl) as Hl0.
  pose proof (proj1 (forallb_forall _ _) C s0 Hl0) as D. cbv beta in D.
  rewrite (proj2 (ObjFamily.memi_in s0 lv) Hl0), N in D. cbn [negb andb implb] in D.
  pose proof (proj1 (forallb_forall _ _) D s (proj1 (tn_in s) T)) as F. cbv beta in F.
  rewrite E, bl_eqb_refl in F. discriminate F.
Qed.

Lemma cl_chk_vm : cl_chk OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* no family of a start script outside the two lists reaches one inside *)
Theorem tn_fam : forall s0 st, ObjFamily.Qfam s0 st -> tn s0 = false -> tn (v_s st) = false.
Proof. intros s0 st (E & Hl & _) N. exact (cl_chk_ok _ _ _ _ s0 (v_s st) cl_chk_vm E Hl N). Qed.

(* so at such a start the row at row_sites is the row at open_sites *)
Theorem open_of_row : forall lp pool oc bcc INV s0, tn s0 = false ->
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) row_sites ->
  BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam s0) NativeSweep.open_sites.
Proof.
  intros lp pool oc bcc INV s0 N H.
  apply (BhvStep.native_res_on_split lp pool oc bcc INV (ObjFamily.Qfam s0) NativeSweep.open_sites row_sites
           (filter (fun x => tn (fst (fst x))) NativeSweep.open_sites)); [ | exact H | ].
  - unfold row_sites. generalize NativeSweep.open_sites. intros l s i f Hn. pose proof (NativeSweep.nsite_in_ex _ _ _ _ Hn) as Hi.
    destruct (tn s) eqn:T; [ right | left ]; apply NativeSweep.nsite_in_of, filter_In;
      (split; [ exact Hi | unfold site_out; cbn [fst]; rewrite T; reflexivity ]).
  - intros m st w fid bfn fd t m1 vres Hn _ _ _ HQ. exfalso.
    pose proof (proj2 (proj1 (filter_In _ _ _) (NativeSweep.nsite_in_ex _ _ _ _ Hn))) as T. cbv beta in T. cbn [fst] in T.
    rewrite (tn_fam s0 st HQ N) in T. discriminate T.
Qed.
