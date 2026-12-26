(* CtrClosed (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): the closed node   *)
(* set that CtrObj.Kc asks for is no new clause.  It is the set of nodes      *)
(* ObjWorld.surf_obj_ok (obj_w) walks from a partition head; the slot's own   *)
(* first word is no pointer by NodeTy.node24.                                 *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require surface_load.
From SM64.Proofs.Interp Require CMem.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.CtrCell.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module CM := SM64.Proofs.Interp.CMem.

Definition walked (P : block) (no : ptrofs) (m : mem) (o : ptrofs) : Prop :=
  exists f l, OW.swalk P no m f (Vptr P o) = Some l.

Lemma swalk_gd : forall P no m pl oc f v l, OW.swalk P no m f v = Some l -> gd P pl oc (walked P no m) v.
Proof.
  intros P no m pl oc f v l H. destruct v as [ | | | | | b o ]; try exact I. left.
  destruct f as [| f]; [ discriminate H | ]. pose proof H as H0. cbn [OW.swalk] in H.
  destruct (Pos.eqb b P) eqn:E; [ | discriminate H ]. apply Pos.eqb_eq in E. subst b.
  split; [ reflexivity | exists (S f), l; exact H0 ].
Qed.

Theorem cl_of : forall (ge : genv) pool m bdp oc, OW.surf_obj_ok ge pool m ->
  Genv.find_symbol ge surface_load._gDynamicSurfacePartition = Some bdp ->
  (forall b o, Mem.load Mint32 m pool (Ptrofs.unsigned oc) <> Some (Vptr b o)) ->
  exists P no so, Ple (Genv.genv_next ge) P /\ OW.pool_lay no so
    /\ OW.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m /\ OW.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m
    /\ cl P no bdp pool oc (walked P no m) m.
Proof.
  intros ge pool m bdp oc (P & no & so & HP & C1 & C2 & LY & W) Sd Np.
  exists P, no, so. split; [ exact HP | split; [ exact LY | split; [ exact C1 | split; [ exact C2 | ] ] ] ].
  constructor.
  - intros o (f & l & H). destruct f as [| f]; [ discriminate H | ]. cbn [OW.swalk] in H. rewrite Pos.eqb_refl in H. cbn [andb] in H.
    destruct (OW.in_np no (Ptrofs.unsigned o)) eqn:E; [ | discriminate H ].
    unfold OW.in_np, OW.in_slot in E. repeat (apply andb_prop in E as [E ?]).
    unfold on8. repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end. assumption.
  - intros z v L. destruct (W surface_load._gDynamicSurfacePartition bdp z v ltac:(cbn; tauto) Sd L) as (l & Hw & _).
    exact (swalk_gd _ _ _ _ _ _ _ _ Hw).
  - intros o v (f & l & H) L. destruct f as [| f]; [ discriminate H | ]. cbn [OW.swalk] in H.
    destruct (Pos.eqb P P && OW.in_np no (Ptrofs.unsigned o)); [ | discriminate H ].
    destruct (CM.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))); [ | discriminate H ].
    change (Ptrofs.repr FloorList.SN_NEXT) with Ptrofs.zero in H. rewrite Ptrofs.add_zero, CM.load_eq, L in H.
    destruct (OW.swalk P no m f v) as [l' |] eqn:E; [ | discriminate H ]. exact (swalk_gd _ _ _ _ _ _ _ _ E).
  - intros v L. destruct v as [ | | | | | b o ]; try exact I. exact (False_ind _ (Np b o L)).
Qed.
