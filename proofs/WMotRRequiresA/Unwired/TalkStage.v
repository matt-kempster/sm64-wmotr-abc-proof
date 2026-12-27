(* ======================================================================= *)
(* TalkStage.v -- two of TalkStart's stage facts from the buddy's place.     *)
(*   at_yr       the conclusion of BuddyPlace.buddy_yr (at_yr_ok)            *)
(*   rad_place   bud_rad: his radius is 50 or 100                            *)
(*   y_place     bud_y (the buddy on ring 4): he is at -2712 or -2738, no    *)
(*               cannon's height                                             *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldKeep BuddyPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import TalkStart.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.

Definition f50 : float32 := fbits 1112014848.
Definition at_yr (ge : genv) (m : mem) : Prop := forall pool la bk, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> ring_runs ge m pool la 4 BUDS = Some bk -> forall k, In k bk ->
  exists y r, ldfl m pool (k * OW.OSZ + 164) y /\ ldfl m pool (k * OW.OSZ + 504) r /\ (y = f_hi /\ r = f50 \/ y = f_flr /\ r = fi 100).

Lemma at_yr_ok : forall (ge : genv) m, bplace ge m -> at_yr ge m.
Proof.
  intros ge m B pool la bk S1 S2 S3 k I. destruct (buddy_yr ge m B pool la bk S1 S2 S3 k I) as (y & r & Y & Q & D). exists y, r.
  split; [ exact Y | split; [ exact Q | ] ]. destruct D as [(-> & ->) | (-> & ->)]; [ left | right ]; split; vm_compute; reflexivity.
Qed.
Theorem rad_place : forall (ge : genv) m v, at_yr ge m -> rd_view ge m = Some v -> bud_rad v.
Proof.
  intros ge m v B R b I. destruct (view_buds ge m v R) as (pool & la & bk & S1 & S2 & S3 & S4 & _).
  assert (X : exists k, In k bk /\ rd_bud m pool k = Some b).
  { clear - S4 I. revert S4 I. generalize (v_buds v). induction bk as [| a l IH]; intros bs S I; cbn in S; [ injection S as <-; destruct I | ].
    destruct (rd_bud m pool a) as [c|] eqn:E; [ | discriminate S ]. destruct (OW.all_some (map (rd_bud m pool) l)) as [bl|]; [ | discriminate S ]. injection S as <-.
    destruct I as [<- | I]; [ exists a; split; [ left; reflexivity | exact E ] | ]. destruct (IH bl eq_refl I) as (k & J & K). exists k. split; [ right; exact J | exact K ]. }
  destruct X as (k & Ik & E). destruct (B pool la bk S1 S2 S3 k Ik) as (y & r & _ & Lr & D). unfold ldfl in Lr.
  unfold rd_bud in E. cbv zeta in E. repeat match type of E with match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate E end. injection E as <-. cbn [b_h].
  repeat match goal with K : fs (CM.load _ _ _ _) = Some _ |- _ => apply fs_ld in K; rewrite CM.load_eq in K end.
  change O_HRAD with 504 in *.
  match goal with K : Mem.load Mfloat32 m pool (k * OW.OSZ + 504) = Some (Vsingle ?h) |- context [?h] => rewrite Lr in K; injection K as <- end.
  destruct D as [(_ & ->) | (_ & ->)]; vm_compute; reflexivity.
Qed.

Theorem y_place : forall (ge : genv) m, at_yr ge m -> forall pool k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  in_ring ge m pool k -> ~ cannon_obj_ok m pool (k * 608).
Proof.
  intros ge m B pool k Sp (la & bk & Sl & R & I) (y & Iy & Ly). destruct (B pool la bk Sp Sl R k I) as (y' & r & Ly' & _ & D).
  unfold ldfl in Ly'. change O_POSY with 164 in Ly. change OW.OSZ with 608 in Ly'. rewrite Ly' in Ly. injection Ly as E.
  assert (T : forallb (fun z => let b := Float32.to_bits (Float32.of_int (Int.repr (z - CANNON_SEAT))) in
      negb (Int.eq (Float32.to_bits f_hi) b) && negb (Int.eq (Float32.to_bits f_flr) b)) wmotr_cannon_list = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in T. specialize (T y Iy). cbv beta zeta in T. rewrite <- E in T. apply andb_prop in T as (T1 & T2).
  destruct D as [(-> & _) | (-> & _)]; rewrite Int.eq_true in *; discriminate.
Qed.
Corollary bud_y_ok : forall (ge : genv) m, at_yr ge m -> bud_y ge m.
Proof. intros ge m B pool mo k ((Sp & _) & _) I. exact (y_place ge m B pool k Sp I). Qed.
