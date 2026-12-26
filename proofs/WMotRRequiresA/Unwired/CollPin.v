(* ===================================================================== *)
(* CollPin (GOAL 2, toward Hobj_ter_ctr; Unwired): ObjWorld.coll_pin,       *)
(* sharpened.  coll_pin allows collisionData = NULL at any script word.     *)
(* coll_set: a box / lid slot whose cursor is past LOAD_COLLISION_DATA       *)
(* (words 2-3 of both scripts, so byte 16 on) holds ITS mesh.               *)
(* True at the real start and after frame 1: CollPinStart.                  *)
(* To be threaded in ObjWorld.ter_ok beside coll_pin (with clause H).       *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld.
From SM64.Proofs.Interp Require CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.

Definition COLL_OFF : Z := 16.

(* pinned to the generated scripts: words 2-3 are 0x2A and the mesh *)
Lemma coll_words :
  nth_error (gvar_init behavior_data.v_bhvExclamationBox) 2 = Some (Init_int32 (Int.repr (42 * 2 ^ 24)))
  /\ nth_error (gvar_init behavior_data.v_bhvExclamationBox) 3 = Some (Init_addrof BOXM Ptrofs.zero)
  /\ nth_error (gvar_init behavior_data.v_bhvCannonClosed) 2 = Some (Init_int32 (Int.repr (42 * 2 ^ 24)))
  /\ nth_error (gvar_init behavior_data.v_bhvCannonClosed) 3 = Some (Init_addrof LIDM Ptrofs.zero).
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition coll_set1 (ge : genv) (pool : block) (m : mem) (k : Z) (s mesh : ident) : Prop :=
  forall b o, Genv.find_symbol ge s = Some b -> Mem.load Mint32 m pool (k * OSZ + O_CMD) = Some (Vptr b o) ->
    COLL_OFF <= Ptrofs.unsigned o ->
    exists mb, Genv.find_symbol ge mesh = Some mb /\ Mem.load Mint32 m pool (k * OSZ + O_COLL) = Some (Vptr mb Ptrofs.zero).
Definition coll_set (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  coll_set1 ge pool m k BOXS BOXM /\ coll_set1 ge pool m k LIDS LIDM.

Definition coll_set1_b (ge : genv) (pool : block) (m : mem) (k : Z) (s mesh : ident) : bool :=
  match CM.load Mint32 m pool (k * OSZ + O_CMD) with
  | Some (Vptr b o) =>
      if sym_is ge s b && (COLL_OFF <=? Ptrofs.unsigned o)
      then match CM.load Mint32 m pool (k * OSZ + O_COLL) with
           | Some (Vptr mb z) => sym_is ge mesh mb && Ptrofs.eq z Ptrofs.zero
           | _ => false end
      else true
  | _ => true end.
Definition coll_set_b (ge : genv) (pool : block) (m : mem) (k : Z) : bool :=
  coll_set1_b ge pool m k BOXS BOXM && coll_set1_b ge pool m k LIDS LIDM.

Lemma coll_set1_b_sound : forall ge pool m k s mesh, coll_set1_b ge pool m k s mesh = true -> coll_set1 ge pool m k s mesh.
Proof.
  intros ge pool m k s mesh H b o Hs Hl Ho. unfold coll_set1_b in H. rewrite !CM.load_eq, Hl in H.
  unfold sym_is at 1 in H. rewrite Hs, Pos.eqb_refl in H.
  rewrite (proj2 (Z.leb_le _ _) Ho) in H. cbn [andb] in H.
  destruct (Mem.load Mint32 m pool (k * OSZ + O_COLL)) as [[| | | | | mb z]|]; try discriminate H.
  apply andb_prop in H as [H1 H2]. unfold sym_is in H1.
  destruct (Genv.find_symbol ge mesh) as [b'|] eqn:Hm; [ | discriminate H1 ].
  apply Pos.eqb_eq in H1. subst b'. apply Ptrofs.same_if_eq in H2. subst z.
  exists mb. split; reflexivity.
Qed.
Lemma coll_set_b_sound : forall ge pool m k, coll_set_b ge pool m k = true -> coll_set ge pool m k.
Proof.
  intros ge pool m k H. apply andb_prop in H as [H1 H2].
  split; apply coll_set1_b_sound; assumption.
Qed.
