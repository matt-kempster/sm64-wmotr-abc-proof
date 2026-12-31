(* ======================================================================= *)
(* MarioStill.v -- mflg: Mario's object's oFlags (raw word 1) have none of   *)
(* bits 1, 2, 4, 9, 11 (LidPlace.bstill), so his turn's tail does not move   *)
(* or turn him.  Carried beside H (NonTerWalk.EX, H5), not in obj_w.         *)
(*   mf_same    a step that keeps gMarioObject and that word                 *)
(*   mf_of      from one slot's fact, gMarioObject being that slot           *)
(*   mflg_b     the check of the real start (MarioStillStart)                *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update.
From SM64.Proofs.WMotRRequiresA Require ObjWorld CollWalk.
From SM64.Proofs.WMotRRequiresA Require LidPlace.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module CM := OW.CM.
Module OLP := object_list_processor.

Section MF.
Variable ge : genv.
(* sCurrPlayMode is PLAY_MODE_NORMAL *)
Definition mode0 (m : mem) : Prop := forall b, Genv.find_symbol ge level_update._sCurrPlayMode = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr 0)).
Definition mflg (m : mem) : Prop := forall pool g k, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gMarioObject = Some g ->
  0 <= k < OW.NSLOT -> Mem.load Mint32 m g 0 = Some (OW.slot_v pool k) -> LidPlace.bstill m pool (k * OW.OSZ).
Lemma mf_same : forall m m', (forall g, Genv.find_symbol ge OLP._gMarioObject = Some g -> Mem.load Mint32 m' g 0 = Mem.load Mint32 m g 0) ->
  (forall pool g k f, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gMarioObject = Some g -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m g 0 = Some (OW.slot_v pool k) ->
     Mem.load Mint32 m pool (k * OW.OSZ + 140) = Some (Vint f) -> Mem.load Mint32 m' pool (k * OW.OSZ + 140) = Some (Vint f)) ->
  mflg m -> mflg m'.
Proof.
  intros m m' K1 K2 H pool g k Sp Sg Hk L. rewrite (K1 g Sg) in L. destruct (H pool g k Sp Sg Hk L) as (f & Lf & Z0). exists f. split; [ exact (K2 pool g k f Sp Sg Hk L Lf) | exact Z0 ].
Qed.
Lemma mf_of : forall m pool g k, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gMarioObject = Some g ->
  0 <= k < OW.NSLOT -> Mem.load Mint32 m g 0 = Some (OW.slot_v pool k) -> LidPlace.bstill m pool (k * OW.OSZ) -> mflg m.
Proof.
  intros m pool g k Sp Sg Hk L S p1 g1 k1 Sp1 Sg1 Hk1 L1. rewrite Sp in Sp1. injection Sp1 as <-. rewrite Sg in Sg1. injection Sg1 as <-.
  rewrite L in L1. assert (E : OW.slot_v pool k = OW.slot_v pool k1) by congruence. apply CollWalk.slot_inj in E; [ subst k1; exact S | exact Hk | exact Hk1 ].
Qed.
(* the check: his slot number is given *)
Definition mflg_b (k : Z) (m : mem) : bool := match Genv.find_symbol ge OLP._gObjectPool, Genv.find_symbol ge OLP._gMarioObject with
  | Some pool, Some g => match CM.load Mint32 m g 0 with Some v => OW.veqb v (OW.slot_v pool k) | None => false end && (0 <=? k) && (k <? OW.NSLOT) && LidPlace.bstillb m pool (k * OW.OSZ)
  | _, _ => false end.
Lemma mflg_b_ok : forall k m, mflg_b k m = true -> mflg m.
Proof.
  intros k m H. unfold mflg_b in H. destruct (Genv.find_symbol ge OLP._gObjectPool) as [pool|] eqn:Sp; [ | discriminate H ]. destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|] eqn:Sg; [ | discriminate H ].
  apply andb_prop in H as (H & S). apply andb_prop in H as (H & K2). apply andb_prop in H as (H & K1). apply Z.leb_le in K1. apply Z.ltb_lt in K2. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m g 0) as [v|] eqn:L; [ | discriminate H ]. unfold OW.veqb in H. destruct (Val.eq v (OW.slot_v pool k)) as [->|]; [ | discriminate H ].
  exact (mf_of m pool g k Sp Sg (conj K1 K2) L (LidPlace.bstillb_ok _ _ _ S)).
Qed.
End MF.
