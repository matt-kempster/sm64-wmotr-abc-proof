(* ======================================================================= *)
(* BuddyPlace.v -- the buddy's place: a clause beside LidPlace.places, what  *)
(* the lid search and object_step ask of the slot of the cannon buddy and    *)
(* LidHold's `placed` (x, z, forward speed, hitbox radius) does not say.     *)
(*   settled   once his script has run its first words: oPosY -2738 and      *)
(*             vertical speed 0 (BuddyRange.yr), gravity 2.5, friction 0.8,  *)
(*             hitbox radius 100, height 60 (his wall tests are 30 above     *)
(*             his feet, over the top of every wall beside him)              *)
(*   fresh     before that: oPosY is the level's value (-2712), the vertical *)
(*             speed 0, the radius allocate_object's 50                      *)
(*   buddy_yr  so his y is -2712 or -2738 and his radius 50 or 100; the      *)
(*             script's drop goes to the floor at once, there is no fall     *)
(*   lids      a cannon lid's `behavior` field is its script's address (the  *)
(*             search compares that field, H reads curBhvCommand)            *)
(*   bplace_b  the boolean check, for the real start (BuddyStart)            *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold BuddyRange.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 1. the clause ---- *)
Definition fbits (n : Z) : float32 := Float32.of_bits (Int.repr n).
Definition f_hi : float32 := fbits 3307831296.    (* -2712 *)
Definition f_flr : float32 := fbits 3307937792.   (* -2738 *)
Definition f_grav : float32 := fbits 1075838976.  (* 2.5 *)
Definition f_fric : float32 := fbits 1061997773.  (* 0.8 *)
Definition f_hbh : float32 := fbits 1114636288.   (* 60 *)
Definition f_hbr : float32 := fi 100.
Definition f_hbr0 : float32 := fbits 1112014848.  (* 50, allocate_object's *)
Definition ldfl (m : mem) (Ob : block) (z : Z) (f : float32) : Prop := Mem.load Mfloat32 m Ob z = Some (Vsingle f).
Definition settled (m : mem) (Ob : block) (oo : Z) : Prop :=
  (exists y v, ldfl m Ob (oo + 164) y /\ ldfl m Ob (oo + 176) v /\ yr y v) /\ ldfl m Ob (oo + 228) f_grav
  /\ ldfl m Ob (oo + 368) f_fric /\ ldfl m Ob (oo + 508) f_hbh /\ ldfl m Ob (oo + 504) f_hbr /\ LidPlace.bstill m Ob oo.
Definition fresh (m : mem) (Ob : block) (oo : Z) : Prop :=
  ldfl m Ob (oo + 164) f_hi /\ ldfl m Ob (oo + 176) Float32.zero /\ ldfl m Ob (oo + 504) f_hbr0 /\ LidPlace.bstill m Ob oo.
(* between two updates his script stands at its first word or at its loop's
   body (word 15) *)
Definition buddy_at_home (m : mem) (Ob : block) (k : Z) : Prop :=
  exists b w, Mem.load Mint32 m Ob (k * OW.OSZ + OW.O_CMD) = Some (Vptr b w)
    /\ (Ptrofs.unsigned w = 0 /\ fresh m Ob (k * OW.OSZ) \/ Ptrofs.unsigned w = 60 /\ settled m Ob (k * OW.OSZ)).
Definition bplace (ge : genv) (m : mem) : Prop :=
  exists pool la lk bk, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
    /\ Genv.find_symbol ge object_list_processor._gObjectListArray = Some la
    /\ ring_runs ge m pool la 9 OW.LIDS = Some lk /\ ring_runs ge m pool la 4 BUDS = Some bk
    /\ (forall k, In k lk -> OW.is_bhv ge pool m k OW.LIDS) /\ (forall k, In k bk -> buddy_at_home m pool k).

Lemma buddy_yr : forall ge m, bplace ge m -> forall pool la bk, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> ring_runs ge m pool la 4 BUDS = Some bk -> forall k, In k bk ->
  exists y r, ldfl m pool (k * OW.OSZ + 164) y /\ ldfl m pool (k * OW.OSZ + 504) r /\ (y = f_hi /\ r = f_hbr0 \/ y = f_flr /\ r = f_hbr).
Proof.
  intros ge m (p1 & l1 & lk & bk1 & Sp & Sl & _ & R & _ & B) pool la bk Sp1 Sl1 R1 k I. rewrite Sp in Sp1. injection Sp1 as <-. rewrite Sl in Sl1. injection Sl1 as <-.
  rewrite R in R1. injection R1 as <-. destruct (B k I) as (b & w & _ & [(_ & Y & _ & Q & _) | (_ & (y & v & Y & _ & (-> & _)) & _ & _ & _ & Q & _)]).
  - exists f_hi, f_hbr0. split; [ exact Y | split; [ exact Q | left; split; reflexivity ] ].
  - exists f_flr, f_hbr. split; [ exact Y | split; [ exact Q | right; split; reflexivity ] ].
Qed.

(* ---- 2. the check ---- *)
Definition ldflb (m : mem) (Ob : block) (z : Z) (f : float32) : bool :=
  match CM.load Mfloat32 m Ob z with Some (Vsingle g) => if Float32.eq_dec g f then true else false | _ => false end.
Lemma ldflb_ok : forall m Ob z f, ldflb m Ob z f = true -> ldfl m Ob z f.
Proof.
  intros m Ob z f H. unfold ldflb in H. rewrite CM.load_eq in H. unfold ldfl. destruct (Mem.load _ _ _ _) as [[]|]; try discriminate H.
  destruct (Float32.eq_dec f0 f) as [-> |]; [ reflexivity | discriminate H ].
Qed.
Definition settledb (m : mem) (Ob : block) (oo : Z) : bool :=
  ldflb m Ob (oo + 164) f_flr && ldflb m Ob (oo + 176) Float32.zero && ldflb m Ob (oo + 228) f_grav
  && ldflb m Ob (oo + 368) f_fric && ldflb m Ob (oo + 508) f_hbh && ldflb m Ob (oo + 504) f_hbr && LidPlace.bstillb m Ob oo.
Lemma settledb_ok : forall m Ob oo, settledb m Ob oo = true -> settled m Ob oo.
Proof.
  intros m Ob oo H. unfold settledb in H. apply andb_prop in H as (H & B). apply LidPlace.bstillb_ok in B. repeat (let K := fresh "K" in apply andb_prop in H as (H & K); apply ldflb_ok in K).
  apply ldflb_ok in H. unfold settled. split; [ exists f_flr, Float32.zero; split; [ exact H | split; [ assumption | exact yr_real ] ] | auto ].
Qed.
Definition freshb (m : mem) (Ob : block) (oo : Z) : bool := ldflb m Ob (oo + 164) f_hi && ldflb m Ob (oo + 176) Float32.zero && ldflb m Ob (oo + 504) f_hbr0 && LidPlace.bstillb m Ob oo.
Lemma freshb_ok : forall m Ob oo, freshb m Ob oo = true -> fresh m Ob oo.
Proof. intros m Ob oo H. unfold freshb in H. apply andb_prop in H as (H & C). apply andb_prop in H as (H & D). apply andb_prop in H as (A & B).
  split; [ | split; [ | split ] ]; [ apply ldflb_ok; assumption.. | exact (LidPlace.bstillb_ok _ _ _ C) ]. Qed.
Definition buddy_b (m : mem) (Ob : block) (k : Z) : bool :=
  match CM.load Mint32 m Ob (k * OW.OSZ + OW.O_CMD) with
  | Some (Vptr _ w) => (Ptrofs.unsigned w =? 0) && freshb m Ob (k * OW.OSZ) || (Ptrofs.unsigned w =? 60) && settledb m Ob (k * OW.OSZ)
  | _ => false end.
Lemma buddy_b_ok : forall m Ob k, buddy_b m Ob k = true -> buddy_at_home m Ob k.
Proof.
  intros m Ob k H. unfold buddy_b in H. rewrite CM.load_eq in H. unfold buddy_at_home. destruct (Mem.load _ _ _ _) as [[| | | | | b w]|]; try discriminate H.
  exists b, w. split; [ reflexivity | ]. apply orb_prop in H as [H | H]; apply andb_prop in H as (A & B); apply Z.eqb_eq in A; [ left | right ]; (split; [ exact A | ]).
  - exact (freshb_ok _ _ _ B).
  - exact (settledb_ok _ _ _ B).
Qed.
(* nl lids, one buddy *)
Definition bplace_b (nl : nat) (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge object_list_processor._gObjectPool, Genv.find_symbol ge object_list_processor._gObjectListArray with
  | Some pool, Some la =>
      match ring_runs ge m pool la 9 OW.LIDS, ring_runs ge m pool la 4 BUDS with
      | Some lk, Some bk => Nat.eqb (length lk) nl && Nat.eqb (length bk) 1 && forallb (OW.is_bhv_b ge pool m OW.LIDS) lk && forallb (buddy_b m pool) bk
      | _, _ => false end
  | _, _ => false end.
Lemma is_bhv_b_ok : forall ge pool m id k, OW.is_bhv_b ge pool m id k = true -> OW.is_bhv ge pool m k id.
Proof.
  intros ge pool m id k H. unfold OW.is_bhv_b, OW.ld32 in H. rewrite CM.load_eq in H. destruct (Genv.find_symbol ge id) as [b|] eqn:S; [ | discriminate H ].
  destruct (Mem.load _ _ _ _) as [v|] eqn:L; [ | discriminate H ]. unfold OW.veqb in H. destruct (Val.eq v (Vptr b Ptrofs.zero)) as [-> |]; [ | discriminate H ].
  exists b. split; [ exact S | exact L ].
Qed.
Lemma bplace_b_ok : forall nl ge m, bplace_b nl ge m = true -> bplace ge m.
Proof.
  intros nl ge m H. unfold bplace_b in H. destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|] eqn:Sp; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|] eqn:Sl; [ | discriminate H ].
  destruct (ring_runs ge m pool la 9 OW.LIDS) as [lk|] eqn:Rl; [ | discriminate H ].
  destruct (ring_runs ge m pool la 4 BUDS) as [bk|] eqn:Rb; [ | discriminate H ].
  apply andb_prop in H as (H & B). apply andb_prop in H as (_ & A). rewrite forallb_forall in A, B.
  exists pool, la, lk, bk. repeat (split; [ assumption | ]). split; intros k I; [ exact (is_bhv_b_ok _ _ _ _ _ (A k I)) | exact (buddy_b_ok _ _ _ (B k I)) ].
Qed.
