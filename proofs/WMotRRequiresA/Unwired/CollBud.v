(* ======================================================================= *)
(* CollBud.v -- the fact detect_object_collisions leaves for Mario's update: *)
(* a listed slot that runs the buddy's script passed the detection's two     *)
(* tests against Mario's object, on the memory as it is now.                 *)
(*   coll_bud    CollWalk.coll_touch, the tests for a buddy only (touch_bud) *)
(*   bud4_of     such a slot is on ring 4: obj_w's ter_ok for ring 9,        *)
(*               ObjLists.lists_ok for the other rings the detection walks   *)
(*               (FOUND: of `some ring' it is not provable, nothing is said  *)
(*               of rings 1, 3 and 7; coll_touch now names the seven)        *)
(*   bud_fw      a step that keeps those rings' members, Mario's object's    *)
(*               and the buddies' cells keeps coll_bud                       *)
(* The walk from the detection to Mario's update (list 10, the poles) is     *)
(* NonTerWalk's: H5 at Sn0 carries coll_bud.                                 *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop ObjCensus CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjLists.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

Definition coll_bud (ge : genv) (bm : block) (m : mem) : Prop :=
  forall pool la rs mo n i, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
    Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) -> 0 <= i < Int.signed n ->
    exists j, 0 <= j < OW.NSLOT /\ CollWalk.on_coll rs j /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (OW.slot_v pool j)
      /\ (OW.runs ge pool m j BUDS = true -> CollWalk.obj_touch ge m pool (u mo) (j * OW.OSZ)).
Lemma touch_bud : forall ge bm m, CollWalk.coll_touch ge bm m -> coll_bud ge bm m.
Proof. intros ge bm m T pool la rs mo n i S1 S2 R M N I. destruct (T pool la rs mo n i S1 S2 R M N I) as (j & A & B & C & D). exists j. auto. Qed.

(* he is on his own list's ring *)
Lemma bud4_of : forall ge m pool la rs, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> OW.ter_ok ge pool m rs -> ObjLists.lists_ok ge m ->
  forall k, CollWalk.on_coll rs k -> OW.runs ge pool m k BUDS = true -> in_ring ge m pool k.
Proof.
  intros ge m pool la rs Sp Sl Rr (_ & T9 & _) (p1 & l1 & gmo & rs1 & S1 & S2 & _ & R1 & _ & L) k (i & Ci & I) Rn.
  rewrite Sp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-. rewrite Rr in R1. injection R1 as <-.
  assert (E : i = 4%nat).
  { destruct (Nat.eq_dec i 9) as [-> | N9].
    - exfalso. assert (X : forall id, Pos.eqb id BUDS = false -> OW.runs ge pool m k id = true -> False).
      { intros id N Q. unfold OW.runs in Q, Rn. destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b1 o1]|]; try discriminate Q.
        unfold OW.sym_is in Q, Rn. destruct (Genv.find_symbol ge id) as [ba|] eqn:Sa; [ | discriminate Q ]. destruct (Genv.find_symbol ge BUDS) as [bb|] eqn:Sb; [ | discriminate Rn ].
        destruct (eq_block b1 ba) as [-> |]; [ | discriminate Q ]. destruct (eq_block ba bb) as [-> |]; [ | discriminate Rn ].
        pose proof (Genv.genv_vars_inj _ _ _ Sa Sb) as E. subst id. rewrite Pos.eqb_refl in N. discriminate N. }
      destruct (T9 9%nat k (or_introl eq_refl) I) as [Q | [Q | Q]]; exact (X _ ltac:(vm_compute; reflexivity) Q).
    - assert (In i ObjLists.nt_rings) as Hi by (unfold ObjLists.nt_rings; cbn [In]; unfold CollWalk.coll_ring in Ci; destruct Ci as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; auto 10; destruct (N9 eq_refl)).
      destruct (L i k Hi I) as (id & b & o & _ & Lo & Sb & Lb). unfold OW.runs, OW.ld32 in Rn. rewrite CM.load_eq, Lb in Rn. unfold OW.sym_is in Rn.
      destruct (Genv.find_symbol ge BUDS) as [bb|] eqn:Sbb; [ | discriminate Rn ]. destruct (eq_block b bb) as [-> |]; [ | discriminate Rn ].
      pose proof (Genv.genv_vars_inj _ _ _ Sb Sbb) as E. subst id. assert (Z4 : ObjCensus.list_of BUDS = 4) by (vm_compute; reflexivity). rewrite Z4 in Lo. lia. }
  subst i. exists la, (filter (fun k => OW.runs ge pool m k BUDS) (nth 4 rs [])). split; [ exact Sl | split; [ | apply filter_In; exact (conj I Rn) ] ].
  unfold ring_runs. rewrite (ObjLoop.rings_nth _ _ _ _ Rr 4 ltac:(unfold OW.NLIST; lia)). reflexivity.
Qed.
(* ---- the frame ---- *)
Definition tcell (z : Z) : Prop := z = 160 \/ z = 164 \/ z = 168 \/ z = 504 \/ z = 508 \/ z = 520.
Lemma touch_fw : forall ge m m' b o1 o2,
  (forall o z x, o = o1 \/ o = o2 -> tcell z -> Mem.load Mfloat32 m b (o + z) = Some x -> Mem.load Mfloat32 m' b (o + z) = Some x) ->
  CollWalk.obj_touch ge m b o1 o2 -> CollWalk.obj_touch ge m' b o1 o2.
Proof.
  intros ge m m' b o1 o2 K ((y1 & d1 & h1 & y2 & d2 & h2 & (Y1 & D1 & H1) & (Y2 & D2 & H2) & Q) & R). unfold tcell in K.
  assert (KX : forall o x z r, o = o1 \/ o = o2 -> CollWalk.xzr m b o x z r -> CollWalk.xzr m' b o x z r).
  { intros o x z r Ho (A1 & A2 & A3). split; [ exact (K _ _ _ Ho ltac:(auto 8) A1) | split; [ exact (K _ _ _ Ho ltac:(auto 8) A2) | exact (K _ _ _ Ho ltac:(auto 8) A3) ] ]. }
  split.
  - exists y1, d1, h1, y2, d2, h2.
    split; [ split; [ exact (K o1 O_POSY _ (or_introl eq_refl) ltac:(unfold O_POSY; auto 8) Y1) | split;
      [ exact (K o1 HITBOX_DOWN_OFF _ (or_introl eq_refl) ltac:(unfold HITBOX_DOWN_OFF; auto 8) D1) | exact (K o1 HITBOX_H_OFF _ (or_introl eq_refl) ltac:(unfold HITBOX_H_OFF; auto 8) H1) ] ] | ].
    split; [ split; [ exact (K o2 O_POSY _ (or_intror eq_refl) ltac:(unfold O_POSY; auto 8) Y2) | split;
      [ exact (K o2 HITBOX_DOWN_OFF _ (or_intror eq_refl) ltac:(unfold HITBOX_DOWN_OFF; auto 8) D2) | exact (K o2 HITBOX_H_OFF _ (or_intror eq_refl) ltac:(unfold HITBOX_H_OFF; auto 8) H2) ] ] | exact Q ].
  - destruct R as [R | R]; [ left | right ]; destruct R as (x1 & z1 & r1 & x2 & z2 & r2 & d & A & B & C);
      exists x1, z1, r1, x2, z2, r2, d; (split; [ apply KX; [ auto | exact A ] | split; [ apply KX; [ auto | exact B ] | exact C ] ]).
Qed.
Theorem bud_fw : forall ge bm m m' pool la fl gol gmo sdp gdi rs fs rs',
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  OW.ow_core ge pool la fl gol gmo sdp gdi bm m rs fs -> OW.rings m' pool la = Some rs' ->
  (forall x, Mem.load Mint32 m bm MARIOOBJ_OFF = Some x -> Mem.load Mint32 m' bm MARIOOBJ_OFF = Some x) ->
  (forall km ch d x, In km (nth 0 rs []) -> 112 <= d -> d + size_chunk ch <= 224 \/ 248 <= d /\ d + size_chunk ch <= 608 ->
     Mem.load ch m pool (km * OW.OSZ + d) = Some x -> Mem.load ch m' pool (km * OW.OSZ + d) = Some x) ->
  (forall j, CollWalk.on_coll rs j -> CollWalk.on_coll rs' j) ->
  (forall j, 0 <= j < OW.NSLOT -> CollWalk.on_coll rs j -> OW.runs ge pool m' j BUDS = true ->
     OW.runs ge pool m j BUDS = true /\ forall z x, tcell z -> Mem.load Mfloat32 m pool (j * OW.OSZ + z) = Some x -> Mem.load Mfloat32 m' pool (j * OW.OSZ + z) = Some x) ->
  coll_bud ge bm m -> coll_bud ge bm m'.
Proof.
  intros ge bm m m' pool la fl gol gmo sdp gdi rs fs rs' Sp Sl C Rr' Kb Kh Ko Kj CB p1 l1 rs1 mo n i S1 S2 R1 M N I.
  rewrite Sp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-. rewrite Rr' in R1. injection R1 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rr.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Ik & _ & Lb & _).
  pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Rr ltac:(unfold OW.NLIST; lia) Ik) as Hkm.
  pose proof (Kb _ Lb) as M1. rewrite M in M1. unfold OW.slot_v in M1. injection M1 as ->.
  assert (U : u (Ptrofs.repr (km * OW.OSZ)) = km * OW.OSZ) by (apply Ptrofs.unsigned_repr; rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia).
  destruct (OW.ow_ncoll _ _ _ _ _ _ _ _ _ _ _ _ C km (CollWalk.in_nth_concat rs 0 km Ik)) as (n0 & Ln & Bn). change OW.O_NCOLL with NUMCOLL_OFF in Ln.
  pose proof (Kh km Mint16signed NUMCOLL_OFF _ Ik ltac:(vm_compute; discriminate) ltac:(left; vm_compute; discriminate) Ln) as Ln'. rewrite U in N. rewrite N in Ln'. injection Ln' as <-.
  destruct (CB pool la rs (Ptrofs.repr (km * OW.OSZ)) n i Sp Sl Rr Lb ltac:(rewrite U; exact Ln) I) as (j & Hj & Oj & Lj & T). rewrite U in Lj, T.
  exists j. rewrite U. split; [ exact Hj | split; [ exact (Ko j Oj) | split ] ].
  - replace (km * OW.OSZ + COLL_OFF + 4 * i) with (km * OW.OSZ + (COLL_OFF + 4 * i)) in * by lia.
    apply (Kh km Mint32 (COLL_OFF + 4 * i) _ Ik); [ | | exact Lj ]; unfold COLL_OFF; cbn [size_chunk]; lia.
  - intros Rn. destruct (Kj j Hj Oj Rn) as (Rn0 & Kc). refine (touch_fw ge m m' pool _ _ _ (T Rn0)).
    intros o z x [-> | ->] Z L; [ | exact (Kc z x Z L) ]. apply (Kh km Mfloat32 z x Ik); [ | | exact L ]; unfold tcell in Z; cbn [size_chunk]; lia.
Qed.
(* a step that changes none of those cells *)
Corollary bud_same : forall ge bm m m' pool la,
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  OW.obj_w ge bm m -> OW.rings m' pool la = OW.rings m pool la -> Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall ch k d, 4 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d)) ->
  coll_bud ge bm m -> coll_bud ge bm m'.
Proof.
  intros ge bm m m' pool la Sp Sl (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & C) Er Eb K.
  rewrite Sp in E1. injection E1 as <-. rewrite Sl in E2. injection E2 as <-.
  refine (bud_fw ge bm m m' pool la fl gol gmo sdp gdi rs fs rs Sp Sl C _ _ _ (fun j H => H) _).
  - rewrite Er. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C).
  - intros x H. rewrite Eb. exact H.
  - intros km ch d x _ D1 D2 H. rewrite K by lia. exact H.
  - intros j _ _ Rn. split.
    + unfold OW.runs, OW.ld32 in *. rewrite CM.load_eq in *. rewrite K in Rn by (vm_compute; discriminate). exact Rn.
    + intros z x Z H. rewrite K by (unfold tcell in Z; cbn [size_chunk]; lia). exact H.
Qed.
