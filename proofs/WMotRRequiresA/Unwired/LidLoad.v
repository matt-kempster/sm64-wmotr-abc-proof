(* LidLoad.v -- nat_row 10 (the loader run by a live lid) through LidNat.jt_nat.                                                   *)
(*   listed_buf, listed_tab  the invariant wants every listed surface off the animation buffer and its table                      *)
(*   buf_pool     MISSING from the invariant: those two are off the whole surface pools, unused slots included.  Without it the    *)
(*                loader may put a new surface inside the buffer, and no ghost after the call satisfies the invariant (fresh_buf). *)
(*   cur_load     the loader leaves the script cursor alone                                                                       *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load mario behavior_script object_list_processor.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld AnimData AnimWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfXf SurfObj SurfTov SurfLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require GhostSwap.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.
Notation u := Ptrofs.unsigned.

Section S.
Variable G : genv.
Variable bm : block.
Definition apart_rg (b1 : block) (z1 n1 : Z) (b2 : block) (z2 n2 : Z) : Prop := b1 <> b2 \/ z1 + n1 <= z2 \/ z2 + n2 <= z1.
Definition buf_pool (m : mem) : Prop := forall ab z n b o id k bs bp op, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> In (z, n) ab_ptrs ->
  Mem.load Mint32 m ab z = Some (Vptr b o) -> In (id, k) cam_pools -> Genv.find_symbol G id = Some bs -> Mem.load Mint32 m bs 0 = Some (Vptr bp op) ->
  apart_rg b (u o) n bp (u op) k.
Lemma buf_pool_same : forall m m', ab_same G m m' ->
  (forall id k bs, In (id, k) cam_pools -> Genv.find_symbol G id = Some bs -> Mem.load Mint32 m' bs 0 = Mem.load Mint32 m bs 0) -> buf_pool m -> buf_pool m'.
Proof.
  intros m m' A P H ab z n b o id k bs bp op Sa I L J Sb Lp. rewrite (A ab Sa z (ab_ptrs_z _ _ I)) in L. rewrite (P id k bs J Sb) in Lp.
  exact (H ab z n b o id k bs bp op Sa I L J Sb Lp).
Qed.
Lemma slot_buf : forall m ab z n b o bs P so i, buf_pool m -> Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> In (z, n) ab_ptrs ->
  Mem.load Mint32 m ab z = Some (Vptr b o) -> Genv.find_symbol G surface_load._sSurfacePool = Some bs -> Mem.load Mint32 m bs 0 = Some (Vptr P so) ->
  0 <= i < OW.SP_CAP -> apart_rg b (u o) n P (u so + 48 * i) 48.
Proof.
  intros m ab z n b o bs P so i H Sa I L Sb Lp Hi. pose proof (H ab z n b o _ _ bs P so Sa I L (or_introl eq_refl) Sb Lp) as K.
  unfold apart_rg, OW.SP_CAP in *. destruct K as [K | K]; [ left; exact K | right; lia ].
Qed.

Lemma listed_buf : forall m hd P o ab bt ot, ffw G bm m -> part_head G m hd -> on_list m hd (Vptr P o) ->
  Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> Mem.load Mint32 m ab 8 = Some (Vptr bt ot) -> apart_rg bt (u ot) BUFSZ P (u o) 48.
Proof.
  intros m hd P o ab bt ot (_ & (d & F) & _) Ph On Sa L.
  pose proof (ff_S5 _ _ _ _ F) as Sa'. rewrite Sa in Sa'. injection Sa' as Ea. pose proof (ff_Lb _ _ _ _ F) as L'. rewrite <- Ea, L in L'. injection L' as Eb Eo.
  pose proof (ff_W _ _ _ _ F) as (_ & _ & _ & W & _). destruct (W hd _ Ph On) as (b1 & o1 & E & _ & _ & R & _). injection E as <- <-.
  assert (I : In (bt, ot, Some BUFSZ) (rregs (ff_rl_of bm d))) by (unfold ff_rl_of; rewrite <- Eb, <- Eo; cbn [ff_rl map rregs In]; do 6 right; left; reflexivity).
  destruct (R _ _ _ I) as [N | N]; [ left; exact N | right; exact N ].
Qed.
Lemma listed_tab : forall m hd P o ab bt ot, anim_w G bm m -> part_head G m hd -> on_list m hd (Vptr P o) ->
  Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> Mem.load Mint32 m ab 0 = Some (Vptr bt ot) -> apart_rg bt (u ot) TABSZ P (u o) 48.
Proof.
  intros m hd P o ab bt ot (ab' & bga & bauc & btab & otab & bt' & ot' & mb & mo & B & _) Ph On Sa L.
  destruct B as (Sa' & _ & _ & L' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _). rewrite Sa in Sa'. injection Sa' as <-. rewrite L in L'. injection L' as <- <-.
  destruct (proj2 (T hd Ph) P o On (bt) ot (Some TABSZ) (or_introl eq_refl)) as [N | N]; [ left; exact N | right; exact N ].
Qed.
(* read backwards: a surface handed out inside the buffer refutes the invariant after the call *)
Theorem fresh_buf : forall m m1 hd P o ab bt ot, ab_same G m m1 -> Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> Mem.load Mint32 m ab 8 = Some (Vptr bt ot) ->
  part_head G m1 hd -> on_list m1 hd (Vptr P o) -> ~ apart_rg bt (u ot) BUFSZ P (u o) 48 -> ~ ffw G bm m1.
Proof.
  intros m m1 hd P o ab bt ot A Sa L Ph On N F. rewrite <- (A ab Sa 8 (or_intror eq_refl)) in L. exact (N (listed_buf m1 hd P o ab bt ot F Ph On Sa L)).
Qed.

(* the loader's footprint is off the script cursor *)
Variables (P : block) (no so : ptrofs) (bna bsa bdp pool bcc : block) (lo oo : Z).
Hypothesis Np : P <> pool /\ P <> bcc.
Hypothesis Nc : bcc <> pool.
Hypothesis Ng : forall b, b = bna \/ b = bsa \/ b = bdp -> b <> pool /\ b <> bcc.
Lemma cur_load : forall m m1 n n' a a', Mem.valid_block m pool -> Mem.valid_block m bcc ->
  SurfXf.fr (fun b z => SurfObj.Fld P no so bna bsa bdp lo n n' a a' b z \/ SurfLocm.Sl pool oo b z) m m1 -> Mem.unchanged_on (GhostSwap.cur pool bcc oo) m m1.
Proof using Np Nc Ng.
  intros m m1 n n' a a' V1 V2 (_ & U). apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z C _.
  assert (E : b = bcc \/ (b = pool /\ oo + 460 <= z < oo + 502)) by (unfold GhostSwap.cur, OW.O_CMD in C; destruct C as [C | (C & D)]; [ left; exact C | right; split; [ exact C | lia ] ]).
  split; [ destruct C as [-> | (-> & _)]; assumption | ].
  destruct Np as (N1 & N2). pose proof (Ng bna ltac:(auto)) as (A1 & A2). pose proof (Ng bsa ltac:(auto)) as (B1 & B2). pose proof (Ng bdp ltac:(auto)) as (D1 & D2).
  intros [F | F].
  - unfold SurfObj.Fld, SurfXf.rng in F. destruct F as [(-> & _) | [(-> & _) | [(-> & _) | [(k & _ & -> & _) | [(-> & _) | (-> & _)]]]]]; destruct E as [E | (E & _)]; congruence.
  - unfold SurfLocm.Sl, SurfLocm.Sq, SurfTov.Fxf, SurfXf.rng in F. destruct E as [-> | (-> & E)]; destruct F as [[(E1 & D) | (E1 & D)] | [(E1 & D) | (E1 & D)]]; solve [ congruence | lia ].
Qed.
End S.
