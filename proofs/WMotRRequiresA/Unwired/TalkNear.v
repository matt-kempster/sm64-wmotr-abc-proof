(* ======================================================================= *)
(* TalkNear.v -- TalkStart.contact_near, from the real detection's post.     *)
(*   near_ring    of a buddy on ring 4: coll_bud (the pair passed           *)
(*                detect_object_hitbox_overlap's two tests, both objects as  *)
(*                they are now) puts Mario's object beside him in x, z and y *)
(*   contact_ok   contact_near                                               *)
(*   bud_keep     coll_bud (coll_touch, the tests only for a buddy) is kept   *)
(*                by a step that leaves the rings, Mario's object and the     *)
(*                buddies' cells alone.  Between the detection and Mario's    *)
(*                update lie only the updates of list 10, the poles           *)
(*                (sObjectListUpdateOrder: 11, 9 | 10, 0, ...), and in his    *)
(*                own update nothing before execute_mario_action.  A pole     *)
(*                writes its own cells and his STATE's x and z                *)
(*                (cur_obj_push_mario_away), not his object.  LEFT: that walk *)
(* Stage facts used, each a definition or a premise here:                    *)
(*   coll_bud     after detect_object_collisions: CollWalk.detect_touch      *)
(*   at_yr        his height, from the buddy's place (TalkStage)             *)
(*   bud_dn       his hitboxDownOffset is +0 (nothing of his writes it)      *)
(*   bud4         a listed slot that runs his script is on ring 4            *)
(*   big          Mario's object's x and z are finite and at most 2^40:      *)
(*                sqrtf_value says nothing of an infinite or NaN argument    *)
(*   same_y       beside the buddy his state's y is his object's (weq is the *)
(*                same of x and z)                                           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight ClightBigstep.
From SM64.Generated Require object_list_processor level_update math_util.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldMore HoldKeep BuddyPlace TalkStart TalkStage TouchNear SurfSqrt.
From SM64.Proofs.WMotRRequiresA.Unwired Require EmaTalk.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

Definition bud_dn (ge : genv) (m : mem) : Prop := forall pool k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  in_ring ge m pool k -> Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).
Definition bud4 (ge : genv) (m : mem) : Prop := forall pool la rs k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k (concat rs) ->
  OW.runs ge pool m k BUDS = true -> in_ring ge m pool k.
Definition same_y (ge : genv) (m : mem) (v : view) : Prop := near (v_ox v) (v_oz v) = true -> forall b pool mo,
  Genv.find_symbol ge level_update._gMarioStates = Some b -> mslot ge m pool mo ->
  Mem.load Mfloat32 m b M_PY = Mem.load Mfloat32 m pool (u mo + O_POSY).

Definition coll_bud (ge : genv) (bm : block) (m : mem) : Prop :=
  forall pool la rs mo n i, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
    Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) -> 0 <= i < Int.signed n ->
    exists j, 0 <= j < OW.NSLOT /\ In j (concat rs) /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (OW.slot_v pool j)
      /\ (OW.runs ge pool m j BUDS = true -> CollWalk.obj_touch ge m pool (u mo) (j * OW.OSZ)).
Lemma touch_bud : forall ge bm m, CollWalk.coll_touch ge bm m -> coll_bud ge bm m.
Proof. intros ge bm m T pool la rs mo n i S1 S2 R M N I. destruct (T pool la rs mo n i S1 S2 R M N I) as (j & A & B & C & D). exists j. auto. Qed.

(* the cells the two tests read *)
Definition touch_cells : list Z := [160; 164; 168; 504; 508; 520].
Theorem bud_keep : forall (ge : genv) bm m m',
  Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool la, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
    Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m' pool la = OW.rings m pool la) ->
  (forall pool mo, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m' pool (u mo + NUMCOLL_OFF) = Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF)
    /\ (forall i, 0 <= i < 4 -> Mem.load Mint32 m' pool (u mo + COLL_OFF + 4 * i) = Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i))
    /\ (forall d, In d touch_cells -> Mem.load Mfloat32 m' pool (u mo + d) = Mem.load Mfloat32 m pool (u mo + d))
    /\ (forall n, Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) -> Int.signed n <= 4)) ->
  (forall pool j, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> 0 <= j < OW.NSLOT -> OW.runs ge pool m' j BUDS = true ->
    OW.runs ge pool m j BUDS = true /\ forall d, In d touch_cells -> Mem.load Mfloat32 m' pool (j * OW.OSZ + d) = Mem.load Mfloat32 m pool (j * OW.OSZ + d)) ->
  coll_bud ge bm m -> coll_bud ge bm m'.
Proof.
  intros ge bm m m' Eo Er Eh Eb CT pool la rs mo n i S1 S2 R M N I. rewrite Eo in M. rewrite (Er pool la S1 S2) in R.
  destruct (Eh pool mo S1 M) as (En & Ec & Ef & N4). rewrite En in N. pose proof (N4 n N) as L4.
  destruct (CT pool la rs mo n i S1 S2 R M N I) as (j & Rj & Ij & Lj & T). exists j. split; [ exact Rj | split; [ exact Ij | split; [ rewrite Ec by lia; exact Lj | ] ] ].
  intros Rn. destruct (Eb pool j S1 Rj Rn) as (Rn0 & Ej). refine (CollWalk.obj_touch_eq ge m m' pool (u mo) (j * OW.OSZ) _ (T Rn0)).
  intros o z O Z. assert (Iz : In z touch_cells) by (unfold touch_cells; cbn [In]; destruct Z as [[-> | [-> | ->]] | [-> | [-> | ->]]]; auto 10).
  destruct O as [-> | ->]; [ exact (Ef z Iz) | exact (Ej z Iz) ].
Qed.

Section NEAR.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis SV : sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm : block) (m : mem) (v : view).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis R : rd_view G m = Some v.
Hypothesis HV : holdv v = true.
Hypothesis HB : his_box G m.
Hypothesis Gm : gl G m Mint32 object_list_processor._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis Ow : OW.obj_w G bm m.
Hypothesis CT : coll_bud G bm m.
Hypothesis RA : bud_rad v.
Hypothesis AY : at_yr G m.
Hypothesis DN : bud_dn G m.
Hypothesis Bx : big (v_ox v).
Hypothesis Bz : big (v_oz v).

Lemma call_root : forall x d, CollWalk.sq_call G x d -> root_of x d.
Proof using H12 SV.
  intros x d (b & fd & t & m1 & m2 & Hs & Hf & Hev) I.
  pose proof (sqrtf_val lp H12 SV b fd x m1 t _ m2 I Hs Hf Hev) as E. injection E as E. exact E.
Qed.
Lemma his_ptr : forall pool mo, mslot G m pool mo -> Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo).
Proof using Gm. intros pool mo (_ & g & Sg & Lg). rewrite <- Gm. unfold gl. rewrite Sg, CM.load_eq. exact Lg. Qed.
(* the pair is on the list of touched pairs *)
Lemma pair : forall pool mo k, mslot G m pool mo -> 0 <= k < OW.NSLOT -> OW.runs G pool m k BUDS = true -> collided m pool mo k ->
  CollWalk.obj_touch G m pool (u mo) (k * OW.OSZ) /\ exists la rs, Genv.find_symbol G object_list_processor._gObjectListArray = Some la
    /\ OW.rings m pool la = Some rs /\ In k (concat rs).
Proof using Gm Ow CT.
  intros pool mo k M Rk Rn (n & i & Ln & Ri & _ & Lc). pose proof (his_ptr pool mo M) as Lm.
  destruct Ow as (pool0 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C).
  pose proof (proj1 M) as Sp. rewrite S1 in Sp. injection Sp as ->.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rr.
  destruct (CT pool la rs mo n i S1 S2 Rr Lm Ln Ri) as (j & Rj & Ij & Lj & T).
  assert (k = j) as ->.
  { rewrite Lc in Lj. unfold OW.slot_v in Lj. unfold OW.NSLOT, OW.OSZ in *.
    assert (E : Ptrofs.unsigned (Ptrofs.repr (k * 608)) = Ptrofs.unsigned (Ptrofs.repr (j * 608))) by congruence.
    clear Lj. rewrite !Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
  split; [ exact (T Rn) | exists la, rs; auto ].
Qed.
(* the buddy's cells *)
Lemma bud_cells : forall pool k, Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> in_ring G m pool k ->
  exists x z r y, CollWalk.xzr m pool (k * OW.OSZ) x z r /\ feq x 3684 = true /\ feq z 4660 = true /\ btw 0 100 r = true
    /\ Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSY) = Some (Vsingle y) /\ (y = f_hi \/ y = f_flr).
Proof using R HV RA AY.
  intros pool k Sp (la & bk & Sl & Rr & I). destruct (AY pool la bk Sp Sl Rr k I) as (y & r0 & Ly & _ & D).
  destruct (view_buds G m v R) as (p2 & l2 & b2 & S1 & S2 & S3 & S4 & _).
  assert (p2 = pool) by congruence. assert (l2 = la) by congruence. subst p2 l2. assert (b2 = bk) by congruence. subst b2.
  apply all_some_in in S4 as (_ & S4). destruct (S4 k I) as (b & E & Ib). pose proof (RA b Ib) as R0.
  pose proof HV as H. unfold holdv in H. repeat (apply andb_prop in H as (H & ?)).
  match goal with K : forallb (fun b => placed b && _ && _) _ = true |- _ => rewrite forallb_forall in K; specialize (K b Ib); cbv beta in K;
    apply andb_prop in K as (K & _); apply andb_prop in K as (K & _); rename K into P end.
  unfold placed in P. repeat (apply andb_prop in P as (P & ?)).
  unfold rd_bud in E. cbv zeta in E. repeat match type of E with match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate E end. injection E as <-.
  cbn [b_x b_z b_v b_h] in *.
  repeat match goal with K : fs (CM.load _ _ _ _) = Some _ |- _ => apply fs_ld in K; rewrite CM.load_eq in K end.
  do 4 eexists. split; [ split; [ eassumption | split; eassumption ] | ]. split; [ assumption | split; [ assumption | ] ].
  split; [ unfold btw; apply andb_true_intro; split; assumption | ]. split; [ exact Ly | tauto ].
Qed.
(* Mario's object's cells *)
Lemma his_cells : forall pool mo, mslot G m pool mo -> exists r, CollWalk.xzr m pool (u mo) (v_ox v) (v_oz v) r /\ btw 0 50 r = true.
Proof using R HB.
  intros pool mo (Sp & g & Sg & Lg). destruct HB as (bg & b & o & r & h & S1 & L1 & Lr & Br & _). rewrite Sg in S1. injection S1 as <-. rewrite Lg in L1. injection L1 as <- <-.
  exists r. split; [ | exact Br ]. destruct (EmaTalk.co_o _ _ _ (EmaTalk.view_cells _ _ _ R)) as (b' & o' & L & X & Z).
  unfold gl in L. rewrite Sg, CM.load_eq, Lg in L. injection L as <- <-. apply fs_ld in X, Z. rewrite CM.load_eq in X, Z.
  split; [ exact X | split; [ exact Z | exact Lr ] ].
Qed.

Theorem near_ring : forall pool mo k, a_bud G m pool mo k -> in_ring G m pool k -> collided m pool mo k ->
  btw 3534 3834 (v_ox v) = true /\ btw 4510 4810 (v_oz v) = true
  /\ exists y, Mem.load Mfloat32 m pool (u mo + O_POSY) = Some (Vsingle y) /\ btw (-8000) 8000 y = true.
Proof using All.
  intros pool mo k (M & Rk & _ & Rn) I C. destruct (pair pool mo k M Rk Rn C) as (((y1 & d1 & h1 & y2 & d2 & h2 & (Y1 & D1 & H1) & (Y2 & D2 & H2) & _ & T2) & T) & _).
  destruct (bud_cells pool k (proj1 M) I) as (bx & bz & br & yb & (X & Z & Rr) & Px & Pz & Pr & Ly & Dy).
  destruct (his_cells pool mo M) as (r & (X' & Z' & R') & Br).
  assert (N : btw 3534 3834 (v_ox v) = true /\ btw 4510 4810 (v_oz v) = true).
  { destruct T as [T | T]; destruct T as (x1 & z1 & r1 & x2 & z2 & r2 & d & (A1 & A2 & A3) & (B1 & B2 & B3) & Sq & Cd); apply call_root in Sq.
    - rewrite X' in A1. rewrite Z' in A2. rewrite R' in A3. rewrite X in B1. rewrite Z in B2. rewrite Rr in B3.
      injection A1 as <-. injection A2 as <-. injection A3 as <-. injection B1 as <-. injection B2 as <-. injection B3 as <-.
      apply (touch_box _ _ r bx bz br d Bx Bz Br Px Pz Pr). left. split; assumption.
    - rewrite X in A1. rewrite Z in A2. rewrite Rr in A3. rewrite X' in B1. rewrite Z' in B2. rewrite R' in B3.
      injection A1 as <-. injection A2 as <-. injection A3 as <-. injection B1 as <-. injection B2 as <-. injection B3 as <-.
      apply (touch_box _ _ r bx bz br d Bx Bz Br Px Pz Pr). right. split; assumption. }
  split; [ exact (proj1 N) | split; [ exact (proj2 N) | ] ].
  destruct (CollWalk.obj_w_mario_hb G bm m pool mo Ow (his_ptr pool mo M)) as (y & h & L1 & F1 & Q1 & L2 & L3 & F3 & Q3).
  rewrite Y1 in L1. injection L1 as <-. rewrite D1 in L2. injection L2 as ->. rewrite H1 in L3. injection L3 as <-.
  rewrite Ly in Y2. injection Y2 as <-. rewrite (DN pool k (proj1 M) I) in D2. injection D2 as <-.
  exists y1. split; [ exact Y1 | exact (touch_y y1 h1 yb F1 Q1 F3 Q3 Dy T2) ].
Qed.

Theorem contact_ok : bud4 G m -> same_y G m v -> contact_near G m v.
Proof using All.
  intros B4 SY pool mo k B C. pose proof B as (M & Rk & _ & Rn). destruct (pair pool mo k M Rk Rn C) as (_ & la & rs & Sl & Rr & Ik).
  pose proof (B4 pool la rs k (proj1 M) Sl Rr Ik Rn) as I. destruct (near_ring pool mo k B I C) as (X & Z & y & Ly & By).
  split; [ exact I | split; [ exact X | split; [ exact Z | ] ] ]. exists bm, y. split; [ exact Hbm | split; [ | exact By ] ].
  rewrite (SY (c_near v X Z) bm pool mo Hbm M). exact Ly.
Qed.
End NEAR.
