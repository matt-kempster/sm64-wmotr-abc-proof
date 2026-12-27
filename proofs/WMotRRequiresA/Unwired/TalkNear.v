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
(*   bud_dn       his hitboxDownOffset is +0: more_dn, from HoldMore.more    *)
(*   bud4         a slot of a ring the detection walks that runs his script  *)
(*                is on ring 4: ow_bud4, from obj_w and ObjLists.lists_ok    *)
(*                (FOUND: of `some ring' it is not provable, nothing is said *)
(*                of rings 1, 3 and 7; coll_touch now names the seven)       *)
(*   same_y       beside the buddy his state's y is his object's: SavePin's  *)
(*                clause of the pins                                         *)
(*   big          Mario's object's x and z are finite and at most 2^40:      *)
(*                sqrtf_value says nothing of an infinite or NaN argument.   *)
(*                AN ARGUMENT STILL                                          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight ClightBigstep.
From SM64.Generated Require object_list_processor level_update math_util.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop ObjCensus CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldMore HoldKeep BuddyPlace TalkStart TalkStage TouchNear SurfSqrt.
From SM64.Proofs.WMotRRequiresA.Unwired Require EmaTalk ObjLists SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

Definition bud_dn (ge : genv) (m : mem) : Prop := forall pool k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  in_ring ge m pool k -> Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).
Definition bud4 (ge : genv) (m : mem) : Prop := forall pool la rs k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> CollWalk.on_coll rs k ->
  OW.runs ge pool m k BUDS = true -> in_ring ge m pool k.
Definition coll_bud (ge : genv) (bm : block) (m : mem) : Prop :=
  forall pool la rs mo n i, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
    Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) -> 0 <= i < Int.signed n ->
    exists j, 0 <= j < OW.NSLOT /\ CollWalk.on_coll rs j /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (OW.slot_v pool j)
      /\ (OW.runs ge pool m j BUDS = true -> CollWalk.obj_touch ge m pool (u mo) (j * OW.OSZ)).
Lemma touch_bud : forall ge bm m, CollWalk.coll_touch ge bm m -> coll_bud ge bm m.
Proof. intros ge bm m T pool la rs mo n i S1 S2 R M N I. destruct (T pool la rs mo n i S1 S2 R M N I) as (j & A & B & C & D). exists j. auto. Qed.

(* his downward offset, from the clause of H's own `more' *)
Lemma more_dn : forall ge m, more ge m -> bud_dn ge m.
Proof.
  intros ge m (v & p0 & l0 & b0 & _ & S1 & S2 & R4 & T & _) pool k Sp (la & bk & Sl & R & I). rewrite S1 in Sp. injection Sp as <-. rewrite S2 in Sl. injection Sl as <-.
  rewrite R4 in R. injection R as <-. exact (proj2 (T k I)).
Qed.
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
Lemma ow_bud4 : forall ge bm m, OW.obj_w ge bm m -> ObjLists.lists_ok ge m -> bud4 ge m.
Proof.
  intros ge bm m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & C) L pool la rs k Sp Sl Rr I Rn.
  rewrite S1 in Sp. injection Sp as <-. rewrite S2 in Sl. injection Sl as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite Rr in R1. injection R1 as <-.
  exact (bud4_of ge m p1 l1 rs S1 S2 Rr (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) L k I Rn).
Qed.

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
    /\ OW.rings m pool la = Some rs /\ CollWalk.on_coll rs k.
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

Theorem contact_ok : bud4 G m -> SavePin.same_y G m -> contact_near G m v.
Proof using All.
  intros B4 SY pool mo k B C. pose proof B as (M & Rk & _ & Rn). destruct (pair pool mo k M Rk Rn C) as (_ & la & rs & Sl & Rr & Ik).
  pose proof (B4 pool la rs k (proj1 M) Sl Rr Ik Rn) as I. destruct (near_ring pool mo k B I C) as (X & Z & y & Ly & By).
  split; [ exact I | split; [ exact X | split; [ exact Z | ] ] ]. exists bm, y. split; [ exact Hbm | split; [ | exact By ] ].
  destruct (SY v R (c_near v X Z)) as (y1 & H1 & (p1 & j & Sp & Hj & Lg & L1)). unfold SavePin.hgt, gl in H1. rewrite Hbm, CM.load_eq in H1.
  destruct M as (Sp0 & g & Sg & Lm). rewrite Sp0 in Sp. injection Sp as <-. unfold gl in Lg. rewrite Sg, CM.load_eq, Lm in Lg. injection Lg as ->.
  rewrite Ptrofs.unsigned_repr in Ly by (change Ptrofs.max_unsigned with 4294967295; unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia).
  change O_POSY with 164 in Ly. rewrite L1 in Ly. injection Ly as <-. exact H1.
Qed.
End NEAR.
(* contact_near from what the frame carries: HH's pins and EX's more, bplace and lists_ok.  Left: coll_bud at his update and big *)
Theorem contact_ex : forall lp bm m v, linked12 lp -> sqrtf_value -> Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  rd_view (lp_ge lp) m = Some v -> holdv v = true -> gl (lp_ge lp) m Mint32 object_list_processor._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  OW.obj_w (lp_ge lp) bm m -> more (lp_ge lp) m -> bplace (lp_ge lp) m -> ObjLists.lists_ok (lp_ge lp) m -> SavePin.same_y (lp_ge lp) m ->
  coll_bud (lp_ge lp) bm m -> big (v_ox v) -> big (v_oz v) -> contact_near (lp_ge lp) m v /\ bud_rad v /\ bud_y (lp_ge lp) m.
Proof.
  intros lp bm m v H12 SV Hbm R HV Gm Ow M BP LO SY CT Bx Bz. pose proof (at_yr_ok _ _ BP) as AY. pose proof (rad_place _ _ _ AY R) as RA.
  split; [ | exact (conj RA (bud_y_ok _ _ AY)) ].
  assert (HB : his_box (lp_ge lp) m) by (destruct M as (v0 & p0 & l0 & b0 & _ & _ & _ & _ & _ & _ & _ & HB & _); exact HB).
  exact (contact_ok lp H12 SV bm m v Hbm R HV HB Gm Ow CT RA AY (more_dn _ _ M) Bx Bz (ow_bud4 _ _ _ Ow LO) SY).
Qed.
