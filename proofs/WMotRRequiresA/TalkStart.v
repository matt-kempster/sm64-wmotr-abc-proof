(* ======================================================================= *)
(* TalkStart.v -- the frame in which Mario touches the buddy: MarioEma's     *)
(* Htalk_start, reduced.                                                     *)
(*   contact_near, bud_rad, bud_y   the stage facts, one definition each     *)
(*   stage_atb    they give what TalkText.text_run asks of the memory        *)
(*   run_start    what the walk of the rest of execute_mario_action must say *)
(*                (TalkTouch.touch_start proves it)                          *)
(*   talk_start   run_start gives H and more again                           *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Maps Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld CollSlots MarioFoot FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import SurfFloat SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore MarioHold HoldKeep StepCalls.
From SM64.Proofs.WMotRRequiresA Require Import TalkPush TalkText MarioEma.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

(* ---- 1. the stage facts, at the start of execute_mario_action ---- *)
Section FACTS.
Variables (ge : genv) (m : mem) (v : view).
(* slot k is one of the objects Mario's object collided with this frame *)
Definition collided (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  exists n i, Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) /\ 0 <= i < Int.signed n /\ i < 4
    /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (Vptr pool (Ptrofs.repr (k * 608))).
Definition a_bud (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  mslot ge m pool mo /\ 0 <= k < OW.NSLOT /\ u mo <> k * OW.OSZ /\ OW.runs ge pool m k BUDS = true.
(* If the buddy is in Mario's collided list, he is on his list's ring, Mario's object is within 150 of him in x and z, and
   Mario's height is an ordinary one.  True after every detect_object_collisions (it clears the lists, then lists only ring
   members closer than the sum of the radii, at most 137, whose hitboxes overlap in height), and nothing moves either
   object from there to Mario's update in the same frame.  With nobody touched it says nothing. *)
Definition contact_near : Prop := forall pool mo k, a_bud pool mo k -> collided pool mo k ->
  in_ring ge m pool k /\ btw 3534 3834 (v_ox v) = true /\ btw 4510 4810 (v_oz v) = true
  /\ exists b y, Genv.find_symbol ge level_update._gMarioStates = Some b /\ Mem.load Mfloat32 m b M_PY = Some (Vsingle y) /\ btw (-8000) 8000 y = true.
(* The buddy's hitbox radius is not negative (LidHold.placed has the other bound, 100): 50 from the spawn to his first
   update, 100 from then on. *)
Definition bud_rad : Prop := forall b, In b (v_buds v) -> Float32.cmp Cle (fi 0) (b_h b) = true.
(* The buddy (on his ring) is at no cannon's height: he stands near -2738, the nearest heights are -2740 and -2735. *)
Definition bud_y : Prop := forall pool mo k, a_bud pool mo k -> in_ring ge m pool k -> ~ cannon_obj_ok m pool (k * 608).

Lemma touch_coll : bud_y -> forall pool mo k, a_bud pool mo k -> in_ring ge m pool k -> MarioFoot.touched m pool mo k -> collided pool mo k.
Proof. intros Y pool mo k B I [C | C]; [ exact C | destruct (Y pool mo k B I C) ]. Qed.
Lemma c_near : btw 3534 3834 (v_ox v) = true -> btw 4510 4810 (v_oz v) = true -> near (v_ox v) (v_oz v) = true.
Proof. intros X Z. apply near_fin; [ exact (btw_v 3534 3834 _ ltac:(lia) ltac:(lia) X) | exact (btw_v 4510 4810 _ ltac:(lia) ltac:(lia) Z) ]. Qed.

(* the buddies of the view are the slots of the ring *)
Lemma view_buds : rd_view ge m = Some v -> exists pool la bk, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
  /\ Genv.find_symbol ge object_list_processor._gObjectListArray = Some la
  /\ ring_runs ge m pool la 4 BUDS = Some bk /\ OW.all_some (map (rd_bud m pool) bk) = Some (v_buds v)
  /\ fs (gl ge m Mfloat32 level_update._gMarioStates M_PX) = Some (v_sx v) /\ fs (gl ge m Mfloat32 level_update._gMarioStates M_PZ) = Some (v_sz v).
Proof.
  intros H. unfold rd_view in H.
  destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|]; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|]; [ | discriminate H ].
  repeat match type of H with
    | match ring_runs _ _ _ _ _ _ with _ => _ end = _ => fail 1
    | match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate H end.
  destruct (ring_runs ge m pool la 9 OW.LIDS); [ | discriminate H ]. destruct (ring_runs ge m pool la 4 BUDS) as [bk|] eqn:R4; [ | discriminate H ].
  destruct (OW.all_some (map (rd_lid m pool) _)); [ | discriminate H ]. destruct (OW.all_some (map (rd_bud m pool) _)) as [bs|] eqn:L4; [ | discriminate H ].
  injection H as <-. cbn [v_buds v_sx v_sz]. exists pool, la, bk. repeat (split; [ first [ reflexivity | assumption ] | ]). first [ reflexivity | assumption ].
Qed.
Lemma all_some_in : forall (X Y : Type) (f : X -> option Y) l bs, OW.all_some (map f l) = Some bs ->
  length bs = length l /\ forall x, In x l -> exists b, f x = Some b /\ In b bs.
Proof.
  intros X Y f l. induction l as [ | a l IH ]; intros bs H; cbn in H; [ injection H as <-; split; [ reflexivity | intros x [] ] | ].
  destruct (f a) as [b|] eqn:E; [ | discriminate H ]. destruct (OW.all_some (map f l)) as [bl|]; [ | discriminate H ]. injection H as <-.
  destruct (IH bl eq_refl) as (L & I). split; [ cbn; congruence | ]. intros x [-> | J]; [ exists b; split; [ exact E | left; reflexivity ] | ].
  destruct (I x J) as (b' & E' & J'). exists b'. split; [ exact E' | right; exact J' ].
Qed.
Lemma one_bud : rd_view ge m = Some v -> holdv v = true -> forall pool k k', Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  in_ring ge m pool k -> in_ring ge m pool k' -> k' = k.
Proof.
  intros R H pool k k' Sp (la & bk & Sl & B & I) (la' & bk' & Sl' & B' & I').
  destruct (view_buds R) as (p2 & l2 & b2 & S1 & S2 & S3 & S4 & _).
  assert (p2 = pool) by congruence. assert (l2 = la) by congruence. assert (la' = la) by congruence. subst p2 l2 la'.
  assert (b2 = bk) by congruence. assert (bk' = bk) by congruence. subst b2 bk'. apply all_some_in in S4 as (L & _).
  unfold holdv in H. repeat (apply andb_prop in H as (H & ?)).
  match goal with K : (Z.of_nat (length (v_buds v)) <=? 1) = true |- _ => apply Z.leb_le in K; rewrite L in K; rename K into K1 end.
  destruct bk as [ | a [ | c l ] ]; [ destruct I | | cbn in K1; lia ]. destruct I as [<- | []]. destruct I' as [<- | []]. reflexivity.
Qed.
End FACTS.

(* ---- 2. H after the frame in which he touches the buddy ---- *)
Section START.
Variable ge : genv.
Variables (bm : block) (m m' : mem) (km : Z) (v : view).
Hypothesis H : hold ge m.
Hypothesis M : more ge m.
Hypothesis R : rd_view ge m = Some v.
Hypothesis A : apart ge m.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Rk : 0 <= km < OW.NSLOT.
Hypothesis G : gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis Mo : forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ).
Hypothesis F : MarioFoot.MFw ge bm m m'.
Hypothesis W : ffw ge bm m'.
Variables (a st : Z) (sx sz ox oz : float32) (tm : Z).
Hypothesis S : his ge m' a st sx sz ox oz tm.
Hypothesis CN : contact_near ge m v.

(* the frame's end when buddy k0 was touched: he was only pushed, or he talks *)
Inductive run_start (pool : block) (mo : ptrofs) (k0 : Z) : Prop :=
  | rs_push : (forall pool' mo' k, a_bud ge m pool' mo' k -> in_ring ge m pool' k -> same m m' Mint32 pool' (k * OW.OSZ + O_INTST)) ->
      run_quiet ge m' v a st sx sz ox oz tm -> run_start pool mo k0
  | rs_talk : a = A_WAIT -> near sx sz = true -> ox = v_ox v -> oz = v_oz v -> tm = v_time v ->
      isin (v_act v) STOPA = false ->      (* only an idle or walking Mario can talk *)
      Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTST) = Some (Vint TALKED) ->
      (exists b y, Genv.find_symbol ge level_update._gMarioStates = Some b /\ Mem.load Mfloat32 m' b M_PY = Some (Vsingle y) /\ btw (-8000) 8000 y = true) ->
      run_start pool mo k0.
Theorem talk_start : talk v = false -> forall pool mo k0, a_bud ge m pool mo k0 -> collided m pool mo k0 -> run_start pool mo k0 ->
  hold ge m' /\ more ge m'.
Proof using All.
  intros T pool mo k0 B C RS. destruct (CN pool mo k0 B C) as (IR & Bx & Bz & _). pose proof (c_near v Bx Bz) as N.
  pose proof (hold_v ge m v H R) as HV. pose proof (near_unl v HV T N) as NU. destruct RS as [St Q | -> N1 -> -> -> NS St Y].
  - assert (K : HK ge m m') by (apply (mf_hk ge bm m m' km F U Rk G Mo); intros p2 m2 k X1 X2 X3 X4; exact (St p2 m2 k (conj X1 (conj X2 (conj X3 X4))))).
    exact (ema_quietK ge bm m m' km v H M R A U Rk G Mo F W a st sx sz ox oz tm S K T NU Q).
  - pose proof (mf_hk0 ge bm m m' km (MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ F)) U Rk G Mo) as K. destruct B as (Ms & _).
    refine (start_more ge m m' K A TALKED v st sx sz (v_ox v) (v_oz v) _ H M R S T NU NS N1 N Y _).
    + intros p2 m2 k (P2 & _) _ _ _ I2. assert (p2 = pool) as -> by (destruct Ms as (P1 & _); congruence).
      rewrite (one_bud ge m v R HV pool k0 k P2 IR I2). exact St.
    + exact (hgt_after ge bm m m' G F W).
Qed.
End START.

(* ---- 3. the stage facts give text_run's premises ---- *)
Lemma fs_ld : forall v f, fs v = Some f -> v = Some (Vsingle f).
Proof. intros v g H. unfold fs in H. destruct v as [[]|]; try discriminate H. injection H as <-. reflexivity. Qed.
Section STAGE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm pool : block) (k km : Z) (m : mem) (v : view).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis FW : ffw G bm m.
Hypothesis M : more G m.
Hypothesis H : hold G m.
Hypothesis R : rd_view G m = Some v.
Hypothesis SO : sine_ok G m.      (* BuddyFit.sine_tab, from TabDef.TABS *)
Hypothesis GO : gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm 136.
Hypothesis Rm : 0 <= km < OW.NSLOT.
Hypothesis B : a_bud G m pool (Ptrofs.repr (km * 608)) k.
Hypothesis CN : contact_near G m v.
Hypothesis C : collided m pool (Ptrofs.repr (km * 608)) k.
Hypothesis RA : bud_rad v.
Theorem stage_atb : exists y, atb lp bm pool k km (v_sx v) y (v_sz v) m.
Proof using All.
  destruct (CN _ _ _ B C) as (IR & _ & _ & b & y & Sb & Ly & By). rewrite Hbm in Sb. injection Sb as <-. exists y.
  destruct B as ((Sp & g & Sg & Lg) & _).
  destruct (view_buds G m v R) as (p2 & la & bk & S1 & S2 & S3 & S4 & X1 & X2). rewrite Sp in S1. injection S1 as <-.
  destruct IR as (la' & bk' & S2' & S3' & I). rewrite S2 in S2'. injection S2' as <-. rewrite S3 in S3'. injection S3' as <-.
  destruct (proj2 (all_some_in _ _ _ _ _ S4) k I) as (b & Eb & Ib).
  pose proof (hold_v G m v H R) as HV. unfold holdv in HV. repeat (apply andb_prop in HV as (HV & ?)).
  match goal with K : forallb _ (v_buds v) = true |- _ => rewrite forallb_forall in K; specialize (K b Ib) as Pb end.
  apply andb_prop in Pb as (Pb & _). apply andb_prop in Pb as (Pb & _). unfold placed in Pb.
  apply andb_prop in Pb as (Pb & P4). apply andb_prop in Pb as (Pb & _). apply andb_prop in Pb as (P1 & P2).
  destruct M as (v0 & p0 & l0 & b0 & R0 & _ & _ & _ & _ & WO & _ & (bg & bo & oo & r & h & Sg' & Lg' & Lr & Br & _) & _).
  rewrite R in R0. injection R0 as <-. rewrite Sg in Sg'. injection Sg' as <-. rewrite Lg in Lg'. injection Lg' as <- <-.
  assert (UK : u (Ptrofs.repr (km * 608)) = km * 608) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT in Rm; lia).
  rewrite UK in Lr. unfold rd_bud in Eb. cbv zeta in Eb.
  repeat match type of Eb with match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate Eb end. injection Eb as <-. cbn [b_x b_z b_h] in *.
  repeat match goal with K : fs (CM.load _ _ _ _) = Some _ |- _ => apply fs_ld in K; rewrite CM.load_eq in K end.
  unfold gl in X1, X2, GO. rewrite Hbm in X1, X2. rewrite Sg in GO. rewrite CM.load_eq in X1, X2, GO. apply fs_ld in X1, X2.
  split; try assumption.
  - exact (ffw_world lp bm Hbm m FW).
  - exact (strip_quiet lp m v WO).
  - rewrite <- GO. exact Lg.
  - eexists. split; [ eassumption | ]. unfold btw. rewrite P4. pose proof (RA _ Ib) as Q. cbn [b_h] in Q. rewrite Q. reflexivity.
  - exists r. split; assumption.
  - eexists. split; eassumption.
  - eexists. split; eassumption.
Qed.
End STAGE.
