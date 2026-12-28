(* ======================================================================= *)
(* HoldFrame.v -- clause H over one real frame, in the real call order.      *)
(*                              Every step not proved is ONE named Section   *)
(* hypothesis over the real call.                                            *)
(*                                                                          *)
(* WHERE THE PIECES DID NOT FIT (a fact a step needs that nobody gave).      *)
(*  1. holdv_b's platform clause at the entry cannot be re-made at the end   *)
(*     of a frame: nothing keeps box surfaces away from (-67, -16).  Only a  *)
(*     lid still in D0 or just removed needs it, so it is gated (gate).      *)
(*  2. state position = object position is false between the platform move    *)
(*     and Mario's update, and no list walk says that Mario was updated.     *)
(*     Only its gated form is needed (weq), which every other step keeps.    *)
(*  3. ONE INVARIANT PER WALK IS NOT ENOUGH.  LidUpd.upd_run asks a live     *)
(*     lid, but after the first lid of ring 9 is removed the walk's one      *)
(*     invariant no longer says that the next is live: a cursor is needed    *)
(*     (`every lid from here to the end of the ring is live`).               *)
(*     Mario's step asks `entry` for the lids removed in this frame (gent),  *)
(*     true only until his update: update_non_terrain_objects needs one      *)
(*     invariant before ring 0 and another after (ObjLoop.nonterrain_keeps   *)
(*     has a single P).  So ObjPhase.objects_keep (one P) cannot carry H:    *)
(*     uo_hold below walks the body with one predicate per stage (HH).       *)
(*  4. S1 needs "a static surface's object is NULL" (stat0).  obj_w's        *)
(*     surf_obj_ok allows a slot there.                                      *)
(*  5. S1 at the unload needs more than "not free": a named slot is a ring-9 *)
(*     slot that is active or a removed lid (S1).  So a box that removes     *)
(*     itself must have loaded nothing in that frame.                        *)
(*  6. Between frames gMarioPlatform must name a slot in ring 9 (PL).        *)
(*     mplat_lid excludes the lids only; the rest is S1 before the unload.   *)
(*  7. HeightFrame.seg_rest_spec (the labeled render walk) says nothing      *)
(*     of H, so Hrest below follows from no proved fact: it needs a new      *)
(*     conjunct there, i.e. a restated labeled premise.  NOT DONE: ask.      *)
(* RESULTS.  uo_hold: HH Sb goes through the real update_objects;           *)
(* frame_hold: through the frame.  plat_free: gMarioPlatform names no free   *)
(* slot.  s1_free: in the object stage no surface names a free slot.         *)
(* PROVED INSIDE: the unload's effect on H and T1 (unload_hold, from what    *)
(* the unload leaves), the platform read (mplat_hold, LidUnl.mplat_unl), the *)
(* stop bits' use (tsend_hold: ACTIVE goes off while an unlocked lid lives). *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop StepFree RenderAnim RenderKeep ClearKeep PollFlank MidKeep LevelFlank RenderFlank.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUnl SurfMore SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Module LP := LidPlace.
Module OLP := object_list_processor.
Module OP := ObjPhase.
Module SC := surface_collision.

(* ---- 1. the stage facts on a view ---- *)
Definition gate (v : view) : bool :=
  near (v_ox v) (v_oz v) || (entry v && v_unl v && existsb (fun l => d0 v l || gone l) (v_lids v)).
Definition weq (v : view) : bool :=
  implb (gate v) (Float32.cmp Ceq (v_sx v) (v_ox v) && Float32.cmp Ceq (v_sz v) (v_oz v)).
Definition is0 (p : option val) : bool := match p with Some (Vint i) => Int.eq i Int.zero | _ => false end.
Definition platv (v : view) (p : option val) : bool := implb (gate v) (is0 p).
(* a lid removed in this frame, Mario not held: he has not moved yet *)
Definition gent (v : view) : bool := implb (v_unl v && negb (held v) && existsb gone (v_lids v)) (entry v).
Definition nod0 (v : view) : bool := negb (v_unl v) || forallb (fun l => negb (d0 v l)) (v_lids v).
Definition alive (v : view) : bool := forallb live (v_lids v).
(* the shot's clock is behind the lid's: true once a lid has been updated in
   this frame, false again after the camera.  The camera step needs it
   (CamStep.no_lead).  lag: this lid still has to run *)
Definition lag (v : view) (l : lid) : bool :=
  live l && (v_cut v =? PREP) && match lclk l with Some c => c <=? v_ctm v | None => false end.
Definition lead (v : view) : bool := negb (v_unl v) || forallb (fun l => negb (lag v l)) (v_lids v).
Definition late (v : view) (l : lid) : bool := d0 v l || lag v l.
Definition ready (v : view) : bool := nod0 v && lead v.
Definition tsoff (v : view) : bool := negb (v_unl v) || (Z.of_nat (length (v_lids v)) =? 0) || bitoff (v_time v) T_ACT.

Definition with_time (v : view) (t : Z) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := v_obj v; v_rec := v_rec v;
     v_lids := v_lids v; v_buds := v_buds v |}.
(* the view after the unload.  2026-12-26, REPAIRED: v_time and v_buds were
   v's own.  FALSE: the unload ends with gTimeStopState &= ~1, and it frees an
   inactive buddy too (H says nothing of the buddy's activeFlags) *)
Definition drop (v : view) (t : Z) (bs : list bud) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := v_obj v; v_rec := v_rec v;
     v_lids := filter live (v_lids v); v_buds := bs |}.
Definition dok (v : view) (t : Z) (bs : list bud) : Prop :=
  Z.testbit t T_REQ = Z.testbit (v_time v) T_REQ /\ Z.testbit t T_ACT = Z.testbit (v_time v) T_ACT
  /\ incl bs (v_buds v) /\ (length bs <= length (v_buds v))%nat.
(* update_objects' last test: ACTIVE := ENABLED *)
Definition t_end (t : Z) : Z := if Z.testbit t T_REQ then Z.lor t 64 else Z.ldiff t 64.
Lemma t_end_req : forall t, Z.testbit (t_end t) T_REQ = Z.testbit t T_REQ.
Proof.
  intros t. unfold t_end. destruct (Z.testbit t T_REQ) eqn:E; [ rewrite Z.lor_spec, E; reflexivity | ].
  rewrite Z.ldiff_spec, E. reflexivity.
Qed.
Lemma t_end_act : forall t, Z.testbit (t_end t) T_ACT = Z.testbit t T_REQ.
Proof.
  intros t. unfold t_end. destruct (Z.testbit t T_REQ) eqn:E; [ rewrite Z.lor_spec | rewrite Z.ldiff_spec ];
    change (Z.testbit 64 T_ACT) with true; destruct (Z.testbit t T_ACT); reflexivity.
Qed.

Lemma lid_ok_req : forall v l, holdv v = true -> In l (v_lids v) -> v_unl v = true -> Z.testbit (v_time v) T_REQ = false.
Proof.
  intros v l H I U. destruct (held v) eqn:Eh.
  - unfold held in Eh. repeat (apply andb_prop in Eh as [Eh ?]). apply bitoff_f. assumption.
  - pose proof (lid_box v l H I U Eh) as B. unfold box in B. repeat (apply andb_prop in B as [B ?]). exact (bitoff_f _ _ B).
Qed.
Lemma held_drop : forall v t bs, dok v t bs -> held v = true -> held (drop v t bs) = true.
Proof.
  intros v t bs (T1 & T2 & I & _) H. unfold held in *. cbn [v_time v_act v_st v_sx v_sz v_ox v_oz v_buds v_cut v_obj drop].
  repeat (apply andb_prop in H as [H ?]). unfold bitoff in *. rewrite T1.
  assert (Fb : forallb (fun b : bud => (b_a b =? 3) && (b_s b =? 1) && (b_r b =? 1)) bs = true).
  2: { rewrite Fb. repeat match goal with K : ?a = true |- context [ ?a ] => rewrite K end. reflexivity. }
  apply forallb_forall. intros b Ib. match goal with K : forallb _ (v_buds v) = true |- _ => exact (proj1 (forallb_forall _ _) K b (I b Ib)) end.
Qed.
Lemma lid_ok_drop : forall v t bs l, dok v t bs -> lid_ok v l = true -> lid_ok (drop v t bs) l = true.
Proof.
  intros v t bs l D H. pose proof D as (T1 & T2 & _). unfold lid_ok in *. change (v_unl (drop v t bs)) with (v_unl v).
  destruct (v_unl v); [ | exact H ].
  assert (Bx : box (drop v t bs) = box v) by (unfold box, bitoff; cbn [v_time v_ox drop]; rewrite T1, T2; reflexivity).
  unfold d0, d2 in *. change (entry (drop v t bs)) with (entry v). change (cam (drop v t bs)) with (cam v). rewrite Bx.
  apply orb_true_iff in H as [H | H]; apply orb_true_iff; [ left; exact H | right ].
  apply andb_prop in H as [H1 H2]. rewrite (held_drop v t bs D H1). exact H2.
Qed.
Lemma holdv_drop : forall v t bs, dok v t bs -> holdv v = true -> holdv (drop v t bs) = true.
Proof.
  intros v t bs D H. pose proof D as (T1 & T2 & Ib & Lb). unfold holdv in *. repeat (apply andb_prop in H as [H ?]).
  repeat (apply andb_true_intro; split); cbn [v_lids v_time v_buds v_act v_cut drop].
  - exact H.
  - assumption.
  - rewrite T1. assumption.
  - match goal with K : (Z.of_nat _ <=? 1) = true |- _ => apply Z.leb_le in K end. apply Z.leb_le. lia.
  - apply forallb_forall. intros b I. match goal with K : forallb _ (v_buds v) = true |- _ => exact (proj1 (forallb_forall _ _) K b (Ib b I)) end.
  - apply forallb_forall. intros l I. apply filter_In in I as [I _].
    match goal with K : forallb at_start _ = true |- _ => exact (proj1 (forallb_forall _ _) K l I) end.
  - apply forallb_forall. intros l I. apply filter_In in I as [I _]. apply (lid_ok_drop v t bs l D).
    match goal with K : forallb (lid_ok v) _ = true |- _ => exact (proj1 (forallb_forall _ _) K l I) end.
Qed.
Lemma holdv_time : forall v, holdv v = true -> holdv (with_time v (t_end (v_time v))) = true.
Proof.
  intros v H. pose proof (lid_ok_req v) as Q. specialize (fun l => Q l H). unfold holdv in *. repeat (apply andb_prop in H as [H ?]).
  repeat (apply andb_true_intro; split); try assumption; cbn [v_lids v_time v_act v_cut with_time].
  - rewrite t_end_req. assumption.
  - apply forallb_forall. intros l I.
    match goal with K : forallb (lid_ok v) _ = true |- _ => pose proof (proj1 (forallb_forall _ _) K l I) as L end.
    unfold lid_ok in *. cbn [v_unl with_time]. destruct (v_unl v) eqn:U; [ | exact L ].
    pose proof (Q l I eq_refl) as R.
    assert (B : box v = true -> box (with_time v (t_end (v_time v))) = true).
    { unfold box, bitoff. cbn [v_time v_ox with_time]. rewrite t_end_req, t_end_act, R. intros B.
      apply andb_prop in B as [_ B]. rewrite B. reflexivity. }
    assert (Hd : held (with_time v (t_end (v_time v))) = held v).
    { unfold held, bitoff. cbn [v_time v_act v_st v_sx v_sz v_ox v_oz v_buds v_cut v_obj with_time]. rewrite t_end_req. reflexivity. }
    apply orb_true_iff in L as [L | L]; [ apply orb_true_iff in L as [L | L] | ]; apply orb_true_iff; [ left | left | right ].
    + apply orb_true_iff. left. unfold d0 in *. apply andb_prop in L as [L Bx]. rewrite (B Bx), andb_true_r. exact L.
    + apply orb_true_iff. right. apply andb_prop in L as [L Bx]. rewrite L, (B Bx). reflexivity.
    + unfold d2 in *. rewrite Hd. exact L.
Qed.

(* ---- 2. a body with one predicate per component ---- *)
Fixpoint rebuild (l : list statement) : statement :=
  match l with [] => Sskip | [s] => s | s :: r => Ssequence s (rebuild r) end.
Fixpoint lastP (A : mem -> Prop) (l : list (statement * (mem -> Prop))) : mem -> Prop :=
  match l with [] => A | (_, B) :: r => lastP B r end.
Fixpoint chain (ge : genv) (e : env) (A : mem -> Prop) (l : list (statement * (mem -> Prop))) : Prop :=
  match l with [] => True | (s, B) :: r => OP.srel ge e A B s /\ chain ge e B r end.
Lemma chain_run : forall ge e l A, l <> [] -> forallb OP.falls (map fst l) = true -> chain ge e A l ->
  OP.srel ge e A (lastP A l) (rebuild (map fst l)).
Proof.
  intros ge e l. induction l as [| (s, B) r IH]; intros A N F C; [ contradiction N; reflexivity | ].
  cbn [map fst forallb] in F. apply andb_prop in F as [F1 F2]. destruct C as (C1 & C2).
  destruct r as [| (s2, B2) r]; [ exact C1 | ].
  intros le m t le' m' out HA H. cbn [map fst rebuild] in H. inv H.
  - match goal with K1 : exec_stmt _ _ _ _ _ s _ _ _ Out_normal, K2 : exec_stmt _ _ _ _ _ _ _ _ _ out |- _ =>
      exact (IH B ltac:(discriminate) F2 C2 _ _ _ _ _ _ (C1 _ _ _ _ _ _ HA K1) K2) end.
  - exfalso. match goal with K : exec_stmt _ _ _ _ _ s _ _ _ out, Q : out <> Out_normal |- _ => exact (Q (OP.falls_out _ _ _ _ _ _ _ _ _ F1 K)) end.
Qed.

Definition cps : list statement := ObjLoop.comps (fn_body OLP.f_update_objects).
Lemma cps_len : length cps = 27%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma cps_falls : forallb OP.falls cps = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cps_body : fn_body OLP.f_update_objects = rebuild cps.
Proof. vm_compute. reflexivity. Qed.
(* the calls among them *)
Lemma cps_calls : map (fun i => nth i cps Sskip) [5; 6; 9; 11; 12; 14; 16; 18; 20; 23]%nat =
  map OP.call0 [OLP._reset_debug_objectinfo; OLP._stub_debug_5; OLP._clear_dynamic_surfaces; OLP._update_terrain_objects;
    OLP._apply_mario_platform_displacement; OLP._detect_object_collisions; OLP._update_non_terrain_objects;
    OLP._unload_deactivated_objects; OLP._update_mario_platform; OLP._try_print_debug_mario_object_info].
Proof. vm_compute. reflexivity. Qed.

Lemma slot_inj : forall pool j k, OW.slot_v pool j = OW.slot_v pool k -> 0 <= j < OW.NSLOT -> 0 <= k < OW.NSLOT -> j = k.
Proof.
  intros pool j k E Hj Hk. unfold OW.slot_v in E. apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E. cbv beta iota in E. unfold OW.NSLOT, OW.OSZ in *.
  rewrite !Ptrofs.unsigned_repr in E by (rewrite ObjLoop.maxu; lia). lia.
Qed.
Lemma r9_free : forall (rs : list (list Z)) fs k, NoDup (concat rs ++ fs) -> In k (nth 9 rs []) -> In k fs -> False.
Proof.
  intros rs fs k N I F. assert (C : In k (concat rs)).
  { destruct (le_lt_dec (length rs) 9) as [L | L]; [ rewrite nth_overflow in I by lia; destruct I | ].
    apply in_concat. exists (nth 9 rs []). exact (conj (nth_In _ _ L) I). }
  clear I. induction (concat rs) as [| x r IH]; [ destruct C | ]. cbn [app] in N. inv N. destruct C as [-> | C]; [ | exact (IH H2 C) ].
  apply H1. apply in_or_app. right. exact F.
Qed.

(* ---- 3. the stage facts on a memory ---- *)
Section FRAME.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.

Definition r9 (m : mem) (k : Z) : Prop := exists rs, OW.rings m pool la = Some rs /\ In k (nth 9 rs []).
Definition act0 (m : mem) (k : Z) : Prop :=
  exists g, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint g) /\ Z.testbit (Int.signed g) 0 = true.
Definition dead (m : mem) (k : Z) : Prop := exists v l, rd_view G m = Some v /\ In l (v_lids v) /\ l_k l = k /\ live l = false.
Definition nul : val := Vint Int.zero.
(* S1: a slot that a surface names is in ring 9, and active or a removed lid *)
Definition S1 (m : mem) : Prop := forall s x, on_part G m s -> sobj m s = Some x ->
  x = nul \/ exists k, 0 <= k < OW.NSLOT /\ x = OW.slot_v pool k /\ r9 m k /\ (act0 m k \/ dead m k).
(* 2026-12-26, REPAIRED: and a dynamic partition word that is no list head
   (word 1 of a head node, or past the 768 heads) starts no list.  Without it
   Hclear below was FALSE: the clear writes the 768 heads only, and with
   S1 not known at Sb (time stop off) such a word could name any slot *)
Definition hd_cell (z : Z) : Prop := SurfMore.hd_cell z.
(* st0: static surfaces name NULL, and the dynamic word above; sns: static
   lists use only the static nodes (below 2908) and surfaces (below 1352) *)
Definition stat0 (m : mem) : Prop := SurfMore.st0 G m /\ SurfMore.sns G m.
(* gMarioPlatform is NULL or names a slot of ring 9 *)
Definition PL (m : mem) : Prop := gplat G m = Some nul \/ exists k, 0 <= k < OW.NSLOT /\ gplat G m = Some (OW.slot_v pool k) /\ r9 m k.
Definition VW (m : mem) (P : view -> bool) : Prop := exists v, rd_view G m = Some v /\ P v = true.
Definition req (m : mem) : Prop := VW m (fun v => bitoff (v_time v) T_REQ).

(* the stages: before the clear; after it; after the terrain lists; after the
   platform move (before Mario); after the non-terrain lists; after the
   unload; after the platform read; the end *)
Inductive stg : Type := Sb | Sc | St | Sn0 | Sn1 | Su | Sp | Se.
(* pins: gCurrSaveFileNum is 1..4 (LidView.sav_ok asks it; nobody in the
   frame writes it), and CAM_MOVE_INIT_CAMERA is clear or no cutscene is on
   (CamStep.Hcam asks it).  Of the open rows only Hnonterrain asks more by it:
   Mario's camera calls (set_camera_mode, ..) must not set that bit *)
Definition core (c : Z) (m : mem) : Prop := LP.holdp G m /\ stat0 m /\ SavePin.pins c G m.
(* the boundary, but for S1 *)
Definition bdy (m : mem) : Prop := VW m (fun v => alive v && platv v (gplat G m) && weq v) /\ PL m.
(* the unload from m0: what is left in m *)
Definition UNL (m0 m : mem) : Prop := exists bf fd vargs t m1 vr,
  Genv.find_symbol G OLP._unload_deactivated_objects = Some bf /\ Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd
  /\ @ClearKeep.Pc lp bm bc oc0 SafeB ClearKeep.pf_off m0 /\ eval_funcall function_entry2 G m0 fd vargs t m1 vr
  /\ LidUnl.FK G pool m1 m.
(* his height at the entry, by stage: SavePin.Y_ENT until his update *)
Definition thr (i : stg) : Z := match i with Sb | Sc | St | Sn0 => SavePin.Y_ENT | _ => SavePin.Y_FL end.
Definition HH (i : stg) (m : mem) : Prop := core (thr i) m /\
  match i with
  | Sb => bdy m /\ VW m tsoff /\ (S1 m \/ OW.tsa G m = false)
  (* outside a time stop the lists are the static level's: no surface names a slot *)
  | Sc => bdy m /\ VW m tsoff /\ S1 m /\ (OW.tsa G m = false -> SurfMore.LST G m)
  | St => VW m (fun v => platv v (gplat G m) && weq v && gent v && nod0 v && lead v) /\ PL m /\ S1 m
  | Sn0 => VW m (fun v => weq v && gent v && nod0 v && lead v) /\ S1 m
  | Sn1 => VW m (fun v => weq v && nod0 v && lead v) /\ S1 m
  | Su => VW m (fun v => alive v && weq v && nod0 v && lead v) /\ (S1 m \/ req m)
          /\ exists m0, UNL m0 m /\ core SavePin.Y_FL m0 /\ S1 m0 /\ (forall k, r9 m0 k -> act0 m0 k -> r9 m k)
             /\ (forall s, on_part G m s -> on_part G m0 s /\ sobj m s = sobj m0 s)
  | Sp => bdy m /\ (S1 m \/ req m) /\ VW m ready
  | Se => bdy m /\ VW m tsoff /\ (S1 m \/ OW.tsa G m = false) /\ VW m ready
  end.
(* the frame boundary does not ask ready: the lids' update makes it again *)
(* and no lid of an unlocked level is left with him at the entry then, so
   his height there (Y_ENT) is asked of nobody *)
Lemma low_none : forall v, holdv v = true -> alive v = true -> ready v = true -> SavePin.low_at v = false.
Proof.
  intros v H Al Rd. destruct (SavePin.low_at v) eqn:A; [ | reflexivity ]. unfold SavePin.low_at in A. apply andb_prop in A as (A & N). apply andb_prop in A as (En & Un).
  destruct (v_lids v) as [| l r] eqn:Ls; [ discriminate N | ]. assert (I : In l (v_lids v)) by (rewrite Ls; left; reflexivity).
  pose proof (holdv_lid v l H I) as K. unfold lid_ok in K. rewrite Un in K.
  assert (Hn : held v = false) by (unfold held; unfold entry in En; apply andb_prop in En as [En _]; apply andb_prop in En as [En _]; apply Z.eqb_eq in En; rewrite En; reflexivity).
  unfold d2 in K. rewrite Hn in K. cbn [andb] in K. rewrite orb_false_r in K.
  unfold ready, nod0 in Rd. rewrite Un in Rd. cbn [negb orb] in Rd. apply andb_prop in Rd as (Rd & _).
  pose proof (proj1 (forallb_forall _ _) Rd l I) as R1. cbv beta in R1. apply negb_true_iff in R1. rewrite R1 in K. cbn [orb] in K.
  apply andb_prop in K as (K & _). apply gone_live in K. pose proof (proj1 (forallb_forall _ _) Al l I) as L1. rewrite K in L1. discriminate L1.
Qed.
Lemma se_sb : forall m, HH Se m -> HH Sb m.
Proof.
  intros m ((Ho & St & (P1 & P2 & _ & P4)) & B & C & D' & (w & W & R)). pose proof Ho as ((_ & v & p & V & _ & Hv & _) & _).
  split; [ | exact (conj B (conj C D')) ]. destruct B as ((v1 & V1 & B1) & _). rewrite V in V1, W. injection V1 as <-. injection W as <-.
  apply andb_prop in B1 as [B1 _]. apply andb_prop in B1 as [Al _].
  split; [ exact Ho | split; [ exact St | split; [ exact P1 | split; [ exact P2 | split; [ | exact P4 ] ] ] ] ].
  apply SavePin.low_void. intros w W. rewrite V in W. injection W as <-. exact (low_none v Hv Al R).
Qed.
(* the spine's half: A with gMarioPlatform's fact, An without *)
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Definition AA (i : stg) (m : mem) : Prop :=
  match i with Sc => A m /\ OW.post_clear G m | Sn0 | Sn1 | Su => An m | _ => A m end.

(* where each of the 27 components leaves the frame *)
Definition ends : list stg := [Sb; Sb; Sb; Sb; Sb; Sb; Sb; Sb; Sb; Sc; Sc; St; Sn0; Sn0; Sn0; Sn0; Sn1; Sn1; Su; Su; Sp; Sp; Sp; Sp; Se; Se; Se].
Definition tab (Q : stg -> mem -> Prop) : list (statement * (mem -> Prop)) := map (fun n => (nth n cps Sskip, Q (nth n ends Se))) (seq 0 27).

(* ---- 4. THE STEPS, H's half.  Each may use the spine's half ---- *)
Definition step (i j : stg) (f : ident) : Prop := OP.call_rel G (fun m => AA i m /\ HH i m) (HH j) f.
Hypothesis Hclear : step Sb Sc OLP._clear_dynamic_surfaces.
(* ring 11 (coin formations), then ring 9: the lids (LidUpd.upd_hold), the
   boxes (BoxEntry.box_hold_ow), coin formations.  The walk needs a cursor (header, 3).
   PROVED: HoldWalk.terrain_hold, given HeightFrame.Hobj_step_terrain (its Hterow) *)
(* it knows the stage: the red coins are all active but at Sn1 (NonTerWalk.rls) *)
Variable EX : stg -> mem -> Prop.
Definition X5 (i : stg) (m : mem) : Prop := HH i m /\ EX i m.
Hypothesis Hterrain : OP.call_rel G (fun m => AA Sc m /\ X5 Sc m) (HH St) OLP._update_terrain_objects.
(* gate -> gMarioPlatform = NULL; and it moves only gMarioStates *)
Hypothesis Hplatform : step St Sn0 OLP._apply_mario_platform_displacement.
Hypothesis Hcollisions : step Sn0 Sn0 OLP._detect_object_collisions.
(* rings 10, 0, 5, 4, 2, 6, 8, 12: Mario and the buddy (others do them), and
   the objects that are neither (OtherKeep.hold_same, SpawnHold.spawn_hold) *)
(* Sn1 asks nod0 and lead: a lid unlocked in this walk (the buddy) must find
   the prepare-cannon shot not on yet *)
(* EX: what the walk needs beside HH and gives back (NonTerWalk.H5's other
   four: HoldMore.more, bplace, buddy_env, lists_ok; HoldAll fills it) *)
(* CB: what the detection leaves for Mario's update (CollBud.coll_bud): made
   by component 14, kept by 15 (the frame block), used by 16 *)
Variable CB : mem -> Prop.
Hypothesis Hcb14 : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m) CB OLP._detect_object_collisions.
Hypothesis Hcb15 : forall b, (Ple (Genv.genv_next G) b /\ ~ SafeB b) ->
  OP.srel G (OP.uo_env b) (fun m => (AA Sn0 m /\ OP.nrv G b m) /\ X5 Sn0 m /\ CB m) CB (nth 15 cps Sskip).
Hypothesis Hnonterrain : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (X5 Sn1) OLP._update_non_terrain_objects.
(* the unload: only what it leaves; H after it is proved below *)
Hypothesis Hunload : forall bf fd m0 vargs t m vr v,
  Genv.find_symbol G OLP._unload_deactivated_objects = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  An m0 -> HH Sn1 m0 -> rd_view G m0 = Some v -> eval_funcall function_entry2 G m0 fd vargs t m vr ->
  (exists t1 bs, dok v t1 bs /\ rd_view G m = Some (drop v t1 bs)) /\ LP.places G m /\ ds G m /\ (forall k, off_box G pool m0 k -> off_box G pool m k)
  /\ (forall k, r9 m0 k -> act0 m0 k -> r9 m k /\ act0 m k)
  /\ (forall s, on_part G m s -> on_part G m0 s /\ sobj m s = sobj m0 s) /\ stat0 m /\ SavePin.pins SavePin.Y_FL G m.
(* update_mario_platform writes gMarioPlatform only: NULL or the object of a
   surface; beside the buddy it is NULL (LidPlat: ds) *)
Hypothesis Hmplat : forall bf fd m vargs t m' vr v,
  Genv.find_symbol G OLP._update_mario_platform = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  An m -> core SavePin.Y_FL m -> rd_view G m = Some v -> eval_funcall function_entry2 G m fd vargs t m' vr ->
  core SavePin.Y_FL m' /\ rd_view G m' = Some v /\ (S1 m -> S1 m') /\ (forall k, r9 m k -> r9 m' k)
  /\ (gplat G m' = Some nul \/ exists s x, on_part G m s /\ sobj m s = Some x /\ gplat G m' = Some x)
  /\ (near (v_ox v) (v_oz v) = true -> gplat G m' = Some nul).
Hypothesis Hdebug : step Sb Sb OLP._reset_debug_objectinfo /\ step Sb Sb OLP._stub_debug_5
  /\ step Sp Sp OLP._try_print_debug_mario_object_info.

(* 4b. the body's own stores and the clock calls, by component.  0, 8, 10, 13,
   15, 17, 19, 21, 22: the frame block only; 1: gTimeStopState's bit 5; 2-4,
   7, 25, 26: globals H does not read *)
Definition small : list nat := [0; 1; 2; 3; 4; 7; 8; 10; 13; 15; 17; 19; 21; 22; 25; 26]%nat.
Definition fro (n : nat) : stg := match n with O => Sb | S k => nth k ends Se end.
Definition fblk (b : block) : Prop := Ple (Genv.genv_next G) b /\ ~ SafeB b.
Hypothesis Hstores : forall b n, fblk b -> In n small ->
  OP.srel G (OP.uo_env b) (fun m => (AA (fro n) m /\ OP.nrv G b m) /\ HH (fro n) m) (HH (nth n ends Se)) (nth n cps Sskip).
(* 24: ACTIVE := ENABLED *)
Hypothesis Htsend : forall b le m t le' m' out v, fblk b -> A m -> HH Sp m -> rd_view G m = Some v ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (nth 24 cps Sskip) t le' m' out ->
  rd_view G m' = Some (with_time v (t_end (v_time v))) /\ OW.tsa G m' = Z.testbit (t_end (v_time v)) T_ACT /\ gplat G m' = gplat G m
  /\ LP.places G m' /\ ds G m' /\ (forall k, off_box G pool m k -> off_box G pool m' k) /\ (stat0 m' /\ SavePin.pins SavePin.Y_FL G m')
  /\ (forall k, r9 m k -> r9 m' k) /\ (forall k, act0 m k -> act0 m' k)
  /\ (forall s, on_part G m' s -> on_part G m s /\ sobj m' s = sobj m s).
(* a private frame block's alloc, stores and free do not show *)
(* EX through the other 26 components *)
Hypothesis Hex : forall b j, fblk b -> (j < 27)%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (fro j) m /\ OP.nrv G b m) /\ X5 (fro j) m) (EX (nth j ends Se)) (nth j cps Sskip).
Hypothesis Hexb : forall i b m m', fblk b -> A m -> EX i m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> EX i m'.
Hypothesis Hblind : forall b m m' i, fblk b -> A m -> HH i m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> HH i m'.
Hypothesis Hablind : forall b m m', fblk b -> A m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> A m'.
(* the spine's half, the rows of ObjPhase.uo_keeps, piece by piece; the two
   walks over the object lists come from the joint induction instead: their
   step rows assume S1 (and PL), which the spine alone does not carry *)
Hypothesis Hspine : forall b j, fblk b -> (j < 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => AA (fro j) m /\ OP.nrv G b m) (fun m => AA (nth j ends Se) m /\ OP.nrv G b m) (nth j cps Sskip).
Hypothesis Hsp_ter : OP.call_rel G (fun m => AA Sc m /\ X5 Sc m) (AA St) OLP._update_terrain_objects.
Hypothesis Hsp_nt : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (AA Sn1) OLP._update_non_terrain_objects.
Hypothesis Hfresh : forall m m1 b, A m -> Mem.alloc m 0 240 = (m1, b) -> fblk b /\ OP.noref G b m /\ OP.noref G b m1 /\ A m1.

Lemma mp_fun : forall b fd, Genv.find_symbol G OLP._update_mario_platform = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal platform_displacement.f_update_mario_platform.
Proof.
  intros b fd S F. apply (OP.fun_of lp platform_displacement.prog platform_displacement._update_mario_platform _ (linked12_LO_platform_displacement lp H12) eq_refl b fd S F).
Qed.

(* ---- 5. the two steps that are proved here ---- *)
Lemma gate_drop : forall v t bs, dok v t bs -> gate (drop v t bs) = true -> gate v = true.
Proof.
  intros v t bs (T1 & T2 & _) H. unfold gate in *. cbn [v_ox v_oz v_unl v_lids drop] in H. apply orb_true_iff in H as [H | H]; apply orb_true_iff; [ left; exact H | right ].
  apply andb_prop in H as [H1 H2]. change (entry (drop v t bs)) with (entry v) in H1. rewrite H1. cbn [andb].
  apply existsb_exists in H2 as (l & I & X). apply existsb_exists. exists l. apply filter_In in I as [I _]. split; [ exact I | ].
  unfold d0, box, bitoff in *. cbn [v_time v_ox drop] in X. rewrite T1, T2 in X. exact X.
Qed.
Lemma lead_drop : forall v t bs, lead v = true -> lead (drop v t bs) = true.
Proof.
  intros v t bs H. unfold lead in *. change (v_unl (drop v t bs)) with (v_unl v). destruct (v_unl v); [ cbn [negb orb] in * | reflexivity ].
  apply forallb_forall. intros l I. apply filter_In in I as [I _]. exact (proj1 (forallb_forall _ _) H l I).
Qed.
Lemma an_ow : forall m, An m -> OW.obj_w G bm m.
Proof. intros m H. exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma an_pc : forall m, An m -> @ClearKeep.Pc lp bm bc oc0 SafeB ClearKeep.pf_off m.
Proof. intros m (a & b & c & d & _ & e). exact (conj a (conj b (conj c (conj d e)))). Qed.

Lemma unload_hold : step Sn1 Su OLP._unload_deactivated_objects.
Proof.
  intros bf fd m0 vargs t m vr S F (HA & HB) E. pose proof HB as HB0. destruct HB as (Hc & (v & V & W) & Hs). cbn [AA] in HA.
  destruct (Hunload bf fd m0 vargs t m vr v S F HA HB0 V E) as ((t1 & bs & Dk & V') & P' & D' & O' & R' & Q' & T'). set (w := drop v t1 bs) in *. pose proof Dk as (T1 & T2 & _).
  pose proof Hc as ((Hh & _) & _). pose proof Hh as (_ & v1 & pl & V1 & Sp1 & Hv & Of). rewrite V in V1. injection V1 as <-.
  rewrite Hp in Sp1. injection Sp1 as <-. apply andb_prop in W as [W Ld]. apply andb_prop in W as [W N].
  assert (AL : alive w = true).
  { apply forallb_forall. intros l I. apply filter_In in I as [_ I]. exact I. }
  split; [ split; [ split; [ | exact P' ] | exact T' ] | split; [ | split ] ].
  - split; [ exact D' | ]. exists w, pool. split; [ exact V' | split; [ exact Hp | split; [ exact (holdv_drop v t1 bs Dk Hv) | ] ] ].
    intros l I U Hd. apply filter_In in I as [I _]. refine (O' _ (Of l I U _)). destruct (held v) eqn:Eh; [ | reflexivity ].
    unfold w in Hd. rewrite (held_drop v t1 bs Dk Eh) in Hd. discriminate Hd.
  - exists w. split; [ exact V' | ]. rewrite AL, (lead_drop v t1 bs Ld : lead w = true), andb_true_r. cbn [andb]. apply andb_true_intro. split.
    + unfold weq in *. destruct (gate w) eqn:Ga; [ | reflexivity ]. rewrite (gate_drop v t1 bs Dk Ga) in W. exact W.
    + unfold nod0 in *. change (v_unl w) with (v_unl v). destruct (v_unl v); [ | reflexivity ]. cbn [negb orb] in *.
      apply forallb_forall. intros l I. apply filter_In in I as [I _]. pose proof (proj1 (forallb_forall _ _) N l I) as N1. cbv beta in N1.
      unfold d0, box, bitoff in *. change (v_time w) with t1. rewrite T1, T2. exact N1.
  - destruct (alive v) eqn:Al.
    + left. intros s x Os Ox. destruct (Q' s Os) as (Os0 & Es). rewrite Es in Ox. destruct (Hs s x Os0 Ox) as [-> | (k & Hk & -> & Rk & [Ak | (v2 & l & V2 & I & _ & Dl)])];
        [ left; reflexivity | right; exists k; destruct (R' k Rk Ak); auto 6 | ].
      rewrite V in V2. injection V2 as <-. rewrite (proj1 (forallb_forall _ _) Al l I) in Dl. discriminate Dl.
    + right. exists w. split; [ exact V' | ].
      assert (X : exists l, In l (v_lids v) /\ live l = false).
      { unfold alive in Al. clear -Al. induction (v_lids v) as [| l r IH]; [ discriminate Al | ]. cbn [forallb] in Al. destruct (live l) eqn:L.
        - destruct (IH Al) as (l' & I & D). exists l'. split; [ right; exact I | exact D ].
        - exists l. split; [ left; reflexivity | exact L ]. }
      destruct X as (l & I & D). unfold bitoff. change (v_time w) with t1. rewrite T1, (hold_T1 G m0 v l Hh V I D). reflexivity.
  - exists m0. split; [ exists bf, fd, vargs, t, m, vr | split; [ exact Hc | split; [ exact Hs | split; [ intros k Rk Ak; exact (proj1 (R' k Rk Ak)) | exact Q' ] ] ] ].
    exact (conj S (conj F (conj (an_pc _ HA) (conj E (LidUnl.FK_refl _ _ _))))).
Qed.

Lemma mplat_hold : step Su Sp OLP._update_mario_platform.
Proof.
  intros bf fd m vargs t m' vr S F (HA & Hc & (v & V & W) & HS & (m0 & U & Hc0 & Hs0 & R0 & Q0)) E. cbn [AA] in HA.
  destruct (Hmplat bf fd m vargs t m' vr v S F HA Hc V E) as (Hc' & V' & S' & R' & Pn & Nr).
  apply andb_prop in W as [W Ld]. apply andb_prop in W as [W N]. apply andb_prop in W as [Al W].
  split; [ exact Hc' | split; [ split | split ] ].
  - exists v. split; [ exact V' | ]. rewrite Al, W, andb_true_r. cbn [andb]. unfold platv. destruct (gate v) eqn:Ga; [ | reflexivity ].
    cbn [implb]. unfold gate in Ga. apply orb_true_iff in Ga as [Ga | Ga]; [ rewrite (Nr Ga); reflexivity | exfalso ].
    apply andb_prop in Ga as [Ga X]. apply andb_prop in Ga as [_ Un]. apply existsb_exists in X as (l & I & X).
    unfold nod0 in N. rewrite Un in N. cbn [negb orb] in N. pose proof (proj1 (forallb_forall _ _) N l I) as N1. cbv beta in N1.
    pose proof (proj1 (forallb_forall _ _) Al l I) as L1. apply negb_true_iff in N1. rewrite N1 in X. cbn [orb] in X.
    rewrite (gone_live l X) in L1. discriminate L1.
  - destruct Pn as [Pn | (s & x & Os & Pn & Gx)]; [ left; exact Pn | ]. destruct (Q0 s Os) as (Os0 & Es).
    rewrite Es in Pn. destruct (Hs0 s x Os0 Pn) as [-> | (k & Hk & -> & Rk & AD)]; [ left; exact Gx | ].
    right. exists k. split; [ exact Hk | split; [ exact Gx | ] ]. destruct AD as [Ak | (v0 & l & V0 & I & <- & Dl)]; [ exact (R' k (R0 k Rk Ak)) | exfalso ].
    destruct U as (bu & fu & vu & tu & m1 & vru & Su1 & Fu & Pu & Eu & Ku). rewrite (mp_fun bf fd S F) in E.
    pose proof (OP.funcall_nil_args G m platform_displacement.f_update_mario_platform vargs t m' vr eq_refl E) as Va. subst vargs.
    unfold gplat, gl in Gx. destruct (Genv.find_symbol G platform_displacement._gMarioPlatform) as [bgp|] eqn:Sg; [ | discriminate Gx ].
    rewrite CM.load_eq in Gx.
    exact (LidUnl.mplat_unl lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool Hp bu fu m0 vu tu m1 vru m t m' vr v0 l
             Su1 Fu Pu Eu Ku (an_ow _ HA) E (proj1 (proj1 Hc0)) V0 I Dl bgp Sg Gx).
  - destruct HS as [HS | (v2 & V2 & Rq)]; [ left; exact (S' HS) | right ]. rewrite V in V2. injection V2 as <-. exists v. exact (conj V' Rq).
  - exists v. split; [ exact V' | ]. unfold ready. rewrite N, Ld. reflexivity.
Qed.

Lemma tsend_hold : forall b le m t le' m' out, fblk b -> A m -> HH Sp m ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (nth 24 cps Sskip) t le' m' out -> HH Se m'.
Proof.
  intros b le m t le' m' out Fb HA HB E. pose proof HB as (((Hh & Pl) & St) & ((v & V & W) & HP) & HS & (vr & Vr & Rd)).
  rewrite V in Vr. injection Vr as <-.
  destruct (Htsend b le m t le' m' out v Fb HA HB V E) as (V' & Ts & Gp & P' & D' & O' & T' & R' & A' & Q').
  destruct Hh as (Hd & v1 & pl & V1 & Sp1 & Hv & Of). rewrite V in V1. injection V1 as <-. rewrite Hp in Sp1. injection Sp1 as <-.
  set (w := with_time v (t_end (v_time v))) in *. apply andb_prop in W as [W We]. apply andb_prop in W as [Al Pv].
  assert (D0w : forall l, In l (v_lids v) -> v_unl v = true -> d0 w l = true -> d0 v l = true).
  { intros l I Un X. unfold d0 in X |- *. repeat (apply andb_prop in X as [X ?]). change (entry w) with (entry v) in *.
    repeat match goal with K : ?a = true |- context [ ?a ] => rewrite K end.
    assert (Hn : held v = false) by (unfold held; match goal with K : entry v = true |- _ => unfold entry in K; apply andb_prop in K as [K _]; apply andb_prop in K as [K _]; apply Z.eqb_eq in K; rewrite K; reflexivity end).
    rewrite (lid_box v l Hv I Un Hn). reflexivity. }
  assert (Gw : gate w = true -> gate v = true).
  { unfold gate. change (v_ox w) with (v_ox v). change (v_oz w) with (v_oz v). intros Ga. apply orb_true_iff in Ga as [Ga | Ga]; apply orb_true_iff; [ left; exact Ga | right ].
    apply andb_prop in Ga as [Ga X]. change (entry w) with (entry v) in Ga. change (v_unl w) with (v_unl v) in Ga. rewrite Ga. cbn [andb].
    apply andb_prop in Ga as [_ Un]. apply existsb_exists in X as (l & I & X). change (v_lids w) with (v_lids v) in I. apply existsb_exists. exists l. split; [ exact I | ].
    apply orb_true_iff in X as [X | X]; [ rewrite (D0w l I Un X); reflexivity | rewrite X; apply orb_true_r ]. }
  assert (HS' : S1 m \/ req m) by exact HS.
  assert (S1' : S1 m -> S1 m').
  { intros H s x Os Ox. destruct (Q' s Os) as (Os0 & Es). rewrite Es in Ox. destruct (H s x Os0 Ox) as [-> | (k & Hk & -> & Rk & Ad)]; [ left; reflexivity | right ].
    exists k. split; [ exact Hk | split; [ reflexivity | split; [ exact (R' k Rk) | ] ] ]. destruct Ad as [Ak | (v2 & l & V2 & I & El & Dl)]; [ left; exact (A' k Ak) | right ].
    rewrite V in V2. injection V2 as <-. exists w, l. exact (conj V' (conj I (conj El Dl))). }
  split; [ split; [ split; [ | exact P' ] | exact T' ] | split; [ split | split; [ | split ] ] ].
  - split; [ exact D' | ]. exists w, pool. split; [ exact V' | split; [ exact Hp | split; [ exact (holdv_time v Hv) | ] ] ].
    intros l I U Hh. apply O'. apply (Of l I U). revert Hh. unfold held, bitoff, w. cbn [v_time v_act v_st v_sx v_sz v_ox v_oz v_buds v_cut v_obj with_time].
    rewrite t_end_req. exact (fun x => x).
  - exists w. split; [ exact V' | ]. rewrite Gp. change (alive w) with (alive v). rewrite Al. cbn [andb]. unfold platv, weq in *.
    destruct (gate w) eqn:Ga; [ | reflexivity ]. rewrite (Gw eq_refl) in Pv, We. cbn [implb] in *. rewrite Pv. exact We.
  - destruct HP as [HP | (k & Hk & HP & Rk)]; [ left; rewrite Gp; exact HP | right; exists k; rewrite Gp; exact (conj Hk (conj HP (R' k Rk))) ].
  - exists w. split; [ exact V' | ]. unfold tsoff. change (v_unl w) with (v_unl v). change (v_lids w) with (v_lids v). destruct (v_unl v) eqn:Un; [ | reflexivity ].
    destruct (v_lids v) as [| l r] eqn:Ls; [ reflexivity | ]. apply orb_true_iff. right. unfold bitoff. change (v_time w) with (t_end (v_time v)).
    rewrite t_end_act, (lid_ok_req v l Hv ltac:(rewrite Ls; left; reflexivity) Un). reflexivity.
  - destruct HS' as [H | (v2 & V2 & Rq)]; [ left; exact (S1' H) | right ]. rewrite V in V2. injection V2 as <-. rewrite Ts, t_end_act. exact (bitoff_f _ _ Rq).
  - exists w. split; [ exact V' | ]. unfold ready in *. apply andb_prop in Rd as [N Ld]. change (lead w) with (lead v). rewrite Ld, andb_true_r.
    unfold nod0 in *. change (v_unl w) with (v_unl v). change (v_lids w) with (v_lids v). destruct (v_unl v) eqn:Un; [ cbn [negb orb] in * | reflexivity ].
    apply forallb_forall. intros l I. pose proof (proj1 (forallb_forall _ _) N l I) as N1. cbv beta in N1. apply negb_true_iff in N1.
    destruct (d0 w l) eqn:D; [ rewrite (D0w l I eq_refl D) in N1; discriminate N1 | reflexivity ].
Qed.

(* ---- 6. the body ---- *)
Lemma cps_nth : cps = map (fun n => nth n cps Sskip) (seq 0 27).
Proof. vm_compute. reflexivity. Qed.
Lemma tab_fst : forall Q, map fst (tab Q) = cps.
Proof. intros Q. unfold tab. rewrite map_map. cbn [fst]. symmetry. exact cps_nth. Qed.
(* the spine's half rides along *)
Lemma chain_and : forall e (X : stg -> mem -> Prop) (Y : nat -> mem -> Prop) k n,
  (forall j, (n <= j < n + k)%nat -> OP.srel G e (fun m => X (fro j) m /\ Y j m) (Y (S j)) (nth j cps Sskip)) ->
  chain G e (X (fro n)) (map (fun j => (nth j cps Sskip, X (nth j ends Se))) (seq n k)) ->
  chain G e (fun m => X (fro n) m /\ Y n m) (map (fun j => (nth j cps Sskip, fun m => X (nth j ends Se) m /\ Y (S j) m)) (seq n k)).
Proof.
  intros e X Y k. induction k as [| k IH]; intros n S C; [ exact I | ]. cbn [seq map chain] in *. destruct C as (C1 & C2). split.
  - intros le m t le' m' out (Hx & Hy) E. exact (conj (C1 _ _ _ _ _ _ Hx E) (S n ltac:(lia) _ _ _ _ _ _ (conj Hx Hy) E)).
  - exact (IH (Datatypes.S n) (fun j Hj => S j ltac:(lia)) C2).
Qed.
Lemma call_srel : forall b i j f, In f OP.uo_callees -> step i j f ->
  OP.srel G (OP.uo_env b) (fun m => (AA i m /\ OP.nrv G b m) /\ HH i m) (HH j) (OP.call0 f).
Proof.
  intros b i j f If S. apply OP.srel_call; [ reflexivity | | ].
  - unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros ->.
    pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees _ If) as N. cbv beta in N. rewrite Pos.eqb_refl in N. discriminate N.
  - intros bf fd m vargs t m' vr Sf Ff ((Ha & _) & Hh) E. exact (S bf fd m vargs t m' vr Sf Ff (conj Ha Hh) E).
Qed.
Lemma cnth : forall i n f, nth_error [5; 6; 9; 11; 12; 14; 16; 18; 20; 23]%nat i = Some n ->
  nth_error [OLP._reset_debug_objectinfo; OLP._stub_debug_5; OLP._clear_dynamic_surfaces; OLP._update_terrain_objects;
    OLP._apply_mario_platform_displacement; OLP._detect_object_collisions; OLP._update_non_terrain_objects;
    OLP._unload_deactivated_objects; OLP._update_mario_platform; OLP._try_print_debug_mario_object_info] i = Some f -> nth n cps Sskip = OP.call0 f.
Proof.
  intros i n f N F. pose proof (f_equal (fun l => nth_error l i) cps_calls) as E. cbv beta in E.
  rewrite (map_nth_error _ _ _ N), (map_nth_error _ _ _ F) in E. injection E as E. exact E.
Qed.
Ltac byn n j I := lazymatch n with
  | O => exfalso; lia
  | S ?k => destruct j as [| j]; [ try (exfalso; apply I; vm_compute; tauto) | byn k j I ] end.
Lemma piece : forall b j, fblk b -> (0 <= j < 0 + 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (fro j) m /\ OP.nrv G b m) /\ HH (fro j) m) (HH (nth j ends Se)) (nth j cps Sskip).
Proof.
  intros b j Fb Hj N11 N16. destruct Hdebug as (D1 & D2 & D3).
  assert (U : forall f, existsb (Pos.eqb f) OP.uo_callees = true -> In f OP.uo_callees) by (intros f; exact (OP.existsb_in f _)).
  assert (C : forall i n f a c, nth_error [5; 6; 9; 11; 12; 14; 16; 18; 20; 23]%nat i = Some n ->
    nth_error [OLP._reset_debug_objectinfo; OLP._stub_debug_5; OLP._clear_dynamic_surfaces; OLP._update_terrain_objects;
      OLP._apply_mario_platform_displacement; OLP._detect_object_collisions; OLP._update_non_terrain_objects;
      OLP._unload_deactivated_objects; OLP._update_mario_platform; OLP._try_print_debug_mario_object_info] i = Some f ->
    existsb (Pos.eqb f) OP.uo_callees = true -> step a c f ->
    OP.srel G (OP.uo_env b) (fun m => (AA a m /\ OP.nrv G b m) /\ HH a m) (HH c) (nth n cps Sskip)).
  { intros i n f a c N F Uf S. rewrite (cnth i n f N F). exact (call_srel b a c f (U f Uf) S). }
  destruct (in_dec Nat.eq_dec j small) as [I | I]; [ exact (Hstores b j Fb I) | ].
  byn 27%nat j I; clear I.
  - exact (C 0%nat _ _ Sb Sb eq_refl eq_refl eq_refl D1).
  - exact (C 1%nat _ _ Sb Sb eq_refl eq_refl eq_refl D2).
  - exact (C 2%nat _ _ Sb Sc eq_refl eq_refl eq_refl Hclear).
  - exact (C 4%nat _ _ St Sn0 eq_refl eq_refl eq_refl Hplatform).
  - exact (C 5%nat _ _ Sn0 Sn0 eq_refl eq_refl eq_refl Hcollisions).
  - exact (C 7%nat _ _ Sn1 Su eq_refl eq_refl eq_refl unload_hold).
  - exact (C 8%nat _ _ Su Sp eq_refl eq_refl eq_refl mplat_hold).
  - exact (C 9%nat _ _ Sp Sp eq_refl eq_refl eq_refl D3).
  - intros le m t le' m' out ((Ha & _) & Hh) E. exact (tsend_hold b le m t le' m' out Fb Ha Hh E).
Qed.

(* X5 before component j, and CB between the detection and the non-terrain walk *)
Definition Y5 (j : nat) (m : mem) : Prop := X5 (fro j) m /\ (j = 15%nat \/ j = 16%nat -> CB m).
Lemma piece5a : forall b j, fblk b -> (0 <= j < 0 + 27)%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (fro j) m /\ OP.nrv G b m) /\ X5 (fro j) m /\ (j = 16%nat -> CB m)) (X5 (nth j ends Se)) (nth j cps Sskip).
Proof.
  intros b j Fb Hj. destruct (Nat.eq_dec j 16) as [-> | N].
  - rewrite (cnth 6%nat 16%nat OLP._update_non_terrain_objects eq_refl eq_refl). apply OP.srel_call; [ reflexivity | | ].
    + unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros E.
      pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees OLP._update_non_terrain_objects (OP.existsb_in OLP._update_non_terrain_objects OP.uo_callees ltac:(vm_compute; reflexivity))) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. discriminate Q.
    + intros bf fd m vargs t m' vr Sf Ff ((Ha & _) & Hh & Hc) E. exact (Hnonterrain bf fd m vargs t m' vr Sf Ff (conj Ha (conj Hh (Hc eq_refl))) E).
  - intros le m t le' m' out (Ha & Hh & _) E.
    refine (conj _ (Hex b j Fb ltac:(lia) N _ _ _ _ _ _ (conj Ha Hh) E)).
    destruct (Nat.eq_dec j 11) as [-> | N1]; [ | exact (piece b j Fb Hj N1 N _ _ _ _ _ _ (conj Ha (proj1 Hh)) E) ].
    revert le m t le' m' out Ha Hh E. enough (X : OP.srel G (OP.uo_env b) (fun m => (AA (fro 11) m /\ OP.nrv G b m) /\ X5 (fro 11) m) (HH St) (nth 11 cps Sskip))
      by (intros le m t le' m' out Ha Hh E; exact (X le m t le' m' out (conj Ha Hh) E)).
    rewrite (cnth 3%nat 11%nat OLP._update_terrain_objects eq_refl eq_refl). apply OP.srel_call; [ reflexivity | | ].
    + unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros E.
      pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees OLP._update_terrain_objects (OP.existsb_in OLP._update_terrain_objects OP.uo_callees ltac:(vm_compute; reflexivity))) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. discriminate Q.
    + intros bf fd m vargs t m' vr Sf Ff ((Ha & _) & Hh) E. exact (Hterrain bf fd m vargs t m' vr Sf Ff (conj Ha Hh) E).
Qed.

Lemma piece5 : forall b j, fblk b -> (0 <= j < 0 + 27)%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (fro j) m /\ OP.nrv G b m) /\ Y5 j m) (Y5 (S j)) (nth j cps Sskip).
Proof.
  intros b j Fb Hj le m t le' m' out (Ha & Hx & Hc) E. split.
  - exact (piece5a b j Fb Hj _ _ _ _ _ _ (conj Ha (conj Hx (fun Q => Hc (or_intror Q)))) E).
  - intros [Q | Q]; injection Q as ->.
    + clear Hc. revert le m t le' m' out Ha Hx E. enough (X : OP.srel G (OP.uo_env b) (fun m => (AA Sn0 m /\ OP.nrv G b m) /\ X5 Sn0 m) CB (nth 14 cps Sskip))
        by (intros le m t le' m' out Ha Hh E; exact (X le m t le' m' out (conj Ha Hh) E)).
      rewrite (cnth 5%nat 14%nat OLP._detect_object_collisions eq_refl eq_refl). apply OP.srel_call; [ reflexivity | | ].
      * unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros E.
        pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees OLP._detect_object_collisions (OP.existsb_in OLP._detect_object_collisions OP.uo_callees ltac:(vm_compute; reflexivity))) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. discriminate Q.
      * intros bf fd m vargs t m' vr Sf Ff ((Ha & _) & Hh) E. exact (Hcb14 bf fd m vargs t m' vr Sf Ff (conj Ha Hh) E).
    + exact (Hcb15 b Fb _ _ _ _ _ _ (conj Ha (conj Hx (Hc (or_introl eq_refl)))) E).
Qed.
(* the spine's half at every component *)
Definition Z5 (b : block) (j : nat) (m : mem) : Prop := (AA (fro j) m /\ OP.nrv G b m) /\ Y5 j m.
Lemma walk_srel : forall b f (P Q : mem -> Prop), In f OP.uo_callees -> OP.call_rel G P Q f ->
  OP.srel G (OP.uo_env b) (fun m => P m /\ OP.nrv G b m) (fun m => Q m /\ OP.nrv G b m) (OP.call0 f).
Proof.
  intros b f P Q If R. apply OP.srel_call; [ reflexivity | | ].
  - unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros ->.
    pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees _ If) as N. cbv beta in N. rewrite Pos.eqb_refl in N. discriminate N.
  - intros bf fd m vargs t m' vr Sf Ff (Hx & Hn) E.
    exact (conj (R bf fd m vargs t m' vr Sf Ff Hx E) (OP.noref_uo lp H12 b f If bf fd m vargs t m' vr Sf Ff Hn E)).
Qed.
Lemma piece_a : forall b j, fblk b -> (0 <= j < 0 + 27)%nat ->
  OP.srel G (OP.uo_env b) (Z5 b j) (fun m => AA (nth j ends Se) m /\ OP.nrv G b m) (nth j cps Sskip).
Proof.
  intros b j Fb Hj le m t le' m' out ((Ha & Hn) & (Hx & Hc)) E.
  destruct (Nat.eq_dec j 11) as [-> | N1]; [ | destruct (Nat.eq_dec j 16) as [-> | N2] ].
  - rewrite (cnth 3%nat 11%nat OLP._update_terrain_objects eq_refl eq_refl) in E.
    exact (walk_srel b _ _ _ (OP.existsb_in OLP._update_terrain_objects OP.uo_callees ltac:(vm_compute; reflexivity)) Hsp_ter le m t le' m' out (conj (conj Ha Hx) Hn) E).
  - rewrite (cnth 6%nat 16%nat OLP._update_non_terrain_objects eq_refl eq_refl) in E.
    exact (walk_srel b _ _ _ (OP.existsb_in OLP._update_non_terrain_objects OP.uo_callees ltac:(vm_compute; reflexivity)) Hsp_nt le m t le' m' out (conj (conj Ha (conj Hx (Hc (or_intror eq_refl)))) Hn) E).
  - exact (Hspine b j Fb (proj2 Hj) N1 N2 le m t le' m' out (conj Ha Hn) E).
Qed.
Lemma chain_z : forall e (Z : nat -> mem -> Prop) k n,
  (forall j, (n <= j < n + k)%nat -> OP.srel G e (Z j) (Z (S j)) (nth j cps Sskip)) ->
  chain G e (Z n) (map (fun j => (nth j cps Sskip, Z (S j))) (seq n k)).
Proof.
  intros e Z k. induction k as [| k IH]; intros n H; [ exact I | ]. cbn [seq map chain].
  exact (conj (H n ltac:(lia)) (IH (S n) (fun j Hj => H j ltac:(lia)))).
Qed.
(* CLAUSE H THROUGH THE REAL update_objects *)
Theorem uo_hold : forall m vargs t m' vr, A m -> X5 Sb m ->
  eval_funcall function_entry2 G m (Internal OLP.f_update_objects) vargs t m' vr -> A m' /\ X5 Se m'.
Proof.
  intros m vargs t m' vr HA HB Hev. inv Hev.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => rewrite OP.uo_vars in Hav; inv Hav end.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Ha : Mem.alloc _ 0 _ = (?mx, ?b) |- _ => change (sizeof G (tarray tlong 30)) with 240 in Ha; rename Ha into Hal; rename b into b1; rename mx into ma end.
  destruct (Hfresh _ _ _ HA Hal) as (Fb & N0 & N1 & HA1).
  assert (HB1 : X5 Sb ma).
  { assert (Un : Mem.unchanged_on (fun b' _ => b' <> b1) m ma) by (apply (Mem.unchanged_on_implies (fun _ _ => True)); [ exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Hal) | intros; exact I ]).
    exact (conj (Hblind b1 m ma Sb Fb HA (proj1 HB) N0 Un) (Hexb _ b1 m ma Fb HA (proj2 HB) N0 Un)). }
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite cps_body in Hx; rename Hx into X end.
  assert (Pz : forall j, (0 <= j < 0 + 27)%nat -> OP.srel G (OP.uo_env b1) (Z5 b1 j) (Z5 b1 (S j)) (nth j cps Sskip)).
  { intros j Hj x1 x2 x3 x4 x5 x6 X0 E0. exact (conj (piece_a b1 j Fb Hj x1 x2 x3 x4 x5 x6 X0 E0) (piece5 b1 j Fb Hj x1 x2 x3 x4 x5 x6 X0 E0)). }
  pose proof (chain_z (OP.uo_env b1) (Z5 b1) 27 0 Pz) as C.
  pose proof (chain_run G (OP.uo_env b1) (map (fun j => (nth j cps Sskip, fun m0 => (AA (nth j ends Se) m0 /\ OP.nrv G b1 m0) /\ Y5 (S j) m0)) (seq 0 27)) _ ltac:(discriminate)
    ltac:(rewrite map_map; cbn [fst]; rewrite <- cps_nth; exact cps_falls) C) as R.
  rewrite map_map in R. cbn [fst] in R. rewrite <- cps_nth in R.
  assert (HY0 : Y5 0 ma) by (split; [ exact HB1 | intros [Q | Q]; discriminate Q ]).
  destruct (R _ _ _ _ _ _ (conj (conj HA1 (conj (Mem.valid_new_block _ _ _ _ _ Hal) N1)) HY0) X) as ((HA2 & _ & Hn2) & HB2 & _).
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => change (blocks_of_env G (OP.uo_env b1)) with [(b1, 0, 240)] in Hfr; apply OP.free_list_one in Hfr; rename Hfr into Hfree end.
  assert (Un : Mem.unchanged_on (fun b' _ => b' <> b1) _ m') by (apply (Mem.free_unchanged_on _ _ _ _ _ _ Hfree); intros i _ N; exact (N eq_refl)).
  exact (conj (Hablind b1 _ _ Fb HA2 Hn2 Un) (conj (Hblind b1 _ _ Se Fb HA2 (proj1 HB2) Hn2 Un) (Hexb _ b1 _ _ Fb HA2 (proj2 HB2) Hn2 Un))).
Qed.

(* ---- 7. the two conclusions ---- *)
(* T1, S1: in the object stage no surface names a free slot, at any spawn;
   between frames the same, or no time stop is running *)
Theorem s1_free : forall m rs fs s k, S1 m -> OW.rings m pool la = Some rs -> NoDup (concat rs ++ fs) -> In k fs ->
  on_part G m s -> 0 <= k < OW.NSLOT -> sobj m s <> Some (OW.slot_v pool k).
Proof.
  intros m rs fs s k H R N I Os Hk E. destruct (H s _ Os E) as [X | (j & Hj & X & (rs' & R' & I') & _)]; [ discriminate X | ].
  apply slot_inj in X; [ subst j | assumption .. ]. rewrite R in R'. injection R' as <-. exact (r9_free rs fs k N I' I).
Qed.
(* gMarioPlatform names no free slot, so not a removed lid's *)
Theorem plat_free : forall m rs fs k, HH Sb m -> OW.rings m pool la = Some rs -> NoDup (concat rs ++ fs) -> In k fs -> 0 <= k < OW.NSLOT ->
  gplat G m <> Some (OW.slot_v pool k).
Proof.
  intros m rs fs k (_ & (_ & [P | (j & Hj & P & (rs' & R' & I'))]) & _) R N I Hk E; rewrite P in E; [ discriminate E | ].
  pose proof (f_equal (fun o => match o with Some v => v | None => Vundef end) E) as Y. cbv beta iota in Y.
  apply slot_inj in Y; [ subst j | assumption .. ]. rewrite R in R'. injection R' as <-. exact (r9_free rs fs k N I' I).
Qed.

(* the same two as the facts the spine's step rows assume (StepFree) *)
Theorem s1_nr9 : forall m, S1 m -> StepFree.nr9 G m.
Proof.
  intros m H pool1 la1 rs k Q1 Q2 R Hk N (hd & P & o & Ph & Ol & E).
  rewrite Hp in Q1. injection Q1 as <-. rewrite Hl in Q2. injection Q2 as <-.
  destruct (H (Vptr P o) (OW.slot_v pool k) (ex_intro _ hd (conj Ph Ol)) E) as [X | (j & Hj & X & (rs1 & R1 & I) & _)]; [ discriminate X | ].
  apply slot_inj in X; [ subst j | assumption .. ]. rewrite R in R1. injection R1 as <-. exact (N I).
Qed.
Theorem pl_pl9 : forall m, PL m -> StepFree.pl9 G m.
Proof.
  intros m H b v Sb L. assert (E : gplat G m = Some v) by (unfold gplat, gl; rewrite Sb, OW.CM.load_eq; exact L).
  destruct H as [P | (k & Hk & P & (rs & R & I))]; rewrite E in P; injection P as ->; [ left; reflexivity | right ].
  exists pool, la, rs, k. exact (conj Hp (conj Hl (conj R (conj Hk (conj eq_refl I))))).
Qed.

(* ---- 8. THE FRAME (HeightFrame.play_frame_step's order) ---- *)
(* gAreaUpdateCounter++ *)
Hypothesis Hcounter : forall le m t le' m' out, A m -> HH Sb m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> A m' /\ HH Sb m'.
Hypothesis Hexc : forall le m t le' m' out, A m -> HH Sb m -> EX Sb m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> EX Sb m'.
Theorem objects_hold : forall m m', A m -> X5 Sb m -> OP.objects_call lp m m' -> A m' /\ X5 Se m'.
Proof.
  intros m m' HA HB (t & vr & E). inv E.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => rewrite OP.auo_vars in Hav; inv Hav end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; injection Hfr as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    change (fn_body area.f_area_update_objects) with (Ssequence OP.auo_counter (Scall None (Evar area._update_objects (Tfunction (tint :: nil) tvoid cc_default)) [Econst_int (Int.repr 0) tint])) in Hx;
    rename Hx into X end.
  apply RenderAnim.seq_inv in X as [(tq1 & leq1 & mq1 & tq2 & X1 & X2) | (X1 & Xn)]; [ | exfalso; refine (Xn (OP.falls_out _ _ _ _ _ _ _ _ _ _ X1)); vm_compute; reflexivity ].
  destruct (Hcounter _ _ _ _ _ _ HA (proj1 HB) X1) as (HA1 & HB0). pose proof (conj HB0 (Hexc _ _ _ _ _ _ HA (proj1 HB) (proj2 HB) X1)) as HB1.
  refine (OP.srel_call G empty_env (fun m0 => A m0 /\ X5 Sb m0) (fun m0 => A m0 /\ X5 Se m0) None area._update_objects (Tfunction (tint :: nil) tvoid cc_default) _ eq_refl (PTree.gempty _ _) _ _ _ _ _ _ _ (conj HA1 HB1) X2).
  intros bf fd m0 va t0 m0' vr0 S F (Ha & Hb) Ev. rewrite (OP.auo_fun lp H12 bf fd S F) in Ev. exact (uo_hold m0 va t0 m0' vr0 Ha Hb Ev).
Qed.

(* what the spine has at every cut of the frame (HeightFrame.input_ok,
   pre_ok, objects_ok, tail_ok) *)
Definition Fw (m : mem) : Prop := mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m /\ RenderKeep.phiw lp bm m /\ OW.obj_w G bm m.
(* THE LEVEL IS ENDING: sCurrPlayMode = PLAY_MODE_CHANGE_LEVEL.  Only the
   POST slice's game-over exit needs it: initiate_delayed_warp at
   WARP_OP_GAME_OVER copies the backup save over the live one
   (save_file_reload), so the cannon bit may change (unlocking writes the
   live copy only) with a lid in any state.  It then calls warp_special(-3),
   which sets this mode, and no later frame updates objects in this level:
   level_pre_call asks NORMAL.  HB is the frame boundary's clause. *)
Definition endg (m : mem) : Prop :=
  exists b, Genv.find_symbol G level_update._sCurrPlayMode = Some b /\ Mem.load Mint16signed m b 0 = Some (Vint (Int.repr 4)).
Definition HB (m : mem) : Prop := HH Sb m \/ endg m.
Lemma pre_live : forall m m', HB m -> LevelFlank.level_pre_call lp m m' -> HH Sb m.
Proof.
  intros m m' [H | (b & S & L)] (N & _); [ exact H | exfalso ]. pose proof (N b S) as L0. cbn [Mem.loadv] in L0.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in L0. rewrite L in L0. vm_compute in L0. discriminate L0.
Qed.
Hypothesis Hsrd : forall m m', Fw m -> HB m -> PollFlank.srd_call lp m m' -> HB m'.
Hypothesis Hmid : forall m m', Fw m -> HB m -> MidKeep.mid_call lp m m' -> HB m'.
(* 2026-12-26: pif_a_real, the capstone's own no-A premise on the poll's memory
   (HeightFrame's reachability has it for every i): PollFlank walks
   read_controller_inputs only under it *)
Hypothesis Hrci : forall m m', Fw m -> PollFlank.pif_a_real G m = false -> HB m -> PollFlank.rci_call lp m m' -> HB m'.
Hypothesis Hpre : forall m m', Fw m -> HH Sb m -> LevelFlank.level_pre_call lp m m' -> HH Sb m'.
(* the camera (update_camera) is in this slice (CamStep).  2026-12-26,
   REPAIRED twice: from HH Sb it was FALSE (CamStep.no_lead), HH Se carries
   ready; and HH Sb after it was FALSE at the game-over exit (endg) *)
Hypothesis Hpost : forall m m', Fw m -> HH Se m -> LevelFlank.level_post_call lp m m' -> HB m'.
(* RST is HeightFrame.seg_rest_spec: it does NOT give this (header, 7) *)
Variable RST : mem -> mem -> Prop.
Hypothesis Hrest : forall m m', Fw m -> HB m -> RST m m' -> HB m'.
Hypothesis Hrender : forall m m', Fw m -> HB m -> RenderFlank.render_call lp bm m m' -> HB m'.

(* the frame boundary with EX, and the slices of the frame outside
   update_objects: EX through each (or the level is ending), and an ending
   level stays ending until level_pre_call, which needs NORMAL *)
Definition HBX (m : mem) : Prop := X5 Sb m \/ endg m.
Definition slice (m m' : mem) : Prop := PollFlank.srd_call lp m m' \/ MidKeep.mid_call lp m m'
  \/ (PollFlank.pif_a_real G m = false /\ PollFlank.rci_call lp m m') \/ RST m m' \/ RenderFlank.render_call lp bm m m'.
Hypothesis Hend : forall m m', Fw m -> endg m -> slice m m' -> endg m'.
Hypothesis Hexs : forall m m', Fw m -> X5 Sb m -> slice m m' -> EX Sb m' \/ endg m'.
Hypothesis Hexpre : forall m m', Fw m -> X5 Sb m -> LevelFlank.level_pre_call lp m m' -> EX Sb m'.
Hypothesis Hexpost : forall m m', Fw m -> X5 Se m -> LevelFlank.level_post_call lp m m' -> EX Sb m' \/ endg m'.
Lemma slice_hold : forall m m', Fw m -> HBX m -> slice m m' -> HBX m'.
Proof.
  intros m m' F [H | H] S; [ | right; exact (Hend m m' F H S) ].
  destruct (Hexs m m' F H S) as [X | X]; [ | right; exact X ].
  assert (B : HB m') by (destruct S as [S | [S | [(N & S) | [S | S]]]];
    [ exact (Hsrd m m' F (or_introl (proj1 H)) S) | exact (Hmid m m' F (or_introl (proj1 H)) S) | exact (Hrci m m' F N (or_introl (proj1 H)) S)
    | exact (Hrest m m' F (or_introl (proj1 H)) S) | exact (Hrender m m' F (or_introl (proj1 H)) S) ]).
  destruct B as [B | B]; [ left; exact (conj B X) | right; exact B ].
Qed.
Theorem poll_hold : forall m i0 i m0, Fw m -> Fw i0 -> Fw i -> PollFlank.pif_a_real G i = false -> HBX m ->
  (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i -> PollFlank.rci_call lp i m0 -> HBX m0.
Proof.
  intros m i0 i m0 F F0 Fi Na H S M R. apply (slice_hold i m0 Fi); [ | right; right; left; exact (conj Na R) ]. apply (slice_hold i0 i F0); [ | right; left; exact M ].
  destruct S as [-> | S]; [ exact H | exact (slice_hold m i0 F H (or_introl S)) ].
Qed.
(* CLAUSE H FROM ONE FRAME BOUNDARY TO THE NEXT (an idle frame: poll_hold) *)
Theorem frame_hold : forall m i0 i m0 ma m3 m4 m5 m6 m',
  Forall Fw [m; i0; i; m0; m3; m4; m5; m6] -> A ma -> PollFlank.pif_a_real G i = false ->
  (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i -> PollFlank.rci_call lp i m0 ->
  LevelFlank.level_pre_call lp m0 ma -> OP.objects_call lp ma m3 -> LevelFlank.level_post_call lp m3 m4 ->
  RST m4 m5 -> (m6 = m5 \/ RenderFlank.render_call lp bm m5 m6) -> RST m6 m' ->
  HBX m -> HBX m'.
Proof.
  intros m i0 i m0 ma m3 m4 m5 m6 m' F HA Na S M R Pr O Po R1 Rn R2 H.
  assert (Q : forall x, In x [m; i0; i; m0; m3; m4; m5; m6] -> Fw x) by exact (proj1 (Forall_forall _ _) F).
  assert (H0 : HBX m0) by (apply (poll_hold m i0 i m0); try assumption; apply Q; cbn; tauto).
  assert (H1 : X5 Sb m0).
  { destruct H0 as [H0 | H0]; [ exact H0 | exfalso ]. destruct H0 as (b & Sb0 & L). destruct Pr as (N & _). pose proof (N b Sb0) as L0. cbn [Mem.loadv] in L0.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in L0. rewrite L in L0. vm_compute in L0. discriminate L0. }
  assert (F0 : Fw m0) by (apply Q; cbn; tauto).
  assert (H3 : X5 Se m3) by exact (proj2 (objects_hold ma m3 HA (conj (Hpre m0 ma F0 (proj1 H1) Pr) (Hexpre m0 ma F0 H1 Pr)) O)).
  assert (H4 : HBX m4).
  { pose proof (Q m3 ltac:(cbn; tauto)) as F3. destruct (Hexpost m3 m4 F3 H3 Po) as [X | X]; [ | right; exact X ].
    destruct (Hpost m3 m4 F3 (proj1 H3) Po) as [B | B]; [ left; exact (conj B X) | right; exact B ]. }
  assert (H5 : HBX m5) by exact (slice_hold m4 m5 (Q m4 ltac:(cbn; tauto)) H4 ltac:(unfold slice; tauto)).
  apply (slice_hold m6 m' (Q m6 ltac:(cbn; tauto))); [ | unfold slice; tauto ].
  destruct Rn as [-> | Rn]; [ exact H5 | exact (slice_hold m5 m6 (Q m5 ltac:(cbn; tauto)) H5 ltac:(unfold slice; tauto)) ].
Qed.
End FRAME.
