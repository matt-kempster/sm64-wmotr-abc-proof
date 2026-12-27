(* ======================================================================= *)
(* HoldKeep.v -- H (LidHold.hold) and HoldMore.more over a step of Mario's    *)
(* that keeps the cells they read (the relation HK, MarioHold's plan).       *)
(*                                                                          *)
(* THE CELLS HK KEEPS, all read in the memory before the step:              *)
(*   globals (whole blocks, hk_ids): gCurrSaveFileNum, gCurrCourseNum,       *)
(*     gSaveBuffer, gCamera, gCutsceneTimer, sCutsceneShot,                  *)
(*     gRecentCutscene, gObjectListArray, gMarioObject, the static and the   *)
(*     dynamic surface partition;                                           *)
(*   the cutscene byte of the camera gCamera points to;                      *)
(*   sObjectCutscene, or it becomes CUTSCENE_READ_MESSAGE (MF's form: the    *)
(*     action code can only set it so); only `held` reads it, so talk_hold   *)
(*     alone asks that it is kept (cut_same);                                *)
(*   in every pool slot but Mario's, 18 cells (slot_cells): the ring links,  *)
(*     flags, script cursor, action, previous action, timer, buddy role and  *)
(*     status, x, z, forward speed, hitbox radius, interact type, subtype;   *)
(*   oInteractStatus of a slot that runs the buddy's script (NOT of others:  *)
(*     Mario's interactions set it on what he touches);                      *)
(*   the hitbox radius of Mario's own object;                                *)
(*   the nodes of the partition's lists (next, surface) and the 48 bytes of  *)
(*     each surface on them.                                                *)
(* NOT in HK: gMarioStates, the rest of Mario's object, gTimeStopState.      *)
(* HK is reflexive and, over a step that keeps the ring of the buddy's     *)
(* list, transitive (HK_refl, HK_trans); it says his status of the slots    *)
(* on that ring only (a freed slot can keep his script).                    *)
(*                                                                          *)
(* WHAT KbRow.kb_rowR HAS (off_hk).  Its OFF alone does NOT give HK:         *)
(*   - Mario's object is a slot of gObjectPool and OFF's region for it is    *)
(*     the whole block, so OFF says nothing of the other slots.  kb_rowR     *)
(*     proves that too, as OBJ: export both;                                 *)
(*   - the hitbox radius of his object is in no list the walk checks         *)
(*     (MvKeep.fk_sameT has the height and the down offset): one more entry  *)
(*     (rO, 504, Mfloat32), or a proof elsewhere;                            *)
(*   - the camera's cutscene byte must be off the regions (cam_off): the     *)
(*     camera is a main-pool struct, and so is the animation buffer.         *)
(*                                                                          *)
(*   hk_view      the view after is MarioHold.mput of the view before        *)
(*   quiet_hold   no talk, no unlocked lid: H again (keep_quiet on memory)   *)
(*   stop_hold, box_hold, talk_hold    the same for keep_stop .. keep_talk   *)
(*   hk_more      HoldMore's clauses again                                   *)
(*   HK0          HK but the buddy's oInteractStatus                         *)
(*   hk_viewB     the view after, his buddy changed by g                     *)
(*   start_hold, start_more   Mario starts to talk (keep_start on memory):   *)
(*                every buddy's status becomes i, Mario's action WAIT        *)
(*   mf_hk        MarioFoot.MF gives HK, if Mario touches no buddy (bud_free) *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update camera save_file surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList RegRange FloorExec FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop ObjRing CollSlots MarioFoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore MarioHold.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Module OLP := object_list_processor.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Opaque CM.load.

(* ---- 1. the relation ---- *)
Definition same (m m' : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop := Mem.load ch m' b z = Mem.load ch m b z.
Definition samev (m m' : mem) (ch : memory_chunk) (b : block) (o : ptrofs) (d : Z) : Prop :=
  same m m' ch b (u (Ptrofs.add o (Ptrofs.repr d))).

Definition hk_ids : list ident :=
  [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer; CA._gCamera; CA._gCutsceneTimer;
   CA._sCutsceneShot; CA._gRecentCutscene; OLP._gObjectListArray; OLP._gMarioObject] ++ part_ids.
Definition slot_cells : list (Z * memory_chunk) :=
  [(OW.O_NEXT, Mint32); (OW.O_PREV, Mint32); (OW.O_FLAGS, Mint16signed); (OW.O_CMD, Mint32); (OW.O_ACTION, Mint32);
   (OW.O_PREVACT, Mint32); (OW.O_TIMER, Mint32); (O_BROLE, Mint32); (O_BSTAT, Mint32); (O_POSX, Mfloat32);
   (O_POSZ, Mfloat32); (O_FVEL, Mfloat32); (O_HRAD, Mfloat32); (O_INTERACT_TYPE, Mint32); (O_SUBT, Mint32); (HITBOX_DOWN_OFF, Mfloat32)].

(* a node reached from a list head *)
Inductive node (m : mem) : val -> block -> ptrofs -> Prop :=
  | nd_here : forall b o, node m (Vptr b o) b o
  | nd_next : forall b o nx b' o', Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx ->
      node m nx b' o' -> node m (Vptr b o) b' o'.

Section HK.
Variable ge : genv.
Definition mslot (m : mem) (pool : block) (mo : ptrofs) : Prop :=
  Genv.find_symbol ge OLP._gObjectPool = Some pool
  /\ exists gmo, Genv.find_symbol ge OLP._gMarioObject = Some gmo /\ Mem.load Mint32 m gmo 0 = Some (Vptr pool mo).

(* slot k is on the ring of the buddy's list (4) and runs his script: a freed slot can keep the script *)
Definition in_ring (m0 : mem) (pool : block) (k : Z) : Prop := exists la bk, Genv.find_symbol ge OLP._gObjectListArray = Some la
  /\ ring_runs ge m0 pool la 4 BUDS = Some bk /\ In k bk.
(* all but the buddy's oInteractStatus, which interact_text sets *)
Record HK0 (m m' : mem) : Prop := {
  hk_gl : forall id b ch z, In id hk_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z;
  hk_cut : forall b, Genv.find_symbol ge CA._sObjectCutscene = Some b ->
    same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint (Int.repr 171));
  hk_cam : forall bc b o, Genv.find_symbol ge CA._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
    same m m' Mint8unsigned b (u o + C_CUT);
  hk_pool : forall pool mo k d ch, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> In (d, ch) slot_cells ->
    same m m' ch pool (k * OW.OSZ + d);
  hk_rad : forall pool mo, mslot m pool mo -> same m m' Mfloat32 pool (u mo + O_HRAD);
  hk_node : forall hd b o d, part_head ge m hd -> node m hd b o -> d = SN_NEXT \/ d = SN_SURF -> samev m m' Mint32 b o d;
  hk_surf : forall hd b o ch d, part_head ge m hd -> on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    samev m m' ch b o d }.
Record HK (m m' : mem) : Prop := {
  hk_0 :> HK0 m m';
  hk_ist : forall pool mo k, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> OW.runs ge pool m k BUDS = true -> in_ring m pool k ->
    same m m' Mint32 pool (k * OW.OSZ + O_INTST) }.

Lemma HK_refl : forall m, HK m m.
Proof. intros m. split; [ split | ]; intros; try left; reflexivity. Qed.

Section TWO.
Variables m m' : mem.
Hypothesis K : HK0 m m'.
Lemma mslot_fw : forall pool mo, mslot m pool mo -> mslot m' pool mo.
Proof.
  intros pool mo (P & g & S & L). split; [ exact P | ]. exists g. split; [ exact S | ].
  rewrite (hk_gl _ _ K OLP._gMarioObject g Mint32 0 ltac:(cbn; auto 20) S). exact L.
Qed.
Lemma part_same : forall id bp ch z, In id part_ids -> Genv.find_symbol ge id = Some bp -> same m m' ch bp z.
Proof. intros id bp ch z I S. apply (hk_gl _ _ K id bp ch z); [ apply in_or_app; right; exact I | exact S ]. Qed.
Lemma part_iff : forall hd, part_head ge m' hd <-> part_head ge m hd.
Proof.
  intros hd. unfold part_head. split; intros (id & bp & o & I & S & L); exists id, bp, o; (split; [ exact I | split; [ exact S | ] ]);
    cbn [Mem.loadv] in *; pose proof (part_same id bp Mint32 (u o) I S) as E; unfold same in E; congruence.
Qed.
Lemma node_fw : forall hd, (forall b o d, node m hd b o -> d = SN_NEXT \/ d = SN_SURF -> samev m m' Mint32 b o d) ->
  forall b o, node m hd b o -> node m' hd b o.
Proof.
  intros hd C b o N. induction N as [ b o | b o nx b' o' L N IH ]; [ constructor | ].
  apply nd_next with nx.
  - cbn [Mem.loadv] in *. rewrite (C b o SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
  - apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma node_bk : forall hd b o, node m' hd b o ->
  (forall b o d, node m hd b o -> d = SN_NEXT \/ d = SN_SURF -> samev m m' Mint32 b o d) -> node m hd b o.
Proof.
  intros hd b o N. induction N as [ b o | b o nx b' o' L N IH ]; intros C; [ constructor | ].
  cbn [Mem.loadv] in L. rewrite (C b o SN_NEXT (nd_here _ _ _) (or_introl eq_refl)) in L.
  apply nd_next with nx; [ exact L | ]. apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma on_fw : forall hd s, on_list m hd s ->
  (forall b o d, node m hd b o -> d = SN_NEXT \/ d = SN_SURF -> samev m m' Mint32 b o d) -> on_list m' hd s.
Proof.
  intros hd s O. induction O as [ bn on s L | bn on nx s L O IH ]; intros C.
  - apply ol_here. cbn [Mem.loadv] in *. rewrite (C bn on SN_SURF (nd_here _ _ _) (or_intror eq_refl)). exact L.
  - apply ol_next with nx.
    + cbn [Mem.loadv] in *. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
    + apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma on_bk : forall hd s, on_list m' hd s ->
  (forall b o d, node m hd b o -> d = SN_NEXT \/ d = SN_SURF -> samev m m' Mint32 b o d) -> on_list m hd s.
Proof.
  intros hd s O. induction O as [ bn on s L | bn on nx s L O IH ]; intros C.
  - apply ol_here. cbn [Mem.loadv] in *. rewrite (C bn on SN_SURF (nd_here _ _ _) (or_intror eq_refl)) in L. exact L.
  - cbn [Mem.loadv] in L. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)) in L.
    apply ol_next with nx; [ exact L | ]. apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma on_iff : forall hd s, part_head ge m hd -> (on_list m' hd s <-> on_list m hd s).
Proof.
  intros hd s P. pose proof (fun b o d => hk_node _ _ K hd b o d P) as C.
  split; intros O; [ exact (on_bk hd s O C) | exact (on_fw hd s O C) ].
Qed.
Lemma runs_eq : forall pool mo k id, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ ->
  OW.runs ge pool m' k id = OW.runs ge pool m k id.
Proof.
  intros pool mo k id M R N. unfold OW.runs, OW.ld32. rewrite !CM.load_eq.
  rewrite (hk_pool _ _ K pool mo k OW.O_CMD Mint32 M R N ltac:(cbn; auto 20)). reflexivity.
Qed.
End TWO.

Lemma HK_trans : forall m1 m2 m3, (forall pool k, in_ring m1 pool k -> in_ring m2 pool k) -> HK m1 m2 -> HK m2 m3 -> HK m1 m3.
Proof.
  intros m1 m2 m3 IR A B. unfold same, samev in *. split; [ split | ]; unfold samev, same.
  - intros id b ch z I S. rewrite (hk_gl _ _ B id b ch z I S). exact (hk_gl _ _ A id b ch z I S).
  - intros b S. destruct (hk_cut _ _ B b S) as [E | E]; [ | right; exact E ].
    destruct (hk_cut _ _ A b S) as [E1 | E1]; [ left | right ]; rewrite E; exact E1.
  - intros bc b o S L. rewrite (hk_cam _ _ B bc b o S).
    + exact (hk_cam _ _ A bc b o S L).
    + rewrite (hk_gl _ _ A CA._gCamera bc Mint32 0 ltac:(cbn; auto 20) S). exact L.
  - intros pool mo k d ch M R N I. rewrite (hk_pool _ _ B pool mo k d ch (mslot_fw _ _ A _ _ M) R N I). exact (hk_pool _ _ A pool mo k d ch M R N I).
  - intros pool mo M. rewrite (hk_rad _ _ B pool mo (mslot_fw _ _ A _ _ M)). exact (hk_rad _ _ A pool mo M).
  - intros hd b o d P N D. pose proof (fun b o d => hk_node _ _ A hd b o d P) as C.
    rewrite (hk_node _ _ B hd b o d (proj2 (part_iff _ _ A hd) P) (node_fw _ _ hd C b o N) D). exact (C b o d N D).
  - intros hd b o ch d P O D1 D2.
    rewrite (hk_surf _ _ B hd b o ch d (proj2 (part_iff _ _ A hd) P) (proj2 (on_iff _ _ A hd _ P) O) D1 D2).
    exact (hk_surf _ _ A hd b o ch d P O D1 D2).
  - intros pool mo k M R N U I. rewrite (hk_ist _ _ B pool mo k (mslot_fw _ _ A _ _ M) R N).
    + exact (hk_ist _ _ A pool mo k M R N U I).
    + rewrite (runs_eq _ _ A pool mo k _ M R N). exact U.
    + exact (IR pool k I).
Qed.

(* ---- 2. the view ---- *)
(* Mario's own slot is in neither ring H reads (he is in ring 0) *)
Definition apart (m : mem) : Prop := exists pool la km, mslot m pool (Ptrofs.repr (km * OW.OSZ)) /\ 0 <= km < OW.NSLOT
  /\ Genv.find_symbol ge OLP._gObjectListArray = Some la
  /\ forall i l, (i = 4 \/ i = 9)%nat -> OW.ring_i m pool la i = Some l -> ~ In km l.
Lemma apart_rings : forall m pool la gmo km rs, Genv.find_symbol ge OLP._gObjectPool = Some pool ->
  Genv.find_symbol ge OLP._gObjectListArray = Some la -> Genv.find_symbol ge OLP._gMarioObject = Some gmo ->
  OW.rings m pool la = Some rs -> NoDup (concat rs) -> In km (nth 0 rs []) -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> apart m.
Proof.
  intros m pool la gmo km rs P A G R N I L. exists pool, la, km. split; [ split; [ exact P | exists gmo; split; [ exact G | exact L ] ] | ].
  split; [ exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ R 0%nat ltac:(unfold OW.NLIST; lia))) km I)) | ].
  split; [ exact A | ]. intros i l Hi Rl Il.
  rewrite (ObjLoop.rings_nth _ _ _ _ R i ltac:(unfold OW.NLIST; lia)) in Rl. injection Rl as <-.
  exact (ObjRing.nodup_concat_disj rs 0 i km N ltac:(lia) I Il).
Qed.

(* the cells Mario may change, read after the step *)
Record his (m : mem) (a st : Z) (sx sz ox oz : float32) (tm : Z) : Prop := {
  h_a : zu (gl ge m Mint32 level_update._gMarioStates M_ACT) = Some a;
  h_st : zu (gl ge m Mint16unsigned level_update._gMarioStates M_ST) = Some st;
  h_sx : fs (gl ge m Mfloat32 level_update._gMarioStates M_PX) = Some sx;
  h_sz : fs (gl ge m Mfloat32 level_update._gMarioStates M_PZ) = Some sz;
  h_o : exists b o, gl ge m Mint32 OLP._gMarioObject 0 = Some (Vptr b o) /\ fs (CM.load Mfloat32 m b (u o + O_POSX)) = Some ox
    /\ fs (CM.load Mfloat32 m b (u o + O_POSZ)) = Some oz;
  h_tm : zu (gl ge m Mint32 OLP._gTimeStopState 0) = Some tm }.

Section STEP.
Variables m m' : mem.
Hypothesis K : HK0 m m'.
Hypothesis A : apart m.

Lemma gl_eq : forall ch id z, In id hk_ids -> gl ge m' ch id z = gl ge m ch id z.
Proof.
  intros ch id z I. unfold gl. destruct (Genv.find_symbol ge id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. exact (hk_gl _ _ K id b ch z I S).
Qed.
Ltac ing := cbn; auto 20.
Lemma unl_eq : rd_unl ge m' = rd_unl ge m.
Proof.
  unfold rd_unl. rewrite (gl_eq Mint16signed save_file._gCurrSaveFileNum 0 ltac:(ing)), (gl_eq Mint16signed save_file._gCurrCourseNum 0 ltac:(ing)).
  destruct (zs (gl ge m Mint16signed save_file._gCurrSaveFileNum 0)); [ | reflexivity ].
  destruct (zs (gl ge m Mint16signed save_file._gCurrCourseNum 0)); [ | reflexivity ].
  rewrite gl_eq by ing. reflexivity.
Qed.
Lemma cut_eq : rd_cut ge m' = rd_cut ge m.
Proof.
  unfold rd_cut. rewrite (gl_eq Mint32 CA._gCamera 0 ltac:(ing)).
  destruct (gl ge m Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
  unfold gl in E. destruct (Genv.find_symbol ge CA._gCamera) as [bc|] eqn:S; [ | discriminate E ]. rewrite CM.load_eq in E.
  rewrite !CM.load_eq, (hk_cam _ _ K bc b o S E). reflexivity.
Qed.

Section POOL.
Variables (pool la : block) (km : Z).
Hypothesis M : mslot m pool (Ptrofs.repr (km * OW.OSZ)).
Hypothesis Rk : 0 <= km < OW.NSLOT.
Hypothesis Sl : Genv.find_symbol ge OLP._gObjectListArray = Some la.
Lemma km_ne : forall k, 0 <= k < OW.NSLOT -> k <> km -> u (Ptrofs.repr (km * OW.OSZ)) <> k * OW.OSZ.
Proof.
  intros k R N. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT, OW.OSZ in *; lia).
  unfold OW.OSZ. lia.
Qed.
Lemma sl_eq : forall k d ch, 0 <= k < OW.NSLOT -> k <> km -> In (d, ch) slot_cells ->
  CM.load ch m' pool (k * OW.OSZ + d) = CM.load ch m pool (k * OW.OSZ + d).
Proof. intros k d ch R N I. rewrite !CM.load_eq. exact (hk_pool _ _ K pool _ k d ch M R (km_ne k R N) I). Qed.
Lemma ring_eq : forall ho n prev cur l, OW.ring_from m pool la ho prev cur n = Some l -> ~ In km l ->
  OW.ring_from m' pool la ho prev cur n = Some l.
Proof.
  intros ho n. induction n as [| n IH]; intros prev cur l H N; [ discriminate H | ]. cbn [OW.ring_from] in H |- *.
  destruct cur as [| | | | | b o]; try discriminate H.
  destruct (eq_block b la && Z.eqb (u o) ho).
  - unfold OW.ld32 in *. rewrite CM.load_eq in *. rewrite (hk_gl _ _ K OLP._gObjectListArray la Mint32 (ho + OW.O_PREV) ltac:(ing) Sl). exact H.
  - destruct (eq_block b pool); [ | discriminate H ]. destruct (OW.slot_of (u o)) as [k|] eqn:Es; [ | discriminate H ].
    destruct (ObjLoop.slot_of_spec _ _ Es) as (Rj & Eo). rewrite Eo in *. unfold OW.ld32 in *.
    destruct (CM.load Mint32 m pool (k * OW.OSZ + OW.O_PREV)) as [p|] eqn:Ep; [ | discriminate H ].
    destruct (CM.load Mint32 m pool (k * OW.OSZ + OW.O_NEXT)) as [nx|] eqn:En; [ | discriminate H ].
    destruct (OW.veqb p prev) eqn:Ev; [ | discriminate H ].
    destruct (OW.ring_from m pool la ho (Vptr b o) nx n) as [r|] eqn:Er; [ | discriminate H ]. injection H as <-.
    assert (Nk : k <> km) by (intros ->; apply N; left; reflexivity).
    rewrite !sl_eq by (first [ exact Rj | exact Nk | ing ]). rewrite Ep, En, Ev.
    rewrite (IH _ _ r Er (fun I => N (or_intror I))). reflexivity.
Qed.
Lemma ring_i_eq : forall i l, OW.ring_i m pool la i = Some l -> ~ In km l -> OW.ring_i m' pool la i = Some l.
Proof.
  intros i l H N. unfold OW.ring_i in *. cbv zeta in *. unfold OW.ld32 in *. rewrite CM.load_eq in *.
  rewrite (hk_gl _ _ K OLP._gObjectListArray la Mint32 _ ltac:(ing) Sl).
  destruct (Mem.load Mint32 m la _) as [nx|]; [ exact (ring_eq _ _ _ _ _ H N) | discriminate H ].
Qed.
Lemma lid_eq : forall k, 0 <= k < OW.NSLOT -> k <> km -> rd_lid m' pool k = rd_lid m pool k.
Proof. intros k R N. unfold rd_lid, OW.ld32. cbv zeta. rewrite !sl_eq by (first [ exact R | exact N | ing ]). reflexivity. Qed.
Lemma bud_eq : HK m m' -> forall k, 0 <= k < OW.NSLOT -> k <> km -> OW.runs ge pool m k BUDS = true -> in_ring m pool k -> rd_bud m' pool k = rd_bud m pool k.
Proof.
  intros K1 k R N U IR. unfold rd_bud. cbv zeta.
  assert (I : CM.load Mint32 m' pool (k * OW.OSZ + O_INTST) = CM.load Mint32 m pool (k * OW.OSZ + O_INTST))
    by (rewrite !CM.load_eq; exact (hk_ist _ _ K1 pool _ k M R (km_ne k R N) U IR)).
  rewrite I. clear I. rewrite !sl_eq by (first [ exact R | exact N | ing ]). reflexivity.
Qed.
(* his status is i after the step, the rest of his cells is kept *)
Lemma bud_set : forall k i, 0 <= k < OW.NSLOT -> k <> km -> Mem.load Mint32 m' pool (k * OW.OSZ + O_INTST) = Some (Vint i) ->
  forall b, rd_bud m pool k = Some b -> rd_bud m' pool k = Some (set_i (Int.unsigned i) b).
Proof.
  intros k i R N I b. unfold rd_bud. cbv zeta. rewrite (CM.load_eq Mint32 m' pool (k * OW.OSZ + O_INTST)), I. clear I. cbn [zu].
  rewrite !sl_eq by (first [ exact R | exact N | ing ]).
  repeat match goal with |- match ?X with _ => _ end = Some _ -> _ => destruct X; [ | discriminate ] end.
  intros E. injection E as <-. reflexivity.
Qed.
Lemma ring_runs_eq : forall i id l, OW.ring_i m pool la i = Some l -> ~ In km l ->
  ring_runs ge m' pool la i id = ring_runs ge m pool la i id.
Proof.
  intros i id l H N. unfold ring_runs. rewrite H, (ring_i_eq i l H N). f_equal. apply filter_ext_in. intros k I.
  apply (runs_eq _ _ K pool _ k id M); [ exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ H) k I)) | ].
  apply km_ne; [ exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ H) k I)) | intros ->; exact (N I) ].
Qed.
End POOL.

(* sObjectCutscene after the step *)
Definition cut_same : Prop := gl ge m' Mint8unsigned CA._sObjectCutscene 0 = gl ge m Mint8unsigned CA._sObjectCutscene 0.
Lemma cut_or : cut_same \/ zu (gl ge m' Mint8unsigned CA._sObjectCutscene 0) = Some 171.
Proof.
  unfold cut_same, gl. destruct (Genv.find_symbol ge CA._sObjectCutscene) as [b|] eqn:S; [ | left; reflexivity ].
  rewrite !CM.load_eq. destruct (hk_cut _ _ K b S) as [E | E]; [ left; exact E | right; rewrite E; reflexivity ].
Qed.
Lemma all_some_map : forall (X Y : Type) (f f' : X -> option Y) (g : Y -> Y) l bs, (forall x, In x l -> forall b, f x = Some b -> f' x = Some (g b)) ->
  OW.all_some (map f l) = Some bs -> OW.all_some (map f' l) = Some (map g bs).
Proof.
  intros X Y f f' g l. induction l as [ | x l IH ]; intros bs H E; [ injection E as <-; reflexivity | ]. cbn [map OW.all_some] in E |- *.
  destruct (f x) as [b|] eqn:Fx; [ | discriminate E ]. rewrite (H x (or_introl eq_refl) b Fx).
  destruct (OW.all_some (map f l)) as [r|] eqn:Fl; [ | discriminate E ]. injection E as <-.
  rewrite (IH r (fun y I => H y (or_intror I)) eq_refl). reflexivity.
Qed.
(* the view after, the buddy changed by g *)
Theorem hk_viewB : forall (g : bud -> bud) v a st sx sz ox oz tm,
  (forall pool km k, mslot m pool (Ptrofs.repr (km * OW.OSZ)) -> 0 <= km < OW.NSLOT -> 0 <= k < OW.NSLOT -> k <> km -> OW.runs ge pool m k BUDS = true ->
     in_ring m pool k -> forall b, rd_bud m pool k = Some b -> rd_bud m' pool k = Some (g b)) ->
  rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  exists ob, (ob = v_obj v \/ ob = 171) /\ (cut_same -> ob = v_obj v)
    /\ rd_view ge m' = Some (mput (with_obj ob v) a st sx sz ox oz tm (map g (v_buds v))).
Proof.
  intros g v a st sx sz ox oz tm GB H [Ha Hs Hx Hz (b & o & Ho & Hox & Hoz) Ht].
  destruct A as (pool & la & km & M & Rk & Sl & Out). pose proof (proj1 M) as Sp.
  unfold rd_view in H |- *. rewrite Sp, Sl in H |- *. rewrite unl_eq, Ha, Hs, Hx, Hz, Ho, Hox, Hoz, Ht, cut_eq.
  rewrite (gl_eq Mint16signed CA._gCutsceneTimer 0 ltac:(ing)), (gl_eq Mint16signed CA._sCutsceneShot 0 ltac:(ing)),
    (gl_eq Mint8unsigned CA._gRecentCutscene 0 ltac:(ing)).
  assert (CC : exists ob, zu (gl ge m' Mint8unsigned CA._sObjectCutscene 0) = Some ob
    /\ (Some ob = zu (gl ge m Mint8unsigned CA._sObjectCutscene 0) \/ ob = 171)
    /\ (cut_same -> Some ob = zu (gl ge m Mint8unsigned CA._sObjectCutscene 0))).
  { destruct (zu (gl ge m Mint8unsigned CA._sObjectCutscene 0)) as [o0|] eqn:E0.
    - destruct (cut_or) as [E | E].
      + exists o0. unfold cut_same in E. rewrite E, E0. auto.
      + exists 171. split; [ exact E | ]. split; [ right; reflexivity | ]. intros Q. unfold cut_same in Q. rewrite Q, E0 in E. symmetry. exact E.
    - exfalso. clear -H. repeat match type of H with match ?X with _ => _ end = Some _ => destruct X; try discriminate H end. }
  destruct CC as (ob & -> & Cor & Cs).
  repeat match type of H with
    | match ring_runs _ _ _ _ _ _ with _ => _ end = _ => fail 1
    | match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate H end.
  destruct (ring_runs ge m pool la 9 OW.LIDS) as [lk|] eqn:R9; [ | discriminate H ].
  destruct (ring_runs ge m pool la 4 BUDS) as [bk|] eqn:R4; [ | discriminate H ].
  assert (Q9 := R9). assert (Q4 := R4). unfold ring_runs in Q9, Q4.
  destruct (OW.ring_i m pool la 9) as [r9|] eqn:E9; [ | discriminate Q9 ]. destruct (OW.ring_i m pool la 4) as [r4|] eqn:E4; [ | discriminate Q4 ].
  injection Q9 as <-. injection Q4 as <-.
  pose proof (Out 9%nat r9 (or_intror eq_refl) E9) as N9. pose proof (Out 4%nat r4 (or_introl eq_refl) E4) as N4.
  rewrite (ring_runs_eq pool la km M Rk Sl 9 _ r9 E9 N9), (ring_runs_eq pool la km M Rk Sl 4 _ r4 E4 N4), R9, R4.
  assert (L9 : map (rd_lid m' pool) (filter (fun k => OW.runs ge pool m k OW.LIDS) r9) = map (rd_lid m pool) (filter (fun k => OW.runs ge pool m k OW.LIDS) r9)).
  { apply map_ext_in. intros k I. apply filter_In in I as (I & _). apply (lid_eq pool km M Rk).
    - exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ E9) k I)).
    - intros ->. exact (N9 I). }
  rewrite L9. destruct (OW.all_some (map (rd_lid m pool) _)); [ | discriminate H ].
  destruct (OW.all_some (map (rd_bud m pool) _)) as [bs|] eqn:L4; [ | discriminate H ].
  rewrite (all_some_map _ _ (rd_bud m pool) (rd_bud m' pool) g _ bs); [ | | exact L4 ].
  2: { intros k I0. assert (IR : in_ring m pool k) by (exists la; eexists; split; [ exact Sl | split; [ exact R4 | exact I0 ] ]).
    apply filter_In in I0 as (I & U). apply (GB pool km k M Rk); [ | | exact U | exact IR ].
    - exact (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ E4) k I)).
    - intros ->. exact (N4 I). }
  injection H as <-. cbn [v_obj] in *. exists ob.
  split; [ destruct Cor as [E | E]; [ left; injection E as ->; reflexivity | right; exact E ] | ].
  split; [ intros Q; specialize (Cs Q); injection Cs as ->; reflexivity | ]. reflexivity.
Qed.
(* ---- 3. the surfaces ---- *)
Lemma on_part_iff : forall s, on_part ge m' s <-> on_part ge m s.
Proof.
  intros s. split; intros (hd & P & O); exists hd.
  - pose proof (proj1 (part_iff _ _ K hd) P) as P0. exact (conj P0 (proj1 (on_iff _ _ K hd s P0) O)).
  - exact (conj (proj2 (part_iff _ _ K hd) P) (proj2 (on_iff _ _ K hd s P) O)).
Qed.
Lemma srf : forall b o ch d, on_part ge m (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
  Mem.loadv ch m' (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))).
Proof. intros b o ch d (hd & P & O) D1 D2. exact (hk_surf _ _ K hd b o ch d P O D1 D2). Qed.
Ltac sr S := rewrite !(fun ch d => srf _ _ ch d S) by (cbn [size_chunk]; lia).
Lemma sobj_eq : forall s, on_part ge m s -> sobj m' s = sobj m s.
Proof. intros [] S; try reflexivity. unfold sobj. apply (srf _ _ _ _ S); cbn [size_chunk]; lia. Qed.
Lemma ds_at_eq : forall P s, on_part ge m s -> ds_at m P s -> ds_at m' P s.
Proof. intros P s S D b o -> N. rewrite (sobj_eq _ S) in N. unfold s16. sr S. exact (D b o eq_refl N). Qed.
Lemma fat_at_eq : forall s, on_part ge m s -> fat_at m s -> fat_at m' s.
Proof. intros s S D b o -> N. rewrite (sobj_eq _ S) in N. unfold s16. sr S. exact (D b o eq_refl N). Qed.
Lemma ds_eq : ds ge m -> ds ge m'.
Proof.
  intros (D1 & D2). split; intros s S; pose proof (proj1 (on_part_iff s) S) as S0; [ exact (ds_at_eq _ s S0 (D1 s S0)) | exact (fat_at_eq s S0 (D2 s S0)) ].
Qed.
Lemma off_box_eq : forall pool k, off_box ge pool m k -> off_box ge pool m' k.
Proof.
  intros pool k O s S E. pose proof (proj1 (on_part_iff s) S) as S0. rewrite (sobj_eq _ S0) in E. exact (ds_at_eq _ s S0 (O s S0 E)).
Qed.

(* ---- 4. H ---- *)
Lemma hold_of : forall v v', hold ge m -> rd_view ge m = Some v -> rd_view ge m' = Some v' ->
  v_unl v' = v_unl v -> v_lids v' = v_lids v ->
  holdv v' = true -> (v_unl v = true -> v_lids v <> [] -> held v' = false -> held v = false) -> hold ge m'.
Proof.
  intros v v' (D & v0 & pool & R0 & P & _ & O) R R' EU EL V Hh. rewrite R in R0. injection R0 as <-. split; [ exact (ds_eq D) | ].
  exists v', pool. split; [ exact R' | ]. split; [ exact P | ]. split; [ exact V | ].
  rewrite EU, EL. intros l Il U N. apply off_box_eq. apply (O l Il U). apply Hh; [ exact U | intros E | exact N ].
  rewrite E in Il. exact Il.
Qed.
Lemma hold_v : forall v, hold ge m -> rd_view ge m = Some v -> holdv v = true.
Proof. intros v (_ & v0 & _ & R0 & _ & V & _) R. rewrite R in R0. injection R0 as <-. exact V. Qed.

(* interact_text: he starts talking, the buddy's status becomes i *)
Definition ist_set (i : int) : Prop := forall pool mo k, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ ->
  OW.runs ge pool m k BUDS = true ->
  in_ring m pool k -> Mem.load Mint32 m' pool (k * OW.OSZ + O_INTST) = Some (Vint i).
Theorem start_hold : forall i v st sx sz ox oz, ist_set i -> hold ge m -> rd_view ge m = Some v -> his m' A_WAIT st sx sz ox oz (v_time v) ->
  talk v = false -> no_unl v -> isin (v_act v) STOPA = false -> near sx sz = true -> near ox oz = true ->
  hold ge m' /\ exists ob, rd_view ge m' = Some (mput (with_obj ob v) A_WAIT st sx sz ox oz (v_time v) (map (set_i (Int.unsigned i)) (v_buds v))).
Proof using K A.
  intros i v st sx sz ox oz I H R S T N Q N1 N2.
  destruct (hk_viewB (set_i (Int.unsigned i)) v A_WAIT st sx sz ox oz (v_time v)) as (ob & _ & _ & R'); [ | exact R | exact S | ].
  { intros pool km k M Rk Rj Nk U IR. apply (bud_set pool km M Rk k i Rj Nk). exact (I pool _ k M Rj (km_ne km Rk k Rj Nk) U IR). }
  split; [ | exists ob; exact R' ]. apply (hold_of v _ H R R' eq_refl eq_refl).
  - exact (keep_start (with_obj ob v) st sx sz ox oz _ (holdv_obj ob v T (hold_v v H R)) T N Q N1 N2).
  - intros _ _ _. exact (held_no v T).
Qed.

(* ---- 5. HoldMore ---- *)
Lemma whd_eq : forall c hd, wall_hd ge m' c hd -> wall_hd ge m c hd.
Proof.
  intros c hd (id & bp & I & S & L). exists id, bp. split; [ exact I | split; [ exact S | ] ].
  rewrite <- (part_same _ _ K id bp Mint32 c I S). exact L.
Qed.
Lemma whd_part : forall c hd, 0 <= c <= Ptrofs.max_unsigned -> wall_hd ge m c hd -> part_head ge m hd.
Proof.
  intros c hd C (id & bp & I & S & L). exists id, bp, (Ptrofs.repr c). split; [ exact I | split; [ exact S | ] ].
  cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by exact C. exact L.
Qed.
Lemma smiss_eq : forall s x y z r, on_part ge m s -> smiss m s x y z r -> smiss m' s x y z r.
Proof.
  intros s x y z r S H b o ->. destruct (H b o eq_refl) as (O & w & W & J). split; [ exact O | ]. exists w. split; [ | exact J ].
  rewrite <- W. pose proof (Ptrofs.unsigned_range o) as Uo.
  assert (Q : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m' b (u o + d) = CM.load ch m b (u o + d)).
  { intros ch d D1 D2. rewrite !CM.load_eq. pose proof (srf b o ch d S D1 D2) as E. cbn [Mem.loadv] in E.
    pose proof (size_chunk_pos ch).
    assert (X : u (Ptrofs.add o (Ptrofs.repr d)) = u o + d).
    { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia. }
    rewrite X in E. exact E. }
  unfold rd_wf. rewrite !Q by (cbn [size_chunk]; lia). reflexivity.
Qed.
Lemma off_at_eq : forall c at_, 0 <= c <= Ptrofs.max_unsigned -> off_at ge m c at_ -> off_at ge m' c at_.
Proof.
  intros c at_ C H hd s x y z r W O X Y Z R. apply whd_eq in W. pose proof (whd_part c hd C W) as P.
  pose proof (proj1 (on_iff _ _ K hd s P) O) as O0.
  apply smiss_eq; [ exists hd; exact (conj P O0) | exact (H hd s x y z r W O0 X Y Z R) ].
Qed.

(* his height and hitbox height are read after the step (FfWorld.ff_HH gives
   the second at every frame-world memory) *)
Definition hgt (m1 : mem) : Prop := exists b o h, gl ge m1 Mint32 OLP._gMarioObject 0 = Some (Vptr b o)
  /\ Mem.load Mfloat32 m1 b (u o + O_HHGT) = Some (Vsingle h) /\ btw 0 160 h = true.
Theorem hk_more : forall v v', more ge m -> rd_view ge m = Some v -> rd_view ge m' = Some v' ->
  v_unl v' = v_unl v -> v_lids v' = v_lids v ->
  his_y ge m' v' -> dlg_ok ge m' v' -> hgt m' -> (v_unl v = true -> v_lids v <> [] -> entry v' = true -> entry v = true) -> more ge m'.
Proof.
  intros v v' (v0 & pool & la & bk & R0 & Sp & Sl & Bk & BT & (W1 & W2 & W3) & _ & HB & _) R R' EU EL HY HD (gb & go & h & Lg & Lh & Bh) En.
  rewrite R in R0. injection R0 as <-. destruct A as (pool' & la' & km & M & Rk & Sl' & Out).
  pose proof (proj1 M) as Sp'. rewrite Sp in Sp'. injection Sp' as <-. rewrite Sl in Sl'. injection Sl' as <-.
  assert (Q4 := Bk). unfold ring_runs in Q4. destruct (OW.ring_i m pool la 4) as [r4|] eqn:E4; [ | discriminate Q4 ]. injection Q4 as Q4.
  pose proof (Out 4%nat r4 (or_introl eq_refl) E4) as N4.
  exists v', pool, la, bk. split; [ exact R' | ]. split; [ exact Sp | ]. split; [ exact Sl | ].
  split; [ rewrite (ring_runs_eq pool la km M Rk Sl 4 BUDS r4 E4 N4); exact Bk | ].
  split.
  { intros k I. pose proof I as I0. rewrite <- Q4 in I0. apply filter_In in I0 as (I0 & _).
    pose proof (proj1 (proj2 (ObjLoop.ring_i_spec _ _ _ _ _ E4) k I0)) as Rj. assert (Nk : k <> km) by (intros ->; exact (N4 I0)).
    destruct (BT k I) as ((t & Lt & Ht) & Dn). split; [ | rewrite (hk_pool _ _ K pool _ k HITBOX_DOWN_OFF Mfloat32 M Rj (km_ne km Rk k Rj Nk) ltac:(ing)); exact Dn ]. exists t. split.
    - rewrite (hk_pool _ _ K pool _ k O_INTERACT_TYPE Mint32 M Rj (km_ne km Rk k Rj Nk) ltac:(ing)). exact Lt.
    - destruct Ht as [Ht | (Ht & s & Ls & Hs)]; [ left; exact Ht | right ]. split; [ exact Ht | ]. exists s. split; [ | exact Hs ].
      rewrite (hk_pool _ _ K pool _ k O_SUBT Mint32 M Rj (km_ne km Rk k Rj Nk) ltac:(ing)). exact Ls. }
  split; [ split | split; [ exact HY | split; [ | exact HD ] ] ].
  - apply off_at_eq; [ vm_compute; split; discriminate | exact W1 ].
  - split. { rewrite EU, EL. intros U L E. apply off_at_eq; [ vm_compute; split; discriminate | exact (W2 U L (En U L E)) ]. }
    intros hd s x y z r W O X Y Z Cr. apply whd_eq in W. pose proof (whd_part C_STRIP hd ltac:(vm_compute; split; discriminate) W) as Q. pose proof (proj1 (on_iff _ _ K hd s Q) O) as O0.
    apply smiss_eq; [ exists hd; exact (conj Q O0) | exact (W3 hd s x y z r W O0 X Y Z Cr) ].
  - destruct HB as (bg & b & o & r & h0 & Sg & Lb & Lr & Br & _). pose proof (mslot_fw _ _ K _ _ M) as (_ & bg' & Sg' & Lb').
    rewrite Sg in Sg'. injection Sg' as <-. unfold gl in Lg. rewrite Sg, CM.load_eq in Lg.
    rewrite Lb' in Lg. injection Lg as <- <-. destruct M as (M1 & bg' & Sg' & Lm). rewrite Sg in Sg'. injection Sg' as <-.
    rewrite Lm in Lb. injection Lb as <- <-. exists bg, pool, (Ptrofs.repr (km * OW.OSZ)), r, h.
    split; [ exact Sg | ]. split; [ exact Lb' | ]. split; [ | exact (conj Br (conj Lh Bh)) ].
    rewrite (hk_rad _ _ K pool _ (conj M1 (ex_intro _ bg (conj Sg Lm)))). exact Lr.
Qed.
Theorem start_more : forall i v st sx sz ox oz, ist_set i -> hold ge m -> more ge m -> rd_view ge m = Some v ->
  his m' A_WAIT st sx sz ox oz (v_time v) ->
  talk v = false -> no_unl v -> isin (v_act v) STOPA = false -> near sx sz = true -> near ox oz = true ->
  (exists b y, Genv.find_symbol ge level_update._gMarioStates = Some b /\ Mem.load Mfloat32 m' b M_PY = Some (Vsingle y) /\ btw (-8000) 8000 y = true) ->
  hgt m' -> hold ge m' /\ more ge m'.
Proof using K A.
  intros i v st sx sz ox oz I H M R S T N Q N1 N2 Y G. destruct (start_hold i v st sx sz ox oz I H R S T N Q N1 N2) as (H' & ob & R').
  split; [ exact H' | ]. refine (hk_more v _ M R R' eq_refl eq_refl (fun _ => Y) _ G _); [ | intros _ _ E; discriminate E ].
  intros _. split; [ exact N1 | split; [ exact N2 | split; [ | exact Y ] ] ]. intros X. discriminate X.
Qed.
End STEP.

(* the buddy's status kept too *)
Section KEEP.
Variables m m' : mem.
Hypothesis K : HK m m'.
Hypothesis A : apart m.
Theorem hk_viewO : forall v a st sx sz ox oz tm, rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  exists ob, (ob = v_obj v \/ ob = 171) /\ (cut_same m m' -> ob = v_obj v)
    /\ rd_view ge m' = Some (mput (with_obj ob v) a st sx sz ox oz tm (v_buds v)).
Proof.
  intros v a st sx sz ox oz tm H S. pose proof (hk_viewB m m' K A (fun b => b) v a st sx sz ox oz tm) as X. rewrite map_id in X. apply X; [ | exact H | exact S ].
  intros pool km k M Rk R N U IR b B. rewrite (bud_eq m m' K pool km M Rk K k R N U IR). exact B.
Qed.
Corollary hk_view : forall v a st sx sz ox oz tm, cut_same m m' -> rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  rd_view ge m' = Some (mput v a st sx sz ox oz tm (v_buds v)).
Proof.
  intros v a st sx sz ox oz tm C H S. destruct (hk_viewO v a st sx sz ox oz tm H S) as (ob & _ & E & R). rewrite (E C) in R.
  destruct v. exact R.
Qed.

Theorem hk_hold : forall v a st sx sz ox oz tm, cut_same m m' -> hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  let v' := mput v a st sx sz ox oz tm (v_buds v) in
  holdv v' = true -> (v_unl v = true -> v_lids v <> [] -> held v' = false -> held v = false) ->
  hold ge m' /\ rd_view ge m' = Some v'.
Proof.
  intros v a st sx sz ox oz tm C H R S v' V Hh. pose proof (hk_view v a st sx sz ox oz tm C R S) as R'.
  split; [ exact (hold_of m m' K v v' H R R' eq_refl eq_refl V Hh) | exact R' ].
Qed.
(* nobody talks: sObjectCutscene does not matter *)
Definition after (v : view) (a st : Z) (sx sz ox oz : float32) (tm : Z) : Prop :=
  exists ob, (ob = v_obj v \/ ob = 171) /\ rd_view ge m' = Some (mput (with_obj ob v) a st sx sz ox oz tm (v_buds v)).
Theorem hk_holdO : forall v a st sx sz ox oz tm, hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  talk v = false -> (forall ob, holdv (mput (with_obj ob v) a st sx sz ox oz tm (v_buds v)) = true) ->
  hold ge m' /\ after v a st sx sz ox oz tm.
Proof.
  intros v a st sx sz ox oz tm H R S T V. destruct (hk_viewO v a st sx sz ox oz tm R S) as (ob & O & _ & R').
  split; [ | exists ob; exact (conj O R') ]. apply (hold_of m m' K v _ H R R' eq_refl eq_refl (V ob)).
  intros _ _ _. exact (held_no v T).
Qed.

(* no talk and no unlocked lid *)
Theorem quiet_hold : forall v a st sx sz ox oz tm, hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  talk v = false -> no_unl v ->
  (Z.testbit tm T_REQ = true -> isin a STOPA = true \/ isin (v_cut v) STOPC && msg0 v = true) ->
  hold ge m' /\ after v a st sx sz ox oz tm.
Proof.
  intros v a st sx sz ox oz tm H R S T N Q. apply (hk_holdO v a st sx sz ox oz tm H R S T). intros ob.
  exact (keep_quiet (with_obj ob v) a st sx sz ox oz tm (holdv_obj ob v T (hold_v m v H R)) T N Q).
Qed.
(* time stop kept, and his action before is none of STOPA *)
Corollary move_hold : forall v a st sx sz ox oz, hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz (v_time v) ->
  talk v = false -> no_unl v -> isin (v_act v) STOPA = false ->
  hold ge m' /\ after v a st sx sz ox oz (v_time v).
Proof.
  intros v a st sx sz ox oz H R S T N Q. apply (hk_holdO v a st sx sz ox oz _ H R S T). intros ob.
  exact (keep_move (with_obj ob v) a st sx sz ox oz (holdv_obj ob v T (hold_v m v H R)) T N Q).
Qed.
(* ACT_PUTTING_ON_CAP: it goes on, or it has dropped the request *)
Corollary stop_hold : forall v a st sx sz ox oz tm, hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz tm ->
  talk v = false -> no_unl v -> a = 4925 \/ Z.testbit tm T_REQ = false ->
  hold ge m' /\ after v a st sx sz ox oz tm.
Proof.
  intros v a st sx sz ox oz tm H R S T N Q. apply (hk_holdO v a st sx sz ox oz tm H R S T). intros ob.
  exact (keep_stop (with_obj ob v) a st sx sz ox oz tm (holdv_obj ob v T (hold_v m v H R)) T N Q).
Qed.
(* the lids are removed but still in the ring *)
Theorem box_hold : forall v a st sx sz ox oz, hold ge m -> rd_view ge m = Some v -> his m' a st sx sz ox oz (v_time v) ->
  talk v = false -> v_unl v = true -> (forall l, In l (v_lids v) -> gone l = true) -> box v = true -> btw (-2000) 2000 ox = true ->
  hold ge m' /\ after v a st sx sz ox oz (v_time v).
Proof.
  intros v a st sx sz ox oz H R S T U L B X. apply (hk_holdO v a st sx sz ox oz _ H R S T). intros ob.
  exact (keep_box (with_obj ob v) a st sx sz ox oz (holdv_obj ob v T (hold_v m v H R)) T U L B X).
Qed.
(* he talks *)
Theorem talk_hold : forall v st sx sz ox oz, cut_same m m' -> hold ge m -> rd_view ge m = Some v -> his m' (v_act v) st sx sz ox oz (v_time v) ->
  talk v = true -> near sx sz = true -> near ox oz = true -> (v_act v = A_READ -> st = if v_st v =? 8 then 8 else v_st v + 1) ->
  hold ge m' /\ rd_view ge m' = Some (mput v (v_act v) st sx sz ox oz (v_time v) (v_buds v)).
Proof.
  intros v st sx sz ox oz C H R S T N1 N2 Q.
  apply (hk_hold v (v_act v) st sx sz ox oz _ C H R S); [ exact (keep_talk v st sx sz ox oz (hold_v m v H R) T N1 N2 Q) | ].
  intros _ _ N. destruct (held v) eqn:E; [ | reflexivity ]. rewrite <- N. symmetry. clear N. unfold held in E |- *.
  cbn [mput v_act v_st v_sx v_sz v_ox v_oz v_time v_buds v_cut v_obj].
  repeat (apply andb_prop in E as (E & ?)). rewrite N1, N2, E, (Q (proj1 (Z.eqb_eq _ _) E)).
  match goal with F : (v_st v =? 8) = true |- _ => rewrite F end.
  repeat (apply andb_true_intro; split); try assumption; reflexivity.
Qed.

End KEEP.

(* ---- 6. from a frame-world row's footprint ---- *)
Section OFF.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Definition cam_off (m : mem) (rl : list (option val)) : Prop := forall bc b o, Genv.find_symbol ge CA._gCamera = Some bc ->
  Mem.load Mint32 m bc 0 = Some (Vptr b o) -> Plt b (Mem.nextblock m) /\ roff rl b (u o + C_CUT) 1.

Lemma not_rblk : forall rl b z n, ~ rblk rl b -> roff rl b z n.
Proof. intros rl b z n H b' o s I. left. intros ->. apply H. exists o. exact (regs_in _ _ _ _ I). Qed.
Lemma sym_ne : forall id id' b b', id <> id' -> Genv.find_symbol ge id = Some b -> Genv.find_symbol ge id' = Some b' -> b <> b'.
Proof. intros id id' b b' N S S'. exact (Genv.global_addresses_distinct ge N S S'). Qed.
Lemma ids_off : forall m d id b, ffw_facts ge bm m d -> In id (CA._sObjectCutscene :: hk_ids) -> Genv.find_symbol ge id = Some b -> ~ rblk (ff_rl_of bm d) b.
Proof.
  intros m d id b F I S R.
  assert (N : forall id', existsb (Pos.eqb id') (CA._sObjectCutscene :: hk_ids) = false -> Genv.find_symbol ge id' = Some b -> False).
  { intros id' E S'. apply (sym_ne id id' b b); try assumption; [ | reflexivity ]. intros ->.
    assert (X : existsb (Pos.eqb id') (CA._sObjectCutscene :: hk_ids) = true) by (apply existsb_exists; exists id'; split; [ exact I | apply Pos.eqb_refl ]).
    congruence. }
  destruct (ffw_rl_cases ge bm m d b F R) as [-> | [-> | [-> | (id' & I' & S')]]].
  - exact (N level_update._gMarioStates ltac:(vm_compute; reflexivity) Hbm).
  - exact (N OLP._gObjectPool ltac:(vm_compute; reflexivity) (ff_Spool _ _ _ _ F)).
  - pose proof (Genv.genv_symb_range ge id S) as G. pose proof (ff_Dbt _ _ _ _ F). unfold Plt, Ple in *. lia.
  - refine (N id' _ S'). clear -I'. unfold ffw_reg_ids in I'. cbn [In] in I'.
    repeat (destruct I' as [<- | I']; [ vm_compute; reflexivity | ]). destruct I'.
Qed.

Theorem off_hk : forall m m' d, ffw_facts ge bm m d -> Ple (Genv.genv_next ge) (Mem.nextblock m) ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = gl ge m Mint32 OLP._gMarioObject 0 ->
  cam_off m (ff_rl_of bm d) -> (exists j, u (fw_oo d) = j * OW.OSZ) ->
  (* KbRow's OFF and OBJ *)
  keepR (ff_rl_of bm d) m m' ->
  (forall ch z, z + size_chunk ch <= u (fw_oo d) \/ u (fw_oo d) + SZ_OBJECT <= z -> same m m' ch (fw_bo d) z) ->
  (* not in the row yet *)
  same m m' Mfloat32 (fw_bo d) (u (fw_oo d) + O_HRAD) ->
  HK m m'.
Proof.
  intros m m' d F GN MO CO (j & J) OFF OBJ RAD.
  assert (MS : forall pool mo, mslot m pool mo -> pool = fw_bo d /\ mo = fw_oo d).
  { intros pool mo (Sp & g & Sg & L). unfold gl in MO. rewrite Sg, CM.load_eq, L in MO. pose proof (ff_Lo _ _ _ _ F) as Lo.
    change FFW_OBJ with MARIOOBJ_OFF in Lo. rewrite Lo in MO. injection MO as -> ->. auto. }
  assert (GB : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m))
    by (intros id b S; pose proof (Genv.genv_symb_range ge id S); unfold Plt, Ple in *; lia).
  assert (PO : forall pool mo k c ch, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> 0 <= c /\ c + size_chunk ch <= 608 -> same m m' ch pool (k * OW.OSZ + c)).
  { intros pool mo k c ch M R N (C1 & C2). destruct (MS _ _ M) as (-> & ->). apply OBJ. rewrite J in *. unfold SZ_OBJECT, OW.OSZ in *. lia. }
  pose proof (ff_W _ _ _ _ F) as (_ & _ & W3 & W4 & _).
  split; [ split | ].
  - intros id b ch z I S. apply OFF; [ exact (GB id b S) | exact (not_rblk _ _ _ _ (ids_off m d id b F (or_intror I) S)) ].
  - intros b S. left. apply OFF; [ exact (GB _ b S) | exact (not_rblk _ _ _ _ (ids_off m d _ b F (or_introl eq_refl) S)) ].
  - intros bc b o S L. destruct (CO bc b o S L) as (V & R). exact (OFF Mint8unsigned b _ V R).
  - intros pool mo k dd ch M R N I. apply (PO pool mo k dd ch M R N). clear -I. unfold slot_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; vm_compute; split; discriminate | ]). destruct I.
  - intros pool mo M. destruct (MS _ _ M) as (-> & ->). exact RAD.
  - intros hd b o dd P N D. pose proof (W3 hd P) as W. clear P. induction N as [ b o | b o nx b' o' L N IH ].
    + inversion W as [| bn on nx V O L W' ]; subst. unfold samev, same. apply OFF; [ exact V | exact (O dd D) ].
    + inversion W as [| bn on nx' V O L' W' ]; subst. rewrite L in L'. injection L' as <-. exact (IH W').
  - intros hd b o ch dd P O D1 D2. destruct (W4 hd _ P O) as (b' & o' & E & V & Oo & R & _). injection E as <- <-.
    unfold samev, same. apply OFF; [ exact V | ]. pose proof (size_chunk_pos ch) as Sz. pose proof (Ptrofs.unsigned_range o) as Uo.
    unfold SZ_SURFACE in *. assert (EM : Ptrofs.modulus = 4294967296) by reflexivity. assert (MU : Ptrofs.max_unsigned = 4294967295) by reflexivity.
    assert (X : u (Ptrofs.add o (Ptrofs.repr dd)) = u o + dd).
    { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr dd) by lia. apply Ptrofs.unsigned_repr. lia. }
    rewrite X. apply (roff_sub _ _ _ _ _ _ R); lia.
  - intros pool mo k M R N _ _. apply (PO pool mo k O_INTST Mint32 M R N). vm_compute. split; discriminate.
Qed.
End OFF.

(* ---- 7. from MarioFoot.MF ---- *)
(* Mario touches no buddy: none is in his collided list, none on the buddies' ring at a cannon's height.
   FOUND: without `in_ring' the second half also spoke of freed slots, of which no clause of H says anything *)
Definition bud_free (m : mem) : Prop := forall pool mo k, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ ->
  OW.runs ge pool m k BUDS = true -> ~ MarioFoot.in_coll m pool mo k /\ (in_ring m pool k -> ~ MarioFoot.touched m pool mo k).
Lemma node_mf : forall m hd b o, node m hd b o -> MarioFoot.node m hd b o.
Proof. intros m hd b o N. induction N; [ constructor | econstructor; eassumption ]. Qed.
Theorem mf_hk0 : forall bm m m' km, MarioFoot.MFw ge bm m m' -> CollSlots.used_slot bm m -> 0 <= km < OW.NSLOT ->
  gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) -> HK0 m m'.
Proof.
  intros bm m m' km F U Rk G Mo.
  assert (ML : forall pool mo, mslot m pool mo -> Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo)).
  { intros pool mo (_ & g & Sg & L). unfold gl in G. rewrite Sg, CM.load_eq, L in G. symmetry. exact G. }
  assert (AP : forall pool mo k, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> MarioFoot.apart_mo mo k).
  { intros pool mo k M R N. rewrite (Mo pool mo M) in *. unfold MarioFoot.apart_mo.
    rewrite Ptrofs.unsigned_repr in * by (change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT, OW.OSZ in *; lia).
    unfold OW.OSZ in *. lia. }
  split.
  - intros id b ch z J S. apply (MarioFoot.mf_gl _ _ _ _ F id b ch z); [ | exact S ].
    assert (C : forallb (fun x => existsb (Pos.eqb x) MarioFoot.mf_ids) hk_ids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) C id J) as X. cbv beta in X. apply existsb_exists in X as (y & Iy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Iy.
  - intros b S. exact (MarioFoot.mf_cut _ _ _ _ F b S).
  - intros bc b o S L. exact (MarioFoot.mf_cam _ _ _ _ F bc b o S L).
  - intros pool mo k d ch M R N J. apply (MarioFoot.mf_pool _ _ _ _ F U pool mo k d ch (ML _ _ M) R (AP _ _ _ M R N)).
    clear -J. unfold slot_cells in J. cbn [In] in J.
    repeat (destruct J as [J | J]; [ injection J as <- <-; vm_compute; tauto | ]). destruct J.
  - intros pool mo M. exact (MarioFoot.mf_rad _ _ _ _ F pool mo (ML _ _ M)).
  - intros hd b o d P N D. exact (MarioFoot.mf_node _ _ _ _ F hd b o d P (node_mf _ _ _ _ N) D).
  - intros hd b o ch d P O D1 D2. exact (MarioFoot.mf_surf _ _ _ _ F hd b o ch d P O D1 D2).
Qed.
Corollary mf_hk : forall bm m m' km, MarioFoot.MFw ge bm m m' -> CollSlots.used_slot bm m -> 0 <= km < OW.NSLOT ->
  gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) ->
  (forall pool mo k, mslot m pool mo -> 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> OW.runs ge pool m k BUDS = true -> in_ring m pool k ->
     same m m' Mint32 pool (k * OW.OSZ + O_INTST)) -> HK m m'.
Proof. intros bm m m' km F U Rk G Mo I. split; [ exact (mf_hk0 bm m m' km F U Rk G Mo) | exact I ]. Qed.
Corollary free_hk : forall bm m m' km, MarioFoot.MFw ge bm m m' -> CollSlots.used_slot bm m -> 0 <= km < OW.NSLOT ->
  gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) -> bud_free m -> HK m m'.
Proof.
  intros bm m m' km F U Rk G Mo B. apply (mf_hk bm m m' km F U Rk G Mo). intros pool mo k M R N Ru Ir.
  assert (ML : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo)).
  { destruct M as (_ & g & Sg & L). unfold gl in G. rewrite Sg, CM.load_eq, L in G. symmetry. exact G. }
  destruct (MarioFoot.mf_ist _ _ _ _ F U pool mo k ML R) as [E | T]; [ | exact E | destruct (proj2 (B pool mo k M R N Ru) Ir (proj1 T)) ].
  rewrite (Mo pool mo M) in *. unfold MarioFoot.apart_mo.
  rewrite Ptrofs.unsigned_repr in * by (change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT, OW.OSZ in *; lia).
  unfold OW.OSZ in *. lia.
Qed.
End HK.
