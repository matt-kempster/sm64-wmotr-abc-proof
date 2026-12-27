(* ======================================================================= *)
(* SavePin.v -- the save file number is 1..4 (coordinator, 2026-12-26).     *)
(*   LidView.sav_ok asks it, for the read of the cannon's bit in the save    *)
(*   file; FfWorld.lvl_w pins the course number only.  Any of the four       *)
(*   files, not a fixed one.  True at the real start: LidStart.              *)
(*   pins: moreover update_camera's init_camera, which zeroes a cutscene and *)
(*   leaves its clock and shot, runs only with no cutscene on (cam_ini):     *)
(*   CAM_MOVE_INIT_CAMERA (0x0800) is set by reset_camera at the entry only, *)
(*   where Camera.cutscene is 0, and the first update_camera clears it.      *)
(*   cut_no (2026-12-27): neither Camera.cutscene nor sObjectCutscene is    *)
(*   CUTSCENE_CAP_SWITCH_PRESS (161): only the cap switch asks for it        *)
(*   (behaviors/capswitch.inc.c), and WMotR has none.  Its shot is the only  *)
(*   way from the camera to save_file_do_save (CamStep.r_unl).               *)
(*   cut_no also: gCamera is not NULL.  With NULL there CamStep.Hcam is      *)
(*   FALSE (update_camera points gCamera at a Camera whose cutscene H never  *)
(*   saw; and with no current area the statement does not run at all).       *)
(*   low_y (2026-12-27): his height at the entry, for EmaEntry.entry_drop:   *)
(*   while a lid of an unlocked level is there and he is at the entry point   *)
(*   in 6450, his y is at least 2600 until his update, then 1669, the level floor under (-67, -16)       *)
(*   (entry_floors).  Gated on the lid too: without it the platform move is   *)
(*   a counterexample (nothing says gMarioPlatform is NULL there), and only  *)
(*   that frame needs his height.  His own update: PROVED, EmaEntry.low_step *)
(*   (low_y before execute_mario_action gives low_y after it: the floor      *)
(*   there is at 1669 or higher, BuddyGeo.etop, and he is on or over it).    *)
(*   same_y (2026-12-27): with his object beside the buddy, his state's y is *)
(*   his object's (HoldFrame.weq is the same of x and z).  TalkNear asks it  *)
(*   before execute_mario_action.  Gated as weq is: the platform move and    *)
(*   the pole's push find him elsewhere.  LEFT to his own update: the copy   *)
(*   at its end (copy_mario_state_to_object) writes the object's y           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia Bool List Reals.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require save_file camera level_update object_list_processor.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlat.
Import ListNotations.
Local Open Scope Z_scope.

Definition sav_pin (ge : genv) (m : mem) : Prop :=
  exists f, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4.
Definition sav_pin_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mint16signed save_file._gCurrSaveFileNum 0 with
  | Some (Vint f) => (1 <=? Int.signed f) && (Int.signed f <=? 4) | _ => false end.
Lemma sav_pin_b_ok : forall ge m, sav_pin_b ge m = true -> sav_pin ge m.
Proof.
  intros ge m H. unfold sav_pin_b in H. destruct (gl _ _ _ _ _) as [[| f | | | | ]|] eqn:E; try discriminate H.
  apply andb_prop in H as (A & B). apply Z.leb_le in A, B. exists f. auto.
Qed.
(* a step that leaves the cell alone keeps it *)
Lemma sav_pin_gl : forall (ge : genv) m m', (forall x, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some x -> gl ge m' Mint16signed save_file._gCurrSaveFileNum 0 = Some x) ->
  sav_pin ge m -> sav_pin ge m'.
Proof. intros ge m m' K (f & L & R). exists f. exact (conj (K _ L) R). Qed.
Lemma sav_pin_ld : forall (ge : genv) m m', (forall b, Genv.find_symbol ge save_file._gCurrSaveFileNum = Some b ->
    Mem.load Mint16signed m' b 0 = Mem.load Mint16signed m b 0) -> sav_pin ge m -> sav_pin ge m'.
Proof.
  intros ge m m' K. apply sav_pin_gl. intros x L. unfold gl in *. destruct (Genv.find_symbol ge save_file._gCurrSaveFileNum) as [b|]; [ | discriminate L ].
  rewrite CM.load_eq in *. rewrite (K b eq_refl). exact L.
Qed.
Definition cam_ini (ge : genv) (m : mem) : Prop :=
  exists f, gl ge m Mint16signed CA._gCameraMovementFlags 0 = Some (Vint f) /\ (Int.testbit f 11 = false \/ rd_cut ge m = Some 0).
Definition CAPSW : Z := 161.
Definition rd_obj (ge : genv) (m : mem) : option Z := zu (gl ge m Mint8unsigned CA._sObjectCutscene 0).
(* rd_cut is -1 when gCamera is NULL (2026-12-27): in the game it is NULL only
   before the area's camera is made; a frame that starts so changes gCamera *)
Definition cut_no (ge : genv) (m : mem) : Prop := rd_cut ge m <> Some CAPSW /\ rd_obj ge m <> Some CAPSW /\ rd_cut ge m <> Some (-1).
Definition cam_pin (ge : genv) (m : mem) : Prop := cam_ini ge m /\ cut_no ge m.
Definition is_cap (o : option Z) : bool := match o with Some c => c =? CAPSW | None => false end.
Lemma is_cap_ok : forall o, is_cap o = false -> o <> Some CAPSW.
Proof. intros o H ->. discriminate H. Qed.
Definition is_nc (o : option Z) : bool := match o with Some c => c =? -1 | None => false end.
Lemma is_nc_ok : forall o, is_nc o = false -> o <> Some (-1).
Proof. intros o H ->. discriminate H. Qed.
(* his height at the entry *)
Definition M_PY : Z := 64.
Definition low_at (v : view) : bool := entry v && v_unl v && match v_lids v with nil => false | _ => true end.
Definition hgt (ge : genv) (m : mem) : option val := gl ge m Mfloat32 level_update._gMarioStates M_PY.
(* 2026-12-27: his height there has a stage.  Until his own update in the frame he
   is at Y_ENT or more (the real start: 2669, WMotREntry.entry_y_val; nobody writes
   his y before it).  After it he fell one step, and the lids are gone at the
   unload: Y_FL, the floor under the point, is all that is said (HoldFrame.thr) *)
Definition Y_ENT : Z := 2600.
Definition Y_FL : Z := 1669.
Definition low_y (c : Z) (ge : genv) (m : mem) : Prop := forall v, rd_view ge m = Some v -> low_at v = true ->
  exists y, hgt ge m = Some (Vsingle y) /\ Float32.cmp Cle (fi c) y = true.
Definition low_y_b (c : Z) (ge : genv) (m : mem) : bool := match rd_view ge m with
  | Some v => negb (low_at v) || match hgt ge m with Some (Vsingle y) => Float32.cmp Cle (fi c) y | _ => false end
  | None => true end.
Lemma low_y_b_ok : forall c ge m, low_y_b c ge m = true -> low_y c ge m.
Proof.
  intros c ge m H v V A. unfold low_y_b in H. rewrite V, A in H. cbn [negb orb] in H.
  destruct (hgt ge m) as [[| | | | y |]|]; try discriminate H. exists y. auto.
Qed.
Lemma low_gl : forall {c : Z} (ge : genv) m m', (forall x, hgt ge m = Some x -> hgt ge m' = Some x) ->
  (forall w, rd_view ge m' = Some w -> low_at w = true -> exists v, rd_view ge m = Some v /\ low_at v = true) -> low_y c ge m -> low_y c ge m'.
Proof. intros c ge m m' K E L w W A. destruct (E w W A) as (v & V & B). destruct (L v V B) as (y & Y & C). exists y. exact (conj (K _ Y) C). Qed.
(* his object's height, and that it is his state's beside the buddy *)
Definition nr (v : view) : bool := near (v_ox v) (v_oz v).
Definition hob (ge : genv) (m : mem) (x : val) : Prop := exists pool k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
  /\ 0 <= k < ObjWorld.NSLOT /\ gl ge m Mint32 object_list_processor._gMarioObject 0 = Some (ObjWorld.slot_v pool k)
  /\ Mem.load Mfloat32 m pool (k * ObjWorld.OSZ + 164) = Some x.
Definition same_y (ge : genv) (m : mem) : Prop := forall v, rd_view ge m = Some v -> nr v = true ->
  exists y, hgt ge m = Some (Vsingle y) /\ hob ge m (Vsingle y).
(* the view after asks no more than the one before *)
Definition gates (ge : genv) (m m' : mem) : Prop := forall w, rd_view ge m' = Some w ->
  exists v, rd_view ge m = Some v /\ (low_at w = true -> low_at v = true) /\ (nr w = true -> nr v = true).
Lemma same_y_gl : forall (ge : genv) m m', (forall x, hgt ge m = Some x -> hgt ge m' = Some x) -> (forall x, hob ge m x -> hob ge m' x) ->
  (forall w, rd_view ge m' = Some w -> nr w = true -> exists v, rd_view ge m = Some v /\ nr v = true) -> same_y ge m -> same_y ge m'.
Proof. intros ge m m' K Kb E L w W A. destruct (E w W A) as (v & V & B). destruct (L v V B) as (y & Y & C). exists y. exact (conj (K _ Y) (Kb _ C)). Qed.
Lemma hob_mk : forall (ge : genv) m m' x, (forall y, gl ge m Mint32 object_list_processor._gMarioObject 0 = Some y -> gl ge m' Mint32 object_list_processor._gMarioObject 0 = Some y) ->
  (forall pool k, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> 0 <= k < ObjWorld.NSLOT ->
     gl ge m Mint32 object_list_processor._gMarioObject 0 = Some (ObjWorld.slot_v pool k) ->
     Mem.load Mfloat32 m pool (k * ObjWorld.OSZ + 164) = Some x -> Mem.load Mfloat32 m' pool (k * ObjWorld.OSZ + 164) = Some x) -> hob ge m x -> hob ge m' x.
Proof. intros ge m m' x K1 K2 (pool & k & S & Hk & L & Y). exists pool, k. exact (conj S (conj Hk (conj (K1 _ L) (K2 pool k S Hk L Y)))). Qed.
(* a step whose view is known *)
Lemma low_vw : forall (ge : genv) m m' v w, rd_view ge m = Some v -> rd_view ge m' = Some w -> (low_at w = true -> low_at v = true) ->
  (nr w = true -> nr v = true) -> gates ge m m'.
Proof. intros ge m m' v w V W E N w0 W0. rewrite W in W0. injection W0 as <-. exists v. auto. Qed.
Local Transparent Float32.cmp Float32.compare.
(* a lower bound follows, and none is needed where no lid is left *)
Lemma low_weak : forall ge m, low_y Y_ENT ge m -> low_y Y_FL ge m.
Proof.
  intros ge m L v V A. destruct (L v V A) as (y & Y & Lo). exists y. split; [ exact Y | ].
  assert (F1 : Binary.is_finite 24 128 (fi Y_FL) = true) by (vm_compute; reflexivity).
  assert (F2 : Binary.is_finite 24 128 (fi Y_ENT) = true) by (vm_compute; reflexivity).
  assert (M : Float32.cmp Cle (fi Y_FL) (fi Y_ENT) = true) by (vm_compute; reflexivity). apply (LidPlat.le_R _ _ F1 F2) in M.
  destruct (Binary.is_finite 24 128 y) eqn:Fy.
  - apply (LidPlat.le_R _ _ F2 Fy) in Lo. pose proof (Rle_trans _ _ _ M Lo) as Q.
    unfold Float32.cmp, Float32.compare. rewrite Binary.Bcompare_correct by assumption.
    destruct (Raux.Rcompare_spec (Binary.B2R 24 128 (fi Y_FL)) (Binary.B2R 24 128 y)) as [X | X | X]; [ reflexivity | reflexivity | destruct (Rlt_not_le _ _ X Q) ].
  - destruct y as [s | [|] | s pl e | s mm e Hb]; try discriminate Fy; [ vm_compute in Lo; discriminate Lo | vm_compute; reflexivity | vm_compute in Lo; discriminate Lo ].
Qed.
Lemma low_void : forall c ge m, (forall v, rd_view ge m = Some v -> low_at v = false) -> low_y c ge m.
Proof. intros c ge m N v V A. rewrite (N v V) in A. discriminate A. Qed.
(* what EmaEntry asks, given his_y's upper bound *)
Lemma low_over : forall c ge m v y, low_y c ge m -> rd_view ge m = Some v -> entry v = true -> v_unl v = true -> v_lids v <> nil ->
  hgt ge m = Some (Vsingle y) -> Float32.cmp Cle y (fi 8000) = true -> btw c 8000 y = true.
Proof.
  intros c ge m v y L V En Un N Y Hi. assert (A : low_at v = true) by (unfold low_at; rewrite En, Un; destruct (v_lids v); [ destruct (N eq_refl) | reflexivity ]).
  destruct (L v V A) as (y' & Y' & Lo). rewrite Y in Y'. injection Y' as <-. unfold btw. rewrite Lo, Hi. reflexivity.
Qed.
(* the static floors over or under the entry point: the death plane and a level one at 1669 *)
Definition over_pt (px pz : Z) (t : WMotRLevel.tri) : bool :=
  let '(x1, _, z1) := WMotRLevel.t_v1 t in let '(x2, _, z2) := WMotRLevel.t_v2 t in let '(x3, _, z3) := WMotRLevel.t_v3 t in
  (0 <=? (z1 - pz) * (x2 - x1) - (x1 - px) * (z2 - z1)) && (0 <=? (z2 - pz) * (x3 - x2) - (x2 - px) * (z3 - z2)) && (0 <=? (z3 - pz) * (x1 - x3) - (x3 - px) * (z1 - z3)).
Lemma entry_floors : flat_map (fun t => if WMotRLevel.is_floor t && over_pt (-67) (-16) t then [(WMotRLevel.tri_ylo t, WMotRLevel.tri_yhi t)] else []) WMotRLevel.static_tris
  = [(-8191, -8191); (1669, 1669)].
Proof. vm_compute. reflexivity. Qed.
(* the check: he is not beside the buddy (the real start) *)
Definition same_y_b (ge : genv) (m : mem) : bool := match rd_view ge m with Some v => negb (nr v) | None => true end.
Lemma same_y_b_ok : forall ge m, same_y_b ge m = true -> same_y ge m.
Proof. intros ge m H v V A. unfold same_y_b in H. rewrite V, A in H. discriminate H. Qed.
Definition pins (c : Z) (ge : genv) (m : mem) : Prop := sav_pin ge m /\ cam_pin ge m /\ low_y c ge m /\ same_y ge m.
Lemma pins_weak : forall ge m, pins Y_ENT ge m -> pins Y_FL ge m.
Proof. intros ge m (A & B & C & E). exact (conj A (conj B (conj (low_weak ge m C) E))). Qed.
Definition pins_b (c : Z) (ge : genv) (m : mem) : bool := same_y_b ge m && (low_y_b c ge m && (sav_pin_b ge m && negb (is_cap (rd_cut ge m)) && negb (is_cap (rd_obj ge m)) && negb (is_nc (rd_cut ge m)) &&
  match gl ge m Mint16signed CA._gCameraMovementFlags 0 with
  | Some (Vint f) => negb (Int.testbit f 11) || match rd_cut ge m with Some c => c =? 0 | None => false end | _ => false end)).
Lemma pins_b_ok : forall c ge m, pins_b c ge m = true -> pins c ge m.
Proof.
  intros lo ge m H. unfold pins_b in H. apply andb_prop in H as (Sm & H). apply same_y_b_ok in Sm. apply andb_prop in H as (Lw & H). apply low_y_b_ok in Lw. apply andb_prop in H as (A & B).
  apply andb_prop in A as (A & N3). apply andb_prop in A as (A & N2). apply andb_prop in A as (A & N1). apply negb_true_iff in N1, N2, N3.
  split; [ exact (sav_pin_b_ok ge m A) | split; [ | exact (conj Lw Sm) ] ]. split; [ | exact (conj (is_cap_ok _ N1) (conj (is_cap_ok _ N2) (is_nc_ok _ N3))) ].
  destruct (gl _ _ _ _ _) as [[| f | | | | ]|] eqn:E; try discriminate B. exists f. split; [ exact E | ].
  apply orb_prop in B as [B | B]; [ left; apply negb_true_iff; exact B | right ].
  destruct (rd_cut ge m) as [c|]; [ | discriminate B ]. apply Z.eqb_eq in B. subst c. reflexivity.
Qed.
Lemma pins_gl : forall {c : Z} (ge : genv) m m',
  (forall id x, id = save_file._gCurrSaveFileNum \/ id = CA._gCameraMovementFlags -> gl ge m Mint16signed id 0 = Some x -> gl ge m' Mint16signed id 0 = Some x) ->
  rd_cut ge m' = rd_cut ge m -> rd_obj ge m' = rd_obj ge m -> (forall x, hgt ge m = Some x -> hgt ge m' = Some x) -> (forall x, hob ge m x -> hob ge m' x) ->
  gates ge m m' -> pins c ge m -> pins c ge m'.
Proof.
  intros lo ge m m' K C O Ky Kb Ev (S & ((f & L & F) & N) & Lw & Sm). split; [ apply (sav_pin_gl ge m m'); [ intros x; apply K; left; reflexivity | exact S ] | split; [ | split; [ apply (low_gl ge m m' Ky); [ | exact Lw ] | apply (same_y_gl ge m m' Ky Kb); [ | exact Sm ] ];
    intros w W A; destruct (Ev w W) as (v & V & E1 & E2); exists v; auto ] ].
  split; [ | unfold cut_no; rewrite C, O; exact N ].
  exists f. rewrite C. exact (conj (K _ _ (or_intror eq_refl) L) F).
Qed.
Lemma view_cut : forall ge m v, rd_view ge m = Some v -> rd_cut ge m = Some (v_cut v).
Proof.
  intros ge m v H. unfold rd_view in H.
  repeat match type of H with
  | match rd_cut ge m with Some _ => _ | None => None end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate H end.
  destruct (rd_cut ge m) as [c|]; [ | discriminate H ].
  repeat match type of H with match ?A with _ => _ end = Some _ => destruct A; try discriminate H end.
  injection H as <-. reflexivity.
Qed.
Lemma view_obj : forall ge m v, rd_view ge m = Some v -> rd_obj ge m = Some (v_obj v).
Proof.
  intros ge m v H. unfold rd_view in H. unfold rd_obj.
  repeat match type of H with
  | match zu (gl ge m Mint8unsigned CA._sObjectCutscene 0) with Some _ => _ | None => None end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate H end.
  destruct (zu (gl ge m Mint8unsigned CA._sObjectCutscene 0)) as [c|]; [ | discriminate H ].
  repeat match type of H with match ?A with _ => _ end = Some _ => destruct A; try discriminate H end.
  injection H as <-. reflexivity.
Qed.
