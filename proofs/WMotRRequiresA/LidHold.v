(* ======================================================================= *)
(* LidHold.v -- clause H (docs/spawn-pool-plan.md section 3): Mario is not   *)
(* on a cannon lid that despawns.                                           *)
(*                                                                          *)
(* In words.  While a cannon lid is in the surface ring and the save file   *)
(* says "cannon unlocked", one of these holds for that lid:                 *)
(*   D0  it has not run yet (unlocked at entry), Mario is still where he    *)
(*       entered (entry), and time is not stopped;                          *)
(*   D1  its first update removed it, Mario's object is within 2000 of the  *)
(*       level's middle (x), and time is not stopped (box);                 *)
(*   D2  Mario is held: he reads the buddy's dialog (state 8) beside the    *)
(*       buddy, the buddy waits for the camera, no time stop is requested,  *)
(*       and the camera shot's clock is at most the lid's clock.            *)
(* What makes D2 start: a buddy past idle has Mario waiting or reading      *)
(* beside it (hv_talk); a requested time stop has an owner (hv_stop).       *)
(*                                                                          *)
(* The clause is a boolean on the values H reads (view), so a step that     *)
(* leaves those cells alone keeps it.  Two facts about surfaces are Props:  *)
(* ds (a floor of a dynamic object is off the strip beside the buddy) and    *)
(* off_box (D0, D1: the lid's surfaces are over 2500 from the middle).      *)
(* D1 allows the lid's surfaces to be loaded: that they are not needs the    *)
(* value of sqrtf (is Mario within 1000?), which nothing here gives.         *)
(*   hold_T1     a lid removed in this frame: no stop is requested           *)
(*   clk_*       the lid's clock, one update at a time                      *)
(*   cam_*       the camera may advance by one per frame and stays short    *)
(* The platform half is LidPlat, the lid's own code LidStep, the check at   *)
(* the real start LidStart.                                                 *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Ctypes Cop Clight Maps Errors Ctypesdefs.
From SM64.Generated Require mario level_update camera save_file object_list_processor surface_load behavior_data obj_behaviors platform_displacement.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld WMotRLevel.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module CM := OW.CM.
Module CA := camera.

(* ---- 1. cells ---- *)
Definition BUDS : ident := behavior_data._bhvBobombBuddyOpensCannon.
Definition raw (j : Z) : Z := RAW_OFF + 4 * j.
Definition O_BROLE : Z := raw 29.     (* oBobombBuddyRole *)
Definition O_BSTAT : Z := raw 30.     (* oBobombBuddyCannonStatus *)
Definition O_INTST : Z := raw 43.     (* oInteractStatus *)
Definition O_FVEL : Z := raw 12.      (* oForwardVel *)
Definition O_HRAD : Z := 504.         (* hitboxRadius *)
Definition M_ACT : Z := 12.
Definition M_ST : Z := 24.
Definition M_PX : Z := 60.
Definition M_PZ : Z := 68.
Definition C_CUT : Z := 48.           (* Camera.cutscene *)
Definition S_STARS : Z := 12.         (* SaveFile.courseStars *)
Definition S_FILE : Z := 112.         (* two copies of a 56-byte SaveFile *)

Definition fld (ce : composite_env) (s f : ident) : option Z :=
  match ce ! s with
  | Some co => match field_offset ce f (co_members co) with OK (z, Full) => Some z | _ => None end
  | None => None end.
Lemma cells_ok :
  fld (prog_comp_env mario.prog) mario._MarioState mario._action = Some M_ACT
  /\ fld (prog_comp_env mario.prog) mario._MarioState mario._actionState = Some M_ST
  /\ fld (prog_comp_env mario.prog) mario._MarioState mario._pos = Some M_PX
  /\ fld (prog_comp_env mario.prog) mario._Object mario._hitboxRadius = Some O_HRAD
  /\ fld (prog_comp_env CA.prog) CA._Camera CA._cutscene = Some C_CUT
  /\ fld (prog_comp_env save_file.prog) save_file._SaveFile save_file._courseStars = Some S_STARS
  /\ fld (prog_comp_env save_file.prog) save_file._SaveBuffer save_file._files = Some 0
  /\ match (prog_comp_env save_file.prog) ! save_file._SaveFile with Some co => 2 * co_sizeof co | None => 0 end = S_FILE.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition zu (v : option val) : option Z := match v with Some (Vint i) => Some (Int.unsigned i) | _ => None end.
Definition zs (v : option val) : option Z := match v with Some (Vint i) => Some (Int.signed i) | _ => None end.
Definition fs (v : option val) : option float32 := match v with Some (Vsingle f) => Some f | _ => None end.
Definition gl (ge : genv) (m : mem) (ch : memory_chunk) (id : ident) (z : Z) : option val :=
  match Genv.find_symbol ge id with Some b => CM.load ch m b z | None => None end.

Declare Scope opt_scope.
Notation "'do' x <- a ; b" := (match a with Some x => b | None => None end)
  (at level 200, x name, a at level 100, b at level 200) : opt_scope.
Local Open Scope opt_scope.

(* ---- 2. what H reads ---- *)
Record lid : Type := { l_k : Z; l_off : Z; l_flg : Z; l_a : Z; l_p : Z; l_t : Z }.
Record bud : Type := { b_a : Z; b_s : Z; b_i : Z; b_r : Z;
  b_x : float32; b_z : float32; b_v : float32; b_h : float32 }.  (* position, oForwardVel, hitboxRadius *)
Record view : Type := {
  v_unl : bool;                   (* save_file_is_cannon_unlocked *)
  v_act : Z; v_st : Z;            (* Mario: action, actionState *)
  v_sx : float32; v_sz : float32; (* gMarioStates[0].pos *)
  v_ox : float32; v_oz : float32; (* gMarioObject's position *)
  v_time : Z;                     (* gTimeStopState *)
  v_cut : Z;                      (* gCamera->cutscene, -1 when gCamera is NULL *)
  v_ctm : Z; v_shot : Z;          (* gCutsceneTimer, sCutsceneShot *)
  v_obj : Z; v_rec : Z;           (* sObjectCutscene, gRecentCutscene *)
  v_lids : list lid; v_buds : list bud }.

Definition rd_unl (ge : genv) (m : mem) : option bool :=
  do f <- zs (gl ge m Mint16signed save_file._gCurrSaveFileNum 0);
  do c <- zs (gl ge m Mint16signed save_file._gCurrCourseNum 0);
  do x <- zu (gl ge m Mint8unsigned save_file._gSaveBuffer (S_FILE * (f - 1) + S_STARS + c));
  Some (Z.testbit x 7).

Definition rd_lid (m : mem) (pool : block) (k : Z) : option lid :=
  let o := k * OW.OSZ in
  match OW.ld32 m pool (o + OW.O_CMD) with
  | Some (Vptr _ w) =>
      do g <- zs (CM.load Mint16signed m pool (o + OW.O_FLAGS));
      do a <- zs (CM.load Mint32 m pool (o + OW.O_ACTION));
      do p <- zs (CM.load Mint32 m pool (o + OW.O_PREVACT));
      do t <- zs (CM.load Mint32 m pool (o + OW.O_TIMER));
      Some {| l_k := k; l_off := Ptrofs.unsigned w; l_flg := g; l_a := a; l_p := p; l_t := t |}
  | _ => None
  end.
Definition rd_bud (m : mem) (pool : block) (k : Z) : option bud :=
  let o := k * OW.OSZ in
  do a <- zs (CM.load Mint32 m pool (o + OW.O_ACTION));
  do s <- zs (CM.load Mint32 m pool (o + O_BSTAT));
  do i <- zu (CM.load Mint32 m pool (o + O_INTST));
  do r <- zs (CM.load Mint32 m pool (o + O_BROLE));
  do x <- fs (CM.load Mfloat32 m pool (o + O_POSX));
  do z <- fs (CM.load Mfloat32 m pool (o + O_POSZ));
  do w <- fs (CM.load Mfloat32 m pool (o + O_FVEL));
  do h <- fs (CM.load Mfloat32 m pool (o + O_HRAD));
  Some {| b_a := a; b_s := s; b_i := i; b_r := r; b_x := x; b_z := z; b_v := w; b_h := h |}.

(* ring 9 holds the surface objects, ring 4 the buddy *)
Definition ring_runs (ge : genv) (m : mem) (pool la : block) (i : nat) (id : ident) : option (list Z) :=
  do l <- OW.ring_i m pool la i; Some (filter (fun k => OW.runs ge pool m k id) l).

Definition rd_cut (ge : genv) (m : mem) : option Z :=
  match gl ge m Mint32 CA._gCamera 0 with
  | Some (Vptr b o) => zu (CM.load Mint8unsigned m b (Ptrofs.unsigned o + C_CUT))
  | Some (Vint _) => Some (-1)
  | _ => None
  end.

Definition rd_view (ge : genv) (m : mem) : option view :=
  do pool <- Genv.find_symbol ge object_list_processor._gObjectPool;
  do la <- Genv.find_symbol ge object_list_processor._gObjectListArray;
  do u <- rd_unl ge m;
  do act <- zu (gl ge m Mint32 level_update._gMarioStates M_ACT);
  do st <- zu (gl ge m Mint16unsigned level_update._gMarioStates M_ST);
  do sx <- fs (gl ge m Mfloat32 level_update._gMarioStates M_PX);
  do sz <- fs (gl ge m Mfloat32 level_update._gMarioStates M_PZ);
  match gl ge m Mint32 object_list_processor._gMarioObject 0 with
  | Some (Vptr mb mo) =>
      do ox <- fs (CM.load Mfloat32 m mb (Ptrofs.unsigned mo + O_POSX));
      do oz <- fs (CM.load Mfloat32 m mb (Ptrofs.unsigned mo + O_POSZ));
      do tm <- zu (gl ge m Mint32 object_list_processor._gTimeStopState 0);
      do cut <- rd_cut ge m;
      do ct <- zs (gl ge m Mint16signed CA._gCutsceneTimer 0);
      do sh <- zs (gl ge m Mint16signed CA._sCutsceneShot 0);
      do ob <- zu (gl ge m Mint8unsigned CA._sObjectCutscene 0);
      do rc <- zu (gl ge m Mint8unsigned CA._gRecentCutscene 0);
      do lk <- ring_runs ge m pool la 9 OW.LIDS;
      do bk <- ring_runs ge m pool la 4 BUDS;
      do ls <- OW.all_some (map (rd_lid m pool) lk);
      do bs <- OW.all_some (map (rd_bud m pool) bk);
      Some {| v_unl := u; v_act := act; v_st := st; v_sx := sx; v_sz := sz; v_ox := ox; v_oz := oz;
              v_time := tm; v_cut := cut; v_ctm := ct; v_shot := sh; v_obj := ob; v_rec := rc;
              v_lids := ls; v_buds := bs |}
  | _ => None
  end.

(* ---- 3. the clause on a view ---- *)
Definition A_WAIT : Z := 4874.          (* ACT_WAITING_FOR_DIALOG, 0x130A *)
Definition A_READ : Z := 536875782.     (* ACT_READING_NPC_DIALOG, 0x20001306 *)
(* Mario's actions that call enable_time_stop: automatic dialog, star
   dances (exit, water, no exit), sign, save dialog, putting on the cap *)
Definition STOPA : list Z := [536875781; 4866; 4867; 4871; 4872; 4903; 4925].
Definition PREP : Z := 150.             (* CUTSCENE_PREPARE_CANNON *)
Definition STOPC : list Z := [162; 163; 171].  (* the cutscenes that stop time: stop_cuts_value *)
Definition isin (x : Z) (l : list Z) : bool := existsb (Z.eqb x) l.
Definition bitoff (x n : Z) : bool := negb (Z.testbit x n).
Definition T_REQ : Z := 1.              (* TIME_STOP_ENABLED = 1 << 1 *)
Definition T_ACT : Z := 6.              (* TIME_STOP_ACTIVE = 1 << 6 *)

Definition fi (z : Z) : float32 := Float32.of_int (Int.repr z).
Definition btw (lo hi : Z) (f : float32) : bool :=
  Float32.cmp Cle (fi lo) f && Float32.cmp Cle f (fi hi).
(* beside the buddy, who stands at (3684, 4660): contact is within 137 *)
Definition near (x z : float32) : bool := btw 3500 3870 x && btw 4480 4840 z.

Definition talk (v : view) : bool :=
  ((v_act v =? A_WAIT) || ((v_act v =? A_READ) && (v_st v <=? 8)))
  && near (v_sx v) (v_sz v) && near (v_ox v) (v_oz v).
Definition busy (b : bud) : bool := (b_a b =? 2) || (b_a b =? 3) || Z.testbit (b_i b) 15.

(* the buddy never moves, and his hitbox is at most 100 wide: with Mario's 37
   this is what puts Mario beside him when he is touched (contact, below) *)
Definition feq (f : float32) (z : Z) : bool := Float32.cmp Ceq f (fi z).
Definition placed (b : bud) : bool :=
  feq (b_x b) 3684 && feq (b_z b) 4660 && feq (b_v b) 0 && Float32.cmp Cle (b_h b) (fi 100).

(* the lid's clock: updates since the unlock, None outside its run *)
Definition clk (a p t : Z) : option Z :=
  if (a =? 0) && (p =? 0) then Some 0
  else if (a =? 1) && (p =? 1) && (0 <=? t) && (t <=? 60) then Some (1 + t)
  else if (a =? 2) && (p =? 2) && (0 <=? t) && (t <=? 80) then Some (62 + t)
  else None.
Definition live (l : lid) : bool := Z.testbit (l_flg l) 0.
Definition gone (l : lid) : bool := negb (live l) && (l_a l =? 3).
Definition lclk (l : lid) : option Z := if live l then clk (l_a l) (l_p l) (l_t l) else if gone l then Some 143 else None.

(* the camera, against a lid clock c *)
Definition cam (v : view) (c : Z) : bool :=
  if v_cut v =? PREP then (v_shot v =? 0) && (0 <=? v_ctm v) && (v_ctm v <=? c) else negb (v_rec v =? PREP).
Definition held (v : view) : bool :=
  (v_act v =? A_READ) && (v_st v =? 8) && near (v_sx v) (v_sz v) && near (v_ox v) (v_oz v)
  && bitoff (v_time v) T_REQ
  && forallb (fun b => (b_a b =? 3) && (b_s b =? 1) && (b_r b =? 1)) (v_buds v)
  && (0 <=? v_cut v) && negb (isin (v_cut v) STOPC) && negb (isin (v_obj v) STOPC).

(* Mario has not moved since the entry: action ACT_SPAWN_NO_SPIN_AIRBORNE
   (no forward speed), at the entry warp's x and z (WMotREntry).  The frame
   that updates the lids moves him after them: from here that one step keeps
   him in the box below *)
Definition entry (v : view) : bool := (v_act v =? 6450) && feq (v_ox v) (-67) && feq (v_oz v) (-16).
Definition box (v : view) : bool :=
  bitoff (v_time v) T_REQ && bitoff (v_time v) T_ACT && btw (-2000) 2000 (v_ox v).
Definition d0 (v : view) (l : lid) : bool :=
  (l_off l =? 0) && live l && (l_a l =? 0) && (l_p l =? 0) && entry v && box v.
Definition d2 (v : view) (l : lid) : bool :=
  held v && match lclk l with Some c => cam v c | None => false end.
Definition lid_ok (v : view) (l : lid) : bool :=
  if v_unl v then d0 v l || gone l && box v || d2 v l
  else live l && (l_a l =? 0) && (l_p l =? 0).

(* an update starts at the script's first word, or at its loop's body (word
   8): never on the way there *)
Definition at_start (l : lid) : bool := (l_off l =? 0) || (l_off l =? 32).

(* 2026-12-26: READ_MESSAGE owns a requested stop only in its first shot,
   whose end clears it; the last shot does not (cutscene_read_message_end).  The
   shot ends at LOOP (0x7FFF), set in the frame that clears the stop: between
   frames its clock is at most 0x3FFF *)
Definition READ : Z := 171.             (* CUTSCENE_READ_MESSAGE *)
Definition msg0 (v : view) : bool := implb (v_cut v =? READ) ((v_shot v =? 0) && (0 <=? v_ctm v) && (v_ctm v <=? 16383)).
(* the clock bound holds with or without a requested stop: from 0x4000 on the
   first shot could still ask for one.  Kept by play_cutscene's tail (it adds
   one below 0x3FFF, and LOOP = the shot's duration ends the shot) *)
Definition msgt (v : view) : bool := implb ((v_cut v =? READ) && (v_shot v =? 0)) ((0 <=? v_ctm v) && (v_ctm v <=? 16383)).
Definition holdv (v : view) : bool :=
  implb (v_cut v =? 0) ((v_ctm v =? 0) && (v_shot v =? 0)) && msgt v
  && implb (Z.testbit (v_time v) T_REQ) (isin (v_act v) STOPA || isin (v_cut v) STOPC && msg0 v)
  && (Z.of_nat (length (v_buds v)) <=? 1)
  && forallb (fun b => placed b && implb (busy b) (talk v) && isin (b_a b) [0; 2; 3]) (v_buds v)
  && forallb at_start (v_lids v)
  && forallb (lid_ok v) (v_lids v).

(* ---- 4. the surfaces ---- *)
(* a surface on some partition list *)
Definition on_part (ge : genv) (m : mem) (s : val) : Prop := exists hd, part_head ge m hd /\ on_list m hd s.
Definition sobj (m : mem) (s : val) : option val :=
  match s with Vptr b o => Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 44))) | _ => None end.
Definition s16 (m : mem) (b : block) (o : ptrofs) (d : Z) : option Z :=
  zs (Mem.loadv Mint16signed m (Vptr b (Ptrofs.add o (Ptrofs.repr d)))).
(* a dynamic surface keeps off the strip: all three vertices on one outer
   side of it.  Walls and ceilings too: Mario must not be pushed while he
   talks (the nearest side is 160 away, his wall tests reach 50) *)
Definition aside (x1 z1 x2 z2 x3 z3 : Z) : bool :=
  let all p := p x1 z1 && p x2 z2 && p x3 z3 in
  (all (fun _ z => 4970 <=? z) || all (fun _ z => z <=? 2000) || all (fun x _ => x <=? 3000))
  && all (fun x z => (Z.abs x <=? 8192) && (Z.abs z <=? 8192)).
Definition fat (x1 z1 x2 z2 x3 z3 : Z) : bool :=
  negb ((z1 - z2) * (x3 - x2) - (x1 - x2) * (z3 - z2) =? 0).
Definition ds_at (m : mem) (P : Z -> Z -> Z -> Z -> Z -> Z -> bool) (s : val) : Prop :=
  forall b o, s = Vptr b o -> sobj m s <> Some (Vint Int.zero) ->
    exists x1 z1 x2 z2 x3 z3,
      s16 m b o 10 = Some x1 /\ s16 m b o 14 = Some z1 /\ s16 m b o 16 = Some x2
      /\ s16 m b o 20 = Some z2 /\ s16 m b o 22 = Some x3 /\ s16 m b o 26 = Some z3
      /\ P x1 z1 x2 z2 x3 z3 = true.
(* moreover it is not a line seen from above, or its normal's y is +-0, which
   find_floor skips: so find_floor's edge tests reject a point of the strip *)
Definition fat_at (m : mem) (s : val) : Prop :=
  forall b o, s = Vptr b o -> sobj m s <> Some (Vint Int.zero) ->
    exists x1 z1 x2 z2 x3 z3 ny,
      s16 m b o 10 = Some x1 /\ s16 m b o 14 = Some z1 /\ s16 m b o 16 = Some x2
      /\ s16 m b o 20 = Some z2 /\ s16 m b o 22 = Some x3 /\ s16 m b o 26 = Some z3
      /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 32))) = Some (Vsingle ny)
      /\ (fat x1 z1 x2 z2 x3 z3 = true \/ Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0)) = true).
(* a lid of D0 or D1: its surfaces, if any, are off Mario's box.  The lids are
   at x = -4456 and 3712, 100 wide each way *)
Definition outb (x1 _ x2 _ x3 _ : Z) : bool :=
  (2500 <=? x1) && (2500 <=? x2) && (2500 <=? x3) || (x1 <=? -2500) && (x2 <=? -2500) && (x3 <=? -2500).
Definition off_box (ge : genv) (pool : block) (m : mem) (k : Z) : Prop :=
  forall s, on_part ge m s -> sobj m s = Some (OW.slot_v pool k) -> ds_at m outb s.
Definition ds (ge : genv) (m : mem) : Prop :=
  (forall s, on_part ge m s -> ds_at m aside s) /\ (forall s, on_part ge m s -> fat_at m s).

(* ---- 5. H ---- *)
Definition gplat (ge : genv) (m : mem) : option val := gl ge m Mint32 platform_displacement._gMarioPlatform 0.

(* between two object updates *)
Definition hold (ge : genv) (m : mem) : Prop :=
  ds ge m /\ exists v pool, rd_view ge m = Some v
    /\ Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
    /\ holdv v = true
    /\ forall l, In l (v_lids v) -> v_unl v = true -> held v = false -> off_box ge pool m (l_k l).

(* between two frames, moreover: a removed lid has left the ring (so D1 lasts
   from the lid's update to the end of that frame, and Mario moves once in it),
   a time stop is not running while a lid is on its way, Mario beside the buddy or at the
   entry stands on no object, and the state's
   position is the object's (so it is so again when Mario touches him) *)
Definition holdv_b (v : view) (plat : option val) : bool :=
  holdv v && forallb live (v_lids v) && (negb (v_unl v) || (Z.of_nat (length (v_lids v)) =? 0) || bitoff (v_time v) T_ACT)
  && implb (near (v_ox v) (v_oz v) || entry v) (match plat with Some (Vint i) => Int.eq i Int.zero | _ => false end)
  && Float32.cmp Ceq (v_sx v) (v_ox v) && Float32.cmp Ceq (v_sz v) (v_oz v).
Definition hold_b (ge : genv) (m : mem) : Prop :=
  hold ge m /\ exists v, rd_view ge m = Some v /\ holdv_b v (gplat ge m) = true.

Lemma holdv_lid : forall v l, holdv v = true -> In l (v_lids v) -> lid_ok v l = true.
Proof.
  intros v l H Hin. unfold holdv in H. apply andb_prop in H as (_ & H).
  exact (proj1 (forallb_forall _ _) H l Hin).
Qed.

Lemma holdv_at : forall v l, holdv v = true -> In l (v_lids v) -> l_off l = 0 \/ l_off l = 32.
Proof.
  intros v l H Hin. unfold holdv in H. apply andb_prop in H as (H & _). apply andb_prop in H as (_ & H).
  pose proof (proj1 (forallb_forall _ _) H l Hin) as K. apply orb_prop in K as [K | K]; apply Z.eqb_eq in K; auto.
Qed.

(* ---- 6. T1 ---- *)
Lemma gone_live : forall l, gone l = true -> live l = false.
Proof. intros l H. unfold gone in H. apply andb_prop in H as (H & _). apply negb_true_iff in H. exact H. Qed.

Lemma dead_gone : forall v l, holdv v = true -> In l (v_lids v) -> live l = false ->
  v_unl v = true /\ gone l = true.
Proof.
  intros v l H Hin D. pose proof (holdv_lid v l H Hin) as K. unfold lid_ok in K.
  destruct (v_unl v); [ split; [ reflexivity | ] | rewrite D in K; discriminate K ].
  apply orb_prop in K as [K | K].
  - apply orb_prop in K as [K | K].
    + unfold d0 in K. rewrite D, andb_false_r in K. discriminate K.
    + apply andb_prop in K as (K & _). exact K.
  - unfold d2, lclk in K. rewrite D in K. destruct (gone l); [ reflexivity | rewrite andb_false_r in K; discriminate K ].
Qed.

Lemma bitoff_f : forall x n, bitoff x n = true -> Z.testbit x n = false.
Proof. intros x n H. apply negb_true_iff in H. exact H. Qed.

(* unlocked, and Mario not held: he is in the box *)
Lemma lid_box : forall v l, holdv v = true -> In l (v_lids v) -> v_unl v = true -> held v = false -> box v = true.
Proof.
  intros v l H Hin Un Hh. pose proof (holdv_lid v l H Hin) as K. unfold lid_ok in K. rewrite Un in K.
  unfold d2 in K. rewrite Hh in K. cbn [andb] in K. rewrite orb_false_r in K.
  apply orb_prop in K as [K | K]; apply andb_prop in K as (_ & K); exact K.
Qed.

(* a lid that leaves the pool at the end of this frame: no stop is requested
   (Mario is held, or in the box).  So a frame that ends by stopping time
   frees no lid *)
Theorem hold_T1 : forall ge m v l, hold ge m -> rd_view ge m = Some v ->
  In l (v_lids v) -> live l = false -> Z.testbit (v_time v) T_REQ = false.
Proof.
  intros ge m v l (_ & v' & pool & R' & _ & H & _) R Hin D. rewrite R in R'. injection R' as <-.
  destruct (dead_gone v l H Hin D) as (Un & _). destruct (held v) eqn:Hh.
  - unfold held in Hh. repeat (apply andb_prop in Hh as (Hh & ?)). apply bitoff_f. assumption.
  - pose proof (lid_box v l H Hin Un Hh) as B. unfold box in B. apply andb_prop in B as (B & _).
    apply andb_prop in B as (B & _). apply bitoff_f. exact B.
Qed.

(* ---- 7. the clocks ---- *)
(* the action the lid's loop leaves, None when it removes itself *)
Definition lid_next (u : bool) (a t : Z) : option Z :=
  if a =? 0 then Some (if u then 1 else 0)
  else if a =? 1 then Some (if t =? 60 then 2 else 1)
  else if a =? 2 then (if (t =? 80) && u then None else Some 2) else Some a.
(* cur_obj_update after the script: the timer steps, then a changed action
   resets it *)
Definition tail (a p t : Z) : Z * Z * Z := if a =? p then (a, p, t + 1) else (a, a, 0).

Ltac zb := repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H as (? & ?)
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.

Lemma clk_cases : forall a p t c, clk a p t = Some c ->
  (a = 0 /\ p = 0 /\ c = 0) \/ (a = 1 /\ p = 1 /\ 0 <= t <= 60 /\ c = 1 + t) \/ (a = 2 /\ p = 2 /\ 0 <= t <= 80 /\ c = 62 + t).
Proof.
  intros a p t c H. unfold clk in H.
  destruct ((a =? 0) && (p =? 0)) eqn:E0; [ zb; injection H as <-; left; auto | ].
  destruct ((a =? 1) && (p =? 1) && (0 <=? t) && (t <=? 60)) eqn:E1; [ zb; injection H as <-; right; left; auto | ].
  destruct ((a =? 2) && (p =? 2) && (0 <=? t) && (t <=? 80)) eqn:E2; [ zb; injection H as <-; right; right; auto | discriminate H ].
Qed.

Lemma clk1 : forall t, 0 <= t <= 60 -> clk 1 1 t = Some (1 + t).
Proof.
  intros t H. unfold clk. rewrite (proj2 (Z.leb_le 0 t)) by lia. rewrite (proj2 (Z.leb_le t 60)) by lia. reflexivity.
Qed.
Lemma clk2 : forall t, 0 <= t <= 80 -> clk 2 2 t = Some (62 + t).
Proof.
  intros t H. unfold clk. rewrite (proj2 (Z.leb_le 0 t)) by lia. rewrite (proj2 (Z.leb_le t 80)) by lia. reflexivity.
Qed.

(* unlocked: each update adds one, and the lid goes only at clock 142 *)
Theorem clk_step : forall a p t c, clk a p t = Some c ->
  match lid_next true a t with
  | Some a' => let '(a2, p2, t2) := tail a' p t in clk a2 p2 t2 = Some (c + 1)
  | None => c = 142
  end.
Proof.
  intros a p t c H. apply clk_cases in H as [(-> & -> & ->) | [(-> & -> & Ht & ->) | (-> & -> & Ht & ->)]].
  - reflexivity.
  - unfold lid_next. change (1 =? 0) with false. change (1 =? 1) with true. cbv iota.
    destruct (t =? 60) eqn:E.
    + apply Z.eqb_eq in E. subst t. reflexivity.
    + apply Z.eqb_neq in E. change (tail 1 1 t) with (1, 1, t + 1). cbv iota beta. rewrite clk1 by lia. f_equal. lia.
  - unfold lid_next. change (2 =? 0) with false. change (2 =? 1) with false. change (2 =? 2) with true. cbv iota.
    rewrite andb_true_r. destruct (t =? 80) eqn:E.
    + apply Z.eqb_eq in E. lia.
    + apply Z.eqb_neq in E. change (tail 2 2 t) with (2, 2, t + 1). cbv iota beta. rewrite clk2 by lia. f_equal. lia.
Qed.

Lemma clk_le : forall a p t c, clk a p t = Some c -> 0 <= c <= 142.
Proof. intros a p t c H. apply clk_cases in H. lia. Qed.
Lemma lclk_le : forall l c, lclk l = Some c -> 0 <= c <= 143.
Proof.
  intros l c H. unfold lclk in H. destruct (live l); [ pose proof (clk_le _ _ _ _ H); lia | ].
  destruct (gone l); [ injection H as <-; lia | discriminate H ].
Qed.
(* locked: nothing moves *)
Lemma clk_locked : forall t, lid_next false 0 t = Some 0 /\ exists t2, tail 0 0 t = (0, 0, t2).
Proof. intros t. split; [ reflexivity | exists (t + 1); reflexivity ]. Qed.

(* the camera's shot, one frame on: still the first shot (170 frames), and
   still within the lid's clock, which has also moved on *)
Lemma cam_step : forall v l c, lclk l = Some c -> cam v c = true -> v_cut v = PREP ->
  v_shot v = 0 /\ 0 <= v_ctm v /\ v_ctm v + 1 <= c + 1 /\ v_ctm v + 1 < 170.
Proof.
  intros v l c L H E. apply lclk_le in L. unfold cam in H. rewrite E, Z.eqb_refl in H. zb. lia.
Qed.
Lemma cam_mono : forall v c c', c <= c' -> cam v c = true -> cam v c' = true.
Proof.
  intros v c c' L H. unfold cam in *. destruct (v_cut v =? PREP); [ | exact H ].
  apply andb_prop in H as (H1 & H2). rewrite H1. cbn [andb]. apply Z.leb_le in H2. apply Z.leb_le. lia.
Qed.

(* ---- 8. the ground beside the buddy ---- *)
(* no static wall within 130 of the strip's box at any height (Mario's wall
   tests reach 50, a wall kick's 50 + 80), and every floor there that is not
   the death plane is flat *)
Definition vx (v : WMotRLevel.vtx) : Z := let '(x, _, _) := v in x.
Definition vz (v : WMotRLevel.vtx) : Z := let '(_, _, z) := v in z.
Definition meets (x0 x1 z0 z1 : Z) (t : WMotRLevel.tri) : bool :=
  let vs := [WMotRLevel.t_v1 t; WMotRLevel.t_v2 t; WMotRLevel.t_v3 t] in
  negb (forallb (fun v => vx v <? x0) vs || forallb (fun v => x1 <? vx v) vs
        || forallb (fun v => vz v <? z0) vs || forallb (fun v => z1 <? vz v) vs).
(* ny^2 against 1/10000 of |n|^2: a superset of the walls (|ny| <= 0.01) *)
Definition maybe_wall (t : WMotRLevel.tri) : bool :=
  let '(x1, y1, z1) := WMotRLevel.t_v1 t in let '(x2, y2, z2) := WMotRLevel.t_v2 t in
  let '(x3, y3, z3) := WMotRLevel.t_v3 t in
  let nx := (y2 - y1) * (z3 - z2) - (z2 - z1) * (y3 - y2) in
  let ny := (z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2) in
  let nz := (x2 - x1) * (y3 - y2) - (y2 - y1) * (x3 - x2) in
  ny * ny * 5000 <=? nx * nx + ny * ny + nz * nz.
Lemma ground_value :
  existsb (fun t => meets (3500 - 130) (3870 + 130) (4480 - 130) (4840 + 130) t && maybe_wall t) WMotRLevel.static_tris = false
  /\ nodup Z.eq_dec (flat_map (fun t => if meets 3500 3870 4480 4840 t && WMotRLevel.is_floor t
       then [WMotRLevel.tri_ylo t; WMotRLevel.tri_yhi t] else []) WMotRLevel.static_tris) = [-8191; -2738].
Proof. vm_compute. split; reflexivity. Qed.
