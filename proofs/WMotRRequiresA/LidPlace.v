(* ======================================================================= *)
(* LidPlace.v -- the place clause of H (docs/spawn-pool-plan.md section 3):  *)
(* where the cannon lids and the exclamation boxes stand, and what their     *)
(* transform holds.  With LidHold.hold it is the whole of H (holdp).         *)
(*   lid_at_home  a lid: x within home .. home + 200, y at most 15 under     *)
(*                home, z = home, face angles 0, scale 1; while it is live   *)
(*                its place also follows its clock (lid_prog); its oFlags    *)
(*                never move or turn it (still), and a time stop freezes it  *)
(*   box_at_home  a box: x and z = home, pitch and roll 0, scale <= 2, y     *)
(*                by action and timer, and the cells its code reads (boxs)   *)
(*   p_thr        throwMatrix is NULL, or `transform` was built by the last  *)
(*                load (a frame that does not draw the object keeps it): a   *)
(*                lid at most 15 down, a box at home (it loads in action 2)  *)
(*   placed_xf    so the loader's xf_ok holds, with c in the level's range   *)
(*   places_b     the boolean check, for the real start (LidStart)           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require SurfTurn.
From SM64.Proofs.WMotRRequiresA Require Import FloorBound SurfFloat SurfXf SurfVerts SurfTov.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require LidPlat.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. the clause ---- *)
(* c: the whole-unit place, in c 3 the bound of a rotation entry, and c 4 .. c 5 the range of the y itself;
   W: where the object stands, T: where its `transform` was built *)
Record placed (m : mem) (Ob : block) (oo : Z) (W T : (Z -> Z) -> Prop) : Prop := {
  p_pos : exists c, W c /\ pos_ok Ob oo m c /\ ang_ok Ob oo m c;
  p_thr : Mem.load Mint32 m Ob (oo + 80) = Some (Vint (Int.repr 0))
    \/ exists tb to c, Mem.load Mint32 m Ob (oo + 80) = Some (Vptr tb to) /\ T c /\ mat m Ob (oo + 540) (c 3) c }.
Lemma placed_impl : forall m Ob oo (W T W' T' : (Z -> Z) -> Prop), (forall c, W c -> W' c) -> (forall c, T c -> T' c) -> placed m Ob oo W T -> placed m Ob oo W' T'.
Proof.
  intros m Ob oo W T W' T' H1 H2 [(c & Wc & PO) TH]. constructor; [ exists c; auto | ].
  destruct TH as [E | (tb & to & c' & E & Tc & M)]; [ left; exact E | right; exists tb, to, c'; auto ].
Qed.

Definition lidW (x y z : Z) (c : Z -> Z) : Prop := x <= c 0 <= x + 200 /\ y - 15 <= c 1 <= y /\ c 2 = z /\ c 3 = 1 /\ y - 15 <= c 4 /\ c 5 <= y.
(* 2026-12-27: its y stays by the placed one (bx_y), and pitch and roll are 0 (c 3 = 1) *)
Definition boxW (x y z : Z) (c : Z -> Z) : Prop := c 0 = x /\ y - 64 <= c 1 <= y + 240 /\ c 2 = z /\ c 3 = 1.
Definition boxT (x y z : Z) (c : Z -> Z) : Prop := c 0 = x /\ c 1 = y /\ c 2 = z /\ c 3 = 1 /\ c 4 = y /\ c 5 = y.
Lemma boxT_W : forall x y z c, boxT x y z c -> boxW x y z c.
Proof. unfold boxT, boxW. intros. lia. Qed.

Definition posf (m : mem) (Ob : block) (oo j lo hi : Z) : Prop :=
  exists f, Mem.load Mfloat32 m Ob (oo + 160 + 4 * j) = Some (Vsingle f) /\ fin lo hi f.
(* a lid in action a with timer t: 30 updates down, half a unit each,
   then 4 sideways per update *)
Definition posh (m : mem) (Ob : block) (oo : Z) (r : R) : Prop :=
  exists f, Mem.load Mfloat32 m Ob (oo + 160 + 4 * 1) = Some (Vsingle f) /\ F32 f = true /\ R2 f = r.
Definition lt_of (a t : Z) : Z := if a =? 2 then t else 0.
Definition prog (m : mem) (Ob : block) (oo x y t : Z) : Prop :=
  posf m Ob oo 0 (x + 4 * Z.max 0 (t - 30)) (x + 4 * Z.max 0 (t - 30)) /\ posh m Ob oo (IZR y - IZR (Z.min 30 t) / 2).
Definition lid_prog (m : mem) (Ob : block) (oo x y : Z) (l : lid) : Prop :=
  live l = true -> prog m Ob oo x y (lt_of (l_a l) (l_t l)).
(* oFlags has none of the bits that move or turn the object in cur_obj_update's
   tail: 1, 2 (move), 3, 4 (face angle = move angle), 9 (transform relative to
   the parent), 11 (throwMatrix) *)
Definition still (m : mem) (Ob : block) (oo : Z) : Prop :=
  exists f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) /\ Int.and f (Int.repr 2590) = Int.zero.
(* A time stop freezes a lid and a box: update_objects_during_time_stop
   runs an object whose oInteractType has a door bit (2, 11) or whose
   activeFlags has UNIMPORTANT (4) or INITIATED_TIME_STOP (5).  A lid's type
   is 0; a box's is 0, then its hitbox's 512 *)
Definition nodoor (m : mem) (Ob : block) (oo : Z) : Prop :=
  exists i, Mem.load Mint32 m Ob (oo + 304) = Some (Vint i) /\ Int.and i (Int.repr 2052) = Int.zero.
Definition calm (m : mem) (Ob : block) (oo : Z) : Prop :=
  exists g, Mem.load Mint16signed m Ob (oo + 116) = Some (Vint g) /\ Int.and g (Int.repr 48) = Int.zero.
Definition frz (m : mem) (Ob : block) (oo : Z) : Prop := nodoor m Ob oo /\ calm m Ob oo.
Definition lid_at_home (m : mem) (Ob : block) (k : Z) : Prop :=
  exists x y z l, In (x, y, z) OW.cannon_lid_xyz /\ rd_lid m Ob k = Some l
    /\ placed m Ob (k * OW.OSZ) (lidW x y z) (lidW x y z) /\ (scales Ob (k * OW.OSZ) m 1 /\ still m Ob (k * OW.OSZ) /\ frz m Ob (k * OW.OSZ)) /\ lid_prog m Ob (k * OW.OSZ) x y l.
(* bhv_exclamation_box loads its mesh only in action 2, whose first update
   (timer 0) sets the scale to 2 *)
(* what the box's own code reads back (the table in BoxUpd).  n updates of
   action 3 move y by -8n .. 30n; there are 8, and action 2's timer 0 puts y
   back to oHomeY *)
Definition by_n (a t : Z) : Z := if a =? 3 then t else if (a <=? 1) || (a =? 2) && negb (t =? 0) then 0 else 8.
(* bits 1, 2, 4, 9, 11 (bit 3, face yaw = move yaw, is set in a box) *)
Definition bstill (m : mem) (Ob : block) (oo : Z) : Prop :=
  exists f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) /\ Int.and f (Int.repr 2582) = Int.zero.
Definition cl (m : mem) (Ob : block) (z lo hi : Z) : Prop := exists f, Mem.load Mfloat32 m Ob z = Some (Vsingle f) /\ fin lo hi f.
(* 2026-12-26: a box is live, or it is one that removed itself in this frame:
   exclamation_box_act_4 with oBhvParams2ndByte >= 3 marks it and leaves the
   action at 4; the unload of the same frame frees it.  Nothing else in
   exclamation_box.inc.c clears its bit 0 *)
Definition blv (m : mem) (Ob : block) (oo a : Z) : Prop :=
  (exists g, Mem.load Mint16signed m Ob (oo + 116) = Some (Vint g) /\ Z.testbit (Int.signed g) 0 = true)
  \/ a = 4 /\ exists p, Mem.load Mint32 m Ob (oo + 324) = Some (Vint p) /\ 3 <= Int.signed p.
Record boxs (m : mem) (Ob : block) (oo y : Z) (l : lid) : Prop := {
  bx_ap : l_a l = l_p l;
  bx_a : 0 <= l_a l <= 5;
  bx_t : 0 <= l_t l;
  bx_off : l_off l = 32 \/ l_off l = 0 /\ l_a l = 0;
  bx_fl : bstill m Ob oo;
  bx_fv : cl m Ob (oo + 184) 0 0;                       (* oForwardVel *)
  bx_y : cl m Ob (oo + 164) (y - 8 * by_n (l_a l) (l_t l)) (y + 30 * by_n (l_a l) (l_t l));
  bx_hy : l_off l = 32 -> cl m Ob (oo + 360) y y;       (* oHomeY, set by the script *)
  bx_3 : l_a l = 3 -> l_t l <= 7 /\ cl m Ob (oo + 176) 0 30 /\ cl m Ob (oo + 228) (-8) 0; (* oVelY, oGravity *)
  bx_it : nodoor m Ob oo;
  bx_af : calm m Ob oo;
  bx_lv : blv m Ob oo (l_a l) }.
Definition box_at_home (m : mem) (Ob : block) (k : Z) : Prop :=
  exists x y z l, In (x, y, z) OW.box_xyz /\ rd_lid m Ob k = Some l
    /\ placed m Ob (k * OW.OSZ) (boxW x y z) (boxT x y z) /\ (l_a l = 2 -> l_t l <> 0 -> scales Ob (k * OW.OSZ) m 2) /\ boxs m Ob (k * OW.OSZ) y l.
Definition places (ge : genv) (m : mem) : Prop :=
  exists pool la lk bk, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
    /\ Genv.find_symbol ge object_list_processor._gObjectListArray = Some la
    /\ ring_runs ge m pool la 9 OW.LIDS = Some lk /\ ring_runs ge m pool la 9 OW.BOXS = Some bk
    /\ (forall k, In k lk -> lid_at_home m pool k) /\ (forall k, In k bk -> box_at_home m pool k).
(* the whole of H *)
Definition holdp (ge : genv) (m : mem) : Prop := hold ge m /\ places ge m.
Definition holdp_b (ge : genv) (m : mem) : Prop := hold_b ge m /\ places ge m.

(* ---- 2. what the loader asks ---- *)
Lemma placed_xf : forall m Ob oo W, (forall c, W c -> 1 <= c 3 <= 2) -> placed m Ob oo W W -> exists c, W c /\ xf_ok Ob oo m c.
Proof.
  intros m Ob oo W R [(c & Wc & PO & AN) [T | (tb & to & c' & T & Wc' & MA)]].
  - exists c. split; [ exact Wc | left; auto ].
  - exists c'. split; [ exact Wc' | right; exists tb, to; auto ].
Qed.
Lemma lidW_r : forall x y z c, lidW x y z c -> 1 <= c 3 <= 2.
Proof. intros x y z c (_ & _ & _ & E & _). lia. Qed.
Lemma boxT_r : forall x y z c, boxT x y z c -> 1 <= c 3 <= 2.
Proof. intros x y z c (_ & _ & _ & E & _). lia. Qed.

(* ---- 3. the check ---- *)
Definition fld32 (m : mem) (b : block) (z : Z) : option float32 := fs (CM.load Mfloat32 m b z).
Lemma fld32_ok : forall m b z f, fld32 m b z = Some f -> Mem.load Mfloat32 m b z = Some (Vsingle f).
Proof.
  intros m b z f H. unfold fld32 in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[]|]; try discriminate H.
  injection H as ->. reflexivity.
Qed.
Definition small (z : Z) : bool := Z.abs z <=? 30000.
Definition finb (lo hi : Z) (f : float32) : bool := small lo && small hi && btw lo hi f.
Lemma finb_ok : forall lo hi f, finb lo hi f = true -> fin lo hi f.
Proof.
  intros lo hi f H. unfold finb, small in H. apply andb_prop in H as (H & B). apply andb_prop in H as (Al & Ah). apply Z.leb_le in Al, Ah.
  assert (V : forall z, Z.abs z <= 30000 -> F32 (fi z) = true /\ R2 (fi z) = IZR z).
  { intros z Hz. assert (E : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; unfold Int.min_signed, Int.max_signed; cbn; lia).
    destruct (of_int_val (Int.repr z)) as (R & F).
    - rewrite E. rewrite <- abs_IZR. apply IZR_le. clear - Hz. lia.
    - rewrite E in R. split; assumption. }
  destruct (V lo Al) as (Fl & Rl). destruct (V hi Ah) as (Fh & Rh).
  pose proof (LidPlat.btw_fin _ _ _ Fl Fh B) as Ff. unfold btw in B. apply andb_prop in B as [H1 H2].
  apply (LidPlat.le_R _ _ Fl Ff) in H1. apply (LidPlat.le_R _ _ Ff Fh) in H2. rewrite Rl in H1. rewrite Rh in H2.
  split; [ exact Ff | split; assumption ].
Qed.
Definition posfb (m : mem) (Ob : block) (z lo hi : Z) : bool := match fld32 m Ob z with Some f => finb lo hi f | None => false end.
Lemma posfb_ok : forall m Ob z lo hi, posfb m Ob z lo hi = true -> exists f, Mem.load Mfloat32 m Ob z = Some (Vsingle f) /\ fin lo hi f.
Proof.
  intros m Ob z lo hi H. unfold posfb in H. destruct (fld32 m Ob z) as [f|] eqn:E; [ | discriminate H ].
  exists f. split; [ exact (fld32_ok _ _ _ _ E) | exact (finb_ok _ _ _ H) ].
Qed.
(* the whole part, for the y the clause does not name *)
Definition flr (m : mem) (Ob : block) (z : Z) : Z :=
  match fld32 m Ob z with
  | Some f => match Float32.to_int f with Some i => if finb (Int.signed i) (Int.signed i + 1) f then Int.signed i else Int.signed i - 1 | None => 0 end
  | None => 0 end.
Definition cofe (x y z r lo hi : Z) : Z -> Z := fun j => if j =? 0 then x else if j =? 1 then y else if j =? 2 then z else if j =? 4 then lo else if j =? 5 then hi else r.
Definition cof (x y z r : Z) : Z -> Z := cofe x y z r y (y + 1).
Definition all3 (p : Z -> bool) : bool := p 0 && p 1 && p 2.
Lemma all3_ok : forall p, all3 p = true -> forall j, 0 <= j < 3 -> p j = true.
Proof.
  intros p H. unfold all3 in H. apply andb_prop in H as (H & H2). apply andb_prop in H as (H0 & H1).
  apply cases3; assumption.
Qed.
(* the three position words, and the y in its range *)
Lemma pos2_ok : forall m b o (c : Z -> Z), all3 (fun j => posfb m b (o + 4 * j) (c j) (c j + 1)) = true -> posfb m b (o + 4 * 1) (c 4) (c 5) = true ->
  forall j, 0 <= j < 3 -> exists f, Mem.load Mfloat32 m b (o + 4 * j) = Some (Vsingle f) /\ fin (c j) (c j + 1) f /\ (j = 1 -> fin (c 4) (c 5) f).
Proof.
  intros m b o c T T1 j Hj. destruct (posfb_ok _ _ _ _ _ (all3_ok _ T j Hj)) as (f & L & F). exists f. split; [ exact L | split; [ exact F | ] ].
  intros ->. destruct (posfb_ok _ _ _ _ _ T1) as (g & Lg & G). rewrite L in Lg. injection Lg as ->. exact G.
Qed.
Definition turnmb (m : mem) (b : block) (o B : Z) : bool := (B =? 1) &&
  match fld32 m b (o + 16 * 0 + 4 * 0), fld32 m b (o + 16 * 0 + 4 * 2), fld32 m b (o + 16 * 2 + 4 * 0), fld32 m b (o + 16 * 2 + 4 * 2) with
  | Some f0, Some f2, Some g0, Some g2 => SurfTurn.turnb f0 f2 g0 g2 | _, _, _, _ => false end.
Lemma turnmb_ok : forall m b o B, turnmb m b o B = true -> SurfTurn.turnm m b o B.
Proof.
  intros m b o B H. unfold turnmb in H. apply andb_prop in H as (E & H). apply Z.eqb_eq in E. subst B.
  destruct (fld32 m b (o + 16 * 0 + 4 * 0)) as [f0 |] eqn:L1; [ | discriminate H ]. destruct (fld32 m b (o + 16 * 0 + 4 * 2)) as [f2 |] eqn:L2; [ | discriminate H ].
  destruct (fld32 m b (o + 16 * 2 + 4 * 0)) as [g0 |] eqn:L3; [ | discriminate H ]. destruct (fld32 m b (o + 16 * 2 + 4 * 2)) as [g2 |] eqn:L4; [ | discriminate H ].
  exact (SurfTurn.turnb_ok m b o _ _ _ _ H (fld32_ok _ _ _ _ L1) (fld32_ok _ _ _ _ L2) (fld32_ok _ _ _ _ L3) (fld32_ok _ _ _ _ L4)).
Qed.
Definition matb (m : mem) (b : block) (o B : Z) (c : Z -> Z) : bool :=
  all3 (fun i => all3 (fun j => posfb m b (o + 16 * i + 4 * j) (- B) B)) && (all3 (fun j => posfb m b (o + 48 + 4 * j) (c j) (c j + 1)) && posfb m b (o + 48 + 4 * 1) (c 4) (c 5))
  && ((2 <=? c 3) || turnmb m b o B && (posfb m b (o + 16 * 0 + 4) 0 0 && posfb m b (o + 16 * 2 + 4) 0 0) && ((posfb m b (o + 16 + 4 * 0) 0 0 && posfb m b (o + 16 + 4 * 2) 0 0) && posfb m b (o + 20) B B)).
Lemma matb_ok : forall m b o B c, matb m b o B c = true -> mat m b o B c.
Proof.
  intros m b o B c H. unfold matb in H. apply andb_prop in H as (H & U). apply andb_prop in H as (A & T). apply andb_prop in T as (T & T1). split; [ | split ].
  3: { intros HB. apply orb_prop in U as [U | U]; [ apply Z.leb_le in U; lia | ]. apply andb_prop in U as (U1 & U2). apply andb_prop in U1 as (UT & U1). split; [ | exact (turnmb_ok _ _ _ _ UT) ]. apply andb_prop in U1 as (U0 & U1). apply andb_prop in U2 as (U2 & U4). apply andb_prop in U2 as (U2 & U3).
    split; [ | split; [ | exact (posfb_ok _ _ _ _ _ U4) ] ]; intros i [-> | ->]; match goal with
      | |- exists f, Mem.load _ _ _ ?z = _ /\ _ => match goal with K : posfb _ _ z _ _ = true |- _ => destruct (posfb_ok _ _ _ _ _ K) as (f & L & F); exists f; (split; [ exact L | exact (proj2 (fb_fin 0 f) F) ]) end end. }
  - intros i j Hi Hj. pose proof (all3_ok _ A i Hi) as Q. cbv beta in Q. pose proof (all3_ok _ Q j Hj) as Q2. cbv beta in Q2.
    destruct (posfb_ok _ _ _ _ _ Q2) as (f & L & F). exists f. split; [ exact L | apply fb_fin; exact F ].
  - exact (pos2_ok _ _ _ _ T T1).
Qed.
Definition int0b (m : mem) (b : block) (z : Z) : bool := match CM.load Mint32 m b z with Some (Vint i) => Int.eq i Int.zero | _ => false end.
Lemma int0b_ok : forall m b z, int0b m b z = true -> Mem.load Mint32 m b z = Some (Vint Int.zero).
Proof.
  intros m b z H. unfold int0b in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[]|]; try discriminate H.
  apply Int.same_if_eq in H. subst. reflexivity.
Qed.
(* W and T are checked by the caller; e, e' give the range of the y from its whole part *)
Definition placedb (m : mem) (Ob : block) (oo x z r : Z) (e e' : Z -> Z * Z) (Wb Tb : (Z -> Z) -> bool) : bool :=
  let y1 := flr m Ob (oo + 164) in let y2 := flr m Ob (oo + 592) in
  let c := cofe x y1 z r (fst (e y1)) (snd (e y1)) in
  let c' := cofe x y2 z r (fst (e' y2)) (snd (e' y2)) in
  Wb c && (all3 (fun j => posfb m Ob (oo + 160 + 4 * j) (c j) (c j + 1)) && posfb m Ob (oo + 160 + 4 * 1) (c 4) (c 5)) && ((r =? 2) || (r =? 1) && (int0b m Ob (oo + 208 + 4 * 0) && int0b m Ob (oo + 208 + 4 * 2)))
  && (int0b m Ob (oo + 80)
      || match CM.load Mint32 m Ob (oo + 80) with Some (Vptr _ _) => Tb c' && matb m Ob (oo + 540) r c' | _ => false end).
Lemma placedb_ok : forall m Ob oo x z r e e' Wb Tb W T, (forall c, Wb c = true -> W c) -> (forall c, Tb c = true -> T c) -> placedb m Ob oo x z r e e' Wb Tb = true -> placed m Ob oo W T.
Proof.
  intros m Ob oo x z r e e' Wb Tb W T0 HW HT H. unfold placedb in H. cbv zeta in H. apply andb_prop in H as (H & T). apply andb_prop in H as (H & A).
  apply andb_prop in H as (Hc & PO). constructor.
  - eexists. split; [ exact (HW _ Hc) | split ].
    + apply andb_prop in PO as (PO & P1). exact (pos2_ok _ _ _ _ PO P1).
    + apply orb_prop in A as [A | A]; [ left; apply Z.eqb_eq in A; exact A | right ].
      apply andb_prop in A as (E & A). apply Z.eqb_eq in E. split; [ exact E | ]. apply andb_prop in A as (A0 & A2). intros i [-> | ->]; [ exact (int0b_ok _ _ _ A0) | exact (int0b_ok _ _ _ A2) ].
  - apply orb_prop in T as [T | T]; [ left; exact (int0b_ok _ _ _ T) | right ].
    rewrite CM.load_eq in T. destruct (Mem.load Mint32 m Ob (oo + 80)) as [[| | | | | tb to]|]; try discriminate T.
    apply andb_prop in T as (Hc' & M). exists tb, to. eexists. split; [ reflexivity | split; [ exact (HT _ Hc') | exact (matb_ok _ _ _ _ _ M) ] ].
Qed.
Definition lidWb (x y z : Z) (c : Z -> Z) : bool :=
  (x <=? c 0) && (c 0 <=? x + 200) && (y - 15 <=? c 1) && (c 1 <=? y) && (c 2 =? z) && (c 3 =? 1) && (y - 15 <=? c 4) && (c 5 <=? y).
Lemma lidWb_ok : forall x y z c, lidWb x y z c = true -> lidW x y z c.
Proof. intros x y z c H. unfold lidWb in H. zb. unfold lidW. lia. Qed.
Definition boxWb (x y z : Z) (c : Z -> Z) : bool := (c 0 =? x) && (y - 64 <=? c 1) && (c 1 <=? y + 240) && (c 2 =? z) && (c 3 =? 1).
Lemma boxWb_ok : forall x y z c, boxWb x y z c = true -> boxW x y z c.
Proof. intros x y z c H. unfold boxWb in H. zb. unfold boxW. lia. Qed.
Definition boxTb (x y z : Z) (c : Z -> Z) : bool := (c 0 =? x) && (c 1 =? y) && (c 2 =? z) && (c 3 =? 1) && (c 4 =? y) && (c 5 =? y).
Lemma boxTb_ok : forall x y z c, boxTb x y z c = true -> boxT x y z c.
Proof. intros x y z c H. unfold boxTb in H. zb. unfold boxT. lia. Qed.
Definition scalesb (m : mem) (Ob : block) (oo s : Z) : bool := all3 (fun j => posfb m Ob (oo + 44 + 4 * j) s s).
Lemma scalesb_ok : forall m Ob oo s, scalesb m Ob oo s = true -> scales Ob oo m s.
Proof. intros m Ob oo s H j Hj. exact (posfb_ok _ _ _ _ _ (all3_ok _ H j Hj)). Qed.

Definition stillb (m : mem) (Ob : block) (oo : Z) : bool :=
  match CM.load Mint32 m Ob (oo + 140) with Some (Vint f) => Int.eq (Int.and f (Int.repr 2590)) Int.zero | _ => false end.
Lemma stillb_ok : forall m Ob oo, stillb m Ob oo = true -> still m Ob oo.
Proof.
  intros m Ob oo H. unfold stillb in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[| f | | | | ]|] eqn:L; try discriminate H.
  exists f. split; [ exact L | exact (Int.same_if_eq _ _ H) ].
Qed.
Definition nodoorb (m : mem) (Ob : block) (oo : Z) : bool :=
  match CM.load Mint32 m Ob (oo + 304) with Some (Vint i) => Int.eq (Int.and i (Int.repr 2052)) Int.zero | _ => false end.
Lemma nodoorb_ok : forall m Ob oo, nodoorb m Ob oo = true -> nodoor m Ob oo.
Proof.
  intros m Ob oo H. unfold nodoorb in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[| f | | | | ]|] eqn:L; try discriminate H.
  exists f. split; [ exact L | exact (Int.same_if_eq _ _ H) ].
Qed.
Definition calmb (m : mem) (Ob : block) (oo : Z) : bool :=
  match CM.load Mint16signed m Ob (oo + 116) with Some (Vint g) => Int.eq (Int.and g (Int.repr 48)) Int.zero | _ => false end.
Lemma calmb_ok : forall m Ob oo, calmb m Ob oo = true -> calm m Ob oo.
Proof.
  intros m Ob oo H. unfold calmb in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[| f | | | | ]|] eqn:L; try discriminate H.
  exists f. split; [ exact L | exact (Int.same_if_eq _ _ H) ].
Qed.
Definition blvb (m : mem) (Ob : block) (oo a : Z) : bool :=
  match CM.load Mint16signed m Ob (oo + 116) with Some (Vint g) => Z.testbit (Int.signed g) 0 | _ => false end
  || (a =? 4) && match CM.load Mint32 m Ob (oo + 324) with Some (Vint p) => 3 <=? Int.signed p | _ => false end.
Lemma blvb_ok : forall m Ob oo a, blvb m Ob oo a = true -> blv m Ob oo a.
Proof.
  intros m Ob oo a H. unfold blvb in H. rewrite !CM.load_eq in H. apply orb_prop in H as [H | H]; [ left | right ].
  - destruct (Mem.load _ _ _ _) as [[| f | | | | ]|]; try discriminate H. exists f. auto.
  - apply andb_prop in H as (A & H). apply Z.eqb_eq in A. split; [ exact A | ].
    destruct (Mem.load _ _ _ _) as [[| f | | | | ]|]; try discriminate H. apply Z.leb_le in H. exists f. auto.
Qed.
Definition lid_b (m : mem) (Ob : block) (k : Z) : bool :=
  match rd_lid m Ob k with
  | Some l => existsb (fun p => let '(x, y, z) := p in let oo := k * OW.OSZ in let t := lt_of (l_a l) (l_t l) in
      placedb m Ob oo x z 1 (fun _ => (y - 15, y)) (fun _ => (y - 15, y)) (lidWb x y z) (lidWb x y z) && (scalesb m Ob oo 1 && (stillb m Ob oo && (nodoorb m Ob oo && calmb m Ob oo)))
      && (negb (live l) || posfb m Ob (oo + 160 + 4 * 0) (x + 4 * Z.max 0 (t - 30)) (x + 4 * Z.max 0 (t - 30)) && ((Z.min 30 t =? 0) && posfb m Ob (oo + 160 + 4 * 1) y y)))
      OW.cannon_lid_xyz
  | None => false end.
Lemma lid_b_ok : forall m Ob k, lid_b m Ob k = true -> lid_at_home m Ob k.
Proof.
  intros m Ob k H. unfold lid_b in H. destruct (rd_lid m Ob k) as [l|] eqn:R; [ | discriminate H ].
  apply existsb_exists in H as (((x & y) & z) & I & H). cbv zeta in H. apply andb_prop in H as (H & P). apply andb_prop in H as (A & S). apply andb_prop in S as (S & S'). apply andb_prop in S' as (S' & S2). apply andb_prop in S2 as (S2 & S3).
  exists x, y, z, l. split; [ exact I | split; [ exact R | split; [ exact (placedb_ok _ _ _ _ _ _ _ _ _ _ _ _ (lidWb_ok x y z) (lidWb_ok x y z) A) | split; [ exact (conj (scalesb_ok _ _ _ _ S) (conj (stillb_ok _ _ _ S') (conj (nodoorb_ok _ _ _ S2) (calmb_ok _ _ _ S3)))) | ] ] ] ].
  intros Lv. rewrite Lv in P. cbn [negb orb] in P. apply andb_prop in P as (P0 & P1).
  split; [ exact (posfb_ok _ _ _ _ _ P0) | ]. apply andb_prop in P1 as (E0 & P1). apply Z.eqb_eq in E0.
  destruct (posfb_ok _ _ _ _ _ P1) as (f & L & F & Lo & Hi). exists f. split; [ exact L | split; [ exact F | ] ]. rewrite E0. lra.
Qed.
Definition bstillb (m : mem) (Ob : block) (oo : Z) : bool :=
  match CM.load Mint32 m Ob (oo + 140) with Some (Vint f) => Int.eq (Int.and f (Int.repr 2582)) Int.zero | _ => false end.
Lemma bstillb_ok : forall m Ob oo, bstillb m Ob oo = true -> bstill m Ob oo.
Proof.
  intros m Ob oo H. unfold bstillb in H. rewrite CM.load_eq in H. destruct (Mem.load _ _ _ _) as [[| f | | | | ]|] eqn:L; try discriminate H.
  exists f. split; [ exact L | exact (Int.same_if_eq _ _ H) ].
Qed.
Definition boxsb (m : mem) (Ob : block) (oo y : Z) (l : lid) : bool :=
  let n := by_n (l_a l) (l_t l) in
  nodoorb m Ob oo && (calmb m Ob oo && blvb m Ob oo (l_a l)) && ((l_a l =? l_p l)
   && ((0 <=? l_a l)
   && ((l_a l <=? 5)
   && ((0 <=? l_t l)
   && (((l_off l =? 32) || (l_off l =? 0) && (l_a l =? 0))
   && (bstillb m Ob oo
   && (posfb m Ob (oo + 184) 0 0
   && (posfb m Ob (oo + 164) (y - 8 * n) (y + 30 * n)
   && ((negb (l_off l =? 32) || posfb m Ob (oo + 360) y y)
   && (negb (l_a l =? 3) || (l_t l <=? 7) && posfb m Ob (oo + 176) 0 30 && posfb m Ob (oo + 228) (-8) 0)))))))))).
Lemma boxsb_ok : forall m Ob oo y l, boxsb m Ob oo y l = true -> boxs m Ob oo y l.
Proof.
  intros m Ob oo y l H. unfold boxsb in H. cbv zeta in H.
  apply andb_prop in H as (Hf & H). apply andb_prop in Hf as (Hi & Hg). apply andb_prop in Hg as (Hg & Hv).
  apply andb_prop in H as (H1 & H). apply andb_prop in H as (H2 & H). apply andb_prop in H as (H3 & H). apply andb_prop in H as (H4 & H).
  apply andb_prop in H as (H5 & H). apply andb_prop in H as (H6 & H). apply andb_prop in H as (H7 & H). apply andb_prop in H as (H8 & H).
  apply andb_prop in H as (H9 & H). apply Z.eqb_eq in H1. apply Z.leb_le in H2, H3, H4.
  constructor.
  - exact H1.
  - lia.
  - exact H4.
  - apply orb_prop in H5 as [E | E]; [ left; apply Z.eqb_eq; exact E | right ]. apply andb_prop in E as (E1 & E2). apply Z.eqb_eq in E1, E2. auto.
  - exact (bstillb_ok _ _ _ H6).
  - exact (posfb_ok _ _ _ _ _ H7).
  - exact (posfb_ok _ _ _ _ _ H8).
  - intros E. rewrite E in H9. exact (posfb_ok _ _ _ _ _ H9).
  - intros E. rewrite E in H. change (negb (3 =? 3)) with false in H. cbn [orb] in H. apply andb_prop in H as (H & V2). apply andb_prop in H as (T & V1).
    split; [ apply Z.leb_le; exact T | split; [ exact (posfb_ok _ _ _ _ _ V1) | exact (posfb_ok _ _ _ _ _ V2) ] ].
  - exact (nodoorb_ok _ _ _ Hi).
  - exact (calmb_ok _ _ _ Hg).
  - exact (blvb_ok _ _ _ _ Hv).
Qed.
Definition box_b (m : mem) (Ob : block) (k : Z) : bool :=
  match rd_lid m Ob k with
  | Some l => existsb (fun p => let '(x, y, z) := p in
      placedb m Ob (k * OW.OSZ) x z 1 (fun f => (f, f + 1)) (fun _ => (y, y)) (boxWb x y z) (boxTb x y z) && (negb (l_a l =? 2) || (l_t l =? 0) || scalesb m Ob (k * OW.OSZ) 2)
      && boxsb m Ob (k * OW.OSZ) y l) OW.box_xyz
  | None => false end.
Lemma box_b_ok : forall m Ob k, box_b m Ob k = true -> box_at_home m Ob k.
Proof.
  intros m Ob k H. unfold box_b in H. destruct (rd_lid m Ob k) as [l|] eqn:R; [ | discriminate H ].
  apply existsb_exists in H as (((x & y) & z) & I & H). apply andb_prop in H as (H & B). apply andb_prop in H as (A & S).
  exists x, y, z, l. split; [ exact I | split; [ exact R | split; [ exact (placedb_ok _ _ _ _ _ _ _ _ _ _ _ _ (boxWb_ok x y z) (boxTb_ok x y z) A) | split; [ | exact (boxsb_ok _ _ _ _ _ B) ] ] ] ].
  intros Ea Et. apply orb_prop in S as [S | S]; [ | exact (scalesb_ok _ _ _ _ S) ].
  rewrite (proj2 (Z.eqb_eq _ _) Ea), (proj2 (Z.eqb_neq _ _) Et) in S. discriminate S.
Qed.
(* nl lids, nb boxes *)
Definition places_b (nl nb : nat) (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge object_list_processor._gObjectPool, Genv.find_symbol ge object_list_processor._gObjectListArray with
  | Some pool, Some la =>
      match ring_runs ge m pool la 9 OW.LIDS, ring_runs ge m pool la 9 OW.BOXS with
      | Some lk, Some bk => Nat.eqb (length lk) nl && Nat.eqb (length bk) nb && forallb (lid_b m pool) lk && forallb (box_b m pool) bk
      | _, _ => false end
  | _, _ => false end.
Lemma places_b_ok : forall nl nb ge m, places_b nl nb ge m = true -> places ge m.
Proof.
  intros nl nb ge m H. unfold places_b in H. destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|] eqn:Sp; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|] eqn:Sl; [ | discriminate H ].
  destruct (ring_runs ge m pool la 9 OW.LIDS) as [lk|] eqn:Rl; [ | discriminate H ].
  destruct (ring_runs ge m pool la 9 OW.BOXS) as [bk|] eqn:Rb; [ | discriminate H ].
  apply andb_prop in H as (H & B). apply andb_prop in H as (_ & A). rewrite forallb_forall in A, B.
  exists pool, la, lk, bk. repeat (split; [ assumption | ]). split; intros k I; [ exact (lid_b_ok _ _ _ (A k I)) | exact (box_b_ok _ _ _ (B k I)) ].
Qed.
