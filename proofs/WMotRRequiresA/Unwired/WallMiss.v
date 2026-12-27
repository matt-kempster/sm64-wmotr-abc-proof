(* ======================================================================= *)
(* WallMiss.v -- a wall search that hits nothing moves nothing.             *)
(*   wmiss       the tests of find_wall_collisions_from_list on one surface *)
(*               (height, plane distance, the edges of a wall in either     *)
(*               projection, either sign of the normal) reject it           *)
(*   list_miss   every surface of the list rejects the point: the result is *)
(*               0 and no memory changes                                    *)
(*   walls_miss  find_wall_collisions, both lists of the point's cell: the  *)
(*               result is 0; it writes only numWalls := 0 and gNumCalls    *)
(* The point, the height offset and the radius (<= 200) are parameters.     *)
(* For the buddy's object_step; Mario's wall tests need the same lemma.      *)
(* Not used by a capstone yet.                                              *)
(*                                                                          *)
(* OPEN: PLAN FOR BuddyCalls.step_ok (geometry read by a script, not proved)*)
(*  floors  at (3684, 4660) only two static ones pass, -2738 and the death  *)
(*          plane -8191, BOTH level: whichever is reported, the speed stays *)
(*          sqrtf(0) * friction = 0.  So the floor need not be identified.  *)
(*  y       DONE: BuddyRange.yr (y = -2738, vy = 0; yr_step) is in         *)
(*          BuddyPlace.settled, and BuddyFloat.dist_ok takes it.           *)
(*  walls   10 static in his cell (x 11, z 12).  8 have a plane more than   *)
(*          100 away at any y.  The two at x = 3607 are 77 away: the edge   *)
(*          clause of wmiss rejects them at any y (edge 2 below -3250,      *)
(*          edge 3 above).                                                  *)
(*  what ent still needs, and where it is:                                  *)
(*    walls and level floors: BuddyGeo.geo (new clause, the invariant had   *)
(*      no floor normal and no wall at radius 100);                         *)
(*    gEnvironmentRegions = NULL: in FfWorld.ffw, use GeoVals.wat_val;       *)
(*    gGfxPoolEnd = a pointer into gGfxPools' block: MISSING.  Nothing in   *)
(*      the invariant mentions it, so it needs a clause (start, frame 1;    *)
(*      select_gfx_pool resets it each frame, MidKeep).                     *)
(*  Put gGfxPoolEnd in BuddyReal.BV with an St field (object_step relies on *)
(*  it), and sObjFloor, gGfxPools, FloorList.ff_statics in BQ.              *)
(*  DONE: obj_find_wall (BuddyWall.obj_wall_ok), obj_orient_graph with      *)
(*  mtxf_align_terrain_normal (OrientFoot.orient_run).                      *)
(*  Left to walk: turn_obj_away_from_steep_floor, calc_new_obj_vel_and_pos_y*)
(*  (its y arithmetic is BuddyRange.ystep; BuddyRange.dcmp for the double   *)
(*  tests), obj_update_pos_vel_xz, obj_splash, object_step (sines:          *)
(*  SurfXf.sine_ok with SpawnStay.sin_get; it must join ent too).           *)
(*  A NULL floor is harmless: object_step then only turns his yaw.           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList WallList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead Unwired.BuddyCalls.
Import ListNotations.
Local Open Scope Z_scope.
Module SC := surface_collision.
Local Notation u := Ptrofs.unsigned.

Definition c200 : float32 := Float32.of_bits (Int.repr 1128792064).
Definition f32i (z : int) : float32 := Float32.of_int z.
Definition plane (x y z nx ny nz oo : float32) : float32 :=
  Float32.add (Float32.add (Float32.add (Float32.mul nx x) (Float32.mul ny y)) (Float32.mul nz z)) oo.
(* the code's edge test, w = -z *)
Definition edge (y z : float32) (yi wi yj wj : float32) : float32 :=
  Float32.sub (Float32.mul (Float32.sub yi y) (Float32.sub wj wi)) (Float32.mul (Float32.sub wi (Float32.neg z)) (Float32.sub yj yi)).
(* without the flag "x projection": w = x *)
Definition xedge (y x : float32) (yi wi yj wj : float32) : float32 :=
  Float32.sub (Float32.mul (Float32.sub yi y) (Float32.sub wj wi)) (Float32.mul (Float32.sub wi x) (Float32.sub yj yi)).
Definition nw (z : int) : float32 := f32i (Int.neg z).
Definition gt0 (f : float32) : bool := Float32.cmp Cgt f (Float32.of_bits (Int.repr 0)).
Definition lt0 (f : float32) : bool := Float32.cmp Clt f (Float32.of_bits (Int.repr 0)).

Record wmiss (m : mem) (b : block) (o : ptrofs) (x y z r : float32) : Prop := WM {
  wm_o : u o + 48 <= Ptrofs.max_unsigned;
  wm_t : exists ly uy fl nx ny nz oo y1 z1 y2 z2 y3 z3 x1 x2 x3,
    Mem.load Mint16signed m b (u o + 6) = Some (Vint ly) /\ Mem.load Mint16signed m b (u o + 8) = Some (Vint uy)
    /\ Mem.load Mint8signed m b (u o + 4) = Some (Vint fl)
    /\ Mem.load Mfloat32 m b (u o + 28) = Some (Vsingle nx) /\ Mem.load Mfloat32 m b (u o + 32) = Some (Vsingle ny)
    /\ Mem.load Mfloat32 m b (u o + 36) = Some (Vsingle nz) /\ Mem.load Mfloat32 m b (u o + 40) = Some (Vsingle oo)
    /\ Mem.load Mint16signed m b (u o + 12) = Some (Vint y1) /\ Mem.load Mint16signed m b (u o + 14) = Some (Vint z1)
    /\ Mem.load Mint16signed m b (u o + 18) = Some (Vint y2) /\ Mem.load Mint16signed m b (u o + 20) = Some (Vint z2)
    /\ Mem.load Mint16signed m b (u o + 24) = Some (Vint y3) /\ Mem.load Mint16signed m b (u o + 26) = Some (Vint z3)
    /\ Mem.load Mint16signed m b (u o + 10) = Some (Vint x1) /\ Mem.load Mint16signed m b (u o + 16) = Some (Vint x2)
    /\ Mem.load Mint16signed m b (u o + 22) = Some (Vint x3)
    /\ (Float32.cmp Clt y (f32i ly) || Float32.cmp Cgt y (f32i uy)
        || Float32.cmp Clt (plane x y z nx ny nz oo) (Float32.neg r) || Float32.cmp Cgt (plane x y z nx ny nz oo) r
        || negb (Int.eq (Int.and fl (Int.repr 8)) Int.zero) 
           && (if gt0 nx then gt0 (edge y z (f32i y1) (nw z1) (f32i y2) (nw z2)) || gt0 (edge y z (f32i y2) (nw z2) (f32i y3) (nw z3))
                 || gt0 (edge y z (f32i y3) (nw z3) (f32i y1) (nw z1))
               else lt0 (edge y z (f32i y1) (nw z1) (f32i y2) (nw z2)) || lt0 (edge y z (f32i y2) (nw z2) (f32i y3) (nw z3))
                 || lt0 (edge y z (f32i y3) (nw z3) (f32i y1) (nw z1)))
        || Int.eq (Int.and fl (Int.repr 8)) Int.zero
           && (if gt0 nz then gt0 (xedge y x (f32i y1) (f32i x1) (f32i y2) (f32i x2)) || gt0 (xedge y x (f32i y2) (f32i x2) (f32i y3) (f32i x3)) || gt0 (xedge y x (f32i y3) (f32i x3) (f32i y1) (f32i x1))
               else lt0 (xedge y x (f32i y1) (f32i x1) (f32i y2) (f32i x2)) || lt0 (xedge y x (f32i y2) (f32i x2) (f32i y3) (f32i x3)) || lt0 (xedge y x (f32i y3) (f32i x3) (f32i y1) (f32i x1))))%bool = true }.
Definition vmiss (m : mem) (s : val) (x y z r : float32) : Prop := forall b o, s = Vptr b o -> wmiss m b o x y z r.
Definition lmiss (m : mem) (hd : val) (x y z r : float32) : Prop := forall s, on_list m hd s -> vmiss m s x y z r.

Lemma wp_cont : forall ge e (Q : post) L m, Q Out_continue L m -> wp ge e Scontinue Q L m.
Proof. intros ge e Q L m H le t le' m' out A X. inv X. exists L. split; assumption. Qed.

(* float code, with -, comparisons and s16 operands *)
Lemma cond_b : forall c m (P1 P2 : Prop), (c = true -> P1) -> (c = false -> P2) -> cond (Val.of_bool c) tint m P1 P2.
Proof. intros [] m P1 P2 A B; [ exact (A eq_refl) | exact (B eq_refl) ]. Qed.
Lemma cst_b : forall m c (K : val -> Prop), K (Val.of_bool c) -> cst m (Val.of_bool c) tint tbool K.
Proof. intros m [] K H; unfold cst; try exact H; intros v E; cbn in E; injection E as <-; exact H. Qed.
Lemma ev_sub : forall ge m a (b : float32) v, sem_binary_operation ge Osub (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Vsingle (Float32.sub a b).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_mul : forall ge m a (b : float32) v, sem_binary_operation ge Omul (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Vsingle (Float32.mul a b).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_add : forall ge m a (b : float32) v, sem_binary_operation ge Oadd (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Vsingle (Float32.add a b).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_lt : forall ge m a (b : float32) v, sem_binary_operation ge Olt (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Val.of_bool (Float32.cmp Clt a b).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_gt : forall ge m a (b : float32) v, sem_binary_operation ge Ogt (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Val.of_bool (Float32.cmp Cgt a b).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_lti : forall ge m a (b : int) v, sem_binary_operation ge Olt (Vsingle a) tfloat (Vint b) tshort m = Some v -> v = Val.of_bool (Float32.cmp Clt a (f32i b)).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_gti : forall ge m a (b : int) v, sem_binary_operation ge Ogt (Vsingle a) tfloat (Vint b) tshort m = Some v -> v = Val.of_bool (Float32.cmp Cgt a (f32i b)).
Proof. intros ge m a b v E. injection E as <-. reflexivity. Qed.
Lemma ev_neg : forall m a v, sem_unary_operation Oneg (Vsingle a) tfloat m = Some v -> v = Vsingle (Float32.neg a).
Proof. intros m a v E. injection E as <-. reflexivity. Qed.
Lemma ev_negi : forall m a v, sem_unary_operation Oneg (Vint a) tshort m = Some v -> v = Vint (Int.neg a).
Proof. intros m a v E. injection E as <-. reflexivity. Qed.
Lemma ev_ff : forall m a v, sem_cast (Vsingle a) tfloat tfloat m = Some v -> v = Vsingle a.
Proof. intros m a v E. injection E as <-. reflexivity. Qed.
Lemma ev_if : forall m a v, sem_cast (Vint a) tint tfloat m = Some v -> v = Vsingle (f32i a).
Proof. intros m a v E. injection E as <-. reflexivity. Qed.
Lemma ev_is : forall m a v, sem_cast (Vint a) tshort tfloat m = Some v -> v = Vsingle (f32i a).
Proof. intros m a v E. injection E as <-. reflexivity. Qed.
Ltac fcv := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with
  | sem_binary_operation _ Osub _ _ _ _ _ = _ => apply ev_sub in E
  | sem_binary_operation _ Omul _ _ _ _ _ = _ => apply ev_mul in E
  | sem_binary_operation _ Oadd _ _ _ _ _ = _ => apply ev_add in E
  | sem_binary_operation _ Olt _ _ (Vsingle _) _ _ = _ => apply ev_lt in E
  | sem_binary_operation _ Ogt _ _ (Vsingle _) _ _ = _ => apply ev_gt in E
  | sem_binary_operation _ Olt _ _ (Vint _) _ _ = _ => apply ev_lti in E
  | sem_binary_operation _ Ogt _ _ (Vint _) _ _ = _ => apply ev_gti in E
  | sem_unary_operation Oneg (Vsingle _) _ _ = _ => apply ev_neg in E
  | sem_unary_operation Oneg (Vint _) _ _ = _ => apply ev_negi in E
  | sem_cast (Vsingle _) _ _ _ = _ => apply ev_ff in E
  | sem_cast (Vint _) tint _ _ = _ => apply ev_if in E
  | sem_cast (Vint _) tshort _ _ = _ => apply ev_is in E
  end; subst v; evs.

Section WALK.
Variables (ge : genv).
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
(* one edge test, on its own: the rest of the body is not in sight *)
Lemma wp_edge : forall e ya wa yb wb a b (Q : post) L m y z f1 g1 f2 g2,
  fnd L ya = Some (Vsingle f1) -> fnd L wa = Some (Vsingle g1) -> fnd L yb = Some (Vsingle f2) -> fnd L wb = Some (Vsingle g2) ->
  fnd L SC._y = Some (Vsingle y) -> fnd L SC._pz = Some (Vsingle z) ->
  (gt0 (edge y z f1 g1 f2 g2) = true -> wp ge e a Q L m) -> (gt0 (edge y z f1 g1 f2 g2) = false -> wp ge e b Q L m) ->
  wp ge e (Sifthenelse (Ebinop Ogt (Ebinop Osub
     (Ebinop Omul (Ebinop Osub (Etempvar ya tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar wb tfloat) (Etempvar wa tfloat) tfloat) tfloat)
     (Ebinop Omul (Ebinop Osub (Etempvar wa tfloat) (Eunop Oneg (Etempvar SC._pz tfloat) tfloat) tfloat) (Ebinop Osub (Etempvar yb tfloat) (Etempvar ya tfloat) tfloat) tfloat) tfloat)
     (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) tint) a b) Q L m.
Proof.
  intros e ya wa yb wb a b Q L m y z f1 g1 f2 g2 A1 A2 A3 A4 A5 A6 H1 H2. apply wp_if; [ assumption | ]. generalize dependent (wp ge e a Q L m). generalize dependent (wp ge e b Q L m).
  intros P2 H2 P1 H1. evs. rewrite A1, A2, A3, A4, A5, A6. evs. repeat fcv.
  apply cond_b; assumption.
Qed.
Lemma wp_edgel : forall e ya wa yb wb a b (Q : post) L m y z f1 g1 f2 g2,
  fnd L ya = Some (Vsingle f1) -> fnd L wa = Some (Vsingle g1) -> fnd L yb = Some (Vsingle f2) -> fnd L wb = Some (Vsingle g2) ->
  fnd L SC._y = Some (Vsingle y) -> fnd L SC._pz = Some (Vsingle z) ->
  (lt0 (edge y z f1 g1 f2 g2) = true -> wp ge e a Q L m) -> (lt0 (edge y z f1 g1 f2 g2) = false -> wp ge e b Q L m) ->
  wp ge e (Sifthenelse (Ebinop Olt (Ebinop Osub
     (Ebinop Omul (Ebinop Osub (Etempvar ya tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar wb tfloat) (Etempvar wa tfloat) tfloat) tfloat)
     (Ebinop Omul (Ebinop Osub (Etempvar wa tfloat) (Eunop Oneg (Etempvar SC._pz tfloat) tfloat) tfloat) (Ebinop Osub (Etempvar yb tfloat) (Etempvar ya tfloat) tfloat) tfloat) tfloat)
     (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) tint) a b) Q L m.
Proof.
  intros e ya wa yb wb a b Q L m y z f1 g1 f2 g2 A1 A2 A3 A4 A5 A6 H1 H2. apply wp_if; [ assumption | ]. generalize dependent (wp ge e a Q L m). generalize dependent (wp ge e b Q L m).
  intros P2 H2 P1 H1. evs. rewrite A1, A2, A3, A4, A5, A6. evs. repeat fcv.
  apply cond_b; assumption.
Qed.
(* the same without the flag: px for -pz *)
Lemma wp_xedge : forall e ya wa yb wb a b (Q : post) L m y z f1 g1 f2 g2,
  fnd L ya = Some (Vsingle f1) -> fnd L wa = Some (Vsingle g1) -> fnd L yb = Some (Vsingle f2) -> fnd L wb = Some (Vsingle g2) ->
  fnd L SC._y = Some (Vsingle y) -> fnd L SC._px = Some (Vsingle z) ->
  (gt0 (xedge y z f1 g1 f2 g2) = true -> wp ge e a Q L m) -> (gt0 (xedge y z f1 g1 f2 g2) = false -> wp ge e b Q L m) ->
  wp ge e (Sifthenelse (Ebinop Ogt (Ebinop Osub
     (Ebinop Omul (Ebinop Osub (Etempvar ya tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar wb tfloat) (Etempvar wa tfloat) tfloat) tfloat)
     (Ebinop Omul (Ebinop Osub (Etempvar wa tfloat) (Etempvar SC._px tfloat) tfloat) (Ebinop Osub (Etempvar yb tfloat) (Etempvar ya tfloat) tfloat) tfloat) tfloat)
     (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) tint) a b) Q L m.
Proof.
  intros e ya wa yb wb a b Q L m y z f1 g1 f2 g2 A1 A2 A3 A4 A5 A6 H1 H2. apply wp_if; [ assumption | ]. generalize dependent (wp ge e a Q L m). generalize dependent (wp ge e b Q L m).
  intros P2 H2 P1 H1. evs. rewrite A1, A2, A3, A4, A5, A6. evs. repeat fcv.
  apply cond_b; assumption.
Qed.
Lemma wp_xedgel : forall e ya wa yb wb a b (Q : post) L m y z f1 g1 f2 g2,
  fnd L ya = Some (Vsingle f1) -> fnd L wa = Some (Vsingle g1) -> fnd L yb = Some (Vsingle f2) -> fnd L wb = Some (Vsingle g2) ->
  fnd L SC._y = Some (Vsingle y) -> fnd L SC._px = Some (Vsingle z) ->
  (lt0 (xedge y z f1 g1 f2 g2) = true -> wp ge e a Q L m) -> (lt0 (xedge y z f1 g1 f2 g2) = false -> wp ge e b Q L m) ->
  wp ge e (Sifthenelse (Ebinop Olt (Ebinop Osub
     (Ebinop Omul (Ebinop Osub (Etempvar ya tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar wb tfloat) (Etempvar wa tfloat) tfloat) tfloat)
     (Ebinop Omul (Ebinop Osub (Etempvar wa tfloat) (Etempvar SC._px tfloat) tfloat) (Ebinop Osub (Etempvar yb tfloat) (Etempvar ya tfloat) tfloat) tfloat) tfloat)
     (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) tint) a b) Q L m.
Proof.
  intros e ya wa yb wb a b Q L m y z f1 g1 f2 g2 A1 A2 A3 A4 A5 A6 H1 H2. apply wp_if; [ assumption | ]. generalize dependent (wp ge e a Q L m). generalize dependent (wp ge e b Q L m).
  intros P2 H2 P1 H1. evs. rewrite A1, A2, A3, A4, A5, A6. evs. repeat fcv.
  apply cond_b; assumption.
Qed.
Variables (bd : block) (od : ptrofs).
Hypothesis Hod : u od + 40 <= Ptrofs.max_unsigned.

Lemma set_data : forall x fld ty d ch (Q : post) L m, fnd L SC._data = Some (Vptr bd od) -> field_offset ge fld wcd_members = OK (d, Full) ->
  0 <= d < 40 -> access_mode ty = By_value ch -> (forall v, Mem.load ch m bd (u od + d) = Some v -> Q Out_normal (up x v L) m) ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar SC._data (tptr wcd_ty)) wcd_ty) fld ty)) Q L m.
Proof.
  intros x fld ty d ch Q L m FL FO Rd AM H. apply (wp_setl ge empty_env _ _ ch bd (Ptrofs.add od (Ptrofs.repr d))); [ | exact I | exact AM | ].
  - intros le A b' o' bf' K. pose proof (A _ _ FL) as A'. eapply data_lv with (avoid := fun _ : block => True); first [ eassumption | exact I | change Ptrofs.modulus with 4294967296; num ].
  - intros v K. apply H. rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d), Ptrofs.unsigned_repr in K by (pose proof (Ptrofs.unsigned_range od); num). exact K.
Qed.

Variables (m : mem) (x y0 z oy r : float32).
Let y := Float32.add y0 oy.
Hypothesis Lx : Mem.load Mfloat32 m bd (u od) = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bd (u od + 4) = Some (Vsingle y0).
Hypothesis Lz : Mem.load Mfloat32 m bd (u od + 8) = Some (Vsingle z).
Hypothesis Lo : Mem.load Mfloat32 m bd (u od + 12) = Some (Vsingle oy).
Hypothesis Lr : Mem.load Mfloat32 m bd (u od + 16) = Some (Vsingle r).
Hypothesis Hr : Float32.cmp Cgt r c200 = false.

Definition env1 (nd : val) : lenv := [ (SC._surfaceNode, nd); (SC._radius, Vsingle r); (SC._x, Vsingle x); (SC._y, Vsingle y);
  (SC._z, Vsingle z); (SC._numCols, Vint (Int.repr 0)) ].
Definition LI (L : lenv) (mm : mem) : Prop := mm = m /\ exists nd, lmiss m nd x y z r /\ lsub (env1 nd) L.

Ltac ld1 := let v := fresh "v" in let E := fresh "E" in intros v E; ofs E;
  match goal with K : Mem.load ?ch ?m ?b ?z = Some _ |- _ => match type of E with Mem.load ch m b ?z' = Some _ =>
    replace z' with z in E by num; rewrite K in E; injection E as <- end end; evs.
Ltac cb := first [ apply cst_b; evs | apply cond_b; intro ].
Ltac wk := repeat first [ stp | ld1 | fcv | cb ].

Theorem list_miss : forall hd t m' vr, lmiss m hd x y z r ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list) [hd; Vptr bd od] t m' vr -> vr = Vint (Int.repr 0) /\ m' = m.
Proof.
  intros hd t m' vr HL H. fstart SC.f_find_wall_collisions_from_list.
  stp. eapply (set_data _ _ _ 16); [ cbn [fnd]; clo; reflexivity | reflexivity | lia | reflexivity | ]. intros v E. rewrite Lr in E. injection E as <-. evs.
  stp. eapply (set_data _ _ _ 0); [ cbn [fnd]; clo; reflexivity | reflexivity | lia | reflexivity | ]. intros v E. rewrite Z.add_0_r, Lx in E. injection E as <-. evs.
  stp. stp. eapply (set_data _ _ _ 4); [ cbn [fnd]; clo; reflexivity | reflexivity | lia | reflexivity | ]. intros v E. rewrite Ly in E. injection E as <-. evs.
  stp. eapply (set_data _ _ _ 12); [ cbn [fnd]; clo; reflexivity | reflexivity | lia | reflexivity | ]. intros v E. rewrite Lo in E. injection E as <-. evs.
  stp. fcv. fold y.
  stp. eapply (set_data _ _ _ 8); [ cbn [fnd]; clo; reflexivity | reflexivity | lia | reflexivity | ]. intros v E. rewrite Lz in E. injection E as <-. evs.
  stp. stp. stp. stp. fcv. apply cond_b; intro Cr; [ change (Float32.cmp Cgt r c200 = true) in Cr; congruence | ]. stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ LI L mm).
  2: { intros o L mm (-> & -> & nd & _ & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold env1. stp. unfold Post. evs. split; reflexivity. }
  unfold Swhile. apply (wp_loop ge empty_env LI).
  { split; [ reflexivity | ]. exists hd. split; [ exact HL | unfold env1; known ]. }
  clear HL hd Post. intros L mm (-> & nd & HL & Ls).
  apply (wp_impl ge empty_env _ (fun o L1 mm => (o = Out_break \/ o = Out_normal \/ o = Out_continue) /\ LI L1 mm)).
  2: { intros o L1 mm ([-> | [-> | ->]] & K); [ split; [ reflexivity | exact K ] | stp; exact K | stp; exact K ]. }
  apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L.
  assert (Done : forall o nd' L1, (o = Out_break \/ o = Out_normal \/ o = Out_continue) -> lmiss m nd' x y z r -> lsub (env1 nd') L1 ->
    (o = Out_break \/ o = Out_normal \/ o = Out_continue) /\ LI L1 m) by (intros o nd' L1 A B C; split; [ exact A | split; [ reflexivity | exists nd'; split; assumption ] ]).
  unfold env1. set (Q := fun (o : outcome) (L1 : lenv) (mm : mem) => (o = Out_break \/ o = Out_normal \/ o = Out_continue) /\ LI L1 mm). fold Q in Done.
  apply wp_seq. evs. apply wp_if_any.
  2: { stp. unfold Q. apply (Done _ nd); [ auto | exact HL | unfold env1; known ]. }
  stp. stp. stp. destruct nd as [ | | | | | bn on ]; try exact I. evs. intros s Es. rewrite <- padd_add in Es.
  assert (Hs : vmiss m s x y z r) by (apply HL; apply ol_here; exact Es).
  stp. stp. intros nd' En. rewrite <- padd_add in En.
  assert (HL' : lmiss m nd' x y z r) by (intros s' O; apply HL; eapply ol_next; [ exact En | exact O ]).
  clear HL Es En. destruct s as [ | | | | | b o ]; try (stp; stp; stp; stp; exact I).
  destruct (Hs b o eq_refl) as (Ro & ly & uy & fl & nx & ny & nz & oo & y1 & z1 & y2 & z2 & y3 & z3 & x1 & x2 & x3 & Lly & Luy & Lfl & Lnx & Lny & Lnz & Loo & Ly1 & Lz1 & Ly2 & Lz2 & Ly3 & Lz3 & Lx1 & Lx2 & Lx3 & T).
  pose proof (Ptrofs.unsigned_range o) as Po.
  Ltac fin Done := try apply wp_cont; eapply Done; [ auto | eassumption | unfold env1; known ].
  wk; try (fin Done).
  unfold plane in T. repeat match goal with K : Float32.cmp _ _ _ = false |- _ => rewrite K in T end. cbn [orb] in T.
  intros v E. change (Some (Vint (Int.repr 8)) = Some v) in E. injection E as <-. evs.
  try (intros v E; change (Some (Vint (Int.and fl (Int.repr 8))) = Some v) in E; injection E as <-; evs).
  destruct (Int.eq (Int.and fl (Int.repr 8)) Int.zero) eqn:T1; cbn [negb andb orb] in T; rename T into T3; rewrite ?orb_false_r in T3.
  Ltac gox := repeat first [ stp | ld1 | fcv ].
  Ltac edx W := eapply W; [ cbn [fnd]; clo; reflexivity .. | | ].
  1: { gox. apply cond_b; intro C0; change (gt0 nz) with (Float32.cmp Cgt nz (Float32.of_bits (Int.repr 0))) in T3; rewrite C0 in T3; apply orb_prop in T3.
    - apply wp_seq; evs. edx wp_xedge; intro C1; [ gox; fin Done | ]. stp.
      apply wp_seq; evs. edx wp_xedge; intro C2; [ gox; fin Done | ]. stp.
      edx wp_xedge; intro C3; [ gox; fin Done | ].
      exfalso. unfold f32i in *. destruct T3 as [T3 | T3]; [ apply orb_prop in T3 as [T3 | T3] | ]; congruence.
    - apply wp_seq; evs. edx wp_xedgel; intro C1; [ gox; fin Done | ]. stp.
      apply wp_seq; evs. edx wp_xedgel; intro C2; [ gox; fin Done | ]. stp.
      edx wp_xedgel; intro C3; [ gox; fin Done | ].
      exfalso. unfold f32i in *. destruct T3 as [T3 | T3]; [ apply orb_prop in T3 as [T3 | T3] | ]; congruence. }
  Ltac go := repeat first [ stp | ld1 | fcv ].
  go. apply cond_b; intro C0; change (gt0 nx) with (Float32.cmp Cgt nx (Float32.of_bits (Int.repr 0))) in T3; rewrite C0 in T3; apply orb_prop in T3.
  Ltac ed W := eapply W; [ cbn [fnd]; clo; reflexivity .. | | ].
  - apply wp_seq; evs. ed wp_edge; intro C1; [ go; fin Done | ]. stp.
    apply wp_seq; evs. ed wp_edge; intro C2; [ go; fin Done | ]. stp.
    ed wp_edge; intro C3; [ go; fin Done | ].
    exfalso. unfold nw, f32i in *. destruct T3 as [T3 | T3]; [ apply orb_prop in T3 as [T3 | T3] | ]; congruence.
  - apply wp_seq; evs. ed wp_edgel; intro C1; [ go; fin Done | ]. stp.
    apply wp_seq; evs. ed wp_edgel; intro C2; [ go; fin Done | ]. stp.
    ed wp_edgel; intro C3; [ go; fin Done | ].
    exfalso. unfold nw, f32i in *. destruct T3 as [T3 | T3]; [ apply orb_prop in T3 as [T3 | T3] | ]; congruence.
Qed.
End WALK.

(* ---- find_wall_collisions ---- *)
Definition cell (v : Z) : Z := (v + 8192) / 1024.
Lemma cell_rng : forall v, -8192 < v < 8192 -> 0 <= cell v < 16.
Proof. intros v H. unfold cell. split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. Qed.
Lemma and15 : forall q, 0 <= q < 16 -> Int.and (Int.repr q) (Int.repr 15) = Int.repr q.
Proof.
  intros q H. assert (A : forallb (fun n => Int.eq (Int.and (Int.repr (Z.of_nat n)) (Int.repr 15)) (Int.repr (Z.of_nat n))) (seq 0 16) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in A. specialize (A (Z.to_nat q) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in A by lia. exact (Int.same_if_eq _ _ A).
Qed.
Lemma cst_p : forall mm v t1 a1 t2 a2 (K : val -> Prop), K v -> cst mm v (Tpointer t1 a1) (Tpointer t2 a2) K.
Proof.
  intros mm v t1 a1 t2 a2 K H. unfold cst. destruct v; try (intros v' E; cbn in E; first [ discriminate E | injection E as <-; exact H ]); exact H.
Qed.
Definition cellx (t : ident) : expr :=
  Ecast (Ebinop Oand
    (Ebinop Odiv (Ebinop Oadd (Etempvar t tshort) (Econst_int (Int.repr 8192) tint) tint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
    (Ebinop Osub (Ebinop Odiv (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
       (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint) (Econst_int (Int.repr 1) tint) tint) tint) tshort.
Lemma ev_shl : forall ge m v, sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint m = Some v -> v = Vint (Int.repr 1024).
Proof. intros ge m v E. change (Some (Vint (Int.repr 1024)) = Some v) in E. injection E as <-. reflexivity. Qed.
Lemma wp_cell : forall ge e x t v (Q : post) L m, (forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fnd L t = Some (Vint (Int.repr v)) -> -8192 < v < 8192 -> Q Out_normal (up x (Vint (Int.repr (cell v))) L) m -> wp ge e (Sset x (cellx t)) Q L m.
Proof.
  intros ge e x t v Q L m Hc F R H. unfold cellx. apply wp_set; [ exact Hc | ]. evs. rewrite F. evs.
  intros v1 E. apply ev_shl in E. subst v1. evs. rewrite add_repr. intros v1 E.
  rewrite (proj1 (div_ev ge m tint (v + 8192) 1024 eq_refl ltac:(lia) ltac:(lia))) in E. injection E as <-. evs.
  intros v1 E. apply ev_shl in E. subst v1. evs. change (Int.mul (Int.repr 2) (Int.repr 8192)) with (Int.repr 16384). intros v1 E.
  rewrite (proj1 (div_ev ge m tint 16384 1024 eq_refl ltac:(lia) ltac:(lia))) in E. injection E as <-. evs.
  change (Int.sub (Int.repr (16384 / 1024)) (Int.repr 1)) with (Int.repr 15). pose proof (cell_rng v R) as C. fold (cell v). rewrite and15, sext_small by lia. exact H.
Qed.

Section FWC.
Variables (ge : genv).
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Fl : is_fn ge SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list.
Variables (bnc : block).
Hypothesis Hnc : Genv.find_symbol ge SC._gNumCalls = Some bnc.
Variables (bd : block) (od : ptrofs).
Hypothesis Hod : u od + 40 <= Ptrofs.max_unsigned.
Variables (m : mem) (x y0 z oy r : float32) (vx vz : Z).
Hypothesis Lx : Mem.load Mfloat32 m bd (u od) = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bd (u od + 4) = Some (Vsingle y0).
Hypothesis Lz : Mem.load Mfloat32 m bd (u od + 8) = Some (Vsingle z).
Hypothesis Lo : Mem.load Mfloat32 m bd (u od + 12) = Some (Vsingle oy).
Hypothesis Lr : Mem.load Mfloat32 m bd (u od + 16) = Some (Vsingle r).
Hypothesis Hr : Float32.cmp Cgt r c200 = false.
(* the cell is found from the s16 casts of x and z *)
Hypothesis Cx : forall m' v, sem_cast (Vsingle x) tfloat tshort m' = Some v -> v = Vint (Int.repr vx).
Hypothesis Cz : forall m' v, sem_cast (Vsingle z) tfloat tshort m' = Some v -> v = Vint (Int.repr vz).
Hypothesis Rx : -8192 < vx < 8192.
Hypothesis Rz : -8192 < vz < 8192.
(* both wall lists of the cell: they are not in the caller's record, and all miss *)
Hypothesis Hls : forall id bp hd, In id part_ids -> Genv.find_symbol ge id = Some bp ->
  Mem.load Mint32 m bp (384 * cell vz + 24 * cell vx + 16) = Some hd ->
  bp <> bd /\ wf_list m (eq bd) hd /\ (forall b o, on_list m hd (Vptr b o) -> b <> bd) /\ lmiss m hd x (Float32.add y0 oy) z r.

Lemma lv_cd : forall le mm f ty d, le ! SC._colData = Some (Vptr bd od) -> fo1 (prog_comp_env SC.prog) SC._WallCollisionData f d = true ->
  LV ge empty_env le mm (Efield (Ederef (Etempvar SC._colData (tptr wcd_ty)) wcd_ty) f ty) bd (padd od d).
Proof. intros le mm f ty d A F. eapply (lv_fld ge empty_env le mm (prog_comp_env SC.prog)); [ apply lv_dt; exact A | exact I | reflexivity | exact F | intros id co K; exact (HC id co K) ]. Qed.
Lemma lv_nc : forall le mm, LV ge empty_env le mm (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._wall tshort) bnc (padd (Ptrofs.repr 0) 4).
Proof. intros le mm. eapply (lv_fld ge empty_env le mm (prog_comp_env SC.prog)); [ apply lv_var; [ reflexivity | exact Hnc ] | exact I | reflexivity | vm_compute; reflexivity | intros id co K; exact (HC id co K) ]. Qed.
Lemma lmiss_keep : forall m1 hd, Mem.unchanged_on (keep m (eq bd)) m m1 -> wf_list m (eq bd) hd -> (forall b o, on_list m hd (Vptr b o) -> b <> bd) ->
  lmiss m hd x (Float32.add y0 oy) z r -> lmiss m1 hd x (Float32.add y0 oy) z r.
Proof.
  intros m1 hd U W N M s O b o ->. pose proof (on_list_back m (eq bd) hd W m1 _ U O) as O0. pose proof (N b o O0) as Nb.
  destruct (M _ O0 b o eq_refl) as [Ro (ly & uy & fl & nx & ny & nz & oo & y1 & z1 & y2 & z2 & y3 & z3 & x1 & x2 & x3 & T)].
  assert (K : forall ch d v, Mem.load ch m b d = Some v -> Mem.load ch m1 b d = Some v).
  { intros ch d v L. eapply Mem.load_unchanged_on; [ exact U | | exact L ]. intros i _. split; [ exact (load_valid _ _ _ _ _ L) | intros Eq; exact (Nb (eq_sym Eq)) ]. }
  constructor; [ exact Ro | ]. exists ly, uy, fl, nx, ny, nz, oo, y1, z1, y2, z2, y3, z3, x1, x2, x3.
  repeat match goal with H : _ /\ _ |- _ => destruct H as (? & H) end. repeat (split; [ apply K; assumption | ]). assumption.
Qed.

Theorem walls_miss : forall t m' vr, eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr bd od] t m' vr ->
  vr = Vint (Int.repr 0) /\ exists m1 v, Mem.store Mint16signed m bd (u od + 22) (Vint (Int.repr 0)) = Some m1 /\ Mem.store Mint16signed m1 bnc 4 v = Some m'.
Proof.
  intros t m' vr H. fstart SC.f_find_wall_collisions. pose proof (Ptrofs.unsigned_range od) as Po.
  pose proof (cell_rng _ Rx) as Bx. pose proof (cell_rng _ Rz) as Bz.
  Ltac cd d := let le := fresh "le" in let A := fresh "A" in intros le A; apply (lv_cd _ _ _ _ d); [ apply A; cbn [fnd]; clo; reflexivity | vm_compute; reflexivity ].
  stp. stp. stp. stp. eapply (wp_setl ge empty_env _ _ Mfloat32 bd); [ cd 0 | exact I | reflexivity | ]. intros v E; ofs E. rewrite Z.add_0_r, Lx in E. injection E as <-. evs.
  stp. intros v E. apply Cx in E. subst v. evs.
  stp. stp. eapply (wp_setl ge empty_env _ _ Mfloat32 bd); [ cd 8 | exact I | reflexivity | ]. intros v E; ofs E. rewrite Lz in E. injection E as <-. evs.
  stp. intros v E. apply Cz in E. subst v. evs.
  stp. eapply (wp_asgl ge empty_env Hcenv _ _ Mint16signed bd); [ cd 22 | reflexivity | ]. evs. rewrite sext_small by lia. intros m1 S; ofs S.
  assert (U : Mem.unchanged_on (keep m (eq bd)) m m1).
  { eapply Mem.store_unchanged_on; [ exact S | ]. intros i _ (_ & N). exact (N eq_refl). }
  assert (Kd : forall z' v, z' + 4 <= u od + 22 -> Mem.load Mfloat32 m bd z' = Some v -> Mem.load Mfloat32 m1 bd z' = Some v)
    by (intros z' v Hz L; rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | right; left; cbn [size_chunk]; lia ]).
  assert (LM : forall hd v mm, lmiss m1 hd x (Float32.add y0 oy) z r ->
     calls ge SC._find_wall_collisions_from_list [hd; Vptr bd od] m1 v mm -> v = Vint (Int.repr 0) /\ mm = m1).
  { intros hd v mm M (b & fd & t0 & F1 & F2 & EV). rewrite (Fl _ _ F1 F2) in EV.
    eapply (list_miss ge HC Hcenv bd od Hod m1 x y0 z oy r); try eassumption; apply Kd; try assumption; lia. }
  assert (LS : forall id bp hd, In id part_ids -> Genv.find_symbol ge id = Some bp -> Mem.load Mint32 m1 bp (384 * cell vz + 24 * cell vx + 16) = Some hd ->
    lmiss m1 hd x (Float32.add y0 oy) z r).
  { intros id bp hd I0 Sy L. assert (Nb : bp <> bd).
    { intros ->. destruct (Mem.load Mint32 m bd (384 * cell vz + 24 * cell vx + 16)) as [h|] eqn:L0; [ exact (proj1 (Hls id bd h I0 Sy L0) eq_refl) | ].
      apply Mem.load_valid_access in L. eapply Mem.store_valid_access_2 in L; [ | exact S ]. apply Mem.valid_access_load in L as (h & L). congruence. }
    rewrite (Mem.load_store_other _ _ _ _ _ _ S) in L by (left; exact Nb). destruct (Hls id bp hd I0 Sy L) as (_ & W & N & M). exact (lmiss_keep m1 hd U W N M). }
  assert (B1 : forall v, -8192 < v < 8192 -> Int.lt (Int.repr (-8192)) (Int.repr v) = true /\ Int.lt (Int.repr v) (Int.repr 8192) = true).
  { intros v Rv. unfold Int.lt. rewrite !Int.signed_repr by num. split; (destruct (zlt _ _); [ reflexivity | lia ]). }
  destruct (B1 vx Rx) as (X1 & X2). destruct (B1 vz Rz) as (Z1 & Z2). clear B1.
  Ltac neg82 := let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.repr (-8192))) = Some v) in E; injection E as <-; evs.
  Ltac bl0 := let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint Int.zero) = Some v) in E; injection E as <-; evs.
  Ltac bnd H1 H2 := repeat first [ stp | neg82 | rewrite H1; cbn [negb]; evs ]; rewrite H2; cbn [negb]; unfold b2i; evs; bl0; stp; stp.
  bnd X1 X2. stp. bnd Z1 Z2.
  stp. apply (wp_cell ge empty_env _ SC._x vx); [ exact Hcenv | cbn [fnd]; clo; reflexivity | exact Rx | ]. evs.
  stp. apply (wp_cell ge empty_env _ SC._z vz); [ exact Hcenv | cbn [fnd]; clo; reflexivity | exact Rz | ]. evs.
  stp. stp. intros bp Sp. evs. intros hd Lh. ofs Lh.
  match type of Lh with Mem.load _ _ _ ?a = _ => replace a with (384 * cell vz + 24 * cell vx + 16) in Lh by lia end.
  stp. stp. stp. repeat (apply cst_p; evs). intros v mm C. apply (LM _ _ _ (LS _ _ _ (or_intror (or_introl eq_refl)) Sp Lh)) in C as (-> & ->). evs. stp.
  clear Lh Sp.
  stp. stp. intros bp' Sp. evs. intros hd' Lh. ofs Lh.
  match type of Lh with Mem.load _ _ _ ?a = _ => replace a with (384 * cell vz + 24 * cell vx + 16) in Lh by lia end.
  stp. stp. stp. repeat (apply cst_p; evs). intros v mm C. apply (LM _ _ _ (LS _ _ _ (or_introl eq_refl) Sp Lh)) in C as (-> & ->). evs. stp.
  stp. stp. eapply (wp_setl ge empty_env _ _ Mint16signed bnc); [ intros le A; apply lv_nc | exact I | reflexivity | ]. intros w Lw. evs.
  eapply (wp_asgl ge empty_env Hcenv _ _ Mint16signed bnc); [ intros le A; apply lv_nc | reflexivity | ]. evs.
  apply bop_any. intros w1. apply cst_any. intros w2 m2 S2. change (u (padd (Ptrofs.repr 0) 4)) with 4 in S2.
  stp. unfold Post. evs. split; [ reflexivity | ]. exists m1, w2. split; assumption.
Qed.
End FWC.
