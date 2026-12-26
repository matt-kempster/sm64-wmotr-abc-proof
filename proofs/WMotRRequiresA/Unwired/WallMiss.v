(* ======================================================================= *)
(* WallMiss.v -- a wall search that hits nothing moves nothing.             *)
(*   wmiss       the tests of find_wall_collisions_from_list on one surface *)
(*               (height, plane distance, the edges of a wall whose flag    *)
(*               says "x projection" and whose normal has x > 0) reject it  *)
(*   list_miss   every surface of the list rejects the point: the result is *)
(*               0 and no memory changes                                    *)
(* For the buddy's object_step; Mario's wall tests need the same lemma.      *)
(* Not used by a capstone yet.                                              *)
(*                                                                          *)
(* OPEN: PLAN FOR BuddyCalls.step_ok (geometry read by a script, not proved)*)
(*  floors  at (3684, 4660) only two static ones pass, -2738 and the death  *)
(*          plane -8191, BOTH level: whichever is reported, the speed stays *)
(*          sqrtf(0) * friction = 0.  So the floor need not be identified.  *)
(*  y       settled's y = -2738, vy = 0 becomes a range: vy <= 37.5,        *)
(*          -8200 <= y and y + 15 * max(vy, 0) <= -2000 (a bounce is at     *)
(*          most 37.5 and loses 2.5 a step).  BuddyFloat.dist_ok must then  *)
(*          take a y range in place of f_flr.                               *)
(*  walls   10 static in his cell (x 11, z 12).  8 have a plane more than   *)
(*          100 away at any y.  The two at x = 3607 are 77 away: the edge   *)
(*          clause of wmiss rejects them at any y (edge 2 below -3250,      *)
(*          edge 3 above).                                                  *)
(*  ent needs four new clauses, each to be checked at the start:            *)
(*    level floors: a static floor hit at his (x, z) has nx = nz = 0;       *)
(*    lmiss on the static AND dynamic wall lists of his cell (`ds` bounds   *)
(*      vertices, the wall test reads the normal: MarioHold's GAP 2);       *)
(*    gEnvironmentRegions = NULL; gGfxPoolEnd points into a block of its    *)
(*      own (obj_orient_graph writes there).                                *)
(*  BuddyReal.BQ gains sObjFloor, gGfxPoolEnd, that block and               *)
(*  FloorList.ff_statics.  Left to walk: find_wall_collisions,              *)
(*  obj_find_wall, obj_orient_graph with mtxf_align_terrain_normal,         *)
(*  calc_new_obj_vel_and_pos_y, object_step.                                *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList WallList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfRead Unwired.BuddyCalls.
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
Definition nw (z : int) : float32 := f32i (Int.neg z).
Definition gt0 (f : float32) : bool := Float32.cmp Cgt f (Float32.of_bits (Int.repr 0)).

Record wmiss (m : mem) (b : block) (o : ptrofs) (x y z r : float32) : Prop := WM {
  wm_o : u o + 48 <= Ptrofs.max_unsigned;
  wm_t : exists ly uy fl nx ny nz oo y1 z1 y2 z2 y3 z3,
    Mem.load Mint16signed m b (u o + 6) = Some (Vint ly) /\ Mem.load Mint16signed m b (u o + 8) = Some (Vint uy)
    /\ Mem.load Mint8signed m b (u o + 4) = Some (Vint fl)
    /\ Mem.load Mfloat32 m b (u o + 28) = Some (Vsingle nx) /\ Mem.load Mfloat32 m b (u o + 32) = Some (Vsingle ny)
    /\ Mem.load Mfloat32 m b (u o + 36) = Some (Vsingle nz) /\ Mem.load Mfloat32 m b (u o + 40) = Some (Vsingle oo)
    /\ Mem.load Mint16signed m b (u o + 12) = Some (Vint y1) /\ Mem.load Mint16signed m b (u o + 14) = Some (Vint z1)
    /\ Mem.load Mint16signed m b (u o + 18) = Some (Vint y2) /\ Mem.load Mint16signed m b (u o + 20) = Some (Vint z2)
    /\ Mem.load Mint16signed m b (u o + 24) = Some (Vint y3) /\ Mem.load Mint16signed m b (u o + 26) = Some (Vint z3)
    /\ (Float32.cmp Clt y (f32i ly) || Float32.cmp Cgt y (f32i uy)
        || Float32.cmp Clt (plane x y z nx ny nz oo) (Float32.neg r) || Float32.cmp Cgt (plane x y z nx ny nz oo) r
        || negb (Int.eq (Int.and fl (Int.repr 8)) Int.zero) && gt0 nx
           && (gt0 (edge y z (f32i y1) (nw z1) (f32i y2) (nw z2)) || gt0 (edge y z (f32i y2) (nw z2) (f32i y3) (nw z3))
               || gt0 (edge y z (f32i y3) (nw z3) (f32i y1) (nw z1))))%bool = true }.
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
  destruct (Hs b o eq_refl) as (Ro & ly & uy & fl & nx & ny & nz & oo & y1 & z1 & y2 & z2 & y3 & z3 & Lly & Luy & Lfl & Lnx & Lny & Lnz & Loo & Ly1 & Lz1 & Ly2 & Lz2 & Ly3 & Lz3 & T).
  pose proof (Ptrofs.unsigned_range o) as Po.
  Ltac fin Done := try apply wp_cont; eapply Done; [ auto | eassumption | unfold env1; known ].
  wk; try (fin Done).
  unfold plane in T. repeat match goal with K : Float32.cmp _ _ _ = false |- _ => rewrite K in T end. cbn [orb] in T.
  apply andb_prop in T as (T & T3). apply andb_prop in T as (T1 & T2). apply negb_true_iff in T1.
  intros v E. change (Some (Vint (Int.repr 8)) = Some v) in E. injection E as <-. evs.
  try (intros v E; change (Some (Vint (Int.and fl (Int.repr 8))) = Some v) in E; injection E as <-; evs).
  rewrite T1. unfold gt0 in T2.
  Ltac go := repeat first [ stp | ld1 | fcv ].
  go. apply cond_b; intro C0; [ | rewrite C0 in T2; discriminate T2 ].
  Ltac ed := eapply wp_edge; [ cbn [fnd]; clo; reflexivity .. | | ].
  apply orb_prop in T3. fold (nw z1) (nw z2) (nw z3). idtac "E1".
  time (apply wp_seq; evs). time ed; intro C1; [ go; fin Done | ]. stp. idtac "E2".
  apply wp_seq; evs. ed; intro C2; [ go; fin Done | ]. stp. idtac "E3".
  time ed; intro C3; [ go; fin Done | ].
  exfalso. unfold f32i in *. destruct T3 as [T3 | T3]; [ apply orb_prop in T3 as [T3 | T3] | ]; congruence.
Time Qed.
End WALK.
