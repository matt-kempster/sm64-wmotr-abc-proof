(* ====================================================================== *)
(* MvClass (GOAL 2): each outcome of a walk of a moving-group handler     *)
(* (mario_actions_moving.c) is a MoveChain of Phi's cells.                *)
(*                                                                        *)
(* The handlers move pos[1] only in perform_ground_step: up to four       *)
(* quarter steps, each putting pos[1] on the floor find_floor returns     *)
(* for the current pos[1] (at most 80 above it), then gfx.pos := pos.     *)
(* So an outcome's pos[1] is linked to the entry's by a chain of          *)
(* find_floor facts, each its own S_attach to a WMotR floor from the      *)
(* entry's grounded action (`climb`).  align_with_floor may then snap     *)
(* pos[1] to floorHeight (`snap`: the entry's, a floor refresh).  Last,   *)
(* the outcome's action, state, timer, vel[1] and floorHeight: one more   *)
(* S_attach at pos[1] itself, whose launch cap the action must meet.      *)
(*                                                                        *)
(* mv_sound: mv_ok g -> read_cells + MoveChain + FfClass.fro_ff.          *)
(* mv_soundF: also a fresh floorHeight whatever the new action, when the  *)
(* entry's was fresh (StCut: a handler walked piece by piece).            *)
(* ====================================================================== *)

From Coq Require Import ZArith Reals List Lia Lra Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Ctypes Cop Clight.
From SM64.Proofs Require Import Interp.SymExec2 HeightInvariant HeightMoveCatalog WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import HeightBudgetArith HeightFloatSteps FloorList FloorHeight FloorBound AirMatch
  FfClass WMotRWorld PoleFloat PoleClass PoleSound LedgeClass.
From SM64.Proofs.WMotRRequiresA Require FloorLow.
Import ListNotations.

Local Open Scope R_scope.

Section CLS.
Variables (nbase : positive) (R0 : list (positive * Z)) (kv : list (positive * Z * memory_chunk * sval)).
Variables (rM rO kH : positive).
Local Notation ic := (init_cell kv).
Local Notation sY := (LedgeClass.sY kv rM).

(* s is reached from b by at most n find_floor hits, each searched from the last *)
Fixpoint climb (n : nat) (pc : list fact) (b s : sval) : bool :=
  sveqb s b
  || match n with
     | O => false
     | S n' => existsb (fun f => match f with
         | Fuser k [a; c] => Pos.eqb k kH && sveqb a s && climb n' pc b c
         | _ => false end) pc
     end.

Definition hit_any (pc : list fact) (s : sval) : bool :=
  existsb (fun f => match f with
    | Fuser k [a; _] => Pos.eqb k kH && sveqb a s | _ => false end) pc.

(* pos[1] and gfx.pos[1]: climbed with gfx kept; climbed with gfx taken on
   the way; or snapped to the entry's floorHeight, gfx kept, taken before
   the snap, or taken after it (stop_and_set_height_to_floor) *)
Definition shape_ok (pc : list fact) (sy sg : sval) : bool :=
  (climb 4 pc sY sy && sveqb sg (ic rO oG Mfloat32))
  || (climb 4 pc sY sg && climb 4 pc sg sy)
  || (sveqb sy (ic rM oF Mfloat32) && (sveqb sg (ic rO oG Mfloat32) || sveqb sg sY || sveqb sg sy)).

Definition SKN : Z := 25168042.   (* ACT_SLIDE_KICK *)
Definition GPN : Z := 8390825.    (* ACT_GROUND_POUND *)
Definition LGN : Z := 134218571.  (* ACT_LEDGE_GRAB *)
Definition zero_i (s : sval) : bool :=
  match s with Sconst (Vint i) => Int.eq i Int.zero | _ => false end.

(* the launch: a new slide kick starts at state = timer = 0 with vel[1] <= 30 *)
Definition launch_ok (a : Z) (ss st sv : sval) : bool :=
  negb (Z.eqb a GPN) && negb (Z.eqb a LGN)
  && (if Z.eqb a SKN then zero_i ss && zero_i st && cfin sv (-75) 30
      else sveqb sv (ic rM oV Mfloat32) || cfin sv (-75) 43).

(* floorHeight: the entry's, or a find_floor hit; at the end of the outcome
   a floor refresh of pos[1] *)
Definition floor_ok (pc : list fact) (sy sf : sval) : bool :=
  (sveqb sf (ic rM oF Mfloat32) && (sveqb sy sY || sveqb sy sf))
  || (hit_any pc sf && sveqb sy sf)
  || hasf pc (Fuser kH [sf; sy]).

(* an integer: FfClass.int_sv's shapes, or a name the start facts or a
   loop's invariant (SymJoin.jforget) say is one *)
Definition int_sub (d s : sval) : bool :=      (* m->actionTimer - 1 *)
  match s with
  | Scast (Sbinop Cop.Osub a t1 b t2) t3 t4 =>
      int_cast t3 t4 && is_tint t1 && is_tint t2 && int_sv d a && int_sv d b
  | _ => false
  end.
Definition int_pc (pc : list fact) (d s : sval) : bool :=
  int_sv d s || int_sub d s || existsb (fun f => match f with Fbits b _ => sveqb b s | _ => false end) pc.

Definition mv_ok (g : gst) : bool :=
  let LD := sload nbase R0 kv g in
  match LD rM oMO Mint32, LD rM oA Mint32, LD rM oS Mint16unsigned, LD rM oT Mint16unsigned,
        LD rM oY Mfloat32, LD rM oV Mfloat32, LD rM oF Mfloat32, LD rO oG Mfloat32 with
  | Some (Sptr r0 z0), Some (Sconst (Vint a)), Some ss, Some st, Some sy, Some sv, Some sf, Some sg =>
      Pos.eqb r0 rO && Ptrofs.eq z0 Ptrofs.zero
      && int_pc (g_pc g) (ic rM oS Mint16unsigned) ss && int_pc (g_pc g) (ic rM oT Mint16unsigned) st
      && launch_ok (Int.unsigned a) ss st sv
      && floor_ok (g_pc g) sy sf
      && shape_ok (g_pc g) sy sg
  | _, _, _, _, _, _, _, _ => false
  end.
End CLS.

(* ---- moves from a grounded state ---- *)
Local Notation MC := (MoveChain wmotr_floor wmotr_pole wmotr_cannon).
Local Notation AO := (AttachOK wmotr_floor wmotr_pole wmotr_cannon).

Definition setY (c : cells) (y : float32) : cells :=
  mkCells (c_action c) (c_state c) (c_timer c) y (c_vely c) (c_floorh c) (c_gfxy c).
Definition setYG (c : cells) (y : float32) : cells :=
  mkCells (c_action c) (c_state c) (c_timer c) y (c_vely c) (c_floorh c) y.

Lemma floor_flb : forall x, wmotr_floor x -> FLB x.
Proof. intros x W. right. exact (FloorLow.wmotr_floor_dp _ W). Qed.

(* the second half of FfWorld.fresh_fl *)
Definition slack (y fh : R) : Prop := fh = -11000 \/ fh <= y + 140.

Lemma sub_int_int : forall (ge : genv) i j sz1 sg1 a1 sz2 sg2 a2 m,
  exists k, sem_binary_operation ge Cop.Osub (Vint i) (Tint sz1 sg1 a1) (Vint j) (Tint sz2 sg2 a2) m
            = Some (Vint k).
Proof. intros. destruct sz1, sg1, sz2, sg2; cbn; eexists; reflexivity. Qed.
Lemma int_sub_den : forall ge m0 E d i s, SymExec2.den ge m0 E d = Some (Vint i) -> int_sub d s = true ->
  exists j, SymExec2.den ge m0 E s = Some (Vint j).
Proof.
  intros ge m0 E d i s D H. destruct s as [ | | | | | | | | q t3 t4 | ]; try discriminate H.
  all: try (destruct q as [ | | | | | | | op a t1 b t2 | | ]; try discriminate H).
  all: try (destruct op; try discriminate H).
  all: cbn [int_sub] in H; repeat rewrite andb_true_iff in H; destruct H as ((((C & T1) & T2) & H1) & H2).
  all: destruct (int_sv_den ge m0 E _ _ D _ H1) as (j1 & D1); destruct (int_sv_den ge m0 E _ _ D _ H2) as (j2 & D2).
  all: destruct t1; try discriminate T1; destruct t2; try discriminate T2.
  all: cbn [SymExec2.den]; rewrite D1, D2.
  all: match goal with |- context [sem_binary_operation ?g Cop.Osub (Vint ?x) (Tint ?z1 ?s1 ?a1) (Vint ?y) (Tint ?z2 ?s2 ?a2) ?m] =>
    destruct (sub_int_int ge x y z1 s1 a1 z2 s2 a2 m) as (k & Ek);
    replace (sem_binary_operation g Cop.Osub (Vint x) (Tint z1 s1 a1) (Vint y) (Tint z2 s2 a2) m)
      with (Some (Vint k)) by (symmetry; exact Ek) end.
  all: unfold sem_cast, int_cast in *; destruct (classify_cast t3 t4); try discriminate C.
  all: try (destruct Archi.ptr64; [discriminate C |]); eexists; reflexivity.
Qed.

Definition grounded (c : cells) : Prop :=
  mode_of c = M_Ground /\ c_action c <> ACT_LEDGE_GRAB /\ budget_ok c.

Lemma mc_budget : forall c c', budget_ok c -> MC c c' -> budget_ok c'.
Proof.
  exact (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
           wmotr_cannon wmotr_cannons_proved).
Qed.

(* pos[1] moves to an attach height, the rest kept *)
Lemma step_y : forall c y, grounded c -> F32 y = true -> -11000 <= R2 y -> AO c (R2 y) ->
  MC c (setY c y) /\ grounded (setY c y).
Proof.
  intros c y (G & NL & B) Fy Ly A.
  assert (M : MC c (setY c y)).
  { apply rt_step. pose proof B as ((FY & FV & FG & LY & LG & FF & RV) & _). split.
    - unfold InRange. cbn [setY c_posy c_vely c_gfxy c_floorh]. auto 10.
    - apply S_attach with (h := R2 y).
      + exact A.
      + apply Rle_refl.
      + right. split; [reflexivity | exact G].
      + change (mode_of (setY c y)) with (mode_of c). rewrite G. exact I.
      + intros E. exfalso. exact (NL E). }
  split; [exact M |]. split; [exact G |]. split; [exact NL | exact (mc_budget _ _ B M)].
Qed.

Lemma step_g : forall c, grounded c -> MC c (setYG c (c_posy c)) /\ grounded (setYG c (c_posy c)).
Proof.
  intros c (G & NL & B).
  assert (M : MC c (setYG c (c_posy c))).
  { apply rt_step. pose proof B as ((FY & FV & FG & LY & LG & FF & RV) & _). split.
    - unfold InRange. cbn [setYG c_posy c_vely c_gfxy c_floorh]. auto 10.
    - apply S_attach with (h := R2 (c_posy c)).
      + left. split; [exact G | apply Rle_refl].
      + apply Rle_refl.
      + left. reflexivity.
      + change (mode_of (setYG c (c_posy c))) with (mode_of c). rewrite G. exact I.
      + intros E. exfalso. exact (NL E). }
  split; [exact M |]. split; [exact G |]. split; [exact NL | exact (mc_budget _ _ B M)].
Qed.

Lemma launch_cap_ok : forall a st tm v, Int.unsigned a <> SKN -> Int.unsigned a <> GPN -> v <= 43 ->
  launch_cap (mode_of_action a st) tm v.
Proof.
  intros a st tm v NS NG Hv. unfold mode_of_action.
  destruct (Int.eq a ACT_FREEFALL); [exact Hv |].
  destruct (Int.eq a ACT_BUTT_SLIDE_AIR); [exact Hv |].
  destruct (Int.eq a ACT_SLIDE_KICK) eqn:E1.
  { exfalso. apply Int.same_if_eq in E1. subst a. apply NS. vm_compute. reflexivity. }
  destruct (Int.eq a ACT_GROUND_POUND) eqn:E2.
  { exfalso. apply Int.same_if_eq in E2. subst a. apply NG. vm_compute. reflexivity. }
  destruct (roll_prep a st); [cbn; lra |].
  destruct (is_air a); [cbn; lra |]. destruct (is_pend a); exact I.
Qed.

Section LC2.
Variables (ge : genv) (nbase : positive) (R0 : list (positive * Z)) (gtab : list (ident * positive))
  (kv : list (positive * Z * memory_chunk * sval)) (m0 : mem)
  (uf : positive -> list (option val) -> Prop) (gp : meminj).
Hypothesis gp_old : forall b x, gp b = Some x -> Plt b (Mem.nextblock m0).
Variables (rM rO kH : positive).
Hypothesis HUH : forall vs, uf kH vs ->
  exists h yv, vs = [Some (Vsingle h); Some yv] /\ HPi (Hit_at ge m0) (ycast yv) h /\ Hit_at ge m0 h.
Hypothesis FD : floor_data ge m0.
Variables (E : senv) (m : mem) (g : gst).
Hypothesis MM : MMg ge nbase R0 gtab kv m0 uf gp E m g.
Hypothesis HbM : e_base E rM = Ptrofs.zero.
Local Notation bm := (e_blk E rM).
Local Notation den := (SymExec2.den ge m0 E).
Local Notation LD := (sload nbase R0 kv g).
Local Notation ic := (init_cell kv).

Let vld := lld ge nbase R0 gtab kv m0 uf gp gp_old E m g MM.
Let vic := lic ge nbase R0 gtab kv m0 uf gp E m g MM.
Let vAM := lAM rM E HbM.
Let vpc := lpc ge nbase R0 gtab kv m0 uf gp E m g MM.

Variable c0 : cells.
Hypothesis RC0 : read_cells bm m0 c0.
Hypothesis G0 : grounded c0.
Hypothesis FRO0 : FloorRefreshOK wmotr_floor (R2 (c_posy c0)) (R2 (c_floorh c0)).
Hypothesis HO0 : Mem.load Mint32 m0 bm oMO = Some (Vptr (e_blk E rO) (e_base E rO)).

(* a find_floor hit s searched from a value y in range *)
Lemma hit_sound : forall s b, In (Fuser kH [s; b]) (g_pc g) ->
  exists h, den s = Some (Vsingle h) /\ F32 h = true /\ wmotr_floor (R2 h)
    /\ (forall y, den b = Some (Vsingle y) -> F32 y = true -> -11000 <= R2 y <= 16000 ->
          R2 h <= R2 y + 80).
Proof.
  intros s b I. pose proof (vpc _ I) as U. cbn [fact_holds map] in U.
  destruct (HUH _ U) as (h & yv & E1 & P & Hh). injection E1 as D1 D2.
  destruct (FD h Hh) as (Fh & _ & Wh).
  exists h. split; [exact D1 |]. split; [exact Fh |]. split; [exact Wh |].
  intros y Dy Fy Ry. rewrite D2 in Dy. injection Dy as ->.
  destruct (ff_height_bound _ y h (hitb_of ge m0 FD) Fy ltac:(lra) P) as [-> | (_ & Le)].
  - rewrite B2R_c11000. lra.
  - rewrite Rmax_left in Le by lra. exact Le.
Qed.

Lemma y_range : forall c, budget_ok c -> F32 (c_posy c) = true /\ -11000 <= R2 (c_posy c) <= 16000.
Proof.
  intros c B. pose proof (budget_ok_y c B) as Hy. unfold PHI_YMAX, PHI_K, PHI_A in Hy.
  destruct B as ((FY & _ & _ & LY & _) & _). split; [exact FY | lra].
Qed.

Lemma climb_sound : forall n b s c, climb kH n (g_pc g) b s = true -> grounded c ->
  den b = Some (Vsingle (c_posy c)) ->
  exists y, den s = Some (Vsingle y) /\ MC c (setY c y) /\ grounded (setY c y).
Proof.
  induction n as [| n IH]; intros b s c H G D.
  - cbn [climb] in H. rewrite orb_false_r in H. apply sveqb_eq in H. subst s.
    exists (c_posy c). split; [exact D |]. destruct c. split; [apply rt_refl | exact G].
  - cbn [climb] in H. apply orb_true_iff in H as [H | H].
    { apply sveqb_eq in H. subst s.
      exists (c_posy c). split; [exact D |]. destruct c. split; [apply rt_refl | exact G]. }
    apply existsb_exists in H as (f & I & Hm). crush Hm.
    apply andb_true_iff in Hm as [Hm Hc]. apply andb_true_iff in Hm as [Hk Ha].
    apply Pos.eqb_eq in Hk. apply sveqb_eq in Ha. subst.
    destruct (IH _ _ c Hc G D) as (y & Dy & M1 & G1).
    destruct (hit_sound _ _ I) as (h & Dh & Fh & Wh & Lh).
    destruct (y_range _ (proj2 (proj2 G1))) as (Fy & Ry). cbn [setY c_posy] in Fy, Ry.
    destruct (step_y (setY c y) h G1 Fh (wmotr_floor_low _ Wh)) as (M2 & G2).
    { right; left. split; [exact Wh |]. cbn [setY c_posy].
      pose proof (Lh y Dy Fy Ry). unfold STEP_UP. lra. }
    exists h. split; [exact Dh |]. split; [exact (rt_trans _ _ _ _ _ M1 M2) | exact G2].
Qed.

Lemma dY0 : den (LedgeClass.sY kv rM) = Some (Vsingle (c_posy c0)).
Proof. destruct RC0 as (_ & _ & _ & Y0 & _). unfold LedgeClass.sY. rewrite vic, vAM. exact Y0. Qed.

(* pos[1] and gfx.pos[1] reached, everything else the entry's *)
Lemma shape_sound : forall sy sg, shape_ok kv rM rO kH (g_pc g) sy sg = true ->
  exists c1, den sy = Some (Vsingle (c_posy c1)) /\ den sg = Some (Vsingle (c_gfxy c1))
    /\ MC c0 c1 /\ grounded c1 /\ c_vely c1 = c_vely c0.
Proof.
  intros sy sg H. pose proof dY0 as DY.
  assert (DG : den (ic rO oG Mfloat32) = Some (Vsingle (c_gfxy c0))).
  { rewrite vic. unfold addr. exact (gfx0 m0 rM rO E c0 RC0 HO0). }
  assert (DF : den (ic rM oF Mfloat32) = Some (Vsingle (c_floorh c0))).
  { rewrite vic, vAM. destruct RC0 as (_ & _ & _ & _ & _ & F0 & _). exact F0. }
  unfold shape_ok in H. apply orb_true_iff in H as [H | H]; [apply orb_true_iff in H as [H | H] |];
    apply andb_true_iff in H as [H1 H2].
  - apply sveqb_eq in H2. subst sg.
    destruct (climb_sound _ _ _ c0 H1 G0 DY) as (y & Dy & M1 & G1).
    exists (setY c0 y). auto 10.
  - destruct (climb_sound _ _ _ c0 H1 G0 DY) as (y & Dy & M1 & G1).
    destruct (step_g _ G1) as (M2 & G2). cbn [setY c_posy] in M2, G2.
    destruct (climb_sound _ _ _ _ H2 G2 Dy) as (y2 & Dy2 & M3 & G3).
    exists (setY (setYG (setY c0 y) y) y2). split; [exact Dy2 |]. split; [exact Dy |].
    split; [exact (rt_trans _ _ _ _ _ M1 (rt_trans _ _ _ _ _ M2 M3)) |]. split; [exact G3 | reflexivity].
  - apply sveqb_eq in H1. subst sy.
    pose proof (proj2 (proj2 G0)) as ((_ & _ & _ & _ & _ & (FF0 & LF0) & _) & _).
    apply orb_true_iff in H2 as [H2 | H2]; [apply orb_true_iff in H2 as [H2 | H2] |]; apply sveqb_eq in H2; subst sg.
    + destruct (step_y c0 (c_floorh c0) G0 FF0 (FLB_low _ LF0) (fro_attach c0 FRO0)) as (M1 & G1).
      exists (setY c0 (c_floorh c0)). auto 10.
    + destruct (step_g _ G0) as (M1 & G1).
      destruct (step_y (setYG c0 (c_posy c0)) (c_floorh c0) G1 FF0 (FLB_low _ LF0)
                  (fro_attach (setYG c0 (c_posy c0)) FRO0)) as (M2 & G2).
      exists (setY (setYG c0 (c_posy c0)) (c_floorh c0)). split; [exact DF |]. split; [exact DY |].
      split; [exact (rt_trans _ _ _ _ _ M1 M2) |]. split; [exact G2 | reflexivity].
    + destruct (step_y c0 (c_floorh c0) G0 FF0 (FLB_low _ LF0) (fro_attach c0 FRO0)) as (M1 & G1).
      destruct (step_g _ G1) as (M2 & G2). cbn [setY c_posy] in M2, G2.
      exists (setYG (setY c0 (c_floorh c0)) (c_floorh c0)). split; [exact DF |]. split; [exact DF |].
      split; [exact (rt_trans _ _ _ _ _ M1 M2) |]. split; [exact G2 | reflexivity].
Qed.

Lemma floor_sound : forall sy sf y, floor_ok kv rM kH (g_pc g) sy sf = true ->
  den sy = Some (Vsingle y) -> F32 y = true -> -11000 <= R2 y <= 16000 ->
  exists fh, den sf = Some (Vsingle fh) /\ F32 fh = true /\ FLB (R2 fh)
    /\ FloorRefreshOK wmotr_floor (R2 y) (R2 fh)
    /\ (slack (R2 (c_posy c0)) (R2 (c_floorh c0)) -> slack (R2 y) (R2 fh)).
Proof.
  intros sy sf y H Dy Fy Ry. unfold floor_ok in H.
  assert (DF : den (ic rM oF Mfloat32) = Some (Vsingle (c_floorh c0))).
  { rewrite vic, vAM. destruct RC0 as (_ & _ & _ & _ & _ & F0 & _). exact F0. }
  pose proof (proj2 (proj2 G0)) as ((_ & _ & _ & _ & _ & (FF0 & LF0) & _) & _).
  apply orb_true_iff in H as [H | H]; [apply orb_true_iff in H as [H | H] |].
  - apply andb_true_iff in H as [H1 H2]. apply sveqb_eq in H1. subst sf.
    exists (c_floorh c0). split; [exact DF |]. split; [exact FF0 |]. split; [exact LF0 |].
    apply orb_true_iff in H2 as [H2 | H2]; apply sveqb_eq in H2; subst sy.
    + rewrite dY0 in Dy. injection Dy as <-. split; [exact FRO0 | exact (fun X => X)].
    + rewrite DF in Dy. injection Dy as <-. split; [| intros _; right; lra].
      destruct FRO0 as [X | (W & _)]; [left; exact X |].
      right. split; [exact W | unfold STEP_UP; lra].
  - apply andb_true_iff in H as [H1 H2]. apply sveqb_eq in H2. subst sy.
    unfold hit_any in H1. apply existsb_exists in H1 as (f & I & Hm). crush Hm.
    apply andb_true_iff in Hm as [Hk Ha]. apply Pos.eqb_eq in Hk. apply sveqb_eq in Ha. subst.
    destruct (hit_sound _ _ I) as (h & Dh & Fh & Wh & _). rewrite Dh in Dy. injection Dy as <-.
    exists h. split; [exact Dh |]. split; [exact Fh |]. split; [exact (floor_flb _ Wh) |].
    split; [right; split; [exact Wh | unfold STEP_UP; lra] | intros _; right; lra].
  - destruct (hit_sound _ _ (hasf_in _ _ H)) as (h & Dh & Fh & Wh & Lh).
    exists h. split; [exact Dh |]. split; [exact Fh |]. split; [exact (floor_flb _ Wh) |].
    pose proof (Lh y Dy Fy Ry) as L1.
    split; [right; split; [exact Wh | unfold STEP_UP; lra] | intros _; right; lra].
Qed.

Lemma zero_i_den : forall s j, zero_i s = true -> den s = Some (Vint j) -> Int.unsigned j = 0%Z.
Proof.
  intros s j H D. unfold zero_i in H. crush H. apply Int.same_if_eq in H. subst.
  cbn [SymExec2.den] in D. injection D as <-. reflexivity.
Qed.

Lemma int_pc_den : forall d i s, den d = Some (Vint i) -> int_pc (g_pc g) d s = true ->
  exists j, den s = Some (Vint j).
Proof.
  intros d i s D H. unfold int_pc in H. apply orb_true_iff in H as [H | H]; [apply orb_true_iff in H as [H | H] |].
  - exact (int_sv_den ge m0 E _ _ D s H).
  - exact (int_sub_den ge m0 E _ _ s D H).
  - apply existsb_exists in H as (f & I & H). destruct f as [ | | b k | ]; try discriminate H.
    apply sveqb_eq in H. subst b. destruct (vpc _ I) as (j & Dj & _). exists j. exact Dj.
Qed.

Theorem mv_soundF : mv_ok nbase R0 kv rM rO kH g = true ->
  exists c2, read_cells bm m c2 /\ MC c0 c2 /\ FloorRefreshOK wmotr_floor (R2 (c_posy c2)) (R2 (c_floorh c2))
    /\ (slack (R2 (c_posy c0)) (R2 (c_floorh c0)) -> slack (R2 (c_posy c2)) (R2 (c_floorh c2))).
Proof.
  intros OK. unfold mv_ok in OK. cbv zeta in OK.
  repeat match type of OK with
  | context [match ?x with _ => _ end] => let Ex := fresh "Ex" in destruct x eqn:Ex; try discriminate OK
  end.
  subst.
  repeat rewrite andb_true_iff in OK.
  destruct OK as ((((((R1 & Z0) & IS) & IT) & LO) & FL) & SH).
  apply Pos.eqb_eq in R1. subst. apply Ptrofs.same_if_eq in Z0. subst.
  pose proof RC0 as (A0 & S0 & T0 & Y0 & V0 & F0 & _).
  assert (DS0 : den (ic rM oS Mint16unsigned) = Some (Vint (c_state c0)))
    by (rewrite vic, vAM; exact S0).
  assert (DT0 : den (ic rM oT Mint16unsigned) = Some (Vint (c_timer c0)))
    by (rewrite vic, vAM; exact T0).
  match goal with H : int_pc _ _ ?s = true, H' : LD rM oS _ = Some ?s |- _ =>
    destruct (int_pc_den _ _ s DS0 H) as (js & Ds); pose proof (vld _ _ _ _ H') as LS end.
  match goal with H : int_pc _ _ ?s = true, H' : LD rM oT _ = Some ?s |- _ =>
    destruct (int_pc_den _ _ s DT0 H) as (jt & Dt); pose proof (vld _ _ _ _ H') as LT end.
  rewrite vAM, Ds in LS. rewrite vAM, Dt in LT.
  match goal with H' : LD rM oA _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LA end.
  rewrite vAM in LA. cbn [SymExec2.den] in LA.
  match goal with H' : LD rM oMO _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LM end.
  rewrite vAM in LM. cbn [SymExec2.den] in LM. rewrite Ptrofs.add_zero in LM.
  match goal with H' : LD rM oY _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LY end.
  match goal with H' : LD rM oV _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LV end.
  match goal with H' : LD rM oF _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LF end.
  match goal with H' : LD rO oG _ = Some _ |- _ => pose proof (vld _ _ _ _ H') as LG end.
  rewrite vAM in LY, LV, LF. unfold addr in LG.
  destruct (shape_sound _ _ SH) as (c1 & D1 & D2 & M1 & G1 & V1).
  destruct (y_range _ (proj2 (proj2 G1))) as (Fy & Ry).
  destruct (floor_sound _ _ _ FL D1 Fy Ry) as (fh & Df & Ff & Lf & FR & SK).
  pose proof (proj2 (proj2 G1)) as ((_ & Fv1 & Fg & _ & Lg & _ & Rv1) & _).
  (* vel[1] and the launch cap *)
  match goal with H' : LD rM oV _ = Some ?q |- _ => remember q as sv eqn:Esv in H', LV, LO end.
  assert (HV : exists v, den sv = Some (Vsingle v) /\ F32 v = true /\ -75 <= R2 v <= 43
             /\ launch_cap (mode_of_action i (Int.unsigned js)) (Int.unsigned jt) (R2 v)
             /\ i <> ACT_LEDGE_GRAB).
  { unfold launch_ok in LO. apply andb_true_iff in LO as [LO1 LO2]. apply andb_true_iff in LO1 as [NG NL].
    apply negb_true_iff in NG, NL. apply Z.eqb_neq in NG, NL.
    assert (NL' : i <> ACT_LEDGE_GRAB) by (intros ->; apply NL; vm_compute; reflexivity).
    destruct (Z.eqb_spec (Int.unsigned i) SKN) as [ES | NS].
    - apply andb_true_iff in LO2 as [LO2 C]. apply andb_true_iff in LO2 as [Z1 Z2].
      destruct (cfin_sound _ (-75) 30 ltac:(lia) ltac:(lia) ltac:(lia) C) as (k & Ek & Fk & Rk). rewrite Ek.
      exists k. split; [reflexivity |]. split; [exact Fk |]. split; [lra |]. split; [| exact NL'].
      rewrite (zero_i_den _ _ Z1 Ds), (zero_i_den _ _ Z2 Dt).
      replace (mode_of_action i 0) with M_SlideKick
        by (rewrite <- (Int.repr_unsigned i), ES; vm_compute; reflexivity).
      cbn. split; [lra | reflexivity].
    - apply orb_true_iff in LO2 as [C | C].
      + apply sveqb_eq in C. rewrite C. exists (c_vely c0).
        rewrite <- V1. split; [rewrite vic, vAM, V1; exact V0 |].
        split; [exact Fv1 |]. split; [exact Rv1 |].
        split; [apply launch_cap_ok; [exact NS | exact NG | lra] | exact NL'].
      + destruct (cfin_sound _ (-75) 43 ltac:(lia) ltac:(lia) ltac:(lia) C) as (k & Ek & Fk & Rk). rewrite Ek.
        exists k. split; [reflexivity |]. split; [exact Fk |]. split; [lra |].
        split; [apply launch_cap_ok; [exact NS | exact NG | lra] | exact NL']. }
  destruct HV as (v & Dv & Fv & Rv & LC & NL).
  rewrite Dv in LV. rewrite D1 in LY. rewrite D2 in LG. rewrite Df in LF.
  exists (mkCells i js jt (c_posy c1) v fh (c_gfxy c1)). split; [| split; [| exact (conj FR SK)]].
  - unfold read_cells. cbn [c_action c_state c_timer c_posy c_vely c_floorh c_gfxy].
    refine (conj LA (conj LS (conj LT (conj LY (conj LV (conj LF _)))))).
    exists (e_blk E rO), (e_base E rO). change Mptr with Mint32. split; [exact LM | exact LG].
  - apply (rt_trans _ _ _ _ _ M1). apply rt_step. split.
    + unfold InRange. cbn [c_posy c_vely c_gfxy c_floorh].
      repeat split; try assumption; lra.
    + apply S_attach with (h := R2 (c_posy c1)).
      * left. split; [exact (proj1 G1) | apply Rle_refl].
      * apply Rle_refl.
      * right. split; [reflexivity | exact (proj1 G1)].
      * unfold mode_of, state_of, timer_of. cbn [c_action c_state c_timer c_vely]. exact LC.
      * intros X. exfalso. exact (NL X).
Qed.
Theorem mv_sound : mv_ok nbase R0 kv rM rO kH g = true ->
  exists c2, read_cells bm m c2 /\ MC c0 c2 /\ fro_ff c2.
Proof.
  intros OK. destruct (mv_soundF OK) as (c2 & A & B & C & _). exists c2.
  split; [exact A |]. split; [exact B | exact (fun _ => C)].
Qed.
End LC2.
