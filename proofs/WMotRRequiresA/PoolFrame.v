(* ======================================================================= *)
(* PoolFrame (GOAL 2, 2026-12-25): PoolData.pool_data's anti-spiral check   *)
(* and its use.                                                            *)
(*   PoolStart.pool_of_obj   obj_w gives it, at any memory.  StartSat proves obj_w *)
(*                  at the real start state and, in frame_runs, after the   *)
(*                  objects phase and at the end of the first real frame    *)
(*   pool_start_frame   the same two memories checked directly, by vm       *)
(*   pool_off_cam   with cam_w: every listed surface's 48 bytes and every   *)
(*                  listed node are off the Camera's 108 bytes, which is    *)
(*                  what set_camera_mode's callers need                     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load area level_update.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import PoolData PoolStart SqFrame.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 2. the real start and the first real frame ---- *)
Lemma pool_start_frame : both false (fun ge pool m11 m4 => OW.surf_b ge pool m11 && OW.surf_b ge pool m4) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* NON-VACUITY: true at the real start and after the first real frame, and
   both cells hold pointers there *)
Lemma floor_area_start_frame : both false (fun ge _ m11 m4 => fa_b ge m11 && fa_b ge m4) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ---- 3. the payoff ---- *)
Definition cam_rg (cb : block) (co : ptrofs) : list (option val) := [Some (Vptr cb co); Some (Vint (Int.repr CAM_SZ))].

Theorem pool_off_cam : forall (G : genv) m, cam_w G m -> pool_data G m ->
  forall ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
    Mem.load Mint32 m ga 0 = Some (Vptr bad o) ->
    exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
      /\ forall hd, part_head G m hd ->
           (forall b os, on_list m hd (Vptr b os) -> roff (cam_rg cb co) b (Ptrofs.unsigned os) 48)
           /\ (hd <> Vint Int.zero -> wf_off m (cam_rg cb co) hd).
Proof.
  intros G m Cw (P & no & so & HP & (b1 & S1 & L1) & (b2 & S2 & L2) & A & B & W) ga bad o Sg Lg.
  destruct (cam_w_cb G m Cw ga bad o Sg Lg) as (cb & co & Lc & _ & _ & _ & _ & D).
  exists cb, co. split; [exact Lc |]. intros hd Hh. pose proof (W hd Hh) as SL.
  pose proof (D _ _ _ _ _ (or_introl eq_refl) S1 L1) as D1.
  pose proof (D _ _ _ _ _ (or_intror (or_introl eq_refl)) S2 L2) as D2.
  unfold NODES, SURFS in *. split.
  - intros b os OL. destruct (pool_surf_in _ _ _ _ _ _ SL OL) as (os' & E & S). injection E as -> ->.
    destruct (slot_in so SURFS 48 os' ltac:(lia) S) as (X & Y). unfold SURFS in Y.
    apply roff_rng1; [vm_compute; split; discriminate |].
    destruct D1 as [D1 | [D1 | D1]]; [left; congruence | right; right; lia | right; left; lia].
  - intros Nz. apply (pool_node_in P no so m _ hd); [unfold NODES; lia | | | exact SL].
    + destruct SL as [| on os nx N S Ls Ln SL]; [congruence |]. cbn [Mem.loadv] in Ls.
      destruct (Mem.load_valid_access _ _ _ _ _ Ls) as (RP & _).
      refine (Mem.perm_valid_block _ _ _ _ _ (RP _ (conj (Z.le_refl _) _))). cbn [size_chunk]. lia.
    + unfold NODES. apply roff_rng1; [vm_compute; split; discriminate |].
      destruct D2 as [D2 | [D2 | D2]]; [left; congruence | right; right; lia | right; left; lia].
Qed.

(* m->floor is off the Camera, and m->area->camera IS that Camera *)
Theorem floor_off_cam : forall (G : genv) bm m, cam_w G m -> pool_w G bm m ->
  forall bad o, Mem.load Mint32 m bm PD_AREA = Some (Vptr bad o) -> Genv.find_symbol G level_update._gCurrentArea <> None ->
    exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
      /\ forall sb s, Mem.load Mint32 m bm PD_FLOOR = Some (Vptr sb s) -> roff (cam_rg cb co) sb (Ptrofs.unsigned s) 48.
Proof.
  intros G bm m Cw ((P & no & so & HP & (b1 & S1 & L1) & _) & FS & AC) bad o La Sn.
  destruct (Genv.find_symbol G level_update._gCurrentArea) as [ga |] eqn:Sg; [| congruence].
  rewrite (AC ga Sg) in La.
  destruct (cam_w_cb G m Cw ga bad o Sg La) as (cb & co & Lc & _ & _ & _ & _ & D).
  exists cb, co. split; [exact Lc |]. intros sb s Lf.
  destruct (FS b1 P so sb s S1 L1 Lf) as (-> & S).
  destruct (slot_in so SURFS 48 s ltac:(lia) S) as (X & Y). unfold SURFS in Y.
  pose proof (D _ _ _ _ _ (or_introl eq_refl) S1 L1) as D1.
  apply roff_rng1; [vm_compute; split; discriminate |].
  destruct D1 as [D1 | [D1 | D1]]; [left; congruence | right; right; lia | right; left; lia].
Qed.
