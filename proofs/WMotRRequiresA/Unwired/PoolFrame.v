(* ======================================================================= *)
(* PoolFrame (GOAL 2, 2026-12-25): PoolData.pool_data's anti-spiral check   *)
(* and its use.                                                            *)
(*   pool_of_obj    obj_w gives it, at any memory.  StartSat proves obj_w   *)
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
From SM64.Proofs.WMotRRequiresA Require Import Unwired.PoolData Unwired.SqFrame.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.

(* ---- 1. from obj_w ---- *)
Lemma slot_of_b : forall base cap sz o, 0 < sz -> OW.in_slot base (cap * sz) sz (Ptrofs.unsigned o) = true ->
  slot_of base cap sz o.
Proof.
  intros base cap sz o P H. pose proof (OW.in_slot_spec _ _ _ _ P H) as (A & B & _).
  unfold OW.in_slot in H. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. apply Z.eqb_eq in H.
  pose proof (Z_div_mod_eq_full (Ptrofs.unsigned o - Ptrofs.unsigned base) sz) as E. rewrite H in E.
  exists ((Ptrofs.unsigned o - Ptrofs.unsigned base) / sz). split; nia.
Qed.

Lemma slots_of_swalk : forall P no so pool m f hd l, OW.swalk P no m f hd = Some l ->
  Forall (OW.surf_obj_at P so pool m) l -> slot_list P no so m hd.
Proof.
  intros P no so pool m. induction f as [| f IH]; intros hd l H F; [discriminate H |].
  cbn [OW.swalk] in H. destruct hd as [| i | | | | b o]; try discriminate H.
  - destruct (Int.eq i Int.zero) eqn:E; [| discriminate H]. apply Int.same_if_eq in E. subst i. constructor.
  - destruct (Pos.eqb b P) eqn:Eb; [| discriminate H]. destruct (OW.in_np no (Ptrofs.unsigned o)) eqn:N; [| discriminate H].
    cbn [andb] in H. apply Pos.eqb_eq in Eb. subst b. rewrite !OW.CM.load_eq in H.
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s |] eqn:Ls; [| discriminate H].
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx |] eqn:Ln; [| discriminate H].
    destruct (OW.swalk P no m f nx) as [l' |] eqn:W; [| discriminate H]. cbn [option_map] in H. injection H as <-.
    inversion F as [| s0 l0 (os & -> & S & _) F']; subst.
    apply sl_cons with os nx; [exact (slot_of_b no 7000 8 o ltac:(lia) N) | exact (slot_of_b so 2300 48 os ltac:(lia) S)
      | exact Ls | exact Ln | exact (IH nx l' W F')].
Qed.

Theorem pool_of_surf : forall ge pool m, OW.surf_obj_ok ge pool m -> pool_data ge m.
Proof.
  intros ge pool m (P & no & so & HP & G1 & G2 & (LY1 & LY2) & W).
  exists P, no, so. split; [exact HP | split; [exact G1 | split; [exact G2 | split; [exact LY1 | split; [exact LY2 |]]]]].
  intros hd (id & bp & o & Hin & Hs & L). destruct (W id bp _ hd Hin Hs L) as (l & Hw & F).
  exact (slots_of_swalk _ _ _ _ _ _ _ _ Hw F).
Qed.

Theorem pool_of_obj : forall ge bm m, OW.obj_w ge bm m -> pool_data ge m.
Proof.
  intros ge bm m (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  exact (pool_of_surf ge pool m (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C)).
Qed.

(* ---- 2. the real start and the first real frame ---- *)
Lemma pool_start_frame : both false (fun ge pool m11 m4 => OW.surf_b ge pool m11 && OW.surf_b ge pool m4) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma pd_offs : PD_FLOOR = FFW_FLOOR /\ PD_AREA = FFW_AREA. Proof. split; reflexivity. Qed.
(* m->floor and m->area, at the same two memories *)
Definition fa_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge level_update._gMarioStates, Genv.find_symbol ge surface_load._sSurfacePool,
        Genv.find_symbol ge level_update._gCurrentArea with
  | Some bm, Some bs, Some ga =>
      match OW.CM.load Mint32 m bm PD_FLOOR, OW.CM.load Mint32 m bs 0 with
      | Some (Vptr sb s), Some (Vptr P so) => Pos.eqb sb P && OW.in_slot so (SURFS * 48) 48 (Ptrofs.unsigned s)
      | _, _ => false end
      && match OW.CM.load Mint32 m bm PD_AREA, OW.CM.load Mint32 m ga 0 with
         | Some (Vptr b o), Some (Vptr b' o') => Pos.eqb b b' && Ptrofs.eq o o'
         | _, _ => false end
  | _, _, _ => false end.
Lemma fa_b_sound : forall (ge : genv) m bm, Genv.find_symbol ge level_update._gMarioStates = Some bm -> fa_b ge m = true ->
  floor_slot ge bm m /\ area_cur ge bm m.
Proof.
  intros ge m bm Sb H. unfold fa_b in H. rewrite Sb in H.
  destruct (Genv.find_symbol ge surface_load._sSurfacePool) as [bs |] eqn:Ss; [| discriminate H].
  destruct (Genv.find_symbol ge level_update._gCurrentArea) as [ga |] eqn:Sg; [| discriminate H].
  rewrite !OW.CM.load_eq in H. apply andb_prop in H as [H1 H2]. split.
  - intros bs' P so sb s Hs Lp Lf. rewrite Ss in Hs. injection Hs as <-. rewrite Lf, Lp in H1.
    apply andb_prop in H1 as [E S]. apply Pos.eqb_eq in E. exact (conj E (slot_of_b so SURFS 48 s ltac:(lia) S)).
  - intros ga' Hs. rewrite Sg in Hs. injection Hs as <-.
    destruct (Mem.load Mint32 m bm PD_AREA) as [[| | | | | b o] |]; try discriminate H2.
    destruct (Mem.load Mint32 m ga 0) as [[| | | | | b' o'] |]; try discriminate H2.
    apply andb_prop in H2 as [E S]. apply Pos.eqb_eq in E. subst b'.
    pose proof (Ptrofs.eq_spec o o') as X. rewrite S in X. subst o'. reflexivity.
Qed.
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
