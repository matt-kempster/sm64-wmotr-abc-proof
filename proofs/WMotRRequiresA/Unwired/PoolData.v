(* ======================================================================= *)
(* PoolData (GOAL 2, 2026-12-25): pool_data, meant as the third conjunct of *)
(* FfWorld.world_data (then this file moves below FfWorld): every node on a *)
(* partition list is a slot of the surface-node pool (8 bytes each, 7000)   *)
(* and every surface it names a slot of the surface pool (48 bytes, 2300).  *)
(* In the game alloc_surface_node / alloc_surface return nothing else.      *)
(*                                                                         *)
(* WHY: act_first_person and check_common_stationary_cancels call          *)
(* set_camera_mode, which writes the area's Camera.  FfWorld.cam_w keeps    *)
(* the Camera off the two pools (cam_pools), but nothing in the frame world *)
(* says that the listed nodes and surfaces lie in them, so the two rows     *)
(* range over states where the camera's stores hit a surface.  obj_w has    *)
(* the fact (ObjWorld.surf_obj_ok), but the rows see only fworld, and       *)
(* obj_w is known at the frame's start, not at the call.                    *)
(*                                                                         *)
(*   pool_data_back   the generic keeper; instances pool_data_keep2 (a      *)
(*                    change confined to regions, floor_data_keep2's shape, *)
(*                    plus: the two pointer cells are kept) and             *)
(*                    pool_data_clear (clear_dynamic_surfaces)              *)
(*   pool_node_in, pool_surf_in   where a listed node / surface lies        *)
(*   pool_w         THE WHOLE CLAUSE (2026-12-25): pool_data, and          *)
(*     floor_slot   m->floor, when a pointer, is a surface-pool slot;      *)
(*     area_cur     m->area is gCurrentArea.                               *)
(*                  FOUND (phantom forall): ffw_facts only says that       *)
(*                  m->floor is off the globals and the regions, and that  *)
(*                  m->area is fresh or in gAreaData; so set_camera_mode(  *)
(*                  m->area->camera) could write m->floor's type, or write *)
(*                  through another area's camera pointer, which nothing   *)
(*                  bounds.  m->wall / m->ceil: no world fact reads the     *)
(*                  surfaces they name, so they need no clause.            *)
(* PoolFrame.v: from obj_w; the payoff against cam_w; the real start and    *)
(* the first real frame.                                                    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load surface_collision level_update.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange.
Import ListNotations.
Local Open Scope Z_scope.

Definition NODES : Z := 7000.
Definition SURFS : Z := 2300.
Definition pool_ids : list ident := [surface_load._sSurfacePool; surface_load._sSurfaceNodePool].

(* o is slot i < cap of the pool at base, slots of sz bytes *)
Definition slot_of (base : ptrofs) (cap sz : Z) (o : ptrofs) : Prop :=
  exists i, 0 <= i < cap /\ Ptrofs.unsigned o = Ptrofs.unsigned base + sz * i.

(* a list of node-pool slots, each naming a surface-pool slot *)
Inductive slot_list (P : block) (no so : ptrofs) (m : mem) : val -> Prop :=
  | sl_nil : slot_list P no so m (Vint Int.zero)
  | sl_cons : forall on os nx,
      slot_of no NODES 8 on -> slot_of so SURFS 48 os ->
      Mem.loadv Mint32 m (Vptr P (Ptrofs.add on (Ptrofs.repr SN_SURF))) = Some (Vptr P os) ->
      Mem.loadv Mint32 m (Vptr P (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx ->
      slot_list P no so m nx -> slot_list P no so m (Vptr P on).

Definition ptr_cell (ge : genv) (id : ident) (v : val) (m : mem) : Prop :=
  exists b, Genv.find_symbol ge id = Some b /\ Mem.load Mint32 m b 0 = Some v.

(* THE CLAUSE.  The pools share a block, nodes first (alloc_surface_pools) *)
Definition pool_data (ge : genv) (m : mem) : Prop :=
  exists P no so, Ple (Genv.genv_next ge) P
    /\ ptr_cell ge surface_load._sSurfacePool (Vptr P so) m
    /\ ptr_cell ge surface_load._sSurfaceNodePool (Vptr P no) m
    /\ Ptrofs.unsigned no + 8 * NODES <= Ptrofs.unsigned so
    /\ Ptrofs.unsigned so + 48 * SURFS <= Ptrofs.max_unsigned
    /\ forall hd, part_head ge m hd -> slot_list P no so m hd.

(* ---- reading it ---- *)
Lemma slot_in : forall base cap sz o, 0 < sz -> slot_of base cap sz o ->
  Ptrofs.unsigned base <= Ptrofs.unsigned o /\ Ptrofs.unsigned o + sz <= Ptrofs.unsigned base + sz * cap.
Proof. intros base cap sz o H (i & Hi & ->). nia. Qed.

Lemma pool_surf_in : forall P no so m hd s, slot_list P no so m hd -> on_list m hd s ->
  exists os, s = Vptr P os /\ slot_of so SURFS 48 os.
Proof.
  intros P no so m hd s H. induction H as [| on os nx N S Ls Ln H IH]; intros OL; inversion OL; subst.
  - match goal with L : Mem.loadv _ _ _ = Some s |- _ => rewrite Ls in L; injection L as <- end.
    exists os. exact (conj eq_refl S).
  - match goal with L : Mem.loadv _ _ (Vptr P (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some ?n, O : on_list _ ?n _ |- _ =>
      rewrite Ln in L; injection L as <-; exact (IH O) end.
Qed.

(* the nodes: a list whose nodes are slots has them off any byte range off
   the node pool (wf_off, RegRange's list form) *)
Lemma pool_node_in : forall P no so m vs hd, Ptrofs.unsigned no + 8 * NODES <= Ptrofs.max_unsigned ->
  Mem.valid_block m P ->
  roff vs P (Ptrofs.unsigned no) (8 * NODES) -> slot_list P no so m hd -> wf_off m vs hd.
Proof.
  intros P no so m vs hd Hm V R H. induction H as [| on os nx N S Ls Ln H IH]; [constructor |].
  apply wo_cons with nx; [exact V | | exact Ln | exact IH].
  intros d Hd. destruct (slot_in no NODES 8 on ltac:(lia) N) as (A & B).
  assert (E : Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d)) = Ptrofs.unsigned on + d).
  { pose proof (Ptrofs.unsigned_range on) as U. unfold Ptrofs.add.
    assert (0 <= d <= 4) by (destruct Hd as [-> | ->]; unfold SN_NEXT, SN_SURF; lia).
    assert (Ptrofs.max_unsigned = 4294967295) by reflexivity.
    rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia. }
  rewrite E. apply (roff_sub _ _ _ _ _ _ R); destruct Hd as [-> | ->]; unfold SN_NEXT, SN_SURF; lia.
Qed.

(* ---- keeping it ---- *)
Theorem pool_data_back : forall (ge : genv) m m2,
  (forall id b, In id pool_ids -> Genv.find_symbol ge id = Some b -> Mem.load Mint32 m2 b 0 = Mem.load Mint32 m b 0) ->
  (forall hd, part_head ge m2 hd -> part_head ge m hd \/ hd = Vint Int.zero) ->
  (forall P no so hd, Ple (Genv.genv_next ge) P -> part_head ge m hd ->
     slot_list P no so m hd -> slot_list P no so m2 hd) ->
  pool_data ge m -> pool_data ge m2.
Proof.
  intros ge m m2 HC HH HL (P & no & so & HP & (b1 & S1 & L1) & (b2 & S2 & L2) & A & B & W).
  exists P, no, so. split; [exact HP |].
  split; [exists b1; split; [exact S1 | rewrite (HC _ b1 (or_introl eq_refl) S1); exact L1] |].
  split; [exists b2; split; [exact S2 | rewrite (HC _ b2 (or_intror (or_introl eq_refl)) S2); exact L2] |].
  split; [exact A | split; [exact B |]].
  intros hd Hh. destruct (HH hd Hh) as [H0 | ->]; [exact (HL P no so hd HP H0 (W hd H0)) | constructor].
Qed.

(* (a) the footprint keepers' shape: FfWorld.floor_data_keep2's hypotheses
   and one more, the pools' pointer cells (FfWorld.cam_ids has both) *)
Theorem pool_data_keep2 : forall (ge : genv) m m' rl gp sz, keepR rl m m' -> Wff ge m gp sz rl ->
  (forall id b, In id pool_ids -> Genv.find_symbol ge id = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0) ->
  pool_data ge m -> pool_data ge m'.
Proof.
  intros ge m m' rl gp sz K W HC. pose proof W as (_ & W2 & W3 & _).
  apply (pool_data_back ge m m' HC).
  - intros hd (id & bp & o & Hin & Hs & Hl). left. exists id, bp, o. split; [exact Hin | split; [exact Hs |]].
    cbn [Mem.loadv] in *. destruct (W2 id bp Hin Hs) as (V & R & _).
    rewrite (K _ _ _ V (roff_nblk _ _ _ _ R)) in Hl. exact Hl.
  - intros P no so hd _ Hh H. specialize (W3 hd Hh). clear Hh.
    induction H as [| on os nx N S Ls Ln H IH]; [constructor |].
    inversion W3 as [| bn' on' nx' V O L' W']; subst.
    rewrite Ln in L'. injection L' as <-.
    apply sl_cons with os nx; [exact N | exact S | | | exact (IH W')]; cbn [Mem.loadv] in *.
    + rewrite (K Mint32 P _ V (O SN_SURF (or_intror eq_refl))). exact Ls.
    + rewrite (K Mint32 P _ V (O SN_NEXT (or_introl eq_refl))). exact Ln.
Qed.

(* (b) clear_dynamic_surfaces (SquishData.sq_data_clear's hypotheses): only
   gDynamicSurfacePartition changes, each cell to its old value or NULL *)
Theorem pool_data_clear : forall (ge : genv) m m2 bx,
  Genv.find_symbol ge surface_collision._gDynamicSurfacePartition = Some bx ->
  (forall ch b z, b <> bx -> Mem.load ch m2 b z = Mem.load ch m b z) ->
  (forall z v, Mem.load Mint32 m2 bx z = Some v -> Mem.load Mint32 m bx z = Some v \/ v = Vint Int.zero) ->
  pool_data ge m -> pool_data ge m2.
Proof.
  intros ge m m2 bx Sbx Hld Hbx. apply pool_data_back.
  - intros id b Hin Hs. apply Hld. intros ->.
    assert (id = surface_collision._gDynamicSurfacePartition) as -> by exact (Genv.genv_vars_inj _ _ _ Hs Sbx).
    destruct Hin as [E | [E | []]]; discriminate E.
  - intros hd (id & bp & o & Hin & Hs & Hl). cbn [Mem.loadv] in Hl. destruct (peq bp bx) as [-> | Ne].
    + destruct (Hbx _ _ Hl) as [H | H]; [left | right; exact H]. exists id, bx, o. auto.
    + left. exists id, bp, o. split; [exact Hin | split; [exact Hs |]]. cbn [Mem.loadv]. rewrite <- (Hld _ _ _ Ne). exact Hl.
  - intros P no so hd HP _ H.
    assert (Ne : P <> bx) by (intros ->; pose proof (Genv.genv_symb_range _ _ Sbx) as R; unfold Plt, Ple in *; lia).
    induction H as [| on os nx N S Ls Ln H IH]; [constructor |].
    apply sl_cons with os nx; [exact N | exact S | | | exact IH]; cbn [Mem.loadv] in *; rewrite (Hld _ _ _ Ne); assumption.
Qed.

(* ---- THE WHOLE CLAUSE: m->floor and m->area too ---- *)
(* FfWorld's FFW_FLOOR and FFW_AREA (PoolFrame.pd_offs): this file is to go below it *)
Definition PD_FLOOR : Z := 104.
Definition PD_AREA : Z := 144.
Definition floor_slot (ge : genv) (bm : block) (m : mem) : Prop :=
  forall bs P so sb s, Genv.find_symbol ge surface_load._sSurfacePool = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vptr P so) ->
    Mem.load Mint32 m bm PD_FLOOR = Some (Vptr sb s) -> sb = P /\ slot_of so SURFS 48 s.
Definition area_cur (ge : genv) (bm : block) (m : mem) : Prop :=
  forall ga, Genv.find_symbol ge level_update._gCurrentArea = Some ga ->
    Mem.load Mint32 m bm PD_AREA = Mem.load Mint32 m ga 0.
Definition pool_w (ge : genv) (bm : block) (m : mem) : Prop :=
  pool_data ge m /\ floor_slot ge bm m /\ area_cur ge bm m.

(* kept when the pool's pointer cell is, and m->floor is kept or becomes no
   pointer or a listed surface (find_floor's result) *)
Theorem floor_slot_back : forall (ge : genv) bm m m2, pool_data ge m ->
  (forall b, Genv.find_symbol ge surface_load._sSurfacePool = Some b -> Mem.load Mint32 m2 b 0 = Mem.load Mint32 m b 0) ->
  (forall sb s, Mem.load Mint32 m2 bm PD_FLOOR = Some (Vptr sb s) ->
     Mem.load Mint32 m bm PD_FLOOR = Some (Vptr sb s) \/ exists hd, part_head ge m hd /\ on_list m hd (Vptr sb s)) ->
  floor_slot ge bm m -> floor_slot ge bm m2.
Proof.
  intros ge bm m m2 (P0 & no & so0 & _ & (b1 & S1 & L1) & _ & _ & _ & W) HC HF H bs P so sb s Hs Lp Lf.
  rewrite (HC bs Hs) in Lp. destruct (HF sb s Lf) as [L | (hd & Hh & OL)]; [exact (H bs P so sb s Hs Lp L) |].
  rewrite Hs in S1. injection S1 as <-. rewrite L1 in Lp. injection Lp as <- <-.
  destruct (pool_surf_in _ _ _ _ _ _ (W hd Hh) OL) as (os & E & S). injection E as -> ->. exact (conj eq_refl S).
Qed.
Theorem area_cur_keep : forall (ge : genv) bm m m2,
  (forall b, Genv.find_symbol ge level_update._gCurrentArea = Some b -> Mem.load Mint32 m2 b 0 = Mem.load Mint32 m b 0) ->
  Mem.load Mint32 m2 bm PD_AREA = Mem.load Mint32 m bm PD_AREA -> area_cur ge bm m -> area_cur ge bm m2.
Proof. intros ge bm m m2 HC HA H ga Hs. rewrite HA, (HC ga Hs). exact (H ga Hs). Qed.
