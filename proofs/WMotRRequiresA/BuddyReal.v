(* ======================================================================= *)
(* BuddyReal.v -- BuddyStep's state St over a real memory.                   *)
(*                                                                          *)
(* St m u act st ob rc b, relative to the native's entry memory m0:          *)
(*   m differs from m0 only in WB: the buddy's slot (not its links, not its  *)
(*   script pointer), Mario's state (not its position), the save buffer, the *)
(*   sound queue, the random seed and the camera's request cells;            *)
(*   and the cells of WB that H reads hold u, act, st, ob, rc, b.            *)
(* So rd_view m = vw v0 u act st ob rc b (st_view) and the surfaces are as   *)
(* at the entry (st_ds, st_off).                                            *)
(*                                                                          *)
(* THE ENTRY (ent m0): what the memory must satisfy.                         *)
(*   from hold: the view, ds, off_box;  from obj_w: the rings, Mario's slot, *)
(*   the surface pools (ent_ow);  and: the buddy k0 is gCurrentObject and    *)
(*   runs his script, gCamera's block is no global's (LidView.vst_ow asks    *)
(*   the same) and its field cutscene does not wrap, gMarioState points at gMarioStates, sav_ok (LidView).        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From Coq Require RIneq.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require RenderAnim SndXc UnloadObj LsContract ObjLoop BhvKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyStep BuddyPlace.
From SM64.Proofs.WMotRRequiresA Require SurfFloat SurfVerts.
From SM64.Proofs.WMotRRequiresA Require LidPlace BuddyGeo.
From SM64.Generated Require memory buffers surface_collision.
From SM64.Proofs.WMotRRequiresA Require GeoVals.
From SM64.Proofs.WMotRRequiresA Require FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.
Local Opaque CM.load.

(* the buddy's run (the last: his script's) writes these and H does not read them *)
Definition BQ : list ident := SndXc.ps_globals ++ [behavior_script._gRandomSeed16; camera._gCutsceneFocus; camera._gObjCutsceneDone;
  camera._sCutsceneDialogID; save_file._gSaveFileModified;
  buffers._gGfxPools; obj_behaviors._sObjFloor;
  object_helpers._gNumRoomedObjectsInMarioRoom; object_helpers._gNumRoomedObjectsNotInMarioRoom] ++ ff_statics.
(* his update writes these and H reads them; the first is the script engine's *)
Definition BV : list ident := [behavior_script._gCurBhvCommand; save_file._gSaveBuffer; camera._sObjectCutscene; camera._gRecentCutscene; memory._gGfxPoolEnd].

(* his slot's offsets a step of his native may write: not the links, not the
   script engine's cells, not the behavior field, not his interact type and
   subtype (which his script's first words set) *)
Definition ownb (d : Z) : Prop := 0 <= d < 608 /\ ~ (96 <= d < 104) /\ ~ (460 <= d < 502) /\ ~ (520 <= d < 528) /\ ~ (304 <= d < 308) /\ ~ (400 <= d < 404)
  /\ ~ (0 <= d < 2) /\ ~ (4 <= d < 20) /\ ~ (104 <= d < 108) /\ ~ (118 <= d < 136) /\ ~ (276 <= d < 288) /\ ~ (502 <= d < 504) /\ ~ (536 <= d < 540) /\ ~ (604 <= d < 608).
(* and his whole update.  The script pointer may change (a new word of the same
   script): what reads it takes `runs` as a premise *)
Definition ownw (d : Z) : Prop := ownb d \/ 460 <= d < 502 \/ 304 <= d < 308 \/ 400 <= d < 404.
(* read by rd_bud, or by BuddyPlace.settled (the second line) *)
Definition rdc (d : Z) : Prop := 332 <= d < 336 \/ 252 <= d < 260 \/ 308 <= d < 312 \/ 160 <= d < 164 \/ 168 <= d < 172 \/ 184 <= d < 188 \/ 504 <= d < 508
  \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 228 <= d < 232 \/ 368 <= d < 372 \/ 508 <= d < 512 \/ 140 <= d < 144.

Lemma swalk_rev : forall P no m0 m, (forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  forall f hd l s, swalk P no m0 f hd = Some l -> on_list m hd s -> on_list m0 hd s.
Proof.
  intros P no m0 m K. induction f as [| f IH]; intros hd l s W O; [ discriminate W | ]. cbn [swalk] in W.
  inversion O as [bn on s' Hl | bn on nx s' Hl Ho]; subst; (destruct (Pos.eqb bn P && in_np no (Ptrofs.unsigned on)) eqn:E; [ | discriminate W ]);
    apply andb_prop in E as (E & _); apply Pos.eqb_eq in E; subst bn; rewrite !CM.load_eq in W;
    (destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_SURF)))) as [sv|] eqn:E1; [ | discriminate W ]);
    (destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_NEXT)))) as [nv|] eqn:E2; [ | discriminate W ]);
    pose proof (load_valid _ _ _ _ _ E1) as V; cbn [Mem.loadv] in Hl; rewrite (K _ _ V) in Hl.
  - apply ol_here. cbn [Mem.loadv]. exact Hl.
  - rewrite E2 in Hl. injection Hl as ->. destruct (swalk P no m0 f nx) as [l'|] eqn:Ew; [ | discriminate W ].
    eapply ol_next; [ cbn [Mem.loadv]; exact E2 | exact (IH _ _ _ Ew Ho) ].
Qed.

Lemma zs_inv : forall a x, zs a = Some x -> a = Some (Vint (Int.repr x)) /\ -2147483648 <= x <= 2147483647.
Proof. intros [[]|] x H; try discriminate H. injection H as <-. rewrite Int.repr_signed. split; [ reflexivity | apply Int.signed_range ]. Qed.
Lemma zu_inv : forall a x, zu a = Some x -> a = Some (Vint (Int.repr x)) /\ 0 <= x <= 4294967295.
Proof. intros [[]|] x H; try discriminate H. injection H as <-. rewrite Int.repr_unsigned. split; [ reflexivity | apply Int.unsigned_range_2 ]. Qed.
Lemma fs_inv : forall a x, fs a = Some x -> a = Some (Vsingle x).
Proof. intros [[]|] x H; try discriminate H. injection H as <-. reflexivity. Qed.
Lemma zs_of : forall x, -2147483648 <= x <= 2147483647 -> zs (Some (Vint (Int.repr x))) = Some x.
Proof. intros x H. cbn. rewrite Int.signed_repr by num. reflexivity. Qed.
Lemma zu_of : forall x, 0 <= x <= 4294967295 -> zu (Some (Vint (Int.repr x))) = Some x.
Proof. intros x H. cbn. rewrite Int.unsigned_repr by num. reflexivity. Qed.

Lemma swalk_fwd : forall P no m0 m, (forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  forall f hd l, swalk P no m0 f hd = Some l -> swalk P no m f hd = Some l.
Proof.
  intros P no m0 m K. induction f as [| f IH]; intros hd l W; [ discriminate W | ]. cbn [swalk] in W |- *.
  destruct hd; try exact W. destruct (Pos.eqb b P && in_np no (Ptrofs.unsigned i)) eqn:E; [ | discriminate W ].
  apply andb_prop in E as (E & _); apply Pos.eqb_eq in E; subst b. rewrite !CM.load_eq in W |- *.
  destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add i (Ptrofs.repr SN_SURF)))) as [sv|] eqn:E1; [ | discriminate W ].
  pose proof (load_valid _ _ _ _ _ E1) as V. rewrite !(K _ _ V), E1.
  destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add i (Ptrofs.repr SN_NEXT)))) as [nv|]; [ | discriminate W ].
  destruct (swalk P no m0 f nv) as [l'|] eqn:Ew; [ | discriminate W ]. rewrite (IH _ _ Ew). exact W.
Qed.
(* the partition lists stay in the surface pools' block, which no global names *)
Definition surf_in (ge : genv) (m : mem) : Prop := exists P no, Ple (Genv.genv_next ge) P
  /\ forall id bp z hd, In id part_ids -> Genv.find_symbol ge id = Some bp -> Mem.load Mint32 m bp z = Some hd ->
       exists l, swalk P no m SFUEL hd = Some l /\ Forall (fun s => exists o v, s = Vptr P o /\ Mem.load Mint32 m P (Ptrofs.unsigned o + S_OBJ) = Some v) l.
Lemma surf_in_ow : forall ge pool m, surf_obj_ok ge pool m -> surf_in ge m.
Proof.
  intros ge pool m (P & no & so & N & _ & _ & _ & H). exists P, no. split; [ exact N | ]. intros id bp z hd I S L.
  destruct (H id bp z hd I S L) as (l & W & F). exists l. split; [ exact W | ]. eapply Forall_impl; [ | exact F ].
  intros s (o & Es & _ & [Lo | (k & _ & Lo & _)]); exists o; eexists; (split; [ exact Es | exact Lo ]).
Qed.

Lemma in_eqb : forall x l, existsb (Pos.eqb x) l = true -> In x l.
Proof. intros x l H. apply existsb_exists in H as (y & I & E). apply Pos.eqb_eq in E. subst. exact I. Qed.

Section REAL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la bco gmo bms bmp bob brc bsv : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hob : Genv.find_symbol G camera._sObjectCutscene = Some bob.
Hypothesis Hrc : Genv.find_symbol G camera._gRecentCutscene = Some brc.
Hypothesis Hsv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv.

(* what the search needs of a lid: its `behavior` field, and a place that is
   finite, small and not the buddy's *)
Definition lid_near (m : mem) (k : Z) : Prop :=
  is_bhv G pool m k LIDS
  /\ exists x y z, ldfl m pool (k * OSZ + 160) x /\ ldfl m pool (k * OSZ + 164) y /\ ldfl m pool (k * OSZ + 168) z
    /\ (SurfFloat.fin 3700 8000 x \/ SurfFloat.fin (-8000) 3000 x) /\ SurfFloat.fb 8000 y /\ SurfFloat.fb 8000 z.
Lemma lid_near_of : forall m k, is_bhv G pool m k LIDS -> LidPlace.lid_at_home m pool k -> lid_near m k.
Proof.
  intros m k B (x & y & z & l & I & _ & [(c & (C0 & C1 & C2 & _) & PO & _) _] & _). split; [ exact B | ].
  assert (R : ((3700 <=? x) && (x <=? 7000) || (-8000 <=? x) && (x <=? 2000)) && (-7000 <=? y) && (y <=? 7000) && (-7000 <=? z) && (z <=? 7000) = true).
  { assert (A : forallb (fun p => let '(x, y, z) := p in ((3700 <=? x) && (x <=? 7000) || (-8000 <=? x) && (x <=? 2000)) && (-7000 <=? y) && (y <=? 7000) && (-7000 <=? z) && (z <=? 7000)) cannon_lid_xyz = true)
      by (vm_compute; reflexivity). exact (proj1 (forallb_forall _ _) A _ I). }
  repeat (apply andb_prop in R as (R & ?)). destruct (PO 0 ltac:(lia)) as (f0 & L0 & F0 & _). destruct (PO 1 ltac:(lia)) as (f1 & L1 & F1 & _). destruct (PO 2 ltac:(lia)) as (f2 & L2 & F2 & _).
  exists f0, f1, f2. unfold ldfl. replace (k * OSZ + 160 + 4 * 0) with (k * OSZ + 160) in L0 by lia. replace (k * OSZ + 160 + 4 * 1) with (k * OSZ + 164) in L1 by lia.
  replace (k * OSZ + 160 + 4 * 2) with (k * OSZ + 168) in L2 by lia. repeat (split; [ assumption | ]).
  assert (W : forall lo hi lo' hi' f, lo' <= lo -> hi <= hi' -> SurfFloat.fin lo hi f -> SurfFloat.fin lo' hi' f).
  { intros lo hi lo' hi' f A1 A2 (Ff & Y1 & Y2). split; [ exact Ff | split; [ eapply RIneq.Rle_trans; [ apply RIneq.IZR_le; exact A1 | exact Y1 ] | eapply RIneq.Rle_trans; [ exact Y2 | apply RIneq.IZR_le; exact A2 ] ] ]. }
  repeat match goal with K : (_ <=? _) = true |- _ => apply Z.leb_le in K end.
  split; [ | split; apply SurfFloat.fb_fin; (eapply W; [ | | eassumption ]; lia) ].
  apply orb_prop in R as [R | R]; apply andb_prop in R as (R1 & R2); apply Z.leb_le in R1, R2; [ left | right ]; (eapply W; [ | | eassumption ]; lia).
Qed.

(* THE ENTRY.  PL: his place, `settled` once his script has run its first words *)
Record entq {PL : Prop} (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)) : Prop := {
  e_view : rd_view G m0 = Some v0;
  e_buds : v_buds v0 = [b0];
  e_ds : ds G m0;
  e_off : v_unl v0 = true -> held v0 = false -> forall l, In l (v_lids v0) -> off_box G pool m0 (l_k l);
  e_rings : rings m0 pool la = Some rs;
  e_nd : NoDup (concat rs);
  e_in : In k0 (nth 4 rs []);
  e_run : runs G pool m0 k0 BUDS = true;
  e_cur : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0);
  e_mar : exists km, In km (nth 0 rs []) /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km);
  e_ptr : Mem.load Mint32 m0 bmp 0 = Some (Vptr bms Ptrofs.zero);
  e_cam : forall b o, gl G m0 Mint32 camera._gCamera 0 = Some (Vptr b o) -> Ptrofs.unsigned o + 48 <= Ptrofs.max_unsigned /\ forall id, Genv.find_symbol G id <> Some b;
  e_surf : surf_in G m0;
  e_sav : sav_ok lp m0;
  e_nb : Ple (Genv.genv_next G) (Mem.nextblock m0);
  e_plc : PL;
  e_lids : forall k, In k (nth 9 rs []) -> runs G pool m0 k LIDS = true -> lid_near m0 k;
  e_gol : forall b, Genv.find_symbol G object_list_processor._gObjectLists = Some b -> Mem.load Mint32 m0 b 0 = Some (Vptr la Ptrofs.zero);
  e_scr : forall b, Genv.find_symbol G LIDS = Some b -> Mem.load Mint32 m0 b 0 = Some (Vint (Int.repr 589824));
  (* object_step: the surfaces at his place, the graphics pool, the sines, no water *)
  e_geo : BuddyGeo.geo G m0;
  e_gfx : BuddyGeo.gfx_ok G m0;
  e_sin : sine_ok G m0;
  e_env : GeoVals.env_null G m0 }.

Definition ent (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)) : Prop := entq (PL := settled m0 pool (k0 * OSZ)) m0 k0 v0 b0 rs.
Arguments e_view {PL m0 k0 v0 b0 rs} _.
Arguments e_plc {PL m0 k0 v0 b0 rs} _.
Arguments e_lids {PL m0 k0 v0 b0 rs} _.
Arguments e_gol {PL m0 k0 v0 b0 rs} _.
Arguments e_scr {PL m0 k0 v0 b0 rs} _.
Arguments e_geo {PL m0 k0 v0 b0 rs} _.
Arguments e_gfx {PL m0 k0 v0 b0 rs} _.
Arguments e_sin {PL m0 k0 v0 b0 rs} _.
Arguments e_env {PL m0 k0 v0 b0 rs} _.
Arguments e_buds {PL m0 k0 v0 b0 rs} _.
Arguments e_ds {PL m0 k0 v0 b0 rs} _.
Arguments e_off {PL m0 k0 v0 b0 rs} _.
Arguments e_rings {PL m0 k0 v0 b0 rs} _.
Arguments e_nd {PL m0 k0 v0 b0 rs} _.
Arguments e_in {PL m0 k0 v0 b0 rs} _.
Arguments e_run {PL m0 k0 v0 b0 rs} _.
Arguments e_cur {PL m0 k0 v0 b0 rs} _.
Arguments e_mar {PL m0 k0 v0 b0 rs} _.
Arguments e_ptr {PL m0 k0 v0 b0 rs} _.
Arguments e_cam {PL m0 k0 v0 b0 rs} _.
Arguments e_surf {PL m0 k0 v0 b0 rs} _.
Arguments e_sav {PL m0 k0 v0 b0 rs} _.
Arguments e_nb {PL m0 k0 v0 b0 rs} _.

Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Notation oo := (k0 * OSZ).
(* the entry, from the invariant's clauses; asked besides: the running object,
   the camera's block, the gMarioState pin, the save file's indices *)
Lemma lids_vm : In LIDS (map BhvVM.v_s BhvVM.vm_tab).
Proof. apply (in_eqb LIDS). vm_compute. reflexivity. Qed.
(* Q: what is known of his place (`settled`, or no more than True) *)
Lemma ent_ow : forall (Q : Prop) fl gol sdp gdi bm fs, ow_core G pool la fl gol gmo sdp gdi bm m0 rs fs -> hold G m0 ->
  rd_view G m0 = Some v0 -> v_buds v0 = [b0] -> In k0 (nth 4 rs []) -> runs G pool m0 k0 BUDS = true ->
  Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0) -> Mem.load Mint32 m0 bmp 0 = Some (Vptr bms Ptrofs.zero) ->
  (forall b o, gl G m0 Mint32 camera._gCamera 0 = Some (Vptr b o) -> Ptrofs.unsigned o + 48 <= Ptrofs.max_unsigned /\ forall id, Genv.find_symbol G id <> Some b) ->
  sav_ok lp m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  Genv.find_symbol G object_list_processor._gObjectLists = Some gol -> Q -> LidPlace.places G m0 -> bplace G m0 ->
  BuddyGeo.geo G m0 -> BuddyGeo.gfx_ok G m0 -> sine_ok G m0 -> GeoVals.env_null G m0 ->
  entq (PL := Q) m0 k0 v0 b0 rs /\ holdv v0 = true.
Proof.
  intros Q fl gol sdp gdi bm fs W (D & v & pool' & V & Sp & Hv & O) R B I0 Rn Cu Pt Ca Sa Nb Sg Pc Pl Bp Ge Gx Si En.
  rewrite R in V. injection V as <-. rewrite Hp in Sp. injection Sp as <-. split; [ | exact Hv ].
  constructor; try assumption.
  - intros U N l I. exact (O l I U N).
  - exact (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W).
  - exact (NoDup_app_remove_r _ _ (proj1 (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W))).
  - destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. split; assumption.
  - exact (surf_in_ow _ _ _ (ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W)).
  - intros k I Rk. destruct Pl as (p1 & l1 & lk & bk & Sp & Sl & Rl & _ & A & _). destruct Bp as (p2 & l2 & lk2 & bk2 & Sp2 & Sl2 & Rl2 & _ & A2 & _).
    rewrite Hp in Sp, Sp2. injection Sp as <-. injection Sp2 as <-. rewrite Hl in Sl, Sl2. injection Sl as <-. injection Sl2 as <-.
    rewrite Rl in Rl2. injection Rl2 as <-. unfold ring_runs in Rl. pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Rg.
    rewrite (ObjLoop.rings_nth _ _ _ _ Rg 9) in Rl by (unfold NLIST; lia). injection Rl as <-.
    assert (J : In k (filter (fun j => runs G pool m0 j LIDS) (nth 9 rs []))) by (apply filter_In; split; assumption).
    exact (lid_near_of _ _ (A2 k J) (A k J)).
  - intros b S. rewrite Sg in S. injection S as <-. exact (ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
  - intros b S. destruct (ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W LIDS b 0%nat (Init_int32 (Int.repr 589824)) S lids_vm eq_refl) as (v & L & Iv). rewrite Iv in L. exact L.
Qed.
Context {PL : Prop}.
Hypothesis E : entq (PL := PL) m0 k0 v0 b0 rs.

(* ---- 1. the region ---- *)
(* Mario's cells set_mario_npc_dialog writes: flags, action, prevAction, actionState, actionTimer, actionArg, usedObj *)
Definition mscl (z : Z) : Prop := 4 <= z < 8 \/ 12 <= z < 20 \/ 24 <= z < 32 \/ 128 <= z < 132.
Definition WB : reg := fun b z =>
  (b = pool /\ exists d, ownw d /\ z = oo + d) \/ LsContract.gblk G BQ b \/ LsContract.gblk G BV b \/ (b = bms /\ mscl z).
(* the part H does not read *)
Definition WQ : reg := fun b z => (b = pool /\ exists d, ownb d /\ ~ rdc d /\ z = oo + d) \/ LsContract.gblk G BQ b.
Lemma wq_wb : forall b z, WQ b z -> WB b z.
Proof. intros b z [(-> & d & A & _ & B) | H]; [ left; split; [ reflexivity | exists d; split; [ left; exact A | exact B ] ] | right; left; exact H ]. Qed.
Lemma wb_sym : forall b z, WB b z -> exists id, Genv.find_symbol G id = Some b.
Proof. intros b z [(-> & _) | [(id & _ & S) | [(id & _ & S) | (-> & _)]]]; eauto. Qed.
Lemma gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. pose proof (Genv.genv_symb_range _ _ S) as R. pose proof (e_nb E). unfold Mem.valid_block. eapply Plt_Ple_trans; eassumption. Qed.
Lemma sne : forall x y b c, Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some c -> x <> y -> b <> c.
Proof. exact (sym_ne lp). Qed.

Lemma k0r : 0 <= k0 < NSLOT.
Proof. exact (ring_rng pool la m0 rs 4 k0 (e_rings E) ltac:(unfold NLIST; lia) (e_in E)). Qed.

(* a global off WB *)
Definition offid (id : ident) : bool := negb (existsb (Pos.eqb id) (BQ ++ BV ++ [object_list_processor._gObjectPool; level_update._gMarioStates])).
Lemma wb_gl : forall id b z, Genv.find_symbol G id = Some b -> offid id = true -> ~ WB b z.
Proof.
  intros id b z S N W. unfold offid in N. apply negb_true_iff in N. rewrite !existsb_app in N.
  apply orb_false_elim in N as (N1 & N). apply orb_false_elim in N as (N2 & N3). cbn [existsb] in N3.
  apply orb_false_elim in N3 as (N3 & N4). apply orb_false_elim in N4 as (N4 & _). apply Pos.eqb_neq in N3, N4.
  destruct W as [(-> & _) | [W | [W | (-> & _)]]].
  - exact (sne _ _ _ _ S Hp N3 eq_refl).
  - exact (UnloadObj.gblk_not G BQ id b S N1 W).
  - exact (UnloadObj.gblk_not G BV id b S N2 W).
  - exact (sne _ _ _ _ S Hms N4 eq_refl).
Qed.
Lemma pool_nq : ~ LsContract.gblk G BQ pool /\ ~ LsContract.gblk G BV pool /\ pool <> bms.
Proof.
  split; [ | split ]; [ exact (UnloadObj.gblk_not G BQ _ _ Hp ltac:(vm_compute; reflexivity)) | exact (UnloadObj.gblk_not G BV _ _ Hp ltac:(vm_compute; reflexivity)) | ].
  apply (sne _ _ _ _ Hp Hms). RenderAnim.neq.
Qed.
Lemma wb_pool : forall z, WB pool z -> exists d, ownw d /\ z = oo + d.
Proof. destruct pool_nq as (N1 & N2 & N3). intros z [(_ & H) | [H | [H | (H & _)]]]; [ exact H | contradiction.. ]. Qed.
(* another slot, and his own links *)
Lemma wb_slot : forall j d z, 0 <= j < NSLOT -> 0 <= d < 608 -> z = j * OSZ + d -> j <> k0 \/ ~ ownw d -> ~ WB pool z.
Proof.
  intros j d z Hj Hd -> N W. apply wb_pool in W as (d' & O & Eq). pose proof k0r. destruct (Z.eq_dec j k0) as [-> | Nj].
  - destruct N as [N | N]; [ exact (N eq_refl) | ]. apply N. replace d with d' by lia. exact O.
  - assert (O1 : 0 <= d' < 608) by (unfold ownw, ownb in O; lia). clear O N. unfold OSZ, NSLOT in *. nia.
Qed.
Lemma wb_wq : forall b z, WQ b z -> b = pool \/ LsContract.gblk G BQ b.
Proof. intros b z [(-> & _) | H]; auto. Qed.

(* ---- 2. the cells kept from the entry ---- *)
Lemma r9 : forall k, In k (nth 9 rs []) -> 0 <= k < NSLOT /\ k <> k0.
Proof.
  intros k I. split; [ exact (ring_rng pool la m0 rs 9 k (e_rings E) ltac:(unfold NLIST; lia) I) | ].
  intros ->. exact (nodup_concat_disj rs 9 4 k0 (e_nd E) ltac:(lia) I (e_in E)).
Qed.
Section KEPT.
Variable m : mem.
Hypothesis F : fr WB m0 m.

Lemma k_ld : forall ch b z, Mem.valid_block m0 b -> (forall i, z <= i < z + size_chunk ch -> ~ WB b i) -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros ch b z V N. exact (fr_load WB m0 m ch b z F V N). Qed.
Lemma k_gl : forall ch id z, offid id = true -> gl G m ch id z = gl G m0 ch id z.
Proof.
  intros ch id z N. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ S) | intros i _; exact (wb_gl id b i S N) ].
Qed.
Lemma k_ms : forall ch z, 60 <= z -> z + size_chunk ch <= 72 -> gl G m ch level_update._gMarioStates z = gl G m0 ch level_update._gMarioStates z.
Proof.
  intros ch z A B. unfold gl. rewrite Hms, !CM.load_eq. apply k_ld; [ exact (gv _ _ Hms) | ]. intros i Hi W.
  destruct W as [(W & _) | [W | [W | (_ & W)]]].
  - exact (proj2 (proj2 pool_nq) (eq_sym W)).
  - exact (UnloadObj.gblk_not G BQ _ _ Hms ltac:(vm_compute; reflexivity) W).
  - exact (UnloadObj.gblk_not G BV _ _ Hms ltac:(vm_compute; reflexivity) W).
  - unfold mscl in W. lia.
Qed.
Lemma k_sl : forall ch j d, 0 <= j < NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> j <> k0 \/ (forall x, d <= x < d + size_chunk ch -> ~ ownw x) ->
  CM.load ch m pool (j * OSZ + d) = CM.load ch m0 pool (j * OSZ + d).
Proof.
  intros ch j d Hj D1 D2 N. rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ Hp) | ]. intros i Hi.
  apply (wb_slot j (i - j * OSZ)); [ exact Hj | lia | lia | ]. destruct N as [N | N]; [ left; exact N | right; apply N; lia ].
Qed.
Lemma k_ring : forall i, ring_i m pool la i = ring_i m0 pool la i.
Proof.
  intros i. unfold ring_i. cbv zeta.
  assert (Kl : forall z, ld32 m la z = ld32 m0 la z).
  { intros z. unfold ld32. rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ Hl) | intros x _; exact (wb_gl _ _ x Hl ltac:(vm_compute; reflexivity)) ]. }
  rewrite Kl. destruct (ld32 m0 la (Z.of_nat i * NODESZ + O_NEXT)); [ | reflexivity ].
  apply BhvKeep.ring_from_link; [ | exact Kl ]. intros k Hk. unfold ld32.
  split.
  - apply (k_sl Mint32 k O_PREV Hk); [ discriminate | discriminate | right; unfold O_PREV, ownw, ownb; cbn [size_chunk]; intros; lia ].
  - apply (k_sl Mint32 k O_NEXT Hk); [ discriminate | discriminate | right; unfold O_NEXT, ownw, ownb; cbn [size_chunk]; intros; lia ].
Qed.
Lemma k_runs : runs G pool m k0 BUDS = true -> forall j id, 0 <= j < NSLOT -> runs G pool m j id = runs G pool m0 j id.
Proof.
  intros Rn j id Hj. destruct (Z.eq_dec j k0) as [-> | N].
  - pose proof (e_run E) as R0. unfold runs in *. destruct (ld32 m pool (k0 * OSZ + O_CMD)) as [[| | | | | b o]|]; try discriminate Rn.
    destruct (ld32 m0 pool (k0 * OSZ + O_CMD)) as [[| | | | | b' o']|]; try discriminate R0. unfold sym_is in *.
    destruct (Genv.find_symbol G BUDS) as [bb|]; [ | discriminate Rn ]. apply Pos.eqb_eq in Rn, R0.
    assert (Eb : b = b') by congruence. rewrite Eb. reflexivity.
  - unfold runs, ld32. rewrite (k_sl Mint32 j O_CMD Hj); [ reflexivity | discriminate | discriminate | left; exact N ].
Qed.
Lemma k_rr : runs G pool m k0 BUDS = true -> forall i id, (i < NLIST)%nat -> ring_runs G m pool la i id = ring_runs G m0 pool la i id.
Proof.
  intros Rn i id Hi. unfold ring_runs. rewrite k_ring, (ObjLoop.rings_nth _ _ _ _ (e_rings E) i Hi). f_equal.
  apply filter_ext_in. intros j Ij. apply (k_runs Rn). exact (ring_rng pool la m0 rs i j (e_rings E) Hi Ij).
Qed.
Lemma k_lid : forall j, 0 <= j < NSLOT -> j <> k0 -> rd_lid m pool j = rd_lid m0 pool j.
Proof.
  intros j Hj N. unfold rd_lid, ld32. cbv zeta.
  rewrite (k_sl Mint32 j O_CMD Hj), (k_sl Mint16signed j O_FLAGS Hj), (k_sl Mint32 j O_ACTION Hj), (k_sl Mint32 j O_PREVACT Hj), (k_sl Mint32 j O_TIMER Hj);
    first [ reflexivity | left; exact N | discriminate ].
Qed.
Lemma k_cut : rd_cut G m = rd_cut G m0.
Proof.
  unfold rd_cut. rewrite (k_gl Mint32 camera._gCamera 0) by (vm_compute; reflexivity).
  destruct (gl G m0 Mint32 camera._gCamera 0) as [[]|] eqn:Eg; try reflexivity. rewrite !CM.load_eq.
  destruct (plt b (Mem.nextblock m0)) as [V | V].
  - f_equal. apply k_ld; [ exact V | ]. intros x _ W. apply wb_sym in W as (id & S). exact (proj2 (e_cam E _ _ Eg) id S).
  - (* not born at the entry: rd_view m0 read it *)
    exfalso. pose proof (e_view E) as R. unfold rd_view in R. rewrite Hp, Hl in R.
    repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
    match type of R with match ?w with Vptr _ _ => _ | _ => _ end = _ => destruct w; try discriminate R end.
    repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
    destruct (rd_cut G m0) as [c|] eqn:C; [ | discriminate R ].
    unfold rd_cut in C. rewrite Eg, CM.load_eq in C. apply zu_inv in C as (C & _). exact (V (load_valid _ _ _ _ _ C)).
Qed.

(* the surfaces *)
Lemma k_surf : exists P, (forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z)
  /\ (forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd ->
        Mem.load Mint32 m0 bp z = Some hd /\ forall s, on_list m hd s -> on_list m0 hd s /\ exists o, s = Vptr P o /\ Mem.valid_block m0 P).
Proof.
  destruct (e_surf E) as (P & no & NP & H).
  assert (KP : forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z).
  { intros ch z V. apply k_ld; [ exact V | ]. intros i _ W. apply wb_sym in W as (id & S).
    pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. }
  exists P. split; [ exact KP | ]. intros id bp z hd I S L.
  rewrite k_ld in L by (first [ exact (gv _ _ S) | intros i _; destruct I as [<- | [<- | []]]; exact (wb_gl _ _ i S ltac:(vm_compute; reflexivity)) ]).
  split; [ exact L | ]. intros s O. destruct (H id bp z hd I S L) as (l & W & Fa). pose proof (swalk_rev P no m0 m KP _ _ _ _ W O) as O0.
  split; [ exact O0 | ]. destruct (proj1 (Forall_forall _ _) Fa s (swalk_on_list _ _ _ _ _ O0 _ _ W)) as (o & v & Es & Lo).
  exists o. split; [ exact Es | exact (load_valid _ _ _ _ _ Lo) ].
Qed.
Lemma k_at : forall P s o Q, (forall ch z, Mem.load ch m P z = Mem.load ch m0 P z) -> s = Vptr P o -> ds_at m0 Q s -> ds_at m Q s.
Proof.
  intros P s o Q K -> D b o' Eq N. injection Eq as <- <-. specialize (D P o eq_refl). unfold sobj, s16 in *. cbn [Mem.loadv] in *.
  rewrite K in N. destruct (D N) as (x1 & z1 & x2 & z2 & x3 & z3 & D'). exists x1, z1, x2, z2, x3, z3. rewrite !K. exact D'.
Qed.
Lemma k_fat : forall P s o, (forall ch z, Mem.load ch m P z = Mem.load ch m0 P z) -> s = Vptr P o -> fat_at m0 s -> fat_at m s.
Proof.
  intros P s o K -> D b o' Eq N. injection Eq as <- <-. specialize (D P o eq_refl). unfold sobj, s16 in *. cbn [Mem.loadv] in *.
  rewrite K in N. destruct (D N) as (x1 & z1 & x2 & z2 & x3 & z3 & ny & D'). exists x1, z1, x2, z2, x3, z3, ny. rewrite !K. exact D'.
Qed.
Lemma k_ds : ds G m.
Proof.
  destruct k_surf as (P & KP & H). destruct (e_ds E) as (D1 & D2). split.
  - intros s (hd & (id & bp & o & I & S & L) & O). cbn [Mem.loadv] in L. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
    apply (k_at P s os _ (fun ch z => KP ch z V) Es). apply D1. exists hd. split; [ | exact O0 ]. exists id, bp, o. split; [ exact I | split; [ exact S | exact L0 ] ].
  - intros s (hd & (id & bp & o & I & S & L) & O). cbn [Mem.loadv] in L. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
    apply (k_fat P s os (fun ch z => KP ch z V) Es). apply D2. exists hd. split; [ | exact O0 ]. exists id, bp, o. split; [ exact I | split; [ exact S | exact L0 ] ].
Qed.
Lemma k_off : forall k, off_box G pool m0 k -> off_box G pool m k.
Proof.
  intros k D s (hd & (id & bp & o & I & S & L) & O) So. destruct k_surf as (P & KP & H). cbn [Mem.loadv] in L.
  destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
  apply (k_at P s os _ (fun ch z => KP ch z V) Es). apply D.
  - exists hd. split; [ | exact O0 ]. exists id, bp, o. split; [ exact I | split; [ exact S | exact L0 ] ].
  - subst s. unfold sobj in *. cbn [Mem.loadv] in *. rewrite KP in So by exact V. exact So.
Qed.
(* a first floor known at a point stays *)
Lemma k_top : forall X Z f Ys cell, FloorTop.ctop X Z f Ys cell G m0 -> FloorTop.ctop X Z f Ys cell G m.
Proof.
  intros X Z f Ys cell Tp. destruct Tp as (bp & hd & S & L & T). destruct (e_surf E) as (P & no & NP & H). destruct (H _ bp _ hd (or_introl eq_refl) S L) as (l & W & Fa).
    assert (V : Mem.valid_block m0 P).
    { assert (H0 : exists s, on_list m0 hd s) by (inversion T; subst; eexists; eapply ol_here; eassumption). destruct H0 as (s & O0).
      destruct (proj1 (Forall_forall _ _) Fa s (swalk_on_list _ _ _ _ _ O0 _ _ W)) as (o & v & Es & Lo). exact (load_valid _ _ _ _ _ Lo). }
    assert (KP : forall ch z, Mem.load ch m P z = Mem.load ch m0 P z).
    { intros ch z. apply k_ld; [ exact V | ]. intros i _ Wi. apply wb_sym in Wi as (id & Si). pose proof (Genv.genv_symb_range _ _ Si) as R. unfold Plt, Ple in *. lia. }
    exists bp, hd. split; [ exact S | split ].
    + rewrite k_ld by (first [ exact (gv _ _ S) | intros i _; exact (wb_gl _ _ i S ltac:(vm_compute; reflexivity)) ]). exact L.
    + refine (FloorTop.topl_keep _ _ _ _ m0 m P no (fun ch z _ => KP ch z) hd T _ l W _). refine (Forall_impl _ _ Fa). intros s (o & v & Es & _). exists o. split; [ exact Es | ].
      intros ch d _ _. cbn [Mem.loadv]. exact (KP ch _).
Qed.
Lemma k_geo : BuddyGeo.geo G m.
Proof.
  destruct k_surf as (P & KP & H). destruct (e_geo E) as (W & Fl & Tp). split; [ | split ].
  - intros hd s x y z r (id & bp & I & S & L) O A Fy Fr Hr b o Es. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es' & V).
    destruct (W hd s x y z r (ex_intro _ id (ex_intro _ bp (conj I (conj S L0)))) O0 A Fy Fr Hr b o Es) as (R & w & Rw & J).
    split; [ exact R | ]. exists w. split; [ | exact J ]. assert (b = P) as -> by congruence. unfold WallOff.rd_wf in *. rewrite !CM.load_eq in *. rewrite !(fun ch z => KP ch z V). exact Rw.
  - intros hd s (id & bp & zz & xx & I & S & Rz & Rx & L) O h Hh. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & -> & V).
    destruct (Fl hd _ (ex_intro _ id (ex_intro _ bp (ex_intro _ zz (ex_intro _ xx (conj I (conj S (conj Rz (conj Rx L0)))))))) O0 h) as (b & o' & nx & nz & Eq & D).
    { unfold ffl_hit in *. cbn [Mem.loadv] in *. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
      destruct Hh as (Eh & Hh). injection Eh as <- <-. rewrite !(fun ch z => KP ch z V) in Hh.
      repeat (match goal with |- exists _, _ => eexists end). split; [ reflexivity | exact Hh ]. }
    exists b, o', nx, nz. split; [ exact Eq | ]. injection Eq as <- <-. cbn [Mem.loadv] in *. rewrite !(fun ch z => KP ch z V). exact D.
  - exact (k_top _ _ _ _ _ Tp).
Qed.
Lemma k_sin : sine_ok G m.
Proof. apply (sine_keep G WB m0 m F); [ | exact (e_sin E) ]. intros b z S. exact (wb_gl _ b z S ltac:(vm_compute; reflexivity)). Qed.
Lemma k_env : GeoVals.env_null G m.
Proof.
  intros b S. rewrite k_ld; [ exact (e_env E b S) | exact (gv _ _ S) | intros i _; exact (wb_gl _ b i S ltac:(vm_compute; reflexivity)) ].
Qed.
Lemma k_near : forall j, 0 <= j < NSLOT -> j <> k0 -> lid_near m0 j -> lid_near m j.
Proof.
  intros j Hj N ((b & S & L) & x & y & z & X & Y & Z0 & R).
  assert (K : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (j * OSZ + d) = Mem.load ch m0 pool (j * OSZ + d))
    by (intros ch d D1 D2; rewrite <- !CM.load_eq; exact (k_sl ch j d Hj D1 D2 (or_introl N))).
  split; [ exists b; split; [ exact S | rewrite K by (cbn; unfold O_BHV; lia); exact L ] | ].
  exists x, y, z. unfold ldfl in *. rewrite !K by (cbn; lia). auto.
Qed.
End KEPT.

(* ---- 3. the buddy's cells ---- *)
Definition budc (m : mem) (b : bud) : Prop :=
  Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr (b_a b))) /\ Mem.load Mint32 m pool (oo + 256) = Some (Vint (Int.repr (b_s b)))
  /\ Mem.load Mint32 m pool (oo + 308) = Some (Vint (Int.repr (b_i b))) /\ Mem.load Mint32 m pool (oo + 252) = Some (Vint (Int.repr (b_r b)))
  /\ Mem.load Mfloat32 m pool (oo + 160) = Some (Vsingle (b_x b)) /\ Mem.load Mfloat32 m pool (oo + 168) = Some (Vsingle (b_z b))
  /\ Mem.load Mfloat32 m pool (oo + 184) = Some (Vsingle (b_v b)) /\ Mem.load Mfloat32 m pool (oo + 504) = Some (Vsingle (b_h b))
  /\ -2147483648 <= b_a b <= 2147483647 /\ -2147483648 <= b_s b <= 2147483647 /\ 0 <= b_i b <= 4294967295 /\ -2147483648 <= b_r b <= 2147483647.
Lemma bud_iff : forall m b, rd_bud m pool k0 = Some b <-> budc m b.
Proof.
  intros m b. unfold rd_bud, budc. cbv zeta. rewrite !CM.load_eq.
  change O_ACTION with 332. change O_BSTAT with 256. change O_INTST with 308. change O_BROLE with 252. change O_POSX with 160. change O_POSZ with 168.
  change O_FVEL with 184. change O_HRAD with 504. split.
  - intros H. repeat match type of H with match ?f ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct (f A) eqn:E; [ first [ apply zs_inv in E as (E & ?) | apply zu_inv in E as (E & ?) | apply fs_inv in E ] | discriminate H ] end.
    injection H as <-. cbn [b_a b_s b_i b_r b_x b_z b_v b_h]. repeat (split; [ assumption | ]). assumption.
  - intros (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & R1 & R2 & R3 & R4). rewrite L1, L2, L3, L4, L5, L6, L7, L8.
    rewrite !zs_of, zu_of by assumption. cbn [fs]. destruct b. reflexivity.
Qed.

(* ---- 4. THE STATE ---- *)
(* the script engine's cells are those of mV: a native's run keeps them, a
   word of the script gives a new mV (st_gen) *)
Definition vcells (mV m : mem) : Prop := (forall ch z, oo + 460 <= z -> z + size_chunk ch <= oo + 502 -> Mem.load ch m pool z = Mem.load ch mV pool z)
  /\ forall ch b z, Genv.find_symbol G behavior_script._gCurBhvCommand = Some b -> Mem.load ch m b z = Mem.load ch mV b z.
(* his interact type and subtype are those of mV *)
Definition tcells (mV m : mem) : Prop := forall ch z, oo + 304 <= z /\ z + size_chunk ch <= oo + 308 \/ oo + 400 <= z /\ z + size_chunk ch <= oo + 404 ->
  Mem.load ch m pool z = Mem.load ch mV pool z.
(* Mario's state is written only by a talk: from waiting or reading, and then he reads *)
Definition tmv (m : mem) : Prop := exists x, Mem.load Mint16unsigned m bms 26 = Some (Vint x).   (* his actionTimer *)
Definition msr (m : mem) (act : Z) : Prop := (forall ch z, Mem.load ch m bms z = Mem.load ch m0 bms z)
  \/ (v_act v0 = A_WAIT \/ v_act v0 = A_READ) /\ act = A_READ
     /\ (Mem.load Mint32 m bms 128 = Mem.load Mint32 m0 bms 128 \/ Mem.load Mint32 m bms 128 = Some (slot_v pool k0))
     /\ (tmv m0 -> tmv m).
Lemma msr_k : forall m m' act, (forall ch z, Mem.load ch m' bms z = Mem.load ch m bms z) -> msr m act -> msr m' act.
Proof. intros m m' act K [A | (A & B & C & D)]; [ left; intros ch z; rewrite K; apply A | right; unfold tmv; rewrite !K; exact (conj A (conj B (conj C D))) ]. Qed.
Record Stv (mV m : mem) (u : bool) (act st ob rc : Z) (b : bud) : Prop := {
  s_fr : fr WB m0 m;
  s_u : rd_unl G m = Some u;
  s_act : Mem.load Mint32 m bms 12 = Some (Vint (Int.repr act)) /\ 0 <= act <= 4294967295;
  s_st : Mem.load Mint16unsigned m bms 24 = Some (Vint (Int.repr st)) /\ 0 <= st <= 4294967295;
  s_ob : Mem.load Mint8unsigned m bob 0 = Some (Vint (Int.repr ob)) /\ 0 <= ob <= 4294967295;
  s_rc : Mem.load Mint8unsigned m brc 0 = Some (Vint (Int.repr rc)) /\ 0 <= rc <= 4294967295;
  s_bud : budc m b;
  s_plc : settled m pool oo;
  s_gfx : BuddyGeo.gfx_ok G m;
  s_vm : vcells mV m;
  s_ty : tcells mV m;
  s_ms : msr m act }.
Variable mV : mem.
Notation St := (Stv mV).

Lemma gl_ld : forall m ch id b z, Genv.find_symbol G id = Some b -> gl G m ch id z = Mem.load ch m b z.
Proof. intros m ch id b z S. unfold gl. rewrite S, CM.load_eq. reflexivity. Qed.

(* the one entry of ring 4 that runs the script is the buddy *)
Lemma one_bud : forall j, OW.all_some (map (rd_bud m0 pool) j) = Some [b0] -> In k0 j -> j = [k0].
Proof.
  intros [| a [| c r]] H I; [ destruct I | destruct I as [<- | []]; reflexivity | ]. exfalso. cbn [map OW.all_some] in H.
  destruct (rd_bud m0 pool a); [ | discriminate H ]. destruct (rd_bud m0 pool c); [ | discriminate H ].
  destruct (OW.all_some (map (rd_bud m0 pool) r)); discriminate H.
Qed.
Ltac nxt R := match type of R with match ?A with Some _ => _ | None => None end = Some _ =>
  let E := fresh "E" in destruct A eqn:E; [ | discriminate R ] end.

Theorem st_view : forall m u act st ob rc b, St m u act st ob rc b -> runs G pool m k0 BUDS = true -> rd_view G m = Some (vw v0 u act st ob rc b).
Proof.
  intros m u act st ob rc b [F Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb Pc Gx Vk] Rn.
  pose proof (e_view E) as R. pose proof (e_buds E) as B. destruct (e_mar E) as (km & Ik & Lk).
  pose proof (ring_rng pool la m0 rs 0 km (e_rings E) ltac:(unfold NLIST; lia) Ik) as Rkm.
  assert (Nk : km <> k0) by (intros ->; exact (nodup_concat_disj rs 0 4 k0 (e_nd E) ltac:(discriminate) Ik (e_in E))).
  unfold rd_view in R |- *. rewrite Hp, Hl in R |- *. rewrite Su.
  rewrite (gl_ld m Mint32 _ _ M_ACT Hms), (gl_ld m Mint16unsigned _ _ M_ST Hms). change M_ACT with 12. change M_ST with 24. rewrite Sa, Ss, !zu_of by assumption.
  rewrite (k_ms m F Mfloat32 M_PX), (k_ms m F Mfloat32 M_PZ) by discriminate.
  rewrite (k_gl m F Mint32 object_list_processor._gMarioObject 0) by (vm_compute; reflexivity).
  assert (GM : gl G m0 Mint32 object_list_processor._gMarioObject 0 = Some (slot_v pool km)) by (rewrite (gl_ld _ _ _ _ _ Hmo); exact Lk).
  rewrite GM in R |- *. unfold slot_v in R |- *.
  rewrite Ptrofs.unsigned_repr in R |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  rewrite (k_sl m F Mfloat32 km O_POSX Rkm), (k_sl m F Mfloat32 km O_POSZ Rkm) by (first [ left; exact Nk | discriminate ]).
  rewrite (k_gl m F Mint32 object_list_processor._gTimeStopState 0), (k_cut m F), (k_gl m F Mint16signed CA._gCutsceneTimer 0), (k_gl m F Mint16signed CA._sCutsceneShot 0) by (vm_compute; reflexivity).
  rewrite (gl_ld m Mint8unsigned CA._sObjectCutscene _ 0 Hob), (gl_ld m Mint8unsigned CA._gRecentCutscene _ 0 Hrc), So, Sr, !zu_of by assumption.
  rewrite !(k_rr m F Rn) by (unfold NLIST; lia).
  set (lk9 := filter (fun j => runs G pool m0 j LIDS) (nth 9 rs [])). set (lk4 := filter (fun j => runs G pool m0 j BUDS) (nth 4 rs [])).
  assert (R9 : ring_runs G m0 pool la 9 LIDS = Some lk9)
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings E) 9) by (unfold NLIST; lia); reflexivity).
  assert (R4 : ring_runs G m0 pool la 4 BUDS = Some lk4)
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings E) 4) by (unfold NLIST; lia); reflexivity).
  rewrite R9, R4 in R |- *. cbv beta iota in R |- *.
  assert (K9 : map (rd_lid m pool) lk9 = map (rd_lid m0 pool) lk9).
  { apply map_ext_in. intros j Ij. apply filter_In in Ij as (Ij & _).
    apply (k_lid m F); [ exact (ring_rng pool la m0 rs 9 j (e_rings E) ltac:(unfold NLIST; lia) Ij) | ].
    intros ->. exact (nodup_concat_disj rs 9 4 k0 (e_nd E) ltac:(discriminate) Ij (e_in E)). }
  rewrite K9.
  assert (I4 : In k0 lk4) by (apply filter_In; split; [ exact (e_in E) | exact (e_run E) ]).
  repeat nxt R. injection R as R. rewrite <- R in B. cbn [v_buds] in B.
  match goal with K : OW.all_some (map (rd_bud m0 pool) lk4) = Some _ |- _ => rewrite B in K; pose proof (one_bud _ K I4) as Elk end.
  rewrite Elk. cbn [map OW.all_some]. rewrite (proj2 (bud_iff m b) Sb). rewrite <- R. reflexivity.
Qed.

(* ---- 5. steps ---- *)
Lemma st_vb : forall m u act st ob rc b id bl, St m u act st ob rc b -> Genv.find_symbol G id = Some bl -> Mem.valid_block m bl.
Proof. intros m u act st ob rc b id bl T S. exact (fr_valid _ _ _ _ (s_fr _ _ _ _ _ _ _ _ T) (gv _ _ S)). Qed.
Lemma gl_eq : forall (F : reg) m m' ch id z b, fr F m m' -> Genv.find_symbol G id = Some b -> Mem.valid_block m b -> (forall i, z <= i < z + size_chunk ch -> ~ F b i) ->
  gl G m' ch id z = gl G m ch id z.
Proof. intros F m m' ch id z b Fr S V N. rewrite !(gl_ld _ _ _ _ _ S). exact (fr_load F m m' ch b z Fr V N). Qed.
Lemma unl_eq : forall (F : reg) m m' , fr F m m' -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) ->
  (forall id b z, In id [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer] -> Genv.find_symbol G id = Some b -> ~ F b z) ->
  rd_unl G m' = rd_unl G m.
Proof.
  intros F m m' Fr V N. assert (K : forall ch id z, In id [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer] -> gl G m' ch id z = gl G m ch id z).
  { intros ch id z I. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | unfold gl; rewrite S; reflexivity ].
    apply (gl_eq F m m' ch id z b Fr S (V _ _ S)). intros i _. exact (N id b i I S). }
  unfold rd_unl. rewrite (K _ save_file._gCurrSaveFileNum), (K _ save_file._gCurrCourseNum) by (cbn [In]; auto).
  destruct (zs (gl G m Mint16signed save_file._gCurrSaveFileNum 0)); [ | reflexivity ].
  destruct (zs (gl G m Mint16signed save_file._gCurrCourseNum 0)); [ | reflexivity ]. rewrite K by (cbn [In]; auto). reflexivity.
Qed.
Lemma wb_wq0 : forall b z, WQ b z -> Mem.valid_block m0 b.
Proof. intros b z W. apply wq_wb, wb_sym in W as (id & S). exact (gv _ _ S). Qed.
Lemma nq : forall id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: BQ) = false -> ~ WQ b z.
Proof.
  intros id b z S N W. cbn [existsb] in N. apply orb_false_elim in N as (N1 & N2). apply Pos.eqb_neq in N1.
  destruct W as [(-> & _) | W]; [ exact (sne _ _ _ _ S Hp N1 eq_refl) | exact (UnloadObj.gblk_not G BQ id b S N2 W) ].
Qed.
Lemma bud_eq : forall m m' b, (forall ch d, (forall x, d <= x < d + size_chunk ch -> rdc x) -> Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)) ->
  budc m b -> budc m' b.
Proof.
  intros m m' b K (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & R). unfold budc.
  rewrite !K by (unfold rdc; cbn [size_chunk]; intros; lia). repeat (split; [ assumption | ]). exact R.
Qed.

Lemma plc_eq : forall m m', (forall ch d, (forall x, d <= x < d + size_chunk ch -> rdc x) -> Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)) ->
  settled m pool oo -> settled m' pool oo.
Proof.
  intros m m' K ((y & v & L1 & L2 & Y) & L3 & L4 & L5 & Lr & f & L6 & Fz). unfold settled, ldfl, LidPlace.bstill. rewrite !(K Mfloat32 228), !(K Mfloat32 368), !(K Mfloat32 508), !(K Mfloat32 504) by (unfold rdc; cbn [size_chunk]; intros; lia).
  split; [ | repeat (split; [ assumption | ]); exists f; split; [ rewrite K by (unfold rdc; cbn [size_chunk]; intros; lia); exact L6 | exact Fz ] ].
  exists y, v. rewrite !K by (unfold rdc; cbn [size_chunk]; intros; lia). auto.
Qed.

Lemma gfx_eq : forall (F : reg) m m', fr F m m' -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) ->
  (forall b z, Genv.find_symbol G memory._gGfxPoolEnd = Some b -> ~ F b z) -> BuddyGeo.gfx_ok G m -> BuddyGeo.gfx_ok G m'.
Proof.
  intros F m m' Fr V N (bpe & bg & o & S1 & S2 & L). exists bpe, bg, o. split; [ exact S1 | split; [ exact S2 | ] ].
  rewrite (fr_load F m m' _ _ _ Fr (V _ _ S1) (fun i _ => N bpe i S1)). exact L.
Qed.
Lemma vc_fr : forall (F : reg) m m', fr F m m' -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) ->
  (forall z, F pool z -> ~ oo + 460 <= z < oo + 502) -> (forall b z, Genv.find_symbol G behavior_script._gCurBhvCommand = Some b -> ~ F b z) -> vcells mV m -> vcells mV m'.
Proof.
  intros F m m' Fr V N1 N2 (K1 & K2). split.
  - intros ch z A B. rewrite <- (K1 ch z A B). apply (fr_load F m m' ch _ _ Fr (V _ _ Hp)). intros i Hi W. exact (N1 _ W ltac:(lia)).
  - intros ch b z S. rewrite <- (K2 ch b z S). exact (fr_load F m m' ch _ _ Fr (V _ _ S) (fun i _ => N2 b i S)).
Qed.
Lemma tc_fr : forall (F : reg) m m', fr F m m' -> Mem.valid_block m pool ->
  (forall z, F pool z -> ~ oo + 304 <= z < oo + 308 /\ ~ oo + 400 <= z < oo + 404) -> tcells mV m -> tcells mV m'.
Proof.
  intros F m m' Fr V N K ch z A. rewrite <- (K ch z A). apply (fr_load F m m' ch _ _ Fr V). intros i Hi W. destruct (N _ W). lia.
Qed.
Lemma own_ty : forall d z, ownb d -> z = oo + d -> ~ oo + 304 <= z < oo + 308 /\ ~ oo + 400 <= z < oo + 404.
Proof. unfold ownb. intros. lia. Qed.
Lemma own_off : forall d z, ownb d -> z = oo + d -> ~ oo + 460 <= z < oo + 502.
Proof. unfold ownb. intros. lia. Qed.
(* the script engine's own cells *)
Definition WS : reg := fun b z => (b = pool /\ oo + 460 <= z < oo + 502) \/ LsContract.gblk G [behavior_script._gCurBhvCommand] b.
(* a step off everything H reads; it may be the script engine's *)
Lemma st_gen : forall mV' m m' u act st ob rc b, St m u act st ob rc b -> fr (fun bl z => WQ bl z \/ WS bl z) m m' -> vcells mV' m' -> tcells mV' m' -> Stv mV' m' u act st ob rc b.
Proof.
  intros mV' m m' u act st ob rc b T Fr Vk' Ty'. pose proof (fun id bl => st_vb m u act st ob rc b id bl T) as V.
  destruct T as [F Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb Pc Gx _ _ Mr].
  assert (nqs : forall id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: behavior_script._gCurBhvCommand :: BQ) = false -> ~ (WQ bl z \/ WS bl z)).
  { intros id bl z S N. cbn [existsb] in N. apply orb_false_elim in N as (N1 & N). apply orb_false_elim in N as (N2 & N3).
    intros [W | [(-> & _) | W]].
    - apply (nq id bl z S); [ | exact W ]. cbn [existsb]. rewrite N1. exact N3.
    - apply Pos.eqb_neq in N1. exact (sne _ _ _ _ S Hp N1 eq_refl).
    - apply (UnloadObj.gblk_not G [behavior_script._gCurBhvCommand] id bl S); [ cbn [existsb]; rewrite N2; reflexivity | exact W ]. }
  assert (K : forall ch id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: behavior_script._gCurBhvCommand :: BQ) = false ->
    Mem.load ch m' bl z = Mem.load ch m bl z) by (intros ch id bl z S N; exact (fr_load _ m m' ch bl z Fr (V _ _ S) (fun i _ => nqs id bl i S N))).
  assert (KD : forall ch d, (forall x, d <= x < d + size_chunk ch -> rdc x) -> Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)).
  { intros ch d R. apply (fr_load _ m m' ch _ _ Fr (V _ _ Hp)). intros i Hi [[(_ & d' & _ & N & Eq) | W] | [(_ & Q) | W]].
    + apply N. replace d' with (i - oo) by lia. apply R. lia.
    + exact (proj1 pool_nq W).
    + pose proof (R (i - oo) ltac:(lia)) as R1. unfold rdc in R1. lia.
    + exact (UnloadObj.gblk_not G [behavior_script._gCurBhvCommand] _ _ Hp ltac:(vm_compute; reflexivity) W). }
  constructor.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact Fr ]. intros bl z _ [W | [(-> & Q) | (id & [<- | []] & S)]]; [ exact (wq_wb bl z W) | left | right; right; left ].
    + split; [ reflexivity | exists (z - oo); split; [ right; lia | lia ] ].
    + exists behavior_script._gCurBhvCommand. split; [ left; reflexivity | exact S ].
  - rewrite (unl_eq _ m m' Fr V); [ exact Su | ]. intros id bl z I S. apply (nqs id bl z S). destruct I as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact Sa | exact Ra ].
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact Ss | exact Rs ].
  - split; [ rewrite (K _ _ _ _ Hob) by (vm_compute; reflexivity); exact So | exact Ro ].
  - split; [ rewrite (K _ _ _ _ Hrc) by (vm_compute; reflexivity); exact Sr | exact Rr ].
  - apply (bud_eq m m'); [ | exact Sb ]. exact KD.
  - apply (plc_eq m m'); [ | exact Pc ]. exact KD.
  - apply (gfx_eq _ m m' Fr V); [ | exact Gx ]. intros bl z S. apply (nqs _ bl z S). vm_compute. reflexivity.
  - exact Vk'.
  - exact Ty'.
  - refine (msr_k m m' act _ Mr). intros ch z. exact (K ch _ _ z Hms ltac:(vm_compute; reflexivity)).
Qed.
Lemma st_quiet : forall m m' u act st ob rc b, St m u act st ob rc b -> fr WQ m m' -> St m' u act st ob rc b.
Proof.
  intros m m' u act st ob rc b T Fr. apply (st_gen mV m m' _ _ _ _ _ _ T); [ eapply fr_impl; [ | exact Fr ]; intros bl z _ W; left; exact W | | ].
  apply (vc_fr WQ m m' Fr (fun id bl => st_vb m u act st ob rc b id bl T)); [ | | exact (s_vm _ _ _ _ _ _ _ _ T) ].
  - intros z [(_ & d & O & _ & Eq) | W]; [ exact (own_off d z O Eq) | destruct (proj1 pool_nq W) ].
  - intros bl z S. apply (nq _ bl z S). vm_compute. reflexivity.
  - apply (tc_fr WQ m m' Fr (st_vb m u act st ob rc b _ _ T Hp)); [ | exact (s_ty _ _ _ _ _ _ _ _ T) ].
    intros z [(_ & d & O & _ & Eq) | W]; [ exact (own_ty d z O Eq) | destruct (proj1 pool_nq W) ].
Qed.
(* a step in his own slot *)
Lemma st_own : forall m m' u act st ob rc b b', St m u act st ob rc b -> fr (fun bl z => bl = pool /\ exists d, ownb d /\ z = oo + d) m m' -> budc m' b' -> settled m' pool oo -> St m' u act st ob rc b'.
Proof.
  intros m m' u act st ob rc b b' T Fr Sb' Pc'. pose proof (fun id bl => st_vb m u act st ob rc b id bl T) as V.
  destruct T as [F Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb Pc Gx Vk Ty Mr].
  assert (K : forall ch id bl z, Genv.find_symbol G id = Some bl -> id <> object_list_processor._gObjectPool -> Mem.load ch m' bl z = Mem.load ch m bl z)
    by (intros ch id bl z S N; exact (fr_load _ m m' ch bl z Fr (V _ _ S) (fun i _ W => sne _ _ _ _ S Hp N (proj1 W)))).
  constructor.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact Fr ]. intros bl z _ (W & d & O & Eq). left. split; [ exact W | exists d; split; [ left; exact O | exact Eq ] ].
  - rewrite (unl_eq _ m m' Fr V); [ exact Su | ]. intros id bl z I S (W & _). apply (sne _ _ _ _ S Hp); [ | exact W ]. destruct I as [<- | [<- | [<- | []]]]; RenderAnim.neq.
  - split; [ rewrite (K _ _ _ _ Hms) by RenderAnim.neq; exact Sa | exact Ra ].
  - split; [ rewrite (K _ _ _ _ Hms) by RenderAnim.neq; exact Ss | exact Rs ].
  - split; [ rewrite (K _ _ _ _ Hob) by RenderAnim.neq; exact So | exact Ro ].
  - split; [ rewrite (K _ _ _ _ Hrc) by RenderAnim.neq; exact Sr | exact Rr ].
  - exact Sb'.
  - exact Pc'.
  - apply (gfx_eq _ m m' Fr V); [ | exact Gx ]. intros bl z S (W & _). apply (sne _ _ _ _ S Hp); [ RenderAnim.neq | exact W ].
  - apply (vc_fr _ m m' Fr V); [ | | exact Vk ].
    + intros z (_ & d & O & Eq). exact (own_off d z O Eq).
    + intros bl z S (W & _). apply (sne _ _ _ _ S Hp); [ RenderAnim.neq | exact W ].
  - apply (tc_fr _ m m' Fr (V _ _ Hp)); [ | exact Ty ]. intros z (_ & d & O & Eq). exact (own_ty d z O Eq).
  - refine (msr_k m m' act _ Mr). intros ch z. exact (K ch _ _ z Hms ltac:(RenderAnim.neq)).
Qed.
(* a step in his own slot, in what H does not read, and in the graphics pool's end pointer *)
Definition WO : reg := fun bl z => (bl = pool /\ exists d, ownb d /\ z = oo + d) \/ LsContract.gblk G (memory._gGfxPoolEnd :: BQ) bl.
Lemma st_wide : forall m m' u act st ob rc b b', St m u act st ob rc b -> fr WO m m' -> budc m' b' -> settled m' pool oo -> BuddyGeo.gfx_ok G m' -> St m' u act st ob rc b'.
Proof.
  intros m m' u act st ob rc b b' T Fr Sb' Pc' Gx'. pose proof (fun id bl => st_vb m u act st ob rc b id bl T) as V.
  destruct T as [F Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb Pc Gx Vk Ty Mr].
  assert (N : forall id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: memory._gGfxPoolEnd :: BQ) = false -> ~ WO bl z).
  { intros id bl z S X W. cbn [existsb] in X. apply orb_false_elim in X as (X1 & X2). apply Pos.eqb_neq in X1.
    destruct W as [(-> & _) | W]; [ exact (sne _ _ _ _ S Hp X1 eq_refl) | exact (UnloadObj.gblk_not G (memory._gGfxPoolEnd :: BQ) id bl S X2 W) ]. }
  assert (K : forall ch id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: memory._gGfxPoolEnd :: BQ) = false ->
    Mem.load ch m' bl z = Mem.load ch m bl z) by (intros ch id bl z S X; exact (fr_load WO m m' ch bl z Fr (V _ _ S) (fun i _ => N id bl i S X))).
  constructor.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact Fr ]. intros bl z _ [(W & d & O & Eq) | (id & [<- | I] & S)]; [ left; split; [ exact W | exists d; split; [ left; exact O | exact Eq ] ] | right; right; left | right; left ].
    + exists memory._gGfxPoolEnd. split; [ unfold BV; cbn [In]; auto 7 | exact S ].
    + exists id. split; assumption.
  - rewrite (unl_eq WO m m' Fr V); [ exact Su | ]. intros id bl z I S. apply (N id bl z S). destruct I as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact Sa | exact Ra ].
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact Ss | exact Rs ].
  - split; [ rewrite (K _ _ _ _ Hob) by (vm_compute; reflexivity); exact So | exact Ro ].
  - split; [ rewrite (K _ _ _ _ Hrc) by (vm_compute; reflexivity); exact Sr | exact Rr ].
  - exact Sb'.
  - exact Pc'.
  - exact Gx'.
  - apply (vc_fr WO m m' Fr V); [ | | exact Vk ].
    + intros z [(_ & d & O & Eq) | W]; [ exact (own_off d z O Eq) | ]. destruct (UnloadObj.gblk_not G (memory._gGfxPoolEnd :: BQ) _ _ Hp ltac:(vm_compute; reflexivity) W).
    + intros bl z S. apply (N _ bl z S). vm_compute. reflexivity.
  - apply (tc_fr WO m m' Fr (V _ _ Hp)); [ | exact Ty ]. intros z [(_ & d & O & Eq) | W]; [ exact (own_ty d z O Eq) | ].
    destruct (UnloadObj.gblk_not G (memory._gGfxPoolEnd :: BQ) _ _ Hp ltac:(vm_compute; reflexivity) W).
  - refine (msr_k m m' act _ Mr). intros ch z. exact (K ch _ _ z Hms ltac:(vm_compute; reflexivity)).
Qed.
Lemma own_store : forall m ch d v m', Mem.store ch m pool (oo + d) v = Some m' -> (forall x, d <= x < d + size_chunk ch -> ownb x) ->
  fr (fun bl z => bl = pool /\ exists d, ownb d /\ z = oo + d) m m'.
Proof. intros m ch d v m' S O. apply (fr_store _ _ _ _ _ _ _ S). intros i Hi. split; [ reflexivity | ]. exists (i - oo). split; [ apply O; lia | lia ]. Qed.

Ltac cells S := unfold budc in *; cbn [bb b_a b_s b_i b_r b_x b_z b_v b_h];
  match goal with H : _ /\ _ |- _ => destruct H as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & R1 & R2 & R3 & R4) end;
  repeat split; try assumption; try lia;
  first [ rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia); assumption
        | rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity ].
Ltac plcs S T := match goal with |- settled _ _ _ => idtac end; destruct (s_plc _ _ _ _ _ _ _ _ T) as ((y & v & P1 & P2 & Y) & P3 & P4 & P5 & Pr & f & P6 & Fz); unfold settled, ldfl, LidPlace.bstill in *;
  split; [ exists y, v; split; [ | split; [ | exact Y ] ] | split; [ | split; [ | split; [ | split; [ | exists f; split; [ | exact Fz ] ] ] ] ] ];
  rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia); assumption.
Lemma oo_rng : 0 <= oo /\ oo + 608 <= 4294967295.
Proof. pose proof k0r. unfold NSLOT, OSZ in *. lia. Qed.
Notation CEL := (cel oo).

Lemma st_a : forall m u act st ob rc b x m', St m u act st ob rc b -> 0 <= x <= 3 ->
  Mem.store Mint32 m pool (CEL 49) (Vint (Int.repr x)) = Some m' -> St m' u act st ob rc (bb b x (b_s b) (b_i b)).
Proof.
  intros m u act st ob rc b x m' T Hx S. unfold cel in S. replace (oo + 136 + 4 * 49) with (oo + 332) in S by lia.
  apply (st_own m m' _ _ _ _ _ b _ T); [ apply (own_store _ _ _ _ _ S); unfold ownb; cbn [size_chunk]; intros; lia | | plcs S T ]. pose proof (s_bud _ _ _ _ _ _ _ _ T) as B. cells S.
Qed.
Lemma st_s1 : forall m u act st ob rc b x m', St m u act st ob rc b -> 0 <= x <= 3 ->
  Mem.store Mint32 m pool (CEL 30) (Vint (Int.repr x)) = Some m' -> St m' u act st ob rc (bb b (b_a b) x (b_i b)).
Proof.
  intros m u act st ob rc b x m' T Hx S. unfold cel in S. replace (oo + 136 + 4 * 30) with (oo + 256) in S by lia.
  apply (st_own m m' _ _ _ _ _ b _ T); [ apply (own_store _ _ _ _ _ S); unfold ownb; cbn [size_chunk]; intros; lia | | plcs S T ]. pose proof (s_bud _ _ _ _ _ _ _ _ T) as B. cells S.
Qed.
Lemma st_i : forall m u act st ob rc b m', St m u act st ob rc b ->
  Mem.store Mint32 m pool (CEL 43) (Vint (Int.repr 0)) = Some m' -> St m' u act st ob rc (bb b (b_a b) (b_s b) 0).
Proof.
  intros m u act st ob rc b m' T S. unfold cel in S. replace (oo + 136 + 4 * 43) with (oo + 308) in S by lia.
  apply (st_own m m' _ _ _ _ _ b _ T); [ apply (own_store _ _ _ _ _ S); unfold ownb; cbn [size_chunk]; intros; lia | | plcs S T ]. pose proof (s_bud _ _ _ _ _ _ _ _ T) as B. cells S.
Qed.
Lemma st_store : forall m u act st ob rc b ch d v m', St m u act st ob rc b -> (forall x, d <= x < d + size_chunk ch -> ownb x /\ ~ rdc x) ->
  Mem.store ch m pool (oo + d) v = Some m' -> St m' u act st ob rc b.
Proof.
  intros m u act st ob rc b ch d v m' T H S. apply (st_quiet m m' _ _ _ _ _ _ T). apply (fr_store _ _ _ _ _ _ _ S). intros i Hi.
  left. split; [ reflexivity | ]. exists (i - oo). destruct (H (i - oo) ltac:(lia)) as (H1 & H2). split; [ exact H1 | split; [ exact H2 | lia ] ].
Qed.
Lemma st_o : forall m u act st ob rc b ch j v m', St m u act st ob rc b -> In j [16; 28; 32; 33; 34] -> size_chunk ch = 4 ->
  Mem.store ch m pool (CEL j) v = Some m' -> St m' u act st ob rc b.
Proof.
  intros m u act st ob rc b ch j v m' T I Z S. unfold cel in S. replace (oo + 136 + 4 * j) with (oo + (136 + 4 * j)) in S by lia.
  refine (st_store _ _ _ _ _ _ _ _ _ _ _ T _ S). rewrite Z. unfold ownb, rdc. repeat (destruct I as [<- | I]; [ intros; lia | ]). destruct I.
Qed.
Lemma st_f : forall m u act st ob rc b v m', St m u act st ob rc b ->
  Mem.store Mint16signed m pool (oo + 116) v = Some m' -> St m' u act st ob rc b.
Proof. intros m u act st ob rc b v m' T S. refine (st_store _ _ _ _ _ _ _ _ _ _ _ T _ S). unfold ownb, rdc. cbn [size_chunk]. intros; lia. Qed.
(* a step in a block the entry did not have (a local variable) *)
Lemma st_loc : forall lb m2 mf u' act' st' ob' rc' b', ~ Mem.valid_block m0 lb -> St m2 u' act' st' ob' rc' b' -> fr (fun bl _ => bl = lb) m2 mf -> St mf u' act' st' ob' rc' b'.
Proof.
  intros lb m2 mf u' act' st' ob' rc' b' N0 T Fr.
    pose proof (fun id bl => st_vb m2 _ _ _ _ _ _ id bl T) as V.
    assert (NG : forall id bl, Genv.find_symbol G id = Some bl -> bl <> lb) by (intros id bl S ->; exact (N0 (gv _ _ S))).
    assert (K : forall ch id bl z, Genv.find_symbol G id = Some bl -> Mem.load ch mf bl z = Mem.load ch m2 bl z)
      by (intros ch id bl z S; exact (fr_load _ m2 mf ch bl z Fr (V _ _ S) (fun i _ => NG _ _ S))).
    destruct T as [F0 Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb Pc Gx Vk Ty Mr]. constructor.
    + destruct F0 as (N1 & U1). destruct Fr as (N2 & U2). split; [ eapply Ple_trans; eassumption | ].
      eapply Mem.unchanged_on_trans; [ exact U1 | ]. eapply Mem.unchanged_on_implies; [ exact U2 | ].
      intros bl z (Vb & _) _. split; [ unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption | intros ->; exact (N0 Vb) ].
    + rewrite (unl_eq _ m2 mf Fr V); [ exact Su | ]. intros id bl z _ S. exact (NG _ _ S).
    + split; [ rewrite (K _ _ _ _ Hms); exact Sa | exact Ra ].
    + split; [ rewrite (K _ _ _ _ Hms); exact Ss | exact Rs ].
    + split; [ rewrite (K _ _ _ _ Hob); exact So | exact Ro ].
    + split; [ rewrite (K _ _ _ _ Hrc); exact Sr | exact Rr ].
  + apply (bud_eq m2 mf); [ | exact Sb ]. intros ch d _. exact (K _ _ _ _ Hp).
  + apply (plc_eq m2 mf); [ | exact Pc ]. intros ch d _. exact (K _ _ _ _ Hp).
  + apply (gfx_eq _ m2 mf Fr V); [ | exact Gx ]. intros bl z S. exact (NG _ _ S).
  + apply (vc_fr _ m2 mf Fr V); [ intros z W; destruct (NG _ _ Hp W) | intros bl z S; exact (NG _ _ S) | exact Vk ].
  + apply (tc_fr _ m2 mf Fr (V _ _ Hp)); [ intros z W; destruct (NG _ _ Hp W) | exact Ty ].
  + refine (msr_k m2 mf act' _ Mr). intros ch z. exact (K ch _ _ z Hms).
Qed.

Lemma st_l : forall m m1 lb u act st ob rc b, St m u act st ob rc b -> Mem.alloc m 0 4 = (m1, lb) ->
  St m1 u act st ob rc b /\ forall m2 mf u act st ob rc b, St m2 u act st ob rc b -> Mem.free m2 lb 0 4 = Some mf -> St mf u act st ob rc b.
Proof.
  intros m m1 lb u act st ob rc b T A. split.
  - apply (st_quiet m m1 _ _ _ _ _ _ T). split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A) ].
  - assert (N0 : ~ Mem.valid_block m0 lb).
    { intros V. exact (Mem.fresh_block_alloc _ _ _ _ _ A (fr_valid _ _ _ _ (s_fr _ _ _ _ _ _ _ _ T) V)). }
    clear T A. intros m2 mf u' act' st' ob' rc' b' T F.
    assert (Fr : fr (fun bl _ => bl = lb) m2 mf).
    { split; [ rewrite (Mem.nextblock_free _ _ _ _ _ F); apply Ple_refl | ].
      eapply Mem.free_unchanged_on; [ exact F | ]. intros i _ (_ & N). exact (N eq_refl). }
    exact (st_loc lb m2 mf _ _ _ _ _ _ N0 T Fr).
Qed.
Lemma st_rd : forall m u act st ob rc b, St m u act st ob rc b ->
  Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) /\ Mem.load Mint32 m pool (CEL 49) = Some (Vint (Int.repr (b_a b)))
  /\ Mem.load Mint32 m pool (CEL 30) = Some (Vint (Int.repr (b_s b))) /\ Mem.load Mint32 m pool (CEL 43) = Some (Vint (Int.repr (b_i b)))
  /\ Mem.load Mint32 m pool (CEL 29) = Some (Vint (Int.repr (b_r b))).
Proof.
  intros m u act st ob rc b T. destruct (s_bud _ _ _ _ _ _ _ _ T) as (L1 & L2 & L3 & L4 & _). unfold cel.
  replace (oo + 136 + 4 * 49) with (oo + 332) by lia. replace (oo + 136 + 4 * 30) with (oo + 256) by lia.
  replace (oo + 136 + 4 * 43) with (oo + 308) by lia. replace (oo + 136 + 4 * 29) with (oo + 252) by lia.
  split; [ | auto ]. rewrite (k_ld m (s_fr _ _ _ _ _ _ _ _ T)); [ exact (e_cur E) | exact (gv _ _ Hco) | intros i _; exact (wb_gl _ _ i Hco ltac:(vm_compute; reflexivity)) ].
Qed.
Lemma st_rng : forall m u act st ob rc b, St m u act st ob rc b ->
  -2147483648 <= b_s b <= 2147483647 /\ 0 <= b_i b <= 4294967295 /\ -2147483648 <= b_r b <= 2147483647.
Proof. intros m u act st ob rc b T. destruct (s_bud _ _ _ _ _ _ _ _ T) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R). exact R. Qed.
Lemma st_v : forall m u act st ob rc b, St m u act st ob rc b -> runs G pool m k0 BUDS = true ->
  rd_view G m = Some (vw v0 u act st ob rc b) /\ ds G m
  /\ (v_unl v0 = true -> held v0 = false -> forall l, In l (v_lids v0) -> off_box G pool m (l_k l)).
Proof.
  intros m u act st ob rc b T Rn. pose proof (s_fr _ _ _ _ _ _ _ _ T) as F. split; [ exact (st_view m u act st ob rc b T Rn) | split; [ exact (k_ds m F) | ] ].
  intros U N l I. exact (k_off m F _ (e_off E U N l I)).
Qed.
(* the entry itself *)
Lemma st_core : rd_unl G m0 = Some (v_unl v0) /\ (Mem.load Mint32 m0 bms 12 = Some (Vint (Int.repr (v_act v0))) /\ 0 <= v_act v0 <= 4294967295)
  /\ (Mem.load Mint16unsigned m0 bms 24 = Some (Vint (Int.repr (v_st v0))) /\ 0 <= v_st v0 <= 4294967295)
  /\ (Mem.load Mint8unsigned m0 bob 0 = Some (Vint (Int.repr (v_obj v0))) /\ 0 <= v_obj v0 <= 4294967295)
  /\ (Mem.load Mint8unsigned m0 brc 0 = Some (Vint (Int.repr (v_rec v0))) /\ 0 <= v_rec v0 <= 4294967295) /\ budc m0 b0
  /\ filter (fun j => runs G pool m0 j BUDS) (nth 4 rs []) = [k0].
Proof.
  pose proof (e_view E) as R. pose proof (e_buds E) as B. pose proof (view_unl lp pool la Hp Hl m0 v0 R) as U.
  assert (V : forall b, rd_bud m0 pool k0 = Some b -> b = b0 -> budc m0 b0) by (intros b Rb ->; exact (proj1 (bud_iff _ _) Rb)).
  unfold rd_view in R. rewrite Hp, Hl in R.
  rewrite (gl_ld m0 Mint32 _ _ M_ACT Hms), (gl_ld m0 Mint16unsigned _ _ M_ST Hms), (gl_ld m0 Mint8unsigned CA._sObjectCutscene _ 0 Hob), (gl_ld m0 Mint8unsigned CA._gRecentCutscene _ 0 Hrc) in R.
  set (lk4 := filter (fun j => runs G pool m0 j BUDS) (nth 4 rs [])).
  assert (R4 : ring_runs G m0 pool la 4 BUDS = Some lk4)
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings E) 4) by (unfold NLIST; lia); reflexivity).
  rewrite R4 in R. cbv beta iota in R.
  assert (I4 : In k0 lk4) by (apply filter_In; split; [ exact (e_in E) | exact (e_run E) ]).
  repeat nxt R. match type of R with match ?w with Vptr _ _ => _ | _ => _ end = _ => destruct w; try discriminate R end. repeat nxt R.
  injection R as R. rewrite <- R in B, U |- *. cbn [v_buds v_unl v_act v_st v_obj v_rec] in *.
  match goal with K : OW.all_some (map (rd_bud m0 pool) lk4) = Some _ |- _ => rewrite B in K; pose proof (one_bud _ K I4) as Elk; rewrite Elk in K; rename K into Kb end.
  cbn [map OW.all_some] in Kb. destruct (rd_bud m0 pool k0) as [bx|] eqn:Rb; [ | discriminate Kb ]. injection Kb as Kb.
  repeat match goal with K : zu (Mem.load _ _ _ _) = Some _ |- _ => apply zu_inv in K end.
  repeat (split; [ assumption | ]). split; [ exact (V bx eq_refl Kb) | exact Elk ].
Qed.
Lemma st_0 : vcells mV m0 -> tcells mV m0 -> settled m0 pool oo -> St m0 (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b0.
Proof. intros Vk Ty Pc0. destruct st_core as (C1 & C2 & C3 & C4 & C5 & C6 & _). constructor; try assumption; [ apply fr_refl | exact (e_gfx E) | left; reflexivity ]. Qed.

(* THE ENTRY AGAIN, in any later state where his script pointer is in his
   script: the next step may start there.  Oh: with the new view the lids'
   surfaces are asked for no more than before *)
Theorem st_ent : forall m u act st ob rc bd, St m u act st ob rc bd -> runs G pool m k0 BUDS = true ->
  (forall l, In l (v_lids v0) -> u = true -> held (vw v0 u act st ob rc bd) = false -> v_unl v0 = true /\ held v0 = false) ->
  ent m k0 (vw v0 u act st ob rc bd) bd rs.
Proof.
  intros m u act st ob rc bd T Rn Oh. destruct (st_v _ _ _ _ _ _ _ T Rn) as (V & D & O). pose proof (s_fr _ _ _ _ _ _ _ _ T) as F.
  assert (Kg : forall ch id b z, Genv.find_symbol G id = Some b -> offid id = true -> Mem.load ch m b z = Mem.load ch m0 b z)
    by (intros ch id b z S N; exact (k_ld m F ch b z (gv _ _ S) (fun i _ => wb_gl id b i S N))).
  unfold ent. constructor; try assumption.
  - reflexivity.
  - intros U N l I. destruct (Oh l I U N) as (U0 & N0). exact (O U0 N0 l I).
  - pose proof (e_rings E) as Rg. unfold rings in Rg |- *.
    assert (Er : map (ring_i m pool la) (seq 0 NLIST) = map (ring_i m0 pool la) (seq 0 NLIST)) by (apply map_ext; intros i; exact (k_ring m F i)).
    rewrite Er. exact Rg.
  - exact (e_nd E).
  - exact (e_in E).
  - rewrite (Kg _ _ _ _ Hco) by (vm_compute; reflexivity). exact (e_cur E).
  - rewrite (Kg _ _ _ _ Hmo) by (vm_compute; reflexivity). exact (e_mar E).
  - rewrite (Kg _ _ _ _ Hmp) by (vm_compute; reflexivity). exact (e_ptr E).
  - rewrite (k_gl m F Mint32 camera._gCamera 0) by (vm_compute; reflexivity). exact (e_cam E).
  - destruct (e_surf E) as (P & no & NP & H). exists P, no. split; [ exact NP | ].
    assert (KP : forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z).
    { intros ch z Vp. apply k_ld; [ exact F | exact Vp | ]. intros i _ W. apply wb_sym in W as (id & S).
      pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. }
    intros id bp z hd I S L. rewrite (Kg _ _ _ _ S) in L by (destruct I as [<- | [<- | []]]; vm_compute; reflexivity).
    destruct (H id bp z hd I S L) as (l & W & Fa). exists l. split; [ exact (swalk_fwd P no m0 m KP _ _ _ W) | ].
    eapply Forall_impl; [ | exact Fa ]. intros s (o & v & Es & Lo). exists o, v. split; [ exact Es | rewrite (KP _ _ (load_valid _ _ _ _ _ Lo)); exact Lo ].
  - destruct (e_sav E) as (A & B). split; rewrite (k_gl m F) by (vm_compute; reflexivity); assumption.
  - eapply Ple_trans; [ exact (e_nb E) | exact (proj1 F) ].
  - exact (s_plc _ _ _ _ _ _ _ _ T).
  - intros k I Rk. destruct (r9 k I) as (Kr & Nk). rewrite (k_runs m F Rn k LIDS Kr) in Rk. exact (k_near m F k Kr Nk (e_lids E k I Rk)).
  - intros b S. rewrite (Kg _ _ _ _ S) by (vm_compute; reflexivity). exact (e_gol E b S).
  - intros b S. rewrite (Kg _ _ _ _ S) by (vm_compute; reflexivity). exact (e_scr E b S).
  - exact (k_geo m F).
  - exact (s_gfx _ _ _ _ _ _ _ _ T).
  - exact (k_sin m F).
  - exact (k_env m F).
Qed.
End REAL.
