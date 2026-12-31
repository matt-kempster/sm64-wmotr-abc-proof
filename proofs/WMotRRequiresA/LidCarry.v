(* The lid rule reads the object slots that a list holds, and no other (lid_carry).  HoldSame's frame lemmas ask every
   slot unchanged; here a slot no list holds may change. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor level_update mario behavior_data surface_load camera save_file platform_displacement memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep FloorList BhvKeep FreeResidue EnvStage BuddyEnv ObjLists ListRel ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require HoldMore SavePin HoldExF NonTerWalk HoldReal MarioStill BuddyPlace LidPlace LidUpd SurfMore WallOff.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HF := HoldFrame.
Module HM := HoldMore.
Module BP := BuddyPlace.
Local Opaque CM.load.
Set Default Timeout 60.
Ltac inl := apply OP.existsb_in; vm_compute; reflexivity.

(* the globals the rule reads, but for gCurrSaveFileNum and gSaveBuffer: of those it reads the file's number and the cannon's bit *)
Definition lc_ids : list ident := [
  OLP._gTimeStopState; platform_displacement._gMarioPlatform; mario._gMarioState; OLP._gMarioObject; OLP._gObjectListArray;
  save_file._gCurrCourseNum; level_update._sCurrPlayMode; memory._gGfxPoolEnd;
  camera._gCamera; camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene; camera._gCameraMovementFlags;
  surface_load._sSurfaceNodePool; surface_load._sSurfacePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition;
  behavior_data._bhvBowserCourseRedCoinStar].
Definition ms_cell (ch : memory_chunk) (z : Z) : Prop :=
  ch = Mint32 /\ z = 12 \/ ch = Mint16unsigned /\ z = 24 \/ ch = Mfloat32 /\ (z = 60 \/ z = 64 \/ z = 68).

Record same_lid (ge : genv) (bm pool : block) (rs : list (list Z)) (m0 m : mem) : Prop := {
  sl_dyn : forall b, Ple (Genv.genv_next ge) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  sl_glob : forall id b, In id lc_ids -> Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  sl_ms : forall ch z, ms_cell ch z -> Mem.load ch m bm z = Mem.load ch m0 bm z;
  sl_link : forall k d, d = OW.O_PREV \/ d = OW.O_NEXT -> Mem.load Mint32 m pool (k * OW.OSZ + d) = Mem.load Mint32 m0 pool (k * OW.OSZ + d);
  sl_slot : forall k, In k (concat rs) -> forall ch d, 0 <= d -> d + size_chunk ch <= OW.OSZ ->
    Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d) }.

Section LC.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Variables (rs : list (list Z)) (m0 m : mem).
Hypothesis O : OW.obj_w G bm m0.
Hypothesis Ph : RenderKeep.phiw lp bm m0.
Hypothesis R : OW.rings m0 pool la = Some rs.
Hypothesis K : same_lid G bm pool rs m0 m.
Hypothesis Un : rd_unl G m = rd_unl G m0.
Hypothesis Sav : SavePin.sav_pin G m.

Lemma rng : forall k, In k (concat rs) -> 0 <= k < OW.NSLOT.
Proof. exact (FreeResidue.rings_rng m0 pool la rs R). Qed.
Lemma gl_k : forall ch id z, In id lc_ids -> gl G m ch id z = gl G m0 ch id z.
Proof. intros ch id z I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (sl_glob _ _ _ _ _ _ K id b I E ch z). Qed.
Lemma gl_ms : forall ch z, ms_cell ch z -> gl G m ch level_update._gMarioStates z = gl G m0 ch level_update._gMarioStates z.
Proof. intros ch z C. unfold gl. rewrite Hbm, !CM.load_eq. exact (sl_ms _ _ _ _ _ _ K ch z C). Qed.
Lemma cm_k : forall ch k d, In k (concat rs) -> 0 <= d -> d + size_chunk ch <= OW.OSZ -> CM.load ch m pool (k * OW.OSZ + d) = CM.load ch m0 pool (k * OW.OSZ + d).
Proof. intros ch k d I A B. rewrite !CM.load_eq. exact (sl_slot _ _ _ _ _ _ K k I ch d A B). Qed.
Ltac rg := first [ assumption | vm_compute; discriminate | cbn [size_chunk]; unfold OW.OSZ; lia ].

Lemma rings_k : OW.rings m pool la = OW.rings m0 pool la.
Proof.
  apply BhvKeep.rings_link.
  - intros k _. unfold OW.ld32. rewrite !CM.load_eq. split; apply (sl_link _ _ _ _ _ _ K); auto.
  - intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (sl_glob _ _ _ _ _ _ K OLP._gObjectListArray la ltac:(inl) Hl Mint32 z).
Qed.
Lemma runs_k : forall k id, In k (concat rs) -> OW.runs G pool m k id = OW.runs G pool m0 k id.
Proof. intros k id I. unfold OW.runs, OW.ld32. rewrite cm_k by rg. reflexivity. Qed.
Lemma rr_eq : forall i id, (i < OW.NLIST)%nat -> ring_runs G m pool la i id = ring_runs G m0 pool la i id
  /\ exists l, ring_runs G m0 pool la i id = Some l /\ forall k, In k l -> In k (concat rs).
Proof.
  intros i id Hi. pose proof R as R'. rewrite <- rings_k in R'. unfold ring_runs.
  rewrite (ObjLoop.rings_nth _ _ _ _ R i Hi), (ObjLoop.rings_nth _ _ _ _ R' i Hi). split.
  - f_equal. apply filter_ext_in. intros k I. apply runs_k. exact (FreeResidue.in_nth_concat _ _ _ I).
  - eexists. split; [ reflexivity | ]. intros k I. apply filter_In in I as (I & _). exact (FreeResidue.in_nth_concat _ _ _ I).
Qed.
Lemma lid_k : forall k, In k (concat rs) -> rd_lid m pool k = rd_lid m0 pool k.
Proof. intros k I. unfold rd_lid, OW.ld32. cbv zeta. rewrite !(cm_k _ k) by rg. reflexivity. Qed.
Lemma bud_k : forall k, In k (concat rs) -> rd_bud m pool k = rd_bud m0 pool k.
Proof. intros k I. unfold rd_bud. cbv zeta. rewrite !(cm_k _ k) by rg. reflexivity. Qed.

(* Mario's object is listed *)
Lemma gmo_k : exists km, In km (concat rs) /\ gl G m0 Mint32 OLP._gMarioObject 0 = Some (OW.slot_v pool km).
Proof.
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & I & L & _). exists k. split; [ exact (FreeResidue.in_nth_concat _ _ _ I) | ].
  unfold gl. rewrite E5, CM.load_eq. exact L.
Qed.
Lemma gmo_in : forall k, 0 <= k < OW.NSLOT -> gl G m0 Mint32 OLP._gMarioObject 0 = Some (OW.slot_v pool k) -> In k (concat rs).
Proof.
  intros k Hk L. destruct gmo_k as (km & I & L'). rewrite L in L'.
  pose proof (f_equal (fun x => match x with Some v => v | None => Vundef end) L' : OW.slot_v pool k = OW.slot_v pool km) as E'.
  rewrite (OW.slot_v_inj pool k km Hk (rng km I) E'). exact I.
Qed.
Lemma cut_k : rd_cut G m = rd_cut G m0.
Proof.
  unfold rd_cut. rewrite gl_k by inl. destruct (gl G m0 Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
  unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
  rewrite !CM.load_eq, (sl_dyn _ _ _ _ _ _ K b (cam_dyn lp bm m0 Ph bg b o Sg E)). reflexivity.
Qed.
Lemma view_k : rd_view G m = rd_view G m0.
Proof.
  destruct gmo_k as (km & I & Mo). unfold rd_view. rewrite Hp, Hl, Un, cut_k.
  rewrite !gl_ms by (unfold ms_cell; auto 6). rewrite !gl_k by inl. rewrite Mo. unfold OW.slot_v. cbv beta iota.
  rewrite Ptrofs.unsigned_repr by (pose proof (rng km I); rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia).
  rewrite !(cm_k _ km) by rg.
  destruct (rr_eq 9%nat OW.LIDS ltac:(unfold OW.NLIST; lia)) as (E9 & lk & L9 & I9). destruct (rr_eq 4%nat BUDS ltac:(unfold OW.NLIST; lia)) as (E4 & bk & L4 & I4).
  rewrite E9, E4, L9, L4.
  rewrite (map_ext_in (rd_lid m pool) (rd_lid m0 pool) lk) by (intros k J; exact (lid_k k (I9 k J))).
  rewrite (map_ext_in (rd_bud m pool) (rd_bud m0 pool) bk) by (intros k J; exact (bud_k k (I4 k J))). reflexivity.
Qed.

(* the surfaces *)
Lemma sf_k : HoldSame.SF lp m0 m.
Proof.
  apply (HoldSame.sf_mkr lp bm m0 m O).
  - intros id b z I Sb. exact (sl_glob _ _ _ _ _ _ K id b ltac:(destruct I as [<- | [<- | [<- | []]]]; inl) Sb Mint32 z).
  - intros P no so (b & Sb & L) _ ch z _. apply (sl_dyn _ _ _ _ _ _ K).
    destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
    destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so1 & HP & _ & (b1 & Sb1 & L1) & _). rewrite Sb in Sb1. injection Sb1 as <-. rewrite L in L1. injection L1 as <- _. exact HP.
  - intros id b z hd I Sb L. left. rewrite <- L. symmetry.
    exact (sl_glob _ _ _ _ _ _ K id b ltac:(repeat (destruct I as [<- | I]; [ inl | ]); destruct I) Sb Mint32 z).
Qed.

(* the places *)
Lemma kd_k : forall k, In k (concat rs) -> LU.KDg pool k PdK m0 m.
Proof.
  intros k I ch d x W L. pose proof (size_chunk_pos ch) as Sz. rewrite (sl_slot _ _ _ _ _ _ K k I); [ exact L | | ].
  - pose proof (W d ltac:(lia)) as Q. unfold PdK in Q. lia.
  - pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as Q. unfold PdK in Q. unfold OW.OSZ. lia.
Qed.
Lemma plw_k : forall k W W', In k (concat rs) -> LP.placed m0 pool (k * OW.OSZ) W W' -> LP.placed m pool (k * OW.OSZ) W W'.
Proof.
  intros k W W' I [(c & Wc & PO & AN) TH]. pose proof (kd_k k I) as KJ. constructor.
  - exists c. split; [ exact Wc | split; [ | exact (LU.ang_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) AN) ] ].
    exact (LU.pos_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) PO).
  - rewrite (sl_slot _ _ _ _ _ _ K k I) by rg. destruct TH as [T | (tb & to & c1 & T & Wd & M1)]; [ left; exact T | right ].
    exists tb, to, c1. split; [ exact T | split; [ exact Wd | exact (LU.mat_kd PdK m0 m _ _ KJ ltac:(unfold PdK; intros; lia) M1) ] ].
Qed.
Lemma places_k : LP.places G m0 -> LP.places G m.
Proof.
  intros (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-. exists pool, la, lk, bk.
  destruct (rr_eq 9%nat OW.LIDS ltac:(unfold OW.NLIST; lia)) as (E1 & l1 & L1 & I1). destruct (rr_eq 9%nat OW.BOXS ltac:(unfold OW.NLIST; lia)) as (E2 & l2 & L2 & I2).
  rewrite E1, E2. rewrite RL in L1. injection L1 as <-. rewrite RB in L2. injection L2 as <-.
  repeat (split; [ assumption | ]). split; intros j Ij.
  - pose proof (kd_k j (I1 j Ij)) as KJ. destruct (HL j Ij) as (x & y & z & l1 & I & Rl & Pd & (Sc & St) & PG). exists x, y, z, l1. rewrite (lid_k j (I1 j Ij)).
    split; [ exact I | split; [ exact Rl | split; [ exact (plw_k j _ _ (I1 j Ij) Pd) | split; [ split | ] ] ] ].
    + exact (LU.scl_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) Sc).
    + exact (LU.stf_kd PdK m0 m KJ ltac:(unfold PdK; intros; lia) St).
    + intros Lv1. destruct (PG Lv1) as (P0 & P1).
      split; [ exact (LU.psf_kd PdK m0 m 0 _ _ KJ ltac:(unfold PdK; intros; lia) P0) | exact (LU.psh_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) P1) ].
  - pose proof (kd_k j (I2 j Ij)) as KJ. destruct (HB j Ij) as (x & y & z & l1 & I & Rl & Pd & Sc & BB). exists x, y, z, l1. rewrite (lid_k j (I2 j Ij)).
    split; [ exact I | split; [ exact Rl | split; [ exact (plw_k j _ _ (I2 j Ij) Pd) | split ] ] ].
    + intros A T. exact (LU.scl_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) (Sc A T)).
    + exact (LU.bxs_kd PdK m0 m _ _ KJ ltac:(unfold PdK, LU.PRb; intros; lia) BB).
Qed.

(* HoldFrame's clauses *)
Lemma r9_k : forall k, HF.r9 pool la m0 k -> HF.r9 pool la m k.
Proof. intros k (r & R1 & I). exists r. rewrite rings_k. exact (conj R1 I). Qed.
Lemma pins_k : forall c, SavePin.pins c G m0 -> SavePin.pins c G m.
Proof.
  intros c (_ & Cp & Lw & Sy). split; [ exact Sav | split; [ | split ] ].
  - destruct Cp as ((f & L & F) & N). split.
    + exists f. rewrite cut_k, gl_k by inl. exact (conj L F).
    + unfold SavePin.cut_no, SavePin.rd_obj in *. rewrite cut_k, gl_k by inl. exact N.
  - revert Lw. apply SavePin.low_gl; [ | intros w W A; rewrite view_k in W; exists w; auto ].
    intros x X. unfold SavePin.hgt in *. rewrite gl_ms by (unfold ms_cell, SavePin.M_PY; auto 6). exact X.
  - revert Sy. apply SavePin.same_y_gl; [ | | intros w W A; rewrite view_k in W; exists w; auto ].
    + intros x X. unfold SavePin.hgt in *. rewrite gl_ms by (unfold ms_cell, SavePin.M_PY; auto 6). exact X.
    + intros x. apply SavePin.hob_mk; [ intros y L; rewrite gl_k by inl; exact L | ].
      intros p k Sp Hk L Y. rewrite Hp in Sp. injection Sp as <-. rewrite (sl_slot _ _ _ _ _ _ K k (gmo_in k Hk L)) by rg. exact Y.
Qed.
Lemma core_k : forall c, HF.core lp c m0 -> HF.core lp c m.
Proof.
  intros c (((D & v1 & p1 & V1 & Sp1 & Hv & U1) & Pl) & St & Sa). rewrite Hp in Sp1. injection Sp1 as <-.
  split; [ split; [ | exact (places_k Pl) ] | exact (conj (sf_stat lp m0 m sf_k St) (pins_k c Sa)) ].
  split; [ exact (sf_dsall lp m0 m sf_k D) | exists v1, pool ]. split; [ rewrite view_k; exact V1 | split; [ exact Hp | split; [ exact Hv | ] ] ].
  intros l I U H. exact (sf_off lp pool m0 m _ sf_k (U1 l I U H)).
Qed.
Lemma s1_k : HF.S1 lp pool la m0 -> HF.S1 lp pool la m.
Proof.
  intros H s x Os E. destruct (sf_sobj lp m0 m s sf_k Os) as (O0 & So). rewrite So in E.
  destruct (H s x O0 E) as [-> | (k & Hk & -> & R9 & AD)]; [ left; reflexivity | right ]. exists k.
  split; [ exact Hk | split; [ reflexivity | split; [ exact (r9_k k R9) | ] ] ].
  destruct AD as [(g & L & T) | (v1 & l & V1 & Q)]; [ left | right; exists v1, l; rewrite view_k; exact (conj V1 Q) ].
  exists g. destruct R9 as (r & R1 & I). rewrite R in R1. injection R1 as <-.
  rewrite (sl_slot _ _ _ _ _ _ K k (FreeResidue.in_nth_concat _ _ _ I)) by rg. exact (conj L T).
Qed.
Lemma hh_k : HF.HH lp bm bc oc0 SafeB pool la HF.Sb m0 -> HF.HH lp bm bc oc0 SafeB pool la HF.Sb m.
Proof.
  intros (Hc & (Bv & Pl) & Ts & X).
  assert (Gp : gplat G m = gplat G m0) by (unfold gplat; apply gl_k; inl).
  assert (Q : forall P, HF.VW lp m0 P -> HF.VW lp m P) by (intros P (v & V & H); exists v; rewrite view_k; exact (conj V H)).
  split; [ exact (core_k _ Hc) | split; [ split | split; [ exact (Q _ Ts) | ] ] ].
  - rewrite Gp. exact (Q _ Bv).
  - destruct Pl as [H | (k & Hk & H & R9)]; [ left; rewrite Gp; exact H | right; exists k; rewrite Gp; exact (conj Hk (conj H (r9_k k R9))) ].
  - destruct X as [X | X]; [ left; exact (s1_k X) | right ].
    destruct Bv as (v & V & _). pose proof V as W. rewrite <- view_k in W.
    destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & _). destruct (view_t lp pool la Hp Hl m v W) as (T1 & _).
    rewrite (tsa_bit lp m _ T1), <- (tsa_bit lp m0 _ T0). exact X.
Qed.

(* NonTerWalk.EX's clauses *)
Lemma more_k : HM.more G m0 -> HM.more G m.
Proof.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh) & Hd).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  destruct (rr_eq 4%nat BUDS ltac:(unfold OW.NLIST; lia)) as (E4 & l4 & L4 & I4). rewrite Rb in L4. injection L4 as <-.
  assert (Ky : forall bs, Genv.find_symbol G level_update._gMarioStates = Some bs -> Mem.load Mfloat32 m bs HM.M_PY = Mem.load Mfloat32 m0 bs HM.M_PY).
  { intros bs Sb. rewrite Hbm in Sb. injection Sb as <-. apply (sl_ms _ _ _ _ _ _ K). unfold ms_cell, HM.M_PY. auto 6. }
  exists v, pool, la, bk. split; [ rewrite view_k; exact Rv | split; [ exact Hp | split; [ exact Hl | split; [ rewrite E4; exact Rb | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. pose proof (sl_slot _ _ _ _ _ _ K k (I4 k I)) as Q. destruct (Bt k I) as ((t & Lt & D) & Dn).
    split; [ exists t; split; [ rewrite Q by rg; exact Lt | ] | rewrite Q by rg; exact Dn ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ rewrite Q by rg; exact Ls | exact D ] ] ].
  - assert (Wl : forall c hd s, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.wall_hd G m c hd -> FloorList.on_list m hd s -> on_part G m s /\ HM.wall_hd G m0 c hd /\ FloorList.on_list m0 hd s).
    { intros c hd s Hc (id & bp & I & Sb & L) Ol. split.
      - exists hd. split; [ | exact Ol ]. exists id, bp, (Ptrofs.repr c). split; [ exact I | split; [ exact Sb | ] ].
        cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr; [ exact L | destruct Hc as [-> | ->]; split; vm_compute; discriminate ].
      - destruct (HoldSame.sf_t _ _ _ sf_k id bp c hd s I Sb L Ol) as (L0 & O0). split; [ exists id, bp; auto | exact O0 ]. }
    assert (Ms : forall s x y z r1, on_part G m s -> WallOff.smiss m0 s x y z r1 -> WallOff.smiss m s x y z r1).
    { intros s x y z r1 Op H b1 o1 Es. destruct (H b1 o1 Es) as (R1 & w & Rw & J). split; [ exact R1 | ]. exists w. split; [ | exact J ].
      destruct (HoldSame.sf_s _ _ _ sf_k s Op) as (_ & P & o' & E' & L). rewrite Es in E'. injection E' as <- <-.
      assert (Q : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m b1 (Ptrofs.unsigned o1 + d) = CM.load ch m0 b1 (Ptrofs.unsigned o1 + d)).
      { intros ch d D1 D2. pose proof (size_chunk_pos ch) as Sz. pose proof (Ptrofs.unsigned_range o1) as Uo. rewrite !CM.load_eq. specialize (L ch d D1 D2). cbn [Mem.loadv] in L.
        rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d), Ptrofs.unsigned_repr in L by lia. exact L. }
      unfold WallOff.rd_wf in *. rewrite !Q by (cbn [size_chunk]; lia). exact Rw. }
    assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m0 c at_ -> HM.off_at G m c at_).
    { intros c at_ Hc H hd s x y z q W Ol A1 A2 A3 A4. destruct (Wl c hd s Hc W Ol) as (Op & W0 & O0). exact (Ms s x y z q Op (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ intros U N E; exact (Off _ _ (or_intror eq_refl) (W2 U N E)) | ] ].
    intros hd s x y z q W Ol A1 A2 A3 A4. destruct (Wl _ hd s (or_introl eq_refl) W Ol) as (Op & W0 & O0). exact (Ms s x y z q Op (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. destruct (Hy T) as (bs & y & Sb & Ly & By). exists bs, y. split; [ exact Sb | split; [ rewrite (Ky bs Sb); exact Ly | exact By ] ].
  - destruct gmo_k as (km & I & Mo). unfold gl in Mo. rewrite Sg, CM.load_eq, Lg in Mo. unfold OW.slot_v in Mo. injection Mo as -> ->.
    pose proof (sl_slot _ _ _ _ _ _ K km I) as Q. pose proof (rng km I) as Hk.
    exists bg, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact Sg | split; [ rewrite (sl_glob _ _ _ _ _ _ K OLP._gMarioObject bg ltac:(inl) Sg); exact Lg | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ rewrite Q by rg; exact Lr | split; [ exact Br | split; [ rewrite Q by rg; exact Lh | exact Bh ] ] ].
  - intros D. destruct (Hd D) as (N1 & N2 & N3 & b1 & y & Sb & Ly & By). split; [ exact N1 | split; [ exact N2 | split; [ exact N3 | ] ] ].
    exists b1, y. split; [ exact Sb | split; [ rewrite (Ky b1 Sb); exact Ly | exact By ] ].
Qed.
Lemma place_k : BP.bplace G m0 -> BP.bplace G m.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & A & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  destruct (rr_eq 9%nat OW.LIDS ltac:(unfold OW.NLIST; lia)) as (E9 & l9 & L9 & I9). rewrite R9 in L9. injection L9 as <-.
  destruct (rr_eq 4%nat BUDS ltac:(unfold OW.NLIST; lia)) as (E4 & l4 & L4 & I4). rewrite R4 in L4. injection L4 as <-.
  exists pool, la, lk, bk. rewrite E9, E4. repeat (split; [ assumption | ]). split.
  - intros k I. destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | rewrite (sl_slot _ _ _ _ _ _ K k (I9 k I)) by rg; exact L ].
  - intros k I. pose proof (sl_slot _ _ _ _ _ _ K k (I4 k I)) as Q.
    assert (Kf : forall d f, 0 <= d -> d + 4 <= OW.OSZ -> BP.ldfl m0 pool (k * OW.OSZ + d) f -> BP.ldfl m pool (k * OW.OSZ + d) f)
      by (intros d f D1 D2 H; unfold BP.ldfl; rewrite Q by assumption; exact H).
    assert (Ks : LidPlace.bstill m0 pool (k * OW.OSZ) -> LidPlace.bstill m pool (k * OW.OSZ)) by (intros (f & L & Z); exists f; split; [ rewrite Q by rg; exact L | exact Z ]).
    destruct (B k I) as (b & w & L & D). exists b, w. split; [ rewrite Q by rg; exact L | ].
    destruct D as [(E & X1 & X2 & Xr & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & Xr & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ rg | rg | exact X1 ] | split; [ apply Kf; [ rg | rg | exact X2 ] | split; [ apply Kf; [ rg | rg | exact Xr ] | exact (Ks X3) ] ] ].
    + split; [ exists y, v; split; [ apply Kf; [ rg | rg | exact Y1 ] | split; [ apply Kf; [ rg | rg | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ rg | rg | exact X1 ] | split; [ apply Kf; [ rg | rg | exact X2 ] | split; [ apply Kf; [ rg | rg | exact X3 ] | split; [ apply Kf; [ rg | rg | exact Xr ] | exact (Ks X4) ] ] ] ].
Qed.
Lemma env_k : BuddyEnv.buddy_env G m0 -> BuddyEnv.buddy_env G m.
Proof.
  intros E. apply (EnvStage.env_mk lp); [ constructor | exact Sav ].
  - intros bp bs Sb Ss. rewrite (sl_glob _ _ _ _ _ _ K mario._gMarioState bp ltac:(inl) Sb). exact (BuddyEnv.be_ptr _ _ E bp bs Sb Ss).
  - exact (EnvStage.sf_flr lp m0 m sf_k (BuddyEnv.be_flr _ _ E)).
  - destruct (BuddyEnv.be_gfx _ _ E) as (bpe & bg & o & S1 & S2 & L). exists bpe, bg, o. rewrite (sl_glob _ _ _ _ _ _ K memory._gGfxPoolEnd bpe ltac:(inl) S1). auto.
  - intros b Sb. rewrite (sl_glob _ _ _ _ _ _ K behavior_data._bhvBowserCourseRedCoinStar b ltac:(inl) Sb). exact (BuddyEnv.be_rcs _ _ E b Sb).
Qed.
Lemma lists_k : ObjLists.lists_ok G m0 -> ObjLists.lists_ok G m.
Proof.
  intros (p1 & l1 & gmo & rs1 & S1 & S2 & S3 & R1 & (k0 & E0 & L0) & W). rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  rewrite R in R1. injection R1 as <-. exists pool, la, gmo, rs. rewrite rings_k. repeat (split; [ assumption | ]).
  split; [ exists k0; split; [ exact E0 | rewrite (sl_glob _ _ _ _ _ _ K OLP._gMarioObject gmo ltac:(inl) S3); exact L0 ] | ].
  intros L k HL I. destruct (W L k HL I) as (id & b & o & A & B & C & D). exists id, b, o.
  rewrite (sl_slot _ _ _ _ _ _ K k (FreeResidue.in_nth_concat _ _ _ I)) by rg. exact (conj A (conj B (conj C D))).
Qed.
Lemma mf_k : MarioStill.mflg G m0 -> MarioStill.mflg G m.
Proof.
  apply MarioStill.mf_same.
  - intros g Sg. exact (sl_glob _ _ _ _ _ _ K OLP._gMarioObject g ltac:(inl) Sg Mint32 0).
  - intros p1 g k f E1 Sg Hk Lg L. rewrite Hp in E1. injection E1 as <-. rewrite <- L. apply (sl_slot _ _ _ _ _ _ K k); [ | rg | rg ].
    apply (gmo_in k Hk). unfold gl. rewrite Sg, CM.load_eq. exact Lg.
Qed.
Lemma red_k : ListRel.red_live G m0 -> ListRel.red_live G m.
Proof.
  intros (p1 & l1 & rs1 & E1 & E2 & R1 & Q). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite R in R1. injection R1 as <-.
  exists pool, la, rs. split; [ exact Hp | split; [ exact Hl | split; [ rewrite rings_k; exact R | ] ] ]. intros k I T. destruct (Q k I T) as (b & o & L & A).
  pose proof (sl_slot _ _ _ _ _ _ K k (FreeResidue.in_nth_concat _ _ _ I)) as Ks.
  exists b, o. split; [ rewrite Ks by rg; exact L | ]. intros Sr p1 E1. pose proof E1 as E2. rewrite Hp in E2. injection E2 as <-. destruct (A Sr pool E1) as (g & Lg & T1).
  exists g. split; [ rewrite Ks by rg; exact Lg | exact T1 ].
Qed.

Lemma hbx_k : HF.HBX lp bm bc oc0 SafeB pool la (NW.EX lp) m0 -> HF.HBX lp bm bc oc0 SafeB pool la (NW.EX lp) m.
Proof.
  intros [(Hh & B & C & D & E & F & Rl) | (b & Sb & L)].
  - left. split; [ exact (hh_k Hh) | ].
    exact (conj (more_k B) (conj (place_k C) (conj (env_k D) (conj (lists_k E) (conj (mf_k F) (red_k Rl)))))).
  - right. exists b. split; [ exact Sb | rewrite (sl_glob _ _ _ _ _ _ K level_update._sCurrPlayMode b ltac:(inl) Sb); exact L ].
Qed.
End LC.

Theorem lid_carry : forall lp bm bc oc0 SafeB pool la rs m0 m, Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la ->
  OW.obj_w (lp_ge lp) bm m0 -> RenderKeep.phiw lp bm m0 -> OW.rings m0 pool la = Some rs -> same_lid (lp_ge lp) bm pool rs m0 m ->
  rd_unl (lp_ge lp) m = rd_unl (lp_ge lp) m0 -> SavePin.sav_pin (lp_ge lp) m ->
  HoldReal.lid_rule lp bm bc oc0 SafeB m0 -> HoldReal.lid_rule lp bm bc oc0 SafeB m.
Proof.
  intros lp bm bc oc0 SafeB pool la rs m0 m Hbm Hp Hl O Ph R K Un Sav H p1 l1 S1 S2. pose proof (H p1 l1 S1 S2) as X.
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  exact (hbx_k lp bm bc oc0 SafeB Hbm pool la Hp Hl rs m0 m O Ph R K Un Sav X).
Qed.
