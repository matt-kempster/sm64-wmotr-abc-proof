(* LoadPhi.v -- ClearKeep.Pobjc's clauses other than obj_w after a load of any mesh by slot k0 (not Mario's), from LidLoad.buf_pool. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load surface_collision mario level_update object_list_processor area platform_displacement interaction.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 MWFReal SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ClearKeep PlatformKeep.
From SM64.Proofs.WMotRRequiresA Require Import NoAActions.
From SM64.Proofs Require MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff LoadData LidLoad.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadFfw.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Module OW := ObjWorld.
Module SL := surface_load.

(* a range of the slot off the loader's own cells *)
Definition hf (a b : Z) : Prop := b <= 2 \/ (4 <= a /\ b <= 80) \/ (84 <= a /\ b <= 412) \/ (416 <= a /\ b <= 540) \/ 604 <= a.

Lemma ty0 : In (Int.signed Int.zero) wmotr_surface_types.
Proof. vm_compute. tauto. Qed.
Definition bfit (k : Z) : bool := forallb (fun x => let '(r, ch, _) := x in (0 <=? r) && (r + size_chunk ch <=? AnimData.BUFSZ)) (buf_cells k).
Lemma bfit_ok : forall k r ch v, In k hs_ids -> In (r, ch, v) (buf_cells k) -> 0 <= r /\ r + size_chunk ch <= AnimData.BUFSZ.
Proof.
  intros k r ch v Hk I. assert (Q : forallb bfit hs_ids = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Q k Hk) _ I) as K. cbv beta iota in K. apply andb_prop in K as (K1 & K2). apply Z.leb_le in K1, K2. exact (conj K1 K2).
Qed.
Definition lids : list ident := [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool].
Definition mids : list ident := [level_update._gMarioStates; mario._gControllers; mario._gMarioState; interaction._gGlobalTimer; interaction._sInteractionHandlers; mario._gMarioAnimsBuf;
   platform_displacement._gMarioPlatform] ++ knockback_table_ids.
Lemma lids_off : forallb (fun x => forallb (fun y => negb (Pos.eqb x y)) lids) (mids ++ lvl_ids ++ cam_ids ++ aud_ls_ids) = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Notation ge := (lp_ge lp).
Variables bm P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Notation u := Ptrofs.unsigned.
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis PG : Ple (Genv.genv_next ge) P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Variables (Ob : block) (k0 : Z).
Notation oo := (k0 * OW.OSZ).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Variables (m m1 : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z) (Tv : vx -> Prop).
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo (SurfLocm.Sl Ob oo) m m1 n n' a a' obj c.
Hypothesis Ad : adds ge P no so bdp Tv m m1 a a'.
Hypothesis Hpm : forall b z k p, Mem.valid_block m b -> Mem.perm m b z k p -> Mem.perm m1 b z k p.
Hypothesis HT : forall i, a <= i < a' -> Mem.load Mint16signed m1 P (S0 + 48 * i) = Some (Vint Int.zero).
Hypothesis Fs : floor_in_slab Tv.
Hypothesis Cs : ceil_in_slab Tv.
Hypothesis CL : forall g, closed_by g m -> (forall id b, Genv.find_symbol ge id = Some b -> g b <> None) -> exists g', inject_incr g g' /\ closed_by g' m1.
Hypothesis Nx : Ple (Genv.genv_next ge) (Mem.nextblock m).
Hypothesis B : buf_pool ge m.
Hypothesis How : OW.obj_w ge bm m.
Hypothesis NM : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m bm MARIOOBJ_OFF = Some (OW.slot_v Ob k) -> k <> k0.

Lemma ldeq : forall ch b z, Mem.valid_block m b -> b <> P -> b <> bna -> b <> bsa -> b <> bdp ->
  (b = Ob -> z + size_chunk ch <= oo + 2 \/ (oo + 4 <= z /\ z + size_chunk ch <= oo + 80) \/ (oo + 84 <= z /\ z + size_chunk ch <= oo + 412)
     \/ (oo + 416 <= z /\ z + size_chunk ch <= oo + 540) \/ oo + 604 <= z) ->
  Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All.
  intros. eapply LoadFfw.ld_eq with (P := P); eassumption. Qed.
Lemma symld : forall x b ch z, Genv.find_symbol ge x = Some b ->
  forallb (fun y => negb (Pos.eqb x y)) [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool] = true ->
  Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All. intros. eapply LoadFfw.sym_ld with (P := P); eassumption. Qed.
Lemma GlP : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Proof using All. intros x b S E. subst b. pose proof (Genv.genv_symb_range _ _ S). unfold Plt, Ple in *. lia. Qed.
Lemma sym_ne : forall x y b b', Genv.find_symbol ge x = Some b -> Genv.find_symbol ge y = Some b' -> Pos.eqb x y = false -> b <> b'.
Proof using All. intros x y b b' S S' N <-. rewrite (Genv.genv_vars_inj _ _ _ S S'), Pos.eqb_refl in N. discriminate N. Qed.
Lemma VO : Mem.valid_block m Ob.
Proof using All. pose proof (Genv.genv_symb_range _ _ Sob). unfold Mem.valid_block, Plt, Ple in *. lia. Qed.
Lemma slot_ld : forall j ch off, 0 <= j < OW.NSLOT -> 0 <= off -> off + size_chunk ch <= OW.OSZ -> (j <> k0 \/ hf off (off + size_chunk ch)) ->
  Mem.load ch m1 Ob (j * OW.OSZ + off) = Mem.load ch m Ob (j * OW.OSZ + off).
Proof using All.
  intros j ch off Hj A1 A2 H.
  apply ldeq; [ exact VO | exact (GlP _ _ Sob) | exact (sym_ne _ _ _ _ Sob Sna eq_refl) | exact (sym_ne _ _ _ _ Sob Ssa eq_refl) | exact (sym_ne _ _ _ _ Sob Sdp eq_refl) | ].
  intros _. pose proof (size_chunk_pos ch). unfold hf, OW.OSZ in *. destruct (Z.eq_dec j k0) as [-> | N]; [ destruct H as [H | H]; [ destruct (H eq_refl) | lia ] | ].
  destruct (Z.lt_total j k0) as [Q | [Q | Q]]; [ left; nia | contradiction | do 4 right; nia ].
Qed.
Lemma P_ld : forall ch z, (forall y, z <= y < z + size_chunk ch -> ~ N0 <= y < N0 + 56000 /\ ~ S0 + 48 * a <= y < S0 + 48 * a') -> Mem.load ch m1 P z = Mem.load ch m P z.
Proof using All.
  intros ch z H. pose proof Gr as [Ga Gn Fr _ _ _ _]. apply (fr_load _ _ _ _ _ _ Fr (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
  intros y Hy Q. destruct (H y Hy) as (H1 & H2). unfold Fld, SurfLocm.Sl, SurfLocm.Sq, Fxf, rng in Q.
  pose proof (GlP _ _ Sna). pose proof (GlP _ _ Ssa). pose proof (GlP _ _ Sdp). pose proof (GlP _ _ Sob).
  destruct Q as [[(E & _) | [(E & _) | [(_ & D) | [(k & K & _ & D) | [(_ & D) | (E & _)]]]]] | [[(E & _) | (E & _)] | [(E & _) | (E & _)]]]; try congruence; lia.
Qed.
(* a block past the globals: any range off both pools *)
Lemma heap_ld : forall ch b z, Mem.valid_block m b -> (forall id, Genv.find_symbol ge id <> Some b) ->
  (b <> P \/ (z + size_chunk ch <= N0 \/ N0 + 56000 <= z) /\ (z + size_chunk ch <= S0 \/ S0 + 110400 <= z)) -> Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All.
  intros ch b z V NS H. destruct (peq b P) as [-> | N].
  - destruct H as [H | H]; [ destruct (H eq_refl) | ]. apply P_ld. intros y Hy. lia.
  - apply ldeq; [ exact V | exact N | intros ->; exact (NS _ Sna) | intros ->; exact (NS _ Ssa) | intros ->; exact (NS _ Sdp) | intros ->; destruct (NS _ Sob) ].
Qed.
Lemma heap_ns : forall b, Ple (Genv.genv_next ge) b -> forall id, Genv.find_symbol ge id <> Some b.
Proof using All. intros b H id S. pose proof (Genv.genv_symb_range _ _ S). unfold Plt, Ple in *. lia. Qed.
Lemma bm_ld : forall ch z, Mem.load ch m1 bm z = Mem.load ch m bm z.
Proof using All. intros ch z. exact (symld _ bm ch z Sbm eq_refl). Qed.
Lemma ab_ld : forall ab ch z, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> Mem.load ch m1 ab z = Mem.load ch m ab z.
Proof using All. intros ab ch z S. exact (symld _ ab ch z S eq_refl). Qed.

Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
Proof using All. intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
(* Mario's object, its collided entries and usedObj are slots *)
Lemma objs : exists km, 0 <= km < OW.NSLOT /\ km <> k0 /\ Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr Ob (Ptrofs.repr (km * OW.OSZ)))
  /\ (forall i cb co, 0 <= i < 4 -> Mem.load Mint32 m Ob (km * OW.OSZ + COLL_OFF + 4 * i) = Some (Vptr cb co) -> cb = Ob /\ exists j, 0 <= j < OW.NSLOT /\ co = Ptrofs.repr (j * OW.OSZ))
  /\ (forall cb co, Mem.load Mint32 m bm USED_OFF = Some (Vptr cb co) -> cb = Ob /\ exists j, 0 <= j < OW.NSLOT /\ co = Ptrofs.repr (j * OW.OSZ)).
Proof using All.
  destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & S5 & _ & _ & C). rewrite Sob in S1. injection S1 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Ik & Lg & Lb & _).
  assert (Rk : 0 <= km < OW.NSLOT).
  { pose proof (proj1 (ObjRing.rings_iff Ob m la rs (sym_ne _ _ _ _ Sob S2 eq_refl)) (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as (_ & He).
    destruct (He 0%nat ltac:(unfold OW.NLIST; lia)) as (_ & Hch & _). exact (ObjRing.chain_range Ob m _ _ _ Hch km Ik). }
  assert (SP : forall v cb co, OW.slot_ptr Ob v -> v = Vptr cb co -> cb = Ob /\ exists j, 0 <= j < OW.NSLOT /\ co = Ptrofs.repr (j * OW.OSZ)).
  { intros v cb co [-> | (j & Hj & ->)] E; [ discriminate E | ]. unfold OW.slot_v in E. injection E as <- <-. split; [ reflexivity | exists j; exact (conj Hj eq_refl) ]. }
  exists km. split; [ exact Rk | split; [ exact (NM km Rk Lb) | split; [ exact Lb | split ] ] ].
  - intros i cb co Hi Lc. destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rk Lg i Hi) as (v & Lv & Sv). change OW.O_COLLS with COLL_OFF in Lv. rewrite Lc in Lv. injection Lv as <-. exact (SP _ _ _ Sv eq_refl).
  - intros cb co Lu. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v & Lv & Sv). change USED_OFF with 128 in Lu. rewrite Lu in Lv. injection Lv as <-. exact (SP _ _ _ Sv eq_refl).
Qed.
Ltac hfl := unfold hf, OW.OSZ, OFS_GFXY, O_INTERACT_STATUS, O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, POLEPOS_OFF, NUMCOLL_OFF, COLL_OFF, RAW_OFF in *; cbn [size_chunk]; lia.
(* the cells read of a slot *)
Lemma sl_ld : forall j ch off, 0 <= j < OW.NSLOT -> 0 <= off -> off + size_chunk ch <= OW.OSZ -> hf off (off + size_chunk ch) ->
  Mem.load ch m1 Ob (u (Ptrofs.repr (j * OW.OSZ)) + off) = Mem.load ch m Ob (u (Ptrofs.repr (j * OW.OSZ)) + off).
Proof using All. intros j ch off Hj A1 A2 H. rewrite (Uj j Hj). exact (slot_ld j ch off Hj A1 A2 (or_intror H)). Qed.

Lemma hi_load : height_invariant bm R_noA m -> height_invariant bm R_noA m1.
Proof using All.
  destruct objs as (km & Rk & _ & Lm & _). intros (Hs & c0 & (H1 & H2 & H3 & H4 & H5 & H6 & bo & o & H7 & H8) & Hb). split; [ intros v Hl; apply Hs; rewrite bm_ld in Hl; exact Hl | ].
  exists c0. split; [ | exact Hb ]. unfold read_cells. rewrite !bm_ld. repeat (split; [ assumption | ]). exists bo, o. split; [ exact H7 | ].
  change MARIOOBJ_OFF with OFS_MARIOOBJ in Lm. change Mptr with Mint32 in H7. rewrite Lm in H7. injection H7 as <- <-. rewrite sl_ld by (first [ exact Rk | hfl ]). exact H8.
Qed.
Lemma mo_load : mobj_apart bm m -> mobj_apart bm m1.
Proof using All.
  destruct objs as (km & Rk & _ & Lm & _). intros H mb mo Hl. rewrite bm_ld in Hl. destruct (H mb mo Hl) as (P1 & P2 & P3). rewrite Lm in Hl. injection Hl as <- <-.
  split; [ exact P1 | split ]; [ intros off sb s1 Ho Hl; rewrite bm_ld in Hl; exact (P2 off sb s1 Ho Hl) | ].
  intros i cb co Hi Hl. rewrite <- Z.add_assoc, sl_ld, Z.add_assoc in Hl by (first [ exact Rk | hfl ]). exact (P3 i cb co Hi Hl).
Qed.
Lemma us_load : used_ok bm m -> used_ok bm m1.
Proof using All.
  destruct objs as (km & Rk & _ & Lm & _ & Us). apply used_ok_keep.
  - intros. apply bm_ld.
  - intros ub uo Lu _ z Hz. destruct (Us ub uo Lu) as (-> & j & Hj & ->). apply sl_ld; [ exact Hj | .. ]; destruct Hz as [-> | [-> | ->]]; hfl.
  - intros mb mo Hl. rewrite Lm in Hl. injection Hl as <- <-. apply sl_ld; [ exact Rk | hfl .. ].
  - intros mb mo Hl i Hi. rewrite Lm in Hl. injection Hl as <- <-. rewrite <- Z.add_assoc. apply sl_ld; [ exact Rk | hfl .. ].
Qed.
Lemma floor_load : ffw ge bm m -> forall v, Mem.load Mint32 m bm FLOOR_OFF = Some v -> surface_ok m v -> surface_ok m1 v.
Proof using All.
  intros (_ & (d & F) & _) v Lv [-> | (b & o & t & -> & Lt & It)]; [ left; reflexivity | right ].
  pose proof (heap_ns b (ff_Spl _ _ _ _ F b o Lv)) as NS.
  assert (Vb : Mem.valid_block m b) by (apply (Mem.valid_access_valid_block m Mint16signed b (u o)); apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact (Mem.load_valid_access _ _ _ _ _ Lt) | constructor ]).
  destruct (peq b P) as [-> | N].
  2: { exists b, o, t. split; [ reflexivity | split; [ | exact It ] ]. rewrite (heap_ld _ _ _ Vb NS (or_introl N)). exact Lt. }
  assert (Is : OW.in_sp so (u o) = true).
  { destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
    destruct (OW.ow_msurf _ _ _ _ _ _ _ _ _ _ _ _ C FLOOR_OFF _ (or_introl eq_refl) Lv) as [E | (b & o1 & E & K)]; [ discriminate E | injection E as <- <- ].
    destruct (K P so) as [N | I]; [ | destruct (N eq_refl) | exact I ]. exists bsp. split; [ exact Ssp | exact (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) ]. }
  assert (Ix : exists i, 0 <= i < 2300 /\ u o = S0 + 48 * i).
  { unfold OW.in_sp, OW.in_slot in Is. rewrite !andb_true_iff in Is. destruct Is as (((I1 & I2) & I3) & _). apply Z.leb_le in I1. apply Z.ltb_lt in I2. apply Z.eqb_eq in I3.
    change OW.SP_SPAN with 110400 in I2. change OW.SURF_SZ with 48 in I3. exists ((u o - S0) / 48). pose proof (Z.div_mod (u o - S0) 48 ltac:(lia)). lia. }
  destruct Ix as (i & Hi & Ei). exists P, o. rewrite Ei in *. pose proof (lay no so LY) as Hl.
  assert (D : a <= i < a' \/ ~ a <= i < a') by lia. destruct D as [D | D].
  - exists Int.zero. split; [ reflexivity | split; [ exact (HT i D) | exact ty0 ] ].
  - exists t. split; [ reflexivity | split; [ | exact It ] ]. rewrite P_ld; [ exact Lt | ]. cbn [size_chunk]. intros y Hy. lia.
Qed.
Lemma wo_load : ffw ge bm m -> wmotr_world bm m -> wmotr_world bm m1.
Proof using All.
  destruct objs as (km & Rk & _ & Lm & Co & _). intros Hf (Hw & Hc & Hfl & Hh & Hr & Hq & Ho). unfold wmotr_world. rewrite !bm_ld.
  split; [ exact I | split; [ exact I | split; [ intros v Hl; rewrite ?bm_ld in Hl; exact (floor_load Hf v Hl (Hfl v Hl)) | ] ] ]. repeat (split; [ assumption | ]).
  destruct Ho as (mb & mo & s & n0 & Hl & Ls & Hs & Ln & Hn0 & Hall). rewrite Lm in Hl. injection Hl as <- <-. exists Ob, (Ptrofs.repr (km * OW.OSZ)), s, n0. rewrite bm_ld.
  split; [ exact Lm | ]. split; [ rewrite sl_ld by (first [ exact Rk | hfl ]); exact Ls | ]. split; [ exact Hs | ]. split; [ rewrite sl_ld by (first [ exact Rk | hfl ]); exact Ln | ]. split; [ exact Hn0 | ].
  intros i v Hi Hl. rewrite <- Z.add_assoc, sl_ld, Z.add_assoc in Hl by (first [ exact Rk | hfl ]).
  destruct (Hall i v Hi Hl) as (cb & co & t & -> & Lt & It & Hp & Hcn). rewrite (Uj km Rk) in Hl. destruct (Co i cb co ltac:(lia) Hl) as (-> & j & Hj & ->).
  exists Ob, (Ptrofs.repr (j * OW.OSZ)), t. split; [ reflexivity | ]. split; [ rewrite sl_ld by (first [ exact Hj | hfl ]); exact Lt | ]. split; [ exact It | split ].
  - intros E. destruct (Hp E) as (base & top & Hi' & P1 & P2 & P3). exists base, top. split; [ exact Hi' | ]. rewrite !sl_ld by (first [ exact Hj | hfl ]). auto.
  - intros E. destruct (Hcn E) as (y & Hi' & P1). exists y. split; [ exact Hi' | ]. rewrite sl_ld by (first [ exact Hj | hfl ]). exact P1.
Qed.
Lemma mids_ld : forall id b ch z, In id (mids ++ lvl_ids ++ cam_ids ++ aud_ls_ids) -> Genv.find_symbol ge id = Some b -> Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All. intros id b ch z I S. exact (symld id b ch z S (proj1 (forallb_forall _ _) lids_off id I)). Qed.

Lemma an_load : anim_w ge bm m -> anim_w ge bm m1.
Proof using All.
  destruct objs as (km & Rk & _ & Lm & _). intros (ab & bga & bauc & btab & otab & bt & ot & mb & mo & BS & ST).
  destruct BS as (Sab & Sga & Sau & L0 & L8 & Lm2 & Sy & E1 & E2 & E3 & E4 & (E5 & RG) & Z1 & Z2 & Z3 & PR & T & GA & TA & AC & Hbm).
  change MARIOOBJ_OFF with 136 in Lm. rewrite Lm in Lm2. injection Lm2 as <- <-.
  assert (ETS : AnimData.TABSZ = 1680) by reflexivity. assert (EAC : ANIM_COUNT = 209) by reflexivity.
  assert (Ap0 : btab <> P \/ (u otab + AnimData.TABSZ <= N0 \/ N0 + 56000 <= u otab) /\ (u otab + AnimData.TABSZ <= S0 \/ S0 + 110400 <= u otab)).
  { eapply LoadFfw.apart_pools with (P := P) (ab := ab) (z := 0); try eassumption. left. reflexivity. }
  assert (Ap8 : bt <> P \/ (u ot + AnimData.BUFSZ <= N0 \/ N0 + 56000 <= u ot) /\ (u ot + AnimData.BUFSZ <= S0 \/ S0 + 110400 <= u ot)).
  { eapply LoadFfw.apart_pools with (P := P) (ab := ab) (z := 8); try eassumption. right. left. reflexivity. }
  assert (Vtab : Mem.valid_block m btab).
  { destruct T as (T1 & _). eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact T1 | constructor ]. }
  assert (Vbt : Mem.valid_block m bt) by (apply (Mem.perm_valid_block m bt (u ot) Cur Readable); apply PR; change AnimData.BUFSZ with 16384; lia).
  assert (Kt : forall d, 0 <= d -> d + 4 <= AnimData.TABSZ -> Mem.load Mint32 m1 btab (u otab + d) = Mem.load Mint32 m btab (u otab + d)).
  { intros d D1 D2. apply heap_ld; [ exact Vtab | intros id S; exact (proj1 (Sy id btab S) eq_refl) | ]. cbn [size_chunk]. lia. }
  assert (Kg : forall ch o, Mem.load ch m1 bga o = Mem.load ch m bga o) by (intros ch o; exact (symld _ bga ch o Sga eq_refl)).
  exists ab, bga, bauc, btab, otab, bt, ot, Ob, (Ptrofs.repr (km * OW.OSZ)). split.
  - unfold anim_base. rewrite !bm_ld, !(ab_ld ab _ _ Sab).
    refine (conj Sab (conj Sga (conj Sau (conj L0 (conj L8 (conj Lm (conj Sy (conj E1 (conj E2 (conj E3 (conj E4 (conj (conj E5 _) (conj Z1 (conj Z2 (conj Z3 (conj _ (conj _ (conj _ (conj _ (conj _ Hbm)))))))))))))))))))).
    + intros id b I S. split; [ exact (proj1 (RG id b I S)) | ]. eapply LoadFfw.tab_apart1 with (P := P); try eassumption. exact (GlP _ _ S).
    + intros i Hi. exact (Hpm _ _ _ _ Vbt (PR i Hi)).
    + destruct T as (T1 & T2 & T3). unfold tab_ok, AnimData.tab_all. rewrite (Kt 4) by lia. pose proof (Kt 0 ltac:(lia) ltac:(lia)) as K00. rewrite Z.add_0_r in K00. rewrite K00.
      refine (conj T1 (conj T2 _)). intros j o s' Hj. pose proof (AnimData.all_ents_fit j o s' Hj) as (Rj & _).
      rewrite <- !Z.add_assoc, (Kt (8 + 8 * j)), (Kt (12 + 8 * j)), !Z.add_assoc by lia. exact (T3 j o s' Hj).
    + destruct GA as (G1 & G2). split; [ intros o ch z I; rewrite Kg; exact (G1 o ch z I) | ]. intros i Hi. exact (Hpm _ _ _ _ (Mem.perm_valid_block _ _ _ _ _ (G2 i Hi)) (G2 i Hi)).
    + eapply LoadFfw.tab_load with (P := P); try eassumption.
    + intros off b o Ho Hl. rewrite bm_ld in Hl. exact (AC off b o Ho Hl).
  - intros a0 La Ia. rewrite bm_ld in La. apply (anim_st_keep m m1 ab bga bt ot Ob _ (ST a0 La Ia)).
    + apply ab_ld. exact Sab.
    + intros o ch I. cbn [In] in I. destruct I as [E | [E | [E | [E | []]]]]; injection E as <- <-; (apply sl_ld; [ exact Rk | hfl .. ]).
    + intros k rel ch v Hk I. pose proof (bfit_ok k rel ch v Hk I) as Fi. apply heap_ld; [ exact Vbt | intros id S; exact (proj2 (Sy id bt S) eq_refl) | lia ].
Qed.
Lemma lv_load : lvl_w ge m -> lvl_w ge m1.
Proof using All.
  intros LW. apply (lvl_w_unch_c ge m m1); [ | | | | exact LW ].
  - intros b ch z H _. destruct H as [(id & I & S) | (id & I & S)]; apply (mids_ld id b ch z); try exact S; apply in_or_app; right; apply in_or_app; [ left; exact I | right; apply in_or_app; left; exact I ].
  - intros cb co (ga & bad & o & Sg & Lg & Lc). destruct (cam_w_cb ge m (lvl_w_cam ge m LW) ga bad o Sg Lg) as (cb' & co' & Lc' & Pg & _ & (n0 & Ln & _) & _ & Cp).
    rewrite Lc in Lc'. injection Lc' as <- <-.
    assert (Vb : Mem.valid_block m cb) by (eapply Mem.valid_access_valid_block; eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Ln | constructor ]).
    apply heap_ld; [ exact Vb | exact (heap_ns cb Pg) | ].
    destruct (Cp SL._sSurfacePool 110400 bsp P so (or_introl eq_refl) Ssp (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L)) as [N | Q1]; [ left; congruence | ].
    destruct (Cp SL._sSurfaceNodePool 56000 bnp P no (or_intror (or_introl eq_refl)) Snp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L)) as [N | Q2]; [ left; congruence | ].
    right. unfold CAM_SZ in *. cbn [size_chunk]. lia.
  - intros ab Sab z _. exact (ab_ld ab _ _ Sab).
  - apply (aud_w_unch ge m m1); [ | exact (lvl_w_aud ge m LW) ]. intros b ch z (id & I & S). apply (mids_ld id b ch z); [ | exact S ]. do 3 (apply in_or_app; right). exact I.
Qed.
Theorem phi_load : phiw lp bm m -> phiw lp bm m1.
Proof using All.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  split; [ exact (hi_load H1) | split; [ exact (wo_load H4 H2) | split; [ exact (mo_load H3) | split; [ | split; [ exact (us_load H5) | split; [ exact (an_load H6) | exact (lv_load H7) ] ] ] ] ] ].
  eapply LoadFfw.ffw_load with (P := P) (Tv := Tv); try eassumption.
  intros o Lo. destruct objs as (km & Rk & Nk & Lm & _). change FFW_OBJ with MARIOOBJ_OFF in Lo. rewrite Lm in Lo. injection Lo as <-. rewrite (Uj km Rk). unfold OW.OSZ, OW.NSLOT in *. lia.
Qed.

Context {pf : ClearKeep.PFlag}.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Sbc : Genv.find_symbol ge mario._gControllers = Some bc.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr m1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
Theorem pc_load : ClearKeep.Pobjc lp bm bc oc0 SafeB m -> OW.obj_w ge bm m1 -> ClearKeep.Pobjc lp bm bc oc0 SafeB m1.
Proof using All.
  intros (Ok & Ph & HD & Hst & _ & _) W1. pose proof (phi_load Ph) as P1. pose proof (proj1 (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) as Nb.
  assert (LM : forall id b, Genv.find_symbol ge id = Some b -> In id mids -> forall ch z, Mem.load ch m1 b z = Mem.load ch m b z) by (intros id b S I ch z; exact (mids_ld id b ch z (in_or_app _ _ _ (or_introl I)) S)).
  split; [ | split; [ exact P1 | split; [ | split; [ | split; [ exact (phiw_surf_apart lp bm _ m1 P1) | exact W1 ] ] ] ] ].
  - destruct Ok as (Hv & Hnt & M). split; [ exact (Plt_Ple_trans _ _ _ Hv Nb) | split; [ intros v Lv; rewrite bm_ld in Lv; exact (Hnt v Lv) | ] ].
    apply (MWF_real_transfer lp bm bc oc0 SafeB (sym_ne _ _ _ _ Sbc Sbm eq_refl) m m1); [ | | | exact R7' | | exact M ].
    + intros b H. exact (Plt_Ple_trans _ _ _ H Nb).
    + intros v Lv. rewrite bm_ld in Lv. exact (mwf_real_inp lp bm bc oc0 SafeB m M v Lv).
    + intros ch x ofs v Hx Lv. destruct Hx as [ (-> & _) | [ -> | [ H | [ H | [ H | [ (gid & Hkt & H) | H ] ] ] ] ] ].
      * rewrite bm_ld in Lv. exact Lv.
      * rewrite (LM _ _ Sbc) in Lv by (cbn; tauto). exact Lv.
      * rewrite (LM _ _ H) in Lv by (cbn; tauto). exact Lv.
      * rewrite (LM _ _ H) in Lv by (cbn; tauto). exact Lv.
      * rewrite (LM _ _ H) in Lv by (cbn; tauto). exact Lv.
      * rewrite (LM _ _ H) in Lv; [ exact Lv | ]. unfold mids. apply in_or_app. right. exact (MarioModel.MtxfBody.mem_id_In _ _ Hkt).
      * rewrite (LM _ _ H) in Lv by (cbn; tauto). exact Lv.
    + intros _. destruct P1 as (_ & _ & _ & _ & _ & _ & LW). exact (lvl_w_aud _ _ LW).
  - destruct Ok as (_ & _ & HM). pose proof HM as (_ & _ & R2 & _). rewrite <- HD. unfold a_down_real. rewrite (bm_ld Mptr 156).
    destruct (Mem.load Mptr m bm 156) as [v0 |] eqn:E; [ | reflexivity ]. destruct v0; try reflexivity. destruct (R2 _ _ eq_refl) as (-> & _).
    rewrite (LM _ _ Sbc) by (cbn; tauto). reflexivity.
  - refine (ClearKeep.ps_map lp m m1 Hst _). clear Hst. intros Hst bp v0 Hbp Hl0. rewrite (LM _ _ Hbp) in Hl0 by (cbn; tauto).
    destruct (Hst bp v0 Hbp Hl0) as [Hz | (pb & po & -> & Hpb0 & Hk & Hal)]; [ left; exact Hz | right ]. rewrite Sob in Hpb0. injection Hpb0 as <-.
    exists Ob, po. split; [ reflexivity | split; [ exact Sob | split; [ | exact Hal ] ] ]. intros kk Hkk. destruct Hal as (j & Hj & Ej). specialize (Hk kk Hkk). cbn [Mem.loadv] in Hk |- *.
    assert (Hkr : 35 <= kk <= 37) by (cbn in Hkk; lia).
    assert (Eu : u (Ptrofs.add po (Ptrofs.repr (136 + 4 * kk))) = j * OW.OSZ + (136 + 4 * kk)).
    { rewrite Ptrofs.add_unsigned, Ej, (Ptrofs.unsigned_repr (136 + 4 * kk)) by (change Ptrofs.max_unsigned with 4294967295; lia).
      unfold OW.OSZ. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295; lia. }
    rewrite Eu in Hk |- *. rewrite slot_ld; [ exact Hk | exact Hj | lia | hfl | right; hfl ].
Qed.
End S.
