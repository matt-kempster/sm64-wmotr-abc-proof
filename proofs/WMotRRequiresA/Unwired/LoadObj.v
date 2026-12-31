(* LoadObj.v -- obj_w after a load of any mesh by slot k0 (its script a surface one, not Mario's), from obj_w_holeP with its third premise at m only (holeM). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load surface_collision mario level_update object_list_processor area platform_displacement interaction.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 MWFReal SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld AnimData AnimWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ClearKeep PlatformKeep PollKeep SlotHole BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import NoAActions.
From SM64.Proofs Require MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff LoadData LidLoad.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadFfw LoadSurf LoadPhi.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Module OW := ObjWorld.
Module SL := surface_load.

(* a range of the slot off the loader's own cells *)
Module PK := PollKeep.
Module SH := SlotHole.
Lemma ids_off : forallb (fun x => existsb (Pos.eqb x) PK.ow_xc || forallb (fun y => negb (Pos.eqb x y)) LoadPhi.lids) PK.ow_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma scr_off : forallb (fun x => forallb (fun y => negb (Pos.eqb x y)) LoadPhi.lids) (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) = true.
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
Variables (m m1 : mem) (n n' a a' : Z) (c : Z -> Z) (Tv : vx -> Prop).
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo (SurfLocm.Sl Ob oo) m m1 n n' a a' (OW.slot_v Ob k0) c.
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

(* SlotHole.obj_w_holeP, its third premise at m only: the core batch proves it *)
Hypothesis holeM : forall (m m' : mem) (ge : genv) (pool : block) (k0 : Z),
  (forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SH.SPW0 off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off)) ->
  ((forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SH.SPW off (off + size_chunk ch) ->
      Mem.load ch m' pool (k0 * OW.OSZ + off) = Mem.load ch m pool (k0 * OW.OSZ + off))
    \/ (OW.runs ge pool m k0 OW.POLES = true
        /\ (Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE)
            \/ Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr INTERACT_POLE)))
        /\ (forall p, Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_BPARAMS) = Some (Vint p) ->
              Mem.load Mfloat32 m' pool (k0 * OW.OSZ + HITBOX_H_OFF) = Some (f32z (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10))))) ->
  (OW.can_traj ge pool m k0 -> OW.can_traj ge pool m' k0) -> SH.fb0 m' pool (k0 * OW.OSZ) = SH.fb0 m pool (k0 * OW.OSZ) ->
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> forall bm,
  (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
  (OW.cls_surf_at ge pool m m -> OW.cls_surf_at ge pool m' m) ->
  (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
  (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
  (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) -> Genv.find_symbol ge s = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k0 (concat rs)) ->
  (OW.flg_at ge pool m k0 -> OW.flg_at ge pool m' k0) ->
  (OW.runs ge pool m k0 OW.WSPL = true -> Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_TIMER)) ->
  OW.obj_w ge bm m -> OW.obj_w ge bm m'.
Hypothesis Vk : a < a' -> OW.sp_vm ge Ob m k0.
(* the loader's object does not turn: ObjWorld.surf_obj_at asks it of every surface's object *)
Hypothesis Av : a < a' -> forall j, In j OW.ANGV -> Mem.load Mint32 m Ob (k0 * OW.OSZ + RAW_OFF + 4 * j) = Some (Vint Int.zero).
Hypothesis Bd : OW.NS <= a /\ a' <= OW.NS + OW.DS.
Hypothesis Rg : forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings m Ob la = Some rs -> In k0 (concat rs).

Lemma off_ld : forall x b, Genv.find_symbol ge x = Some b -> forallb (fun y => negb (Pos.eqb x y)) LoadPhi.lids = true -> forall ch z, Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All. intros x b S E ch z. eapply LoadFfw.sym_ld with (P := P); eassumption. Qed.
Lemma sl : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ LoadPhi.hf off (off + size_chunk ch)) ->
  Mem.load ch m1 Ob (k * OW.OSZ + off) = Mem.load ch m Ob (k * OW.OSZ + off).
Proof using All.
  assert (Ne : forall y b', Genv.find_symbol ge y = Some b' -> Pos.eqb object_list_processor._gObjectPool y = false -> Ob <> b')
    by (intros y b' S' N <-; rewrite (Genv.genv_vars_inj _ _ _ Sob S'), Pos.eqb_refl in N; discriminate N).
  assert (VO : Mem.valid_block m Ob /\ Ob <> P) by (pose proof (Genv.genv_symb_range _ _ Sob); unfold Mem.valid_block, Plt, Ple in *; split; [ lia | intros E; subst; lia ]).
  intros ch k off A1 A2 H. eapply LoadFfw.ld_eq with (P := P); try eassumption; try tauto; try (eapply Ne; [ eassumption | reflexivity ]).
  intros _. pose proof (size_chunk_pos ch). unfold LoadPhi.hf, OW.OSZ in *. destruct (Z.eq_dec k k0) as [-> | N]; [ destruct H as [H | H]; [ destruct (H eq_refl) | lia ] | ].
  destruct (Z.lt_total k k0) as [Q | [Q | Q]]; [ left; nia | contradiction | do 4 right; nia ].
Qed.
Lemma own : forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> LoadPhi.hf off (off + size_chunk ch) -> Mem.load ch m1 Ob (k0 * OW.OSZ + off) = Mem.load ch m Ob (k0 * OW.OSZ + off).
Proof using All. intros ch off A1 A2 H. exact (sl ch k0 off A1 A2 (or_intror H)). Qed.
Lemma tr : OW.can_traj ge Ob m k0 -> OW.can_traj ge Ob m1 k0.
Proof using All.
  apply OW.can_traj_eq.
  - intros ch off I [-> | ->]; cbn [In OW.traj_offs] in I; repeat (destruct I as [<- | I]; [ apply own; vm_compute; first [ intuition discriminate | tauto ] | ]); destruct I.
  - unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply own; vm_compute; first [ intuition discriminate | tauto ].
Qed.
Lemma ru : forall s, OW.runs ge Ob m1 k0 s = OW.runs ge Ob m k0 s.
Proof using All. intros s. unfold OW.runs, OW.ld32. rewrite !Interp.CMem.load_eq, own; [ reflexivity | unfold LoadPhi.hf, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia .. ]. Qed.
Lemma nx : forall z, ~ SurfLocm.Sl Ob oo P z.
Proof using All.
  assert (N : P <> Ob) by (pose proof (Genv.genv_symb_range _ _ Sob); unfold Plt, Ple in *; intros E; subst; lia).
  intros z [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact (N Q).
Qed.
Theorem ow_load : OW.obj_w ge bm m1.
Proof using All.
  refine (holeM m m1 ge Ob k0 _ _ tr _ Sob bm _ _ _ _ _ _ Rg _ _ How).
  - intros ch k off A1 A2 [H | H]; apply sl; try assumption; [ left; exact H | right; unfold SH.SPW0, LoadPhi.hf in *; lia ].
  - left. intros ch off A1 A2 H. apply own; try assumption. unfold SH.SPW, LoadPhi.hf in *. lia.
  - unfold SH.fb0. rewrite own; [ reflexivity | unfold LoadPhi.hf, OW.O_FLAGS, OW.OSZ; cbn [size_chunk]; lia .. ].
  - intros id b I X S. refine (off_ld id b S _). pose proof (proj1 (forallb_forall _ _) ids_off id I) as Q. cbv beta in Q. rewrite X in Q. exact Q.
  - intros So _. pose proof nx as NX. eapply LoadSurf.surf_obj_load with (P := P) (no := no) (so := so) (lo := lo) (X := SurfLocm.Sl Ob oo) (m := m) (n := n) (n' := n') (a := a) (a' := a') (k0 := k0) (c := c); try eassumption.
    intros k j Hk J. unfold OW.ANGV in J. cbn [In] in J. repeat (destruct J as [<- | J]; [ rewrite <- !Z.add_assoc; apply sl; [ .. | right ]; unfold LoadPhi.hf, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia | ]). destruct J.
  - pose proof nx as NX. eapply LoadSurf.cls_surf_load with (P := P) (no := no) (so := so) (lo := lo) (X := SurfLocm.Sl Ob oo) (m := m) (n := n) (n' := n') (a := a) (a' := a') (k0 := k0) (c := c); eassumption.
  - intros _. pose proof nx as NX. destruct Bd. eapply LoadSurf.ctr_load with (P := P) (no := no) (so := so) (lo := lo) (X := SurfLocm.Sl Ob oo) (m := m) (n := n) (n' := n') (a := a) (a' := a') (k0 := k0) (pool := Ob) (c := c); eassumption.
  - intros z _. exact (off_ld _ bm Sbm eq_refl Mint32 z).
  - intros s b I S. exact (off_ld s b S (proj1 (forallb_forall _ _) scr_off s I)).
  - intros H s I R. rewrite ru in R. destruct (H s I R) as (F & V). split.
    + rewrite own; [ exact F | unfold LoadPhi.hf, OW.O_OFLAGS, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia .. ].
    + intros J. specialize (V J). unfold OW.vel_at, OW.fin_at in *. rewrite !own; [ exact V | unfold LoadPhi.hf, OW.OSZ; cbn [size_chunk]; lia .. ].
  - intros _. apply own; unfold LoadPhi.hf, OW.O_TIMER, OW.OSZ, RAW_OFF; cbn [size_chunk]; lia.
Qed.
End S.
