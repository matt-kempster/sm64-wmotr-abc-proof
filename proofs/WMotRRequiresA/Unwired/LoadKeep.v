(* LoadKeep.v -- the invariant after a load of any mesh by a slot that runs bhvCannonClosed or a box script: LoadObj.ow_load and      *)
(* LoadPhi.pc_load with their premises read off the invariant.  m, m1 are the run's memories, g, h the ghosts.                      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load surface_collision mario level_update object_list_processor.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 MWFReal SpawnInit.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec FfWorld AnimData AnimWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ClearKeep StepFree SpawnNv NvTab BhvStep BhvVM SlotHole PollKeep CollWalk FfComplete.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff LoadData LidLoad.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadSurf LoadPhi LoadObj LoadNv LoadSwap LoadTy.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module SL := surface_load.
Module PK := PollKeep.
Module SH := SlotHole.

(* SlotHole.obj_w_holeP with its third premise at m only: the core batch proves it *)
Definition holeM : Prop := forall (m m' : mem) (ge : genv) (pool : block) (k0 : Z),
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

(* ObjExit.nvB_closed for a memory that may have grown *)
Lemma nv_closed : forall (P : block -> Prop) gp g m, closed_by gp g -> BhvStep.nvB P g m ->
  Ple (Mem.nextblock g) (Mem.nextblock m) -> (forall b, P b -> gp b <> None) -> closed_by gp m.
Proof.
  intros P gp g m Hc (PB & NC) En HP. pose proof Hc as (Hflat & Hi).
  assert (Vm : forall x x' d, gp x = Some (x', d) -> Mem.valid_block g x)
    by (intros x x' d E; exact (closed_valid_mapped _ _ _ _ _ Hc E)).
  assert (Vgm : forall x, Mem.valid_block g x -> Mem.valid_block m x) by (intros x V; exact (Plt_Ple_trans _ _ _ V En)).
  split; [ exact Hflat | ].
  constructor.
  - constructor.
    + intros b1 b2 d ofs k p E Hp. destruct (Hflat _ _ _ E) as (-> & ->). rewrite Z.add_0_r. exact Hp.
    + intros b1 b2 d ch ofs p E _. destruct (Hflat _ _ _ E) as (_ & ->). apply Z.divide_0_r.
    + intros b1 ofs b2 d E Hp. destruct (Hflat _ _ _ E) as (-> & ->). rewrite Z.add_0_r.
      assert (Vb : Plt b1 (Mem.nextblock g)) by exact (Vm _ _ _ E).
      destruct (BhvStep.memval_eq_dec (ZMap.get ofs ((Mem.mem_contents m) !! b1))
                                      (ZMap.get ofs ((Mem.mem_contents g) !! b1))) as [Eq | Ne].
      * rewrite Eq. assert (Hp0 : Mem.perm g b1 ofs Cur Readable) by exact (proj1 (PB b1 ofs Cur Readable Vb) Hp).
        pose proof (Mem.mi_memval _ _ _ (Mem.mi_inj _ _ _ Hi) b1 ofs b1 0 E Hp0) as Mv.
        rewrite Z.add_0_r in Mv. exact Mv.
      * pose proof (NC b1 ofs Vb Hp Ne) as Ok.
        destruct (ZMap.get ofs ((Mem.mem_contents m) !! b1)) as [ | bt | v q n ]; [ constructor | constructor | ].
        constructor. destruct v as [ | | | | | b i ]; try constructor.
        cbn [BhvStep.pmvok] in Ok. pose proof (HP _ Ok) as Mb.
        destruct (gp b) as [[b' d'] |] eqn:Eb; [ | congruence ].
        destruct (Hflat _ _ _ Eb) as (-> & ->). econstructor; [ exact Eb | symmetry; exact (Ptrofs.add_zero i) ].
  - intros x Hnv. apply (Mem.mi_freeblocks _ _ _ Hi). intros Hv. exact (Hnv (Vgm x Hv)).
  - intros x x' d E. apply (Vgm x'). exact (Mem.mi_mappedblocks _ _ _ Hi x x' d E).
  - intros b1 b1' d1 b2 b2' d2 o1 o2 Hne E1 E2 _ _. left.
    destruct (Hflat _ _ _ E1) as (-> & _). destruct (Hflat _ _ _ E2) as (-> & _). exact Hne.
  - intros x x' d ofs E _. destruct (Hflat _ _ _ E) as (_ & ->). pose proof (Ptrofs.unsigned_range_2 ofs). lia.
  - intros b1 ofs b2 d k p E Hp. left. destruct (Hflat _ _ _ E) as (-> & ->). rewrite Z.add_0_r in Hp. exact Hp.
Qed.

Section S.
Variable lp : Clight.program.
Notation ge := (lp_ge lp).
Variables bm P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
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
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Sbc : Genv.find_symbol ge mario._gControllers = Some bc.
Hypothesis scrS : forall b, BhvStep.scr_b lp b -> SafeB b.
Hypothesis gsvS : forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol ge x = Some b -> SafeB b.
Variables (g h : mem) (n n' a a' : Z) (c : Z -> Z) (Tv : vx -> Prop).
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo g n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo (SurfLocm.Sl Ob oo) g h n n' a a' (OW.slot_v Ob k0) c.
Hypothesis Ad : LoadTy.addsT ge P no so bdp Tv g h a a'.
Hypothesis PB : BhvStep.pback g h.
(* LoadNv.load_nv, moved to the ghosts *)
Hypothesis NV : forall S : block -> Prop, (forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol ge x = Some b -> S b) -> (forall b, BhvStep.scr_b lp b -> S b) ->
  SpawnNv.R7 S g -> S P -> BhvStep.nvC S g h.
Hypothesis Fs : floor_in_slab Tv.
Hypothesis Cs : ceil_in_slab Tv.
Hypothesis B : buf_pool ge g.
Hypothesis Bd : OW.NS <= a /\ a' <= OW.NS + OW.DS.
Hypothesis Rn : OW.runs ge Ob g k0 OW.BOXS = true \/ OW.runs ge Ob g k0 OW.LIDS = true.
Hypothesis Vk : OW.sp_vm ge Ob g k0.
Hypothesis Rg : forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la -> OW.rings g Ob la = Some rs -> In k0 (concat rs).
Hypothesis HM : holeM.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Hypothesis Pg : A g.

(* the static partition is never empty (the death plane), so the pools' block is in every closed set that holds the partition *)
Lemma p_in : forall S : block -> Prop, (forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol ge x = Some b -> S b) ->
  (forall b ofs b' o', S b -> Mem.loadv Mint32 g (Vptr b ofs) = Some (Vptr b' o') -> S b') -> S P.
Proof using All.
  intros S HS R. destruct Pg as (_ & (_ & _ & _ & (_ & (d & F) & _) & _) & _).
  pose proof (ff_W _ _ _ _ F) as (_ & _ & _ & _ & _ & _ & _ & D).
  destruct (D 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Sb & Lh & (s & On & _) & _).
  assert (Ph : phead ge surface_collision._gStaticSurfacePartition bp) by (split; [ left; reflexivity | exact Sb ]).
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp _ hd Ph Lh) as (ns & ss & K & _).
  inversion K as [E1 E2 E3 | o ns1 s1 ss1 nx I1 I2 I3 I4 E1 E2 E3]; subst; [ inversion On | ].
  refine (R bp _ P o (HS _ bp _ Sb) Lh). vm_compute. reflexivity.
Qed.
Lemma nm : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 g bm MARIOOBJ_OFF = Some (OW.slot_v Ob k) -> k <> k0.
Proof using All.
  intros k Rk Lm ->. destruct Pg as (_ & _ & _ & _ & _ & (p1 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & _ & _ & _ & _ & _ & _ & C)).
  rewrite Sob in S1. injection S1 as <-. destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & _ & Lg & Lb & _).
  rewrite Lm in Lb. rewrite <- Lb in Lg. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 Lg) as (sm & _ & Es & ((b & Sb & Lc) & _)).
  unfold OW.runs, OW.ld32 in Rn. rewrite Interp.CMem.load_eq, Lc in Rn. unfold OW.sym_is in Rn. rewrite Es in Sb.
  destruct Rn as [R | R]; (match type of R with match ?x with _ => _ end = _ => destruct x as [b'|] eqn:S'; [ | discriminate R ] end);
    apply Pos.eqb_eq in R; subst b'; pose proof (Genv.genv_vars_inj _ _ _ Sb S') as Q; vm_compute in Q; discriminate Q.
Qed.
Lemma av : forall j, In j OW.ANGV -> Mem.load Mint32 g Ob (k0 * OW.OSZ + RAW_OFF + 4 * j) = Some (Vint Int.zero).
Proof using All.
  destruct Pg as (_ & _ & _ & _ & _ & (p1 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C)).
  rewrite Sob in S1. injection S1 as <-.
  exact (proj1 (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) k0 (Rg la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))) Rn).
Qed.
Theorem keep_load : A h.
Proof using All.
  pose proof (proj1 (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) as Nb. destruct Ad as (Ad0 & HT).
  pose proof Pg as ((_ & _ & HMW) & (_ & _ & _ & (Nx & _) & _) & _ & _ & _ & How).
  assert (Hpm : forall b z k p, Mem.valid_block g b -> Mem.perm g b z k p -> Mem.perm h b z k p) by (intros b z k p V Q; exact (proj2 (PB b z k p V) Q)).
  assert (LC : (forall b, SafeB b -> Mem.valid_block g b) /\ (forall b ofs b' o', SafeB b -> Mem.loadv Mint32 g (Vptr b ofs) = Some (Vptr b' o') -> SafeB b')).
  { split; [ exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HMW) | intros b ofs b' o' Hb L0; exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HMW Hb L0) ]. }
  assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr h (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
  { exact (BhvStep.closed_nvB SafeB SafeB g h (conj PB (NV SafeB gsvS scrS LC (p_in SafeB gsvS (proj2 LC)))) (fun b H => H) (proj1 LC) (proj2 LC)). }
  assert (CL : forall j, closed_by j g -> (forall id b, Genv.find_symbol ge id = Some b -> j b <> None) -> exists j', inject_incr j j' /\ closed_by j' h).
  { intros j Hcl Hsy. exists j. split; [ apply inject_incr_refl | ]. pose (S := fun b : block => j b <> None).
    assert (HS : SpawnNv.R7 S g).
    { split; [ | intros b ofs b' o' Hb' L0; exact (closed_load j g Mptr b _ _ Hcl Hb' L0) ].
      intros b Hb'. unfold S in Hb'. destruct (j b) as [[b1 d] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ Hcl E). }
    assert (GS : forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol ge x = Some b -> S b) by (intros x b _ Sx; exact (Hsy x b Sx)).
    refine (nv_closed S j g h Hcl (conj PB (NV S GS _ HS (p_in S GS (proj2 HS)))) Nb (fun b H => H)). intros b (s & _ & Ss). exact (Hsy s b Ss). }
  assert (OWh : OW.obj_w ge bm h).
  { eapply LoadObj.ow_load with (P := P) (Ob := Ob) (k0 := k0) (m := g); try eassumption; [ exact nm | intros _; exact Vk | intros _; exact av ]. }
  eapply LoadPhi.pc_load with (P := P) (Ob := Ob) (k0 := k0) (m := g); try eassumption. exact nm.
Qed.

(* a slot a listed surface names after the load: one named before, or the loader *)
Lemma names_load : forall k, 0 <= k < OW.NSLOT -> StepFree.names ge h Ob k -> StepFree.names ge g Ob k \/ k = k0.
Proof using All.
  intros k Rk (hd & Q & o & Ph & On & Lo). unfold Mem.loadv in Lo.
  assert (Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P) by (intros x b Sx ->; pose proof (Genv.genv_symb_range _ _ Sx); unfold Plt, Ple in *; lia).
  assert (NX : forall z, ~ SurfLocm.Sl Ob oo P z) by (pose proof (Gl _ _ Sob) as N; intros z [[(E & _) | (E & _)] | [(E & _) | (E & _)]]; exact (N (eq_sym E))).
  destruct (ph_back ge P no so LY bnp bsp bna bsa bdp lo (SurfLocm.Sl Ob oo) g h n n' a a' _ c L Gr hd Ph) as (hd0 & Ph0 & K).
  destruct (K _ On) as [(On0 & i & Hi & E) | (i & Hi & E)]; (assert (Eo : o = Ptrofs.repr (S0 + 48 * i)) by congruence); (assert (Eq : Q = P) by congruence); clear E; subst o Q.
  - left. exists hd0, P, (Ptrofs.repr (S0 + 48 * i)). split; [ exact Ph0 | split; [ exact On0 | ] ].
    rewrite <- Lo. symmetry. change (Mem.loadv Mint32 h (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr OW.S_OBJ))) = Mem.loadv Mint32 g (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr OW.S_OBJ)))). eapply (old_ld ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo (SurfLocm.Sl Ob oo) g h n n' a a' _ c NX Hn Ha L Gr); unfold OW.S_OBJ; cbn [size_chunk]; lia.
  - right. pose proof (Ga ge P no so bnp bsp bna bsa bdp lo _ g h n n' a a' _ c Gr) as (G1 & _). pose proof (lay no so LY) as Hl.
    rewrite Ptrofs.add_unsigned, (LoadSurf.sf_u0 no so LY i ltac:(lia)) in Lo. change (Ptrofs.unsigned (Ptrofs.repr OW.S_OBJ)) with 44 in Lo.
    rewrite Ptrofs.unsigned_repr in Lo by (change Ptrofs.max_unsigned with 4294967295; lia). rewrite (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr i Hi) in Lo.
    symmetry. apply (CollWalk.slot_inj Ob k0 k Hk0 Rk). congruence.
Qed.
End S.
