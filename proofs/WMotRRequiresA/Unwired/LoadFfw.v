(* LoadFfw.v -- FfWorld.ffw and AnimWorld.tab_off after a load of any mesh, from LidLoad.buf_pool. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load surface_collision mario level_update object_list_processor.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld AnimData AnimWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfTov SurfObj SurfLocm SurfWhich SurfFull SurfPut SurfAdds LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff LoadData LidLoad.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.
Module SL := surface_load.

Section S.
Variable ge : genv.
Variable bm : block.
Variable P : block.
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
Variables (Ob : block) (oo : Z).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Variables (m m1 : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z) (Tv : vx -> Prop).
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo (SurfLocm.Sl Ob oo) m m1 n n' a a' obj c.

Lemma Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Proof using All. intros x b S ->. pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. Qed.
Lemma NXP : forall z, ~ SurfLocm.Sl Ob oo P z.
Proof using All. intros z I. pose proof (Gl _ _ Sob) as N. unfold SurfLocm.Sl, SurfLocm.Sq, Fxf, rng in I. destruct I as [[(E & _) | (E & _)] | [(E & _) | (E & _)]]; congruence. Qed.

(* the footprint names five blocks *)
Lemma foot_b : forall b z, SurfObj.Fld P no so bna bsa bdp lo n n' a a' b z \/ SurfLocm.Sl Ob oo b z ->
  b = bna \/ b = bsa \/ b = bdp \/ b = P \/ (b = Ob /\ (oo + 2 <= z < oo + 4 \/ oo + 80 <= z < oo + 84 \/ oo + 412 <= z < oo + 416 \/ oo + 540 <= z < oo + 604)).
Proof using All.
  intros b z [F | F].
  - unfold SurfObj.Fld, rng in F. destruct F as [(-> & _) | [(-> & _) | [(-> & _) | [(k & _ & -> & _) | [(-> & _) | (-> & _)]]]]]; tauto.
  - unfold SurfLocm.Sl, SurfLocm.Sq, Fxf, rng in F. do 4 right. destruct F as [[(-> & F) | (-> & F)] | [(-> & F) | (-> & F)]]; (split; [ reflexivity | lia ]).
Qed.
Lemma ld_eq : forall ch b z, Mem.valid_block m b -> b <> P -> b <> bna -> b <> bsa -> b <> bdp ->
  (b = Ob -> z + size_chunk ch <= oo + 2 \/ (oo + 4 <= z /\ z + size_chunk ch <= oo + 80) \/ (oo + 84 <= z /\ z + size_chunk ch <= oo + 412)
     \/ (oo + 416 <= z /\ z + size_chunk ch <= oo + 540) \/ oo + 604 <= z) ->
  Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All.
  intros ch b z V N1 N2 N3 N4 N5. pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as (_ & U).
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i Hi. split; [ exact V | ]. intros F. apply foot_b in F.
  destruct F as [F | [F | [F | [F | (F & D)]]]]; try congruence. specialize (N5 F). lia.
Qed.
Lemma sym_ld : forall x b ch z, Ple (Genv.genv_next ge) (Mem.nextblock m) -> Genv.find_symbol ge x = Some b ->
  forallb (fun y => negb (Pos.eqb x y)) [SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated; SL._gDynamicSurfacePartition; object_list_processor._gObjectPool] = true ->
  Mem.load ch m1 b z = Mem.load ch m b z.
Proof using All.
  intros x b ch z V S E. cbn [forallb] in E. rewrite !andb_true_iff in E. destruct E as (E1 & E2 & E3 & E4 & _).
  assert (D : forall y b', negb (Pos.eqb x y) = true -> Genv.find_symbol ge y = Some b' -> b <> b').
  { intros y b' Ne S' <-. rewrite (Genv.genv_vars_inj _ _ _ S S'), Pos.eqb_refl in Ne. discriminate Ne. }
  apply ld_eq; [ | exact (Gl _ _ S) | exact (D _ _ E1 Sna) | exact (D _ _ E2 Ssa) | exact (D _ _ E3 Sdp) | intros Q; destruct (D _ _ E4 Sob Q) ].
  pose proof (Genv.genv_symb_range _ _ S). unfold Mem.valid_block, Plt, Ple in *. lia.
Qed.

(* a range off both pools *)
Lemma apart_pools : forall ab z k b o, buf_pool ge m -> Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> In (z, k) ab_ptrs ->
  Mem.load Mint32 m ab z = Some (Vptr b o) -> b <> P \/ (Ptrofs.unsigned o + k <= N0 \/ N0 + 56000 <= Ptrofs.unsigned o) /\ (Ptrofs.unsigned o + k <= S0 \/ S0 + 110400 <= Ptrofs.unsigned o).
Proof using All.
  intros ab z k b o B Sa I Lb.
  pose proof (B ab z k b o _ _ bsp P so Sa I Lb (or_introl eq_refl) Ssp (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L)) as K1.
  pose proof (B ab z k b o _ _ bnp P no Sa I Lb (or_intror (or_introl eq_refl)) Snp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L)) as K2.
  unfold apart_rg in *. destruct K1 as [K1 | K1]; [ left; exact K1 | ]. destruct K2 as [K2 | K2]; [ left; exact K2 | right; split; lia ].
Qed.
Lemma rl_off : forall d, buf_pool ge m -> ffw_facts ge bm m d -> pool_off P no so (ff_rl_of bm d).
Proof using All.
  intros d B F b o s I. rewrite ffw_rregs in I. cbn [In] in I.
  repeat (destruct I as [E | I]; [ injection E as <- <- <- | ]); [ .. | destruct I ];
    first [ exact (apart_pools _ 8 BUFSZ _ _ B (ff_S5 _ _ _ _ F) (or_intror (or_introl eq_refl)) (ff_Lb _ _ _ _ F))
          | left; eapply Gl; destruct F; eassumption ].
Qed.
Lemma treg_off : forall ab bt ot, buf_pool ge m -> Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab ->
  Mem.load Mint32 m ab 0 = Some (Vptr bt ot) -> pool_off P no so (treg bt ot).
Proof using All.
  intros ab bt ot B Sa Lb b o s I. destruct I as [E | []]. injection E as <- <- <-.
  exact (apart_pools _ 0 TABSZ _ _ B Sa (or_introl eq_refl) Lb).
Qed.

(* the lists after the load *)
Lemma lists1 : forall hd, part_head ge m1 hd -> exists ns ss, nl P no m1 hd ns ss
  /\ forall s, on_list m1 hd s -> exists i, 0 <= i < 2300 /\ s = Vptr P (Ptrofs.repr (S0 + 48 * i)).
Proof using All.
  intros hd (id & bp & o & Hi & Hs & Lh). pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as St.
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ St id bp _ hd (conj Hi Hs) Lh) as (ns & ss & K & _ & J). exists ns, ss. split; [ exact K | ].
  intros s O. destruct (J _ (on_nl _ _ (lay0 no so LY) _ _ _ _ K _ O)) as (i & Hj & E). exists i. split; [ lia | exact E ].
Qed.
Theorem part_off1 : forall vs, pool_off P no so vs -> part_off ge m1 vs.
Proof using All.
  intros vs PO hd H. pose proof (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) as V1.
  destruct (lists1 hd H) as (ns & ss & K & J). split; [ exact (nl_off P no so LY vs hd ns ss m1 PO V1 K) | ].
  intros b o O. destruct (J _ O) as (i & Hi & E). injection E as -> ->. exact (slot_roff P no so LY vs i PO Hi).
Qed.
Theorem tab_apart1 : forall b, b <> P -> tab_apart ge m1 b.
Proof using All.
  intros b N hd H. pose proof (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr)) as V1.
  destruct (lists1 hd H) as (ns & ss & K & J). split; [ exact (nl_wf P no so LY (fun b' => b' = b) hd ns ss m1 (fun E => N (eq_sym E)) V1 K) | ].
  intros b1 o O. destruct (J _ O) as (i & _ & E). injection E as -> _. congruence.
Qed.
Theorem tab_load : forall ab bt ot, buf_pool ge m -> Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab ->
  Mem.load Mint32 m ab 0 = Some (Vptr bt ot) -> tab_off ge m1 bt ot.
Proof using All. intros ab bt ot B Sa Lb. exact (part_off1 _ (treg_off ab bt ot B Sa Lb)). Qed.
Theorem buf_load : Ple (Genv.genv_next ge) (Mem.nextblock m) -> buf_pool ge m -> buf_pool ge m1.
Proof using All.
  intros V. apply buf_pool_same.
  - intros b S z _. exact (sym_ld _ _ _ _ V S eq_refl).
  - intros id k bs I S. unfold cam_pools in I. cbn [In] in I.
    repeat (destruct I as [E | I]; [ injection E as <- <-; exact (sym_ld _ _ _ _ V S eq_refl) | ]). destruct I.
Qed.

Hypothesis Ad : adds ge P no so bdp Tv m m1 a a'.
Hypothesis Hpm : forall b z k p, Mem.valid_block m b -> Mem.perm m b z k p -> Mem.perm m1 b z k p.
Hypothesis HT : forall i, a <= i < a' -> Mem.load Mint16signed m1 P (S0 + 48 * i) = Some (Vint Int.zero).
Hypothesis Fs : floor_in_slab Tv.
Hypothesis Cs : ceil_in_slab Tv.
Hypothesis CL : forall g, closed_by g m -> (forall id b, Genv.find_symbol ge id = Some b -> g b <> None) -> exists g', inject_incr g g' /\ closed_by g' m1.
(* the running slot is not Mario's *)
Hypothesis NM : forall o, Mem.load Mint32 m bm FFW_OBJ = Some (Vptr Ob o) -> oo + 608 <= Ptrofs.unsigned o \/ Ptrofs.unsigned o + 608 <= oo.

Theorem ffw_load : buf_pool ge m -> ffw ge bm m -> ffw ge bm m1.
Proof using All.
  intros B (Hgn & (d & F) & (D1 & D2 & D3)).
  pose proof (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as (Nb & _). pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as St.
  destruct (CL _ (ff_HC _ _ _ _ F) (ff_HS _ _ _ _ F)) as (g' & I & C1).
  assert (Inc : forall b, fw_gp d b <> None -> g' b <> None).
  { intros b N. destruct (fw_gp d b) as [(b1 & d1) |] eqn:E; [ rewrite (I _ _ _ E); discriminate | destruct (N eq_refl) ]. }
  assert (SBM : forall ch z, Mem.load ch m1 bm z = Mem.load ch m bm z) by (intros ch z; exact (sym_ld _ bm ch z Hgn (ff_Sbm _ _ _ _ F) eq_refl)).
  pose proof (ff_Spool _ _ _ _ F) as So. rewrite Sob in So. injection So as Eo. pose proof (ff_Lo _ _ _ _ F) as Lo. rewrite <- Eo in Lo. pose proof (NM _ Lo) as Ap.
  assert (VO : Mem.valid_block m Ob) by (pose proof (Genv.genv_symb_range _ _ Sob); unfold Mem.valid_block, Plt, Ple in *; lia).
  assert (NOs : forall y b', Genv.find_symbol ge y = Some b' -> Pos.eqb object_list_processor._gObjectPool y = false -> Ob <> b').
  { intros y b' S' Ne <-. rewrite (Genv.genv_vars_inj _ _ _ Sob S'), Pos.eqb_refl in Ne. discriminate Ne. }
  assert (LO : forall ch z, Ptrofs.unsigned (fw_oo d) <= z -> z + size_chunk ch <= Ptrofs.unsigned (fw_oo d) + 608 -> Mem.load ch m1 Ob z = Mem.load ch m Ob z).
  { intros ch z Z1 Z2. apply ld_eq; [ exact VO | exact (Gl _ _ Sob) | exact (NOs _ _ Sna eq_refl) | exact (NOs _ _ Ssa eq_refl) | exact (NOs _ _ Sdp eq_refl) | ].
    intros _. pose proof (size_chunk_pos ch). lia. }
  refine (ffw_rebuild ge bm m m1 d g' F (Ple_trans _ _ _ Hgn Nb) Nb Inc C1 _ _ _ _ _).
  - intros id b Hi S. apply (sym_ld id b _ _ Hgn S). destruct Hi as [<- | [<- | [<- | []]]]; reflexivity.
  - refine (wff_load ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo _ m m1 n n' a a' obj c NXP Hn Ha L Gr PG Hpm HT _ (fw_gp d) g' _ (rl_off d B F) Inc (ff_W _ _ _ _ F)).
    intros bp z S I1. pose proof (foot_b bp z (or_intror I1)) as Q. 
    destruct I1 as [[(E & _) | (E & _)] | [(E & _) | (E & _)]]; exact (NOs _ _ S eq_refl (eq_sym E)).
  - destruct (data_load ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo _ m m1 n n' a a' obj c Tv NXP Hn Ha L Gr Ad Fs Cs D1 D2) as (Q1 & Q2).
    exact (conj Q1 (conj Q2 (lst_pool ge P no so bnp bsp bna bsa bdp lo m1 n' a' LY PG (proj2 Ha) Snp Ssp St))).
  - intros ch b z [(-> & _) | [(-> & _) | [(-> & -> & i & Hi & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (-> & -> & ->)]]]]].
    + apply SBM.
    + exact (sym_ld _ _ _ _ Hgn (ff_S5 _ _ _ _ F) eq_refl).
    + rewrite <- Eo. unfold FFW_COLL. apply LO; cbn [size_chunk]; lia.
    + rewrite <- Eo. unfold FFW_THROW. apply LO; cbn [size_chunk]; lia.
    + rewrite <- Eo. unfold FFW_HH. apply LO; cbn [size_chunk]; lia.
    + rewrite <- Eo. unfold FFW_HD. apply LO; cbn [size_chunk]; lia.
  - apply (ffw_surf_ok_kept ge bm m m1 d F). intros z ch _. apply SBM.
Qed.
End S.
