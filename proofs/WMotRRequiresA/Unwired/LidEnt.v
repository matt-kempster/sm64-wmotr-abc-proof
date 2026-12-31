(* LidEnt.v -- what a live lid's update starts with: LidUpd's section context as one record (CTX), read off the objects        *)
(* phase's invariant (ctx_of, LidEntry's proof), and LidPi.PI at the script word where the update starts (pi_start).           *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA Require SlotUpd BhvStep LidPlace WMotRLevel FpuFloor FpuValue FfWorld ObjRing CtrClosed CtrBox AudioInv.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPi.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Record CTX (pool la fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid) (BL : block) : Prop := {
  c_p : Genv.find_symbol G OLP._gObjectPool = Some pool;
  c_l : Genv.find_symbol G OLP._gObjectListArray = Some la;
  c_f : Genv.find_symbol G OLP._gFreeObjectList = Some fl;
  c_b : Genv.find_symbol G area._gObjParentGraphNode = Some bpg;
  c_gl : Genv.find_symbol G OLP._gObjectLists = Some gol;
  c_co : Genv.find_symbol G OB._gCurrentObject = Some bco;
  c_Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB;
  c_cc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc;
  c_np : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp;
  c_sp : Genv.find_symbol G SL._sSurfacePool = Some bsp;
  c_na : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna;
  c_sa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa;
  c_dp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp;
  c_k : 0 <= k0 < NSLOT;
  c_v0 : vst lp pool la gmo PB no so m0 rs k0;
  c_e0 : est lp pool la fl gol m0 rs fs;
  c_sv : sav_ok lp m0;
  c_lc : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0);
  c_rv : rd_view G m0 = Some v;
  c_hh : holdv v = true;
  c_rl : rd_lid m0 pool k0 = Some l;
  c_lv : live l = true;
  c_bl : Genv.find_symbol G LIDM = Some BL;
  c_mh : mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m0;
  c_9 : exists x y z, LidUpd.E9 lp pool PB no so bnp bsp bna bsa bdp k0 m0 l x y z;
  c_kk : LidUpd.Kc0 pool bco PB no so bnp bsp bsa bdp k0 m0;
  c_vk : vm_ok G pool m0 k0;
  c_ms : l_off l = 32 -> LidUpd.MS pool k0 BL m0 }.

Section C.
Variables (pool la fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid) (BL : block).
Hypothesis CT : CTX pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL.
Notation PI := (LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL).
Notation oo := (k0 * OSZ).
Lemma lid_b : forall st, In st vm_tab -> v_s st = LIDS -> (v_i st <= 12)%nat.
Proof using Type.
  intros st I E. pose proof (LidUpd.lid_at st I E) as Q. cbn [LidUpd.wtab map fst In] in Q.
  repeat (destruct Q as [Q | Q]; [ rewrite <- Q; lia | ]). destruct Q.
Qed.
(* the script word where the update starts: 0, or 8 once the init has run *)
Theorem word0 : forall st, In st vm_tab -> v_s st = LIDS -> BhvStep.Vo lp pool oo m0 st -> l_off l = 4 * Z.of_nat (v_i st) /\ (v_i st = 0 \/ v_i st = 8)%nat.
Proof using All.
  intros st Hst HQ HV. destruct CT.
  assert (S : exists st1, In st1 vm_tab /\ LidUpd.QL st1 /\ BhvStep.Vo lp pool oo m0 st1 /\ l_off l = 4 * Z.of_nat (v_i st1) /\ (v_i st1 = 0 \/ v_i st1 = 8)%nat)
    by (eapply LidUpd.start_st; eassumption).
  destruct S as (st1 & J1 & Q1 & ((b1 & S1 & L1) & _) & O1 & I1). destruct HV as ((b & S & L) & _).
  rewrite L in L1. assert (E : Ptrofs.repr (4 * Z.of_nat (v_i st)) = Ptrofs.repr (4 * Z.of_nat (v_i st1))) by (clear - L1; congruence). pose proof (lid_b st Hst HQ) as B. pose proof (lid_b st1 J1 Q1) as B1.
  apply (f_equal Ptrofs.unsigned) in E. assert (Em : Ptrofs.max_unsigned = 4294967295) by reflexivity.
  rewrite !Ptrofs.unsigned_repr in E by lia. assert (Es : v_i st = v_i st1) by lia.
  rewrite Es. exact (conj O1 I1).
Qed.
Theorem pi_start : forall st m, In st vm_tab -> v_s st = LIDS -> BhvStep.Vo lp pool oo m0 st -> fr (SlotUpd.PRg pool k0) m0 m -> SlotUpd.act_kept pool k0 m0 m -> PI (v_i st) m.
Proof using All.
  intros st m Hst HQ HV F0 Ak. destruct (word0 st Hst HQ HV) as (O & I8). destruct CT.
  assert (F1 : fr (LidUpd.PRg pool k0) m0 m)
    by (refine (fr_impl _ _ _ _ _ F0); intros b z _ (Eb & D); split; [ exact Eb | exists (z - oo); split; [ lia | exact D ] ]).
  assert (F2 : fr (LidUpd.RAg pool bcc k0) m0 m) by (apply (fr_impl _ _ _ _ (fun b z _ h => LidUpd.prg_ra pool bcc k0 b z h) F1)).
  assert (R0 : LidUpd.Rst lp pool la bco PB no so k0 m0 rs (live l) (l_a l) (l_p l) (l_t l) m0) by (eapply LidUpd.rst0; eassumption).
  assert (Eap : l_a l = l_p l) by (eapply proj1; eapply LidUpd.apt0; eassumption).
  assert (A1 : LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l m).
  { split; [ exact F2 | ]. destruct R0 as [K (A1 & A2 & A3) P (g & G1 & G2)].
    assert (Kp : forall d x, In d [332; 396; 340] -> Mem.load Mint32 m0 pool (oo + d) = Some x -> Mem.load Mint32 m pool (oo + d) = Some x).
    { destruct Ak as [Ak | (a & p & Na & L1 & L2)]; [ exact Ak | exfalso ]. rewrite A2 in L1. rewrite P in L2. injection L1 as <-. injection L2 as <-. apply Na. rewrite Eap. reflexivity. }
    assert (K' : LidUpd.rk lp pool la PB no so k0 m0 rs m)
    by (refine (LidUpd.rk_fr lp pool la gmo c_p0 c_l0 PB c_Gl0 no so k0 m0 rs c_v1 m0 m _ K);
      exact (fr_impl _ _ _ _ (fun b z _ h => LidUpd.ra_fk lp pool PB no so bcc c_cc0 k0 b z h) F2)).
    constructor.
    - exact K'.
    - split; [ eapply LidUpd.rk_cur; eassumption | split; [ exact (Kp 332 _ (or_introl eq_refl) A2) | exact (Kp 340 _ (or_intror (or_intror (or_introl eq_refl))) A3) ] ].
    - exact (Kp 396 _ (or_intror (or_introl eq_refl)) P).
    - exists g. split; [ | exact G2 ]. apply (fr_keep _ _ _ _ _ _ _ F1 G1). intros i Hi (_ & d & E1 & D). cbn [size_chunk] in Hi. lia. }
  assert (K1 : LidUpd.KK lp pool bco PB no so bnp bsp bsa bdp k0 m0 m).
  { refine (LidUpd.kk_fr lp pool bco PB no so bnp bsp bsa bdp k0 c_k0 m0 _ m0 m F1 _ (conj c_kk0 (Mem.unchanged_on_refl _ _))).
    intros b z h. pose proof (LidUpd.prg_ra pool bcc k0 b z h) as h1. revert b z h1 h. intros b z h1 _. revert b z h1. eapply LidUpd.ra_lv; eassumption. }
  assert (M1 : l_off l = 32 -> LidUpd.MS pool k0 BL m).
  { intros E. apply (fr_keep _ _ _ _ _ _ _ F1 (c_ms0 E)). intros i Hi (_ & d & E1 & D). cbn [size_chunk] in Hi. lia. }
  assert (PQ : LidUpd.Pn lp pool PB no so bnp bsp bna bsa bdp k0 m0 l (LidUpd.Cs l) m).
  { intros x y z E. eapply LidUpd.plc_kd; [ | exact (proj2 (proj2 E)) ]. eapply LidUpd.kd_fr; [ exact F1 | ].
    intros d D (_ & d' & E1 & D'). unfold LidUpd.PRd in D. lia. }
  split; [ | split; [ exact (proj1 F1) | ] ]; cbn [v_i]; destruct I8 as [E | E]; rewrite E in O |- *; cbn [LidUpd.Ist LidUpd.Cst].
  - exact (conj O (conj A1 K1)).
  - change (4 * Z.of_nat 8) with 32 in O. unfold LidUpd.rm. rewrite O. cbn [Z.eqb andb]. exact (conj A1 (conj K1 (M1 O))).
  - exact PQ.
  - change (4 * Z.of_nat 8) with 32 in O. unfold LidUpd.rm. rewrite O. exact PQ.
Qed.
End C.
Theorem ctx_of : forall pool la fl gol gmo sdp gdi bm bco m rs fs k v l PB no so bnp bsp bna bsa bdp,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
  Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna -> Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa ->
  Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  In k (nth 9 rs []) -> runs G pool m k LIDS = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  sav_ok lp m -> LidUpd.LD0 lp PB no so bnp bsp bna bsa bdp m ->
  rd_view G m = Some v -> holdv v = true -> rd_lid m pool k = Some l -> live l = true ->
  LidPlace.holdp G m -> exists bcc bpg BL, CTX pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k m rs fs v l BL.
Proof.
  intros pool la fl gol gmo sdp gdi bm bco m rs fs k v l PB no so bnp bsp bna bsa bdp Hp Hl Hf Hgl Hmo Hco Snp Ssp Sna Ssa Sdp L2 L1 W Au N Ik Rk Lc Cam Sv LD Rv Hh Rl Lv HP.
  assert (S : forall q g w, Linking.linkorder q lp -> (prog_defmap q) ! g = Some w -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g w Lo D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g w Lo D)).
  pose proof (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  pose proof (ring_rng pool la m rs 9 k Vr ltac:(unfold NLIST; lia) Ik) as Hk0.
  destruct (S behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  destruct (ow_ter _ _ _ _ _ _ _ _ _ _ _ _ W) as (_ & _ & _ & Co & _ & Mh). pose proof Mh as (BL & SBL & _).
  assert (Gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N)).
  assert (Pv : Mem.valid_block m PB) by (destruct LD as (_ & lo & n & a & _ & _ & _ & B & _); exact (SurfObj.l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  pose proof (ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) as SO.
  assert (Ro : Ptrofs.unsigned (Ptrofs.repr (k * OSZ)) = k * OSZ).
  { apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. unfold OSZ, NSLOT in *. lia. }
  destruct (CtrClosed.cl_of G pool m bdp (Ptrofs.repr (k * OSZ)) SO Sdp) as (P' & no' & so' & HPg & _ & (b1 & S1 & C1) & (b2 & S2 & C2) & CLx).
  { intros b o L. rewrite Ro in L. exact (CtrBox.half_np _ _ _ _ _ (ow_n24 _ _ _ _ _ _ _ _ _ _ _ _ W k Hk0) L b o eq_refl). }
  rewrite Ssp in S1. injection S1 as <-. rewrite Snp in S2. injection S2 as <-. rewrite L1 in C1. rewrite L2 in C2. injection C1 as <- <-. injection C2 as <-.
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q HPg)). }
  destruct (ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ W) as (a & (b3 & S3 & La) & _). rewrite Ssa in S3. injection S3 as <-.
  assert (Kk : LidUpd.Kc0 pool bco PB no so bnp bsp bsa bdp k m).
  { eexists. exists (Int.signed a). constructor; [ exact CLx | exact L2 | exact L1 | rewrite Int.repr_signed; exact La | exact Lc | exact Pv | exact (Gv _ _ Sdp) | exact (Gv _ _ Hp) ]. }
  destruct (ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3). pose proof (Bh k Ic) as Bhk.
  pose proof (ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) as Vk. pose proof (ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) as Ct.
  assert (M0 : l_off l = 32 -> Mem.load Mint32 m pool (k * OSZ + 536) = Some (Vptr BL (Ptrofs.repr 0))).
  { intros E. pose proof Rk as Rk'. unfold runs in Rk'. destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | |b w]|] eqn:Lk; try discriminate Rk'.
    apply sym_is_sound in Rk'. pose proof Rl as Rl'. unfold rd_lid in Rl'. cbv zeta in Rl'. rewrite Lk in Rl'.
    assert (Ew : Ptrofs.unsigned w = 32).
    { repeat match type of Rl' with context [zs ?x] => destruct (zs x); cbn in Rl'; [ | discriminate Rl' ] end. injection Rl' as <-. exact E. }
    unfold ld32 in Lk. rewrite ObjWorld.CM.load_eq in Lk.
    destruct (proj2 (Co k Ic) b w Rk' Lk ltac:(unfold COLL_OFF; lia)) as (mb & Sm & Lm). rewrite SBL in Sm. injection Sm as <-. exact Lm. }
  assert (V0 : vst lp pool la gmo PB no so m rs k).
  { constructor; [ exact Vr | exact Nr | exact Ik | exact Rk | | | ].
    - intros j Hj. destruct (ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ].
      exists b, o. exact L.
    - destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. exact (conj I1 L).
    - exact (cam_ok_w lp PB no so m bnp bsp Cam Snp Ssp L2 L1). }
  assert (E0 : est lp pool la fl gol m rs fs).
  { constructor; [ exact (ow_free _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Nd | exact (ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W)
      | exact (ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | intros _; exact (proj1 (AudioInv.aud_w_eq _ _) Au) | exact N ]. }
  assert (H9 : exists x y z, LidUpd.E9 lp pool PB no so bnp bsp bna bsa bdp k m l x y z) by (eapply LidUpd.lid_e9; eassumption).
  exists bcc, bpg, BL. constructor; assumption.
Qed.
End S.
