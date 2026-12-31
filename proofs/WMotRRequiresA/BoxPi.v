(* BoxPi.v -- BoxHold's IST / ISTx (the box's own cells, its place, the surface lists) word by word: BoxTurn's hypotheses        *)
(* Pcu, Ppf, Pstep, Pnat and Ini.  CTX packs the context of BoxNat's section NAT; LidPi, LidEnt are the lid's.                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require surface_load area behavior_actions.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld ObjRing LidHold LidView.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf SurfObj OtherKeep SlotUpd BoxLoad BoxHold BoxNat.
From SM64.Proofs.WMotRRequiresA Require BhvStep LidPlace LidUpd SurfTov FpuFloor FpuValue SpawnWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module OLP := LidReal.OLP.
Module OB := LidStep.OB.
Module BS := BhvStep.BS.
Module SL := surface_load.
Notation P05 := (fun a t : Z => 0 <= a <= 5 /\ 0 <= t <= Int.max_signed).
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Section C.
Variables pool la bco bcc PB BB fl bpg gol : block.
Variables (no so : ptrofs) (bnp bsp bna bsa bdp : block) (k0 : Z) (rs : list (list Z)) (x y z : Z) (m0 : mem) (a0 t0 : Z).
Notation oo := (k0 * OSZ).
Notation GL := (BoxNat.GLs lp pool la bco PB fl gol no so bnp bsp bna bsa bdp k0 rs).
Notation GX := (BoxNat.BZG lp PB no so bnp bsp bna bsa bdp).
(* the box's update began at m0, in action a0 at timer t0, with its place at (x, y, z) *)
Record CTX : Prop := {
  c_p : Genv.find_symbol G OLP._gObjectPool = Some pool;
  c_l : Genv.find_symbol G OLP._gObjectListArray = Some la;
  c_co : Genv.find_symbol G OB._gCurrentObject = Some bco;
  c_cc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc;
  c_f : Genv.find_symbol G OLP._gFreeObjectList = Some fl;
  c_b : Genv.find_symbol G area._gObjParentGraphNode = Some bpg;
  c_gl : Genv.find_symbol G OLP._gObjectLists = Some gol;
  c_bb : Genv.find_symbol G BOXM = Some BB;
  c_Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB;
  c_np : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp;
  c_sp : Genv.find_symbol G SL._sSurfacePool = Some bsp;
  c_na : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna;
  c_sa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa;
  c_dp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp;
  c_ly : pool_lay no so;
  c_k : 0 <= k0 < NSLOT;
  c_r : rings m0 pool la = Some rs;
  c_i : In k0 (nth 9 rs []);
  c_v : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b;
  c_pv : Mem.valid_block m0 PB;
  c_xyz : In (x, y, z) box_xyz;
  c_at : P05 a0 t0 }.
Definition PI : nat -> mem -> Prop := BoxHold.IST lp pool la bco PB BB no so k0 rs x y z m0 GL GX a0 t0.
Definition PX : nat -> mem -> Prop := BoxHold.ISTx lp pool la bco PB no so k0 rs x y z m0 GX a0 t0.
Hypothesis CT : CTX.
Ltac ct := destruct CT as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 (Q22 & Q23)].
Lemma nat_np : forall m t m' vr a t1, 0 <= a <= 5 -> 0 <= t1 <= Int.max_signed -> BoxHold.PRE lp pool la bco PB no so k0 rs x y z m0 GL True a t1 m -> BoxHold.MS pool BB k0 m ->
  eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_exclamation_box_loop) [] t m' vr -> BoxHold.NP lp pool la bco bcc PB no so k0 rs x y z GX a t1 m m'.
Proof. ct. eapply BoxNat.nat_ok; eassumption. Qed.
Lemma gs : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr (BoxHold.Ow pool bcc k0) m m' -> GL m -> GL m' /\ BoxHold.SQk lp pool k0 m m'.
Proof. ct. eapply BoxNat.gss; eassumption. Qed.
Lemma gx : forall F m m', BoxHold.quiet lp PB F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> GX m -> GX m' /\ BoxHold.SQk lp pool k0 m m'.
Proof. ct. eapply BoxNat.gxg; eassumption. Qed.
Lemma pi_cu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> PI i m -> PI i m'.
Proof.
  intros i m m' R. pose proof gs as A. pose proof gx as B. ct. eapply BoxHold.ist_cu; try eassumption. exact (SlotUpd.ks_cu lp pool bcc k0 m m' R).
Qed.
Lemma px_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> PX i m -> PX i m'.
Proof.
  intros i m m' (U & _). pose proof gx as B. ct. eapply BoxHold.x_cu; try eassumption.
  split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b q (_ & N) _. split; [ intros E; exact (N (or_introl E)) | ]. intros (E & H). apply N. right. split; [ exact E | ]. unfold O_CMD, O_STK in H. lia.
Qed.
Lemma pi_step : forall st w m m1 l st', In st vm_tab -> v_s st = BOXS -> word_at BOXS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 BOXS (v_i st) w m m1 -> PI (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else PI (v_i st') m1.
Proof. pose proof gs as A. pose proof nat_np as B. ct. eapply BoxHold.box_step; eassumption. Qed.
Lemma pi_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = BOXS -> word_at BOXS (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> PI (v_i s0) m ->
  nth_error (words BOXS) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> BhvStep.vmc G bcc pool oo m st -> BhvStep.vmc G bcc pool oo m1 st.
Proof. pose proof nat_np as B. ct. eapply BoxHold.box_nat; eassumption. Qed.
(* the entry: box_core's I0 *)
Lemma pi_ini : forall l i, rd_lid m0 pool k0 = Some l -> l_a l = a0 -> l_t l = t0 -> (l_off l = 32 -> BoxHold.MS pool BB k0 m0) ->
  LidPlace.placed m0 pool oo (LidPlace.boxW x y z) (LidPlace.boxT x y z) -> (l_a l = 2 -> l_t l <> 0 -> SurfTov.scales pool oo m0 2) -> LidPlace.boxs m0 pool oo y l ->
  BW lp pool bco k0 m0 -> GL m0 -> (i = 8%nat /\ l_off l = 32 \/ i = 0%nat /\ l_off l = 0) ->
  forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> PI i m.
Proof.
  intros l i Rl Ea Et M0 PL SC [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12] Bw0 Gs0 Hi m R K. pose proof gs as A. ct.
  destruct (rd_lid_inv _ _ _ _ Rl) as (_ & (g & G1 & _) & A1 & A2 & A3 & _). rewrite CM.load_eq in G1, A1, A2, A3. rewrite <- B1 in A2.
  rewrite Ea in *. rewrite Et in *.
  assert (P0 : BoxHold.PRE lp pool la bco PB no so k0 rs x y z m0 GL (l_off l = 32) a0 t0 m0).
  { constructor; [ apply Ple_refl | exact (hk_refl lp pool la PB no so rs k0 m0 Q17) | apply BoxHold.sq_refl | exact Bw0 | exact Gs0 | | exact (BoxHold.Build_Cb _ _ _ _ _ _ _ _ _ PL SC B5 B6 B7 B8 B9 B10) ].
    constructor; [ exact A1 | exact A2 | exact A3 | exact B11 | exact B12 ]. }
  assert (KW : forall D : Z -> Prop, (forall d, D d -> ~ (336 <= d < 344 \/ 348 <= d < 356 \/ 396 <= d < 400) ) -> LidUpd.KDg pool k0 D m0 m).
  { intros D HD. eapply BoxHold.kd_ow; [ exact R | ]. intros b q (_ & D') _ N. pose proof (HD _ N). lia. }
  assert (P : BoxHold.PRE lp pool la bco PB no so k0 rs x y z m0 GL (l_off l = 32) a0 t0 m).
  { refine (BoxHold.pre_ow lp pool la bco bcc PB no so Q1 Q2 Q3 Q4 Q9 k0 rs x y z m0 Q17 Q18 GL A (l_off l = 32) (l_off l = 32) a0 t0 m0 m (fr_impl _ _ _ _ _ R) P0 _ _).
    { intros b q _ (E & D). right. split; [ exact E | lia ]. }
    - destruct K as [K | (a & p & N & L1 & L2)].
      + constructor; [ exact (K 332 _ (or_introl eq_refl) A1) | exact (K 396 _ (or_intror (or_introl eq_refl)) A2) | exact (K 340 _ (or_intror (or_intror (or_introl eq_refl))) A3) | | ].
        * destruct B11 as (g1 & GG & GZ). exists g1. split; [ | exact GZ ]. apply (fr_keep _ _ _ _ _ _ _ R GG). intros j Wj (_ & D). cbn [size_chunk] in Wj. unfold O_FLAGS in Wj. lia.
        * refine (LidUpd.blv_kd pool k0 (fun d => 116 <= d < 118 \/ 324 <= d < 328) m0 m a0 (KW _ _) (fun d D => D) B12). intros; lia.
      + exfalso.
        change (Mem.load Mint32 m0 pool (oo + 332) = Some (Vint (Int.repr a0))) in A1. change (Mem.load Mint32 m0 pool (oo + 396) = Some (Vint (Int.repr a0))) in A2.
        rewrite A1 in L1. rewrite A2 in L2. injection L1 as <-. injection L2 as <-. exact (N eq_refl).
    - apply (BoxHold.cb_all pool k0 x y z _ a0 t0 (fun d => ~ (336 <= d < 344 \/ 348 <= d < 356 \/ 396 <= d < 400)) m0 m); [ apply KW; intros d D; exact D | unfold BoxHold.Dn; intros; lia | eapply BoxHold.p_cb; exact P0 ]. }
  destruct P as [P1 P2 P3 P4 P5 P6 [C1 C2 C3 C4 C5 C6 C7 C8]].
  destruct Hi as [(-> & O) | (-> & O)]; unfold PI; cbn [BoxHold.IST].
  - split; [ constructor; try assumption; constructor; try assumption; intros _; exact (C6 O) | ].
    eapply BoxHold.ms_fr; [ exact R | intros b q (_ & D) _; lia | exact (M0 O) ].
  - split; [ destruct B4 as [B4 | (_ & B4)]; [ lia | exact B4 ] | ].
    constructor; try assumption; constructor; try assumption; intros h; destruct h.
Qed.
End C.
End S.
