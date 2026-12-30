(* MarioCouV.v -- MarioCou.mario_cou with two things more: the script machine's state at the call of bhv_mario_update (HupdV), and the stage after it *)
(* need only be kept by what the script engine writes WITH its values (Bpf: BhvStep.PfrN), not by any change of its cells. *)
(*   slot_run_t   SlotMore.slot_run_g, the end stage under PfrN; the first stage also knows that a zero oTimer is still zero *)
(*   slot_run_n   the same without the timer *)
(*   mario_couv   QW: any end stage that MarioCou takes (MarioEnd.QB); it only serves the words before the call *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require debug behavior_data object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs Require Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop ObjCensus BhvStep PreKeep PostWalk EnvSwap FpuFloor ObjPhase ObjFloorH MarioCou.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm CtrCell CtrObj CtrLocm.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView SlotUpd.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd SlotMore.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* the update's local filler[4] stays private: no closed set of blocks need hold it, up to the free *)
Lemma undef_all : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof.
  induction l as [| (y, ty) l IH]; intros x v H; cbn [create_undef_temps] in H; [ rewrite PTree.gempty in H; discriminate H | ].
  rewrite PTree.gsspec in H. destruct (peq x y); [ injection H as <-; reflexivity | exact (IH x v H) ].
Qed.
Lemma cou_priv : forall (ge : genv) m0 mA bF le m6 g t le' out, (forall x v, le ! x = Some v -> v = Vundef) -> Mem.alloc m0 0 4 = (mA, bF) ->
  Generic.ClosedMem.closed_by g m0 -> Generic.ClightClosed.syms_mapped ge g ->
  exec_stmt function_entry2 ge (PTree.set BhvStep.BS._filler (bF, tarray tuchar 4) empty_env) le mA (fn_body BhvStep.BS.f_cur_obj_update) t le' m6 out -> ObjPhase.noref ge bF m6.
Proof.
  intros ge m0 mA bF le m6 g t le' out U A C S X. destruct (Generic.ClosedMem.alloc_private _ _ _ _ _ _ C A) as (C1 & N1).
  assert (Nf : EnvSwap.s_nofv BhvStep.BS._filler (fn_body BhvStep.BS.f_cur_obj_update) = true) by (vm_compute; reflexivity).
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := Nf) in X.
  destruct (proj1 (Generic.ClightClosed.exec_closed ge) _ _ _ _ _ _ _ _ X g C1 S) as (g' & I & C6 & _ & _ & Sp).
  - intros id b ty E. rewrite PTree.gempty in E. discriminate E.
  - intros x v L. rewrite (U x v L). constructor.
  - exists g'. split; [ exact C6 | split; [ exact (Generic.ClightClosed.syms_incr _ _ _ I S) | exact (Sp bF (Mem.valid_new_block _ _ _ _ _ A) N1) ] ].
Qed.

Section SLOTN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool bco bcc : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LidUpd.KDg pool k0).
Notation VM := (BhvStep.vmc G bcc pool oo).
Notation PF := (BhvStep.PfrN lp pool oo bcc).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Local Notation Hoc := (sHoc k0 Hk0).
Local Notation Nbp := (sNbp lp pool bcc Hp Hcc).
Local Notation Nbg := (sNbg lp bco bcc Hco Hcc).
Local Notation Npg := (sNpg lp pool bco Hp Hco).
Notation CU := (CU pool bcc k0).
Notation Rgs := (Rgs pool k0).
Notation BW := (BW lp pool bco k0).
Notation PRg := (PRg pool k0).
Notation act_kept := (act_kept pool k0).
Variable S0 : ident.
Variable IST : nat -> mem -> Prop.
Variable ISTx : nat -> mem -> Prop.
Hypothesis Icu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xpf : forall i m m', PF m m' -> ISTx i m -> ISTx i m'.
Hypothesis Xcur : forall i m, ISTx i m -> cur m.
Hypothesis Ibw : forall i m, IST i m -> BW m.
Notation INV := (fun (st : BhvVM.vst) (m : mem) => IST (v_i st) m).
Notation INVx := (fun (st : BhvVM.vst) (m : mem) => ISTx (v_i st) m).
Notation QL := (fun st : BhvVM.vst => v_s st = S0).
Notation row := (BhvStep.cmd_row_op lp pool oo bcc INV INVx QL).
Notation pf_cu := (SlotUpd.pf_cu lp pool bcc k0).
Notation pfk_cu := (SlotUpd.pfk_cu lp pool bcc k0).

(* ---- 1. the whole update, from its rows ---- *)
Section RUN.
Hypothesis tab_s : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Hypothesis Rows : forall op, row op.
Notation PRE := (SlotMore.PRE lp pool bcc k0).
Definition tm0 (m0 m : mem) : Prop := Mem.load Mint32 m0 pool (oo + 340) = Some (Vint Int.zero) -> Mem.load Mint32 m pool (oo + 340) = Some (Vint Int.zero).
Theorem slot_run_t : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BhvStep.BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BhvStep.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr PRg m0 m -> act_kept m0 m -> PRE m0 m -> tm0 m0 m -> IST (v_i st) m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = S0 /\ ISTx (v_i st') m3 /\ BhvStep.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BhvStep.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m' /\ BhvStep.ext st'
    /\ (forall g, Generic.ClosedMem.closed_by g m0 -> Generic.ClightClosed.syms_mapped G g -> ObjPhase.noref G bF m6).
Proof.
  intros m0 t m' vr st H Hst HQ HV Lc gv I0. destruct BhvStep.cou_nofv as (N1 & N2 & N3).
  apply (f_equal (@Some _)) in HQ.   (* inv would substitute S0 away *)
  inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [BhvStep.BS.f_cur_obj_update fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m0 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (HnF : ~ Mem.valid_block m0 bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  assert (FA : fr (fun _ _ => False) m0 mA) by (eapply fr_alloc; exact HA).
  assert (LA : forall ch b z x, Mem.load ch m0 b z = Some x -> Mem.load ch mA b z = Some x) by (intros ch b z x L; exact (fr_keep _ _ _ _ _ _ _ FA L (fun _ _ F => F))).
  assert (VPA : Mem.valid_block mA pool) by (unfold Mem.valid_block; eapply Plt_Ple_trans; [ exact (gv _ _ Hp) | exact (proj1 FA) ]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into X end.
  injection HQ as HQ.
  match type of X with exec_stmt _ _ _ ?LE _ _ _ _ ?MZ _ => assert (PV : forall g, Generic.ClosedMem.closed_by g m0 -> Generic.ClightClosed.syms_mapped G g -> ObjPhase.noref G bF MZ);
    [ intros g C S; eapply (cou_priv G m0 mA bF LE); [ | exact HA | exact C | exact S | exact X ] | ] end.
  { match goal with K : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps BhvStep.BS.f_cur_obj_update fn_params] in K; injection K as K1; rewrite <- K1 end. exact (undef_all (fn_temps BhvStep.BS.f_cur_obj_update)). }
  rewrite BhvStep.cou_split in X.
  apply ObjLoop.app_seq_inv in X as [(q1 & qe1 & qm1 & q2 & XP & XR) | ((q1 & XP) & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ XP BhvStep.cou_plain)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := PreKeep.pre_nofv) in XP.
  destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock mA) Hco Hk0 Npg Nbp mA _ _ _ _ _ _
    (conj (conj (Ple_refl _) (conj (Mem.unchanged_on_refl _ _) (BhvStep.nvB_refl _ _))) (conj VPA (LA _ _ _ _ Lc))) XP)
    as (g1 & ((_ & U1 & _) & _ & C1 & _ & (U2 & _ & _)) & T).
  assert (PG : PRE m0 qm1).
  { destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock m0) Hco Hk0 Npg Nbp m0 _ _ _ _ _ _
      (conj (conj (Ple_refl _) (conj (Mem.alloc_unchanged_on _ _ _ _ _ _ HA) (BhvStep.nvB_alloc _ _ _ _ _ _ HA))) (conj (gv _ _ Hp) (LA _ _ _ _ Lc))) XP)
      as (g2 & (W & _ & _ & C2 & _) & _). exists g2. exact (conj W C2). }
  assert (R : fr PRg mA qm1) by (exact (un_rg pool k0 _ _ _ _ U2 (fun i H => H))).
  assert (R0 : fr PRg m0 qm1) by (eapply fr_trans; [ eapply fr_impl; [ | exact FA ]; intros ? ? _ [] | exact R ]).
  assert (I1 : IST (v_i st) qm1).
  { assert (T0 : tm0 m0 qm1).
    { intros L. apply LA in L. assert (L1 : Mem.load Mint32 g1 pool (oo + 340) = Some (Vint Int.zero)).
      { destruct T as [T | (a & p & _ & _ & _ & (_ & _ & T))]; [ | exact T ].
        change (forall off0, In off0 [332; 396; 340] -> Mem.load Mint32 g1 pool (oo + off0) = Mem.load Mint32 mA pool (oo + off0)) in T.
        rewrite (T 340 (or_intror (or_intror (or_introl eq_refl)))). exact L. }
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ | exact L1 ].
      intros i Hi. cbn [size_chunk] in Hi. split; [ exact (not_eq_sym Nbp) | intros (_ & Q); unfold OW.O_CMD in Q; lia ]. }
    apply (I0 _ R0); [ | exact PG | exact T0 ]. destruct T as [T | (a & p & Nap & L1 & L2 & _)].
    - left. intros d x Hd L. apply LA in L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1).
      + intros i Hi. cbn [size_chunk] in Hi. split; [ exact (not_eq_sym Nbp) | intros (_ & Q); unfold OW.O_CMD in Q; cbn [In] in Hd; lia ].
      + change (Mem.load Mint32 g1 pool (oo + d) = Some x). change (forall off0, In off0 [332; 396; 340] -> Mem.load Mint32 g1 pool (oo + off0) = Mem.load Mint32 mA pool (oo + off0)) in T.
        rewrite (T d Hd). exact L.
    - right. exists a, p. split; [ exact Nap | ].
      assert (Bk : forall d v, Mem.load Mint32 mA pool (oo + d) = Some v -> Mem.load Mint32 m0 pool (oo + d) = Some v)
        by (intros d v L; rewrite <- L; symmetry; exact (Mem.load_alloc_unchanged _ _ _ _ _ HA _ _ _ (gv _ _ Hp))).
      split; apply Bk; assumption. }
  assert (V1 : BhvStep.Vo lp pool oo qm1 st).
  { apply (LidUpd.vo_fr lp pool k0 PRg m0 qm1); [ exact R0 | intros z Hz (_ & D); lia | exact Hst | exact HV ]. }
  apply RA.seq_inv in XR as [(r1 & re1 & rm1 & r2 & Y1 & Y2) | (Y1 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y1 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := N1) in Y1.
  destruct (BhvStep.copyin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st Y1 (bw_o _ _ _ _ _ (Ibw _ _ I1)) V1 Hst) as (_ & HVc & Uc).
  pose proof (Icu _ _ _ Uc I1) as I2.
  assert (Lp : forall le mx tx le' mz out, exec_stmt function_entry2 G (PTree.set BhvStep.BS._filler (bF, tarray tuchar 4) empty_env) le mx BhvStep.DLOOP tx le' mz out ->
    VM mx st -> IST (v_i st) mx -> out = Out_normal /\ exists st', In st' vm_tab /\ v_s st' = S0 /\ VM mz st' /\ ISTx (v_i st') mz /\ BhvStep.ext st').
  { intros lx mx tx ly mz ox Y V I. apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := N2) in Y.
    destruct (BhvStep.dloop lp bco pool oo Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL (fun s l1 s' Is Qs Hs Hin => tab_s s l1 s' Is Qs Hs Hin)
      (fun s m HI => conj (bw_s _ _ _ _ _ (Ibw _ _ HI)) (bw_c _ _ _ _ _ (Ibw _ _ HI))) Rows _ _ _ _ _ _ Y st Hst HQ V I) as (-> & st' & A & B & C & D & E).
    split; [ reflexivity | exact (ex_intro _ st' (conj A (conj B (conj C (conj D E))))) ]. }
  apply RA.seq_inv in Y2 as [(r3 & re3 & rm3 & r4 & Y3 & Y4) | (Y3 & Xn)]; [ | exfalso; exact (Xn (proj1 (Lp _ _ _ _ _ _ Y3 HVc I2))) ].
  destruct (Lp _ _ _ _ _ _ Y3 HVc I2) as (_ & st' & Hst' & HQ' & HV2 & X2 & Xe). clear Lp.
  apply RA.seq_inv in Y4 as [(r5 & re5 & rm5 & r6 & Y5 & Y6) | (Y5 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y5 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := N3) in Y5.
  destruct (BhvStep.copyout lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st' Y5 (Xcur _ _ X2) HV2 Hst') as (_ & V3 & U3).
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BhvStep.cou_ag bF) (3 := PostWalk.post_nofv) in Y6.
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ => rename Hf into HF; rename M into m6 end.
  apply fr_frees in HF.
  assert (FF : fr (fun b _ => b = bF) m6 m') by (eapply fr_impl; [ | exact HF ]; intros b z _ [E | []]; symmetry; exact E).
  do 8 eexists. split; [ exact Hst' | split; [ exact HQ' | split; [ exact (Xpf _ _ _ U3 X2) | split; [ exact V3 | split; [ exact Y6 | split; [ exact HnF | exact (conj FF (conj Xe PV)) ] ] ] ] ] ].
Qed.
Theorem slot_run_n : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BhvStep.BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BhvStep.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr PRg m0 m -> act_kept m0 m -> PRE m0 m -> IST (v_i st) m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = S0 /\ ISTx (v_i st') m3 /\ BhvStep.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BhvStep.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m' /\ BhvStep.ext st'
    /\ (forall g, Generic.ClosedMem.closed_by g m0 -> Generic.ClightClosed.syms_mapped G g -> ObjPhase.noref G bF m6).
Proof.
  intros m0 t m' vr st H Hst HQ HV Lc gv I0. exact (slot_run_t m0 t m' vr st H Hst HQ HV Lc gv (fun m A B C _ => I0 m A B C)).
Qed.
End RUN.
End SLOTN.

Section COU.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool bco bcc : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation CU := (CU pool bcc k0).
Notation BW := (BW lp pool bco k0).
Notation VM := (BhvStep.vmc G bcc pool oo).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation VK m m1 := (MarioCou.VK lp pool bcc k0 m m1).
Notation UPDF := (Internal object_list_processor.f_bhv_mario_update).
Variables QA QW QB : mem -> Prop.
Hypothesis Acu : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> QA m -> QA m'.
Hypothesis Aini : forall st w m m', In st vm_tab -> v_s st = MARIOS -> word_at MARIOS (v_i st) = Some w -> MarioCou.ISTO pool k0 st w m m' -> fr (MarioCou.INI pool k0) m m' -> (LidPlace.bstill m pool oo -> LidPlace.bstill m' pool oo) -> QA m -> QA m'.
Hypothesis Ahb : forall m m1 m2, Mem.store Mfloat32 m pool (oo + 504) MarioCou.F37 = Some m1 -> Mem.store Mfloat32 m1 pool (oo + 508) MarioCou.F160 = Some m2 -> QA m -> QA m2.
Hypothesis Abw : forall m, QA m -> BW m.
Hypothesis Wcu : forall m m', fr CU m m' -> QW m -> QW m'.
Hypothesis Wal : forall m m' b, ~ Mem.valid_block m b -> fr (fun b' _ => b' = b) m m' -> QW m -> QW m'.
Hypothesis Wbw : forall m, QW m -> BW m.
Hypothesis Wgv : forall m, QW m -> forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Hypothesis Wdbg : forall m, QA m \/ QW m -> forall b, Genv.find_symbol G MarioCou.DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
Hypothesis Hupd : forall m t m1 vr, QA m -> eval_funcall function_entry2 G m UPDF [] t m1 vr -> QW m1 /\ VK m m1.
Hypothesis Bpf : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> QB m -> QB m'.
Hypothesis Bal : forall m m' b, ~ Mem.valid_block m b -> fr (fun b' _ => b' = b) m m' -> QB m -> QB m'.
Hypothesis Bqw : forall m, QB m -> QW m.
Hypothesis HupdV : forall m t m1 vr st, QA m -> In st vm_tab -> v_s st = MARIOS -> v_i st = 9%nat -> VM m st -> eval_funcall function_entry2 G m UPDF [] t m1 vr -> QB m1.

Notation ISW := (MarioCou.IS QA QW).
Notation IXW := (MarioCou.ISx QW).
Notation IS := (MarioCou.IS QA QB).
Notation ISx := (MarioCou.ISx QB).
Notation row := (BhvStep.cmd_row_op lp pool oo bcc (fun st m => IS (v_i st) m) (fun st m => ISx (v_i st) m) (fun st => v_s st = MARIOS)).
Lemma is_w : forall i m, IS i m -> ISW i m.
Proof. intros i m. unfold MarioCou.IS. destruct (i <=? 9)%nat; [ auto | exact (Bqw m) ]. Qed.
Lemma is_bw : forall i m, IS i m -> BW m.
Proof. intros i m. unfold MarioCou.IS. destruct (i <=? 9)%nat; [ exact (Abw m) | intros H; exact (Wbw m (Bqw m H)) ]. Qed.
Lemma pfk : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof. intros m m' R. eapply BhvStep.pfk_n; [ exact (sNpg lp pool bco Hp Hco) | exact (sNbp lp pool bcc Hp Hcc) | exact (sNbg lp bco bcc Hco Hcc) | exact R ]. Qed.
Lemma is_cu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IS i m -> IS i m'.
Proof. intros i m m' R. unfold MarioCou.IS. destruct (i <=? 9)%nat; [ exact (Acu m m' R) | exact (Bpf m m' (pfk m m' R)) ]. Qed.
Lemma wrows : forall op, BhvStep.cmd_row_op lp pool oo bcc (fun st m => ISW (v_i st) m) (fun st m => IXW (v_i st) m) (fun st => v_s st = MARIOS) op.
Proof.
  apply (SlotMore.srows2 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 MARIOS ISW IXW).
  - eapply MarioCou.is_cu; eassumption.
  - exact (fun _ => Wcu).
  - eapply MarioCou.is_bw; eassumption.
  - exact MarioCou.m_ops.
  - eapply MarioCou.istep; eassumption.
  - eapply MarioCou.inat; eassumption.
  - eapply MarioCou.no30.
Qed.
(* past the call: MarioCou's steps, with nothing before the call *)
Notation FA := (fun _ : mem => False).
Lemma dbg_b : forall m, FA m \/ QB m -> forall b, Genv.find_symbol G MarioCou.DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
Proof. intros m [[] | H]. exact (Wdbg m (or_intror (Bqw m H))). Qed.
Lemma i_9 : forall Q R i m, (9 < i)%nat -> MarioCou.IS Q R i m = R m.
Proof. intros Q R i m H. unfold MarioCou.IS. destruct (Nat.leb_spec i 9); [ lia | reflexivity ]. Qed.
Lemma row9 : row 9.
Proof.
  intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. cbv beta in HQ, HI. pose proof (is_bw _ _ HI) as B.
  assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat 9) = Some BhvStep.BS._bhv_cmd_end_loop) by (vm_compute; reflexivity).
  rewrite E in Hid. injection Hid as <-. rewrite (BhvStep.fun_bs lp H12 BhvStep.BS._bhv_cmd_end_loop BhvStep.BS.f_bhv_cmd_end_loop ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev. clear E.
  destruct (BhvStep.ctl_step lp H12 bco pool oo Hco (sHoc k0 Hk0) (sNpg lp pool bco Hp Hco) bcc Hcc (sNbp lp pool bcc Hp Hcc) (sNbg lp bco bcc Hco Hcc) (scr_pool lp pool Hp) bco (sNpg lp pool bco Hp Hco)
    9 BhvStep.BS.f_bhv_cmd_end_loop 1 m st w t m' vr ltac:(unfold BhvStep.ctl_handler; do 7 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split ] ] ].
  - change (QB m'). refine (Bpf m m' (pfk m m' U) _). rewrite HQ in Hw. pose proof (proj1 (MarioCou.m_at vm_tab MarioCou.m_tab st Hst HQ)) as Ix. apply (MarioCou.w_at _ w Ix) in Hw. unfold MarioCou.ws in Hw. cbn [In] in Hw.
    assert (X : v_i st = 13%nat) by (repeat (destruct Hw as [W | Hw]; [ injection W as X <-; first [ symmetry; exact X | discriminate Ho ] | ]); destruct Hw).
    rewrite X, i_9 in HI by lia. exact HI.
  - right. split; [ reflexivity | ]. right. right. left. reflexivity.
Qed.
Lemma row12 : row 12.
Proof.
  apply (BhvStep.row_call_native lp H12 bco pool oo (sHoc k0 Hk0) (sNpg lp pool bco Hp Hco) bcc Hcc (sNbp lp pool bcc Hp Hcc) (sNbg lp bco bcc Hco Hcc) bco (sNpg lp pool bco Hp Hco) _ _ _
    (fun s m HI => conj (bw_s _ _ _ _ _ (is_bw _ _ HI)) (bw_c _ _ _ _ _ (is_bw _ _ HI))) (fun s m m' H U => is_cu _ m m' U H)).
  intros m st w fid bfn fd t m1 vr HI HV Hst HQ Hw Ho Ha Hfs Hff Hev. cbv beta in *. rewrite HQ in Ha, Hw.
  destruct (MarioCou.m_at vm_tab MarioCou.m_tab st Hst HQ) as (Ix & N).
  assert (Vk : IS (MarioCou.nxt (v_i st)) m1 /\ VK m m1).
  { destruct (MarioCou.nat_at (v_i st) w fid Ix Hw Ho Ha) as [(E & ->) | [(E & ->) | (E & ->)]].
    - assert (R : ISW (MarioCou.nxt (v_i st)) m1 /\ VK m m1) 
        by (exact (MarioCou.nat_run lp H12 pool bcc Hp Hcc k0 QA QW Wal Wgv Wdbg Hupd _ w _ bfn fd m t m1 vr Ix Hw Ho Ha Hfs Hff Hev (is_w _ _ HI))). rewrite E in R |- *. exact R.
    - pose proof Hev as Hu. rewrite (is_fn_of lp _ _ _ (ObjPhase.LO_olp lp H12) MarioCou.dm_upd _ _ Hfs Hff) in Hu. rewrite E in HI |- *. change (QA m) in HI. change (QB m1 /\ VK m m1).
      split; [ exact (HupdV m t m1 vr st HI Hst HQ E HV Hu) | exact (proj2 (Hupd m t m1 vr HI Hu)) ].
    - assert (R : MarioCou.IS FA QB (MarioCou.nxt (v_i st)) m1 /\ VK m m1).
      { refine (MarioCou.nat_run lp H12 pool bcc Hp Hcc k0 FA QB Bal (fun m2 H2 => Wgv m2 (Bqw m2 H2)) dbg_b (fun _ _ _ _ (F : False) => match F with end) _ w _ bfn fd m t m1 vr Ix Hw Ho Ha Hfs Hff Hev _).
        rewrite E in HI |- *. exact HI. }
      rewrite E in R |- *. exact R. }
  split; [ | exact (proj2 Vk st Hst HV) ].
  intros l1 st' Hs Hin. rewrite (proj2 (N l1 st' Hs Hin)). exact (proj1 Vk).
Qed.
Lemma rows : forall op, row op.
Proof.
  intros op. destruct (Z.eq_dec op 9) as [-> | N9]; [ exact row9 | ]. destruct (Z.eq_dec op 12) as [-> | N12]; [ exact row12 | ].
  intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. cbv beta in HQ, HI.
  destruct (wrows op m st w id hb fd t m' vr Hst HQ HV (is_w _ _ HI) Hw Ho Hid Hhb Hfd Hev) as (l & st' & Hs & Hin & HV' & I' & Vr).
  destruct (MarioCou.m_at vm_tab MarioCou.m_tab st Hst HQ) as (Ix & N). pose proof (proj2 (N l st' Hs Hin)) as En. rewrite HQ in Hw. apply (MarioCou.w_at _ w Ix) in Hw. unfold MarioCou.ws in Hw. cbn [In] in Hw.
  assert (X : (v_i st' <= 9)%nat /\ ~ In op BhvStep.brk_ops).
  { rewrite En. repeat (destruct Hw as [W | Hw]; [ injection W as X <-; rewrite <- X; subst op; first [ exfalso; apply N9; reflexivity | exfalso; apply N12; reflexivity
      | split; [ cbn; lia | vm_compute; intros Q; repeat (destruct Q as [Q | Q]; [ discriminate Q | ]); exact Q ] ] | ]). destruct Hw. }
  destruct X as (Le & Nb). destruct Vr as [-> | (_ & Q)]; [ | contradiction ].
  exists l, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
  apply BhvStep.INVv0 in I'. change (IS (v_i st') m'). unfold MarioCou.IS in I' |- *. apply Nat.leb_le in Le. rewrite Le in I' |- *. exact I'.
Qed.
Theorem mario_couv : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BhvStep.BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = MARIOS -> BhvStep.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> SlotMore.PRE lp pool bcc k0 m0 m -> QA m /\ QB m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = MARIOS /\ QB m3 /\ BhvStep.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BhvStep.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m' /\ BhvStep.ext st'
    /\ (forall g, Generic.ClosedMem.closed_by g m0 -> Generic.ClightClosed.syms_mapped G g -> ObjPhase.noref G bF m6).
Proof.
  intros m0 t m' vr st Ev I E V C Gv I0.
  refine (slot_run_n lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 MARIOS IS ISx is_cu (fun _ => Bpf) (fun _ m H => bw_o _ _ _ _ _ (Wbw m (Bqw m H))) is_bw MarioCou.tab_sm rows m0 t m' vr st Ev I E V C Gv _).
  intros m R A Pm. destruct (I0 m R A Pm) as (X & Y). unfold MarioCou.IS. destruct (v_i st <=? 9)%nat; assumption.
Qed.
End COU.
