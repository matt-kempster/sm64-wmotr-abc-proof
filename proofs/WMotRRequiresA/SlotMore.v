(* ======================================================================= *)
(* SlotMore.v -- SlotUpd for the cannon buddy's script.                      *)
(*   slot_run   SlotUpd.slot_upd with its rows as a premise (Rows: one per   *)
(*              opcode), so a script may use any opcode whose row is proved  *)
(*   EFF2, srows2   SlotUpd's rows and those of opcodes 16 (set int), 30     *)
(*              (drop to floor), 35 (hitbox), 39 (load animations), 40       *)
(*              (animate), 47 (interact type); the handlers' runs are        *)
(*              BhvStep.hd_*                                                 *)
(*   tail_cells COU_POST for a still slot, as one frame: only the cells Tq   *)
(*              and the two room counters are written                         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop ObjCensus BhvStep PreKeep PostWalk TailRun TailFoot TailPe SlotHole EnvSwap FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm CtrCell CtrObj CtrLocm.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView SlotUpd.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LU := LidUpd.
Module LP := LidPlace.

Section SLOT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool bco bcc : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Notation VM := (BX.vmc G bcc pool oo).
Notation PF := (BX.PfrN lp pool oo bcc).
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
Hypothesis Icu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xcu : forall i m m', fr CU m m' -> ISTx i m -> ISTx i m'.
Hypothesis Xcur : forall i m, ISTx i m -> cur m.
Hypothesis Ibw : forall i m, IST i m -> BW m.
Notation INV := (fun (st : BhvVM.vst) (m : mem) => IST (v_i st) m).
Notation INVx := (fun (st : BhvVM.vst) (m : mem) => ISTx (v_i st) m).
Notation QL := (fun st : BhvVM.vst => v_s st = S0).
Notation row := (BX.cmd_row_op lp pool oo bcc INV INVx QL).
Notation pf_cu := (SlotUpd.pf_cu lp pool bcc k0).
Notation pfk_cu := (SlotUpd.pfk_cu lp pool bcc k0).

(* ---- 1. the whole update, from its rows ---- *)
Section RUN.
Hypothesis tab_s : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Hypothesis Rows : forall op, row op.
(* the prologue, seen by the ghost: only his PreHole cells differ *)
Definition PRE (m0 m : mem) : Prop := exists g1, (Ple (Mem.nextblock g1) (Mem.nextblock m0) /\ Mem.unchanged_on (BX.Pfr pool oo bcc) g1 m /\ BX.nvB (BX.scr_b lp) g1 m)
  /\ PreKeep.CH pool k0 PreKeep.PreHole (fun _ : block => False) m0 g1.
Theorem slot_run_g : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BX.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr PRg m0 m -> act_kept m0 m -> PRE m0 m -> IST (v_i st) m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = S0 /\ ISTx (v_i st') m3 /\ BX.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BX.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m'.
Proof.
  intros m0 t m' vr st H Hst HQ HV Lc gv I0. destruct BX.cou_nofv as (N1 & N2 & N3).
  apply (f_equal (@Some _)) in HQ.   (* inv would substitute S0 away *)
  inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [BS.f_cur_obj_update fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m0 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (HnF : ~ Mem.valid_block m0 bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  assert (FA : fr (fun _ _ => False) m0 mA) by (eapply fr_alloc; exact HA).
  assert (LA : forall ch b z x, Mem.load ch m0 b z = Some x -> Mem.load ch mA b z = Some x) by (intros ch b z x L; exact (fr_keep _ _ _ _ _ _ _ FA L (fun _ _ F => F))).
  assert (VPA : Mem.valid_block mA pool) by (unfold Mem.valid_block; eapply Plt_Ple_trans; [ exact (gv _ _ Hp) | exact (proj1 FA) ]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into X end.
  injection HQ as HQ.
  rewrite BX.cou_split in X.
  apply ObjLoop.app_seq_inv in X as [(q1 & qe1 & qm1 & q2 & XP & XR) | ((q1 & XP) & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ XP BX.cou_plain)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := PreKeep.pre_nofv) in XP.
  destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock mA) Hco Hk0 Npg Nbp mA _ _ _ _ _ _
    (conj (conj (Ple_refl _) (conj (Mem.unchanged_on_refl _ _) (BX.nvB_refl _ _))) (conj VPA (LA _ _ _ _ Lc))) XP)
    as (g1 & ((_ & U1 & _) & _ & C1 & _ & (U2 & _ & _)) & T).
  assert (PG : PRE m0 qm1).
  { destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock m0) Hco Hk0 Npg Nbp m0 _ _ _ _ _ _
      (conj (conj (Ple_refl _) (conj (Mem.alloc_unchanged_on _ _ _ _ _ _ HA) (BX.nvB_alloc _ _ _ _ _ _ HA))) (conj (gv _ _ Hp) (LA _ _ _ _ Lc))) XP)
      as (g2 & (W & _ & _ & C2 & _) & _). exists g2. exact (conj W C2). }
  assert (R : fr PRg mA qm1) by (exact (un_rg pool k0 _ _ _ _ U2 (fun i H => H))).
  assert (R0 : fr PRg m0 qm1) by (eapply fr_trans; [ eapply fr_impl; [ | exact FA ]; intros ? ? _ [] | exact R ]).
  assert (I1 : IST (v_i st) qm1).
  { apply (I0 _ R0); [ | exact PG ]. destruct T as [T | (a & p & Nap & L1 & L2 & _)].
    - left. intros d x Hd L. apply LA in L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1).
      + intros i Hi. cbn [size_chunk] in Hi. split; [ exact (not_eq_sym Nbp) | intros (_ & Q); unfold OW.O_CMD in Q; cbn [In] in Hd; lia ].
      + change (Mem.load Mint32 g1 pool (oo + d) = Some x). change (forall off0, In off0 [332; 396; 340] -> Mem.load Mint32 g1 pool (oo + off0) = Mem.load Mint32 mA pool (oo + off0)) in T.
        rewrite (T d Hd). exact L.
    - right. exists a, p. split; [ exact Nap | ].
      assert (Bk : forall d v, Mem.load Mint32 mA pool (oo + d) = Some v -> Mem.load Mint32 m0 pool (oo + d) = Some v)
        by (intros d v L; rewrite <- L; symmetry; exact (Mem.load_alloc_unchanged _ _ _ _ _ HA _ _ _ (gv _ _ Hp))).
      split; apply Bk; assumption. }
  assert (V1 : BX.Vo lp pool oo qm1 st).
  { apply (LU.vo_fr lp pool k0 PRg m0 qm1); [ exact R0 | intros z Hz (_ & D); lia | exact Hst | exact HV ]. }
  apply RA.seq_inv in XR as [(r1 & re1 & rm1 & r2 & Y1 & Y2) | (Y1 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y1 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N1) in Y1.
  destruct (BX.copyin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st Y1 (bw_o _ _ _ _ _ (Ibw _ _ I1)) V1 Hst) as (_ & HVc & Uc).
  pose proof (Icu _ _ _ Uc I1) as I2.
  assert (Lp : forall le mx tx le' mz out, exec_stmt function_entry2 G (PTree.set BS._filler (bF, tarray tuchar 4) empty_env) le mx BX.DLOOP tx le' mz out ->
    VM mx st -> IST (v_i st) mx -> out = Out_normal /\ exists st', In st' vm_tab /\ v_s st' = S0 /\ VM mz st' /\ ISTx (v_i st') mz).
  { intros lx mx tx ly mz ox Y V I. apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N2) in Y.
    destruct (BX.dloop lp bco pool oo Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL (fun s l1 s' Is Qs Hs Hin => tab_s s l1 s' Is Qs Hs Hin)
      (fun s m HI => conj (bw_s _ _ _ _ _ (Ibw _ _ HI)) (bw_c _ _ _ _ _ (Ibw _ _ HI))) Rows _ _ _ _ _ _ Y st Hst HQ V I) as (-> & st' & A & B & C & D & _).
    split; [ reflexivity | exact (ex_intro _ st' (conj A (conj B (conj C D)))) ]. }
  apply RA.seq_inv in Y2 as [(r3 & re3 & rm3 & r4 & Y3 & Y4) | (Y3 & Xn)]; [ | exfalso; exact (Xn (proj1 (Lp _ _ _ _ _ _ Y3 HVc I2))) ].
  destruct (Lp _ _ _ _ _ _ Y3 HVc I2) as (_ & st' & Hst' & HQ' & HV2 & X2). clear Lp.
  apply RA.seq_inv in Y4 as [(r5 & re5 & rm5 & r6 & Y5 & Y6) | (Y5 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y5 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N3) in Y5.
  destruct (BX.copyout lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st' Y5 (Xcur _ _ X2) HV2 Hst') as (_ & V3 & U3).
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := PostWalk.post_nofv) in Y6.
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ => rename Hf into HF; rename M into m6 end.
  apply fr_frees in HF.
  assert (FF : fr (fun b _ => b = bF) m6 m') by (eapply fr_impl; [ | exact HF ]; intros b z _ [E | []]; symmetry; exact E).
  do 8 eexists. split; [ exact Hst' | split; [ exact HQ' | split; [ exact (Xcu _ _ _ (pf_cu _ _ U3) X2) | split; [ exact V3 | split; [ exact Y6 | split; [ exact HnF | exact FF ] ] ] ] ] ].
Qed.
Theorem slot_run : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BX.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr PRg m0 m -> act_kept m0 m -> IST (v_i st) m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = S0 /\ ISTx (v_i st') m3 /\ BX.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BX.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m'.
Proof.
  intros m0 t m' vr st H I E V C gv I0. exact (slot_run_g m0 t m' vr st H I E V C gv (fun m R A _ => I0 m R A)).
Qed.

End RUN.

(* ---- 2. six more opcodes ---- *)
Definition ops2 : list Z := ops ++ [16; 30; 35; 39; 40; 47].
Definition op_b2 (st : BhvVM.vst) : bool :=
  match word_at (v_s st) (v_i st) with Some w => existsb (Z.eqb (Z.shiftr w 24)) ops2 | None => true end
  && match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) S0) l | None => true end.
Hypothesis Tab : forallb (fun st => negb (Pos.eqb (v_s st) S0) || op_b2 st) vm_tab = true.
Lemma tab_at2 : forall st, In st vm_tab -> v_s st = S0 -> op_b2 st = true.
Proof. intros st I E. pose proof (proj1 (forallb_forall _ _) Tab st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma tab_s2 : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Proof.
  intros st l st' I E Hs Hin. pose proof (tab_at2 st I E) as Q. unfold op_b2 in Q. rewrite Hs in Q. apply andb_prop in Q as (_ & Q).
  apply Pos.eqb_eq. exact (proj1 (forallb_forall _ _) Q st' Hin).
Qed.
Definition EFF2 (i : nat) (w : Z) (m m1 : mem) : Prop :=
  let op := Z.shiftr w 24 in
  EFF lp pool k0 S0 i w m m1
  \/ op = 16 /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vint (BX.s16_of w)) = Some m1
  \/ op = 30 /\ BX.dtf_post lp pool oo m m1
  \/ op = 35 /\ (exists z m2, word_at S0 (i + 1) = Some z /\ Mem.store Mfloat32 m pool (oo + 504) (Vsingle (Float32.of_int (BX.rngi_of z))) = Some m2
        /\ Mem.store Mfloat32 m2 pool (oo + 508) (Vsingle (Float32.of_int (BX.s16_of z))) = Some m1)
  \/ op = 39 /\ (exists ta oa bt, nth_error (words S0) (i + 1) = Some (Init_addrof ta oa) /\ Genv.find_symbol G ta = Some bt
        /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vptr bt oa) = Some m1)
  \/ op = 40 /\ BX.an_post pool oo m m1 w
  \/ op = 47 /\ (exists a, word_at S0 (i + 1) = Some (Int.unsigned a) /\ Mem.store Mint32 m pool (oo + 136 + 4 * 42) (Vint a) = Some m1).
Hypothesis Istep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF2 (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
Hypothesis Inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m -> nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
(* what find_floor asks where the script drops to the floor *)
Hypothesis Iff : forall i w m, word_at S0 i = Some w -> Z.shiftr w 24 = 30 -> IST i m -> ObjFloorH.ff_ok G m.
Lemma Istep1 : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 S0 (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
Proof.
  intros st w m m1 l st' I E W S I' F. apply (Istep st w m m1 l st' I E W S I'). unfold EFF2. cbv zeta. left. exact F.
Qed.
Ltac hdl op id f Hid Hhb Hfd Hev :=
  let E := fresh "E" in assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id) by (vm_compute; reflexivity);
  rewrite E in Hid; injection Hid as <-;
  rewrite (BX.fun_bs lp H12 id f ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev; clear E.
Ltac pre B := intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev; cbv beta in HQ, HI; pose proof (Ibw _ _ HI) as B.
Lemma step_i2 : forall st w m m1 m' l st', In st vm_tab -> v_s st = S0 -> word_at (v_s st) (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF2 (v_i st) w m m1 -> IST (v_i st) m -> Z.shiftr w 24 <> 9 -> BX.PfkN lp pool oo bcc m1 m' -> IST (v_i st') m'.
Proof.
  intros st w m m1 m' l st' Hst HQ Hw Hs Hin E HI N U. rewrite HQ in Hw. pose proof (Istep st w m m1 l st' Hst HQ Hw Hs Hin E HI) as Q.
  destruct (Z.eqb_spec (Z.shiftr w 24) 9) as [E9 | _]; [ contradiction | ]. exact (Icu _ _ _ U Q).
Qed.
Lemma fin2 : forall op st w m m1 m' l st', Z.shiftr w 24 = op -> op <> 9 -> In st vm_tab -> v_s st = S0 -> word_at (v_s st) (v_i st) = Some w -> succs st = Some l -> In st' l ->
  VM m' st' -> IST (v_i st) m -> BX.PfkN lp pool oo bcc m1 m' -> EFF2 (v_i st) w m m1 ->
  exists l0 st0, succs st = Some l0 /\ In st0 l0 /\ VM m' st0 /\ BX.INVv INV INVx (Vint (Int.repr 0)) st0 m'
    /\ (Vint (Int.repr 0) = Vint (Int.repr 0) \/ (Vint (Int.repr 0) = Vint (Int.repr 1) /\ In op BX.brk_ops)).
Proof.
  intros op st w m m1 m' l st' Ho N Hst HQ Hw Hs Hin V HI U E. rewrite <- Ho in N. exists l, st'.
  split; [ exact Hs | split; [ exact Hin | split; [ exact V | split; [ | left; reflexivity ] ] ] ].
  exact (step_i2 st w m m1 m' l st' Hst HQ Hw Hs Hin E HI N U).
Qed.
Lemma srow16 : row 16.
Proof.
  pre B. hdl 16 BS._bhv_cmd_set_int BS.f_bhv_cmd_set_int Hid Hhb Hfd Hev.
  destruct (BX.hd_set_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  refine (fin2 _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. right. left. exact (conj Ho S1).
Qed.
Lemma srow30 : row 30.
Proof.
  pre B. hdl 30 BS._bhv_cmd_drop_to_floor BS.f_bhv_cmd_drop_to_floor Hid Hhb Hfd Hev.
  destruct (BX.hd_drop_to_floor lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg Hp m st w t m' vr Hst (Iff _ _ _ ltac:(rewrite <- HQ; exact Hw) Ho HI) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  refine (fin2 _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. do 2 right. left. exact (conj Ho S1).
Qed.
Lemma srow35 : row 35.
Proof.
  pre B. hdl 35 BS._bhv_cmd_set_hitbox BS.f_bhv_cmd_set_hitbox Hid Hhb Hfd Hev.
  destruct (BX.hd_set_hitbox lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & z & m1 & m2 & Wz & S1 & S2 & U). rewrite HQ in Wz.
  refine (fin2 _ st w m m2 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. do 3 right. left. split; [ exact Ho | exists z, m1; exact (conj Wz (conj S1 S2)) ].
Qed.
Lemma srow39 : row 39.
Proof.
  pre B. hdl 39 BS._bhv_cmd_load_animations BS.f_bhv_cmd_load_animations Hid Hhb Hfd Hev.
  destruct (BX.hd_load_animations lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & ta & oa & bt & m1 & At & Sbt & S1 & U). rewrite HQ in At.
  refine (fin2 _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. do 4 right. left. split; [ exact Ho | exists ta, oa, bt; exact (conj At (conj Sbt S1)) ].
Qed.
Lemma srow40 : row 40.
Proof.
  pre B. hdl 40 BS._bhv_cmd_animate BS.f_bhv_cmd_animate Hid Hhb Hfd Hev.
  destruct (BX.hd_animate lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  refine (fin2 _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. do 5 right. left. exact (conj Ho S1).
Qed.
Lemma srow47 : row 47.
Proof.
  pre B. hdl 47 BS._bhv_cmd_set_interact_type BS.f_bhv_cmd_set_interact_type Hid Hhb Hfd Hev.
  destruct (BX.hd_set_interact_type lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & a & m1 & Wa & S1 & U).
  refine (fin2 _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF2; cbv zeta. do 6 right. split; [ exact Ho | exists a; rewrite HQ in Wa; exact (conj Wa S1) ].
Qed.
Lemma srows2 : forall op, row op.
Proof.
  intros op. destruct (in_dec Z.eq_dec op ops2) as [I | N].
  - cbn [ops2 ops app In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]]]]];
  [ exact (srow0 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact (srow8 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact (srow9 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Xcu Ibw Istep1)
      | exact (srow12 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1 Inat)
      | exact (srow14 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact (srow17 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact (srow42 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact (srow45 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IST ISTx Icu Ibw Istep1)
      | exact srow16 | exact srow30 | exact srow35 | exact srow39 | exact srow40 | exact srow47 ].
  - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. pose proof (tab_at2 st Hst HQ) as Q. unfold op_b2 in Q. rewrite Hw, Ho in Q.
    apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I.
Qed.

(* ---- 3. the tail, as one frame ---- *)
Definition Tq (d : Z) : Prop := 2 <= d < 4 \/ 26 <= d < 44 \/ 116 <= d < 118 \/ 208 <= d < 220 \/ 336 <= d < 344 \/ 396 <= d < 400.
Definition TQr : reg := fun b z => Rgs Tq b z \/ exists id, In id rooms /\ Genv.find_symbol G id = Some b.
Theorem tail_cells : forall le m t le' m' out, cur m -> Mem.valid_block m pool -> LP.bstill m pool oo ->
  exec_stmt function_entry2 G empty_env le m BX.COU_POST t le' m' out -> fr TQr m m'.
Proof.
  intros le m t le' m' out A1 Vm (f0 & L0 & Z0) H. pose proof Npg as Npg0. pose proof Nbp as Nbp0.
  assert (HR : PostWalk.R0 bco pool k0 m) by (exact (conj A1 Vm)).
  rewrite PostWalk.post_shape in H.
  apply PreKeep.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.tim_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg0 Nbp0) in X1 as (((U1 & _) & R1) & _); [ | exact HR ].
  apply PreKeep.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.act_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg0 Nbp0) in X1 as (((U2 & _) & R2) & _); [ | exact R1 ].
  apply PreKeep.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
  apply (TailRun.setf_step lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg0 Nbp0) in X1 as (-> & f & Lf & Of); [ | exact R2 ].
  assert (LA : Mem.load Mint32 mA pool (oo + 140) = Some (Vint f0)).
  { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | ].
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | exact L0 ]. }
  rewrite LA in Lf. injection Lf as <-.
  apply (PostWalk.sqs_split lp _ _ _ _ _ _ _ _ PostWalk.mids_plain) in H as (? & ? & mB & ? & X1 & H).
  change (PostWalk.sqs PostWalk.MIDs Sskip) with PostWalk.MID in X1.
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg0 Nbp0 _ _ _ _ _ _ _ _ _ _ mid_box R2 Of (kb_bst f0 Z0) X1) as (UL & R3).
  apply (PostWalk.last_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg0 Nbp0 Hp) in H as (mC & ((U4 & _) & _ & _) & Ct4); [ | exact R3 ].
  assert (Go : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, H0 i -> Tq i) -> fr TQr x y).
  { intros H0 mx my U I. apply (fr_impl _ _ _ _) with (2 := un_rg pool k0 _ _ _ _ U I). intros b z _ Q. left. exact Q. }
  apply (fr_trans _ m m1); [ apply (Go _ _ _ U1); unfold PostWalk.TH, Tq; intros; lia | ].
  apply (fr_trans _ m1 mA); [ apply (Go _ _ _ U2); unfold PostWalk.TH, Tq; intros; lia | ].
  apply (fr_trans _ mA mB).
  { apply (Go _ _ _ UL). intros i (R & N). pose proof (N (0, 26) (or_introl eq_refl)) as N0. pose proof (N (44, 212) (or_intror (or_introl eq_refl))) as N1.
    pose proof (N (216, 608) (or_intror (or_intror (or_introl eq_refl)))) as N2. cbn [fst snd] in N0, N1, N2. unfold Tq. lia. }
  apply (fr_trans _ mB mC); [ apply (Go _ _ _ U4); unfold PostWalk.LH, Tq; intros; lia | ].
  destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ apply fr_refl | ]. apply (fr_store _ _ _ _ _ _ _ St). intros q _.
  right. exists id. split; [ | exact S ]. destruct I as [<- | [<- | []]]; unfold rooms; cbn [In]; auto.
Qed.
End SLOT.
