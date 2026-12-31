(* LidPi.v -- LidUpd's INV / INVx (the lid's own cells, its place, the surface lists) word by word over SlotUpd.EFF:             *)
(* the hypotheses Pcu, Ppf, Pstep, Pnat of LidTurn at PI, PX.  The section's context is LidUpd's; LidEntry gives it.            *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA Require SlotUpd BhvStep LidPlace WMotRLevel FpuFloor FpuValue.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol bco gmo : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Variable PB : block.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block).
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Variables (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid).
Hypothesis V0 : vst lp pool la gmo PB no so m0 rs k0.
Hypothesis E0 : est lp pool la fl gol m0 rs fs.
Hypothesis Sv : sav_ok lp m0.
Hypothesis Lc : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0).
Hypothesis Rv : rd_view G m0 = Some v.
Hypothesis Hh : holdv v = true.
Hypothesis Rl0 : rd_lid m0 pool k0 = Some l.
Hypothesis Lv : live l = true.
Variable BL : block.
Hypothesis SBL : Genv.find_symbol G LIDM = Some BL.
Hypothesis Mh : mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m0.
Hypothesis H9 : exists x y z, LidUpd.E9 lp pool PB no so bnp bsp bna bsa bdp k0 m0 l x y z.
Notation Am := (LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l).
Notation KK := (LidUpd.KK lp pool bco PB no so bnp bsp bsa bdp k0 m0).
Notation Rst := (LidUpd.Rst lp pool la bco PB no so k0 m0 rs).
Notation Rend := (LidUpd.Rend lp pool la bco PB no so k0 m0 rs v l).
Notation Pn := (LidUpd.Pn lp pool PB no so bnp bsp bna bsa bdp k0 m0 l).
Notation SX := (LidUpd.SX lp pool PB no so bnp bsp bna bsa bdp k0 m0 l).
Notation MS := (LidUpd.MS pool k0 BL).
Notation K3 := (LidUpd.K3 lp pool bco PB no so bcc bnp bsp bsa bdp k0 m0 BL).
Notation INV := (LidUpd.INV lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL).
Notation INVx := (LidUpd.INVx lp pool la bco PB no so bnp bsp bna bsa bdp k0 m0 rs v l).
Notation KD := (LidUpd.KDg pool k0 LidUpd.PRd).
Notation VM := (BhvStep.vmc G bcc pool oo).
Notation PF := (BhvStep.PfrN lp pool oo bcc).
Notation EFF := (SlotUpd.EFF lp pool k0 LIDS).
Notation at_i i := {| v_s := LIDS; v_i := i; v_k := [] |}.
Definition PI (i : nat) (m : mem) : Prop := INV (at_i i) m.
Definition PX (i : nat) (m : mem) : Prop := INVx (at_i i) m.

(* LidUpd's lemmas in this context *)
Lemma f_inv : forall st m m', fr (LidUpd.STY pool bcc k0) m m' -> INV st m -> INV st m'. Proof. eapply LidUpd.inv_fr; eassumption. Qed.
Lemma f_am : forall m m', fr (LidUpd.ST pool bcc k0) m m' -> Am m -> Am m'. Proof. eapply LidUpd.am_st; eassumption. Qed.
Lemma f_kk : forall m m', fr (LidUpd.ST pool bcc k0) m m' -> KK m -> KK m'. Proof. eapply LidUpd.kk_st; eassumption. Qed.
Lemma f_ist : forall i m m', fr (LidUpd.STZ pool bcc k0) m m' -> LidUpd.Ist lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL i m ->
  LidUpd.Ist lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL i m'.
Proof. eapply LidUpd.ist_fr; eassumption. Qed.
Lemma f_rend : forall m m', fr (LidUpd.STZ pool bcc k0) m m' -> Rend m -> Rend m'.
Proof. intros m m' R. eapply LidUpd.rend_fr; [ eassumption .. | ]. refine (fr_impl _ _ _ _ _ R). intros b z _. eapply LidUpd.stz_fr; eassumption. Qed.
Lemma f_sx : forall m m', fr (LidUpd.STZ pool bcc k0) m m' -> SX m -> SX m'.
Proof. intros m m' R. eapply LidUpd.sx_fr; [ eassumption .. | | exact R ]. eapply LidUpd.ap_stz; eassumption. Qed.
Lemma n_init : forall m t m1 vr, Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_init) [] t m1 vr ->
  (if v_unl v then Rst false 3 (l_p l) (l_t l) m1 else m1 = m) /\ K3 m m1 /\ KD m m1.
Proof. eapply LidUpd.init_st; eassumption. Qed.
Lemma n_loop : forall m t m1 vr, rm v l = false -> Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t m1 vr ->
  Rend m1 /\ K3 m m1 /\ (Pn (LidUpd.Cs l) m -> Pn (LidUpd.Cend v l) m1).
Proof. eapply LidUpd.loop_st; eassumption. Qed.
Lemma n_load : forall m t m1 vr o, Rend m -> KK m -> MS m -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> Pn o m ->
  eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr ->
  (Rend m1 /\ Ple (Mem.nextblock m) (Mem.nextblock m1) /\ forall st, In st vm_tab -> VM m st -> VM m1 st) /\ (Pn o m1 /\ SX m1).
Proof. eapply LidUpd.load_st; eassumption. Qed.

Lemma pi_pf : forall i m m', PF m m' -> PI i m -> PI i m'.
Proof. intros i m m' R. exact (f_inv _ m m' (LidUpd.pf_fy lp pool bcc k0 m m' R)). Qed.
Lemma px_pf : forall i m m', PF m m' -> PX i m -> PX i m'.
Proof.
  intros i m m' R (A & B & C & D). pose proof (LidUpd.pf_fr lp pool bcc k0 m m' R) as F.
  split; [ exact A | split; [ exact (f_rend m m' F B) | split; [ | exact (f_sx m m' F D) ] ] ].
  eapply LidUpd.pn_kd; [ | exact C ]. eapply LidUpd.sty_kd; [ eassumption .. | ]. exact (LidUpd.pf_fy lp pool bcc k0 m m' R).
Qed.
(* a native call: the next word's cells, and the script cursor *)
Lemma pi_nat : forall st w m fid bfn fd t m1 vr, In st vm_tab -> v_s st = LIDS -> word_at LIDS (v_i st) = Some w -> Z.shiftr w 24 = 12 -> PI (v_i st) m ->
  nth_error (words LIDS) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr ->
  (forall l1 st', succs st = Some l1 -> In st' l1 -> PI (v_i st') m1) /\ (forall s, In s vm_tab -> VM m s -> VM m1 s).
Proof.
  intros st w m fid bfn fd t m1 vr Hst HQ Hw Ho HI Ha Hfs Hff Hev. pose proof Hw as Hw'. rewrite <- HQ in Hw'.
  destruct (LidUpd.lid_word st w Hst HQ Hw') as (j & I & _ & SU). rewrite Ho in I.
  pose proof LidUpd.lid_adr as La. rewrite !andb_true_iff in La. destruct La as (((_ & L6) & L9) & L11).
  destruct HI as (HA & Np & HP). cbn [v_i] in HA, HP.
  assert (Go : PI j m1 /\ (forall s, In s vm_tab -> VM m s -> VM m1 s) -> (forall l1 st', succs st = Some l1 -> In st' l1 -> PI (v_i st') m1) /\ (forall s, In s vm_tab -> VM m s -> VM m1 s)).
  { intros (P & Q). split; [ | exact Q ]. intros l1 st' Hs Hin. destruct (SU _ _ Hs Hin) as (_ & ->). exact P. }
  apply Go. clear Go SU.
  cbn [LidUpd.wtab In] in I. repeat (destruct I as [I | I]; [ try discriminate I | ]); [ | | | destruct I ]; injection I as Ei Ej; subst j; rewrite <- Ei in HA, Ha, HP; cbn [LidUpd.Ist LidUpd.Cst Nat.add] in HA, Ha, HP.
  - destruct (LidUpd.adr_of 6 _ _ _ L6 Ha) as (-> & _). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini _ _ Hfs Hff) in Hev.
    destruct HA as (O & A & K & M). destruct (n_init m t m1 vr A Hev) as (R & (Nx & K1 & K2 & K4) & KP). split; [ | exact K2 ].
    split; [ | split; [ exact (Ple_trans _ _ _ Np Nx) | cbn [LidUpd.Cst v_i]; destruct (rm v l); [ eapply LidUpd.pn_none; [ exact KP | exact HP ] | eapply LidUpd.pn_kd; [ exact KP | exact HP ] ] ] ].
    cbn [LidUpd.Ist v_i]. split; [ | split; [ exact (K1 K) | exact (K4 M) ] ].
    unfold rm. rewrite O. cbn [Z.eqb andb]. destruct (v_unl v); [ exact R | rewrite R; exact A ].
  - destruct (LidUpd.adr_of 9 _ _ _ L9 Ha) as (-> & _). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) LidUpd.dm_lp _ _ Hfs Hff) in Hev.
    destruct HA as (A & K & M). destruct (rm v l) eqn:Erm.
    + assert (E1 : m1 = m).
      { refine (loop3 G (Hcs lp H12) pool bco oo Hco _ (Npc lp pool bco Hp Hco) m t 3 (l_t l) m1 vr _ ltac:(lia) Hev); [ eapply LidUpd.Hoo; eassumption | eapply LidUpd.r_at; exact A ]. }
      subst m1. split; [ | intros s _ H; exact H ]. split; [ | split; [ exact Np | cbn [LidUpd.Cst v_i]; unfold LidUpd.Cend; rewrite Erm; exact HP ] ].
      cbn [LidUpd.Ist v_i]. split; [ unfold LidUpd.Rend; rewrite Erm; exact A | exact (conj K M) ].
    + destruct (n_loop m t m1 vr Erm A Hev) as (R & (Nx & K1 & K2 & K4) & KP). split; [ | exact K2 ].
      split; [ exact (conj R (conj (K1 K) (K4 M))) | split; [ exact (Ple_trans _ _ _ Np Nx) | exact (KP HP) ] ].
  - destruct (LidUpd.adr_of 11 _ _ _ L11 Ha) as (-> & _). rewrite (LidUpd.sl_fn lp H12 _ _ LidUpd.dm_ld _ _ Hfs Hff) in Hev.
    destruct HA as (R & K & M). destruct (n_load m t m1 vr _ R K M Np HP Hev) as ((R1 & Nx & V1) & (KP1 & KP2)). split; [ | exact V1 ].
    exact (conj (conj R1 KP2) (conj (Ple_trans _ _ _ Np Nx) KP1)).
Qed.
Ltac tabi I Ei := cbn [LidUpd.wtab In] in I; repeat (destruct I as [I | I]; [ try discriminate I | ]); try (destruct I; fail); injection I as Ei <-.
Lemma pi_step : forall st w m m1 l1 st', In st vm_tab -> v_s st = LIDS -> word_at LIDS (v_i st) = Some w -> succs st = Some l1 -> In st' l1 ->
  EFF (v_i st) w m m1 -> PI (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else PI (v_i st') m1.
Proof.
  intros st w m m1 l1 st' Hst HQ Hw Hs Hin Q HI. pose proof Hw as Hw'. rewrite <- HQ in Hw'.
  destruct (LidUpd.lid_word st w Hst HQ Hw') as (j & I & B1 & SU). destruct (SU _ _ Hs Hin) as (_ & Ei'). rewrite Ei'. clear SU.
  destruct Q as [(O & ->) | [(O & old & L1 & S1) | [(O & _) | [(O & ta & oa & bt & At & Sbt & S1) | [(O & f1 & f2 & f3 & a1 & a2 & _ & S1 & _ & S2 & _ & S3) | (O & fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev)]]]]].
  - destruct HI as (HA & Np & HP). cbn [v_i] in HA, HP. destruct O as [O | [O | O]]; rewrite O in I |- *; cbn [Z.eqb Pos.eqb]; tabi I Ei; rewrite <- Ei in HA, HP; cbn [LidUpd.Ist LidUpd.Cst] in HA, HP.
    + exact (conj HA (conj Np HP)).
    + exact (conj HA (conj Np HP)).
    + destruct HA as (R & S). exact (conj eq_refl (conj R (conj HP S))).
  - rewrite O in I |- *; cbn [Z.eqb Pos.eqb]; tabi I Ei.
    rewrite (B1 O) in S1, L1. replace (oo + 136 + 4 * 1) with (oo + 140) in S1, L1 by lia.
    assert (R1 : fr (LidUpd.STZ pool bcc k0) m m1) by (apply (fr_store _ _ _ _ _ _ _ S1); cbn [size_chunk]; intros i Hi; right; split; [ reflexivity | exists (i - oo); lia ]).
    destruct HI as (HA & Np & HP). cbn [v_i] in HA, HP. rewrite <- Ei in HA, HP. split; [ exact (f_ist 2%nat m m1 R1 HA) | split; [ exact (Ple_trans _ _ _ Np (proj1 R1)) | ] ].
    intros x y z E. apply (LidUpd.plc_kd2 (fun d => LidUpd.PRd d /\ ~ 140 <= d < 144) x y z _ m m1) with (4 := HP x y z E); [ | intros; split; assumption | ].
    + intros ch d v1 W L. rewrite (Mem.load_store_other _ _ _ _ _ _ S1); [ exact L | ]. right. pose proof (size_chunk_pos ch) as Sz. cbn [size_chunk].
      destruct (zle (d + size_chunk ch) 140) as [Q | Q]; [ left; lia | right ]. destruct (zle 144 d) as [Q1 | Q1]; [ lia | exfalso ].
      destruct (W (Z.max d 140) ltac:(lia)) as (_ & N). lia.
    + intros (f0 & L0 & Z0). rewrite L1 in L0. injection L0 as ->. eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S1) | ].
      rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f0), Z0, (Int.and_commut _ (BhvStep.u16_of w)), (LidUpd.lid_or st w Hst HQ Hw' O). reflexivity.
  - exfalso. rewrite O in I. cbn [LidUpd.wtab In] in I. repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I.
  - rewrite O in I |- *; cbn [Z.eqb Pos.eqb]; tabi I Ei.
    rewrite <- Ei in At. pose proof LidUpd.lid_adr as La. rewrite !andb_true_iff in La. destruct La as (((La & _) & _) & _).
    destruct (LidUpd.adr_of 3 _ _ _ La At) as (-> & ->). change (Genv.find_symbol G LIDM = Some bt) in Sbt. rewrite SBL in Sbt. injection Sbt as <-.
    assert (R1 : fr (fun b z => LidUpd.slt pool k0 (fun d => 536 <= d < 540) b z) m m1).
    { apply (fr_store _ _ _ _ _ _ _ S1). cbn [size_chunk]. intros i Hi. split; [ reflexivity | exists (i - oo); lia ]. }
    assert (R1s : fr (LidUpd.ST pool bcc k0) m m1) by (apply (fr_impl _ _ _ _) with (2 := R1); intros b z _ (E & d & E1 & D); right; split; [ exact E | exists d; split; [ exact E1 | lia ] ]).
    destruct HI as (HA & Np & HP). cbn [v_i] in HA, HP. rewrite <- Ei in HA, HP. cbn [LidUpd.Ist LidUpd.Cst] in HA, HP. destruct HA as (O1 & A & K).
    split; [ | split; [ exact (Ple_trans _ _ _ Np (proj1 R1)) | ] ].
    + split; [ exact O1 | split; [ exact (f_am _ _ R1s A) | split; [ exact (f_kk _ _ R1s K) | ] ] ].
      unfold LidUpd.MS. rewrite (Mem.load_store_same _ _ _ _ _ _ S1). reflexivity.
    + eapply LidUpd.pn_kd; [ | exact HP ]. apply (LidUpd.kd_fr _ _ _ _ R1). intros d D (_ & d' & E & D'). unfold LidUpd.PRd in D. lia.
  - rewrite O in I |- *; cbn [Z.eqb Pos.eqb]; tabi I Ei.
    rewrite <- Ei in HI. apply (f_inv (at_i 5%nat) m m1); [ | exact HI ].
    apply (fr_trans _ _ _ _ (LidUpd.fr_s pool bcc k0 _ _ _ _ _ S1 ltac:(cbn [size_chunk]; lia))). apply (fr_trans _ _ _ _ (LidUpd.fr_s pool bcc k0 _ _ _ _ _ S2 ltac:(cbn [size_chunk]; lia))).
    exact (LidUpd.fr_s pool bcc k0 _ _ _ _ _ S3 ltac:(cbn [size_chunk]; lia)).
  - rewrite O. cbn [Z.eqb Pos.eqb]. rewrite <- Ei'. exact (proj1 (pi_nat st w m fid bfn fd t m1 vr Hst HQ Hw O HI Hn Sf Ff Ev) l1 st' Hs Hin).
Qed.
End S.
