(* LidTurn.v -- TurnRow.turn_ter at bhvCannonClosed, from what its three natives do (Hnat).                                        *)
(*   X is kept abstract (its instance is ObjStep.XN / XT, given in LidTer): a file that loads ObjStep needs 10.6 GB                *)
(*   PI, PX    what the caller knows of the lid's own cells at each word (LidUpd.INV / INVx), beside TurnWalk's ghost JT             *)
(*   ij_rows   the rows of the script for both                                                                                      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjLoop PreKeep PostKeep PostWalk PollKeep BhvStep BhvKeep ClearKeep StepFree SlotHole SlotUpd SlotMore FpuFloor NvTab SurfXf EnvSwap MarioCouV SpawnRow CtrCall CannonKeep LidUpd ObjPhase.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BX := BhvStep.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

(* past word 4 the script stays past word 4 *)
Definition lo_ok (st : vst) : bool := negb (Pos.eqb (v_s st) OW.LIDS) ||
  match succs st with Some l => forallb (fun st' => Pos.eqb (v_s st') OW.LIDS && (Nat.leb (v_i st) 4 || Nat.ltb 4 (v_i st'))) l | None => true end.
Lemma lo_tab : forallb lo_ok vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma lo_at : forall st l st', In st vm_tab -> v_s st = OW.LIDS -> succs st = Some l -> In st' l -> v_s st' = OW.LIDS /\ ((v_i st' <= 4)%nat -> (v_i st <= 4)%nat).
Proof.
  intros st l st' I E Hs Hin. pose proof (proj1 (forallb_forall _ _) lo_tab st I) as Q. unfold lo_ok in Q. rewrite E, Pos.eqb_refl, Hs in Q. cbn [negb orb] in Q.
  pose proof (proj1 (forallb_forall _ _) Q st' Hin) as R. cbv beta in R. apply andb_prop in R as (R1 & R2). split; [ exact (proj1 (Pos.eqb_eq _ _) R1) | ].
  intros L. apply orb_prop in R2 as [R2 | R2]; [ exact (proj1 (Nat.leb_le _ _) R2) | apply Nat.ltb_lt in R2; lia ].
Qed.
Lemma ops_tab : forallb (fun st => negb (Pos.eqb (v_s st) OW.LIDS) || SlotUpd.op_b OW.LIDS st) vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Definition o45 (st : vst) : bool := negb (Pos.eqb (v_s st) OW.LIDS) || match word_at OW.LIDS (v_i st) with Some w => negb (Z.shiftr w 24 =? 45) || Nat.leb (v_i st) 4 | None => true end.
Lemma o45_tab : forallb o45 vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma op45 : forall st w, In st vm_tab -> v_s st = OW.LIDS -> word_at OW.LIDS (v_i st) = Some w -> Z.shiftr w 24 = 45 -> (v_i st <= 4)%nat.
Proof.
  intros st w I E W O. pose proof (proj1 (forallb_forall _ _) o45_tab st I) as Q. unfold o45 in Q. rewrite E, Pos.eqb_refl, W, O in Q. exact (proj1 (Nat.leb_le _ _) Q).
Qed.
Definition o12 (st : vst) : bool := negb (Pos.eqb (v_s st) OW.LIDS) || match word_at OW.LIDS (v_i st) with Some w => negb (Z.shiftr w 24 =? 12) || Nat.ltb 4 (v_i st) | None => true end.
Lemma o12_tab : forallb o12 vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma op12 : forall st w, In st vm_tab -> v_s st = OW.LIDS -> word_at OW.LIDS (v_i st) = Some w -> Z.shiftr w 24 = 12 -> (4 < v_i st)%nat.
Proof.
  intros st w I E W O. pose proof (proj1 (forallb_forall _ _) o12_tab st I) as Q. unfold o12 in Q. rewrite E, Pos.eqb_refl, W, O in Q. exact (proj1 (Nat.ltb_lt _ _) Q).
Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables bco pool bcc la : block.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
Notation VM := (BhvStep.vmc G bcc pool oo).
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation scr := (BhvStep.scr_b lp).
Variables (m0 : mem) (st0 : vst).
Hypothesis E0 : v_s st0 = OW.LIDS.
Hypothesis I0' : exists s, s = st0 /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Notation S0 := OW.LIDS.
Variable X : mem -> Prop.
Notation GP := (ObjRows.GP lp bm bc oc0 SafeB pool oo st0 X).
Notation nb0 := (Mem.nextblock m0).
Notation EFF := (SlotUpd.EFF lp pool k0 S0).
(* TurnWalk.JT at X *)
Definition JT (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GP g /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.
Hypothesis x_r : forall g la' rs, X g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs ->
  In k0 (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
Hypothesis x_s : forall g g1, Pobjc g -> Pobjc g1 ->
  (forall la', Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g1 pool la' = OW.rings g pool la') ->
  (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
  OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
Hypothesis scr_s : forall b, scr b -> SafeB b.
Hypothesis jt_pf : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> JT m -> JT m'.
Hypothesis jt_eff : forall st w m m1, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> (exists l st', succs st = Some l /\ In st' l) ->
  (Z.shiftr w 24 = 45 -> S0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> Z.shiftr w 24 <> 12 -> EFF (v_i st) w m m1 -> JT m -> JT m1.
Lemma I0 : In st0 vm_tab. Proof using I0'. destruct I0' as (s & E & I). rewrite <- E. exact I. Qed.
Lemma sne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using Type. intros i j x y A B N ->. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in N. discriminate N. Qed.
Lemma jcp : bcc <> pool. Proof using Hp Hcc. exact (sne _ _ _ _ Hcc Hp eq_refl). Qed.
Lemma jpg : pool <> bco. Proof using Hp Hco. exact (not_eq_sym (sne _ _ _ _ Hco Hp eq_refl)). Qed.
Lemma jcg : bcc <> bco. Proof using Hcc Hco. exact (not_eq_sym (sne _ _ _ _ Hco Hcc eq_refl)). Qed.
Lemma nwp : forall st, v_s st = S0 -> ~ ObjInv.Wp st.
Proof using Type. intros st E (Y & _). rewrite E in Y. discriminate Y. Qed.
Lemma fam : forall st, v_s st = S0 -> ObjFamily.Qfam (v_s st0) st.
Proof using E0.
  intros st E. rewrite E0. unfold ObjFamily.Qfam. rewrite E. split; [ reflexivity | split; [ | split; [ | apply ObjFamily.nsink_b; vm_compute; reflexivity ] ] ].
  - assert (B : existsb (Pos.eqb S0) OW.live_bhvs = true) by (vm_compute; reflexivity).
    apply existsb_exists in B as (x & I & Q). apply Pos.eqb_eq in Q. rewrite Q. exact I.
  - intros N. exact N.
Qed.
(* ---- the ghost as ObjInv's, at a word where the place is known ---- *)
Lemma jt_inv : forall m st, JT m -> ObjInv.HLk st0 pool oo st m -> v_s st = OW.LIDS -> exists nb, ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc st0 nb X st m.
Proof using E0.
  intros m st (L & C & g & HG & U & N) H E. exists (Mem.nextblock g). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ | split; [ exact H | ] ] ] ].
  - intros (K & _). rewrite E in K. discriminate K.
  - exists g. split; [ left; split; [ intros K; rewrite E0 in K; discriminate K | exact HG ] | exact (conj (Ple_refl _) (conj U N)) ].
Qed.
Lemma jt_val : forall m, JT m -> exists g, GP g /\ Mem.unchanged_on Pfr g m /\ (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b).
Proof using.
  intros m (_ & _ & g & HG & U & _). exists g. split; [ exact HG | split; [ exact U | ] ]. intros id b S. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b (proj1 HG) S).
Qed.
Lemma jt_bw : forall m, JT m -> SlotUpd.BW lp pool bco k0 m.
Proof using E0 Hco Hp Hl Hcc Hk0 x_r.
  intros m J. pose proof J as (_ & C & _). destruct (jt_val m J) as (g & HG & U & Va). pose proof HG as (HP & V & HX).
  destruct (jt_inv m st0 J (ObjInv.hl_entry st0 pool oo m) E0) as (nb & IK).
  destruct (ObjInv.inv_scr lp bm bc oc0 SafeB bco pool oo bcc Hcc Hp (SlotUpd.scr_pool lp pool Hp) st0 nb X st0 m IK) as (S1 & S2).
  pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl & gol & gmo' & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & W)).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (B & B3).
  destruct (B k0 (proj1 (x_r g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W)))) as (id & Hid & b & Sb & Lb).
  constructor; [ exact S1 | exact S2 | exact C | | ].
  - exists id. split; [ exact Hid | exists b; split; [ exact Sb | ] ]. rewrite <- Lb.
    exact (SpawnRow.tslot lp pool bcc k0 Hp Hcc g m U Va Mint32 k0 OW.O_BHV ltac:(unfold OW.O_BHV; lia) ltac:(unfold OW.O_BHV; cbn [size_chunk]; lia) ltac:(right; right; unfold OW.O_BHV; lia)).
  - intros i Hi. destruct (B3 i Hi) as (b3 & v3 & S3 & L3 & P3). exists b3, v3. split; [ exact S3 | split; [ | exact P3 ] ]. rewrite <- L3.
    apply (SpawnRow.tl pool bcc k0 g m U); [ exact (Va _ _ S3) | exact (BhvKeep.bh3_ne lp i b3 _ _ Hi S3 Hcc eq_refl) | left; exact (BhvKeep.bh3_ne lp i b3 _ _ Hi S3 Hp eq_refl) ].
Qed.

(* ---- the rows ---- *)
Variables PI PX : nat -> mem -> Prop.
Notation row P Q := (BhvStep.cmd_row_op lp pool oo bcc (fun st m => P (v_i st) m) (fun st m => Q (v_i st) m) (fun st => v_s st = S0)).
Hypothesis Pcu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> PI i m -> PI i m'.
Hypothesis Ppf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> PX i m -> PX i m'.
Hypothesis Pstep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> PI (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else PI (v_i st') m1.
Hypothesis Pnat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> PI (v_i s0) m ->
  nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
(* the three natives, each where it is called, keep the ghost and the home *)
Hypothesis Hnat : forall st w fid bfn fd m t m1 vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  PI (v_i st) m -> JT m -> ((v_i st0 <= 4)%nat -> OW.lid_home m pool oo) -> VM m st -> eval_funcall function_entry2 G m fd [] t m1 vr -> JT m1 /\ (OW.lid_home m pool oo -> OW.lid_home m1 pool oo).
Definition HJ (i : nat) (m : mem) : Prop := ((i <= 4)%nat -> (v_i st0 <= 4)%nat) /\ ((v_i st0 <= 4)%nat -> (4 < i)%nat -> OW.lid_home m pool oo).
Definition SJ (i : nat) (m : mem) : Prop := JT m /\ HJ i m.
Notation HLk := (ObjInv.HLk st0 pool oo).
Lemma hj_1 : forall st m, HJ (v_i st) m -> HLk st m. Proof using Type. intros st m H _. exact H. Qed.
Lemma hj_2 : forall st m, HLk st m -> HJ (v_i st) m. Proof using E0. intros st m H. exact (H E0). Qed.
Lemma hj_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> HJ i m -> HJ i m'.
Proof using E0 Hp Hcc.
  intros i m m' (U & _) (A & B). split; [ exact A | intros C D ]. apply (ObjInv.lid_home_unch _ m m' pool oo U); [ | exact (B C D) ].
  intros j Hj. unfold OW.O_HOMEX, OW.O_HOMEZ, WMotRWorld.RAW_OFF in Hj. split; [ exact (not_eq_sym jcp) | intros (_ & Y); unfold OW.O_CMD, OW.O_STK in Y; lia ].
Qed.
(* before SET_HOME the lid stands at its place *)
Lemma jt_pos : forall m, JT m -> (v_i st0 <= 4)%nat -> OW.lid_pos m pool oo.
Proof using E0 Hp Hl Hcc Hk0 x_r.
  intros m J L4. destruct (jt_val m J) as (g & HG & U & Va). pose proof HG as (HP & V & HX).
  assert (LP : OW.lid_pos g pool oo).
  { pose proof HP as (_ & _ & _ & _ & _ & (pool' & la' & fl & gol & gmo' & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & W)).
    rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 (proj1 (x_r g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W)))) as (_ & _ & _ & _ & TB). pose proof (OW.tab_lid G pool g k0 TB) as T.
    destruct V as ((b & S & L) & _). rewrite E0 in S.
    refine (proj1 (OW.lid_at_off G pool g k0 b (Ptrofs.repr (4 * Z.of_nat (v_i st0))) T S _) _).
    - unfold OW.ld32. rewrite Interp.CMem.load_eq. exact L.
    - rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). unfold OW.LID_OFF. lia. }
  assert (LD : forall d, 160 <= d < 172 -> Mem.load Mfloat32 m pool (oo + d) = Mem.load Mfloat32 g pool (oo + d)).
  { intros d Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Va _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
    split; [ exact (not_eq_sym jcp) | intros (_ & Y); unfold OW.O_CMD, OW.O_STK in Y; lia ]. }
  destruct LP as (x & y & z & I & P1 & P2 & P3). exists x, y, z. split; [ exact I | split; [ | split ] ];
    (rewrite LD; [ assumption | unfold WMotRWorld.O_POSX, WMotRWorld.O_POSY, WMotRWorld.O_POSZ, WMotRWorld.RAW_OFF; lia ]).
Qed.
Definition IJ (i : nat) (m : mem) : Prop := PI i m /\ SJ i m.
Definition XJ (i : nat) (m : mem) : Prop := PX i m /\ SJ i m.
Lemma pfk_pf : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof using Hco Hp Hcc. intros m m' H. eapply BhvStep.pfk_n; [ exact jpg | exact jcp | exact jcg | exact H ]. Qed.
Lemma ij_cu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IJ i m -> IJ i m'.
Proof using Pcu E0 Hco Hp Hcc jt_pf. intros i m m' R (A & J & Lo). split; [ exact (Pcu i m m' R A) | exact (conj (jt_pf m m' (pfk_pf m m' R) J) (hj_pf i m m' (pfk_pf m m' R) Lo)) ]. Qed.
Lemma xj_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> XJ i m -> XJ i m'.
Proof using Ppf E0 Hco Hp Hcc jt_pf. intros i m m' R (A & J & Lo). split; [ exact (Ppf i m m' R A) | exact (conj (jt_pf m m' R J) (hj_pf i m m' R Lo)) ]. Qed.
Lemma ij_bw : forall i m, IJ i m -> SlotUpd.BW lp pool bco k0 m.
Proof using E0 Hco Hp Hl Hcc Hk0 x_r. intros i m (_ & J & _). exact (jt_bw m J). Qed.
Lemma sj_step : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> (Z.shiftr w 24 = 12 -> VM m st) -> IJ (v_i st) m -> SJ (v_i st') m1.
Proof using All.
  intros st w m m1 l st' I E W Hs Hin Q Vm (P & J & Lo). pose proof (hj_1 st m Lo) as HL. pose proof (fam st E) as Fm. pose proof W as W1. rewrite <- E in W1.
  destruct (Z.eq_dec (Z.shiftr w 24) 12) as [O | N12].
  - unfold SlotUpd.EFF in Q. cbv zeta in Q. rewrite O in Q.
    destruct Q as [([K | [K | K]] & _) | [(K & _) | [(K & _) | [(K & _) | [(K & _) | (_ & fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev)]]]]]; try discriminate K.
    destruct (Hnat st w fid bfn fd m t m1 vr I E W O Hn Sf Ff P J (fun L => proj2 Lo L (op12 st w I E W O)) (Vm O) Ev) as (J1 & Hh). split; [ exact J1 | apply hj_2 ].
    refine (ObjInv.hl_succ st0 pool oo st l st' m1 I Fm Hs Hin _ (ObjInv.hl_mem st0 pool oo st m m1 Hh HL)).
    intros w' W'. rewrite W1 in W'. injection W' as <-. rewrite O. discriminate.
  - split.
    + refine (jt_eff st w m m1 I E W (ex_intro _ l (ex_intro _ st' (conj Hs Hin))) _ N12 Q J). intros O _. exact (proj1 Lo (op45 st w I E W O)).
    + destruct (Z.eq_dec (Z.shiftr w 24) 45) as [O | N45].
      * split; [ intros K; exact (proj1 Lo (proj2 (lo_at st l st' I E Hs Hin) K)) | intros K _ ]. destruct (jt_pos m J K) as (x & y & z & Ix & P1 & P2 & P3).
        unfold SlotUpd.EFF in Q. cbv zeta in Q. rewrite O in Q.
        destruct Q as [([K1 | [K1 | K1]] & _) | [(K1 & _) | [(K1 & _) | [(K1 & _) | [(_ & f1 & f2 & f3 & a1 & a2 & L1 & S1 & L2 & S2 & L3 & S3) | (K1 & _)]]]]]; try discriminate K1.
        apply (ObjRows.home_lid bco pool oo bcc jpg jcp m x y z f1 f2 f3 a1 a2 m1 Ix P1 P2 P3).
        -- replace (oo + 136 + 4 * 6) with (oo + 160) by lia. exact L1.
        -- replace (oo + 136 + 4 * 55) with (oo + 356) by lia. exact S1.
        -- replace (oo + 136 + 4 * 7) with (oo + 164) by lia. exact L2.
        -- replace (oo + 136 + 4 * 56) with (oo + 360) by lia. exact S2.
        -- replace (oo + 136 + 4 * 8) with (oo + 168) by lia. exact L3.
        -- replace (oo + 136 + 4 * 57) with (oo + 364) by lia. exact S3.
      * apply hj_2. apply (ObjInv.hl_succ st0 pool oo st l st' m1 I Fm Hs Hin); [ intros w' W'; rewrite W1 in W'; injection W' as <-; exact N45 | ].
        destruct Q as [(_ & ->) | Q]; [ exact HL | ]. apply (ObjInv.hl_same st0 pool oo st w m m1 I Fm W1); [ | exact HL ].
        destruct Q as [(O & _) | [(O & _) | [(O & _) | [(O & _) | (O & _)]]]]; try (rewrite O; reflexivity); destruct (N12 O).
Qed.
Lemma ij_step : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> (Z.shiftr w 24 = 12 -> VM m st) -> IJ (v_i st) m -> if Z.shiftr w 24 =? 9 then XJ (v_i st') m1 else IJ (v_i st') m1.
Proof using All.
  intros st w m m1 l st' I E W Hs Hin Q Vm J. pose proof (Pstep st w m m1 l st' I E W Hs Hin Q (proj1 J)) as A. pose proof (sj_step st w m m1 l st' I E W Hs Hin Q Vm J) as B.
  destruct (Z.shiftr w 24 =? 9); exact (conj A B).
Qed.
Lemma ij_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IJ (v_i s0) m ->
  nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof using Pnat. intros s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 (P & _). exact (Pnat s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 P). Qed.
Ltac hdl op id f Hid Hhb Hfd Hev :=
  let E := fresh "E" in assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id) by (vm_compute; reflexivity);
  rewrite E in Hid; injection Hid as <-;
  rewrite (BX.fun_bs lp H12 id f ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev; clear E.
Lemma ij_row9 : row IJ XJ 9.
Proof using All.
  intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. pose proof (jt_bw m (proj1 (proj2 HI))) as B.
  assert (Hoc : 0 <= oo <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  hdl 9 BhvStep.BS._bhv_cmd_end_loop BhvStep.BS.f_bhv_cmd_end_loop Hid Hhb Hfd Hev.
  destruct (BhvStep.ctl_step lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg (SlotUpd.scr_pool lp pool Hp) bco jpg 9 BhvStep.BS.f_bhv_cmd_end_loop 1 m st w t m' vr ltac:(unfold BhvStep.ctl_handler; do 7 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (SlotUpd.bw_s _ _ _ _ _ B) HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split ] ] ].
  - change (XJ (v_i st') m'). apply (xj_pf _ m m' (pfk_pf m m' U)). pose proof Hw as Hw'. rewrite HQ in Hw'.
    assert (EF : EFF (v_i st) w m m) by (left; exact (conj (or_intror (or_intror Ho)) eq_refl)).
    pose proof (ij_step st w m m l1 st' Hst HQ Hw' Hs Hin EF (fun _ => HV) HI) as Q. rewrite Ho in Q. exact Q.
  - right. split; [ reflexivity | ]. right. right. left. reflexivity.
Qed.
(* SlotUpd's rows once more: at a CALL_NATIVE word this step also takes the script cursor (VM), which SlotUpd.Istep does not give *)
Ltac pre B Hoc := intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev; pose proof (jt_bw m (proj1 (proj2 HI))) as B;
  assert (Hoc : 0 <= oo <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
Lemma ij_fin : forall op st w m m1 m' l st', Z.shiftr w 24 = op -> op <> 9 -> In st vm_tab -> v_s st = S0 -> word_at (v_s st) (v_i st) = Some w -> succs st = Some l -> In st' l ->
  VM m' st' -> VM m st -> IJ (v_i st) m -> BhvStep.PfkN lp pool oo bcc m1 m' -> EFF (v_i st) w m m1 ->
  exists l0 st1, succs st = Some l0 /\ In st1 l0 /\ VM m' st1 /\ BhvStep.INVv (fun st m => IJ (v_i st) m) (fun st m => XJ (v_i st) m) (Vint (Int.repr 0)) st1 m'
    /\ (Vint (Int.repr 0) = Vint (Int.repr 0) \/ (Vint (Int.repr 0) = Vint (Int.repr 1) /\ In op BhvStep.brk_ops)).
Proof using All.
  intros op st w m m1 m' l st' Ho N Hst HQ Hw Hs Hin V V0 HI U E. exists l, st'.
  split; [ exact Hs | split; [ exact Hin | split; [ exact V | split; [ | left; reflexivity ] ] ] ].
  change (IJ (v_i st') m'). rewrite HQ in Hw. pose proof (ij_step st w m m1 l st' Hst HQ Hw Hs Hin E (fun _ => V0) HI) as Q.
  destruct (Z.eqb_spec (Z.shiftr w 24) 9) as [E9 | _]; [ destruct N; rewrite <- Ho; exact E9 | exact (ij_cu _ _ _ U Q) ].
Qed.
Lemma ij_row0 : row IJ XJ 0.
Proof using All.
  pre B Hoc. hdl 0 BhvStep.BS._bhv_cmd_begin BhvStep.BS.f_bhv_cmd_begin Hid Hhb Hfd Hev.
  destruct (SlotUpd.bw_b _ _ _ _ _ B) as (id & Iid & b & Sb & L). destruct (OW.bhv_ids_ok id Iid) as (Is & n & Hn).
  destruct (SlotUpd.bw_s _ _ _ _ _ B id b 0%nat _ Sb Is Hn) as (x & Lx & _).
  destruct (BhvStep.hd_begin lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg bco jpg m st w t m' vr b Ptrofs.zero Hst HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho L (SlotUpd.ld_vp _ _ _ Lx))
    as (l1 & st' & Hs & Hin & HV' & _ & -> & U); [ | exact Hev | ].
  - intros id3 I3. apply OW.bh3_three in I3. destruct (SlotUpd.bw_3 _ _ _ _ _ B id3 I3) as (b3 & v3 & S3 & L3 & _). exists b3. split; [ exact S3 | split; [ | exact (SlotUpd.ld_vp m b3 v3 L3) ] ].
    intros ->. exact (OW.bhv_ids_n3 id id3 Iid I3 (Genv.genv_vars_inj G _ _ S3 Sb)).
  - refine (ij_fin _ st w m m m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. left. exact (conj (or_introl Ho) eq_refl).
Qed.
Lemma ij_row17 : row IJ XJ 17.
Proof using All.
  pre B Hoc. hdl 17 BhvStep.BS._bhv_cmd_or_int BhvStep.BS.f_bhv_cmd_or_int Hid Hhb Hfd Hev.
  destruct (BhvStep.hd_or_int lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg bco jpg m st w t m' vr Hst (SlotUpd.bw_s _ _ _ _ _ B) HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & L1 & S1 & U).
  refine (ij_fin _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. right. left. exact (conj Ho (ex_intro _ old (conj L1 S1))).
Qed.
Lemma ij_row14 : row IJ XJ 14.
Proof using All.
  pre B Hoc. hdl 14 BhvStep.BS._bhv_cmd_set_float BhvStep.BS.f_bhv_cmd_set_float Hid Hhb Hfd Hev.
  destruct (BhvStep.hd_set_float lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg bco jpg m st w t m' vr Hst (SlotUpd.bw_s _ _ _ _ _ B) HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  refine (ij_fin _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. do 2 right. left. exact (conj Ho S1).
Qed.
Lemma ij_row42 : row IJ XJ 42.
Proof using All.
  pre B Hoc. hdl 42 BhvStep.BS._bhv_cmd_load_collision_data BhvStep.BS.f_bhv_cmd_load_collision_data Hid Hhb Hfd Hev.
  destruct (BhvStep.hd_load_collision_data lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg bco jpg m st w t m' vr Hst (SlotUpd.bw_s _ _ _ _ _ B) HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & ta & oa & bt & m1 & At & Sbt & S1 & U). rewrite HQ in At.
  refine (ij_fin _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. do 3 right. left. split; [ exact Ho | exists ta, oa, bt; exact (conj At (conj Sbt S1)) ].
Qed.
Lemma ij_row45 : row IJ XJ 45.
Proof using All.
  pre B Hoc. hdl 45 BhvStep.BS._bhv_cmd_set_home BhvStep.BS.f_bhv_cmd_set_home Hid Hhb Hfd Hev.
  destruct (BhvStep.hd_set_home lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg bco jpg m st w t m' vr Hst HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & f1 & f2 & f3 & m1 & m2 & m3 & L1 & S1 & L2 & S2 & L3 & S3 & U).
  replace (oo + 136 + 4 * 55) with (oo + 356) in S1 by lia. replace (oo + 136 + 4 * 56) with (oo + 360) in S2 by lia. replace (oo + 136 + 4 * 57) with (oo + 364) in S3 by lia.
  replace (oo + 136 + 4 * 6) with (oo + 160) in L1 by lia. replace (oo + 136 + 4 * 7) with (oo + 164) in L2 by lia. replace (oo + 136 + 4 * 8) with (oo + 168) in L3 by lia.
  refine (ij_fin _ st w m m3 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. do 4 right. left. split; [ exact Ho | exists f1, f2, f3, m1, m2; exact (conj L1 (conj S1 (conj L2 (conj S2 (conj L3 S3))))) ].
Qed.
Lemma ij_row8 : row IJ XJ 8.
Proof using All.
  pre B Hoc. hdl 8 BhvStep.BS._bhv_cmd_begin_loop BhvStep.BS.f_bhv_cmd_begin_loop Hid Hhb Hfd Hev.
  destruct (BhvStep.ctl_step lp H12 bco pool oo Hco Hoc jpg bcc Hcc jcp jcg (SlotUpd.scr_pool lp pool Hp) bco jpg 8 BhvStep.BS.f_bhv_cmd_begin_loop 0 m st w t m' vr ltac:(unfold BhvStep.ctl_handler; do 6 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (SlotUpd.bw_s _ _ _ _ _ B) HV (SlotUpd.bw_o _ _ _ _ _ B) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  refine (ij_fin _ st w m m m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HV HI U _). unfold SlotUpd.EFF; cbv zeta. left. exact (conj (or_intror (or_introl Ho)) eq_refl).
Qed.
Lemma ij_row12 : row IJ XJ 12.
Proof using All.
  assert (Hoc : 0 <= oo <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  apply (BhvStep.row_call_native lp H12 bco pool oo Hoc jpg bcc Hcc jcp jcg bco jpg (fun st m => IJ (v_i st) m) (fun st m => XJ (v_i st) m) (fun st => v_s st = S0)
    (fun s m HI => conj (SlotUpd.bw_s _ _ _ _ _ (ij_bw _ _ HI)) (SlotUpd.bw_c _ _ _ _ _ (ij_bw _ _ HI))) (fun s m m' H U => ij_cu _ m m' U H)).
  intros m st w fid bfn fd t m1 vr HI HV Hst HQ Hw Ho Ha Hfs Hff Hev. cbv beta in *. rewrite HQ in Ha, Hw.
  split; [ | exact (ij_nat st w m fid bfn fd t m1 vr Hst HQ Hw Ho HI Ha Hfs Hff Hev st Hst HV) ].
  intros l1 st' Hs Hin.
  assert (EF : EFF (v_i st) w m m1) by (do 5 right; split; [ exact Ho | exists fid, bfn, fd, t, vr; exact (conj Ha (conj Hfs (conj Hff Hev))) ]).
  pose proof (ij_step st w m m1 l1 st' Hst HQ Hw Hs Hin EF (fun _ => HV) HI) as Q. rewrite Ho in Q. exact Q.
Qed.
Lemma ij_rows : forall op, row IJ XJ op.
Proof using All.
  intros op. destruct (in_dec Z.eq_dec op SlotUpd.ops) as [I | N].
  - cbn [SlotUpd.ops In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]].
    + exact ij_row0.
    + exact ij_row8.
    + exact ij_row9.
    + exact ij_row12.
    + exact ij_row14.
    + exact ij_row17.
    + exact ij_row42.
    + exact ij_row45.
  - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. pose proof (SlotUpd.tab_at S0 ops_tab st Hst HQ) as Q. unfold SlotUpd.op_b in Q. rewrite Hw, Ho in Q.
    apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I.
Qed.

(* ---- the entry ---- *)
Lemma s_ne : forall id b, Genv.find_symbol G id = Some b -> id <> object_list_processor._gObjectPool -> b <> pool.
Proof using Hp. intros id b S N ->. exact (N (Genv.genv_vars_inj G _ _ S Hp)). Qed.
Lemma rv1 : forall m st s, Vo m st -> OW.runs G pool m k0 s = true -> v_s st = s.
Proof using Type.
  intros m st s ((b & S & L) & _) R. unfold OW.runs, OW.ld32 in R. rewrite Interp.CMem.load_eq in R.
  change (Mem.load Mint32 m pool (oo + OW.O_CMD) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in L. rewrite L in R.
  exact (Genv.genv_vars_inj G _ _ S (OW.sym_is_sound _ _ _ R)).
Qed.
Lemma rv2 : forall m st, Vo m st -> OW.runs G pool m k0 (v_s st) = true.
Proof using Type.
  intros m st ((b & S & L) & _). unfold OW.runs, OW.ld32. rewrite Interp.CMem.load_eq.
  change (Mem.load Mint32 m pool (oo + OW.O_CMD) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in L. rewrite L.
  unfold OW.sym_is. rewrite S. apply Pos.eqb_refl.
Qed.
Lemma jt_pre : forall m, Pobjc m0 -> Vo m0 st0 -> X m0 -> Ple nb0 (Mem.nextblock m) -> cur m -> SlotMore.PRE lp pool bcc k0 m0 m -> JT m.
Proof using E0 I0' Hbm Hbc Hp Hk0 H12 x_s x_r Hl.
  intros m H V HX L Cu (g1 & W & C). split; [ exact L | split; [ exact Cu | ] ]. exists g1. split; [ | exact (proj2 W) ].
  assert (KT : OW.can_traj G pool m0 k0 -> OW.can_traj G pool g1 k0).
  { intros _ b o Sb Lc. exfalso. rewrite (PreKeep.h_cmd pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C k0) in Lc.
    assert (R : OW.runs G pool m0 k0 OW.CANS = true) by (unfold OW.runs; rewrite Lc; unfold OW.sym_is; rewrite Sb; apply Pos.eqb_refl).
    pose proof (rv1 _ _ _ V R) as E. rewrite E0 in E. discriminate E. }
  assert (KF : SlotHole.fb0 g1 pool oo = SlotHole.fb0 m0 pool oo).
  { unfold SlotHole.fb0. rewrite (PreKeep.h_ld pool k0 PH NoP m0 g1 C); [ reflexivity | ].
    intros _ i Hi. unfold PreKeep.PreHole, OW.O_FLAGS in *. cbn [size_chunk] in Hi. lia. }
  assert (HF : OW.flg_at G pool m0 k0 -> OW.flg_at G pool g1 k0).
  { apply (PreKeep.h_flg lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C). unfold PreKeep.PreHole; intros; lia. }
  assert (HTm : OW.runs G pool m0 k0 OW.WSPL = true ->
    Mem.load Mint32 g1 pool (oo + OW.O_TIMER) = Mem.load Mint32 m0 pool (oo + OW.O_TIMER)).
  { intros R. exfalso. pose proof (rv1 _ _ _ V R) as E. rewrite E0 in E. discriminate E. }
  assert (P1 : Pobjc g1).
  { apply (PreKeep.hole_pc lp H12 bm Hbm bc oc0 SafeB Hbc pool k0 Hp Hk0 PH NoP PreKeep.ph_B PreKeep.ph_R PreKeep.ph_S m0 g1 C H (fun la' rs Sl R => proj1 (x_r m0 la' rs HX Sl R)) KT HF HTm KF).
    - intros gmo _ _ i Hi. unfold PreKeep.PreHole. lia.
    - intros b F. destruct F.
    - intros gp _ _ b F. destruct F. }
  split; [ exact P1 | split ].
  - exact (PreKeep.h_vo lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C st0 (PollKeep.vm_depth st0 I0) V).
  - apply (x_s m0 g1 H P1).
    + exact (PreKeep.h_rings lp pool k0 Hp PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C).
    + exact (PreKeep.h_cmd pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C).
    + exact (PreKeep.h_tsa lp pool k0 Hp PH NoP m0 g1 C).
    + exact (PreKeep.h_sfr lp bm pool k0 Hp PH NoP m0 g1 C (proj1 (proj2 H))).
    + exact HX.
Qed.
(* ---- the exit ---- *)
Lemma jt_tail : forall m st' le t le' m' out, JT m -> HJ (v_i st') m -> In st' vm_tab -> v_s st' = S0 -> Vo m st' -> BhvStep.ext st' ->
  exec_stmt function_entry2 G empty_env le m BhvStep.COU_POST t le' m' out ->
  Vo m' st' /\ (OW.coll_set G pool m' k0 -> Pobjc m') /\ exists g, GP g /\ Mem.unchanged_on Pfr g m'.
Proof using All.
  intros m st' le t le' m' out J Lo I' E' V' Xt XE.
  assert (Nc : v_s st0 <> OW.CANS) by (rewrite E0; discriminate).
  destruct (jt_inv m st' J (hj_1 st' m Lo) E') as (nb & IK).
  assert (HX : ObjInv.INVxk lp bm bc oc0 SafeB bco pool oo bcc st0 nb X st' m) by (split; [ intros E; destruct (Nc E) | intros _; exact IK ]).
  apply (EnvSwap.exec_swap behavior_script._filler G (BhvStep.cou_env bcc)) with (3 := PostWalk.post_nofv) in XE; [ | intros y N; symmetry; exact (BhvStep.cou_ag bcc y N) ].
  assert (Nsk : ~ In (v_s st0) OW.sink_ids) by (rewrite E0; apply ObjFamily.nsink_b; vm_compute; reflexivity).
  destruct (PostKeep.post_keep_flg lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr_s (NvTab.gsv_safe lp SafeB Hsyms) bco pool bcc k0 Hco Hp Hcc Hk0 st0 nb X I0 Nsk
    x_r x_s bcc le m t le' m' out st' HX V' I' (fam st' E') Xt XE) as (HO & VO).
  split; [ exact VO | split ].
  - intros HCo. exact (ObjExit.inv_exit lp bm bc oc0 SafeB bco pool bcc k0 st0 nb X m' st' Hbm Hbc Hp Hcc scr_s I0 I' (fam st' E') HO (nwp st' E') VO Xt HCo).
  - destruct (ObjInv.inv_out lp bm bc oc0 SafeB bco pool oo bcc st0 nb X st' m' (nwp st' E') HO) as (_ & g & sg & Pg & Vg & Xg & [-> | (E & _)] & _ & _ & U & _); [ | destruct (Nc E) ].
    exists g. exact (conj (conj Pg (conj Vg Xg)) U).
Qed.
(* ---- the whole update ---- *)
Variable Y : mem -> Prop.   (* what the caller wants beside the invariant *)
Hypothesis x_y : forall st' g m', v_s st' = S0 -> GP g -> Mem.unchanged_on Pfr g m' -> Pobjc m' -> Vo m' st' -> Y m'.
Hypothesis y_free : forall m m' b, Y m -> Pobjc m -> Pobjc m' -> ~ Mem.valid_block m0 b -> SurfXf.fr (fun b' _ => b' = b) m m' -> Y m'.
Hypothesis p_free : forall m m' b, Pobjc m -> ObjPhase.noref G b m -> ~ SafeB b -> SurfXf.fr (fun b' _ => b' = b) m m' -> Pobjc m'.
Lemma lid_op : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Proof using Type. intros st l st' I E Hs Hin. exact (proj1 (lo_at st l st' I E Hs Hin)). Qed.
Theorem lid_run : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BhvStep.BS.f_cur_obj_update) [] t m' vr -> Pobjc m0 -> Vo m0 st0 -> cur m0 -> X m0 ->
  (exists rs, OW.rings m0 pool la = Some rs /\ In k0 (nth 9 rs [])) ->
  (forall m, SurfXf.fr (SlotUpd.PRg pool k0) m0 m -> SlotUpd.act_kept pool k0 m0 m -> PI (v_i st0) m) ->
  Pobjc m' /\ Y m'.
Proof using All.
  intros t m' vr Ev HP V C HX (rs & Rr & R9) Ini.
  assert (Va : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB m0 id b HP S)).
  destruct (MarioCouV.slot_run_t lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu xj_pf (fun i m H => proj1 (proj2 (proj1 (proj2 H)))) ij_bw lid_op ij_rows
    m0 t m' vr st0 Ev I0 E0 V C Va) as (st' & bF & le & m3 & t3 & le3 & m6 & out & I' & E' & HI & V' & XT & NF & RF & Xt & PV).
  { intros m R Ak Pm _. split; [ exact (Ini m R Ak) | split; [ | split; [ exact (fun h => h) | intros A B; lia ] ] ]. apply (jt_pre m HP V HX); [ exact (proj1 R) | | exact Pm ].
    apply (SurfXf.fr_keep _ _ _ _ _ _ _ R C). intros i _ (Eb & _). exact (jpg (eq_sym Eb)). }
  destruct HI as (PXi & J3 & Lo).
  destruct (jt_tail m3 st' le t3 le3 m6 out J3 Lo I' E' V' Xt XT) as (V6 & P6 & g & HG & U6).
  assert (NV : ~ SafeB bF). { pose proof HP as ((_ & _ & HM) & _). intros S. exact (NF (mwf_real_safe_valid lp bm bc oc0 SafeB m0 HM _ S)). }
  pose proof (proj2 (CtrCall.call_ctr lp H12 Hsq bm bc oc0 SafeB bco pool k0 m0 t m' vr Hco Hp Hk0 HP
    (ex_intro _ la (ex_intro _ rs (ex_intro _ 9%nat (conj Hl (conj Rr (conj (or_introl eq_refl) R9)))))) C Ev) OW.LIDS OW.LIDM (or_intror (conj eq_refl eq_refl))
    (eq_ind _ (fun s => OW.runs G pool m0 k0 s = true) (rv2 m0 st0 V) _ E0)) as (mb & Smb & Lmb).
  assert (P7 : Pobjc m6).
  { apply P6. assert (Q : forall s mesh, (s = OW.LIDS -> mesh = OW.LIDM) -> (s <> OW.LIDS -> s = OW.BOXS) -> OW.coll_set1 G pool m6 k0 s mesh).
    { intros s mesh A1 A2 b o Ss Ls _. assert (R : OW.runs G pool m6 k0 s = true) by (unfold OW.runs, OW.ld32; rewrite Interp.CMem.load_eq, Ls; unfold OW.sym_is; rewrite Ss; apply Pos.eqb_refl).
      pose proof (rv1 _ _ _ V6 R) as Es. rewrite E' in Es. rewrite (A1 (eq_sym Es)). exists mb. split; [ exact Smb | ]. rewrite <- Lmb. symmetry.
      pose proof (Mem.load_valid_access _ _ _ _ _ Ls) as (Pm & _).
      assert (V6b : Mem.valid_block m6 pool) by exact (Mem.perm_valid_block _ _ _ _ _ (Pm (k0 * OW.OSZ + OW.O_CMD) ltac:(cbn [size_chunk]; lia))).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 RF) V6b). intros i _. split; [ exact V6b | ].
      intros E. apply NF. rewrite <- E. exact (Va _ _ Hp). }
    split; apply Q; intros E; try reflexivity; [ discriminate E | destruct (E eq_refl) ]. }
  pose proof HP as (_ & Ph & _). pose proof Ph as (_ & _ & _ & (_ & (d & FWF) & _) & _).
  pose proof (p_free m6 m' bF P7 (PV _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF)) NV RF) as P8.
  split; [ exact P8 | ]. exact (y_free m6 m' bF (x_y st' g m6 E' HG U6 P7 V6) P7 P8 NF RF).
Qed.
End S.
