(* LidTurn.v -- TurnRow.turn_ter at bhvCannonClosed, from what its three natives do (Hnat).                                        *)
(*   X is kept abstract (its instance is ObjStep.XN / XT, given in LidTer): a file that loads ObjStep needs 10.6 GB                *)
(*   PI, PX    what the caller knows of the lid's own cells at each word (LidUpd.INV / INVx), beside TurnWalk's ghost JT             *)
(*   ij_rows   the rows of the script for both                                                                                      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjLoop PreKeep PostKeep PostWalk PollKeep BhvStep BhvKeep ClearKeep StepFree SlotHole SlotUpd SlotMore FpuFloor NvTab SurfXf EnvSwap MarioCouV SpawnRow CtrCall CannonKeep LidUpd.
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
Definition JT (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GP g /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.
Hypothesis x_r : forall g la' rs, X g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs ->
  In k0 (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
Hypothesis x_s : forall g g1, Pobjc g -> Pobjc g1 ->
  (forall la', Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g1 pool la' = OW.rings g pool la') ->
  (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
  OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
Hypothesis jt_pf : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> JT m -> JT m'.
Hypothesis jt_eff : forall st w m m1, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> (exists l st', succs st = Some l /\ In st' l) ->
  (Z.shiftr w 24 = 45 -> S0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> Z.shiftr w 24 <> 12 -> EFF (v_i st) w m m1 -> JT m -> JT m1.
Lemma I0 : In st0 vm_tab. Proof using I0'. destruct I0' as (s & E & I). rewrite <- E. exact I. Qed.
Lemma sne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using Type. intros i j x y A B N ->. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in N. discriminate N. Qed.
Lemma jcp : bcc <> pool. Proof using Hp Hcc. exact (sne _ _ _ _ Hcc Hp eq_refl). Qed.
Lemma jpg : pool <> bco. Proof using Hp Hco. exact (not_eq_sym (sne _ _ _ _ Hco Hp eq_refl)). Qed.
Lemma jcg : bcc <> bco. Proof using Hcc Hco. exact (not_eq_sym (sne _ _ _ _ Hco Hcc eq_refl)). Qed.
(* ---- the ghost as ObjInv's, at a word where the place is known ---- *)
Lemma jt_inv : forall m st, JT m -> ObjInv.HLk st0 pool oo st m -> v_s st = OW.LIDS -> ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc st0 nb0 X st m.
Proof using E0.
  intros m st (L & C & g & HG & Lg & U & N) H E. split; [ exact L | split; [ exact C | split; [ | split; [ exact H | ] ] ] ].
  - intros (K & _). rewrite E in K. discriminate K.
  - exists g. split; [ left; split; [ intros K; rewrite E0 in K; discriminate K | exact HG ] | exact (conj Lg (conj U N)) ].
Qed.
Lemma jt_val : forall m, JT m -> exists g, GP g /\ Mem.unchanged_on Pfr g m /\ (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b).
Proof using.
  intros m (_ & _ & g & HG & _ & U & _). exists g. split; [ exact HG | split; [ exact U | ] ]. intros id b S. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b (proj1 HG) S).
Qed.
Lemma jt_bw : forall m, JT m -> SlotUpd.BW lp pool bco k0 m.
Proof using E0 Hco Hp Hl Hcc Hk0 x_r.
  intros m J. pose proof J as (_ & C & _). destruct (jt_val m J) as (g & HG & U & Va). pose proof HG as (HP & V & HX).
  destruct (ObjInv.inv_scr lp bm bc oc0 SafeB bco pool oo bcc Hcc Hp (SlotUpd.scr_pool lp pool Hp) st0 nb0 X st0 m (jt_inv m st0 J (ObjInv.hl_entry st0 pool oo m) E0)) as (S1 & S2).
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
Hypothesis Phm : forall i m, PX i m -> OW.lid_home m pool oo.
Hypothesis Pstep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> PI (v_i st) m -> if Z.shiftr w 24 =? 9 then PX (v_i st') m1 else PI (v_i st') m1.
Hypothesis Pnat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> PI (v_i s0) m ->
  nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
(* the three natives, each where it is called, keep the ghost *)
Hypothesis Hnat : forall st w fid bfn fd m t m1 vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  PI (v_i st) m -> JT m -> eval_funcall function_entry2 G m fd [] t m1 vr -> JT m1.
Definition SJ (i : nat) (m : mem) : Prop := JT m /\ ((i <= 4)%nat -> (v_i st0 <= 4)%nat).
Definition IJ (i : nat) (m : mem) : Prop := PI i m /\ SJ i m.
Definition XJ (i : nat) (m : mem) : Prop := PX i m /\ SJ i m.
Lemma pfk_pf : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof using Hco Hp Hcc. intros m m' H. eapply BhvStep.pfk_n; [ exact jpg | exact jcp | exact jcg | exact H ]. Qed.
Lemma ij_cu : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IJ i m -> IJ i m'.
Proof using Pcu E0 Hco Hp Hcc jt_pf. intros i m m' R (A & J & Lo). split; [ exact (Pcu i m m' R A) | exact (conj (jt_pf m m' (pfk_pf m m' R) J) Lo) ]. Qed.
Lemma xj_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> XJ i m -> XJ i m'.
Proof using Ppf E0 Hco Hp Hcc jt_pf. intros i m m' R (A & J & Lo). split; [ exact (Ppf i m m' R A) | exact (conj (jt_pf m m' R J) Lo) ]. Qed.
Lemma ij_bw : forall i m, IJ i m -> SlotUpd.BW lp pool bco k0 m.
Proof using E0 Hco Hp Hl Hcc Hk0 x_r. intros i m (_ & J & _). exact (jt_bw m J). Qed.
Lemma sj_step : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> IJ (v_i st) m -> SJ (v_i st') m1.
Proof using All.
  intros st w m m1 l st' I E W Hs Hin Q (P & J & Lo). destruct (lo_at st l st' I E Hs Hin) as (_ & Lo'). split; [ | intros K; exact (Lo (Lo' K)) ].
  destruct (Z.eq_dec (Z.shiftr w 24) 12) as [O | N12].
  - unfold SlotUpd.EFF in Q. cbv zeta in Q. rewrite O in Q.
    destruct Q as [([K | [K | K]] & _) | [(K & _) | [(K & _) | [(K & _) | [(K & _) | (_ & fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev)]]]]]; try discriminate K.
    exact (Hnat st w fid bfn fd m t m1 vr I E W O Hn Sf Ff P J Ev).
  - refine (jt_eff st w m m1 I E W (ex_intro _ l (ex_intro _ st' (conj Hs Hin))) _ N12 Q J).
    intros O _. exact (Lo (op45 st w I E W O)).
Qed.
Lemma ij_step : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> IJ (v_i st) m -> if Z.shiftr w 24 =? 9 then XJ (v_i st') m1 else IJ (v_i st') m1.
Proof using All.
  intros st w m m1 l st' I E W Hs Hin Q J. pose proof (Pstep st w m m1 l st' I E W Hs Hin Q (proj1 J)) as A. pose proof (sj_step st w m m1 l st' I E W Hs Hin Q J) as B.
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
    pose proof (ij_step st w m m l1 st' Hst HQ Hw' Hs Hin EF HI) as Q. rewrite Ho in Q. exact Q.
  - right. split; [ reflexivity | ]. right. right. left. reflexivity.
Qed.
Lemma ij_rows : forall op, row IJ XJ op.
Proof using All.
  intros op. destruct (in_dec Z.eq_dec op SlotUpd.ops) as [I | N].
  - cbn [SlotUpd.ops In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]].
    + exact (SlotUpd.srow0 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
    + exact (SlotUpd.srow8 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
    + exact ij_row9.
    + exact (SlotUpd.srow12 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step ij_nat).
    + exact (SlotUpd.srow14 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
    + exact (SlotUpd.srow17 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
    + exact (SlotUpd.srow42 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
    + exact (SlotUpd.srow45 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IJ XJ ij_cu ij_bw ij_step).
  - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. pose proof (SlotUpd.tab_at S0 ops_tab st Hst HQ) as Q. unfold SlotUpd.op_b in Q. rewrite Hw, Ho in Q.
    apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I.
Qed.
End S.
