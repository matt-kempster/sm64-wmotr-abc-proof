(* ======================================================================= *)
(* SlotUpd.v -- one real cur_obj_update of ANY slot k0 whose script is S0,   *)
(* cut into its parts; the native code is a parameter of the section.        *)
(*   slot_upd   entry to exit: COU_PRE (writes only 336..344, 348..356,      *)
(*              396..400 of the slot), then the script's words (EFF: what    *)
(*              each may store; 12 = one real run of the native named there),*)
(*              then COU_POST, then the freed local.  The caller gives an    *)
(*              invariant per script word (IST) and one step per word.       *)
(*   tail_slot  COU_POST for a slot with bits 1, 2, 4, 9, 11 of oFlags 0:    *)
(*              action, timer, live bit, and the cells Dt                    *)
(*              (lbit: the live bit alone is kept too)                       *)
(* Opcodes covered: 0, 8, 9, 12, 14, 17, 42, 45; others are one more case.   *)
(* The pieces are BhvStep.dloop / copyin / copyout, PreKeep.pre_walk and     *)
(* TailRun.mid_frame.                                                        *)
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
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd TailCalm.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LU := LidUpd.
Module LP := LidPlace.

Definition kb_box (k : Z) : option bool := if existsb (Z.eqb k) [1; 2; 4; 9; 11] then Some false else None.
(* its tail leaves pitch and roll (208, 216) alone: bit 3 copies the yaw only *)
Definition XBx : list (Z * Z) := [(0, 26); (44, 212); (216, 608)].
Lemma mid_box : PostWalk.mid_ck kb_box XBx TailFoot.T_gfx = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kb_bst : forall f, Int.and f (Int.repr 2582) = Int.zero -> forall k b, kb_box k = Some b -> TailPe.Bf (Int.sign_ext 16 f) k = b.
Proof.
  intros f H.
  assert (S : Int.and (Int.sign_ext 16 f) (Int.repr 2582) = Int.zero).
  { rewrite <- H. apply Int.same_bits_eq. intros i Hi. rewrite !Int.bits_and by exact Hi. rewrite Int.bits_sign_ext by lia.
    destruct (zlt i 16) as [L | L]; [ reflexivity | ].
    replace (Int.testbit (Int.repr 2582) i) with false; [ rewrite !andb_false_r; reflexivity | ].
    rewrite Int.testbit_repr by exact Hi. symmetry. apply Z.bits_above_log2; [ lia | change (Z.log2 2582) with 11; lia ]. }
  assert (T : forall c, c = Int.and (Int.repr 2582) c -> negb (Int.eq (Int.and (Int.sign_ext 16 f) c) Int.zero) = false).
  { intros c Ec. rewrite Ec, <- Int.and_assoc, S, Int.and_zero_l, Int.eq_true. reflexivity. }
  intros k b K. unfold kb_box in K. destruct (existsb (Z.eqb k) _) eqn:E; [ | discriminate K ]. injection K as <-.
  apply existsb_exists in E as (j & I & E). apply Z.eqb_eq in E. subst j. unfold TailPe.Bf. apply T. cbn [In] in I.
  repeat (destruct I as [I | I]; [ subst k; vm_compute; reflexivity | ]). destruct I.
Qed.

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
Lemma sHoc : 0 <= oo <= 145312. Proof. unfold NSLOT, OSZ in *. lia. Qed.
Lemma sNbp : bcc <> pool. Proof. ne Hcc Hp. Qed.
Lemma sNbg : bcc <> bco. Proof. ne Hcc Hco. Qed.
Lemma sNpg : pool <> bco. Proof. ne Hp Hco. Qed.
Local Notation Hoc := sHoc. Local Notation Nbp := sNbp. Local Notation Nbg := sNbg. Local Notation Npg := sNpg.
Definition Rgs (D : Z -> Prop) : reg := fun b z => b = pool /\ D (z - oo).
(* the script engine's own cells *)
Definition CU : reg := fun b z => b = bcc \/ Rgs (fun d => 460 <= d < 502) b z.
Lemma pf_cu : forall m m', PF m m' -> fr CU m m'.
Proof.
  intros m m' (U & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _. split; [ intros E; exact (N (or_introl E)) | ]. intros (E & H). apply N. right. split; [ exact E | ].
  unfold OW.O_CMD, OW.O_STK in H. lia.
Qed.
(* the cells a script word's own handler writes: not curBhvCommand (460) *)
Definition CUk : reg := fun b z => b = bcc \/ Rgs (fun d => 464 <= d < 502) b z.
Lemma pfk_cu : forall m m', BX.PfkN lp pool oo bcc m m' -> fr CUk m m'.
Proof.
  intros m m' (U & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _. split; [ intros E; exact (N (or_introl E)) | ]. intros (E & H). apply N. right. split; [ exact E | ].
  unfold OW.O_SIDX, OW.O_STK in H. lia.
Qed.
Lemma cuk_cu : forall m m', fr CUk m m' -> fr CU m m'.
Proof. intros m m'. apply fr_impl. intros b z _ [E | (E & D)]; [ left; exact E | right; split; [ exact E | lia ] ]. Qed.
Lemma ks_cu : forall m m', BX.PfkN lp pool oo bcc m m' -> fr CU m m'.
Proof. intros m m' U. exact (cuk_cu m m' (pfk_cu m m' U)). Qed.
Lemma un_rg : forall (H D : Z -> Prop) m m', Mem.unchanged_on (fun b o => ~ (b = pool /\ H (o - oo))) m m' -> (forall i, H i -> D i) -> fr (Rgs D) m m'.
Proof.
  intros H D m m' U I. split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _ (E & Q). apply N. split; [ exact E | exact (I _ Q) ].
Qed.

(* ---- 1. the script ---- *)
Variable S0 : ident.
Definition ops : list Z := [0; 8; 9; 12; 14; 17; 42; 45].
Definition op_b (st : BhvVM.vst) : bool :=
  match word_at (v_s st) (v_i st) with Some w => existsb (Z.eqb (Z.shiftr w 24)) ops | None => true end
  && match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) S0) l | None => true end.
Hypothesis Tab : forallb (fun st => negb (Pos.eqb (v_s st) S0) || op_b st) vm_tab = true.
Lemma tab_at : forall st, In st vm_tab -> v_s st = S0 -> op_b st = true.
Proof. intros st I E. pose proof (proj1 (forallb_forall _ _) Tab st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma tab_s : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Proof.
  intros st l st' I E Hs Hin. pose proof (tab_at st I E) as Q. unfold op_b in Q. rewrite Hs in Q. apply andb_prop in Q as (_ & Q).
  apply Pos.eqb_eq. exact (proj1 (forallb_forall _ _) Q st' Hin).
Qed.
Variable IST : nat -> mem -> Prop.         (* before the word *)
Variable ISTx : nat -> mem -> Prop.        (* once the script ends the frame *)
(* the handler's own frame, with the values it stores (nvB) *)
Hypothesis Icu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xcu : forall i m m', fr CU m m' -> ISTx i m -> ISTx i m'.
Hypothesis Xcur : forall i m, ISTx i m -> cur m.
Record BW (m : mem) : Prop := { bw_s : scr_ok G m; bw_c : cmdtab_ok G m; bw_o : cur m; bw_b : bhv_at G pool m k0; bw_3 : bh3_ok G m }.
Hypothesis Ibw : forall i m, IST i m -> BW m.
(* what a word may store *)
Definition EFF (i : nat) (w : Z) (m m1 : mem) : Prop :=
  let op := Z.shiftr w 24 in
  (op = 0 \/ op = 8 \/ op = 9) /\ m1 = m
  \/ op = 17 /\ (exists old, Mem.load Mint32 m pool (oo + 136 + 4 * byte2 w) = Some (Vint old)
        /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vint (Int.or old (BX.u16_of w))) = Some m1)
  \/ op = 14 /\ Mem.store Mfloat32 m pool (oo + 136 + 4 * byte2 w) (Vsingle (BX.f32_of w)) = Some m1
  \/ op = 42 /\ (exists ta oa bt, nth_error (words S0) (i + 1) = Some (Init_addrof ta oa) /\ Genv.find_symbol G ta = Some bt
        /\ Mem.store Mint32 m pool (oo + 536) (Vptr bt oa) = Some m1)
  \/ op = 45 /\ (exists f1 f2 f3 a1 a2, Mem.load Mfloat32 m pool (oo + 160) = Some (Vsingle f1) /\ Mem.store Mfloat32 m pool (oo + 356) (Vsingle f1) = Some a1
        /\ Mem.load Mfloat32 a1 pool (oo + 164) = Some (Vsingle f2) /\ Mem.store Mfloat32 a1 pool (oo + 360) (Vsingle f2) = Some a2
        /\ Mem.load Mfloat32 a2 pool (oo + 168) = Some (Vsingle f3) /\ Mem.store Mfloat32 a2 pool (oo + 364) (Vsingle f3) = Some m1)
  \/ op = 12 /\ (exists fid bfn fd t vr, nth_error (words S0) (i + 1) = Some (Init_addrof fid Ptrofs.zero) /\ Genv.find_symbol G fid = Some bfn
        /\ Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 G m fd [] t m1 vr).
Hypothesis Istep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
(* the native leaves the script cursor alone *)
Hypothesis Inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m -> nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Notation INV := (fun (st : BhvVM.vst) (m : mem) => IST (v_i st) m).
Notation INVx := (fun (st : BhvVM.vst) (m : mem) => ISTx (v_i st) m).
Notation QL := (fun st : BhvVM.vst => v_s st = S0).
Notation row := (BX.cmd_row_op lp pool oo bcc INV INVx QL).
Ltac hdl op id f Hid Hhb Hfd Hev :=
  let E := fresh "E" in assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id) by (vm_compute; reflexivity);
  rewrite E in Hid; injection Hid as <-;
  rewrite (BX.fun_bs lp H12 id f ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev; clear E.
Ltac pre B := intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev; cbv beta in HQ, HI; pose proof (Ibw _ _ HI) as B.
Lemma step_i : forall st w m m1 m' l st', In st vm_tab -> v_s st = S0 -> word_at (v_s st) (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF (v_i st) w m m1 -> IST (v_i st) m -> Z.shiftr w 24 <> 9 -> BX.PfkN lp pool oo bcc m1 m' -> IST (v_i st') m'.
Proof.
  intros st w m m1 m' l st' Hst HQ Hw Hs Hin E HI N U. rewrite HQ in Hw. pose proof (Istep st w m m1 l st' Hst HQ Hw Hs Hin E HI) as Q.
  destruct (Z.eqb_spec (Z.shiftr w 24) 9) as [E9 | _]; [ contradiction | ]. exact (Icu _ _ _ U Q).
Qed.
Lemma fin_ : forall op st w m m1 m' l st', Z.shiftr w 24 = op -> op <> 9 -> In st vm_tab -> v_s st = S0 -> word_at (v_s st) (v_i st) = Some w -> succs st = Some l -> In st' l ->
  VM m' st' -> IST (v_i st) m -> BX.PfkN lp pool oo bcc m1 m' -> EFF (v_i st) w m m1 ->
  exists l0 st0, succs st = Some l0 /\ In st0 l0 /\ VM m' st0 /\ BX.INVv INV INVx (Vint (Int.repr 0)) st0 m'
    /\ (Vint (Int.repr 0) = Vint (Int.repr 0) \/ (Vint (Int.repr 0) = Vint (Int.repr 1) /\ In op BX.brk_ops)).
Proof.
  intros op st w m m1 m' l st' Ho N Hst HQ Hw Hs Hin V HI U E. rewrite <- Ho in N. exists l, st'.
  split; [ exact Hs | split; [ exact Hin | split; [ exact V | split; [ | left; reflexivity ] ] ] ].
  exact (step_i st w m m1 m' l st' Hst HQ Hw Hs Hin E HI N U).
Qed.
Lemma ld_vp : forall m b x, Mem.load Mint32 m b 0 = Some x -> Mem.valid_pointer m b 0 = true.
Proof.
  intros m b x L. apply Mem.valid_pointer_nonempty_perm. apply (Mem.perm_implies m b 0 Cur Readable); [ | constructor ].
  apply (proj1 (Mem.load_valid_access _ _ _ _ _ L)). cbn [size_chunk]. lia.
Qed.
Lemma srow0 : row 0.
Proof.
  pre B. hdl 0 BS._bhv_cmd_begin BS.f_bhv_cmd_begin Hid Hhb Hfd Hev.
  destruct (bw_b _ B) as (id & Iid & b & Sb & L). destruct (bhv_ids_ok id Iid) as (Is & n & Hn).
  destruct (bw_s _ B id b 0%nat _ Sb Is Hn) as (x & Lx & _).
  destruct (BX.hd_begin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr b Ptrofs.zero Hst HV (bw_o _ B) Hw Ho L (ld_vp _ _ _ Lx))
    as (l1 & st' & Hs & Hin & HV' & _ & -> & U); [ | exact Hev | ].
  - intros id3 I3. apply bh3_three in I3. destruct (bw_3 _ B id3 I3) as (b3 & v3 & S3 & L3 & _). exists b3. split; [ exact S3 | split; [ | exact (ld_vp m b3 v3 L3) ] ].
    intros ->. exact (bhv_ids_n3 id id3 Iid I3 (Genv.genv_vars_inj G _ _ S3 Sb)).
  - refine (fin_ _ st w m m m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. left. exact (conj (or_introl Ho) eq_refl).
Qed.
Lemma srow17 : row 17.
Proof.
  pre B. hdl 17 BS._bhv_cmd_or_int BS.f_bhv_cmd_or_int Hid Hhb Hfd Hev.
  destruct (BX.hd_or_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ B) HV (bw_o _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & L1 & S1 & U).
  refine (fin_ _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. right. left. exact (conj Ho (ex_intro _ old (conj L1 S1))).
Qed.
Lemma srow14 : row 14.
Proof.
  pre B. hdl 14 BS._bhv_cmd_set_float BS.f_bhv_cmd_set_float Hid Hhb Hfd Hev.
  destruct (BX.hd_set_float lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ B) HV (bw_o _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  refine (fin_ _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. do 2 right. left. exact (conj Ho S1).
Qed.
Lemma srow42 : row 42.
Proof.
  pre B. hdl 42 BS._bhv_cmd_load_collision_data BS.f_bhv_cmd_load_collision_data Hid Hhb Hfd Hev.
  destruct (BX.hd_load_collision_data lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ B) HV (bw_o _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & ta & oa & bt & m1 & At & Sbt & S1 & U). rewrite HQ in At.
  refine (fin_ _ st w m m1 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. do 3 right. left. split; [ exact Ho | exists ta, oa, bt; exact (conj At (conj Sbt S1)) ].
Qed.
Lemma srow45 : row 45.
Proof.
  pre B. hdl 45 BS._bhv_cmd_set_home BS.f_bhv_cmd_set_home Hid Hhb Hfd Hev.
  destruct (BX.hd_set_home lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst HV (bw_o _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & f1 & f2 & f3 & m1 & m2 & m3 & L1 & S1 & L2 & S2 & L3 & S3 & U).
  replace (oo + 136 + 4 * 55) with (oo + 356) in S1 by lia. replace (oo + 136 + 4 * 56) with (oo + 360) in S2 by lia. replace (oo + 136 + 4 * 57) with (oo + 364) in S3 by lia.
  replace (oo + 136 + 4 * 6) with (oo + 160) in L1 by lia. replace (oo + 136 + 4 * 7) with (oo + 164) in L2 by lia. replace (oo + 136 + 4 * 8) with (oo + 168) in L3 by lia.
  refine (fin_ _ st w m m3 m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. do 4 right. left. split; [ exact Ho | exists f1, f2, f3, m1, m2; exact (conj L1 (conj S1 (conj L2 (conj S2 (conj L3 S3))))) ].
Qed.
Lemma scr_pool : forall (st : BhvVM.vst) b, In st vm_tab -> Genv.find_symbol G (v_s st) = Some b -> b <> pool.
Proof.
  intros st b I S ->. pose proof (proj1 (forallb_forall _ _) LU.scr_nbl _ (in_map v_s _ _ I)) as Q. cbv beta in Q. apply negb_true_iff in Q.
  rewrite (Genv.genv_vars_inj G _ _ S Hp) in Q. vm_compute in Q. discriminate Q.
Qed.
Lemma srow8 : row 8.
Proof.
  pre B. hdl 8 BS._bhv_cmd_begin_loop BS.f_bhv_cmd_begin_loop Hid Hhb Hfd Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scr_pool bco Npg 8 BS.f_bhv_cmd_begin_loop 0 m st w t m' vr ltac:(unfold BX.ctl_handler; do 6 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (bw_s _ B) HV (bw_o _ B) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  refine (fin_ _ st w m m m' l1 st' Ho ltac:(discriminate) Hst HQ Hw Hs Hin HV' HI U _). unfold EFF; cbv zeta. left. exact (conj (or_intror (or_introl Ho)) eq_refl).
Qed.
Lemma srow9 : row 9.
Proof.
  pre B. hdl 9 BS._bhv_cmd_end_loop BS.f_bhv_cmd_end_loop Hid Hhb Hfd Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scr_pool bco Npg 9 BS.f_bhv_cmd_end_loop 1 m st w t m' vr ltac:(unfold BX.ctl_handler; do 7 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (bw_s _ B) HV (bw_o _ B) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split ] ] ].
  - change (ISTx (v_i st') m'). apply (Xcu _ _ _ (ks_cu _ _ U)). pose proof Hw as Hw'. rewrite HQ in Hw'.
    assert (EF : EFF (v_i st) w m m) by (left; exact (conj (or_intror (or_intror Ho)) eq_refl)).
    pose proof (Istep st w m m l1 st' Hst HQ Hw' Hs Hin EF HI) as Q. rewrite Ho in Q. exact Q.
  - right. split; [ reflexivity | ]. right. right. left. reflexivity.
Qed.
Lemma srow12 : row 12.
Proof.
  apply (BX.row_call_native lp H12 bco pool oo Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL (fun s m HI => conj (bw_s _ (Ibw _ _ HI)) (bw_c _ (Ibw _ _ HI)))
    (fun s m m' H U => Icu _ m m' U H)).
  intros m st w fid bfn fd t m1 vr HI HV Hst HQ Hw Ho Ha Hfs Hff Hev. cbv beta in *. rewrite HQ in Ha, Hw.
  split; [ | exact (Inat st w m fid bfn fd t m1 vr Hst HQ Hw Ho HI Ha Hfs Hff Hev st Hst HV) ].
  intros l1 st' Hs Hin.
  assert (EF : EFF (v_i st) w m m1) by (do 5 right; split; [ exact Ho | exists fid, bfn, fd, t, vr; exact (conj Ha (conj Hfs (conj Hff Hev))) ]).
  pose proof (Istep st w m m1 l1 st' Hst HQ Hw Hs Hin EF HI) as Q. rewrite Ho in Q. exact Q.
Qed.
Lemma srows : forall op, row op.
Proof.
  intros op. destruct (in_dec Z.eq_dec op ops) as [I | N].
  - cbn [ops In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]];
      [ exact srow0 | exact srow8 | exact srow9 | exact srow12 | exact srow14 | exact srow17 | exact srow42 | exact srow45 ].
  - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. pose proof (tab_at st Hst HQ) as Q. unfold op_b in Q. rewrite Hw, Ho in Q.
    apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I.
Qed.

(* ---- 2. the whole update ---- *)
Definition PRg : reg := Rgs (fun d => 336 <= d < 344 \/ 348 <= d < 356 \/ 396 <= d < 400).
Definition act_kept (m0 m : mem) : Prop := (forall d x, In d [332; 396; 340] -> Mem.load Mint32 m0 pool (oo + d) = Some x -> Mem.load Mint32 m pool (oo + d) = Some x)
  \/ exists a p, a <> p /\ Mem.load Mint32 m0 pool (oo + 332) = Some (Vint a) /\ Mem.load Mint32 m0 pool (oo + 396) = Some (Vint p).
Theorem slot_upd : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BX.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (forall m, fr PRg m0 m -> act_kept m0 m -> IST (v_i st) m) ->
  exists st' bF le m3 t3 le3 m6 out, In st' vm_tab /\ v_s st' = S0 /\ ISTx (v_i st') m3 /\ BX.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 BX.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m'.
Proof.
  intros m0 t m' vr st H Hst HQ HV Lc gv I0. destruct BX.cou_nofv as (N1 & N2 & N3).
  inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [BS.f_cur_obj_update fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m0 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (HnF : ~ Mem.valid_block m0 bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  assert (FA : fr (fun _ _ => False) m0 mA) by (eapply fr_alloc; exact HA).
  assert (LA : forall ch b z x, Mem.load ch m0 b z = Some x -> Mem.load ch mA b z = Some x) by (intros ch b z x L; exact (fr_keep _ _ _ _ _ _ _ FA L (fun _ _ F => F))).
  assert (VPA : Mem.valid_block mA pool) by (unfold Mem.valid_block; eapply Plt_Ple_trans; [ exact (gv _ _ Hp) | exact (proj1 FA) ]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into X end.
  rewrite BX.cou_split in X.
  apply ObjLoop.app_seq_inv in X as [(q1 & qe1 & qm1 & q2 & XP & XR) | ((q1 & XP) & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ XP BX.cou_plain)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := PreKeep.pre_nofv) in XP.
  destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock mA) Hco Hk0 Npg Nbp mA _ _ _ _ _ _
    (conj (conj (Ple_refl _) (conj (Mem.unchanged_on_refl _ _) (BX.nvB_refl _ _))) (conj VPA (LA _ _ _ _ Lc))) XP)
    as (g1 & ((_ & U1 & _) & _ & C1 & _ & (U2 & _ & _)) & T).
  assert (R : fr PRg mA qm1) by (exact (un_rg _ _ _ _ U2 (fun i H => H))).
  assert (R0 : fr PRg m0 qm1) by (eapply fr_trans; [ eapply fr_impl; [ | exact FA ]; intros ? ? _ [] | exact R ]).
  assert (I1 : IST (v_i st) qm1).
  { apply (I0 _ R0). destruct T as [T | (a & p & Nap & L1 & L2 & _)].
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
  destruct (BX.copyin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st Y1 (bw_o _ (Ibw _ _ I1)) V1 Hst) as (_ & HVc & Uc).
  pose proof (Icu _ _ _ Uc I1) as I2.
  assert (Lp : forall le mx tx le' mz out, exec_stmt function_entry2 G (PTree.set BS._filler (bF, tarray tuchar 4) empty_env) le mx BX.DLOOP tx le' mz out ->
    VM mx st -> IST (v_i st) mx -> out = Out_normal /\ exists st', In st' vm_tab /\ v_s st' = S0 /\ VM mz st' /\ ISTx (v_i st') mz).
  { intros lx mx tx ly mz ox Y V I. apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N2) in Y.
    destruct (BX.dloop lp bco pool oo Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL (fun s l1 s' Is Qs Hs Hin => tab_s s l1 s' Is Qs Hs Hin)
      (fun s m HI => conj (bw_s _ (Ibw _ _ HI)) (bw_c _ (Ibw _ _ HI))) srows _ _ _ _ _ _ Y st Hst HQ V I) as (-> & st' & A & B & C & D & _).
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

(* ---- 3. the tail ---- *)
Definition Dt (d : Z) : Prop := 304 <= d < 308 \/ 44 <= d < 56 \/ 80 <= d < 84 \/ 140 <= d < 144 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 208 <= d < 212 \/ 216 <= d < 220
  \/ 228 <= d < 232 \/ 324 <= d < 328 \/ 360 <= d < 364 \/ 536 <= d < 604.
Definition lbit (m : mem) : Prop := exists g, Mem.load Mint16signed m pool (oo + 116) = Some (Vint g) /\ Z.testbit (Int.signed g) 0 = true.
Definition rooms : list ident := [object_helpers._gNumRoomedObjectsInMarioRoom; object_helpers._gNumRoomedObjectsNotInMarioRoom].
Definition TLr : reg := fun b z => Rgs (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 460 <= d < 500) b z \/ exists id, In id rooms /\ Genv.find_symbol G id = Some b.
Theorem tail_slot : forall le m t le' m' out a p t1 g, cur m -> Mem.valid_block m pool ->
  Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr a)) -> Mem.load Mint32 m pool (oo + 396) = Some (Vint (Int.repr p)) ->
  Mem.load Mint32 m pool (oo + 340) = Some (Vint (Int.repr t1)) -> Mem.load Mint16signed m pool (oo + 116) = Some (Vint g) ->
  0 <= a <= 100 -> 0 <= p <= 100 -> Int.min_signed <= t1 <= Int.max_signed -> LP.bstill m pool oo ->
  exec_stmt function_entry2 G empty_env le m BX.COU_POST t le' m' out ->
  fr TLr m m' /\ cur m' /\ KD Dt m m' /\ (LP.calm m pool oo -> LP.calm m' pool oo) /\ (lbit m -> lbit m')
  /\ let '(a', p', t') := tailc a p t1 in Mem.load Mint32 m' pool (oo + 332) = Some (Vint (Int.repr a'))
      /\ Mem.load Mint32 m' pool (oo + 396) = Some (Vint (Int.repr p')) /\ Mem.load Mint32 m' pool (oo + 340) = Some (Vint (Int.repr t')).
Proof.
  intros le m t le' m' out a p t1 g A1 Vm A2 P A3 G1 Ha Hp0 Ht (f0 & L0 & Z0) H.
  rename p into p0. pose proof sNpg as Npg. pose proof sNbp as Nbp.
  assert (HR : PostWalk.R0 bco pool k0 m) by (exact (conj A1 Vm)).
  rewrite PostWalk.post_shape in H.
  apply PreKeep.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.tim_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U1 & _) & R1) & S1); [ | exact HR ].
  apply PreKeep.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.act_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U2 & _) & R2) & S2); [ | exact R1 ].
  apply PreKeep.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
  apply (TailRun.setf_step lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp) in X1 as (-> & f & Lf & Of); [ | exact R2 ].
  assert (LA : Mem.load Mint32 mA pool (oo + 140) = Some (Vint f0)).
  { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | ].
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | exact L0 ]. }
  rewrite LA in Lf. injection Lf as <-.
  apply (PostWalk.sqs_split lp _ _ _ _ _ _ _ _ PostWalk.mids_plain) in H as (? & ? & mB & ? & X1 & H).
  change (PostWalk.sqs PostWalk.MIDs Sskip) with PostWalk.MID in X1.
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ PostWalk.mid_any R2 Of (fun k b (E : None = Some b) => ltac:(discriminate E)) X1) as (UB & R3).
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ mid_box R2 Of (kb_bst f0 Z0) X1) as (UL & _).
  pose proof (TailCalm.last_calm lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp _ _ _ _ _ _ R3 H) as CC.
  apply (PostWalk.last_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp) in H as (mC & ((U4 & _) & R4 & F4) & Ct4); [ | exact R3 ].
  pose proof (S2 _ _ _ (S1 _ _ _ (conj A2 (conj P A3)))) as AA.
  pose proof (TailRun.apt_un lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ mA mB _ _ _ UB (proj2 R2) (TailRun.xbg_apt lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp) AA) as AB.
  pose proof (TailRun.apt_un lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp PostWalk.LH mB mC _ _ _ U4 (proj2 R3) ltac:(unfold PostWalk.LH; intros; lia) AB) as (C1 & C2 & C3).
  assert (Go : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, H0 i -> 0 <= i < 608 /\ ~ 96 <= i < 104 /\ ~ 460 <= i < 500) -> fr TLr x y).
  { intros H0 mx my U I. apply (fr_impl _ _ _ _) with (2 := un_rg _ _ _ _ U I). intros b z _ Q. left. exact Q. }
  assert (FC : fr TLr m mC).
  { apply (fr_trans _ m m1); [ apply (Go _ _ _ U1); unfold PostWalk.TH; intros; lia | ]. apply (fr_trans _ m1 mA); [ apply (Go _ _ _ U2); unfold PostWalk.TH; intros; lia | ].
    apply (fr_trans _ mA mB); [ exact (Go _ _ _ UB (fun i H => match LU.xbg_in i H with conj A (conj B (conj _ D)) => conj A (conj B D) end)) | apply (Go _ _ _ U4); unfold PostWalk.LH; intros; lia ]. }
  assert (GB : Mem.load Mint16signed mB pool (oo + 116) = Some (Vint g)).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UB).
      - intros i Hi (_ & Q). cbn [size_chunk] in Hi. exact (TailRun.xbg_fl lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp (i - oo) ltac:(lia) Q).
      - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | exact G1 ]. }
  assert (G' : LP.calm m pool oo -> LP.calm m' pool oo)
    by (intros (g1 & L1 & Z1); rewrite G1 in L1; injection L1 as <-; apply CC; exists g; exact (conj GB Z1)).
  assert (GL : lbit m -> exists g', Mem.load Mint16signed mC pool (oo + 116) = Some (Vint g') /\ Z.testbit (Int.signed g') 0 = true).
  { intros (g1 & L1 & Z1). rewrite G1 in L1. injection L1 as <-.
    unfold SlotHole.fb0 in F4. change (oo + OW.O_FLAGS) with (oo + 116) in F4. change (k0 * SlotHole.OW.OSZ) with oo in F4.
    rewrite GB in F4. destruct (Mem.load Mint16signed mC pool (oo + 116)) as [[| g' | | | | ]|] eqn:LC; try discriminate F4.
    assert (F6 : Int.and g' Int.one = Int.and g Int.one) by congruence. exists g'. split; [ reflexivity | rewrite LU.bit0, (LU.bit0_and _ _ F6), <- LU.bit0; exact Z1 ]. }
  assert (FD : fr (fun b _ => exists id, In id rooms /\ Genv.find_symbol G id = Some b) mC m').
  { destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ apply fr_refl | ]. apply (fr_store _ _ _ _ _ _ _ St). intros _ _.
    exists id. split; [ | exact S ]. destruct I as [<- | [<- | []]]; unfold rooms; cbn [In]; auto. }
  assert (Rm : forall id b id2 b2, In id rooms -> Genv.find_symbol G id = Some b -> Genv.find_symbol G id2 = Some b2 -> existsb (Pos.eqb id2) rooms = false -> b <> b2).
  { intros id b id2 b2 I S S2' N ->. rewrite (Genv.genv_vars_inj G _ _ S S2') in I.
    assert (Q : existsb (Pos.eqb id2) rooms = true) by (apply existsb_exists; exists id2; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  assert (Kp : forall ch z x, Mem.load ch mC pool z = Some x -> Mem.load ch m' pool z = Some x).
  { intros ch z vv L. apply (fr_keep _ _ _ _ _ _ _ FD L). intros i _ (id & I & S). exact (Rm _ _ _ _ I S Hp ltac:(vm_compute; reflexivity) eq_refl). }
  split; [ exact (fr_trans _ _ _ _ FC (fr_impl _ _ _ _ (fun b z _ Q => or_intror Q) FD)) | ].
  split; [ | split; [ | split; [ | split ] ] ].
  - apply (fr_keep _ _ _ _ _ _ _ FD (proj1 R4)). intros i _ (id & I & S). exact (Rm _ _ _ _ I S Hco ltac:(vm_compute; reflexivity) eq_refl).
  - assert (Gk : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, Dt i -> ~ H0 i) -> KD Dt x y).
    { intros H0 mx my U N. apply (LU.kd_un _ _ _ _ U). intros d D (_ & Q). replace (oo + d - oo) with d in Q by lia. exact (N d D Q). }
    apply (LU.kd_t _ m m1 m'); [ apply (Gk _ _ _ U1); unfold PostWalk.TH, Dt; intros; lia | ].
    apply (LU.kd_t _ m1 mA m'); [ apply (Gk _ _ _ U2); unfold PostWalk.TH, Dt; intros; lia | ].
    apply (LU.kd_t _ mA mB m').
    { apply (Gk _ _ _ UL). intros i D (_ & N). pose proof (N (44, 212) (or_intror (or_introl eq_refl))) as N1. pose proof (N (216, 608) (or_intror (or_intror (or_introl eq_refl)))) as N2.
      cbn [fst snd] in N1, N2. unfold Dt in D. lia. }
    apply (LU.kd_t _ mB mC m'); [ apply (Gk _ _ _ U4); unfold PostWalk.LH, Dt; intros; lia | ]. intros ch d vv _ L. exact (Kp _ _ _ L).
  - exact G'.
  - intros Q. destruct (GL Q) as (g' & Lg & Zg). exists g'. exact (conj (Kp _ _ _ Lg) Zg).
  - pose proof (LU.tail_int a p0 t1 Ha Hp0 Ht) as TI. destruct (tailc a p0 t1) as ((a', p'), t'). destruct TI as (-> & E1 & E2 & _).
    split; [ exact (Kp _ _ _ C1) | split; [ rewrite E1; exact (Kp _ _ _ C2) | rewrite E2; exact (Kp _ _ _ C3) ] ].
Qed.
End SLOT.
