(* ======================================================================= *)
(* MarioCou.v -- the real cur_obj_update of the slot that runs bhvMario,     *)
(* around bhv_mario_update (MarioTurn.mario_upd), for any two stages:        *)
(*   QA   before the call: kept by the VM's own cells, by the words 1..3     *)
(*        (raw words 1, 3, 5) and by the hitbox word (37, 160)               *)
(*   QB   after it: kept by the VM's own cells and by a freed local          *)
(* The two debug natives (words 7 and 11) store nothing: sDebugPage is 0.    *)
(* A frame may also start past the call (vm_tab has every word): QAB.        *)
(*   mario_cou   the update ends in the tail (BX.COU_POST), run from a QB    *)
(*               memory, and one free                                       *)
(* NEXT (not done): the two stages.  m0 = the turn's start (FS Sn0).           *)
(*   QA m   fr (VM cells, act_kept's, INI, hitbox) m0 m, and BW m             *)
(*   QB m   exists g rs: NonTerTurn.KB, H5 Sn1 at g, MarioLoop.PQ g m, BW m;  *)
(*          g is the memory after the copy, or m0 when the frame starts past  *)
(*          the call.  The end: NonTerTurn.keep_h5 from g (L4: DH only)       *)
(*   obj_w itself must NOT be asked in between: on his first turn BEGIN_LOOP  *)
(*   has pushed the stack and curBhvCommand is still word 0 (vm_ok false)     *)
(*   the tail needs LidPlace.bstill of his slot (oFlags and 2582 = 0):        *)
(*   SlotMore.tail_cells; without it the tail may move his object.  No clause *)
(*   of obj_w or H5 says it (OPEN: MarioEnd.Hstill); the script's OR keeps  *)
(*   it (st_or)                                                              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Memory Maps Globalenvs Events.
From SM64.Generated Require debug behavior_data object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require BhvStep FpuFloor NativeDone ObjPhase ObjFloorH.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal SlotUpd.
From SM64.Proofs.WMotRRequiresA Require LidPlace SlotMore BoxHold.
Import ListNotations.
Local Open Scope Z_scope.
Module SM := SlotMore.
Module DB := debug.

Definition UPD : ident := object_list_processor._bhv_mario_update.
(* the check of his script: opcode, the word after it, the native; over a table variable *)
Definition idx : list nat := [0; 1; 2; 3; 4; 6; 7; 9; 11; 13]%nat.
Definition nxt (i : nat) : nat := match i with 4 => 6 | 7 => 9 | 9 => 11 | 11 => 13 | 13 => 7 | _ => S i end%nat.
Definition m_ok (tab : list vst) : bool := forallb (fun st => negb (Pos.eqb (v_s st) MARIOS)
  || existsb (Nat.eqb (v_i st)) idx && match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) MARIOS && Nat.eqb (v_i x) (nxt (v_i st))) l | None => true end) tab.
Lemma m_tab : m_ok vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma m_at : forall tab, m_ok tab = true -> forall st, In st tab -> v_s st = MARIOS -> In (v_i st) idx /\ forall l x, succs st = Some l -> In x l -> v_s x = MARIOS /\ v_i x = nxt (v_i st).
Proof.
  intros tab C st I E. pose proof (proj1 (forallb_forall _ _) C st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. cbn [negb orb] in Q. apply andb_prop in Q as (Q1 & Q2).
  split; [ apply existsb_exists in Q1 as (y & Iy & Ey); apply Nat.eqb_eq in Ey; rewrite Ey; exact Iy | ].
  intros l x S Ix. rewrite S in Q2. pose proof (proj1 (forallb_forall _ _) Q2 x Ix) as Q. cbv beta in Q. apply andb_prop in Q as (A & B). split; [ apply Pos.eqb_eq; exact A | apply Nat.eqb_eq; exact B ].
Qed.
Lemma m_ops : forallb (fun st => negb (Pos.eqb (v_s st) MARIOS) || SM.op_b2 MARIOS st) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition ws : list (nat * Z) := [(0%nat, 0); (1%nat, 268763136); (2%nat, 285278464); (3%nat, 285409281); (4%nat, 587202560); (6%nat, 134217728); (7%nat, 201326592); (9%nat, 201326592); (11%nat, 201326592); (13%nat, 150994944)].
Lemma w_val : forallb (fun p => match word_at MARIOS (fst p) with Some w => Z.eqb w (snd p) | None => false end) ws = true.
Proof. vm_compute. reflexivity. Qed.
Lemma w_at : forall i w, In i idx -> word_at MARIOS i = Some w -> In (i, w) ws.
Proof.
  intros i w I W. assert (X : exists z, In (i, z) ws) by (unfold idx in I; cbn [In] in I; repeat (destruct I as [<- | I]; [ eexists; unfold ws; cbn [In]; auto 20 | ]); destruct I).
  destruct X as (z & Iz). pose proof (proj1 (forallb_forall _ _) w_val _ Iz) as Q. cbn [fst snd] in Q. rewrite W in Q. apply Z.eqb_eq in Q. subst z. exact Iz.
Qed.
Lemma n7 : nth_error (words MARIOS) 8 = Some (Init_addrof DB._try_print_debug_mario_level_info Ptrofs.zero). Proof. vm_compute. reflexivity. Qed.
Lemma n9 : nth_error (words MARIOS) 10 = Some (Init_addrof UPD Ptrofs.zero). Proof. vm_compute. reflexivity. Qed.
Lemma n11 : nth_error (words MARIOS) 12 = Some (Init_addrof DB._try_do_mario_debug_object_spawn Ptrofs.zero). Proof. vm_compute. reflexivity. Qed.
Lemma w5 : word_at MARIOS 5 = Some 2424992. Proof. vm_compute. reflexivity. Qed.
Lemma dm_upd : (prog_defmap object_list_processor.prog) ! UPD = Some (Gfun (Internal object_list_processor.f_bhv_mario_update)). Proof. vm_compute. reflexivity. Qed.

Section COU.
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
Notation CU := (CU pool bcc k0).
Notation BW := (BW lp pool bco k0).
Notation VM := (SM.BX.vmc G bcc pool oo).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
(* the init words' cells: oFlags, raw 3, oIntangibleTimer *)
Definition INI : reg := Rgs pool k0 (fun d => 140 <= d < 144 \/ 148 <= d < 152 \/ 156 <= d < 160).
Definition F37 : val := Vsingle (Float32.of_int (Int.repr 37)).
Definition F160 : val := Vsingle (Float32.of_int (Int.repr 160)).
(* a cell read by the VM is kept: what the update owes the dispatch loop *)
Definition VK (m m1 : mem) : Prop := forall st, In st vm_tab -> VM m st -> VM m1 st.

Variables QA QB : mem -> Prop.
(* the script's words before the update do not write curBhvCommand (460) *)
Hypothesis Acu : forall m m', SM.BX.PfkN lp pool oo bcc m m' -> QA m -> QA m'.
(* a SET_INT / OR_INT word of his *)
Definition ISTO (st : vst) (w : Z) (m m1 : mem) : Prop :=
  Z.shiftr w 24 = 16 /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vint (SM.BX.s16_of w)) = Some m1
  \/ Z.shiftr w 24 = 17 /\ exists old, Mem.load Mint32 m pool (oo + 136 + 4 * byte2 w) = Some (Vint old)
       /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vint (Int.or old (SM.BX.u16_of w))) = Some m1.
Hypothesis Aini : forall st w m m', In st vm_tab -> v_s st = MARIOS -> word_at MARIOS (v_i st) = Some w -> ISTO st w m m' -> fr INI m m' -> (LidPlace.bstill m pool oo -> LidPlace.bstill m' pool oo) -> QA m -> QA m'.
Hypothesis Ahb : forall m m1 m2, Mem.store Mfloat32 m pool (oo + 504) F37 = Some m1 -> Mem.store Mfloat32 m1 pool (oo + 508) F160 = Some m2 -> QA m -> QA m2.
Hypothesis Abw : forall m, QA m -> BW m.
Hypothesis Bcu : forall m m', fr CU m m' -> QB m -> QB m'.
Hypothesis Bal : forall m m' b, ~ Mem.valid_block m b -> fr (fun b' _ => b' = b) m m' -> QB m -> QB m'.
Hypothesis Bbw : forall m, QB m -> BW m.
Hypothesis Bgv : forall m, QB m -> forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Hypothesis Dbg : forall m, QA m \/ QB m -> forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
Hypothesis Hupd : forall m t m1 vr, QA m -> eval_funcall function_entry2 G m (Internal object_list_processor.f_bhv_mario_update) [] t m1 vr -> QB m1 /\ VK m m1.

Definition IS (i : nat) (m : mem) : Prop := if (i <=? 9)%nat then QA m else QB m.
Definition ISx (_ : nat) (m : mem) : Prop := QB m.
Lemma is_cu : forall i m m', SM.BX.PfkN lp pool oo bcc m m' -> IS i m -> IS i m'.
Proof. intros i m m' R. unfold IS. destruct (i <=? 9)%nat; [ exact (Acu m m' R) | exact (Bcu m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) ]. Qed.
Lemma is_bw : forall i m, IS i m -> BW m.
Proof. intros i m. unfold IS. destruct (i <=? 9)%nat; [ exact (Abw m) | exact (Bbw m) ]. Qed.
Lemma is_dbg : forall i m, IS i m -> forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
Proof. intros i m H. apply (Dbg m). unfold IS in H. destruct (i <=? 9)%nat; auto. Qed.
Lemma ini_st : forall d ch m v m' z, z = oo + d -> 140 <= d /\ d + size_chunk ch <= 144 \/ 148 <= d /\ d + size_chunk ch <= 152 \/ 156 <= d /\ d + size_chunk ch <= 160 ->
  Mem.store ch m pool z v = Some m' -> fr INI m m'.
Proof. intros d ch m v m' z Ez D S. apply (fr_store _ _ _ _ _ _ _ S). intros q Hq. split; [ reflexivity | lia ]. Qed.
(* his oFlags stay off the moving bits: the OR's word has none of them *)
Lemma st_off : forall ch m z d v m', z = oo + d -> Mem.store ch m pool z v = Some m' -> d + size_chunk ch <= 140 \/ 144 <= d -> LidPlace.bstill m pool oo -> LidPlace.bstill m' pool oo.
Proof.
  intros ch m z d v m' -> S D (f & L & A). exists f. split; [ | exact A ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | ]. right. cbn [size_chunk]. lia.
Qed.
Lemma st_or : forall m z old u m', z = oo + 140 -> Mem.load Mint32 m pool z = Some (Vint old) -> Mem.store Mint32 m pool z (Vint (Int.or old u)) = Some m' -> Int.and u (Int.repr 2582) = Int.zero ->
  LidPlace.bstill m pool oo -> LidPlace.bstill m' pool oo.
Proof.
  intros m z old u m' -> Lo S Hu (f & L & A). rewrite Lo in L. injection L as ->. exists (Int.or f u). split; [ rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity | ].
  rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f), (Int.and_commut _ u), A, Hu. reflexivity.
Qed.
(* the free of the debug spawn's local *)
Lemma sp_fr : forall m t m1 vr, (forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero)) ->
  eval_funcall function_entry2 G m (Internal DB.f_try_do_mario_debug_object_spawn) [] t m1 vr -> exists b, ~ Mem.valid_block m b /\ fr (fun b' _ => b' = b) m m1.
Proof.
  intros m t m1 vr D Ev. destruct (NativeDone.sp_af G m [] t m1 vr D Ev) as (ma & b & A & F). exists b. split; [ exact (Mem.fresh_block_alloc _ _ _ _ _ A) | ].
  apply (fr_trans _ m ma m1).
  - split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A) ].
  - split; [ rewrite (Mem.nextblock_free _ _ _ _ _ F); apply Ple_refl | ]. apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros i _ N. exact (proj2 N eq_refl).
Qed.
Lemma nat_at : forall i w fid, In i idx -> word_at MARIOS i = Some w -> Z.shiftr w 24 = 12 -> nth_error (words MARIOS) (i + 1) = Some (Init_addrof fid Ptrofs.zero) ->
  (i = 7%nat /\ fid = DB._try_print_debug_mario_level_info) \/ (i = 9%nat /\ fid = UPD) \/ (i = 11%nat /\ fid = DB._try_do_mario_debug_object_spawn).
Proof.
  intros i w fid I W O N. apply (w_at i w I) in W. unfold ws in W. cbn [In] in W.
  repeat (destruct W as [E | W]; [ injection E as <- <-; try (exfalso; vm_compute in O; discriminate O) | ]); [ left | right; left | right; right | destruct W ];
    (split; [ reflexivity | ]); cbn [Nat.add] in N; [ rewrite n7 in N | rewrite n9 in N | rewrite n11 in N ]; injection N as <-; reflexivity.
Qed.
Lemma nat_run : forall i w fid bfn fd m t m1 vr, In i idx -> word_at MARIOS i = Some w -> Z.shiftr w 24 = 12 -> nth_error (words MARIOS) (i + 1) = Some (Init_addrof fid Ptrofs.zero) ->
  Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> IS i m -> IS (nxt i) m1 /\ VK m m1.
Proof.
  intros i w fid bfn fd m t m1 vr I W O N S F Ev H. destruct (nat_at i w fid I W O N) as [(-> & ->) | [(-> & ->) | (-> & ->)]].
  - rewrite (is_fn_of lp _ _ _ (linked12_LO_debug lp H12) NativeDone.dm_tpl _ _ S F) in Ev. rewrite (NativeDone.tpl_id G m [] t m1 vr (is_dbg _ m H) Ev). split; [ exact H | intros st _ V; exact V ].
  - rewrite (is_fn_of lp _ _ _ (ObjPhase.LO_olp lp H12) dm_upd _ _ S F) in Ev. exact (Hupd m t m1 vr H Ev).
  - rewrite (is_fn_of lp _ _ _ (linked12_LO_debug lp H12) NativeDone.dm_sp _ _ S F) in Ev. destruct (sp_fr m t m1 vr (is_dbg _ m H) Ev) as (b & Nv & R).
    split; [ exact (Bal m m1 b Nv R H) | ]. intros st Hst V.
    assert (K : forall ch g z v, Mem.valid_block m g -> Mem.load ch m g z = Some v -> Mem.load ch m1 g z = Some v) by (intros ch g z v Vg L; apply (fr_keep _ _ _ _ _ _ _ R L); intros x _ ->; exact (Nv Vg)).
    refine (BoxHold.vm_kd lp pool bcc k0 m m1 st Hst _ _ V).
    + intros ch q v L. exact (K ch bcc q v (Bgv m H _ _ Hcc) L).
    + intros ch d v _ L. exact (K ch pool _ v (Bgv m H _ _ Hp) L).
Qed.
Lemma eff_ini : forall st i w m m1, In st vm_tab -> v_s st = MARIOS -> v_i st = i -> In i idx -> word_at MARIOS i = Some w -> Z.shiftr w 24 <> 12 -> SM.EFF2 lp pool k0 MARIOS i w m m1 -> IS i m -> (i <> 13%nat -> IS (nxt i) m1) /\ (i = 13%nat -> m1 = m).
Proof.
  intros st i w m m1 It Es Ei I W N12 E H. pose proof W as W1. rewrite <- Ei in W1. pose proof W as W0. apply (w_at i w I) in W0. unfold ws in W0. cbn [In] in W0. unfold SM.EFF2, EFF in E. cbv zeta in E.
  repeat (destruct W0 as [Q | W0]; [ injection Q as <- <-; try (exfalso; apply N12; reflexivity) | ]); [ .. | destruct W0 ];
    match type of E with context [Z.shiftr ?x 24] => let y := eval vm_compute in (Z.shiftr x 24) in change (Z.shiftr x 24) with y in E end;
    destruct E as [[(_ & E) | [(O & E) | [(O & E) | [(O & E) | [(O & E) | (O & E)]]]]] | [(O & E) | [(O & E) | [(O & E) | [(O & E) | [(O & E) | (O & E)]]]]]];
    try discriminate O; try (subst m1; split; [ first [ intros _; exact H | intros X; destruct (X eq_refl) ] | intros X; first [ reflexivity | discriminate X ] ]).
  all: split; [ intros _ | intros X; discriminate X ].
  - apply (Aini st _ m m1 It Es W1); [ left; exact (conj eq_refl E) | | exact (st_off Mint32 m _ 156 _ m1 (eq_sym (Z.add_assoc oo 136 20)) E ltac:(cbn [size_chunk]; lia)) | exact H ]. exact (ini_st 156 Mint32 m _ m1 _ (eq_sym (Z.add_assoc oo 136 20)) ltac:(cbn [size_chunk]; lia) E).
  - destruct E as (old & Lo & E). apply (Aini st _ m m1 It Es W1); [ right; split; [ reflexivity | exists old; split; [ assumption | exact E ] ] | | exact (st_or m _ old _ m1 (eq_sym (Z.add_assoc oo 136 4)) Lo E ltac:(vm_compute; reflexivity)) | exact H ]. exact (ini_st 140 Mint32 m _ m1 _ (eq_sym (Z.add_assoc oo 136 4)) ltac:(cbn [size_chunk]; lia) E).
  - destruct E as (old & Lo & E). apply (Aini st _ m m1 It Es W1); [ right; split; [ reflexivity | exists old; split; [ assumption | exact E ] ] | | exact (st_off Mint32 m _ 148 _ m1 (eq_sym (Z.add_assoc oo 136 12)) E ltac:(cbn [size_chunk]; lia)) | exact H ]. exact (ini_st 148 Mint32 m _ m1 _ (eq_sym (Z.add_assoc oo 136 12)) ltac:(cbn [size_chunk]; lia) E).
  - destruct E as (z & m2 & Wz & S1 & S2). change (4 + 1)%nat with 5%nat in Wz. rewrite w5 in Wz. injection Wz as <-. exact (Ahb m m2 m1 S1 S2 H).
Qed.
Lemma tab_sm : forall st l st', In st vm_tab -> v_s st = MARIOS -> succs st = Some l -> In st' l -> v_s st' = MARIOS.
Proof. intros st l st' I E S I'. exact (proj1 (proj2 (m_at vm_tab m_tab st I E) l st' S I')). Qed.
Lemma istep : forall st w m m1 l st', In st vm_tab -> v_s st = MARIOS -> word_at MARIOS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  SM.EFF2 lp pool k0 MARIOS (v_i st) w m m1 -> IS (v_i st) m -> if Z.shiftr w 24 =? 9 then ISx (v_i st') m1 else IS (v_i st') m1.
Proof.
  intros st w m m1 l st' I E W S I' F H. destruct (m_at vm_tab m_tab st I E) as (Ix & N). destruct (N l st' S I') as (_ & ->).
  assert (Q : (v_i st <> 13%nat -> IS (nxt (v_i st)) m1) /\ (v_i st = 13%nat -> m1 = m)).
  { destruct (Z.eq_dec (Z.shiftr w 24) 12) as [O | O]; [ | exact (eff_ini st _ w m m1 I E eq_refl Ix W O F H) ].
    unfold SM.EFF2, EFF in F. cbv zeta in F. rewrite O in F.
    destruct F as [[([Q | [Q | Q]] & _) | [(Q & _) | [(Q & _) | [(Q & _) | [(Q & _) | (_ & F)]]]]] | [(Q & _) | [(Q & _) | [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]]]]; try discriminate Q.
    destruct F as (fid & bfn & fd & t & vr & Nf & Sf & Ff & Ev). split; [ intros _; exact (proj1 (nat_run _ w fid bfn fd m t m1 vr Ix W O Nf Sf Ff Ev H)) | ].
    intros X. rewrite X in W. exfalso. apply (w_at 13) in W; [ | rewrite <- X; exact Ix ]. unfold ws in W. cbn [In] in W. repeat (destruct W as [W | W]; [ first [ discriminate W | injection W as <-; discriminate O ] | ]). destruct W. }
  destruct (Z.eqb_spec (Z.shiftr w 24) 9) as [O | O]; [ | apply (proj1 Q) ]. 2:{ intros X. rewrite X in W. apply (w_at 13) in W; [ | rewrite <- X; exact Ix ]. unfold ws in W. cbn [In] in W. repeat (destruct W as [W | W]; [ first [ discriminate W | injection W as <-; apply O; reflexivity ] | ]). destruct W. }
  unfold ISx.
  assert (X : v_i st = 13%nat).
  { apply (w_at _ w Ix) in W. unfold ws in W. cbn [In] in W. repeat (destruct W as [W | W]; [ injection W as X <-; first [ symmetry; exact X | discriminate O ] | ]). destruct W. }
  rewrite (proj2 Q X). rewrite X in H. exact H.
Qed.
Lemma inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = MARIOS -> word_at MARIOS (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IS (v_i s0) m ->
  nth_error (words MARIOS) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof. intros s0 w m fid bfn fd t m1 vr I E W O H N S F Ev. exact (proj2 (nat_run _ w fid bfn fd m t m1 vr (proj1 (m_at vm_tab m_tab s0 I E)) W O N S F Ev H)). Qed.
Lemma no30 : forall i w m, word_at MARIOS i = Some w -> Z.shiftr w 24 = 30 -> IS i m -> ObjFloorH.ff_ok G m.
Proof.
  intros i w m W O _. exfalso. assert (X : forall j, match word_at MARIOS j with Some x => Z.shiftr x 24 <> 30 | None => True end).
  { intros j. do 14 (destruct j as [ | j ]; [ vm_compute; first [ exact I | discriminate ] | ]). unfold word_at. rewrite (proj2 (nth_error_None (words MARIOS) _)); [ exact I | ]. assert (L : List.length (words MARIOS) = 14%nat) by (vm_compute; reflexivity). rewrite L. lia. }
  specialize (X i). rewrite W in X. exact (X O).
Qed.

(* ---- the whole update ---- *)
Theorem mario_cou : forall m0 t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = MARIOS -> SM.BX.Vo lp pool oo m0 st -> cur m0 -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) ->
  (* QA at the start; or QB, if the frame starts past the call *)
  (forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> SM.PRE lp pool bcc k0 m0 m -> QA m /\ QB m) ->
  exists st' bF le m3 t3 le3 m6 out, v_s st' = MARIOS /\ QB m3 /\ SM.BX.Vo lp pool oo m3 st'
    /\ exec_stmt function_entry2 G empty_env le m3 SM.BX.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m'.
Proof.
  intros m0 t m' vr st Ev I E V C Gv I0.
  destruct (SM.slot_run_g lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 MARIOS IS ISx is_cu (fun _ => Bcu) (fun _ m H => bw_o _ _ _ _ _ (Bbw m H)) is_bw tab_sm
     (SM.srows2 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 MARIOS IS ISx is_cu (fun _ => Bcu) is_bw m_ops istep inat no30) m0 t m' vr st Ev I E V C Gv) as (st' & bF & le & m3 & t3 & le3 & m6 & out & _ & E' & Q & R).
  - intros m R A Pm. destruct (I0 m R A Pm) as (X & Y). unfold IS. destruct (v_i st <=? 9)%nat; assumption.
  - exists st', bF, le, m3, t3, le3, m6, out. exact (conj E' (conj Q R)).
Qed.
End COU.
