(* ======================================================================= *)
(* ObjInv.v -- the loop invariant INV_k of one object's cur_obj_update     *)
(* (GOAL 2 objects, W2, 2026-11-07; state-indexed 2026-11-09).             *)
(*                                                                         *)
(* BhvStep.cou_real runs the REAL cur_obj_update of slot k under a         *)
(* section invariant INV st m (the VM is about to execute st), kept by  *)
(* the frame Pfr (everything but the VM cursor gCurBhvCommand and slot k's *)
(* VM cells [O_CMD, O_STK + 34)).  Between frames the run carries Pobjl    *)
(* (HeightFrame), whose obj_w reads slot k's VM cells, so Pobjl itself is  *)
(* not kept while the dispatch loop moves them.  INV_k is Pobjl up to    *)
(* the VM cells, by a GHOST memory g:                                     *)
(*   Ple nb0 (nextblock m) /\ cur m /\                                     *)
(*   exists g, GPs st g /\ Ple (nextblock g) nb0                           *)
(*             /\ Mem.unchanged_on Pfr g m /\ nvB scr_b g m                *)
(* GPs st g: g is a Pobjl memory whose slot k holds the update's start     *)
(* state st0 and the step's fact X (GPo) -- or, at the pole window Wp, g   *)
(* is such a memory up to slot k's interact type and hitbox (PPk).         *)
(*                                                                         *)
(* THE POLE WINDOW (2026-11-09, FOUND/REPAIRED; docs/TRUST.md).            *)
(* bhvPoleGrabbing's first update runs word 2 SET_INT(oInteractType,      *)
(* INTERACT_POLE), words 3-4 SET_HITBOX(80, 1500), words 5-6 CALL_NATIVE  *)
(* bhv_pole_init (hitboxHeight = 10 * bparam2).  Between word 2 and the    *)
(* native the slot is an INTERACT_POLE object whose hitboxHeight is not    *)
(* its pole's (allocate_object's 100, then 1500), so obj_w's kind_ok is    *)
(* false there IN THE GAME: the earlier INV_k (Pobjl after every command) *)
(* was not an invariant, and its row premises were false (both capstones  *)
(* vacuous from ef77325a).  The repair relaxes slot k's interact type and  *)
(* hitbox cells (Rc) at the states 2, 3, 5 of bhvPoleGrabbing (Wp) ONLY;   *)
(* every other slot and every other cell keeps the frame-start memory's    *)
(* obj_w.  The native (BhvStep.native_res, the special scripts' residual)  *)
(* re-establishes GPo: obj_w's pole pins (ObjWorld.pin_ok, P) give the     *)
(* height bhv_pole_init writes.  Words 2-5 run once (before BEGIN_LOOP at  *)
(* word 8); every later update runs words 9-11 only.                       *)
(* The exit (ObjExit) is at a successor of a BREAK-type command (ext),     *)
(* never in Wp (vm, ext_nW): there the ghost is GPo.                       *)
(*                                                                         *)
(* PROVED here: BhvStep's frame hypotheses for INV_k -- Hinv (scr_ok /    *)
(* cmdtab_ok), Hinv_cur, Hinv_frame, Hinv_succ, inv_free -- and the entry. *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Generated Require behavior_script.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld BhvStep ClearKeep ObjWorld ObjFamily ObjSelf.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.

(* ---------------------------------------------------------------------- *)
(* 1. The pole window, decided over the VM table.                          *)
(* ---------------------------------------------------------------------- *)
Definition Wp (s : vst) : Prop := v_s s = OW.POLES /\ In (v_i s) [2; 3; 5]%nat.

Definition Wpb (s : vst) : bool := Pos.eqb (v_s s) OW.POLES && existsb (Nat.eqb (v_i s)) [2; 3; 5]%nat.

Lemma Wp_b : forall s, Wp s <-> Wpb s = true.
Proof.
  intros s. unfold Wp, Wpb. rewrite andb_true_iff, Pos.eqb_eq, existsb_exists. split.
  - intros (E & H). split; [ exact E | exists (v_i s); split; [ exact H | apply Nat.eqb_refl ] ].
  - intros (E & (x & Hx & Ex)). apply Nat.eqb_eq in Ex. subst x. exact (conj E Hx).
Qed.

Lemma Wp_dec : forall s, {Wp s} + {~ Wp s}.
Proof.
  intros s. destruct (Wpb s) eqn:E; [ left; apply Wp_b; exact E | right; intros H; apply Wp_b in H; congruence ].
Qed.

Definition ncnb (st : vst) : bool :=
  match word_at (v_s st) (v_i st) with Some w => negb (Z.shiftr w 24 =? 12) | None => true end
  || negb (existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts).

Lemma ncn_b : forall st, BhvStep.ncn0 st -> ncnb st = true.
Proof.
  intros st [H | (H & _)]; unfold ncnb.
  - destruct (word_at (v_s st) (v_i st)) as [w|] eqn:E; [ | reflexivity ].
    pose proof (proj1 (H w eq_refl)) as Hn. apply Z.eqb_neq in Hn. rewrite Hn. reflexivity.
  - rewrite H. apply orb_true_r.
Qed.

(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma wsucc_chk :
  forallb (fun st => negb (Wpb st) || negb (ncnb st)
                     || match succs st with Some l => forallb Wpb l | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the index stays in the window along an edge whose command is not the
   pole's CALL_NATIVE (word 5, the residual's) *)
Lemma W_succ : forall st l st', In st vm_tab -> succs st = Some l -> In st' l ->
  BhvStep.ncn0 st -> Wp st -> Wp st'.
Proof.
  intros st l st' Hst Hl Hin Hn Hw. pose proof wsucc_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A.
  rewrite (proj1 (Wp_b st) Hw), (ncn_b st Hn), Hl in A. cbn [negb orb] in A.
  apply Wp_b. rewrite forallb_forall in A. exact (A st' Hin).
Qed.

Lemma ext_chk :
  forallb (fun sp => match word_at (v_s sp) (v_i sp) with
                     | Some w => negb (existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops)
                     | None => true end
                     || match succs sp with Some l => forallb (fun x => negb (Wpb x)) l | None => true end)
    vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the loop exits outside the window *)
Lemma ext_nW : forall st', BhvStep.ext st' -> ~ Wp st'.
Proof.
  intros st' (sp & w & l & Hsp & Hw & Hb & Hl & Hin) Hwp. pose proof ext_chk as A.
  rewrite forallb_forall in A. specialize (A sp Hsp). cbv beta in A. rewrite Hw, Hl in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Hb | apply Z.eqb_refl ]).
  rewrite E in A. cbn [negb orb] in A. rewrite forallb_forall in A.
  pose proof (A st' Hin) as B. rewrite (proj1 (Wp_b st') Hwp) in B. discriminate B.
Qed.

Lemma wops_chk :
  forallb (fun st => negb (Wpb st)
                     || match word_at (v_s st) (v_i st) with
                        | Some w => ((Z.shiftr w 24 =? 16) && (byte2 w =? 42)
                                     && Int.eq (BhvStep.s16_of w) (Int.repr WMotRWorld.INTERACT_POLE))
                                    || (Z.shiftr w 24 =? 35) || (Z.shiftr w 24 =? 12)
                        | None => false end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the window's commands: SET_INT(oInteractType, POLE), SET_HITBOX, CALL_NATIVE *)
Lemma W_ops : forall st w, In st vm_tab -> Wp st -> word_at (v_s st) (v_i st) = Some w ->
  (Z.shiftr w 24 = 16 /\ byte2 w = 42 /\ BhvStep.s16_of w = Int.repr WMotRWorld.INTERACT_POLE)
  \/ Z.shiftr w 24 = 35 \/ Z.shiftr w 24 = 12.
Proof.
  intros st w Hst Hwp Hw. pose proof wops_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite (proj1 (Wp_b st) Hwp), Hw in A. cbn [negb orb] in A.
  apply orb_true_iff in A as [A | A]; [ apply orb_true_iff in A as [A | A] | ].
  - left. apply andb_prop in A as [A A3]. apply andb_prop in A as [A1 A2].
    apply Z.eqb_eq in A1. apply Z.eqb_eq in A2. apply Int.same_if_eq in A3. tauto.
  - right; left. apply Z.eqb_eq. exact A.
  - right; right. apply Z.eqb_eq. exact A.
Qed.

(* an op outside the window's three is not run in the window *)
Lemma W_not : forall st w op, In st vm_tab -> Wp st -> word_at (v_s st) (v_i st) = Some w ->
  Z.shiftr w 24 = op -> op <> 16 -> op <> 35 -> op <> 12 -> False.
Proof.
  intros st w op Hst Hwp Hw Ho N1 N2 N3.
  (* PERF: [contradiction] here took 175 s *)
  destruct (W_ops st w Hst Hwp Hw) as [(E & _) | [E | E]]; rewrite Ho in E; [ exact (N1 E) | exact (N2 E) | exact (N3 E) ].
Qed.

(* the pole is a special script (its natives are the residual's) *)
Lemma W_sp : forall st, Wp st -> existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true.
Proof. intros st (E & _). rewrite E. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 1b. The cannon's prologue (2026-11-09).  bhvCannon's words 0..6 (BEGIN, *)
(*     OR_INT, SPAWN_CHILD, SET_INT(oInteractType, CANNON_BASE),           *)
(*     ADD_FLOAT(oPosY, -340)) run once; obj_w's cannon pin D holds the    *)
(*     slot at its lid's y at index 0 and pins nothing from index 7 on.    *)
(*     inP: the prologue's states; sL: the state after it (CANS@7, empty  *)
(*     stack), the anchor of the RE-ANCHORED ghost (ObjRows.t_addf).       *)
(* ---------------------------------------------------------------------- *)
Definition inP (s : vst) : Prop := v_s s = OW.CANS /\ (v_i s <= 6)%nat.
Definition inPb (s : vst) : bool := Pos.eqb (v_s s) OW.CANS && Nat.leb (v_i s) 6.

Lemma inP_b : forall s, inP s <-> inPb s = true.
Proof.
  intros s. unfold inP, inPb. rewrite andb_true_iff, Pos.eqb_eq, Nat.leb_le. tauto.
Qed.

Lemma inP_dec : forall s, {inP s} + {~ inP s}.
Proof.
  intros s. destruct (inPb s) eqn:E; [ left; apply inP_b; exact E | right; intros H; apply inP_b in H; congruence ].
Qed.

Definition sL : vst := {| v_s := OW.CANS; v_i := 7%nat; v_k := [] |}.

Lemma sL_tab : In sL vm_tab.
Proof.
  assert (A : existsb (vst_eqb sL) vm_tab = true) by (vm_compute; reflexivity).
  apply existsb_exists in A as (x & Hx & E). unfold vst_eqb in E.
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2.
  destruct x as [s i k]. cbn in E1, E2, E3. subst.
  destruct k; [ exact Hx | discriminate E3 ].
Qed.

Lemma inP_W : forall s, inP s -> ~ Wp s.
Proof. intros s (E & _) (E' & _). rewrite E in E'. vm_compute in E'. discriminate E'. Qed.

(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma pback_chk :
  forallb (fun st => inPb st || match succs st with Some l => forallb (fun x => negb (inPb x)) l | None => true end)
    vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the prologue is entered only at its start: a VM edge into it comes from it *)
Lemma P_back : forall st l st', In st vm_tab -> succs st = Some l -> In st' l -> inP st' -> inP st.
Proof.
  intros st l st' Hst Hl Hin Hp. pose proof pback_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite Hl in A.
  destruct (inPb st) eqn:E; [ apply inP_b; exact E | ]. cbn [orb] in A.
  rewrite forallb_forall in A. pose proof (A st' Hin) as B. rewrite (proj1 (inP_b st') Hp) in B. discriminate B.
Qed.

(* the prologue's ADD_FLOAT: word 6, oPosY (field 7), its one successor sL *)
Lemma paddf_chk :
  forallb (fun st => negb (inPb st)
                     || match word_at (v_s st) (v_i st) with
                        | Some w => negb (Z.shiftr w 24 =? 13)
                                    || ((v_i st =? 6)%nat && (byte2 w =? 7) && stk_eqb (v_k st) []
                                        && match succs st with Some [x] => vst_eqb x sL | _ => false end)
                        | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma P_addf : forall st w, In st vm_tab -> inP st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 13 ->
  v_i st = 6%nat /\ byte2 w = 7 /\ v_k st = [] /\ succs st = Some [sL].
Proof.
  intros st w Hst Hp Hw Ho. pose proof paddf_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite (proj1 (inP_b st) Hp), Hw, Ho in A. cbn [negb orb Z.eqb] in A.
  apply andb_prop in A as [A A4]. apply andb_prop in A as [A A3]. apply andb_prop in A as [A1 A2].
  apply Nat.eqb_eq in A1. apply Z.eqb_eq in A2.
  split; [ exact A1 | split; [ exact A2 | split ] ].
  - destruct (v_k st); [ reflexivity | discriminate A3 ].
  - destruct (succs st) as [[| x [| y l]] |]; try discriminate A4.
    unfold vst_eqb in A4. apply andb_prop in A4 as [A4 E3]. apply andb_prop in A4 as [E1 E2].
    apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. destruct x as [s i k]. cbn in E1, E2, E3. subst.
    destruct k; [ reflexivity | discriminate E3 ].
Qed.

(* the prologue's states have an empty stack *)
Lemma pstk_chk : forallb (fun st => negb (inPb st) || stk_eqb (v_k st) []) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma P_stk : forall st, In st vm_tab -> inP st -> v_k st = [].
Proof.
  intros st Hst Hp. pose proof pstk_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite (proj1 (inP_b st) Hp) in A. cbn [negb orb] in A.
  destruct (v_k st); [ reflexivity | discriminate A ].
Qed.

(* the cannon is a special script (its natives are the residual's) *)
Lemma P_sp : existsb (Pos.eqb OW.CANS) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.

(* the loop exits with a cannon past its prologue (and at an index < 1000) *)
Lemma ext_can_chk :
  forallb (fun sp => match word_at (v_s sp) (v_i sp) with
                     | Some w => negb (existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops)
                     | None => true end
                     || match succs sp with
                        | Some l => forallb (fun x => negb (Pos.eqb (v_s x) OW.CANS)
                                                      || (Nat.leb 7 (v_i x) && Nat.ltb (v_i x) 1000)) l
                        | None => true end)
    vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ext_can : forall st', BhvStep.ext st' -> v_s st' = OW.CANS -> (7 <= v_i st' /\ v_i st' < 1000)%nat.
Proof.
  intros st' (sp & w & l & Hsp & Hw & Hb & Hl & Hin) Ec. pose proof ext_can_chk as A.
  rewrite forallb_forall in A. specialize (A sp Hsp). cbv beta in A. rewrite Hw, Hl in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Hb | apply Z.eqb_refl ]).
  rewrite E in A. cbn [negb orb] in A. rewrite forallb_forall in A.
  pose proof (A st' Hin) as B. rewrite Ec, Pos.eqb_refl in B. cbn [negb orb] in B.
  apply andb_prop in B as [B1 B2]. apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. lia.
Qed.

(* the exit is outside the prologue *)
Lemma ext_nP : forall st', BhvStep.ext st' -> ~ inP st'.
Proof. intros st' Hx (E & Hi). pose proof (ext_can st' Hx E). lia. Qed.

(* ---------------------------------------------------------------------- *)
(* 1c. The cannon's trajectory regions (2026-11-09).  obj_w pins a cannon  *)
(*     base's (oAction, oPrevAction, oTimer) with its position and home    *)
(*     by its command offset (ObjWorld.can_traj): word 0 the spawned base, *)
(*     word 7 the dropped one, words 8.. the trajectory.  creg: the        *)
(*     region of a cannon state (0: words 0..6, 1: word 7, 2: words 8..). *)
(*     s8: CANS@8 (empty stack), the anchor past SET_HOME (ObjHome).        *)
(*     Along a VM edge a same-index keep is asked on (BhvStep.ncn) the    *)
(*     region stays and word 14 (END_LOOP, after the native) is not       *)
(*     entered; only END_LOOP may BREAK; the exit is word 12.              *)
(* ---------------------------------------------------------------------- *)
Definition s8 : vst := {| v_s := OW.CANS; v_i := 8%nat; v_k := [] |}.

Lemma s8_tab : In s8 vm_tab.
Proof.
  assert (A : existsb (vst_eqb s8) vm_tab = true) by (vm_compute; reflexivity).
  apply existsb_exists in A as (x & Hx & E). unfold vst_eqb in E.
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2.
  destruct x as [s i k]. cbn in E1, E2, E3. subst.
  destruct k; [ exact Hx | discriminate E3 ].
Qed.

Definition creg (s : vst) : nat := if Nat.leb (v_i s) 6 then 0 else if Nat.eqb (v_i s) 7 then 1 else 2.

Definition R8n (s : vst) : Prop := v_s s = OW.CANS /\ (8 <= v_i s)%nat /\ v_i s <> 14%nat.

Lemma s8_R8n : R8n s8.
Proof. split; [ reflexivity | split; [ apply le_n | discriminate ] ]. Qed.

Lemma creg2 : forall s s', creg s' = creg s -> (8 <= v_i s)%nat -> (8 <= v_i s')%nat.
Proof.
  intros s s' E H. unfold creg in E.
  destruct (Nat.leb_spec (v_i s) 6); destruct (Nat.eqb_spec (v_i s) 7);
    destruct (Nat.leb_spec (v_i s') 6); destruct (Nat.eqb_spec (v_i s') 7); lia.
Qed.

Lemma sL_word : exists w, word_at OW.CANS 7 = Some w /\ Z.shiftr w 24 = 45.
Proof.
  assert (A : option_map (fun w => Z.shiftr w 24) (word_at OW.CANS 7) = Some 45) by (vm_compute; reflexivity).
  destruct (word_at OW.CANS 7) as [w|]; [ | discriminate A ].
  exists w. injection A as A. exact (conj eq_refl A).
Qed.

Lemma c14_word : exists w, word_at OW.CANS 14 = Some w /\ Z.shiftr w 24 = 9.
Proof.
  assert (A : option_map (fun w => Z.shiftr w 24) (word_at OW.CANS 14) = Some 9) by (vm_compute; reflexivity).
  destruct (word_at OW.CANS 14) as [w|]; [ | discriminate A ].
  exists w. injection A as A. exact (conj eq_refl A).
Qed.

Lemma sL_op : forall w, word_at OW.CANS 7 = Some w -> Z.shiftr w 24 = 45.
Proof. intros w H. destruct sL_word as (w' & H' & E). rewrite H in H'. injection H' as <-. exact E. Qed.

(* SET_HOME at sL: no same-index edge *)
Lemma sL_ncn0 : ~ BhvStep.ncn0 sL.
Proof.
  destruct sL_word as (w & Hw & Ho).
  intros [H | (_ & H)]; [ destruct (H w Hw) as (_ & _ & N) | destruct (H w Hw) as (_ & N) ]; exact (N Ho).
Qed.

(* END_LOOP at word 14 *)
Lemma c14_ncn : forall st, v_s st = OW.CANS -> v_i st = 14%nat -> ~ BhvStep.ncn st.
Proof.
  intros st Es Ei (_ & H9). destruct c14_word as (w & Hw & Ho).
  rewrite <- Es, <- Ei in Hw. exact (H9 w Hw Ho).
Qed.

Definition ncnbb (st : vst) : bool :=
  match word_at (v_s st) (v_i st) with
  | Some w => negb (Z.shiftr w 24 =? 13) && negb (Z.shiftr w 24 =? 45) && negb (Z.shiftr w 24 =? 9)
              && (negb (Z.shiftr w 24 =? 12) || negb (existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts))
  | None => true end.

Lemma ncn_bb : forall st, BhvStep.ncn st -> ncnbb st = true.
Proof.
  intros st (H0 & H9). unfold ncnbb. destruct (word_at (v_s st) (v_i st)) as [w|] eqn:E; [ | reflexivity ].
  rewrite (proj2 (Z.eqb_neq _ _) (H9 w eq_refl)).
  destruct H0 as [H | (Hs & H)].
  - destruct (H w E) as (N12 & N13 & N45).
    rewrite (proj2 (Z.eqb_neq _ _) N12), (proj2 (Z.eqb_neq _ _) N13), (proj2 (Z.eqb_neq _ _) N45). reflexivity.
  - destruct (H w E) as (N13 & N45).
    rewrite (proj2 (Z.eqb_neq _ _) N13), (proj2 (Z.eqb_neq _ _) N45), Hs. cbn. apply orb_true_r.
Qed.

(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma creg_chk :
  forallb (fun st => negb (Pos.eqb (v_s st) OW.CANS) || negb (ncnbb st)
                     || match succs st with
                        | Some l => forallb (fun x => Pos.eqb (v_s x) OW.CANS && Nat.eqb (creg x) (creg st)
                                                      && negb (Nat.eqb (v_i x) 14)) l
                        | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma can_reg : forall st l st', In st vm_tab -> v_s st = OW.CANS -> succs st = Some l -> In st' l ->
  BhvStep.ncn st -> v_s st' = OW.CANS /\ creg st' = creg st /\ v_i st' <> 14%nat.
Proof.
  intros st l st' Hst Ec Hl Hin Hn. pose proof creg_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite (ncn_bb st Hn), Hl, Ec, Pos.eqb_refl in A. cbn [negb orb] in A.
  rewrite forallb_forall in A. pose proof (A st' Hin) as B.
  apply andb_prop in B as [B B3]. apply andb_prop in B as [B1 B2].
  apply Pos.eqb_eq in B1. apply Nat.eqb_eq in B2. apply negb_true_iff in B3. apply Nat.eqb_neq in B3.
  exact (conj B1 (conj B2 B3)).
Qed.

Lemma can_brk_chk :
  forallb (fun st => negb (Pos.eqb (v_s st) OW.CANS)
                     || match word_at (v_s st) (v_i st) with
                        | Some w => negb (existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops) || Nat.eqb (v_i st) 14
                        | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the cannon BREAKs at END_LOOP only *)
Lemma can_brk : forall st w, In st vm_tab -> v_s st = OW.CANS -> word_at (v_s st) (v_i st) = Some w ->
  In (Z.shiftr w 24) BhvStep.brk_ops -> v_i st = 14%nat.
Proof.
  intros st w Hst Ec Hw Hb. pose proof can_brk_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite Hw in A. rewrite Ec, Pos.eqb_refl in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Hb | apply Z.eqb_refl ]).
  rewrite E in A. cbn [negb orb] in A. apply Nat.eqb_eq. exact A.
Qed.

Lemma ext_c12_chk :
  forallb (fun sp => match word_at (v_s sp) (v_i sp) with
                     | Some w => negb (existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops)
                     | None => true end
                     || match succs sp with
                        | Some l => forallb (fun x => negb (Pos.eqb (v_s x) OW.CANS) || Nat.eqb (v_i x) 12) l
                        | None => true end)
    vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the cannon's loop exits at word 12 (END_LOOP's BREAK) *)
Lemma ext_c12 : forall st', BhvStep.ext st' -> v_s st' = OW.CANS -> v_i st' = 12%nat.
Proof.
  intros st' (sp & w & l & Hsp & Hw & Hb & Hl & Hin) Ec. pose proof ext_c12_chk as A.
  rewrite forallb_forall in A. specialize (A sp Hsp). cbv beta in A. rewrite Hw, Hl in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Hb | apply Z.eqb_refl ]).
  rewrite E in A. cbn [negb orb] in A. rewrite forallb_forall in A.
  pose proof (A st' Hin) as B. rewrite Ec, Pos.eqb_refl in B. cbn [negb orb] in B. apply Nat.eqb_eq. exact B.
Qed.

(* the cannon's SET_HOME is sL's (word 7) only, its ADD_FLOAT the
   prologue's only; sL's one successor is s8; the cannon states at word 7
   are sL *)
Lemma can_op_chk :
  forallb (fun st => negb (Pos.eqb (v_s st) OW.CANS)
                     || (negb (Nat.eqb (v_i st) 7) || vst_eqb st sL)
                        && match word_at (v_s st) (v_i st) with
                           | Some w => (negb (Z.shiftr w 24 =? 45) || vst_eqb st sL)
                                       && (negb (Z.shiftr w 24 =? 13) || inPb st)
                           | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma can_op : forall st, In st vm_tab -> v_s st = OW.CANS ->
  (v_i st = 7%nat -> st = sL)
  /\ forall w, word_at (v_s st) (v_i st) = Some w ->
     (Z.shiftr w 24 = 45 -> st = sL) /\ (Z.shiftr w 24 = 13 -> inP st).
Proof.
  intros st Hst Ec. pose proof can_op_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite Ec, Pos.eqb_refl in A. cbn [negb orb] in A.
  apply andb_prop in A as [A1 A2]. split.
  - intros E7. rewrite E7 in A1. cbn [Nat.eqb negb orb] in A1. exact (BhvStep.vst_eqb_eq _ _ A1).
  - intros w Hw. rewrite Ec in Hw. rewrite Hw in A2. apply andb_prop in A2 as [B1 B2]. split.
    + intros E. rewrite E in B1. cbn [Z.eqb negb orb Pos.eqb] in B1. exact (BhvStep.vst_eqb_eq _ _ B1).
    + intros E. rewrite E in B2. cbn [Z.eqb negb orb Pos.eqb] in B2. apply inP_b. exact B2.
Qed.

Lemma can_lt_chk : forallb (fun st => negb (Pos.eqb (v_s st) OW.CANS) || Nat.ltb (v_i st) 15) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma can_lt : forall st, In st vm_tab -> v_s st = OW.CANS -> (v_i st < 15)%nat.
Proof.
  intros st Hst Ec. pose proof can_lt_chk as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A. rewrite Ec, Pos.eqb_refl in A. cbn [negb orb] in A.
  apply Nat.ltb_lt. exact A.
Qed.

Lemma sL_succ_chk : match succs sL with Some [x] => vst_eqb x s8 | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sL_succ : forall l st', succs sL = Some l -> In st' l -> st' = s8.
Proof.
  intros l st' Hl Hin. pose proof sL_succ_chk as A. rewrite Hl in A.
  destruct l as [| x [| y l]]; try discriminate A. destruct Hin as [<- | []].
  exact (BhvStep.vst_eqb_eq _ _ A).
Qed.

(* ---------------------------------------------------------------------- *)
(* 1d. The cannon lid (2026-11-25; ObjWorld.slot_tab row 3).  bhvCannonClosed: *)
(*     BEGIN (0), OR_INT (1), LOAD_COLLISION_DATA (2), SET_HOME (4),         *)
(*     CALL_NATIVE init (5), BEGIN_LOOP (7), CALL_NATIVE loop (8),           *)
(*     CALL_NATIVE load_object_collision_model (10), END_LOOP (12).          *)
(*     Decided over the VM table: past word 4 only CALL_NATIVE, BEGIN_LOOP   *)
(*     and END_LOOP run; word 4 is SET_HOME and no other word is; an edge    *)
(*     into words <= 4 comes from words <= 4, an edge out of them leaves     *)
(*     word 4; the loop exits past word 4.                                   *)
(*     HLk, INV_k's lid clause: an update that started at or before word 4   *)
(*     (the lid's first, in the game) is still there while the VM is, and   *)
(*     once past word 4 the slot's HOME is a lid's macro position.  SET_HOME *)
(*     (ObjRows.t_home) establishes it; every other command keeps it.         *)
(* ---------------------------------------------------------------------- *)
(* PERF TRAP: stated inline (see BhvStep.chk42_ok) *)
Lemma lid_chk_ok :
  forallb (fun st => negb (Pos.eqb (v_s st) OW.LIDS)
    || (Nat.ltb (v_i st) 16
        && match word_at (v_s st) (v_i st) with
           | Some w => (negb (Nat.ltb 4 (v_i st)) || existsb (Z.eqb (Z.shiftr w 24)) [8; 9; 12])
                       && (negb (Z.shiftr w 24 =? 45) || Nat.eqb (v_i st) 4)
                       && (negb (Nat.eqb (v_i st) 4) || (Z.shiftr w 24 =? 45))
                       && existsb (Z.eqb (Z.shiftr w 24)) [0; 17; 42; 45; 12; 8; 9]
           | None => false end
        && match succs st with
           | Some l => forallb (fun x => Pos.eqb (v_s x) OW.LIDS
                         && (negb (Nat.leb (v_i x) 4) || Nat.leb (v_i st) 4)
                         && (negb (Nat.ltb 4 (v_i x)) || Nat.leb 4 (v_i st))) l
           | None => true end)) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lid_facts : forall st, In st vm_tab -> v_s st = OW.LIDS ->
  (v_i st < 16)%nat
  /\ (exists w, word_at (v_s st) (v_i st) = Some w
       /\ ((4 < v_i st)%nat -> existsb (Z.eqb (Z.shiftr w 24)) [8; 9; 12] = true)
       /\ (Z.shiftr w 24 = 45 -> v_i st = 4%nat)
       /\ (v_i st = 4%nat -> Z.shiftr w 24 = 45)
       /\ existsb (Z.eqb (Z.shiftr w 24)) [0; 17; 42; 45; 12; 8; 9] = true)
  /\ (forall l st', succs st = Some l -> In st' l ->
       v_s st' = OW.LIDS /\ ((v_i st' <= 4)%nat -> (v_i st <= 4)%nat) /\ ((4 < v_i st')%nat -> (4 <= v_i st)%nat)).
Proof.
  intros st Hst El. pose proof lid_chk_ok as A. rewrite forallb_forall in A.
  specialize (A st Hst). cbv beta in A.
  destruct (word_at (v_s st) (v_i st)) as [w |] eqn:Hw;
    destruct (succs st) as [l0 |] eqn:Hl; rewrite El, Pos.eqb_refl in A; cbn [negb orb] in A;
    rewrite !andb_true_iff in A;
    [ | | destruct A as ((_ & F) & _); discriminate F .. ].
  - destruct A as ((L16 & (((X1 & X2) & X3) & X4)) & S).
    split; [ apply Nat.ltb_lt; exact L16 | split ].
    + exists w. split; [ reflexivity | split; [ | split; [ | split ] ] ].
      * intros H4. apply Nat.ltb_lt in H4. rewrite H4 in X1. exact X1.
      * intros E. rewrite E, Z.eqb_refl in X2. cbn [negb orb] in X2. apply Nat.eqb_eq. exact X2.
      * intros E. rewrite E, Nat.eqb_refl in X3. cbn [negb orb] in X3. apply Z.eqb_eq. exact X3.
      * exact X4.
    + intros l st' Hl' Hin. try rewrite Hl in Hl'. injection Hl' as <-. rewrite forallb_forall in S.
      pose proof (S st' Hin) as S'. cbv beta in S'. rewrite !andb_true_iff in S'.
      destruct S' as ((S0 & S1) & S2). split; [ apply Pos.eqb_eq; exact S0 | split ].
      * intros H. apply Nat.leb_le in H. rewrite H in S1. cbn [negb orb] in S1. apply Nat.leb_le. exact S1.
      * intros H. apply Nat.ltb_lt in H. rewrite H in S2. cbn [negb orb] in S2. apply Nat.leb_le. exact S2.
  - destruct A as ((L16 & (((X1 & X2) & X3) & X4)) & _).
    split; [ apply Nat.ltb_lt; exact L16 | split ].
    + exists w. split; [ reflexivity | split; [ | split; [ | split ] ] ].
      * intros H4. apply Nat.ltb_lt in H4. rewrite H4 in X1. exact X1.
      * intros E. rewrite E, Z.eqb_refl in X2. cbn [negb orb] in X2. apply Nat.eqb_eq. exact X2.
      * intros E. rewrite E, Nat.eqb_refl in X3. cbn [negb orb] in X3. apply Z.eqb_eq. exact X3.
      * exact X4.
    + intros l st' Hl' _. try rewrite Hl in Hl'. discriminate Hl'.
Qed.

Lemma ext_lid_chk :
  forallb (fun sp => match word_at (v_s sp) (v_i sp) with
                     | Some w => negb (existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops)
                     | None => true end
                     || match succs sp with
                        | Some l => forallb (fun x => negb (Pos.eqb (v_s x) OW.LIDS) || Nat.ltb 4 (v_i x)) l
                        | None => true end)
    vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

(* the lid's loop exits past word 4 (END_LOOP's BREAK, to word 8) *)
Lemma ext_lid : forall st', BhvStep.ext st' -> v_s st' = OW.LIDS -> (4 < v_i st')%nat.
Proof.
  intros st' (sp & w & l & Hsp & Hw & Hb & Hl & Hin) El. pose proof ext_lid_chk as A.
  rewrite forallb_forall in A. specialize (A sp Hsp). cbv beta in A. rewrite Hw, Hl in A.
  assert (E : existsb (Z.eqb (Z.shiftr w 24)) BhvStep.brk_ops = true)
    by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact Hb | apply Z.eqb_refl ]).
  rewrite E in A. cbn [negb orb] in A. rewrite forallb_forall in A.
  pose proof (A st' Hin) as B. rewrite El, Pos.eqb_refl in B. cbn [negb orb] in B. apply Nat.ltb_lt. exact B.
Qed.

Lemma lid_sp : existsb (Pos.eqb OW.LIDS) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lid_cans : OW.LIDS <> OW.CANS.
Proof. vm_compute. discriminate. Qed.

Definition HLk (st0 : vst) (pool : block) (oc : Z) (s : vst) (m : mem) : Prop :=
  v_s st0 = OW.LIDS -> ((v_i s <= 4)%nat -> (v_i st0 <= 4)%nat)
                     /\ ((v_i st0 <= 4)%nat -> (4 < v_i s)%nat -> OW.lid_home m pool oc).

Lemma hl_vac : forall st0 pool oc s m, v_s st0 <> OW.LIDS -> HLk st0 pool oc s m.
Proof. intros st0 pool oc s m N E. exfalso. exact (N E). Qed.

Lemma hl_can : forall st0 pool oc s m, v_s st0 = OW.CANS -> HLk st0 pool oc s m.
Proof. intros st0 pool oc s m Ec. apply hl_vac. rewrite Ec. intros E. exact (lid_cans (eq_sym E)). Qed.

Lemma hl_lid : forall st0 st, ObjFamily.Qfam (v_s st0) st -> v_s st0 = OW.LIDS -> v_s st = OW.LIDS.
Proof.
  intros st0 st HQ E.
  exact (proj2 (ObjFamily.Qfam_id (v_s st0) st OW.LIDS ltac:(right; left; reflexivity) HQ) E).
Qed.

Lemma hl_entry : forall st0 pool oc m, HLk st0 pool oc st0 m.
Proof. intros st0 pool oc m _. split; [ exact (fun H => H) | intros A B; exfalso; lia ]. Qed.

Lemma hl_mem : forall st0 pool oc s m m', (OW.lid_home m pool oc -> OW.lid_home m' pool oc) ->
  HLk st0 pool oc s m -> HLk st0 pool oc s m'.
Proof.
  intros st0 pool oc s m m' K H E. destruct (H E) as (H1 & H2).
  split; [ exact H1 | intros A B; exact (K (H2 A B)) ].
Qed.

(* a command other than CALL_NATIVE / BEGIN_LOOP / END_LOOP keeps the
   clause at its own state (past word 4 none runs) *)
Lemma hl_same : forall st0 pool oc st w m m', In st vm_tab -> ObjFamily.Qfam (v_s st0) st ->
  word_at (v_s st) (v_i st) = Some w -> existsb (Z.eqb (Z.shiftr w 24)) [8; 9; 12] = false ->
  HLk st0 pool oc st m -> HLk st0 pool oc st m'.
Proof.
  intros st0 pool oc st w m m' Hst HQ Hw Ho H E. destruct (H E) as (H1 & _). split; [ exact H1 | ].
  intros _ H4. exfalso. pose proof (hl_lid st0 st HQ E) as El.
  destruct (lid_facts st Hst El) as (_ & (w' & Hw' & F1 & _) & _).
  rewrite Hw in Hw'. injection Hw' as <-. rewrite (F1 H4) in Ho. discriminate Ho.
Qed.

(* a command the lid script does not hold: the clause is vacuous *)
Lemma hl_nop : forall st0 pool oc st w s m, In st vm_tab -> ObjFamily.Qfam (v_s st0) st ->
  word_at (v_s st) (v_i st) = Some w -> existsb (Z.eqb (Z.shiftr w 24)) [0; 17; 42; 45; 12; 8; 9] = false ->
  HLk st0 pool oc s m.
Proof.
  intros st0 pool oc st w s m Hst HQ Hw Ho E. exfalso. pose proof (hl_lid st0 st HQ E) as El.
  destruct (lid_facts st Hst El) as (_ & (w' & Hw' & _ & _ & _ & F4) & _).
  rewrite Hw in Hw'. injection Hw' as <-. rewrite F4 in Ho. discriminate Ho.
Qed.

(* the lid is a special script: a generic state is not the lid's *)
Lemma hl_sp : forall st0 pool oc st s m, ObjFamily.Qfam (v_s st0) st ->
  existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false -> HLk st0 pool oc s m.
Proof.
  intros st0 pool oc st s m HQ Hg E. exfalso. rewrite (hl_lid st0 st HQ E), lid_sp in Hg. discriminate Hg.
Qed.

Lemma ncn0_45 : forall st w, BhvStep.ncn0 st -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 <> 45.
Proof. intros st w [H | (_ & H)] Hw; [ exact (proj2 (proj2 (H w Hw))) | exact (proj2 (H w Hw)) ]. Qed.

(* along a VM edge whose command is not SET_HOME *)
Lemma hl_succ : forall st0 pool oc st l st' m, In st vm_tab -> ObjFamily.Qfam (v_s st0) st ->
  succs st = Some l -> In st' l ->
  (forall w, word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 <> 45) ->
  HLk st0 pool oc st m -> HLk st0 pool oc st' m.
Proof.
  intros st0 pool oc st l st' m Hst HQ Hl Hin N45 H E. destruct (H E) as (H1 & H2).
  pose proof (hl_lid st0 st HQ E) as El.
  destruct (lid_facts st Hst El) as (_ & (w & Hw & _ & _ & F3 & _) & S).
  destruct (S l st' Hl Hin) as (_ & S1 & S2).
  split; [ intros A; exact (H1 (S1 A)) | intros A B ].
  pose proof (S2 B) as C. destruct (Nat.eq_dec (v_i st) 4) as [E4 | N4].
  - exfalso. exact (N45 w Hw (F3 E4)).
  - apply (H2 A). lia.
Qed.

(* the home cells unchanged *)
Lemma lid_home_unch : forall (P : block -> Z -> Prop) m m' pool oc, Mem.unchanged_on P m m' ->
  (forall i, oc + OW.O_HOMEX <= i < oc + OW.O_HOMEZ + 4 -> P pool i) ->
  OW.lid_home m pool oc -> OW.lid_home m' pool oc.
Proof.
  intros P m m' pool oc U HP (x & y & z & Hin & L1 & L2 & L3). exists x, y, z. split; [ exact Hin | ].
  split; [ | split ]; (eapply Mem.load_unchanged_on; [ exact U | | eassumption ]);
    intros i Hi; apply HP; cbn [size_chunk] in Hi; unfold OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ in *; lia.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. INV_k.                                                               *)
(* ---------------------------------------------------------------------- *)
(* the handlers' own frame is within the native calls' *)
Lemma pfk_r : forall lp pool oc bcc m m', BhvStep.PfkN lp pool oc bcc m m' -> BhvStep.PfrN lp pool oc bcc m m'.
Proof.
  intros lp pool oc bcc m m' (U & N). split; [ | exact N ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (H1 & H2) _. split; [ exact H1 | ]. intros (E & H). apply H2. split; [ exact E | ].
  unfold OW.O_CMD, OW.O_SIDX, OW.O_STK in *. lia.
Qed.

Section Inv.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation MWF := (MWF_real lp bm bc0 oc0 SafeB).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).

  (* the running slot (gCurrentObject = &pool[oc]) and the VM cursor *)
  Variables (go pool : block) (oc : Z) (bcc : block).
  Hypothesis Hgo : Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbg : bcc <> go.
  Hypothesis Hps : forall st b, In st vm_tab -> Genv.find_symbol G (v_s st) = Some b -> b <> pool.

  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Notation PfrN := (BhvStep.PfrN lp pool oc bcc).
  Notation scr := (BhvStep.scr_b lp).
  Notation cur := (BhvStep.cur go pool oc).
  Notation Vo := (BhvStep.Vo lp pool oc).

  (* the update's start state and the entry's nextblock *)
  Variable st0 : vst.
  Variable nb0 : block.
  (* a fact of the ghost the step must keep (the wiring: the running object
     stays in its ring, ObjStep) -- any X; the keeps keep it *)
  Variable X : mem -> Prop.

  (* the window's relaxed cells: slot k's oInteractType and hitbox radius /
     height *)
  Definition Rc (b : block) (o : Z) : Prop :=
    b = pool /\ (oc + 304 <= o < oc + 308 \/ oc + 504 <= o < oc + 512).

  Definition GPo (g : mem) : Prop := Pobjl g /\ Vo g st0 /\ X g.

  Definition PPk (g : mem) : Prop :=
    exists g0, GPo g0 /\ Mem.unchanged_on (fun b o => ~ Rc b o) g0 g /\ Mem.nextblock g = Mem.nextblock g0
      /\ (Mem.load Mint32 g pool (oc + 304) = Mem.load Mint32 g0 pool (oc + 304)
          \/ Mem.load Mint32 g pool (oc + 304) = Some (Vint (Int.repr WMotRWorld.INTERACT_POLE)))
      /\ BhvStep.nvB (fun _ => False) g0 g.

  (* THE CANNON'S KINDS (2026-11-09; the trajectory, ObjWorld.can_traj).
     - okA: the start-state ghost GPo is a cannon's only in its start
       state's region, never at word 14 (a ghost at word 0 -- the spawned
       base at its lid, oHome unset -- under the native would be a phantom:
       act_0 moves it to its zero home);
     - GPL: past ADD_FLOAT, at word 7 only, slot k at sL DROPPED to its
       lid - 340 (can7; ObjAnchor);
     - GP8: past SET_HOME, at words 8.. but 14, slot k at s8 (ObjHome);
     - GPN: at word 14, after the native, before cur_obj_update's tail: a
       ghost g whose (oAction, oPrevAction, oTimer) the tail's timer step
       and action reset (post_apt) take to a frame-boundary ghost g1's
       (GPR8), equal to g1 off those cells, which hold no pointer g1 lacks
       (FOUND 2026-12-25: without it g's oSubAction could be a pointer to a
       non-SafeB block; the tail keeps it, no GPR8 ghost allows it, and
       post_keep was false there).  The native's residual
       (BhvStep.native_res at word 12) lands here, the exit invariant
       (INVxk) is it, and the tail (post_keep) takes it to INVok *)
  Definition okA (s : vst) : Prop := v_s st0 = OW.CANS -> creg s = creg st0 /\ v_i s <> 14%nat.
  Definition GPL (g : mem) : Prop := Pobjl g /\ Vo g sL /\ X g.
  Definition GP8 (g : mem) : Prop := Pobjl g /\ Vo g s8 /\ X g.
  Definition GPR8 (g : mem) : Prop := (R8n st0 /\ GPo g) \/ GP8 g.
  Definition Rt (b : block) (o : Z) : Prop :=
    b = pool /\ (oc + OW.O_TIMER - 4 <= o < oc + OW.O_TIMER + 4 \/ oc + OW.O_PREVACT <= o < oc + OW.O_PREVACT + 4).
  Definition post_apt (a p t : int) : int * int :=
    let t1 := if Int.lt t (Int.repr OW.TCAP) then Int.add t Int.one else t in
    if Int.eq a p then (p, t1) else (a, Int.zero).
  Definition GPN (g : mem) : Prop :=
    exists g1 a p t, GPR8 g1 /\ Mem.unchanged_on (fun b o => ~ Rt b o) g1 g /\ Mem.nextblock g = Mem.nextblock g1
      /\ OW.can_apt g pool oc a p t /\ OW.can_apt g1 pool oc a (fst (post_apt a p t)) (snd (post_apt a p t))
      /\ BhvStep.nvB (fun _ => False) g1 g.

  Definition GPs (s : vst) (g : mem) : Prop :=
    (okA s /\ GPo g) \/ (Wp s /\ PPk g) \/ (v_s st0 = OW.CANS /\ s = sL /\ GPL g)
    \/ (v_s st0 = OW.CANS /\ R8n s /\ GP8 g)
    \/ (v_s st0 = OW.CANS /\ v_s s = OW.CANS /\ v_i s = 14%nat /\ GPN g).

  (* ghost and real memory *)
  Definition GR (g m : mem) : Prop :=
    Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.

  (* the prologue clause: inside the cannon prologue, the update started in
     it (P_back; at the entry trivially); the lid clause (2026-11-25, HLk:
     a lid update started at or before SET_HOME has its home pinned once
     past it, in the REAL memory: the ghost is the frame-start memory) *)
  Definition INVk (s : vst) (m : mem) : Prop :=
    Ple nb0 (Mem.nextblock m) /\ cur m /\ (inP s -> inP st0) /\ HLk st0 pool oc s m
    /\ exists g, GPs s g /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.

  Definition Qk : vst -> Prop := ObjFamily.Qfam (v_s st0).

  Lemma Qk_closed : forall st l st', In st vm_tab -> Qk st -> succs st = Some l -> In st' l -> Qk st'.
  Proof. exact (ObjFamily.Qfam_closed (v_s st0)). Qed.

  Lemma Qk_can : forall st, Qk st -> v_s st0 = OW.CANS -> v_s st = OW.CANS.
  Proof. intros st HQ E. exact (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E). Qed.

  (* a symbol's block is valid in a Pobjl memory (MWF's nextblock bound) *)
  Lemma sym_valid : forall g id b, Pobjl g -> Genv.find_symbol G id = Some b -> Mem.valid_block g b.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros g id b (Hok & _) Hs. pose proof Hok as (_ & _ & HM).
    pose proof HM as ((_ & _ & _ & _ & _ & _ & _ & Hgn) & _).
    pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Mem.valid_block, Plt, Ple in *. lia.
  Qed.

  Lemma gpr8_P : forall g, GPR8 g -> Pobjl g.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps. intros g [(_ & Hp & _) | (Hp & _)]; exact Hp. Qed.

  (* the ghost's Pobjl witness: g itself, the window's g0, the post-native's g1 *)
  Lemma gps_g0 : forall s g, GPs s g ->
    exists g0, Pobjl g0 /\ Mem.unchanged_on (fun b _ => b <> pool) g0 g /\ Mem.nextblock g = Mem.nextblock g0.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros s g [(_ & Hp & _) | [(_ & g0 & (Hp & _) & U & N & _) | [(_ & _ & Hp & _) | [(_ & _ & Hp & _)
                | (_ & _ & _ & g1 & a & p & t & H1 & U & N & _)]]]].
    - exists g. split; [ exact Hp | split; [ apply Mem.unchanged_on_refl | reflexivity ] ].
    - exists g0. split; [ exact Hp | split; [ | exact N ] ].
      apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o Hb _ (E & _). exact (Hb E).
    - exists g. split; [ exact Hp | split; [ apply Mem.unchanged_on_refl | reflexivity ] ].
    - exists g. split; [ exact Hp | split; [ apply Mem.unchanged_on_refl | reflexivity ] ].
    - exists g1. split; [ exact (gpr8_P g1 H1) | split; [ | exact N ] ].
      apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o Hb _ (E & _). exact (Hb E).
  Qed.

  Lemma gps_valid : forall s g id b, GPs s g -> Genv.find_symbol G id = Some b -> Mem.valid_block g b.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros s g id b H Hs. destruct (gps_g0 s g H) as (g0 & Hp & _ & N).
    pose proof (sym_valid g0 id b Hp Hs) as V. unfold Mem.valid_block in *. rewrite N. exact V.
  Qed.

  (* cur reads gCurrentObject's cell, a Pfr cell *)
  Lemma cur_unch : forall m m', Mem.unchanged_on Pfr m m' -> Mem.valid_block m go -> cur m -> cur m'.
  Proof.
    intros m m' U Hv Hc. unfold BhvStep.cur in *.
    rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Hv); [ exact Hc | ].
    intros i _. split; [ exact (fun E => Hbg (eq_sym E)) | intros (E & _); exact (Hpg (eq_sym E)) ].
  Qed.

  Lemma cur_valid : forall m, cur m -> Mem.valid_block m go.
  Proof.
    intros m Hc. unfold BhvStep.cur in Hc. apply (Mem.valid_access_valid_block m Mint32 go 0).
    apply (Mem.valid_access_implies _ _ _ _ Readable); [ exact (Mem.load_valid_access _ _ _ _ _ Hc) | constructor ].
  Qed.

  (* a ghost-shaped invariant (Ple, cur, a ghost of kind P) is kept by PfrN *)
  Lemma ex_frame : forall (P : mem -> Prop) m m',
    (Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, P g /\ GR g m) -> PfrN m m' ->
    Ple nb0 (Mem.nextblock m') /\ cur m' /\ exists g, P g /\ GR g m'.
  Proof.
    intros P m m' (Hn & Hc & g & Hg & Hgn & U & NV) (U' & NV').
    pose proof (Mem.unchanged_on_nextblock _ _ _ U') as N.
    split; [ exact (Ple_trans _ _ _ Hn N) | split; [ exact (cur_unch m m' U' (cur_valid m Hc) Hc) | ] ].
    exists g. split; [ exact Hg | split; [ exact Hgn | split ] ].
    - exact (Mem.unchanged_on_trans _ _ _ _ U U').
    - exact (BhvStep.nvB_trans _ _ _ _ NV NV' (Mem.unchanged_on_nextblock _ _ _ U)).
  Qed.

  (* the lid's home cells are frame cells *)
  Lemma pool_bcc : pool <> bcc.
  Proof.
    intros E. subst bcc.
    assert (Ei : ObjSelf.POOL = BhvStep.BS._gCurBhvCommand) by (eapply Genv.genv_vars_inj; [ exact Hpool | exact Hbcc ]).
    vm_compute in Ei. discriminate Ei.
  Qed.

  Lemma hl_frame : forall s m m', HLk st0 pool oc s m -> Mem.unchanged_on Pfr m m' -> HLk st0 pool oc s m'.
  Proof.
    intros s m m' H U. apply (hl_mem st0 pool oc s m m'); [ | exact H ].
    apply (lid_home_unch Pfr m m' pool oc U). intros i Hi. split; [ exact pool_bcc | ].
    intros (_ & Hi'). unfold OW.O_HOMEX, OW.O_HOMEZ, OW.O_CMD, OW.O_STK, WMotRWorld.RAW_OFF in *. lia.
  Qed.

  (* ---- Hinv_frame ---- *)
  Theorem inv_frame_r : forall s m m', INVk s m -> PfrN m m' -> INVk s m'.
  Proof.
    intros s m m' (Hn & Hc & Hcp & Hh & g & Hg & R) F.
    destruct (ex_frame (GPs s) m m' (conj Hn (conj Hc (ex_intro _ g (conj Hg R)))) F) as (Hn' & Hc' & g' & Hg' & R').
    exact (conj Hn' (conj Hc' (conj Hcp (conj (hl_frame s m m' Hh (proj1 F)) (ex_intro _ g' (conj Hg' R')))))).
  Qed.

  Theorem inv_frame : forall s m m', INVk s m -> BhvStep.PfkN lp pool oc bcc m m' -> INVk s m'.
  Proof. intros s m m' H F. exact (inv_frame_r s m m' H (pfk_r _ _ _ _ _ _ F)). Qed.

  (* ---- Hinv_cur ---- *)
  Theorem inv_cur : forall s m, INVk s m -> cur m.
  Proof. intros s m (_ & Hc & _). exact Hc. Qed.

  (* ---- Hinv_succ: along a VM edge, the window is left only by the pole's
     CALL_NATIVE (the residual moves the index there itself); the cannon
     prologue is entered only from itself (P_back); a cannon's region is
     kept and word 14 not entered (can_reg) ---- *)
  Theorem inv_succ0 : forall st l st' m, In st vm_tab -> Qk st -> succs st = Some l -> In st' l ->
    BhvStep.ncn0 st -> v_s st0 <> OW.CANS -> INVk st m -> INVk st' m.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros st l st' m Hst HQ Hl Hin Hn Nc (Hnb & Hc & Hcp & Hh & g & Hg & R).
    split; [ exact Hnb | split; [ exact Hc | split; [ intros Hp'; exact (Hcp (P_back st l st' Hst Hl Hin Hp')) | ] ] ].
    split; [ exact (hl_succ st0 pool oc st l st' m Hst HQ Hl Hin (fun w Hw => ncn0_45 st w Hn Hw) Hh) | ].
    exists g; split; [ | exact R ].
    destruct Hg as [(_ & Hg) | [(Hw & Hp) | [(E & _) | [(E & _) | (E & _)]]]];
      [ | | exfalso; exact (Nc E) .. ].
    - left. split; [ intros E; exfalso; exact (Nc E) | exact Hg ].
    - right; left. exact (conj (W_succ st l st' Hst Hl Hin Hn Hw) Hp).
  Qed.

  Theorem inv_succ : forall st l st' m, In st vm_tab -> Qk st -> succs st = Some l -> In st' l ->
    BhvStep.ncn st -> INVk st m -> INVk st' m.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros st l st' m Hst HQ Hl Hin Hn HI.
    destruct (Pos.eq_dec (v_s st0) OW.CANS) as [Ec | Nc];
      [ | exact (inv_succ0 st l st' m Hst HQ Hl Hin (proj1 Hn) Nc HI) ].
    pose proof (Qk_can st HQ Ec) as Es.
    destruct (can_reg st l st' Hst Es Hl Hin Hn) as (Es' & Er & N14).
    destruct HI as (Hnb & Hc & Hcp & _ & g & Hg & R).
    split; [ exact Hnb | split; [ exact Hc | split; [ intros Hp'; exact (Hcp (P_back st l st' Hst Hl Hin Hp')) | ] ] ].
    split; [ exact (hl_can st0 pool oc st' m Ec) | ].
    exists g; split; [ | exact R ].
    destruct Hg as [(Ho & Hg) | [(Hw & _) | [(_ & -> & _) | [(_ & (_ & H8 & _) & Hg) | (_ & _ & E14 & _)]]]].
    - left. split; [ | exact Hg ]. intros _. destruct (Ho Ec) as (Ho1 & _). rewrite Er. exact (conj Ho1 N14).
    - exfalso. destruct Hw as (Ew & _). rewrite Es in Ew. vm_compute in Ew. discriminate Ew.
    - exfalso. exact (sL_ncn0 (proj1 Hn)).
    - right; right; right; left. exact (conj Ec (conj (conj Es' (conj (creg2 st st' Er H8) N14)) Hg)).
    - exfalso. exact (c14_ncn st Es E14 Hn).
  Qed.

  (* ---- Hinv: the script blocks and BehaviorCmdTable are Pfr blocks off
     the window's cells ---- *)
  Lemma not_bcc : forall id b, Genv.find_symbol G id = Some b -> id <> BhvStep.BS._gCurBhvCommand -> b <> bcc.
  Proof. intros id b Hs Ne ->. apply Ne. eapply Genv.genv_vars_inj; [ exact Hs | exact Hbcc ]. Qed.

  Lemma scripts_not_bcc : forall s, In s (map v_s vm_tab) -> s <> BhvStep.BS._gCurBhvCommand.
  Proof.
    intros s Hin E. subst s.
    assert (A : existsb (Pos.eqb BhvStep.BS._gCurBhvCommand) (map v_s vm_tab) = false) by (vm_compute; reflexivity).
    assert (B : existsb (Pos.eqb BhvStep.BS._gCurBhvCommand) (map v_s vm_tab) = true)
      by (apply existsb_exists; exists BhvStep.BS._gCurBhvCommand; split; [ exact Hin | apply Pos.eqb_refl ]).
    rewrite B in A. discriminate A.
  Qed.

  Lemma scr_not_pool : forall s b, In s (map v_s vm_tab) -> Genv.find_symbol G s = Some b -> b <> pool.
  Proof.
    intros s b Hin Hs.
    destruct (proj1 (in_map_iff v_s vm_tab s) Hin) as [st [Es Hst]].
    rewrite <- Es in Hs. exact (Hps st b Hst Hs).
  Qed.

  (* a block off the pool and the cursor reads the same in m as in g0 *)
  Lemma ld_back : forall g0 g m b, Mem.unchanged_on (fun b _ => b <> pool) g0 g -> Mem.nextblock g = Mem.nextblock g0 ->
    Mem.unchanged_on Pfr g m -> b <> pool -> b <> bcc -> Mem.valid_block g0 b ->
    forall ch z, Mem.load ch m b z = Mem.load ch g0 b z.
  Proof.
    intros g0 g m b U0 N U Hbp Hbc V ch z.
    assert (Vg : Mem.valid_block g b) by (unfold Mem.valid_block in *; rewrite N; exact V).
    rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vg); [ | intros i _; split; [ exact Hbc | intros (E & _); exact (Hbp E) ] ].
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U0 V). intros i _. exact Hbp.
  Qed.

  Theorem inv_scr : forall s m, INVk s m -> OW.scr_ok G m /\ OW.cmdtab_ok G m.
  Proof.
    intros s m (_ & _ & _ & _ & g & Hg & _ & U & _).
    destruct (gps_g0 s g Hg) as (g0 & Hp & U0 & N).
    pose proof Hp as (_ & _ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    split.
    - apply (OW.scr_ok_ext G g0 m); [ | exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C) ].
      intros s' b Hin Hs ch z.
      exact (ld_back g0 g m b U0 N U (scr_not_pool s' b Hin Hs) (not_bcc s' b Hs (scripts_not_bcc s' Hin))
               (sym_valid g0 s' b Hp Hs) ch z).
    - destruct (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ C) as (b & Hs & L). exists b. split; [ exact Hs | ].
      intros j id Hj. destruct (L j id Hj) as (hb & Hhb & Lj). exists hb. split; [ exact Hhb | ].
      assert (Nbp : b <> pool).
      { intros ->.
        assert (Ep : behavior_script._BehaviorCmdTable = ObjSelf.POOL) by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hpool ]).
        vm_compute in Ep. discriminate Ep. }
      rewrite (ld_back g0 g m b U0 N U Nbp (not_bcc _ b Hs ltac:(vm_compute; discriminate)) (sym_valid g0 _ b Hp Hs)).
      exact Lj.
  Qed.

  (* ---- inv_free: a block born after the entry is no ghost's ---- *)
  Lemma unch_valid : forall (P : block -> Z -> Prop) g m,
    Mem.unchanged_on (fun b z => P b z /\ Mem.valid_block g b) g m -> Mem.unchanged_on P g m.
  Proof.
    intros P g m U. destruct U as [N Hp Hc]. constructor.
    - exact N.
    - intros b ofs k p HP Hv. exact (Hp b ofs k p (conj HP Hv) Hv).
    - intros b ofs HP Hr. exact (Hc b ofs (conj HP (Mem.perm_valid_block _ _ _ _ _ Hr)) Hr).
  Qed.

  (* ---- the loop's exit invariant (BhvStep.INVx): a cannon's post-native
     ghost (GPN), any other script's INV_k ---- *)
  Definition INVN (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GPN g /\ GR g m.
  Definition INVxk (s : vst) (m : mem) : Prop := (v_s st0 = OW.CANS -> INVN m) /\ (v_s st0 <> OW.CANS -> INVk s m).

  (* ---- past cur_obj_update's tail (BhvStep.INVo): a cannon's
     frame-boundary ghost (GPR8), any other script's INV_k ---- *)
  Definition INVO (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GPR8 g /\ GR g m.
  Definition INVok (s : vst) (m : mem) : Prop := (v_s st0 = OW.CANS -> INVO m) /\ (v_s st0 <> OW.CANS -> INVk s m).

  (* a BREAK edge: the cannon BREAKs at word 14 only, where INV_k's ghost is GPN *)
  Theorem invx_succ : forall st w l st' m, In st vm_tab -> Qk st ->
    word_at (v_s st) (v_i st) = Some w -> In (Z.shiftr w 24) BhvStep.brk_ops -> succs st = Some l -> In st' l ->
    BhvStep.ncn0 st -> INVk st m -> INVxk st' m.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros st w l st' m Hst HQ Hw Hb Hl Hin Hn HI. split.
    - intros Ec. pose proof (Qk_can st HQ Ec) as Es. pose proof (can_brk st w Hst Es Hw Hb) as E14.
      destruct HI as (Hnb & Hc & _ & _ & g & Hg & R).
      split; [ exact Hnb | split; [ exact Hc | exists g; split; [ | exact R ] ] ].
      destruct Hg as [(Ho & _) | [(Hwp & _) | [(_ & -> & _) | [(_ & (_ & _ & N14) & _) | (_ & _ & _ & HN)]]]].
      + exfalso. exact (proj2 (Ho Ec) E14).
      + exfalso. destruct Hwp as (Ew & _). rewrite Es in Ew. vm_compute in Ew. discriminate Ew.
      + exfalso. cbn in E14. discriminate E14.
      + exfalso. exact (N14 E14).
      + exact HN.
    - intros Nc. exact (inv_succ0 st l st' m Hst HQ Hl Hin Hn Nc HI).
  Qed.

  Theorem invx_cur : forall s m, INVxk s m -> cur m.
  Proof.
    intros s m (A & B). destruct (Pos.eq_dec (v_s st0) OW.CANS) as [E | N];
      [ exact (proj1 (proj2 (A E))) | exact (inv_cur s m (B N)) ].
  Qed.

  Theorem invx_frame : forall s m m', INVxk s m -> PfrN m m' -> INVxk s m'.
  Proof.
    intros s m m' (A & B) F.
    split; [ intros E; exact (ex_frame GPN m m' (A E) F) | intros N; exact (inv_frame_r s m m' (B N) F) ].
  Qed.

  (* freeing a block born after the entry *)
  Lemma ex_free : forall (P : mem -> Prop), (forall g, P g -> Mem.valid_block g go) ->
    forall m0 m b m', Ple nb0 (Mem.nextblock m0) -> ~ Mem.valid_block m0 b ->
    (Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, P g /\ GR g m) -> Mem.free m b 0 4 = Some m' ->
    Ple nb0 (Mem.nextblock m') /\ cur m' /\ exists g, P g /\ GR g m'.
  Proof.
    intros P HP m0 m b m' Hn0 Hnv (Hn & Hc & g & Hg & Hgn & U & NV) F.
    pose proof (Mem.nextblock_free _ _ _ _ _ F) as N.
    split; [ rewrite N; exact Hn | split ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_free _ _ _ _ _ F); [ exact Hc | ].
      left. intros E. subst b. apply Hnv.
      pose proof (HP g Hg) as Vg. unfold Mem.valid_block in *.
      exact (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ Vg Hgn) Hn0).
    - exists g. split; [ exact Hg | split; [ exact Hgn | split ] ].
      2: { refine (BhvStep.nvB_free_new _ _ _ _ _ _ _ NV _ (Mem.unchanged_on_nextblock _ _ _ U) F).
           intros Vb. apply Hnv. unfold Mem.valid_block in *.
           exact (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ Vb Hgn) Hn0). }
      apply unch_valid. apply (Mem.unchanged_on_trans _ _ m).
      + exact (Mem.unchanged_on_implies _ _ _ _ U (fun b0 z0 H _ => proj1 H)).
      + apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros i _ (_ & Vb). apply Hnv. unfold Mem.valid_block in *.
        exact (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ Vb Hgn) Hn0).
  Qed.

  Theorem inv_free : BhvStep.inv_free INVk INVok.
  Proof.
    intros s0 s m0 m b m' (Hn0 & _) Hnv (A & B) F. split.
    - intros E. exact (ex_free GPR8 (fun g Hg => sym_valid g _ _ (gpr8_P g Hg) Hgo) m0 m b m' Hn0 Hnv (A E) F).
    - intros Nc. destruct (B Nc) as (Hn & Hc & Hcp & Hh & g & Hg & R).
      assert (Nbp : b <> pool).
      { intros ->. apply Hnv. pose proof (gps_valid s g _ _ Hg Hpool) as Vg. destruct R as (Hgn & _).
        unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ Vg Hgn) Hn0). }
      assert (Hh' : HLk st0 pool oc s m').
      { apply (hl_mem st0 pool oc s m m'); [ | exact Hh ].
        intros (x & y & z & Hin & L1 & L2 & L3). exists x, y, z. split; [ exact Hin | ].
        unfold OW.can_home. rewrite !(Mem.load_free _ _ _ _ _ F) by (left; exact (fun E => Nbp (eq_sym E))).
        exact (conj L1 (conj L2 L3)). }
      destruct (ex_free (GPs s) (fun g Hg => gps_valid s g _ _ Hg Hgo) m0 m b m' Hn0 Hnv
                  (conj Hn (conj Hc (ex_intro _ g (conj Hg R)))) F) as (Hn' & Hc' & g' & Hg' & R').
      exact (conj Hn' (conj Hc' (conj Hcp (conj Hh' (ex_intro _ g' (conj Hg' R')))))).
  Qed.

  (* ---- the entry (a cannon's start state is never word 14: obj_w's
     trajectory clause has no class for it, ObjStep) ---- *)
  Theorem inv_entry : forall m, Mem.nextblock m = nb0 -> Pobjl m -> Vo m st0 -> cur m -> X m ->
    (v_s st0 = OW.CANS -> v_i st0 <> 14%nat) -> INVk st0 m.
  Proof.
    intros m En Hp HV Hc HX H14. split; [ rewrite En; apply Ple_refl | split; [ exact Hc | split; [ exact (fun H => H) | ] ] ].
    split; [ exact (hl_entry st0 pool oc m) | ].
    exists m. split; [ left; split; [ intros E; exact (conj eq_refl (H14 E)) | exact (conj Hp (conj HV HX)) ] | ].
    split; [ rewrite En; apply Ple_refl | split; [ apply Mem.unchanged_on_refl | apply BhvStep.nvB_refl ] ].
  Qed.

  (* ---- the update's ENTRY states (BhvStep.pre_keep, 2026-12-25): the
     cursor is the start state st0, the ghost a frame-boundary one (GPo) and
     a cannon's start state is never word 14 ---- *)
  Definition INVe (s : vst) (m : mem) : Prop :=
    s = st0 /\ (v_s st0 = OW.CANS -> v_i st0 <> 14%nat)
    /\ Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GPo g /\ GR g m.

  Theorem inve_frame : forall s m m', INVe s m -> PfrN m m' -> INVe s m'.
  Proof. intros s m m' (E & H14 & H) F. exact (conj E (conj H14 (ex_frame GPo m m' H F))). Qed.

  Theorem inve_inv : forall s m, INVe s m -> INVk s m.
  Proof.
    intros s m (-> & H14 & Hn & Hc & g & Hg & R).
    split; [ exact Hn | split; [ exact Hc | split; [ exact (fun H => H) | split; [ exact (hl_entry st0 pool oc m) | ] ] ] ].
    exists g. split; [ left; split; [ intros E; exact (conj eq_refl (H14 E)) | exact Hg ] | exact R ].
  Qed.

  Theorem inve_entry : forall m, Mem.nextblock m = nb0 -> Pobjl m -> Vo m st0 -> cur m -> X m ->
    (v_s st0 = OW.CANS -> v_i st0 <> 14%nat) -> INVe st0 m.
  Proof.
    intros m En Hp HV Hc HX H14. split; [ reflexivity | split; [ exact H14 | split; [ rewrite En; apply Ple_refl | split; [ exact Hc | ] ] ] ].
    exists m. split; [ exact (conj Hp (conj HV HX)) | ].
    split; [ rewrite En; apply Ple_refl | split; [ apply Mem.unchanged_on_refl | apply BhvStep.nvB_refl ] ].
  Qed.

  (* ---- the window's own stores (PROVED, ObjRows.t_set / t_hb): a change
     of the ghost at the relaxed cells only, that leaves slot k's interact
     type or sets it to INTERACT_POLE, keeps it a window ghost ---- *)
  Theorem win_keep : forall s g g1, Wp s -> GPs s g ->
    Mem.unchanged_on (fun b o => ~ Rc b o) g g1 -> Mem.nextblock g1 = Mem.nextblock g ->
    (Mem.load Mint32 g1 pool (oc + 304) = Mem.load Mint32 g pool (oc + 304)
     \/ Mem.load Mint32 g1 pool (oc + 304) = Some (Vint (Int.repr WMotRWorld.INTERACT_POLE))) ->
    BhvStep.nvB (fun _ => False) g g1 -> PPk g1.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros s g g1 Hw Hg U1 N1 D1 V1.
    assert (Nc : v_s s <> OW.CANS) by (destruct Hw as (Ew & _); rewrite Ew; vm_compute; discriminate).
    assert (B : exists g0, GPo g0 /\ Mem.unchanged_on (fun b o => ~ Rc b o) g0 g /\ Mem.nextblock g = Mem.nextblock g0
                /\ (Mem.load Mint32 g pool (oc + 304) = Mem.load Mint32 g0 pool (oc + 304)
                    \/ Mem.load Mint32 g pool (oc + 304) = Some (Vint (Int.repr WMotRWorld.INTERACT_POLE)))
                /\ BhvStep.nvB (fun _ => False) g0 g).
    { destruct Hg as [(_ & HG) | [(_ & Hp) | [(_ & Es & _) | [(_ & (Es & _) & _) | (_ & Es & _)]]]];
        [ | exact Hp | exfalso; subst s; exact (Nc eq_refl) | exfalso; exact (Nc Es) .. ].
      exists g. split; [ exact HG | split; [ apply Mem.unchanged_on_refl | split; [ reflexivity | split; [ left; reflexivity | apply BhvStep.nvB_refl ] ] ] ]. }
    destruct B as (g0 & Hg0 & U0 & N0 & D0 & V0).
    exists g0. split; [ exact Hg0 | split; [ exact (Mem.unchanged_on_trans _ _ _ _ U0 U1) | split; [ | split ] ] ].
    - rewrite N1. exact N0.
    - destruct D1 as [D1 | D1]; [ rewrite D1; exact D0 | right; exact D1 ].
    - apply (BhvStep.nvB_trans _ _ _ _ V0 V1). rewrite N0. apply Ple_refl.
  Qed.

  (* a store inside the relaxed cells *)
  Lemma rc_store : forall g ch z v g1, Mem.store ch g pool z v = Some g1 ->
    (oc + 304 <= z /\ z + size_chunk ch <= oc + 308) \/ (oc + 504 <= z /\ z + size_chunk ch <= oc + 512) ->
    Mem.unchanged_on (fun b o => ~ Rc b o) g g1 /\ Mem.nextblock g1 = Mem.nextblock g.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros g ch z v g1 S Hz. split; [ | exact (Mem.nextblock_store _ _ _ _ _ _ S) ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. apply Hn. split; [ reflexivity | lia ].
  Qed.

  (* ---- the exit: past the tail, the ghost is GPo (any script; for a
     cannon, a start state past SET_HOME) or the cannon's s8 ghost ---- *)
  Lemma inv_out : forall s m, ~ Wp s -> INVok s m ->
    (v_s st0 <> OW.CANS -> HLk st0 pool oc s m)
    /\ exists g sg, Pobjl g /\ Vo g sg /\ X g /\ (sg = st0 \/ (v_s st0 = OW.CANS /\ sg = s8))
      /\ (v_s st0 = OW.CANS -> R8n sg)
      /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.
  Proof using Type. clear Hgo Hbcc Hpool Hpg Hbg Hps.
    intros s m Hn (A & B). split; [ intros N; exact (proj1 (proj2 (proj2 (proj2 (B N))))) | ].
    destruct (Pos.eq_dec (v_s st0) OW.CANS) as [E | N].
    - destruct (A E) as (_ & _ & g & [(H8 & Hp & HV & HX) | (Hp & HV & HX)] & R).
      + exists g, st0. exact (conj Hp (conj HV (conj HX (conj (or_introl eq_refl) (conj (fun _ => H8) R))))).
      + exists g, s8. exact (conj Hp (conj HV (conj HX (conj (or_intror (conj E eq_refl)) (conj (fun _ => s8_R8n) R))))).
    - destruct (B N) as (_ & _ & _ & _ & g & Hg & R).
      destruct Hg as [(_ & Hp & HV & HX) | [(Hw & _) | [(E & _) | [(E & _) | (E & _)]]]];
        [ | contradiction | exfalso; exact (N E) .. ].
      exists g, st0. exact (conj Hp (conj HV (conj HX (conj (or_introl eq_refl) (conj (fun E => False_ind _ (N E)) R))))).
  Qed.
End Inv.
