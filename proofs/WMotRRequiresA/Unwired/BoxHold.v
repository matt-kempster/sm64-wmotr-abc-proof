(* ======================================================================= *)
(* BoxHold.v -- the exclamation box's script, for SlotUpd.slot_upd.          *)
(*   box_word    the box's script, word by word                              *)
(*   Cb          the clause box_at_home at (action, timer), beside the cells *)
(*               that hold them (Ac)                                         *)
(*   NP          what one run of the loop native must give (all six actions, *)
(*               one shape; 1 and 4 spawn: OtherKeep.Hk allows it)            *)
(*   box_step, box_nat, ist_cu, ist_bw   the premises Istep, Inat, Icu, Ibw  *)
(* OPEN: box_hold itself: the entry (IST 0 or 8 from box_at_home), slot_upd, *)
(* SlotUpd.tail_slot, then OtherKeep.hold_same.                               *)
(* STILL HYPOTHESES of the section, to be proved from BoxLoad.act2_run,      *)
(* BoxUpd.act3_run, BoxTab.box_keep and the spawns: Nat (the native: NP),   *)
(* and GLs / GLx (the loader's lists before / after an action, BLD and BLS of    *)
(* BoxLoad, with the mesh, the sine table and TABS) with their frame rules.  *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep FpuFloor TabDef.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd BoxUpd.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LU := LidUpd.
Module LP := LidPlace.
Module BA := behavior_actions.

(* ---- 1. the script ---- *)
Definition wt : list (nat * (Z * nat)) :=
  [(0, (0%Z, 1)); (1, (17%Z, 2)); (2, (42%Z, 4)); (4, (17%Z, 5)); (5, (14%Z, 6)); (6, (45%Z, 7)); (7, (8%Z, 8)); (8, (12%Z, 10)); (10, (9%Z, 8))]%nat.
Definition rb (st : BhvVM.vst) (r : nat * (Z * nat)) : bool :=
  Nat.eqb (v_i st) (fst r)
  && match word_at BOXS (v_i st) with
     | Some w => (Z.shiftr w 24 =? fst (snd r)) && (negb (Z.shiftr w 24 =? 17) || (byte2 w =? 1) && Int.eq (Int.and (BX.u16_of w) (Int.repr 2582)) Int.zero)
                 && (negb (Z.shiftr w 24 =? 14) || (byte2 w =? 67))
     | None => false end
  && match succs st with Some l => forallb (fun x => Nat.eqb (v_i x) (snd (snd r))) l | None => false end.
Lemma box_tab_ok : forallb (fun st => negb (Pos.eqb (v_s st) BOXS) || existsb (rb st) wt) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma box_ops : forallb (fun st => negb (Pos.eqb (v_s st) BOXS) || op_b BOXS st) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma box_word : forall st w l st', In st vm_tab -> v_s st = BOXS -> word_at BOXS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  In (v_i st, (Z.shiftr w 24, v_i st')) wt /\ (Z.shiftr w 24 = 17 -> byte2 w = 1 /\ Int.and (BX.u16_of w) (Int.repr 2582) = Int.zero) /\ (Z.shiftr w 24 = 14 -> byte2 w = 67).
Proof.
  intros st w l st' Hst El Hw Hs Hin. pose proof (proj1 (forallb_forall _ _) box_tab_ok st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as ((i & op & j) & I & R).
  unfold rb in R. cbn [fst snd] in R. rewrite Hw, Hs in R. rewrite !andb_true_iff in R. destruct R as ((R1 & (R2 & R4) & R5) & R3).
  apply Nat.eqb_eq in R1. apply Z.eqb_eq in R2. pose proof (proj1 (forallb_forall _ _) R3 st' Hin) as Q. apply Nat.eqb_eq in Q.
  split; [ rewrite R1, R2, Q; exact I | split ]; intros E; [ rewrite E in R4 | rewrite E in R5; apply Z.eqb_eq; exact R5 ].
  cbn [Z.eqb Pos.eqb negb orb] in R4. apply andb_prop in R4 as (Q1 & Q2). split; [ apply Z.eqb_eq; exact Q1 | exact (Int.same_if_eq _ _ Q2) ].
Qed.
Lemma box_12 : forallb (fun st => negb (Pos.eqb (v_s st) BOXS) || match word_at BOXS (v_i st) with Some w => negb (Z.shiftr w 24 =? 12) || Nat.eqb (v_i st) 8 | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition adb (i : nat) (f : ident) : bool := match nth_error (words BOXS) i with Some (Init_addrof g o) => Pos.eqb g f && Ptrofs.eq o Ptrofs.zero | _ => false end.
Lemma box_adr : adb 3 BOXM && adb 9 BA._bhv_exclamation_box_loop = true.
Proof. vm_compute. reflexivity. Qed.
Lemma adb_of : forall i f g o, adb i f = true -> nth_error (words BOXS) i = Some (Init_addrof g o) -> g = f /\ o = Ptrofs.zero.
Proof.
  intros i f g o A E. unfold adb in A. rewrite E in A. apply andb_prop in A as (A & B). apply Pos.eqb_eq in A.
  pose proof (Ptrofs.eq_spec o Ptrofs.zero) as Q. rewrite B in Q. auto.
Qed.

Section BOX.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la gmo bco bcc PB BB : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis SBB : Genv.find_symbol G BOXM = Some BB.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (k0 : Z) (rs : list (list Z)).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Notation HK := (Hk lp pool la PB rs k0).
Notation SD := (SDk lp pool k0).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation VM := (BX.vmc G bcc pool oo).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.

(* ---- 2. the clause at (a, t) ---- *)
Variables x y z : Z.
Record Ac (a p t : Z) (m : mem) : Prop := {
  ac_a : Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr a));
  ac_p : Mem.load Mint32 m pool (oo + 396) = Some (Vint (Int.repr p));
  ac_t : Mem.load Mint32 m pool (oo + 340) = Some (Vint (Int.repr t));
  ac_g : exists g, Mem.load Mint16signed m pool (oo + 116) = Some (Vint g) }.
Record Cb (H : Prop) (a t : Z) (m : mem) : Prop := {
  c_pl : LP.placed m pool oo (LP.boxW x z);
  c_sc : a = 2 -> t <> 0 -> scales pool oo m 2;
  c_fl : LP.bstill m pool oo;
  c_fv : LP.cl m pool (oo + 184) 0 0;
  c_y : LP.cl m pool (oo + 164) (y - 8 * LP.by_n a t) (y + 30 * LP.by_n a t);
  c_h : H -> LP.cl m pool (oo + 360) y y;
  c_3 : a = 3 -> t <= 7 /\ LP.cl m pool (oo + 176) 0 30 /\ LP.cl m pool (oo + 228) (-8) 0 }.
Definition Dn (d : Z) : Prop := 44 <= d < 56 \/ 80 <= d < 84 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 228 <= d < 232 \/ 540 <= d < 604.
Lemma cb_kd : forall (H H' : Prop) a t m m', KD Dn m m' -> LP.bstill m' pool oo -> (H' -> LP.cl m' pool (oo + 360) y y) -> Cb H a t m -> Cb H' a t m'.
Proof.
  intros H H' a t m m' K B HY [[(c & Wc & PO & _) TH] C2 _ C4 C5 _ C7].
  assert (Kc : forall d lo hi, d = 164 \/ d = 176 \/ d = 184 \/ d = 228 -> LP.cl m pool (oo + d) lo hi -> LP.cl m' pool (oo + d) lo hi)
    by (intros d lo hi Hd; apply (LU.cl_kd Dn m m' _ _ _ K); unfold Dn; intros; lia).
  constructor; [ constructor | | exact B | apply Kc; auto | apply Kc; auto | exact HY | ].
  - exists c. split; [ exact Wc | split; [ | left; exact (proj2 (proj2 (proj2 Wc))) ] ].
    intros j Hj. exact (LU.psf_kd Dn m m' j _ _ K ltac:(unfold Dn; intros; lia) (PO j Hj)).
  - apply (LU.thr_kd Dn m m' _ K); [ unfold Dn; intros; lia | exact TH ].
  - intros A T. exact (LU.scl_kd Dn m m' _ K ltac:(unfold Dn; intros; lia) (C2 A T)).
  - intros A. destruct (C7 A) as (T & V & Gv). split; [ exact T | split; apply Kc; auto ].
Qed.
Lemma cb_all : forall H a t (D : Z -> Prop) m m', KD D m m' -> (forall d, Dn d \/ 140 <= d < 144 \/ 360 <= d < 364 -> D d) -> Cb H a t m -> Cb H a t m'.
Proof.
  intros H a t D m m' K I C. apply (cb_kd H H a t m m'); [ | | | exact C ].
  - intros ch d v W L. apply (K ch d v); [ intros i Hi; apply I; left; exact (W i Hi) | exact L ].
  - exact (LU.bst_kd D m m' K ltac:(intros; apply I; auto) (c_fl _ _ _ _ C)).
  - intros h. apply (LU.cl_kd D m m' _ _ _ K); [ intros; apply I; right; right; lia | exact (c_h _ _ _ _ C h) ].
Qed.
Lemma ac_kd : forall a p t (D : Z -> Prop) m m', KD D m m' -> (forall d, 116 <= d < 118 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 396 <= d < 400 -> D d) -> Ac a p t m -> Ac a p t m'.
Proof.
  intros a p t D m m' K I [A1 A2 A3 (g & A4)]. constructor; [ | | | exists g ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; intros; apply I; lia | eassumption ]).
Qed.

(* ---- 3. the entry, the loader's side, one action ---- *)
Variable m0 : mem.
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis Ir : In k0 (nth 9 rs []).
Hypothesis gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Hypothesis PBv : Mem.valid_block m0 PB.
Definition rooms1 : list ident := OLP._gObjectPool :: BS._gCurBhvCommand :: rooms.
Definition quiet (F : reg) : Prop := forall b z, F b z -> b <> PB /\ forall id, Genv.find_symbol G id = Some b -> In id rooms1.
Variables GLs GLx : mem -> Prop.
Hypothesis Gss : forall F m m', quiet F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> GLs m -> GLs m' /\ SD m m'.
Hypothesis Gxx : forall F m m', quiet F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> GLx m -> GLx m' /\ SD m m'.
Definition MS (m : mem) : Prop := Mem.load Mint32 m pool (oo + 536) = Some (Vptr BB Ptrofs.zero).
(* what one run of the loop native from action a at timer t gives *)
Definition NP (a t : Z) (m m' : mem) : Prop :=
  Ple (Mem.nextblock m) (Mem.nextblock m') /\ HK m m' /\ SD m m' /\ GLx m' /\ cur m' /\ (forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v)
  /\ KD (fun d => 460 <= d < 500 \/ 524 <= d < 528) m m'
  /\ exists a', 0 <= a' <= 5 /\ Ac a' a t m' /\ let '(a2, _, t2) := tailc a' a t in Cb True a2 t2 m'.
(* the facts at the native's entry *)
Record PRE (H : Prop) (a t : Z) (m : mem) : Prop := {
  p_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
  p_hk : HK m0 m; p_sd : SD m0 m; p_bw : BW lp pool bco k0 m; p_gl : GLs m;
  p_ac : Ac a a t m; p_cb : Cb H a t m }.
Hypothesis Nat : forall m t0 m' vr a t, 0 <= a <= 5 -> 0 <= t <= Int.max_signed -> PRE True a t m -> MS m ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_exclamation_box_loop) [] t0 m' vr -> NP a t m m'.

(* own-slot steps before the native *)
Definition Ow : reg := fun b q => b = bcc \/ Rgs pool k0 (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 524 <= d < 528) b q.
Lemma bcc_pool : bcc <> pool. Proof. ne Hcc Hp. Qed.
Lemma qu_ow : quiet Ow.
Proof.
  intros b q [-> | (-> & _)]; (split; [ first [ exact (Gl _ _ Hcc) | exact (Gl _ _ Hp) ] | intros id S ]).
  - rewrite (Genv.genv_vars_inj G _ _ S Hcc). right. left. reflexivity.
  - rewrite (Genv.genv_vars_inj G _ _ S Hp). left. reflexivity.
Qed.
Lemma ow_rings : forall m m', fr Ow m m' -> (exists rs', rings m pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs []) ->
  exists rs', rings m' pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [].
Proof.
  intros m m' R (rs' & R1 & R9 & R4). exists rs'. split; [ | auto ]. apply (rings_fr lp pool la Hp Hl Ow m m' rs' k0 ltac:(rewrite R9; exact Ir) R); [ | | exact R1 ].
  - intros j i Hj Hi [E | (_ & D)]; [ exact (bcc_pool (eq_sym E)) | unfold OSZ in *; lia ].
  - intros i [E | (E & _)]; revert E; [ ne Hl Hcc | ne Hl Hp ].
Qed.
Lemma ow_hk : forall m m', fr Ow m m' -> HK m0 m -> HK m m'.
Proof.
  intros m m' R K. apply (hk_fr lp pool la PB rs k0 m0 Vr Ow m m' R); [ | exact (ow_rings m m' R (hk_r _ _ _ _ _ _ _ _ K)) ].
  intros b q [-> | (-> & D)] [(E & j & d & Hj & Hd & Eq & _ & [N | []]) | (N & _)].
  - exact (bcc_pool E).
  - apply N. exists BS._gCurBhvCommand. split; [ | exact Hcc ]. unfold NBL. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
  - apply N. unfold OSZ in *. lia.
  - apply N. exists OLP._gObjectPool. split; [ left; reflexivity | exact Hp ].
Qed.
Lemma bw_ow : forall m m', HK m m' -> cur m' -> KD (fun d => 524 <= d < 528) m m' -> BW lp pool bco k0 m -> BW lp pool bco k0 m'.
Proof.
  intros m m' K C KB [B1 (bt & St & B2) _ (id & I & b & Sb & L) B5].
  assert (Kg : forall id b ch q v, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false -> Mem.load ch m b q = Some v -> Mem.load ch m' b q = Some v)
    by (intros id1 b1 ch q v S N L1; exact (hk_g _ _ _ _ _ _ _ _ K ch b1 q v (UnloadObj.gblk_not G NBL id1 b1 S N) (Gl id1 b1 S) L1)).
  constructor; [ | | exact C | | ].
  - intros s bs i d S Is N. destruct (B1 s bs i d S Is N) as (v & Lv & Q). exists v. split; [ | exact Q ].
    apply (Kg s bs _ _ _ S); [ | exact Lv ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) LU.scr_nbl s Is).
  - exists bt. split; [ exact St | ]. intros j id1 Hj. destruct (B2 j id1 Hj) as (hb & Sh & Lh). exists hb. split; [ exact Sh | ].
    exact (Kg _ _ _ _ _ St ltac:(vm_compute; reflexivity) Lh).
  - exists id. split; [ exact I | exists b ]. split; [ exact Sb | ]. apply (KB Mint32 524 _); [ cbn [size_chunk]; intros; lia | exact L ].
  - intros id3 I3. destruct (B5 id3 I3) as (b3 & v3 & S3 & L3). exists b3, v3. split; [ exact S3 | ].
    apply (Kg _ _ _ _ _ S3); [ | exact L3 ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) LU.bh3_nbl id3 I3).
Qed.
Lemma sd_tr : forall a b c, SD a b -> SD b c -> SD a c.
Proof. intros a b c (A1 & A2) (B1 & B2). split; [ auto | ]. intros k Hk N O. exact (B2 k Hk N (A2 k Hk N O)). Qed.
Lemma kd_ow : forall (F : reg) (D : Z -> Prop) m m', fr F m m' -> (forall b q, F b q -> b = pool -> ~ D (q - oo)) -> KD D m m'.
Proof. intros F D m m' R N. apply (LU.kd_fr D F m m' R). intros d Hd Q. apply (N _ _ Q eq_refl). replace (oo + d - oo) with d by lia. exact Hd. Qed.
(* one own step: F inside Ow; the caller redoes the two cell halves *)
Lemma pre_ow : forall (H H' : Prop) a t m m', fr Ow m m' -> PRE H a t m -> Ac a a t m' -> Cb H' a t m' -> PRE H' a t m'.
Proof.
  intros H H' a t m m' R [P1 P2 P3 P4 P5 _ _] A C. pose proof (ow_hk m m' R P2) as K. destruct (Gss Ow m m' qu_ow P1 R P5) as (G1 & S1).
  constructor; [ exact (Ple_trans _ _ _ P1 (proj1 R)) | exact (hk_t _ _ _ _ _ _ _ _ _ P2 K) | exact (sd_tr _ _ _ P3 S1) | | exact G1 | exact A | exact C ].
  apply (bw_ow m m' K); [ | | exact P4 ].
  - apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ P4)). intros i _ [E | (E & _)]; revert E; [ ne Hco Hcc | ne Hco Hp ].
  - apply (kd_ow Ow _ m m' R). intros b q [E | (_ & D)] E1 D1; [ exact (bcc_pool (eq_trans (eq_sym E) E1)) | lia ].
Qed.

(* ---- 4. the script's invariant ---- *)
Variables a0 t0 : Z.
Hypothesis Ha0 : 0 <= a0 <= 5.
Hypothesis Ht0 : 0 <= t0 <= Int.max_signed.
Definition POST (m : mem) : Prop :=
  Ple (Mem.nextblock m0) (Mem.nextblock m) /\ HK m0 m /\ SD m0 m /\ BW lp pool bco k0 m /\ GLx m
  /\ exists a', 0 <= a' <= 5 /\ Ac a' a0 t0 m /\ let '(a2, _, t2) := tailc a' a0 t0 in Cb True a2 t2 m.
Definition IST (i : nat) (m : mem) : Prop :=
  match i with
  | 0 | 1 | 2 => a0 = 0%Z /\ PRE False a0 t0 m
  | 4 | 5 | 6 => a0 = 0%Z /\ PRE False a0 t0 m /\ MS m
  | 7 | 8 => PRE True a0 t0 m /\ MS m
  | 10 => POST m
  | _ => False
  end%nat.
Definition ISTx (i : nat) (m : mem) : Prop := i = 8%nat /\ POST m.
Lemma cu_ow : forall b q, CU pool bcc k0 b q -> Ow b q.
Proof. intros b q [E | (E & D)]; [ left; exact E | right; split; [ exact E | lia ] ]. Qed.
Lemma ms_fr : forall F m m', fr F m m' -> (forall b q, F b q -> b = pool -> ~ 536 <= q - oo < 540) -> MS m -> MS m'.
Proof. intros F m m' R N L. exact (kd_ow F (fun d => 536 <= d < 540) m m' R N Mint32 536 _ (fun i Hi => Hi) L). Qed.
Lemma cu_kd : forall (D : Z -> Prop) m m', fr (CU pool bcc k0) m m' -> (forall d, D d -> ~ 460 <= d < 502) -> KD D m m'.
Proof. intros D m m' R N. apply (kd_ow _ _ m m' R). intros b q [E | (_ & Q)] E1 D1; [ exact (bcc_pool (eq_trans (eq_sym E) E1)) | exact (N _ D1 Q) ]. Qed.
Definition Dc (d : Z) : Prop := Dn d \/ 116 <= d < 118 \/ 140 <= d < 144 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 360 <= d < 364 \/ 396 <= d < 400.
Lemma pre_cu : forall H a t m m', fr (CU pool bcc k0) m m' -> PRE H a t m -> PRE H a t m'.
Proof.
  intros H a t m m' R P. pose proof (cu_kd Dc m m' R ltac:(unfold Dc, Dn; intros; lia)) as K.
  apply (pre_ow H H a t m m' (fr_impl _ _ _ _ (fun b q _ => cu_ow b q) R) P).
  - apply (ac_kd _ _ _ Dc m m' K); [ unfold Dc; intros; lia | exact (p_ac _ _ _ _ P) ].
  - apply (cb_all _ _ _ Dc m m' K); [ unfold Dc; intros; tauto | exact (p_cb _ _ _ _ P) ].
Qed.
Lemma post_cu : forall m m', fr (CU pool bcc k0) m m' -> POST m -> POST m'.
Proof.
  intros m m' R (P1 & P2 & P3 & P4 & P5 & a' & Ba & A & C). pose proof (cu_kd Dc m m' R ltac:(unfold Dc, Dn; intros; lia)) as K.
  pose proof (fr_impl _ _ _ _ (fun b q _ => cu_ow b q) R) as Ro. pose proof (ow_hk m m' Ro P2) as Kh. destruct (Gxx Ow m m' qu_ow P1 Ro P5) as (G1 & S1).
  split; [ exact (Ple_trans _ _ _ P1 (proj1 R)) | split; [ exact (hk_t _ _ _ _ _ _ _ _ _ P2 Kh) | split; [ exact (sd_tr _ _ _ P3 S1) | split; [ | split; [ exact G1 | ] ] ] ] ].
  - apply (bw_ow m m' Kh); [ | apply (cu_kd _ m m' R); intros; lia | exact P4 ].
    apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ P4)). intros i _ [E | (E & _)]; revert E; [ ne Hco Hcc | ne Hco Hp ].
  - exists a'. split; [ exact Ba | split; [ apply (ac_kd _ _ _ Dc m m' K); [ unfold Dc; intros; lia | exact A ] | ] ].
    destruct (tailc a' a0 t0) as ((a2, p2), t2). apply (cb_all _ _ _ Dc m m' K); [ unfold Dc; intros; tauto | exact C ].
Qed.
Lemma ms_cu : forall m m', fr (CU pool bcc k0) m m' -> MS m -> MS m'.
Proof. intros m m' R. apply (ms_fr _ m m' R). intros b q [E | (_ & Q)] E1 D1; [ exact (bcc_pool (eq_trans (eq_sym E) E1)) | lia ]. Qed.
Lemma ist_cu : forall i m m', fr (CU pool bcc k0) m m' -> IST i m -> IST i m'.
Proof.
  intros i m m' R H. pose proof (ms_cu m m' R) as M. pose proof (post_cu m m' R) as Q.
  pose proof (pre_cu False a0 t0 m m' R) as P1. pose proof (pre_cu True a0 t0 m m' R) as P2.
  do 11 (destruct i as [| i]; [ cbn [IST] in *; tauto | ]). exact H.
Qed.
Lemma ist_bw : forall i m, IST i m -> BW lp pool bco k0 m.
Proof.
  intros i m H. do 11 (destruct i as [| i]; [ cbn [IST] in H; first [ destruct H; fail | exact (proj1 (proj2 (proj2 (proj2 H)))) | exact (p_bw _ _ _ _ (proj2 H))
    | exact (p_bw _ _ _ _ (proj1 (proj2 H))) | exact (p_bw _ _ _ _ (proj1 H)) ] | ]). destruct H.
Qed.
(* a store of four bytes of the slot *)
Lemma st_ow : forall ch d v m m1, Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> 104 <= d <= 604 -> d + 4 <= 524 \/ 528 <= d -> fr Ow m m1.
Proof. intros ch d v m m1 S E D1 D2. apply (fr_store _ _ _ _ _ _ _ S). rewrite E. intros i Hi. right. split; [ reflexivity | lia ]. Qed.
Lemma st_kd : forall ch d v m m1 (D : Z -> Prop), Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> (forall i, D i -> ~ d <= i < d + 4) -> KD D m m1.
Proof.
  intros ch d v m m1 D S E N. assert (R : fr (fun b q => b = pool /\ oo + d <= q < oo + d + 4) m m1) by (apply (fr_store _ _ _ _ _ _ _ S); rewrite E; auto).
  apply (kd_ow _ _ m m1 R). intros b q (_ & Q) _ D1. apply (N _ D1). lia.
Qed.
Ltac acd := match goal with P : PRE _ _ _ _ |- _ => eapply (ac_kd _ _ _ (fun d => 116 <= d < 118 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 396 <= d < 400)); [ | auto | exact (p_ac _ _ _ _ P) ] end.
Lemma st17 : forall H w m m1, PRE H a0 t0 m -> byte2 w = 1 -> Int.and (BX.u16_of w) (Int.repr 2582) = Int.zero ->
  (exists old, Mem.load Mint32 m pool (oo + 136 + 4 * byte2 w) = Some (Vint old) /\ Mem.store Mint32 m pool (oo + 136 + 4 * byte2 w) (Vint (Int.or old (BX.u16_of w))) = Some m1) ->
  PRE H a0 t0 m1 /\ fr (fun b q => b = pool /\ oo + 140 <= q < oo + 144) m m1.
Proof.
  intros H w m m1 P B U (old & L & S). rewrite B in L, S. replace (oo + 136 + 4 * 1) with (oo + 140) in L, S by lia. pose proof (p_cb _ _ _ _ P) as C.
  split; [ | apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros; split; [ reflexivity | lia ] ].
  apply (pre_ow H H a0 t0 m m1 (st_ow _ _ _ _ _ S eq_refl ltac:(lia) ltac:(lia)) P).
  - acd. apply (st_kd _ _ _ _ _ _ S eq_refl). intros; lia.
  - apply (cb_kd H H a0 t0 m m1); [ apply (st_kd _ _ _ _ _ _ S eq_refl); unfold Dn; intros; lia | | | exact C ].
    + destruct (c_fl _ _ _ _ C) as (f0 & L0 & Z0). rewrite L in L0. injection L0 as ->. eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | ].
      rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f0), Z0, (Int.and_commut _ (BX.u16_of w)), U. reflexivity.
    + intros h. apply (LU.cl_kd (fun d => 360 <= d < 364) m m1); [ apply (st_kd _ _ _ _ _ _ S eq_refl); intros; lia | intros; lia | exact (c_h _ _ _ _ C h) ].
Qed.
Lemma st_off : forall H ch d v m m1, PRE H a0 t0 m -> Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> d = 404 \/ d = 536 \/ d = 356 \/ d = 364 ->
  PRE H a0 t0 m1.
Proof.
  intros H ch d v m m1 P S E Hd. pose proof (p_cb _ _ _ _ P) as C. apply (pre_ow H H a0 t0 m m1 (st_ow _ _ _ _ _ S E ltac:(lia) ltac:(lia)) P).
  - acd. apply (st_kd _ _ _ _ _ _ S E). intros; lia.
  - apply (cb_all H a0 t0 (fun q => Dn q \/ 140 <= q < 144 \/ 360 <= q < 364) m m1); [ | auto | exact C ]. apply (st_kd _ _ _ _ _ _ S E). unfold Dn. intros; lia.
Qed.
(* SET_HOME's middle store *)
Lemma st_home : forall m m1 f, a0 = 0 -> PRE False a0 t0 m -> Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle f) ->
  Mem.store Mfloat32 m pool (oo + 360) (Vsingle f) = Some m1 -> PRE True a0 t0 m1.
Proof.
  intros m m1 f E0 P L S. pose proof (p_cb _ _ _ _ P) as C. apply (pre_ow False True a0 t0 m m1 (st_ow _ _ _ _ _ S eq_refl ltac:(lia) ltac:(lia)) P).
  - acd. apply (st_kd _ _ _ _ _ _ S eq_refl). intros; lia.
  - apply (cb_kd False True a0 t0 m m1); [ apply (st_kd _ _ _ _ _ _ S eq_refl); unfold Dn; intros; lia | | | exact C ].
    + apply (LU.bst_kd (fun d => 140 <= d < 144) m m1); [ apply (st_kd _ _ _ _ _ _ S eq_refl); intros; lia | auto | exact (c_fl _ _ _ _ C) ].
    + intros _. exists f. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | ]. destruct (c_y _ _ _ _ C) as (f' & L' & B). rewrite L in L'. injection L' as <-.
      rewrite E0 in B. change (LP.by_n 0 t0) with 0 in B. replace (y - 8 * 0) with y in B by lia. replace (y + 30 * 0) with y in B by lia. exact B.
Qed.
Lemma ms_st : forall ch d v m m1, Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> d + 4 <= 536 -> MS m -> MS m1.
Proof. intros ch d v m m1 S E D L. refine (st_kd ch d v m m1 (fun i => 536 <= i < 540) S E _ Mint32 536 _ (fun i Hi => Hi) L). intros; lia. Qed.
Lemma np_post : forall m m1, PRE True a0 t0 m -> NP a0 t0 m m1 -> POST m1.
Proof.
  intros m m1 [P1 P2 P3 P4 P5 _ _] (N1 & N2 & N3 & N4 & N5 & _ & N7 & N8).
  split; [ exact (Ple_trans _ _ _ P1 N1) | split; [ exact (hk_t _ _ _ _ _ _ _ _ _ P2 N2) | split; [ exact (sd_tr _ _ _ P3 N3) | split; [ | split; [ exact N4 | exact N8 ] ] ] ] ].
  apply (bw_ow m m1 N2 N5); [ | exact P4 ]. intros ch d v W L. apply (N7 ch d v); [ intros i Hi; right; exact (W i Hi) | exact L ].
Qed.
Lemma dm_bx : (prog_defmap BA.prog) ! BA._bhv_exclamation_box_loop = Some (Gfun (Internal BA.f_bhv_exclamation_box_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma nat_np : forall m bfn fd fid t m1 vr, PRE True a0 t0 m -> MS m -> nth_error (words BOXS) 9 = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> NP a0 t0 m m1.
Proof.
  intros m bfn fd fid t m1 vr P M At S F Ev. pose proof box_adr as Q. apply andb_prop in Q as (_ & Q). destruct (adb_of 9 _ _ _ Q At) as (-> & _).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_bx _ _ S F) in Ev. exact (Nat m t m1 vr a0 t0 Ha0 Ht0 P M Ev).
Qed.
Theorem box_step : forall st w m m1 l st', In st vm_tab -> v_s st = BOXS -> word_at BOXS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 BOXS (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
Proof.
  intros st w m m1 l st' Hst HQ Hw Hs Hin E HI. destruct (box_word st w l st' Hst HQ Hw Hs Hin) as (I & F17 & F14). clear Hs Hin Hw Hst HQ.
  unfold EFF in E. cbv zeta in E. remember (Z.shiftr w 24) as op eqn:Eo. clear Eo. remember (v_i st) as i eqn:Ei. clear Ei. remember (v_i st') as j eqn:Ej. clear Ej.
  cbn [wt In] in I. repeat (destruct I as [I | I]; [ injection I as <- <- <- | ]); [ .. | destruct I ]; cbn [Z.eqb Pos.eqb IST ISTx] in *;
    destruct E as [([E | [E | E]] & E1) | [(E & E1) | [(E & E1) | [(E & E1) | [(E & E1) | (E & E1)]]]]]; try discriminate E; clear E.
  - subst m1. exact HI.
  - destruct HI as (E0 & P). destruct (F17 eq_refl) as (B & U). exact (conj E0 (proj1 (st17 _ _ _ _ P B U E1))).
  - destruct HI as (E0 & P). destruct E1 as (ta & oa & bt & At & Sb & S). pose proof box_adr as Q. apply andb_prop in Q as (Q & _). change (2 + 1)%nat with 3%nat in At.
    destruct (adb_of 3 _ _ _ Q At) as (-> & ->). rewrite SBB in Sb. injection Sb as <-.
    split; [ exact E0 | split; [ exact (st_off _ _ _ _ _ _ P S eq_refl (or_intror (or_introl eq_refl))) | ] ]. unfold MS. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
  - destruct HI as (E0 & P & M). destruct (F17 eq_refl) as (B & U). destruct (st17 _ _ _ _ P B U E1) as (P' & R).
    split; [ exact E0 | split; [ exact P' | ] ]. apply (ms_fr _ m m1 R); [ | exact M ]. intros b q (_ & D) _ D1. lia.
  - destruct HI as (E0 & P & M). rewrite (F14 eq_refl) in E1. replace (oo + 136 + 4 * 67) with (oo + 404) in E1 by lia.
    exact (conj E0 (conj (st_off _ _ _ _ _ _ P E1 eq_refl (or_introl eq_refl)) (ms_st _ _ _ _ _ E1 eq_refl ltac:(lia) M))).
  - destruct HI as (E0 & P & M). destruct E1 as (f1 & f2 & f3 & b1 & b2 & L1 & S1 & L2 & S2 & L3 & S3).
    pose proof (st_off _ _ _ _ _ _ P S1 eq_refl (or_intror (or_intror (or_introl eq_refl)))) as P1. pose proof (st_home _ _ _ E0 P1 L2 S2) as P2.
    split; [ exact (st_off _ _ _ _ _ _ P2 S3 eq_refl (or_intror (or_intror (or_intror eq_refl)))) | ].
    exact (ms_st _ _ _ _ _ S3 eq_refl ltac:(lia) (ms_st _ _ _ _ _ S2 eq_refl ltac:(lia) (ms_st _ _ _ _ _ S1 eq_refl ltac:(lia) M))).
  - subst m1. exact HI.
  - destruct HI as (P & M). destruct E1 as (fid & bfn & fd & t & vr & At & S & F & Ev). exact (np_post m m1 P (nat_np m bfn fd fid t m1 vr P M At S F Ev)).
  - subst m1. split; [ reflexivity | exact HI ].
Qed.
Lemma vm_kd : forall m m' st, In st vm_tab -> (forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v) ->
  KD (fun d => 460 <= d < 500 \/ 524 <= d < 528) m m' -> VM m st -> VM m' st.
Proof.
  intros m m' st Hst Kc K ((b & S & Lc) & Li & Lk). destruct (BX.st_facts st Hst) as (_ & _ & Hd & _).
  assert (Kp : forall ch q v, oo + 460 <= q -> q + size_chunk ch <= oo + 500 -> Mem.load ch m pool q = Some v -> Mem.load ch m' pool q = Some v).
  { intros ch q v Q1 Q2 L. replace q with (oo + (q - oo)) in * by lia. apply (K ch (q - oo) v); [ intros; lia | exact L ]. }
  split; [ exists b; split; [ exact S | exact (Kc _ _ _ Lc) ] | split; [ apply Kp; [ .. | exact Li ]; cbn [size_chunk]; unfold OW.O_SIDX; lia | ] ].
  intros n f Hn. pose proof (Lk n f Hn) as Q. assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  destruct f as [s0 i0|]; [ destruct Q as (b0 & S0 & L0); exists b0; split; [ exact S0 | ] | destruct Q as (c & L0); exists c ];
    (apply Kp; [ .. | exact L0 ]; cbn [size_chunk]; unfold OW.O_STK; lia).
Qed.
Lemma box_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = BOXS -> word_at BOXS (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m ->
  nth_error (words BOXS) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof.
  intros s0 w m fid bfn fd t m1 vr I E Hw Ho HI At S F Ev st Hst HV. pose proof (proj1 (forallb_forall _ _) box_12 s0 I) as Q. cbv beta in Q.
  rewrite E, Pos.eqb_refl, Hw, Ho in Q. cbn [negb orb Z.eqb Pos.eqb] in Q. apply Nat.eqb_eq in Q. rewrite Q in HI, At. destruct HI as (P & M).
  destruct (nat_np m bfn fd fid t m1 vr P M At S F Ev) as (_ & _ & _ & _ & _ & Kc & K & _). exact (vm_kd m m1 st Hst Kc K HV).
Qed.
End BOX.
