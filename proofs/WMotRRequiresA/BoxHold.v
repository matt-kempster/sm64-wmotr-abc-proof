(* ======================================================================= *)
(* BoxHold.v -- the exclamation box's script, for SlotUpd.slot_upd.          *)
(*   box_word    the box's script, word by word                              *)
(*   Cb          the clause box_at_home at (action, timer), beside the cells *)
(*               that hold them (Ac)                                         *)
(*   NP          what one run of the loop native must give (all six actions, *)
(*               one shape; 1 and 4 spawn: OtherKeep.Hk allows it)            *)
(*   box_step, box_nat, ist_cu, ist_bw   the premises Istep, Inat, Icu, Ibw  *)
(*   box_core    entry, slot_upd, tail_slot: the box is at home again        *)
(*   box_hold    THE BOX'S UPDATE KEEPS H (OtherKeep.hold_same)              *)
(* HYPOTHESES of the sections, proved in BoxNat but for the spawns: Nat (the *)
(* native: NP), Gss and Gxx (the frame rules of GLs / GLx, the loader's      *)
(* lists before / after an action).                                          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep FpuFloor TabDef.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd BoxUpd SurfMore ListRel.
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

(* the lists (ListRel.LSR): the globals such a step may write are none that ListRel reads *)
Definition wrs : list ident := OLP._gObjectPool :: BS._gCurBhvCommand :: surface_load._gSurfaceNodesAllocated :: surface_load._gSurfacesAllocated :: surface_load._gDynamicSurfacePartition :: rooms.
Definition rds : list ident := OLP._gObjectListArray :: OLP._gMarioObject :: LinkWalk.bset.
Lemma rds_ok : forallb (fun g => negb (existsb (Pos.eqb g) wrs)) rds = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rds_ne : forall (ge : genv) g x b, In g rds -> In x wrs -> Genv.find_symbol ge g = Some b -> Genv.find_symbol ge x = Some b -> False.
Proof.
  intros ge g x b I Ix S S'. pose proof (Genv.genv_vars_inj ge _ _ S S') as E. subst x. pose proof (proj1 (forallb_forall _ _) rds_ok g I) as Q. cbv beta in Q. apply negb_true_iff in Q.
  assert (Y : existsb (Pos.eqb g) wrs = true) by (apply existsb_exists; exists g; split; [ exact Ix | apply Pos.eqb_refl ]). congruence.
Qed.
Section BOX.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la gmo bco bcc PB BB : block.
Variables no so : ptrofs.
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
Notation HK := (Hk lp pool la PB no so rs k0).
Notation SD0 := (SDk lp pool k0).
Notation LSR := (ListRel.LSR G k0).
Definition SDL (m1 m2 : mem) : Prop := SD0 m1 m2 /\ LSR m1 m2.
Notation SD := SDL.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation VM := (BX.vmc G bcc pool oo).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.

(* ---- 2. the clause at (a, t) ---- *)
Variables x y z : Z.
Record Ac (a p t : Z) (m : mem) : Prop := {
  ac_a : Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr a));
  ac_p : Mem.load Mint32 m pool (oo + 396) = Some (Vint (Int.repr p));
  ac_t : Mem.load Mint32 m pool (oo + 340) = Some (Vint (Int.repr t));
  ac_g : LP.calm m pool oo;
  ac_l : LP.blv m pool oo a }.
Record Cb (H : Prop) (a t : Z) (m : mem) : Prop := {
  c_pl : LP.placed m pool oo (LP.boxW x y z) (LP.boxT x y z);
  c_sc : a = 2 -> t <> 0 -> scales pool oo m 2;
  c_fl : LP.bstill m pool oo;
  c_fv : LP.cl m pool (oo + 184) 0 0;
  c_y : LP.cl m pool (oo + 164) (y - 8 * LP.by_n a t) (y + 30 * LP.by_n a t);
  c_h : H -> LP.cl m pool (oo + 360) y y;
  c_3 : a = 3 -> t <= 7 /\ LP.cl m pool (oo + 176) 0 30 /\ LP.cl m pool (oo + 228) (-8) 0;
  c_it : LP.nodoor m pool oo }.
Definition Dn (d : Z) : Prop := 44 <= d < 56 \/ 80 <= d < 84 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 208 <= d < 212 \/ 216 <= d < 220 \/ 228 <= d < 232 \/ 304 <= d < 308 \/ 540 <= d < 604.
Lemma cb_kd : forall (H H' : Prop) a t m m', KD Dn m m' -> LP.bstill m' pool oo -> (H' -> LP.cl m' pool (oo + 360) y y) -> Cb H a t m -> Cb H' a t m'.
Proof.
  intros H H' a t m m' K B HY [[(c & Wc & PO & AN) TH] C2 _ C4 C5 _ C7 C8].
  assert (Kc : forall d lo hi, d = 164 \/ d = 176 \/ d = 184 \/ d = 228 -> LP.cl m pool (oo + d) lo hi -> LP.cl m' pool (oo + d) lo hi)
    by (intros d lo hi Hd; apply (LU.cl_kd Dn m m' _ _ _ K); unfold Dn; intros; lia).
  constructor; [ constructor | | exact B | apply Kc; auto | apply Kc; auto | exact HY | | exact (LU.nd_kd Dn m m' K ltac:(unfold Dn; intros; lia) C8) ].
  - exists c. split; [ exact Wc | split; [ | exact (LU.ang_kd Dn m m' _ K ltac:(unfold Dn; intros; lia) AN) ] ].
    exact (LU.pos_kd Dn m m' _ K ltac:(unfold Dn; intros; lia) PO).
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
Lemma ac_kd : forall a p t (D : Z -> Prop) m m', KD D m m' -> (forall d, 116 <= d < 118 \/ 324 <= d < 328 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 396 <= d < 400 -> D d) -> Ac a p t m -> Ac a p t m'.
Proof.
  intros a p t D m m' K I [A1 A2 A3 A4 A5].
  constructor; [ | | | exact (LU.calm_kd D m m' K ltac:(intros; apply I; lia) A4) | exact (LU.blv_kd pool k0 D m m' _ K ltac:(intros; apply I; lia) A5) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; intros; apply I; lia | eassumption ]).
Qed.

(* ---- 3. the entry, the loader's side, one action ---- *)
Variable m0 : mem.
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis Ir : In k0 (nth 9 rs []).
Hypothesis gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Hypothesis PBv : Mem.valid_block m0 PB.
Definition rooms1 : list ident := OLP._gObjectPool :: BS._gCurBhvCommand :: rooms.
Definition quiet (F : reg) : Prop := forall b z, F b z -> b <> PB /\ forall id, Genv.find_symbol G id = Some b -> In id rooms1.
(* own-slot steps before the native: off the links, the graph node's first
   words, the second parameter byte (324), the respawn cells and the behavior *)
Definition Ow : reg := fun b q => b = bcc \/ Rgs pool k0 (fun d => 20 <= d < 608 /\ ~ 96 <= d < 108 /\ ~ 324 <= d < 328 /\ ~ 502 <= d < 504 /\ ~ 524 <= d < 528 /\ ~ 604 <= d < 608) b q.
(* SDk, and no new name at all in the lists: every step but action 2's load *)
Definition SQk (m1 m2 : mem) : Prop := SD0 m1 m2 /\ forall obj, SurfMore.SM G obj m1 m2.
Definition SQL (m1 m2 : mem) : Prop := SD m1 m2 /\ forall obj, SurfMore.SM G obj m1 m2.
Notation SQ := SQL.
Variables GLs GLx : mem -> Prop.
Hypothesis Gss : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr Ow m m' -> GLs m -> GLs m' /\ SQk m m'.
Hypothesis Gxx : forall F m m', quiet F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> GLx m -> GLx m' /\ SQk m m'.
Definition MS (m : mem) : Prop := Mem.load Mint32 m pool (oo + 536) = Some (Vptr BB Ptrofs.zero).
(* what one run of the loop native from action a at timer t gives *)
Definition NP (a t : Z) (m m' : mem) : Prop :=
  Ple (Mem.nextblock m) (Mem.nextblock m') /\ HK m m' /\ SD m m' /\ GLx m' /\ cur m' /\ (forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v)
  /\ KD (fun d => 460 <= d < 500 \/ 524 <= d < 528) m m'
  /\ exists a', 0 <= a' <= 5 /\ (a' = 4 -> SQ m m') /\ Ac a' a t m' /\ let '(a2, _, t2) := tailc a' a t in Cb True a2 t2 m'.
(* the facts at the native's entry *)
Record PRE (H : Prop) (a t : Z) (m : mem) : Prop := {
  p_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
  p_hk : HK m0 m; p_sd : SQ m0 m; p_bw : BW lp pool bco k0 m; p_gl : GLs m;
  p_ac : Ac a a t m; p_cb : Cb H a t m }.
Hypothesis Nat : forall m t0 m' vr a t, 0 <= a <= 5 -> 0 <= t <= Int.max_signed -> PRE True a t m -> MS m ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_exclamation_box_loop) [] t0 m' vr -> NP a t m m'.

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
  intros m m' R K. apply (hk_fr lp pool la PB no so rs k0 m0 Vr Ow m m' R); [ | exact (ow_rings m m' R (hk_r _ _ _ _ _ _ _ _ _ _ K)) ].
  intros b q [-> | (-> & D)] [(E & j & d & Hj & Hd & Eq & _ & [N | []]) | (N & _)].
  - exact (bcc_pool E).
  - apply N. exists BS._gCurBhvCommand. split; [ | exact Hcc ]. unfold NBL. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
  - apply N. unfold OSZ in *. lia.
  - apply N. exists OLP._gObjectPool. split; [ left; reflexivity | exact Hp ].
Qed.
Lemma scr_nxi : forallb LinkWalk.nxi (map BhvVM.v_s BhvVM.vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bh3_nxi : forallb LinkWalk.nxi BH3 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bw_ow2 : forall m m', HK m m' -> cur m' -> bhv_at G pool m' k0 -> BW lp pool bco k0 m -> BW lp pool bco k0 m'.
Proof.
  intros m m' K C Bh [B1 (bt & St & B2) _ _ B5].
  assert (Kg : forall id b ch q v, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false -> LinkWalk.nxi id = true -> Mem.load ch m b q = Some v -> Mem.load ch m' b q = Some v)
    by (intros id1 b1 ch q v S N X L1; refine (hk_gb lp pool la PB no so Gl rs k0 m m' ch id1 b1 q v K _ S L1); unfold g_ok; rewrite N, (LinkWalk.nxi_ok _ _ _ X), (nxi_xzb _ _ _ X); reflexivity).
  constructor; [ | | exact C | | ].
  - intros s bs i d S Is N. destruct (B1 s bs i d S Is N) as (v & Lv & Q). exists v. split; [ | exact Q ].
    apply (Kg s bs _ _ _ S); [ | exact (proj1 (forallb_forall _ _) scr_nxi s Is) | exact Lv ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) LU.scr_nbl s Is).
  - exists bt. split; [ exact St | ]. intros j id1 Hj. destruct (B2 j id1 Hj) as (hb & Sh & Lh). exists hb. split; [ exact Sh | ].
    exact (Kg _ _ _ _ _ St ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Lh).
  - exact Bh.
  - intros id3 I3. destruct (B5 id3 I3) as (b3 & v3 & S3 & L3 & V3). exists b3, v3. split; [ exact S3 | split; [ | exact V3 ] ].
    apply (Kg _ _ _ _ _ S3); [ | exact (proj1 (forallb_forall _ _) bh3_nxi id3 I3) | exact L3 ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) LU.bh3_nbl id3 I3).
Qed.
Lemma bw_ow : forall m m', HK m m' -> cur m' -> KD (fun d => 524 <= d < 528) m m' -> BW lp pool bco k0 m -> BW lp pool bco k0 m'.
Proof.
  intros m m' K C KB D. apply (bw_ow2 m m' K C); [ | exact D ]. destruct (bw_b _ _ _ _ _ D) as (id & I & b & Sb & L).
  exists id. split; [ exact I | exists b ]. split; [ exact Sb | ]. apply (KB Mint32 524 _); [ cbn [size_chunk]; intros; lia | exact L ].
Qed.
(* a frame in the slot and the globals above keeps the lists *)
Lemma lsr_F : forall F m m', HK m0 m -> fr F m m' -> (forall q, F pool q -> 0 <= q - oo < 608 /\ ~ 96 <= q - oo < 104) ->
  (forall g b q, In g rds -> Genv.find_symbol G g = Some b -> ~ F b q) -> LSR m m'.
Proof.
  intros F m m' K R A B. apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
  - intros rs1 E1. destruct (hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs' & R1 & R9 & _). rewrite R1 in E1. injection E1 as <-.
    apply (rings_fr lp pool la Hp Hl F m m' rs' k0 ltac:(rewrite R9; exact Ir) R); [ | | exact R1 ].
    + intros j i Hj Hi W. apply A in W. unfold OSZ in *. lia.
    + intros i. exact (B _ _ i (or_introl eq_refl) Hl).
  - intros g b v I Sg L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. apply (B g b i); [ right; destruct I as [-> | I]; [ left; reflexivity | right; exact I ] | exact Sg ].
  - intros j v Hj N L. apply (fr_keep _ _ _ _ _ _ _ R L). change ObjWorld.O_CMD with 460. change ObjWorld.OSZ with 608. cbn [size_chunk]. intros i Hi W. apply A in W. unfold OSZ in W. lia.
  - intros j v Hj N _ L. apply (fr_keep _ _ _ _ _ _ _ R L). change ObjWorld.O_FLAGS with 116. change ObjWorld.OSZ with 608. cbn [size_chunk]. intros i Hi W. apply A in W. unfold OSZ in W. lia.
Qed.
Lemma ow_lsr : forall m m', HK m0 m -> fr Ow m m' -> LSR m m'.
Proof.
  intros m m' K R. apply (lsr_F Ow m m' K R).
  - intros q [E | (_ & D)]; [ destruct (bcc_pool (eq_sym E)) | cbv beta in D; lia ].
  - intros g b q I S [-> | (-> & _)]; [ exact (rds_ne G g _ _ I (or_intror (or_introl eq_refl)) S Hcc) | exact (rds_ne G g _ _ I (or_introl eq_refl) S Hp) ].
Qed.
Lemma sqr : forall a b, SQk a b -> LSR a b -> SQ a b.
Proof. intros a b (A & B) L. exact (conj (conj A L) B). Qed.
Lemma sd_tr : forall a b c, SD a b -> SD b c -> SD a c.
Proof. intros a b c ((A1 & A2 & A3) & Al) ((B1 & B2 & B3) & Bl). split; [ | exact (ListRel.lsr_trans _ _ _ _ _ Al Bl) ]. split; [ auto | split; [ | exact (SurfMore.sm_t _ _ _ _ _ A3 B3) ] ]. intros k Hk N O. exact (B2 k Hk N (A2 k Hk N O)). Qed.
Lemma sq_tr : forall a b c, SQ a b -> SQ b c -> SQ a c.
Proof. intros a b c (A1 & A2) (B1 & B2). split; [ exact (sd_tr _ _ _ A1 B1) | intros obj; exact (SurfMore.sm_t _ _ _ _ _ (A2 obj) (B2 obj)) ]. Qed.
Lemma kd_ow : forall (F : reg) (D : Z -> Prop) m m', fr F m m' -> (forall b q, F b q -> b = pool -> ~ D (q - oo)) -> KD D m m'.
Proof. intros F D m m' R N. apply (LU.kd_fr D F m m' R). intros d Hd Q. apply (N _ _ Q eq_refl). replace (oo + d - oo) with d by lia. exact Hd. Qed.
(* one own step: F inside Ow; the caller redoes the two cell halves *)
Lemma pre_ow : forall (H H' : Prop) a t m m', fr Ow m m' -> PRE H a t m -> Ac a a t m' -> Cb H' a t m' -> PRE H' a t m'.
Proof.
  intros H H' a t m m' R [P1 P2 P3 P4 P5 _ _] A C. pose proof (ow_hk m m' R P2) as K. destruct (Gss m m' P1 R P5) as (G1 & S1). apply sqr in S1; [ | exact (ow_lsr m m' P2 R) ].
  constructor; [ exact (Ple_trans _ _ _ P1 (proj1 R)) | exact (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 K) | exact (sq_tr _ _ _ P3 S1) | | exact G1 | exact A | exact C ].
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
  /\ exists a', 0 <= a' <= 5 /\ (a' = 4 -> SQ m0 m) /\ Ac a' a0 t0 m /\ let '(a2, _, t2) := tailc a' a0 t0 in Cb True a2 t2 m.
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
Definition Dc (d : Z) : Prop := Dn d \/ 116 <= d < 118 \/ 140 <= d < 144 \/ 324 <= d < 328 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 360 <= d < 364 \/ 396 <= d < 400.
Lemma pre_cu : forall H a t m m', fr (CU pool bcc k0) m m' -> PRE H a t m -> PRE H a t m'.
Proof.
  intros H a t m m' R P. pose proof (cu_kd Dc m m' R ltac:(unfold Dc, Dn; intros; lia)) as K.
  apply (pre_ow H H a t m m' (fr_impl _ _ _ _ (fun b q _ => cu_ow b q) R) P).
  - apply (ac_kd _ _ _ Dc m m' K); [ unfold Dc; intros; lia | exact (p_ac _ _ _ _ P) ].
  - apply (cb_all _ _ _ Dc m m' K); [ unfold Dc; intros; tauto | exact (p_cb _ _ _ _ P) ].
Qed.
Lemma post_cu : forall m m', fr (CU pool bcc k0) m m' -> POST m -> POST m'.
Proof.
  intros m m' R (P1 & P2 & P3 & P4 & P5 & a' & Ba & Sq & A & C). pose proof (cu_kd Dc m m' R ltac:(unfold Dc, Dn; intros; lia)) as K.
  pose proof (fr_impl _ _ _ _ (fun b q _ => cu_ow b q) R) as Ro. pose proof (ow_hk m m' Ro P2) as Kh. destruct (Gxx Ow m m' qu_ow P1 Ro P5) as (G1 & S1). apply sqr in S1; [ | exact (ow_lsr m m' P2 Ro) ].
  split; [ exact (Ple_trans _ _ _ P1 (proj1 R)) | split; [ exact (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 Kh) | split; [ exact (sd_tr _ _ _ P3 (proj1 S1)) | split; [ | split; [ exact G1 | ] ] ] ] ].
  - apply (bw_ow m m' Kh); [ | apply (cu_kd _ m m' R); intros; lia | exact P4 ].
    apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ P4)). intros i _ [E | (E & _)]; revert E; [ ne Hco Hcc | ne Hco Hp ].
  - exists a'. split; [ exact Ba | split; [ intros E; exact (sq_tr _ _ _ (Sq E) S1) | ] ]. split; [ apply (ac_kd _ _ _ Dc m m' K); [ unfold Dc; intros; lia | exact A ] | ].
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
Lemma st_ow : forall ch d v m m1, Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> 108 <= d <= 600 -> d + 4 <= 324 \/ 328 <= d /\ d + 4 <= 502 \/ 504 <= d /\ d + 4 <= 524 \/ 528 <= d -> fr Ow m m1.
Proof. intros ch d v m m1 S E D1 D2. apply (fr_store _ _ _ _ _ _ _ S). rewrite E. intros i Hi. right. split; [ reflexivity | lia ]. Qed.
Lemma st_kd : forall ch d v m m1 (D : Z -> Prop), Mem.store ch m pool (oo + d) v = Some m1 -> size_chunk ch = 4 -> (forall i, D i -> ~ d <= i < d + 4) -> KD D m m1.
Proof.
  intros ch d v m m1 D S E N. assert (R : fr (fun b q => b = pool /\ oo + d <= q < oo + d + 4) m m1) by (apply (fr_store _ _ _ _ _ _ _ S); rewrite E; auto).
  apply (kd_ow _ _ m m1 R). intros b q (_ & Q) _ D1. apply (N _ D1). lia.
Qed.
Ltac acd := match goal with P : PRE _ _ _ _ |- _ => eapply (ac_kd _ _ _ (fun d => 116 <= d < 118 \/ 324 <= d < 328 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 396 <= d < 400)); [ | auto | exact (p_ac _ _ _ _ P) ] end.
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
  intros m m1 [P1 P2 P3 P4 P5 _ _] (N1 & N2 & N3 & N4 & N5 & _ & N7 & a' & Ba & Sq & N8).
  split; [ exact (Ple_trans _ _ _ P1 N1) | split; [ exact (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 N2) | split; [ exact (sd_tr _ _ _ (proj1 P3) N3) | split; [ | split; [ exact N4 | ] ] ] ] ].
  2: exists a'; exact (conj Ba (conj (fun E => sq_tr _ _ _ P3 (Sq E)) N8)).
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
  KD (fun d => 460 <= d < 500) m m' -> VM m st -> VM m' st.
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
  destruct (nat_np m bfn fd fid t m1 vr P M At S F Ev) as (_ & _ & _ & _ & _ & Kc & K & _). exact (vm_kd m m1 st Hst Kc (fun ch d v W L => K ch d v (fun i0 Hi => or_introl (W i0 Hi)) L) HV).
Qed.
(* ---- 5. the whole update ---- *)
Lemma sd_refl : forall m, SD m m.
Proof. intros m. split; [ split; [ auto | split; [ auto | apply SurfMore.sm_r ] ] | apply ListRel.lsr_refl ]. Qed.
Lemma sq_refl : forall m, SQ m m.
Proof. intros m. split; [ apply sd_refl | intros; apply SurfMore.sm_r ]. Qed.
Lemma x_cu : forall i m m', fr (CU pool bcc k0) m m' -> ISTx i m -> ISTx i m'.
Proof. intros i m m' R (E & P). exact (conj E (post_cu m m' R P)). Qed.
Lemma x_cur : forall i m, ISTx i m -> cur m.
Proof. intros i m (_ & _ & _ & _ & B & _). exact (bw_o _ _ _ _ _ B). Qed.
Lemma box_st : forall l, vm_ok G pool m0 k0 -> runs G pool m0 k0 BOXS = true -> rd_lid m0 pool k0 = Some l -> l_off l = 32 \/ l_off l = 0 ->
  exists st, In st vm_tab /\ v_s st = BOXS /\ BX.Vo lp pool oo m0 st /\ (v_i st = 8%nat /\ l_off l = 32 \/ v_i st = 0%nat /\ l_off l = 0).
Proof.
  intros l Vk R Rl O. destruct (BX.vm_ok_Vo lp pool oo m0 k0 eq_refl Vk) as (st & Hst & HV). exists st. pose proof HV as ((b & S & Lb) & _).
  destruct (rd_lid_inv _ _ _ _ Rl) as ((b' & w & C1 & C2) & _). rewrite CM.load_eq in C1.
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in Lb.
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b' w)) in C1. rewrite Lb in C1. injection C1 as <- <-.
  assert (Q : v_s st = BOXS).
  { unfold runs, ld32 in R. rewrite CM.load_eq in R.
    change (oo + O_CMD) with (oo + 460) in R. rewrite Lb in R. unfold sym_is in R. destruct (Genv.find_symbol G BOXS) as [bl|] eqn:SL0; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst bl. exact (Genv.genv_vars_inj G _ _ S SL0). }
  assert (B : (v_i st <= 10)%nat).
  { pose proof (proj1 (forallb_forall _ _) box_tab_ok st Hst) as A. cbv beta in A. rewrite Q, Pos.eqb_refl in A. cbn [negb orb] in A.
    apply existsb_exists in A as (r & I & A). unfold rb in A. rewrite !andb_true_iff in A. destruct A as ((A & _) & _). apply Nat.eqb_eq in A. rewrite A.
    clear - I. cbn [wt In] in I. repeat (destruct I as [<- | I]; [ cbn [fst]; lia | ]). destruct I. }
  assert (C3 : l_off l = 4 * Z.of_nat (v_i st)) by (rewrite C2; apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; clear - B; lia).
  split; [ exact Hst | split; [ exact Q | split; [ exact HV | clear - C3 O; lia ] ] ].
Qed.
Lemma in_nbl : forall id, existsb (Pos.eqb id) NBL = true -> In id NBL.
Proof. intros id H. apply existsb_exists in H as (u & I & E). apply Pos.eqb_eq in E. subst u. exact I. Qed.
Lemma tl_hk : forall m m', fr (TLr lp pool k0) m m' -> HK m0 m -> HK m m'.
Proof.
  assert (R9 : forall id, In id rooms -> id <> OLP._gObjectPool /\ id <> OLP._gObjectListArray /\ In id NBL)
    by (intros id [<- | [<- | []]]; (split; [ discriminate | split; [ discriminate | apply in_nbl; vm_compute; reflexivity ] ])).
  intros m m' R K. apply (hk_fr lp pool la PB no so rs k0 m0 Vr (TLr lp pool k0) m m' R).
  - intros b q [(-> & D) | (id & I & S)] [(E & j & d & Hj & Hd & Eq & _ & [N | []]) | (N & _)].
    + apply N. unfold OSZ in *. lia.
    + apply N. exists OLP._gObjectPool. split; [ left; reflexivity | exact Hp ].
    + subst b. exact (proj1 (R9 id I) (Genv.genv_vars_inj G _ _ S Hp)).
    + apply N. exists id. exact (conj (proj2 (proj2 (R9 id I))) S).
  - destruct (hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs' & R1 & R9' & R4). exists rs'. split; [ | auto ].
    apply (rings_fr lp pool la Hp Hl _ m m' rs' k0 ltac:(rewrite R9'; exact Ir) R); [ | | exact R1 ].
    + intros j i Hj Hi [(_ & D) | (id & I & S)]; [ unfold OSZ in *; lia | exact (proj1 (R9 id I) (Genv.genv_vars_inj G _ _ S Hp)) ].
    + intros i [(E & _) | (id & I & S)]; [ revert E; ne Hl Hp | exact (proj1 (proj2 (R9 id I)) (Genv.genv_vars_inj G _ _ S Hl)) ].
Qed.
Lemma qu_tl : quiet (TLr lp pool k0).
Proof.
  intros b q [(-> & _) | (id & I & S)]; (split; [ first [ exact (Gl _ _ S) | exact (Gl _ _ Hp) ] | intros id' S' ]).
  - rewrite (Genv.genv_vars_inj G _ _ S' Hp). left. reflexivity.
  - rewrite (Genv.genv_vars_inj G _ _ S' S). right. right. exact I.
Qed.
(* the freed local is no old block *)
Lemma qu_new : forall bF, ~ Mem.valid_block m0 bF -> quiet (fun b _ => b = bF).
Proof. intros bF N b q ->. split; [ intros ->; exact (N PBv) | intros id S; destruct (N (gv _ _ S)) ]. Qed.
Lemma new_hk : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> HK m0 m -> HK m0 m'.
Proof.
  intros bF m m' N R P [K1 K2 (rs' & R1 & R9 & R4)].
  assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (N (gv _ _ S))).
  constructor.
  - intros i j Hi I Nj ch d v W L. apply (fr_keep _ _ _ _ _ _ _ R (K1 i j Hi I Nj ch d v W L)). intros q _ E. exact (NG _ _ Hp E).
  - intros ch b q v N1 N2 N3 N4 L. apply (fr_keep _ _ _ _ _ _ _ R (K2 ch b q v N1 N2 N3 N4 L)). intros i _ ->. exact (N (load_valid _ _ _ _ _ L)).
  - exists rs'. split; [ | auto ]. apply (rings_fr lp pool la Hp Hl _ m m' rs' k0 ltac:(rewrite R9; exact Ir) R); [ | | exact R1 ].
    + intros j i _ _ E. exact (NG _ _ Hp E).
    + intros i E. exact (NG _ _ Hl E).
Qed.
Lemma tl_lsr : forall m m', HK m0 m -> fr (TLr lp pool k0) m m' -> LSR m m'.
Proof.
  intros m m' K R. apply (lsr_F _ m m' K R).
  - intros q [(_ & D) | (id & I & S)]; [ lia | ]. pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [I | [I | []]]; discriminate I.
  - intros g b q I S [(-> & _) | (id & Ii & S')]; [ exact (rds_ne G g _ _ I (or_introl eq_refl) S Hp) | exact (rds_ne G g id _ I (or_intror (or_intror (or_intror (or_intror (or_intror Ii))))) S S') ].
Qed.
Lemma new_lsr : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> HK m0 m -> LSR m m'.
Proof.
  intros bF m m' N R K. apply (lsr_F _ m m' K R); [ intros q E; subst bF; destruct (N (gv _ _ Hp)) | intros g b q _ S E; subst b; exact (N (gv _ _ S)) ].
Qed.
Lemma tailc_rng : forall a, 0 <= a <= 5 -> let '(a2, p2, t2) := tailc a a0 t0 in a2 = a /\ a2 = p2 /\ 0 <= a2 <= 5 /\ 0 <= t2 <= Int.max_signed.
Proof.
  intros a Ba. unfold tailc. change Int.max_signed with 2147483647 in *. destruct (Z.eqb_spec a a0) as [E | E]; [ | lia ]. destruct (Z.ltb_spec t0 1073741823); lia.
Qed.
Hypothesis Vk0 : vm_ok G pool m0 k0.
Hypothesis Rn0 : runs G pool m0 k0 BOXS = true.
Hypothesis Bw0 : BW lp pool bco k0 m0.
Hypothesis Gs0 : GLs m0.
Hypothesis Bxyz : In (x, y, z) box_xyz.
Theorem box_core : forall l t m' vr, rd_lid m0 pool k0 = Some l -> l_a l = a0 -> l_t l = t0 -> (l_off l = 32 -> MS m0) ->
  LP.placed m0 pool oo (LP.boxW x y z) (LP.boxT x y z) -> (l_a l = 2 -> l_t l <> 0 -> scales pool oo m0 2) -> LP.boxs m0 pool oo y l ->
  eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  HK m0 m' /\ SD m0 m' /\ same_scr pool k0 m0 m' /\ LP.box_at_home m' pool k0 /\ (lbit pool k0 m' \/ forall obj, SurfMore.SM G obj m0 m') /\ GLx m'.
Proof.
  intros l t m' vr Rl Ea Et M0 PL SC [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12] Ev.
  destruct (box_st l Vk0 Rn0 Rl ltac:(tauto)) as (st & Hst & Es & HV & Hi).
  destruct (rd_lid_inv _ _ _ _ Rl) as (_ & (g & G1 & _) & A1 & A2 & A3 & _). rewrite CM.load_eq in G1, A1, A2, A3. rewrite <- B1 in A2.
  rewrite Ea in *. rewrite Et in *.
  assert (P0 : PRE (l_off l = 32) a0 t0 m0).
  { constructor; [ apply Ple_refl | exact (hk_refl lp pool la PB no so rs k0 m0 Vr) | apply sq_refl | exact Bw0 | exact Gs0 | | exact (Build_Cb _ _ _ _ PL SC B5 B6 B7 B8 B9 B10) ].
    constructor; [ exact A1 | exact A2 | exact A3 | exact B11 | exact B12 ]. }
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> IST (v_i st) m).
  { intros m R K. assert (P : PRE (l_off l = 32) a0 t0 m).
    { apply (pre_ow _ _ a0 t0 m0 m) with (2 := P0).
      - refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). right. split; [ exact E | lia ].
      - destruct K as [K | (a & p & N & L1 & L2)].
        + constructor; [ exact (K 332 _ (or_introl eq_refl) A1) | exact (K 396 _ (or_intror (or_introl eq_refl)) A2) | exact (K 340 _ (or_intror (or_intror (or_introl eq_refl))) A3) | | ].
          2: refine (LU.blv_kd pool k0 (fun d => 116 <= d < 118 \/ 324 <= d < 328) m0 m a0 (kd_ow _ _ m0 m R _) (fun d D => D) B12); intros b q (_ & D) _ N; lia.
          destruct B11 as (g1 & GG & GZ). exists g1. split; [ | exact GZ ]. apply (fr_keep _ _ _ _ _ _ _ R GG). intros i W (_ & D).  cbn [size_chunk] in W. unfold O_FLAGS in W. lia.
        + exfalso.
          change (Mem.load Mint32 m0 pool (oo + 332) = Some (Vint (Int.repr a0))) in A1. change (Mem.load Mint32 m0 pool (oo + 396) = Some (Vint (Int.repr a0))) in A2.
          rewrite A1 in L1. rewrite A2 in L2. injection L1 as <-. injection L2 as <-. exact (N eq_refl).
      - apply (cb_all _ a0 t0 (fun d => ~ (336 <= d < 344 \/ 348 <= d < 356 \/ 396 <= d < 400)) m0 m); [ | unfold Dn; intros; lia | exact (p_cb _ _ _ _ P0) ].
        apply (kd_ow _ _ m0 m R). intros b q (_ & D) _ N. exact (N D). }
    destruct Hi as [(-> & O) | (-> & O)]; cbn [IST].
    - split; [ | apply (ms_fr _ m0 m R); [ intros b q (_ & D) _; lia | exact (M0 O) ] ].
      destruct P as [Q1 Q2 Q3 Q4 Q5 Q6 [C1 C2 C3 C4 C5 C6 C7 C8]]. exact (Build_PRE _ _ _ _ Q1 Q2 Q3 Q4 Q5 Q6 (Build_Cb _ _ _ _ C1 C2 C3 C4 C5 (fun _ => C6 O) C7 C8)).
    - split; [ destruct B4 as [B4 | (_ & B4)]; [ lia | exact B4 ] | ].
      destruct P as [Q1 Q2 Q3 Q4 Q5 Q6 [C1 C2 C3 C4 C5 C6 C7 C8]]. exact (Build_PRE _ _ _ _ Q1 Q2 Q3 Q4 Q5 Q6 (Build_Cb _ _ _ _ C1 C2 C3 C4 C5 (fun h => False_ind _ h) C7 C8)). }
  destruct (slot_upd lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 BOXS box_ops IST ISTx (fun i m m' R => ist_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) x_cu x_cur ist_bw box_step box_nat
     m0 t m' vr st Ev Hst Es HV (bw_o _ _ _ _ _ Bw0) gv I0) as (st' & bF & le & m3 & t3 & le3 & m6 & out & Hst' & Es' & (E8 & PO) & HV' & XT & NF & RF).
  destruct PO as (P1 & P2 & P3 & P4 & P5 & a' & Ba & Sq & [D1 D2 D3 (g3 & D4 & Z4) D5] & C).
  assert (Vp : Mem.valid_block m3 pool) by exact (load_valid _ _ _ _ _ D1).
  pose proof (tailc_rng a' Ba) as TR.
  assert (Bst : LP.bstill m3 pool oo) by (destruct (tailc a' a0 t0) as ((a2, p2), t2); exact (c_fl _ _ _ _ C)).
  destruct (tail_slot lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 le m3 t3 le3 m6 out a' a0 t0 g3 (bw_o _ _ _ _ _ P4) Vp D1 D2 D3 D4 ltac:(lia) ltac:(lia)
     ltac:(change Int.min_signed with (-2147483648); lia) Bst XT) as (R6 & _ & K6 & Cm & Bl & T6).
  destruct (Cm (ex_intro _ g3 (conj D4 Z4))) as (g6 & G6 & Z6).
  pose proof (Ple_trans _ _ _ P1 (proj1 R6)) as P6.
  pose proof (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 (tl_hk m3 m6 R6 P2)) as H6. pose proof (new_hk bF m6 m' NF RF P6 H6) as H7.
  destruct (Gxx _ m3 m6 qu_tl P1 R6 P5) as (X6 & S6). destruct (Gxx _ m6 m' (qu_new bF NF) P6 RF X6) as (X7 & S7).
  apply sqr in S6; [ | exact (tl_lsr m3 m6 P2 R6) ]. apply sqr in S7; [ | exact (new_lsr bF m6 m' NF RF H6) ].
  assert (Kf : forall ch q v, Mem.load ch m6 pool q = Some v -> Mem.load ch m' pool q = Some v).
  { intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ RF L). intros i _ E. subst bF. exact (NF (gv _ _ Hp)). }
  destruct HV' as ((b & Sb & Lc) & _). rewrite E8 in Lc. rewrite Es' in Sb. change (4 * Z.of_nat 8) with 32 in Lc.
  assert (Lc' : Mem.load Mint32 m' pool (oo + O_CMD) = Some (Vptr b (Ptrofs.repr 32))).
  { apply Kf. apply (fr_keep _ _ _ _ _ _ _ R6 Lc). change O_CMD with 460. cbn [size_chunk]. intros i W [(_ & D) | (id & I & S)]; [ lia | ].
    destruct (qu_tl pool i (or_intror (ex_intro _ id (conj I S)))) as (_ & _). pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [I | [I | []]]; discriminate I. }
  assert (SQf : a' = 4 -> SQ m0 m') by (intros E; exact (sq_tr _ _ _ (Sq E) (sq_tr _ _ _ S6 S7))).
  assert (BL : lbit pool k0 m' \/ a' = 4 /\ exists p, Mem.load Mint32 m' pool (oo + 324) = Some (Vint p) /\ 3 <= Int.signed p).
  { destruct D5 as [D5 | (E & p & Lp & Bp)]; [ left | right; split; [ exact E | exists p; split; [ | exact Bp ] ] ].
    - destruct (Bl D5) as (g7 & G7 & Z7). exists g7. exact (conj (Kf _ _ _ G7) Z7).
    - apply Kf. apply (K6 Mint32 324 _); [ cbn [size_chunk]; unfold Dt; intros; lia | exact Lp ]. }
  split; [ exact H7 | split; [ exact (sd_tr _ _ _ P3 (sd_tr _ _ _ (proj1 S6) (proj1 S7))) | split; [ | split ] ] ].
  - pose proof HV as ((b0 & Sb0 & Lb0) & _). rewrite Es in Sb0. rewrite Sb in Sb0. injection Sb0 as <-. exists b. eexists. eexists. split; [ exact Lb0 | exact Lc' ].
  - destruct (tailc a' a0 t0) as ((a2, p2), t2). destruct TR as (Ea2 & Ep & Ba2 & Bt2). subst p2. destruct T6 as (T1 & T2 & T3).
    assert (C' : Cb True a2 t2 m').
    { apply (cb_all True a2 t2 Dt m3 m'); [ | unfold Dn, Dt; intros; lia | exact C ]. intros ch d v W L. apply Kf. exact (K6 ch d v W L). }
    apply Kf in T1, T2, T3, G6. rewrite <- CM.load_eq in T1, T2, T3, G6, Lc'.
    pose proof (rd_lid_mk pool m' k0 b (Ptrofs.repr 32) g6 a2 a2 t2 Lc' G6 T1 T2 T3 ltac:(change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia)
       ltac:(change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia) ltac:(change Int.min_signed with (-2147483648); lia)) as Rl'.
    destruct C' as [C1 C2 C3 C4 C5 C6 C7 C8]. exists x, y, z. eexists. split; [ exact Bxyz | split; [ exact Rl' | split; [ exact C1 | split; [ exact C2 | ] ] ] ].
    constructor; cbn [l_a l_p l_t l_off]; [ reflexivity | exact Ba2 | exact (proj1 Bt2) | left; reflexivity | exact C3 | exact C4 | exact C5 | intros _; exact (C6 I) | exact C7 | exact C8 | exists g6; split; [ rewrite <- CM.load_eq; exact G6 | exact Z6 ] | ].
    destruct BL as [BL | (E & BL)]; [ left; exact BL | right; split; [ exact (eq_trans Ea2 E) | exact BL ] ].
  - split; [ destruct BL as [BL | (E & _)]; [ left; exact BL | right; exact (proj2 (SQf E)) ] | exact X7 ].
Qed.
End BOX.

(* ---- 6. H ---- *)
Section HOLD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la gmo bco bcc PB BB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis SBB : Genv.find_symbol G BOXM = Some BB.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (k0 : Z) (rs : list (list Z)) (m0 : mem).
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis Ir : In k0 (nth 9 rs []).
Hypothesis gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Hypothesis PBv : Mem.valid_block m0 PB.
Variables GLs GLx : mem -> Prop.
Hypothesis Gss : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr (Ow pool bcc k0) m m' -> GLs m -> GLs m' /\ SQk lp pool k0 m m'.
Hypothesis Gxx : forall F m m', quiet lp PB F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> GLx m -> GLx m' /\ SQk lp pool k0 m m'.
Hypothesis Nat : forall x y z, In (x, y, z) box_xyz -> forall m t0 m' vr a t, 0 <= a <= 5 -> 0 <= t <= Int.max_signed ->
  PRE lp pool la bco PB no so k0 rs x y z m0 GLs True a t m -> MS pool BB k0 m ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_exclamation_box_loop) [] t0 m' vr -> NP lp pool la bco bcc PB no so k0 rs x y z GLx a t m m'.
(* the entry *)
Hypothesis Vk0 : vm_ok G pool m0 k0.
Hypothesis Rn0 : runs G pool m0 k0 BOXS = true.
Hypothesis Bw0 : BW lp pool bco k0 m0.
Hypothesis Gs0 : GLs m0.
Hypothesis Ms0 : forall l, rd_lid m0 pool k0 = Some l -> l_off l = 32 -> MS pool BB k0 m0.
Hypothesis Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m0 pool (j * OSZ + O_CMD) = Some (Vptr b o).
Hypothesis Vm : exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km).
Hypothesis Vk : cam_ok lp PB no so m0.
Lemma not_run : forall id, id <> BOXS -> runs G pool m0 k0 id = false.
Proof.
  intros id N. destruct (runs G pool m0 k0 id) eqn:E; [ | reflexivity ]. destruct (N (LU.runs_inj lp pool m0 k0 _ _ E Rn0)).
Qed.
(* with what the terrain walk asks besides H: the other slots (Hk), and the
   lists (SDk: the only new names are the box's; a box dead afterwards added
   none: action 4 loads nothing) *)
Theorem box_hold : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> LP.holdp G m0 ->
  LP.holdp G m' /\ Hk lp pool la PB no so rs k0 m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v)
    /\ (lbit pool k0 m' \/ forall obj, SurfMore.SM G obj m0 m') /\ (same_scr pool k0 m0 m' /\ ListRel.LSR G k0 m0 m') /\ GLx m'.
Proof.
  intros t m' vr Ev HH. pose proof HH as (_ & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB)).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  assert (Ib : In k0 bk).
  { unfold ring_runs in RB. rewrite (ObjLoop.rings_nth _ _ _ _ Vr 9 ltac:(unfold NLIST; lia)) in RB. injection RB as <-. apply filter_In. exact (conj Ir Rn0). }
  destruct (HB k0 Ib) as (x & y & z & l & I & Rl & PL & SC & BX0). pose proof BX0 as [_ Ba Bt _ _ _ _ _ _ _ _ _].
  destruct (rd_lid_inv _ _ _ _ Rl) as (_ & _ & _ & _ & _ & (_ & Bt2)).
  pose proof (ring_rng pool la m0 rs 9 k0 Vr ltac:(unfold NLIST; lia) Ir) as Hk0.
  destruct (box_core lp H12 Hsq pool la bco bcc PB BB no so Hp Hl Hco Hcc SBB Gl k0 rs Hk0 x y z m0 Vr Ir gv PBv GLs GLx Gss Gxx (Nat x y z I)
    (l_a l) (l_t l) Ba (conj Bt Bt2) Vk0 Rn0 Bw0 Gs0 I l t m' vr Rl eq_refl eq_refl (Ms0 l Rl) PL SC BX0 Ev) as (K & (S & Xs) & C & H9 & Al & Ln).
  split; [ | split; [ exact K | split; [ exact S | split; [ intros w; exact (view_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk (not_run LIDS ltac:(discriminate)) (not_run BUDS ltac:(discriminate)) m' w K C) | exact (conj Al (conj (conj C Xs) Ln)) ] ] ] ].
  exact (hold_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk (not_run LIDS ltac:(discriminate)) (not_run BUDS ltac:(discriminate)) m' K C S (fun _ _ _ => H9) HH).
Qed.
End HOLD.
