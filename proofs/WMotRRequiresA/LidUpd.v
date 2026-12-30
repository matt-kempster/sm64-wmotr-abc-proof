(* ======================================================================= *)
(* LidUpd.v -- one whole real cur_obj_update at a live cannon lid keeps the  *)
(* view half of clause H (LidHold.holdv).                                    *)
(*   lid_tab     the lid's script, word by word (from vm_tab)                *)
(*   Ist         what holds at each word: up to the init nothing happened to *)
(*               the lid (Am); then the init's result, then the loop's (Rend)*)
(*   upd_run     from the entry facts: rd_view after = put v l', upd1, and   *)
(*               holdv is kept.  Covers locked, waiting, opening, removal,   *)
(*               and unlocked at entry (script word 0)                       *)
(* The entry facts are the section's last hypotheses: clauses of ow_core,    *)
(* plus sav_ok, the camera's block (vst), the loader's state Kc, and, for an *)
(* update that starts at the loop, collisionData = the mesh.                 *)
(*   upd_place   the same run keeps LidPlace.lid_at_home (Plc / Pn carry the *)
(*               place, its clock and `still` beside Ist), given what the    *)
(*               load asks of the entry (LD0: lst, the sine table, room)     *)
(*   upd_hold    so the update keeps the whole of H (LidPlace.holdp): the    *)
(*               surfaces by SX (the lists as they are, then the load), the  *)
(*               other lids and the boxes by kp                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FullPool AudioInv RenderAnim SndXc UnloadObj LsContract ObjLoop ObjInv ObjPhase BhvStep PreKeep PostWalk TailRun TailFoot SlotHole EnvSwap FpuFloor FpuValue WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require LoadSm.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm CtrCell CtrObj CtrLocm.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView.
From SM64.Proofs.WMotRRequiresA Require LinkWalk.
From SM64.Proofs.WMotRRequiresA Require ListRel.
From SM64.Proofs.WMotRRequiresA Require TailCalm LidPlace LidMove LidSurf SurfMore SurfSqrt.
From SM64.Proofs Require MarioModel.MtxfBody.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LP := LidPlace.
Module LM := LidMove.

(* ---- 1. the lid's script ---- *)
(* (word, (opcode, next word)) *)
Definition wtab : list (nat * (Z * nat)) :=
  [(0, (0%Z, 1)); (1, (17%Z, 2)); (2, (42%Z, 4)); (4, (45%Z, 5)); (5, (12%Z, 7)); (7, (8%Z, 8)); (8, (12%Z, 10)); (10, (12%Z, 12)); (12, (9%Z, 8))]%nat.
Definition row_b (st : BhvVM.vst) (r : nat * (Z * nat)) : bool :=
  Nat.eqb (v_i st) (fst r)
  && match word_at (v_s st) (v_i st) with
     | Some w => (Z.shiftr w 24 =? fst (snd r)) && (negb (Z.shiftr w 24 =? 17) || (byte2 w =? 1))
     | None => false end
  && match succs st with
     | Some l => forallb (fun x => Pos.eqb (v_s x) LIDS && Nat.eqb (v_i x) (snd (snd r))) l
     | None => false end.
Lemma lid_tab : forallb (fun st => negb (Pos.eqb (v_s st) LIDS) || existsb (row_b st) wtab) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lid_word : forall st w, In st vm_tab -> v_s st = LIDS -> word_at (v_s st) (v_i st) = Some w ->
  exists j, In (v_i st, (Z.shiftr w 24, j)) wtab /\ (Z.shiftr w 24 = 17 -> byte2 w = 1)
    /\ forall l st', succs st = Some l -> In st' l -> v_s st' = LIDS /\ v_i st' = j.
Proof.
  intros st w Hst El Hw. pose proof (proj1 (forallb_forall _ _) lid_tab st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as ((i & op & j) & I & R).
  unfold row_b in R. cbn [fst snd] in R. rewrite Hw in R. apply andb_prop in R as (R & R3). apply andb_prop in R as (R1 & R2).
  apply andb_prop in R2 as (R2 & R4). apply Nat.eqb_eq in R1. apply Z.eqb_eq in R2. exists j. split; [ rewrite R1, R2; exact I | split ].
  - intros E. rewrite E, Z.eqb_refl in R4. cbn [negb orb] in R4. apply Z.eqb_eq. exact R4.
  - intros l0 st' Hl Hin. rewrite Hl in R3. pose proof (proj1 (forallb_forall _ _) R3 st' Hin) as Q. cbv beta in Q.
    apply andb_prop in Q as (Q1 & Q2). split; [ apply Pos.eqb_eq; exact Q1 | apply Nat.eqb_eq; exact Q2 ].
Qed.
Lemma lid_at : forall st, In st vm_tab -> v_s st = LIDS -> In (v_i st) (map fst wtab).
Proof.
  intros st Hst El. pose proof (proj1 (forallb_forall _ _) lid_tab st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as (r & I & R).
  unfold row_b in R. apply andb_prop in R as (R & _). apply andb_prop in R as (R & _). apply Nat.eqb_eq in R. rewrite R. exact (in_map fst _ _ I).
Qed.
Definition adr_b (i : nat) (f : ident) : bool :=
  match nth_error (words LIDS) i with Some (Init_addrof g o) => Pos.eqb g f && Ptrofs.eq o Ptrofs.zero | _ => false end.
Lemma lid_adr : (adr_b 3 LIDM && adr_b 6 OB._bhv_cannon_closed_init && adr_b 9 OB._bhv_cannon_closed_loop
  && adr_b 11 SL._load_object_collision_model)%bool = true.
Proof. vm_compute. reflexivity. Qed.
Lemma adr_of : forall i f g o, adr_b i f = true -> nth_error (words LIDS) i = Some (Init_addrof g o) -> g = f /\ o = Ptrofs.zero.
Proof.
  intros i f g o A E. unfold adr_b in A. rewrite E in A. apply andb_prop in A as (A & B). apply Pos.eqb_eq in A.
  split; [ exact A | ]. pose proof (Ptrofs.eq_spec o Ptrofs.zero) as Q. rewrite B in Q. exact Q.
Qed.
(* the script's OR into oFlags sets none of the bits LidPlace.still forbids *)
Definition or_b (st : BhvVM.vst) : bool :=
  match word_at (v_s st) (v_i st) with
  | Some w => negb (Z.shiftr w 24 =? 17) || Int.eq (Int.and (BX.u16_of w) (Int.repr 2590)) Int.zero
  | None => true end.
Lemma or_tab : forallb (fun st => negb (Pos.eqb (v_s st) LIDS) || or_b st) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lid_or : forall st w, In st vm_tab -> v_s st = LIDS -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = 17 ->
  Int.and (BX.u16_of w) (Int.repr 2590) = Int.zero.
Proof.
  intros st w I Q W O. pose proof (proj1 (forallb_forall _ _) or_tab st I) as T. cbv beta in T. rewrite Q, Pos.eqb_refl in T. cbn [negb orb] in T.
  unfold or_b in T. rewrite W, O in T. change (17 =? 17) with true in T. cbn [negb orb] in T. exact (Int.same_if_eq _ _ T).
Qed.
(* the tail with those bits off: no move, no turn, throwMatrix kept *)
Definition kb_lid (k : Z) : option bool := if existsb (Z.eqb k) [1; 2; 3; 4; 9; 11] then Some false else None.
Lemma mid_lid : PostWalk.mid_ck kb_lid TailFoot.XBx TailFoot.T_gfx = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kb_still : forall f, Int.and f (Int.repr 2590) = Int.zero -> forall k b, kb_lid k = Some b -> TailPe.Bf (Int.sign_ext 16 f) k = b.
Proof.
  intros f H.
  assert (S : Int.and (Int.sign_ext 16 f) (Int.repr 2590) = Int.zero).
  { rewrite <- H. apply Int.same_bits_eq. intros i Hi. rewrite !Int.bits_and by exact Hi. rewrite Int.bits_sign_ext by lia.
    destruct (zlt i 16) as [L | L]; [ reflexivity | ].
    replace (Int.testbit (Int.repr 2590) i) with false; [ rewrite !andb_false_r; reflexivity | ].
    rewrite Int.testbit_repr by exact Hi. symmetry. apply Z.bits_above_log2; [ lia | change (Z.log2 2590) with 11; lia ]. }
  assert (T : forall c, c = Int.and (Int.repr 2590) c -> negb (Int.eq (Int.and (Int.sign_ext 16 f) c) Int.zero) = false).
  { intros c Ec. rewrite Ec, <- Int.and_assoc, S, Int.and_zero_l, Int.eq_true. reflexivity. }
  intros k b K. unfold kb_lid in K. destruct (existsb (Z.eqb k) _) eqn:E; [ | discriminate K ]. injection K as <-.
  apply existsb_exists in E as (j & I & E). apply Z.eqb_eq in E. subst j. unfold TailPe.Bf. apply T. cbn [In] in I.
  repeat (destruct I as [I | I]; [ subst k; vm_compute; reflexivity | ]). destruct I.
Qed.
Lemma dm_lp : (prog_defmap OB.prog) ! OB._bhv_cannon_closed_loop = Some (Gfun (Internal OB.f_bhv_cannon_closed_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ld : (prog_defmap SL.prog) ! SL._load_object_collision_model = Some (Gfun (Internal SL.f_load_object_collision_model)).
Proof. vm_compute. reflexivity. Qed.

(* the script blocks and tables are none of the globals an update writes *)
Lemma scr_nbl : forallb (fun s => negb (existsb (Pos.eqb s) NBL)) (map v_s vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bh3_nbl : forallb (fun s => negb (existsb (Pos.eqb s) NBL)) BH3 = true.
Proof. vm_compute. reflexivity. Qed.
(* the globals written outside the pool *)
Definition KBL : list ident := SndXc.ps_globals ++ upd_ids.
Lemma kbl_nbl : forall x, In x KBL -> In x NBL.
Proof. intros x H. unfold NBL. apply in_or_app. right. apply in_or_app. right. exact H. Qed.

(* ---- the place, slot by slot ---- *)
Section PLC.
Variables (pool : block) (k0 : Z).
Notation oo := (k0 * OSZ).
(* the slot's cells the place reads *)
Definition PRd (d : Z) : Prop := 44 <= d < 56 \/ 80 <= d < 84 \/ 140 <= d < 144 \/ 160 <= d < 172 \/ 208 <= d < 220 \/ 304 <= d < 308 \/ 540 <= d < 604.
(* what the slot's cells D held, they hold *)
Definition KDg (D : Z -> Prop) (m m' : mem) : Prop := forall ch d x, (forall i, d <= i < d + size_chunk ch -> D i) ->
  Mem.load ch m pool (oo + d) = Some x -> Mem.load ch m' pool (oo + d) = Some x.
Lemma kd_fr : forall (D : Z -> Prop) F m m', fr F m m' -> (forall d, D d -> ~ F pool (oo + d)) -> KDg D m m'.
Proof. intros D F m m' R H ch d x W L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi. replace i with (oo + (i - oo)) by lia. apply H, W. lia. Qed.
Lemma kd_un : forall (D : Z -> Prop) (U : reg) m m', Mem.unchanged_on U m m' -> (forall d, D d -> U pool (oo + d)) -> KDg D m m'.
Proof. intros D U m m' R H ch d x W L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact L ]. intros i Hi. replace i with (oo + (i - oo)) by lia. apply H, W. lia. Qed.
Lemma kd_t : forall D a b c, KDg D a b -> KDg D b c -> KDg D a c.
Proof. intros D a b c A B ch d x W L. exact (B ch d x W (A ch d x W L)). Qed.
Lemma kd_ld : forall D m m' ch z x, KDg D m m' -> (forall i, z <= i < z + size_chunk ch -> D (i - oo)) -> Mem.load ch m pool z = Some x -> Mem.load ch m' pool z = Some x.
Proof.
  intros D m m' ch z x K W L. replace z with (oo + (z - oo)) in * by lia. apply (K ch (z - oo) x); [ | exact L ].
  intros i Hi. replace i with (oo + i - oo) by lia. apply W. lia.
Qed.
Ltac kdw H := cbn [size_chunk]; let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; apply H; lia.
Lemma scl_kd : forall D m m' s, KDg D m m' -> (forall d, 44 <= d < 56 -> D d) -> scales pool oo m s -> scales pool oo m' s.
Proof. intros D m m' s K H S j Hj. destruct (S j Hj) as (f & L & B). exists f. split; [ | exact B ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ]. Qed.
Lemma stl_kd : forall D m m', KDg D m m' -> (forall d, 140 <= d < 144 -> D d) -> LP.still m pool oo -> LP.still m' pool oo.
Proof. intros D m m' K H (f & L & B). exists f. split; [ | exact B ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ]. Qed.
Lemma psf_kd : forall D m m' j lo hi, KDg D m m' -> (forall d, 160 + 4 * j <= d < 164 + 4 * j -> D d) -> LP.posf m pool oo j lo hi -> LP.posf m' pool oo j lo hi.
Proof. intros D m m' j lo hi K H (f & L & B). exists f. split; [ | exact B ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ]. Qed.
Lemma psh_kd : forall D m m' r, KDg D m m' -> (forall d, 164 <= d < 168 -> D d) -> LP.posh m pool oo r -> LP.posh m' pool oo r.
Proof. intros D m m' r K H (f & L & B). exists f. split; [ | exact B ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ]. Qed.
Lemma pos_kd : forall D m m' c, KDg D m m' -> (forall d, 160 <= d < 172 -> D d) -> pos_ok pool oo m c -> pos_ok pool oo m' c.
Proof. intros D m m' c K H PO j Hj. destruct (PO j Hj) as (f & L & B). exists f. split; [ | exact B ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ]. Qed.
Lemma pos_f : forall m c j, pos_ok pool oo m c -> 0 <= j < 3 -> LP.posf m pool oo j (c j) (c j + 1).
Proof. intros m c j PO Hj. destruct (PO j Hj) as (f & L & B & _). exists f. auto. Qed.
Lemma mat_kd : forall D m m' B c, KDg D m m' -> (forall d, 540 <= d < 604 -> D d) -> mat m pool (oo + 540) B c -> mat m' pool (oo + 540) B c.
Proof.
  intros D m m' B c K H (M1 & M2 & M3). split; [ | split ].
  - intros i j Hi Hj. destruct (M1 i j Hi Hj) as (f & L & Q). exists f. split; [ | exact Q ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ].
  - intros j Hj. destruct (M2 j Hj) as (f & L & Q). exists f. split; [ | exact Q ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ].
  - intros HB. destruct (M3 HB) as ((U1 & U2 & (g & Lg & Qg)) & U4). split; [ split; [ | split ] | ].
    4: { destruct U4 as (C & Sn & f0 & f2 & g0 & g2 & L1 & L2 & L3 & L4 & Q). exists C, Sn, f0, f2, g0, g2.
      split; [ | split; [ | split; [ | split; [ | exact Q ] ] ] ]; (eapply (kd_ld D m m' _ _ _ K); [ kdw H | eassumption ]). }
    + intros j Hj. destruct (U1 j Hj) as (f & L & Q). exists f. split; [ | exact Q ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ].
    + intros j Hj. destruct (U2 j Hj) as (f & L & Q). exists f. split; [ | exact Q ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ].
    + exists g. split; [ | exact Qg ]. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact Lg ].
Qed.
Lemma ang_kd : forall D m m' c, KDg D m m' -> (forall d, 208 <= d < 212 \/ 216 <= d < 220 -> D d) -> ang_ok pool oo m c -> ang_ok pool oo m' c.
Proof.
  intros D m m' c K H [E | (E & A)]; [ left; exact E | right; split; [ exact E | ] ]. intros i Hi. pose proof (A i Hi) as L.
  apply (kd_ld D m m' _ _ _ K); [ kdw H | exact L ].
Qed.
(* throwMatrix and transform: LidPlace.p_thr *)
Definition Thr (W : (Z -> Z) -> Prop) (m : mem) : Prop := Mem.load Mint32 m pool (oo + 80) = Some (Vint (Int.repr 0))
  \/ exists tb to c, Mem.load Mint32 m pool (oo + 80) = Some (Vptr tb to) /\ W c /\ mat m pool (oo + 540) (c 3) c.
Lemma thr_kd : forall D m m' W, KDg D m m' -> (forall d, 80 <= d < 84 \/ 540 <= d < 604 -> D d) -> Thr W m -> Thr W m'.
Proof.
  intros D m m' W K H [T | (tb & to & c & T & Wc & M1)].
  - left. apply (kd_ld D m m' _ _ _ K); [ kdw H | exact T ].
  - right. exists tb, to, c. split; [ apply (kd_ld D m m' _ _ _ K); [ kdw H | exact T ] | split; [ exact Wc | exact (mat_kd D m m' _ _ K ltac:(intros; apply H; lia) M1) ] ].
Qed.
Lemma nd_kd : forall D m m', KDg D m m' -> (forall d, 304 <= d < 308 -> D d) -> LP.nodoor m pool oo -> LP.nodoor m' pool oo.
Proof. intros D m m' K H (f & L & B). exists f. split; [ exact (K Mint32 304 _ H L) | exact B ]. Qed.
Lemma calm_kd : forall D m m', KDg D m m' -> (forall d, 116 <= d < 118 -> D d) -> LP.calm m pool oo -> LP.calm m' pool oo.
Proof. intros D m m' K H (f & L & B). exists f. split; [ exact (K Mint16signed 116 _ H L) | exact B ]. Qed.
Lemma stf_kd : forall D m m', KDg D m m' -> (forall d, 116 <= d < 118 \/ 140 <= d < 144 \/ 304 <= d < 308 -> D d) ->
  LP.still m pool oo /\ LP.frz m pool oo -> LP.still m' pool oo /\ LP.frz m' pool oo.
Proof.
  intros D m m' K H (A & B & C).
  split; [ | split ]; [ apply (stl_kd D m m' K) | apply (nd_kd D m m' K) | apply (calm_kd D m m' K) ]; try assumption; intros; apply H; lia.
Qed.
(* the place of a lid with home x y z; o = its clock (None once removed) *)
Definition Plcg (x y z : Z) (o : option Z) (m : mem) : Prop :=
  LP.placed m pool oo (LP.lidW x y z) (LP.lidW x y z) /\ scales pool oo m 1 /\ (LP.still m pool oo /\ LP.nodoor m pool oo)
  /\ match o with Some n => LP.prog m pool oo x y n | None => True end.
Lemma plc_kd2 : forall D x y z o m m', KDg D m m' -> (forall d, PRd d -> ~ 140 <= d < 144 -> D d) -> (LP.still m pool oo -> LP.still m' pool oo) ->
  Plcg x y z o m -> Plcg x y z o m'.
Proof.
  intros D x y z o m m' K H St ([(c & Wc & PO & AN) TH] & SC & ST & PG). unfold PRd in H. split; [ constructor | split; [ | split ] ].
  - exists c. split; [ exact Wc | split; [ | apply (ang_kd D m m' _ K); [ intros; apply H; lia | exact AN ] ] ].
    exact (pos_kd D m m' _ K ltac:(intros; apply H; lia) PO).
  - apply (thr_kd D m m' _ K); [ intros; apply H; lia | exact TH ].
  - apply (scl_kd D m m' _ K); [ intros; apply H; lia | exact SC ].
  - split; [ exact (St (proj1 ST)) | apply (nd_kd D m m' K); [ intros; apply H; lia | exact (proj2 ST) ] ].
  - destruct o as [n|]; [ | exact I ]. destruct PG as (P0 & P1).
    split; [ exact (psf_kd D m m' 0 _ _ K ltac:(intros; apply H; lia) P0) | exact (psh_kd D m m' _ K ltac:(intros; apply H; lia) P1) ].
Qed.
Lemma plc_kd : forall x y z o m m', KDg PRd m m' -> Plcg x y z o m -> Plcg x y z o m'.
Proof. intros x y z o m m' K. apply (plc_kd2 PRd _ _ _ _ _ _ K); [ auto | ]. apply (stl_kd PRd m m' K). unfold PRd. intros. lia. Qed.
Lemma plc_none : forall x y z o m, Plcg x y z o m -> Plcg x y z None m.
Proof. intros x y z o m (A & B & C & _). exact (conj A (conj B (conj C I))). Qed.
Lemma plw_kd : forall D W T m m', KDg D m m' -> (forall d, PRd d -> D d) -> LP.placed m pool oo W T -> LP.placed m' pool oo W T.
Proof.
  intros D W T m m' K H [(c & Wc & PO & AN) TH]. unfold PRd in H. constructor.
  - exists c. split; [ exact Wc | split; [ | apply (ang_kd D m m' _ K); [ intros; apply H; lia | exact AN ] ] ].
    exact (pos_kd D m m' _ K ltac:(intros; apply H; lia) PO).
  - apply (thr_kd D m m' _ K); [ intros; apply H; lia | exact TH ].
Qed.
(* a box's cells beside its place *)
Definition PRb (d : Z) : Prop := 140 <= d < 144 \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 228 <= d < 232 \/ 360 <= d < 364 \/ 304 <= d < 308 \/ 116 <= d < 118 \/ 324 <= d < 328.
Lemma cl_kd : forall D m m' a lo hi, KDg D m m' -> (forall d, a <= d < a + 4 -> D d) -> LP.cl m pool (oo + a) lo hi -> LP.cl m' pool (oo + a) lo hi.
Proof. intros D m m' a lo hi K H (f & L & B). exists f. split; [ exact (K Mfloat32 a _ H L) | exact B ]. Qed.
Lemma bst_kd : forall D m m', KDg D m m' -> (forall d, 140 <= d < 144 -> D d) -> LP.bstill m pool oo -> LP.bstill m' pool oo.
Proof. intros D m m' K H (f & L & B). exists f. split; [ exact (K Mint32 140 _ H L) | exact B ]. Qed.
Lemma blv_kd : forall D m m' a, KDg D m m' -> (forall d, 116 <= d < 118 \/ 324 <= d < 328 -> D d) -> LP.blv m pool oo a -> LP.blv m' pool oo a.
Proof.
  intros D m m' a K H [(g & L & B) | (E & p & L & B)]; [ left; exists g | right; split; [ exact E | exists p ] ]; (split; [ | exact B ]).
  - exact (K Mint16signed 116 _ ltac:(cbn [size_chunk]; intros; apply H; lia) L).
  - exact (K Mint32 324 _ ltac:(cbn [size_chunk]; intros; apply H; lia) L).
Qed.
Lemma bxs_kd : forall D m m' y l, KDg D m m' -> (forall d, PRb d -> D d) -> LP.boxs m pool oo y l -> LP.boxs m' pool oo y l.
Proof.
  intros D m m' y l K H [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12]. unfold PRb in H.
  constructor; [ exact A1 | exact A2 | exact A3 | exact A4 | apply (bst_kd D m m' K); [ intros; apply H; lia | exact A5 ] | | | | | | | ].
  - apply (cl_kd D m m' _ _ _ K); [ intros; apply H; lia | exact A6 ].
  - apply (cl_kd D m m' _ _ _ K); [ intros; apply H; lia | exact A7 ].
  - intros E. apply (cl_kd D m m' _ _ _ K); [ intros; apply H; lia | exact (A8 E) ].
  - intros E. destruct (A9 E) as (T & V & Gv). split; [ exact T | split; (apply (cl_kd D m m' _ _ _ K); [ intros; apply H; lia | assumption ]) ].
  - exact (nd_kd D m m' K ltac:(intros; apply H; lia) A10).
  - exact (calm_kd D m m' K ltac:(intros; apply H; lia) A11).
  - exact (blv_kd D m m' _ K ltac:(intros; apply H; lia) A12).
Qed.
End PLC.
Arguments kd_fr {pool k0}.
Arguments kd_un {pool k0}.
Arguments kd_t {pool k0}.
Arguments kd_ld {pool k0}.
Arguments scl_kd {pool k0}.
Arguments stl_kd {pool k0}.
Arguments stf_kd {pool k0}.
Arguments psf_kd {pool k0}.
Arguments psh_kd {pool k0}.
Arguments pos_kd {pool k0}.
Arguments pos_f {pool k0}.
Arguments mat_kd {pool k0}.
Arguments ang_kd {pool k0}.
Arguments thr_kd {pool k0}.
Arguments plc_kd2 {pool k0}.
Arguments plc_kd {pool k0}.
Arguments plc_none {pool k0}.
Arguments plw_kd {pool k0}.
Arguments cl_kd {pool k0}.
Arguments bst_kd {pool k0}.
Arguments bxs_kd {pool k0}.
Arguments nd_kd {pool k0}.
Arguments calm_kd {pool k0}.

(* which script the lists hold (ListRel), and the running slot's own behavior *)
Definition KX (ge : genv) (pool : block) (k : Z) (m m' : mem) : Prop := ListRel.LSR ge k m m'
  /\ forall x, Mem.load Mint32 m pool (k * OSZ + O_BHV) = Some x -> Mem.load Mint32 m' pool (k * OSZ + O_BHV) = Some x.
Lemma kx_refl : forall ge pool k m, KX ge pool k m m.
Proof. intros ge pool k m. split; [ apply ListRel.lsr_refl | intros x L; exact L ]. Qed.
Lemma kx_trans : forall ge pool k a b c, KX ge pool k a b -> KX ge pool k b c -> KX ge pool k a c.
Proof. intros ge pool k a b c (A & A') (B & B'). split; [ exact (ListRel.lsr_trans _ _ _ _ _ A B) | intros x L; exact (B' x (A' x L)) ]. Qed.

Section UPD.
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
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Variable PB : block.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block).
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.

(* the running lid *)
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation Noff := (fun _ : Z => False).
Notation KD := (KDg pool k0).
Notation Plc := (Plcg pool k0).
Notation VM := (BX.vmc G bcc pool oo).
Notation PF := (BX.PfrN lp pool oo bcc).

Lemma Hoo : 0 <= oo /\ oo + 608 <= 4294967295. Proof. exact (slot_num k0 Hk0). Qed.
Lemma Hoc : 0 <= oo <= 145312. Proof. unfold NSLOT, OSZ in *. lia. Qed.
Lemma Nbp : bcc <> pool. Proof. ne Hcc Hp. Qed.
Lemma Nbg : bcc <> bco. Proof. ne Hcc Hco. Qed.
Lemma Npg : pool <> bco. Proof. ne Hp Hco. Qed.

(* ---- 2. frames ---- *)
(* the blocks written besides the pool *)
Definition Kb (b : block) (z : Z) : Prop := PBW PB no so b z \/ LsContract.gblk G KBL b.
Lemma kb_not : forall id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) KBL = false -> ~ Kb b z.
Proof. intros id b z S E [(K & _) | K]; [ exact (Gl _ _ S K) | exact (UnloadObj.gblk_not G KBL id b S E K) ]. Qed.
Lemma kb_in : forall id b z, In id KBL -> Genv.find_symbol G id = Some b -> Kb b z.
Proof. intros id b z I S. right. exists id. split; assumption. Qed.
Lemma kb_pool : forall z, ~ Kb pool z. Proof. intros z. apply (kb_not _ _ z Hp). vm_compute. reflexivity. Qed.
Lemma kb_la : forall z, ~ Kb la z. Proof. intros z. apply (kb_not _ _ z Hl). vm_compute. reflexivity. Qed.
Lemma kb_bco : forall z, ~ Kb bco z. Proof. intros z. apply (kb_not _ _ z Hco). vm_compute. reflexivity. Qed.
Lemma kb_cc : forall z, Kb bcc z. Proof. intros z. apply (kb_in _ _ z (in_or_app _ upd_ids _ (or_intror (or_introl eq_refl))) Hcc). Qed.

(* a step that writes the slot (its ring links aside) and those blocks *)
Definition slt (D : Z -> Prop) : reg := fun b z => b = pool /\ exists d, z = oo + d /\ D d.
Definition Fk : reg := fun b z => slt (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 524 <= d < 528) b z \/ Kb b z.
Lemma fk_kp : forall k m m', fr Fk m m' -> kp (OFF lp pool PB no so Noff k0 k) m m'.
Proof.
  intros k m m' R. apply (kp_fr _ _ _ _ R). intros b z [(-> & j & d & Hj & Hd & -> & Njk & [Nj | []]) | (N & Np)] [(E & d' & E' & D) | K].
  - unfold OSZ in *. lia.
  - exact (kb_pool _ K).
  - subst b. apply N. exact (pool_nbl lp pool Hp).
  - destruct K as [K | (id & I & S)]; [ exact (Np K) | apply N; exists id; exact (conj (kbl_nbl _ I) S) ].
Qed.
Lemma fk_rings : forall m m' rs, fr Fk m m' -> In k0 (nth 9 rs []) -> rings m pool la = Some rs -> rings m' pool la = Some rs.
Proof.
  intros m m' rs R I. apply (rings_fr lp pool la Hp Hl Fk m m' rs k0 I R).
  - intros j i Hj Hi [(_ & d & E & D) | K]; [ unfold OSZ in *; lia | exact (kb_pool _ K) ].
  - intros i [(E & _) | K]; [ exact (Npl lp pool la Hp Hl (eq_sym E)) | exact (kb_la _ K) ].
Qed.

(* a step off the links, the other slots' script words and the globals the lists read *)
Lemma kx_reg : forall (F : reg) m m' rs k, In k (nth 9 rs []) -> fr F m m' -> rings m pool la = Some rs ->
  (forall j i, 0 <= j < NSLOT -> j * OSZ + 96 <= i < j * OSZ + 104 -> ~ F pool i) -> (forall i, ~ F la i) ->
  (forall g b z, g = OLP._gMarioObject \/ In g LinkWalk.bset -> Genv.find_symbol G g = Some b -> ~ F b z) ->
  (forall j i, 0 <= j < NSLOT -> j <> k0 -> j * OSZ + 460 <= i < j * OSZ + 464 \/ j * OSZ + 116 <= i < j * OSZ + 118 -> ~ F pool i) ->
  (forall i, oo + 524 <= i < oo + 528 -> ~ F pool i) -> KX G pool k0 m m'.
Proof.
  intros F m m' rs k I R Rg H1 H2 H3 H4 H5. split.
  - apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
    + intros rs1 R1. pose proof R1 as R2. rewrite Rg in R2. injection R2 as <-. exact (rings_fr lp pool la Hp Hl F m m' rs k I R H1 H2 R1).
    + intros g b x Ig Sg L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. exact (H3 g b i Ig Sg).
    + intros j x Hj Nj L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply (H4 j i Hj Nj). change O_CMD with 460 in Hi. cbn [size_chunk] in Hi. lia.
    + intros j x Hj Nj _ L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply (H4 j i Hj Nj). change O_FLAGS with 116 in Hi. cbn [size_chunk] in Hi. lia.
  - intros x L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply (H5 i). change O_BHV with 524 in Hi. cbn [size_chunk] in Hi. lia.
Qed.
Lemma ls_kbl : forallb (fun g => negb (existsb (Pos.eqb g) KBL)) (OLP._gMarioObject :: LinkWalk.bset) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ls_kb : forall g b z, g = OLP._gMarioObject \/ In g LinkWalk.bset -> Genv.find_symbol G g = Some b -> ~ Kb b z.
Proof.
  intros g b z I S. apply (kb_not g b z S). apply negb_true_iff. refine (proj1 (forallb_forall _ _) ls_kbl g _).
  destruct I as [-> | I]; [ left; reflexivity | right; exact I ].
Qed.
Lemma ls_np : forall g b, g = OLP._gMarioObject \/ In g LinkWalk.bset -> Genv.find_symbol G g = Some b -> b <> pool.
Proof. intros g b I S ->. exact (ls_nb lp g pool I S (pool_nbl lp pool Hp)). Qed.
Lemma fk_kx : forall m m' rs, fr Fk m m' -> In k0 (nth 9 rs []) -> rings m pool la = Some rs -> KX G pool k0 m m'.
Proof.
  intros m m' rs R I Rg. apply (kx_reg Fk m m' rs k0 I R Rg).
  - intros j i Hj Hi [(_ & d & E & D) | K]; [ unfold OSZ in *; lia | exact (kb_pool _ K) ].
  - intros i [(E & _) | K]; [ exact (Npl lp pool la Hp Hl (eq_sym E)) | exact (kb_la _ K) ].
  - intros g b z Ig Sg [(E & _) | K]; [ exact (ls_np g b Ig Sg E) | exact (ls_kb g b z Ig Sg K) ].
  - intros j i Hj Nj Hi [(_ & d & E & D) | K]; [ unfold OSZ in *; lia | exact (kb_pool _ K) ].
  - intros i Hi [(_ & d & E & D) | K]; [ lia | exact (kb_pool _ K) ].
Qed.

(* the entry *)
Variables (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid).
Hypothesis V0 : vst lp pool la gmo PB no so m0 rs k0.
Hypothesis E0 : est lp pool la fl gol m0 rs fs.
Notation Nk k := (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs [])).

Definition rk (m : mem) : Prop :=
  (exists k, kp (OFF lp pool PB no so Noff k0 k) m0 m /\ Nk k)
  /\ (exists rs', rings m pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs []) /\ KX G pool k0 m0 m.
Lemma nk1 : Nk (-1).
Proof. intros i Hi I. pose proof (ring_rng pool la m0 rs i _ (vs_rings _ _ _ _ _ _ _ _ _ _ V0) ltac:(unfold NLIST; lia) I). lia. Qed.
Lemma rk_fr : forall m m', fr Fk m m' -> rk m -> rk m'.
Proof.
  intros m m' R ((k & K & N) & (rs' & R1 & R9 & R4) & X). split; [ | split ].
  - exists k. split; [ exact (kp_trans _ _ _ _ K (fk_kp k _ _ R)) | exact N ].
  - exists rs'. split; [ | split; assumption ]. apply (fk_rings _ _ _ R); [ rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ _ _ V0) | exact R1 ].
  - refine (kx_trans _ _ _ _ _ _ X (fk_kx m m' rs' R _ R1)). rewrite R9. exact (vs_in _ _ _ _ _ _ _ _ _ _ V0).
Qed.
Lemma rk_gl : forall m ch id b z x, rk m -> Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false ->
  Mem.load ch m0 b z = Some x -> Mem.load ch m b z = Some x.
Proof. intros m ch id b z x ((k & K & _) & _) S E L. apply (K _ _ _ _ (fun i _ => off_gl lp pool PB no so Gl _ _ _ _ _ i S E) L). Qed.
Lemma rk_cur : forall m, rk m -> Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0) -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Proof. intros m R L. exact (rk_gl m _ _ _ _ _ R Hco ltac:(vm_compute; reflexivity) L). Qed.

(* what the lid's own cells hold *)
Record Rst (lv : bool) (a p t : Z) (m : mem) : Prop := {
  r_rk : rk m;
  r_at : at_lid pool bco oo m a t;
  r_p : Mem.load Mint32 m pool (oo + 396) = Some (Vint (Int.repr p));
  r_g : exists g, Mem.load Mint16signed m pool (oo + 116) = Some (Vint g)
    /\ (Z.testbit (Int.signed g) 0 = lv /\ (LP.calm m0 pool oo -> Int.and g (Int.repr 48) = Int.zero)) }.
Definition Fr : reg := fun b z => slt (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 524 <= d < 528 /\ ~ 116 <= d < 118 /\ ~ 332 <= d < 336 /\ ~ 340 <= d < 344 /\ ~ 396 <= d < 400) b z \/ Kb b z.
Lemma fr_fk : forall b z, Fr b z -> Fk b z.
Proof. intros b z [(E & d & E1 & D) | K]; [ left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] | right; exact K ]. Qed.
Lemma fr_pool : forall m m' ch d x, fr Fr m m' -> (d, size_chunk ch) = (116, 2) \/ (d, size_chunk ch) = (332, 4) \/ (d, size_chunk ch) = (340, 4) \/ (d, size_chunk ch) = (396, 4) ->
  Mem.load ch m pool (oo + d) = Some x -> Mem.load ch m' pool (oo + d) = Some x.
Proof.
  intros m m' ch d x R Hd L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi [(_ & d' & E & D) | K]; [ | exact (kb_pool _ K) ].
  destruct Hd as [Hd | [Hd | [Hd | Hd]]]; injection Hd as -> Sz; rewrite Sz in Hi; lia.
Qed.
Lemma rst_fr : forall lv a p t m m', fr Fr m m' -> Rst lv a p t m -> Rst lv a p t m'.
Proof.
  intros lv a p t m m' R [K (A1 & A2 & A3) P (g & G1 & G2)]. constructor.
  - apply (rk_fr m); [ | exact K ]. apply (fr_impl _ _ _ _ (fun b z _ => fr_fk b z) R).
  - split; [ | split ]; [ | exact (fr_pool m m' Mint32 332 _ R ltac:(cbn [size_chunk]; auto) A2) | exact (fr_pool m m' Mint32 340 _ R ltac:(cbn [size_chunk]; auto) A3) ].
    apply (fr_keep _ _ _ _ _ _ _ R A1). intros i _ [(E & _) | K1]; [ exact (Npg (eq_sym E)) | exact (kb_bco _ K1) ].
  - exact (fr_pool m m' Mint32 396 _ R ltac:(cbn [size_chunk]; auto) P).
  - exists g. split; [ exact (fr_pool m m' Mint16signed 116 _ R ltac:(cbn [size_chunk]; auto) G1) | exact G2 ].
Qed.

(* the loader's state *)
Definition Kc0 (m : mem) : Prop := exists A a, Kc PB no so bnp bsp bsa bdp bco pool oo A m a.
(* the other globals the loader reads *)
Definition LVX : list ident := ldr ++ [MU._gSineTable; SL._gTimeStopState].
Definition LVI : list ident := [SL._gDynamicSurfacePartition; SL._sSurfaceNodePool; SL._sSurfacePool; SL._gSurfacesAllocated; SL._gCurrentObject; OLP._gObjectPool] ++ LVX.
Definition LV : reg := fun b z => b = PB \/ b = bdp \/ b = bnp \/ b = bsp \/ b = bsa \/ b = bco \/ rng pool oo 4 b z \/ LsContract.gblk G LVX b.
(* Kc, and none of it written since the entry *)
Definition KK (m : mem) : Prop := Kc0 m /\ Mem.unchanged_on LV m0 m.
Lemma gblk_dec : forall ids b, LsContract.gblk G ids b \/ ~ LsContract.gblk G ids b.
Proof.
  induction ids as [| g ids IH]; intros b; [ right; intros (g & [] & _) | ].
  destruct (IH b) as [(h & I & S) | N]; [ left; exists h; exact (conj (or_intror I) S) | ].
  destruct (Genv.find_symbol G g) as [b1|] eqn:S; [ destruct (peq b1 b) as [-> | D] | ].
  - left. exists g. exact (conj (or_introl eq_refl) S).
  - right. intros (h & [<- | I] & S1); [ congruence | exact (N (ex_intro _ h (conj I S1))) ].
  - right. intros (h & [<- | I] & S1); [ congruence | exact (N (ex_intro _ h (conj I S1))) ].
Qed.
Lemma lv_dec : forall b z, LV b z \/ ~ LV b z.
Proof.
  intros b z. unfold LV, rng. destruct (gblk_dec LVX b); [ tauto | ]. destruct (peq b PB); [ tauto | ]. destruct (peq b bdp); [ tauto | ]. destruct (peq b bnp); [ tauto | ].
  destruct (peq b bsp); [ tauto | ]. destruct (peq b bsa); [ tauto | ]. destruct (peq b bco); [ tauto | ]. destruct (peq b pool); [ | tauto ].
  destruct (zle oo z); [ | right; intuition lia ]. destruct (zlt z (oo + 4)); [ tauto | right; intuition lia ].
Qed.
Lemma kk_un : forall (U : reg) m m', Mem.unchanged_on U m m' -> (forall b z, Mem.valid_block m b -> LV b z -> U b z) -> KK m -> KK m'.
Proof.
  intros U m m' R H ((A & a & K) & LU). split; [ | exact (Mem.unchanged_on_trans _ _ _ _ LU (Mem.unchanged_on_implies _ _ _ _ R (fun b z L Vb => H b z Vb L))) ].
  exists A, a. apply (kc_fr PB no so bnp bsp bsa bdp bco pool oo Hoo A (fun b z => ~ LV b z) m m' a K).
  - split; [ exact (Mem.unchanged_on_nextblock _ _ _ R) | ]. apply (Mem.unchanged_on_implies _ _ _ _ R). intros b z (Vb & N) _.
    apply (H b z Vb). destruct (lv_dec b z) as [Y | Y]; [ exact Y | destruct (N Y) ].
  - intros b z _ N. unfold LV in N. tauto.
Qed.
Lemma kk_fr : forall F m m', fr F m m' -> (forall b z, F b z -> ~ LV b z) -> KK m -> KK m'.
Proof. intros F m m' (_ & R) H. apply (kk_un _ _ _ R). intros b z Vb L. split; [ exact Vb | intros K; exact (H b z K L) ]. Qed.
Lemma lv_glob : forall id b z, Genv.find_symbol G id = Some b ->
  existsb (Pos.eqb id) LVI = false -> ~ LV b z.
Proof.
  intros id b z S N. unfold LVI in N. rewrite existsb_app in N. apply orb_false_elim in N as (N & NX). cbn [existsb] in N. repeat (apply orb_false_elim in N as (? & N)).
  assert (Q : forall g b', Genv.find_symbol G g = Some b' -> Pos.eqb id g = false -> b <> b').
  { intros g b' S' E ->. apply Pos.eqb_neq in E. exact (E (Genv.genv_vars_inj G _ _ S S')). }
  unfold LV, rng. intros [E | [E | [E | [E | [E | [E | [(E & _) | E]]]]]]]; [ exact (Gl _ _ S E) | .. | exact (UnloadObj.gblk_not G _ _ _ S NX E) ]; revert E; eapply Q; eassumption.
Qed.
Lemma ps_lv : forall b z, LsContract.gblk G SndXc.ps_globals b -> ~ LV b z.
Proof.
  assert (A : forallb (fun id => negb (existsb (Pos.eqb id) LVI)) SndXc.ps_globals = true) by (vm_compute; reflexivity).
  intros b z (id & I & S). apply (lv_glob id b z S). apply negb_true_iff. exact (proj1 (forallb_forall _ _) A id I).
Qed.

(* the script state *)
Lemma vm_un : forall (U : reg) m m' st, Mem.unchanged_on U m m' -> (forall z, Mem.valid_block m bcc -> U bcc z) ->
  (forall z, Mem.valid_block m pool -> oo + 460 <= z < oo + 500 -> U pool z) -> In st vm_tab -> VM m st -> VM m' st.
Proof.
  intros U m m' st R Hc Hq Hst ((b & S & Lc) & Li & Lk). destruct (BX.st_facts st Hst) as (_ & _ & Hd & _).
  split; [ | split ].
  - exists b. split; [ exact S | ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact Lc ]. intros i _. exact (Hc i (load_valid _ _ _ _ _ Lc)).
  - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact Li ]. intros i Hi. apply Hq; [ exact (load_valid _ _ _ _ _ Li) | ].
    cbn [size_chunk] in Hi. unfold OW.O_SIDX in Hi. lia.
  - intros n f Hn. pose proof (Lk n f Hn) as Q. assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    destruct f as [s0 i0|]; [ destruct Q as (b0 & S0 & L0); exists b0; split; [ exact S0 | ] | destruct Q as (c & L0); exists c ];
      (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact L0 ]; intros i Hi; apply Hq; [ exact (load_valid _ _ _ _ _ L0) | ];
       cbn [size_chunk] in Hi; unfold OW.O_STK in Hi; lia).
Qed.
Lemma vm_fr : forall F m m' st, fr F m m' -> (forall z, ~ F bcc z) -> (forall z, oo + 460 <= z < oo + 500 -> ~ F pool z) ->
  In st vm_tab -> VM m st -> VM m' st.
Proof. intros F m m' st (_ & R) H1 H2. apply (vm_un _ _ _ _ R); [ intros z Vb; exact (conj Vb (H1 z)) | intros z Vb Hz; exact (conj Vb (H2 z Hz)) ]. Qed.

(* ---- 3. up to the init ---- *)
Definition ST : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 348 <= d < 368 \/ 460 <= d < 502 \/ 536 <= d < 540) b z.
Definition STZ : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 348 <= d < 368 \/ 460 <= d < 502) b z.
Definition STY : reg := fun b z => b = bcc \/ slt (fun d => 348 <= d < 368 \/ 460 <= d < 502) b z.   (* oFlags too left alone *)
Lemma sty_stz : forall b z, STY b z -> STZ b z.
Proof. intros b z [E | (E & d & E1 & D)]; [ left; exact E | right; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Definition RAg : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 336 <= d < 344 \/ 348 <= d < 368 \/ 396 <= d < 400 \/ 460 <= d < 502 \/ 536 <= d < 540) b z.
Lemma stz_st : forall b z, STZ b z -> ST b z.
Proof. intros b z [E | (E & d & E1 & D)]; [ left; exact E | right; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma st_ra : forall b z, ST b z -> RAg b z.
Proof. intros b z [E | (E & d & E1 & D)]; [ left; exact E | right; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma st_fr : forall b z, ST b z -> Fr b z.
Proof. intros b z [-> | (E & d & E1 & D)]; [ right; exact (kb_cc _) | left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma ra_fk : forall b z, RAg b z -> Fk b z.
Proof. intros b z [-> | (E & d & E1 & D)]; [ right; exact (kb_cc _) | left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma ra_lv : forall b z, RAg b z -> ~ LV b z.
Proof.
  intros b z [-> | (-> & d & -> & D)]; [ apply (lv_glob _ _ _ Hcc); vm_compute; reflexivity | ].
  unfold LV, rng. intros [E | [E | [E | [E | [E | [E | [(_ & E) | E]]]]]]]; [ exact (Gl _ _ Hp E) | revert E; ne Hp Sdp | revert E; ne Hp Snp | revert E; ne Hp Ssp | revert E; ne Hp Ssa | exact (Npg E) | lia | exact (UnloadObj.gblk_not G LVX _ _ Hp ltac:(vm_compute; reflexivity) E) ].
Qed.
Lemma pf_fy : forall m m', PF m m' -> fr STY m m'.
Proof.
  intros m m' (U & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _. split; [ intros E; exact (N (or_introl E)) | ]. intros (E & H). apply N. right. split; [ exact E | ].
  exists (z - oo). unfold OW.O_CMD, OW.O_STK in H. lia.
Qed.
Lemma pf_fr : forall m m', PF m m' -> fr STZ m m'.
Proof. intros m m' P. exact (fr_impl _ _ _ _ (fun b z _ => sty_stz b z) (pf_fy _ _ P)). Qed.

Definition Am (m : mem) : Prop := fr RAg m0 m /\ Rst (live l) (l_a l) (l_p l) (l_t l) m.
Lemma am_st : forall m m', fr ST m m' -> Am m -> Am m'.
Proof.
  intros m m' R (A & B). split; [ exact (fr_trans _ _ _ _ A (fr_impl _ _ _ _ (fun b z _ => st_ra b z) R)) | ].
  exact (rst_fr _ _ _ _ _ _ (fr_impl _ _ _ _ (fun b z _ => st_fr b z) R) B).
Qed.
Lemma kk_st : forall m m', fr ST m m' -> KK m -> KK m'.
Proof. intros m m' R. apply (kk_fr _ _ _ R). intros b z H. exact (ra_lv b z (st_ra b z H)). Qed.

Lemma gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ S) | exact (es_nb _ _ _ _ _ _ _ _ E0) ]. Qed.
(* the spawn's entry facts hold up to the init *)
Lemma est_ra : forall m, fr RAg m0 m -> est lp pool la fl gol m rs fs /\ rings m pool la = Some rs.
Proof.
  intros m R. pose proof (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) R) as Rk.
  assert (R1 : rings m pool la = Some rs) by exact (fk_rings _ _ _ Rk (vs_in _ _ _ _ _ _ _ _ _ _ V0) (vs_rings _ _ _ _ _ _ _ _ _ _ V0)).
  assert (R2 : rk m) by (apply (rk_fr m0 m Rk); split; [ exists (-1); split; [ intros ch b z x _ L; exact L | exact nk1 ] | split; [ exists rs; split; [ exact (vs_rings _ _ _ _ _ _ _ _ _ _ V0) | auto ] | exact (kx_refl _ _ _ _) ] ]).
  split; [ | exact R1 ]. destruct E0 as [F1 F2 F3 F4 F5 F6 F7]. pose proof (proj2 R) as U. pose proof (gv _ _ Hp) as Vp.
  assert (No : forall id b, Genv.find_symbol G id = Some b -> id <> BS._gCurBhvCommand -> id <> OLP._gObjectPool -> forall z, ~ RAg b z).
  { intros id b S N1 N2 z [E | (E & _)]; subst b; [ exact (N1 (Genv.genv_vars_inj G _ _ S Hcc)) | exact (N2 (Genv.genv_vars_inj G _ _ S Hp)) ]. }
  assert (Po : forall j d i, j * OSZ + d <= i < j * OSZ + d + 4 -> d = 4 \/ d = 8 \/ d = 12 \/ d = 96 \/ d = 100 -> ~ RAg pool i).
  { intros j d i Hi Hd [E | (_ & d' & E & D)]; [ exact (Nbp (eq_sym E)) | unfold OSZ in *; lia ]. }
  constructor.
  - apply (free_keep pool fl _) with (m := m0) (3 := U); [ | | exact F1 ].
    + intros j i Hj Hi. split; [ exact Vp | ]. unfold O_NEXT, O_PREV in Hi. destruct (zlt i (j * OSZ + 100)); [ apply (Po j 96) | apply (Po j 100) ]; lia.
    + intros i. split; [ exact (gv _ _ Hf) | apply (No _ _ Hf); RA.neq ].
  - exact F2.
  - intros b' S. rewrite Hb in S. injection S as <-. refine (gfx_keep pool bpg _ m0 m U _ (F3 bpg Hb)).
    intros b z [(-> & j & Hj & K) | (-> & _)]; [ split; [ exact Vp | ] | split; [ exact (gv _ _ Hb) | apply (No _ _ Hb); RA.neq ] ].
    unfold G_PREV, G_CHILD in K. destruct (zlt z (j * OSZ + 8)); [ apply (Po j 4); lia | destruct (zlt z (j * OSZ + 12)); [ apply (Po j 8) | apply (Po j 12) ]; lia ].
  - apply (rk_gl _ _ _ _ _ _ R2 Hgl); [ vm_compute; reflexivity | exact F4 ].
  - intros s bs i d S I N. destruct (F5 s bs i d S I N) as (x & L & Q). exists x. split; [ | exact Q ].
    apply (rk_gl _ _ _ _ _ _ R2 S); [ | exact L ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) scr_nbl s I).
  - intros Ef. apply (AudioInv.AudioInv_unch G m0 m); [ | exact (F6 Ef) ]. intros b ch z (id & I & S).
    apply (fr_load _ _ _ _ _ _ R (gv _ _ S)). intros i _. assert (Q : forallb (fun x => negb (Pos.eqb x BS._gCurBhvCommand) && negb (Pos.eqb x OLP._gObjectPool)) LsContract.ls_ids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Q id I) as Q1. cbv beta in Q1. apply andb_prop in Q1 as (Q1 & Q2).
    apply negb_true_iff in Q1, Q2. apply Pos.eqb_neq in Q1, Q2. exact (No _ _ S Q1 Q2 i).
  - eapply Ple_trans; [ exact F7 | exact (proj1 R) ].
Qed.

(* ---- 4. the natives ---- *)
Hypothesis Sv : sav_ok lp m0.
Hypothesis Lc : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0).
Hypothesis Rv : rd_view G m0 = Some v.
Hypothesis Hh : holdv v = true.
Hypothesis Rl0 : rd_lid m0 pool k0 = Some l.
Hypothesis Lv : live l = true.
Notation u := (v_unl v).
Notation t0 := (l_t l).
Notation p0 := (l_p l).
(* the init removes the lid *)
Definition rm : bool := (l_off l =? 0) && u.
Definition Rend (m : mem) : Prop :=
  match (if rm then None else lid_next u (l_a l) t0) with
  | Some a' => Rst true a' p0 t0 m
  | None => Rst false 3 p0 t0 m end.

Lemma all_some_in : forall {A} (f : Z -> option A) lk ls k x, all_some (map f lk) = Some ls -> In k lk -> f k = Some x -> In x ls.
Proof.
  intros A f lk. induction lk as [| j lk IH]; intros ls k x H I F; [ destruct I | ]. cbn [map all_some] in H.
  destruct (f j) as [y|] eqn:Fj; [ | discriminate H ]. destruct (all_some (map f lk)) as [r|] eqn:R; [ | discriminate H ]. injection H as <-.
  destruct I as [-> | I]; [ rewrite F in Fj; injection Fj as ->; left; reflexivity | right; exact (IH r k x eq_refl I F) ].
Qed.
Lemma in_lids : In l (v_lids v).
Proof.
  pose proof Rv as R. unfold rd_view in R. rewrite Hp, Hl in R.
  repeat match type of R with match ?A with _ => _ end = Some _ => let Q := fresh "Q" in destruct A eqn:Q; try discriminate R end.
  injection R as <-. cbn [v_lids].
  match goal with Q : ring_runs _ _ _ _ 9 _ = Some ?lk, W : all_some (map (rd_lid _ _) ?lk) = Some ?ls |- In _ ?ls => apply (all_some_in _ lk ls k0 l W); [ | exact Rl0 ];
    unfold ring_runs in Q; rewrite (ObjLoop.rings_nth _ _ _ _ (vs_rings _ _ _ _ _ _ _ _ _ _ V0) 9 ltac:(unfold NLIST; lia)) in Q; injection Q as <- end.
  apply filter_In. split; [ exact (vs_in _ _ _ _ _ _ _ _ _ _ V0) | exact (vs_lid _ _ _ _ _ _ _ _ _ _ V0) ].
Qed.
Lemma clk0 : exists c, clk (l_a l) p0 t0 = Some c.
Proof. exact (lid_clk v l (holdv_lid v l Hh in_lids) Lv). Qed.
Lemma apt0 : l_a l = p0 /\ 0 <= l_a l <= 2 /\ 0 <= p0 <= 2 /\ Int.min_signed <= t0 <= Int.max_signed.
Proof.
  destruct clk0 as (c & C). destruct (rd_lid_inv _ _ _ _ Rl0) as (_ & _ & _ & _ & _ & B). apply clk_cases in C. lia.
Qed.
Lemma rst0 : Rst (live l) (l_a l) p0 t0 m0.
Proof.
  destruct (rd_lid_inv _ _ _ _ Rl0) as (_ & (g & G1 & G2) & A & P & T & _). rewrite CM.load_eq in *. constructor.
  - split; [ exists (-1); split; [ intros ch b z x _ L; exact L | exact nk1 ] | split; [ exists rs; split; [ exact (vs_rings _ _ _ _ _ _ _ _ _ _ V0) | auto ] | exact (kx_refl _ _ _ _) ] ].
  - split; [ exact Lc | split; [ exact A | exact T ] ].
  - exact P.
  - exists g. split; [ exact G1 | split; [ unfold live; rewrite G2; reflexivity | ] ].
    intros (g1 & L1 & Z1). pose proof (eq_trans (eq_sym G1) L1) as X. injection X as X. rewrite X. exact Z1.
Qed.

(* ---- the place ---- *)
(* its clock before and after the loop *)
Definition Cs : option Z := Some (LP.lt_of (l_a l) t0).
Definition Cend : option Z :=
  match (if rm then None else lid_next u (l_a l) t0) with
  | Some a' => let '(a2, _, t2) := tailc a' p0 t0 in Some (LP.lt_of a2 t2)
  | None => None end.
(* what the load asks of the entry: the lists, and outside a time stop the
   sine table and room for the lid's two triangles *)
Definition LD0 : Prop := pool_lay no so /\ exists lo n a, 2908 <= lo <= n /\ n <= NP_CAP /\ 0 <= a <= SP_CAP
  /\ lst G PB no so bnp bsp bna bsa bdp lo m0 n a /\ (tsa G m0 = false -> sine_ok G m0 /\ n + 8 <= NP_CAP /\ a + 2 <= SP_CAP).
(* the entry's place, and what is carried from it *)
Definition E9 (x y z : Z) : Prop := In (x, y, z) cannon_lid_xyz /\ LD0 /\ Plc x y z Cs m0.
Definition Pn (o : option Z) (m : mem) : Prop := forall x y z, E9 x y z -> Plc x y z o m.
Lemma pn_kd : forall o m m', KD PRd m m' -> Pn o m -> Pn o m'.
Proof. intros o m m' K P x y z E. exact (plc_kd _ _ _ _ _ _ K (P x y z E)). Qed.
Lemma pn_none : forall o m m', KD PRd m m' -> Pn o m -> Pn None m'.
Proof. intros o m m' K P x y z E. exact (plc_none _ _ _ _ _ (plc_kd _ _ _ _ _ _ K (P x y z E))). Qed.
(* the surfaces: the loader's state, and what H says of them goes on *)
Definition SD (m : mem) : Prop := (ds G m0 -> ds G m) /\ (forall k, off_box G pool m0 k -> off_box G pool m k) /\ SurfMore.SM G (slot_v pool k0) m0 m.
Definition SXa (m : mem) : Prop := exists lo n a, 2908 <= lo <= n /\ n <= NP_CAP /\ 0 <= a <= SP_CAP /\ lst G PB no so bnp bsp bna bsa bdp lo m n a /\ SD m.
Definition SX (m : mem) : Prop := forall x y z, E9 x y z -> SXa m.
Lemma sxa_fr : forall F m m', apart G PB F -> LD0 -> fr F m m' -> SXa m -> SXa m'.
Proof.
  intros F m m' AX (LY & _) R (lo & n & a & B1 & B2 & B3 & Ls & D1 & D2 & D3). unfold NP_CAP, SP_CAP in *.
  destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp F m m' n a ltac:(lia) B3 AX Ls R) as (L' & Q1 & Q2).
  exists lo, n, a. repeat (split; [ assumption | ]). split; [ intros D; exact (Q1 (D1 D)) | split; [ intros k O; exact (Q2 pool k (D2 k O)) | ] ].
  apply (SurfMore.sm_t _ _ _ _ _ D3). exact (SurfMore.quiet_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) F m m' n a ltac:(lia) B3 AX Ls R _).
Qed.
Lemma sx_fr : forall F m m', apart G PB F -> fr F m m' -> SX m -> SX m'.
Proof. intros F m m' AX R H x y z E. exact (sxa_fr F m m' AX (proj1 (proj2 E)) R (H x y z E)). Qed.
Lemma glob_ap : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ldr = false -> b <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some b.
Proof.
  intros id b S N. split; [ exact (Gl _ _ S) | ]. intros g Ig Sg. rewrite <- (Genv.genv_vars_inj G _ _ Sg S) in N.
  assert (E : existsb (Pos.eqb g) ldr = true) by (apply existsb_exists; exists g; exact (conj Ig (Pos.eqb_refl g))). congruence.
Qed.
Lemma ap_pool : pool <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some pool.
Proof. apply (glob_ap _ _ Hp). vm_compute. reflexivity. Qed.
Lemma ap_cc : bcc <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some bcc.
Proof. apply (glob_ap _ _ Hcc). vm_compute. reflexivity. Qed.
Lemma ap_slt : forall D, apart G PB (slt D).
Proof. intros D b z (-> & _). exact ap_pool. Qed.
Lemma ap_stz : apart G PB STZ.
Proof. intros b z [-> | (-> & _)]; [ exact ap_cc | exact ap_pool ]. Qed.
(* up to the load nothing the loader looks at is written *)
Lemma lv_ap : apart G PB (fun b z => ~ LV b z).
Proof.
  intros b z N. split; [ intros ->; apply N; left; reflexivity | ]. intros g Ig Sg. apply N. unfold LV. do 7 right.
  exists g. split; [ apply in_or_app; left; exact Ig | exact Sg ].
Qed.
Lemma lu_fr : forall m, Mem.unchanged_on LV m0 m -> fr (fun b z => ~ LV b z) m0 m.
Proof.
  intros m LU. split; [ exact (Mem.unchanged_on_nextblock _ _ _ LU) | ]. apply (Mem.unchanged_on_implies _ _ _ _ LU).
  intros b i (_ & N) _. destruct (lv_dec b i) as [Y | Y]; [ exact Y | destruct (N Y) ].
Qed.
Lemma lu_sx : forall m, Mem.unchanged_on LV m0 m -> SX m.
Proof.
  intros m LU x y z E. pose proof E as (_ & LD & _). apply (sxa_fr _ m0 m lv_ap LD (lu_fr m LU)).
  destruct LD as (_ & lo & n & a & B1 & B2 & B3 & Ls & _). exists lo, n, a. repeat (split; [ assumption | ]). split; [ auto | split; [ auto | apply SurfMore.sm_r ] ].
Qed.
Lemma sty_kd : forall m m', fr STY m m' -> KD PRd m m'.
Proof. intros m m' R. apply (kd_fr _ _ _ _ R). intros d D [E | (_ & d' & E & D')]; [ exact (Nbp (eq_sym E)) | unfold PRd in D; lia ]. Qed.

(* collisionData = the mesh *)
Variable BL : block.
Hypothesis SBL : Genv.find_symbol G LIDM = Some BL.
Definition MS (m : mem) : Prop := Mem.load Mint32 m pool (oo + 536) = Some (Vptr BL (Ptrofs.repr 0)).
Definition K3 (m m1 : mem) : Prop := Ple (Mem.nextblock m) (Mem.nextblock m1) /\ (KK m -> KK m1) /\ (forall st, In st vm_tab -> VM m st -> VM m1 st) /\ (MS m -> MS m1).
Lemma k3_fr : forall F m m1, fr F m m1 -> (forall b z, F b z -> ~ LV b z /\ b <> bcc /\ ~ (b = pool /\ oo + 460 <= z < oo + 540)) -> K3 m m1.
Proof.
  intros F m m1 R H. split; [ exact (proj1 R) | ]. split; [ | split ].
  - apply (kk_fr _ _ _ R). intros b z K. exact (proj1 (H b z K)).
  - intros st. apply (vm_fr _ _ _ _ R); [ intros z K; exact (proj1 (proj2 (H _ _ K)) eq_refl) | intros z Hz K; apply (proj2 (proj2 (H _ _ K))); split; [ reflexivity | lia ] ].
  - intros L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi K. cbn [size_chunk] in Hi. apply (proj2 (proj2 (H _ _ K))). split; [ reflexivity | lia ].
Qed.
Lemma k3_t : forall a b c, K3 a b -> K3 b c -> K3 a c.
Proof. intros a b c (A0 & A1 & A2 & A3) (B0 & B1 & B2 & B3). split; [ exact (Ple_trans _ _ _ A0 B0) | ]. split; [ auto | split; [ | auto ] ]. intros st I H. exact (B2 st I (A2 st I H)). Qed.
Lemma pool_lv : forall z, LV pool z -> oo <= z < oo + 4.
Proof.
  intros z [E | [E | [E | [E | [E | [E | [(_ & E) | E]]]]]]]; [ exfalso .. | exact E | destruct (UnloadObj.gblk_not G LVX _ _ Hp ltac:(vm_compute; reflexivity) E) ];
    [ exact (Gl _ _ Hp E) | revert E; ne Hp Sdp | revert E; ne Hp Snp | revert E; ne Hp Ssp | revert E; ne Hp Ssa | exact (Npg E) ].
Qed.
Lemma cc_blk : bcc <> la /\ bcc <> fl /\ bcc <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u bcc /\ ~ LsContract.gblk G SndXc.ps_globals bcc.
Proof.
  split; [ ne Hcc Hl | split; [ ne Hcc Hf | split; [ ne Hcc Hb | split; apply (UnloadObj.gblk_not G _ _ _ Hcc); vm_compute; reflexivity ] ] ].
Qed.
Lemma lv_blk : forall b z, LV b z -> b <> pool -> b <> la /\ b <> fl /\ b <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u b.
Proof.
  assert (S1 : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ([OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] ++ UnloadObj.ws_u) = false ->
     b <> la /\ b <> fl /\ b <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u b).
  { intros id b S N. rewrite existsb_app in N. apply orb_false_elim in N as (N1 & N2). cbn [existsb] in N1.
    apply orb_false_elim in N1 as (A1 & N1). apply orb_false_elim in N1 as (A2 & N1). apply orb_false_elim in N1 as (A3 & _). apply Pos.eqb_neq in A1, A2, A3.
    assert (J : forall g b', Genv.find_symbol G g = Some b' -> id <> g -> b <> b') by (intros g b' S' D ->; exact (D (Genv.genv_vars_inj G _ _ S S'))).
    split; [ exact (J _ _ Hl A1) | split; [ exact (J _ _ Hf A2) | split; [ exact (J _ _ Hb A3) | exact (UnloadObj.gblk_not G _ _ _ S N2) ] ] ]. }
  intros b z [-> | [-> | [-> | [-> | [-> | [-> | [(E & _) | (g & Ig & Sg)]]]]]]] N.
  - split; [ intros E; exact (Gl _ _ Hl (eq_sym E)) | split; [ intros E; exact (Gl _ _ Hf (eq_sym E)) | split; [ intros E; exact (Gl _ _ Hb (eq_sym E)) | intros (g & _ & S); exact (Gl _ _ S eq_refl) ] ] ].
  - apply (S1 _ _ Sdp); vm_compute; reflexivity.
  - apply (S1 _ _ Snp); vm_compute; reflexivity.
  - apply (S1 _ _ Ssp); vm_compute; reflexivity.
  - apply (S1 _ _ Ssa); vm_compute; reflexivity.
  - apply (S1 _ _ Hco); vm_compute; reflexivity.
  - contradiction.
  - apply (S1 _ _ Sg). apply negb_true_iff.
    assert (Q : forallb (fun id => negb (existsb (Pos.eqb id) ([OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] ++ UnloadObj.ws_u))) LVX = true) by (vm_compute; reflexivity).
    exact (proj1 (forallb_forall _ _) Q g Ig).
Qed.
Lemma spr_blk : forall k b z, b <> pool -> b <> la -> b <> fl -> b <> bpg -> ~ LsContract.gblk G UnloadObj.ws_u b -> SPR lp pool la fl bpg k b z.
Proof.
  intros k b z N1 N2 N3 N4 N5. split; [ split | split; [ left; exact N1 | exact N5 ] ].
  - intros [(E & _) | (E & _)]; contradiction.
  - intros [(E & _) | [E | E]]; contradiction.
Qed.
Lemma spr_slot : forall k d, 0 <= k < NSLOT -> k <> k0 -> 0 <= d < 4 \/ 16 <= d < 96 \/ 104 <= d < 608 -> SPR lp pool la fl bpg k pool (oo + d).
Proof.
  intros k d Hk Nk Hd. split; [ split | split ].
  - unfold Gkeep, GCELL, G_PREV, G_CHILD, OSZ. intros [(_ & j & Hj & K) | (K & _)]; [ lia | exact (Npb lp pool bpg Hp Hb K) ].
  - unfold RCELL, O_NEXT, O_PREV, OSZ. intros [(_ & j & Hj & K) | [K | K]]; [ lia | exact (Npl lp pool la Hp Hl K) | exact (Npf lp pool fl Hp Hf K) ].
  - unfold KP, OSZ in *. right. lia.
  - apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
Qed.

Lemma removed_st : forall m m1, Am m -> removed G pool bco oo m m1 -> Rst false 3 p0 t0 m1 /\ K3 m m1 /\ KD PRd m m1.
Proof.
  intros m m1 (RA0 & RS) (mu & co & S & (O1 & O2) & Sep & F & C1 & A1 & F1).
  destruct (est_ra m RA0) as (E & Rg).
  destruct (spawn_un lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs k0 _ mu E Rg S) as (k & Ek & Hk & Nk & (rs' & R & R9 & R4) & U & XS).
  assert (Eco : co = k * OSZ).
  { unfold slot_v in Ek. pose proof (slot_num k Hk) as B. apply (f_equal (fun x => match x with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ek.
    rewrite !Ptrofs.unsigned_repr in Ek by num. exact Ek. }
  subst co. assert (N0 : k <> k0) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ _ _ _ _ _ _ _ V0))).
  assert (Sl : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> (forall y, d <= y < d + size_chunk ch -> ~ 332 <= y < 336 /\ ~ 116 <= y < 118) ->
    Mem.load ch m pool (oo + d) = Some x -> Mem.load ch m1 pool (oo + d) = Some x).
  { intros ch d x D1 D2 D3 L. apply (fr_keep _ _ _ _ _ _ _ F).
    - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i Hi. replace i with (oo + (i - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
    - intros i Hi K. specialize (D3 (i - oo) ltac:(lia)). unfold Rd, rng, OSZ in *. lia. }
  split; [ | split ].
  - constructor.
    + split; [ | split ].
      * exists k. split; [ | exact Nk ]. apply (kp_trans _ m0 m m1); [ exact (fk_kp k _ _ (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) RA0)) | ].
        apply (kp_trans _ m mu m1).
        -- apply (kp_un _ _ _ _ U). intros b z O. apply (off_spr lp pool la fl bpg Hp Hl Hf Hb PB no so k0 k). exact (off_mono lp pool PB no so _ _ k0 k b z (fun _ _ => I) O).
        -- apply (kp_mono _ _ _ _ (fun b z => off_mono lp pool PB no so Noff ownD k0 k b z (fun d (X : False) => match X with end))).
           exact (rd_kp lp pool Hp PB no so k0 k mu m1 Hk0 Hk F).
      * exists rs'. split; [ | split; assumption ].
        apply (rings_fr lp pool la Hp Hl _ mu m1 rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ _ _ V0)) F); [ | | exact R ].
        -- intros j i Hj Hi Q. unfold Rd, rng, OSZ in *. lia.
        -- intros i Q. unfold Rd, rng in Q. pose proof (Npl lp pool la Hp Hl) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence.
      * refine (kx_trans _ _ _ m0 m m1 (proj2 (proj2 (r_rk _ _ _ _ _ RS))) _). split.
        -- refine (ListRel.lsr_trans _ _ _ mu _ (XS k0 N0) (proj1 (kx_reg _ mu m1 rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ _ _ V0)) F R _ _ _ _ _))).
           ++ intros j i Hj Hi Q. unfold Rd, rng, OSZ in *. lia.
           ++ intros i Q. unfold Rd, rng in Q. pose proof (Npl lp pool la Hp Hl) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence.
           ++ intros g b z Ig Sg Q. unfold Rd, rng in Q. pose proof (ls_np g b Ig Sg) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence.
           ++ intros j i Hj Nj Hi Q. unfold Rd, rng, OSZ in *. lia.
           ++ intros i Hi Q. unfold Rd, rng, OSZ in *. lia.
        -- intros x. apply (Sl Mint32 524); [ lia | cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
    + split; [ exact C1 | split; [ exact A1 | ] ].
      apply (Sl Mint32 340); [ lia | cbn [size_chunk]; lia | cbn [size_chunk]; lia | exact (proj2 (proj2 (r_at _ _ _ _ _ RS))) ].
    + apply (Sl Mint32 396); [ lia | cbn [size_chunk]; lia | cbn [size_chunk]; lia | exact (r_p _ _ _ _ _ RS) ].
    + eexists. split; [ exact F1 | split; [ reflexivity | intros _; reflexivity ] ].
  - apply (k3_t m mu m1).
    + pose proof cc_blk as (B1 & B2 & B3 & B4 & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. split; [ | split ].
      * apply (kk_un _ _ _ U). intros b z _ L. destruct (peq b pool) as [-> | N].
        -- pose proof (pool_lv z L).
           replace z with (oo + (z - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
        -- destruct (lv_blk b z L N) as (L1 & L2 & L3 & L4). exact (spr_blk k b z N L1 L2 L3 L4).
      * intros st. apply (vm_un _ _ _ _ U).
        -- intros z _. exact (spr_blk k bcc z Nbp B1 B2 B3 B4).
        -- intros z _ Hz. replace z with (oo + (z - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
      * intros L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i Hi. cbn [size_chunk] in Hi.
        replace i with (oo + (i - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
    + apply (k3_fr _ _ _ F). intros b z Q. assert (E1 : b = pool) by (unfold Rd, rng in Q; tauto). subst b.
      split; [ | split; [ exact (not_eq_sym Nbp) | unfold Rd, rng, OSZ in *; lia ] ].
      intros L. pose proof (pool_lv z L). unfold Rd, rng, OSZ in *. lia.
  - apply (kd_t _ m mu m1).
    + apply (kd_un _ _ _ _ U). intros d D. apply (spr_slot k _ Hk N0). unfold PRd in D. lia.
    + apply (kd_fr _ _ _ _ F). intros d D Q. unfold PRd in D. unfold Rd, rng, OSZ in *. lia.
Qed.

Lemma am_unl : forall m, Am m -> forall mm, fr (Ro pool oo (Qs lp)) m mm -> unl_ok G u mm.
Proof.
  intros m (RA0 & _) mm F. apply (unl_real lp H12 pool PB no so Gl Noff k0 (-1) m0 mm u); [ | exact Sv | eapply view_unl; [ .. | exact Rv ]; eassumption ].
  apply (kp_trans _ m0 m mm); [ exact (fk_kp _ _ _ (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) RA0)) | ].
  apply (kp_mono _ _ _ _ (fun b z => off_mono lp pool PB no so Noff ownR k0 (-1) b z (fun d (X : False) => match X with end))).
  exact (ro_kp lp pool Hp PB no so k0 m mm Hk0 F).
Qed.
Lemma am_sp : forall m, Am m -> forall mx vx m1, mx = m -> Mem.load Mint32 mx bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  spawn G pool oo mx vx m1 -> sp_ok pool bco oo vx m1.
Proof.
  intros m (RA0 & RS) mx vx m1 -> L S. destruct (est_ra m RA0) as (E & Rg).
  destruct (spawn_un lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs k0 _ m1 E Rg S) as (k & -> & Hk & Nk & _ & U & _).
  assert (N : k <> k0) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ _ _ _ _ _ _ _ V0))).
  split.
  - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _.
    destruct (lv_blk bco i ltac:(unfold LV; tauto) (not_eq_sym Npg)) as (L1 & L2 & L3 & L4). exact (spr_blk k bco i (not_eq_sym Npg) L1 L2 L3 L4).
  - exists (k * OSZ). pose proof (slot_num k Hk). split; [ reflexivity | ]. unfold NSLOT, OSZ in *. lia.
Qed.
Lemma init_st : forall m t m1 vr, Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_init) [] t m1 vr ->
  (if u then Rst false 3 p0 t0 m1 else m1 = m) /\ K3 m m1 /\ KD PRd m m1.
Proof.
  intros m t m1 vr A H.
  pose proof (init_run G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) u (fun x => x = m) (am_sp m A) m t m1 vr eq_refl
    (proj1 (r_at _ _ _ _ _ (proj2 A))) (am_unl m A m (fr_refl _ _)) H) as R.
  destruct u; [ exact (removed_st m m1 A R) | subst m1 ]. split; [ reflexivity | split; [ split; [ apply Ple_refl | split; [ exact (fun x => x) | split; [ exact (fun _ _ x => x) | exact (fun x => x) ] ] ] | exact (fun _ _ _ _ L => L) ] ].
Qed.
Lemma ro_k3 : forall m m1, fr (Ro pool oo (Qs lp)) m m1 -> K3 m m1.
Proof.
  intros m m1 F. apply (k3_fr _ _ _ F). intros b z [Q | Q].
  - assert (E1 : b = pool) by (unfold Rl, rng in Q; tauto). subst b.
    split; [ | split; [ exact (not_eq_sym Nbp) | unfold Rl, rng in *; lia ] ].
    intros L. pose proof (pool_lv z L). unfold Rl, rng, OSZ in *. lia.
  - split; [ exact (ps_lv b z Q) | split; [ intros ->; exact (proj2 (proj2 (proj2 (proj2 cc_blk))) Q) | intros (-> & _); exact (pool_ps lp pool Hp Q) ] ].
Qed.
(* the loop's own moves: LidMove.loop_xy, prog_next *)
Lemma loop_pl : forall m t m1 vr a' c, Am m -> clk (l_a l) (l_a l) t0 = Some c -> lid_next u (l_a l) t0 = Some a' -> fr (Ro pool oo (Qs lp)) m m1 ->
  eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t m1 vr ->
  Pn Cs m -> Pn (let '(a2, _, t2) := tailc a' p0 t0 in Some (LP.lt_of a2 t2)) m1.
Proof.
  intros m t m1 vr a' c A C Nx F H P x y z E. pose proof apt0 as (Eap & Ba & _). pose proof (r_at _ _ _ _ _ (proj2 A)) as At.
  destruct (P x y z E) as ([(c0 & Wc & PO & AN) TH] & SC & ST & PG). destruct (LM.lid_rng _ _ _ (proj1 E)) as (Rx & Ry & Rz).
  assert (Cu : l_a l = 2 -> u = true).
  { intros E2. pose proof (holdv_lid v l Hh in_lids) as Ok. unfold lid_ok in Ok. destruct u; [ reflexivity | ]. rewrite E2, Lv in Ok. discriminate Ok. }
  apply clk_cases in C.
  assert (H1 : l_a l = 1 -> 0 <= t0 <= 60) by (intros; lia).
  assert (H2 : l_a l = 2 -> 0 <= t0 < 80).
  { intros E2. assert (t0 <> 80); [ | lia ]. intros E8. rewrite E2, E8, (Cu E2) in Nx. discriminate Nx. }
  cbv beta iota delta [Cs] in PG. pose proof PG as ((f0 & L0 & _) & (f1 & L1 & _)).
  assert (XY : LM.at_xy pool oo m f0 f1).
  { split; [ replace (oo + 160) with (oo + 160 + 4 * 0) by lia; exact L0 | replace (oo + 164) with (oo + 160 + 4 * 1) by lia; exact L1 ]. }
  pose proof (LM.loop_xy G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) u (Qs lp) (q_off lp pool bco Hp Hco)
    (snd_real lp H12 pool bco Hco oo Hoo) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
    m t (l_a l) t0 m1 vr f0 f1 At Ba H1 H2 (fun mm F1 => am_unl m A mm (fr_impl _ _ _ _ (fun b z _ Q => or_introl Q) F1)) XY H) as XY1.
  pose proof (LM.prog_next m m1 pool oo x y u (l_a l) p0 t0 a' f0 f1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros E2; split; [ lia | exact (H2 E2) ]) Ba Nx XY XY1 PG) as Q.
  assert (Bn : let '(a2, _, t2) := tailc a' p0 t0 in 0 <= LP.lt_of a2 t2 <= 80).
  { unfold tailc. destruct (a' =? p0) eqn:Ea; [ | unfold LP.lt_of; destruct (a' =? 2); lia ]. unfold LP.lt_of. destruct (a' =? 2) eqn:E2; [ | lia ].
    apply Z.eqb_eq in Ea, E2. specialize (H2 ltac:(lia)). destruct (t0 <? 1073741823); lia. }
  destruct (tailc a' p0 t0) as ((a2, p2), t2).
  assert (KL : KD (fun d => PRd d /\ ~ 160 <= d < 168) m m1).
  { apply (kd_fr _ _ _ _ F). intros d (D & N) [Q1 | Q1]; [ unfold PRd in D; unfold Rl, rng in Q1; lia | exact (pool_ps lp pool Hp Q1) ]. }
  split; [ constructor | split; [ | split ] ].
  - apply (LM.prog_pos m1 pool oo x y z (LP.lt_of a2 t2) Bn Q).
    + apply (psf_kd _ m m1 2 _ _ KL); [ unfold PRd; intros; lia | ]. pose proof (pos_f _ _ 2 PO ltac:(lia)) as P2. replace (c0 2) with z in P2 by (unfold LP.lidW in Wc; lia). exact P2.
    + destruct AN as [E2 | (_ & AN)]; [ unfold LP.lidW in Wc; lia | ]. intros i Hi. pose proof (AN i Hi) as L.
      apply (kd_ld _ m m1 _ _ _ KL); [ unfold PRd; cbn [size_chunk]; intros; lia | exact L ].
  - apply (thr_kd _ m m1 _ KL); [ unfold PRd; intros; lia | exact TH ].
  - apply (scl_kd _ m m1 _ KL); [ unfold PRd; intros; lia | exact SC ].
  - split; [ apply (stl_kd _ m m1 KL); [ unfold PRd; intros; lia | exact (proj1 ST) ] | apply (nd_kd _ m m1 KL); [ unfold PRd; intros; lia | exact (proj2 ST) ] ].
  - exact Q.
Qed.
Lemma loop_st : forall m t m1 vr, rm = false -> Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t m1 vr ->
  Rend m1 /\ K3 m m1 /\ (Pn Cs m -> Pn Cend m1).
Proof.
  intros m t m1 vr Hrm A H. destruct clk0 as (c & C). pose proof apt0 as (Eap & _). pose proof (proj2 A) as RS.
  rewrite <- Eap in C.
  pose proof (loop_run G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) u (Qs lp) (q_off lp pool bco Hp Hco)
    (snd_real lp H12 pool bco Hco oo Hoo) (fun x => x = m) (am_sp m A)
    (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
    m t (l_a l) t0 c m1 vr eq_refl (r_at _ _ _ _ _ RS) (or_introl C) (am_unl m A) H) as R.
  unfold Rend, Cend. rewrite Hrm. unfold ran in R. cbv iota. destruct (lid_next u (l_a l) t0) as [a'|] eqn:Nx;
    [ | destruct (removed_st m m1 A R) as (R1 & R2 & R3); exact (conj R1 (conj R2 (pn_none _ _ _ R3))) ].
  destruct R as (F & At). split; [ | split; [ exact (ro_k3 m m1 F) | exact (loop_pl m t m1 vr a' c A C Nx F H) ] ]. destruct RS as [K _ P (g & G1 & G2)].
  assert (Nq : forall i, ~ Qs lp pool i) by (intros i Q; exact (pool_ps lp pool Hp Q)).
  constructor.
  - apply (rk_fr m); [ | exact K ]. apply (fr_impl _ _ _ _) with (2 := F). intros b z _ [Q | (id & I & S)].
    + left. split; [ unfold Rl, rng in Q; tauto | exists (z - oo); unfold Rl, rng in Q; lia ].
    + right. right. exists id. split; [ apply in_or_app; left; exact I | exact S ].
  - exact At.
  - apply (fr_keep _ _ _ _ _ _ _ F P). intros i Hi [Q | Q]; [ cbn [size_chunk] in Hi; unfold Rl, rng in Q; lia | exact (Nq _ Q) ].
  - exists g. split; [ | split; [ rewrite (proj1 G2); exact Lv | exact (proj2 G2) ] ]. apply (fr_keep _ _ _ _ _ _ _ F G1). intros i Hi [Q | Q]; [ cbn [size_chunk] in Hi; unfold Rl, rng in Q; lia | exact (Nq _ Q) ].
Qed.

(* ---- 5. the loader ---- *)
Lemma sl_fn : forall id f, (prog_defmap SL.prog) ! id = Some (Gfun (Internal f)) -> is_fn G id f.
Proof. intros id f D. exact (is_fn_of lp _ _ _ (linked12_LO_surface_load lp H12) D). Qed.
Lemma fns_real : fns G.
Proof.
  constructor; try (apply sl_fn; vm_compute; reflexivity).
  apply (is_fn_of lp _ _ _ (linked12_LO_memory lp H12)). vm_compute. reflexivity.
Qed.
Lemma fns2_real : fns2 G.
Proof.
  constructor; try (apply sl_fn; vm_compute; reflexivity).
  - apply (is_fn_of lp _ _ _ (linked12_LO_math lp H12)). vm_compute. reflexivity.
  - apply (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)). vm_compute. reflexivity.
  - apply (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)). vm_compute. reflexivity.
  - apply (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)). vm_compute. reflexivity.
Qed.
Lemma sq_real : forall va m x m', calls G SL._sqrtf va m x m' -> m' = m.
Proof. intros va m x m' (b & fd & t & S & F & H). exact (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t m' x S F H). Qed.

Lemma sqv_real : forall x m w m', FpuValue.sqrt_in x = true -> calls G SL._sqrtf [Vsingle x] m w m' -> w = Vsingle (Float32.sqrt x).
Proof. intros x m w m' I (b & fd & t & S & F & H). exact (SurfSqrt.sqrtf_val lp H12 Hsv b fd x m t w m' I S F H). Qed.

Hypothesis Mh : mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m0.
Lemma rk_next : forall m, rk m -> KK m -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m
  /\ forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b.
Proof.
  intros m R _ N. split.
  - destruct Mh as (b & S & L). exists b. split; [ exact S | ]. intros j x Hj. apply (rk_gl _ _ _ _ _ _ R S); [ vm_compute; reflexivity | exact (L j x Hj) ].
  - intros g b S. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (gv g b S) | exact N ].
Qed.
Lemma rend_fr : forall m m', fr Fr m m' -> Rend m -> Rend m'.
Proof. intros m m' R H. unfold Rend in *. destruct (if rm then _ else _); exact (rst_fr _ _ _ _ _ _ R H). Qed.
Lemma rend_rk : forall m, Rend m -> rk m.
Proof. intros m H. unfold Rend in H. destruct (if rm then _ else _); exact (r_rk _ _ _ _ _ H). Qed.
(* the running lid is at home, by holdp *)
Lemma lid_e9 : LD0 -> LP.holdp G m0 -> exists x y z, E9 x y z.
Proof.
  intros LD (_ & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & _ & HL & _)).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  assert (Ik : In k0 lk).
  { unfold ring_runs in RL. rewrite (ObjLoop.rings_nth _ _ _ _ (vs_rings _ _ _ _ _ _ _ _ _ _ V0) 9 ltac:(unfold NLIST; lia)) in RL. injection RL as <-.
    apply filter_In. exact (conj (vs_in _ _ _ _ _ _ _ _ _ _ V0) (vs_lid _ _ _ _ _ _ _ _ _ _ V0)). }
  destruct (HL k0 Ik) as (x & y & z & l1 & I9 & Rl & PL & (SC & ST & FZ & CM0) & PG). rewrite Rl0 in Rl. injection Rl as <-.
  exists x, y, z. exact (conj I9 (conj LD (conj PL (conj SC (conj (conj ST FZ) (PG Lv)))))).
Qed.
Hypothesis H9 : exists x y z, E9 x y z.
(* what the load writes: of the main pool's block, PBW only *)
Definition Flz : reg := fun b z => PBW PB no so b z \/ b = bdp \/ b = bna \/ b = bsa \/ Sl pool oo b z.
(* the load: SurfLocm.lid_run, from the entry's lst and sine table *)
Lemma load_pl : forall m t m1 vr o, rk m -> mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m -> (forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) ->
  Mem.unchanged_on LV m0 m -> MS m -> eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr -> Pn o m -> (Pn o m1 /\ SX m1) /\ fr Flz m m1.
Proof.
  intros m t m1 vr o R Mm GV LU M H P.
  assert (Go : forall x y z, E9 x y z -> (Plc x y z o m1 /\ SXa m1) /\ fr Flz m m1);
    [ | split; [ split; intros x y z E; apply (proj1 (Go x y z E)) | destruct H9 as (x & y & z & E); exact (proj2 (Go x y z E)) ] ].
  intros x y z E. pose proof (P x y z E) as Pm. pose proof (lu_sx m LU x y z E) as SXm. destruct Pm as (PL & SC & ST & PG).
  pose proof E as (I9 & (LY & LD) & _). destruct (LM.lid_rng _ _ _ I9) as (Rx & Ry & Rz).
  destruct (LP.placed_xf _ _ _ _ (LP.lidW_r x y z) PL) as (c & Wc & XF).
  pose proof (lu_fr m LU) as FX.
  assert (InX : forall g b i, In g LVX -> Genv.find_symbol G g = Some b -> LV b i) by (intros g b i Ig Sg; unfold LV; do 7 right; exists g; exact (conj Ig Sg)).
  assert (TS : tsa G m = tsa G m0).
  { unfold tsa. change surface_load._gTimeStopState with SL._gTimeStopState. destruct (Genv.find_symbol G SL._gTimeStopState) as [bt|] eqn:St; [ | reflexivity ].
    rewrite (fr_load _ _ _ _ _ _ FX (gv _ _ St)); [ reflexivity | ]. intros i _ N. apply N. apply (InX SL._gTimeStopState); [ apply in_or_app; right; right; left; reflexivity | exact St ]. }
  assert (EN : exists lo n a, 0 <= lo /\ ent G PB no so bnp bsp bna bsa bdp bco lo pool oo BL (WMotRLevel.shorts WMotRLevel.lid_init) D_LID 1 m n a c
    /\ (tsa G m = false -> 2908 <= lo <= n /\ n + 8 <= NP_CAP /\ 0 <= a /\ a + 2 <= SP_CAP /\ lst G PB no so bnp bsp bna bsa bdp lo m n a /\ SD m)).
  { assert (Go : exists lo n a, 0 <= lo <= n /\ n + 8 <= NP_CAP /\ 0 <= a /\ a + 2 <= SP_CAP /\ (tsa G m = false -> 2908 <= lo /\ (lst G PB no so bnp bsp bna bsa bdp lo m n a /\ SD m) /\ sine_ok G m)).
    { destruct (tsa G m0) eqn:T0; [ exists 0, 0, 0; unfold NP_CAP, SP_CAP; repeat (split; [ lia | ]); rewrite TS; discriminate | ].
      destruct LD as (lo & n & a & B1 & _ & (B3 & _) & Ls & Rm). destruct (Rm eq_refl) as (Sn & B2 & B4). clear Rm.
      exists lo, n, a. split; [ lia | ]. repeat (split; [ assumption | ]). intros _. split; [ lia | ].
      destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp _ m0 m n a ltac:(unfold NP_CAP in *; lia) ltac:(unfold SP_CAP in *; lia) lv_ap Ls FX) as (L' & Q1 & Q2).
      split; [ refine (conj L' (conj Q1 (conj (Q2 pool) _))); exact (SurfMore.quiet_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) _ m0 m n a ltac:(unfold NP_CAP in *; lia) ltac:(unfold SP_CAP in *; lia) lv_ap Ls FX _) | ].
      apply (sine_keep _ _ _ _ FX); [ | exact Sn ]. intros b i Sb N. apply N. apply (InX MU._gSineTable); [ apply in_or_app; right; left; reflexivity | exact Sb ]. }
    destruct Go as (lo & n & a & B1 & B2 & B3 & B4 & LS). exists lo, n, a. split; [ exact (proj1 B1) | split; [ | intros T; destruct (LS T) as (B5 & (L1 & L3) & _); exact (conj (conj B5 (proj2 B1)) (conj B2 (conj B3 (conj B4 (conj L1 L3))))) ] ]. constructor.
    - exact GV.
    - exact (rk_cur m R Lc).
    - exact M.
    - exact (mesh_dat _ _ _ _ _ Mm SBL (proj2 meshes_s16)).
    - change D_LID with 2. lia.
    - change D_LID with 2. lia.
    - unfold LP.lidW in Wc. split; [ apply cases3; lia | lia ].
    - intros T. destruct (LS T) as (_ & (L1 & _) & L2). exact (conj L1 (conj SC (conj XF L2))). }
  destruct EN as (lo & n & a & Hlo & EN & LS).
  destruct (lid_run G (Hcs lp H12) sq_real sqv_real PB no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Hco Gl lo Hlo fns_real fns2_real pool oo Hp Hoo BL SBL m t m1 vr n a c EN H)
    as [F | (Ts & n' & a' & Ha' & Gr & Bu)].
  - split; [ | apply (fr_impl _ _ _ _) with (2 := F); intros b i _ Q; do 4 right; left; exact Q ].
    split; [ | apply (sxa_fr _ m m1) with (3 := F); [ intros b i [(-> & _) | (-> & _)]; exact ap_pool | exact (conj LY LD) | exact SXm ] ].
    apply (plc_kd _ _ _ _ m m1); [ | exact (P x y z E) ]. apply (kd_fr _ _ _ _ F). intros d D [Q | Q]; unfold PRd in D; unfold rng in Q; lia.
  - split; cycle 1.
    { destruct (LS Ts) as (B1 & B2 & B3 & B4 & _). change (a' <= a + 2) in Ha'. unfold NP_CAP, SP_CAP in *.
      pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
      apply (fr_impl _ _ _ _) with (2 := g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr). intros b i _ [Q | Q]; [ | do 4 right; exact Q ].
      unfold Flz, PBW. unfold Fld, rng in Q. destruct Q as [(Q & _) | [(Q & _) | [(Q & Q1) | [(j & J & Q & Q1) | [(Q & Q1) | (Q & _)]]]]]; auto;
        left; (split; [ exact Q | unfold SI_SPAN; lia ]). }
    split; cycle 1.
    { destruct (LS Ts) as (B1 & B2 & B3 & B4 & Ls & D1 & D2 & D3). change (a' <= a + 2) in Ha'. unfold NP_CAP, SP_CAP in *.
      pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
      assert (NX : forall i, ~ Sl pool oo PB i) by (intros i [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact (Gl _ _ Hp (eq_sym Q))).
      assert (Cy : -20000 <= c 1 <= 20000) by (destruct Wc as (_ & W1 & _); lia).
      destruct Wc as (W0 & _ & W2 & W3 & _).
      assert (Rc : -20000 <= c 0 <= 20000 /\ -20000 <= c 2 <= 20000 /\ 1 <= c 3 <= 2) by lia.
      exists lo, n', a'. split; [ lia | split; [ unfold NP_CAP; lia | split; [ unfold SP_CAP; lia | split; [ exact (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) | split; [ | split ] ] ] ] ].
      - intros D. apply (LidSurf.lid_ds G PB no so bnp bsp bna bsa bdp lo LY Sna Ssa Sdp Gl (Sl pool oo) m m1 n n' a a' _ c NX ltac:(lia) ltac:(lia) Rc Ls Gr x y z I9 W0 W2 W3). exact (D1 D).
      - intros k O. apply (LidSurf.lid_off G PB no so bnp bsp bna bsa bdp lo LY Sna Ssa Sdp Gl (Sl pool oo) m m1 n n' a a' _ c NX ltac:(lia) ltac:(lia) Rc Ls Gr x y z pool k I9 W0 W3). exact (D2 k O).
      - apply (SurfMore.sm_t _ _ _ _ _ D3).
        refine (SurfMore.grew_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) (Sl pool oo) m m1 n n' a a' _ c _ (conj _ _) (conj _ _) Ls Gr _); [ | lia .. | ].
        2: { exact (LoadSm.lid_wr G (Hcs lp H12) sq_real sqv_real PB no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Hco Gl lo Hlo fns_real fns2_real pool oo Hp Hoo BL SBL
               x y z I9 m t m1 vr n n' a a' _ c W0 Cy W2 W3 ltac:(lia) ltac:(lia) ltac:(lia) EN Ls Gr H). }
        intros b i Q. assert (Eb : b = pool) by (destruct Q as [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact Q). subst b. exact ap_pool. }
    destruct Gr as [_ _ F _ _ _ _].
    assert (KL : KD (fun d => PRd d /\ ~ (80 <= d < 84 \/ 540 <= d < 604)) m m1).
    { apply (kd_fr _ _ _ _ F). intros d (D & N) [Q | [[Q | Q] | [Q | Q]]].
      - unfold Fld, rng in Q. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | [(j & _ & Q & _) | [(Q & _) | (Q & _)]]]]];
          [ revert Q; ne Hp Sna | revert Q; ne Hp Ssa | exact (Gl _ _ Hp Q) | exact (Gl _ _ Hp Q) | exact (Gl _ _ Hp Q) | revert Q; ne Hp Sdp ].
      - unfold PRd in D; unfold rng in Q; lia.
      - unfold PRd in D; unfold rng in Q; lia.
      - unfold rng in Q; lia.
      - unfold rng in Q; lia. }
    destruct PL as [(c0 & Wc0 & PO & AN) _]. split; [ constructor | split; [ | split ] ].
    + exists c0. split; [ exact Wc0 | split ].
      * exact (pos_kd _ m m1 _ KL ltac:(unfold PRd; intros; lia) PO).
      * exact (ang_kd _ m m1 _ KL ltac:(unfold PRd; intros; lia) AN).
    + right. destruct Bu as (tb & to & Tb & Mt). exists tb, to, c. exact (conj Tb (conj Wc Mt)).
    + exact (scl_kd _ m m1 _ KL ltac:(unfold PRd; intros; lia) SC).
    + exact (conj (stl_kd _ m m1 KL ltac:(unfold PRd; intros; lia) (proj1 ST)) (nd_kd _ m m1 KL ltac:(unfold PRd; intros; lia) (proj2 ST))).
    + destruct o as [k|]; [ | exact I ]. destruct PG as (P0 & P1).
      split; [ exact (psf_kd _ m m1 0 _ _ KL ltac:(unfold PRd; intros; lia) P0) | exact (psh_kd _ m m1 _ KL ltac:(unfold PRd; intros; lia) P1) ].
Qed.
Lemma load_st : forall m t m1 vr o, Rend m -> KK m -> MS m -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> Pn o m ->
  eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr ->
  (Rend m1 /\ Ple (Mem.nextblock m) (Mem.nextblock m1) /\ forall st, In st vm_tab -> VM m st -> VM m1 st) /\ (Pn o m1 /\ SX m1).
Proof.
  intros m t m1 vr o R K M N HP H. destruct (rk_next m (rend_rk m R) K N) as (Mm & GV). destruct K as (_ & LU).
  destruct (load_pl m t m1 vr o (rend_rk m R) Mm GV LU M H HP) as (KP & F). split; [ | exact KP ].
  assert (Bd : forall q, Kb bdp q) by (intros q; apply (kb_in _ _ q (in_or_app _ upd_ids _ (or_intror (or_intror (or_introl eq_refl)))) Sdp)).
  assert (Bn : forall q, Kb bna q) by (intros q; apply (kb_in _ _ q (in_or_app _ upd_ids _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) Sna)).
  assert (Bs : forall q, Kb bsa q) by (intros q; apply (kb_in _ _ q (in_or_app _ upd_ids _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) Ssa)).
  split; [ | split; [ exact (proj1 F) | ] ].
  - apply (rend_fr m); [ | exact R ]. apply (fr_impl _ _ _ _) with (2 := F). intros b z _ [Q | [-> | [-> | [-> | Q]]]].
    + right. left. exact Q.
    + right. exact (Bd z).
    + right. exact (Bn z).
    + right. exact (Bs z).
    + left. unfold Sl, Sq, SurfTov.Fxf, rng in Q. destruct Q as [[(E & D) | (E & D)] | [(E & D) | (E & D)]]; (split; [ exact E | exists (z - oo); lia ]).
  - intros st. apply (vm_fr _ _ _ _ F).
    + intros z [(E & _) | [E | [E | [E | [[(E & _) | (E & _)] | [(E & _) | (E & _)]]]]]]; [ exact (Gl _ _ Hcc E) | revert E; ne Hcc Sdp | revert E; ne Hcc Sna | revert E; ne Hcc Ssa | exact (Nbp E) .. ].
    + intros z Hz [(E & _) | [E | [E | [E | [[(_ & D) | (_ & D)] | [(_ & D) | (_ & D)]]]]]]; [ exact (Gl _ _ Hp E) | revert E; ne Hp Sdp | revert E; ne Hp Sna | revert E; ne Hp Ssa | lia .. ].
Qed.

(* ---- 6. the script loop ---- *)
Definition Ist (i : nat) (m : mem) : Prop :=
  match i with
  | 0 | 1 | 2 => l_off l = 0%Z /\ Am m /\ KK m
  | 4 | 5 => l_off l = 0%Z /\ Am m /\ KK m /\ MS m
  | 7 | 8 => (if rm then Rst false 3 p0 t0 m else Am m) /\ KK m /\ MS m
  | 10 => Rend m /\ KK m /\ MS m
  | 12 => Rend m /\ SX m
  | _ => False
  end%nat.
Definition Cst (i : nat) : option Z :=
  match i with 0 | 1 | 2 | 4 | 5 => Cs | 7 | 8 => if rm then None else Cs | 10 | 12 => Cend | _ => None end%nat.
Definition INV (st : BhvVM.vst) (m : mem) : Prop := Ist (v_i st) m /\ Ple (Mem.nextblock m0) (Mem.nextblock m) /\ Pn (Cst (v_i st)) m.
Definition INVx (st : BhvVM.vst) (m : mem) : Prop := v_i st = 8%nat /\ Rend m /\ Pn Cend m /\ SX m.
Definition QL (st : BhvVM.vst) : Prop := v_s st = LIDS.
Notation row := (BX.cmd_row_op lp pool oo bcc INV INVx QL).

Lemma stz_fr : forall b z, STZ b z -> Fr b z. Proof. intros b z H. exact (st_fr b z (stz_st b z H)). Qed.
Lemma ms_stz : forall m m', fr STZ m m' -> MS m -> MS m'.
Proof.
  intros m m' R L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi [E | (_ & d & E & D)]; [ exact (Nbp (eq_sym E)) | cbn [size_chunk] in Hi; lia ].
Qed.
Lemma ist_fr : forall i m m', fr STZ m m' -> Ist i m -> Ist i m'.
Proof.
  intros i m m' R H. pose proof (fr_impl _ _ _ _ (fun b z _ => stz_st b z) R) as R1. pose proof (fr_impl _ _ _ _ (fun b z _ => stz_fr b z) R) as R2.
  assert (H78 : (if rm then Rst false 3 p0 t0 m else Am m) -> (if rm then Rst false 3 p0 t0 m' else Am m')) by (destruct rm; [ exact (rst_fr _ _ _ _ _ _ R2) | exact (am_st _ _ R1) ]).
  pose proof (am_st _ _ R1) as HA. pose proof (kk_st _ _ R1) as HK. pose proof (ms_stz _ _ R) as HM. pose proof (rend_fr _ _ R2) as HR. pose proof (sx_fr _ _ _ ap_stz R) as HS.
  do 13 (destruct i as [| i]; [ cbn [Ist] in *; tauto | ]). exact H.
Qed.
Lemma inv_fr : forall st m m', fr STY m m' -> INV st m -> INV st m'.
Proof.
  intros st m m' R (H & N & P). split; [ exact (ist_fr _ _ _ (fr_impl _ _ _ _ (fun b z _ => sty_stz b z) R) H) | ].
  split; [ exact (Ple_trans _ _ _ N (proj1 R)) | exact (pn_kd _ _ _ (sty_kd _ _ R) P) ].
Qed.
Lemma ist_rk : forall i m, Ist i m -> rk m.
Proof.
  intros i m H. assert (HA : Am m -> rk m) by (intros (_ & X); exact (r_rk _ _ _ _ _ X)). pose proof (rend_rk m) as HR.
  assert (H78 : (if rm then Rst false 3 p0 t0 m else Am m) -> rk m) by (destruct rm; [ intros X; exact (r_rk _ _ _ _ _ X) | exact HA ]).
  do 13 (destruct i as [| i]; [ cbn [Ist] in *; tauto | ]). destruct H.
Qed.
Hypothesis Ct : cmdtab_ok G m0.
Lemma inv_bw : forall st m, INV st m -> scr_ok G m /\ cmdtab_ok G m.
Proof.
  intros st m (H & _). apply ist_rk in H. split.
  - intros s bs i d S I N. destruct (es_scr _ _ _ _ _ _ _ _ E0 s bs i d S I N) as (x & L & Q). exists x. split; [ | exact Q ].
    apply (rk_gl _ _ _ _ _ _ H S); [ | exact L ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) scr_nbl s I).
  - destruct Ct as (b & S & L). exists b. split; [ exact S | ]. intros j id Hj. destruct (L j id Hj) as (hb & Sh & Lh). exists hb. split; [ exact Sh | ].
    apply (rk_gl _ _ _ _ _ _ H S); [ vm_compute; reflexivity | exact Lh ].
Qed.
Lemma inv_cur : forall st m, INV st m -> BX.cur bco pool oo m.
Proof. intros st m (H & _). exact (rk_cur m (ist_rk _ _ H) Lc). Qed.
Lemma scr_pool : forall (st : BhvVM.vst) b, In st vm_tab -> Genv.find_symbol G (v_s st) = Some b -> b <> pool.
Proof.
  intros st b I S ->. pose proof (proj1 (forallb_forall _ _) scr_nbl _ (in_map v_s _ _ I)) as Q. cbv beta in Q. apply negb_true_iff in Q.
  rewrite (Genv.genv_vars_inj G _ _ S Hp) in Q. vm_compute in Q. discriminate Q.
Qed.

Ltac tab I := cbn [wtab In] in I; repeat (destruct I as [I | I]; [ try discriminate I | ]); try (destruct I; fail).
Ltac hdl op id f Hid Hhb Hfd Hev :=
  let E := fresh "E" in assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id) by (vm_compute; reflexivity);
  rewrite E in Hid; injection Hid as <-;
  rewrite (BX.fun_bs lp H12 id f ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev; clear E.
Tactic Notation "pre" constr(op) ident(I) ident(SU) := intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev;
  let j := fresh "j" in let B1 := fresh "B1" in destruct (lid_word st w Hst HQ Hw) as (j & I & B1 & SU); try rewrite Ho in I, B1; tab I.

Lemma fr_s : forall ch m d x m', Mem.store ch m pool (oo + d) x = Some m' ->
  (forall i, d <= i < d + size_chunk ch -> 348 <= i < 368 \/ 460 <= i < 502) -> fr STY m m'.
Proof.
  intros ch m d x m' S H. apply (fr_store _ _ _ _ _ _ _ S). intros i Hi. right. split; [ reflexivity | exists (i - oo) ]. split; [ lia | apply H; lia ].
Qed.

(* BEGIN *)
Hypothesis Bh : bhv_at G pool m0 k0.
Hypothesis B3 : bh3_ok G m0.
Lemma ld_vp : forall m b x, Mem.load Mint32 m b 0 = Some x -> Mem.valid_pointer m b 0 = true.
Proof.
  intros m b x L. apply Mem.valid_pointer_nonempty_perm. apply (Mem.perm_implies m b 0 Cur Readable); [ | constructor ].
  apply (proj1 (Mem.load_valid_access _ _ _ _ _ L)). cbn [size_chunk]. lia.
Qed.
Lemma row0 : row 0.
Proof.
  pre 0 I SU. injection I as Ei Ej. subst j. hdl 0 BS._bhv_cmd_begin BS.f_bhv_cmd_begin Hid Hhb Hfd Hev.
  pose proof HI as (HA & Np). rewrite <- Ei in HA. cbn [Ist] in HA. destruct HA as (O & A & K).
  destruct Bh as (id & Iid & b & Sb & L). destruct (bhv_ids_ok id Iid) as (Is & n & Hn).
  destruct (proj1 (inv_bw _ _ HI) id b 0%nat _ Sb Is Hn) as (x & Lx & _).
  assert (L' : Mem.load Mint32 m pool (oo + 524) = Some (Vptr b Ptrofs.zero)).
  { apply (fr_keep _ _ _ _ _ _ _ (proj1 A) L). intros i Hi [E | (_ & d & E & D)]; [ exact (Nbp (eq_sym E)) | cbn [size_chunk] in Hi; unfold O_BHV in Hi; lia ]. }
  destruct (BX.hd_begin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr b Ptrofs.zero Hst HV (inv_cur _ _ HI) Hw Ho L' (ld_vp _ _ _ Lx))
    as (l1 & st' & Hs & Hin & HV' & _ & -> & U); [ | exact Hev | ].
  - intros id3 I3. apply bh3_three in I3. destruct (B3 id3 I3) as (b3 & v3 & S3 & L3 & _). exists b3. split; [ exact S3 | split ].
    + intros ->. exact (bhv_ids_n3 id id3 Iid I3 (Genv.genv_vars_inj G _ _ S3 Sb)).
    + apply (ld_vp m b3 v3). apply (rk_gl _ _ _ _ _ _ (ist_rk _ _ (proj1 HI)) S3); [ | exact L3 ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) bh3_nbl id3 I3).
  - exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
    destruct (SU _ _ Hs Hin) as (_ & Ei'). apply (inv_fr st' m m' (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))). split; [ rewrite Ei'; exact (conj O (conj A K)) | rewrite Ei'; rewrite <- Ei in Np; exact Np ].
Qed.
(* OR_INT(oFlags) *)
Lemma row17 : row 17.
Proof.
  pre 17 I SU. injection I as Ei Ej. subst j. hdl 17 BS._bhv_cmd_or_int BS.f_bhv_cmd_or_int Hid Hhb Hfd Hev.
  destruct (BX.hd_or_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (proj1 (inv_bw _ _ HI)) HV (inv_cur _ _ HI) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & L1 & S1 & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
  destruct (SU _ _ Hs Hin) as (_ & Ei'). rewrite (B1 eq_refl) in S1, L1. replace (oo + 136 + 4 * 1) with (oo + 140) in S1, L1 by lia.
  apply (inv_fr st' m1 m' (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))).
  assert (R1 : fr STZ m m1) by (apply (fr_store _ _ _ _ _ _ _ S1); cbn [size_chunk]; intros i Hi; right; split; [ reflexivity | exists (i - oo); lia ]).
  destruct HI as (HA & Np & HP). rewrite <- Ei in HA, HP. rewrite <- Ei' in *. split; [ apply (ist_fr _ m m1 R1); rewrite Ei'; exact HA | split; [ exact (Ple_trans _ _ _ Np (proj1 R1)) | ] ].
  rewrite Ei'. intros x y z E. apply (plc_kd2 (fun d => PRd d /\ ~ 140 <= d < 144) x y z _ m m1) with (4 := HP x y z E); [ | intros; split; assumption | ].
  - intros ch d v1 W L. rewrite (Mem.load_store_other _ _ _ _ _ _ S1); [ exact L | ]. right. pose proof (size_chunk_pos ch) as Sz. cbn [size_chunk].
    destruct (zle (d + size_chunk ch) 140) as [Q | Q]; [ left; lia | right ]. destruct (zle 144 d) as [Q1 | Q1]; [ lia | exfalso ].
    destruct (W (Z.max d 140) ltac:(lia)) as (_ & N). lia.
  - intros (f0 & L0 & Z0). rewrite L1 in L0. injection L0 as ->. eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S1) | ].
    rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f0), Z0, (Int.and_commut _ (BX.u16_of w)), (lid_or st w Hst HQ Hw Ho). reflexivity.
Qed.
(* LOAD_COLLISION_DATA *)
Lemma row42 : row 42.
Proof.
  pre 42 I SU. injection I as Ei Ej. subst j. hdl 42 BS._bhv_cmd_load_collision_data BS.f_bhv_cmd_load_collision_data Hid Hhb Hfd Hev.
  destruct (BX.hd_load_collision_data lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (proj1 (inv_bw _ _ HI)) HV (inv_cur _ _ HI) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & ta & oa & bt & m1 & At & Sbt & S1 & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
  destruct (SU _ _ Hs Hin) as (_ & Ei'). rewrite HQ, <- Ei in At. pose proof lid_adr as La. rewrite !andb_true_iff in La. destruct La as (((La & _) & _) & _).
  destruct (adr_of 3 _ _ _ La At) as (-> & ->). change (Genv.find_symbol G LIDM = Some bt) in Sbt. rewrite SBL in Sbt. injection Sbt as <-.
  assert (R1 : fr (fun b z => slt (fun d => 536 <= d < 540) b z) m m1).
  { apply (fr_store _ _ _ _ _ _ _ S1). cbn [size_chunk]. intros i Hi. split; [ reflexivity | exists (i - oo); lia ]. }
  assert (R1s : fr ST m m1) by (apply (fr_impl _ _ _ _) with (2 := R1); intros b z _ (E & d & E1 & D); right; split; [ exact E | exists d; split; [ exact E1 | lia ] ]).
  apply (inv_fr st' m1 m' (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))). destruct HI as (HA & Np). rewrite <- Ei in HA. cbn [Ist] in HA. destruct HA as (O & A & K).
  destruct Np as (Np & HP). rewrite <- Ei in HP.
  split; [ rewrite Ei'; cbn [Ist] | split; [ exact (Ple_trans _ _ _ Np (proj1 R1)) | rewrite Ei'; refine (pn_kd _ m m1 _ HP) ] ];
    [ | apply (kd_fr _ _ _ _ R1); intros d D (_ & d' & E & D'); unfold PRd in D; lia ].
  split; [ exact O | split; [ exact (am_st _ _ R1s A) | split; [ exact (kk_st _ _ R1s K) | ] ] ].
  unfold MS. rewrite (Mem.load_store_same _ _ _ _ _ _ S1). reflexivity.
Qed.
(* SET_HOME *)
Lemma row45 : row 45.
Proof.
  pre 45 I SU. injection I as Ei Ej. subst j. hdl 45 BS._bhv_cmd_set_home BS.f_bhv_cmd_set_home Hid Hhb Hfd Hev.
  destruct (BX.hd_set_home lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst HV (inv_cur _ _ HI) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & f1 & f2 & f3 & m1 & m2 & m3 & _ & S1 & _ & S2 & _ & S3 & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
  destruct (SU _ _ Hs Hin) as (_ & Ei').
  replace (oo + 136 + 4 * 55) with (oo + 356) in S1 by lia. replace (oo + 136 + 4 * 56) with (oo + 360) in S2 by lia. replace (oo + 136 + 4 * 57) with (oo + 364) in S3 by lia.
  apply (inv_fr st' m m').
  - apply (fr_trans _ _ _ _ (fr_s _ _ _ _ _ S1 ltac:(cbn [size_chunk]; lia))). apply (fr_trans _ _ _ _ (fr_s _ _ _ _ _ S2 ltac:(cbn [size_chunk]; lia))).
    exact (fr_trans _ _ _ _ (fr_s _ _ _ _ _ S3 ltac:(cbn [size_chunk]; lia)) (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))).
  - destruct HI as (HA & Np). rewrite <- Ei in HA. split; [ rewrite Ei'; exact HA | rewrite Ei'; rewrite <- Ei in Np; exact Np ].
Qed.
(* BEGIN_LOOP, END_LOOP *)
Lemma row8 : row 8.
Proof.
  pre 8 I SU. injection I as Ei Ej. subst j. hdl 8 BS._bhv_cmd_begin_loop BS.f_bhv_cmd_begin_loop Hid Hhb Hfd Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scr_pool bco Npg 8 BS.f_bhv_cmd_begin_loop 0 m st w t m' vr ltac:(unfold BX.ctl_handler; do 6 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (proj1 (inv_bw _ _ HI)) HV (inv_cur _ _ HI) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
  destruct (SU _ _ Hs Hin) as (_ & Ei'). apply (inv_fr st' m m' (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))). destruct HI as (HA & Np). rewrite <- Ei in HA. split; [ rewrite Ei'; exact HA | rewrite Ei'; rewrite <- Ei in Np; exact Np ].
Qed.
Lemma row9 : row 9.
Proof.
  pre 9 I SU. injection I as Ei Ej. subst j. hdl 9 BS._bhv_cmd_end_loop BS.f_bhv_cmd_end_loop Hid Hhb Hfd Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scr_pool bco Npg 9 BS.f_bhv_cmd_end_loop 1 m st w t m' vr ltac:(unfold BX.ctl_handler; do 7 right; left; split; [ reflexivity | split; reflexivity ])
    Hst (proj1 (inv_bw _ _ HI)) HV (inv_cur _ _ HI) Hw Ho Hev) as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exists l1, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split ] ] ].
  - destruct (SU _ _ Hs Hin) as (_ & Ei'). change (INVx st' m'). destruct HI as (HA & _ & HP). rewrite <- Ei in HA, HP. destruct HA as (HA & HS).
    split; [ exact Ei' | split; [ exact (rend_fr m m' (fr_impl _ _ _ _ (fun b z _ => stz_fr b z) (pf_fr _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))) HA) | split; [ exact (pn_kd _ m m' (sty_kd _ _ (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ]))) HP) | exact (sx_fr _ m m' ap_stz (pf_fr _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ])) HS) ] ] ].
  - right. split; [ reflexivity | ]. right. right. left. reflexivity.
Qed.
(* CALL_NATIVE: the init, the loop, the loader *)
Lemma row12 : row 12.
Proof.
  apply (BX.row_call_native lp H12 bco pool oo Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL inv_bw (fun s m m' H U => inv_fr s m m' (pf_fy _ _ ltac:(first [ exact U | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U) ])) H)).
  intros m st w fid bfn fd t m1 vr HI HV Hst HQ Hw Ho Ha Hfs Hff Hev.
  destruct (lid_word st w Hst HQ Hw) as (j & I & _ & SU). rewrite Ho in I. rewrite HQ in Ha.
  pose proof lid_adr as La. rewrite !andb_true_iff in La. destruct La as (((_ & L6) & L9) & L11).
  destruct HI as (HA & Np & HP).
  assert (Go : ((Ist j m1 /\ Ple (Mem.nextblock m) (Mem.nextblock m1)) /\ VM m1 st) /\ Pn (Cst j) m1 -> (forall l1 st', succs st = Some l1 -> In st' l1 -> INV st' m1) /\ VM m1 st).
  { intros (((X & N) & Y) & Z9). split; [ | exact Y ]. intros l1 st' Hs Hin. destruct (SU _ _ Hs Hin) as (_ & E). split; [ rewrite E; exact X | split; [ exact (Ple_trans _ _ _ Np N) | rewrite E; exact Z9 ] ]. }
  apply Go. clear Go SU.
  tab I; injection I as Ei Ej; subst j; rewrite <- Ei in HA, Ha, HP; cbn [Ist Cst Nat.add] in HA, Ha, HP |- *.
  - destruct (adr_of 6 _ _ _ L6 Ha) as (-> & _). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini _ _ Hfs Hff) in Hev.
    destruct HA as (O & A & K & M). destruct (init_st m t m1 vr A Hev) as (R & (Nx & K1 & K2 & K4) & KP).
    split; [ | destruct rm; [ exact (pn_none _ _ _ KP HP) | exact (pn_kd _ _ _ KP HP) ] ]. split; [ split; [ | exact Nx ] | exact (K2 st Hst HV) ]. split; [ | split; [ exact (K1 K) | exact (K4 M) ] ].
    unfold rm. rewrite O. cbn [Z.eqb andb]. destruct u; [ exact R | rewrite R; exact A ].
  - destruct (adr_of 9 _ _ _ L9 Ha) as (-> & _). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_lp _ _ Hfs Hff) in Hev.
    destruct HA as (A & K & M). destruct rm eqn:Erm.
    + assert (E1 : m1 = m) by exact (loop3 G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) m t 3 t0 m1 vr (r_at _ _ _ _ _ A) ltac:(lia) Hev).
      subst m1. split; [ | unfold Cend; rewrite Erm; exact HP ]. split; [ split; [ | apply Ple_refl ] | exact HV ]. split; [ unfold Rend; rewrite Erm; exact A | exact (conj K M) ].
    + destruct (loop_st m t m1 vr Erm A Hev) as (R & (Nx & K1 & K2 & K4) & KP).
      split; [ | exact (KP HP) ]. split; [ split; [ | exact Nx ] | exact (K2 st Hst HV) ]. exact (conj R (conj (K1 K) (K4 M))).
  - destruct (adr_of 11 _ _ _ L11 Ha) as (-> & _). rewrite (sl_fn _ _ dm_ld _ _ Hfs Hff) in Hev.
    destruct HA as (R & K & M). destruct (load_st m t m1 vr _ R K M Np HP Hev) as ((R1 & Nx & V1) & (KP1 & KP2)). exact (conj (conj (conj (conj R1 KP2) Nx) (V1 st Hst HV)) KP1).
Qed.
Lemma rows : forall op, row op.
Proof.
  intros op. destruct (in_dec Z.eq_dec op [0; 17; 42; 45; 8; 9; 12]) as [I | N].
  - cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]];
      [ exact row0 | exact row17 | exact row42 | exact row45 | exact row8 | exact row9 | exact row12 ].
  - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. destruct (lid_word st w Hst HQ Hw) as (j & I & _). rewrite Ho in I.
    cbn [wtab In] in I. cbn [In]. repeat (destruct I as [I | I]; [ injection I as _ E _; rewrite <- E; repeat first [ left; reflexivity | right ] | ]). destruct I.
Qed.
Lemma script : forall le m t le' m' out st, exec_stmt function_entry2 G empty_env le m BX.DLOOP t le' m' out ->
  In st vm_tab -> QL st -> VM m st -> INV st m ->
  out = Out_normal /\ exists st', In st' vm_tab /\ QL st' /\ VM m' st' /\ INVx st' m'.
Proof.
  intros le m t le' m' out st X Hst HQ HV HI.
  destruct (BX.dloop lp bco pool oo Npg bcc Hcc Nbp Nbg bco Npg INV INVx QL
    (fun s l1 s' Is Qs Hs Hin => ltac:(idtac; destruct (BX.succs_word s l1 Hs) as (w & Hw); destruct (lid_word s w Is Qs Hw) as (j & _ & _ & SU); exact (proj1 (SU _ _ Hs Hin))))
    inv_bw rows _ _ _ _ _ _ X st Hst HQ HV HI) as (-> & st' & A & B & C & D & _).
  split; [ reflexivity | exact (ex_intro _ st' (conj A (conj B (conj C D)))) ].
Qed.

(* ---- 7. before and after the script ---- *)
Lemma vo_fr : forall F m m' st, fr F m m' -> (forall z, oo + 460 <= z < oo + 500 -> ~ F pool z) -> In st vm_tab ->
  BX.Vo lp pool oo m st -> BX.Vo lp pool oo m' st.
Proof.
  intros F m m' st R Hq Hst ((b & S & Lb) & Li & Lk). destruct (BX.st_facts st Hst) as (_ & _ & Hd & _).
  split; [ exists b; split; [ exact S | ] | split ].
  - apply (fr_keep _ _ _ _ _ _ _ R Lb). intros i Hi. apply Hq. cbn [size_chunk] in Hi. unfold OW.O_CMD in Hi. lia.
  - apply (fr_keep _ _ _ _ _ _ _ R Li). intros i Hi. apply Hq. cbn [size_chunk] in Hi. unfold OW.O_SIDX in Hi. lia.
  - intros n f Hn. pose proof (Lk n f Hn) as Q. assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    destruct f as [s0 i0|]; [ destruct Q as (b0 & S0 & L0); exists b0; split; [ exact S0 | ] | destruct Q as (c & L0); exists c ];
      (apply (fr_keep _ _ _ _ _ _ _ R L0); intros i Hi; apply Hq; cbn [size_chunk] in Hi; unfold OW.O_STK in Hi; lia).
Qed.
Lemma vp : forall m, rk m -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> Mem.valid_block m pool.
Proof. intros m _ N. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (gv _ _ Hp) | exact N ]. Qed.
Lemma un_fr : forall (H D : Z -> Prop) m m', Mem.unchanged_on (fun b o => ~ (b = pool /\ H (o - oo))) m m' -> (forall i, H i -> D i) -> fr (slt D) m m'.
Proof.
  intros H D m m' U I. split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _ (E & Q). apply N. split; [ exact E | exists (z - oo) ]. split; [ lia | exact (I _ Q) ].
Qed.

Definition PRg : reg := slt (fun d => 336 <= d < 344 \/ 348 <= d < 356 \/ 396 <= d < 400).
Lemma prg_ra : forall b z, PRg b z -> RAg b z.
Proof. intros b z (E & d & E1 & D). right. split; [ exact E | exists d; split; [ exact E1 | lia ] ]. Qed.
Lemma pre_st : forall le m t le' m' out, Am m -> Mem.valid_block m pool ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq BX.COU_PRE Sskip) t le' m' out -> fr PRg m m' /\ Am m'.
Proof.
  intros le m t le' m' out (A & RS) Vm X. pose proof apt0 as (Eap & Ba & Bp & _).
  destruct (PreKeep.pre_walk lp H12 Hsq bco pool k0 bcc (Mem.nextblock m) Hco Hk0 Npg Nbp m _ _ _ _ _ _
    (conj (conj (Ple_refl _) (conj (Mem.unchanged_on_refl _ _) (BX.nvB_refl _ _))) (conj Vm (rk_cur m (r_rk _ _ _ _ _ RS) Lc))) X)
    as (g1 & ((_ & U1 & _) & _ & C1 & _ & (U2 & _ & _)) & T).
  assert (R : fr PRg m m') by (exact (un_fr _ _ _ _ U2 (fun i H => H))).
  split; [ exact R | split; [ exact (fr_trans _ _ _ _ A (fr_impl _ _ _ _ (fun b z _ => prg_ra b z) R)) | ] ].
  destruct RS as [K (A1 & A2 & A3) P (g & G1 & G2)].
  assert (T' : forall off, off = 340 \/ off = 396 -> forall x, Mem.load Mint32 m pool (oo + off) = Some x -> Mem.load Mint32 m' pool (oo + off) = Some x).
  { intros off Ho x L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1).
    - intros i Hi. cbn [size_chunk] in Hi. split; [ | intros (_ & Q); unfold OW.O_CMD in Q; lia ]. exact (not_eq_sym Nbp).
    - destruct T as [T | (a & p & Nap & L1 & L2 & _)].
      + change (Mem.load Mint32 g1 pool (oo + off) = Some x). change (forall off0, In off0 [332; 396; 340] -> Mem.load Mint32 g1 pool (oo + off0) = Mem.load Mint32 m pool (oo + off0)) in T.
        rewrite (T off); [ exact L | cbn [In]; destruct Ho; auto ].
      + exfalso. change (Mem.load Mint32 m pool (oo + 332) = Some (Vint a)) in L1. change (Mem.load Mint32 m pool (oo + 396) = Some (Vint p)) in L2.
        rewrite A2 in L1. rewrite P in L2. injection L1 as <-. injection L2 as <-. apply Nap. rewrite Eap. reflexivity. }
  constructor.
  - exact (rk_fr m m' (fr_impl _ _ _ _ (fun b z _ H => ra_fk b z (prg_ra b z H)) R) K).
  - split; [ exact C1 | split; [ | exact (T' 340 (or_introl eq_refl) _ A3) ] ].
    apply (fr_keep _ _ _ _ _ _ _ R A2). intros i Hi (_ & d & E & D). cbn [size_chunk] in Hi. lia.
  - exact (T' 396 (or_intror eq_refl) _ P).
  - exists g. split; [ | exact G2 ]. apply (fr_keep _ _ _ _ _ _ _ R G1). intros i Hi (_ & d & E & D). cbn [size_chunk] in Hi. lia.
Qed.

(* the tail: TailRun.tail_run without its value half *)
Definition TLg : reg := fun b z => slt (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 524 <= d < 528 /\ ~ 460 <= d < 500) b z \/ Kb b z.
Lemma tl_fk : forall b z, TLg b z -> Fk b z.
Proof. intros b z [(E & d & E1 & D) | K]; [ left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] | right; exact K ]. Qed.
Lemma bit0 : forall g, Z.testbit (Int.signed g) 0 = Int.testbit g 0.
Proof. intros g. rewrite <- (Int.repr_signed g) at 2. symmetry. apply Int.testbit_repr. change Int.zwordsize with 32. lia. Qed.
Lemma bit0_and : forall g g', Int.and g Int.one = Int.and g' Int.one -> Int.testbit g 0 = Int.testbit g' 0.
Proof.
  intros g g' E. apply (f_equal (fun x => Int.testbit x 0)) in E. rewrite !Int.bits_and in E by (change Int.zwordsize with 32; lia).
  change (Int.testbit Int.one 0) with true in E. rewrite !andb_true_r in E. exact E.
Qed.
Lemma xbg_in : forall i, TailRun.HX TailFoot.XBg i -> 0 <= i < 608 /\ ~ 96 <= i < 104 /\ ~ 524 <= i < 528 /\ ~ 460 <= i < 500.
Proof.
  intros i (B & N). split; [ exact B | split; [ | split ]; intros K ].
  - apply (N (96, 108)); [ do 1 right; left; reflexivity | cbn [fst snd]; lia ].
  - apply (N (524, 528)); [ do 5 right; left; reflexivity | cbn [fst snd]; lia ].
  - apply (N (460, 500)); [ do 3 right; left; reflexivity | cbn [fst snd]; lia ].
Qed.
Lemma tail_int : forall a p t, 0 <= a <= 100 -> 0 <= p <= 100 -> Int.min_signed <= t <= Int.max_signed ->
  let '(a', p', t') := tailc a p t in
  a' = a /\ Int.repr p' = (if Int.eq (Int.repr a) (Int.repr p) then Int.repr p else Int.repr a)
  /\ Int.repr t' = (if Int.eq (Int.repr a) (Int.repr p) then (if Int.lt (Int.repr t) (Int.repr OW.TCAP) then Int.add (Int.repr t) Int.one else Int.repr t) else Int.zero)
  /\ 0 <= p' <= 100 /\ Int.min_signed <= t' <= Int.max_signed.
Proof.
  intros a p t Ha Hp0 Ht. unfold tailc. rewrite eq_repr by lia. destruct (a =? p); [ | split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | split; [ lia | num ] ] ] ] ].
  assert (E : Int.lt (Int.repr t) (Int.repr OW.TCAP) = (t <? 1073741823)).
  { unfold Int.lt. rewrite (Int.signed_repr t) by exact Ht. change (Int.signed (Int.repr OW.TCAP)) with 1073741823.
    destruct (zlt t 1073741823) as [Q | Q]; symmetry; [ apply Z.ltb_lt; exact Q | apply Z.ltb_ge; lia ]. }
  rewrite E. split; [ reflexivity | split; [ reflexivity | ] ]. destruct (t <? 1073741823) eqn:Q.
  - apply Z.ltb_lt in Q. split; [ | split; [ lia | num ] ]. rewrite Int.add_signed, Int.signed_repr by exact Ht. reflexivity.
  - split; [ reflexivity | split; [ lia | exact Ht ] ].
Qed.
Lemma tail_st : forall le m t le' m' out lv a p t1, Rst lv a p t1 m -> Mem.valid_block m pool ->
  0 <= a <= 100 -> 0 <= p <= 100 -> Int.min_signed <= t1 <= Int.max_signed ->
  exec_stmt function_entry2 G empty_env le m BX.COU_POST t le' m' out ->
  (fr TLg m m' /\ let '(a', p', t') := tailc a p t1 in Rst lv a' p' t' m') /\ (LP.still m pool oo -> KD PRd m m') /\ (SX m -> SX m').
Proof.
  intros le m t le' m' out lv a p t1 RS Vm Ha Hp0 Ht H. pose proof RS as [K (A1 & A2 & A3) P (g & G1 & G2)].
  assert (HR : PostWalk.R0 bco pool k0 m) by (exact (conj A1 Vm)).
  rewrite PostWalk.post_shape in H.
  apply PreKeep.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.tim_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U1 & _) & R1) & S1); [ | exact HR ].
  apply PreKeep.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.act_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U2 & _) & R2) & S2); [ | exact R1 ].
  apply PreKeep.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
  apply (TailRun.setf_step lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp) in X1 as (-> & f & Lf & Of); [ | exact R2 ].
  apply (PostWalk.sqs_split lp _ _ _ _ _ _ _ _ PostWalk.mids_plain) in H as (? & ? & mB & ? & X1 & H).
  change (PostWalk.sqs PostWalk.MIDs Sskip) with PostWalk.MID in X1.
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ PostWalk.mid_any R2 Of (fun k b (E : None = Some b) => ltac:(discriminate E)) X1) as (UB & R3).
  pose proof (TailCalm.last_calm lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp _ _ _ _ _ _ R3 H) as CC.
  apply (PostWalk.last_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp) in H as (mC & ((U4 & _) & R4 & F4) & Ct4); [ | exact R3 ].
  pose proof (S2 _ _ _ (S1 _ _ _ (conj A2 (conj P A3)))) as AA.
  pose proof (TailRun.apt_un lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ mA mB _ _ _ UB (proj2 R2) (TailRun.xbg_apt lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp) AA) as AB.
  pose proof (TailRun.apt_un lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp PostWalk.LH mB mC _ _ _ U4 (proj2 R3) ltac:(unfold PostWalk.LH; intros; lia) AB) as (C1 & C2 & C3).
  assert (Go : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, H0 i -> 0 <= i < 608 /\ ~ 96 <= i < 104 /\ ~ 524 <= i < 528 /\ ~ 460 <= i < 500) -> fr TLg x y).
  { intros H0 mx my U I. apply (fr_impl _ _ _ _) with (2 := un_fr _ _ _ _ U I). intros b z _ Q. left. exact Q. }
  assert (F1 : fr TLg m m1) by (apply (Go _ _ _ U1); unfold PostWalk.TH; intros; lia).
  assert (F2 : fr TLg m1 mA) by (apply (Go _ _ _ U2); unfold PostWalk.TH; intros; lia).
  assert (F3 : fr TLg mA mB) by exact (Go _ _ _ UB xbg_in).
  assert (F5 : fr TLg mB mC) by (apply (Go _ _ _ U4); unfold PostWalk.LH; intros; lia).
  assert (FC : fr TLg m mC) by exact (fr_trans _ _ _ _ F1 (fr_trans _ _ _ _ F2 (fr_trans _ _ _ _ F3 F5))).
  (* the room counter *)
  assert (FD : fr Kb mC m').
  { destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ apply fr_refl | ]. apply (fr_store _ _ _ _ _ _ _ St). intros q _.
    apply (kb_in id b q); [ | exact S ]. apply in_or_app. right. destruct I as [<- | [<- | []]]; [ do 4 right; left; reflexivity | do 5 right; left; reflexivity ]. }
  (* the live bit, and bits 4 and 5 *)
  assert (G' : exists g', Mem.load Mint16signed mC pool (oo + 116) = Some (Vint g')
    /\ (Z.testbit (Int.signed g') 0 = lv /\ (LP.calm m0 pool oo -> Int.and g' (Int.repr 48) = Int.zero))).
  { assert (GA : Mem.load Mint16signed mA pool (oo + 116) = Some (Vint g)).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | exact G1 ]. }
    assert (GB : Mem.load Mint16signed mB pool (oo + 116) = Some (Vint g)).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UB); [ | exact GA ]. intros i Hi (_ & Q). cbn [size_chunk] in Hi.
      exact (TailRun.xbg_fl lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp (i - oo) ltac:(lia) Q). }
    unfold SlotHole.fb0 in F4. change (oo + OW.O_FLAGS) with (oo + 116) in F4. change (k0 * SlotHole.OW.OSZ) with oo in F4.
    rewrite GB in F4. destruct (Mem.load Mint16signed mC pool (oo + 116)) as [[| g' | | | | ]|] eqn:LC; try discriminate F4.
    assert (F6 : Int.and g' Int.one = Int.and g Int.one) by congruence. exists g'. split; [ reflexivity | split; [ rewrite bit0, (bit0_and _ _ F6), <- bit0; exact (proj1 G2) | ] ].
    intros C. destruct (CC (ex_intro _ g (conj GB (proj2 G2 C)))) as (g2 & L2 & Z2).
    pose proof (fr_keep _ _ _ _ _ _ _ FD LC (fun i _ Q => kb_pool _ Q)) as LC'. change (k0 * OW.OSZ) with oo in L2.
    rewrite LC' in L2. injection L2 as <-. exact Z2. }
  assert (SXt : SX m -> SX m').
  { intros H0. apply (sx_fr (fun b z => slt (fun _ => True) b z) m mC) in H0; [ | exact (ap_slt _) | ].
    2: { assert (Gs : forall (H1 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H1 (o - oo))) x y -> fr (slt (fun _ => True)) x y) by (intros H1 mx my U; exact (un_fr _ _ _ _ U (fun _ _ => I))).
      exact (fr_trans _ _ _ _ (Gs _ _ _ U1) (fr_trans _ _ _ _ (Gs _ _ _ U2) (fr_trans _ _ _ _ (Gs _ _ _ UB) (Gs _ _ _ U4)))). }
    destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ exact H0 | ].
    apply (sx_fr (fun b' _ => b' = b) mC m'); [ | eapply fr_store; [ exact St | intros; reflexivity ] | exact H0 ].
    intros b' _ ->. apply (glob_ap id b S). destruct I as [<- | [<- | []]]; vm_compute; reflexivity. }
  split; [ | split; [ | exact SXt ] ]; cycle 1.
  { intros (f0 & L0 & Z0).
    assert (LA : Mem.load Mint32 mA pool (oo + 140) = Some (Vint f0)).
    { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i Hi (_ & Q); cbn [size_chunk] in Hi; unfold PostWalk.TH in Q; lia | exact L0 ]. }
    rewrite LA in Lf. injection Lf as <-.
    destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ mid_lid R2 Of (kb_still f0 Z0) X1) as (UL & _).
    assert (Gk : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, PRd i -> ~ H0 i) -> KD PRd x y).
    { intros H0 mx my U N. apply (kd_un _ _ _ _ U). intros d D (_ & Q). replace (oo + d - oo) with d in Q by lia. exact (N d D Q). }
    apply (kd_t _ m m1 m'); [ apply (Gk _ _ _ U1); unfold PostWalk.TH, PRd; intros; lia | ].
    apply (kd_t _ m1 mA m'); [ apply (Gk _ _ _ U2); unfold PostWalk.TH, PRd; intros; lia | ].
    apply (kd_t _ mA mB m').
    { apply (Gk _ _ _ UL). intros i D (_ & N). pose proof (N (44, 608) (or_intror (or_introl eq_refl))) as N1. cbn [fst snd] in N1. unfold PRd in D. lia. }
    apply (kd_t _ mB mC m'); [ apply (Gk _ _ _ U4); unfold PostWalk.LH, PRd; intros; lia | ].
    apply (kd_fr _ _ _ _ FD). intros d _ Q. exact (kb_pool _ Q). }
  split; [ exact (fr_trans _ _ _ _ FC (fr_impl _ _ _ _ (fun b z _ Q => or_intror Q) FD)) | ].
  pose proof (tail_int a p t1 Ha Hp0 Ht) as TI. destruct (tailc a p t1) as ((a', p'), t'). destruct TI as (-> & E1 & E2 & _).
  apply (rst_fr _ _ _ _ mC m' (fr_impl _ _ _ _ (fun b z _ Q => or_intror Q) FD)). constructor.
  - exact (rk_fr m mC (fr_impl _ _ _ _ (fun b z _ => tl_fk b z) FC) K).
  - split; [ exact (proj1 R4) | split; [ exact C1 | rewrite E2; exact C3 ] ].
  - rewrite E1. exact C2.
  - exact G'.
Qed.

(* ---- 8. the whole update ---- *)
Hypothesis Vk : vm_ok G pool m0 k0.
Hypothesis Kk : Kc0 m0.
Hypothesis M0 : l_off l = 32 -> MS m0.

Lemma start_st : exists st, In st vm_tab /\ QL st /\ BX.Vo lp pool oo m0 st /\ l_off l = 4 * Z.of_nat (v_i st) /\ (v_i st = 0 \/ v_i st = 8)%nat.
Proof.
  destruct (BX.vm_ok_Vo lp pool oo m0 k0 eq_refl Vk) as (st & Hst & HV). exists st. pose proof HV as ((b & S & Lb) & _).
  destruct (rd_lid_inv _ _ _ _ Rl0) as ((b' & w & C1 & C2) & _). rewrite CM.load_eq in C1.
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in Lb.
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b' w)) in C1. rewrite Lb in C1. injection C1 as <- <-.
  assert (Q : QL st).
  { pose proof (vs_lid _ _ _ _ _ _ _ _ _ _ V0) as R. unfold runs, ld32 in R. rewrite CM.load_eq in R.
    change (oo + O_CMD) with (oo + 460) in R. rewrite Lb in R. unfold sym_is in R. destruct (Genv.find_symbol G LIDS) as [bl|] eqn:SL0; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst bl. exact (Genv.genv_vars_inj G _ _ S SL0). }
  pose proof (lid_at st Hst Q) as I.
  assert (B : (v_i st <= 12)%nat) by (cbn [wtab map fst In] in I; repeat (destruct I as [I | I]; [ rewrite <- I; lia | ]); destruct I).
  assert (O : l_off l = 4 * Z.of_nat (v_i st)) by (rewrite C2; apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  split; [ exact Hst | split; [ exact Q | split; [ exact HV | split; [ exact O | ] ] ] ].
  destruct (holdv_at v l Hh in_lids) as [E | E]; lia.
Qed.

Lemma upd_both : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  (exists l', rd_lid m' pool k0 = Some l' /\ rd_view G m' = Some (put v l') /\ upd1 u l l' /\ holdv (put v l') = true) /\ Pn Cend m' /\ rk m' /\ runs G pool m' k0 LIDS = true /\ SX m' /\ (LP.calm m0 pool oo -> LP.calm m' pool oo).
Proof.
  intros t m' vr H. destruct start_st as (st & Hst & HQ & HV & O & I8). destruct BX.cou_nofv as (N1 & N2 & N3).
  inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [BS.f_cur_obj_update fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m0 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (HnF : ~ Mem.valid_block m0 bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  assert (FA : fr (fun _ _ => False) m0 mA) by (eapply fr_alloc; exact HA).
  assert (Am0 : Am mA) by (split; [ exact (fr_impl _ _ _ _ (fun b z _ F => False_ind _ F) FA) | exact (rst_fr _ _ _ _ _ _ (fr_impl _ _ _ _ (fun b z _ F => False_ind _ F) FA) rst0) ]).
  assert (PA : Pn Cs mA) by (intros x y z E; apply (plc_kd _ _ _ _ m0 mA); [ exact (kd_fr _ _ _ _ FA (fun _ _ F => F)) | exact (proj2 (proj2 E)) ]).
  assert (KA : KK mA) by exact (kk_fr _ _ _ FA (fun b z F => False_ind _ F) (conj Kk (Mem.unchanged_on_refl _ _))).
  pose proof (vo_fr _ _ _ _ FA (fun z _ F => F) Hst HV) as VA.
  assert (MA : l_off l = 32 -> MS mA) by (intros E; exact (fr_keep _ _ _ _ _ _ _ FA (M0 E) (fun _ _ F => F))).
  pose proof (vp mA (r_rk _ _ _ _ _ (proj2 Am0)) (proj1 FA)) as VPA.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into X end.
  rewrite BX.cou_split in X.
  apply ObjLoop.app_seq_inv in X as [(q1 & qe1 & qm1 & q2 & XP & XR) | ((q1 & XP) & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ XP BX.cou_plain)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := PreKeep.pre_nofv) in XP.
  destruct (pre_st _ _ _ _ _ _ Am0 VPA XP) as (F1 & A1).
  pose proof (kk_fr _ _ _ F1 (fun b z Q => ra_lv b z (prg_ra b z Q)) KA) as K1.
  assert (V1 : BX.Vo lp pool oo qm1 st) by (apply (vo_fr _ _ _ _ F1); [ intros z Hz (_ & d & E & D); lia | exact Hst | exact VA ]).
  assert (M1 : l_off l = 32 -> MS qm1).
  { intros E. apply (fr_keep _ _ _ _ _ _ _ F1 (MA E)). intros i Hi (_ & d & E1 & D). cbn [size_chunk] in Hi. lia. }
  pose proof (Ple_trans _ _ _ (proj1 FA) (proj1 F1)) as P1.
  assert (I1 : INV st qm1).
  { assert (PQ : Pn Cs qm1).
    { apply (pn_kd _ mA qm1); [ | exact PA ]. apply (kd_fr _ _ _ _ F1). intros d D (_ & d' & E & D'). unfold PRd in D. lia. }
    split; [ | split; [ exact P1 | destruct I8 as [E | E]; rewrite E in O |- *; cbn [Cst]; [ exact PQ | ];
      change (4 * Z.of_nat 8) with 32 in O; unfold rm; rewrite O; exact PQ ] ]. destruct I8 as [E | E]; rewrite E in O |- *; cbn [Ist].
    - exact (conj O (conj A1 K1)).
    - change (4 * Z.of_nat 8) with 32 in O. unfold rm. rewrite O. cbn [Z.eqb andb]. exact (conj A1 (conj K1 (M1 O))). }
  apply RA.seq_inv in XR as [(r1 & re1 & rm1 & r2 & Y1 & Y2) | (Y1 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y1 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N1) in Y1.
  destruct (BX.copyin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st Y1 (inv_cur _ _ I1) V1 Hst) as (_ & HVc & Uc).
  pose proof (inv_fr _ _ _ (pf_fy _ _ ltac:(first [ exact Uc | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ Uc) ])) I1) as I2.
  assert (Lp : forall le mx tx le' mz out, exec_stmt function_entry2 G (PTree.set BS._filler (bF, tarray tuchar 4) empty_env) le mx BX.DLOOP tx le' mz out ->
    VM mx st -> INV st mx -> out = Out_normal /\ exists st', In st' vm_tab /\ QL st' /\ VM mz st' /\ INVx st' mz).
  { intros lx mx tx ly mz ox Y V I. apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N2) in Y.
    exact (script _ _ _ _ _ _ st Y Hst HQ V I). }
  apply RA.seq_inv in Y2 as [(r3 & re3 & rm3 & r4 & Y3 & Y4) | (Y3 & Xn)]; [ | exfalso; exact (Xn (proj1 (Lp _ _ _ _ _ _ Y3 HVc I2))) ].
  destruct (Lp _ _ _ _ _ _ Y3 HVc I2) as (_ & st' & Hst' & HQ' & HV2 & E8 & R2 & PN2 & SX2). clear Lp.
  apply RA.seq_inv in Y4 as [(r5 & re5 & rm5 & r6 & Y5 & Y6) | (Y5 & Xn)]; [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y5 eq_refl)) ].
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := N3) in Y5.
  destruct (BX.copyout lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg _ _ _ _ _ _ st' Y5 (rk_cur _ (rend_rk _ R2) Lc) HV2 Hst') as (_ & V3 & U3).
  pose proof (rend_fr _ _ (fr_impl _ _ _ _ (fun b z _ => stz_fr b z) (pf_fr _ _ ltac:(first [ exact U3 | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U3) ]))) R2) as R3.
  pose proof (pn_kd _ _ _ (sty_kd _ _ (pf_fy _ _ ltac:(first [ exact U3 | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U3) ]))) PN2) as PN3.
  pose proof (sx_fr _ _ _ ap_stz (pf_fr _ _ ltac:(first [ exact U3 | exact (BX.pfk_n lp bco pool oo Npg bcc Nbp Nbg _ _ U3) ])) SX2) as SX3.
  assert (VP5 : Mem.valid_block rm5 pool) by (destruct V3 as ((b & _ & Lb) & _); exact (load_valid _ _ _ _ _ Lb)).
  apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _) with (2 := BX.cou_ag bF) (3 := PostWalk.post_nofv) in Y6.
  (* the local is freed *)
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ => rename Hf into HF; rename M into m6 end.
  apply fr_frees in HF.
  assert (FF : fr (fun b _ => b = bF) m6 m') by (eapply fr_impl; [ | exact HF ]; intros b z _ [E | []]; symmetry; exact E).
  assert (NF : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (HnF (gv _ _ S))).
  destruct apt0 as (_ & Ba & Bp & Bt).
  (* one tail, from the script's result *)
  assert (Fin : forall lv a, 0 <= a <= 100 -> Rst lv a p0 t0 rm5 ->
    exists l', rd_lid m' pool k0 = Some l' /\ rd_view G m' = Some (put v l') /\ l_k l' = k0 /\ l_off l' = 32 /\ live l' = lv /\ ((l_a l', l_p l', l_t l') = tailc a p0 t0 /\ (LP.still rm5 pool oo -> KD PRd rm5 m6)) /\ rk m' /\ runs G pool m' k0 LIDS = true /\ SX m' /\ (LP.calm m0 pool oo -> LP.calm m' pool oo)).
  { intros lv a Ha RS. destruct (tail_st _ _ _ _ _ _ lv a p0 t0 RS VP5 Ha ltac:(lia) Bt Y6) as ((F6 & RT) & KT & ST6).
    pose proof (tail_int a p0 t0 Ha ltac:(lia) Bt) as TI. destruct (tailc a p0 t0) as ((a', p'), t'). destruct TI as (-> & _ & _ & Bp' & Bt').
    assert (V6 : BX.Vo lp pool oo m6 st').
    { apply (vo_fr _ _ _ _ F6); [ | exact Hst' | exact V3 ]. intros z Hz [(_ & d & E & D) | K]; [ lia | exact (kb_pool _ K) ]. }
    pose proof (vo_fr _ _ _ _ FF (fun z _ E => NF _ _ Hp E) Hst' V6) as ((bl & Sbl & Lcm) & _).
    destruct RT as [((k & K & Nk) & (rs' & R1 & R9 & R4) & X6) (_ & A2 & A3) P (g & G1 & G2)].
    assert (Kf : forall ch z x, Mem.load ch m6 pool z = Some x -> Mem.load ch m' pool z = Some x) by (intros ch z x L; exact (fr_keep _ _ _ _ _ _ _ FF L (fun i _ E => NF _ _ Hp E))).
    assert (CA' : LP.calm m0 pool oo -> LP.calm m' pool oo) by (intros C; exists g; exact (conj (Kf _ _ _ G1) (proj2 G2 C))). apply proj1 in G2.
    apply Kf in A2, A3, P, G1. rewrite E8 in Lcm. change (4 * Z.of_nat 8) with 32 in Lcm. rewrite HQ' in Sbl.
    rewrite <- CM.load_eq in A2, A3, P, G1, Lcm.
    pose proof (rd_lid_mk pool m' k0 bl (Ptrofs.repr 32) g a p' t' Lcm G1 A2 P A3 ltac:(num) ltac:(num) Bt') as L'.
    assert (RF : rings m' pool la = Some rs').
    { apply (rings_fr lp pool la Hp Hl _ m6 m' rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ _ _ V0)) FF); [ intros j i _ _ E; exact (NF _ _ Hp E) | intros i E; exact (NF _ _ Hl E) | exact R1 ]. }
    (* what m0 had, m' has: the freed block was not there *)
    assert (KA' : kp (OFF lp pool PB no so Noff k0 k) m0 m').
    { intros ch b z x Q L. pose proof (K ch b z x Q L) as L6. apply (fr_keep _ _ _ _ _ _ _ FF L6). intros i _ ->. exact (HnF (load_valid _ _ _ _ _ L)). }
    assert (RN : runs G pool m' k0 LIDS = true).
    { unfold runs, ld32. change (oo + O_CMD) with (oo + 460). change (CM.load Mint32 m' pool (oo + 460) = Some (Vptr bl (Ptrofs.repr 32))) in Lcm.
      rewrite Lcm. unfold sym_is. rewrite Sbl. apply Pos.eqb_refl. }
    assert (SX' : SX m').
    { apply (sx_fr _ m6 m') with (2 := FF); [ | exact (ST6 SX3) ]. intros b z ->. split.
      - intros E. destruct Kk as (A9 & a9 & [_ _ _ _ _ VPB _ _]). exact (HnF (eq_ind _ (Mem.valid_block m0) VPB _ (eq_sym E))).
      - intros g9 _ S9. exact (NF _ _ S9 eq_refl). }
    eexists. split; [ exact L' | split; [ | split; [ reflexivity | split; [ reflexivity | split; [ exact G2 | split; [ exact (conj eq_refl KT) | ] ] ] ] ] ].
    - apply (view_put_g lp pool la gmo Hp Hl Hmo PB no so Gl Noff k0 k m0 m' rs v _ V0); [ exact KA' | exact RN | exact Nk | | | exact L' | exact Rv ].
      + rewrite <- R9. exact (ObjLoop.rings_nth _ _ _ _ RF 9 ltac:(unfold NLIST; lia)).
      + rewrite <- R4. exact (ObjLoop.rings_nth _ _ _ _ RF 4 ltac:(unfold NLIST; lia)).
    - split; [ split; [ exists k; exact (conj KA' Nk) | split; [ exists rs'; exact (conj RF (conj R9 R4)) |
        refine (kx_trans _ _ _ _ _ _ X6 (kx_reg _ m6 m' rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ _ _ V0)) FF R1 _ _ _ _ _));
        [ intros j i _ _ E; exact (NF _ _ Hp E) | intros i E; exact (NF _ _ Hl E) | intros g1 b z _ Sg E; exact (NF _ _ Sg E) | intros j i _ _ _ E; exact (NF _ _ Hp E) | intros i _ E; exact (NF _ _ Hp E) ] ] ] | exact (conj RN (conj SX' CA')) ]. }
  assert (Kl : l_k l = k0) by exact (rd_lid_k pool _ _ _ Rl0).
  assert (Up : exists l', rd_lid m' pool k0 = Some l' /\ rd_view G m' = Some (put v l') /\ upd1 u l l' /\ (LP.still rm5 pool oo -> KD PRd rm5 m6) /\ rk m' /\ runs G pool m' k0 LIDS = true /\ SX m' /\ (LP.calm m0 pool oo -> LP.calm m' pool oo)).
  { unfold Rend in R3. unfold upd1. fold rm. destruct (if rm then None else lid_next u (l_a l) t0) as [a'|] eqn:Nx.
    - assert (Ba' : 0 <= a' <= 100).
      { destruct rm; [ discriminate Nx | ]. unfold lid_next in Nx. destruct (l_a l =? 0); [ destruct u; injection Nx as <-; lia | ].
        destruct (l_a l =? 1); [ destruct (t0 =? 60); injection Nx as <-; lia | ].
        destruct (l_a l =? 2); [ destruct ((t0 =? 80) && u); [ discriminate Nx | injection Nx as <-; lia ] | injection Nx as <-; lia ]. }
      destruct (Fin true a' Ba' R3) as (l' & L1 & L2 & L3 & L4 & L5 & (L6 & L7) & L8). exists l'. rewrite Kl, Lv. exact (conj L1 (conj L2 (conj (conj L3 (conj L4 (conj L5 L6))) (conj L7 L8)))).
    - destruct (Fin false 3 ltac:(lia) R3) as (l' & L1 & L2 & L3 & L4 & L5 & (L6 & L7) & L8). exists l'. rewrite Kl.
      split; [ exact L1 | split; [ exact L2 | split; [ | exact (conj L7 L8) ] ] ]. split; [ exact L3 | split; [ exact L4 | split; [ exact L5 | ] ] ].
      unfold tailc in L6. destruct (3 =? p0); injection L6 as -> _ _; reflexivity. }
  destruct Up as (l' & L1 & L2 & L3 & L7 & L8). split; [ | split; [ | exact L8 ] ].
  - exists l'. split; [ exact L1 | split; [ exact L2 | split; [ exact L3 | exact (holdv_step v l l' Hh in_lids Lv L3) ] ] ].
  - intros x y z E. pose proof (PN3 x y z E) as P5. apply (plc_kd _ _ _ _ rm5 m'); [ | exact P5 ].
    apply (kd_t _ rm5 m6 m' (L7 (proj1 (proj1 (proj2 (proj2 P5)))))). exact (kd_fr _ _ _ _ FF (fun d _ E1 => NF _ _ Hp E1)).
Qed.
Theorem upd_run : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  exists l', rd_lid m' pool k0 = Some l' /\ rd_view G m' = Some (put v l') /\ upd1 u l l' /\ holdv (put v l') = true.
Proof. intros t m' vr H. exact (proj1 (upd_both t m' vr H)). Qed.
(* one frame of LidView's shape: the other slots, and the rings *)
Theorem upd_rk : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> rk m' /\ runs G pool m' k0 LIDS = true.
Proof. intros t m' vr H. destruct (upd_both t m' vr H) as (_ & _ & R & N & _). exact (conj R N). Qed.
(* the place clause goes through the update; a lid that is removed keeps it too
   (live = false, so its clock says nothing) *)
Theorem upd_place : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  LD0 -> LP.lid_at_home m0 pool k0 -> LP.lid_at_home m' pool k0.
Proof.
  intros t m' vr H LD (x & y & z & l0 & I9 & Rl & PL & (SC & ST & FZ & CM0) & PG). rewrite Rl0 in Rl. injection Rl as <-.
  destruct (upd_both t m' vr H) as ((l' & L1 & _ & U1 & _) & P & _ & _ & _ & CA).
  destruct (P x y z (conj I9 (conj LD (conj PL (conj SC (conj (conj ST FZ) (PG Lv))))))) as (PL' & SC' & (ST' & FZ') & PG').
  exists x, y, z, l'. split; [ exact I9 | split; [ exact L1 | split; [ exact PL' | split; [ exact (conj SC' (conj ST' (conj FZ' (CA CM0)))) | ] ] ] ].
  intros Lv'. unfold Cend, rm in PG'. destruct U1 as (_ & _ & U1). destruct (if (l_off l =? 0) && u then None else lid_next u (l_a l) t0) as [a'|].
  - destruct U1 as (_ & U1). rewrite <- U1 in PG'. exact PG'.
  - rewrite (proj1 U1) in Lv'. discriminate Lv'.
Qed.
(* ---- the other lids, and the boxes ---- *)
(* all but 224..228 (raw 22: the script command 51 and the particle spawners clear bits of it in the
   parent's or Mario's slot), 244..248 (raw 27: a coin and a 1-up's trigger count in it in the parent's
   or a found slot; no clause of H reads it) and 108..112 (prevObj: the Mario flame writes Mario's) *)
Definition Dk (d : Z) : Prop := 16 <= d < 96 \/ 104 <= d < 108 \/ 112 <= d < 224 \/ 228 <= d < 244 \/ 248 <= d < 608.
Lemma kp_kd : forall k m m' j, kp (OFF lp pool PB no so Noff k0 k) m m' -> 0 <= j < NSLOT -> j <> k -> j <> k0 -> KDg pool j Dk m m'.
Proof.
  intros k m m' j K Hj N1 N2 ch d x W L. apply (K ch pool _ x); [ | exact L ]. intros i Hi. left. split; [ reflexivity | ].
  exists j, (i - j * OSZ). pose proof (W (i - j * OSZ) ltac:(lia)) as Q. unfold Dk in Q.
  split; [ exact Hj | split; [ lia | split; [ lia | split; [ exact N1 | left; exact N2 ] ] ] ].
Qed.
Lemma prd_dk : forall d, PRd d -> Dk d.
Proof. unfold PRd, Dk. intros. lia. Qed.
Lemma home_lid : forall k m m' j, kp (OFF lp pool PB no so Noff k0 k) m m' -> 0 <= j < NSLOT -> j <> k -> j <> k0 -> LP.lid_at_home m pool j -> LP.lid_at_home m' pool j.
Proof.
  intros k m m' j K Hj N1 N2 (x & y & z & l1 & I & Rl & PL & (SC & ST) & PG). pose proof (kp_kd k m m' j K Hj N1 N2) as KJ.
  exists x, y, z, l1. split; [ exact I | split; [ eapply rd_lid_kp; eassumption | split; [ exact (plw_kd Dk _ _ m m' KJ prd_dk PL) | split; [ split | ] ] ] ].
  - exact (scl_kd Dk m m' _ KJ ltac:(unfold Dk; intros; lia) SC).
  - exact (stf_kd Dk m m' KJ ltac:(unfold Dk; intros; lia) ST).
  - intros Lv1. destruct (PG Lv1) as (P0 & P1).
    split; [ exact (psf_kd Dk m m' 0 _ _ KJ ltac:(unfold Dk; intros; lia) P0) | exact (psh_kd Dk m m' _ KJ ltac:(unfold Dk; intros; lia) P1) ].
Qed.
Lemma home_box : forall k m m' j, kp (OFF lp pool PB no so Noff k0 k) m m' -> 0 <= j < NSLOT -> j <> k -> j <> k0 -> LP.box_at_home m pool j -> LP.box_at_home m' pool j.
Proof.
  intros k m m' j K Hj N1 N2 (x & y & z & l1 & I & Rl & PL & SC & BB). pose proof (kp_kd k m m' j K Hj N1 N2) as KJ.
  exists x, y, z, l1. split; [ exact I | split; [ eapply rd_lid_kp; eassumption | split; [ exact (plw_kd Dk _ _ m m' KJ prd_dk PL) | split ] ] ].
  - intros A T. exact (scl_kd Dk m m' _ KJ ltac:(unfold Dk; intros; lia) (SC A T)).
  - exact (bxs_kd Dk m m' _ _ KJ ltac:(unfold Dk, PRb; intros; lia) BB).
Qed.
Lemma runs_inj : forall m k a b, runs G pool m k a = true -> runs G pool m k b = true -> a = b.
Proof.
  intros m k a b A B. unfold runs in *. destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b1 o1]|]; try discriminate A.
  unfold sym_is in *. destruct (Genv.find_symbol G a) as [ba|] eqn:Sa; [ | discriminate A ]. destruct (Genv.find_symbol G b) as [bb|] eqn:Sb; [ | discriminate B ].
  apply Pos.eqb_eq in A, B. assert (E : ba = bb) by congruence. rewrite <- E in Sb. exact (Genv.genv_vars_inj G _ _ Sa Sb).
Qed.

(* THE LID'S UPDATE KEEPS H: view, places and surfaces *)
(* and the lists stay well formed; the only new names are the lid's (SurfMore.SM, in SXa) *)
Theorem upd_sx : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  LD0 -> LP.holdp G m0 -> SXa m'.
Proof.
  intros t m' vr H LD (_ & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & _ & HL & _)).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  destruct (upd_both t m' vr H) as (_ & _ & _ & _ & SX' & _).
  assert (Ik : In k0 lk).
  { unfold ring_runs in RL. rewrite (ObjLoop.rings_nth _ _ _ _ (vs_rings _ _ _ _ _ _ _ _ _ _ V0) 9 ltac:(unfold NLIST; lia)) in RL. injection RL as <-.
    apply filter_In. exact (conj (vs_in _ _ _ _ _ _ _ _ _ _ V0) (vs_lid _ _ _ _ _ _ _ _ _ _ V0)). }
  destruct (HL k0 Ik) as (x & y & z & l1 & I9 & Rl & PL & (SC & ST & FZ & CM0) & PG). rewrite Rl0 in Rl. injection Rl as <-.
  exact (SX' x y z (conj I9 (conj LD (conj PL (conj SC (conj (conj ST FZ) (PG Lv))))))).
Qed.
Theorem upd_hold : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  LD0 -> LP.holdp G m0 -> LP.holdp G m'.
Proof.
  intros t m' vr H LD ((D & v1 & p1 & Rv1 & Sp1 & _ & U1) & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB)).
  rewrite Rv in Rv1. injection Rv1 as <-. rewrite Hp in Sp1, Sp2. injection Sp1 as <-. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  destruct (upd_both t m' vr H) as ((l' & L1 & L2 & _ & L4) & _ & ((k & K & Nkk) & (rs' & R1 & R9 & _) & _) & RN & SX' & _).
  pose proof (vs_lid _ _ _ _ _ _ _ _ _ _ V0) as RL0. pose proof (vs_in _ _ _ _ _ _ _ _ _ _ V0) as I0. pose proof (vs_rings _ _ _ _ _ _ _ _ _ _ V0) as Rg.
  pose proof (ObjLoop.rings_nth _ _ _ _ Rg 9 ltac:(unfold NLIST; lia)) as R90. pose proof (ObjLoop.rings_nth _ _ _ _ R1 9 ltac:(unfold NLIST; lia)) as R91. rewrite R9 in R91.
  assert (RK : forall id, ring_runs G m' pool la 9 id = ring_runs G m0 pool la 9 id).
  { intros id. unfold ring_runs. rewrite R90, R91. f_equal. apply filter_ext_in. intros j Ij.
    destruct (Z.eq_dec j k0) as [-> | N].
    - destruct (runs G pool m' k0 id) eqn:A, (runs G pool m0 k0 id) eqn:B; try reflexivity; exfalso.
      + pose proof (runs_inj _ _ _ _ RN A) as E. subst id. congruence.
      + pose proof (runs_inj _ _ _ _ RL0 B) as E. subst id. congruence.
    - eapply runs_kp; [ exact K | exact (ring_rng pool la m0 rs 9 j Rg ltac:(unfold NLIST; lia) Ij) | | left; exact N | exact (vs_cmd _ _ _ _ _ _ _ _ _ _ V0 j (or_introl Ij)) ].
      intros ->. exact (Nkk 9%nat ltac:(auto) Ij). }
  assert (IN : forall id js j, ring_runs G m0 pool la 9 id = Some js -> In j js -> 0 <= j < NSLOT /\ j <> k /\ runs G pool m0 j id = true).
  { intros id js j E Ij. unfold ring_runs in E. rewrite R90 in E. injection E as <-. apply filter_In in Ij as (Ij & A).
    split; [ exact (ring_rng pool la m0 rs 9 j Rg ltac:(unfold NLIST; lia) Ij) | split; [ | exact A ] ]. intros ->. exact (Nkk 9%nat ltac:(auto) Ij). }
  assert (Ik : In k0 lk).
  { unfold ring_runs in RL. rewrite R90 in RL. injection RL as <-. apply filter_In. exact (conj I0 RL0). }
  pose proof (HL k0 Ik) as (x & y & z & l1 & I9 & Rl & PL & (SC & ST & FZ & CM0) & PG). rewrite Rl0 in Rl. injection Rl as <-.
  destruct (SX' x y z (conj I9 (conj LD (conj PL (conj SC (conj (conj ST FZ) (PG Lv))))))) as (_ & _ & _ & _ & _ & _ & _ & D' & O' & _).
  split.
  - split; [ exact (D' D) | ]. exists (put v l'), pool. split; [ exact L2 | split; [ exact Hp | split; [ exact L4 | ] ] ].
    intros l2 I2 Un Hd. apply O'. cbn [put v_lids] in I2. apply in_map_iff in I2 as (x0 & E & I2).
    change (v_unl v = true) in Un. change (held v = false) in Hd. pose proof (U1 x0 I2 Un Hd) as Q.
    destruct (l_k x0 =? l_k l') eqn:Ek; subst l2; [ apply Z.eqb_eq in Ek; rewrite <- Ek | ]; exact Q.
  - exists pool, la, lk, bk. rewrite !RK. repeat (split; [ assumption | ]). split; intros j Ij.
    + destruct (Z.eq_dec j k0) as [-> | N]; [ exact (upd_place t m' vr H LD (HL k0 Ik)) | ].
      destruct (IN _ _ _ RL Ij) as (B1 & B2 & _). exact (home_lid k m0 m' j K B1 B2 N (HL j Ij)).
    + destruct (IN _ _ _ RB Ij) as (B1 & B2 & BR3). refine (home_box k m0 m' j K B1 B2 _ (HB j Ij)).
      intros ->. pose proof (runs_inj _ _ _ _ RL0 BR3) as E. discriminate E.
Qed.
End UPD.
