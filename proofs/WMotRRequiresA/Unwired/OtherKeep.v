(* ======================================================================= *)
(* OtherKeep.v -- the generic "another object's update" step for clause H.   *)
(*   Hk          what a stretch of code keeps, seen from the slot k0 whose   *)
(*               update is running: the cells (off the list links) of every  *)
(*               OTHER slot of the rings of Mario, the buddies and the       *)
(*               surface objects (but raw words 22 and 27), every            *)
(*               global off LidView.NBL, those rings.                        *)
(*               Transitive, so any number of spawns is allowed (hk_kp:      *)
(*               one spawn or one frame of LidView's shape is an Hk).        *)
(*   view_same   the view is unchanged when k0 is not a lid or a buddy       *)
(*   hold_same   so is the whole of H, given the surface half (SDk) and, if  *)
(*               k0 is a box, that box's own place                           *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require save_file object_list_processor level_update camera.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require UnloadObj LsContract ObjLoop LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd SurfMore.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.
Module LU := LidUpd.
Module LP := LidPlace.
Local Opaque CM.load.

Section HK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la gmo PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (rs : list (list Z)) (k0 : Z).
Notation KD := (LU.KDg pool).
Notation trk i := (i = 0 \/ i = 4 \/ i = 9)%nat.

(* 2026-12-26: LU.Dk leaves out raw 22 (224..228) and raw 27 (244..248): the particle spawners write it in Mario's slot
   (oActiveParticleFlags), the script command 51 in the parent's, and no clause of H reads it *)
(* 2026-12-27: and a load that takes only some bytes of Mario's state x or z (@60, @68) is not kept: the pole's push
   stores those two floats, and PoleHold makes the relation again after the same two stores on both sides *)
Definition xz_ok (ch : memory_chunk) (b : block) (z : Z) : Prop := Genv.find_symbol G level_update._gMarioStates = Some b ->
  z + size_chunk ch <= 60 \/ 72 <= z \/ (64 <= z /\ z + size_chunk ch <= 68) \/ (ch = Mfloat32 /\ (z = 60 \/ z = 68)).
Definition xzb (ch : memory_chunk) (id : ident) (z : Z) : bool := negb (Pos.eqb id level_update._gMarioStates) || (z + size_chunk ch <=? 60) || (72 <=? z)
  || ((64 <=? z) && (z + size_chunk ch <=? 68)) || (match ch with Mfloat32 => true | _ => false end && ((z =? 60) || (z =? 68))).
Lemma xzb_ok : forall ch id b z, xzb ch id z = true -> Genv.find_symbol G id = Some b -> xz_ok ch b z.
Proof.
  intros ch id b z H S Sm. pose proof (Genv.genv_vars_inj G _ _ S Sm) as ->. unfold xzb in H. rewrite Pos.eqb_refl in H. cbn [negb orb] in H.
  apply orb_prop in H as [H | H]; [ apply orb_prop in H as [H | H]; [ apply orb_prop in H as [H | H] | ] | ].
  - left. apply Z.leb_le. exact H.
  - right. left. apply Z.leb_le. exact H.
  - right. right. left. apply andb_prop in H as (H1 & H2). apply Z.leb_le in H1, H2. exact (conj H1 H2).
  - right. right. right. apply andb_prop in H as (H1 & H2). split; [ destruct ch; try discriminate H1; reflexivity | ]. apply orb_prop in H2 as [H2 | H2]; apply Z.eqb_eq in H2; auto.
Qed.
Lemma nxi_xzb : forall ch id z, LinkWalk.nxi id = true -> xzb ch id z = true.
Proof.
  intros ch id z H. unfold LinkWalk.nxi, LinkWalk.xcs in H. cbn [forallb fst] in H. apply andb_prop in H as (H & _). apply andb_prop in H as (H & _).
  unfold xzb. rewrite Pos.eqb_sym, H. reflexivity.
Qed.
(* 2026-12-27: hk_g asks only the blocks it is read at: a global's own, and the one gCamera points at.  (All blocks was too
   much: cur_obj_update's local is live at the end of Mario's native and freed at the end of his turn.)  The camera half may
   use Gl, so that hk_t needs no premise. *)
Definition rdb (m : mem) (b : block) : Prop := (exists id, Genv.find_symbol G id = Some b)
  \/ ((forall id b1, Genv.find_symbol G id = Some b1 -> b1 <> PB) -> exists o, gl G m Mint32 CA._gCamera 0 = Some (Vptr b o)).
Record Hk (m m' : mem) : Prop := {
  hk_s : forall i j, trk i -> In j (nth i rs []) -> j <> k0 -> KD j LU.Dk m m';
  hk_g : forall ch b z v, ~ LsContract.gblk G NBL b -> (forall i, z <= i < z + size_chunk ch -> ~ PBW PB no so b i /\ ~ LinkWalk.xcb G b i) -> xz_ok ch b z -> rdb m b -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v;
  hk_r : exists rs', rings m' pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [] }.
Lemma hk9 : forall m m' i j, Hk m m' -> (i = 4 \/ i = 9)%nat -> In j (nth i rs []) -> j <> k0 -> KD j LU.Dk m m'.
Proof. intros m m' i j K Hi I N. exact (hk_s _ _ K i j ltac:(lia) I N). Qed.
Lemma hk0 : forall m m' j ch d x, Hk m m' -> In j (nth 0 rs []) -> j <> k0 -> 112 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 224 \/ 228 <= d /\ d + size_chunk ch <= 244 \/ 248 <= d ->
  Mem.load ch m pool (j * OSZ + d) = Some x -> Mem.load ch m' pool (j * OSZ + d) = Some x.
Proof. intros m m' j ch d x K I N D1 D2 D3 L. apply (hk_s _ _ K 0%nat j ltac:(auto) I N ch d x); [ | exact L ]. intros z Hz. unfold LU.Dk. lia. Qed.
(* a global's cell that Hk keeps *)
Definition g_ok (ch : memory_chunk) (id : ident) (z : Z) : bool := negb (existsb (Pos.eqb id) NBL) && LinkWalk.nx id z (z + size_chunk ch) && xzb ch id z.
Lemma hk_gb0 : (forall id b, Genv.find_symbol G id = Some b -> b <> PB) -> forall m m' ch id b z x, Hk m m' -> g_ok ch id z = true -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Some x -> Mem.load ch m' b z = Some x.
Proof.
  intros Gl0 m m' ch id b z x K N S H. apply andb_prop in N as (N & X3). apply andb_prop in N as (N & X). apply negb_true_iff in N.
  exact (hk_g _ _ K ch b z x (UnloadObj.gblk_not G NBL id b S N) (fun i Hi => conj (fun Q => Gl0 id b S (proj1 Q)) (LinkWalk.nx_ok G id b _ _ S X i Hi)) (xzb_ok ch id b z X3 S) (or_introl (ex_intro _ id S)) H).
Qed.
Lemma hk_t : forall a b c, Hk a b -> Hk b c -> Hk a c.
Proof.
  intros a b c [A1 A2 A3] [B1 B2 B3]. constructor; [ | | exact B3 ].
  - intros i j Hi I N. exact (LU.kd_t _ a b c (A1 i j Hi I N) (B1 i j Hi I N)).
  - intros ch b0 z v N1 N2 N3 N4 L. refine (B2 ch b0 z v N1 N2 N3 _ (A2 ch b0 z v N1 N2 N3 N4 L)). destruct N4 as [N4 | N4]; [ left; exact N4 | right ].
    intros Gl0. destruct (N4 Gl0) as (o & E). exists o. unfold gl in *. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ].
    rewrite CM.load_eq in *. exact (hk_gb0 Gl0 a b Mint32 CA._gCamera bg 0 _ (Build_Hk a b A1 A2 A3) ltac:(vm_compute; reflexivity) Sg E).
Qed.
Lemma hk_gb : forall m m' ch id b z x, Hk m m' -> g_ok ch id z = true -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Some x -> Mem.load ch m' b z = Some x.
Proof. exact (hk_gb0 Gl). Qed.
Lemma hk_gl : forall m m' ch id z x, Hk m m' -> g_ok ch id z = true -> gl G m ch id z = Some x -> gl G m' ch id z = Some x.
Proof.
  intros m m' ch id z x K N H. unfold gl in *. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | discriminate H ].
  rewrite CM.load_eq in *. exact (hk_gb m m' ch id b z x K N S H).
Qed.

(* the entry *)
Variable m : mem.
Hypothesis Vr : rings m pool la = Some rs.
Lemma trk_rng : forall i j, trk i -> In j (nth i rs []) -> 0 <= j < NSLOT.
Proof. intros i j Hi. apply (ring_rng pool la m rs i j Vr). unfold NLIST. lia. Qed.
Lemma hk_refl : Hk m m.
Proof. constructor; [ intros i j _ _ _ ch d x _ L; exact L | intros ch b z v _ _ _ _ L; exact L | exists rs; auto ]. Qed.
(* one step of LidView's shape, from any later state *)
Lemma hk_kp : forall m1 m2 k, kp (OFF lp pool PB no so (fun _ => False) k0 k) m1 m2 -> (forall i, trk i -> ~ In k (nth i rs [])) ->
  (exists rs', rings m2 pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs []) -> Hk m1 m2.
Proof.
  intros m1 m2 k K N R. constructor; [ | | exact R ].
  - intros i j Hi I Nj. apply (LU.kp_kd lp pool PB no so k0 k m1 m2 j K (trk_rng i j Hi I)); [ | exact Nj ]. intros ->. exact (N i Hi I).
  - intros ch b z v N1 N2 _ _ L. apply (K ch b z v); [ | exact L ]. intros i Hi. right. exact (conj N1 (proj1 (N2 i Hi))).
Qed.
(* one frame *)
Lemma hk_fr : forall F m1 m2, fr F m1 m2 -> (forall b z, F b z -> OFF lp pool PB no so (fun _ => False) k0 (-1) b z -> False) ->
  (exists rs', rings m2 pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs []) -> Hk m1 m2.
Proof.
  intros F m1 m2 R N. apply (hk_kp m1 m2 (-1)); [ exact (kp_fr _ _ _ _ R (fun b z O I => N b z I O)) | ].
  intros i Hi I. pose proof (trk_rng i _ Hi I). lia.
Qed.

(* a cell of a slot's own fields, off raw 22 and raw 27 *)
Definition rd_c (ch : memory_chunk) (d : Z) : bool := (112 <=? d) && (d + size_chunk ch <=? 608) && ((d + size_chunk ch <=? 224) || ((228 <=? d) && (d + size_chunk ch <=? 244)) || (248 <=? d)).
Lemma rd_cE : forall ch d, rd_c ch d = true -> 112 <= d /\ d + size_chunk ch <= 608 /\ (d + size_chunk ch <= 224 \/ 228 <= d /\ d + size_chunk ch <= 244 \/ 248 <= d).
Proof.
  intros ch d H. unfold rd_c in H. apply andb_prop in H as (H & C). apply andb_prop in H as (A & B). apply Z.leb_le in A, B.
  split; [ exact A | split; [ exact B | ] ]. apply orb_prop in C as [C | C]; [ apply orb_prop in C as [C | C]; [ | apply andb_prop in C as (C & C1); apply Z.leb_le in C1 ] | ]; apply Z.leb_le in C; lia.
Qed.
Lemma dk_ld : forall m' j, KD j LU.Dk m m' -> forall ch d x, rd_c ch d = true ->
  CM.load ch m pool (j * OSZ + d) = Some x -> CM.load ch m' pool (j * OSZ + d) = Some x.
Proof. intros m' j K ch d x D L. apply rd_cE in D. rewrite CM.load_eq in *. apply (K ch d x); [ unfold LU.Dk; intros; lia | exact L ]. Qed.
Ltac le_ := vm_compute; reflexivity.
Tactic Notation "one" hyp(P) hyp(H) constr(f) constr(ch) constr(O) := match type of H with
  | match ?A with Some _ => _ | None => None end = Some _ =>
    let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
    rewrite (opt_keep f _ _ _ eq_refl (fun x => P ch O x ltac:(vm_compute; reflexivity)) E) end.
Tactic Notation "glo" hyp(GK) hyp(H) constr(f) constr(ch) constr(id) constr(z) := match type of H with
  | match ?A with Some _ => _ | None => None end = Some _ =>
    let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
    rewrite (opt_keep f _ _ _ eq_refl (fun x => GK ch id z x ltac:(vm_compute; reflexivity)) E) end.
Lemma rd_lid_kd : forall m' j l, KD j LU.Dk m m' -> rd_lid m pool j = Some l -> rd_lid m' pool j = Some l.
Proof.
  intros m' j l K H. pose proof (dk_ld m' j K) as P. destruct (rd_lid_inv pool m j l H) as ((b & w & E1 & W) & (g & E2 & W2) & E3 & E4 & E5 & _).
  unfold rd_lid, ld32 in *. cbv zeta in *.
  rewrite E1, E2, E3, E4, E5 in H.
  rewrite (P Mint32 O_CMD _ ltac:(le_) E1), (P Mint16signed O_FLAGS _ ltac:(le_) E2), (P Mint32 O_ACTION _ ltac:(le_) E3),
    (P Mint32 O_PREVACT _ ltac:(le_) E4), (P Mint32 O_TIMER _ ltac:(le_) E5). exact H.
Qed.
Lemma rd_bud_kd : forall m' j l, KD j LU.Dk m m' -> rd_bud m pool j = Some l -> rd_bud m' pool j = Some l.
Proof.
  intros m' j l K H. pose proof (dk_ld m' j K) as P. unfold rd_bud in *. cbv zeta in *.
  one P H zs Mint32 O_ACTION. one P H zs Mint32 O_BSTAT. one P H zu Mint32 O_INTST. one P H zs Mint32 O_BROLE.
  one P H fs Mfloat32 O_POSX. one P H fs Mfloat32 O_POSZ. one P H fs Mfloat32 O_FVEL. one P H fs Mfloat32 O_HRAD. exact H.
Qed.
Lemma all_kd : forall {A} (f f' : Z -> option A) lk ls, (forall j x, In j lk -> f j = Some x -> f' j = Some x) ->
  all_some (map f lk) = Some ls -> all_some (map f' lk) = Some ls.
Proof.
  intros A f f' lk. induction lk as [| j lk IH]; intros ls K H; cbn [map all_some] in *; [ exact H | ].
  destruct (f j) as [x|] eqn:E; [ | discriminate H ]. rewrite (K j x (or_introl eq_refl) E).
  destruct (all_some (map f lk)) as [r|] eqn:Er; [ | discriminate H ]. rewrite (IH r (fun i y I => K i y (or_intror I)) eq_refl). exact H.
Qed.

(* what the view asks of the entry beside the rings; ow_core has it *)
Hypothesis Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o).
Hypothesis Vm : exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m gmo 0 = Some (slot_v pool km).
Hypothesis Vk : cam_ok lp PB no so m.
(* k0's saved command stays in its script *)
Definition same_scr (m' : mem) : Prop := exists b o o', Mem.load Mint32 m pool (k0 * OSZ + O_CMD) = Some (Vptr b o)
  /\ Mem.load Mint32 m' pool (k0 * OSZ + O_CMD) = Some (Vptr b o').
Lemma runs_same : forall m' i j id, Hk m m' -> same_scr m' -> (i = 4 \/ i = 9)%nat -> In j (nth i rs []) -> runs G pool m' j id = runs G pool m j id.
Proof.
  intros m' i j id K (b & o & o' & L & L') Hi I. unfold runs, ld32. destruct (Z.eq_dec j k0) as [-> | N].
  - rewrite <- CM.load_eq in L, L'. rewrite L, L'. reflexivity.
  - destruct (Vc j ltac:(destruct Hi as [-> | ->]; auto)) as (b1 & o1 & L1). rewrite <- CM.load_eq in L1.
    rewrite L1, (dk_ld m' j (hk9 _ _ i j K Hi I N) Mint32 O_CMD _ ltac:(le_) L1). reflexivity.
Qed.
Lemma ringr_same : forall m' i id, Hk m m' -> same_scr m' -> (i = 4 \/ i = 9)%nat -> ring_runs G m' pool la i id = ring_runs G m pool la i id.
Proof.
  intros m' i id K S Hi. destruct (hk_r _ _ K) as (rs' & R1 & R9 & R4). unfold ring_runs.
  assert (E : nth i rs' [] = nth i rs []) by (destruct Hi as [-> | ->]; assumption).
  rewrite (ObjLoop.rings_nth _ _ _ _ Vr i ltac:(unfold NLIST; lia)), (ObjLoop.rings_nth _ _ _ _ R1 i ltac:(unfold NLIST; lia)), E.
  f_equal. apply filter_ext_in. intros j Ij. exact (runs_same m' i j id K S Hi Ij).
Qed.
Lemma ringr_in : forall i id js j, (i = 4 \/ i = 9)%nat -> ring_runs G m pool la i id = Some js -> In j js -> In j (nth i rs []) /\ runs G pool m j id = true.
Proof.
  intros i id js j Hi E Ij. unfold ring_runs in E. rewrite (ObjLoop.rings_nth _ _ _ _ Vr i ltac:(unfold NLIST; lia)) in E.
  injection E as <-. exact (proj1 (filter_In _ _ _) Ij).
Qed.
Hypothesis Nl : runs G pool m k0 LIDS = false.
Hypothesis Nb : runs G pool m k0 BUDS = false.

Theorem view_same : forall m' v, Hk m m' -> same_scr m' -> rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros m' v K S H.
  assert (GK : forall ch id z x, g_ok ch id z = true -> gl G m ch id z = Some x -> gl G m' ch id z = Some x)
    by (intros ch id z x; exact (hk_gl m m' ch id z x K)).
  destruct Vm as (km & Mi & Nkm & Ml). pose proof (trk_rng 0 km ltac:(auto) Mi) as Rkm.
  assert (KM : forall ch d x, rd_c ch d && (d + size_chunk ch <=? 224) = true -> CM.load ch m pool (km * OSZ + d) = Some x -> CM.load ch m' pool (km * OSZ + d) = Some x).
  { intros ch d x D L. apply andb_prop in D as (D & _). apply rd_cE in D as (D1 & D2 & D3). rewrite CM.load_eq in *. exact (hk0 m m' km ch d x K Mi Nkm D1 D2 D3 L). }
  unfold rd_view in H |- *. rewrite Hp, Hl in H |- *.
  destruct (rd_unl G m) as [u|] eqn:Eu; [ | discriminate H ].
  assert (Eu' : rd_unl G m' = Some u).
  { unfold rd_unl in Eu |- *. glo GK Eu zs Mint16signed save_file._gCurrSaveFileNum 0. glo GK Eu zs Mint16signed save_file._gCurrCourseNum 0.
    glo GK Eu zu Mint8unsigned save_file._gSaveBuffer (S_FILE * (z - 1) + S_STARS + z0). exact Eu. }
  rewrite Eu'.
  glo GK H zu Mint32 level_update._gMarioStates M_ACT. glo GK H zu Mint16unsigned level_update._gMarioStates M_ST.
  glo GK H fs Mfloat32 level_update._gMarioStates M_PX. glo GK H fs Mfloat32 level_update._gMarioStates M_PZ.
  assert (GM : gl G m Mint32 OLP._gMarioObject 0 = Some (slot_v pool km)) by (unfold gl; rewrite Hmo, CM.load_eq; exact Ml).
  rewrite (GK Mint32 OLP._gMarioObject 0 _ ltac:(vm_compute; reflexivity) GM). rewrite GM in H. unfold slot_v in H |- *.
  rewrite Ptrofs.unsigned_repr in H |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  one KM H fs Mfloat32 O_POSX. one KM H fs Mfloat32 O_POSZ.
  glo GK H zu Mint32 OLP._gTimeStopState 0.
  destruct (rd_cut G m) as [cut|] eqn:Ec; [ | discriminate H ].
  assert (Ec' : rd_cut G m' = Some cut).
  { unfold rd_cut in Ec |- *. destruct (gl G m Mint32 CA._gCamera 0) as [w|] eqn:Eg; [ | discriminate Ec ].
    rewrite (GK Mint32 CA._gCamera 0 _ ltac:(vm_compute; reflexivity) Eg). destruct w as [| | | | | b o]; try exact Ec.
    refine (opt_keep zu _ _ _ eq_refl _ Ec). intros x. rewrite !CM.load_eq. destruct (Vk b o Eg) as (N1 & N2). apply (hk_g _ _ K _ b _ x (fun '(ex_intro _ g (conj _ Sg)) => N1 g Sg)).
    cbn [size_chunk]. intros i Hi. replace i with (Ptrofs.unsigned o + C_CUT) by lia. split; [ exact N2 | intros [(g & lo & hi & _ & Sg & _) | (g & _ & Sg)]; exact (N1 g Sg) ].
    intros Sg. destruct (N1 _ Sg). right. intros _. exists o. exact Eg. }
  rewrite Ec'.
  glo GK H zs Mint16signed CA._gCutsceneTimer 0. glo GK H zs Mint16signed CA._sCutsceneShot 0.
  glo GK H zu Mint8unsigned CA._sObjectCutscene 0. glo GK H zu Mint8unsigned CA._gRecentCutscene 0.
  rewrite (ringr_same m' 9 LIDS K S ltac:(auto)), (ringr_same m' 4 BUDS K S ltac:(auto)).
  destruct (ring_runs G m pool la 9 LIDS) as [lk|] eqn:Rl; [ | discriminate H ].
  destruct (ring_runs G m pool la 4 BUDS) as [bk|] eqn:Rb; [ | discriminate H ].
  destruct (all_some (map (rd_lid m pool) lk)) as [ls|] eqn:El; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) bk)) as [bs|] eqn:Eb; [ | discriminate H ].
  rewrite (all_kd (rd_lid m pool) (rd_lid m' pool) lk ls), (all_kd (rd_bud m pool) (rd_bud m' pool) bk bs); [ exact H | | exact Eb | | exact El ].
  - intros j x Ij. destruct (ringr_in 4 _ _ j ltac:(auto) Rb Ij) as (I4 & R). apply rd_bud_kd. apply (hk9 _ _ 4%nat j K ltac:(auto) I4). intros ->. congruence.
  - intros j x Ij. destruct (ringr_in 9 _ _ j ltac:(auto) Rl Ij) as (I9 & R). apply rd_lid_kd. apply (hk9 _ _ 9%nat j K ltac:(auto) I9). intros ->. congruence.
Qed.
(* the view's lids are the ring's *)
Lemma view_lid : forall v l, rd_view G m = Some v -> In l (v_lids v) -> 0 <= l_k l < NSLOT /\ l_k l <> k0.
Proof.
  intros v l H Il. unfold rd_view in H. rewrite Hp, Hl in H.
  repeat match type of H with
  | match ring_runs _ _ _ _ 9 _ with Some _ => _ | None => None end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate H end.
  destruct (ring_runs G m pool la 9 LIDS) as [lk|] eqn:Rl; [ | discriminate H ].
  destruct (ring_runs G m pool la 4 BUDS) as [bk|]; [ | discriminate H ].
  destruct (all_some (map (rd_lid m pool) lk)) as [ls|] eqn:El; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) bk)) as [bs|]; [ | discriminate H ]. injection H as <-. cbn [v_lids] in Il.
  assert (Q : exists j, In j lk /\ rd_lid m pool j = Some l).
  { clear Rl. revert ls El Il. induction lk as [| j lk IH]; intros ls El Il; cbn [map all_some] in El; [ injection El as <-; destruct Il | ].
    destruct (rd_lid m pool j) as [x|] eqn:E; [ | discriminate El ]. destruct (all_some (map (rd_lid m pool) lk)) as [r|]; [ | discriminate El ].
    injection El as <-. destruct Il as [<- | Il]; [ exists j; split; [ left; reflexivity | exact E ] | ].
    destruct (IH r eq_refl Il) as (j' & I & E'). exists j'. split; [ right; exact I | exact E' ]. }
  destruct Q as (j & Ij & E). destruct (ringr_in 9 _ _ j ltac:(auto) Rl Ij) as (I9 & R).
  rewrite (rd_lid_k pool m j l E). split; [ exact (trk_rng 9 j ltac:(auto) I9) | intros ->; congruence ].
Qed.

(* the surface half of a step that adds none, or only k0's own *)
Definition SDk (m1 m2 : mem) : Prop := (ds G m1 -> ds G m2) /\ (forall k, 0 <= k < NSLOT -> k <> k0 -> off_box G pool m1 k -> off_box G pool m2 k)
  /\ SurfMore.SM G (slot_v pool k0) m1 m2.
Lemma lid_kd : forall m' j, KD j LU.Dk m m' -> LP.lid_at_home m pool j -> LP.lid_at_home m' pool j.
Proof.
  intros m' j KJ (x & y & z & l1 & I & Rl & PL & (SC & ST) & PG).
  exists x, y, z, l1. split; [ exact I | split; [ exact (rd_lid_kd m' j l1 KJ Rl) | split; [ exact (LU.plw_kd LU.Dk _ m m' KJ LU.prd_dk PL) | split; [ split | ] ] ] ].
  - exact (LU.scl_kd LU.Dk m m' _ KJ ltac:(unfold LU.Dk; intros; lia) SC).
  - exact (LU.stf_kd LU.Dk m m' KJ ltac:(unfold LU.Dk; intros; lia) ST).
  - intros Lv1. destruct (PG Lv1) as (P0 & P1).
    split; [ exact (LU.psf_kd LU.Dk m m' 0 _ _ KJ ltac:(unfold LU.Dk; intros; lia) P0) | exact (LU.psf_kd LU.Dk m m' 1 _ _ KJ ltac:(unfold LU.Dk; intros; lia) P1) ].
Qed.
Lemma box_kd : forall m' j, KD j LU.Dk m m' -> LP.box_at_home m pool j -> LP.box_at_home m' pool j.
Proof.
  intros m' j KJ (x & y & z & l1 & I & Rl & PL & SC & BB).
  exists x, y, z, l1. split; [ exact I | split; [ exact (rd_lid_kd m' j l1 KJ Rl) | split; [ exact (LU.plw_kd LU.Dk _ m m' KJ LU.prd_dk PL) | split ] ] ].
  - intros A T. exact (LU.scl_kd LU.Dk m m' _ KJ ltac:(unfold LU.Dk; intros; lia) (SC A T)).
  - exact (LU.bxs_kd LU.Dk m m' _ _ KJ ltac:(unfold LU.Dk, LU.PRb; intros; lia) BB).
Qed.
(* ANY OBJECT THAT IS NOT A LID OR A BUDDY: H is kept *)
Theorem hold_same : forall m', Hk m m' -> same_scr m' -> SDk m m' ->
  (In k0 (nth 9 rs []) -> runs G pool m k0 BOXS = true -> LP.box_at_home m pool k0 -> LP.box_at_home m' pool k0) ->
  LP.holdp G m -> LP.holdp G m'.
Proof.
  intros m' K S (D' & O' & _) BK ((D & v & p1 & Rv & Sp1 & Hv & U1) & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB)).
  rewrite Hp in Sp1, Sp2. injection Sp1 as <-. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-. split.
  - split; [ exact (D' D) | exists v, pool ]. split; [ exact (view_same m' v K S Rv) | split; [ exact Hp | split; [ exact Hv | ] ] ].
    intros l I2 Un Hd. destruct (view_lid v l Rv I2) as (B & N). exact (O' _ B N (U1 l I2 Un Hd)).
  - exists pool, la, lk, bk. rewrite !(ringr_same m' 9 _ K S ltac:(auto)). repeat (split; [ assumption | ]). split; intros j Ij.
    + destruct (ringr_in 9 _ _ j ltac:(auto) RL Ij) as (I9 & R). apply lid_kd; [ | exact (HL j Ij) ].
      apply (hk9 _ _ 9%nat j K ltac:(auto) I9). intros ->. congruence.
    + destruct (ringr_in 9 _ _ j ltac:(auto) RB Ij) as (I9 & R). destruct (Z.eq_dec j k0) as [-> | N]; [ exact (BK I9 R (HB k0 Ij)) | ].
      apply box_kd; [ exact (hk9 _ _ 9%nat j K ltac:(auto) I9 N) | exact (HB j Ij) ].
Qed.
End HK.
