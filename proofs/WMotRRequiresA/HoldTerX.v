(* ======================================================================= *)
(* HoldTerX.v -- NonTerWalk.EX through the real update_terrain_objects.      *)
(*   keep_ex   one turn of a ring-11 or ring-9 object keeps EX, from what    *)
(*             HoldRow's rows know of it (OtherKeep.Hk) and EXT              *)
(*   ter_ex    HoldAll's Hex_ter                                            *)
(* Every turn is proved: frozen ones, a coin's, a box's and a lid's.         *)
(* The floors and walls of a box's and a lid's load: WallRow, from          *)
(* SurfMore.SM and SEP, which the walk carries from the clear.              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario surface_load behavior_script behavior_data save_file.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require SurfObj ObjWorld ObjPhase ObjLoop StepFree ObjRing ClearKeep CollWalk FpuFloor FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldTer HoldRow HoldWalk.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd HoldMore SurfRel SurfMore WallRow SurfSame WallOff BuddyPlace BuddyEnv EnvStage EnvUnl ObjLists NonTerWalk OtherKeep ListRel SpawnWalk TerWalk HoldEx SavePin MarioStill.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OL := ObjLists.
Set Default Timeout 60.
Module NW := NonTerWalk.
Module HM := HoldMore.
Module BP := BuddyPlace.
Module BE := BuddyEnv.

Section TX.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation PW := (HoldTer.PW lp pool la).
Notation CL := (HoldTer.CL lp pool).
(* the stages of this walk, Sc and St, ask the same: the red coins are active *)
Notation EX := (NW.EXm lp true Sc).
Notation SF := (HoldSame.SF lp).

(* the static floors, and no wall of the two cells pushes him or the buddy *)
Definition SRK (m m' : mem) : Prop := (BE.flr1 G m -> BE.flr1 G m')
  /\ (HM.off_at G m HM.C_STRIP HM.at_strip -> HM.off_at G m' HM.C_STRIP HM.at_strip)
  /\ (HM.off_at G m HM.C_ENTRY HM.at_gate -> HM.off_at G m' HM.C_ENTRY HM.at_gate)
  /\ (HM.his_walls G m -> HM.his_walls G m').
(* what EX asks of the running slot k's own update beside Hk *)
Definition BHV (k : Z) (m m' : mem) : Prop := forall x, Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some x -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_BHV) = Some x.
Definition EXT (k : Z) (m m' : mem) : Prop := OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m'
  /\ (OW.runs G pool m k OW.LIDS = true -> OW.is_bhv G pool m k OW.LIDS -> OW.is_bhv G pool m' k OW.LIDS) /\ SRK m m'.
Lemma srk_sf : forall m m', SF m m' -> SRK m m'.
Proof.
  intros m m' F.
  assert (T : forall c hd s x y z r, HM.wall_hd G m' c hd -> on_list m' hd s -> c = HM.C_STRIP \/ c = HM.C_ENTRY ->
    HM.wall_hd G m c hd /\ on_list m hd s /\ (WallOff.smiss m s x y z r -> WallOff.smiss m' s x y z r)).
  { intros c hd s x y z r Wh Ol Hc. pose proof (NW.wcell_part lp m' c hd s Hc Wh Ol) as Op. destruct (NW.k_wall lp m m' F c hd s Wh Ol Op) as (W0 & O0).
    split; [ exact W0 | split; [ exact O0 | exact (NW.k_miss lp m m' F s x y z r Op) ] ]. }
  assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m c at_ -> HM.off_at G m' c at_).
  { intros c at_ Hc H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (T c hd s x y z q Wh Ol Hc) as (W0 & O0 & Q). exact (Q (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
  split; [ exact (EnvStage.sf_flr lp m m' F) | split; [ exact (Off _ _ (or_introl eq_refl)) | split; [ exact (Off _ _ (or_intror eq_refl)) | ] ] ].
  intros H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (T _ hd s x y z q Wh Ol (or_introl eq_refl)) as (W0 & O0 & Q). exact (Q (H hd s x y z q W0 O0 A1 A2 A3 A4)).
Qed.

(* ---- 1. one turn ---- *)
Section KEEP.
Variables (m m' : mem) (k0 : Z) (fl gol gmo sdp gdi PB : block) (no so : ptrofs) (rs : list (list Z)) (fs : list Z) (L0 : nat).
Hypothesis W : OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Ik : In k0 (nth L0 rs []).
Hypothesis L4 : (L0 = 11 \/ L0 = 9)%nat.
Hypothesis K : OtherKeep.Hk lp pool la PB no so rs k0 m m'.
Hypothesis S : OtherKeep.same_scr pool k0 m m'.
Hypothesis X : ListRel.LSR G k0 m m'.
Hypothesis Bk : OW.runs G pool m k0 OW.LIDS = true -> OW.is_bhv G pool m k0 OW.LIDS -> OW.is_bhv G pool m' k0 OW.LIDS.
Hypothesis R : SRK m m'.
Hypothesis Vw : forall v, rd_view G m = Some v -> exists w, rd_view G m' = Some w /\ v_unl w = v_unl v /\ (v_lids w <> [] -> v_lids v <> []) /\ entry w = entry v /\ talk w = talk v /\ HM.dlgv w = HM.dlgv v.
Hypothesis Gx : SpawnWalk.GFP lp m'.
Hypothesis O' : OW.obj_w G bm m'.
Let Vr : OW.rings m pool la = Some rs := OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W.
Lemma ne_k0 : forall i j, i <> L0 -> In j (nth i rs []) -> j <> k0.
Proof.
  intros i j N I ->. pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). exact (CollWalk.nodup_disj rs i L0 k0 (NoDup_app_remove_r _ _ Nd) N I Ik).
Qed.
Lemma nth_rr : forall i id l, (i < OW.NLIST)%nat -> ring_runs G m pool la i id = Some l -> forall j, In j l -> In j (nth i rs []).
Proof. intros i id l Hi E j I. unfold ring_runs in E. rewrite (ObjLoop.rings_nth _ _ _ _ Vr i Hi) in E. injection E as <-. exact (proj1 (proj1 (filter_In _ _ _) I)). Qed.
Lemma c9 : forall i j ch d x, (i = 4 \/ i = 9)%nat -> In j (nth i rs []) -> j <> k0 -> OtherKeep.rd_c ch d = true ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof.
  intros i j ch d x Hi I N D L. apply OtherKeep.rd_cE in D. refine (OtherKeep.hk9 lp pool la PB no so rs k0 m m' i j K Hi I N ch d x _ L). intros z Hz. unfold LidUpd.Dk. lia.
Qed.
Lemma c4 : forall j ch d x, In j (nth 4 rs []) -> OtherKeep.rd_c ch d = true ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof. intros j ch d x I. exact (c9 4%nat j ch d x (or_introl eq_refl) I (ne_k0 4%nat j ltac:(lia) I)). Qed.
Lemma c0 : forall j ch d x, In j (nth 0 rs []) -> 248 <= d -> d + size_chunk ch <= 608 ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof. intros j ch d x I D1 D2 L. exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' j ch d x K I (ne_k0 0%nat j ltac:(lia) I) ltac:(lia) D2 (or_intror (or_intror D1)) L). Qed.
Lemma cg : forall ch id z x, OtherKeep.g_ok ch id z = true -> gl G m ch id z = Some x -> gl G m' ch id z = Some x.
Proof. intros ch id z x N H. exact (OtherKeep.hk_gl lp pool la PB no so Gl rs k0 m m' ch id z x K N H). Qed.
Lemma cgb : forall ch id b z x, OtherKeep.g_ok ch id z = true -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Some x -> Mem.load ch m' b z = Some x.
Proof. intros ch id b z x N Sb H. pose proof (cg ch id z x N) as Q. unfold gl in Q. rewrite Sb, !CM.load_eq in Q. exact (Q H). Qed.
Lemma Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros j Hj. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ]. exists b, o. exact L.
Qed.
Lemma rr : forall i id l, (i = 4 \/ i = 9)%nat -> ring_runs G m pool la i id = Some l -> ring_runs G m' pool la i id = Some l.
Proof. intros i id l Hi E. rewrite <- E. eapply OtherKeep.ringr_same; eauto using Vc. Qed.
Lemma t_more : HM.more G m -> HM.more G m'.
Proof.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh) & Hd).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-. destruct (Vw v Rv) as (w & Rw & Eu & El & Ee & Et & Ed). destruct R as (_ & Q1 & Q2 & Q3).
  exists w, pool, la, bk. split; [ exact Rw | split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 4%nat BUDS bk (or_introl eq_refl) Rb) | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. pose proof (nth_rr 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) Rb k I) as I4. destruct (Bt k I) as ((t & Lt & D) & Dn). split; [ | apply (c4 k); [ exact I4 | vm_compute; reflexivity | exact Dn ] ]. exists t.
    split; [ apply (c4 k); [ exact I4 | vm_compute; reflexivity | exact Lt ] | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
    apply (c4 k); [ exact I4 | vm_compute; reflexivity | exact Ls ].
  - split; [ exact (Q1 W1) | split; [ | exact (Q3 W3) ] ]. rewrite Eu, Ee. intros U N E. exact (Q2 (W2 U (El N) E)).
  - unfold HM.his_y, HM.at_y. rewrite Et, Eu, Ee. intros T.
    destruct (Hy (match T with or_introl a => or_introl a | or_intror (conj a (conj b0 c)) => or_intror (conj a (conj (El b0) c)) end)) as (bs & y & Sb & Ly & By).
    exists bs, y. split; [ exact Sb | split; [ | exact By ] ]. apply (cgb _ level_update._gMarioStates); [ vm_compute; reflexivity | exact Sb | exact Ly ].
  - destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lm & _). rewrite Hmo in Sg. injection Sg as <-. rewrite Lm in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hk.
    exists gmo, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact Hmo | split; [ apply (cgb _ OLP._gMarioObject); [ vm_compute; reflexivity | exact Hmo | exact Lm ] | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lr ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lh ].
  - refine (HM.dlg_mv G m m' v w Ed _ Hd). intros bs Sb x Lx. exact (cgb Mfloat32 level_update._gMarioStates bs HM.M_PY x ltac:(vm_compute; reflexivity) Sb Lx).
Qed.
Lemma lk_run : forall k lk, ring_runs G m pool la 9 OW.LIDS = Some lk -> In k lk -> OW.runs G pool m k OW.LIDS = true.
Proof. intros k lk E I. unfold ring_runs in E. rewrite (ObjLoop.rings_nth _ _ _ _ Vr 9%nat ltac:(unfold OW.NLIST; lia)) in E. injection E as <-. exact (proj2 (proj1 (filter_In _ _ _) I)). Qed.
Lemma t_place : BP.bplace G m -> BP.bplace G m'.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & Y & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 9%nat _ _ (or_intror eq_refl) R9) | split; [ exact (rr 4%nat _ _ (or_introl eq_refl) R4) | split ] ] ] ].
  - intros k I. pose proof (nth_rr 9%nat _ lk ltac:(unfold OW.NLIST; lia) R9 k I) as I9. destruct (Z.eq_dec k k0) as [-> | N]; [ exact (Bk (lk_run k0 lk R9 I) (Y k0 I)) | ].
    destruct (Y k I) as (b & Sb & L). exists b. split; [ exact Sb | ]. apply (c9 9%nat k); [ right; reflexivity | exact I9 | exact N | vm_compute; reflexivity | exact L ].
  - intros k I. pose proof (nth_rr 4%nat _ bk ltac:(unfold OW.NLIST; lia) R4 k I) as I4.
    assert (Kf : forall d f, OtherKeep.rd_c Mfloat32 d = true -> BP.ldfl m pool (k * OW.OSZ + d) f -> BP.ldfl m' pool (k * OW.OSZ + d) f)
      by (intros d f D1 H; exact (c4 k Mfloat32 d _ I4 D1 H)).
    assert (Ks : LidPlace.bstill m pool (k * OW.OSZ) -> LidPlace.bstill m' pool (k * OW.OSZ))
      by (intros (f & L & Z); exists f; split; [ apply (c4 k); [ exact I4 | vm_compute; reflexivity | exact L ] | exact Z ]).
    destruct (B k I) as (b & w & L & D). exists b, w. split; [ apply (c4 k); [ exact I4 | vm_compute; reflexivity | exact L ] | ].
    destruct D as [(E & X1 & X2 & Xr & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & Xr & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ vm_compute; reflexivity | exact X1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X2 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Xr ] | exact (Ks X3) ] ] ].
    + split; [ exists y, v; split; [ apply Kf; [ vm_compute; reflexivity | exact Y1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ vm_compute; reflexivity | exact X1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X2 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X3 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Xr ] | exact (Ks X4) ] ] ] ].
Qed.
Lemma t_env : BE.buddy_env G m -> BE.buddy_env G m'.
Proof.
  intros E. apply (EnvStage.env_mk lp); [ | destruct (BE.be_file _ _ E) as (f & L & B); exists f; split; [ apply cg; [ vm_compute; reflexivity | exact L ] | exact B ] ]. constructor.
  - intros bp bs Sb Ss. apply (cgb _ mario._gMarioState); [ vm_compute; reflexivity | exact Sb | exact (BE.be_ptr _ _ E bp bs Sb Ss) ].
  - exact (proj1 R (BE.be_flr _ _ E)).
  - destruct (BE.be_gfx _ _ E) as (bpe & bg & o & S1 & S2 & L). destruct (Gx bpe bg S1 S2) as (o' & L'). exists bpe, bg, o'. exact (conj S1 (conj S2 L')).
  - intros b Sb. apply (cgb _ behavior_data._bhvBowserCourseRedCoinStar); [ vm_compute; reflexivity | exact Sb | exact (BE.be_rcs _ _ E b Sb) ].
Qed.
Lemma t_lists : OL.lists_ok G m -> OL.lists_ok G m'.
Proof.
  intros E. apply (ListRel.lists_nar OL.calm OW.live_bhvs ListRel.wide G m' ListRel.nar_ok).
  - intros p1 l1 rs1 k E1 E2 R1 I. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R1 in R2. injection R2 as <-. exact (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C k I).
  - assert (Q : ListRel.LQ G k0 ListRel.wide (fun L => L = L0) m').
    { apply (proj1 X ListRel.wide _ ListRel.bset_wide). apply (ListRel.lq_of G k0 pool la Hp Hl ListRel.wide m L0).
      * exact (ListRel.lists_wide _ _ G m (incl_appl _ (incl_refl _)) E).
      * exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
      * intros L rs1 R1 I. rewrite Vr in R1. injection R1 as <-. destruct (Nat.eq_dec L L0) as [-> | N]; [ reflexivity | destruct (ne_k0 L k0 N I eq_refl) ]. }
    destruct Q as (p1 & l1 & g1 & rs1 & S1 & S2 & S3 & R1 & M & Q & _). exists p1, l1, g1, rs1. do 5 (split; [ assumption | ]).
    intros L k HL Hk. destruct (Q L k HL Hk) as (A1 & A2). destruct (Z.eq_dec k k0) as [E1 | N]; [ exfalso | exact (A2 N) ].
    pose proof (A1 E1) as E2. subst L. unfold OL.nt_rings in HL. cbn [In] in HL. lia.
Qed.
Lemma t_mf : MarioStill.mflg G m -> MarioStill.mflg G m'.
Proof.
  intros H. destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lm & _). pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hkm.
  destruct (H pool gmo km Hp Hmo Hkm Lm) as (f & Lf & Z0). apply (MarioStill.mf_of G m' pool gmo km Hp Hmo Hkm).
  - apply (cgb _ OLP._gMarioObject); [ vm_compute; reflexivity | exact Hmo | exact Lm ].
  - exists f. split; [ | exact Z0 ].
    exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' km Mint32 140 _ K I1 (ne_k0 0%nat km ltac:(lia) I1) ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(left; cbn [size_chunk]; lia) Lf).
Qed.
Lemma t_red : ListRel.red_live G m -> ListRel.red_live G m'.
Proof.
  intros H. destruct (proj1 (proj2 X) pool la rs Hp Hl Vr) as (rs' & R' & Kr).
  destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R' in R2. injection R2 as <-. pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C) as (Nd & _).
  apply (ListRel.red_out G k0 pool la Hp Hl m' rs' R'); [ | exact (proj1 (proj2 (proj2 X)) (ListRel.red_in G k0 m H)) ].
  exact (CollWalk.nodup_disj rs' L0 6 k0 (NoDup_app_remove_r _ _ Nd) ltac:(lia) (Kr L0 k0 ltac:(lia) Ik)).
Qed.
Lemma t_md : MarioStill.mode0 G m -> MarioStill.mode0 G m'.
Proof. intros H b Sb. exact (cgb _ level_update._sCurrPlayMode b 0 _ ltac:(vm_compute; reflexivity) Sb (H b Sb)). Qed.
Theorem keep_ex : EX m -> EX m'.
Proof. intros ((B & C & D & E & Ef & Rl) & Md). refine (conj _ (fun W => t_md (Md W))). exact (conj (t_more B) (conj (t_place C) (conj (t_env D) (conj (t_lists E) (conj (t_mf Ef) (t_red Rl)))))). Qed.
End KEEP.

(* ---- 2. the holes: one real cur_obj_update_behavior ---- *)
Definition UPD (k : Z) (m m' : mem) : Prop := exists go t vr, Genv.find_symbol G behavior_script._gCurrentObject = Some go
  /\ Mem.load Mint32 m go 0 = Some (OW.slot_v pool k) /\ eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr.
(* a box or a lid: the walls and floors its load adds *)
Lemma sm_srk : forall obj m m', A m -> A m' -> PW m -> SurfRel.SEP G m -> SurfMore.SM G obj m m' -> SRK m m'.
Proof.
  intros obj m m' HA HA' (Co & _) Sp M. pose proof (proj1 (a_ow lp bm bc oc0 SafeB m HA)) as O. pose proof (proj1 (a_ow lp bm bc oc0 SafeB m' HA')) as O'.
  destruct (SurfMore.sm_w _ _ _ _ M Sp) as (_ & Wr).
  split; [ exact (WallRow.flr_row lp H12 bm m m' O O' Wr (SurfMore.sm_c _ _ _ _ M (proj1 (proj2 Co)))) | exact (WallRow.wall_row lp H12 bm m m' O O' Wr) ].
Qed.

(* ---- 3. the walk ---- *)
Notation TW := (HoldRow.TW lp bm pool la bc oc0 SafeB).
Notation XR := (HoldRow.XR lp bm pool la bc oc0 SafeB).
Notation PBP PB no m2 := (exists bnp, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp /\ Mem.load Mint32 m2 bnp 0 = Some (Vptr PB no)).
Lemma tw_ex : forall m m', A m -> TW m m' -> EX m -> EX m'.
Proof.
  intros m m' HA T. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & _). destruct (np_of lp bm m O) as (bnp & PB & no & Snp & L & _).
  pose proof (SurfSame.lk_sf lp PB no bnp Snp bm m O L m' (tw_k _ _ _ _ _ _ _ _ _ T PB no bnp Snp L)) as F.
  destruct (tw_x _ _ _ _ _ _ _ _ _ T) as (X1 & X2).
  exact (NW.k_exm lp bm SafeB pool la Hp Hl true m m' O (tw_s _ _ _ _ _ _ _ _ _ T) F X2 X1 Sc).
Qed.
Lemma xr_w : forall (Q Q' : block -> ptrofs -> mem -> Prop) rs k m m', (forall PB no m2, Q PB no m2 -> Q' PB no m2) -> XR Q rs k m m' -> XR Q' rs k m m'.
Proof.
  intros Q Q' rs k m m' I (go & m2 & PB & no & so & t & vr & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
  exists go, m2, PB, no, so, t, vr. exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj X9 (I _ _ _ X10)))))))))).
Qed.
(* an object that ran: its row's XR, and EXT for its update *)
Lemma xr_ex : forall Q L rs k m m', A m -> A m' -> EX m -> OW.rings m pool la = Some rs -> (L = 11 \/ L = 9)%nat -> In k (nth L rs []) -> XR Q rs k m m' ->
  (forall m2 PB no, TW m m2 -> PW m2 -> EX m2 -> UPD k m2 m' -> Q PB no m2 -> EXT k m2 m') -> EX m'.
Proof.
  intros Q L rs k m m' HA HA' Hx Rg HL Ik (go & m2 & PB & no & so & t & vr & Sgo & T & HP2 & Lc & Ev & Np & K & Gx & Vw & Hq) HQ.
  pose proof (tw_ex m m2 HA T Hx) as Hx2. pose proof (tw_a _ _ _ _ _ _ _ _ _ T) as HA2.
  destruct (HQ m2 PB no T HP2 Hx2 (ex_intro _ go (ex_intro _ t (ex_intro _ vr (conj Sgo (conj Lc Ev))))) Hq) as (S & X & Bk & R).
  destruct (a_ow lp bm bc oc0 SafeB m2 HA2) as (O & _). destruct (a_ow lp bm bc oc0 SafeB m' HA') as (O' & _).
  destruct (ow_c lp bm pool la Hp Hl m2 O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1).
  rewrite (rings_same lp pool la Hl m m2 (tw_s _ _ _ _ _ _ _ _ _ T)), Rg in R1. injection R1 as <-.
  exact (keep_ex m2 m' k fl gol gmo sdp gdi PB no so rs fs L C E5 (pb_glob lp PB Np) Ik HL K S X Bk R Vw Gx O' Hx2).
Qed.
Lemma coin_ex : forall L rs k m m', A m -> A m' -> EX m -> OW.rings m pool la = Some rs -> (L = 11 \/ L = 9)%nat -> In k (nth L rs []) -> OW.runs G pool m k OW.COINF = true ->
  XR (fun PB no m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfSame.LK lp PB no m2 m' /\ PBP PB no m2) rs k m m' -> EX m'.
Proof.
  intros L rs k m m' HA HA' Hx Rg HL Ik Rk X.
  refine (xr_ex _ L rs k m m' HA HA' Hx Rg HL Ik X _). intros m2 PB no T HP2 Hx2 _ ((S & Y) & LKm & Q0).
  split; [ exact S | split; [ exact Y | split ] ].
  - (* a coin formation is no lid *)
    intros RL _. rewrite (runs_same lp pool m m2 k OW.LIDS (tw_s _ _ _ _ _ _ _ _ _ T)), (not_lids lp pool m k _ Rk ltac:(vm_compute; reflexivity)) in RL. discriminate RL.
  - destruct (a_ow lp bm bc oc0 SafeB m2 (tw_a _ _ _ _ _ _ _ _ _ T)) as (O & _). destruct Q0 as (bnp & Snp & L2).
    apply srk_sf. exact (SurfSame.lk_sf lp PB no bnp Snp bm m2 O L2 m' LKm).
Qed.
(* and outside a time stop no node is on two lists *)
Notation SP m := (OW.tsa G m = false -> SurfRel.SEP G m).
Notation PPX := (fun m => HoldWalk.PP lp bm bc oc0 SafeB pool la m /\ EX m /\ SP m).
Hypothesis Hterow : HoldTer.ter_sp lp bm bc oc0 SafeB pool la false OLP.f_update_objects_starting_at /\ HoldTer.ter_sp lp bm bc oc0 SafeB pool la true OLP.f_update_objects_during_time_stop.
Lemma tw_sep : forall m m', A m -> TW m m' -> SP m -> SP m'.
Proof.
  intros m m' HA T S Ts. rewrite (tw_t _ _ _ _ _ _ _ _ _ T) in Ts. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & _). destruct (np_of lp bm m O) as (bnp & PB & no & Snp & L & _).
  exact (proj1 (SurfSame.lk_rel lp PB no bnp Snp bm m O L m' (tw_k _ _ _ _ _ _ _ _ _ T PB no bnp Snp L) (S Ts))).
Qed.
Lemma frz_ex : forall k m m' go m1 i, A m -> Genv.find_symbol G behavior_script._gCurrentObject = Some go -> Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1 ->
  Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m' -> EX m /\ SP m -> EX m' /\ SP m'.
Proof.
  intros k m m' go m1 i HA Sgo S1 S2 H.
  assert (Q : TW m m1 /\ Mem.load Mint32 m1 go 0 = Some (OW.slot_v pool k)) by (clear H; eapply gco_tw; eassumption). destruct Q as (T1 & Lc).
  pose proof (tw_a _ _ _ _ _ _ _ _ _ T1) as HA1.
  assert (Q : TW m1 m' /\ Mem.load Mint32 m' go 0 = Some (OW.slot_v pool k)) by (clear H; eapply flg_tw; eassumption). destruct Q as (T2 & _).
  destruct H as (H & S). exact (conj (tw_ex m1 m' HA1 T2 (tw_ex m m1 HA T1 H)) (tw_sep m1 m' HA1 T2 (tw_sep m m1 HA T1 S))).
Qed.
Lemma ctr_sep : forall m b c m', A m -> Genv.find_symbol G OLP._gObjectCounter = Some b -> Mem.store Mint32 m b 0 (Vint c) = Some m' -> SP m -> SP m'.
Proof.
  intros m b c m' HA Sb St S Ts. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & _). destruct (np_of lp bm m O) as (bnp & PB & no & Snp & L & Np).
  assert (KL : forall ch b' z, b' <> b -> Mem.load ch m' b' z = Mem.load ch m b' z) by (intros ch b' z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  assert (Ne : forall g b', Genv.find_symbol G g = Some b' -> Pos.eqb g OLP._gObjectCounter = false -> b' <> b)
    by (intros g b' S' N ->; rewrite (Genv.genv_vars_inj G _ _ S' Sb), Pos.eqb_refl in N; discriminate N).
  assert (Et : OW.tsa G m' = OW.tsa G m).
  { unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:E; [ | reflexivity ]. rewrite (KL _ bt 0 (Ne _ _ E ltac:(vm_compute; reflexivity))). reflexivity. }
  rewrite Et in Ts. refine (proj1 (SurfSame.lk_rel lp PB no bnp Snp bm m O L m' _ (S Ts))). split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl | split ].
  - intros g b' ch z Ig Sg. apply KL. apply (Ne g b' Sg).
    assert (F : forallb (fun g => negb (Pos.eqb g OLP._gObjectCounter)) SurfObj.ldr = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in F. exact (proj1 (negb_true_iff _) (F g Ig)).
  - intros ch z _. apply KL. intros E. exact (pb_glob lp PB Np _ _ Sb (eq_sym E)).
Qed.
Lemma xr_sep : forall Q rs k m m', A m -> SP m -> XR Q rs k m m' ->
  (forall m2 PB no, TW m m2 -> SurfRel.SEP G m2 -> Q PB no m2 -> SurfRel.SEP G m') -> SP m'.
Proof.
  intros Q rs k m m' HA S (go & m2 & PB & no & so & t & vr & _ & T & HP2 & _ & _ & Np & K & _ & _ & Hq) H Ts.
  assert (Et : OW.tsa G m' = OW.tsa G m2).
  { destruct HP2 as (_ & (v & V & _) & _). pose proof (proj1 (view_t lp pool la Hp Hl m2 v V)) as L. rewrite (tsa_bit lp m2 _ L). apply (tsa_bit lp m' _).
    destruct (gl G m2 Mint32 HoldSame.TS 0) as [x|] eqn:Eg; [ | discriminate L ].
    assert (N : OtherKeep.g_ok Mint32 HoldSame.TS 0 = true) by (vm_compute; reflexivity).
    rewrite (OtherKeep.hk_gl lp pool la PB no so (pb_glob lp PB Np) rs k m2 m' Mint32 HoldSame.TS 0 x K N Eg). exact L. }
  rewrite Et, (tw_t _ _ _ _ _ _ _ _ _ T) in Ts.
  apply (H m2 PB no T); [ | exact Hq ]. apply (tw_sep m m2 HA T S). rewrite (tw_t _ _ _ _ _ _ _ _ _ T). exact Ts.
Qed.
Lemma coin_sep : forall rs k m m', A m -> SP m ->
  XR (fun PB no m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfSame.LK lp PB no m2 m' /\ PBP PB no m2) rs k m m' -> SP m'.
Proof.
  intros rs k m m' HA S X. refine (xr_sep _ rs k m m' HA S X _). intros m2 PB no T S2 (_ & LKm & bnp & Snp & L2).
  destruct (a_ow lp bm bc oc0 SafeB m2 (tw_a _ _ _ _ _ _ _ _ _ T)) as (O & _). exact (proj1 (SurfSame.lk_rel lp PB no bnp Snp bm m2 O L2 m' LKm S2)).
Qed.
Lemma cur_x : forall b f, (b = false /\ f = OLP.f_update_objects_starting_at \/ b = true /\ f = OLP.f_update_objects_during_time_stop) ->
  TerWalk.cur_row lp bm PPX CL b f.
Proof.
  intros b f Hbf L hd v k pre post rs pool1 la1 le m t le' m' out HL (HPP & Hx & Hs) Ts In' Vb Kb Q1 Q2 Rg E Ev HC Hv Ho Hex.
  assert (Row : TerWalk.cur_row lp bm (HoldWalk.PP lp bm bc oc0 SafeB pool la) CL b f)
    by (destruct Hbf as [(-> & ->) | (-> & ->)]; [ eapply sa_cur | eapply ts_cur ]; eassumption).
  destruct (Row L hd v k pre post rs pool1 la1 le m t le' m' out HL HPP Ts In' Vb Kb Q1 Q2 Rg E Ev HC Hv Ho Hex) as (HPP' & In2 & Tp & D2 & D3).
  split; [ split; [ exact HPP' | ] | exact (conj In2 (conj Tp (conj D2 D3))) ].
  destruct HPP as (HA & HP). destruct HPP' as (HA' & _). rewrite Hp in Q1. injection Q1 as <-. rewrite Hl in Q2. injection Q2 as <-. subst v.
  assert (AR : 0 <= k < OW.NSLOT /\ In k (nth L rs []) /\ nxt k (TerWalk.todo L rs (k :: post)) (TerWalk.todo L rs post)
    /\ (OW.runs G pool m k OW.COINF = true \/ L = 9%nat /\ (OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true))) by (clear Hx Hs; eapply at_ring; eassumption).
  destruct AR as (Hk & I & Nx & Sc).
  assert (Il : L = 9%nat -> In k (TerWalk.todo L rs (k :: post))) by (intros ->; left; reflexivity).
  assert (CR : OW.runs G pool m k OW.COINF = true -> HoldRow.RUN lp bm pool la bc oc0 SafeB k m m' -> HoldRow.done lp pool la rs (TerWalk.todo L rs post) m'
    /\ XR (fun PB no m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfSame.LK lp PB no m2 m' /\ PBP PB no m2) rs k m m').
  { intros Sc0 R0. assert (HL' : (0 < L < 12)%nat) by (destruct HL as [-> | ->]; lia).
    exact (coin_row lp H12 bm pool la Hp Hl bc oc0 SafeB Hsq rs k L m m' _ _ R0 HA HP Rg HL' I Sc0 HC Nx). }
  destruct Hbf as [(-> & ->) | (-> & ->)].
  - assert (R : HoldRow.RUN lp bm pool la bc oc0 SafeB k m m') by (clear Hx Hs; eapply sa_run; eassumption).
    destruct Sc as [Sc | (-> & Sc)].
    + pose proof (proj2 (CR Sc R)) as X. exact (conj (coin_ex L rs k m m' HA HA' Hx Rg HL I Sc X) (coin_sep rs k m m' HA Hs X)).
    + assert (Go : exists id, (id = OW.BOXS \/ id = OW.LIDS) /\ OW.runs G pool m k id = true /\ XR (fun _ _ m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m' /\ (id = OW.LIDS -> BHV k m2 m')) /\ SurfMore.SM G (OW.slot_v pool k) m2 m') rs k m m').
      { destruct Sc as [Sc | Sc]; [ exists OW.BOXS | exists OW.LIDS ]; (split; [ auto | split; [ exact Sc | ] ]).
        - assert (Q : HoldRow.done lp pool la rs (TerWalk.todo 9 rs post) m' /\ XR (fun _ _ m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfMore.SM G (OW.slot_v pool k) m2 m') rs k m m'); [ | exact (xr_w _ _ rs k m m' (fun _ _ _ X => conj (conj (proj1 (proj1 X)) (conj (proj2 (proj1 X)) (fun E : OW.BOXS = OW.LIDS => ltac:(discriminate E)))) (proj2 X)) (proj2 Q)) ].
          exact (box_row lp H12 bm pool la Hp Hl bc oc0 SafeB Hsq Hsv rs k m m' _ _ R HA HP Ts Rg I Sc (Kb Ts) (Il eq_refl) HC Nx).
        - assert (Q : HoldRow.done lp pool la rs (TerWalk.todo 9 rs post) m' /\ XR (fun _ _ m2 => (OtherKeep.same_scr pool k m2 m' /\ LidUpd.KX G pool k m2 m') /\ SurfMore.SM G (OW.slot_v pool k) m2 m') rs k m m'); [ | exact (xr_w _ _ rs k m m' (fun _ _ _ X => conj (conj (proj1 (proj1 X)) (conj (proj1 (proj2 (proj1 X))) (fun _ => proj2 (proj2 (proj1 X))))) (proj2 X)) (proj2 Q)) ].
          exact (lid_row lp H12 bm pool la Hp Hl bc oc0 SafeB Hsq Hsv rs k m m' _ _ R HA HP Ts Rg I Sc (Kb Ts) (Il eq_refl) HC Nx). }
      destruct Go as (id & Hid & Rk & X). split; [ | refine (xr_sep _ rs k m m' HA Hs X _); intros m2 PB no _ S2 (_ & M); exact (proj1 (SurfMore.sm_w _ _ _ _ M S2)) ].
      refine (xr_ex _ 9%nat rs k m m' HA HA' Hx Rg HL I X _). intros m2 PB no T HP2 Hx2 U ((S & Y & Bk) & Mq).
      pose proof (tw_s _ _ _ _ _ _ _ _ _ T) as Sv. pose proof (tw_t _ _ _ _ _ _ _ _ _ T) as Et2. rewrite Ts in Et2.
      pose proof (sm_srk _ m2 m' (tw_a _ _ _ _ _ _ _ _ _ T) HA' HP2 (tw_sep m m2 HA T Hs Et2) Mq) as Kr.
      pose proof (rings_same lp pool la Hl m m2 Sv) as Er. rewrite Rg in Er. rewrite <- (runs_same lp pool m m2 k id Sv) in Rk.
      split; [ exact S | split; [ exact Y | split; [ | exact Kr ] ] ]. intros RL (b & Sb & Lb). destruct Hid as [-> | ->].
      * rewrite (not_lids lp pool m2 k _ Rk ltac:(vm_compute; reflexivity)) in RL. discriminate RL.
      * exists b. split; [ exact Sb | exact (Bk eq_refl _ Lb) ].
  - destruct Sc as [Sc | (-> & Sc)].
    + assert (R : TW m m' \/ HoldRow.RUN lp bm pool la bc oc0 SafeB k m m') by (clear Hx Hs; eapply ts_run; eassumption). destruct R as [R | R]; [ exact (conj (tw_ex m m' HA R Hx) (tw_sep m m' HA R Hs)) | ].
      pose proof (proj2 (CR Sc R)) as X. exact (conj (coin_ex L rs k m m' HA HA' Hx Rg HL I Sc X) (coin_sep rs k m m' HA Hs X)).
    + change (CL (k :: post) m) in HC.
      assert (X : exists go m1 i, Genv.find_symbol G behavior_script._gCurrentObject = Some go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
        /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m') by (clear Hx Hs; eapply proj2; eapply ts_frozen with (pre := pre) (k := k) (m := m) (le := le); eassumption).
      destruct X as (go & m1 & i & Sgo & S1 & S2). exact (frz_ex k m m' go m1 i HA Sgo S1 S2 (conj Hx Hs)).
Qed.

(* HoldAll's Hex_ter *)
Theorem ter_ex : ObjPhase.call_rel G (fun m => HF.AA lp bm bc oc0 SafeB Sc m /\ HF.X5 lp bm bc oc0 SafeB pool la (NW.EXm lp true) Sc m) (NW.EXm lp true St) OLP._update_terrain_objects.
Proof.
  intros bf fd m vargs t m' vr S F H Ev.
  assert (Pin : forall m0, EX m0 -> SpawnWalk.PIN lp m0) by (intros m0 ((_ & _ & D & _) & _); exact (BE.be_pin _ _ D)).
  assert (H0 : (HoldWalk.PP lp bm bc oc0 SafeB pool la m /\ OW.post_clear G m) /\ TerWalk.Cu9 lp CL m) by (eapply ter_entry; eassumption).
  destruct H0 as ((H0 & Pc) & H1). pose proof (proj2 (proj2 H)) as Hx. pose proof (proj2 (proj2 (proj2 (proj1 (proj2 H))))) as Ls.
  assert (Ct : forall m0 b c m1, A m0 -> Genv.find_symbol G OLP._gObjectCounter = Some b -> Mem.store Mint32 m0 b 0 (Vint c) = Some m1 ->
    A m1 /\ (PW m0 -> PW m1) /\ forall l, CL l m0 -> CL l m1) by (intros; eapply ctr_tw; eassumption).
  destruct (TerWalk.ter_walk lp H12 bm PPX CL (fun m0 Q => proj1 (a_ow lp bm bc oc0 SafeB m0 (proj1 (proj1 Q)))) (cur_x false _ (or_introl (conj eq_refl eq_refl))) (cur_x true _ (or_intror (conj eq_refl eq_refl))))
    with (bf := bf) (fd := fd) (m := m) (vargs := vargs) (t := t) (m' := m') (vr := vr) as ((_ & Hx' & _) & _); try assumption.
  - intros m0 b c m1 ((X & Y) & Z & S0) Sb St. destruct (Ct m0 b c m1 X Sb St) as (X' & Y' & _). split; [ exact (conj X' (Y' Y)) | ].
    split; [ | exact (ctr_sep m0 b c m1 X Sb St S0) ].
    eapply (HoldEx.ex_glob lp bm bc oc0 SafeB) with (wm := true) (f := ClearKeep.pf_on); try eassumption. vm_compute. reflexivity.
  - intros l m0 b c m1 ((X & _) & _) Y Sb St. destruct (Ct m0 b c m1 X Sb St) as (_ & _ & Y'). exact (Y' l Y).
  - exact (conj (conj (conj H0 (conj Hx (fun Ts => WallRow.lst_sep G m (proj2 Ls Ts)))) Pc) H1).
Qed.
End TX.
