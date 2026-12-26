(* ======================================================================= *)
(* NonTerTurn.v -- the other objects' turns: NonTerWalk.Hother_turn from      *)
(* ScriptEntry's whole update.                                               *)
(*   keep_h5     a step of OtherKeep.Hk's shape (it changes the running slot, *)
(*               slots it spawned and the evicted one) gives back all of H5: *)
(*               HH, HoldMore.more, bplace, buddy_env, lists_ok              *)
(*   other_turn  Hother_turn for every script ScriptEntry.served names       *)
(*   rest        the scripts left, computed; nonter_rest is nonter_hold with *)
(*               them as the one hypothesis Hrest_turn                       *)
(* lists_ok uses obj_w AFTER the turn (the spine's step row gives it): the   *)
(* walk says calm or a spawned script, obj_w says live.                      *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor behavior_script area level_update mario camera save_file surface_load behavior_data object_helpers memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop ObjCensus BhvVM RenderKeep ClearKeep FfWorld CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace SavePin HoldMore SurfSame WallOff BuddyPlace BuddyEnv BuddyFit EnvStage EnvUnl ObjLists NonTerWalk
  OtherKeep LidUpd ListRel ScriptHold ScriptEntry.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OL := ObjLists.
Module HM := HoldMore.
Module BP := BuddyPlace.
Module BE := BuddyEnv.
Module NW := NonTerWalk.
Set Default Timeout 60.

(* ---- 0. the scripts done and left ---- *)
Definition left_of (sv l : list ident) : list ident := filter (fun id => negb (OL.mem_i id sv)) l.
Lemma left_or : forall sv l id, In id l -> In id sv \/ In id (left_of sv l).
Proof.
  intros sv l id I. destruct (OL.mem_i id sv) eqn:E; [ left; apply OL.mem_i_in; exact E | right ]. apply filter_In. split; [ exact I | ]. cbv beta. rewrite E. reflexivity.
Qed.
Definition rest (L : nat) : list ident := left_of (ScriptEntry.served L) (NW.scripts L).
Lemma srv_in : forall (f g : ident -> bool) (n : bool) l id, In id (filter (fun x => f x && (negb n || negb (g x))) l) -> f id = true /\ (g id = true -> n = false).
Proof.
  intros f g n l id I. apply filter_In in I as (_ & I). apply andb_prop in I as (A & B). split; [ exact A | ]. intros E. rewrite E in B. destruct n; [ discriminate B | reflexivity ].
Qed.
Lemma served_in : forall L id, In id (ScriptEntry.served L) -> ScriptHold.scr_chk id = true /\ (ScriptHold.need_sp id = true -> Nat.eqb L 12 = false).
Proof. intros L id. exact (srv_in ScriptHold.scr_chk ScriptHold.need_sp (Nat.eqb L 12) (NW.scripts L) id). Qed.
(* without this the conversion unfolds andb first and runs the check *)
Local Strategy -100 [ScriptHold.scr_chk].
Local Strategy 100 [BhvVM.vm_tab].
Lemma chk_two : forall (a : list BhvVM.vst -> ident -> bool) (b : ident -> bool) t id, a t id && b id = true -> a t id = true /\ b id = true.
Proof. intros a b t id H. exact (andb_prop _ _ H). Qed.
Lemma served_2 : forall L id, In id (ScriptEntry.served L) ->
  ScriptHold.scr_tab BhvVM.vm_tab id = true /\ ScriptHold.scr_oth id = true /\ (ScriptHold.need_sp id = true -> Nat.eqb L 12 = false).
Proof.
  intros L id I. destruct (served_in L id I) as (A & B). destruct (chk_two ScriptHold.scr_tab ScriptHold.scr_oth BhvVM.vm_tab id A) as (A1 & A2). exact (conj A1 (conj A2 B)).
Qed.

(* 46 scripts, so 15 of 61 done *)
Lemma rest_value : rest 10 = [behavior_data._bhvPoleGrabbing]
  /\ rest 6 = [behavior_data._bhvYellowCoin; behavior_data._bhvWingCap; behavior_data._bhvCoinFormationSpawn; behavior_data._bhvCannon; behavior_data._bhv1UpWalking; behavior_data._bhv1Up; behavior_data._bhvNormalCap; behavior_data._bhvRedCoin; behavior_data._bhvHidden1UpInPole; behavior_data._bhvHidden1UpInPoleTrigger; behavior_data._bhvHiddenRedCoinStar]
  /\ rest 8 = [behavior_data._bhvMistCircParticleSpawner; behavior_data._bhvMistParticleSpawner; behavior_data._bhvIdleWaterWave; behavior_data._bhvWaterSplash; behavior_data._bhvWaveTrail; behavior_data._bhvWhitePuff1; behavior_data._bhvCannonBarrel; behavior_data._bhvSparkleParticleSpawner; behavior_data._bhvSnowParticleSpawner; behavior_data._bhvFireParticleSpawner; behavior_data._bhvVertStarParticleSpawner; behavior_data._bhvBreathParticleSpawner; behavior_data._bhvRedCoinStarMarker; behavior_data._bhvPlungeBubble; behavior_data._bhvHorStarParticleSpawner; behavior_data._bhvDirtParticleSpawner; behavior_data._bhvTriangleParticleSpawner; behavior_data._bhvLeafParticleSpawner]
  /\ rest 12 = [behavior_data._bhvObjectWaterWave; behavior_data._bhvWind; behavior_data._bhvWallTinyStarParticle; behavior_data._bhvWaterMist; behavior_data._bhvWhitePuffExplosion; behavior_data._bhvWhitePuff2; behavior_data._bhvCelebrationStarSparkle; behavior_data._bhvSoundSpawner; behavior_data._bhvSmallParticle; behavior_data._bhvSparkleSpawn; behavior_data._bhvBlackSmokeMario; behavior_data._bhvBreakBoxTriangle; behavior_data._bhvPoundTinyStarParticle; behavior_data._bhvPunchTinyTriangle; behavior_data._bhvTreeSnow; behavior_data._bhvTreeLeaf].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section TURN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV0 : sqrtf_value.
Hypothesis SS0 : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation H5 := (NW.H5 lp bm bc oc0 SafeB pool la).
Notation FS := (NW.FS lp bm bc oc0 SafeB pool la).
Notation SF := (HoldSame.SF lp).

(* ---- 1. the keep lemma ---- *)
Section KEEP.
Variables (m m' : mem) (k0 : Z) (fl gol gmo sdp gdi PB : block) (no so : ptrofs) (rs : list (list Z)) (fs : list Z) (L0 : nat).
Hypothesis W : OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Ik : In k0 (nth L0 rs []).
Hypothesis Ln : In L0 OL.nt_rings.
Hypothesis L4 : L0 <> 0%nat /\ L0 <> 4%nat /\ L0 <> 9%nat.
Hypothesis K : OtherKeep.Hk lp pool la PB no so rs k0 m m'.
Hypothesis S : OtherKeep.same_scr pool k0 m m'.
Hypothesis F : SF m m'.
Hypothesis X : ListRel.LSR G k0 m m'.
Hypothesis Vw : forall v, rd_view G m = Some v -> rd_view G m' = Some v.
Hypothesis O' : OW.obj_w G bm m'.
Let Vr : OW.rings m pool la = Some rs := OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W.
Lemma ne_k0 : forall i j, i <> L0 -> In j (nth i rs []) -> j <> k0.
Proof.
  intros i j N I ->. pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). exact (CollWalk.nodup_disj rs i L0 k0 (NoDup_app_remove_r _ _ Nd) N I Ik).
Qed.
Lemma nth_rr : forall i id l, (i < OW.NLIST)%nat -> ring_runs G m pool la i id = Some l -> forall j, In j l -> In j (nth i rs []).
Proof. intros i id l Hi E j I. unfold ring_runs in E. rewrite (ObjLoop.rings_nth _ _ _ _ Vr i Hi) in E. injection E as <-. exact (proj1 (proj1 (filter_In _ _ _) I)). Qed.
(* cells of the buddies' and the surface objects' slots; Mario's *)
Lemma c9 : forall i j ch d x, (i = 4 \/ i = 9)%nat -> In j (nth i rs []) -> 104 <= d -> d + size_chunk ch <= 608 ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof.
  intros i j ch d x Hi I D1 D2 L. refine (OtherKeep.hk9 lp pool la PB no so rs k0 m m' i j K Hi I (ne_k0 i j ltac:(lia) I) ch d x _ L). intros z Hz. unfold LidUpd.Dk. lia.
Qed.
Lemma c0 : forall j ch d x, In j (nth 0 rs []) -> 228 <= d -> d + size_chunk ch <= 608 ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof. intros j ch d x I D1 D2 L. exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' j ch d x K I (ne_k0 0%nat j ltac:(lia) I) ltac:(lia) D2 (or_intror D1) L). Qed.
Lemma cg : forall ch id z x, existsb (Pos.eqb id) LidView.NBL = false -> gl G m ch id z = Some x -> gl G m' ch id z = Some x.
Proof. intros ch id z x N H. exact (OtherKeep.hk_gl lp pool la PB no so Gl rs k0 m m' ch id z x K N H). Qed.
Lemma cgb : forall ch id b z x, existsb (Pos.eqb id) LidView.NBL = false -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Some x -> Mem.load ch m' b z = Some x.
Proof. intros ch id b z x N Sb H. pose proof (cg ch id z x N) as Q. unfold gl in Q. rewrite Sb, !CM.load_eq in Q. exact (Q H). Qed.
Lemma Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros j Hj. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ]. exists b, o. exact L.
Qed.
Lemma rr : forall i id l, (i = 4 \/ i = 9)%nat -> ring_runs G m pool la i id = Some l -> ring_runs G m' pool la i id = Some l.
Proof. intros i id l Hi E. rewrite <- E. eapply OtherKeep.ringr_same; eauto using Vc. Qed.
Lemma r9k : forall k, HF.r9 pool la m k -> HF.r9 pool la m' k /\ In k (nth 9 rs []).
Proof.
  intros k (rs1 & R1 & I). rewrite Vr in R1. injection R1 as <-. destruct (OtherKeep.hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs' & R' & E9 & _).
  split; [ exists rs'; split; [ exact R' | rewrite E9; exact I ] | exact I ].
Qed.
Lemma t_S1 : HF.S1 lp pool la m -> HF.S1 lp pool la m'.
Proof.
  intros H s x O Es. destruct (HoldSame.sf_sobj lp m m' s F O) as (O0 & So). rewrite So in Es. destruct (H s x O0 Es) as [-> | (k & Hk & -> & R9 & D)]; [ left; reflexivity | right ].
  exists k. destruct (r9k k R9) as (R9' & I9). split; [ exact Hk | split; [ reflexivity | split; [ exact R9' | ] ] ]. destruct D as [(g & L & T) | (v & l & Rv & I & Q)]; [ left | right ].
  - exists g. split; [ | exact T ]. apply (c9 9%nat k); [ right; reflexivity | exact I9 | vm_compute; discriminate | vm_compute; discriminate | exact L ].
  - exists v, l. exact (conj (Vw v Rv) (conj I Q)).
Qed.
Lemma t_miss : forall c hd s x y z r, HM.wall_hd G m' c hd -> on_list m' hd s -> c = HM.C_STRIP \/ c = HM.C_ENTRY ->
  HM.wall_hd G m c hd /\ on_list m hd s /\ (WallOff.smiss m s x y z r -> WallOff.smiss m' s x y z r).
Proof.
  intros c hd s x y z r Wh Ol Hc. pose proof (NW.wcell_part lp m' c hd s Hc Wh Ol) as Op. destruct (NW.k_wall lp m m' F c hd s Wh Ol Op) as (W0 & O0).
  split; [ exact W0 | split; [ exact O0 | exact (NW.k_miss lp m m' F s x y z r Op) ] ].
Qed.
Lemma t_more : HM.more G m -> HM.more G m'.
Proof.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh)).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists v, pool, la, bk. split; [ exact (Vw v Rv) | split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 4%nat BUDS bk (or_introl eq_refl) Rb) | split; [ | split; [ | split ] ] ] ] ] ].
  - intros k I. pose proof (nth_rr 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) Rb k I) as I4. destruct (Bt k I) as (t & Lt & D). exists t.
    split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; discriminate | vm_compute; discriminate | exact Lt ] | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
    apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; discriminate | vm_compute; discriminate | exact Ls ].
  - assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m c at_ -> HM.off_at G m' c at_).
    { intros c at_ Hc H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (t_miss c hd s x y z q Wh Ol Hc) as (W0 & O0 & T). exact (T (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ intros U N E; exact (Off _ _ (or_intror eq_refl) (W2 U N E)) | ] ].
    intros hd s x y z q Wh Ol A1 A2 A3 A4. destruct (t_miss _ hd s x y z q Wh Ol (or_introl eq_refl)) as (W0 & O0 & T). exact (T (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. destruct (Hy T) as (bs & y & Sb & Ly & By). exists bs, y. split; [ exact Sb | split; [ | exact By ] ].
    apply (cgb _ level_update._gMarioStates); [ vm_compute; reflexivity | exact Sb | exact Ly ].
  - destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lm & _). rewrite Hmo in Sg. injection Sg as <-. rewrite Lm in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hk.
    exists gmo, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact Hmo | split; [ apply (cgb _ OLP._gMarioObject); [ vm_compute; reflexivity | exact Hmo | exact Lm ] | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lr ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lh ].
Qed.
Lemma t_place : BP.bplace G m -> BP.bplace G m'.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & A & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 9%nat _ _ (or_intror eq_refl) R9) | split; [ exact (rr 4%nat _ _ (or_introl eq_refl) R4) | split ] ] ] ].
  - intros k I. pose proof (nth_rr 9%nat _ lk ltac:(unfold OW.NLIST; lia) R9 k I) as I9. destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | ].
    apply (c9 9%nat k); [ right; reflexivity | exact I9 | vm_compute; discriminate | vm_compute; discriminate | exact L ].
  - intros k I. pose proof (nth_rr 4%nat _ bk ltac:(unfold OW.NLIST; lia) R4 k I) as I4.
    assert (Kf : forall d f, 104 <= d -> d + 4 <= 608 -> BP.ldfl m pool (k * OW.OSZ + d) f -> BP.ldfl m' pool (k * OW.OSZ + d) f)
      by (intros d f D1 D2 H; exact (c9 4%nat k Mfloat32 d _ (or_introl eq_refl) I4 D1 D2 H)).
    assert (Ks : LidPlace.bstill m pool (k * OW.OSZ) -> LidPlace.bstill m' pool (k * OW.OSZ))
      by (intros (f & L & Z); exists f; split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | lia | cbn [size_chunk]; lia | exact L ] | exact Z ]).
    destruct (B k I) as (b & w & L & D). exists b, w. split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; discriminate | vm_compute; discriminate | exact L ] | ].
    destruct D as [(E & X1 & X2 & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ lia | lia | exact X1 ] | split; [ apply Kf; [ lia | lia | exact X2 ] | exact (Ks X3) ] ].
    + split; [ exists y, v; split; [ apply Kf; [ lia | lia | exact Y1 ] | split; [ apply Kf; [ lia | lia | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ lia | lia | exact X1 ] | split; [ apply Kf; [ lia | lia | exact X2 ] | split; [ apply Kf; [ lia | lia | exact X3 ] | exact (Ks X4) ] ] ].
Qed.
Lemma t_sav : SavePin.sav_pin G m -> SavePin.sav_pin G m'.
Proof. intros (f & L & B). exists f. split; [ apply cg; [ vm_compute; reflexivity | exact L ] | exact B ]. Qed.
Lemma t_env : BE.buddy_env G m -> BE.buddy_env G m'.
Proof.
  intros E. apply (EnvStage.env_mk lp); [ | exact (t_sav (BE.be_file _ _ E)) ]. constructor.
  - intros bp bs Sb Ss. apply (cgb _ mario._gMarioState); [ vm_compute; reflexivity | exact Sb | exact (BE.be_ptr _ _ E bp bs Sb Ss) ].
  - exact (EnvStage.sf_flr lp m m' F (BE.be_flr _ _ E)).
  - destruct (BE.be_gfx _ _ E) as (bpe & bg & o & S1 & S2 & L). exists bpe, bg, o. split; [ exact S1 | split; [ exact S2 | ] ].
    apply (cgb _ memory._gGfxPoolEnd); [ vm_compute; reflexivity | exact S1 | exact L ].
Qed.
Lemma t_lists : OL.lists_ok G m -> OL.runs_in G pool m L0 k0 -> OL.lists_ok G m'.
Proof.
  intros E (id & b & o & Ic & Il & Sb & Lb). apply (ListRel.lists_nar OL.calm OW.live_bhvs ListRel.wide G m' ListRel.nar_ok).
  - intros p1 l1 rs1 k E1 E2 R1 I. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R1 in R2. injection R2 as <-. exact (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C k I).
  - apply (ListRel.lq_back G k0 pool la Hp Hl ListRel.wide m' L0).
    + apply (X ListRel.wide _ ListRel.bset_wide). apply (ListRel.lq_of G k0 pool la Hp Hl ListRel.wide m L0).
      * exact (ListRel.lists_wide _ _ G m (incl_appl _ (incl_refl _)) E).
      * exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
      * intros L rs1 R1 I. rewrite Vr in R1. injection R1 as <-. destruct (Nat.eq_dec L L0) as [-> | N]; [ reflexivity | destruct (ne_k0 L k0 N I eq_refl) ].
    + destruct S as (b1 & o1 & o2 & L1 & L2). rewrite Lb in L1. injection L1 as <- <-. exists id, b, o2.
      split; [ apply in_or_app; left; exact Ic | exact (conj Il (conj Sb L2)) ].
Qed.
Theorem keep_h5 : forall i, i = HF.Sn0 \/ i = HF.Sn1 -> LidPlace.holdp G m' -> H5 i m -> H5 i m'.
Proof.
  intros i Hi H' (((_ & St & Sv) & Hs) & B & C & D & E).
  assert (Rn : OL.runs_in G pool m L0 k0).
  { destruct E as (p1 & l1 & g1 & rs1 & E1 & E2 & _ & R1 & _ & Q). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Vr in R1. injection R1 as <-. exact (Q L0 k0 Ln Ik). }
  split; [ split; [ split; [ exact H' | split; [ exact (HoldSame.sf_stat lp m m' F St) | exact (t_sav Sv) ] ] | ]
    | split; [ exact (t_more B) | split; [ exact (t_place C) | split; [ exact (t_env D) | exact (t_lists E Rn) ] ] ] ].
  destruct Hi as [-> | ->]; destruct Hs as ((v & Rv & Q) & S0); (split; [ exists v; split; [ exact (Vw v Rv) | exact Q ] | exact (t_S1 S0) ]).
Qed.
End KEEP.

(* ---- 2. one whole update ---- *)
Theorem other_turn : forall i L k id m m', i = HF.Sn0 \/ i = HF.Sn1 -> (L = 6 \/ L = 8 \/ L = 12)%nat -> In id (ScriptEntry.served L) ->
  FS i m -> An m' -> NW.at_turn lp pool la m L k id -> NW.cou lp m m' -> H5 i m'.
Proof.
  intros i L k id m m' Hi HL Sv (HA & H) HA' ((rs & R & Ik) & Rn & _ & Cu) (t & vr & Ev).
  destruct (served_2 L id Sv) as (C1 & C2 & Ns). clear Sv.
  pose proof (NW.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB m HA) as Ph.
  pose proof (BuddyFit.phi_lvl lp bm m Ph) as Lv. pose proof Ph as (_ & _ & _ & (Hgn & _) & _).
  pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & Sf & Sgl & Smo & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (BuddyFit.pool_val lp bm bc oc0 SafeB m PB no HA (ex_intro _ bnp (conj Snp L2))) as (_ & Pv).
  unfold gl in Cu. destruct (Genv.find_symbol G behavior_script._gCurrentObject) as [bco|] eqn:Sco; [ | discriminate Cu ]. rewrite CM.load_eq in Cu.
  destruct H as (H1 & H2). pose proof (proj1 (proj1 H1)) as HH0.
  assert (Wh : exists i0, (0 < i0 < 13)%nat /\ In k (nth i0 rs []) /\ (ScriptHold.need_sp id = true -> (i0 < 12)%nat)).
  { exists L. split; [ lia | split; [ exact Ik | ] ]. intros E. pose proof (Ns E) as Q. apply Nat.eqb_neq in Q. lia. }
  destruct (ScriptEntry.script_hold_ow lp H12 SS0 id pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k C1 C2 Hp Hl Sf Sgl Smo Sco Snp L2 Pv Ssp L1 O W
    (FfWorld.lvl_w_aud _ _ Lv) (FfWorld.lvl_w_tabs _ _ Lv) Hgn Wh Rn Cu
    (FfWorld.lvl_w_cam _ _ Lv) t m' vr Ev HH0) as (H' & K & LK & _ & Vw & S & X).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id0 b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  refine (keep_h5 m m' k fl gol gmo sdp gdi PB no so rs fs L W Smo Gl Ik _ ltac:(lia) K S (SurfSame.lk_sf lp PB no bnp Snp bm m O L2 m' LK) X Vw (NW.an_ow lp bm bc oc0 SafeB m' HA') i Hi H' (conj H1 H2)).
  unfold OL.nt_rings. cbn [In]. lia.
Qed.

(* ---- 3. the walk, with the scripts left ---- *)
Hypothesis Hsp_sa : ObjLoop.step_row G An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_starting_at.
Hypothesis Hsp_ts : ObjLoop.step_row G An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_during_time_stop.
Hypothesis Hmario_turn : forall k m m', FS HF.Sn0 m -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' -> H5 HF.Sn1 m'.
Hypothesis Hrest_turn : forall i L k id m m', (i = HF.Sn0 /\ L = 10%nat) \/ (i = HF.Sn1 /\ (L = 6 \/ L = 8 \/ L = 12)%nat) -> In id (rest L) ->
  FS i m -> An m' -> NW.at_turn lp pool la m L k id -> NW.cou lp m m' -> H5 i m'.
Theorem nonter_rest : OP.call_rel G (FS HF.Sn0) (FS HF.Sn1) OLP._update_non_terrain_objects.
Proof.
  refine (NW.nonter_hold lp H12 SV0 SS0 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Hp Hl Hsp_sa Hsp_ts Hmario_turn _).
  intros i L k id m m' HL H HA' T X. pose proof T as (_ & _ & Is & _). destruct (left_or (ScriptEntry.served L) (NW.scripts L) id Is) as [Sv | Rs].
  - destruct HL as [(-> & ->) | (-> & HL)]; [ destruct ScriptEntry.served_value as (V & _); rewrite V in Sv; destruct Sv | ].
    exact (other_turn HF.Sn1 L k id m m' (or_intror eq_refl) HL Sv H HA' T X).
  - exact (Hrest_turn i L k id m m' HL Rs H HA' T X).
Qed.
End TURN.
