(* ======================================================================= *)
(* NonTerWalk.v -- the non-terrain walk keeps clause H (HoldFrame's         *)
(* Hnonterrain), object by object.                                         *)
(*   H5 i     what is carried: HoldFrame.HH at stage i, HoldMore.more,      *)
(*            BuddyPlace.bplace, BuddyEnv.buddy_env, ObjLists.lists_ok,     *)
(*            MarioStill.mflg (his oFlags); at Sn0 cbs: coll_bud, red_live   *)
(*   scripts L   the scripts a slot of ring L can run: calm, of that list,  *)
(*            with a VM state, and in ring 12 a dry one                    *)
(*   body     the two loops' body: two stores, then his update or (time     *)
(*            stop, frozen) nothing                                        *)
(*   nonter_hold   FS Sn0 before the call gives FS Sn1 after it             *)
(* PROVED here: the loops' own stores, the counter, the frame block, the    *)
(* buddy (BuddyFit.buddy_turn), frozen slots, rings 2 and 5 (empty).        *)
(* LEFT, three named hypotheses: Hsp_sa / Hsp_ts are the SPINE'S rows (its  *)
(* invariant through one object, HeightFrame.Hobj_step_nonterrain, already   *)
(* used there); Hmario_turn is Mario's update; Hother_turn every other       *)
(* script's (rings 10, 6, 8, 12), for real slots only.                     *)
(* THE TABLE for Hother_turn (60 scripts)                                   *)
(* PROVED for all 60 (NonTerTurn.other_turn, pole_turn; ScriptEntry.served_value, NonTerTurn.rest_value):
     ring 6   1Up (gMarioState->numLives++: that byte is LinkWalk.xcs, left
              out of the walk's relation and of Hk), OrangeNumber,
              Hidden1UpInPoleSpawner, YellowCoin,
              CoinFormationSpawn (SetBhv: it names itself a yellow coin; it
              writes raw word 27 of its parent, which no cell of H reads),
              Hidden1UpInPoleTrigger (raw 27 of the slot the nearest-object
              search returns: NearAny.near6, SpawnWalk.nr),
              RedCoin (its init sets parentObj to the nearest coin star or
              NULL: SpawnWalk.np; the second search's script has its first
              word in BuddyEnv.be_rcs),
              HiddenRedCoinStar (StarNat: the action is 0 and the counter < 8
              by ObjWorld.hstar_at, coin #2 is on ring 6 by rc_tie, so the
              init counts >= 1 and neither native spawns a star)
              WingCap, 1UpWalking, Hidden1UpInPole (object_step: sObjFloor is in
              LinkWalk.al4; obj_orient_graph is a leaf, OrientLeaf; the
              graphics pool is out of the walk's relation and of Hk, and
              SpawnWalk.GFP carries BuddyEnv.be_gfx)
     ring 8   all 29 (WaterSplash: SplashNat, its droplets' script is a load
              from sWaterSplashDropletParams; eight of them clear raw word 22 of the parent or of
              Mario, SpawnWalk.c_fun; Fire also writes Mario's prevObj, which
              no cell of H reads)
     ring 12  all (SparkleSpawn, SmallParticle: SparkNat; they spawn only if the free list is
              not empty, so the running slot is never evicted)
              Cannon (its native calls one of the seven entries of
              sOpenedCannonActions, TabDef.TABS: CanNat; gMarioShotFromCannon
              is in LinkWalk.al4)
     ring 10  PoleGrabbing (cur_obj_push_mario_away writes Mario's state x, z,
              which weq, talk and held read: PoleHold.  It needs his object
              within 70 of the pole, and the poles (WMotRLevel.
              wmotr_pole_xz_list) are over 600 from the buddy's box and over
              3900 from the entry (-67, -16), so gate is false)
   ring 0  bhvMario OWN: Hmario_turn.   ring 4  the buddy: PROVED            *)
(* (stars are live nowhere: ObjWorld.star_cut)                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor behavior_script area level_update mario camera save_file surface_load behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.Generic Require ClosedFrame.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop StepFree ObjStep ObjCensus BhvVM BhvStep RenderAnim RenderKeep ClearKeep FfWorld CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require LidPlace SavePin HoldMore HoldTer SurfSame WallOff BuddyPlace BuddyEnv BuddyFit EnvStage EnvUnl NtWalk ObjLists CollBud MarioStill ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module BS := behavior_script.
Module OL := ObjLists.
Module HM := HoldMore.
Module BP := BuddyPlace.
Module BE := BuddyEnv.
Module RA := RenderAnim.
Set Default Timeout 60.

(* ---- 1. the scripts of a ring ---- *)
Definition real_g (tab : list BhvVM.vst) (lv l12 : list ident) (L : nat) : list ident :=
  filter (fun id => existsb (fun st => Pos.eqb (BhvVM.v_s st) id) tab && (negb (Nat.eqb L 12) || OL.mem_i id l12)) (OL.of_ring lv L).
Lemma real_g_in : forall tab lv l12 L id, In id lv -> ObjCensus.list_of id = Z.of_nat L -> (exists st, In st tab /\ BhvVM.v_s st = id) ->
  (L = 12%nat -> In id l12) -> In id (real_g tab lv l12 L).
Proof.
  intros tab lv l12 L id A B (st & I & E) D. unfold real_g. apply filter_In. split; [ exact (OL.of_ring_mk _ _ _ A B) | ].
  apply andb_true_iff. split; [ apply existsb_exists; exists st; split; [ exact I | apply Pos.eqb_eq; exact E ] | ].
  destruct (Nat.eqb L 12) eqn:Q; [ cbn [negb orb]; apply OL.mem_i_in; apply D; apply Nat.eqb_eq; exact Q | reflexivity ].
Qed.
Definition scripts (L : nat) : list ident := real_g BhvVM.vm_tab OL.calm ObjCensus.live12 L.
Lemma scripts_value : scripts 0 = [behavior_data._bhvMario] /\ scripts 2 = [] /\ scripts 5 = []
  /\ scripts 4 = [behavior_data._bhvBobombBuddyOpensCannon] /\ scripts 10 = [behavior_data._bhvPoleGrabbing].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section NT.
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
Notation fblk := (HF.fblk lp SafeB).
Notation SV := (HoldSame.SV lp pool).
Notation SF := (HoldSame.SF lp).

(* every red coin of ring 6 is active (ListRel.red_live), at every stage but Sn1: a collected coin clears its own activeFlags in its own turn
   (ring 6, after Mario's) and stays in the ring until the unload *)
Definition rls (i : HF.stg) (m : mem) : Prop := match i with HF.Sn1 => True | _ => ListRel.red_live G m end.
(* before Mario's update: what the detection left for him (CollBud), and no finished coin among the slots he touches *)
(* and at both stages the play mode is NORMAL: play_mode_normal alone runs the objects, and none of them writes it *)
Definition cbs (i : HF.stg) (m : mem) : Prop := MarioStill.mode0 G m /\ match i with HF.Sn0 => CollBud.coll_bud G bm m /\ ListRel.red_live G m | _ => True end.
Definition H5 (i : HF.stg) (m : mem) : Prop := HH i m /\ HM.more G m /\ BP.bplace G m /\ BE.buddy_env G m /\ OL.lists_ok G m /\ MarioStill.mflg G m /\ cbs i m.
Definition FS (i : HF.stg) (m : mem) : Prop := An m /\ H5 i m.
Lemma hh_late : forall m, HH HF.Sn0 m -> HH HF.Sn1 m.
Proof.
  intros m ((C1 & C2 & C3) & (v & V & Q) & S). split; [ exact (conj C1 (conj C2 (SavePin.pins_weak G m C3))) | split; [ | exact S ] ]. exists v. split; [ exact V | ].
  apply andb_prop in Q as (Q & Q4). apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & _). rewrite Q1, Q3, Q4. reflexivity.
Qed.
Lemma h5_late : forall m, H5 HF.Sn0 m -> H5 HF.Sn1 m.
Proof. intros m (H & A & B & C & D & Ef & (Md & _)). exact (conj (hh_late m H) (conj A (conj B (conj C (conj D (conj Ef (conj Md I))))))). Qed.

(* ---- 2. a step off everything they read ---- *)
(* pr on numerals *)
Ltac kd := apply HoldSame.prb_ok; vm_compute; reflexivity.
Section KEEP.
Variables m m' : mem.
Hypothesis O : OW.obj_w G bm m.
(* the camera changes the view's own cells: SV0 has no more than the rest *)
Hypothesis S : HoldSame.SV0 lp pool m m'.
Hypothesis F : SF m m'.
Hypothesis Eg : gplat G m' = gplat G m.
(* all but gMarioStates, whose x and z the pole's push writes, and the time word *)
Definition kidn : list ident := [OLP._gMarioObject] ++ EnvUnl.two.
Definition kids : list ident := [OLP._gMarioObject; HoldSame.MS; HoldSame.TS] ++ EnvUnl.two.
Lemma kidn_s : forall id, In id kidn -> In id kids.
Proof. intros id I. unfold kidn, kids in *. cbn [app In] in *. tauto. Qed.
Hypothesis K1 : forall id b ch z, In id kidn -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
(* the slots' other cells: SV has all that is read but raw word 66, of which
   the collision walk changes one bit (CollWalk.w66) *)
Hypothesis Kb : forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k.
Lemma K2 : forall ch k d, HoldSame.pr d (size_chunk ch) -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof. exact (proj1 (HoldSame.s0_p _ _ _ _ S)). Qed.
(* gMarioObject alone: what `more' and lists_ok need of the globals *)
Hypothesis Ko : forall b ch z, Genv.find_symbol G OLP._gMarioObject = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Lemma k_gl : forall id ch z, In id kidn -> gl G m' ch id z = gl G m ch id z.
Proof. intros id ch z I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (K1 id b ch z I E). Qed.
Lemma k_rg : OW.rings m' pool la = OW.rings m pool la.
Proof. exact (HoldSame.rings_same lp pool la Hl m m' S). Qed.
Lemma k_runs : forall k id, OW.runs G pool m' k id = OW.runs G pool m k id.
Proof. intros k id. unfold OW.runs, OW.ld32. rewrite !CM.load_eq, K2; [ reflexivity | kd ]. Qed.
Lemma k_rr : forall i id, (i < OW.NLIST)%nat -> forall l, ring_runs G m pool la i id = Some l -> ring_runs G m' pool la i id = Some l.
Proof.
  intros i id Hi l H. destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R. pose proof R as R'. rewrite <- k_rg in R'. unfold ring_runs in *.
  rewrite (ObjLoop.rings_nth _ _ _ _ R i Hi) in H. rewrite (ObjLoop.rings_nth _ _ _ _ R' i Hi). injection H as <-. f_equal. apply filter_ext. intros k. apply k_runs.
Qed.
Lemma k_miss : forall s x y z r, on_part G m' s -> WallOff.smiss m s x y z r -> WallOff.smiss m' s x y z r.
Proof.
  intros s x y z r Op H b o Es. destruct (H b o Es) as (R & w & Rw & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  destruct (HoldSame.sf_s _ _ _ F s Op) as (_ & P & o' & E' & L). rewrite Es in E'. injection E' as <- <-.
  assert (Q : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m' b (Ptrofs.unsigned o + d) = CM.load ch m b (Ptrofs.unsigned o + d)).
  { intros ch d D1 D2. pose proof (size_chunk_pos ch) as Sz. pose proof (Ptrofs.unsigned_range o) as Uo. rewrite !CM.load_eq. specialize (L ch d D1 D2). cbn [Mem.loadv] in L.
    rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d), Ptrofs.unsigned_repr in L by lia. exact L. }
  unfold WallOff.rd_wf in *. rewrite !Q by (cbn [size_chunk]; lia). exact Rw.
Qed.
Lemma k_wall : forall c hd s, HM.wall_hd G m' c hd -> on_list m' hd s -> on_part G m' s -> HM.wall_hd G m c hd /\ on_list m hd s.
Proof. intros c hd s (id & bp & I & Sb & L) Ol _. destruct (HoldSame.sf_t _ _ _ F id bp c hd s I Sb L Ol) as (L0 & O0). split; [ exists id, bp; auto | exact O0 ]. Qed.
Lemma wcell_part : forall c hd s, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.wall_hd G m' c hd -> on_list m' hd s -> on_part G m' s.
Proof.
  intros c hd s Hc (id & bp & I & Sb & L) Ol. exists hd. split; [ | exact Ol ]. exists id, bp, (Ptrofs.repr c). split; [ exact I | split; [ exact Sb | ] ].
  cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr; [ exact L | destruct Hc as [-> | ->]; split; vm_compute; discriminate ].
Qed.
Lemma k_more_v : (forall v, rd_view G m = Some v -> exists w, rd_view G m' = Some w /\ v_unl w = v_unl v /\ v_lids w = v_lids v /\ entry w = entry v
    /\ (HM.at_y w -> HM.at_y v /\ forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY)
    /\ v_act w = v_act v
    /\ (HM.is_dlg (v_act v) -> near (v_ox v) (v_oz v) = true -> HM.dlgv w = HM.dlgv v /\ forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m' b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY)) -> HM.more G m -> HM.more G m'.
Proof.
  intros Kv.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh) & Hd).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  destruct (Kv v Rv) as (w & Rw & Eu & El & Ee & Et & Ea & Ew). exists w, pool, la, bk. split; [ exact Rw | split; [ exact Hp | split; [ exact Hl | split; [ exact (k_rr 4%nat BUDS ltac:(unfold OW.NLIST; lia) bk Rb) | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. destruct (Bt k I) as ((t & Lt & D) & Dn). split; [ | rewrite K2; [ exact Dn | kd ] ]. exists t. split; [ rewrite K2; [ exact Lt | kd ] | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | destruct D as (Bn & Bs) ] ].
    assert (Hk : 0 <= k < OW.NSLOT).
    { destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
      pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R. unfold ring_runs in Rb. rewrite (ObjLoop.rings_nth _ _ _ _ R 4%nat ltac:(unfold OW.NLIST; lia)) in Rb. injection Rb as <-.
      apply filter_In in I as (I & _). exact (ObjLoop.ring_k _ _ _ _ 4%nat _ R ltac:(unfold OW.NLIST; lia) I). }
    destruct (Kb k Hk s Ls) as (y & Ly & By). exists y. split; [ exact Ly | ].
    assert (Q : forall c, Int.and (Int.not (Int.repr 2)) c = c -> Int.and y c = Int.and s c) by (intros c <-; rewrite <- !Int.and_assoc; unfold CollWalk.b66 in By; rewrite By; reflexivity).
    rewrite (Q HM.NPC ltac:(vm_compute; reflexivity)), (Q HM.SIGN ltac:(vm_compute; reflexivity)). exact (conj Bn Bs).
  - assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m c at_ -> HM.off_at G m' c at_).
    { intros c at_ Hc H hd s x y z q W Ol A1 A2 A3 A4. pose proof (wcell_part c hd s Hc W Ol) as Op. destruct (k_wall c hd s W Ol Op) as (W0 & O0). exact (k_miss s x y z q Op (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ rewrite Eu, El, Ee; intros U N E; exact (Off _ _ (or_intror eq_refl) (W2 U N E)) | ] ].
    intros hd s x y z q W Ol A1 A2 A3 A4. pose proof (wcell_part _ hd s (or_introl eq_refl) W Ol) as Op. destruct (k_wall _ hd s W Ol Op) as (W0 & O0). exact (k_miss s x y z q Op (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. destruct (Et T) as (T0 & Ky). destruct (Hy T0) as (bs & y & Sb & Ly & By). exists bs, y. split; [ exact Sb | split; [ | exact By ] ]. rewrite (Ky bs Sb). exact Ly.
  - destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & _ & _ & E5 & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & I1 & Lm & _). rewrite E5 in Sg. injection Sg as <-. rewrite Lm in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) I1) as Hk.
    exists gmo, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact E5 | split; [ rewrite (Ko gmo); [ exact Lm | exact E5 ] | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ rewrite K2; [ exact Lr | kd ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    rewrite K2; [ exact Lh | kd ].
  - intros D. pose proof D as D0. rewrite Ea in D0. pose proof (Hd D0) as (_ & N2 & _). destruct (Ew D0 N2) as (Eq & Ky).
    refine (HM.dlg_mv G m m' v w Eq _ Hd D). intros bs Sb x Lx. rewrite (Ky bs Sb). exact Lx.
Qed.
Lemma k_place : BP.bplace G m -> BP.bplace G m'.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & A & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | split; [ apply k_rr; [ unfold OW.NLIST; lia | exact R9 ] | split; [ apply k_rr; [ unfold OW.NLIST; lia | exact R4 ] | split ] ] ] ].
  - intros k I. destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | rewrite K2; [ exact L | kd ] ].
  - assert (Kf : forall k d f, HoldSame.pr d 4 -> BP.ldfl m pool (k * OW.OSZ + d) f -> BP.ldfl m' pool (k * OW.OSZ + d) f) by (intros k d f D1 H; unfold BP.ldfl; rewrite K2 by exact D1; exact H).
    assert (Ks : forall k, LidPlace.bstill m pool (k * OW.OSZ) -> LidPlace.bstill m' pool (k * OW.OSZ)) by (intros k (f & L & Z); exists f; split; [ rewrite K2 by kd; exact L | exact Z ]).
    intros k I. destruct (B k I) as (b & w & L & D). exists b, w. split; [ rewrite K2; [ exact L | kd ] | ].
    destruct D as [(E & X1 & X2 & Xr & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & Xr & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ kd | exact X1 ] | split; [ apply Kf; [ kd | exact X2 ] | split; [ apply Kf; [ kd | exact Xr ] | exact (Ks k X3) ] ] ].
    + split; [ exists y, v; split; [ apply Kf; [ kd | exact Y1 ] | split; [ apply Kf; [ kd | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ kd | exact X1 ] | split; [ apply Kf; [ kd | exact X2 ] | split; [ apply Kf; [ kd | exact X3 ] | split; [ apply Kf; [ kd | exact Xr ] | exact (Ks k X4) ] ] ] ].
Qed.
Lemma k_env : BE.buddy_env G m -> SavePin.sav_pin G m' -> BE.buddy_env G m'.
Proof.
  intros E Sp. apply (EnvStage.env_mk lp); [ | exact Sp ]. apply (EnvStage.ke_env lp m m'); [ | exact (EnvStage.env_of3 lp m E) ].
  constructor; [ exact F | ]. intros id b I Sb. apply (K1 id b); [ unfold kidn; apply in_or_app; right; exact I | exact Sb ].
Qed.
Lemma k_lists : OL.lists_ok G m -> OL.lists_ok G m'.
Proof.
  apply OL.lists_g_same.
  - intros p1 l1 E1 E2. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exact k_rg.
  - intros gmo Sg. apply Ko. exact Sg.
  - intros p1 k E1 _. rewrite Hp in E1. injection E1 as <-. apply K2; kd.
Qed.
Lemma k_mf : MarioStill.mflg G m -> MarioStill.mflg G m'.
Proof.
  apply MarioStill.mf_same.
  - intros gmo Sg. apply Ko. exact Sg.
  - intros p1 g k f E1 _ _ _ L. rewrite Hp in E1. injection E1 as <-. rewrite <- L. apply K2; kd.
Qed.
Lemma k_md : MarioStill.mode0 G m -> MarioStill.mode0 G m'.
Proof. intros H b Sb. rewrite (K1 level_update._sCurrPlayMode b Mint16signed 0 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))) Sb). exact (H b Sb). Qed.
(* and the time word *)
Hypothesis Kt : forall b ch z, Genv.find_symbol G HoldSame.TS = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Lemma k_ts : gl G m' Mint32 HoldSame.TS 0 = gl G m Mint32 HoldSame.TS 0.
Proof. unfold gl. destruct (Genv.find_symbol G HoldSame.TS) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (Kt b _ _ eq_refl). Qed.
Lemma k_time : forall v, rd_view G m = Some v -> zu (gl G m' Mint32 HoldSame.TS 0) = Some (v_time v).
Proof. intros v V. rewrite k_ts. exact (proj1 (HoldSame.view_t lp pool la Hp Hl m v V)). Qed.
(* and gMarioStates *)
Hypothesis Km : forall b ch z, Genv.find_symbol G HoldSame.MS = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Lemma k_ms : forall ch z, gl G m' ch HoldSame.MS z = gl G m ch HoldSame.MS z.
Proof. intros ch z. unfold gl. destruct (Genv.find_symbol G HoldSame.MS) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (Km b ch z eq_refl). Qed.
Hypothesis Sv : SV m m'.
Lemma k_view : forall v, rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros v V. destruct (HoldSame.view_t lp pool la Hp Hl m v V) as (T & X & Z).
  rewrite (HoldSame.sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O Sv V); [ destruct v; reflexivity | | | ];
    first [ rewrite k_ts | rewrite k_ms ]; assumption.
Qed.
Lemma k_hh : forall i, i = HF.Sn0 \/ i = HF.Sn1 -> HH i m -> HH i m'.
Proof.
  intros i Hi H. assert (V : exists v, rd_view G m = Some v) by (destruct Hi as [-> | ->]; destruct H as (_ & (v & V & _) & _); exists v; exact V). destruct V as (v & V).
  refine (HoldSame.hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m m' (v_time v) O Sv F Eg _ (k_time v V) _ _ H).
  - intros z _. apply k_ms.
  - intros w W. rewrite V in W. injection W as <-. split; reflexivity.
  - intros [E | E]; destruct Hi as [-> | ->]; discriminate E.
Qed.
Lemma k_more : HM.more G m -> HM.more G m'.
Proof.
  apply k_more_v. intros v V. exists v. split; [ exact (k_view v V) | ]. do 3 (split; [ reflexivity | ]). split; [ intros T; exact (conj T (fun b Sb => Km b _ _ Sb)) | ].
  split; [ reflexivity | intros _ _; exact (conj eq_refl (fun b Sb => Km b _ _ Sb)) ].
Qed.
Lemma k_red : ListRel.red_live G m -> ListRel.red_live G m'.
Proof.
  intros (p1 & l1 & rs & E1 & E2 & R & Q). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  exists pool, la, rs. split; [ exact Hp | split; [ exact Hl | split; [ rewrite k_rg; exact R | ] ] ]. intros k I T. destruct (Q k I T) as (b & o & L & A).
  exists b, o. split; [ rewrite K2 by kd; exact L | ]. intros Sr p1 E1. pose proof E1 as E2. rewrite Hp in E2. injection E2 as <-. destruct (A Sr pool E1) as (g & Lg & T1).
  exists g. split; [ rewrite K2 by kd; exact Lg | exact T1 ].
Qed.
Lemma k_rls : forall i, rls i m -> rls i m'.
Proof. intros i. destruct i; first [ exact k_red | exact (fun x => x) ]. Qed.
(* the detection's words, beyond SV *)
Hypothesis Kc : forall ch k d, 4 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Lemma k_cbs : forall i, cbs i m -> cbs i m'.
Proof.
  intros i Cb. assert (X : CollBud.coll_bud G bm m -> CollBud.coll_bud G bm m').
  { apply (CollBud.bud_same G bm m m' pool la Hp Hl O k_rg); [ exact (Km bm Mint32 MARIOOBJ_OFF Hbm_sym) | ]. exact Kc. }
  destruct Cb as (Md & Cb). split; [ exact (k_md Md) | ]. destruct i; first [ exact (conj (X (proj1 Cb)) (k_red (proj2 Cb))) | exact I ].
Qed.
Theorem k_h5a : forall i, i = HF.Sn0 \/ i = HF.Sn1 -> H5 i m -> H5 i m'.
Proof.
  intros i Hi (A & B & C & D & E & Ef & Cb). pose proof (k_hh i Hi A) as A'. split; [ exact A' | split; [ exact (k_more B) | split; [ exact (k_place C) | split; [ | split; [ | split; [ exact (k_mf Ef) | exact (k_cbs i Cb) ] ] ] ] ] ].
  - exact (k_env D (proj1 (proj2 (proj2 (proj1 A'))))).
  - exact (k_lists E).
Qed.
End KEEP.
Theorem k_h5 : forall m m', OW.obj_w G bm m -> SV m m' -> SF m m' -> gplat G m' = gplat G m ->
  (forall id b ch z, In id kids -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall ch k d, 4 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d)) ->
  forall i, i = HF.Sn0 \/ i = HF.Sn1 -> H5 i m -> H5 i m'.
Proof.
  intros m m' O S F Eg K1 K2. refine (k_h5a m m' O S F Eg _ _ _ _ _ S K2).
  - intros id b ch z I. exact (K1 id b ch z (kidn_s id I)).
  - intros k _ x L. exists x. split; [ rewrite (K2 Mint32 k 400) by (cbn [size_chunk]; lia); exact L | reflexivity ].
  - intros b ch z. apply (K1 OLP._gMarioObject b ch z). unfold kids. cbn. tauto.
  - intros b ch z. apply (K1 HoldSame.TS b ch z). unfold kids. cbn. tauto.
  - intros b ch z. apply (K1 HoldSame.MS b ch z). unfold kids. cbn. tauto.
Qed.

(* H5 beside HH (HoldFrame's EX): a step that leaves alone what they read *)
Definition EX (i : HF.stg) (m : mem) : Prop := HM.more G m /\ BP.bplace G m /\ BE.buddy_env G m /\ OL.lists_ok G m /\ MarioStill.mflg G m /\ rls i m.
Lemma rls_live : forall i m, i <> HF.Sn1 -> rls i m = ListRel.red_live G m.
Proof. intros i m N. destruct i; try reflexivity. destruct (N eq_refl). Qed.
Theorem k_ex : forall m m', OW.obj_w G bm m -> SV m m' -> SF m m' ->
  (forall id b ch z, In id kids -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k) ->
  forall i, EX i m -> EX i m'.
Proof.
  intros m m' O S F K1 Kb i (B & C & D & E & Ef & Rl).
  assert (Kn : forall id b ch z, In id kidn -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros id b ch z I; exact (K1 id b ch z (kidn_s id I))).
  assert (Km : forall b ch z, Genv.find_symbol G HoldSame.MS = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z; apply (K1 HoldSame.MS b ch z); unfold kids; cbn; tauto).
  assert (Kt : forall b ch z, Genv.find_symbol G HoldSame.TS = Some b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros b ch z; apply (K1 HoldSame.TS b ch z); unfold kids; cbn; tauto).
  split; [ | split; [ | split ] ].
  - exact (k_more m m' O S F Kb (fun b ch z => Kn OLP._gMarioObject b ch z (or_introl eq_refl)) Kt Km S B).
  - exact (k_place m m' O S C).
  - eapply k_env; [ exact F | exact Kn | exact D | exact (HoldSame.sv_sav0 lp pool m m' (HoldSame.sv_sv0 lp pool m m' S) (BE.be_file _ _ D)) ].
  - split; [ exact (k_lists m m' S (fun b ch z => Kn OLP._gMarioObject b ch z (or_introl eq_refl)) E) | split; [ exact (k_mf m m' S (fun b ch z => Kn OLP._gMarioObject b ch z (or_introl eq_refl)) Ef) | exact (k_rls m m' S i Rl) ] ].
Qed.
(* EX, with w = true also the play mode: what the objects phase carries (HoldAll); at a frame's bounds the mode is free *)
Definition EXm (w : bool) (i : HF.stg) (m : mem) : Prop := EX i m /\ (w = true -> MarioStill.mode0 G m).
Theorem k_exm : forall w m m', OW.obj_w G bm m -> SV m m' -> SF m m' ->
  (forall id b ch z, In id kids -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k) ->
  forall i, EXm w i m -> EXm w i m'.
Proof.
  intros w m m' O S F K1 Kb i (H & Md). split; [ exact (k_ex m m' O S F K1 Kb i H) | ].
  intros W. exact (k_md m m' (fun id b ch z I => K1 id b ch z (kidn_s id I)) (Md W)).
Qed.

(* ---- 3. a store to a global nobody reads; the frame block; the flags ---- *)
Lemma an_ow : forall m, An m -> OW.obj_w G bm m.
Proof. exact (pj_ow lp bm bc oc0 SafeB ClearKeep.pf_off). Qed.
Lemma an_ph : forall m, An m -> RenderKeep.phiw lp bm m.
Proof. exact (pj_ph lp bm bc oc0 SafeB ClearKeep.pf_off). Qed.
Lemma glob_h5 : forall i id bg ch z x m m', i = HF.Sn0 \/ i = HF.Sn1 -> Genv.find_symbol G id = Some bg ->
  existsb (Pos.eqb id) (kids ++ hids) = false -> Mem.store ch m bg z x = Some m' -> An m -> H5 i m -> H5 i m'.
Proof.
  intros i id bg ch z x m m' Hi Sg Q St HA H. pose proof (an_ow m HA) as O. pose proof (an_ph m HA) as Ph.
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> b <> bg).
  { intros b N ->. pose proof (Genv.genv_symb_range G _ Sg) as R. unfold Ple, Plt in *. lia. }
  assert (Ne : forall id' b, In id' (kids ++ hids) -> Genv.find_symbol G id' = Some b -> b <> bg).
  { intros id' b I Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as X. subst id'.
    assert (Y : existsb (Pos.eqb id) (kids ++ hids) = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  assert (Lo : forall ch' b z', b <> bg -> Mem.load ch' m' b z' = Mem.load ch' m b z') by (intros ch' b z' N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b => b = bg) m m' O) as (S & F & Eg & _).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - exact Lo.
  - intros id' b I Sb. exact (Ne id' b (in_or_app _ _ _ (or_intror I)) Sb).
  - apply (Ne HoldSame.MS bm); [ apply in_or_app; left; unfold kids; cbn; tauto | exact Hbm_sym ].
  - intros id' bg' b o [-> | ->] Sg' L; apply Dy; [ exact (cam_dyn lp bm m Ph bg' b o Sg' L) | exact (pool_dyn lp bm m O bg' b o Sg' L) ].
  - refine (k_h5 m m' O S F Eg _ _ i Hi H).
    + intros id' b ch' z' I Sb. apply Lo. exact (Ne id' b (in_or_app _ _ _ (or_introl I)) Sb).
    + intros ch' k d _ _. apply Lo. apply (Ne OLP._gObjectPool pool); [ | exact Hp ]. apply in_or_app. right. unfold hids, hid0. cbn. tauto.
Qed.
Lemma blind_h5 : forall i b m m', i = HF.Sn0 \/ i = HF.Sn1 -> An m -> H5 i m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> H5 i m'.
Proof.
  intros i b m m' Hi HA H (g & Hc & Hs & Hgb) U.
  assert (K : forall ch b' z, ~ g b' = None -> Mem.load ch m' b' z = Mem.load ch m b' z).
  { intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    - destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    - intros j _ ->. exact (M Hgb). }
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b' => g b' = None) m m' (an_ow m HA) (Mem.unchanged_on_nextblock _ _ _ U) K
    (fun id b' _ Sb => Hs id b' Sb) (Hs _ bm Hbm_sym)) as (S & F & Eg & _).
  { intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L). }
  refine (k_h5 m m' (an_ow m HA) S F Eg _ _ i Hi H).
  - intros id b' ch z _ Sb. exact (K ch b' z (Hs id b' Sb)).
  - intros ch k d _ _. exact (K ch pool _ (Hs _ pool Hp)).
Qed.
Lemma flg_h5 : forall i go k x m m', i = HF.Sn0 \/ i = HF.Sn1 -> Genv.find_symbol G BS._gCurrentObject = Some go ->
  Mem.store Mint16signed m pool (k * OW.OSZ + 2) x = Some m' -> An m -> H5 i m -> H5 i m'.
Proof.
  intros i go k x m m' Hi Sgo St HA H. pose proof (an_ow m HA) as O. pose proof (an_ph m HA) as Ph.
  assert (Nb : Ple (Mem.nextblock m) (Mem.nextblock m')) by (rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl).
  assert (K2 : forall ch j d, 4 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d)).
  { intros ch j d D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ St). right. pose proof (size_chunk_pos ch). unfold OW.OSZ. cbn [size_chunk]. lia. }
  assert (KL : forall ch b z, b <> go -> (b = pool -> exists j d, pd d (size_chunk ch) /\ z = j * OW.OSZ + d) -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros ch b z _ N. destruct (eq_block b pool) as [E | E]; [ | apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact E ].
    destruct (N E) as (j & d & D & ->). subst b. unfold pd in D. pose proof (size_chunk_pos ch). apply K2; lia. }
  pose proof (HoldTer.two_sv lp bm pool Hp go m m' Sgo Ph KL) as S.
  assert (F : SF m m').
  { destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no1 & so & Np & _ & (b2 & S2 & L2) & _).
    refine (SurfSame.lk_sf lp P no1 b2 S2 bm m (an_ow m HA) L2 m' _).
    exact (HoldTer.two_lk lp bm pool Hp go m m' Sgo (an_ow m HA) Nb KL P no1 b2 S2 L2). }
  refine (k_h5 m m' O S F _ _ K2 i Hi H).
  - unfold gplat. apply (HoldTer.two_gl lp pool Hp go m m' Sgo KL); vm_compute; reflexivity.
  - intros id b ch z I Sb. apply (Mem.load_store_other _ _ _ _ _ _ St). left. intros ->. pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as X. subst id.
    unfold kids in I. cbn in I. repeat (destruct I as [I | I]; [ vm_compute in I; discriminate I | ]). exact I.
Qed.

(* ---- 4. the loops' body ---- *)
Definition cou (m : mem) (m' : mem) : Prop := exists t vr, eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr.
Definition loops : list function := [OLP.f_update_objects_starting_at; OLP.f_update_objects_during_time_stop].
Lemma body : forall f, In f loops -> forall k le m t le' m' out, 0 <= k < OW.NSLOT -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
  exists go m1 i m2, Genv.find_symbol G BS._gCurrentObject = Some go /\ pool <> go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
    /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m2 /\ (m' = m2 \/ cou m2 m').
Proof.
  intros f If k le m t le' m' out Hk Hv Hx.
  assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
  assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Go : forall r, exec_stmt function_entry2 G empty_env le m (Ssequence ObjStep.GCO_ASG r) t le' m' out ->
    exists go m1 t2, Genv.find_symbol G BS._gCurrentObject = Some go /\ pool <> go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
      /\ BhvStep.cur go pool (k * OW.OSZ) m1 /\ exec_stmt function_entry2 G empty_env le m1 r t2 le' m' out).
  { intros r X. apply RA.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
      [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
    destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & S1 & -> & _). exists go, m1, t2.
    split; [ exact Sgo | split; [ | split; [ exact S1 | split; [ | exact X2 ] ] ] ].
    - intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as X. vm_compute in X. discriminate X.
    - unfold BhvStep.cur. rewrite (Mem.load_store_same _ _ _ _ _ _ S1). reflexivity. }
  assert (Fl : forall go m1 ta tb tc rhs r le1 t1 le2 out1, Genv.find_symbol G BS._gCurrentObject = Some go -> pool <> go -> BhvStep.cur go pool (k * OW.OSZ) m1 ->
    tc <> ta -> typeof rhs = tint -> exec_stmt function_entry2 G empty_env le1 m1 (Ssequence (ObjStep.FLG ta tb tc rhs) r) t1 le2 m' out1 ->
    exists i m2 le3 t3, Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m2 /\ exec_stmt function_entry2 G empty_env le3 m2 r t3 le2 m' out1).
  { intros go m1 ta tb tc rhs r le1 t1 le2 out1 Sgo Npg Hc Nt Ty X. apply RA.seq_inv in X as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)].
    - destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ rhs _ _ _ _ _ _ Sgo Hoc Npg Nt Ty Hc X3) as (i & S & _). exists i, m3, le3, t4. exact (conj S X4).
    - destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ rhs _ _ _ _ _ _ Sgo Hoc Npg Nt Ty Hc X3) as (_ & _ & E). exfalso. exact (Xn E). }
  destruct If as [<- | [<- | []]].
  - rewrite ObjStep.sa_shape in Hx. destruct (Go _ Hx) as (go & m1 & t2 & Sgo & Npg & S1 & Hc & X2).
    assert (Ne3 : OLP._t'3 <> OLP._t'1) by (vm_compute; discriminate).
    destruct (Fl go m1 OLP._t'1 OLP._t'2 OLP._t'3 (ObjStep.OR5 OLP._t'3) _ _ _ _ _ Sgo Npg Hc Ne3 eq_refl X2) as (i & m2 & le3 & t3 & S2 & X3).
    exists go, m1, i, m2. do 4 (split; [ assumption | ]). right.
    apply RA.seq_inv in X3 as [(t4 & le4 & m4 & t5 & X4 & X5) | (X4 & _)].
    + destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X4) as ((vr & Ev) & _). inv X5. exists t4, vr. exact Ev.
    + destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X4) as ((vr & Ev) & _). eexists _, vr. exact Ev.
  - change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with ObjStep.TSL in Hx. rewrite ObjStep.ts_shape in Hx. destruct ObjStep.ts_pure as (P1 & P2).
    destruct (Go _ Hx) as (go & m1 & t2 & Sgo & Npg & S1 & Hc & X2).
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)]; [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3))) ].
    destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3) as (-> & _).
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)]; [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5))) ].
    destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5) as (-> & _).
    assert (X7 : exists le7 t7 o7, exec_stmt function_entry2 G empty_env le5 m1 (Sifthenelse (Etempvar OLP._unfrozen tint)
                 (Ssequence (ObjStep.FLG OLP._t'6 OLP._t'7 OLP._t'8 (ObjStep.OR5 OLP._t'8)) ObjStep.CALL)
                 (ObjStep.FLG OLP._t'3 OLP._t'4 OLP._t'5 (ObjStep.AND5 OLP._t'5))) t7 le7 m' o7).
    { apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & _)]; [ inv X8 | ]; eexists _, _, _; exact X7. }
    destruct X7 as (le7 & t7 & o7 & X7). apply RA.if_inv in X7 as (cv & bb & _ & _ & XX). destruct bb.
    + assert (Ne3 : OLP._t'8 <> OLP._t'6) by (vm_compute; discriminate).
      destruct (Fl go m1 OLP._t'6 OLP._t'7 OLP._t'8 (ObjStep.OR5 OLP._t'8) _ _ _ _ _ Sgo Npg Hc Ne3 eq_refl XX) as (i & m2 & le8 & t8 & S2 & X8).
      exists go, m1, i, m2. do 4 (split; [ assumption | ]). right. destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X8) as ((vr & Ev) & _). exists t8, vr. exact Ev.
    + assert (Ne5 : OLP._t'5 <> OLP._t'3) by (vm_compute; discriminate).
      destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.AND5 OLP._t'5) _ _ _ _ _ _ Sgo Hoc Npg Ne5 eq_refl Hc XX) as (i & S2 & _).
      exists go, m1, i, m'. do 4 (split; [ assumption | ]). left. reflexivity.
Qed.

(* ---- 5. the rows, for real slots only ---- *)
(* slot k of ring L is the one being updated; it runs id, one of the ring's *)
Definition at_turn (m : mem) (L : nat) (k : Z) (id : ident) : Prop :=
  (exists rs, OW.rings m pool la = Some rs /\ In k (nth L rs [])) /\ OW.runs G pool m k id = true /\ In id (scripts L)
  /\ gl G m Mint32 BS._gCurrentObject 0 = Some (OW.slot_v pool k).
(* the stage before and after ring L's objects *)
Definition si (L : nat) : HF.stg := if Nat.eqb L 10 || Nat.eqb L 0 then HF.Sn0 else HF.Sn1.
(* THE SPINE'S ROW as the walk asks it: the invariant through one object of
   ring L, from a memory where the walk's own H5 holds at that ring's stage.
   PROVED in TurnRow (from Hobj_cou_nt and the turns of TurnTab.turn_scripts) *)
Definition step_sp (f : function) : Prop :=
  forall L v le m t le' m' out, In L OL.nt_rings -> FS (si L) m -> ObjLoop.in_ring_l G bm ObjLoop.nt_ls m (ObjLoop.head_v la L) v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some (ObjLoop.head_v la L) ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    An m' /\ ObjLoop.in_ring_l G bm ObjLoop.nt_ls m' (ObjLoop.head_v la L) v.
Hypothesis Hsp_sa : step_sp OLP.f_update_objects_starting_at.
Hypothesis Hsp_ts : step_sp OLP.f_update_objects_during_time_stop.
(* Mario's update: mario-hold's work *)
Hypothesis Hmario_turn : forall k m m', FS HF.Sn0 m -> An m' -> at_turn m 0 k behavior_data._bhvMario -> cou m m' -> H5 HF.Sn1 m'.
(* every other object's: the poles before him, rings 6, 8, 12 after him; the
   spine's invariant after the turn is the step row's *)
Hypothesis Hother_turn : forall i L k id m m', (i = HF.Sn0 /\ L = 10%nat) \/ (i = HF.Sn1 /\ (L = 6 \/ L = 8 \/ L = 12)%nat) ->
  FS i m -> An m' -> at_turn m L k id -> cou m m' -> H5 i m'.

Lemma cur_gl : forall go k m, Genv.find_symbol G BS._gCurrentObject = Some go -> BhvStep.cur go pool (k * OW.OSZ) m -> gl G m Mint32 BS._gCurrentObject 0 = Some (OW.slot_v pool k).
Proof. intros go k m S C. unfold gl. rewrite S, CM.load_eq. exact C. Qed.
Lemma runs_mk : forall m k id b o, Genv.find_symbol G id = Some b -> Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> OW.runs G pool m k id = true.
Proof. intros m k id b o S L. unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. rewrite S. apply Pos.eqb_refl. Qed.
Lemma script_of : forall m L k rs, An m -> OL.lists_ok G m -> In L OL.nt_rings -> OW.rings m pool la = Some rs -> In k (nth L rs []) ->
  exists id, In id (scripts L) /\ OW.runs G pool m k id = true.
Proof.
  intros m L k rs HA (p1 & l1 & gmo & rs1 & E1 & E2 & _ & R1 & _ & W) HL R Hk. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  rewrite R in R1. injection R1 as <-. destruct (W L k HL Hk) as (id & b & o & A & B & Sb & Ld). exists id. split; [ | exact (runs_mk m k id b o Sb Ld) ].
  destruct (an_ow m HA) as (p1 & l1 & fl & gol & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R in R1. injection R1 as <-.
  assert (HLt : (L < OW.NLIST)%nat) by (unfold OL.nt_rings in HL; cbn [In] in HL; unfold OW.NLIST; lia).
  apply real_g_in; [ exact A | exact B | | ].
  - assert (Ic : In k (concat rs)).
    { apply in_concat. exists (nth L rs []). split; [ | exact Hk ]. apply nth_In. destruct (le_lt_dec (length rs) L) as [Q | Q]; [ | exact Q ].
      rewrite nth_overflow in Hk by exact Q. destruct Hk. }
    destruct (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k Ic) as (st & I & (b' & Sb' & L') & _). exists st. split; [ exact I | ].
    rewrite Ld in L'. injection L' as Eb _. subst b'. exact (Genv.genv_vars_inj G _ _ Sb' Sb).
  - intros ->. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C k Hk) as (id' & b' & o' & I & Sb' & L'). rewrite Ld in L'. injection L' as Eb _. subst b'.
    rewrite (Genv.genv_vars_inj G _ _ Sb Sb'). exact I.
Qed.
Lemma buddy_lists : forall m m' k0, OL.lists_ok G m -> OW.runs G pool m k0 BUDS = true -> OW.runs G pool m' k0 BUDS = true ->
  BuddyFit.kept_lists lp pool la k0 m m' -> OL.lists_ok G m'.
Proof.
  intros m m' k0 (p1 & l1 & gmo & rs & E1 & E2 & E3 & R & (km & Ek & Lk) & W) Rn Rn' (KR & KM & KC & _). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  exists pool, la, gmo, rs. do 3 (split; [ assumption | ]). split; [ rewrite KR; exact R | split; [ exists km; split; [ exact Ek | rewrite (KM gmo E3); exact Lk ] | ] ].
  intros L k HL Hk. destruct (W L k HL Hk) as (id & b & o & A & B & Sb & Ld).
  assert (Hr : 0 <= k < OW.NSLOT) by (refine (ObjLoop.ring_k _ _ _ _ _ _ R _ Hk); unfold OL.nt_rings in HL; cbn [In] in HL; unfold OW.NLIST; lia).
  destruct (Z.eq_dec k k0) as [-> | N].
  - destruct (OL.runs_load _ _ _ _ _ Rn) as (b1 & o1 & S1 & L1). destruct (OL.runs_load _ _ _ _ _ Rn') as (b2 & o2 & S2 & L2).
    rewrite Ld in L1. injection L1 as Eb _. subst b1. rewrite S1 in S2. injection S2 as <-. exists id, b, o2. exact (conj A (conj B (conj Sb L2))).
  - exists id, b, o. split; [ exact A | split; [ exact B | split; [ exact Sb | rewrite (proj1 (KC k Hr N)); exact Ld ] ] ].
Qed.

(* he is not the buddy, and the buddy's turn leaves the others' oFlags *)
Lemma buddy_md : forall m m' k0, BuddyFit.kept_lists lp pool la k0 m m' -> MarioStill.mode0 G m -> MarioStill.mode0 G m'.
Proof. intros m m' k0 (_ & _ & _ & K) H b Sb. rewrite (K b Sb). exact (H b Sb). Qed.
Lemma buddy_mf : forall m m' k0 rs L, An m -> OW.rings m pool la = Some rs -> In k0 (nth L rs []) -> (0 < L)%nat ->
  BuddyFit.kept_lists lp pool la k0 m m' -> MarioStill.mflg G m -> MarioStill.mflg G m'.
Proof.
  intros m m' k0 rs L HA R Ik HL (KR & KM & KC & _). apply MarioStill.mf_same; [ exact KM | ]. intros p1 g k f E1 Sg Hk Lg Lf. rewrite Hp in E1. injection E1 as <-.
  rewrite <- Lf. apply (KC k Hk). intros ->.
  destruct (an_ow m HA) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & Smo & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-. rewrite Sg in Smo. injection Smo as <-.
  destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lm & _). pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ R ltac:(unfold OW.NLIST; lia) I1) as Hkm.
  rewrite Lg in Lm. assert (E : OW.slot_v pool k0 = OW.slot_v pool km) by congruence. apply CollWalk.slot_inj in E; [ subst km | exact Hk | exact Hkm ].
  exact (CollWalk.nodup_disj rs 0 L k0 Nr ltac:(lia) I1 Ik).
Qed.

(* ---- 6. one object's step ---- *)
Definition so (L : nat) : HF.stg := if Nat.eqb L 10 then HF.Sn0 else HF.Sn1.
Lemma si_n : forall L, si L = HF.Sn0 \/ si L = HF.Sn1.
Proof. intros L. unfold si. destruct (_ || _); auto. Qed.
Lemma si_so : forall L m, H5 (si L) m -> H5 (so L) m.
Proof. intros L m H. unfold si, so in *. destruct (Nat.eqb L 10); [ exact H | ]. cbn [orb] in H. destruct (Nat.eqb L 0); [ exact (h5_late m H) | exact H ]. Qed.
Lemma one : forall f, In f loops -> forall L k rs le m t le' m' out, In L OL.nt_rings -> FS (si L) m -> An m' -> OW.rings m pool la = Some rs -> In k (nth L rs []) ->
  le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out -> H5 (so L) m'.
Proof.
  intros f If L k rs le m t le' m' out HL (HA & H) HA' R Hk Hv Hx.
  assert (HLt : (L < OW.NLIST)%nat) by (unfold OL.nt_rings in HL; cbn [In] in HL; unfold OW.NLIST; lia).
  pose proof (ObjLoop.ring_k _ _ _ _ _ _ R HLt Hk) as Hr.
  destruct (body f If k le m t le' m' out Hr Hv Hx) as (go & m1 & i & m2 & Sgo & Npg & S1 & S2 & D).
  destruct (ObjStep.gco_step lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1 Sgo Hp S1 HA) as (HA1 & Hc1 & R1).
  destruct (ObjStep.flg_step lp bm Hbm_sym bc oc0 SafeB Hbc_sym go pool k m1 m2 i Hp Npg S2 HA1 Hc1) as (HA2 & Hc2 & R2).
  pose proof (glob_h5 (si L) BS._gCurrentObject go _ 0 _ m m1 (si_n L) Sgo ltac:(vm_compute; reflexivity) S1 HA H) as Hm1.
  pose proof (flg_h5 (si L) go k _ m1 m2 (si_n L) Sgo S2 HA1 Hm1) as Hm2.
  destruct D as [-> | X]; [ exact (si_so L m2 Hm2) | ].
  assert (R' : OW.rings m2 pool la = Some rs) by (rewrite (R2 la Hl), (R1 la Hl); exact R).
  destruct (script_of m2 L k rs HA2 (proj1 (proj2 (proj2 (proj2 (proj2 Hm2))))) HL R' Hk) as (id & Is & Rn).
  assert (T : at_turn m2 L k id) by exact (conj (ex_intro _ rs (conj R' Hk)) (conj Rn (conj Is (cur_gl go k m2 Sgo Hc2)))).
  destruct scripts_value as (V0 & V2 & V5 & V4 & _).
  unfold OL.nt_rings in HL. cbn [In] in HL. destruct HL as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]].
  - exact (Hother_turn HF.Sn0 10 k id m2 m' (or_introl (conj eq_refl eq_refl)) (conj HA2 Hm2) HA' T X).
  - pose proof Is as I0. rewrite V0 in I0. destruct I0 as [<- | []]. exact (Hmario_turn k m2 m' (conj HA2 Hm2) HA' T X).
  - rewrite V5 in Is. destruct Is.
  - pose proof Is as I0. rewrite V4 in I0. destruct I0 as [<- | []]. destruct X as (t2 & vr & Ev). destruct Hm2 as (A & B & C & D & E & Ef & (Md & _)). destruct T as (T1 & _ & _ & T4).
    destruct (BuddyFit.buddy_turn lp H12 SV0 SS0 bm bc oc0 SafeB Hbm_sym pool la Hp Hl HF.Sn1 m2 k t2 m' vr (or_intror eq_refl) HA2 A B C D (conj T1 (conj Rn T4)) Ev)
      as (A' & B' & _ & C' & D' & (_ & Rn' & _) & KL).
    exact (conj A' (conj B' (conj C' (conj D' (conj (buddy_lists m2 m' k E Rn Rn' KL) (conj (buddy_mf m2 m' k rs 4%nat HA2 R' Hk ltac:(lia) KL Ef) (conj (buddy_md m2 m' k KL Md) I))))))).
  - rewrite V2 in Is. destruct Is.
  - exact (Hother_turn HF.Sn1 6 k id m2 m' (or_intror (conj eq_refl (or_introl eq_refl))) (conj HA2 Hm2) HA' T X).
  - exact (Hother_turn HF.Sn1 8 k id m2 m' (or_intror (conj eq_refl (or_intror (or_introl eq_refl)))) (conj HA2 Hm2) HA' T X).
  - exact (Hother_turn HF.Sn1 12 k id m2 m' (or_intror (conj eq_refl (or_intror (or_intror eq_refl)))) (conj HA2 Hm2) HA' T X).
Qed.

(* ---- 7. the walk ---- *)
(* Mario's ring: Sn0 at his node, Sn1 at the head after him *)
Definition Pi (L : nat) (v : val) (m : mem) : Prop := v = ObjLoop.head_v la L /\ FS (so L) m \/ FS (si L) m /\ exists k, v = OW.slot_v pool k.
Lemma pool_la : pool <> la.
Proof. intros E. rewrite E in Hp. pose proof (Genv.genv_vars_inj G _ _ Hp Hl) as X. vm_compute in X. discriminate X. Qed.
Lemma head_inj : forall i j, (i < 13)%nat -> (j < 13)%nat -> ObjLoop.head_v la i = ObjLoop.head_v la j -> i = j.
Proof.
  intros i j Hi Hj E. unfold ObjLoop.head_v in E. apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E. cbv beta iota in E.
  rewrite !Ptrofs.unsigned_repr in E by (rewrite ObjLoop.maxu; unfold OW.NODESZ; lia). unfold OW.NODESZ in E. lia.
Qed.
Lemma ring_at : forall L m v, In L OL.nt_rings -> ObjLoop.in_ring G bm m (ObjLoop.head_v la L) v ->
  exists rs k, OW.rings m pool la = Some rs /\ In k (nth L rs []) /\ v = OW.slot_v pool k.
Proof.
  intros L m v HL (p1 & l1 & rs & i & k & (E1 & E2 & fl & gol & gmo & sdp & gdi & fs & Q) & Hi & Eh & Hk & Ev).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  assert (HLt : (L < 13)%nat) by (unfold OL.nt_rings in HL; cbn [In] in HL; lia).
  pose proof (head_inj L i HLt Hi Eh) as X. subst i. exists rs, k. split; [ | exact (conj Hk Ev) ].
  destruct Q as (_ & _ & _ & _ & _ & C). exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C).
Qed.
Lemma step_pi : forall f, In f loops -> forall L, In L OL.nt_rings -> NtWalk.step_L lp bm L (Pi L) f.
Proof.
  intros f If L HL hd v le m t le' m' out HP Hin Hv Ho Hx. pose proof Hin as (Hr & la1 & Sla & Ehd). change (Genv.find_symbol G OLP._gObjectListArray = Some la1) in Sla.
  rewrite Hl in Sla. injection Sla as <-. subst hd.
  destruct (ring_at L m v HL Hr) as (rs & k & R & Hk & Ev).
  assert (HF0 : FS (si L) m).
  { destruct HP as [(E & _) | (H & _)]; [ | exact H ]. exfalso. rewrite Ev in E. unfold OW.slot_v, ObjLoop.head_v in E. injection E as E _. exact (pool_la E). }
  assert (Sp : An m' /\ ObjLoop.in_ring_l G bm ObjLoop.nt_ls m' (ObjLoop.head_v la L) v).
  { assert (I : ObjLoop.in_ring_l G bm ObjLoop.nt_ls m (ObjLoop.head_v la L) v) by (split; [ exact Hr | exists la, L; split; [ exact Hl | split; [ exact HL | reflexivity ] ] ]).
    destruct If as [<- | [<- | []]]; [ exact (Hsp_sa L v le m t le' m' out HL HF0 I Hv Ho Hx) | exact (Hsp_ts L v le m t le' m' out HL HF0 I Hv Ho Hx) ]. }
  destruct Sp as (HA' & Hr' & _). rewrite Ev in Hv. pose proof (one f If L k rs le m t le' m' out HL HF0 HA' R Hk Hv Hx) as H'.
  split; [ split; [ exact Hr' | exists la; split; [ exact Hl | reflexivity ] ] | ].
  intros b o nx Eb Ln. destruct (ObjLoop.ring_next G bm m' _ v Hr') as (b1 & o1 & nx1 & E1 & L1 & Hn). rewrite Eb in E1. injection E1 as <- <-. rewrite Ln in L1. injection L1 as <-.
  destruct Hn as [-> | Hn]; [ left; exact (conj eq_refl (conj HA' H')) | right ].
  destruct (ring_at L m' nx HL Hn) as (rs' & k' & R' & Hk' & En). split; [ | exists k'; exact En ].
  destruct (Nat.eq_dec L 0) as [-> | N].
  - (* Mario's ring has one slot: the next node is the head *)
    exfalso. destruct (ring_at 0 m' v HL Hr') as (rs2 & k2 & R2 & Hk2 & Ev2). rewrite R' in R2. injection R2 as <-.
    destruct H' as (_ & _ & _ & _ & (p1 & l1 & gmo & rs1 & E1 & E2 & _ & R1 & (km & Ek & _) & _) & _). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    rewrite R' in R1. injection R1 as <-. rewrite Ek in Hk2. destruct Hk2 as [<- | []].
    destruct (ObjLoop.ring_i_order _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ R' 0 ltac:(unfold OW.NLIST; lia))) as (_ & Sc). pose proof (Sc [] km [] Ek) as Lk. cbn [ObjLoop.first_v] in Lk.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat km R' ltac:(unfold OW.NLIST; lia) ltac:(rewrite Ek; left; reflexivity)) as Hkm.
    rewrite Ev2 in Eb. unfold OW.slot_v in Eb. injection Eb as <- <-. cbn [Mem.loadv] in Ln. rewrite ObjLoop.add96 in Ln by (unfold OW.OSZ, OW.NSLOT in *; try rewrite ObjLoop.maxu; lia).
    unfold OW.O_NEXT in Lk. rewrite Lk in Ln. injection Ln as X. rewrite En in X. unfold OW.slot_v in X. injection X as X _. exact (pool_la (eq_sym X)).
  - assert (E : si L = so L) by (unfold si, so; destruct (Nat.eqb L 10); [ reflexivity | ]; cbn [orb]; destruct (Nat.eqb_spec L 0) as [X | _]; [ destruct (N X) | reflexivity ]).
    rewrite E. exact (conj HA' H').
Qed.
Definition st (n : nat) : HF.stg := if Nat.leb n 3 then HF.Sn0 else HF.Sn1.
Lemma st_n : forall n, st n = HF.Sn0 \/ st n = HF.Sn1.
Proof. intros n. unfold st. destruct (Nat.leb n 3); auto. Qed.
Lemma pos : forall n idx, (2 <= n < 10)%nat -> nth n OW.upd_order 0 = Z.of_nat idx -> In idx OL.nt_rings /\ si idx = st n /\ so idx = st (S n).
Proof.
  intros n idx Hn E. assert (X : idx = nth (n - 2) OL.nt_rings 0%nat).
  { apply Nat2Z.inj. rewrite <- E. do 2 (destruct n as [| n]; [ lia | ]). do 8 (destruct n as [| n]; [ reflexivity | ]). lia. }
  subst idx. clear E. do 2 (destruct n as [| n]; [ lia | ]). do 8 (destruct n as [| n]; [ split; [ cbn; tauto | split; reflexivity ] | ]). lia.
Qed.
Lemma an_fresh : forall m m1 b, An m -> Mem.alloc m 0 4 = (m1, b) -> fblk b /\ OP.noref G b m /\ OP.noref G b m1.
Proof.
  intros m m1 b ((_ & _ & HM) & Hphi & _) Ha. pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
  split; [ | exact (OP.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Ha) ].
  rewrite (Mem.alloc_result _ _ _ _ _ Ha). split; [ exact Hgn | ]. intros Hs. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB m HM _ Hs)).
Qed.
Theorem nonter_hold : OP.call_rel G (FS HF.Sn0) (FS HF.Sn1) OLP._update_non_terrain_objects.
Proof.
  apply (NtWalk.nt_walk lp H12 bm (fun n m => FS (st n) m)) with (FB := fblk).
  - intros n m H. exact (an_ow m (proj1 H)).
  - intros n idx m la1 t m' vr Hn E H Sla Hh Hev. rewrite Hl in Sla. injection Sla as <-. destruct (pos n idx Hn E) as (HL & Es & Eo). rewrite <- Es in H. rewrite <- Eo.
    destruct (NtWalk.in_list_pi lp H12 bm idx (Pi idx) (step_pi _ (or_introl eq_refl) idx HL) (step_pi _ (or_intror (or_introl eq_refl)) idx HL) m la t m' vr Hl Hh) as (P & V); [ | exact Hev | ].
    + intros nx [-> | (Hr & _)]; [ left; split; [ reflexivity | exact (conj (proj1 H) (si_so idx m (proj2 H))) ] | right ].
      destruct (ring_at idx m nx HL Hr) as (_ & k & _ & _ & Ev). split; [ exact H | exists k; exact Ev ].
    + split; [ | exact V ]. destruct P as [(_ & P) | (_ & (k & E'))]; [ exact P | ].
      exfalso. unfold OW.slot_v, ObjLoop.head_v in E'. injection E' as E' _. exact (pool_la (eq_sym E')).
  - intros n m b c m' (HA & H) Sb St. split.
    + exact (pc_pj lp bm bc oc0 SafeB _ m' (ClearKeep.ctr_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m b c m' Sb St (pj_pc lp bm bc oc0 SafeB _ m HA))).
    + exact (glob_h5 (st n) OLP._gObjectCounter b _ 0 _ m m' (st_n n) Sb ltac:(vm_compute; reflexivity) St HA H).
  - intros n b m m' Fb (HA & H) N U. exact (conj (pc_blind lp bm Hbm_sym bc oc0 SafeB Hbc_sym _ b m m' Fb HA N U) (blind_h5 (st n) b m m' (st_n n) HA H N U)).
  - intros n m m1 b (HA & _) Ha. exact (an_fresh m m1 b HA Ha).
Qed.
End NT.
