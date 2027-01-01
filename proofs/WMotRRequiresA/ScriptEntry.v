(* ======================================================================= *)
(* ScriptEntry.v -- ScriptHold.script_hold with its entry facts read off the *)
(* object world (ObjWorld.ow_core), as CoinEntry does for a coin formation.  *)
(*   served       the calm scripts of rings 6, 8, 12 it covers (served_value *)
(*                names them); a ring-12 one only if no native of it spawns  *)
(*   script_hold_ow  the update, for a slot of any ring but Mario's          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From compcert Require Linking.
From SM64.Generated Require object_helpers camera behavior_script object_list_processor surface_load area behavior_data.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require FfWorld LsContract ObjLoop FpuFloor TabDef CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidView SlotUpd ScriptHold.
From SM64.Proofs.WMotRRequiresA Require LidHold LidPlace OtherKeep SpawnHold SurfSame NonTerWalk ListRel.
Import ListNotations.
Local Open Scope Z_scope.

(* a native that spawns may run from a list under 12 only, but for the sparkle spawner's (SparkNat) *)
(* over variable booleans: a Qed that meets need_sp S0 under an unfolded andb evaluates the VM table (52 minutes) *)
Definition nspb (a b : bool) : bool := a && negb b.
Lemma nspb_of : forall a b, a = true -> b = false -> nspb a b = true.
Proof. intros a b -> ->. reflexivity. Qed.
(* the pole passes the check too, but by PoleHold's theorem *)
Definition served (L : nat) : list ident := filter (fun id => negb (pol id)) (filter (fun id => scr_chk id && (negb (Nat.eqb L 12) || negb (nspb (need_sp id) (spk id)))) (NonTerWalk.scripts L)).
Lemma pole_chk : scr_tab BhvVM.vm_tab ObjWorld.POLES = true /\ scr_oth ObjWorld.POLES = true.
Proof. vm_compute. split; reflexivity. Qed.
Lemma served_value : served 10 = [] /\ served 6 = [behavior_data._bhvYellowCoin; behavior_data._bhvOrangeNumber; behavior_data._bhvWingCap; behavior_data._bhvCoinFormationSpawn; behavior_data._bhvCannon; behavior_data._bhv1UpWalking; behavior_data._bhv1Up; behavior_data._bhvRedCoin;
    behavior_data._bhvHidden1UpInPoleSpawner; behavior_data._bhvHidden1UpInPole; behavior_data._bhvHidden1UpInPoleTrigger; behavior_data._bhvHiddenRedCoinStar]
  /\ List.length (served 8) = 29%nat /\ forallb (fun id => existsb (Pos.eqb id) (served 8)) [behavior_data._bhvWaterSplash; behavior_data._bhvPlungeBubble; behavior_data._bhvMistCircParticleSpawner; behavior_data._bhvSnowParticleSpawner; behavior_data._bhvDirtParticleSpawner; behavior_data._bhvBreathParticleSpawner; behavior_data._bhvFireParticleSpawner; behavior_data._bhvLeafParticleSpawner; behavior_data._bhvIdleWaterWave; behavior_data._bhvAirborneWarp; behavior_data._bhvGoldenCoinSparkles; behavior_data._bhvWaterDropletSplash; behavior_data._bhvCoinSparkles; behavior_data._bhvCarrySomething4; behavior_data._bhvCarrySomething5; behavior_data._bhvCarrySomething3; behavior_data._bhvStaticObject; behavior_data._bhvStarKeyCollectionPuffSpawner; behavior_data._bhvBubbleSplash; behavior_data._bhvRotatingExclamationMark; behavior_data._bhvTriangleParticleSpawner; behavior_data._bhvHorStarParticleSpawner; behavior_data._bhvVertStarParticleSpawner; behavior_data._bhvSparkleParticleSpawner; behavior_data._bhvWhitePuff1; behavior_data._bhvWaveTrail; behavior_data._bhvMistParticleSpawner; behavior_data._bhvCannonBarrel; behavior_data._bhvRedCoinStarMarker] = true
  /\ served 12 = [behavior_data._bhvObjectWaterWave; behavior_data._bhvObjectWaterSplash; behavior_data._bhvWind; behavior_data._bhvWallTinyStarParticle; behavior_data._bhvWaterMist; behavior_data._bhvWhitePuffExplosion; behavior_data._bhvWhitePuff2; behavior_data._bhvCelebrationStarSparkle; behavior_data._bhvSoundSpawner; behavior_data._bhvSmallParticle; behavior_data._bhvSparkleSpawn; behavior_data._bhvSparkle; behavior_data._bhvBlackSmokeMario; behavior_data._bhvBreakBoxTriangle; behavior_data._bhvPoundTinyStarParticle; behavior_data._bhvPunchTinyTriangle; behavior_data._bhvTreeSnow; behavior_data._bhvTreeLeaf].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section ENTRY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
(* the carried predicate's three obligations (ScriptHold.carries), for the state the entry finds: ring limit, cursor, coin #2's slot *)
Definition car (S0 : ident) (pool la bco PB : block) (no so : ptrofs) (rs : list (list Z)) (k : Z) (m : mem) (CQ : mem -> Prop) : Prop :=
  forall (LM : LinkWalk.RLim) fl gol bcc k2, (spk S0 = false -> LM = 12%nat) -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  ScriptHold.carries (LM := LM) lp pool la fl gol bco bcc PB no so S0 k rs m k2 CQ.
Lemma script_carry_lm : forall (LM : LinkWalk.RLim) S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ, car S0 pool la bco PB no so rs k m CQ -> CQ m -> scr_tab BhvVM.vm_tab S0 = true -> scr_oth S0 = true -> pol S0 = false -> (spk S0 = false -> LM = 12%nat) ->
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.valid_block m PB ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bsp -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  obj_w G bm m -> ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (exists i, (0 < i < 13)%nat /\ In k (nth i rs []) /\ (need_sp S0 = true -> (i < LM)%nat)) -> runs G pool m k S0 = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  CQ m' /\ LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ SurfSame.LK lp PB no m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v) /\ OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m' /\ SpawnWalk.GFP lp m'.
Proof.
  intros LM S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ Qca Q0 C1 C2 Npo HLM Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N (i & Hi & Ik & I12) Rk Lc Cam Pin.
  assert (S : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  pose proof (ObjWorld.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  assert (Hk : 0 <= k < NSLOT) by exact (ring_rng pool la m rs i k Vr ltac:(unfold NLIST; lia) Ik).
  destruct (ObjWorld.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB1 & no1 & so1 & Np & _ & (bnp1 & Snp1 & L3) & _).
  rewrite Snp in Snp1. injection Snp1 as <-. rewrite L2 in L3. injection L3 as <- <-.
  destruct (S behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  destruct (ObjWorld.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3).
  (* coin #2, for the hidden star *)
  destruct (ObjWorld.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ W) as ((k2 & I2 & C2a) & _ & Tie & _). pose proof C2a as (Rn2 & (bl & Sbl & Lbl) & _).
  assert (St0 : ScriptHold.stb S0 = true -> ScriptHold.STM lp pool k k2 m /\ k2 <> k /\ 0 <= k2 < NSLOT /\ In k2 (nth 6 rs [])).
  { intros Es. apply Pos.eqb_eq in Es. subst S0. pose proof (proj2 (Tie k2 I2 Rn2)) as I6. split; [ | split; [ | split; [ exact (ring_rng pool la m rs 6%nat k2 Vr ltac:(unfold NLIST; lia) I6) | exact I6 ] ] ].
    - assert (Q : exists b o, Genv.find_symbol G HSTARS = Some b /\ ld32 m pool (k * OSZ + O_CMD) = Some (Vptr b o)).
      { pose proof Rk as Rk1. unfold runs in Rk1. destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | | b1 o1]|] eqn:Ld; try discriminate Rk1. unfold sym_is in Rk1.
        change (Genv.find_symbol G StarNat.STAR) with (Genv.find_symbol G HSTARS) in Rk1. destruct (Genv.find_symbol G HSTARS) as [bb|] eqn:Sh; [ | discriminate Rk1 ].
        apply Pos.eqb_eq in Rk1. subst bb. exists b1, o1. split; reflexivity. }
      destruct Q as (b & o & Sh & Ld). destruct (hstar_at G pool m k b o (proj2 (proj2 (proj2 (proj2 (ObjWorld.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k Ic))))) Sh Ld) as (La & c & Lc2 & C8).
      split; [ exact La | split; [ exists c; exact (conj Lc2 C8) | exists bl; exact (conj Sbl Lbl) ] ].
    - intros ->. pose proof (LidUpd.runs_inj lp pool m k _ _ Rk Rn2) as X. vm_compute in X. discriminate X. }
  refine (script_holdq (LM := LM) lp H12 Hsq pool la fl bpg gol gmo bco bcc PB no so Hp Hl Hf Hb Hgl Hmo Hco Hcc Gl S0 C1 C2 HLM k rs m Hk Vr N Pv k2 St0 (fun _ => False) (fun _ _ _ F => F) (fun _ F => match F with end)
    (fun X => False_ind _ (Bool.diff_true_false (eq_trans (eq_sym X) Npo))) _ _
    Rk (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) _ (proj2 (proj2 Pin)) _ bnp bm Snp L2 OB _ _ _ Npo CQ (Qca LM fl gol bcc k2 HLM Hcc Hf Hgl) Q0).
  - intros Ip. exact (proj2 (ObjWorld.ow_par _ _ _ _ _ _ _ _ _ _ _ _ W) k S0 Ic Ip Rk).
  - intros id bp z hd Ip Sp Lz. destruct (ObjWorld.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) as (P9 & no9 & so9 & _ & _ & (b9 & Sb9 & Lb9) & _ & Q9).
    rewrite Snp in Sb9. injection Sb9 as <-. rewrite L2 in Lb9. injection Lb9 as <- <-.
    destruct (Q9 id bp z hd Ip Sp Lz) as (l & Hw & _). exists l. exact Hw.
  - constructor; [ exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (ObjWorld.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Lc | exact (Bh k Ic) | exact B3 ].
  - intros Q. apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k rs m fs); try assumption.
    + exact (ObjWorld.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exists i. exact (conj (I12 Q) Ik).
    + exact (ObjWorld.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
    + exact (ObjWorld.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
    + eapply SpawnHold.opt_of; eassumption.
    + intros j I6. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6.
  - intros j Hj. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ].
    exists b, o. exact L.
  - destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. split; [ exact I1 | split; [ | exact L ] ].
    intros ->. exact (CollWalk.nodup_disj rs 0 i k Nr ltac:(lia) I1 Ik).
  - exact (cam_ok_w lp PB no so m bnp bsp Cam Snp Ssp L2 L1).
Qed.
Theorem script_carry_ow : forall S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ, car S0 pool la bco PB no so rs k m CQ -> CQ m -> scr_tab BhvVM.vm_tab S0 = true -> scr_oth S0 = true -> pol S0 = false ->
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.valid_block m PB ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bsp -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  obj_w G bm m -> ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (* the running slot, on any list but Mario's; not on 12 if a native of the script spawns *)
  (exists i, (0 < i < 13)%nat /\ In k (nth i rs []) /\ (nspb (need_sp S0) (spk S0) = true -> (i < 12)%nat)) -> runs G pool m k S0 = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  CQ m' /\ LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ SurfSame.LK lp PB no m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v) /\ OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m' /\ SpawnWalk.GFP lp m'.
Proof.
  intros S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ Qca Q0 C1 C2 Npo Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N (i & Hi & Ik & I12).
  destruct (spk S0) eqn:Es.
  - refine (script_carry_lm 13%nat S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ Qca Q0 C1 C2 Npo _ Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N _).
    + intros X. rewrite Es in X. discriminate X.
    + exists i. exact (conj Hi (conj Ik (fun _ => proj2 Hi))).
  - refine (script_carry_lm 12%nat S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k CQ Qca Q0 C1 C2 Npo (fun _ => eq_refl) Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N _).
    exists i. exact (conj Hi (conj Ik (fun Q => I12 (nspb_of _ _ Q eq_refl)))).
Qed.
Lemma car_t : forall S0 pool la bco PB no so rs k m, car S0 pool la bco PB no so rs k m (fun _ => True).
Proof. intros S0 pool la bco PB no so rs k m LM fl gol bcc k2 _ _ _ _. split; [ | split ]; intros; exact I. Qed.
Theorem script_hold_ow : forall S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k, scr_tab BhvVM.vm_tab S0 = true -> scr_oth S0 = true -> pol S0 = false ->
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.valid_block m PB ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bsp -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  obj_w G bm m -> ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (* the running slot, on any list but Mario's; not on 12 if a native of the script spawns *)
  (exists i, (0 < i < 13)%nat /\ In k (nth i rs []) /\ (nspb (need_sp S0) (spk S0) = true -> (i < 12)%nat)) -> runs G pool m k S0 = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ SurfSame.LK lp PB no m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v) /\ OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m' /\ SpawnWalk.GFP lp m'.
Proof.
  intros S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k C1 C2 Npo Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N Wh Rk Lc Cam Pin t m' vr Ev H0.
  exact (proj2 (script_carry_ow S0 pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k (fun _ => True) (car_t S0 pool la bco PB no so rs k m) I C1 C2 Npo Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N Wh Rk Lc Cam Pin t m' vr Ev H0)).
Qed.
End ENTRY.
