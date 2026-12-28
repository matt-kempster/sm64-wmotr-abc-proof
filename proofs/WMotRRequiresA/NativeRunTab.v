(* ======================================================================= *)
(* NativeRunTab.v -- the table NativeRun's checker is run on, and the sites  *)
(* it clears (GOAL 2 objects).                                               *)
(*   so_par     spawn_object runs only with a pointer as parent              *)
(*   good_so    spawn_object's contract, from NativeSpawn.spawn_step         *)
(*   ENTS       the bodies, callees first; ents_ok: all accepted (computed)  *)
(*   run_keep   native_res_on at NativeSweep.spawn_sites                     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily NvTab
  ObjInv ObjCensus SpawnRow StepFree NativeSweep NativeSpawn NativeRun.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Import NativeRun.

(* ---- spawn_object's parent is a pointer ---- *)
Section PAR.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Ltac go := repeat first [ exact I | stp | progress evs | (let E := fresh "E" in intros E; discriminate E) | (apply cst_any; intro) | lazymatch goal with |- forall (_ : val) (_ : mem), _ => fail | |- forall _ : val, _ => intro end ].
  Lemma cp_np : forall m vd i t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos) [vd; Vint i] t m' vr -> False.
  Proof using Hcenv. intros m vd i t m' vr H. fstart OH.f_obj_copy_pos. go. all: match goal with |- ?g => idtac "LEFT" g end. Qed.
  Lemma cpa_np : forall m vd i t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos_and_angle) [vd; Vint i] t m' vr -> False.
  Proof using H12 Hcenv.
    intros m vd i t m' vr H. pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cp) as F.
    fstart OH.f_obj_copy_pos_and_angle. go. callee F m1 E1. destruct (cp_np _ _ _ _ _ _ E1).
  Qed.
  Lemma so_np : forall m vp mdl vs t m' vr, eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [vp; mdl; vs] t m' vr ->
    (forall b o, vp <> Vptr b o) -> False.
  Proof using H12 Hcenv.
    intros m vp mdl vs t m' vr H N.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as F1.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa) as F2.
    destruct vp as [ | i | i | f | f | b o ]; [ .. | exact (N b o eq_refl) ];
      (fstart OH.f_spawn_object; go; callee F1 m1 E1; go; callee F2 m2 E2; destruct (cpa_np _ _ _ _ _ _ E2)).
  Qed.
End PAR.

(* ---- the table: callees first ---- *)
Definition ENT := (ident * function * (list kd * kd))%type.
Definition ENTS1 : list ENT :=
  [ (BS._random_u16, BS.f_random_u16, ([], KI));
    (BS._random_float, BS.f_random_float, ([], KI));
    (SCO._find_water_level, SCO.f_find_water_level, ([KA; KA], KI));
    (OH._obj_mark_for_deletion, OH.f_obj_mark_for_deletion, ([KO], KA));
    (OH._obj_scale_xyz, OH.f_obj_scale_xyz, ([KO; KA; KA; KA], KA));
    (OH._obj_scale, OH.f_obj_scale, ([KO; KA], KA));
    (OH._cur_obj_scale, OH.f_cur_obj_scale, ([KA], KA));
    (OH._obj_set_parent_relative_pos, OH.f_obj_set_parent_relative_pos, ([KO; KA; KA; KA], KA));
    (OH._obj_translate_xyz_random, OH.f_obj_translate_xyz_random, ([KO; KA], KA));
    (OH._obj_translate_xz_random, OH.f_obj_translate_xz_random, ([KO; KA], KA));
    (OH._obj_scale_random, OH.f_obj_scale_random, ([KO; KA; KA], KA));
    (BA._scale_bubble_sin, BA.f_scale_bubble_sin, ([], KA));
    (OH._cur_obj_has_model, OH.f_cur_obj_has_model, ([KA], KI));
    (OH._try_to_spawn_object, OH.f_try_to_spawn_object, ([KA; KA; KO; KM; KS], KO));
    (OH._cur_obj_spawn_particles, OH.f_cur_obj_spawn_particles, ([KA], KA));
    (BA._bhv_coin_sparkles_init, BA.f_bhv_coin_sparkles_init, ([], KI));
    (BA._clear_particle_flags, BA.f_clear_particle_flags, ([KA], KA));
    (BA._spawn_mist_from_global, BA.f_spawn_mist_from_global, ([], KA));
    (BA._spawn_mist_particles_variable, BA.f_spawn_mist_particles_variable, ([KI; KI; KI], KA)) ].
(* the natives: site, body *)
Definition NATS : list (ident * nat * ident * function) :=
  [ (behavior_data._bhvLeafParticleSpawner, 2%nat, BA._bhv_snow_leaf_particle_spawn_init, BA.f_bhv_snow_leaf_particle_spawn_init);
    (behavior_data._bhvBreathParticleSpawner, 3%nat, BA._bhv_water_mist_spawn_loop, BA.f_bhv_water_mist_spawn_loop);
    (behavior_data._bhvDirtParticleSpawner, 3%nat, BA._bhv_ground_sand_init, BA.f_bhv_ground_sand_init);
    (behavior_data._bhvSnowParticleSpawner, 2%nat, BA._bhv_ground_snow_init, BA.f_bhv_ground_snow_init);
    (behavior_data._bhvMistCircParticleSpawner, 2%nat, BA._bhv_pound_white_puffs_init, BA.f_bhv_pound_white_puffs_init);
    (behavior_data._bhvStarKeyCollectionPuffSpawner, 5%nat, OB._bhv_star_key_collection_puff_spawner_loop, OB.f_bhv_star_key_collection_puff_spawner_loop);
    (behavior_data._bhvTriangleParticleSpawner, 5%nat, BA._bhv_punch_tiny_triangle_init, BA.f_bhv_punch_tiny_triangle_init);
    (behavior_data._bhvHorStarParticleSpawner, 5%nat, BA._bhv_pound_tiny_star_particle_init, BA.f_bhv_pound_tiny_star_particle_init);
    (behavior_data._bhvVertStarParticleSpawner, 5%nat, BA._bhv_tiny_star_particles_init, BA.f_bhv_tiny_star_particles_init);
    (behavior_data._bhvPlungeBubble, 4%nat, BA._bhv_water_waves_init, BA.f_bhv_water_waves_init);
    (behavior_data._bhvSmallWaterWave, 20%nat, BA._bhv_small_water_wave_loop, BA.f_bhv_small_water_wave_loop);
    (behavior_data._bhvGoldenCoinSparkles, 4%nat, BA._bhv_golden_coin_sparkles_loop, BA.f_bhv_golden_coin_sparkles_loop);
    (behavior_data._bhvOrangeNumber, 7%nat, OB._bhv_orange_number_loop, OB.f_bhv_orange_number_loop);
    (behavior_data._bhvYellowCoin, 6%nat, BA._bhv_yellow_coin_loop, BA.f_bhv_yellow_coin_loop);
    (behavior_data._bhvWaterDroplet, 4%nat, BA._bhv_water_droplet_loop, BA.f_bhv_water_droplet_loop) ].
Definition CE := prog_comp_env BA.prog.
Definition T0 : ctab := [(OH._spawn_object, ([KO; KM; KS], KO))].
Fixpoint tab_runc (ce : composite_env) (T : ctab) (l : list ENT) : list bool * ctab :=
  match l with
  | [] => ([], T)
  | (f, fn, (ks, rk)) :: l' => let b := chk_fun ce T fn ks rk in
      let '(bs, T') := tab_runc ce (if b then (f, (ks, rk)) :: T else T) l' in (b :: bs, T')
  end.
Definition tab_run : ctab -> list ENT -> list bool * ctab := tab_runc CE.
(* the site's script: no ring 12 script, no terrain-stage script, none that obj_w pins *)
Definition fam_okt (l1 l2 l3 : list ident) (s : ident) : bool :=
  negb (existsb (Pos.eqb s) l1) && negb (mem_i s l2) && negb (mem_i s l3).
Lemma fam_split : forall l1 l2 l3 s, fam_okt l1 l2 l3 s = true ->
  existsb (Pos.eqb s) l1 = false /\ ~ List.In s l2 /\ ~ List.In s l3.
Proof.
  intros l1 l2 l3 s Fam. unfold fam_okt in Fam. apply andb_prop in Fam as [Fam F3]. apply andb_prop in Fam as [F1 F2].
  apply negb_true_iff in F1, F2, F3.
  assert (NI : forall l, mem_i s l = false -> ~ List.In s l).
  { intros l E Ix. unfold ObjSelf.mem_i in E. assert (T : existsb (Pos.eqb s) l = true)
      by (apply existsb_exists; exists s; split; [ exact Ix | apply Pos.eqb_refl ]).
    first [ rewrite T in E; discriminate E | exact (eq_true_false_abs _ T E) ]. }
  exact (conj F1 (conj (NI _ F2) (NI _ F3))).
Qed.
(* over variable lists: with the real ones in the term a Qed that splits it does not end *)
Definition fam_ok : ident -> bool := fam_okt BhvStep.sp_scripts ObjCensus.live12 [OW.BOXS; OW.LIDS; OW.COINF].
Definition T1 : ctab := Eval vm_compute in snd (tab_run T0 ENTS1).

Definition site_of (n : ident * nat * ident * function) : NativeSweep.site := let '(s, i, f, _) := n in (s, i, f).
Definition SPS := map site_of NATS.
Lemma sites_are : map site_of NATS = SPS.
Proof. reflexivity. Qed.
Lemma tab1_ok : tab_run T0 ENTS1 = (map (fun _ => true) ENTS1, T1).
Proof. vm_compute. reflexivity. Qed.
Lemma nats_ok : forallb (fun n => let '(s, i, f, fn) := n in chk_fun CE T1 fn [] KA && fam_ok s) NATS = true.
Proof. vm_compute. reflexivity. Qed.

Section KEEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).

  (* the bodies are the linked program's own *)
  Lemma ents_fn : Forall (fun e => is_fn G (fst (fst e)) (snd (fst e))) ENTS1.
  Proof.
    unfold ENTS1. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12)); vm_compute; reflexivity ] | ]). constructor.
  Qed.
  Lemma nats_fn : Forall (fun n => is_fn G (snd (fst n)) (snd n)) NATS.
  Proof.
    unfold NATS. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12)); vm_compute; reflexivity ] | ]). constructor.
  Qed.

  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Lemma Hst0_in : In st0 vm_tab.
  Proof using Hst0. destruct Hst0 as (s & <- & H). exact H. Qed.

  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.

  (* over variable tables, so that the Qed cannot unfold them *)
  Lemma run_gen : forall (ce : composite_env) (E : list ENT) (bs2 : list bool) (T2 : ctab) (N : list (ident * nat * ident * function)),
    (forall id co, ce ! id = Some co -> (genv_cenv G) ! id = Some co) ->
    tab_runc ce T0 E = (bs2, T2) -> Forall (fun e => is_fn G (fst (fst e)) (snd (fst e))) E ->
    forallb (fun n => let '(s, i, f, fn) := n in chk_fun ce T2 fn [] KA && fam_ok s) N = true ->
    Forall (fun n => is_fn G (snd (fst n)) (snd n)) N ->
    BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
      (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) (map site_of N).
  Proof.
    intros ce E2 bs2 T2 N Hce Htab Hen Hck Hfn.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ Hw Ho Ha _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. apply in_map_iff in Hn as ([[[s i] f] fn] & E & Ina).
    cbn [site_of] in E. injection E as Es _ Ef. subst s f.
    pose proof (proj1 (forallb_forall _ _) Hck _ Ina) as Ck. cbv beta iota in Ck. apply andb_prop in Ck as [Ck Fam].
    pose proof (proj1 (Forall_forall _ _) Hfn _ Ina) as Fn. cbn [fst snd] in Fn.
    destruct (fam_split _ _ _ _ Fam) as (F1 & N12s & Nts). clear Fam.
    assert (N12 : ~ In (v_s st0) ObjCensus.live12) by (intros I0; exact (N12s (proj2 (ObjFamily.Qfam_live12 _ _ HQ) I0))).
    assert (Hncf : v_s st <> OW.COINF) by (intros E; apply Nts; rewrite E; right; right; left; reflexivity).
    assert (Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF]).
    { intros I0. apply Nts. rewrite (proj2 (ObjFamily.Qfam_id _ _ (v_s st0) I0 HQ) eq_refl). exact I0. }
    destruct HI as (Hn0 & Hc & _ & _ & g & HGs & Hgn & U & NV).
    assert (HG : ObjInv.GPo lp bm bc0 oc0 SafeB pool (k * OW.OSZ) st0 X g).
    { destruct HGs as [(_ & HG) | [(Hwp & _) | [(_ & E & _) | [(_ & (E & _) & _) | (_ & E & _)]]]];
        [ exact HG | rewrite (ObjInv.W_sp st Hwp) in F1; discriminate F1
          | subst st; cbn [v_s ObjInv.sL] in F1; rewrite ObjInv.P_sp in F1; discriminate F1
          | rewrite E, ObjInv.P_sp in F1; discriminate F1 .. ]. }
    pose (J := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
    assert (Hst' : exists s, s = st /\ In s vm_tab) by (exists st; exact (conj eq_refl Hst)).
    assert (Jcur : forall m0, J m0 -> BhvStep.cur go pool (k * OW.OSZ) m0) by (intros m0 (_ & C & _); exact C).
    assert (Jput : forall m0 ch b z v m2, J m0 -> where_ok lp pool k m0 ch b z v -> NativeBulk.nptr ch v ->
              Mem.store ch m0 b z v = Some m2 -> J m2 /\ mono lp pool k m0 m2)
      by exact (put lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st
                  Hst0 Hst' HQ F1 Hncf HXr HXt Hnt).
    clear Hoc0. (* a later [subst] would replace oc0 *)
    assert (Gso : Good lp pool k J OH._spawn_object [KO; KM; KS] KO).
    { intros b fd0 m0 args t0 m2 vr Sb Ff HJ Fa E0.
      rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so b fd0 Sb Ff) in E0.
      inversion Fa as [ | k1 vp ks1 r1 K1 R1 ]; subst. inversion R1 as [ | k2 vm ks2 r2 K2 R2 ]; subst.
      inversion R2 as [ | k3 vs ks3 r3 K3 R3 ]; subst. inversion R3; subst. clear Fa R1 R2 R3.
      destruct K2 as (mdl & ->). destruct K3 as (c & bs & Kid & Hbs & ->).
      destruct vp as [ | i0 | i0 | f0 | f0 | bp op ];
        [ exfalso; refine (so_np lp H12 _ _ _ _ _ _ _ E0 _); intros b1 o1 E1; discriminate E1 .. | ].
      destruct (K1 bp op eq_refl) as (-> & (j & Hj & ->)).
      destruct (NS.spawn_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst' HXs
                  (fun g0 la rs Hx Sl R => proj1 (HXr g0 la rs Hx Sl R))
                  (fun g0 g1 Ux V0 => PostKeep.vo_un lp pool (k * OW.OSZ) g0 g1 st0 (PK.vm_depth st0 Hst0_in) Ux V0) N12 HXn
                  m0 j mdl c bs t0 m2 vr HJ (obj_rng lp pool k Hk m0 j Hj) Hbs Kid E0) as (J2 & (kn & Ev & Ck' & Mo)).
      split; [ exact J2 | split; [ exact Mo | ] ]. subst vr. intros b0 o0 E1. unfold OW.slot_v in E1. injection E1 as <- <-.
      split; [ reflexivity | exists kn; split; [ right; exact Ck' | reflexivity ] ]. }
    assert (HJ : J m) by (split; [ exact Hn0 | split; [ exact Hc | split; [ exact HV | exists g; exact (conj HG (conj Hgn (conj U NV))) ] ] ]).
    assert (Jpar : forall m0 j v, J m0 -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m0 pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
      by (intros m0 j v J0 Hj L; exact (par_val lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st m0 j v J0 Hj L)).
    assert (Jmar : forall m0 gm v, J m0 -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m0 gm 0 = Some v -> SLV pool v)
      by (intros m0 gm v J0 Hs0 L; exact (mar_val lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st m0 gm v J0 Hs0 L)).
    assert (Hnb : Ple (Genv.genv_next G) nb0) by exact (proj1 (g_low lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m HJ)).
    assert (Jal : forall m0 lo hi m2 b, J m0 -> Mem.alloc m0 lo hi = (m2, b) -> J m2 /\ mono lp pool k m0 m2 /\ Ple nb0 b)
      by (intros m0 lo hi m2 b J0 A; exact (js_alloc lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st m0 lo hi m2 b J0 A)).
    assert (Jfr : forall m0 b lo hi m2, J m0 -> Ple nb0 b -> Mem.free m0 b lo hi = Some m2 -> J m2 /\ mono lp pool k m0 m2)
      by (intros m0 b lo hi m2 J0 Hb A; exact (js_free lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st m0 b lo hi m2 J0 Hb A)).
    assert (TG0 : TG lp pool k J T0).
    { intros f ks rk F. unfold T0 in F. cbn [cfind] in F. destruct (Pos.eqb OH._spawn_object f) eqn:Ef; [ | discriminate F ].
      apply Pos.eqb_eq in Ef. subst f. injection F as <- <-. exact Gso. }
    assert (TGr : forall l T bs T', TG lp pool k J T -> Forall (fun e => is_fn G (fst (fst e)) (snd (fst e))) l -> tab_runc ce T l = (bs, T') -> TG lp pool k J T').
    { induction l as [| [[f0 fn0] [ks0 rk0]] l IH]; intros T bs T' HT Hl R; cbn [tab_runc] in R; [ injection R as _ <-; exact HT | ].
      inversion Hl as [ | e l0 He Hl0 ]; subst. cbn [fst snd] in He.
      destruct (tab_runc ce (if chk_fun ce T fn0 ks0 rk0 then (f0, (ks0, rk0)) :: T else T) l) as [bs' T''] eqn:R'. injection R as _ <-.
      refine (IH _ _ _ _ Hl0 R'). destruct (chk_fun ce T fn0 ks0 rk0) eqn:Ch; [ | exact HT ].
      intros f1 ks1 rk1 F. cbn [cfind] in F. destruct (Pos.eqb f0 f1) eqn:Ef; [ | exact (HT _ _ _ F) ].
      apply Pos.eqb_eq in Ef. subst f1. injection F as <- <-.
      exact (fun_ok lp go pool k Hgo Hp Hk J Jcur Jput Jpar Jmar nb0 Hnb Jal Jfr ce Hce T f0 fn0 ks0 rk0 HT He Ch). }
    pose proof (TGr _ _ _ _ TG0 Hen Htab) as TG1.
    destruct (fun_ok lp go pool k Hgo Hp Hk J Jcur Jput Jpar Jmar nb0 Hnb Jal Jfr ce Hce T2 fid fn [] KA TG1 Fn Ck bfn fd m [] t m1 vres Hs Hff HJ (Forall2_nil _) Hev)
      as ((Hn1 & Hc1 & HV1 & g1 & HG1 & Hgn1 & U1 & NV1) & _).
    split; [ | exact HV1 ].
    intros l st' Hl Hin'. split; [ exact Hn1 | split; [ exact Hc1 | split; [ | split ] ] ].
    - intros Hp'. exfalso. destruct (ObjInv.P_back st l st' Hst Hl Hin' Hp') as (E & _). rewrite E, ObjInv.P_sp in F1. discriminate F1.
    - exact (ObjInv.hl_sp st0 pool (k * OW.OSZ) st st' m1 HQ F1).
    - exists g1. split; [ | exact (conj Hgn1 (conj U1 NV1)) ]. left. split; [ | exact HG1 ].
      intros E. exfalso. pose proof (ObjInv.Qk_can st0 st HQ E) as Ec. rewrite Ec, ObjInv.P_sp in F1. discriminate F1.
  Qed.

  Theorem run_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) SPS.
  Proof.
    rewrite <- sites_are.
    exact (run_gen CE ENTS1 _ T1 NATS (ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12)) tab1_ok ents_fn nats_ok nats_fn).
  Qed.
End KEEP.
