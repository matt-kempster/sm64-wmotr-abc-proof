(* ======================================================================= *)
(* NativeOwn2.v -- the hidden 1-Up's spawner and the small particle (GOAL  *)
(* 2 objects), in NativeOwn.v's form.                                       *)
(*   brt_good   obj_build_relative_transform keeps J (NativeXf)             *)
(*   sor_good   spawn_object_relative: its first two calls are the run of   *)
(*              spawn_object (NativeXf.so_join, NativeOwn.so_run)           *)
(*   par_good   the small particle's loop: it spawns only when a slot is    *)
(*              free (NativeOwn.tts_good), so it may run in ring 12         *)
(*   own2_keep  native_res_on at own2_sites                                 *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors math_util surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily ObjSelf NvTab
  ObjInv ObjCensus SpawnRow StepFree PreKeep SlotHole PostKeep NativeSweep NativeSpawn NativeBulk NativeRun NativeOwn.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead CtrTov LidReal NativeXf.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module MU := SM64.Generated.math_util.
Module OH := SM64.Generated.object_helpers.

Import NativeRun NativeOwn.
(* a run of spawn_object_relative's body: spawn_object's run, then the rest *)
Lemma so_two : forall (ge : genv) e le m R t le' m' out, e ! OH._spawn_object_at_origin = None -> e ! OH._obj_copy_pos_and_angle = None ->
  exec_stmt function_entry2 ge e le m (Ssequence (Ssequence (Scall (Some OH._t'1) SOO SOA) (Sset OH._obj (Etempvar OH._t'1 (tptr NativeXf.TO))))
    (Ssequence (Scall None CPA [Etempvar OH._obj (tptr NativeXf.TO); Etempvar OH._parent (tptr NativeXf.TO)]) R)) t le' m' out ->
  exists vp v0 vm vb v tj tr m2, eval_exprlist ge e le m SOA (tptr NativeXf.TO :: tint :: tuint :: tptr tuint :: nil) [vp; v0; vm; vb]
    /\ (forall i, vm = Vint i -> eval_funcall function_entry2 ge m (Internal OH.f_spawn_object) [vp; vm; vb] tj m2 v)
    /\ exec_stmt function_entry2 ge e (PTree.set OH._obj v (PTree.set OH._t'1 v le)) m2 R tr le' m' out.
Proof.
  intros ge e le m R t le' m' out N1 N2 Ex.
  inv Ex; [ | match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Y end;
       [ match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence
       | match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence ] ].
  match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Y end; [ | congruence ].
  match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
    try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
  match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ => inv Y end;
    [ | match goal with Y : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Y end; congruence ].
  lazymatch goal with X1 : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _, W : _ ! OH._t'1 = Some _, X2 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ =>
    destruct (so_join ge _ _ _ _ _ _ _ _ _ _ _ _ N1 N2 X1 W X2) as (ws1 & wp & w0 & wm & wb & ww & tj & Ev & -> & -> & -> & _ & _ & Run); clear X1 X2 W end.
  exists wp, w0, wm, wb, ww, tj. do 2 eexists. split; [ exact Ev | split; [ exact Run | eassumption ] ].
Qed.
Definition own2_sites : list NativeSweep.site :=
  [ (behavior_data._bhvHidden1UpInPoleSpawner, 3%nat, obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop);
    (behavior_data._bhvSmallParticle, 6%nat, BA._bhv_particle_loop) ].
Definition BRe : ident * (list kd * kd) := (OH._obj_build_relative_transform, ([KO], KA)).
Definition SRe : ident * (list kd * kd) := (OH._spawn_object_relative, ([KI; KA; KA; KA; KO; KM; KS], KO)).
Definition IPe : ident * (list kd * kd) := (OB._is_point_within_radius_of_mario, ([KA; KA; KA; KA], KI)).
(* the sorts, with the first call returning an object *)
Definition sor_s := Eval vm_compute in srt ((OH._spawn_object_at_origin, ([KO; KA; KM; KS], KO)) :: BRe :: TE) OH.f_spawn_object_relative (fst (snd SRe)).

(* the small particle's callees *)
Definition ENTS3 : list ENT :=
  [ (SCO._find_water_level, SCO.f_find_water_level, ([KA; KA], KI));
    (OH._obj_translate_xz_random, OH.f_obj_translate_xz_random, ([KO; KA], KA));
    (BA._scale_bubble_sin, BA.f_scale_bubble_sin, ([], KA)) ].
Definition TE3 : ctab := Eval vm_compute in snd (tab_runc CE TE ENTS3).
Lemma te3_run : tab_runc CE TE ENTS3 = (map (fun _ => true) ENTS3, TE3).
Proof. vm_compute. reflexivity. Qed.

Section KEEP2.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hce : forall id co, CE ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12).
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
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.

  Section ST.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis F1 : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Hypothesis Hnb : Ple (Genv.genv_next G) nb0.
  Definition J : mem -> Prop := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st.
  Notation mono := (mono lp pool k).
  Notation Good := (Good lp pool k J).
  Notation TG := (TG lp pool k J).


  Lemma tgc : forall T f c, TG T -> Good f (fst c) (snd c) -> TG ((f, c) :: T).
  Proof using Type.
    intros T f c HT Hf f1 ks1 rk1 F. cbn [cfind] in F. destruct (Pos.eqb f f1) eqn:Ef; [ | exact (HT _ _ _ F) ].
    apply Pos.eqb_eq in Ef. subst f1. injection F as ->. exact Hf.
  Qed.
  Lemma ops2 : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof. eapply NativeOwn.ops; eassumption. Qed.
  Lemma te2 : TG TE.
  Proof. eapply NativeOwn.te_good; eassumption. Qed.
  Lemma chk2 : forall so si ss sp rk T s, TG T -> chk CE T so si ss sp rk s = true -> SOK lp pool k J nb0 so si ss sp rk s.
  Proof. eapply NativeOwn.chk_s; eassumption. Qed.
  Lemma sr2 : forall m args t m' vr, NS.noev lp pool st0 m -> J m -> Forall2 (fun k0 v => kval lp pool k k0 m v) [KO; KM; KS] args ->
      eval_funcall function_entry2 G m (Internal OH.f_spawn_object) args t m' vr -> J m' /\ mono m m' /\ kval lp pool k KO m' vr.
  Proof. eapply NativeOwn.so_run; eassumption. Qed.
  Lemma fn_oh : forall f fn, (prog_defmap OH.prog) ! f = Some (Gfun (Internal fn)) -> is_fn G f fn.
  Proof. intros f fn D. exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D). Qed.

  (* a store into a block made during the run *)
  Lemma js_new : forall m ch b z v m1, J m -> Ple nb0 b -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1.
  Proof.
    intros m ch b z v m1 HJ Hb S.
    assert (N : ~ Plt b nb0) by (unfold Plt, Ple in *; lia).
    refine (js_ext lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st m m1 HJ _ _).
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i _ H. exact (N H).
    - intros g Hgn NV. refine (nvB_store_new _ _ _ _ _ _ _ _ NV _ S). unfold Plt, Ple in *; lia.
  Qed.

  Lemma brt_good : Good OH._obj_build_relative_transform [KO] KA.
  Proof.
    destruct ops2 as (O1 & O2 & _ & _ & O5 & O6). pose proof js_new as JN.
    pose proof (fn_oh OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle ltac:(vm_compute; reflexivity)) as Fb.
    pose proof (fn_oh OH._obj_translate_local OH.f_obj_translate_local ltac:(vm_compute; reflexivity)) as Ft.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) TailFoot.dm_rot) as Fr.
    pose proof (LidReal.Hcs lp H12) as Hcenv.
    intros b fd m args t m' vr Sb Ff HJ Fa E0.
    rewrite (fn_oh OH._obj_build_relative_transform OH.f_obj_build_relative_transform ltac:(vm_compute; reflexivity) b fd Sb Ff) in E0.
    inversion Fa as [ | k1 v ks1 r1 K1 R1 ]; subst. inversion R1; subst. clear Fa R1.
    assert (Q : (forall b o, v <> Vptr b o) \/ exists b o, v = Vptr b o) by (destruct v; first [ right; do 2 eexists; reflexivity | left; discriminate ]).
    destruct Q as [Q | (bp & op & ->)]; [ destruct (brt_np G Hcenv Fb _ _ _ _ _ Q E0) | ].
    destruct (K1 bp op eq_refl) as (-> & (j & Hj & ->)). pose proof (obj_rng lp pool k Hk m j Hj) as Rj.
    enough (H : J m' /\ mono m m') by (exact (conj (proj1 H) (conj (proj2 H) I))).
    refine (brt_k G Hcenv pool (j * OW.OSZ) ltac:(unfold OW.OSZ, OW.NSLOT in *; lia) Fr Fb Ft (fun m1 => J m1 /\ mono m m1) (Ple nb0) _ _ _ _
      m t m' vr (conj HJ (mono_refl lp pool k m)) E0).
    - intros ma z x mb (Ja & Ma) HX S.
      destruct (O2 ma Mfloat32 pool z x mb Ja) as (J2 & M2); [ | exact (fun _ => I) | exact S | exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)) ].
      left. exists j, (z - j * OW.OSZ). split; [ destruct Hj as [Hj | Hj]; [ left; exact Hj | right; exact (Ma j Hj) ] | ].
      split; [ reflexivity | split; [ lia | exact (xr_okd _ HX) ] ].
    - intros ma ch b0 z x mb (Ja & Ma) Hb S. destruct (JN ma ch b0 z x mb Ja Hb S) as (J2 & M2). exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)).
    - intros ma lo hi mb b0 (Ja & Ma) A. destruct (O5 ma lo hi mb b0 Ja A) as (J2 & M2 & Hb). exact (conj (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)) Hb).
    - intros ma b0 lo hi mb (Ja & Ma) Hb F. destruct (O6 ma b0 lo hi mb Ja Hb F) as (J2 & M2). exact (conj J2 (mono_tr _ _ _ _ _ _ Ma M2)).
  Qed.

  Lemma sor_good : ~ In (v_s st0) ObjCensus.live12 -> Good OH._spawn_object_relative [KI; KA; KA; KA; KO; KM; KS] KO.
  Proof.
    intros N12. destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6). pose proof chk2 as CS.
    pose proof sr2 as SR0.
    pose proof (tgc TE _ (snd BRe) te2 brt_good) as HT. change (TG (BRe :: TE)) in HT.
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst sor_s)) (snd (fst sor_s)) (snd sor_s) _ _ _ _
              (fn_oh OH._spawn_object_relative OH.f_spawn_object_relative ltac:(vm_compute; reflexivity)) _ _); [ vm_compute; reflexivity | ].
    intros e le m t le' m' out Ex Ee HJ HTI. rewrite rel_body in Ex.
    assert (Loc : forall x, mem_i x LV = false -> e ! x = None).
    { intros x Hx. destruct (e ! x) as [[b0 ty0] |] eqn:E; [ destruct (ee_no nb0 e x b0 ty0 Ee E Hx) | reflexivity ]. }
    destruct (so_two G _ _ _ _ _ _ _ _ (Loc OH._spawn_object_at_origin ltac:(vm_compute; reflexivity)) (Loc OH._obj_copy_pos_and_angle ltac:(vm_compute; reflexivity)) Ex) as (vp & v0 & vm & vb & v & tj & tr & m2 & Ev & Run & Xr). clear Ex.
    assert (Ca : argsk (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) [KO; KA; KM; KS]
      (tptr NativeXf.TO :: tint :: tuint :: tptr tuint :: nil) SOA = true) by (vm_compute; reflexivity).
    pose proof (argsk_ok lp go pool k Hgo Hk J O1 nb0 _ _ _ (snd sor_s) _ Ee _ _ HJ HTI _ _ _ _ Ca Ev) as Fa. clear Ev.
    inversion Fa as [ | a1 b1 l1 r1 K1 R1 ]; subst. inversion R1 as [ | a2 b2 l2 r2 _ R2 ]; subst. inversion R2 as [ | a3 b3 l3 r3 K3 R3 ]; subst.
    inversion R3 as [ | a4 b4 l4 r4 K4 _ ]; subst. clear Fa R1 R2 R3.
    pose proof K3 as (im & Em). specialize (Run im Em).
    assert (Fa : Forall2 (fun k0 v0 => kval lp pool k k0 m v0) [KO; KM; KS] [vp; vm; vb])
      by (constructor; [ exact K1 | constructor; [ exact K3 | constructor; [ exact K4 | constructor ] ] ]).
    destruct (SR0 _ _ _ _ _ (or_introl N12) HJ Fa Run) as (J2 & M2 & Kv).
    destruct (CS (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) (snd sor_s) KO
                (BRe :: TE) REL_REST HT ltac:(vm_compute; reflexivity) _ _ _ _ _ _ _ Xr Ee J2) as (J3 & M3 & T3 & O).
    { assert (C1 : setk (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) (snd sor_s) OH._t'1 true false false = true) by (vm_compute; reflexivity).
      assert (C2 : setk (fst (fst sor_s)) (snd (fst sor_s)) (pick isS (map fst (fn_params OH.f_spawn_object_relative)) (fst (snd SRe))) (snd sor_s) OH._obj true false false = true) by (vm_compute; reflexivity).
      refine (ti_set lp pool k _ _ _ _ _ _ _ _ _ _ _ _ C2 (fun _ => Kv) _ _); [ | discriminate | discriminate ].
      refine (ti_set lp pool k _ _ _ _ _ _ _ _ _ _ _ _ C1 (fun _ => Kv) _ _); [ | discriminate | discriminate ].
      exact (ti_mono lp pool k _ _ _ _ _ _ _ M2 HTI). }
    exact (conj J3 (conj (mono_tr _ _ _ _ _ _ M2 M3) (conj T3 O))).
  Qed.

  Lemma hid_good : ~ In (v_s st0) ObjCensus.live12 -> Good obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop [] KA.
  Proof.
    intros N12. destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    assert (Fn : is_fn G obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop obj_behaviors.f_bhv_1up_hidden_in_pole_spawner_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12)); vm_compute; reflexivity).
    assert (Fi : is_fn G OB._is_point_within_radius_of_mario OB.f_is_point_within_radius_of_mario)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12)); vm_compute; reflexivity).
    assert (Ci : chk_fun CE TE OB.f_is_point_within_radius_of_mario [KA; KA; KA; KA] KI = true) by (vm_compute; reflexivity).
    pose proof (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce TE _ _ _ _ te2 Fi Ci) as Gi. clear Fi Ci.
    pose proof (tgc TE _ (snd IPe) te2 Gi) as H1. change (TG (IPe :: TE)) in H1.
    pose proof (tgc (IPe :: TE) _ (snd SRe) H1 (sor_good N12)) as HT. change (TG (SRe :: IPe :: TE)) in HT.
    assert (C : chk_fun CE (SRe :: IPe :: TE) obj_behaviors.f_bhv_1up_hidden_in_pole_spawner_loop [] KA = true) by (vm_compute; reflexivity).
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (SRe :: IPe :: TE) _ _ _ _ HT Fn C).
  Qed.

  Lemma tts3 : TG TE -> Good OH._try_to_spawn_object [KA; KA; KO; KM; KS] KO.
  Proof. eapply NativeOwn.tts_good; eassumption. Qed.
  Lemma te3x : TG TE3.
  Proof.
    destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    refine (tab_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce ENTS3 TE _ TE3 te2 _ te3_run).
    unfold ENTS3. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12)); vm_compute; reflexivity ] | ]). constructor.
  Qed.

  Lemma par_good : Good BA._bhv_particle_loop [] KA.
  Proof.
    destruct ops2 as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof (tts3 te2) as G0.
    pose proof (tgc TE3 _ (snd TSe) te3x G0) as HT. change (TG (TSe :: TE3)) in HT.
    assert (Fn : is_fn G BA._bhv_particle_loop BA.f_bhv_particle_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    assert (C : chk_fun CE (TSe :: TE3) BA.f_bhv_particle_loop [] KA = true) by (vm_compute; reflexivity).
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (TSe :: TE3) _ _ _ _ HT Fn C).
  Qed.
  End ST.

  Theorem own2_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) own2_sites.
  Proof.
    eapply NativeOwn.own_gen; try eassumption. intros s i f [E | [E | []]]; injection E as <- <- <-; (split; [ vm_compute; reflexivity | ]);
      intros st Hst Es HQ F1 Hncf Hnt Hnb; [ | exact (par_good st Hst HQ F1 Hncf Hnt Hnb) ].
    apply (hid_good st Hst HQ F1 Hncf Hnt Hnb). intros I0. pose proof (proj2 (ObjFamily.Qfam_live12 _ _ HQ) I0) as I1. rewrite Es in I1.
    assert (B : fam_okt [] ObjCensus.live12 [] behavior_data._bhvHidden1UpInPoleSpawner = true) by (vm_compute; reflexivity).
    exact (proj1 (proj2 (fam_split _ _ _ _ B)) I1).
  Qed.
End KEEP2.
