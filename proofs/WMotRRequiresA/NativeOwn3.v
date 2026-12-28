(* ======================================================================= *)
(* NativeOwn3.v -- the water splash and the small particle (GOAL 2 objects), *)
(* in NativeOwn.v's form.                                                    *)
(*   fun_run    NativeRun.fun_ok_b for a body that is not the symbol's       *)
(*   tab_call   a call f(o, &TABLE), from what f does with that table        *)
(*   js_tabs    the writable tables (TABS) hold their initializers all along *)
(*   swd_ok     spawn_water_droplet with the splash's table: SplashNat.sd_rw *)
(*              names the script, and NativeRun's checker takes that body    *)
(*   own3_keep  native_res_on at own3_sites                                  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily ObjSelf NvTab
  ObjInv ObjCensus SpawnRow StepFree PreKeep SlotHole PostKeep NativeSweep NativeSpawn NativeBulk NativeRun NativeOwn TabDef FfWorld SplashNat.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Import NativeRun NativeOwn.

Section RUN.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (go pool : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation mono := (mono lp pool kc).
  Variable J : mem -> Prop.
  Hypothesis Jcur : forall m, J m -> BhvStep.cur go pool (kc * OW.OSZ) m.
  Variable nbJ : block.
  Hypothesis Jal : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nbJ b.
  Hypothesis Jfr : forall m b lo hi m1, J m -> Ple nbJ b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1.
  Notation kval := (kval lp pool kc).
  Notation TI := (TI lp pool kc).
  Notation EE := (EE nbJ).
  Notation SOK := (SOK lp pool kc J nbJ).

  Definition Run (fn : function) (ks : list kd) (rk : kd) : Prop := forall m args t m' vr, J m -> Forall2 (fun k v => kval k m v) ks args ->
    eval_funcall function_entry2 G m (Internal fn) args t m' vr -> J m' /\ mono m m' /\ kval rk m' vr.
  Lemma fun_run : forall so si sp fn ks rk, chk_sig so si sp fn ks rk = true ->
    SOK so si (pick isS (map fst (fn_params fn)) ks) sp rk (fn_body fn) -> Run fn ks rk.
  Proof.
    pose proof (alloc_ok lp pool kc J nbJ Jal) as alloc_ok. pose proof (free_ok lp pool kc J nbJ Jfr) as free_ok.
    pose proof (bind_ok lp pool kc) as bind_ok. pose proof (list_forall2_mono_k lp pool kc) as list_forall2_mono_k. pose proof (kval_mono lp pool kc) as kval_mono.
    intros so si sp fn ks rk C HB m args t m' vr HJ Fa Hev.
    unfold chk_sig in C.
    set (ss := pick isS (map fst (fn_params fn)) ks) in *.
    apply andb_prop in C as [C C3]. apply andb_prop in C as [C C2]. apply andb_prop in C as [C0 C1].
    inv Hev. match goal with E : function_entry2 _ _ _ _ _ _ _ |- _ => inv E end.
    match goal with A : alloc_variables _ _ _ _ _ _ |- _ =>
      destruct (alloc_ok _ _ _ _ _ A HJ ltac:(intros x0 b0 ty0 E0; rewrite PTree.gempty in E0; discriminate E0) C1) as (Ja & Ma & Ee); clear A end.
    assert (Fa' := list_forall2_mono_k _ _ _ _ Ma Fa). clear Fa. rename Fa' into Fa. clear HJ. rename Ja into HJ.
    match goal with B : bind_parameter_temps _ _ _ = Some ?l0, _ : J ?m0 |- _ =>
      rename B into Bd; assert (T0 : TI so si ss sp m0 l0) end.
    { refine (bind_ok so si ss sp _ _ ks _ _ _ _ C2 Fa Bd). intros x v L.
      destruct (undef_in _ _ _ L) as (-> & Ix). split; [ intros _ b0 o0 E0; discriminate E0 | split; [ intros _ b0 o0 E0; discriminate E0 | split; [ | intros _ b0 o0 E0; discriminate E0 ] ] ].
      intros E. exfalso. apply in_map_iff in Ix as (y & Ey & Iy). pose proof (proj1 (forallb_forall _ _) C3 y Iy) as K. cbv beta in K.
      rewrite Ey, E in K. discriminate K. }
    match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (HB _ _ _ _ _ _ _ X Ee HJ T0) as (J1 & M1 & _ & O1) end.
    match goal with R : Mem.free_list _ (blocks_of_env _ ?e0) = Some _ |- _ => rename R into Fr;
      assert (Bl : forall b0 lo0 hi0, In (b0, lo0, hi0) (blocks_of_env G e0) -> Ple nbJ b0) end.
    { intros b0 lo0 hi0 I0. unfold blocks_of_env in I0. apply in_map_iff in I0 as ([x0 [b1 ty1]] & E1 & I1).
      cbn [block_of_binding] in E1. injection E1 as E1 _ _. subst b1.
      exact (proj2 (Ee _ _ _ (PTree.elements_complete _ _ _ I1))). }
    destruct (free_ok _ _ _ J1 Bl Fr) as (J2 & M2).
    match type of Fr with Mem.free_list ?mz _ = _ => set (me := mz) in * end.
    split; [ exact J2 | split; [ exact (mono_tr _ _ _ _ _ _ Ma (mono_tr _ _ _ _ _ _ M1 M2)) | ] ].
    apply (kval_mono rk _ _ _ M2). clear J2 M2.
    assert (Ku : kval rk me Vundef)
      by (destruct rk; try discriminate C0; [ intros b0 o0 E; discriminate E | intros b0 o0 E; discriminate E | exact I ]).
    match goal with O : outcome_result_value _ _ _ _ |- _ => rename O into Or end.
    destruct out as [ | | | [[v ty] |] ]; cbn [outcome_result_value] in Or; try contradiction.
    1, 3: destruct (fn_return fn); try contradiction; match goal with E : _ = Vundef |- _ => rewrite E end; exact Ku.
    assert (Cs : exists ty', sem_cast v ty ty' me = Some vr) by (destruct (fn_return fn); destruct Or as (_ & E); eexists; exact E).
    destruct Cs as (ty' & Cs). cbn [OutOk] in O1. destruct rk; try discriminate C0.
    - intros b0 o0 ->. exact (O1 b0 o0 (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Cs)).
    - exact (np_cast _ _ _ _ _ Cs O1).
    - exact I.
  Qed.

  Lemma sok_loop : forall so si ss sp rk s1 s2, SOK so si ss sp rk s1 -> SOK so si ss sp rk s2 -> SOK so si ss sp rk (Sloop s1 s2).
  Proof.
    intros so si ss sp rk s1 s2 H1 H2 e le m t le' m' out X. remember (Sloop s1 s2) as s eqn:Es. revert Es.
    induction X; intros Es; try discriminate Es; injection Es as -> ->; intros Ee HJ T0.
    - destruct (H1 _ _ _ _ _ _ _ X Ee HJ T0) as (J1 & M1 & T1 & O1). split; [ exact J1 | split; [ exact M1 | split; [ exact T1 | ] ] ].
      match goal with H : out_break_or_return _ _ |- _ => inv H end; [ exact I | exact O1 ].
    - destruct (H1 _ _ _ _ _ _ _ X1 Ee HJ T0) as (J1 & M1 & T1 & _). destruct (H2 _ _ _ _ _ _ _ X2 Ee J1 T1) as (J2 & M2 & T2 & O2).
      split; [ exact J2 | split; [ exact (mono_tr _ _ _ _ _ _ M1 M2) | split; [ exact T2 | ] ] ].
      match goal with H : out_break_or_return _ _ |- _ => inv H end; [ exact I | exact O2 ].
    - destruct (H1 _ _ _ _ _ _ _ X1 Ee HJ T0) as (J1 & M1 & T1 & _). destruct (H2 _ _ _ _ _ _ _ X2 Ee J1 T1) as (J2 & M2 & T2 & _).
      destruct (IHX3 eq_refl Ee J2 T2) as (J3 & M3 & T3 & O3).
      exact (conj J3 (conj (mono_tr _ _ _ _ _ _ (mono_tr _ _ _ _ _ _ M1 M2) M3) (conj T3 O3))).
  Qed.

  (* f(o, &TABLE) *)
  Definition TabF (f A : ident) : Prop := forall b fd ba m v t m' vr, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    Genv.find_symbol G A = Some ba -> J m -> kval KO m v -> eval_funcall function_entry2 G m fd [v; Vptr ba Ptrofs.zero] t m' vr -> J m' /\ mono m m'.
  Lemma tab_call : forall so si ss sp rk f A a t1 a1 t2 a2 tyA t3 a3 r cc, TabF f A -> mem_i f LV = false -> mem_i A LV = false -> objv so si a = true ->
    SOK so si ss sp rk (Scall None (Evar f (Tfunction [Tpointer t1 a1; Tpointer t2 a2] r cc)) [a; Eaddrof (Evar A tyA) (Tpointer t3 a3)]).
  Proof.
    intros so si ss sp rk f A a t1 a1 t2 a2 tyA t3 a3 r cc HF Nf NA Ho e le m t le' m' out X Ee HJ HTI. inv X.
    match goal with H : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in H; injection H as <- <- <- end.
    match goal with E : eval_expr _ _ _ _ (Evar f _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ (Evar f _) _ _ _ |- _ => inv L end.
    { match goal with K : e ! f = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K Nf) end. }
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with K : access_mode _ = _ |- _ => try discriminate K | _ => idtac end.
    match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
    match goal with E : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv E end; [ | match goal with L : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv L end ].
    match goal with L : eval_lvalue _ _ _ _ (Evar A _) _ _ _ |- _ => inv L end.
    { match goal with K : e ! A = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K NA) end. }
    match goal with C : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in C; apply ptr_cast in C; subst end.
    match goal with E : eval_expr _ _ _ _ a ?w |- _ => pose proof (objv_ok lp go pool kc Hgo Hkc J Jcur nbJ so si ss sp _ Ee _ _ HJ HTI _ _ E Ho) as Kv end.
    match goal with C : sem_cast ?w _ _ _ = Some ?z |- _ =>
      assert (Kz : kval KO m z) by (intros b0 o0 ->; exact (Kv b0 o0 (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ C))) end.
    match goal with E0 : eval_funcall _ _ _ _ _ _ _ _ |- _ => destruct (HF _ _ _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) HJ Kz E0) as (J1 & M1) end.
    exact (conj J1 (conj M1 (conj (ti_mono lp pool kc so si ss sp _ _ _ M1 HTI) I))).
  Qed.
End RUN.

Lemma tab_no : forall t, In t TabDef.tab_ids -> t <> BS._gCurBhvCommand /\ t <> OLP._gObjectPool.
Proof.
  intros t I. apply TabDef.tab_l_eq in I. assert (Q : forallb (fun x => negb (Pos.eqb x BS._gCurBhvCommand) && negb (Pos.eqb x OLP._gObjectPool)) TabDef.tab_l = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Q t I) as Q1. cbv beta in Q1. apply andb_prop in Q1 as (Q1 & Q2). apply negb_true_iff in Q1, Q2. split; apply Pos.eqb_neq; assumption.
Qed.

(* ---- the bodies ---- *)
Definition own3_sites : list NativeSweep.site :=
  [ (behavior_data._bhvWaterSplash, 6%nat, BA._bhv_water_splash_spawn_droplets);
    (behavior_data._bhvWaterSplash, 9%nat, BA._bhv_water_splash_spawn_droplets);
    (behavior_data._bhvSmallParticle, 6%nat, BA._bhv_particle_loop) ].
Definition ENTS3 : list ENT :=
  [ (SCO._find_water_level, SCO.f_find_water_level, ([KA; KA], KI));
    (OH._random_f32_around_zero, OH.f_random_f32_around_zero, ([KA], KI));
    (OH._obj_translate_xz_random, OH.f_obj_translate_xz_random, ([KO; KA], KA));
    (BA._scale_bubble_sin, BA.f_scale_bubble_sin, ([], KA)) ].
Definition TE3 : ctab := Eval vm_compute in snd (tab_runc CE TE ENTS3).
Lemma te3_run : tab_runc CE TE ENTS3 = (map (fun _ => true) ENTS3, TE3).
Proof. vm_compute. reflexivity. Qed.
Definition swd_s := Eval vm_compute in srt (SOe :: TE3) SplashNat.sd_rw [KO; KA].
Definition spl_s := Eval vm_compute in srt (SOe :: TE3) BA.f_bhv_water_splash_spawn_droplets [].

Set Default Timeout 40.
Section KEEP3.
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
  Lemma ops3 : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof. eapply NativeOwn.ops; eassumption. Qed.
  Lemma te3 : TG TE.
  Proof. eapply NativeOwn.te_good; eassumption. Qed.
  Lemma chk3 : forall so si ss sp rk T s, TG T -> chk CE T so si ss sp rk s = true -> SOK lp pool k J nb0 so si ss sp rk s.
  Proof. eapply NativeOwn.chk_s; eassumption. Qed.
  Lemma so3 : ~ In (v_s st0) ObjCensus.live12 -> Good OH._spawn_object [KO; KM; KS] KO.
  Proof. eapply NativeOwn.so_good; eassumption. Qed.
  Lemma tts3 : TG TE -> Good OH._try_to_spawn_object [KA; KA; KO; KM; KS] KO.
  Proof. eapply NativeOwn.tts_good; eassumption. Qed.
  Lemma fn_oh : forall f fn, (prog_defmap OH.prog) ! f = Some (Gfun (Internal fn)) -> is_fn G f fn.
  Proof. intros f fn D. exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D). Qed.

  Lemma te3x : TG TE3.
  Proof.
    destruct ops3 as (O1 & O2 & O3 & O4 & O5 & O6).
    refine (tab_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce ENTS3 TE _ TE3 te3 _ te3_run).
    unfold ENTS3. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12)); vm_compute; reflexivity ] | ]). constructor.
  Qed.

  (* the ghost's world has the tables, and the update's stores are elsewhere *)
  Lemma js_tabs : forall m, J m -> TabDef.TABS G m.
  Proof.
    intros m (_ & _ & _ & g & (HP & _) & _ & U & _). pose proof HP as (_ & (_ & _ & _ & _ & _ & _ & W) & _).
    refine (TabDef.tabs_unch G _ g m U _ _ (FfWorld.lvl_w_tabs _ _ W)).
    - intros b (t & _ & S). exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g t b HP S).
    - intros b o (t & It & S). destruct (tab_no t It) as (N1 & N2).
      split; [ intros E | intros (E & _) ]; subst b; [ exact (N1 (Genv.genv_vars_inj _ _ _ S Hbcc)) | exact (N2 (Genv.genv_vars_inj _ _ _ S Hp)) ].
  Qed.

  Lemma swd_ok : ~ In (v_s st0) ObjCensus.live12 -> TabF lp pool k J OH._spawn_water_droplet SplashNat.DPT.
  Proof.
    intros N12. destruct ops3 as (O1 & O2 & O3 & O4 & O5 & O6). pose proof js_tabs as JT.
    pose proof (so3 N12) as G0.
    pose proof (tgc TE3 _ (snd SOe) te3x G0) as HT. change (TG (SOe :: TE3)) in HT.
    assert (R : Run lp pool k J SplashNat.sd_rw [KO; KA] KO).
    { refine (fun_run lp pool k J nb0 O5 O6 (fst (fst swd_s)) (snd (fst swd_s)) (snd swd_s) _ _ _ _ _); [ vm_compute; reflexivity | ].
      refine (chk3 _ _ _ _ _ (SOe :: TE3) _ HT _). vm_compute. reflexivity. }
    intros b fd ba m v t m' vr Sb Ff Sa HJ Kv E.
    rewrite (fn_oh OH._spawn_water_droplet OH.f_spawn_water_droplet ltac:(vm_compute; reflexivity) b fd Sb Ff) in E.
    apply (SplashNat.sd_run lp H12 m ba v t m' vr (JT m HJ) Sa) in E.
    destruct (R m _ t m' vr HJ (Forall2_cons _ _ Kv (Forall2_cons _ _ I (Forall2_nil _))) E) as (J1 & M1 & _). exact (conj J1 M1).
  Qed.

  Lemma spl_good : ~ In (v_s st0) ObjCensus.live12 -> Good BA._bhv_water_splash_spawn_droplets [] KA.
  Proof.
    intros N12. destruct ops3 as (O1 & O2 & O3 & O4 & O5 & O6). pose proof (swd_ok N12) as SW. pose proof te3x as HT. pose proof chk3 as CS.
    assert (Fn : is_fn G BA._bhv_water_splash_spawn_droplets BA.f_bhv_water_splash_spawn_droplets)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst spl_s)) (snd (fst spl_s)) (snd spl_s) _ _ _ _ Fn _ _); [ vm_compute; reflexivity | ].
    unfold BA.f_bhv_water_splash_spawn_droplets. cbn [fn_body fn_params].
    repeat first
      [ refine (CS _ _ _ _ _ TE3 _ HT _); vm_compute; reflexivity
      | refine (tab_call lp go pool k Hgo Hk J O1 nb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SW _ _ _); vm_compute; reflexivity
      | apply sok_seq | apply sok_if | apply sok_loop ].
  Qed.

  Lemma par_good : Good BA._bhv_particle_loop [] KA.
  Proof.
    destruct ops3 as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof (tts3 te3) as G0.
    pose proof (tgc TE3 _ (snd TSe) te3x G0) as HT. change (TG (TSe :: TE3)) in HT.
    assert (Fn : is_fn G BA._bhv_particle_loop BA.f_bhv_particle_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (TSe :: TE3) _ _ _ _ HT Fn ltac:(vm_compute; reflexivity)).
  Qed.
  End ST.

  Theorem own3_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) own3_sites.
  Proof.
    assert (N : forall st, ObjFamily.Qfam (v_s st0) st -> v_s st = behavior_data._bhvWaterSplash -> ~ In (v_s st0) ObjCensus.live12).
    { intros st HQ Es I0. pose proof (proj2 (ObjFamily.Qfam_live12 _ _ HQ) I0) as I1. rewrite Es in I1.
      assert (B : fam_okt [] ObjCensus.live12 [] behavior_data._bhvWaterSplash = true) by (vm_compute; reflexivity).
      exact (proj1 (proj2 (fam_split _ _ _ _ B)) I1). }
    eapply NativeOwn.own_gen; try eassumption. intros s i f [E | [E | [E | []]]]; injection E as <- <- <-; (split; [ vm_compute; reflexivity | ]);
      intros st Hst Es HQ F1 Hncf Hnt Hnb.
    - exact (spl_good st Hst HQ F1 Hncf Hnt Hnb (N st HQ Es)).
    - exact (spl_good st Hst HQ F1 Hncf Hnt Hnb (N st HQ Es)).
    - exact (par_good st Hst HQ F1 Hncf Hnt Hnb).
  Qed.
End KEEP3.
