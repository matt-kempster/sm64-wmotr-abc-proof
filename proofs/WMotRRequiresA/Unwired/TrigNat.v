(* TrigNat.v -- bhvHidden1UpInPoleTrigger@6 (bhv_1up_hidden_in_pole_trigger_loop): native_res_on.  The counter store goes to another
   slot, so it is a step of the ghost (CoinStep.jsg_put); the trigger's own store is FreeHole.free_exit's *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area behavior_actions obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require FpuFloor SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals ObjAlloc ObjLoop
  ObjInv ObjRows StepFree GsfrKeep NativeSweep TurnTab FfWorld LidReal SpawnNv PreKeep.
From SM64.Proofs.WMotRRequiresA Require StarKeep FreeHole CoinStep CoinMid RedCall.
From SM64.Proofs.WMotRRequiresA Require NearBhv.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module BD := SM64.Generated.behavior_data.
Module OB := SM64.Generated.obj_behaviors.
Module SK := StarKeep.
Module FR := FreeHole.
Module CS := CoinStep.
Module NB := NearBhv.
Definition TRIG : ident := BD._bhvHidden1UpInPoleTrigger.
Definition UP : ident := BD._bhvHidden1UpInPole.

(* a statement with no store and no call *)
Fixpoint quiet (s : statement) : bool := match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => quiet a && quiet b | _ => false end.
Lemma quiet_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> quiet s = true -> m' = m.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros Q; cbn [quiet] in Q; try discriminate Q; try reflexivity;
    try (apply andb_prop in Q as (Q1 & Q2)); try congruence.
  - rewrite (IHexec_stmt2 Q2). exact (IHexec_stmt1 Q1).
  - exact (IHexec_stmt Q1).
  - destruct b; [ exact (IHexec_stmt Q1) | exact (IHexec_stmt Q2) ].
  - exact (IHexec_stmt Q1).
  - rewrite (IHexec_stmt2 Q2). exact (IHexec_stmt1 Q1).
  - rewrite IHexec_stmt3 by (cbn [quiet]; rewrite Q1, Q2; reflexivity). rewrite (IHexec_stmt2 Q2). exact (IHexec_stmt1 Q1).
Qed.
Lemma dm_col : (prog_defmap OH.prog) ! OH._obj_check_if_collided_with_object = Some (Gfun (Internal OH.f_obj_check_if_collided_with_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma col_same : forall lp, linked12 lp -> forall va m v m', calls (lp_ge lp) OH._obj_check_if_collided_with_object va m v m' -> m' = m.
Proof.
  intros lp H12 va m v m' (b & fd & t & S & F & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_col _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.

Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Let Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12).
Variables (pool go la : block) (k : Z).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
Hypothesis Hk : 0 <= k < OW.NSLOT.
Notation oc := (k * OW.OSZ).
Variables (m : mem) (R6 : list Z).
Hypothesis Hc : Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
Hypothesis Vv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Hypothesis Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero).
Hypothesis Lup : forall b, Genv.find_symbol G UP = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)).
Hypothesis Rg : OW.ring_i m pool la 6 = Some R6.
Definition Res (m' : mem) : Prop := m' = m \/ exists m2 m3, Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m2
  /\ (m3 = m2 \/ exists j i, 0 <= j < OW.NSLOT /\ In j R6 /\ OW.is_bhv G pool m j UP /\ Mem.store Mint32 m2 pool (j * OW.OSZ + 244) (Vint i) = Some m3)
  /\ Mem.store Mint16signed m3 pool (oc + 116) (Vint Int.zero) = Some m'.
Lemma near_call : forall b v m', Genv.find_symbol G UP = Some b -> calls G OH._cur_obj_nearest_object_with_behavior [Vptr b Ptrofs.zero] m v m' ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m' /\ NB.nos pool b m R6 v.
Proof.
  intros b v m' Sb (bf & fd & t & S & Ff & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) RedCall.dm_near _ _ S Ff) in H.
  assert (Npl : pool <> la) by (intros E; subst la; refine (Genv.global_addresses_distinct G _ Hp Hla eq_refl); vm_compute; discriminate).
  exact (NB.near6 lp H12 (RedCall.sq_same lp H12 Hsq) pool la b m R6 t m' v Npl (Vv _ _ Hla) (Vv _ _ Hp) (fun b0 S0 => conj (Vv _ _ S0) (Lgl b0 S0)) (Vv _ _ Sb) (Lup b Sb) Rg H).
Qed.
Ltac cas := let w := fresh "w" in let E := fresh "E" in intros w E; match type of E with sem_cast (Vptr _ _) (tarray _ _) _ _ = _ => cbn in E; injection E as <-; evs end.
Ltac gls := let b := fresh "bs" in let S := fresh "Sb" in intros b S; match type of S with Genv.find_symbol _ _ = Some _ => idtac end.
Ltac gn := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | ldu | (split; [ reflexivity | ]) | gls | cas | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
Ltac cnt := lazymatch goal with
  | |- forall v, Mem.load Mint32 _ _ _ = Some v -> _ => let v := fresh "c" in intros v _; destruct v; evs
  | |- forall v, sem_binary_operation _ Oadd _ tint (Vint _) tint _ = Some v -> _ => let E := fresh "E" in intros ? E; cbn in E; first [ discriminate E | injection E as <- ]; evs end.
Theorem trig_run : forall t m' vr, eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_hidden_in_pole_trigger_loop) [] t m' vr -> Res m'.
Proof.
  intros t m' vr Hev. pose proof Hc as Lc. assert (Ro : 0 <= oc /\ oc + 608 <= 4294967295) by (clear - Hk; unfold OW.NSLOT, OW.OSZ in *; lia).
  assert (Sco : Genv.find_symbol G OB._gCurrentObject = Some go) by exact Hgo.
  fstart OB.f_bhv_1up_hidden_in_pole_trigger_loop.
  gn.
  intros vc mc C1. apply (col_same lp H12) in C1. subst mc. gn.
  2:{ unfold Post. evs. left. reflexivity. }
  match goal with S0 : Genv.find_symbol _ OB._bhvHidden1UpInPole = Some ?b |- _ => rename S0 into Su; rename b into bu end.
  intros vn mn C2. apply (near_call bu _ _ Su) in C2 as (U2 & N2).
  assert (Lc2 : Mem.load Mint32 mn go 0 = Some (Vptr pool (Ptrofs.repr oc))) by (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U2); [ intros; exact (Vv _ _ Hgo) | exact Lc ]).
  destruct N2 as [-> | (j & Rj & -> & Ij & Hj)].
  - stp. evs. stp. stp. rewrite Int.eq_true. cbn [negb]. gn.
    all: intros mz Sz; ofs Sz; unfold Post; evs; right; exists mn, mn; split; [ exact U2 | split; [ left; reflexivity | exact Sz ] ].
  - assert (Rj' : 0 <= j * OW.OSZ /\ j * OW.OSZ + 608 <= 4294967295) by (clear - Rj; unfold OW.NSLOT, OW.OSZ in *; lia).
    unfold OW.slot_v. repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | cnt | ldu | (split; [ reflexivity | ]) | gls | cas | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
    all: match goal with
      | |- forall _, Mem.store Mint32 _ _ _ _ = Some _ -> _ => idtac
      | |- forall _, Mem.store _ _ _ _ _ = Some _ -> _ => intros mz Sz; ofs Sz; unfold Post; evs; right; exists mn, mn; split; [ exact U2 | split; [ left; reflexivity | exact Sz ] ] end.
    intros m3 S3.
    assert (E3 : Ptrofs.unsigned (padd (padd (padd (Ptrofs.repr (j * OW.OSZ)) 136) 0) (4 * Int.signed (Int.repr 27))) = j * OW.OSZ + 244).
    { change (4 * Int.signed (Int.repr 27)) with 108. unfold padd. clear - Rj'. set (z := j * OW.OSZ) in *. clearbody z.
      rewrite (Ptrofs.unsigned_repr z) by num. rewrite (Ptrofs.unsigned_repr (z + 136)) by num. rewrite (Ptrofs.unsigned_repr (z + 136 + 0)) by num.
      rewrite Ptrofs.unsigned_repr by num. lia. }
    rewrite E3 in S3.
    assert (Lc3 : Mem.load Mint32 m3 go 0 = Some (Vptr pool (Ptrofs.repr oc))).
    { rewrite (Mem.load_store_other _ _ _ _ _ _ S3); [ exact Lc2 | left; intros E; subst go; refine (Genv.global_addresses_distinct G _ Hgo Hp eq_refl); vm_compute; discriminate ]. }
    gn. intros mz Sz; ofs Sz; unfold Post; evs; right; exists mn, m3. split; [ exact U2 | split; [ right; exists j, (Int.add i (Int.repr 1)); exact (conj Rj (conj Ij (conj (ex_intro _ bu (conj Su Hj)) S3))) | exact Sz ] ].
Qed.
End RUN.
Section COIN.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).

  (* the slot a search for bhvHidden1UpInPole finds is not Mario's *)
  Hypothesis HMB : forall g la rs j, Pobjc g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs) ->
    OW.runs G pool g j OW.MARIOS = true -> OW.is_bhv G pool g j OW.MARIOS.
  Notation V m st := (BhvStep.vmc G bcc pool oc m st).

  Lemma gr_glob : forall g m, GR g m -> forall id b ch z v, Genv.find_symbol G id = Some b -> Pos.eqb id OLP._gObjectPool = false ->
    Pos.eqb id BS._gCurBhvCommand = false -> Mem.load ch g b z = Some v -> Mem.load ch m b z = Some v.
  Proof using Hp Hbcc.
    intros g m (_ & Ug & _) id b ch z v S N2 N3 L. apply Pos.eqb_neq in N2, N3.
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ].
    intros i _. split; [ exact (Genv.global_addresses_distinct G N3 S Hbcc) | intros (E & _); exact (Genv.global_addresses_distinct G N2 S Hp E) ].
  Qed.
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X).
  Lemma inv_jsg : forall st m, SK.plain (v_s st) = true -> INV st m -> V m st -> exists g, JSg st g m.
  Proof using Type.
    intros st m Pl HI HV. destruct (SK.s_open_p lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m Pl HI) as (Hnb & Hc & g & HG & (G1 & G2 & G3)).
    exists g. exact (conj Hnb (conj Hc (conj HV (conj HG (conj G1 (conj G2 G3)))))).
  Qed.
  Lemma jsg_inv : forall st m g, SK.plain (v_s st0) = true -> SK.plain (v_s st) = true -> JSg st g m -> INV st m.
  Proof using Type.
    intros st m g P0 Pl (Hnb & Hc & HV & HG & G1 & G2 & G3).
    refine (SK.s_close lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X (v_s st0) eq_refl P0 st m g _ Hnb Hc HG (conj G1 (conj G2 G3))).
    intros (E & _). rewrite E in Pl. vm_compute in Pl. discriminate Pl.
  Qed.

  Definition trig_sites : list NativeSweep.site := [(TRIG, 6%nat, OB._bhv_1up_hidden_in_pole_trigger_loop)].
  Lemma dm_trig : (prog_defmap OB.prog) ! OB._bhv_1up_hidden_in_pole_trigger_loop = Some (Gfun (Internal OB.f_bhv_1up_hidden_in_pole_trigger_loop)).
  Proof using Type. vm_compute. reflexivity. Qed.
  Theorem trig_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) trig_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (Pl : SK.plain (v_s st) = true) by (rewrite Es; vm_compute; reflexivity).
    assert (Fs : FR.free_s (v_s st0) = true) by (apply (FR.free_fam _ _ HQ); rewrite Es; vm_compute; reflexivity).
    assert (P0 : SK.plain (v_s st0) = true) by exact (FR.s_plain (v_s st0) Fs).
    destruct (inv_jsg st m Pl HI HV) as (g & HJ).
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_trig _ _ Hs Hff) in Hev.
    pose proof HJ as (Hnb & Hc & _ & (HP & HVg & HX) & Hgr).
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rg.
    assert (Rm : OW.rings m pool la = Some rs) by (rewrite <- Rg; exact (CS.gl_rings lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m la HJ S2)).
    assert (VM : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b).
    { intros id b S. exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id b HP S) (Ple_trans _ _ _ (proj1 Hgr) Hnb)). }
    assert (Rs : Res lp pool k m (nth 6 rs []) m1).
    { refine (trig_run lp H12 Hsq pool go la k Hp S2 Hgo Hk m (nth 6 rs []) Hc VM _ _ (ObjLoop.rings_nth _ _ _ _ Rm 6%nat ltac:(unfold OW.NLIST; lia)) t m1 vres Hev).
      - intros b S. change OH._gObjectLists with OLP._gObjectLists in S. rewrite S4 in S. injection S as <-.
        exact (gr_glob g m Hgr _ gol _ _ _ S4 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
      - intros b S. destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C UP b 0%nat (Init_int32 (Int.repr 393216)) S) as (v & L & E);
          [ apply GsfrKeep.ex_in; vm_compute; reflexivity | vm_compute; reflexivity | ]. cbn in E. subst v.
        exact (gr_glob g m Hgr _ b _ _ _ S ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) L). }
    assert (FIN : forall m3, INV st m3 -> V m3 st -> (m1 = m3 \/ Mem.store Mint16signed m3 pool (oc + 116) (Vint Int.zero) = Some m1) ->
              (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ V m1 st).
    { intros m3 I3 V3 S. refine (FR.free_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv ObjFrame.allow_n FR.aw_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt
              (v_s st0) eq_refl Fs st m3 m1 Pl Hst I3 V3 _ _ (or_introl _) (or_introl _)).
      - destruct S as [-> | S]; [ apply Mem.unchanged_on_refl | ]. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi [(_ & N) | (N & _)]; [ | exact (N eq_refl) ].
        apply N. unfold FR.Hz, FR.FH. cbn [size_chunk] in Hi. lia.
      - destruct S as [-> | S]; [ apply BhvStep.nvB_refl | exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S Logic.I) ].
      - destruct S as [-> | S]; [ reflexivity | apply (Mem.load_store_other _ _ _ _ _ _ S); right; unfold O_INTERACT_TYPE, RAW_OFF; cbn [size_chunk]; lia ].
      - destruct S as [-> | S]; [ reflexivity | apply (Mem.load_store_other _ _ _ _ _ _ S); right; unfold OW.O_BHV; cbn [size_chunk]; lia ]. }
    destruct Rs as [-> | (m2 & m3 & U2 & Mid & S)]; [ exact (FIN m HI HV (or_introl eq_refl)) | ].
    destruct (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g m m2 HJ) as (J2 & _).
    { refine (Mem.unchanged_on_implies _ _ _ _ U2 _). intros b z L _. exact (Plt_Ple_trans _ _ _ L Hnb). }
    assert (J3 : exists g3, JSg st g3 m3).
    { destruct Mid as [-> | (j & i & Rj & Ij & Hj & S3')]; [ exists g; exact J2 | ].
      assert (Il : In j (concat rs)).
      { apply in_concat. exists (nth 6 rs []). split; [ apply nth_In | exact Ij ]. destruct (lt_dec 6 (length rs)) as [L | L]; [ exact L | exfalso ].
        rewrite nth_overflow in Ij by lia. exact Ij. }
      assert (Hjg : OW.is_bhv G pool g j UP).
      { destruct Hj as (b & Sb & Lb). exists b. split; [ exact Sb | ]. rewrite <- Lb. symmetry.
        apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 j OW.O_BHV HJ); unfold OW.O_BHV; cbn [size_chunk]; lia. }
      assert (NB : forall s, s <> UP -> OW.is_bhv G pool g j s -> False).
      { intros s N (b & Sb & Lb). destruct Hjg as (b' & Sb' & Lb'). rewrite Lb in Lb'. injection Lb' as <-. exact (N (Genv.genv_vars_inj _ _ _ Sb Sb')). }
      assert (NM : OW.runs G pool g j OW.MARIOS = false).
      { destruct (OW.runs G pool g j OW.MARIOS) eqn:R; [ exfalso | reflexivity ].
        refine (NB OW.MARIOS _ (HMB g la rs j HP S2 Rg Il R)). vm_compute. discriminate. }
      assert (NHs : OW.runs G pool g j OW.HSTARS = false).
      { destruct (OW.runs G pool g j OW.HSTARS) eqn:R; [ exfalso | reflexivity ].
        refine (NB OW.HSTARS _ (proj1 (proj2 (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) j Il)) OW.HSTARS (or_introl eq_refl) R)). vm_compute. discriminate. }
      destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 (ex_intro _ st (conj eq_refl Hst)) HXt g m2 Mint32 pool (j * OW.OSZ + 244) (Vint i) m3 J2)
        as (g3 & _ & J3 & _); [ | | exact S3' | exists g3; exact J3 ].
      - left. split; [ reflexivity | exists j, 244 ]. cbn [size_chunk]. repeat split; lia.
      - intros g1 Sg. exact (CoinMid.par_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g g1 j 244 Mint32 i Rj
          (or_intror (conj (or_introl eq_refl) eq_refl)) Sg HP eq_refl eq_refl NM NHs). }
    destruct J3 as (g3 & J3). exact (FIN m3 (jsg_inv st m3 g3 P0 Pl J3) (proj1 (proj2 (proj2 J3))) (or_intror S)).
  Qed.
End COIN.
Lemma trig_open : forallb (fun x => existsb (NativeSweep.site_eqb x) TurnTab.row_sites) trig_sites = true.
Proof. vm_compute. reflexivity. Qed.
