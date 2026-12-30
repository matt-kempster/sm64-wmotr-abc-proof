(* UpNat.v -- bhv1Up@11 (bhv_1up_loop): native_res_on.  The run keeps "JSg for some ghost": play_sound's stores, Mario's life
   counter (LivesKeep), the slot's activeFlags and graph node flags *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor level_update mario behavior_script object_helpers behavior_data obj_behaviors audio_external surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require SpawnInit SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfVerts SurfRead LidReal.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjFrame NvTab NativeBulk NativeSpawn NativeRun ObjAlloc
  ObjInv ObjCensus SpawnRow StepFree NativeSweep SndXc LivesKeep.
From SM64.Proofs.WMotRRequiresA Require BuddyCalls StarKeep FreeHole CoinMid CoinStep CoinRun CoinKeep TrigNat FormNat.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module OB := SM64.Generated.obj_behaviors.
Module AX := SM64.Generated.audio_external.
Module SK := StarKeep.
Module FR := FreeHole.
Module CS := CoinStep.
Definition UPS : ident := behavior_data._bhv1Up.
Lemma dm_upl : (prog_defmap OB.prog) ! OB._bhv_1up_loop = Some (Gfun (Internal OB.f_bhv_1up_loop)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_upi : (prog_defmap OB.prog) ! OB._bhv_1up_interact = Some (Gfun (Internal OB.f_bhv_1up_interact)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_vis : (prog_defmap OB.prog) ! OB._set_object_visibility = Some (Gfun (Internal OB.f_set_object_visibility)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_rad : (prog_defmap OB.prog) ! OB._is_point_within_radius_of_mario = Some (Gfun (Internal OB.f_is_point_within_radius_of_mario)). Proof. vm_compute. reflexivity. Qed.
Lemma up_free : FR.free_s UPS = true. Proof. vm_compute. reflexivity. Qed.
Lemma up_plain : SK.plain UPS = true. Proof. vm_compute. reflexivity. Qed.
Lemma rad_same : forall lp, linked12 lp -> forall va m v m', calls (lp_ge lp) OB._is_point_within_radius_of_mario va m v m' -> m' = m.
Proof.
  intros lp H12 va m v m' (b & fd & t & S & F & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_rad _ _ S F) in H.
  apply ObjAlloc.fcall_inv0 in H as (le & le' & out & _ & Hx & _); [ exact (TrigNat.quiet_ok _ _ _ _ _ _ _ _ _ Hx eq_refl) | reflexivity ].
Qed.
Lemma bop_or_i : forall ge m v w (K : val -> Prop), (forall i, K (Vint i)) -> bop ge m Oor tuint tint v w K.
Proof.
  intros ge m v w K H. destruct v, w; intros x E; cbn in E; try discriminate E; injection E as <-; exact (H _).
Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (go pool bm : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Variables (J : mem -> Prop) (NEW : block -> Prop).
  Hypothesis Jcu : forall m, J m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Hypothesis Jms : forall m gb b o, J m -> Genv.find_symbol G mario._gMarioState = Some gb -> Mem.load Mint32 m gb 0 = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero.
  Hypothesis Jsn : forall m ch b z v m1, J m -> CoinMid.snd_ok lp SndXc.ps_globals AX._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> J m1.
  Hypothesis Jow : forall m d v m1, J m -> d = 2 \/ d = 116 -> Mem.store Mint16signed m pool (oc + d) v = Some m1 -> J m1.
  Hypothesis Jlv : forall m i m1, J m -> Mem.store Mint8signed m bm 173 (Vint i) = Some m1 -> J m1.
  Hypothesis Jal : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ NEW b.
  Hypothesis Jfr : forall m b lo hi m1, J m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1.

  Let Fps : is_fn G OB._play_sound AX.f_play_sound := LidReal.is_fn_of lp _ _ _ (linked12_LO_audio_external lp H12) CoinRun.dm_ps.
  Let Fint : is_fn G OB._bhv_1up_interact OB.f_bhv_1up_interact := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_upi.
  Let Fvis : is_fn G OB._set_object_visibility OB.f_set_object_visibility := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_vis.
  Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
    let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hgo) as Q; injection Q as ->; clear Hb;
    pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.

  Lemma wp_lives : forall e x rhs (Q : post) L m, typeof rhs = tint -> fnd L x = Some (Vptr bm Ptrofs.zero) ->
    (forall i m1, Mem.store Mint8signed m bm 173 (Vint i) = Some m1 -> Q Out_normal L m1) ->
    wp G e (Sassign (Efield (Ederef (Etempvar x (tptr (Tstruct OB._MarioState noattr))) (Tstruct OB._MarioState noattr)) OB._numLives tschar) rhs) Q L m.
  Proof using All.
    intros e x rhs Q L m Ty Fx HQ le t le' m' out A X. inv X. exists L. split; [ exact A | ].
    match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
      (match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end;
       match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end;
       match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end;
       match goal with K : PTree.get x _ = Some _ |- _ => rewrite (A _ _ Fx) in K; injection K as <- <- end).
    all: match goal with K : typeof (Ederef _ _) = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
    match goal with K : _ ! OB._MarioState = Some _, F : field_offset _ _ _ = _ |- _ =>
      pose proof (eq_trans (eq_sym F) (LevelWalk.fo_lives lp H12 _ K)) as E; injection E as -> -> end.
    match goal with K : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in K; inv K; try match goal with B : access_mode _ = _ |- _ => discriminate B end end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => rewrite Ty in C; cbn [typeof] in C; destruct v2; cbn in C; try discriminate C; injection C as <- end.
    match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in K; inv K; try match goal with B : access_mode _ = _ |- _ => discriminate B end end.
    match goal with B : access_mode _ = By_value _ |- _ => injection B as <- end.
    match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact (HQ _ _ S) end.
  Qed.
  Lemma vis_run : forall m d t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_set_object_visibility) [Vptr pool (Ptrofs.repr oc); d] t m' vr -> J m'.
  Proof using All.
    intros m d t m' vr HJ H. fstart OB.f_set_object_visibility.
    Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end | stp | progress anyv | (split; [ reflexivity | ]) ]; evs.
    ua. intros vr0 m1 C. apply (rad_same lp H12) in C. subst m1. ua.
    all: intros m1 S; ofs S; unfold Post; evs; refine (Jow _ 2 _ _ HJ (or_introl eq_refl) _); rewrite <- S; f_equal; lia.
  Qed.
  Lemma int_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_interact) [] t m' vr -> J m'.
  Proof using All.
    intros m t m' vr HJ H.
    refine (fn_wpv G OB.f_bhv_1up_interact [] m t m' vr (fun _ m2 => J m2) H _). clear H.
    intros e m1 AL. cbn [fn_vars OB.f_bhv_1up_interact] in AL. inv AL.
    match goal with A : Mem.alloc _ _ _ = (?m2, ?b), AL : alloc_variables _ _ _ _ _ _ |- _ => inv AL; destruct (Jal _ _ _ _ _ HJ A) as (J1 & N1); clear A HJ;
      rename b into bp end.
    set (Post := retQ _ _).
    assert (PJ : forall o L m2, J m2 -> Post o L m2).
    { intros o L m2 J2. unfold Post, retQ. cbn [fn_return OB.f_bhv_1up_interact].
      destruct o as [ | | | [ [ro rt] | ] ]; try exact I; [ | apply cst_any; intros _ | ]; intros mf F; change (blocks_of_env G (PTree.set OB._filler (bp, tarray tuchar 4) empty_env)) with [(bp, 0, 4)] in F; cbn [Mem.free_list] in F;
        (destruct (Mem.free m2 bp 0 4) as [m3 |] eqn:Fr; [ injection F as <-; exact (Jfr _ _ _ _ _ J2 N1 Fr) | discriminate F ]). }
    clearbody Post. unfold OB.f_bhv_1up_interact. cbn [fn_body fn_params].
    evs. repeat stp. cur (Jcu _ J1). stp. stp. intros ? _ vo _. evs. stp. apply cst_any. intros vo1. evs. intros vr1 m2 C. apply (TrigNat.col_same lp H12) in C. subst m2. evs.
    apply BuddyCalls.wp_if_any; evs; [ | stp; exact (PJ _ _ _ J1) ].
    stp. stp. do 2 (intros ? _). apply bop_any; intros ?. intros ? _. do 2 (apply bop_any; intros ?). apply bop_or_i. intros cb. evs.
    intros v' Ec. assert (v' = Vint cb) as -> by (cbn in Ec; injection Ec as <-; reflexivity). clear Ec. evs. intros bg Sg. evs.
    intros vg Eg. assert (exists og, vg = Vptr bg og) as (og & ->) by (cbn in Eg; injection Eg as <-; eexists; reflexivity).
    callee Fps m2 EV.
    pose proof (CoinRun.snd_run lp H12 J Jsn _ (Vint cb) _ _ _ _ _ J1 (fun P => Logic.I) (ex_intro _ _ Sg) EV) as J2. clear EV.
    evs. repeat stp. intros gb Hs w3 L3. evs. stp. stp. intros gb' Hs' w4 L4.
    pose proof (eq_trans (eq_sym Hs) Hs') as Q0. injection Q0 as <-. evs.
    pose proof (eq_trans (eq_sym L3) L4) as Q0. injection Q0 as <-. evs.
    destruct w3 as [ | i3 | | | | b3 o3 ]; try (stp; stp; exact Logic.I).
    destruct (Jms _ _ _ _ J2 Hs L3) as (-> & ->).
    stp. stp. intros o5 b5. destruct b5; cbn [drf access_mode tschar]; intros v5; [ intros _ | ]; evs;
      (eapply wp_lives; [ reflexivity | reflexivity | ]; intros i5 m3 S3; evs; pose proof (Jlv _ _ _ J2 S3) as J3;
       repeat stp; cur (Jcu _ J3); stp; split; [ reflexivity | ]; intros m4 S4; ofs S4; apply PJ;
       refine (Jow _ 116 _ _ J3 (or_intror eq_refl) _); rewrite <- S4; f_equal; lia).
  Qed.
  Theorem up_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_loop) [] t m' vr -> J m'.
  Proof using All.
    intros m t m' vr HJ H. fstart OB.f_bhv_1up_loop.
    stp. stp. callee Fint m1 EV. pose proof (int_run _ _ _ _ HJ EV) as J1. clear EV.
    stp. stp. cur (Jcu _ J1). stp. callee Fvis m2 EV. unfold Post. evs. exact (vis_run _ _ _ _ _ J1 EV).
  Qed.
End RUN.

Section UP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_syms : SpawnInit.SafeB_syms_ok lp SafeB.
  Hypothesis HSafeB_snd : forall b, Genv.find_symbol G AX._sSoundRequests = Some b -> ~ SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXs : SpawnRow.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).

  Section CORE.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis Fs : FR.free_s (v_s st0) = true.
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation J := (fun m => exists g, JSg g m).
  Lemma mpc0 : existsb (Pos.eqb (v_s st0)) SK.mpc = false.
  Proof using Fs.
    destruct (existsb (Pos.eqb (v_s st0)) SK.mpc) eqn:E; [ exfalso | reflexivity ]. apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    pose proof (FR.mpc_bad _ Hx) as I. unfold FR.free_s in Fs. apply andb_prop in Fs as [F _]. apply andb_prop in F as [_ F]. apply negb_true_iff in F.
    assert (T : existsb (Pos.eqb (v_s st0)) OW.sp_scripts = true) by (apply existsb_exists; exists (v_s st0); exact (conj I (Pos.eqb_refl _))). congruence.
  Qed.
  Lemma u_snd : forall m ch b z v m1, J m -> CoinMid.snd_ok lp SndXc.ps_globals AX._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> J m1.
  Proof using All.
    intros m ch b z v m1 (g & HJ) Ok S. pose proof HJ as (_ & _ & _ & (HP & HV & HX) & _).
    assert (Hs : exists id, In id (AX._sSoundRequests :: SndXc.ps_globals) /\ Genv.find_symbol G id = Some b).
    { destruct Ok as [((id & I & Hs) & _) | (Hs & _)]; [ exists id; exact (conj (or_intror I) Hs) | exists AX._sSoundRequests; exact (conj (or_introl eq_refl) Hs) ]. }
    destruct Hs as (id & I & Hs). pose proof (proj1 (forallb_forall _ _) CoinKeep.sg_ne id I) as N. cbv beta in N.
    apply andb_prop in N as (N & N3). apply andb_prop in N as (N1 & N2). apply negb_true_iff in N1, N2, N3.
    pose proof (CS.sneq lp _ _ _ _ Hs Hp N1) as M1. pose proof (CS.sneq lp _ _ _ _ Hs Hgo N2) as M2. pose proof (CS.sneq lp _ _ _ _ Hs Hbcc N3) as M3.
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m ch b z v m1 HJ) as (g1 & _ & J1 & _); [ | | exact S | exists g1; exact J1 ].
    - right. exact (conj M1 (conj M2 (conj M3 (ex_intro _ id Hs)))).
    - intros g1 Sg. exact (CoinMid.snd_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp SndXc.ps_globals AX._sSoundRequests CoinMid.ps_good CoinKeep.rq_in HSafeB_snd k Hk
             g g1 ch b z v HP (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) (SK.rx_S lp pool k st0 (v_s st0) eq_refl mpc0 g HV) Ok Sg).
  Qed.
  Lemma u_own : forall m d v m1, J m -> d = 2 \/ d = 116 -> Mem.store Mint16signed m pool (oc + d) v = Some m1 -> J m1.
  Proof using All.
    intros m d v m1 (g & HJ) Hd S. pose proof HJ as (_ & _ & _ & (HP & ((b0 & Hb & L) & _) & HX) & _).
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m Mint16signed pool (oc + d) v m1 HJ) as (g1 & _ & J1 & _); [ | | exact S | exists g1; exact J1 ].
    - left. split; [ reflexivity | exists k, d ]. cbn [size_chunk]. repeat split; lia.
    - intros g1 Sg. refine (FormNat.slot_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gsv HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXs HXr HXt HXn
        g g1 k d Mint16signed v (v_s st0) b0 _ Hk Fs Hb L (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) _ (fun P => Logic.I) Sg HP).
      destruct Hd as [-> | ->]; reflexivity.
  Qed.
  Lemma u_lives : forall m i m1, J m -> Mem.store Mint8signed m bm 173 (Vint i) = Some m1 -> J m1.
  Proof using All.
    intros m i m1 (g & HJ) S. pose proof HJ as (_ & _ & _ & (HP & _) & _).
    assert (N : forall id x, Genv.find_symbol G id = Some x -> Pos.eqb level_update._gMarioStates id = false -> x <> bm)
      by (intros id x Hx E; exact (not_eq_sym (CS.sneq lp _ _ _ _ Hbm_sym Hx E))).
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m Mint8signed bm 173 (Vint i) m1 HJ) as (g1 & _ & J1 & _); [ | | exact S | exists g1; exact J1 ].
    - right. exact (conj (not_eq_sym (N _ _ Hp eq_refl)) (conj (not_eq_sym (N _ _ Hgo eq_refl)) (conj (not_eq_sym (N _ _ Hbcc eq_refl)) (ex_intro _ _ Hbm_sym)))).
    - intros g1 Sg. destruct (LivesKeep.lives_keep lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 HSafeB_syms g g1 i HP Sg) as (P1 & Sf).
      refine (FormNat.off_mid lp bm bc0 oc0 SafeB pool Hp g g1 bm _ P1 Sf _).
      + intros ch' b' z' Nb. apply (Mem.load_store_other _ _ _ _ _ _ Sg). left. exact Nb.
      + intros id x Hx Hi. apply (N id x Hx). cbn [In] in Hi. destruct Hi as [<- | [<- | [<- | []]]]; reflexivity.
  Qed.
  Lemma u_ms : forall m gb b o, J m -> Genv.find_symbol G mario._gMarioState = Some gb -> Mem.load Mint32 m gb 0 = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero.
  Proof using All.
    intros m gb b o (g & HJ) Hs L. pose proof HJ as (_ & _ & _ & (HP & _) & _ & U & _). pose proof HP as ((_ & _ & HM) & _).
    apply (mwf_real_pgms lp bm bc0 oc0 SafeB g gb b o HM Hs). cbn [Mem.loadv]. change (Ptrofs.unsigned Ptrofs.zero) with 0. rewrite <- L. symmetry.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (CS.vsg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st g m _ _ HJ Hs)).
    intros i _. split; [ exact (CS.sneq lp _ _ _ _ Hs Hbcc eq_refl) | intros (E & _); exact (CS.sneq lp _ _ _ _ Hs Hp eq_refl E) ].
  Qed.
  Lemma u_low : forall m m1, J m -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1 -> J m1.
  Proof using All. intros m m1 (g & HJ) U. exists g. exact (proj1 (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g m m1 HJ U)). Qed.
  Lemma u_run : forall m t m1 vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_1up_loop) [] t m1 vr -> J m1.
  Proof using All.
    refine (up_run lp H12 go pool bm oc Hgo (FormNat.rng k Hk) J (fun b => Ple nb0 b) _ u_ms u_snd u_own u_lives _ _).
    - intros m (g & _ & Hc & _). exact Hc.
    - intros m lo hi m1 b HJ A. split; [ exact (u_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A)) | ].
      rewrite (Mem.alloc_result _ _ _ _ _ A). destruct HJ as (g & Hn & _). exact Hn.
    - intros m b lo hi m1 HJ Hb F. apply (u_low m m1 HJ). apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros o _ H. unfold Plt, Ple in *. lia.
  Qed.
  End CORE.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Definition up_sites : list NativeSweep.site := [(UPS, 11%nat, OB._bhv_1up_loop)].
  Theorem up_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) up_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (Fs' : FR.free_s (v_s st0) = true) by (refine (FR.free_fam (v_s st0) st HQ _); rewrite Es; exact up_free).
    pose proof (FR.s_plain (v_s st0) Fs') as P0.
    assert (Pl : SK.plain (v_s st) = true) by (rewrite Es; exact up_plain).
    pose proof (ex_intro (fun s => s = st /\ In s vm_tab) st (conj eq_refl Hst)) as Hst'.
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_upl _ _ Hs Hff) in Hev.
    destruct (u_run st Hst' Fs' m t m1 vres (TrigNat.inv_jsg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m Pl HI HV) Hev) as (g1 & J1).
    refine (FR.free_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv ObjFrame.allow_n FR.aw_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt
              (v_s st0) eq_refl Fs' st m1 m1 Pl Hst (TrigNat.jsg_inv lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m1 g1 P0 Pl J1) (proj1 (proj2 (proj2 J1))) _ _ (or_introl eq_refl) (or_introl eq_refl)).
    - apply Mem.unchanged_on_refl.
    - apply BhvStep.nvB_refl.
  Qed.
End UP.
