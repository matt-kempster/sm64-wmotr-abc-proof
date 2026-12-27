(* ======================================================================= *)
(* SplashNat.v -- bhvWaterSplash's one native keeps SpawnWalk's invariant    *)
(* (and LinkWalk's relation: the running slot's parentObj stays).            *)
(*   spawn_water_droplet spawns the script its params struct names, a load   *)
(*   the table walk cannot follow; the only struct passed here is            *)
(*   sWaterSplashDropletParams (TabDef.TABS), and its word 4 is              *)
(*   &bhvWaterDroplet.                                                       *)
(*   sd_rw      the body with that word in the call's place                  *)
(*   sd_exec    a run of the real body with that struct is a run of sd_rw    *)
(*   splash_w   the native, by the walk with a row for sd_rw                 *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc SpawnNv RenderAnim Tabs.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require OtherTab.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
Module RA := RenderAnim.

Definition SWD : ident := OH._spawn_water_droplet.
Definition SDROP : ident := BO._bhv_water_splash_spawn_droplets.
Definition DPT : ident := BO._sWaterSplashDropletParams.
Definition DRO : ident := behavior_data._bhvWaterDroplet.
Notation CEH := (prog_comp_env OH.prog).
Notation CEB := (prog_comp_env BO.prog).

Definition fst_s (s : statement) : statement := match s with Ssequence a _ => a | _ => Sskip end.
Definition snd_s (s : statement) : statement := match s with Ssequence _ b => b | _ => Sskip end.

(* ---- 1. the body with the script in the call ---- *)
Definition rw_call (s : statement) : statement := match s with
  | Scall o f [a; b; _] => Scall o f [a; b; Evar DRO (Tarray tuint 0 noattr)] | _ => s end.
Definition rw_body (s : statement) : statement := match s with
  | Ssequence (Ssequence (Ssequence a (Ssequence b c)) d) r => Ssequence (Ssequence (Ssequence a (Ssequence b (rw_call c))) d) r | _ => s end.
Definition sd_rw : function := let f := OH.f_spawn_water_droplet in
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f) (fn_temps f) (rw_body (fn_body f)).
Notation OT := (tof OtherTab.otab).
Lemma sd_chk : w_fun [] bset CEH OT lrft false [any; any] sd_rw = true /\ l_fun bset CEH OT lrft false [any; any] sd_rw = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition ptab : atab := (SWD, [any; AG DPT]) :: OT.
Lemma sp_chk : w_fun [] bset CEB ptab lrft false [] BO.f_bhv_water_splash_spawn_droplets = true
  /\ l_fun bset CEB ptab lrft false [] BO.f_bhv_water_splash_spawn_droplets = true.
Proof. vm_compute. split; reflexivity. Qed.
Lemma swd_nr : mem_i SWD lrft = false. Proof. vm_compute. reflexivity. Qed.

(* ---- 2. the runs ---- *)
Section SPL.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Lemma ceh_ext : cext G CEH.
  Proof. intros id co Hco. exact (linkorder_comp_env_extends lp _ id co (oLO lp H12 21 OH.prog eq_refl) Hco). Qed.
  Lemma ceb_ext : cext G CEB.
  Proof. intros id co Hco. exact (linkorder_comp_env_extends lp _ id co (oLO lp H12 9 BO.prog eq_refl) Hco). Qed.
  Lemma fo_beh : forall co, (genv_cenv G) ! OH._WaterDropletParams = Some co -> field_offset G OH._behavior (co_members co) = Errors.OK (4, Full).
  Proof. apply (RA.fo_ok_lift CEH); [ vm_compute; reflexivity | exact ceh_ext ]. Qed.
  (* the struct's word 4 *)
  Lemma dpt_beh : forall m bt, TABS G m -> Genv.find_symbol G DPT = Some bt -> exists bd, Genv.find_symbol G DRO = Some bd /\ Mem.load Mint32 m bt 4 = Some (Vptr bd Ptrofs.zero).
  Proof.
    intros m bt T Sb.
    assert (It : In (DPT, gvar_init BO.v_sWaterSplashDropletParams) tini_tab) by (unfold tini_tab; cbn [In]; repeat (first [ left; reflexivity | right ])).
    destruct (Tabs.tini_in _ _ It) as (Ht & Et).
    pose proof (Tabs.tabs_cell G m DPT bt 4 (Init_addrof DRO (Ptrofs.repr 0)) T Ht Sb ltac:(rewrite Et; vm_compute; right; right; left; reflexivity)) as C.
    destruct C as (v & L & (b & Sd & ->)). exists b. exact (conj Sd L).
  Qed.
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Lemma call_exec : forall m le t le' m' out bd c o f a b w tyr cc, c = Scall o (Evar f (Tfunction [tptr (Tstruct OH._Object noattr); tint; tptr tuint] tyr cc)) [a; b; Etempvar w (tptr tuint)] ->
    Genv.find_symbol G DRO = Some bd -> le ! w = Some (Vptr bd Ptrofs.zero) -> xs le m c t le' m' out -> xs le m (rw_call c) t le' m' out.
  Proof.
    intros m le t le' m' out bd c o f a b w tyr cc -> Sd Lw X. cbn [rw_call]. inv X.
    match goal with H : classify_fun _ = _ |- _ => cbn in H; injection H as <- <- <- end.
    match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ [_; _] _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar w _) _ |- _ => apply RA.ev_temp in H; rewrite Lw in H; injection H as <- end.
    econstructor; [ reflexivity | eassumption | | eassumption | eassumption | eassumption ].
    econstructor; [ eassumption | eassumption | ]. econstructor; [ eassumption | eassumption | ].
    econstructor; [ | | constructor ].
    - eapply eval_Elvalue; [ apply eval_Evar_global; [ apply PTree.gempty | exact Sd ] | apply deref_loc_reference; reflexivity ].
    - match goal with H : sem_cast (Vptr bd _) _ _ _ = Some _ |- _ => exact H end.
  Qed.
  (* RenderAnim.seq_inv with the trace *)
  Lemma seq_inv2 : forall le m s1 s2 t le' m' out, xs le m (Ssequence s1 s2) t le' m' out ->
    (exists t1 le1 m1 t2, t = t1 ** t2 /\ xs le m s1 t1 le1 m1 Out_normal /\ xs le1 m1 s2 t2 le' m' out) \/ (xs le m s1 t le' m' out /\ out <> Out_normal).
  Proof.
    intros le m s1 s2 t le' m' out H. inversion H; subst; [ left | right; split; assumption ].
    do 4 eexists. split; [ reflexivity | split; eassumption ].
  Qed.
  Lemma sd_exec : forall m bt le t le' m' out, TABS G m -> Genv.find_symbol G DPT = Some bt -> le ! OH._params = Some (Vptr bt Ptrofs.zero) ->
    xs le m (fn_body OH.f_spawn_water_droplet) t le' m' out -> xs le m (fn_body sd_rw) t le' m' out.
  Proof.
    intros m bt le t le' m' out T Sb Lp X. destruct (dpt_beh m bt T Sb) as (bd & Sd & L).
    assert (K : forall t le' m' out, xs le m (fst_s (fst_s (fn_body OH.f_spawn_water_droplet))) t le' m' out -> xs le m (fst_s (fst_s (fn_body sd_rw))) t le' m' out).
    { clear t le' m' out X. intros t le' m' out X. cbn [fst_s fn_body OH.f_spawn_water_droplet] in X. cbv beta iota zeta delta [sd_rw fst_s fn_body rw_body OH.f_spawn_water_droplet].
      apply seq_inv2 in X as [(t1 & le1 & m1 & t2 & -> & X1 & X2) | (X1 & Hne)]; [ | eapply exec_Sseq_2; [ exact X1 | exact Hne ] ].
      eapply exec_Sseq_1; [ exact X1 | ]. apply RA.set_inv in X1 as (v1 & _ & -> & -> & _).
      apply seq_inv2 in X2 as [(t3 & le3 & m3 & t4 & -> & X3 & X4) | (X3 & Hne)]; [ | eapply exec_Sseq_2; [ exact X3 | exact Hne ] ].
      eapply exec_Sseq_1; [ exact X3 | ]. apply RA.set_inv in X3 as (v3 & E3 & -> & -> & _).
      pose proof (RA.ev_fld G empty_env m _ OH._params OH._WaterDropletParams OH._behavior (tptr tuint) v3 Mint32 4 fo_beh eq_refl E3) as (b0 & o0 & L0 & E5). clear E3. rename E5 into E3.
      rewrite PTree.gso in L0 by (vm_compute; discriminate). rewrite Lp in L0. injection L0 as <- <-.
      assert (E4 : v3 = Vptr bd Ptrofs.zero).
      { cbn [Mem.loadv] in E3. rewrite Ptrofs.add_zero_l in E3. change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4 in E3. rewrite L in E3. injection E3 as <-. reflexivity. }
      subst v3. refine (call_exec _ _ _ _ _ _ bd _ _ _ _ _ _ _ _ eq_refl Sd _ X4). apply PTree.gss. }
    change (xs le m (Ssequence (Ssequence (fst_s (fst_s (fn_body OH.f_spawn_water_droplet))) (snd_s (fst_s (fn_body OH.f_spawn_water_droplet)))) (snd_s (fn_body OH.f_spawn_water_droplet))) t le' m' out) in X.
    change (xs le m (Ssequence (Ssequence (fst_s (fst_s (fn_body sd_rw))) (snd_s (fst_s (fn_body OH.f_spawn_water_droplet)))) (snd_s (fn_body OH.f_spawn_water_droplet))) t le' m' out).
    assert (K2 : forall t le' m' out, xs le m (Ssequence (fst_s (fst_s (fn_body OH.f_spawn_water_droplet))) (snd_s (fst_s (fn_body OH.f_spawn_water_droplet)))) t le' m' out ->
      xs le m (Ssequence (fst_s (fst_s (fn_body sd_rw))) (snd_s (fst_s (fn_body OH.f_spawn_water_droplet)))) t le' m' out).
    { intros u le2 m2 o2 Y. apply seq_inv2 in Y as [(t1 & le1 & m1 & t2 & -> & X1 & X2) | (X1 & Hne)];
        [ eapply exec_Sseq_1; [ exact (K _ _ _ _ X1) | exact X2 ] | eapply exec_Sseq_2; [ exact (K _ _ _ _ X1) | exact Hne ] ]. }
    apply seq_inv2 in X as [(t1 & le1 & m1 & t2 & -> & X1 & X2) | (X1 & Hne)];
      [ eapply exec_Sseq_1; [ exact (K2 _ _ _ _ X1) | exact X2 ] | eapply exec_Sseq_2; [ exact (K2 _ _ _ _ X1) | exact Hne ] ].
  Qed.
  Lemma sd_run : forall m bt a t m' vr, TABS G m -> Genv.find_symbol G DPT = Some bt ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_water_droplet) [a; Vptr bt Ptrofs.zero] t m' vr -> eval_funcall function_entry2 G m (Internal sd_rw) [a; Vptr bt Ptrofs.zero] t m' vr.
  Proof.
    intros m bt a t m' vr T Sb Ev. inv Ev.
    match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inversion H as [Hnv Hnp Hd Ha Hb]; subst end.
    pose proof Ha as Ha'. cbn [fn_vars OH.f_spawn_water_droplet] in Ha'. inversion Ha'; subst.
    pose proof Hb as Hb'. cbn [fn_params OH.f_spawn_water_droplet bind_parameter_temps] in Hb'. injection Hb' as Hle.
    eapply eval_funcall_internal; [ constructor; eassumption | | eassumption | eassumption ].
    eapply sd_exec; [ exact T | exact Sb | rewrite <- Hle; apply PTree.gss | eassumption ].
  Qed.

  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Lemma swd_fn : forall b fd, Genv.find_symbol G SWD = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> fd = Internal OH.f_spawn_water_droplet.
  Proof. intros b fd S F. refine (is_fn lp H12 21 _ _ _ _ _ S F). vm_compute. reflexivity. Qed.

  Section W.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WI := (WInv lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation WR := (WRel lp pool k0 nb0 Q []).
  Lemma swd_w : forall b fd, Genv.find_symbol G SWD = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem lp pool gB la fl gol k0 nb0 Q [] L9 L4 fd [any; AG DPT] false.
  Proof.
    intros b fd S F m va t m' vr Ev Va I. rewrite (swd_fn b fd S F) in Ev.
    inversion Va as [| k1 a ks1 va1 Ha V1]; subst. inversion V1 as [| k2 p ks2 va2 Hq V2]; subst. inversion V2; subst. destruct Hq as (bt & Sb & ->).
    apply (sd_run m bt a t m' vr (i_tb' lp pool gB la fl gol k0 nb0 Q L9 L4 m I) Sb) in Ev.
    refine (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl OT lrft
      (tof_good lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 [] eq_refl OtherTab.otab OtherTab.otab_ok) _ [any; any] false _ m _ t m' vr Ev _ I).
    - left. exists sd_rw, CEH. split; [ reflexivity | split; [ exact ceh_ext | exact (proj1 sd_chk) ] ].
    - constructor; [ exact Logic.I | constructor; [ exact Logic.I | constructor ] ].
  Qed.
  Theorem splash_w : forall m t m' vr, eval_funcall function_entry2 G m (Internal BO.f_bhv_water_splash_spawn_droplets) [] t m' vr -> WI m -> WI m' /\ WR m m'.
  Proof.
    intros m t m' vr Ev I.
    destruct (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl ptab lrft) with (fd := Internal BO.f_bhv_water_splash_spawn_droplets) (ks := @nil ak) (rf := false) (m := m) (vargs := @nil val) (t := t) (m' := m') (vres := vr)
      as (A & B & _); [ | | exact Ev | constructor | exact I | exact (conj A B) ].
    - intros f ks H b fd S F. unfold ptab, a_find in H. cbn [find fst] in H. destruct (Pos.eqb SWD f) eqn:E.
      + apply Pos.eqb_eq in E. subst f. cbn [option_map snd] in H. injection H as <-. right. rewrite swd_nr. exact (swd_w b fd S F).
      + right. exact (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ [] eq_refl OtherTab.otab OtherTab.otab_ok f ks H b fd S F).
    - left. exists BO.f_bhv_water_splash_spawn_droplets, CEB. split; [ reflexivity | split; [ exact ceb_ext | exact (proj1 sp_chk) ] ].
  Qed.
  End W.

  (* the same by LinkWalk's walk: its relation keeps the running slot's parentObj *)
  Notation LI := (LInv lp pool gB la fl gol k0 nb0).
  Notation LR := (LRel lp pool k0 nb0).
  Lemma swd_l : forall b fd, Genv.find_symbol G SWD = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    l_sem lp pool gB la fl gol k0 nb0 fd [any; AG DPT] false.
  Proof.
    intros b fd S F m va t m' vr Ev Va I. rewrite (swd_fn b fd S F) in Ev.
    inversion Va as [| k1 a ks1 va1 Ha V1]; subst. inversion V1 as [| k2 p ks2 va2 Hq V2]; subst. inversion V2; subst. destruct Hq as (bt & Sb & ->).
    apply (sd_run m bt a t m' vr (i_tb _ _ _ _ _ _ _ _ _ I) Sb) in Ev.
    refine (l_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 OT lrft
      (lof_good lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 OtherTab.otab OtherTab.otab_lok) _ [any; any] false _ m _ t m' vr Ev _ I).
    - left. exists sd_rw, CEH. split; [ reflexivity | split; [ exact ceh_ext | exact (proj2 sd_chk) ] ].
    - constructor; [ exact Logic.I | constructor; [ exact Logic.I | constructor ] ].
  Qed.
  Theorem splash_l : forall m t m' vr, eval_funcall function_entry2 G m (Internal BO.f_bhv_water_splash_spawn_droplets) [] t m' vr -> LI m -> LR m m'.
  Proof.
    intros m t m' vr Ev I.
    destruct (l_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 ptab lrft) with (fd := Internal BO.f_bhv_water_splash_spawn_droplets) (ks := @nil ak) (rf := false) (m := m) (vargs := @nil val) (t := t) (m' := m') (vres := vr)
      as (A & B & _); [ | | exact Ev | constructor | exact I | exact B ].
    - intros f ks H b fd S F. unfold ptab, a_find in H. cbn [find fst] in H. destruct (Pos.eqb SWD f) eqn:E.
      + apply Pos.eqb_eq in E. subst f. cbn [option_map snd] in H. injection H as <-. right. rewrite swd_nr. exact (swd_l b fd S F).
      + right. exact (lof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 OtherTab.otab OtherTab.otab_lok f ks H b fd S F).
    - left. exists BO.f_bhv_water_splash_spawn_droplets, CEB. split; [ reflexivity | split; [ exact ceb_ext | exact (proj2 sp_chk) ] ].
  Qed.
End SPL.
Lemma splash_fn : forall lp, linked12 lp -> forall b fd, Genv.find_symbol (lp_ge lp) SDROP = Some b -> Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal BO.f_bhv_water_splash_spawn_droplets.
Proof. intros lp H12 b fd S F. refine (is_fn lp H12 9 _ _ _ _ _ S F). vm_compute. reflexivity. Qed.
Lemma splash_nst : OtherTab.nst_in SDROP = false.
Proof. vm_compute. reflexivity. Qed.
