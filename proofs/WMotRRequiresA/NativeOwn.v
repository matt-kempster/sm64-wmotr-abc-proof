(* ======================================================================= *)
(* NativeOwn.v -- natives NativeRun's checker does not take as they stand   *)
(* (GOAL 2 objects): each body is checked but for a few statements, which   *)
(* are proved here (NativeRun.SOK / fun_ok_b).                              *)
(*   prev_put   gMarioObject->prevObj = o / NULL (the flame): bytes 108..112*)
(*              of Mario's slot, which no clause reads (PreKeep.hole_pc)    *)
(*   tts_ok     try_to_spawn_object: it spawns only when a slot is free, so *)
(*              it may run in a ring 12 script (NativeSpawn.noev)           *)
(*   own_keep   native_res_on at NativeSweep.own_sites                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet PollKeep ClearKeep BhvStep ObjFamily ObjSelf NvTab
  ObjInv ObjCensus SpawnRow StepFree PreKeep SlotHole PostKeep NativeSweep NativeSpawn NativeBulk NativeRun.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Import NativeRun.
Module PR := PreKeep.

(* ---- the bodies called, none of which spawns ---- *)
Definition ENTS : list ENT :=
  [ (BS._random_u16, BS.f_random_u16, ([], KI));
    (BS._random_float, BS.f_random_float, ([], KI));
    (OH._obj_mark_for_deletion, OH.f_obj_mark_for_deletion, ([KO], KA));
    (OH._obj_scale_xyz, OH.f_obj_scale_xyz, ([KO; KA; KA; KA], KA));
    (OH._obj_scale, OH.f_obj_scale, ([KO; KA], KA));
    (OH._cur_obj_scale, OH.f_cur_obj_scale, ([KA], KA));
    (OH._obj_set_parent_relative_pos, OH.f_obj_set_parent_relative_pos, ([KO; KA; KA; KA], KA));
    (OH._obj_translate_xyz_random, OH.f_obj_translate_xyz_random, ([KO; KA], KA));
    (OH._obj_scale_random, OH.f_obj_scale_random, ([KO; KA; KA], KA)) ].
Definition CE := prog_comp_env BA.prog.
Definition TE : ctab := Eval vm_compute in snd (tab_runc CE [] ENTS).
Lemma te_ok : tab_runc CE [] ENTS = (map (fun _ => true) ENTS, TE).
Proof. vm_compute. reflexivity. Qed.
Definition SOe : ident * (list kd * kd) := (OH._spawn_object, ([KO; KM; KS], KO)).
Definition TSe : ident * (list kd * kd) := (OH._try_to_spawn_object, ([KA; KA; KO; KM; KS], KO)).

(* the sorts of a body's temps, against a table *)
Definition srt (T : ctab) (f : function) (ks : list kd) : (list ident * list ident) * list ident :=
  let '(so, si) := all_sorts T f ks in (so, si, par_sort CE T f so).
Definition tts_s := Eval vm_compute in srt (SOe :: TE) OH.f_try_to_spawn_object (fst (snd TSe)).
Definition fla_s := Eval vm_compute in srt (SOe :: TE) BA.f_bhv_flame_mario_loop [].

Definition PrevR (i : Z) : Prop := 108 <= i < 112.

Section KEEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hce : forall id co, CE ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12).

  Lemma ents_fn : Forall (fun e => is_fn G (fst (fst e)) (snd (fst e))) ENTS.
  Proof.
    unfold ENTS. repeat (constructor; [ cbn [fst snd];
      first [ apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity
            | apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12)); vm_compute; reflexivity ] | ]). constructor.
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

  (* NativeRun's soundness, at J *)
  Lemma ops : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> OBJ lp pool k m j -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof.
    split; [ intros m (_ & C & _); exact C | split; [ | split; [ | split; [ | split ] ] ] ].
    - exact (put lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym Hoc0 HSafeB_scr HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st
                  Hst0 Hst HQ F1 Hncf HXr HXt Hnt).
    - exact (par_val lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st HXr).
    - exact (mar_val lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st).
    - exact (js_alloc lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st).
    - exact (js_free lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st).
  Qed.

  Lemma so_run : forall m args t m' vr, NS.noev lp pool st0 m -> J m -> Forall2 (fun k0 v => kval lp pool k k0 m v) [KO; KM; KS] args ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) args t m' vr -> J m' /\ mono m m' /\ kval lp pool k KO m' vr.
  Proof.
    clear Hoc0. intros m args t m' vr Ne HJ Fa E0.
    inversion Fa as [ | k1 vp ks1 r1 K1 R1 ]; subst. inversion R1 as [ | k2 vm ks2 r2 K2 R2 ]; subst.
    inversion R2 as [ | k3 vs ks3 r3 K3 R3 ]; subst. inversion R3; subst. clear Fa R1 R2 R3.
    destruct K2 as (mdl & ->). destruct K3 as (c & bs & Kid & Hbs & ->).
    destruct vp as [ | i0 | i0 | f0 | f0 | bp op ];
      [ exfalso; refine (so_np lp H12 _ _ _ _ _ _ _ E0 _); intros b1 o1 E1; discriminate E1 .. | ].
    destruct (K1 bp op eq_refl) as (-> & (j & Hj & ->)).
    destruct (NS.spawn_step_f lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs
                (fun g0 la rs Hx Sl R => proj1 (HXr g0 la rs Hx Sl R))
                (fun g0 g1 Ux V0 => PostKeep.vo_un lp pool (k * OW.OSZ) g0 g1 st0 (PK.vm_depth st0 Hst0_in) Ux V0) HXn
                m j mdl c bs t m' vr Ne HJ (obj_rng lp pool k Hk m j Hj) Hbs Kid E0) as (J2 & (kn & Ev & Ck' & Mo)).
    split; [ exact J2 | split; [ exact Mo | ] ]. subst vr. intros b0 o0 E1. unfold OW.slot_v in E1. injection E1 as <- <-.
    split; [ reflexivity | exists kn; split; [ right; exact Ck' | reflexivity ] ].
  Qed.

  Definition TO := Tstruct OH._Object noattr.
  Definition GMO := Evar OLP._gMarioObject (tptr TO).
  Definition PREV (a : ident) : expr := Efield (Ederef (Etempvar a (tptr TO)) TO) OH._prevObj (tptr TO).
  Lemma prev_off : fo1 CE OH._Object OH._prevObj 108 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma next_off : fo1 CE OH._ObjectNode OH._next 96 = true. Proof. vm_compute. reflexivity. Qed.

  Section TT.
  Variables (so si ss sp : list ident) (rk : kd).
  Notation TI := (TI lp pool k so si ss sp).
  Notation EE := (EE nb0).
  Notation SOK := (SOK lp pool k J nb0 so si ss sp rk).
  Notation xs := (exec_stmt function_entry2 G).

  Lemma chk_s : forall T s, TG T -> chk CE T so si ss sp rk s = true -> SOK s.
  Proof.
    destruct ops as (O1 & O2 & O3 & O4 & O5 & O6). intros T s HT C.
    exact (sok_chk lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce T so si ss sp rk s HT C).
  Qed.

  (* gMarioObject's value, read just now, names Mario's slot *)
  Lemma gmo_val : forall e le m v, EE e -> eval_expr G e le m GMO v ->
    exists gm, Genv.find_symbol G OLP._gMarioObject = Some gm /\ Mem.load Mint32 m gm 0 = Some v.
  Proof.
    clear Hoc0. intros e le m v Ee E. inv E. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
    { match goal with K : e ! _ = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K ltac:(vm_compute; reflexivity)) end. }
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => try discriminate A; injection A as <- | _ => idtac end.
    eexists. split; [ eassumption | ]. match goal with L : Mem.loadv _ _ _ = Some _ |- _ => exact L end.
  Qed.

  (* the store of a pool pointer or no pointer into Mario's prevObj *)
  Lemma prev_as : forall a r e le m t le' m' out gm v, xs e le m (Sassign (PREV a) r) t le' m' out ->
    typeof r = tptr TO \/ typeof r = tptr tvoid -> objv so si r = true ->
    EE e -> J m -> TI m le -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> le ! a = Some v ->
    J m' /\ mono m m' /\ TI m' le' /\ out = Out_normal.
  Proof.
    destruct ops as (O1 & O2 & O3 & O4 & O5 & O6). clear Hoc0.
    intros a r e le m t le' m' out gm v Ex Hty Ho Ee HJ HTI Sm Lm La. inv Ex.
    match goal with E : eval_expr _ _ _ _ r ?w |- _ =>
      pose proof (objv_ok lp go pool k Hgo Hk J O1 nb0 so si ss sp _ Ee _ _ HJ HTI _ _ E Ho) as Kv end.
    match goal with C : sem_cast ?w _ _ _ = Some ?z |- _ =>
      assert (Kz : forall b o, z = Vptr b o -> b = pool)
        by (intros b o ->; exact (proj1 (Kv b o (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ C)))) end.
    match goal with L : eval_lvalue _ _ _ _ (PREV a) _ _ _ |- _ => unfold PREV in L; inv L end;
      match goal with T : typeof _ = Tunion _ _ |- _ => discriminate T | _ => idtac end.
    match goal with T : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in T; injection T as <- <- end.
    match goal with E : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv L end.
    match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
    match goal with K : _ ! a = Some (Vptr _ _) |- _ => rewrite La in K; injection K as -> end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode TO = _ |- _ => try discriminate A end.
    match goal with C : (genv_cenv G) ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ =>
      pose proof (fo1_lift CE (genv_cenv G) _ _ _ co prev_off Hce C) as F'; rewrite F' in F; injection F as <- <- end.
    destruct (O4 m gm _ HJ Sm Lm _ _ eq_refl) as (-> & (km & Rkm & ->)).
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A end;
      match goal with A : access_mode _ = _ |- _ => cbn [typeof PREV] in A; try discriminate A; injection A as <- end.
    match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; rewrite (off_u km 108 Rkm ltac:(lia)) in S; rename S into St end.
    change Mptr with Mint32 in St.
    match type of St with Mem.store Mint32 m pool _ ?z0 = Some ?m0 => rename z0 into z; rename m0 into m2 end.
    destruct (put_core lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HQ F1 Hncf HXr HXt Hnt
                m Mint32 pool (km * OW.OSZ + 108) z m2 HJ) as (J2 & M2); [ | | exact St | ].
    { left. split; [ reflexivity | exists km, 108 ]. cbn [size_chunk]. repeat split; lia. }
    { intros g g1 HP HVg HX Pf Ug GO Sg.
      pose proof HP as (_ & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
      rewrite Hp in S1. injection S1 as <-. assert (Eg : gm = gmo) by congruence. subst gm.
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k2 & I2 & L2 & _).
      assert (NE1 : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 -> Pos.eqb id1 id2 = false -> b1 <> b2)
        by exact (NE lp).
      assert (L2m : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k2)).
      { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L2 ]. intros i _.
        split; [ exact (NE1 _ _ _ _ Sm Hbcc ltac:(vm_compute; reflexivity)) | intros (E & _); exact (NE1 _ _ _ _ Sm Hp ltac:(vm_compute; reflexivity) E) ]. }
      assert (R2 : 0 <= k2 < OW.NSLOT)
        by exact (ObjLoop.ring_k _ _ _ _ 0%nat _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) I2).
      assert (E2 : k2 = km).
      { rewrite Lm in L2m. unfold OW.slot_v in L2m. assert (E : Ptrofs.repr (km * OW.OSZ) = Ptrofs.repr (k2 * OW.OSZ)) by congruence. clear L2m. apply (f_equal Ptrofs.unsigned) in E.
        rewrite (PR.Uj km Rkm), (PR.Uj k2 R2) in E. unfold OW.OSZ in E. lia. }
      subst k2.
      assert (Hr : forall la' rs', Genv.find_symbol G OLP._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs' -> In km (concat rs')).
      { intros la' rs' Sl R. rewrite S2 in Sl. injection Sl as <-. rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as <-.
        apply in_concat. exists (nth 0%nat rs []). split; [ | exact I2 ]. destruct rs; [ destruct I2 | left; reflexivity ]. }
      set (PV := fun b : block => b = pool).
      assert (B1 : forall i, PrevR i -> 0 <= i < OW.OSZ) by (unfold PrevR, OW.OSZ; intros; lia).
      assert (B2 : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ PrevR i) by (unfold PrevR, SlotHole.RDn; intros; lia).
      assert (B3 : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ PrevR i) by (unfold PrevR, SlotHole.SPW; intros; lia).
      assert (Cv : BhvStep.cvok PV Mint32 z) by (unfold BhvStep.cvok, BhvStep.pvok, PV; destruct z; try exact I; exact (Kz _ _ eq_refl)).
      assert (CH1 : PR.CH pool km PrevR PV g g1).
      { apply (PR.ch_store pool km PrevR PV Mint32 g 108 z g1 Sg); [ unfold PrevR; cbn [size_chunk]; intros; lia | exact Cv ]. }
      pose proof (PR.h_cmd pool km PrevR _ B1 B3 g g1 CH1) as Cmd.
      pose proof (PR.h_rings lp pool km Hp PrevR _ B1 B3 g g1 CH1) as Rng.
      assert (Ld : forall ch off, off + size_chunk ch <= 108 \/ 112 <= off ->
                Mem.load ch g1 pool (km * OW.OSZ + off) = Mem.load ch g pool (km * OW.OSZ + off)).
      { intros ch off H. apply (Mem.load_store_other _ _ _ _ _ _ Sg). right. cbn [size_chunk]. lia. }
      assert (KT : OW.can_traj G pool g km -> OW.can_traj G pool g1 km).
      { apply (PR.traj_tr G pool g g1 km); [ | exact (Cmd km) | left ].
        - intros ch off Hin Hch. apply Ld. unfold O_POSX, O_POSY, O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in Hin. cbn [In] in Hin. lia.
        - intros off Hin. apply Ld. unfold OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in Hin. cbn [In] in Hin. lia. }
      assert (HF : OW.flg_at G pool g km -> OW.flg_at G pool g1 km).
      { apply (PR.h_flg lp pool km PrevR _ B1 B3 g g1 CH1). unfold PrevR. intros; lia. }
      assert (HTm : OW.runs G pool g km OW.WSPL = true ->
        Mem.load Mint32 g1 pool (km * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 g pool (km * OW.OSZ + OW.O_TIMER))
        by (intros _; apply Ld; unfold OW.O_TIMER, RAW_OFF; cbn [size_chunk]; lia).
      assert (KF : SlotHole.fb0 g1 pool (km * OW.OSZ) = SlotHole.fb0 g pool (km * OW.OSZ)).
      { unfold SlotHole.fb0. rewrite Ld; [ reflexivity | unfold OW.O_FLAGS; cbn [size_chunk]; lia ]. }
      split; [ | split; [ exact Rng | split; [ exact Cmd | split;
        [ exact (PR.h_tsa lp pool km Hp PrevR _ g g1 CH1) | exact (PR.h_sfr lp bm pool km Hp PrevR _ g g1 CH1 Hphi) ] ] ] ].
      refine (PR.hole_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool km Hp Rkm PrevR PV B1 B2 B3 g g1 CH1 HP
        Hr KT HF HTm KF _ _ _).
      - unfold PrevR. intros; lia.
      - intros b ->. pose proof HP as ((_ & _ & HM) & _).
        assert (Lc : Mem.load Mint32 g go 0 = Some (Vptr pool (Ptrofs.repr (k * OW.OSZ)))).
        { rewrite <- (O1 m HJ). symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hgo)).
          intros i _. split; [ exact (NE1 _ _ _ _ Hgo Hbcc ltac:(vm_compute; reflexivity))
            | intros (E & _); exact (NE1 _ _ _ _ Hgo Hp ltac:(vm_compute; reflexivity) E) ]. }
        refine (mwf_real_chase_step lp bm bc0 oc0 SafeB g go Ptrofs.zero pool _ HM (HSafeB_gsv BS._gCurrentObject go _ Hgo) Lc).
        vm_compute. reflexivity.
      - intros gp _ Hsy b ->. exact (Hsy _ _ Hp). }
    split; [ exact J2 | split; [ exact M2 | split; [ exact (ti_mono lp pool k so si ss sp _ _ _ M2 HTI) | reflexivity ] ] ].
  Qed.

  (* `gMarioObject->prevObj = r` as clightgen writes it *)
  Lemma prev_1 : forall T a r, TG T -> chk CE T so si ss sp rk (Sset a GMO) = true -> objv so si r = true ->
    typeof r = tptr TO \/ typeof r = tptr tvoid -> SOK (Ssequence (Sset a GMO) (Sassign (PREV a) r)).
  Proof.
    pose proof chk_s as CS. pose proof prev_as as PA. clear Hoc0. intros T a r HT C Ho Hty e le m t le' m' out Ex Ee HJ HTI. inv Ex;
      [ | match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => destruct (CS T _ HT C _ _ _ _ _ _ _ Y Ee HJ HTI) as (_ & _ & T1 & _); inv Y end.
    match goal with E : eval_expr _ _ _ _ GMO _ |- _ => destruct (gmo_val _ _ _ _ Ee E) as (gm & Sm & Lm) end.
    match goal with Y : xs _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      destruct (PA _ _ _ _ _ _ _ _ _ gm _ Y Hty Ho Ee HJ T1 Sm Lm (PTree.gss _ _ _)) as (J2 & M2 & T2 & ->) end.
    exact (conj J2 (conj M2 (conj T2 I))).
  Qed.
  Lemma prev_2 : forall T a b x r, TG T -> chk CE T so si ss sp rk (Sset a GMO) = true -> chk CE T so si ss sp rk (Sset b x) = true ->
    Pos.eqb a b = false -> objv so si r = true -> typeof r = tptr TO \/ typeof r = tptr tvoid ->
    SOK (Ssequence (Sset a GMO) (Ssequence (Sset b x) (Sassign (PREV a) r))).
  Proof.
    pose proof chk_s as CS. pose proof prev_as as PA. clear Hoc0. intros T a b x r HT C Cb Nab Ho Hty e le m t le' m' out Ex Ee HJ HTI. inv Ex;
      [ | match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => destruct (CS T _ HT C _ _ _ _ _ _ _ Y Ee HJ HTI) as (_ & _ & T1 & _); inv Y end.
    match goal with E : eval_expr _ _ _ _ GMO _ |- _ => destruct (gmo_val _ _ _ _ Ee E) as (gm & Sm & Lm) end.
    match goal with Y : xs _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Y end;
      [ | match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Y : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => destruct (CS T _ HT Cb _ _ _ _ _ _ _ Y Ee HJ T1) as (_ & _ & T3 & _); inv Y end.
    apply Pos.eqb_neq in Nab.
    match goal with Y : xs _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      destruct (PA _ _ _ _ _ _ _ _ _ gm _ Y Hty Ho Ee HJ T3 Sm Lm (eq_trans (PTree.gso _ _ Nab) (PTree.gss _ _ _))) as (J2 & M2 & T2 & ->) end.
    exact (conj J2 (conj M2 (conj T2 I))).
  Qed.

  (* a call of spawn_object that evicts nothing of ours *)
  Lemma so_call : forall e le m t le' m' out id tys r cc al, NS.noev lp pool st0 m ->
    xs e le m (Scall (Some id) (Evar OH._spawn_object (Tfunction tys r cc)) al) t le' m' out -> EE e -> J m -> TI m le ->
    argsk so si ss [KO; KM; KS] tys al = true -> setk so si ss sp id true false false = true ->
    J m' /\ mono m m' /\ TI m' le' /\ out = Out_normal.
  Proof.
    destruct ops as (O1 & _). clear Hoc0. intros e le m t le' m' out id tys r cc al Ne Ex Ee HJ HTI Ca Cs. inv Ex.
    match goal with H : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in H; injection H as <- <- <- end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
    { match goal with K : e ! _ = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K ltac:(vm_compute; reflexivity)) end. }
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => try discriminate A | _ => idtac end.
    match goal with A : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      pose proof (argsk_ok lp go pool k Hgo Hk J O1 nb0 so si ss sp _ Ee _ _ HJ HTI _ _ _ _ Ca A) as Fa end.
    match goal with Sb : Genv.find_symbol _ _ = Some ?b0, Ff : Genv.find_funct _ _ = Some ?fd0, E0 : eval_funcall _ _ _ ?fd0 _ _ _ _ |- _ =>
      rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so b0 fd0 Sb Ff) in E0;
      destruct (so_run _ _ _ _ _ Ne HJ Fa E0) as (J1 & M1 & Kr) end.
    split; [ exact J1 | split; [ exact M1 | split; [ | reflexivity ] ] ]. cbn [set_opttemp].
    refine (ti_set lp pool k so si ss sp _ _ _ _ _ _ _ (ti_mono lp pool k so si ss sp _ _ _ M1 HTI) Cs (fun _ => Kr) _ _);
      intros E; discriminate E.
  Qed.

  (* gFreeObjectList.next, tested *)
  Lemma free_test : forall e le m v ty a ty2 ty3 b, EE e -> OW.O_NEXT = 96 ->
    eval_expr G e le m (Efield (Evar OH._gFreeObjectList (Tstruct OH._ObjectNode noattr)) OH._next ty) v -> access_mode ty = By_value Mint32 ->
    ty = tptr ty2 -> b = true ->
    (exists w, eval_expr G e (PTree.set a v le) m (Ebinop One (Etempvar a ty) (Ecast (Econst_int (Int.repr 0) tint) (tptr ty3)) tint) w /\ bool_val w tint m = Some b) ->
    NS.noev lp pool st0 m.
  Proof.
    clear Hoc0. intros e le m v ty a ty2 ty3 b Ee ON E Am Ety -> (w & Ew & Bw). right. intros fl Sf Fl.
    inv E. match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv L end;
      match goal with T : typeof _ = _ |- _ => cbn [typeof] in T; first [ discriminate T | injection T as <- <- ] end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv L end.
    { match goal with K : e ! _ = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K ltac:(vm_compute; reflexivity)) end. }
    match goal with D : deref_loc (typeof (Evar _ _)) _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode (Tstruct _ _) = _ |- _ => try discriminate A end.
    match goal with C : (genv_cenv G) ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ =>
      pose proof (fo1_lift CE (genv_cenv G) _ _ _ co next_off Hce C) as F'; rewrite F' in F; injection F as <- <- end.
    match goal with S : Genv.find_symbol _ OH._gFreeObjectList = Some ?x |- _ =>
      change (Genv.find_symbol G OLP._gFreeObjectList = Some x) in S; rewrite Sf in S; injection S as <- end.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => rewrite Am in A; try discriminate A; injection A as <- | _ => idtac end.
    match goal with L : Mem.loadv _ _ _ = Some v |- _ => cbn [Mem.loadv] in L;
      change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 96))) with 96 in L; rename L into Lv end.
    unfold OW.free_list, OW.ld32 in Fl. rewrite OW.CM.load_eq, ON, Lv in Fl.
    assert (Ev : v = Vnullptr).
    { unfold OW.WFUEL in Fl. cbn [OW.free_from] in Fl. destruct (OW.veqb v Vnullptr) eqn:Q; [ exact (OW.veqb_eq _ _ Q) | exfalso ].
      destruct v; try discriminate Fl. repeat match type of Fl with context [match ?x with _ => _ end] => destruct x; try discriminate Fl end. }
    subst v. inv Ew. 2: { match goal with L : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv L end. }
    match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
    match goal with K : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in K; injection K as <- end.
    match goal with E : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv L end.
    match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in C; injection C as <- end.
    match goal with S : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in S; injection S as <- end.
    vm_compute in Bw. discriminate Bw.
  Qed.
  End TT.

  (* one statement of a run, checked; the call of spawn_object in one *)
  Ltac cks CS T HT Ee HJ HI Y N := lazymatch type of HI with NativeRun.TI _ _ _ ?so ?si ?ss ?sp _ _ =>
    lazymatch type of Y with exec_stmt _ _ _ _ _ ?s _ _ _ _ => let C := fresh "C" in
      assert (C : chk CE T so si ss sp KO s = true) by (vm_compute; reflexivity);
      pose proof (CS so si ss sp KO T s HT C _ _ _ _ _ _ _ Y Ee HJ HI) as N; clear C end end.
  Ltac cso SC Ne Ee HJ HI Y N := lazymatch type of HI with NativeRun.TI _ _ _ ?so ?si ?ss ?sp _ _ =>
    lazymatch type of Y with exec_stmt _ _ _ _ _ (Scall (Some ?id) (Evar _ (Tfunction ?tys _ _)) ?al) _ _ _ _ => let C := fresh "C" in let D := fresh "D" in
      assert (C : argsk so si ss [KO; KM; KS] tys al = true) by (vm_compute; reflexivity);
      assert (D : setk so si ss sp id true false false = true) by (vm_compute; reflexivity);
      pose proof (SC so si ss sp _ _ _ _ _ _ _ _ _ _ _ _ Ne Y Ee HJ HI C D) as N; clear C D end end.
  (* no script of ring 12 runs, or the pool has a free slot *)
  Lemma tts_good : TG TE -> Good OH._try_to_spawn_object [KA; KA; KO; KM; KS] KO.
  Proof.
    intros HT. destruct ops as (O1 & O2 & O3 & O4 & O5 & O6).
    assert (Fn : is_fn G OH._try_to_spawn_object OH.f_try_to_spawn_object)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12)); vm_compute; reflexivity).
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst tts_s)) (snd (fst tts_s)) (snd tts_s) _ _ _ _ Fn _ _); [ vm_compute; reflexivity | ].
    pose proof chk_s as CS. pose proof free_test as FT0. pose proof so_call as SC. clear Hoc0 O2. intros e le m t le' m' out Ex Ee HJ HTI. unfold OH.f_try_to_spawn_object in Ex at 1. cbn [fn_body] in Ex.
    inv Ex; [ | match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      cks CS TE HT Ee HJ HTI Y N1; destruct N1 as (_ & _ & T1 & _); inv Y end.
    match goal with Y : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Y end.
    match goal with Y : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b eqn:Eb end.
    2: { match goal with Y : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
           cks CS TE HT Ee HJ T1 Y N1; exact N1 end. }
    match goal with E : eval_expr _ _ _ _ (Efield _ _ _) _, C : eval_expr _ _ (PTree.set _ _ _) _ _ ?w, B : bool_val ?w _ _ = _ |- _ =>
      pose proof (FT0 _ _ _ _ _ _ _ _ _ Ee eq_refl E eq_refl eq_refl eq_refl (ex_intro _ w (conj C B))) as Ne; clear E C B end.
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Y into Ex end.
    match type of Ex with exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ => set (REST := s2) in Ex; inv Ex end.
    2: { match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Y end;
         [ match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence
         | match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence ]. }
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Y end; [ | congruence ].
    match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
      cso SC Ne Ee HJ T1 Y N1; destruct N1 as (J2 & M2 & T2 & _) end.
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      cks CS TE HT Ee J2 T2 Y N1; destruct N1 as (J3 & M3 & T3 & _) end.
    match goal with Y : exec_stmt _ _ _ _ _ REST _ _ _ _ |- _ =>
      cks CS TE HT Ee J3 T3 Y N1; destruct N1 as (J4 & M4 & T4 & O) end.
    exact (conj J4 (conj (mono_tr _ _ _ _ _ _ (mono_tr _ _ _ _ _ _ M2 M3) M4) (conj T4 O))).
  Qed.

  Lemma tg_cons : forall T f c, TG T -> Good f (fst c) (snd c) -> TG ((f, c) :: T).
  Proof using Type.
    intros T f c HT Hf f1 ks1 rk1 F. cbn [cfind] in F. destruct (Pos.eqb f f1) eqn:Ef; [ | exact (HT _ _ _ F) ].
    apply Pos.eqb_eq in Ef. subst f1. injection F as ->. exact Hf.
  Qed.
  Lemma te_good : TG TE.
  Proof.
    destruct ops as (O1 & O2 & O3 & O4 & O5 & O6). refine (tab_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce ENTS [] _ TE _ ents_fn te_ok).
    - intros f ks rk F. discriminate F.
  Qed.
  Lemma so_good : ~ In (v_s st0) ObjCensus.live12 -> Good OH._spawn_object [KO; KM; KS] KO.
  Proof.
    intros N12 b fd m args t m' vr Sb Ff HJ Fa E0.
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so b fd Sb Ff) in E0.
    exact (so_run m args t m' vr (or_introl N12) HJ Fa E0).
  Qed.

  Lemma spa_good : Good BA._bhv_sparkle_spawn_loop [] KA.
  Proof.
    destruct ops as (O1 & O2 & O3 & O4 & O5 & O6). pose proof te_good as HT.
    assert (Fn : is_fn G BA._bhv_sparkle_spawn_loop BA.f_bhv_sparkle_spawn_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    assert (C : chk_fun CE (TSe :: TE) BA.f_bhv_sparkle_spawn_loop [] KA = true) by (vm_compute; reflexivity).
    pose proof (tg_cons TE _ (snd TSe) HT (tts_good HT)) as HT1.
    exact (fun_ok lp go pool k Hgo Hp Hk J O1 O2 O3 O4 nb0 Hnb O5 O6 CE Hce (TSe :: TE) _ _ _ _ HT1 Fn C).
  Qed.

  Lemma fla_good : ~ In (v_s st0) ObjCensus.live12 -> Good BA._bhv_flame_mario_loop [] KA.
  Proof.
    intros N12. destruct ops as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof (tg_cons TE _ (snd SOe) te_good (so_good N12)) as HT. change (TG (SOe :: TE)) in HT.
    assert (Fn : is_fn G BA._bhv_flame_mario_loop BA.f_bhv_flame_mario_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12)); vm_compute; reflexivity).
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst fla_s)) (snd (fst fla_s)) (snd fla_s) _ _ _ _ Fn _ _); [ vm_compute; reflexivity | ].
    unfold BA.f_bhv_flame_mario_loop. cbn [fn_body fn_params].
    repeat first
      [ refine (chk_s _ _ _ _ _ (SOe :: TE) _ HT _); vm_compute; reflexivity
      | refine (prev_2 _ _ _ _ _ (SOe :: TE) _ _ _ _ HT _ _ _ _ _); [ vm_compute; reflexivity .. | left; reflexivity ]
      | refine (prev_1 _ _ _ _ _ (SOe :: TE) _ _ HT _ _ _); [ vm_compute; reflexivity .. | right; reflexivity ]
      | apply sok_seq | apply sok_if ].
  Qed.
  End ST.

  (* a native whose call keeps J, at its sites *)
  Lemma own_gen : forall l, (forall s i f, In (s, i, f) l -> fam_okt BhvStep.sp_scripts [] [OW.BOXS; OW.LIDS; OW.COINF] s = true
      /\ forall st, (exists s0, s0 = st /\ In s0 vm_tab) -> v_s st = s -> ObjFamily.Qfam (v_s st0) st ->
           existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false -> v_s st <> OW.COINF -> ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF] ->
           Ple (Genv.genv_next G) nb0 -> NativeRun.Good lp pool k (J st) f [] KA) ->
    BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
      (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) l.
  Proof.
    clear Hoc0. intros l Hl m st w fid bfn fd t m1 vres Hn HI HV Hst HQ Hw Ho Ha _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct (Hl _ _ _ Hn) as (Fam & Hg). destruct (fam_split _ _ _ _ Fam) as (F1 & _ & Nts). clear Fam.
    assert (Hncf : v_s st <> OW.COINF) by (intros E; apply Nts; rewrite E; right; right; left; reflexivity).
    assert (Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF]).
    { intros I0. apply Nts. rewrite (proj2 (ObjFamily.Qfam_id _ _ (v_s st0) I0 HQ) eq_refl). exact I0. }
    destruct HI as (Hn0 & Hc & _ & _ & g & HGs & Hgn & U & NV).
    assert (HG : ObjInv.GPo lp bm bc0 oc0 SafeB pool (k * OW.OSZ) st0 X g).
    { destruct HGs as [(_ & HG) | [(Hwp & _) | [(_ & E & _) | [(_ & (E & _) & _) | (_ & E & _)]]]];
        [ exact HG | rewrite (ObjInv.W_sp st Hwp) in F1; discriminate F1
          | subst st; cbn [v_s ObjInv.sL] in F1; rewrite ObjInv.P_sp in F1; discriminate F1
          | rewrite E, ObjInv.P_sp in F1; discriminate F1 .. ]. }
    assert (HJ : J st m) by (split; [ exact Hn0 | split; [ exact Hc | split; [ exact HV | exists g; exact (conj HG (conj Hgn (conj U NV))) ] ] ]).
    destruct (Hg st (ex_intro _ st (conj eq_refl Hst)) eq_refl HQ F1 Hncf Hnt (proj1 (g_low lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m HJ)) bfn fd m [] t m1 vres Hs Hff HJ (Forall2_nil _) Hev)
      as ((Hn1 & Hc1 & HV1 & g1 & HG1 & Hgn1 & U1 & NV1) & _).
    split; [ | exact HV1 ].
    intros l0 st' Hl0 Hin'. split; [ exact Hn1 | split; [ exact Hc1 | split; [ | split ] ] ].
    - intros Hp'. exfalso. destruct (ObjInv.P_back st l0 st' Hst Hl0 Hin' Hp') as (E & _). rewrite E, ObjInv.P_sp in F1. discriminate F1.
    - exact (ObjInv.hl_sp st0 pool (k * OW.OSZ) st st' m1 HQ F1).
    - exists g1. split; [ | exact (conj Hgn1 (conj U1 NV1)) ]. left. split; [ | exact HG1 ].
      intros E. exfalso. pose proof (ObjInv.Qk_can st0 st HQ E) as Ec. rewrite Ec, ObjInv.P_sp in F1. discriminate F1.
  Qed.

  Theorem own_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) NativeSweep.own_sites.
  Proof.
    apply own_gen. intros s i f [E | [E | []]]; injection E as <- <- <-; (split; [ vm_compute; reflexivity | ]);
      intros st Hst Es HQ F1 Hncf Hnt Hnb.
    - exact (spa_good st Hst HQ F1 Hncf Hnt Hnb).
    - apply (fla_good st Hst HQ F1 Hncf Hnt Hnb). intros I0. pose proof (proj2 (ObjFamily.Qfam_live12 _ _ HQ) I0) as I1. rewrite Es in I1.
      assert (B : fam_okt [] ObjCensus.live12 [] behavior_data._bhvFireParticleSpawner = true) by (vm_compute; reflexivity).
      exact (proj1 (proj2 (fam_split _ _ _ _ B)) I1).
  Qed.
End KEEP.
