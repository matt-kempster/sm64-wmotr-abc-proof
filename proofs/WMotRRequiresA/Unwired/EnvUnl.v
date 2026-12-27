(* ======================================================================= *)
(* EnvUnl.v -- unload_deactivated_objects writes neither gMarioState nor     *)
(* gGfxPoolEnd nor the Bowser star's script (`two`).  LidUnl's walk, over them: *)
(* unload_object by UnloadSharp's footprint, the respawn OR by ow_resp.      *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor spawn_object area level_update mario memory behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep FfWorld AudioInv CapAudio BlindKeep
  UnloadObj UnloadSharp UnloadRows UnloadLoop UnloadKeep UnloadSi UnloadPc.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidUnl.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module SO := spawn_object.
Set Default Timeout 60.

Definition two : list ident := [mario._gMarioState; memory._gGfxPoolEnd; behavior_data._bhvBowserCourseRedCoinStar].
Section UNL.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).
  Variable pool : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Local Notation pc_ow := (LidUnl.pc_ow lp bm bc oc0 SafeB).
  Local Notation pc_nb := (LidUnl.pc_nb lp bm bc oc0 SafeB).

  Definition K2 (m0 m : mem) : Prop := forall id b, In id two -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z.
  Lemma K2_refl : forall m, K2 m m.
  Proof. intros m id b _ _ ch z. reflexivity. Qed.
  Lemma K2_tr : forall a b c, K2 a b -> K2 b c -> K2 a c.
  Proof. intros a b c H1 H2 id bx I S ch z. rewrite (H2 id bx I S). exact (H1 id bx I S ch z). Qed.
  (* another global's block *)
  Lemma two_ne : forall id b id' b', In id two -> Genv.find_symbol G id = Some b -> Genv.find_symbol G id' = Some b' -> existsb (Pos.eqb id') two = false -> b <> b'.
  Proof.
    intros id b id' b' I S S' N ->. pose proof (Genv.genv_vars_inj G _ _ S S') as X. subst id'.
    assert (T : existsb (Pos.eqb id) two = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
  Qed.
  Lemma two_dyn : forall id b b', Genv.find_symbol G id = Some b -> Ple (Genv.genv_next G) b' -> b <> b'.
  Proof. intros id b b' S N ->. pose proof (Genv.genv_symb_range _ _ S). unfold Plt, Ple in *. lia. Qed.
  Lemma K2_store : forall ch m bt zt v m', Mem.store ch m bt zt v = Some m' -> (forall id b, In id two -> Genv.find_symbol G id = Some b -> b <> bt) -> K2 m m'.
  Proof. intros ch m bt zt v m' St H id b I S ch' z. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (H id b I S). Qed.
  Lemma K2_unch : forall (Q : block -> Z -> Prop) m m', Ple (Genv.genv_next G) (Mem.nextblock m) -> Mem.unchanged_on Q m m' ->
    (forall id b z, In id two -> Genv.find_symbol G id = Some b -> Q b z) -> K2 m m'.
  Proof.
    intros Q m m' N U H id b I S ch z. apply (Mem.load_unchanged_on_1 Q m m' ch b z U).
    - exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N).
    - intros i _. exact (H id b i I S).
  Qed.

  Lemma unl_k2 : forall la m rs i l1 k l2 t m' vr,
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Pc m -> OW.rings m pool la = Some rs ->
    (i < OW.NLIST)%nat -> nth i rs [] = l1 ++ k :: l2 ->
    eval_funcall function_entry2 G m (Internal SO.f_unload_object) [OW.slot_v pool k] t m' vr -> K2 m m'.
  Proof.
    intros la m rs i l1 k l2 t m' vr Hl HP R Hi El H. pose proof HP as (_ & Hphi & _ & _ & How).
    pose proof How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as ->.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof Hphi as (_ & _ & _ & _ & _ & _ & Hlvl).
    pose proof (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud G m Hlvl)) as AI.
    destruct (UnloadSharp.unload_sharp_real lp H12 pool la fl bpg Hp Hl S3 Hb m rs fs i l1 k l2 t m' vr
                (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)
                (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) Hi El
                (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C) AI (pc_nb m HP) H)
      as (_ & _ & _ & _ & _ & U).
    apply (K2_unch _ m m' (pc_nb m HP) U). intros id b z I Sb.
    assert (W : forall id' b', Genv.find_symbol G id' = Some b' -> existsb (Pos.eqb id') two = false -> b <> b')
      by (intros id' b' S' N; exact (two_ne id b id' b' I Sb S' N)).
    pose proof (W _ _ Hp ltac:(vm_compute; reflexivity)) as N0. pose proof (W _ _ Hb ltac:(vm_compute; reflexivity)) as N1.
    pose proof (W _ _ Hl ltac:(vm_compute; reflexivity)) as N2. pose proof (W _ _ S3 ltac:(vm_compute; reflexivity)) as N3.
    assert (NS : CapAudio.ak lp UnloadObj.ws_u b z).
    { intros (g & Hg & Hs). refine (W g b Hs _ eq_refl).
      assert (A : forallb (fun g => negb (existsb (Pos.eqb g) two)) UnloadObj.ws_u = true) by (vm_compute; reflexivity).
      exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A g Hg)). }
    split; [ left; exact N0 | split; [ | split; [ | exact NS ] ] ].
    - intros [(E & _) | (E & _)]; [ exact (N0 E) | exact (N1 E) ].
    - intros [(E & _) | [E | E]]; [ exact (N0 E) | exact (N2 E) | exact (N3 E) ].
  Qed.

  Lemma resp_k2 : forall la i m rs l1 k l2 t m' vr,
    Genv.find_symbol G OLP._gObjectListArray = Some la -> (i < OW.NLIST)%nat ->
    Pc m -> OW.rings m pool la = Some rs -> nth i rs [] = l1 ++ k :: l2 ->
    eval_funcall function_entry2 G m (Internal OLP.f_set_object_respawn_info_bits)
      [OW.slot_v pool k; Vint (Int.repr 255)] t m' vr -> K2 m m'.
  Proof.
    intros la i m rs l1 k l2 t m' vr Hl Hi HP R El H.
    destruct (UnloadRows.slot_in lp pool la Hp Hl i Hi m rs l1 k l2 R El) as (Hk & Hin).
    destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m k _ t m' vr Hk H)
      as [-> | (tt & bt & o & ch & ii & Lt & Hch & Li & St)]; [ apply K2_refl | ].
    destruct (UnloadRows.ow_at lp bm bc oc0 SafeB pool la Hp Hl m rs HP R) as (fl & gol & gmo & sdp & gdi & fs & S3 & C).
    destruct (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) as (t0 & Lt0 & T1 & T2).
    rewrite Lt in Lt0. injection Lt0 as <-. apply (K2_store _ _ _ _ _ _ St). intros id b I Sb.
    destruct Hch as [(E1 & ->) | (E2 & ->)].
    - destruct (T1 E1) as (b1 & o1 & Li1 & [(Sps & Eo) | (no1 & Gc & Ino)]); rewrite Li in Li1; injection Li1 as <- <-.
      + exact (two_ne id b _ bt I Sb Sps ltac:(vm_compute; reflexivity)).
      + destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & (b2 & Hs2 & L2) & _).
        destruct Gc as (b1 & Hs1 & L1). rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as -> ->.
        exact (two_dyn id b _ Sb HPn).
    - destruct (T2 E2) as (b1 & o1 & Li1 & Smo & _). rewrite Li in Li1. injection Li1 as <- <-.
      exact (two_ne id b _ bt I Sb Smo ltac:(vm_compute; reflexivity)).
  Qed.

  Lemma inlist_k2 : forall la idx m t m' vr, (idx < 13)%nat ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Pc m ->
    eval_funcall function_entry2 G m (Internal OLP.f_unload_deactivated_objects_in_list)
      [ObjLoop.head_v la idx] t m' vr -> Pc m' /\ K2 m m'.
  Proof.
    intros la idx m t m' vr Hidx Hl HP H.
    pose proof (UnloadSi.si_row_proved lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0) as Hsi.
    pose proof (UnloadPc.unl_row_proved lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0) as Hunl.
    pose proof (pc_ow m HP) as (pool' & la' & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & _ & _ & _ & _ & _ & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    destruct UnloadRows.dm_gco' as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp OLP.prog _ gd (ObjPhase.LO_olp lp H12) Hdm) as (gco & Hgco).
    assert (Hi : (idx < OW.NLIST)%nat) by (unfold OW.NLIST; exact Hidx).
    set (W := fun mx rx => UnloadRows.WU lp bm bc oc0 SafeB pool la mx rx /\ K2 m mx).
    destruct (UnloadLoop.inlist_ok G (ObjLoop.cenv_olp lp H12) pool la gco (UnloadRows.Hpl lp pool la Hp Hl) Hgco idx Hi W)
      with (m := m) (rs := rs) (t := t) (m' := m') (vr := vr) as (rs' & (HP' & _) & K).
    - intros mx rx ((_ & R) & _). exact R.
    - intros mx rx k my (WX & K) Hin St. split; [ exact (UnloadRows.Wg lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 pool la gco Hp Hl Hgco idx mx rx k my WX Hin St) | ].
      apply (K2_tr _ _ _ K). apply (K2_store _ _ _ _ _ _ St). intros id b I Sb. exact (two_ne id b _ gco I Sb Hgco ltac:(vm_compute; reflexivity)).
    - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K) El Ina Lg Hc.
      destruct (UnloadRows.Wresp lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsi pool la gco Hp Hl Hgco idx Hi
                  b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Lg Hc) as (WY & Lg' & Ina').
      split; [ split; [ exact WY | apply (K2_tr _ _ _ K) ] | exact (conj Lg' Ina') ].
      rewrite (ObjLoop.fun_olp lp H12 _ _ UnloadRows.dm_resp b fd Hs Hf) in Hc.
      exact (resp_k2 la idx mx rx l1 k l2 t1 my vr1 Hl Hi (proj1 WX) (proj2 WX) El Hc).
    - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K) El Ina Hc.
      split; [ exact (UnloadRows.Wunl lp H12 bm bc oc0 SafeB Hunl pool la Hp Hl idx Hi b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Hc) | ].
      apply (K2_tr _ _ _ K).
      rewrite (ObjPhase.fun_of lp SO.prog _ _ (linked12_LO_spawn_object lp H12) UnloadObj.dm_uo b fd Hs Hf) in Hc.
      exact (unl_k2 la mx rx idx l1 k l2 t1 my vr1 Hl (proj1 WX) (proj2 WX) Hi El Hc).
    - split; [ exact (conj HP (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) | apply K2_refl ].
    - exact H.
    - exact (conj HP' K).
  Qed.

  Theorem unl_two : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Pc m ->
    eval_funcall function_entry2 G m fd vargs t m' vr -> K2 m m'.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP H. refine (proj2 (_ : Pc m' /\ K2 m m')).
    refine (UnloadKeep.unload_outer lp H12 bm (fun mx => Pc mx /\ K2 m mx) (LidUnl.FBl lp SafeB) _ _ _ _ _
              bf fd m vargs t m' vr Hs Hf (conj HP (K2_refl _)) H).
    - intros mx (HX & _). exact (pc_ow mx HX).
    - intros la idx mx t1 my vr1 Hidx Hl (HX & K) Hc.
      destruct (inlist_k2 la idx mx t1 my vr1 Hidx Hl HX Hc) as (HY & K1). exact (conj HY (K2_tr _ _ _ K K1)).
    - intros mx b c my (HX & K) Hb St.
      split; [ exact (UnloadRows.ts_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 mx b c my HX Hb St) | ].
      apply (K2_tr _ _ _ K). apply (K2_store _ _ _ _ _ _ St). intros id b' I Sb. exact (two_ne id b' _ b I Sb Hb ltac:(vm_compute; reflexivity)).
    - intros b mx my (Hbf & Hsf) (HX & K) (g & Hc & Hsy & Hgb) U.
      split; [ exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g mx my b Hc Hsy Hgb U Hsf _ _ (ClearKeep.ps_map lp mx my) HX) | ].
      apply (K2_tr _ _ _ K). apply (K2_unch _ mx my (pc_nb mx HX) U). intros id b' z _ Sb. exact (two_dyn id b' b Sb Hbf).
    - intros mx m1 b (((_ & _ & HM) & Hphi & _) & _) Ha.
      pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
      pose proof (Mem.alloc_result _ _ _ _ _ Ha) as Eb. subst b.
      split; [ split | ].
      + exact Hgn.
      + intros Hsf. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB mx HM _ Hsf)).
      + exact (ObjPhase.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Ha).
  Qed.
End UNL.
