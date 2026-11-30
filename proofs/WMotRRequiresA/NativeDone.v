(* ======================================================================= *)
(* NativeDone.v -- THE DISCHARGED native_res SITES (GOAL 2 objects,        *)
(* 2026-11-29, C7).                                                        *)
(*                                                                         *)
(* native_res (BhvStep) is asked per (script, word, native) site.  The     *)
(* capstones' objects rows now ask it only at NativeSweep.open_sites       *)
(* (ObjRows.rest_keeps); the 24 dead sites are vacuous (NativeSweep.       *)
(* dead_keep) and the sites of NativeSweep.done_sites are PROVED here,     *)
(* for the real objects-step invariant ObjInv.INVk, from the generated     *)
(* Clight, with no hypothesis but the link (linked12) and the symbols.     *)
(*                                                                         *)
(* bhvMario word 7: try_print_debug_mario_level_info (generated/debug.v)   *)
(*   switches on sDebugPage; obj_w's ow_debug pins it to 0 (boot-checked   *)
(*   by ow_chk), and case 0 is a bare break: the call returns the memory   *)
(*   unchanged (tpl_id).  The successor state keeps INVk: a bhvMario state *)
(*   is outside the pole window, the cannon prologue and the lid clause    *)
(*   (inv_mario_succ).                                                     *)
(* bhvMario word 11: try_do_mario_debug_object_spawn: its guard          *)
(*   sDebugPage == 3 fails at page 0; the call only allocates and frees   *)
(*   its local filler (sp_af), so nothing old changes (af_pfrn, af_V).    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight ClightBigstep.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Generated Require debug behavior_data object_list_processor.
From SM64.Proofs.WMotRRequiresA Require BhvStep ClearKeep ObjWorld ObjFamily ObjInv ObjPhase NativeSweep.
From SM64.Proofs.WMotRRequiresA Require CollWalk RenderAnim DebugKeep.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.
Module DB := debug.

(* ---------------------------------------------------------------------- *)
(* 1. The call: with sDebugPage = 0, no store.                             *)
(* ---------------------------------------------------------------------- *)
Lemma sel0 : forall s rest, select_switch 0 (LScons (Some 0) s rest) = LScons (Some 0) s rest.
Proof. reflexivity. Qed.

Lemma tpl_id : forall (G : genv) m vargs t m' vr,
  (forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero)) ->
  eval_funcall function_entry2 G m (Internal DB.f_try_print_debug_mario_level_info) vargs t m' vr -> m' = m.
Proof.
  intros G m vargs t m' vr Hp Hev.
  destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & H).
  unfold DB.f_try_print_debug_mario_level_info in H; cbn [fn_body] in H.
  apply RenderAnim.seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H) | (H1 & _)].
  2: { apply RenderAnim.set_inv in H1 as (_ & _ & _ & -> & _). reflexivity. }
  apply RenderAnim.set_inv in H1 as (v & Ev & -> & -> & _).
  destruct (CollWalk.evg G m le _ _ _ _ Ev eq_refl) as (bp & Hs & Hl).
  cbn [Mem.loadv] in Hl. rewrite Ptrofs.unsigned_zero, (Hp bp Hs) in Hl. injection Hl as <-.
  apply DebugKeep.sw_inv in H as (v & n & out1 & Ev2 & Hw & Hx & _).
  apply RenderAnim.ev_temp in Ev2. rewrite PTree.gss in Ev2. injection Ev2 as <-.
  cbn in Hw. injection Hw as Hn.
  assert (En : n = 0) by (rewrite <- Hn; reflexivity). rewrite En in Hx.
  rewrite sel0 in Hx. cbn [seq_of_labeled_statement] in Hx.
  apply RenderAnim.seq_inv in Hx as [(t3 & le3 & m3 & t4 & H3 & _) | (H3 & _)].
  - inv H3.
  - inv H3. reflexivity.
Qed.

(* ---- bhvMario word 11: try_do_mario_debug_object_spawn.  Its guard
   (sDebugPage == DEBUG_PAGE_STAGEINFO && ...) is false at page 0, so the
   body stores nothing; the call allocates and frees its local filler. *)
Lemma sp_body : forall (G : genv) e le m t le' m' out,
  e ! DB._sDebugPage = None ->
  (forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero)) ->
  exec_stmt function_entry2 G e le m (fn_body DB.f_try_do_mario_debug_object_spawn) t le' m' out -> m' = m.
Proof.
  intros G e le m t le' m' out He Hp H. cbn [fn_body DB.f_try_do_mario_debug_object_spawn] in H.
  apply RenderAnim.seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H) | (H1 & _)];
    [ | exact (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H1 eq_refl) ].
  pose proof (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H1 eq_refl) as Em. subst m1.
  assert (Ht : le1 ! DB._t'1 = Some (Vint Int.zero)).
  { apply RenderAnim.seq_inv in H1 as [(t3 & le3 & m3 & t4 & H3 & H4) | (H3 & Hn)].
    2: { apply RenderAnim.set_inv in H3 as (_ & _ & _ & _ & E). exfalso. exact (Hn E). }
    apply RenderAnim.set_inv in H3 as (v & Ev & -> & -> & _).
    pose proof (fun Ha => RenderAnim.ev_gvar _ _ _ _ _ _ _ Mint8signed He Ha Ev) as Gv.
    destruct (Gv eq_refl) as (bp & Hs & Hl).
    cbn [Mem.loadv] in Hl. rewrite Ptrofs.unsigned_zero, (Hp bp Hs) in Hl. injection Hl as <-.
    apply RenderAnim.if_inv in H4 as (vc & c & Ec & Hb & H4).
    apply RenderAnim.ev_binop in Ec as (v1 & v2 & E1 & E2 & Hop).
    apply RenderAnim.ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
    apply RenderAnim.ev_const in E2. subst v2.
    cbn in Hop. injection Hop as <-. cbn in Hb. injection Hb as <-.
    apply RenderAnim.set_inv in H4 as (v' & Ev' & -> & _ & _).
    apply RenderAnim.ev_const in Ev'. subst v'. apply PTree.gss. }
  apply RenderAnim.if_inv in H as (vc & c & Ec & Hb & H).
  apply RenderAnim.ev_temp in Ec. rewrite Ht in Ec. injection Ec as <-.
  cbn in Hb. injection Hb as <-.
  apply RenderAnim.skip_inv in H as (-> & _). reflexivity.
Qed.

Lemma sp_af : forall (G : genv) m vargs t m' vr,
  (forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero)) ->
  eval_funcall function_entry2 G m (Internal DB.f_try_do_mario_debug_object_spawn) vargs t m' vr ->
  exists m0 b, Mem.alloc m 0 4 = (m0, b) /\ Mem.free m0 b 0 4 = Some m'.
Proof.
  intros G m vargs t m' vr Hp H. revert Hp.
  remember (Internal DB.f_try_do_mario_debug_object_spawn) as fd eqn:Efd.
  destruct H as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
    [ injection Efd as Eff; subst ff | discriminate Efd ].
  intros Hp.
  destruct Hfe as [_ _ _ Hav _].
  cbn [fn_vars DB.f_try_do_mario_debug_object_spawn] in Hav.
  inv Hav. match goal with Hn : alloc_variables _ _ _ nil _ _ |- _ => inv Hn end.
  assert (Eb : forall x, blocks_of_env G (PTree.set DB._filler x empty_env) = [block_of_binding G (DB._filler, x)])
    by (intros x; reflexivity).
  rewrite Eb in Hfr. cbn [block_of_binding Mem.free_list] in Hfr.
  match goal with A : Mem.alloc _ 0 _ = (?ma, ?ba) |- _ =>
    destruct (Mem.free mm2 ba 0 (sizeof G (Ctypesdefs.tarray Ctypesdefs.tuchar 4))) as [m''|] eqn:F; [ injection Hfr as <- | discriminate Hfr ];
    assert (Hp1 : forall b, Genv.find_symbol G DB._sDebugPage = Some b ->
                    Mem.load Mint8signed ma b 0 = Some (Vint Int.zero))
      by (intros b Hb; exact (Mem.load_alloc_other _ _ _ _ _ A _ _ _ _ (Hp b Hb)));
    pose proof (fun He => sp_body G _ _ _ _ _ _ _ He Hp1 Hx) as Ez; specialize (Ez eq_refl); subst mm2;
    exists ma, ba; split; [ exact A | exact F ]
  end.
Qed.

Lemma dm_tpl : (prog_defmap DB.prog) ! DB._try_print_debug_mario_level_info
               = Some (Gfun (Internal DB.f_try_print_debug_mario_level_info)).
Proof. vm_compute. reflexivity. Qed.

Lemma dm_sp : (prog_defmap DB.prog) ! DB._try_do_mario_debug_object_spawn
              = Some (Gfun (Internal DB.f_try_do_mario_debug_object_spawn)).
Proof. vm_compute. reflexivity. Qed.

Lemma mar_cans : OW.MARIOS <> OW.CANS.
Proof. intro E. vm_compute in E. discriminate E. Qed.
Lemma mar_lids : OW.MARIOS <> OW.LIDS.
Proof. intro E. vm_compute in E. discriminate E. Qed.
Lemma mar_poles : OW.MARIOS <> OW.POLES.
Proof. intro E. vm_compute in E. discriminate E. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The site keeps, for INVk.                                            *)
(* ---------------------------------------------------------------------- *)
Section ND.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool : block) (oc : Z) (bcc : block).
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Hypothesis Hpool : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbg : bcc <> go.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).

  Lemma qk_can : forall st, Qk st -> v_s st0 = OW.CANS -> v_s st = OW.CANS.
  Proof. intros st HQ E. exact (proj2 (ObjFamily.Qfam_id2 (v_s st0) st OW.CANS ltac:(right; left; reflexivity) HQ) E). Qed.

  (* a bhvMario state: only the start-state ghost applies, and the index
     moves freely (no window, no prologue, no lid clause) *)
  Lemma gps_mario : forall st g, v_s st = OW.MARIOS -> Qk st ->
    ObjInv.GPs lp bm bc0 oc0 SafeB pool oc st0 X st g -> ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X g.
  Proof.
    intros st g Es HQ Hg.
    destruct Hg as [(_ & Hg) | [((Ew & _) & _) | [(E & _) | [(E & _) | (E & _)]]]]; [ exact Hg | | | | ].
    - exfalso. rewrite Es in Ew. exact (mar_poles Ew).
    - exfalso. pose proof (qk_can st HQ E) as Ec. rewrite Es in Ec. exact (mar_cans Ec).
    - exfalso. pose proof (qk_can st HQ E) as Ec. rewrite Es in Ec. exact (mar_cans Ec).
    - exfalso. pose proof (qk_can st HQ E) as Ec. rewrite Es in Ec. exact (mar_cans Ec).
  Qed.

  Lemma inv_mario_succ : forall st l st' m, In st vm_tab -> v_s st = OW.MARIOS -> Qk st ->
    succs st = Some l -> In st' l -> INV st m -> INV st' m.
  Proof.
    intros st l st' m Hst Es HQ Hl Hin (Hnb & Hc & _ & _ & g & Hg & R).
    split; [ exact Hnb | split; [ exact Hc | split ] ].
    { intros Hp'. exfalso. destruct (ObjInv.P_back st l st' Hst Hl Hin Hp') as (E & _).
      rewrite Es in E. exact (mar_cans E). }
    split.
    { intros E. exfalso. pose proof (ObjInv.hl_lid st0 st HQ E) as El. rewrite Es in El. exact (mar_lids El). }
    exists g. split; [ | exact R ].
    left. split; [ | exact (gps_mario st g Es HQ Hg) ].
    intros E. exfalso. pose proof (qk_can st HQ E) as Ec. rewrite Es in Ec. exact (mar_cans Ec).
  Qed.

  (* sDebugPage in the real memory: the ghost's obj_w pin, off the frame *)
  Lemma page_pin : forall st m, v_s st = OW.MARIOS -> Qk st -> INV st m ->
    forall b, Genv.find_symbol G DB._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
  Proof.
    intros st m Es HQ (_ & _ & _ & _ & g & Hg & _ & U & _) b Hb.
    destruct (gps_mario st g Es HQ Hg) as ((_ & _ & _ & _ & _ & How) & _).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hb in S6. injection S6 as <-.
    destruct (OW.ow_debug _ _ _ _ _ _ _ _ _ _ _ _ C) as (D & _).
    assert (Nb : b <> bcc) by exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hb ltac:(vm_compute; reflexivity)).
    assert (Np : b <> pool) by exact (ClearKeep.symne_b _ _ _ _ _ Hpool Hb ltac:(vm_compute; reflexivity)).
    rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (BhvStep.valid_of_load _ _ _ _ _ D)); [ exact D | ].
    intros i _. split; [ exact Nb | intros (E & _); exact (Np E) ].
  Qed.

  (* the call's alloc / free of its local: nothing old changes *)
  Lemma af_unch : forall m m0 b m', Mem.alloc m 0 4 = (m0, b) -> Mem.free m0 b 0 4 = Some m' ->
    forall (P : block -> Z -> Prop), Mem.unchanged_on P m m'.
  Proof.
    intros m m0 b m' A F P.
    assert (U : Mem.unchanged_on (fun b' _ => b' <> b) m m').
    { apply Mem.unchanged_on_trans with m0.
      - exact (Mem.alloc_unchanged_on _ m 0 4 m0 b A).
      - apply (Mem.free_unchanged_on _ m0 b 0 4 m' F). intros i _ H. exact (H eq_refl). }
    apply (Mem.unchanged_on_implies _ P m m' U). intros b' o _ Hv E. subst b'.
    exact (Mem.fresh_block_alloc _ _ _ _ _ A Hv).
  Qed.

  Lemma af_pfrn : forall m m0 b m', Mem.alloc m 0 4 = (m0, b) -> Mem.free m0 b 0 4 = Some m' ->
    BhvStep.PfrN lp pool oc bcc m m'.
  Proof.
    intros m m0 b m' A F. split; [ exact (af_unch m m0 b m' A F _) | ].
    apply (BhvStep.nvB_free_new _ m m0 b 0 4 m' (BhvStep.nvB_alloc _ m 0 4 m0 b A)).
    - rewrite (Mem.alloc_result _ _ _ _ _ A). apply Plt_strict.
    - rewrite (Mem.nextblock_alloc _ _ _ _ _ A). apply Ple_succ.
    - exact F.
  Qed.

  Lemma af_V : forall m m0 b m' st, Mem.alloc m 0 4 = (m0, b) -> Mem.free m0 b 0 4 = Some m' ->
    BhvStep.vmc G bcc pool oc m st -> BhvStep.vmc G bcc pool oc m' st.
  Proof.
    intros m m0 b0 m' st A F ((b & Hb & L) & L2 & K).
    pose proof (af_unch m m0 b0 m' A F (fun _ _ => True)) as U.
    assert (Lb : forall z, Mem.load Mint32 m' bcc z = Mem.load Mint32 m bcc z).
    { intros z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (BhvStep.valid_of_load _ _ _ _ _ L)). intros; exact I. }
    assert (Lp : forall z, Mem.load Mint32 m' pool z = Mem.load Mint32 m pool z).
    { intros z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (BhvStep.valid_of_load _ _ _ _ _ L2)). intros; exact I. }
    split; [ exists b; rewrite Lb; exact (conj Hb L) | split; [ rewrite Lp; exact L2 | ] ].
    intros n f Hn. rewrite Lp. exact (K n f Hn).
  Qed.

  (* THE SITES: bhvMario words 7 and 11 *)
  Theorem done_keep : BhvStep.native_res_on lp pool oc bcc INV Qk NativeSweep.done_sites.
  Proof.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ Hw Ho Ha _ Hs Hff Hev.
    unfold BhvStep.nsite_in, NativeSweep.done_sites in Hn. cbn [existsb] in Hn.
    rewrite orb_false_r in Hn. apply orb_true_iff in Hn as [Hn | Hn];
      apply andb_prop in Hn as [Hn Hf]; apply andb_prop in Hn as [Hs0 _];
      apply Pos.eqb_eq in Hs0; apply Pos.eqb_eq in Hf; subst fid;
      assert (Es : v_s st = OW.MARIOS) by exact (eq_sym Hs0).
    - (* word 7: try_print_debug_mario_level_info *)
      rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_debug lp H12) dm_tpl bfn fd Hs Hff) in Hev.
      rewrite (tpl_id G m [] t m1 vres (page_pin st m Es HQ HI) Hev).
      split; [ intros l st' Hl Hin; exact (inv_mario_succ st l st' m Hst Es HQ Hl Hin HI) | exact HV ].
    - (* word 11: try_do_mario_debug_object_spawn *)
      rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_debug lp H12) dm_sp bfn fd Hs Hff) in Hev.
      destruct (sp_af G m [] t m1 vres (page_pin st m Es HQ HI) Hev) as (m0 & b & A & F).
      pose proof (ObjInv.inv_frame lp bm bc0 oc0 SafeB go pool oc bcc Hbcc Hpool Hpg Hbg st0 nb0 X st m m1 HI
                    (af_pfrn m m0 b m1 A F)) as HI1.
      split; [ intros l st' Hl Hin; exact (inv_mario_succ st l st' m1 Hst Es HQ Hl Hin HI1) | exact (af_V m m0 b m1 st A F HV) ].
  Qed.
End ND.
