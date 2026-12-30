(* TurnWalk.v -- a whole cur_obj_update of a box or a lid (ring 9) keeps the objects phase's invariant and TurnRow.turn_ter's bookkeeping, *)
(* from what its natives do: any invariant IST of the script's words that says where the object stands goes beside a ghost with the          *)
(* invariant (JT), and the natives (Hnat) may use both.  *)
(*   jt_pfr   the ghost through the script engine's own cells     *)
(*   jt_eff   so through every command of the script but the natives' calls *)
(*   jt_st    through a store in the slot that the ghost's invariant takes (ObjStep's *_g) *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjExit ObjFamily ObjLoop ObjPhase PreKeep PostKeep PostWalk PollKeep BhvStep ClearKeep StepFree SlotHole SlotUpd SlotMore FpuFloor NvTab SurfXf EnvSwap BlindKeep MarioCouV CtrCall.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables bco pool bcc la : block.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation scr := (BhvStep.scr_b lp).
Variables (m0 : mem) (hd : val) (st0 : vst) (S0 : ident).
Hypothesis HS : S0 = OW.LIDS \/ S0 = OW.BOXS.
(* "In st0 vm_tab" is a premise of the lemmas, not a Hypothesis: docs/coq-traps.md *)
Hypothesis E0 : v_s st0 = S0.
Notation XF := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0)).
Notation X := (XF hd pool k0).
Notation GP := (ObjRows.GP lp bm bc oc0 SafeB pool oo st0 X).
Notation nb0 := (Mem.nextblock m0).
Definition JT (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ exists g, GP g /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.

Lemma xs : ObjStep.xf_st lp bm bc oc0 SafeB XF.
Proof using Type. apply ObjStep.xn_st. apply ObjStep.xt_st. Qed.
Lemma xr : ObjStep.xf_ring lp XF.
Proof using Type. apply ObjStep.xn_ring. apply ObjStep.xt_ring. Qed.
Lemma scr_s : forall b, scr b -> SafeB b.
Proof using Hsyms. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Lemma sne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using Type. intros i j x y A B N ->. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in N. discriminate N. Qed.
Lemma ncp : bcc <> pool. Proof using Hp Hcc. exact (sne _ _ _ _ Hcc Hp eq_refl). Qed.
Lemma s0n : S0 <> OW.CANS /\ S0 <> OW.MARIOS /\ S0 <> OW.WSPL /\ ~ In S0 OW.sink_ids.
Proof using HS E0. destruct HS as [-> | ->]; (split; [ discriminate | split; [ discriminate | split; [ discriminate | apply ObjFamily.nsink_b; vm_compute; reflexivity ] ] ]). Qed.
Lemma fam : forall st, v_s st = S0 -> ObjFamily.Qfam (v_s st0) st.
Proof using HS E0.
  intros st E. rewrite E0. unfold ObjFamily.Qfam. rewrite E. split; [ reflexivity | split; [ | split; [ | exact (proj2 (proj2 (proj2 s0n))) ] ] ].
  - assert (B : existsb (Pos.eqb S0) OW.live_bhvs = true) by (destruct HS as [-> | ->]; vm_compute; reflexivity).
    apply existsb_exists in B as (x & I & Q). apply Pos.eqb_eq in Q. rewrite Q. exact I.
  - intros N. exact N.
Qed.
Lemma nwp : forall st, v_s st = S0 -> ~ ObjInv.Wp st.
Proof using HS E0. intros st E (Y & _). rewrite E in Y. destruct HS as [K | K]; rewrite K in Y; discriminate Y. Qed.
Lemma gp_v : forall g, GP g -> Mem.valid_block g pool.
Proof using HS E0 Hp. intros g (H & _). exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ H Hp). Qed.

(* ---- the ghost through the script's words ---- *)
Lemma jt_pfr : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> JT m -> JT m'.
Proof using HS E0 Hco Hp Hcc.
  intros m m' (U & NV) (L & C & g & HG & Lg & Ug & Ng). pose proof (Mem.unchanged_on_nextblock _ _ _ U) as N. split; [ exact (Ple_trans _ _ _ L N) | split ].
  - unfold BhvStep.cur in *. rewrite <- C. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    + pose proof (Mem.load_valid_access _ _ _ _ _ C) as (P & _). exact (Mem.perm_valid_block _ _ _ _ _ (P 0 ltac:(cbn [size_chunk]; lia))).
    + intros i _. split; [ exact (sne _ _ _ _ Hco Hcc eq_refl) | intros (E & _); exact (sne _ _ _ _ Hco Hp eq_refl E) ].
  - exists g. split; [ exact HG | split; [ exact Lg | split; [ exact (Mem.unchanged_on_trans _ _ _ _ Ug U) | exact (BhvStep.nvB_trans _ _ _ _ Ng NV (Mem.unchanged_on_nextblock _ _ _ Ug)) ] ] ].
Qed.
Lemma jt_st : forall m ch z v m1, (forall g g1, GP g -> Mem.unchanged_on Pfr g m -> Mem.store ch g pool z v = Some g1 -> GP g1) -> Mem.store ch m pool z v = Some m1 -> JT m -> JT m1.
Proof using HS E0 Hco Hp Hcc.
  intros m ch z v m1 K S (L & C & g & HG & Lg & U & NV). split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (sne _ _ _ _ Hco Hp eq_refl) ].
  - destruct (ObjRows.gr_store _ _ g m ch pool z v m1 U NV (gp_v g HG) S) as (g1 & Sg & U1 & NV1).
    exists g1. split; [ exact (K g g1 HG U Sg) | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact Lg | exact (conj U1 NV1) ] ].
Qed.
Lemma g_ld : forall g m ch z, GP g -> Mem.unchanged_on Pfr g m -> (forall i, z <= i < z + size_chunk ch -> ~ (oo + 460 <= i < oo + 502)) -> Mem.load ch m pool z = Mem.load ch g pool z.
Proof using HS E0 Hp Hcc.
  intros g m ch z H U D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (gp_v g H)). intros i Hi. specialize (D i Hi).
  split; [ exact (not_eq_sym ncp) | ]. intros (_ & Y). unfold OW.O_CMD, OW.O_STK in Y. lia.
Qed.
Lemma jt_eff : In st0 vm_tab -> forall st w m m1, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> (exists l st', succs st = Some l /\ In st' l) ->
  (Z.shiftr w 24 = 45 -> S0 = OW.LIDS -> (v_i st0 <= 4)%nat) -> Z.shiftr w 24 <> 12 -> SlotUpd.EFF lp pool k0 S0 (v_i st) w m m1 -> JT m -> JT m1.
Proof.
  intros I0 st w m m1 I E W (l & st' & Hs & Hin) H45 N12 Q J. pose proof W as W1. rewrite <- E in W1. pose proof (fam st E) as Fm.
  destruct Q as [(_ & ->) | [(O & old & L & S) | [(O & S) | [(O & ta & oa & bt & Hn & Sb & S) | [(O & f1 & f2 & f3 & a1 & a2 & L1 & S1 & L2 & S2 & L3 & S3) | (O & _)]]]]]; [ exact J | | | | | destruct (N12 O) ].
  - refine (jt_st _ _ _ _ _ _ S J). intros g g1 HG U Sg.
    refine (ObjStep.ori_g lp bm Hbm bc oc0 SafeB Hbc XF xs pool hd k0 st0 Hp Hk0 I0 g st w old g1 HG I Fm W1 O _ Sg).
    rewrite <- L. symmetry. apply (g_ld g m _ _ HG U).
    pose proof (ObjRows.fld2 st w I W1 ltac:(rewrite O; reflexivity) oo Mint32 ltac:(cbn [size_chunk]; lia)) as D.
    intros i Hi Y. unfold OW.O_CMD, OW.O_STK in D. lia.
  - refine (jt_st _ _ _ _ _ _ S J). intros g g1 HG U Sg.
    exact (ObjStep.setf_g lp bm Hbm bc oc0 SafeB Hbc XF xs pool hd k0 st0 Hp Hk0 I0 g st w g1 HG I Fm W1 O Sg).
  - refine (jt_st _ _ _ _ _ _ S J). intros g g1 HG U Sg. rewrite <- E in Hn.
    exact (ObjStep.lcd_g lp H12 bm Hbm bc oc0 SafeB Hbc scr_s XF xs pool hd k0 st0 Hp Hk0 I0 g st w ta oa bt g1 HG I Fm W1 O Hn Sb Sg).
  - destruct J as (Ln & C & g & HG & Lg & U & NV). pose proof (gp_v g HG) as Vg.
    destruct (ObjRows.gr_store _ _ g m _ pool _ _ a1 U NV Vg S1) as (g1 & T1 & U1 & NV1).
    assert (V1 : Mem.valid_block g1 pool) by exact (Mem.store_valid_block_1 _ _ _ _ _ _ T1 _ Vg).
    destruct (ObjRows.gr_store _ _ g1 a1 _ pool _ _ a2 U1 NV1 V1 S2) as (g2 & T2 & U2 & NV2).
    assert (V2 : Mem.valid_block g2 pool) by exact (Mem.store_valid_block_1 _ _ _ _ _ _ T2 _ V1).
    destruct (ObjRows.gr_store _ _ g2 a2 _ pool _ _ m1 U2 NV2 V2 S3) as (g3 & T3 & U3 & NV3).
    assert (LD : forall a b d, Mem.unchanged_on Pfr a b -> Mem.valid_block a pool -> 160 <= d < 172 -> Mem.load Mfloat32 b pool (oo + d) = Mem.load Mfloat32 a pool (oo + d)).
    { intros a b d Ub Va Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ub Va). intros i Hi. cbn [size_chunk] in Hi.
      split; [ exact (not_eq_sym ncp) | intros (_ & Y); unfold OW.O_CMD, OW.O_STK in Y; lia ]. }
    rewrite (LD g m 160 U Vg ltac:(lia)) in L1. rewrite (LD g1 a1 164 U1 V1 ltac:(lia)) in L2. rewrite (LD g2 a2 168 U2 V2 ltac:(lia)) in L3.
    assert (HG3 : GP g3).
    { refine (ObjStep.home_g lp bm Hbm bc oc0 SafeB Hbc XF xs pool hd k0 st0 Hp Hk0 I0 _ _ g st w f1 f2 f3 g1 g2 g3 HG I Fm W1 O _ _ _ _ _ _ l st' Hs Hin).
      - rewrite E0. exact (proj1 s0n).
      - intros K. rewrite E0 in K. exact (H45 O K).
      - replace (oo + 136 + 4 * 6) with (oo + 160) by lia. exact L1.
      - replace (oo + 136 + 4 * 55) with (oo + 356) by lia. exact T1.
      - replace (oo + 136 + 4 * 7) with (oo + 164) by lia. exact L2.
      - replace (oo + 136 + 4 * 56) with (oo + 360) by lia. exact T2.
      - replace (oo + 136 + 4 * 8) with (oo + 168) by lia. exact L3.
      - replace (oo + 136 + 4 * 57) with (oo + 364) by lia. exact T3. }
    split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S3), (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S1); exact Ln | split ].
    + unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S3), (Mem.load_store_other _ _ _ _ _ _ S2), (Mem.load_store_other _ _ _ _ _ _ S1);
        [ exact C | left; exact (sne _ _ _ _ Hco Hp eq_refl) .. ].
    + exists g3. split; [ exact HG3 | split; [ | exact (conj U3 NV3) ] ].
      rewrite (Mem.nextblock_store _ _ _ _ _ _ T3), (Mem.nextblock_store _ _ _ _ _ _ T2), (Mem.nextblock_store _ _ _ _ _ _ T1). exact Lg.
Qed.
End S.
