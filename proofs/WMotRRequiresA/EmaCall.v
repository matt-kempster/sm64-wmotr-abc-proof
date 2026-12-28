(* ======================================================================= *)
(* EmaCall.v -- the memory bhv_mario_update is called in keeps what the     *)
(* frame theorem of execute_mario_action asks (HeightFrame.Hframe_keeps_MF):*)
(* mem_ok, phiw, a_down = false, coll_slots.                                *)
(*   GH m0 m    a ghost g with the objects phase's Pobjc, off which m has    *)
(*              only the script VM's own cells (BhvStep.Pfr) and values      *)
(*              (nvB).  (Pobjc m itself is false in the first frame: his     *)
(*              command pointer is still the old one while the stack grew.)  *)
(*   gh_pre     cur_obj_update's prologue (SlotMore.PRE)                    *)
(*   gh_cu      a handler's own words   gh_ini  SET_INT / OR_INT            *)
(*   gh_hb      SET_HITBOX(37, 160)     gh_call what the call asks          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjExit ObjFamily NewKeep PreKeep PollKeep BhvStep ClearKeep FfWorld CollSlots CollWalk RenderKeep SlotUpd SlotMore FpuFloor NvTab.
From SM64.Proofs.WMotRRequiresA Require MarioCou.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := behavior_script.
Set Default Timeout 60.
Local Existing Instance ClearKeep.pf_off.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

Section EC.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hscr : forall b, BhvStep.scr_b lp b -> SafeB b.
Hypothesis Hgsv : forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
Variables (pool bcc : block) (k0 : Z).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation Pc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Notation MAR := OW.MARIOS.

(* his slot is listed *)
Definition XK (_ : val) (pool : block) (k : Z) (m : mem) : Prop :=
  forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k (concat rs).
Lemma xk_ring : ObjStep.xf_ring lp XK.
Proof. intros p hd k g _ _ X la rs S R. exact (X la rs S R). Qed.
Lemma xk_st : ObjStep.xf_st lp bm bc oc0 SafeB XK.
Proof. intros p hd k m m1 _ _ _ Er _ _ _ X la rs S R. apply (X la rs S). rewrite <- (Er la S). exact R. Qed.

Variables (st0 : vst) (m0 : mem).
Hypothesis E0 : v_s st0 = MAR.
(* st0 is reachable: a premise of the lemmas (docs/coq-traps.md, vm_tab) *)
Notation GP := (ObjRows.GP lp bm bc oc0 SafeB pool oo st0 (XK Vundef pool k0)).
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation scr := (BhvStep.scr_b lp).
Definition GRm (g m : mem) : Prop := Ple (Mem.nextblock g) (Mem.nextblock m0) /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB scr g m.
Definition GH (m : mem) : Prop := exists g, GRm g m /\ GP g.

Lemma gp_v : forall g, Pc g -> Mem.valid_block g pool.
Proof. intros g H. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ H Hp). Qed.
Lemma ne_cp : bcc <> pool.
Proof. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp Hcc) as E. discriminate E. Qed.

Lemma gh_pre : In st0 vm_tab -> forall m, Pc m0 -> BhvStep.Vo lp pool oo m0 st0 -> XK Vundef pool k0 m0 -> SlotMore.PRE lp pool bcc k0 m0 m -> GH m.
Proof.
  intros I0 m H V X (g1 & W & C). exists g1. split; [ exact W | ].
  assert (Rn : OW.runs G pool m0 k0 MAR = true) by exact (proj2 (ObjStep.runs_Vo lp pool k0 m0 st0 MAR V) E0).
  assert (KT : OW.can_traj G pool m0 k0 -> OW.can_traj G pool g1 k0).
  { intros _ b o Sb Lc. exfalso. rewrite (PreKeep.h_cmd pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C k0) in Lc.
    unfold OW.runs in Rn. rewrite Lc in Rn. unfold OW.sym_is in Rn. destruct (Genv.find_symbol G MAR) as [bM|] eqn:SM; [ | discriminate Rn ].
    apply Pos.eqb_eq in Rn. subst b. pose proof (Genv.genv_vars_inj G _ _ SM Sb) as E. vm_compute in E. discriminate E. }
  assert (KF : SlotHole.fb0 g1 pool oo = SlotHole.fb0 m0 pool oo).
  { unfold SlotHole.fb0. rewrite (PreKeep.h_ld pool k0 PH NoP m0 g1 C); [ reflexivity | ].
    intros _ i Hi. unfold PreKeep.PreHole, OW.O_FLAGS in *. cbn [size_chunk] in Hi. lia. }
  assert (HF : OW.flg_at G pool m0 k0 -> OW.flg_at G pool g1 k0).
  { apply (PreKeep.h_flg lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C). unfold PreKeep.PreHole; intros; lia. }
  assert (HTm : OW.runs G pool m0 k0 OW.WSPL = true ->
    Mem.load Mint32 g1 pool (oo + OW.O_TIMER) = Mem.load Mint32 m0 pool (oo + OW.O_TIMER)).
  { intros R. exfalso. pose proof (proj1 (ObjStep.runs_Vo lp pool k0 m0 st0 OW.WSPL V) R) as E. rewrite E0 in E. vm_compute in E. discriminate E. }
  assert (P1 : Pc g1).
  { apply (PreKeep.hole_pc lp H12 bm Hbm bc oc0 SafeB Hbc pool k0 Hp Hk0 PH NoP PreKeep.ph_B PreKeep.ph_R PreKeep.ph_S m0 g1 C H (fun la rs => X la rs) KT HF HTm KF).
    - intros gmo _ _ i Hi. unfold PreKeep.PreHole. lia.
    - intros b F. destruct F.
    - intros gp _ _ b F. destruct F. }
  split; [ exact P1 | split ].
  - exact (PreKeep.h_vo lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C st0 (PollKeep.vm_depth st0 I0) V).
  - intros la rs S R. apply (X la rs S). rewrite <- (PreKeep.h_rings lp pool k0 Hp PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C la S). exact R.
Qed.

Lemma gh_0 : Pc m0 -> BhvStep.Vo lp pool oo m0 st0 -> XK Vundef pool k0 m0 -> GH m0.
Proof.
  intros H V X. exists m0. split; [ | exact (conj H (conj V X)) ].
  split; [ apply Ple_refl | split; [ apply Mem.unchanged_on_refl | apply BhvStep.nvB_refl ] ].
Qed.
Lemma gh_cu : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> GH m -> GH m'.
Proof.
  intros m m' F (g & (N & U & NV) & H). apply ObjInv.pfk_r in F as (U1 & N1). exists g. split; [ | exact H ].
  split; [ exact N | split; [ exact (Mem.unchanged_on_trans _ _ _ _ U U1) | ] ].
  exact (BhvStep.nvB_trans _ _ _ _ NV N1 (Mem.unchanged_on_nextblock _ _ _ U)).
Qed.

(* the same store on the ghost *)
Lemma gh_st : forall g m ch z v m1, GRm g m -> Pc g -> Mem.store ch m pool z v = Some m1 -> exists g1, Mem.store ch g pool z v = Some g1 /\ GRm g1 m1.
Proof.
  intros g m ch z v m1 (N & U & NV) H S. destruct (ObjRows.gr_store _ _ g m ch pool z v m1 U NV (gp_v g H) S) as (g1 & Sg & U1 & NV1).
  exists g1. split; [ exact Sg | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact N | exact (conj U1 NV1) ] ].
Qed.
Lemma fam : forall st, In st vm_tab -> v_s st = MAR -> ObjFamily.Qfam (v_s st0) st.
Proof. intros st I E. clear I. rewrite E0. unfold ObjFamily.Qfam. rewrite E. split; [ reflexivity | split; [ vm_compute; tauto | split; [ intros _; reflexivity | apply ObjFamily.nsink_b; vm_compute; reflexivity ] ] ]. Qed.
Lemma nwp : forall st, v_s st = MAR -> ~ ObjInv.Wp st.
Proof. intros st E (X & _). rewrite E in X. discriminate X. Qed.

Lemma gh_ini : In st0 vm_tab -> forall st w m m1, In st vm_tab -> v_s st = MAR -> word_at MAR (v_i st) = Some w -> MarioCou.ISTO pool k0 st w m m1 -> GH m -> GH m1.
Proof.
  intros I0 st w m m1 I E W Q (g & R & H). pose proof W as W1. rewrite <- E in W1. pose proof (fam st I E) as Fm. pose proof (nwp st E) as Nw.
  destruct Q as [(O & S) | (O & old & L & S)].
  - destruct (gh_st g m _ _ _ m1 R (proj1 H) S) as (g1 & Sg & R1). exists g1. split; [ exact R1 | ].
    exact (proj2 (ObjStep.set_g lp bm Hbm bc oc0 SafeB Hbc XK xk_st pool Vundef k0 st0 Hp Hk0 I0
      (ObjStep.set42_g lp bm Hbm bc oc0 SafeB Hbc XK xk_st xk_ring pool Vundef k0 st0 Hp Hk0 I0) g st w g1 (conj Nw H) I Fm W1 O Sg)).
  - destruct (gh_st g m _ _ _ m1 R (proj1 H) S) as (g1 & Sg & R1). exists g1. split; [ exact R1 | ].
    refine (ObjStep.ori_g lp bm Hbm bc oc0 SafeB Hbc XK xk_st pool Vundef k0 st0 Hp Hk0 I0 g st w old g1 H I Fm W1 O _ Sg).
    rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 (proj2 R)) (gp_v g (proj1 H))).
    pose proof (ObjRows.fld2 st w I W1 ltac:(rewrite O; reflexivity) oo Mint32 ltac:(cbn [size_chunk]; lia)) as D.
    intros i Hi. split; [ exact (not_eq_sym ne_cp) | intros (_ & X); lia ].
Qed.

Lemma gh_hb : In st0 vm_tab -> forall m m1 m2, Mem.store Mfloat32 m pool (oo + 504) MarioCou.F37 = Some m1 -> Mem.store Mfloat32 m1 pool (oo + 508) MarioCou.F160 = Some m2 -> GH m -> GH m2.
Proof.
  intros I0 m m1 m2 S1 S2 (g & R & H). destruct (gh_st g m _ _ _ m1 R (proj1 H) S1) as (g1 & Sg1 & R1).
  assert (H1 : GP g1).
  { refine (ObjStep.hbm_gp lp bm Hbm bc oc0 SafeB Hbc XK xk_st xk_ring pool Vundef k0 st0 g g1 Mfloat32 _ _ Hp Hk0 I0 E0 eq_refl _ (or_introl eq_refl) H Sg1). exact I. }
  destruct (gh_st g1 m1 _ _ _ m2 R1 (proj1 H1) S2) as (g2 & Sg2 & R2). exists g2. split; [ exact R2 | ].
  refine (ObjStep.hbm_gp lp bm Hbm bc oc0 SafeB Hbc XK xk_st xk_ring pool Vundef k0 st0 g1 g2 Mfloat32 _ _ Hp Hk0 I0 E0 eq_refl _ (or_intror (conj eq_refl (conj eq_refl _))) H1 Sg2); [ exact I | exact ObjStep.f160 ].
Qed.

Theorem gh_call : forall m, GH m -> mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m /\ RenderKeep.phiw lp bm m /\ a_down_real bm m = false /\ CollSlots.coll_slots bm m.
Proof.
  intros m (g & (_ & U & NV) & (H & _)). pose proof (ObjStep.pc_of_P lp bm bc oc0 SafeB g H) as HP. pose proof HP as (_ & Hphi & _).
  pose proof Hphi as (_ & _ & _ & Hf & _). pose proof Hf as (_ & (d & FWF) & _).
  pose proof (ObjExit.CLm lp g m NV (FfWorld.fw_gp d) (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF)) as Cl.
  pose proof (ObjExit.cut_unch _ _ (Mem.unchanged_on_nextblock _ _ _ U)) as Uc.
  split; [ | split; [ | split ] ].
  - exact (NewKeep.blind_mem_ok lp bm Hbm bc oc0 SafeB Hbc (FfWorld.fw_gp d) _ m Cl (FfWorld.ff_HS _ _ _ _ FWF) Uc (ObjExit.ok2 lp bm Hbm bc oc0 SafeB Hbc pool bcc k0 Hp Hcc Hscr g m HP U NV)).
  - exact (NewKeep.blind_phiw lp bm Hbm SafeB (FfWorld.fw_gp d) _ m Cl (FfWorld.ff_HS _ _ _ _ FWF) Uc (ObjExit.phi2 lp bm Hbm bc oc0 SafeB pool bcc k0 Hp Hcc g m HP U NV)).
  - exact (NewKeep.blind_ad lp bm Hbm (FfWorld.fw_gp d) _ m Cl (FfWorld.ff_HS _ _ _ _ FWF) Uc (ObjExit.ad2 lp bm Hbm bc oc0 SafeB Hbc pool bcc k0 Hp Hcc g m HP U)).
  - pose proof HP as (_ & _ & _ & _ & OW0). refine (CollSlots.coll_slots_ext bm g m _ _ (CollWalk.coll_slots_obj_w G bm g OW0)).
    + assert (Nb : bm <> bcc /\ bm <> pool) by (split; intros X; [ rewrite X in Hbm; pose proof (Genv.genv_vars_inj G _ _ Hbm Hcc) as Y | rewrite X in Hbm; pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as Y ]; discriminate Y).
      intros o _. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ H Hbm) | ].
      intros i _. split; [ exact (proj1 Nb) | intros (X & _); exact (proj2 Nb X) ].
    + destruct (CollWalk.coll_slots_obj_w G bm g OW0) as (Ms & _). intros mb mo i L Hi. destruct (Ms mb mo L) as ((k & Rk & ->) & _).
      destruct OW0 as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & _ & _ & _ & _ & _ & _ & W).
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & _ & _ & Lm & _). rewrite Hp in S1. injection S1 as <-.
      change MARIOOBJ_OFF with 136 in *. rewrite L in Lm. unfold OW.slot_v in Lm. injection Lm as -> _.
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (gp_v g H)). intros j Hj. split; [ exact (not_eq_sym ne_cp) | ]. intros (_ & X).
      cbn [size_chunk] in Hj. unfold CollSlots.SLOTS, OBJ_SPAN, COLL_OFF, OW.O_CMD, OW.O_STK, OW.OSZ, OW.NSLOT in *.
      rewrite Ptrofs.unsigned_repr in Hj by (change Ptrofs.max_unsigned with 4294967295; lia).
      assert (k < k0 \/ k = k0 \/ k0 < k) by lia. nia.
Qed.
End EC.
