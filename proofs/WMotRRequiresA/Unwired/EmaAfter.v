(* ======================================================================= *)
(* EmaAfter.v -- what his turn needs after execute_mario_action (m to m'),   *)
(* beside EmaAll.ema_HM (hold, more, low_y), from the same premises:         *)
(*   af_v    the view after: wfree, nod0, lead (MarioEnd.EMB's eb_vw; not    *)
(*           weq, which is FALSE there), and the lids of before (for eb_s1)  *)
(*   af_ev   MarioRaw.EV: the view the copy will give (cop) is inside the    *)
(*           box, his y is an ordinary one, no wall is at the entry (eb_ev)  *)
(* Three cases: no lid of an unlocked level; he talks (EmaTalk.talk_closed:  *)
(* he stands still); the lids are gone (EmaEntry.entry_drop: only his y      *)
(* moves).                                                                  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario camera object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require MarioModel.MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FfWorld CollSlots SurfFloat SurfXf.
From SM64.Proofs.WMotRRequiresA Require InteractFoot MpiRows MpiWall MpiSplit AudioInv NaSplit MarioFoot FpuFloor ExtInert FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore HoldKeep MarioHold StepCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls GeoStay MpiStay EmaDisp EmaHand EmaChain TalkPush TalkText MarioEma TalkStart EmaQuiet.
From SM64.Proofs.WMotRRequiresA Require HoldFrame BuddyFit.
From SM64.Proofs.WMotRRequiresA.Unwired Require EmaTalk EmaEntry EmaDlg SpawnRun.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
From SM64.Proofs.WMotRRequiresA Require SavePin BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require TalkTouch.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioStage MarioRaw EmaAll.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Transparent Archi.ptr64.
Local Opaque CM.load.
Module MF := MarioFoot.
Module HF := HoldFrame.
Module MS := MarioStage.
Set Default Timeout 120.

Lemma talk_st : forall v, talk v = true -> (v_act v = A_WAIT \/ v_act v = A_READ /\ v_st v <= 8) /\ near (v_sx v) (v_sz v) = true /\ near (v_ox v) (v_oz v) = true.
Proof.
  intros v T. unfold talk in T. apply andb_prop in T as (T & O). apply andb_prop in T as (A & S). split; [ | exact (conj S O) ].
  apply orb_prop in A as [A | A]; [ left; exact (proj1 (Z.eqb_eq _ _) A) | right ]. apply andb_prop in A as (A & L). split; [ exact (proj1 (Z.eqb_eq _ _) A) | exact (proj1 (Z.leb_le _ _) L) ].
Qed.
Lemma talk_dlg : forall v, talk v = true -> is_dlg (v_act v).
Proof. intros v T. destruct (talk_st v T) as ([A | (A & _)] & _); [ left | right ]; exact A. Qed.
Lemma talk_ent : forall v, is_dlg (v_act v) -> entry v = false.
Proof. intros v T. unfold entry. destruct T as [E | E]; rewrite E; reflexivity. Qed.
Lemma ent_act : forall v, entry v = true -> v_act v = 6450.
Proof. intros v E. unfold entry in E. apply andb_prop in E as (E & _). apply andb_prop in E as (E & _). exact (proj1 (Z.eqb_eq _ _) E). Qed.

Section AFTER.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 ge).
Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF (call_gate bm SafeB) (reached_v2 lp).
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
Hypothesis HnsBM : ~ SafeB bm.
Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.
Hypothesis Hrc : seg_call_rows_fr lp bm MWF.
Hypothesis Hrr : slot_rows lp bm MWF.
Hypothesis Hra : seg_any_rows lp bm MWF.
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.

Record AFT (m m' : mem) (v w : view) : Prop := {
  af_u : v_unl w = v_unl v;
  af_l : v_lids w = v_lids v;
  af_v : MarioRaw.wfree w && HF.nod0 w && HF.lead w = true;
  af_ev : MarioRaw.EV lp m' }.

(* no lid of an unlocked level, or he talks, or the entry *)
Lemma cases : forall v, (v_unl v = true /\ v_lids v <> []) \/ (forall P : Prop, v_unl v = true -> v_lids v <> [] -> P).
Proof using Type.
  intros v. destruct (v_unl v) eqn:Un; [ | right; intros P X; discriminate X ].
  destruct (v_lids v) as [ | l ls]; [ right; intros P _ X; destruct (X eq_refl) | left; split; [ reflexivity | discriminate ] ].
Qed.

Theorem ema_after : forall c m m' km v, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  hold ge m -> more ge m -> rd_view ge m = Some v -> apart ge m ->
  HF.gent v = true -> HF.nod0 v = true -> HF.lead v = true -> HF.weq v = true -> SavePin.low_y SavePin.Y_ENT ge m -> BuddyGeo.etop ge m ->
  contact_near ge m v -> bud_rad v -> bud_y ge m -> text_bud ge m ->
  0 <= km < OW.NSLOT -> gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) -> MF.MFw ge bm m m' -> ffw ge bm m' ->
  (exists a st sx sz ox oz tm, his ge m' a st sx sz ox oz tm) ->
  (exists y, Mem.load Mfloat32 m' bm M_PY = Some (Vsingle y)) ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr ->
  exists w, rd_view ge m' = Some w /\ AFT m m' v w.
Proof using All.
  intros c m m' km v Hb HF0 Hsl H M R A Gt N0 LD Wq LY ET CN RA BY TB Rk Gm Mo F W HS (y & Ly) vargs t vr Hev.
  destruct (EmaAll.ema_HM lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl Hdma Hsq Hsqf
    c m m' km v Hb HF0 Hsl H M R A Gt N0 Wq LY ET CN RA BY TB Rk Gm Mo F W HS vargs t vr Hev) as ((H' & M') & LY').
  destruct HS as (a & st & sx & sz & ox & oz & tm & S).
  pose proof (proj2 Hsl) as U. pose proof (HoldKeep.mf_hk0 ge bm m m' km F U Rk Gm Mo) as K.
  pose proof M' as (w & p1 & l1 & b1 & Rw & _ & _ & _ & _ & (_ & WO & _) & HY & _ & DL).
  destruct (EmaEntry.ul_same lp m m' v w K A R Rw) as (Eu & El).
  (* the view after, field by field *)
  destruct (EmaTalk.view_cells _ _ _ Rw) as [Ca Cst Cx Cz (b & o & Co & Cox & Coz) Ct _].
  assert (E : a = v_act w /\ st = v_st w /\ sx = v_sx w /\ sz = v_sz w /\ ox = v_ox w /\ oz = v_oz w).
  { destruct S as [Sa Sst Sx Sz (b' & o' & So & Sox & Soz) _]. rewrite Co in So. injection So as <- <-.
    rewrite Ca in Sa. rewrite Cst in Sst. rewrite Cx in Sx. rewrite Cz in Sz. rewrite Cox in Sox. rewrite Coz in Soz.
    repeat split; congruence. }
  destruct E as (-> & -> & -> & -> & -> & ->).
  assert (TK : talk v = true -> MarioEma.run_talk ge m m' v (v_act w) (v_st w) (v_sx w) (v_sz w) (v_ox w) (v_oz w) tm) by (intros T; eapply EmaTalk.talk_closed with (km := km); eassumption).
  (* he talks on *)
  assert (TT : talk v = true -> talk w = true).
  { intros T. destruct (TK T) as [T1 T2 T3 T4 _ _ _ _]. destruct (talk_st v T) as (B & _). unfold talk. rewrite T3, T4, T1.
    destruct B as [B | (B & L)]; [ rewrite B; reflexivity | ]. rewrite (T2 B), B.
    replace ((if v_st v =? 8 then 8 else v_st v + 1) <=? 8) with true; [ reflexivity | ]. symmetry. apply Z.leb_le. destruct (v_st v =? 8) eqn:E8; [ lia | apply Z.eqb_neq in E8; lia ]. }
  (* the lids are gone: he is where he was *)
  assert (EN : v_unl v = true -> v_lids v <> [] -> talk v = false -> (forall l, In l (v_lids v) -> gone l = true) /\ v_sx w = fi (-67) /\ v_ox w = v_ox v /\ v_oz w = v_oz v /\ entry v = true).
  { intros Un NL T. destruct (EmaEntry.stage_entry v (HoldKeep.hold_v ge m v H R) Gt N0 Wq T Un NL) as (Gn & _ & Env & Ex & _). split; [ exact Gn | ].
    destruct (EmaEntry.entry_drop lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl Hdma
      c m m' km v Hb HF0 Hsl H M R T Un NL Gt N0 Wq LY ET Rk Gm Mo F vargs t vr Hev) as (_ & D & _).
    destruct (EmaTalk.view_cells _ _ _ R) as [_ _ Vx _ (b1' & o1 & Vo & Vox & Voz) _ _].
    pose proof (EmaEntry.mobj_eq lp bm m m' F) as Mb. rewrite Co, Vo in Mb. injection Mb as -> ->. rewrite Vo in Gm. symmetry in Gm. change MARIOOBJ_OFF with 136 in Gm.
    rewrite CM.load_eq in Vox, Voz, Cox, Coz. change O_POSX with 160 in Vox, Cox. change O_POSZ with 168 in Voz, Coz.
    rewrite (EmaEntry.dr_ob _ _ _ _ D _ _ 160 Gm (or_introl eq_refl)), Vox in Cox. rewrite (EmaEntry.dr_ob _ _ _ _ D _ _ 168 Gm (or_intror eq_refl)), Voz in Coz.
    injection Cox as Cox. injection Coz as Coz. split; [ | exact (conj (eq_sym Cox) (conj (eq_sym Coz) Env)) ].
    unfold gl in Vx, Cx. rewrite Hbm in Vx, Cx. rewrite CM.load_eq in Vx, Cx.
    change M_PX with 60 in Vx, Cx. rewrite (EmaEntry.dr_x _ _ _ _ D), Vx, Ex in Cx. injection Cx as Cx. symmetry. exact Cx. }
  exists w. split; [ exact Rw | ]. split; [ exact Eu | exact El | | ].
  - unfold MarioRaw.wfree. cbn [andb]. unfold HF.nod0, HF.lead. rewrite Eu, El.
    destruct (cases v) as [(Un & NL) | Q]; [ | destruct (v_unl v); [ | reflexivity ]; destruct (v_lids v); [ reflexivity | exact (Q _ eq_refl ltac:(discriminate)) ] ].
    rewrite Un. cbn [negb orb]. destruct (talk v) eqn:T.
    + pose proof (talk_ent w (talk_dlg w (TT eq_refl))) as Ew. pose proof (TK eq_refl) as [_ _ _ _ _ CS IS _].
      apply andb_true_intro. split.
      * apply forallb_forall. intros l _. unfold d0. rewrite Ew. rewrite !andb_false_r. reflexivity.
      * assert (HK1 : HK ge m m') by (split; [ exact K | intros pool mo k Ms Hk Ne Ru _; exact (IS pool mo k Ms Hk Ne Ru) ]).
        pose proof (hk_view ge m m' HK1 A v _ _ _ _ _ _ tm CS R S) as Rn. rewrite Rw in Rn. injection Rn as Rn.
        assert (Cc : v_cut w = v_cut v /\ v_ctm w = v_ctm v) by (rewrite Rn; split; reflexivity). destruct Cc as (C1 & C2).
        pose proof LD as L0. unfold HF.lead in L0. rewrite Un in L0. cbn [negb orb] in L0.
        rewrite forallb_forall in L0 |- *. intros l I. specialize (L0 l I). unfold HF.lag in *. rewrite C1, C2. exact L0.
    + destruct (EN Un NL eq_refl) as (Gn & _). apply andb_true_intro. split; apply forallb_forall; intros l I; pose proof (Gn l I) as G1; unfold gone in G1; apply andb_prop in G1 as (G1 & _); apply negb_true_iff in G1.
      * unfold d0. rewrite G1, andb_false_r. reflexivity.
      * unfold HF.lag. rewrite G1. reflexivity.
  - (* at the entry by his state's place: he was there *)
    assert (EE : v_unl w = true -> v_lids w <> [] -> v_act w = 6450 -> entry w = true).
  { intros Un NL Ac. rewrite Eu in Un. rewrite El in NL. destruct (talk v) eqn:T; [ exfalso; pose proof (talk_dlg w (TT eq_refl)) as [X | X]; rewrite X in Ac; discriminate Ac | ].
    destruct (EN Un NL eq_refl) as (_ & _ & Ox & Oz & En).
    unfold entry in En |- *. rewrite Ox, Oz, Ac. apply andb_prop in En as (En & E3). apply andb_prop in En as (_ & E2). rewrite E2, E3. reflexivity. }
    split.
    + intros w2 R2. rewrite Rw in R2. injection R2 as <-.
      split; [ | split ].
      * intros Un NL T. rewrite Eu in Un. rewrite El in NL. destruct (talk v) eqn:Tv; [ rewrite (TT eq_refl) in T; discriminate T | ].
        rewrite (proj1 (proj2 (EN Un NL eq_refl))). vm_compute. reflexivity.
      * intros [T | (Un & NL & En)].
        -- exact (proj2 (proj2 (proj2 (DL (talk_dlg (MS.cop w) T))))).
        -- apply HY. right. split; [ exact Un | split; [ exact NL | exact (EE Un NL (ent_act _ En)) ] ].
      * intros Un NL En. exact (WO Un NL (EE Un NL (ent_act _ En))).
    + exists y. assert (Hy : SavePin.hgt ge m' = Some (Vsingle y)) by (unfold SavePin.hgt, gl; rewrite Hbm, CM.load_eq; exact Ly).
      split; [ exact Hy | ]. intros w2 R2 Lo. rewrite Rw in R2. injection R2 as <-. unfold SavePin.low_at in Lo. apply andb_prop in Lo as (Lo & NE). apply andb_prop in Lo as (En & Un).
      change (v_unl w = true) in Un. change (match v_lids w with nil => false | _ => true end = true) in NE.
      assert (NL : v_lids w <> []) by (intros X; rewrite X in NE; discriminate NE).
      destruct (LY' w Rw) as (y1 & H1 & L1); [ unfold SavePin.low_at; rewrite (EE Un NL (ent_act _ En)), Un; exact NE | ].
      rewrite Hy in H1. injection H1 as <-. exact L1.
Qed.
End AFTER.
