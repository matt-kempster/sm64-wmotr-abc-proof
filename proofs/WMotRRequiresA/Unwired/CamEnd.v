(* ======================================================================= *)
(* CamEnd.v -- CamStep.Hcam proved: the level's camera statement does to the *)
(* cells it shares with clause H exactly the relation CamStep.CAM.           *)
(*   cam_call   the statement calls update_camera on the area's Camera, and  *)
(*              gCamera already points there: FfWorld.cam_pins (gCamera, if a *)
(*              pointer, is gCurrentArea->camera) with SavePin.cut_no        *)
(*              (gCamera is not NULL)                                        *)
(*   cam_ok     CamStep.Hcam (KF, the level cell, is lvl_w's level pin)       *)
(*   post_HB    CamStep.post_HB without it                                  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera level_update mario object_list_processor save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal AGates NoAImpliesNoFlyLinked OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay CamShot CamCut CamUpdTab CamUpd.
From SM64.Proofs Require FpuFloor MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require FfWorld AudioInv TabDef Tabs CamRows LevelFlank LevelKeep RenderKeep ObjWorld RenderAnim.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps CamStep.
From SM64.Proofs.WMotRRequiresA.Unwired Require SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* ---- 1. integers ---- *)
Lemma sg_r : forall z, sgn16 z -> Int.signed (Int.repr z) = z.
Proof. intros z H. unfold sgn16 in H. apply Int.signed_repr. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia. Qed.
Lemma ld_sgn : forall m b z n, Mem.load Mint16signed m b z = Some (Vint n) -> sgn16 (Int.signed n).
Proof. intros m b z n L. apply Mem.load_cast in L. cbn in L. injection L as L. rewrite L. apply CamShot.s16. Qed.
Lemma byte_rng : forall n, Int.zero_ext 8 n = n -> 0 <= Int.unsigned n < 256.
Proof. intros n H. rewrite <- H. exact (Int.zero_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)). Qed.
Lemma clist_161 : existsb (Z.eqb 161) CLIST = false.
Proof. vm_compute. reflexivity. Qed.
Lemma pin_ch : forall x c, pin_of x ch_pins = Some c -> (x = camera._gCamera /\ c = fC cf_SZ) \/ ((x = camera._sMarioCamState \/ x = camera._sLuigiCamState) /\ c = fF)
  \/ (x = camera._gSecondCameraFocus /\ c = fN) \/ c = fA.
Proof.
  intros x c H. unfold ch_pins in H. cbn [pin_of] in H.
  repeat match type of H with (if Pos.eqb ?a x then _ else _) = _ => let E := fresh in destruct (Pos.eqb a x) eqn:E; [ apply Pos.eqb_eq in E; subst x; injection H as <- | clear E ] end; try discriminate H.
  - left; split; reflexivity.
  - right; left; split; [ left | ]; reflexivity.
  - right; left; split; [ right | ]; reflexivity.
  - right; right; left; split; reflexivity.
  - right; right; right; reflexivity.
Qed.
Lemma pcs_ch : mem_idf camera._gPlayerCameraState ch_FP = true.
Proof. vm_compute. reflexivity. Qed.

Section END.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).

Lemma gl_ld : forall ch id m, gl G m ch id 0 = ld lp ch id m.
Proof. intros ch id m. unfold gl, ld. destruct (Genv.find_symbol G id); [ apply CM.load_eq | reflexivity ]. Qed.
Lemma zs_i : forall o z, zs o = Some z -> exists n, o = Some (Vint n) /\ Int.signed n = z.
Proof. intros [[]|] z H; try discriminate H. injection H as <-. eauto. Qed.
Lemma zu_i : forall o z, zu o = Some z -> exists n, o = Some (Vint n) /\ Int.unsigned n = z.
Proof. intros [[]|] z H; try discriminate H. injection H as <-. eauto. Qed.
(* a gCamera that rd_cut reads, and that is not NULL, is a pointer *)
Lemma cut_ptr : forall m z, rd_cut G m = Some z -> z <> -1 -> exists bg b o n, Genv.find_symbol G camera._gCamera = Some bg /\ Mem.load Mint32 m bg 0 = Some (Vptr b o)
  /\ Mem.load Mint8unsigned m b (Ptrofs.unsigned o + 48) = Some (Vint n) /\ Int.unsigned n = z.
Proof.
  intros m z H N. unfold rd_cut, gl in H. destruct (Genv.find_symbol G camera._gCamera) as [bg|]; [ | discriminate H ]. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m bg 0) as [[| | | | | b o]|] eqn:L; try discriminate H; [ injection H as <-; destruct (N eq_refl) | ].
  rewrite CM.load_eq in H. apply zu_i in H as (n & Ln & En). exists bg, b, o, n. auto.
Qed.
Lemma cut_of : forall m bg b o n, Genv.find_symbol G camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
  Mem.load Mint8unsigned m b (Ptrofs.unsigned o + 48) = Some (Vint n) -> rd_cut G m = Some (Int.unsigned n).
Proof. intros m bg b o n S L C. unfold rd_cut, gl. rewrite S, CM.load_eq, L, CM.load_eq. unfold C_CUT. rewrite C. reflexivity. Qed.

Lemma cam_call : forall m m' z, FfWorld.cam_w G m -> rd_cut G m = Some z -> z <> -1 -> LevelFlank.cam_step lp m m' ->
  exists bg cb co n lf fd t vres, Genv.find_symbol G camera._gCamera = Some bg /\ Mem.load Mint32 m bg 0 = Some (Vptr cb co) /\ Ple (Genv.genv_next G) cb
    /\ Ptrofs.unsigned co + cf_SZ <= Ptrofs.max_unsigned /\ Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48) = Some (Vint n) /\ FfWorld.cut_ok n /\ Int.unsigned n = z
    /\ Genv.find_symbol G camera._update_camera = Some lf /\ Genv.find_funct G (Vptr lf Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 G m fd [Vptr cb co] t m' vres.
Proof.
  intros m m' z CW Rc Nz (le & t & le' & out & Hx). destruct (cut_ptr m z Rc Nz) as (bg & cb & co & n & Sg & Lg & Ln & En).
  destruct CW as (_ & CA & (Pcam & _) & _). destruct (Pcam bg Sg cb co Lg) as (ga & a & o & Sa & La & Lc).
  destruct (CA ga a o Sa La) as (cb1 & co1 & Lc1 & Hcb & _ & (n1 & Ln1 & Cn) & Hco & _). rewrite Lc in Lc1. injection Lc1 as <- <-. rewrite Ln in Ln1. injection Ln1 as <-.
  rewrite LevelFlank.lv_cam_eq in Hx.
  apply sq_i in Hx as [(? & ? & ? & ? & H1 & Hx) | (H1 & N)]; [ | apply st_i in H1 as (_ & _ & _ & _ & ->); congruence ].
  apply st_i in H1 as (v0 & E0 & -> & -> & _). apply (gv_i _ _ _ _ _ _ Mint32) in E0 as (g0 & S0 & L0); [ | apply PTree.gempty | reflexivity ].
  assert (g0 = ga) by congruence. subst g0. rewrite La in L0. injection L0 as <-.
  apply if_i in Hx as (vc & bb & Eb & Bb & Hx).
  assert (bb = true).
  { apply bin_i in Eb as (u1 & u2 & E1 & E2 & Op). apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in E1. subst u1.
    apply ca_i in E2 as (u3 & E3 & C3). apply ci_i in E3. subst u3. cbn in C3. injection C3 as <-. cbn [typeof] in Op.
    unfold sem_binary_operation, sem_cmp in Op. cbn in Op.
    change (sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m) with (Some (Vint (Int.repr 0))) in Op. unfold cmp_ptr in Op. change Archi.ptr64 with false in Op.
    cbn [Val.cmpu_bool] in Op. change (Int.eq (Int.repr 0) Int.zero) with true in Op. cbn [andb Val.cmp_different_blocks] in Op.
    destruct (Mem.valid_pointer m a (Ptrofs.unsigned o) || Mem.valid_pointer m a (Ptrofs.unsigned o - 1))%bool; [ | discriminate Op ].
    injection Op as <-. cbn in Bb. injection Bb as <-. reflexivity. }
  subst bb.
  apply sq_i in Hx as [(? & ? & ? & ? & H1 & Hx) | (H1 & N)]; [ | apply st_i in H1 as (_ & _ & _ & _ & ->); congruence ].
  apply st_i in H1 as (v1 & E1 & -> & -> & _). apply (gv_i _ _ _ _ _ _ Mint32) in E1 as (g0 & S1 & L1); [ | apply PTree.gempty | reflexivity ].
  assert (g0 = ga) by congruence. subst g0. rewrite La in L1. injection L1 as <-.
  apply sq_i in Hx as [(? & ? & ? & ? & H1 & Hx) | (H1 & N)]; [ | apply st_i in H1 as (_ & _ & _ & _ & ->); congruence ].
  apply st_i in H1 as (v2 & E2 & -> & -> & _).
  pose proof (fun Ham => RenderAnim.ev_fld G empty_env m _ _ level_update._Area level_update._camera _ v2 Mint32 36 (CamRows.fo_area_camera lp H12) Ham E2) as Hfl.
  specialize (Hfl eq_refl). destruct Hfl as (a1 & o1 & Hl1 & Hld). rewrite PTree.gss in Hl1. injection Hl1 as <- <-. cbn [Mem.loadv] in Hld. rewrite Lc in Hld. injection Hld as <-.
  inv Hx. match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  match goal with Ev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ev (PTree.gempty _ _)) as (lf & Sy & ->) end.
  repeat match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) ?w |- _ => assert (w = Vptr cb co) by exact (tv_inv _ _ _ _ _ _ _ _ E (PTree.gss _ _ _)); subst w end.
  match goal with C : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
  do 8 eexists. do 9 (split; [ first [ eassumption | reflexivity ] | ]). eassumption.
Qed.

(* CamStep.Hcam *)
Theorem cam_ok : forall m m' v, Fw m -> HH Se m -> rd_view G m = Some v -> LevelFlank.cam_step lp m m' -> exists w, camr lp m m' v w.
Proof.
  intros m m' v (Ok & Ph & O) H V Cs. pose proof Ph as (_ & _ & _ & _ & _ & _ & Lw).
  destruct H as (Hc & _). pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _ & (_ & ((f & Lf & Hf) & Nc & No & Nn) & _)). rewrite V in V1. injection V1 as <-.
  pose proof (SavePin.view_cut G m v V) as Rc. pose proof (SavePin.view_obj G m v V) as Ro. pose proof (phiw_next lp bm m Ph) as Hgn.
  rewrite Rc in Nc, Nn, Hf. rewrite Ro in No.
  destruct (cam_call m m' (v_cut v) (FfWorld.lvl_w_cam _ _ Lw) Rc ltac:(congruence) Cs) as (bg & cb & co & n & lf & fd & t & vres & Sg & Lg & Hcb & Hco & Ln & Cn & En & Sf & Ff & Ev).
  assert (Hsym : forall g b, Genv.find_symbol G g = Some b -> Plt b (Genv.genv_next G)) by (intros g b S; exact (Genv.genv_symb_range _ _ S)).
  assert (HSZ : 0 <= Ptrofs.unsigned co /\ Ptrofs.unsigned co + cf_SZ <= Ptrofs.max_unsigned) by (pose proof (Ptrofs.unsigned_range co); lia).
  assert (Hgcb : forall g b, Genv.find_symbol G g = Some b -> b <> cb) by (intros g b S E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Hsym _ _ S) Hcb))).
  assert (Hcn : Plt cb (Mem.nextblock m)) by (apply Mem.load_valid_access in Ln; apply (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Ln (perm_any_N _)))).
  assert (HG : forall g b, Genv.find_symbol G g = Some b -> Plt b (Mem.nextblock m)) by (intros g b S; exact (Plt_Ple_trans _ _ _ (Hsym _ _ S) Hgn)).
  pose proof (Ptrofs.repr_unsigned co) as Eco.
  set (nl := Mem.nextblock m) in *. set (z := Ptrofs.unsigned co) in *. rewrite <- Eco in Ev, Lg.
  assert (S : CamFootSound.St G ch_FP ch_pins cb z cf_SZ nl (AudioInv.AudioInv G) m).
  { split; [ | apply Ple_refl ]. split; [ | exact (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud _ _ Lw)) ].
    destruct (FfWorld.cam_w_pins _ _ (FfWorld.lvl_w_cam _ _ Lw)) as (_ & Pcs & Psf).
    intros x c b Hpn Hs u Hlu bb oo Eu. subst u. destruct (pin_ch x c Hpn) as [(-> & ->) | [(Hx & ->) | [(-> & ->) | ->]]].
    - rewrite Sg in Hs. injection Hs as <-. rewrite Lg in Hlu. injection Hlu as <- <-. cbn [fpc]. rewrite Eco. split; [ reflexivity | unfold z; lia ].
    - pose proof (Pcs x b ltac:(destruct Hx as [-> | ->]; cbn; auto) Hs bb oo Hlu) as Hpc. cbn [fpc]. left. exists camera._gPlayerCameraState. split; [ exact pcs_ch | exact Hpc ].
    - exact (Psf b Hs bb oo Hlu).
    - exact I. }
  (* the cells before *)
  destruct (view_cam lp pool la Hp Hl m v V) as (Q2 & Q3 & Q4 & Q5). destruct (view_t lp pool la Hp Hl m v V) as (Q6 & _).
  rewrite gl_ld in Q2, Q3, Q4, Q5, Q6, Lf. apply zs_i in Q2 as (tm & Q2 & E2). apply zs_i in Q3 as (sh & Q3 & E3). apply zu_i in Q4 as (ob & Q4 & E4). apply zu_i in Q5 as (rc & Q5 & E5). apply zu_i in Q6 as (ts & Q6 & E6).
  assert (HT : sgn16 (v_ctm v)) by (rewrite <- E2; destruct (ld_i _ _ _ _ _ Q2) as (b & _ & L); exact (ld_sgn _ _ _ _ L)).
  assert (Hs : sgn16 (v_shot v)) by (rewrite <- E3; destruct (ld_i _ _ _ _ _ Q3) as (b & _ & L); exact (ld_sgn _ _ _ _ L)).
  assert (Zo : Int.zero_ext 8 ob = ob) by (destruct (ld_i _ _ _ _ _ Q4) as (b & _ & L); exact (byte_ext _ _ _ _ L)).
  assert (Hk : 0 <= v_cut v < 256) by (rewrite <- En; exact (byte_rng _ (byte_ext _ _ _ _ Ln))).
  assert (Nk : ~ In (v_cut v) NO_CUT).
  { rewrite <- En. destruct Cn as (C1 & C2). intros [K | [K | [K | []]]]; [ congruence | apply Nc; rewrite <- En, <- K; reflexivity | congruence ]. }
  assert (C : CL lp cb z m (Int.repr (v_cut v)) (Int.repr (v_ctm v)) (Int.repr (v_shot v)) ob rc ts).
  { rewrite <- E2, <- E3, <- En, !Int.repr_signed, Int.repr_unsigned. split; [ exact Ln | auto 8 ]. }
  assert (Pr : PRE lp cb z (v_cut v) (v_ctm v) (v_shot v) ob rc ts m).
  { pose proof (FfWorld.lvl_w_tabs _ _ Lw) as Tb. split; [ exact (KF_tabs lp m Tb (proj1 (proj1 Lw))) | split; [ exact Tb | split; [ exists bg; auto | split; [ exact C | ] ] ] ].
    destruct (ld_i _ _ _ _ _ Lf) as (b & Sb & Lb). exists f. split; [ exists b; auto | ]. destruct Hf as [Hf | Hf]; [ auto | right; congruence ]. }
  destruct (upd_run lp H12 Hsq Hlsai cb z HSZ Hgcb nl HG Hcn lf fd m t m' vres _ _ _ ob rc ts Sf Ff Ev S Pr Hk Nk HT Hs Zo) as (Gg & (bg' & Sg' & Lg') & (f' & Fl & Bf) & n' & ob' & On & Oo & D).
  assert (bg' = bg) by (change GCID with camera._gCamera in Sg'; congruence). subst bg'. clear Sg'.
  destruct (ro_cells lp cb z nl Hgcb HG m m' (Ple_refl _) (proj1 Gg)) as (R1 & R2 & R3).
  (* the cells after, as a view *)
  assert (Fin : forall cu1 tm1 sh1 rc1 ts1, CL lp cb z m' cu1 tm1 sh1 ob' rc1 ts1 -> (cu1 = n' \/ cu1 = Int.repr (v_cut v)) ->
    CAM v (cmk v (Int.unsigned ts1) (Int.unsigned cu1) (Int.signed tm1) (Int.signed sh1) (Int.unsigned ob') (Int.unsigned rc1)) ->
    exists w, camr lp m m' v w).
  { intros cu1 tm1 sh1 rc1 ts1 (D1 & D2 & D3 & D4 & D5 & D6) Hcu Cm. eexists.
    assert (Cu : rd_cut G m' = Some (Int.unsigned cu1)) by (apply (cut_of m' bg cb _ cu1 Sg Lg'); rewrite Eco; exact D1).
    econstructor; [ exact R1 | exact R2 | exact R3 | | | | | | | | exact Cm ]; cbn [cmk v_time v_cut v_ctm v_shot v_obj v_rec]; try exact Cu; try (rewrite gl_ld).
    - change (ld lp Mint32 HoldSame.TS m') with (ld lp Mint32 CamEffTab.TS m'). rewrite D6. reflexivity.
    - change (ld lp Mint16signed CamEffTab.TIMER m') with (ld lp Mint16signed camera._gCutsceneTimer m') in D2. rewrite D2. reflexivity.
    - change (ld lp Mint16signed CamEffTab.SHOT m') with (ld lp Mint16signed camera._sCutsceneShot m') in D3. rewrite D3. reflexivity.
    - change (ld lp Mint8unsigned CamEffTab.OBJC m') with (ld lp Mint8unsigned camera._sObjectCutscene m') in D4. rewrite D4. reflexivity.
    - change (ld lp Mint8unsigned CamEffTab.RECC m') with (ld lp Mint8unsigned camera._gRecentCutscene m') in D5. rewrite D5. reflexivity.
    - intros _. split.
      + exists f'. split; [ | left; exact Bf ]. rewrite gl_ld. destruct Fl as (b & Sb & Lb). unfold ld. change camera._gCameraMovementFlags with FLGID. rewrite Sb. exact Lb.
      + split; [ | split ]; rewrite ?Cu.
        * intros K. injection K as K. unfold SavePin.CAPSW in K. destruct Hcu as [-> | ->].
          -- destruct On as [On | ->]; [ unfold inl in On; rewrite K, clist_161 in On; discriminate On | apply No; rewrite <- E4, K; reflexivity ].
          -- apply Nc. rewrite <- En, Int.repr_unsigned in K. rewrite <- En, K. reflexivity.
        * unfold SavePin.rd_obj. rewrite gl_ld. change (ld lp Mint8unsigned CamEffTab.OBJC m') with (ld lp Mint8unsigned camera._sObjectCutscene m') in D4. rewrite D4. cbn [zu]. intros K. injection K as K.
          destruct Oo as [-> | ->]; [ apply No; rewrite <- E4, K; reflexivity | discriminate K ].
        * intros K. injection K as K. pose proof (Int.unsigned_range cu1). lia. }
  assert (Hn : 0 <= Int.unsigned n' /\ (Int.unsigned n' = v_obj v \/ existsb (Z.eqb (Int.unsigned n')) CLIST = true)).
  { split; [ exact (proj1 (Int.unsigned_range n')) | ]. destruct On as [On | ->]; [ right; exact On | left; exact E4 ]. }
  assert (Ho : Int.unsigned ob' = v_obj v \/ Int.unsigned ob' = 0) by (destruct Oo as [-> | ->]; [ left; exact E4 | right; reflexivity ]).
  destruct D as [(K0 & rc' & Rr & D) | (Kp & r & x & ts' & Ir & Ix & Er & Es & Ht & D)].
  - apply (Fin _ _ _ _ _ D (or_introl eq_refl)). rewrite (sg_r _ HT), (sg_r _ Hs), E6.
    eapply idle_cam; cbn [cmk v_time v_cut v_ctm v_shot v_obj v_rec]; try reflexivity; try eassumption. destruct Rr as [-> | ->]; [ left; exact E5 | right; reflexivity ].
  - destruct (x_facts r x Ir Ix) as (_ & _ & Xt).
    assert (HT' : sgn16 (match e_tim x with Some t0 => t0 | None => v_ctm v end)) by (destruct (e_tim x) eqn:Et; [ exact (Xt _ eq_refl) | exact HT ]).
    destruct (tl_sgn (pr_d r) _ _ HT' Hs) as (Sa & Sb). apply (Fin _ _ _ _ _ D); [ destruct (e_cut x); auto | ]. rewrite (sg_r _ Sa), (sg_r _ Sb).
    assert (B6 : Int.testbit ts' 6 = Int.testbit ts 6) by (unfold tsr in Ht; destruct (e_ts x); [ exact (proj2 Ht) | rewrite Ht; reflexivity ]).
    assert (Uk : Int.unsigned (Int.repr (v_cut v)) = v_cut v) by (rewrite <- En, Int.repr_unsigned; reflexivity).
    eapply (play_cam v _) with (r := r) (x := x) (n := Int.unsigned n'); cbn [cmk v_time v_cut v_ctm v_shot v_obj v_rec]; try reflexivity; try eassumption; try (symmetry; assumption).
    + rewrite <- E6. exact B6.
    + lia.
    + symmetry. apply surjective_pairing.
    + destruct (e_cut x); [ reflexivity | exact Uk ].
    + destruct (e_cut x); [ exact Uk | exact E5 ].
    + rewrite <- E6. unfold tsr in Ht. destruct (e_ts x); [ exact (proj1 Ht) | rewrite Ht; reflexivity ].
Qed.

(* HoldFrame's Hpost, the camera included *)
Hypothesis Huc : LevelKeep.uc_keeps lp bm MWF SafeB.
Hypothesis Hphi_row : LevelKeep.cam_phi_row lp bm MWF.
Hypothesis Hcow : forall m m', LevelFlank.cam_step lp m m' -> mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> ObjWorld.obj_w G bm m -> ObjWorld.obj_w G bm m'.
Theorem post_HB : forall m m', Fw m -> HH Se m -> LevelFlank.level_post_call lp m m' -> HF.HB lp bm bc oc0 SafeB pool la m'.
Proof. eapply CamStep.post_HB; try eassumption. exact cam_ok. Qed.
End END.
