(* CamKeep.v: what the level's camera statement leaves alone, from update_camera's
   walk (CamUpd.upd_run) and the lid clause HoldReal.lid_out.
     cam_run     the walk's result at the camera statement: footprint, shared cells
     cam_mario   gMarioStates is not written (HeightFrame's Hcam_ow_res, any cell)
     cam_phi     phiw after (LevelKeep.cam_phi_row's conclusion) *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera level_update mario object_list_processor save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal AGates NoAImpliesNoFlyLinked OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay CamShot CamCut CamUpdTab CamUpd.
From SM64.Proofs Require FpuFloor MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require FfWorld AudioInv TabDef Tabs CamRows LevelFlank LevelKeep RenderKeep ObjWorld RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps CamStep.
From SM64.Proofs.WMotRRequiresA Require SavePin CamEnd HoldReal.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.


From SM64.Proofs Require Import ClosedMem.
From SM64.Proofs Require ClightClosed.
Section KEEP.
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



(* the walk at the camera statement: the Camera, the footprint, the shared cells after *)
Definition cam_ran (m m' : mem) (cb : block) (co : ptrofs) : Prop :=
  FfWorld.cam_cb G m cb co /\ Ple (Genv.genv_next G) cb /\ Plt cb (Mem.nextblock m)
  /\ Ptrofs.unsigned co + cf_SZ <= Ptrofs.max_unsigned
  /\ GG lp cb (Ptrofs.unsigned co) (Mem.nextblock m) m m' /\ gcam lp cb (Ptrofs.unsigned co) m'
  /\ (exists k T s ob rc ts, CL lp cb (Ptrofs.unsigned co) m (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts /\ ~ In k NO_CUT /\ 0 <= k < 256
        /\ UPD lp cb (Ptrofs.unsigned co) k T s ob rc ts m')
  /\ (forall g, closed_by g m -> ClightClosed.syms_mapped G g -> exists g', inject_incr g g' /\ closed_by g' m').

Lemma cam_run : forall m m', RenderKeep.phiw lp bm m -> HH Se m -> LevelFlank.cam_step lp m m' -> exists cb co, cam_ran m m' cb co.
Proof.
  intros m m' Ph H Cs. pose proof Ph as (_ & _ & _ & _ & _ & _ & Lw).
  destruct H as (Hc & _). pose proof Hc as (((_ & v & p1 & V & _ & Hv & _) & _) & _ & (_ & ((f & Lf & Hf) & Nc & No & Nn) & _)).
  pose proof (SavePin.view_cut G m v V) as Rc. pose proof (SavePin.view_obj G m v V) as Ro. pose proof (phiw_next lp bm m Ph) as Hgn.
  rewrite Rc in Nc, Nn, Hf. rewrite Ro in No.
  destruct (CamEnd.cam_call lp H12 m m' (v_cut v) (FfWorld.lvl_w_cam _ _ Lw) Rc ltac:(congruence) Cs) as (bg & cb & co & n & lf & fd & t & vres & Sg & Lg & Hcb & Hco & Ln & Cn & En & Sf & Ff & Ev).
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
    intros x c b Hpn Hs u Hlu bb oo Eu. subst u. destruct (CamEnd.pin_ch x c Hpn) as [(-> & ->) | [(Hx & ->) | [(-> & ->) | ->]]].
    - rewrite Sg in Hs. injection Hs as <-. rewrite Lg in Hlu. injection Hlu as <- <-. cbn [fpc]. rewrite Eco. split; [ reflexivity | unfold z; lia ].
    - pose proof (Pcs x b ltac:(destruct Hx as [-> | ->]; cbn; auto) Hs bb oo Hlu) as Hpc. cbn [fpc]. left. exists camera._gPlayerCameraState. split; [ exact CamEnd.pcs_ch | exact Hpc ].
    - exact (Psf b Hs bb oo Hlu).
    - exact I. }
  (* the cells before *)
  destruct (view_cam lp pool la Hp Hl m v V) as (Q2 & Q3 & Q4 & Q5). destruct (view_t lp pool la Hp Hl m v V) as (Q6 & _).
  rewrite (CamEnd.gl_ld lp) in Q2, Q3, Q4, Q5, Q6, Lf. apply CamEnd.zs_i in Q2 as (tm & Q2 & E2). apply CamEnd.zs_i in Q3 as (sh & Q3 & E3). apply CamEnd.zu_i in Q4 as (ob & Q4 & E4). apply CamEnd.zu_i in Q5 as (rc & Q5 & E5). apply CamEnd.zu_i in Q6 as (ts & Q6 & E6).
  assert (HT : sgn16 (v_ctm v)) by (rewrite <- E2; destruct (ld_i _ _ _ _ _ Q2) as (b & _ & L); exact (CamEnd.ld_sgn _ _ _ _ L)).
  assert (Hs : sgn16 (v_shot v)) by (rewrite <- E3; destruct (ld_i _ _ _ _ _ Q3) as (b & _ & L); exact (CamEnd.ld_sgn _ _ _ _ L)).
  assert (Zo : Int.zero_ext 8 ob = ob) by (destruct (ld_i _ _ _ _ _ Q4) as (b & _ & L); exact (byte_ext _ _ _ _ L)).
  assert (Hk : 0 <= v_cut v < 256) by (rewrite <- En; exact (CamEnd.byte_rng _ (byte_ext _ _ _ _ Ln))).
  assert (Nk : ~ In (v_cut v) NO_CUT).
  { rewrite <- En. destruct Cn as (C1 & C2). intros [K | [K | [K | []]]]; [ congruence | apply Nc; rewrite <- En, <- K; reflexivity | congruence ]. }
  assert (C : CL lp cb z m (Int.repr (v_cut v)) (Int.repr (v_ctm v)) (Int.repr (v_shot v)) ob rc ts).
  { rewrite <- E2, <- E3, <- En, !Int.repr_signed, Int.repr_unsigned. split; [ exact Ln | auto 8 ]. }
  assert (Pr : PRE lp cb z (v_cut v) (v_ctm v) (v_shot v) ob rc ts m).
  { pose proof (FfWorld.lvl_w_tabs _ _ Lw) as Tb. split; [ exact (KF_tabs lp m Tb (proj1 (proj1 Lw))) | split; [ exact Tb | split; [ exists bg; auto | split; [ exact C | ] ] ] ].
    destruct (ld_i _ _ _ _ _ Lf) as (b & Sb & Lb). exists f. split; [ exists b; auto | ]. destruct Hf as [Hf | Hf]; [ auto | right; congruence ]. }
  destruct (upd_run lp H12 Hsq Hlsai cb z HSZ Hgcb nl HG Hcn lf fd m t m' vres _ _ _ ob rc ts Sf Ff Ev S Pr Hk Nk HT Hs Zo) as (Gg & (bg' & Sg' & Lg') & (f' & Fl & Bf) & n' & ob' & On & Oo & D).
  exists cb, co. split. { exact (proj1 (FfWorld.cam_w_pins _ _ (FfWorld.lvl_w_cam _ _ Lw)) bg Sg cb co ltac:(rewrite Eco in Lg; exact Lg)). }
  split; [ exact Hcb | split; [ exact Hcn | split; [ exact Hco | split; [ exact Gg | split; [ exists bg'; auto | split ] ] ] ] ].
  - exists (v_cut v), (v_ctm v), (v_shot v), ob, rc, ts. split; [ exact C | split; [ exact Nk | split; [ exact Hk | ] ] ].
    split; [ exists f'; auto | exists n', ob'; auto ].
  - intros g Hg Sy. destruct (ClightClosed.funcall_closed G _ _ _ _ _ _ g Ev Hg Sy) as (g' & I1 & I2 & _); [ | exists g'; auto ].
    constructor; [ | constructor ]. pose proof (closed_load g m Mint32 bg 0 _ Hg (Sy _ _ Sg) Lg) as X.
    destruct (g cb) as [[b1 d1]|] eqn:Gc; [ | destruct (X Gc) ]. pose proof (proj1 Hg cb b1 d1 Gc) as (-> & ->).
    unfold ClightClosed.vok. apply Val.inject_ptr with (delta := 0); [ exact Gc | rewrite Ptrofs.add_zero; reflexivity ].
Qed.

(* Hcam_ow_res from the lid clause *)
Theorem cam_mario : forall m m', LevelFlank.cam_step lp m m' -> RenderKeep.phiw lp bm m -> HH Se m -> forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
Proof.
  intros m m' Cs Ph H. destruct (cam_run m m' Ph H Cs) as (cb & co & _ & Hcb & _ & _ & (F & _) & _). pose proof (phiw_next lp bm m Ph) as Hgn.
  assert (Hgcb : forall g b, Genv.find_symbol G g = Some b -> b <> cb) by (intros g b S E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hcb))).
  apply (fr_cell lp cb _ (Mem.nextblock m) Hgcb (fun g b S => Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hgn) MS bm m m' ltac:(vm_compute; reflexivity) Hbm_sym (Ple_refl _) F).
Qed.
Corollary cam_ow_res : forall m m', LevelFlank.cam_step lp m m' -> mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> HoldReal.lid_out lp bm bc oc0 SafeB m ->
  forall z, z = WMotRWorld.MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z.
Proof. intros m m' Cs _ Ph L z _. exact (cam_mario m m' Cs Ph (proj1 (L pool la Hp Hl)) Mint32 z). Qed.
End KEEP.
