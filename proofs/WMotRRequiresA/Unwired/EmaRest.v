(* ======================================================================= *)
(* EmaRest.v -- three more fields of MarioEnd.EMB after execute_mario_action *)
(*   pin_mf   eb_sv: SavePin's save slot and camera clauses, from MF (the    *)
(*            flags' bit 11 is MarioFoot.mf_flg) *)
(*   cam_mf   eb_c: LidView.cam_ok, from the frame world after               *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs.
From SM64.Generated Require camera save_file surface_load.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require FfWorld MarioFoot SavePin LidView.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioRaw.
Import ListNotations.
Local Open Scope Z_scope.
Module MF := MarioFoot.
Set Default Timeout 60.

Section ER.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm : block) (m m' : mem).
Hypothesis F : MF.MFw G bm m m'.
Let Z0 := MF.mf_z _ _ _ _ F.
Lemma idb : forall id, existsb (Pos.eqb id) MF.mf_ids = true -> In id MF.mf_ids.
Proof. intros id H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.
Lemma glk : forall id ch, existsb (Pos.eqb id) MF.mf_ids = true -> gl G m' ch id 0 = gl G m ch id 0.
Proof.
  intros id ch H. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. exact (MF.mf_gl _ _ _ _ Z0 id b ch 0 (idb id H) S).
Qed.
(* (gCamera's pointer has no wrap at the cutscene byte: the frame world's bound) *)
Lemma cut_mf : rd_cut G m' = rd_cut G m.
Proof.
  unfold rd_cut. rewrite (glk camera._gCamera Mint32 ltac:(vm_compute; reflexivity)). destruct (gl G m Mint32 camera._gCamera 0) as [[ | | | | | b o]|] eqn:L; try reflexivity.
  unfold gl in L. destruct (Genv.find_symbol G camera._gCamera) as [bc|] eqn:S; [ | discriminate L ]. rewrite CM.load_eq in L.
  rewrite !CM.load_eq. change C_CUT with 48. f_equal. exact (MF.mf_cam _ _ _ _ Z0 bc b o S L).
Qed.
Theorem pin_mf : MarioRaw.pin0 lp m -> MarioRaw.pin0 lp m'.
Proof.
  intros (Sv & (f & Lf & Hf) & Nc & No & Nn). split; [ | split; [ | split; [ | split ] ] ].
  - refine (SavePin.sav_pin_gl G m m' _ Sv). intros x L. rewrite (glk save_file._gCurrSaveFileNum Mint16signed ltac:(vm_compute; reflexivity)). exact L.
  - unfold gl in Lf. destruct (Genv.find_symbol G camera._gCameraMovementFlags) as [b|] eqn:S; [ | discriminate Lf ]. rewrite CM.load_eq in Lf.
    destruct (MF.mf_flg _ _ _ _ Z0 b f S Lf) as (f' & Lf' & Bf). exists f'. split; [ unfold gl; rewrite S, CM.load_eq; exact Lf' | ].
    destruct Hf as [Hf | Hf]; [ left; exact (Bf Hf) | right; rewrite cut_mf; exact Hf ].
  - rewrite cut_mf. exact Nc.
  - unfold SavePin.rd_obj, gl in *. destruct (Genv.find_symbol G camera._sObjectCutscene) as [b|] eqn:S; [ | exact No ]. rewrite CM.load_eq in *.
    destruct (MF.mf_cut _ _ _ _ Z0 b S) as [E | E]; [ rewrite E; exact No | rewrite E; vm_compute; intros X; discriminate X ].
  - rewrite cut_mf. exact Nn.
Qed.
Theorem cam_mf : forall PB no so bnp bsp, FfWorld.lvl_w G m' ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) -> LidView.cam_ok lp PB no so m'.
Proof.
  intros PB no so bnp bsp Lw Sn Ss Ln Ls. apply (LidView.cam_ok_w lp PB no so m' bnp bsp (FfWorld.lvl_w_cam _ _ Lw) Sn Ss).
  - rewrite <- Ln. exact (MF.mf_gl _ _ _ _ Z0 _ bnp Mint32 0 (idb surface_load._sSurfaceNodePool ltac:(vm_compute; reflexivity)) Sn).
  - rewrite <- Ls. exact (MF.mf_gl _ _ _ _ Z0 _ bsp Mint32 0 (idb surface_load._sSurfacePool ltac:(vm_compute; reflexivity)) Ss).
Qed.
End ER.
