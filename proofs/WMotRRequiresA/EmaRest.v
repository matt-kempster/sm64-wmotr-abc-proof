(* ======================================================================= *)
(* EmaRest.v -- three more fields of MarioEnd.EMB after execute_mario_action *)
(*   pin_mf   eb_sv: SavePin's save slot and camera clauses, from MF (the    *)
(*            flags' bit 11 is MarioFoot.mf_flg) *)
(*   cam_mf   eb_c: LidView.cam_ok, from the frame world after               *)
(*   spw_mf   eb_w: SpawnHold.SpW, from EmaPost's three frame hypotheses   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require camera save_file surface_load area object_list_processor behavior_data.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require FfWorld MarioFoot SavePin LidView ObjWorld BhvVM SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require MarioRaw EmaPost.
Import ListNotations.
Local Open Scope Z_scope.
Module MF := MarioFoot.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module EP := EmaPost.
Set Default Timeout 60.

Section ER.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm : block) (m m' : mem).
Hypothesis F : MF.MFw G bm m m'.
Let Z0 := MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F).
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

(* ---- the spawn's world ---- *)
Lemma scr_gk : forallb EP.gk_ok (map BhvVM.v_s BhvVM.vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Section SW.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (pool la fl gol gmo bco : block) (k0 : Z) (m m' : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Kg : forall id b ch z, EP.gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Hypothesis Ko : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Hypothesis Kh : forall d ch, In (d, ch) EP.hc -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
Hypothesis Kt : Mem.load Mint16signed m' pool (k0 * OW.OSZ + 502) = Mem.load Mint16signed m pool (k0 * OW.OSZ + 502).
Hypothesis Kr : Mem.load Mint32 m' pool (k0 * OW.OSZ + 604) = Mem.load Mint32 m pool (k0 * OW.OSZ + 604).
Lemma resp_mf : OW.resp_ok G pool m k0 -> OW.resp_ok G pool m' k0.
Proof.
  intros (t & L & A & B). exists t. change OW.O_RTYPE with 502 in *. change OW.O_RINFO with 604 in *. rewrite Kt, Kr. split; [ exact L | split; [ | exact B ] ].
  intros E. destruct (A E) as (b & o & Lr & C). exists b, o. split; [ exact Lr | ]. destruct C as [C | (no & (bn & Sn & Ln) & Q)]; [ left; exact C | right ].
  exists no. split; [ exists bn; split; [ exact Sn | ] | exact Q ]. rewrite (Kg surface_load._sSurfaceNodePool bn Mint32 0 ltac:(vm_compute; reflexivity) Sn). exact Ln.
Qed.
Lemma gfx_mf : OW.gfx_ok G pool m -> OW.gfx_ok G pool m'.
Proof.
  intros H bpg S. destruct (H bpg S) as (A & B).
  assert (K : forall k d, 0 <= k < OW.NSLOT -> d = 4 \/ d = 8 \/ d = 12 -> Mem.load Mint32 m' pool (k * OW.OSZ + d) = Mem.load Mint32 m pool (k * OW.OSZ + d)).
  { intros k d Rk D. destruct (Z.eq_dec k k0) as [-> | N].
    - apply Kh. unfold EP.hc. cbn [In]. destruct D as [-> | [-> | ->]]; [ left | right; left | right; right; left ]; reflexivity.
    - apply (Ko k d Mint32 Rk N). unfold MF.offist. change MF.MF_IST with 308. cbn [size_chunk]. lia. }
  split.
  - intros k Rk. destruct (A k Rk) as (A1 & A2 & A3). change OW.G_PAR with 12 in *. change OW.G_PREV with 4 in *. change OW.G_NEXT with 8 in *.
    rewrite (K k 12 Rk), (K k 4 Rk), (K k 8 Rk) by lia. exact (conj A1 (conj A2 A3)).
  - rewrite (Kg area._gObjParentGraphNode bpg Mint32 OW.G_CHILD ltac:(vm_compute; reflexivity) S). exact B.
Qed.
Theorem spw_mf : forall rs fs, Ple (Genv.genv_next G) (Mem.nextblock m') ->
  Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
  OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) -> In k0 (nth 0 rs []) ->
  OW.resp_ok G pool m k0 -> OW.gfx_ok G pool m -> OW.scr_ok G m -> SpawnWalk.OPT lp pool k0 m -> SpawnWalk.PIN lp m -> FfWorld.lvl_w G m' ->
  (forall j, In j (nth 6 rs []) -> j <> k0 /\ exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) ->
  SpawnHold.SpW lp pool bco la fl gol k0 rs m'.
Proof.
  intros rs fs N C O Vr Vf Nd Ik Rs Gx Sc Op Pi Lw V6. apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k0 rs m' fs); try assumption.
  - rewrite (Kg OLP._gCurrentObject bco Mint32 0 ltac:(vm_compute; reflexivity) Hco). exact C.
  - rewrite (Kg OLP._gObjectLists gol Mint32 0 ltac:(vm_compute; reflexivity) Hgl). exact O.
  - refine (eq_trans _ Vr). eapply EP.k_rings; eassumption.
  - refine (eq_trans _ Vf). eapply EP.k_free; eassumption.
  - exists 0%nat. split; [ apply Nat.ltb_lt; vm_compute; reflexivity | exact Ik ].
  - exact (resp_mf Rs).
  - exact (gfx_mf Gx).
  - exact (FfWorld.lvl_w_aud _ _ Lw).
  - refine (OW.scr_ok_ext G m m' _ Sc). intros s b I S ch z. exact (Kg s b ch z (proj1 (forallb_forall _ _) scr_gk s I) S).
  - exact (FfWorld.lvl_w_tabs _ _ Lw).
  - eapply EP.k_opt; eassumption.
  - eapply EP.k_pin; eassumption.
  - intros j I6. destruct (V6 j I6) as (Nj & b & o & L). exists b, o. rewrite <- L. apply Ko; [ exact (ObjLoop.ring_k _ _ _ _ 6%nat _ Vr ltac:(unfold OW.NLIST; lia) I6) | exact Nj | ].
    unfold MF.offist, OW.O_CMD. change MF.MF_IST with 308. cbn [size_chunk]. lia.
Qed.
End SW.
