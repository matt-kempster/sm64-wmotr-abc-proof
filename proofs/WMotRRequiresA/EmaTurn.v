(* ======================================================================= *)
(* EmaTurn.v -- MarioEnd.EMB (what the turn wants after his action) from    *)
(* the turn's start m0, ENTRY m0 m, and MarioFoot.MFw m m' with the frame   *)
(* world lvl_w m'.  emb_of asks two fields that are no frame facts, eb_vw   *)
(* (the view after, with the lids of before) and eb_ev (EV): EmaAfter; and  *)
(* part_bd at m0.                                                           *)
(*   s1_of     eb_s1, surfaces' objects                                     *)
(*   lo_en     gMarioState->marioObj is his slot at the entry m             *)
(*   pin_en    the save / camera pins at the entry m                        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug mario save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require FloorList ObjWorld ObjRing ObjLoop SurfXf BhvVM ClearKeep FfWorld CollSlots MarioFoot FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidView SavePin BuddyPlace BuddyEnv BuddyFit ObjLists NonTerWalk NonTerTurn SpawnWalk SpawnHold SlotUpd EnvUnl.
From SM64.Proofs.WMotRRequiresA Require SurfSo MarioRaw MarioRel MarioEnd EmaKeep EmaPost EmaSurf EmaRest EmaEmb.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MF := MarioFoot.
Module EE := EmaEmb.
Module NW := NonTerWalk.
Module MN := MarioEnd.
Set Default Timeout 120.

Lemma ring0_ne : forall (rs : list (list Z)) fs k, NoDup (concat rs ++ fs) -> In k (nth 0 rs []) -> In k (nth 4 rs [] ++ nth 9 rs []) -> False.
Proof.
  intros [ | r0 rt ] fs k Nd Ik I; [ destruct Ik | ]. cbn [concat] in Nd. cbn [nth] in Ik. rewrite <- app_assoc in Nd.
  refine (ObjRing.nodup_app_disj _ _ k Nd Ik (in_or_app _ _ _ (or_introl _))).
  apply in_app_or in I as [I | I]; cbn [nth] in I; exact (ObjRing.nth_in_concat _ _ _ I).
Qed.

(* a partition word is read below 2^32 (the array has 6144 bytes): obj_w carries it (ObjWorld.pca_ok) *)
Notation part_bd := ObjWorld.part_bd.
Section TURN.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la fl gol gmo bco bcc bnp : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Hypothesis HA : An m0.
Hypothesis Q : MarioRaw.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis D0 : MarioRel.DBG lp m0.
Hypothesis E : MN.ENTRY lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m.
Hypothesis F : MF.MFw G bm m m'.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Lw : FfWorld.lvl_w G m'.

Let Ow : OW.obj_w G bm m0 := NW.an_ow lp bm bc oc0 SafeB m0 HA.
Lemma ew : exists sdp gdi fs, OW.ow_core G pool la fl gol gmo sdp gdi bm m0 rs fs.
Proof.
  pose proof Ow as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) in R1. injection R1 as <-.
  exists sdp, gdi, fs. exact W.
Qed.
Lemma N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Proof. pose proof (NW.an_ph lp bm bc oc0 SafeB m0 HA) as (_ & _ & _ & (Hgn & _) & _). exact Hgn. Qed.
Let Ren : SurfXf.fr (MN.EN pool bcc k0) m0 m := proj1 (proj2 (proj2 (proj2 E))).
Lemma en_g : forall b ch z, b <> bcc -> b <> pool -> Mem.valid_block m0 b -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros b ch z N1 N2 V. apply (SurfXf.fr_load _ _ _ _ _ _ Ren V). intros i _ [X | (X & _)]; [ exact (N1 X) | exact (N2 X) ]. Qed.
Lemma en_s : forall id b ch z, id <> behavior_script._gCurBhvCommand -> id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof.
  intros id b ch z N1 N2 S. apply en_g; [ | | exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0) ]; intros ->.
  - exact (N1 (Genv.genv_vars_inj G _ _ S Hcc)).
  - exact (N2 (Genv.genv_vars_inj G _ _ S Hp)).
Qed.
Lemma en_gl : forall id ch, id <> behavior_script._gCurBhvCommand -> id <> OLP._gObjectPool -> gl G m ch id 0 = gl G m0 ch id 0.
Proof. intros id ch N1 N2. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. exact (en_s id b ch 0 N1 N2 S). Qed.
Lemma lo_en : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).
Proof.
  rewrite (en_s level_update._gMarioStates bm Mint32 MARIOOBJ_OFF ltac:(discriminate) ltac:(discriminate) Hbm).
  destruct ew as (sdp & gdi & fs & W). destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (kn & _ & Lm & Lb & _).
  rewrite (MarioRaw.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) in Lm. unfold OW.slot_v in *. rewrite Lm. exact Lb.
Qed.
Lemma pin_en : MarioRaw.pin0 lp m0 -> MarioRaw.pin0 lp m.
Proof.
  assert (Ct : rd_cut G m = rd_cut G m0).
  { unfold rd_cut. rewrite (en_gl camera._gCamera Mint32 ltac:(discriminate) ltac:(discriminate)). destruct (gl G m0 Mint32 camera._gCamera 0) as [[ | | | | | b o]|] eqn:L; try reflexivity.
    destruct (MarioRaw.gs_c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q b o L) as (Ng & _). pose proof (MarioRaw.g_cv lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0 Q b o L) as V.
    rewrite !CM.load_eq, (en_g b Mint8unsigned _ (fun X => Ng _ (eq_trans Hcc (f_equal Some (eq_sym X)))) (fun X => Ng _ (eq_trans Hp (f_equal Some (eq_sym X)))) V). reflexivity. }
  intros ((f & Lf & Rf) & (g & Lg & Hg) & A & B & C). split; [ | split; [ | split; [ | split ] ] ].
  - exists f. rewrite (en_gl save_file._gCurrSaveFileNum Mint16signed ltac:(discriminate) ltac:(discriminate)). exact (conj Lf Rf).
  - exists g. rewrite Ct, (en_gl camera._gCameraMovementFlags Mint16signed ltac:(discriminate) ltac:(discriminate)). exact (conj Lg Hg).
  - rewrite Ct. exact A.
  - unfold SavePin.rd_obj. rewrite (en_gl camera._sObjectCutscene Mint8unsigned ltac:(discriminate) ltac:(discriminate)). exact B.
  - rewrite Ct. exact C.
Qed.

Let Rn0 : OW.runs G pool m0 k0 behavior_data._bhvMario = true := MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Cg := EE.c_g lp bm pool bcc k0 m0 m m' Hp Hcc N0 Ren F.
Let Co := EE.c_o lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F U lo_en Rn0.
Let Ch := EE.c_h lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F lo_en Rn0.
Let Rn' := EE.run' lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F lo_en Rn0.
Lemma own_c : forall d ch, In (d, ch) FfKeepCheck.own_cells -> 502 <= d -> d + size_chunk ch <= 504 \/ 512 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m0 pool (k0 * OW.OSZ + d).
Proof.
  intros d ch I D1 D2 D3. rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 lo_en d ch I).
  apply (SurfXf.fr_load _ _ _ _ _ _ Ren (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)). intros i Hi [X | (_ & X)].
  - pose proof Hp as Hq. rewrite X in Hq. pose proof (Genv.genv_vars_inj G _ _ Hq Hcc) as Y. discriminate Y.
  - cbv beta in X. lia.
Qed.
Lemma ne_ring : forall k, In k (nth 4 rs [] ++ nth 9 rs []) -> k <> k0.
Proof.
  intros k I ->. destruct ew as (sdp & gdi & fs & W). destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _).
  pose proof (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Ik.
  exact (ring0_ne rs fs k0 Nd Ik I).
Qed.

(* no block grows: a partition word read at the entry was there at the start *)
Lemma pc_en : part_bd G m0 -> part_bd G m.
Proof.
  intros P id b z I S L.
  assert (Vb : Mem.valid_block m0 b) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0).
  assert (Nb : b <> bcc /\ b <> pool).
  { split; intros ->; [ pose proof (Genv.genv_vars_inj G _ _ S Hcc) as -> | pose proof (Genv.genv_vars_inj G _ _ S Hp) as -> ]; destruct I as [X | [X | []]]; discriminate X. }
  apply (P id b z I S). intros L0. apply L. rewrite <- L0. exact (en_g b Mint32 z (proj1 Nb) (proj2 Nb) Vb).
Qed.
(* eb_s1, as MarioCopy.cp_s1: ring 9 and its slots are not his; a removed lid is in the view after *)
Lemma s1_of : (forall v, rd_view G m0 = Some v -> exists w, rd_view G m' = Some w /\ v_lids w = v_lids v) -> HoldSame.SF lp m0 m' -> OW.rings m0 pool la = Some rs -> OW.rings m' pool la = Some rs ->
  HoldFrame.S1 lp pool la m0 -> HoldFrame.S1 lp pool la m'.
Proof.
  intros Vl Sf R0 R1 H s x O Es. destruct (HoldSame.sf_sobj lp m0 m' s Sf O) as (O0 & So). rewrite So in Es.
  destruct (H s x O0 Es) as [-> | (k & Hk & -> & (r0 & R9 & I9) & D)]; [ left; reflexivity | right ].
  rewrite R0 in R9. injection R9 as <-. exists k. split; [ exact Hk | split; [ reflexivity | split; [ exists rs; exact (conj R1 I9) | ] ] ].
  destruct D as [(g & L & T) | (v & l & Rv & I & P)]; [ left | right ].
  - exists g. split; [ | exact T ]. rewrite <- L. apply (Co k OW.O_FLAGS Mint16signed Hk (ne_ring k (in_or_app _ _ _ (or_intror I9)))).
    unfold MF.offist, OW.O_FLAGS, MF.MF_IST. cbn [size_chunk]. lia.
  - destruct (Vl v Rv) as (w & Rw & Ew). exists w, l. rewrite Ew. exact (conj Rw (conj I P)).
Qed.

(* what is asked beside the frame: the view after (EmaAfter) and part_bd, a partition word is read inside the partition, at
   the turn's start.  FOUND: nothing the frame carries says it, and HoldFrame.stat0, SO and SF speak of words at any offset *)
Theorem emb_of : HoldFrame.VW lp m' (fun v => MarioRaw.wfree v && HoldFrame.nod0 v && HoldFrame.lead v) ->
  (forall v, rd_view G m0 = Some v -> exists w, rd_view G m' = Some w /\ v_lids w = v_lids v) -> MarioRaw.EV lp m' -> part_bd G m0 ->
  MN.EMB lp pool la fl gol gmo bco bcc bnp PB no so k0 rs m0 m m'.
Proof.
  intros Vw Vl Ev' Pt0. pose proof (pc_en Pt0) as Pt. destruct ew as (sdp & gdi & fs & W). pose proof E as (Ls & St & _ & _ & _). pose proof Q as [Qh Qk Qi Qm Qx Qw Qg Qo Qn Qp Qb Qc Qs].
  pose proof Qh as (((_ & Qst & (Ps & Pc & _)) & _ & Qs1) & _ & Qpl & Qev & Qli & _ & Qmd & _).
  pose proof (EE.emb_frame lp bm pool la gmo bco bcc k0 m0 m m' Hp Hl Hmo Hco Hcc Rk0 N0 Ren F U lo_en Rn0 rs PB no bnp Qk Qi ne_ring Qm Qpl Qli Qg Snp Qn Qp Qb D0 St)
    as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13).
  assert (Kg : forall id b ch z, In id (save_file._gCurrSaveFileNum :: EnvUnl.two) -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z).
  { intros id b ch z I S. apply (Cg id b ch z); [ | exact S ]. unfold EnvUnl.two in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ vm_compute; reflexivity | ]). destruct I. }
  assert (Zb : forall id b z v, In id FloorList.part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some v -> 0 <= z <= Ptrofs.max_unsigned) by (intros id b z v I S L; apply (Pt id b z I S); rewrite L; discriminate).
  destruct (EmaSurf.surf_end lp bm PB no bnp m0 m m' Ow Snp Qn (MarioRel.l_l _ _ _ _ _ _ _ _ _ _ _ (proj1 Ls)) F Zb Kg) as (Y0 & Y1 & Y2 & Y3).
  assert (Ic : In k0 (concat rs)) by exact (ObjRing.nth_in_concat _ _ _ Qi).
  constructor.
  - exact (Y2 Qst).
  - exact (EmaRest.pin_mf lp bm m m' F (pin_en (conj Ps Pc))).
  - exact Vw.
  - exact (s1_of Vl Y0 (NonTerTurn.kb_r _ _ _ _ _ _ Qk) (NonTerTurn.kb_r _ _ _ _ _ _ X3) Qs1).
  - exact X1.
  - exact (Y3 Qev).
  - exact X2.
  - exact X3.
  - exact Qi.
  - exact X4.
  - exact X5.
  - apply (EmaRest.spw_mf lp pool la fl gol bco k0 m0 m' Hp Hl Hf Hgl Hco Rk0 Cg Co Ch) with (fs := fs).
    + exact (own_c 502 Mint16signed ltac:(unfold FfKeepCheck.own_cells; cbn [In]; tauto) ltac:(lia) ltac:(left; cbn [size_chunk]; lia) ltac:(cbn [size_chunk]; lia)).
    + exact (own_c 604 Mint32 ltac:(unfold FfKeepCheck.own_cells; cbn [In]; tauto) ltac:(lia) ltac:(right; lia) ltac:(cbn [size_chunk]; lia)).
    + exact (Ple_trans _ _ _ N0 (EE.c_n lp bm pool bcc k0 m0 m m' Ren F)).
    + exact (SlotUpd.bw_o _ _ _ _ _ Qb).
    + exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W)).
    + exact Qi.
    + exact (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k0 Ic).
    + exact (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
    + pose proof Qli as Oli. pose proof (NW.an_ph lp bm bc oc0 SafeB m0 HA) as Ph. eapply SpawnHold.opt_of; eassumption.
    + exact (BuddyEnv.be_pin _ _ Qev).
    + exact Lw.
    + intros j I6. split; [ intros ->; exact (CollWalk.nodup_disj rs 0 6 k0 (NoDup_app_remove_r _ _ (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W))) ltac:(discriminate) Qi I6) | ].
      destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6.
  - exact X6.
  - exact Y1.
  - exact X7.
  - exact X8.
  - exact X9.
  - intros b o L. apply (Qc b o). rewrite <- L. unfold gl. destruct (Genv.find_symbol G camera._gCamera) as [bk|] eqn:S; [ | reflexivity ].
    rewrite !CM.load_eq. symmetry. exact (Cg camera._gCamera bk Mint32 0 ltac:(vm_compute; reflexivity) S).
  - exact X10.
  - exact X11.
  - exact Ev'.
  - exact X12.
  - exact X13.
  - intros b S. rewrite (Kg level_update._sCurrPlayMode b Mint16signed 0 ltac:(unfold EnvUnl.two; cbn [In]; tauto) S). exact (Qmd b S).
Qed.
End TURN.
