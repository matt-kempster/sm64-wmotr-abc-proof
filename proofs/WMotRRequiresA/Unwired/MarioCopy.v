(* ======================================================================= *)
(* MarioCopy.v -- copy_mario_state_to_object on the stage of Mario's turn    *)
(* (MarioRaw): MarioTurn's Hcopy.                                            *)
(*   copy_fr    the run, as a frame inside his own raw words (MarioRaw.OS)   *)
(*   cp_view    the view after it: MarioStage.cop, his object at the state's *)
(*              x and z; H there (CopyHold.copy_hold, MarioStage.copy_view)  *)
(*   cp_*       places, pins, S1 and `more' at the new view                  *)
(*   mid_copy   MID before gives GS after                                    *)
(* NEXT: MarioRel, MarioEnd (the loop and the whole turn)                    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop RenderAnim CollWalk SurfObj SurfLists SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd LidView SavePin HoldMore HoldKeep SurfMore SurfSame BuddyPlace BuddyEnv ObjLists NonTerWalk NonTerTurn OtherKeep SpawnWalk SpawnHold SlotUpd BoxHold CoinHold CopyHold ListRel.
From SM64.Proofs.WMotRRequiresA.Unwired Require SurfSo MarioKeep MarioTurn MarioStage MarioRaw.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OL := ObjLists.
Module HM := HoldMore.
Module NW := NonTerWalk.
Module NT := NonTerTurn.
Module MR := MarioRaw.
Notation fr := SurfXf.fr.
Notation cop := MarioStage.cop.
Set Default Timeout 60.

Section COPY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la fl bpg gol gmo bco bcc PB bnp : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation H5 := (NW.H5 lp bm bc oc0 SafeB pool la).
Notation KB := (NT.KB lp pool la gmo).
Notation SpW := (SpawnHold.SpW lp pool bco la fl gol k0).
Notation BW := (SlotUpd.BW lp pool bco k0).
Notation HK rs := (OtherKeep.Hk lp pool la PB no so rs k0).
Notation LK := (SurfSame.LK lp PB no).
Notation SF := (HoldSame.SF lp).
Notation SO := (SurfSo.SO lp).
Notation KD := (LidUpd.KDg pool k0).
Notation bhvM := behavior_data._bhvMario.
Notation still m := (LidPlace.bstill m pool oo).

Notation GS := (MR.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation GS0 := (MR.GS0 lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation MID := (MR.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation OS := (MR.OS pool k0).

Section CP.
Variables (rs : list (list Z)) (m m' : mem).
Hypothesis Q : GS0 rs m.
Hypothesis E : MR.EV lp m.
Variables (t : trace) (vr : val).
Hypothesis X : eval_funcall function_entry2 G m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr.
Let N0 : Ple (Genv.genv_next G) (Mem.nextblock m) := proj1 (MR.gs_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q).
Let V0 : exists v, rd_view G m = Some v /\ MR.wfree v && HF.nod0 v && HF.lead v = true := proj1 (proj2 (proj1 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))).
Let H0 : LidPlace.holdp G m := proj1 (proj1 (proj1 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))).
Lemma st_xz : forall v, rd_view G m = Some v -> exists b, Genv.find_symbol G OLP._gMarioStates = Some b /\ Mem.load Mfloat32 m b 60 = Some (Vsingle (v_sx v)) /\ Mem.load Mfloat32 m b 68 = Some (Vsingle (v_sz v)).
Proof.
  intros v R. unfold rd_view, gl in R. rewrite Hp, Hl in R. destruct (rd_unl G m); [ | discriminate R ].
  change level_update._gMarioStates with OLP._gMarioStates in R. destruct (Genv.find_symbol G OLP._gMarioStates) as [bms|]; [ | discriminate R ].
  rewrite !CM.load_eq in R. unfold M_PX, M_PZ in R. exists bms. split; [ reflexivity | ].
  repeat match type of R with match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate R end.
  injection R as <-. cbn [v_sx v_sz].
  assert (FS : forall x f, fs x = Some f -> x = Some (Vsingle f)) by (intros xx ff EE; destruct xx as [[]|]; try discriminate EE; injection EE as <-; reflexivity).
  split; apply FS; assumption.
Qed.
Lemma ne_i : forall i j bi bj, Genv.find_symbol G i = Some bi -> Genv.find_symbol G j = Some bj -> i <> j -> bi <> bj.
Proof. intros i j bi bj S1 S2 N <-. exact (N (Genv.genv_vars_inj G _ _ S1 S2)). Qed.
Let Cur : Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k0) := SlotUpd.bw_o _ _ _ _ _ (MR.gs_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q).
Let Mo : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0) := MR.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Lemma copy_fr : fr OS m m'.
Proof.
  destruct V0 as (v & V & _). destruct (st_xz v V) as (b & Sb & Lx & Lz).
  assert (NN : b <> bco /\ b <> gmo /\ b <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ exact (ne_i _ _ _ _ Sb Hco ltac:(discriminate)) | ]. split; [ exact (ne_i _ _ _ _ Sb Hmo ltac:(discriminate)) | ].
    split; [ exact (ne_i _ _ _ _ Sb Hp ltac:(discriminate)) | ]. split; [ exact (ne_i _ _ _ _ Hco Hp ltac:(discriminate)) | exact (ne_i _ _ _ _ Hmo Hp ltac:(discriminate)) ]. }
  destruct (CopyHold.copy_run G (ClearKeep.cenv_G lp H12) Hcm b bco gmo pool oo Sb Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m t m' vr _ _ Cur Mo Lx Lz X) as (F & _).
  refine (SurfXf.fr_impl _ _ _ _ _ F). intros b1 z _ (E1 & D). split; [ exact E1 | lia ].
Qed.
Notation R := copy_fr.
Notation g_r := (MR.g_r lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m Q).
Let K : HK rs m m' := MR.os_hk lp pool la PB no so Hp Hl k0 rs m m' R N0 g_r.
Let Kb := MR.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Ki := MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let F0 := R.
Lemma c_sf : SF m m'. Proof. eapply MR.os_sf; eassumption. Qed.
Lemma c_scr : OtherKeep.same_scr pool k0 m m'. Proof. eapply MR.os_scr; eassumption. Qed.
Lemma c_l4 : (0%nat <> 0%nat \/ LidUpd.KDg pool k0 NT.DH m m') /\ 0%nat <> 4%nat /\ 0%nat <> 9%nat. Proof. eapply MR.os_l4; eassumption. Qed.
Lemma c_off : CopyHold.off_pool G pool m. Proof. eapply MR.g_off; eassumption. Qed.
Lemma c_more : forall v, MR.e_more lp m v -> MR.e_more lp m' v. Proof. intros v. eapply MR.os_emore; eassumption. Qed.
Lemma c_9 : ~ In k0 (nth 9 rs []). Proof. eapply MR.g_9; eassumption. Qed.
Notation hk9 := (OtherKeep.hk9 lp pool la PB no so rs k0 m m').
Notation rr := (NT.rr lp pool la m m' k0 gmo PB no so rs Kb K c_scr).

(* H and the view *)
Lemma cp_view : forall v, rd_view G m = Some v -> hold G m' /\ rd_view G m' = Some (cop v).
Proof.
  intros v V. destruct V0 as (v1 & V1 & P). rewrite V in V1. injection V1 as <-. apply andb_prop in P as (P & P3). apply andb_prop in P as (P1 & P2).
  pose proof (HoldKeep.hold_v G m v (proj1 H0) V) as Hv.
  destruct (MarioStage.copy_view v Hv P2 P3 (proj1 (proj1 E v V))) as (U & _).
  destruct (CopyHold.copy_hold G (ClearKeep.cenv_G lp H12) Hcm bco pool k0 Hco Hp Hk0 m v t m' vr (proj1 H0) V
    (HoldKeep.apart_rings G m pool la gmo k0 rs Hp Hl Hmo g_r (NT.kb_nd _ _ _ _ _ _ Kb) Ki Mo) c_off N0 (conj Hp (ex_intro _ gmo (conj Hmo Mo))) Cur U X) as (_ & A & B).
  exact (conj A B).
Qed.
Lemma cp_vw : HF.VW lp m' (fun v => HF.weq v && HF.nod0 v && HF.lead v).
Proof.
  destruct V0 as (v & V & P). apply andb_prop in P as (P & P3). apply andb_prop in P as (P1 & P2).
  destruct (MarioStage.copy_view v (HoldKeep.hold_v G m v (proj1 H0) V) P2 P3 (proj1 (proj1 E v V))) as (_ & A & B & C).
  exists (cop v). split; [ exact (proj2 (cp_view v V)) | ]. rewrite A, B, C. reflexivity.
Qed.
Lemma cp_places : LidPlace.places G m'.
Proof.
  destruct (proj2 H0) as (p2 & l2 & lk & bk & Sp & Sl & RL & RB & HL & HB). rewrite Hp in Sp. injection Sp as <-. rewrite Hl in Sl. injection Sl as <-.
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 9%nat _ _ (or_intror eq_refl) RL) | split; [ exact (rr 9%nat _ _ (or_intror eq_refl) RB) | ] ] ] ].
  assert (KJ : forall id l j, ring_runs G m pool la 9 id = Some l -> In j l -> LidUpd.KDg pool j LidUpd.Dk m m').
  { intros id l j Rl Ij. pose proof (NT.nth_rr lp pool la m gmo rs Kb 9%nat id l ltac:(unfold OW.NLIST; lia) Rl j Ij) as I9. apply (hk9 9%nat j K (or_intror eq_refl) I9). intros ->. exact (c_9 I9). }
  split; intros j Ij; [ exact (OtherKeep.lid_kd pool m m' j (KJ _ _ j RL Ij) (HL j Ij)) | exact (OtherKeep.box_kd pool m m' j (KJ _ _ j RB Ij) (HB j Ij)) ].
Qed.
Lemma cp_hold : LidPlace.holdp G m'.
Proof. destruct V0 as (v & V & _). exact (conj (proj1 (cp_view v V)) cp_places). Qed.
Lemma cp_y : forall y, SavePin.hgt G m = Some (Vsingle y) -> Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y).
Proof.
  intros y Ly. destruct V0 as (v & V & _). destruct (st_xz v V) as (b & Sb & Lx & Lz).
  assert (NN : b <> bco /\ b <> gmo /\ b <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ exact (ne_i _ _ _ _ Sb Hco ltac:(discriminate)) | ]. split; [ exact (ne_i _ _ _ _ Sb Hmo ltac:(discriminate)) | ].
    split; [ exact (ne_i _ _ _ _ Sb Hp ltac:(discriminate)) | ]. split; [ exact (ne_i _ _ _ _ Hco Hp ltac:(discriminate)) | exact (ne_i _ _ _ _ Hmo Hp ltac:(discriminate)) ]. }
  unfold SavePin.hgt, gl in Ly. change level_update._gMarioStates with OLP._gMarioStates in Ly. rewrite Sb, CM.load_eq in Ly.
  exact (CopyHold.copy_run_y G (ClearKeep.cenv_G lp H12) Hcm b bco gmo pool oo Sb Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m t m' vr _ _ _ Cur Mo Lx Ly Lz X).
Qed.
Lemma cp_pins : SavePin.pins SavePin.Y_FL G m'.
Proof.
  destruct V0 as (v & V & _). pose proof (proj2 (cp_view v V)) as V'. pose proof (proj2 (proj2 (proj1 (proj1 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))))) as P.
  destruct P as (P1 & ((f & Lf & F1) & P2)). destruct E as (_ & (y & Ly & EY)).
  assert (KG : forall id x, id = save_file._gCurrSaveFileNum \/ id = CA._gCameraMovementFlags -> gl G m Mint16signed id 0 = Some x -> gl G m' Mint16signed id 0 = Some x)
    by (intros id x [-> | ->] L; (refine (NT.cg lp pool la m m' k0 PB no so rs Gl K _ _ _ _ _ L); vm_compute; reflexivity)).
  assert (C : rd_cut G m' = rd_cut G m) by (rewrite (SavePin.view_cut _ _ _ V), (SavePin.view_cut _ _ _ V'); reflexivity).
  assert (Oc : SavePin.rd_obj G m' = SavePin.rd_obj G m) by (rewrite (SavePin.view_obj _ _ _ V), (SavePin.view_obj _ _ _ V'); reflexivity).
  assert (Ly' : SavePin.hgt G m' = Some (Vsingle y)) by (refine (NT.cg lp pool la m m' k0 PB no so rs Gl K _ _ _ _ _ Ly); vm_compute; reflexivity).
  split; [ exact (SavePin.sav_pin_gl G m m' (fun x => KG _ x (or_introl eq_refl)) P1) | split; [ | split ] ].
  - split; [ | unfold SavePin.cut_no; rewrite C, Oc; exact P2 ]. exists f. rewrite C. exact (conj (KG _ _ (or_intror eq_refl) Lf) F1).
  - intros w W A. rewrite V' in W. injection W as <-. exists y. exact (conj Ly' (EY v V A)).
  - intros w W A. exists y. split; [ exact Ly' | ]. exists pool, k0. split; [ exact Hp | split; [ exact Hk0 | split ] ].
    + refine (NT.cg lp pool la m m' k0 PB no so rs Gl K _ _ _ _ _ _); [ vm_compute; reflexivity | unfold gl; rewrite Hmo, CM.load_eq; exact Mo ].
    + exact (cp_y y Ly).
Qed.
Notation c9 := (NT.c9 lp pool la m m' k0 gmo PB no so rs 0%nat Kb Ki c_l4 K).
Lemma cp_s1 : HF.S1 lp pool la m'.
Proof.
  pose proof (proj2 (proj2 (proj1 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)))) as H.
  intros s x O Es. destruct (HoldSame.sf_sobj lp m m' s c_sf O) as (O0 & So). rewrite So in Es. destruct (H s x O0 Es) as [-> | (k & Hk & -> & R9 & D)]; [ left; reflexivity | right ].
  exists k. destruct (NT.r9k lp pool la m m' k0 gmo PB no so rs Kb K k R9) as (R9' & I9). split; [ exact Hk | split; [ reflexivity | split; [ exact R9' | ] ] ].
  destruct D as [(g & L & T) | (v & l & Rv & I & P)]; [ left | right ].
  - exists g. split; [ | exact T ]. apply (c9 9%nat k); [ right; reflexivity | exact I9 | vm_compute; reflexivity | exact L ].
  - exists (cop v), l. exact (conj (proj2 (cp_view v Rv)) (conj I P)).
Qed.
Notation miss := (NT.t_miss lp m m' c_sf).
Lemma cp_offat : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m c at_ -> HM.off_at G m' c at_.
Proof.
  intros c at_ Hc H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (miss c hd s x y z q Wh Ol Hc) as (W0 & O0 & T). exact (T (H hd s x y z q W0 O0 A1 A2 A3 A4)).
Qed.
Lemma cp_box : HM.his_box G m -> HM.his_box G m'.
Proof.
  intros (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh). change (Genv.find_symbol G OLP._gMarioObject = Some bg) in Sg. rewrite Hmo in Sg. injection Sg as <-.
  rewrite Mo in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
  assert (Ku : Ptrofs.unsigned (Ptrofs.repr oo) = oo) by (apply Ptrofs.unsigned_repr; rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia). rewrite Ku in Lr, Lh.
  exists gmo, pool, (Ptrofs.repr oo), r, h. rewrite Ku. split; [ exact Hmo | split; [ | split; [ | split; [ exact Br | split; [ | exact Bh ] ] ] ] ].
  - exact (eq_trans (MR.os_g lp pool Hp k0 m m' R N0 OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) Hmo) Mo).
  - refine (eq_trans (MR.os_p lp pool Hp k0 m m' R N0 Mfloat32 (oo + O_HRAD) _) Lr). unfold O_HRAD. cbn [size_chunk]. lia.
  - refine (eq_trans (MR.os_p lp pool Hp k0 m m' R N0 Mfloat32 (oo + HM.O_HHGT) _) Lh). unfold HM.O_HHGT. cbn [size_chunk]. lia.
Qed.
Lemma cp_more : HM.more G m'.
Proof.
  destruct (proj1 (proj2 (MR.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))) as (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & _ & W3) & _ & Hb0 & Dl).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  destruct (c_more v (proj2 (proj1 E v Rv))) as (Hy & W2).
  exists (cop v), pool, la, bk. split; [ exact (proj2 (cp_view v Rv)) | split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 4%nat BUDS bk (or_introl eq_refl) Rb) | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. pose proof (NT.nth_rr lp pool la m gmo rs Kb 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) Rb k I) as I4. destruct (Bt k I) as ((ty & Lt & D) & Dn). split; [ exists ty | apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Dn ] ].
    split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Lt ] | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
    apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Ls ].
  - split; [ exact (cp_offat _ _ (or_introl eq_refl) W1) | split; [ exact W2 | ] ].
    intros hd s x y z q Wh Ol A1 A2 A3 A4. destruct (miss _ hd s x y z q Wh Ol (or_introl eq_refl)) as (W0 & O0 & T). exact (T (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - exact Hy.
  - exact (cp_box Hb0).
  - intros D. destruct (Dl D) as (N1 & _ & L23 & bs & y & Sb & Ly & By). split; [ exact N1 | split; [ exact N1 | split; [ exact L23 | ] ] ].
    exists bs, y. split; [ exact Sb | split; [ | exact By ] ].
    exact (eq_trans (MR.os_g lp pool Hp k0 m m' R N0 level_update._gMarioStates bs Mfloat32 HM.M_PY ltac:(discriminate) Sb) Ly).
Qed.
Theorem copy_gs : GS rs m'.
Proof.
  refine (MR.os_gs lp bm bc oc0 SafeB pool la fl bpg gol gmo bco bcc PB bnp no so Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Gl k0 Hk0 rs m Q m' R (SavePin.pins SavePin.Y_FL G) HF.weq cp_hold cp_pins cp_vw cp_s1 cp_more).
Qed.
End CP.

Lemma no_args : forall (f : function) m vs t m' vr, fn_params f = [] -> eval_funcall function_entry2 G m (Internal f) vs t m' vr -> vs = [].
Proof.
  intros f m vs t m' vr P X. inv X. match goal with Y : function_entry2 _ _ _ _ _ _ _ |- _ => inv Y end.
  match goal with Y : bind_parameter_temps _ _ _ = Some _ |- _ => rewrite P in Y; destruct vs; [ reflexivity | discriminate Y ] end.
Qed.
Lemma fd_olp : forall g f bf fd, (prog_defmap OLP.prog) ! g = Some (Gfun (Internal f)) -> Genv.find_symbol G g = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> fd = Internal f.
Proof.
  intros g f bf fd D S F. destruct (linkorder_resolves_funct lp OLP.prog g f (OP.LO_olp lp H12) D) as (b' & S' & F').
  unfold lp_ge in S, F. rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->. reflexivity.
Qed.
(* MarioTurn's Hcopy *)
Theorem mid_copy : OP.call_rel G MID (fun m => exists rs, GS rs m) OLP._copy_mario_state_to_object.
Proof.
  intros bf fd m vs t m' vr S F ((rs & Q) & E) X. pose proof (fd_olp OLP._copy_mario_state_to_object OLP.f_copy_mario_state_to_object bf fd ltac:(vm_compute; reflexivity) S F) as ->.
  pose proof (no_args OLP.f_copy_mario_state_to_object m vs t m' vr eq_refl X) as ->. exists rs. exact (copy_gs rs m m' Q E t vr X).
Qed.
End COPY.
