(* ======================================================================= *)
(* EmaEnt.v -- the premises of EmaAll.ema_HM and EmaAfter.ema_after at the   *)
(* memory m execute_mario_action is called in, from the turn's start m0      *)
(* (NonTerWalk.H5 at Sn0) and MarioEnd.ENTRY m0 m.                           *)
(*   en_ld     every cell of the pool outside EN reads the same              *)
(*   en_view en_hold en_more en_low en_etop en_apart                         *)
(*   en_ct     contact_near, bud_rad, bud_y, from TalkNear.contact_ex at m0  *)
(*   en_text   text_bud, from EmaQuiet.text_live at m0                       *)
(* Asked: his object's x and z are not astronomically large at m0 (TouchNear.big) *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug mario save_file.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require FpuValue FloorList ObjWorld ObjRing ObjLoop SurfXf BhvVM ClearKeep FfWorld CollSlots CollWalk CollBud MarioFoot FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidView SavePin BuddyPlace BuddyGeo BuddyEnv BuddyFit ObjLists HoldMore HoldKeep OtherKeep NonTerWalk NonTerTurn SpawnWalk SpawnHold SlotUpd SurfSame EnvUnl.
From SM64.Proofs.WMotRRequiresA.Unwired Require SurfSo MarioCou MarioKeep MarioRaw MarioRel MarioEnd EmaKeep EmaPost EmaEmb EmaTurn TalkStart TouchNear TalkNear EmaQuiet.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MF := MarioFoot.
Module NW := NonTerWalk.
Module NT := NonTerTurn.
Module MN := MarioEnd.
Module MR := MarioRaw.
Module HM := HoldMore.
Module EP := EmaPost.
Module HF := HoldFrame.
Set Default Timeout 120.

Section ENT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis SV : FpuValue.sqrtf_value.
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
Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m : mem).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Hypothesis HA : An m0.
Hypothesis H50 : NW.H5 lp bm bc oc0 SafeB pool la HF.Sn0 m0.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Q : MR.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis E : MN.ENTRY lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m.

Let Ow : OW.obj_w G bm m0 := NW.an_ow lp bm bc oc0 SafeB m0 HA.
Let N0 : Ple (Genv.genv_next G) (Mem.nextblock m0) := EmaTurn.N0 lp bm bc oc0 SafeB m0 HA.
Let Ren : SurfXf.fr (MN.EN pool bcc k0) m0 m := proj1 (proj2 (proj2 (proj2 E))).
Let Kb := MR.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Ki := MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Mo0 : Mem.load Mint32 m0 gmo 0 = Some (OW.slot_v pool k0) := MR.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let RUN0 : OW.runs G pool m0 k0 behavior_data._bhvMario = true := MR.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Vr : OW.rings m0 pool la = Some rs := NT.kb_r _ _ _ _ _ _ Kb.
Lemma ku : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) = k0 * OW.OSZ.
Proof. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. unfold OW.OSZ, OW.NSLOT in *. lia. Qed.
Lemma en_s : forall id b ch z, id <> behavior_script._gCurBhvCommand -> id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. eapply EmaTurn.en_s; eassumption. Qed.
Lemma en_gl : forall id ch z, id <> behavior_script._gCurBhvCommand -> id <> OLP._gObjectPool -> gl G m ch id z = gl G m0 ch id z.
Proof. intros id ch z N1 N2. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. exact (en_s id b ch z N1 N2 S). Qed.
Lemma en_ld : forall k d ch, 0 <= k < OW.NSLOT -> 0 <= d -> d + size_chunk ch <= 608 ->
  (k <> k0 \/ d + size_chunk ch <= 140 \/ 512 <= d \/ d = 460 /\ size_chunk ch = 4 \/ 160 <= d /\ d + size_chunk ch <= 336) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d).
Proof.
  intros k d ch Rk D0 D1 D. apply (SurfXf.fr_load _ _ _ _ _ _ Ren (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)). change OW.OSZ with 608 in *.
  intros i Hi [X | (_ & X)]; [ pose proof Hp as Hq; rewrite X in Hq; pose proof (Genv.genv_vars_inj G _ _ Hq Hcc) as Y; discriminate Y | ]. cbv beta in X. change OW.OSZ with 608 in X. lia.
Qed.
(* EmaPost's three frame facts, m0 to m *)
Lemma f_g : forall id b ch z, EP.gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros id b ch z I S. apply (en_s id b ch z); [ intros -> | intros -> | exact S ]; vm_compute in I; discriminate I. Qed.
Lemma f_o : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d).
Proof. intros k d ch Rk N (O1 & O2 & _). exact (en_ld k d ch Rk O1 O2 (or_introl N)). Qed.
Lemma f_h : forall d ch, In (d, ch) EP.hc -> Mem.load ch m pool (k0 * OW.OSZ + d) = Mem.load ch m0 pool (k0 * OW.OSZ + d).
Proof. intros d ch I. unfold EP.hc in I. cbn [In] in I. repeat (destruct I as [I | I]; [ injection I as <- <-; apply (en_ld k0 _ _ Rk0); cbn [size_chunk]; lia | ]). destruct I. Qed.
Lemma en_run : forall k id, 0 <= k < OW.NSLOT -> OW.runs G pool m k id = OW.runs G pool m0 k id.
Proof.
  intros k id Rk. unfold OW.runs, OW.ld32. change OW.O_CMD with 460. rewrite !CM.load_eq, (en_ld k 460 Mint32 Rk) by (cbn [size_chunk]; lia). reflexivity.
Qed.
Lemma f_run : OW.runs G pool m k0 behavior_data._bhvMario = true.
Proof. rewrite (en_run k0 _ Rk0). exact RUN0. Qed.
Lemma en_rings : OW.rings m pool la = Some rs.
Proof. rewrite <- Vr. exact (EP.k_rings lp pool la k0 m0 m Hl f_g f_o f_h). Qed.
Lemma en_rr : forall i id, (i < OW.NLIST)%nat -> ring_runs G m pool la i id = ring_runs G m0 pool la i id.
Proof. intros i id Hi. unfold ring_runs. rewrite (ObjLoop.rings_nth _ _ _ _ en_rings i Hi), (ObjLoop.rings_nth _ _ _ _ Vr i Hi). f_equal. apply filter_ext_in. intros k I.
  exact (en_run k id (ObjLoop.ring_k _ _ _ _ i k Vr Hi I)). Qed.
Lemma en_mo : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0).
Proof. rewrite (en_s OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) ltac:(discriminate) Hmo). exact Mo0. Qed.
Lemma en_lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).
Proof. eapply EmaTurn.lo_en; eassumption. Qed.
Lemma lo0 : Mem.load Mint32 m0 bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).
Proof. rewrite <- (en_s level_update._gMarioStates bm Mint32 MARIOOBJ_OFF ltac:(discriminate) ltac:(discriminate) Hbm). exact en_lo. Qed.
Lemma en_gm : gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Proof. unfold gl. rewrite Hmo, CM.load_eq, en_mo, en_lo. reflexivity. Qed.
Lemma gm0 : gl G m0 Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m0 bm MARIOOBJ_OFF.
Proof. unfold gl. rewrite Hmo, CM.load_eq, Mo0, lo0. reflexivity. Qed.
Lemma ms_eq : forall x p mo, Mem.load Mint32 x gmo 0 = Some (OW.slot_v pool k0) -> HoldKeep.mslot G x p mo -> p = pool /\ mo = Ptrofs.repr (k0 * OW.OSZ).
Proof.
  intros x p mo L (Sp & g & Sg & Lg). change (Genv.find_symbol G OLP._gObjectPool = Some p) in Sp. rewrite Hp in Sp. injection Sp as <-.
  change (Genv.find_symbol G OLP._gMarioObject = Some g) in Sg. rewrite Hmo in Sg. injection Sg as <-. rewrite L in Lg. injection Lg as <-. split; reflexivity.
Qed.
Lemma en_ms : forall p mo, HoldKeep.mslot G m p mo -> mo = Ptrofs.repr (k0 * OW.OSZ).
Proof. intros p mo M. exact (proj2 (ms_eq m p mo en_mo M)). Qed.
Lemma ms_0 : forall p mo, HoldKeep.mslot G m p mo -> HoldKeep.mslot G m0 p mo.
Proof. intros p mo M. destruct (ms_eq m p mo en_mo M) as (-> & ->). split; [ exact Hp | exists gmo; split; [ exact Hmo | exact Mo0 ] ]. Qed.
Lemma en_apart : HoldKeep.apart G m.
Proof. exact (HoldKeep.apart_rings G m pool la gmo k0 rs Hp Hl Hmo en_rings (NT.kb_nd _ _ _ _ _ _ Kb) Ki en_mo). Qed.

(* the view, H *)
Let Lc := proj1 (proj1 E).
Let K : OtherKeep.Hk lp pool la PB no so rs k0 m0 m := MarioRel.l_k _ _ _ _ _ _ _ _ _ _ _ Lc.
Let Lk : SurfSame.LK lp PB no m0 m := MarioRel.l_l _ _ _ _ _ _ _ _ _ _ _ Lc.
Lemma en_dm : LidUpd.KDg pool k0 MarioKeep.DM m0 m.
Proof. intros ch d v W L. apply (MarioRel.l_d _ _ _ _ _ _ _ _ _ _ _ Lc ch d v); [ | exact L ]. intros i Hi. pose proof (W i Hi) as X. unfold MarioKeep.DM in X. unfold MN.DA. lia. Qed.
Lemma en_scr : OtherKeep.same_scr pool k0 m0 m.
Proof.
  destruct (EP.run_word lp pool k0 m0 RUN0) as (b & o & _ & L). exists b, o, o. split; [ exact L | ]. rewrite <- L. apply (en_ld k0 460 Mint32 Rk0); cbn [size_chunk]; lia.
Qed.
Let Vc := MR.g_vc lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0 Q.
Let N9 := MR.g_9 lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0 Q.
Let Nl := MR.g_nr lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0 Q OW.LIDS ltac:(discriminate).
Let Nb := MR.g_nr lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0 Q BUDS ltac:(discriminate).
Let Ck := MR.gs_c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let So := MR.gs_o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Ln := MR.gs_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Lemma en_view : forall v, rd_view G m0 = Some v -> rd_view G m = Some v.
Proof. intros v. exact (MarioKeep.view_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Ki Mo0 Ck Nl Nb m v K en_dm en_scr). Qed.
Lemma en_sf : SF lp m0 m.
Proof. exact (SurfSo.so_sf lp PB no bnp Snp m0 m So Ln Lk). Qed.
Lemma en_hold : hold G m.
Proof.
  assert (Sd : OtherKeep.SDk lp pool k0 m0 m) by (eapply MR.so_sd; eassumption).
  exact (proj1 (MarioKeep.hold_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Ki Mo0 Ck N9 Nl Nb m K en_dm en_scr Sd (proj1 (proj1 (proj1 H50))))).
Qed.
Lemma k9 : forall j d ch, In j (nth 4 rs []) \/ In j (nth 9 rs []) -> 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (j * OW.OSZ + d) = Mem.load ch m0 pool (j * OW.OSZ + d).
Proof.
  intros j d ch I D0 D1. assert (I2 : In j (nth 4 rs [] ++ nth 9 rs [])) by (apply in_or_app; exact I).
  assert (Rj : 0 <= j < OW.NSLOT) by (destruct I as [I | I]; [ exact (ObjLoop.ring_k _ _ _ _ 4%nat j Vr ltac:(unfold OW.NLIST; lia) I) | exact (ObjLoop.ring_k _ _ _ _ 9%nat j Vr ltac:(unfold OW.NLIST; lia) I) ]).
  apply (en_ld j d ch Rj D0 D1). left. intros ->. destruct (EmaTurn.ew lp bm bc oc0 SafeB pool la fl gol gmo bco bnp Hp Hl Hf Hgl Hmo PB no so k0 rs m0 HA Q) as (sdp & gdi & fs & W).
  exact (EmaTurn.ring0_ne rs fs k0 (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W)) Ki I2).
Qed.
Lemma en_miss : forall c hd s x y z r, HM.wall_hd G m c hd -> on_list m hd s -> c = HM.C_STRIP \/ c = HM.C_ENTRY ->
  HM.wall_hd G m0 c hd /\ on_list m0 hd s /\ (WallOff.smiss m0 s x y z r -> WallOff.smiss m s x y z r).
Proof. exact (NT.t_miss lp m0 m en_sf). Qed.
Lemma en_box : HM.his_box G m0 -> HM.his_box G m.
Proof.
  intros (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh). change (Genv.find_symbol G OLP._gMarioObject = Some bg) in Sg. rewrite Hmo in Sg. injection Sg as <-.
  rewrite Mo0 in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-. rewrite ku in Lr, Lh. pose proof (proj1 (proj2 (proj2 E))) as [KH | (F1 & F2)].
  - exists gmo, pool, (Ptrofs.repr (k0 * OW.OSZ)), r, h. rewrite ku. split; [ exact Hmo | split; [ exact en_mo | split; [ | split; [ exact Br | split; [ | exact Bh ] ] ] ] ].
    + apply (KH Mfloat32 504 _); [ intros i Hi; cbn [size_chunk] in Hi; lia | exact Lr ].
    + apply (KH Mfloat32 508 _); [ intros i Hi; cbn [size_chunk] in Hi; lia | exact Lh ].
  - exists gmo, pool, (Ptrofs.repr (k0 * OW.OSZ)), (Float32.of_int (Int.repr 37)), (Float32.of_int (Int.repr 160)). rewrite ku.
    split; [ exact Hmo | split; [ exact en_mo | split; [ exact F1 | split; [ vm_compute; reflexivity | split; [ exact F2 | vm_compute; reflexivity ] ] ] ] ].
Qed.
Lemma en_more : HM.more G m.
Proof.
  destruct (proj1 (proj2 H50)) as (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & Hb & Hd).
  change (Genv.find_symbol G OLP._gObjectPool = Some p1) in Sp1. change (Genv.find_symbol G OLP._gObjectListArray = Some l1) in Sl1. rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  assert (Ys : forall b x, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 m0 b HM.M_PY = Some x -> Mem.load Mfloat32 m b HM.M_PY = Some x)
    by (intros b x S L; rewrite (en_s level_update._gMarioStates b Mfloat32 _ ltac:(discriminate) ltac:(discriminate) S); exact L).
  exists v, pool, la, bk. split; [ exact (en_view v Rv) | split; [ exact Hp | split; [ exact Hl | split; [ rewrite en_rr by (unfold OW.NLIST; lia); exact Rb | split; [ | split; [ | split; [ | split; [ exact (en_box Hb) | ] ] ] ] ] ] ] ].
  - intros k I. pose proof (NT.nth_rr lp pool la m0 gmo rs Kb 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) Rb k I) as I4. destruct (Bt k I) as ((ty & Lt & D) & Dn). split.
    + exists ty. split; [ rewrite <- Lt; apply (k9 k); [ left; exact I4 | vm_compute; discriminate | vm_compute; discriminate ] | ].
      destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
      rewrite <- Ls. apply (k9 k); [ left; exact I4 | vm_compute; discriminate | vm_compute; discriminate ].
    + rewrite <- Dn. apply (k9 k); [ left; exact I4 | vm_compute; discriminate | vm_compute; discriminate ].
  - assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m0 c at_ -> HM.off_at G m c at_).
    { intros c at_ Hc H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (en_miss c hd s x y z q Wh Ol Hc) as (W0 & O0 & T). exact (T (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ intros U N X; exact (Off _ _ (or_intror eq_refl) (W2 U N X)) | ] ].
    intros hd s x y z q Wh Ol A1 A2 A3 A4. destruct (en_miss _ hd s x y z q Wh Ol (or_introl eq_refl)) as (W0 & O0 & T). exact (T (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. destruct (Hy T) as (bs & y & Sb & Ly & By). exists bs, y. exact (conj Sb (conj (Ys bs _ Sb Ly) By)).
  - intros D. destruct (Hd D) as (D1 & D2 & L & bs & y & Sb & Ly & By). split; [ exact D1 | split; [ exact D2 | split; [ exact L | ] ] ]. exists bs, y. exact (conj Sb (conj (Ys bs _ Sb Ly) By)).
Qed.
(* the stage's view facts *)
Lemma en_v0 : exists v, rd_view G m0 = Some v /\ rd_view G m = Some v /\ HF.weq v = true /\ HF.gent v = true /\ HF.nod0 v = true /\ HF.lead v = true.
Proof.
  destruct H50 as ((_ & (v & Rv & P) & _) & _). exists v. apply andb_prop in P as (P & P4). apply andb_prop in P as (P & P3). apply andb_prop in P as (P1 & P2).
  exact (conj Rv (conj (en_view v Rv) (conj P1 (conj P2 (conj P3 P4))))).
Qed.
Lemma en_low : SavePin.low_y SavePin.Y_ENT G m.
Proof.
  destruct en_v0 as (v & R0 & R1 & _). destruct H50 as (((_ & _ & (_ & _ & Lw & _)) & _) & _).
  intros w Rw A. rewrite R1 in Rw. injection Rw as <-. destruct (Lw v R0 A) as (y & Hy & Ly). exists y. split; [ | exact Ly ].
  unfold SavePin.hgt in *. rewrite en_gl by discriminate. exact Hy.
Qed.
Lemma en_etop : BuddyGeo.etop G m.
Proof. destruct H50 as (_ & _ & _ & Ev & _). exact (sf_c _ _ _ en_sf _ _ _ _ _ (proj2 (proj2 (BuddyEnv.be_flr _ _ Ev)))). Qed.

(* the detection's facts *)
Lemma co_0 : forall mo k, mo = Ptrofs.repr (k0 * OW.OSZ) -> TalkStart.collided m pool mo k -> TalkStart.collided m0 pool mo k.
Proof.
  intros mo k -> (n & i & Lk0 & Ri & I4 & Li). rewrite ku in Lk0, Li. exists n, i. rewrite ku. change NUMCOLL_OFF with 118 in *. change COLL_OFF with 120 in *.
  rewrite (en_ld k0 118 Mint16signed Rk0) in Lk0 by (cbn [size_chunk]; lia). split; [ exact Lk0 | split; [ exact Ri | split; [ exact I4 | ] ] ].
  rewrite <- Z.add_assoc in Li |- *. rewrite (en_ld k0 (120 + 4 * i) Mint32 Rk0) in Li by (cbn [size_chunk]; lia). exact Li.
Qed.
Lemma ab_0 : forall p mo k, TalkStart.a_bud G m p mo k -> TalkStart.a_bud G m0 p mo k /\ p = pool /\ mo = Ptrofs.repr (k0 * OW.OSZ) /\ k <> k0.
Proof.
  intros p mo k (M & Rk & Ne & Ru). destruct (ms_eq m p mo en_mo M) as (-> & ->). rewrite (en_run k _ Rk) in Ru.
  split; [ exact (conj (ms_0 _ _ M) (conj Rk (conj Ne Ru))) | split; [ reflexivity | split; [ reflexivity | ] ] ]. intros ->. exact (Ne ku).
Qed.
Lemma ir_0 : forall k, HoldKeep.in_ring G m pool k <-> HoldKeep.in_ring G m0 pool k.
Proof.
  intros k. split; intros (l1 & bk & Sl & Rb & I); exists l1, bk; (split; [ exact Sl | split; [ | exact I ] ]); change (Genv.find_symbol G OLP._gObjectListArray = Some l1) in Sl; rewrite Hl in Sl; injection Sl as <-.
  - rewrite en_rr in Rb by (unfold OW.NLIST; lia). exact Rb.
  - rewrite en_rr by (unfold OW.NLIST; lia). exact Rb.
Qed.
Lemma en_ct : forall v, rd_view G m0 = Some v -> TouchNear.big (v_ox v) -> TouchNear.big (v_oz v) ->
  TalkStart.contact_near G m v /\ TalkStart.bud_rad v /\ TalkStart.bud_y G m.
Proof.
  intros v Rv Bx Bz. destruct H50 as (((Hd & _ & (_ & _ & _ & Sy)) & _) & Mr & Pl & _ & Li & _ & Cb).
  destruct (TalkNear.contact_ex lp bm m0 v H12 SV Hbm Rv (HoldKeep.hold_v G m0 v (proj1 Hd) Rv) gm0 Ow Mr Pl Li Sy Cb Bx Bz) as (CN & RA & BY).
  split; [ | split; [ exact RA | ] ].
  - intros p mo k B C. destruct (ab_0 p mo k B) as (B0 & -> & Em & _). destruct (CN pool mo k B0 (co_0 mo k Em C)) as (I & X & Z & b & y & Sb & Ly & By).
    split; [ exact (proj2 (ir_0 k) I) | split; [ exact X | split; [ exact Z | ] ] ]. exists b, y. split; [ exact Sb | split; [ | exact By ] ].
    rewrite (en_s level_update._gMarioStates b Mfloat32 _ ltac:(discriminate) ltac:(discriminate) Sb). exact Ly.
  - intros p mo k B I (y & Iy & Ly). destruct (ab_0 p mo k B) as (B0 & -> & Em & Nk). apply (BY pool mo k B0 (proj1 (ir_0 k) I)). exists y. split; [ exact Iy | ].
    rewrite <- Ly. symmetry. apply (en_ld k O_POSY Mfloat32 (proj1 (proj2 B))); [ vm_compute; discriminate | vm_compute; discriminate | left; exact Nk ].
Qed.
Lemma en_text : EmaQuiet.text_bud G m.
Proof.
  assert (CL : CollWalk.coll_live G bm m0).
  { destruct H50 as (_ & _ & _ & _ & _ & _ & Cb). intros p l r mo n i S1 S2 R M N I. destruct (Cb p l r mo n i S1 S2 R M N I) as (j & Rj & Oj & Lj & _). exists j. exact (conj Rj (conj (CollWalk.on_coll_c r j Oj) Lj)). }
  assert (T0 : EmaQuiet.text_bud G m0) by (eapply EmaQuiet.text_live with (km := k0); try eassumption; [ exact gm0 | intros p mo M; exact (proj2 (ms_eq m0 p mo Mo0 M)) ]).
  intros p mo k M Rk C L. destruct (ms_eq m p mo en_mo M) as (-> & Em). rewrite (en_run k _ Rk). apply (T0 pool mo k (ms_0 _ _ M) Rk (co_0 mo k Em C)).
  rewrite <- L. symmetry. apply (en_ld k O_INTERACT_TYPE Mint32 Rk); [ vm_compute; discriminate | vm_compute; discriminate | ].
  right. right. right. right. split; vm_compute; discriminate.
Qed.
End ENT.
