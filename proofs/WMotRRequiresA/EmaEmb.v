(* ======================================================================= *)
(* EmaEmb.v -- EmaPost's frame hypotheses between the turn's start m0 and   *)
(* the end m' of execute_mario_action: from MarioEnd.EN (m0 to the entry m) *)
(* and MarioFoot.MFw (m to m').  emb_frame: the fields of MarioEnd.EMB that  *)
(* follow, with the same ring lists.                                        *)
(* His cursor cell is his script's at the entry m: no word writes it (run_m). *)
(* Not in it: eb_st eb_env eb_o (EmaSurf), eb_sv eb_vw eb_s1 eb_w eb_c eb_ev. *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script memory area debug behavior_data camera surface_load.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfXf MarioFoot CollSlots FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require LidPlace BuddyPlace ObjLists NonTerTurn SpawnWalk SlotUpd.
From SM64.Proofs.WMotRRequiresA Require MarioRel MarioEnd EmaKeep EmaPost.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OW := ObjWorld.
Module MF := MarioFoot.
Module OLP := object_list_processor.
Module EP := EmaPost.
Module EK := EmaKeep.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 60.

Section EE.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm pool la gmo bco bcc : block) (k0 : Z) (m0 m m' : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Hypothesis R : SurfXf.fr (MarioEnd.EN pool bcc k0) m0 m.
Hypothesis F : MF.MFw G bm m m'.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).
Hypothesis RUN0 : OW.runs G pool m0 k0 bhvM = true.

Lemma gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0). Qed.
Lemma pne : pool <> bcc.
Proof. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp Hcc) as E. discriminate E. Qed.
Lemma c_n : Ple (Mem.nextblock m0) (Mem.nextblock m').
Proof. exact (Ple_trans _ _ _ (proj1 R) (MF.mf_nb _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F)))). Qed.
Lemma pool_out : EP.gk_ok OLP._gObjectPool = false.
Proof. vm_compute. reflexivity. Qed.
Lemma c_g : forall id b ch z, EP.gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z.
Proof.
  intros id b ch z H S. pose proof H as H0. unfold EP.gk_ok in H. apply andb_prop in H as (H1 & H2).
  rewrite (EK.gk G bm m m' F id b ch z H1 S). apply (SurfXf.fr_load _ _ _ _ _ _ R (gv id b S)). intros i _ [E | (E & _)].
  - subst b. pose proof (Genv.genv_vars_inj G _ _ S Hcc) as ->. rewrite Pos.eqb_refl in H2. discriminate H2.
  - subst b. pose proof (Genv.genv_vars_inj G _ _ S Hp) as ->. rewrite pool_out in H0. discriminate H0.
Qed.
Lemma en_pool : forall k d ch, 0 <= k < OW.NSLOT -> 0 <= d -> d + size_chunk ch <= 608 ->
  (k <> k0 \/ d + size_chunk ch <= 140 \/ 512 <= d \/ d = 460 /\ size_chunk ch = 4) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d).
Proof.
  intros k d ch Rk D0 D1 D. apply (SurfXf.fr_load _ _ _ _ _ _ R (gv _ _ Hp)). change OW.OSZ with 608 in *. intros i Hi [E | (_ & X)]; [ exact (pne E) | ].
  cbv beta in X. change OW.OSZ with 608 in X. lia.
Qed.
Lemma run_m : OW.runs G pool m k0 bhvM = true.
Proof.
  rewrite <- RUN0. unfold OW.runs, OW.ld32. change OW.O_CMD with 460. rewrite !CM.load_eq, (en_pool k0 460 Mint32 Rk0) by (cbn [size_chunk]; lia). reflexivity.
Qed.
Lemma c_o : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d).
Proof.
  intros k d ch Rk N O. rewrite (EK.oth G bm pool k0 m m' F U Rk0 Lo k d ch Rk N O).
  destruct O as (O1 & O2 & _). exact (en_pool k d ch Rk O1 O2 (or_introl N)).
Qed.
Lemma c_h : forall d ch, In (d, ch) EP.hc -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m0 pool (k0 * OW.OSZ + d).
Proof.
  intros d ch I. assert (J : In (d, ch) FfKeepCheck.own_cells).
  { unfold EP.hc in I. cbn [In] in I. unfold FfKeepCheck.own_cells. cbn [In]. repeat (destruct I as [I | I]; [ rewrite <- I; tauto | ]). destruct I. }
  rewrite (EK.own G bm pool k0 m m' F Rk0 Lo d ch J). unfold EP.hc in I. cbn [In] in I.
  repeat (destruct I as [I | I]; [ injection I as <- <-; apply (en_pool k0 _ _ Rk0); cbn [size_chunk]; lia | ]). destruct I.
Qed.
Lemma own1 : forall d ch, existsb (fun x => Z.eqb (fst x) d) FfKeepCheck.own_cells = true -> In (d, ch) FfKeepCheck.own_cells ->
  Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
Proof. intros d ch _ I. exact (EK.own G bm pool k0 m m' F Rk0 Lo d ch I). Qed.
Ltac inl := unfold FfKeepCheck.own_cells; repeat (first [ left; reflexivity | right ]).
Lemma run' : OW.runs G pool m' k0 bhvM = true.
Proof. rewrite <- run_m. unfold OW.runs, OW.ld32. change OW.O_CMD with 460. rewrite !CM.load_eq, (own1 460 Mint32 eq_refl ltac:(inl)). reflexivity. Qed.
Lemma still' : LidPlace.bstill m pool (k0 * OW.OSZ) -> LidPlace.bstill m' pool (k0 * OW.OSZ).
Proof. intros (f & L & Z). exists f. split; [ rewrite (own1 140 Mint32 eq_refl ltac:(inl)); exact L | exact Z ]. Qed.
Lemma vmk' : MarioEnd.VMK pool bcc k0 m m'.
Proof.
  split.
  - intros ch q v L. rewrite (EK.gk G bm m m' F behavior_script._gCurBhvCommand bcc ch q ltac:(vm_compute; reflexivity) Hcc). exact L.
  - intros d v I L. assert (J : In (d, Mint32) FfKeepCheck.own_cells).
    { unfold MarioEnd.VMC in I. cbn [In] in I. unfold FfKeepCheck.own_cells. cbn [In]. repeat (destruct I as [I | I]; [ rewrite <- I; tauto | ]). destruct I. }
    rewrite (EK.own G bm pool k0 m m' F Rk0 Lo d Mint32 J). exact L.
Qed.
Notation KB := (NonTerTurn.KB lp pool la gmo).
Theorem emb_frame : forall rs PB no bnp, KB m0 rs -> In k0 (nth 0 rs []) -> (forall k, In k (nth 4 rs [] ++ nth 9 rs []) -> k <> k0) ->
  Mem.load Mint32 m0 gmo 0 = Some (OW.slot_v pool k0) -> BuddyPlace.bplace G m0 -> ObjLists.lists_ok G m0 -> SpawnWalk.GFP lp m0 ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no) -> Mem.valid_block m0 PB ->
  SlotUpd.BW lp pool bco k0 m0 -> MarioRel.DBG lp m0 -> LidPlace.bstill m pool (k0 * OW.OSZ) ->
  BuddyPlace.bplace G m' /\ ObjLists.lists_ok G m' /\ KB m' rs /\ Mem.load Mint32 m' gmo 0 = Some (OW.slot_v pool k0) /\ OW.runs G pool m' k0 bhvM = true
  /\ SpawnWalk.GFP lp m' /\ Mem.load Mint32 m' bnp 0 = Some (Vptr PB no) /\ Mem.valid_block m' PB /\ SlotUpd.BW lp pool bco k0 m'
  /\ (forall v, gl G m0 Mint32 camera._gCamera 0 = Some v -> gl G m' Mint32 camera._gCamera 0 = Some v)
  /\ LidPlace.bstill m' pool (k0 * OW.OSZ) /\ MarioRel.DBG lp m' /\ MarioEnd.VMK pool bcc k0 m m'.
Proof.
  intros rs PB no bnp Kb Ik Ne Mo Pl Li Gf Snp Ln Pv Bw D St. pose proof (NonTerTurn.kb_r _ _ _ _ _ _ Kb) as Vr.
  split; [ apply (EP.k_place lp pool la k0 m0 m' Hp Hl c_g c_o c_h run' RUN0 Pl Li); rewrite Vr; exact Ne | ].
  split; [ exact (EP.k_lists lp pool la gmo k0 m0 m' Hp Hl Hmo c_g c_o c_h run' RUN0 Li) | ].
  split; [ exact (EP.k_kb lp pool la gmo k0 m0 m' Hp Hl Hmo c_g c_o c_h run' rs Kb) | ].
  split; [ rewrite (c_g OLP._gMarioObject gmo Mint32 0 ltac:(vm_compute; reflexivity) Hmo); exact Mo | ].
  split; [ exact run' | split; [ exact (EP.k_gfp lp m0 m' c_g Gf) | ] ].
  split; [ rewrite (c_g surface_load._sSurfaceNodePool bnp Mint32 0 ltac:(vm_compute; reflexivity) Snp); exact Ln | ].
  split; [ exact (Plt_Ple_trans _ _ _ Pv c_n) | split; [ exact (EP.k_bw lp pool bco k0 m0 m' Hco Rk0 c_g c_o c_h Bw) | ] ].
  split; [ | split; [ exact (still' St) | split; [ | exact vmk' ] ] ].
  - intros v. unfold gl. destruct (Genv.find_symbol G camera._gCamera) as [b|] eqn:S; [ | intros X; exact X ].
    rewrite !CM.load_eq, (c_g camera._gCamera b Mint32 0 ltac:(vm_compute; reflexivity) S). intros X. exact X.
  - intros b S. rewrite (c_g debug._sDebugPage b Mint8signed 0 ltac:(vm_compute; reflexivity) S). exact (D b S).
Qed.
End EE.
