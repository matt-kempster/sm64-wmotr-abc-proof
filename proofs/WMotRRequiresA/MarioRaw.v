(* ======================================================================= *)
(* MarioRaw.v -- the stage of Mario's turn after execute_mario_action, and   *)
(* the store of the result in raw word 27 (MarioTurn's Hraw).                *)
(*   GS     what is known of a memory inside his turn: H5 at Sn1, KB, his    *)
(*          object is the running slot k0, SpW, GFP, SO, BW, the camera off  *)
(*          the pools (cam_ok), his object still (bstill)                   *)
(*   EV     what the copy asks of the state beside it (e_box; and at the     *)
(*          view after the copy: his y, and no wall at the entry)            *)
(*   OS     his own raw words 2..45: both raw 27 and the copy write inside   *)
(*          it.  os_*: one field each, through a step that writes only there *)
(*   os_gs  so GS, less what the view says (H5's holdp, S1, more, pins)      *)
(*   raw_gs GS and EV through the raw word: Hraw                             *)
(* LST is not asked: SDk comes from the surface clause (so_sd).              *)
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
From SM64.Proofs.WMotRRequiresA Require SurfSo MarioKeep MarioTurn MarioStage.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OL := ObjLists.
Module HM := HoldMore.
Module NW := NonTerWalk.
Module NT := NonTerTurn.
Module RA := RenderAnim.
Notation fr := SurfXf.fr.
Set Default Timeout 60.

(* the statement *)
Definition RAWS : statement := Ssequence (Sset OLP._t'7 (Evar OLP._gCurrentObject (tptr (Tstruct OLP._Object noattr))))
  (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar OLP._t'7 (tptr (Tstruct OLP._Object noattr))) (Tstruct OLP._Object noattr)) OLP._rawData (Tunion OLP.__764 noattr))
    OLP._asS32 (tarray tint 80)) (Econst_int (Int.repr 27) tint) (tptr tint)) tint) (Etempvar OLP._particleFlags tuint)).
Lemma raws_eq : MarioTurn.RAW = RAWS.
Proof. reflexivity. Qed.
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env WpKit.SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (bco pool : block) (o : Z).
Hypothesis Hco : Genv.find_symbol ge OLP._gCurrentObject = Some bco.
Hypothesis Ho : 0 <= o /\ o + 608 <= 4294967295.
Hypothesis Nco : bco <> pool.
Theorem raw_run : forall le m t le' m' out, Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  exec_stmt function_entry2 ge empty_env le m MarioTurn.RAW t le' m' out -> exists v, Mem.store Mint32 m pool (o + 244) v = Some m'.
Proof.
  intros le m t le' m' out Lc H. rewrite raws_eq in H.
  assert (W : wp ge empty_env RAWS (fun _ _ m2 => exists v, Mem.store Mint32 m pool (o + 244) v = Some m2) [] m).
  { unfold RAWS. stp. stp. gl. evs. ldk. evs. stp. split; [ reflexivity | ]. cpos. repeat first [ apply cst_any | match goal with |- forall _ : val, _ => intros ? end ].
    all: cpos. all: intros mx Sx. all: ofs Sx. all: eexists. all: replace (o + 244) with (o + 136 + 0 + 4 * 27) by lia. all: exact Sx. }
  destruct (W le t le' m' out ltac:(intros x v E; discriminate E) H) as (L' & _ & R). exact R.
Qed.
End RUN.

Section RAW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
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

(* ---- 1. the stage ---- *)
(* 2026-12-27, REPAIRED: between his action and the copy his object's y is still the frame's first one, so SavePin.same_y
   is FALSE there (he falls beside the buddy); low_y is EV's.  Pn: what of SavePin.pins holds; pin0 before the copy *)
Definition pin0 (m : mem) : Prop := SavePin.sav_pin G m /\ SavePin.cam_pin G m.
(* (the let keeps the section's parameters, as NW.H5 has them: H5p pins is H5 HF.Sn1 by conversion) *)
(* 2026-12-28, REPAIRED: and HF.weq is FALSE there too: he walks beside the buddy, his state moves, his object not
   yet.  Wq: HF.weq in GS, nothing (wfree) between his action and the copy, which gives it back (MarioCopy.cp_vw) *)
Definition wfree (_ : view) : bool := true.
Definition H5p (Pn : mem -> Prop) (Wq : view -> bool) (m : mem) : Prop :=
  let _ := (bm, bc, oc0, SafeB) in
  ((LidPlace.holdp G m /\ HF.stat0 lp m /\ Pn m) /\ HF.VW lp m (fun v => Wq v && HF.nod0 v && HF.lead v) /\ HF.S1 lp pool la m)
  /\ HM.more G m /\ BuddyPlace.bplace G m /\ BuddyEnv.buddy_env G m /\ OL.lists_ok G m /\ MarioStill.mflg G m /\ (MarioStill.mode0 G m /\ True).
Record GSp {Pn : mem -> Prop} {Wq : view -> bool} (rs : list (list Z)) (m : mem) : Prop := {
  gs_h : H5p Pn Wq m;
  gs_k : KB m rs;
  gs_i : In k0 (nth 0 rs []);
  gs_m : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0);
  gs_x : OW.runs G pool m k0 bhvM = true;
  gs_w : SpW rs m;
  gs_g : SpawnWalk.GFP lp m;
  gs_o : SO m;
  gs_n : Mem.load Mint32 m bnp 0 = Some (Vptr PB no);
  gs_p : Mem.valid_block m PB;
  gs_b : BW m;
  gs_c : LidView.cam_ok lp PB no so m;
  gs_s : still m }.
Definition GS (rs : list (list Z)) (m : mem) : Prop := @GSp (SavePin.pins SavePin.Y_FL G) HF.weq rs m.
Definition GS0 (rs : list (list Z)) (m : mem) : Prop := @GSp pin0 wfree rs m.
(* at the view after the copy: his y, and no wall pushes him at the entry *)
Definition e_more (m : mem) (v : view) : Prop := HM.his_y G m (MarioStage.cop v)
  /\ (v_unl v = true -> v_lids v <> [] -> entry (MarioStage.cop v) = true -> HM.off_at G m HM.C_ENTRY HM.at_gate).
(* his state's y is a number; and at the entry, by his state's x and z, it is 1669 or more: the copy gives his object both *)
Definition e_y (m : mem) : Prop := exists y, SavePin.hgt G m = Some (Vsingle y)
  /\ forall v, rd_view G m = Some v -> SavePin.low_at (MarioStage.cop v) = true -> Float32.cmp Cle (fi 1669) y = true.
Definition EV (m : mem) : Prop := (forall v, rd_view G m = Some v -> MarioStage.e_box v /\ e_more m v) /\ e_y m.

(* ---- 2. his own words 2..45 ---- *)
Definition OS : SurfXf.reg := fun b z => b = pool /\ 144 <= z - oo < 320.
Section STEP.
Variables (rs : list (list Z)) (m m' : mem).
Hypothesis R : fr OS m m'.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m).
Lemma gvb : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Proof. intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0). Qed.
Lemma os_b : forall ch b z, b <> pool -> Mem.valid_block m b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros ch b z N V. apply (SurfXf.fr_load _ _ _ _ _ _ R V). intros i _ (E & _). exact (N E). Qed.
Lemma os_g : forall id b ch z, id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros id b ch z N S. apply os_b; [ | exact (gvb id b S) ]. intros ->. exact (N (Genv.genv_vars_inj G _ _ S Hp)). Qed.
Lemma os_p : forall ch z, z + size_chunk ch <= oo + 144 \/ oo + 320 <= z -> Mem.load ch m' pool z = Mem.load ch m pool z.
Proof. intros ch z D. apply (SurfXf.fr_load _ _ _ _ _ _ R (gvb _ _ Hp)). intros i Hi (_ & Q). lia. Qed.
Lemma os_cmd : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD).
Proof. intros k Hk. apply os_p. change OW.O_CMD with 460. unfold OW.OSZ. cbn [size_chunk]. lia. Qed.
Lemma os_ownr : CoinHold.ownr lp pool k0 OS.
Proof. intros b q (E & D). left. split; [ exact E | ]. change ObjWorld.OSZ with OW.OSZ. lia. Qed.
Lemma os_hk : OW.rings m pool la = Some rs -> HK rs m m'.
Proof. intros V. exact (CoinHold.own_hk lp pool la PB no so Hp Hl k0 rs m V N0 OS m m' os_ownr (Ple_refl _) R (OtherKeep.hk_refl lp pool la PB no so rs k0 m V)). Qed.
Lemma os_lk : Mem.valid_block m PB -> LK m m'.
Proof. intros V. exact (CoinHold.own_lk lp pool PB no Hp Gl k0 m N0 V OS m m' os_ownr (Ple_refl _) R). Qed.
Lemma os_r : OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs.
Proof.
  intros V. apply (CoinHold.rgs_fr lp pool la Hp Hl rs m N0 OS m m' (Ple_refl _) R); [ | | exact V ].
  - intros j i Hj Hi (_ & Q). change ObjWorld.OSZ with OW.OSZ in Hi. unfold OW.OSZ in *. lia.
  - intros i (E & _). subst la. pose proof (Genv.genv_vars_inj G _ _ Hl Hp) as X. discriminate X.
Qed.
End STEP.

Lemma all_len : forall m rs, OW.rings m pool la = Some rs -> length rs = OW.NLIST.
Proof.
  intros m rs E. refine (proj1 (proj1 (ObjRing.rings_iff pool m la rs _) E)). intros X. subst la. pose proof (Genv.genv_vars_inj G _ _ Hl Hp) as Y. discriminate Y.
Qed.
(* ---- 3. from the surface clause ---- *)
Lemma so_sd : forall a b, SO a -> Mem.load Mint32 a bnp 0 = Some (Vptr PB no) -> LK a b -> OtherKeep.SDk lp pool k0 a b.
Proof.
  intros a b O L K. pose proof (SurfSo.so_sf lp PB no bnp Snp a b O L K) as F. pose proof (SurfSo.so_rel lp PB no bnp a Snp O L b K) as Rl. destruct K as (_ & Kg & _).
  assert (Inl : forall g, existsb (Pos.eqb g) SurfObj.ldr = true -> In g SurfObj.ldr) by (intros g E; exact (ObjPhase.existsb_in _ _ E)).
  split; [ exact (HoldSame.sf_dsall lp a b F) | split; [ intros k _ _; exact (HoldSame.sf_off lp pool a b k F) | constructor ] ].
  - intros Q _ H s x Os E. destruct (HoldSame.sf_sobj lp a b s F Os) as (O0 & So). rewrite So in E. exact (H s x O0 E).
  - exact (HoldSame.sf_stat lp a b F).
  - intros H b1 b2 n q S1 S2 R1 R2 L1 L2.
    rewrite (Kg surface_load._gSurfaceNodesAllocated _ _ _ (Inl surface_load._gSurfaceNodesAllocated ltac:(vm_compute; reflexivity)) S1) in L1. rewrite (Kg surface_load._gSurfacesAllocated _ _ _ (Inl surface_load._gSurfacesAllocated ltac:(vm_compute; reflexivity)) S2) in L2.
    exact (H b1 b2 n q S1 S2 R1 R2 L1 L2).  - exact Rl.
  - intros _. exact (HoldSame.sf_c lp a b F).
Qed.
(* a partition list is in the pools' block, its nodes and its surfaces *)
Lemma sw_step : forall m f b w l, OW.swalk PB no m (S f) (Vptr b w) = Some l ->
  b = PB /\ exists s nx r, Mem.loadv Mint32 m (Vptr b (Ptrofs.add w (Ptrofs.repr SN_SURF))) = Some s /\ Mem.loadv Mint32 m (Vptr b (Ptrofs.add w (Ptrofs.repr SN_NEXT))) = Some nx
    /\ OW.swalk PB no m f nx = Some r /\ l = s :: r.
Proof.
  intros m f b w l H. cbn [OW.swalk] in H. destruct (Pos.eqb b PB && OW.in_np no (Ptrofs.unsigned w)) eqn:E; [ | discriminate H ].
  apply andb_prop in E as (E & _). apply Pos.eqb_eq in E. split; [ exact E | ]. rewrite !CM.load_eq in H. cbn [Mem.loadv].
  destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add w (Ptrofs.repr SN_SURF)))) as [s|]; [ | discriminate H ].
  destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add w (Ptrofs.repr SN_NEXT)))) as [nx|]; [ | discriminate H ].
  destruct (OW.swalk PB no m f nx) as [r|] eqn:W; [ | discriminate H ]. injection H as <-. exists s, nx, r. auto.
Qed.
Lemma sw_node : forall m hd b w, HoldKeep.node m hd b w -> forall f l, OW.swalk PB no m f hd = Some l -> b = PB.
Proof.
  intros m hd b w N. induction N as [b w | b w nx b' w' L N IH]; intros [| f] l H; try discriminate H; destruct (sw_step _ _ _ _ _ H) as (E & s & nx1 & r & _ & L1 & W & _); [ exact E | ].
  rewrite L in L1. injection L1 as <-. exact (IH f r W).
Qed.
Lemma sw_on : forall m hd s, on_list m hd s -> forall f l, OW.swalk PB no m f hd = Some l -> In s l.
Proof.
  intros m hd s N. induction N as [b w s L | b w nx s L N IH]; intros [| f] l H; try discriminate H; destruct (sw_step _ _ _ _ _ H) as (_ & s1 & nx1 & r & L0 & L1 & W & ->).
  - rewrite L in L0. injection L0 as <-. left. reflexivity.
  - rewrite L in L1. injection L1 as <-. right. exact (IH f r W).
Qed.

(* ---- 4. GS through a step inside OS ---- *)
Section GSS.
Context {Pn : mem -> Prop} {Wq : view -> bool}.
Variables (rs : list (list Z)) (m : mem).
Hypothesis Q : @GSp Pn Wq rs m.
Lemma g_n0 : Ple (Genv.genv_next G) (Mem.nextblock m).
Proof. exact (proj1 (gs_w _ _ Q)). Qed.
Lemma g_r : OW.rings m pool la = Some rs.
Proof. exact (NT.kb_r _ _ _ _ _ _ (gs_k _ _ Q)). Qed.
Lemma g_rng : forall k, In k (concat rs) -> 0 <= k < OW.NSLOT.
Proof.
  intros k I. apply in_concat in I as (l & Il & Ik). destruct (In_nth _ _ [] Il) as (i & Hi & <-).
  refine (ObjLoop.ring_k m pool la rs i k g_r _ Ik). pose proof (all_len m rs g_r) as E. lia.
Qed.
Lemma g_in : In k0 (concat rs).
Proof. exact (ObjRing.nth_in_concat _ _ _ (gs_i _ _ Q)). Qed.
Lemma g_vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof. intros j [I | I]; exact (NT.kb_s _ _ _ _ _ _ (gs_k _ _ Q) j (ObjRing.nth_in_concat _ _ _ I)). Qed.
Lemma g_9 : ~ In k0 (nth 9 rs []).
Proof. intros I. exact (CollWalk.nodup_disj rs 9 0 k0 (NT.kb_nd _ _ _ _ _ _ (gs_k _ _ Q)) ltac:(lia) I (gs_i _ _ Q)). Qed.
Lemma g_nr : forall id, id <> bhvM -> OW.runs G pool m k0 id = false.
Proof.
  intros id N. destruct (OW.runs G pool m k0 id) eqn:E; [ | reflexivity ]. destruct (N (LidUpd.runs_inj lp pool m k0 _ _ E (gs_x _ _ Q))).
Qed.
(* the view reads the camera's block, so it is there *)
Lemma g_cv : forall b w, gl G m Mint32 camera._gCamera 0 = Some (Vptr b w) -> Mem.valid_block m b.
Proof.
  intros b w L. destruct (proj1 (proj2 (proj1 (gs_h _ _ Q)))) as (v & V & _). pose proof (SavePin.view_cut _ _ _ V) as C.
  unfold rd_cut in C. change (gl G m Mint32 CA._gCamera 0 = Some (Vptr b w)) in L. rewrite L in C. rewrite CM.load_eq in C.
  match type of C with context [Mem.load ?ch m b ?z] => destruct (Mem.load ch m b z) eqn:E; [ exact (SurfXf.load_valid _ _ _ _ _ E) | discriminate C ] end.
Qed.
Lemma g_off : CopyHold.off_pool G pool m.
Proof.
  destruct (gs_o _ _ Q) as (P2 & no2 & so2 & _ & _ & (b2 & S2 & L2) & LY & W).
  change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some b2) in S2. rewrite Snp in S2. injection S2 as <-. rewrite (gs_n _ _ Q) in L2. injection L2 as <- <-.
  pose proof (not_eq_sym (Gl _ _ Hp)) as Np.
  assert (Pl : forall hd, part_head G m hd -> exists l, OW.swalk PB no m OW.SFUEL hd = Some l /\ Forall (fun s => exists o, s = Vptr PB o /\ OW.in_sp so2 (Ptrofs.unsigned o) = true /\ True) l).
  { intros hd (id & bp & o & I & S & L). exact (W id bp (Ptrofs.unsigned o) hd I S L). }
  split; [ | split ].
  - intros b1 b w S L. assert (E : gl G m Mint32 camera._gCamera 0 = Some (Vptr b w)) by (unfold gl; rewrite S, CM.load_eq; exact L).
    split; [ | exact (g_cv b w E) ]. intros ->. exact (proj1 (gs_c _ _ Q pool w E) _ Hp).
  - intros hd b w Ph N. destruct (Pl hd Ph) as (l & K & _). rewrite (sw_node m hd b w N _ l K). exact (conj Np (gs_p _ _ Q)).
  - intros hd b w Ph O. destruct (Pl hd Ph) as (l & K & Fl). pose proof (sw_on m hd _ O _ l K) as I.
    destruct (proj1 (Forall_forall _ _) Fl _ I) as (o & E & _). injection E as -> _. exact (conj Np (gs_p _ _ Q)).
Qed.
Variable m' : mem.
Hypothesis R : fr OS m m'.
Notation cg := (os_g m m' R g_n0).
Lemma os_sf : SF m m'.
Proof. exact (SurfSo.so_sf lp PB no bnp Snp m m' (gs_o _ _ Q) (gs_n _ _ Q) (os_lk m m' R g_n0 (gs_p _ _ Q))). Qed.
Lemma os_so : SO m'.
Proof. exact (SurfSo.so_lk lp PB no bnp Snp m m' (gs_o _ _ Q) (gs_n _ _ Q) (os_lk m m' R g_n0 (gs_p _ _ Q))). Qed.
Lemma os_sd : OtherKeep.SDk lp pool k0 m m'.
Proof. exact (so_sd m m' (gs_o _ _ Q) (gs_n _ _ Q) (os_lk m m' R g_n0 (gs_p _ _ Q))). Qed.
Lemma os_scr : OtherKeep.same_scr pool k0 m m'.
Proof.
  destruct (NT.kb_s _ _ _ _ _ _ (gs_k _ _ Q) k0 g_in) as (b & o & L). exists b, o, o. split; [ exact L | ].
  exact (eq_trans (os_cmd m m' R g_n0 k0 Hk0) L).
Qed.
Lemma os_gl : forall ch id z, id <> OLP._gObjectPool -> gl G m' ch id z = gl G m ch id z.
Proof. intros ch id z N. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. exact (cg id b ch z N S). Qed.
Lemma os_bw : BW m'.
Proof.
  apply (BoxHold.bw_ow lp pool la bco PB no so Gl k0 rs m m' (os_hk rs m m' R g_n0 g_r)); [ | | exact (gs_b _ _ Q) ].
  - refine (eq_trans (cg OLP._gCurrentObject bco Mint32 0 ltac:(discriminate) Hco) _). exact (SlotUpd.bw_o _ _ _ _ _ (gs_b _ _ Q)).
  - intros ch d x W L. refine (eq_trans (os_p m m' R g_n0 ch (oo + d) _) L). pose proof (size_chunk_pos ch). pose proof (W d ltac:(lia)). lia.
Qed.
Lemma os_kb : KB m' rs.
Proof.
  constructor.
  - exact (os_r rs m m' R g_n0 g_r).
  - exact (NT.kb_nd _ _ _ _ _ _ (gs_k _ _ Q)).
  - exists k0. split; [ exact (gs_i _ _ Q) | ]. refine (eq_trans (cg OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) Hmo) _). exact (gs_m _ _ Q).
  - intros k I. destruct (NT.kb_s _ _ _ _ _ _ (gs_k _ _ Q) k I) as (b & o & L). exists b, o. exact (eq_trans (os_cmd m m' R g_n0 k (g_rng k I)) L).
  - exact (SlotUpd.bw_s _ _ _ _ _ os_bw).
Qed.
Lemma os_gfp : SpawnWalk.GFP lp m'.
Proof. intros b1 b2 S1 S2. destruct (gs_g _ _ Q b1 b2 S1 S2) as (o & L). exists o. refine (eq_trans (cg memory._gGfxPoolEnd b1 Mint32 0 ltac:(discriminate) S1) _). exact L. Qed.
Lemma os_w : SpW rs m'.
Proof.
  refine (SpawnHold.spw_own lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc m m' Hcc _ (gs_w _ _ Q)).
  refine (SurfXf.fr_impl _ _ _ _ _ R). intros b z _ (E & D). right. split; [ exact E | exists (z - oo); lia ].
Qed.
Lemma os_still : still m'.
Proof. destruct (gs_s _ _ Q) as (f & L & Z0). exists f. split; [ | exact Z0 ]. exact (eq_trans (os_p m m' R g_n0 Mint32 (oo + 140) ltac:(cbn [size_chunk]; lia)) L). Qed.
Lemma os_lists : OL.lists_ok G m'.
Proof.
  refine (ObjLists.lists_g_same OL.calm G m m' _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (gs_h _ _ Q))))))).
  - intros p1 l1 E1 E2. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exact (eq_trans (os_r rs m m' R g_n0 g_r) (eq_sym g_r)).
  - intros g E. exact (cg OLP._gMarioObject g Mint32 0 ltac:(discriminate) E).
  - intros p1 k E1 Hk. rewrite Hp in E1. injection E1 as <-. exact (os_cmd m m' R g_n0 k Hk).
Qed.
Lemma os_l4 : (0%nat <> 0%nat \/ LidUpd.KDg pool k0 NT.DH m m') /\ 0%nat <> 4%nat /\ 0%nat <> 9%nat.
Proof.
  split; [ right | lia ]. intros ch d x W L. refine (eq_trans (os_p m m' R g_n0 ch (oo + d) _) L).
  pose proof (size_chunk_pos ch). pose proof (W d ltac:(lia)) as D. pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as D1. unfold NT.DH in D, D1.
  assert (size_chunk ch <= 8) by (destruct ch; cbn [size_chunk]; lia). lia.
Qed.
Lemma os_place : BuddyPlace.bplace G m'.
Proof. exact (NT.t_place lp pool la Hp Hl m m' k0 gmo PB no so rs 0%nat (gs_k _ _ Q) (gs_i _ _ Q) os_l4 (os_hk rs m m' R g_n0 g_r) os_scr (proj1 (proj2 (proj2 (gs_h _ _ Q))))). Qed.
Lemma os_env : BuddyEnv.buddy_env G m'.
Proof. exact (NT.t_env lp pool la m m' k0 PB no so rs Gl (os_hk rs m m' R g_n0 g_r) os_sf os_gfp (proj1 (proj2 (proj2 (proj2 (gs_h _ _ Q)))))). Qed.
Lemma os_md : MarioStill.mode0 G m'.
Proof. intros b Sb. refine (eq_trans (cg level_update._sCurrPlayMode b Mint16signed 0 ltac:(discriminate) Sb) _). exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (gs_h _ _ Q))))))) b Sb). Qed.
(* all but what the view says *)
Lemma os_gs : forall (Pn' : mem -> Prop) (Wq' : view -> bool), LidPlace.holdp G m' -> Pn' m' -> HF.VW lp m' (fun v => Wq' v && HF.nod0 v && HF.lead v) -> HF.S1 lp pool la m' -> HM.more G m' -> @GSp Pn' Wq' rs m'.
Proof.
  intros Pn' Wq' A1 A2 A3 A4 A5. constructor.
  - split; [ split; [ split; [ exact A1 | split; [ exact (HoldSame.sf_stat lp m m' os_sf (proj1 (proj2 (proj1 (proj1 (gs_h _ _ Q)))))) | exact A2 ] ] | exact (conj A3 A4) ]
      | exact (conj A5 (conj os_place (conj os_env (conj os_lists (conj (MarioStill.mf_of G m' pool gmo k0 Hp Hmo Hk0 (eq_trans (cg OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) Hmo) (gs_m _ _ Q)) os_still) (conj os_md I)))))) ].
  - exact os_kb.
  - exact (gs_i _ _ Q).
  - refine (eq_trans (cg OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) Hmo) _). exact (gs_m _ _ Q).
  - rewrite <- (gs_x _ _ Q). unfold OW.runs, OW.ld32. rewrite !CM.load_eq, (os_cmd m m' R g_n0 k0 Hk0). reflexivity.
  - exact os_w.
  - exact os_gfp.
  - exact os_so.
  - refine (eq_trans (cg surface_load._sSurfaceNodePool bnp Mint32 0 ltac:(discriminate) Snp) _). exact (gs_n _ _ Q).
  - exact (SurfXf.fr_valid _ _ _ _ R (gs_p _ _ Q)).
  - exact os_bw.
  - intros b w L. rewrite (os_gl Mint32 camera._gCamera 0 ltac:(discriminate)) in L. exact (gs_c _ _ Q b w L).
  - exact os_still.
Qed.
End GSS.

(* ---- 5. the raw word ---- *)
Definition RW : SurfXf.reg := fun b z => b = pool /\ 244 <= z - oo < 248.
Lemma raw_fr : forall rs m le t le' m' out, GS0 rs m -> exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> fr RW m m'.
Proof.
  intros rs m le t le' m' out Q X.
  assert (N : bco <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hco Hp) as E; discriminate E).
  destruct (raw_run G (ClearKeep.cenv_G lp H12) bco pool oo Hco ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) N le m t le' m' out (SlotUpd.bw_o _ _ _ _ _ (gs_b _ _ Q)) X) as (v & S).
  apply (SurfXf.fr_store _ _ _ _ _ _ _ S). intros i Hi. cbn [size_chunk] in Hi. split; [ reflexivity | lia ].
Qed.
Section R27.
Variables (rs : list (list Z)) (m m' : mem).
Hypothesis Q : GS0 rs m.
Hypothesis R27 : fr RW m m'.
Lemma rw_os : fr OS m m'.
Proof. refine (SurfXf.fr_impl _ _ _ _ _ R27). intros b z _ (E & D). split; [ exact E | lia ]. Qed.
Notation R := rw_os.
Lemma rw_dm : KD MarioKeep.DM m m'.
Proof.
  intros ch d x W L. refine (SurfXf.fr_keep _ _ _ _ _ _ _ R27 L _). intros i Hi (_ & D). pose proof (W (i - oo) ltac:(lia)) as E. unfold MarioKeep.DM in E. lia.
Qed.
Lemma rw_view : forall v, rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros v. exact (MarioKeep.view_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m (g_r rs m Q) (g_vc rs m Q) (gs_i _ _ Q) (gs_m _ _ Q) (gs_c _ _ Q)
    (g_nr rs m Q OW.LIDS ltac:(discriminate)) (g_nr rs m Q BUDS ltac:(discriminate)) m' v (os_hk rs m m' R (g_n0 rs m Q) (g_r rs m Q)) rw_dm (os_scr rs m Q m' R)).
Qed.
Lemma rw_hold : LidPlace.holdp G m'.
Proof.
  exact (MarioKeep.hold_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m (g_r rs m Q) (g_vc rs m Q) (gs_i _ _ Q) (gs_m _ _ Q) (gs_c _ _ Q) (g_9 rs m Q)
    (g_nr rs m Q OW.LIDS ltac:(discriminate)) (g_nr rs m Q BUDS ltac:(discriminate)) m' (os_hk rs m m' R (g_n0 rs m Q) (g_r rs m Q)) rw_dm (os_scr rs m Q m' R) (os_sd rs m Q m' R)
    (proj1 (proj1 (proj1 (gs_h _ _ Q))))).
Qed.
Lemma rw_v : exists v, rd_view G m = Some v /\ wfree v && HF.nod0 v && HF.lead v = true.
Proof. exact (proj1 (proj2 (proj1 (gs_h _ _ Q)))). Qed.
Lemma rw_pins : pin0 m'.
Proof.
  destruct rw_v as (v & V & _). pose proof (rw_view v V) as V'. destruct (proj2 (proj2 (proj1 (proj1 (gs_h _ _ Q))))) as (P1 & (f & Lf & F1) & P2).
  assert (C : rd_cut G m' = rd_cut G m) by (rewrite (SavePin.view_cut _ _ _ V), (SavePin.view_cut _ _ _ V'); reflexivity).
  assert (Oc : SavePin.rd_obj G m' = SavePin.rd_obj G m) by (rewrite (SavePin.view_obj _ _ _ V), (SavePin.view_obj _ _ _ V'); reflexivity).
  split; [ refine (SavePin.sav_pin_gl G m m' _ P1); intros x L; rewrite (os_gl rs m Q m' R) by discriminate; exact L | ].
  split; [ | unfold SavePin.cut_no; rewrite C, Oc; exact P2 ]. exists f. rewrite C. split; [ rewrite (os_gl rs m Q m' R) by discriminate; exact Lf | exact F1 ].
Qed.
Lemma rw_s1 : HF.S1 lp pool la m'.
Proof.
  exact (NT.t_S1 lp pool la m m' k0 gmo PB no so rs 0%nat (gs_k _ _ Q) (gs_i _ _ Q) (os_l4 rs m Q m' R) (os_hk rs m m' R (g_n0 rs m Q) (g_r rs m Q)) (os_sf rs m Q m' R) rw_view
    (proj2 (proj2 (proj1 (gs_h _ _ Q))))).
Qed.
Lemma rw_more : HM.more G m'.
Proof.
  exact (NT.t_more lp pool la Hp Hl m m' k0 gmo PB no so rs 0%nat (gs_k _ _ Q) Hmo Gl (gs_i _ _ Q) (os_l4 rs m Q m' R) (os_hk rs m m' R (g_n0 rs m Q) (g_r rs m Q)) (os_scr rs m Q m' R)
    (os_sf rs m Q m' R) rw_view (proj1 (proj2 (gs_h _ _ Q)))).
Qed.
Lemma raw_gs : GS0 rs m'.
Proof.
  destruct rw_v as (v & V & P). exact (os_gs rs m Q m' R pin0 wfree rw_hold rw_pins (ex_intro _ v (conj (rw_view v V) P)) rw_s1 rw_more).
Qed.
End R27.
(* EV through any step in OS that keeps the view *)
Lemma os_emore : forall {Pn : mem -> Prop} {Wq : view -> bool} rs m m' v, @GSp Pn Wq rs m -> fr OS m m' -> e_more m v -> e_more m' v.
Proof.
  intros Pn Wq rs m m' v Q R (A & B). split.
  - intros T. destruct (A T) as (b & y & S & L & Y). exists b, y. split; [ exact S | split; [ | exact Y ] ].
    exact (eq_trans (os_g m m' R (g_n0 rs m Q) level_update._gMarioStates b Mfloat32 HM.M_PY ltac:(discriminate) S) L).
  - intros U N E hd s x y z r Wh Ol. destruct (NT.t_miss lp m m' (os_sf rs m Q m' R) HM.C_ENTRY hd s x y z r Wh Ol (or_intror eq_refl)) as (W0 & O0 & T).
    intros A1 A2 A3 A4. exact (T (B U N E hd s x y z r W0 O0 A1 A2 A3 A4)).
Qed.
Lemma raw_ev : forall rs m m', GS0 rs m -> fr RW m m' -> EV m -> EV m'.
Proof.
  intros rs m m' Q R (E & (y & Ly & EY)). split; cycle 1.
  { exists y. split.
    - unfold SavePin.hgt in *. rewrite (os_gl rs m Q m' (rw_os m m' R)) by discriminate. exact Ly.
    - intros v V'. destruct (rw_v rs m Q) as (v0 & V0 & _). rewrite (rw_view rs m m' Q R v0 V0) in V'. injection V' as <-. exact (EY v0 V0). }
  intros v V'. destruct (rw_v rs m Q) as (v0 & V0 & _). rewrite (rw_view rs m m' Q R v0 V0) in V'. injection V' as <-. destruct (E v0 V0) as (E1 & E2).
  split; [ exact E1 | exact (os_emore rs m m' v0 Q (rw_os m m' R) E2) ].
Qed.
(* the stage before and after it: P1 = P2 of MarioTurn *)
Definition MID (m : mem) : Prop := (exists rs, GS0 rs m) /\ EV m.
Theorem mid_raw : forall le m t le' m' out, MID m -> exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> MID m'.
Proof.
  intros le m t le' m' out ((rs & Q) & E) X. pose proof (raw_fr rs m le t le' m' out Q X) as R.
  split; [ exists rs; exact (raw_gs rs m m' Q R) | exact (raw_ev rs m m' Q R E) ].
Qed.
End RAW.
