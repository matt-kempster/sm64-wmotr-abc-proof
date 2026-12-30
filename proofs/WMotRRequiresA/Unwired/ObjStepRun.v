(* ObjStepRun.v -- object_step over SinkTurn.DW, for the scripts that move by it. *)
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags StoreKeeps CannonKeep.
From SM64.Proofs.WMotRRequiresA Require SpawnRow SinkSwap.
From SM64.Proofs.WMotRRequiresA Require ObjStep SlotUpd SlotMore MarioCouV MarioTail GeoVals BuddyFit BhvKeep NonTerWalk FieldWinCensus ObjFld LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module SF := SinkSwap.SF.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

(* ---- 1. the slot's command and stack index overwritten ---- *)
From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep.

Lemma sp_sub : forallb (fun s => existsb (Pos.eqb s) (ObjWorld.sp_scripts ++ SF.named)) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
(* the real script and its stand-in *)
Variables S0 Sd : ident.
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Hypothesis Tsd : exists s, s = sd /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Ssd : exists b, Genv.find_symbol G Sd = Some b.
Hypothesis P0 : SF.plain S0.
Hypothesis Pd : SF.plain Sd.
Hypothesis L0 : In S0 ObjWorld.live_bhvs.
Hypothesis Ld : In Sd ObjWorld.live_bhvs.
Hypothesis C12 : In S0 ObjCensus.live12 <-> In Sd ObjCensus.live12.
Hypothesis Cpb : In S0 ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids.
Hypothesis Nsk : ~ In Sd ObjWorld.sink_ids.
Hypothesis Nfl : ~ In Sd ObjWorld.flg_ids.
Variables (ls : list nat) (hd : val).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Notation GR nb := (ObjRows.GR lp pool oo bcc nb).
Notation dwp := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation GG := (SinkTurn.GG lp bm bc oc0 SafeB pool k0 Sd ls hd).
Notation INV nb := (ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc sd nb XS sd).
Notation ghk := (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Lemma sd_nf : Sd <> ObjWorld.COINF.
Proof using Pd. intros E. apply (proj2 Pd). rewrite E. clear. unfold SF.named. cbn [In app]. auto 20. Qed.
Lemma sd_tab : In sd vm_tab.
Proof using Tsd. destruct Tsd as (s & -> & I). exact I. Qed.
Lemma sd_nsp : existsb (Pos.eqb Sd) BhvStep.sp_scripts = false.
Proof using Pd.
  destruct (existsb (Pos.eqb Sd) BhvStep.sp_scripts) eqn:E; [ | reflexivity ]. exfalso.
  apply existsb_exists in E. destruct E as (x & I & Ex). apply Pos.eqb_eq in Ex. rewrite <- Ex in I. clear x Ex.
  pose proof (proj1 (forallb_forall _ _) sp_sub Sd I) as Q. cbv beta in Q. apply existsb_exists in Q. destruct Q as (y & J & Ey). apply Pos.eqb_eq in Ey. rewrite <- Ey in J.
  destruct (proj1 (in_app_iff _ _ _) J) as [J1 | J1]; [ exact (proj1 Pd J1) | exact (proj2 Pd J1) ].
Qed.
Lemma sd_fam : ObjFamily.Qfam Sd sd.
Proof using Ld Nsk. split; [ reflexivity | split; [ exact Ld | split; [ intros E; exact E | exact Nsk ] ] ]. Qed.

(* ---- 1. every change ObjFrame.XBn and allow_n leave open: x, y, z, the display part, the search counters, the sound queue.  Not free:
   sObjFloor, gGfxPoolEnd, the gfx pool, a pointer into it (NvTab.PVr) ---- *)
Section GSF.
Variable X : mem -> Prop.
Notation GG' := (fun g => Pobjc g /\ Vo g sd /\ X g).
Hypothesis Ncf : Sd <> ObjWorld.COINF.
Hypothesis K : ObjRows.gsfr_keep lp bm bc oc0 SafeB bco pool oo sd X.
Hypothesis Npg : pool <> bco.
Hypothesis Nbp : bcc <> pool.
Hypothesis Nbg : bcc <> bco.
Lemma gsf : forall nb g m m1, GG' g -> ObjRows.GR lp pool oo bcc nb g m -> Mem.valid_block g pool -> Mem.valid_block g bcc ->
  Mem.unchanged_on (BhvStep.SFPn lp bco pool oo m) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> exists g1, GG' g1 /\ ObjRows.GR lp pool oo bcc nb g1 m1.
Proof.
  intros nb g m m1 HG HR Vp Vc U N. pose proof HG as (_ & V & _).
  assert (Ho : 0 <= oo <= 145312) by (clear -Hk0; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  assert (Lk : (Datatypes.length (v_k sd) <= 8)%nat) by exact (Nat.le_0_l 8).
  destruct (K g (ObjRows.fol g m1 pool bcc (oo + ObjWorld.O_CMD) 40) sd HG sd_tab sd_fam sd_nsp
    (ObjRows.sfr_fol lp bc SafeB bco pool oo bcc bcc Npg Nbp sd nb X Nbg Ho Lk g m m1 HR U (proj1 N))
    (ObjRows.sfr_nv lp bc SafeB bco pool oo bcc bcc Npg Nbp sd nb X Nbg Ho Lk g m m1 HR N)
    (fun E => False_ind _ (Ncf E)) (ObjRows.fol_nb _ _ _ _ _ _)) as (Kp & Kx).
  exists (ObjRows.fol g m1 pool bcc (oo + ObjWorld.O_CMD) 40). split.
  - split; [ exact Kp | split; [ | exact Kx ] ].
    exact (ObjRows.vo_fol lp bc SafeB bco pool oo bcc bcc Npg Nbp sd nb X Nbg Ho Lk g m m1 V HR (proj1 N) Vp).
  - apply (ObjRows.fol_gr_n lp bc SafeB bco pool oo bcc bcc Npg Nbp nb X Nbg 40 g m m1 ltac:(clear; lia) HR (Mem.unchanged_on_nextblock _ _ _ U)).
    exact (ObjRows.sfr_hh lp bco pool oo bcc bcc Hcc Npg Nbp sd nb Nbg Ho Lk g m m1 HR Vp Vc U).
Qed.
End GSF.
Lemma dw_sfr : forall m m1, dwp m -> Mem.unchanged_on (BhvStep.SFPn lp bco pool oo m) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> dwp m1.
Proof using All.
  intros m m1 D U N. destruct (ghk m D) as (nb & g & L & C & HG & HR & Va).
  pose proof sd_nf as NC.
  assert (Kg : ObjRows.gsfr_keep lp bm bc oc0 SafeB bco pool oo sd XS)
    by exact (ObjStep.gsfr_g lp H12 bm Hbm bc oc0 SafeB Hbc (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) (NvTab.gsv_safe lp SafeB Hsyms) _
      (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xr_st lp bm bc oc0 SafeB ls)) (ObjStep.xn_ring lp _ (ObjStep.xr_ring lp bm ls))
      (ObjStep.xn_ter lp _ (ObjStep.xr_ter lp bm ls (fun E => False_ind _ (Bool.diff_false_true E)))) bco pool hd k0 sd Hp Hk0).
  destruct (gsf XS NC Kg (SinkTurn.Npg lp bco pool Hco Hp) (SinkTurn.Nbp lp pool bcc Hp Hcc) (SinkTurn.Nbg lp bco bcc Hco Hcc) nb g m m1 HG HR (Va _ _ Hp) (Va _ _ Hcc) U N) as (g1 & HG1 & HR1).
  exists nb. split; [ exact (Ple_trans _ _ _ L (Mem.unchanged_on_nextblock _ _ _ U)) | split; [ exact (ObjRows.cur_sfr lp bco pool oo m m1 C U) | exists g1; split; [ exact HG1 | exact HR1 ] ] ].
Qed.
(* ---- 3. x and z ---- *)
Lemma dw_xz : forall m a f m', dwp m -> 160 <= a <= 168 -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> dwp m'.
Proof using All.
  intros m a f m' D Ha S. apply (SinkTurn.dw_st lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd m _ _ _ m' D S). intros g g1 HG _ Sg.
  assert (NT : forall x, In x ObjWorld.tab_scripts -> Sd <> x) by exact (SinkTurn.sd_nt Sd Pd).
  refine (ObjStep.tp_gp lp bm Hbm bc oc0 SafeB Hbc _ (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xr_st lp bm bc oc0 SafeB ls))
            (ObjStep.xn_ring lp _ (ObjStep.xr_ring lp bm ls)) pool hd k0 sd g g1 Mfloat32 (Vsingle f) _ Hp Hk0 sd_tab _ Nsk eq_refl I _ HG Sg).
  - exact (NT _ ltac:(right; right; left; reflexivity)).
  - right. split; [ left; lia | split; [ exact (proj1 Pd) | exact (NT _ ltac:(right; right; right; left; reflexivity)) ] ].
Qed.

(* ---- 4. a store into a global ---- *)
Lemma dw_gl : forall m id b ch z v m', dwp m -> Genv.find_symbol G id = Some b -> Pos.eqb id behavior_script._gCurrentObject = false -> Mem.store ch m b z v = Some m' ->
  (forall g g1, GG g -> Mem.store ch g b z v = Some g1 -> GG g1) -> dwp m'.
Proof using Hco Hp Hcc.
  intros m id b ch z v m' D Sb N St K. destruct (ghk m D) as (nb & g & L & C & HG & (R1 & R2 & R3) & Va).
  destruct (ObjRows.gr_store _ _ g m ch b z v m' R2 R3 (Va _ _ Sb) St) as (g1 & Sg & U1 & V1).
  exists nb. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact L | split ].
  - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact C | left ].
    intros E. rewrite <- E in Sb. pose proof (Genv.genv_vars_inj _ _ _ Hco Sb) as Q. rewrite <- Q, Pos.eqb_refl in N. discriminate N.
  - exists g1. split; [ exact (K g g1 HG Sg) | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact R1 | exact (conj U1 V1) ] ].
Qed.
(* ---- 5. Mario's life counter ---- *)
Lemma dw_lives : forall m i m', dwp m -> Mem.store Mint8signed m bm 173 (Vint i) = Some m' -> dwp m'.
Proof using All.
  intros m i m' D S. apply (dw_gl m _ bm _ _ _ m' D Hbm eq_refl S). intros g g1 (HP & V & X) Sg.
  destruct (LivesKeep.lives_keep lp H12 bm Hbm bc oc0 SafeB Hbc Hoc0 Hsyms g g1 i HP Sg) as (HP1 & Fr).
  assert (Np : bm <> pool) by exact (SinkTurn.ne lp _ _ _ _ Hbm Hp eq_refl).
  split; [ exact HP1 | split ].
  - apply (PostKeep.vo_un lp pool oo g g1 sd (Nat.le_0_l _)); [ | exact V ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros j _ (E & _). exact (Np E).
  - apply (SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd g g1 HP HP1); [ | exact Fr | exact X ]. intros la Sl. apply CannonKeep.rings_eq'.
    + intros z off _. unfold ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq. apply (Mem.load_store_other _ _ _ _ _ _ Sg). left. exact (not_eq_sym Np).
    + intros z. unfold ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq. apply (Mem.load_store_other _ _ _ _ _ _ Sg). left. exact (SinkTurn.ne lp _ _ _ _ Sl Hbm eq_refl).
Qed.
End S.
