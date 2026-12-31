(* ObjStepGlb.v -- SinkTurn.DW over writes of ObjGlob.xg: sObjFloor, gGfxPoolEnd, the gfx pool, find_floor's counters. *)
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

From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep ObjGlob ObjStepRun.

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
Notation sd_nf := (ObjStepRun.sd_nf Sd Pd).
Notation sd_tab := (ObjStepRun.sd_tab Sd Tsd).
Notation sd_nsp := (ObjStepRun.sd_nsp Sd Pd).
Notation sd_fam := (ObjStepRun.sd_fam Sd Ld Nsk).
Section GSF.
Variable X : mem -> Prop.
Notation GG' := (fun g => Pobjc g /\ Vo g sd /\ X g).
Hypothesis Ncf : Sd <> ObjWorld.COINF.
Hypothesis K : ObjRows.gsfr_keep lp bm bc oc0 SafeB bco pool oo sd X.
Hypothesis Npg : pool <> bco.
Hypothesis Nbp : bcc <> pool.
Hypothesis Nbg : bcc <> bco.
Lemma gsf : forall nb g m m1, GG' g -> ObjRows.GR lp pool oo bcc nb g m -> Mem.valid_block g pool -> Mem.valid_block g bcc ->
  Mem.unchanged_on (BhvStep.SFPn lp bco pool oo m) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> exists g1, GG' g1 /\ ObjRows.GR lp pool oo bcc nb g1 m1
    /\ forall o, oo + 500 <= o -> ZMap.get o ((Mem.mem_contents g1) !! pool) = ZMap.get o ((Mem.mem_contents m1) !! pool).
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
  - split; [ | intros o Oo; apply ObjRows.fol_pool_out; change (Z.of_nat 40) with 40; change ObjWorld.O_CMD with 460; lia ].
    apply (ObjRows.fol_gr_n lp bc SafeB bco pool oo bcc bcc Npg Nbp nb X Nbg 40 g m m1 ltac:(clear; lia) HR (Mem.unchanged_on_nextblock _ _ _ U)).
    exact (ObjRows.sfr_hh lp bco pool oo bcc bcc Hcc Npg Nbp sd nb Nbg Ho Lk g m m1 HR Vp Vc U).
Qed.
End GSF.
Lemma dw_sfr' : forall m m1, dwp m -> Mem.unchanged_on (BhvStep.SFPn lp bco pool oo m) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
  exists nb g1, Ple nb (Mem.nextblock m1) /\ cur m1 /\ GG g1 /\ GR nb g1 m1 /\ (forall o, oo + 500 <= o -> ZMap.get o ((Mem.mem_contents g1) !! pool) = ZMap.get o ((Mem.mem_contents m1) !! pool)).
Proof using All.
  intros m m1 D U N. destruct (ghk m D) as (nb & g & L & C & HG & HR & Va).
  pose proof sd_nf as NC.
  assert (Kg : ObjRows.gsfr_keep lp bm bc oc0 SafeB bco pool oo sd XS)
    by exact (ObjStep.gsfr_g lp H12 bm Hbm bc oc0 SafeB Hbc (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) (NvTab.gsv_safe lp SafeB Hsyms) _
      (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xr_st lp bm bc oc0 SafeB ls)) (ObjStep.xn_ring lp _ (ObjStep.xr_ring lp bm ls))
      (ObjStep.xn_ter lp _ (ObjStep.xr_ter lp bm ls (fun E => False_ind _ (Bool.diff_false_true E)))) bco pool hd k0 sd Hp Hk0).
  destruct (gsf XS NC Kg (SinkTurn.Npg lp bco pool Hco Hp) (SinkTurn.Nbp lp pool bcc Hp Hcc) (SinkTurn.Nbg lp bco bcc Hco Hcc) nb g m m1 HG HR (Va _ _ Hp) (Va _ _ Hcc) U N) as (g1 & HG1 & HR1 & T1).
  exists nb, g1. split; [ exact (Ple_trans _ _ _ L (Mem.unchanged_on_nextblock _ _ _ U)) | split; [ exact (ObjRows.cur_sfr lp bco pool oo m m1 C U) | split; [ exact HG1 | exact (conj HR1 T1) ] ] ].
Qed.
(* ---- 2. ObjGlob.xg: sObjFloor, the gfx pool and its end, find_floor's counters ---- *)
Notation Xb := (fun b => exists id, In id ObjGlob.xg /\ Genv.find_symbol G id = Some b).
Lemma xb_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ObjGlob.xg = false -> ~ Xb b.
Proof using. exact (ObjGlob.nX lp). Qed.
Lemma dw_glb : forall m m1, dwp m -> Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ Xb b) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> dwp m1.
Proof using All.
  intros m m1 D U N. destruct (dw_sfr' m m D (Mem.unchanged_on_refl _ _) (BhvStep.nvB_refl _ _)) as (nb & g & L & C & HG & HR & T).
  assert (Va : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b Sb; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b (proj1 HG) Sb)).
  assert (Ho : 0 <= oo <= 145312) by (clear -Hk0; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  assert (Lk : (Datatypes.length (v_k sd) <= 8)%nat) by exact (Nat.le_0_l 8).
  pose proof (SinkTurn.Npg lp bco pool Hco Hp) as Npg. pose proof (SinkTurn.Nbp lp pool bcc Hp Hcc) as Nbp. pose proof (SinkTurn.Nbg lp bco bcc Hco Hcc) as Nbg.
  pose proof (xb_ne _ _ Hp eq_refl) as Xp. pose proof (xb_ne _ _ Hcc eq_refl) as Xc. pose proof (xb_ne _ _ Hco eq_refl) as Xo.
  pose proof HR as (R1 & UR & PB & _). pose proof (Mem.unchanged_on_nextblock _ _ _ UR) as Lg. pose proof (proj1 N) as PB1.
  assert (Vm : forall b, Mem.valid_block g b -> Mem.valid_block m b) by (intros b V; exact (Plt_Ple_trans _ _ _ V Lg)).
  set (g1 := ObjRows.fol g m1 pool bcc (oo + ObjWorld.O_CMD) 40).
  assert (Ug : Mem.unchanged_on (fun b _ => Mem.valid_block g b /\ ~ Xb b) g g1).
  { constructor.
    - apply Ple_refl.
    - intros b o k p _ Hv. unfold g1. rewrite ObjRows.fol_perm. unfold Mem.valid_block in Hv. split; intros H.
      + split; [ exact Hv | exact (proj2 (PB1 b o k p (Vm b Hv)) (proj2 (PB b o k p Hv) H)) ].
      + exact (proj1 (PB b o k p Hv) (proj1 (PB1 b o k p (Vm b Hv)) (proj2 H))).
    - intros b o (Vb & Nx) Hr. assert (Hr' : Mem.perm m b o Cur Readable) by exact (proj2 (PB b o Cur Readable Vb) Hr).
      pose proof (Mem.unchanged_on_contents _ _ _ U b o (conj (Vm b Vb) Nx) Hr') as E1. unfold g1.
      destruct (peq b bcc) as [-> | Hnb]; [ apply ObjRows.fol_bc; exact (not_eq_sym Nbp) | ].
      destruct (peq b pool) as [-> | Hnp].
      + destruct (zle (oo + 460) o) as [L1 | L1]; [ destruct (zlt o (oo + 500)) as [L2 | L2] | ].
        * apply ObjRows.fol_pool_in. change (Z.of_nat 40) with 40. change ObjWorld.O_CMD with 460. lia.
        * rewrite ObjRows.fol_pool_out by (change (Z.of_nat 40) with 40; change ObjWorld.O_CMD with 460; lia). rewrite E1. symmetry. apply T. lia.
        * rewrite ObjRows.fol_pool_out by (change (Z.of_nat 40) with 40; change ObjWorld.O_CMD with 460; lia). rewrite E1.
          refine (Mem.unchanged_on_contents _ _ _ UR pool o _ Hr). split; [ exact Hnb | intros (_ & Q); unfold ObjWorld.O_CMD in Q; lia ].
      + rewrite ObjRows.fol_other by assumption. rewrite E1. refine (Mem.unchanged_on_contents _ _ _ UR b o _ Hr). split; [ exact Hnb | intros (Q & _); exact (Hnp Q) ]. }
  pose proof (ObjRows.sfr_nv lp bc SafeB bco pool oo bcc bcc Npg Nbp sd nb XS Nbg Ho Lk g m m1 HR N) as Ng.
  pose proof HG as (HP & V & X).
  destruct (ObjGlob.gl_keep lp bm Hbm bc oc0 SafeB Hbc Hsyms (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) g g1 HP Ug Ng (ObjRows.fol_nb _ _ _ _ _ _)) as (HP1 & Fr).
  exists nb. split; [ exact (Ple_trans _ _ _ L (Mem.unchanged_on_nextblock _ _ _ U)) | split ].
  - unfold BhvStep.cur in *. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ C). intros i _. split; [ exact (Vm _ (Va _ _ Hco)) | exact Xo ].
  - exists g1. split; [ split; [ exact HP1 | split ] | ].
    + exact (ObjRows.vo_fol lp bc SafeB bco pool oo bcc bcc Npg Nbp sd nb XS Nbg Ho Lk g m m1 V HR PB1 (Va _ _ Hp)).
    + apply (SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd g g1 HP HP1); [ | exact Fr | exact X ].
      assert (LG : forall b, Mem.valid_block g b -> ~ Xb b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z)
        by (intros b Vb Nx ch z; exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug Vb (fun _ _ => conj Vb Nx))).
      intros la Sl. apply CannonKeep.rings_eq'.
      * intros z off _. unfold ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq. exact (LG _ (Va _ _ Hp) Xp _ _).
      * intros z. unfold ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq. exact (LG _ (Va _ _ Sl) (xb_ne _ _ Sl eq_refl) _ _).
    + apply (ObjRows.fol_gr_n lp bc SafeB bco pool oo bcc bcc Npg Nbp nb XS Nbg 40 g m m1 ltac:(clear; lia) HR (Mem.unchanged_on_nextblock _ _ _ U)).
      intros b o Hb Hr. assert (Q : Mem.valid_block m b /\ ~ Xb b) by (destruct Hb as [-> | (-> & _)]; [ exact (conj (Vm _ (Va _ _ Hcc)) Xc) | exact (conj (Vm _ (Va _ _ Hp)) Xp) ]).
      pose proof (proj2 (Mem.unchanged_on_perm _ _ _ U b o Cur Readable Q (proj1 Q)) Hr) as Hr0.
      exact (conj Hr0 (Mem.unchanged_on_contents _ _ _ U b o Q Hr0)).
Qed.
End S.
