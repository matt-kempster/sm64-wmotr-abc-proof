(* CoinMid.v -- bhvRedCoin@10: the frame-start ghost (Pobjc and what X follows, StarKeep.mid_ok) across the single stores of
   bhv_red_coin_loop: the coin's activeFlags and oInteractStatus, the hidden star's counter, a store into a spawned slot, the
   counter word of a parent that is no hidden star, and play_sound's three. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area obj_behaviors audio_external.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows ObjExit SpawnPc SpawnRow UnloadRows StepFree GsfrKeep PreKeep SlotHole PostKeep NativeSweep FloorList ObjLoop ObjCensus HsKeep SndXc FfWorld.
Import FfWorld.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require NativeSpawn NativeRun NativeBulk.
From SM64.Proofs.WMotRRequiresA Require StarKeep StarOw CoinOw.
Module CM := SM64.Proofs.Interp.CMem.
Module SK := StarKeep.
Module SO := StarOw.
Module NS := NativeSpawn.
Module SR := SpawnRow.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OB := SM64.Generated.obj_behaviors.
Module AX := SM64.Generated.audio_external.

Lemma nil_good : SK.ws_good [] = true. Proof. vm_compute. reflexivity. Qed.
Lemma ps_good : SK.ws_good SndXc.ps_globals = true. Proof. vm_compute. reflexivity. Qed.

Section MID.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variable pool : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Notation mid_ok := (SK.mid_ok lp bm bc0 oc0 SafeB pool).

  Lemma sym_out : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id OLP._gObjectPool = false -> b <> pool.
  Proof using Hp. intros id b Hs N ->. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ Hs Hp)). Qed.

  (* ---- 1. one store of a number into slot j at 116, 244 or 308 ---- *)
  Section SLOT.
  Variables (g g1 : mem) (j d : Z) (ch : memory_chunk) (i : int).
  Hypothesis Hj : 0 <= j < OW.NSLOT.
  Hypothesis Hd : (d = 116 /\ size_chunk ch = 2) \/ ((d = 244 \/ d = 308) /\ size_chunk ch = 4).
  Hypothesis S : Mem.store ch g pool (j * OW.OSZ + d) (Vint i) = Some g1.
  Hypothesis HP : Pobjc g.

  Lemma sl_out : forall ch' b z, b <> pool -> Mem.load ch' g1 b z = Mem.load ch' g b z.
  Proof using S. intros ch' b z N. exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl N)). Qed.
  Lemma sl_in : forall ch' k off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (k <> j \/ off + size_chunk ch' <= d \/ d + size_chunk ch <= off) ->
    Mem.load ch' g1 pool (k * OW.OSZ + off) = Mem.load ch' g pool (k * OW.OSZ + off).
  Proof using S Hd.
    intros ch' k off A B C. apply (Mem.load_store_other _ _ _ _ _ _ S). right. unfold OW.OSZ in *.
    destruct C as [C | C]; [ | lia ]. destruct (Z.lt_trichotomy k j) as [L | [L | L]]; [ lia | destruct (C L) | lia ].
  Qed.
  Lemma sl_sym : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id OLP._gObjectPool = false -> forall ch' z, Mem.load ch' g1 b z = Mem.load ch' g b z.
  Proof using S Hp. intros id b Hs N ch' z. apply sl_out. exact (sym_out id b Hs N). Qed.
  Ltac dz := unfold OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_BHV, OW.O_HSCOUNT, OW.O_FLAGS, OW.O_INTSTAT, OW.O_PARENT, OW.OSZ, O_INTERACT_TYPE, RAW_OFF in *; cbn [size_chunk] in *; lia.
  Lemma sl_cmd : forall k, OW.ld32 g1 pool (k * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (k * OW.OSZ + OW.O_CMD).
  Proof using S Hd. intros k. unfold OW.ld32. rewrite !CM.load_eq. apply sl_in; dz. Qed.
  Lemma sl_runs : forall k id, OW.runs G pool g1 k id = OW.runs G pool g k id.
  Proof using S Hd. intros k id. unfold OW.runs. rewrite sl_cmd. reflexivity. Qed.
  (* sl_in in CoinOw's form *)
  Lemma sl_two : forall ch' k off, 0 <= off -> off + size_chunk ch' <= OW.OSZ ->
    (k <> j \/ off + size_chunk ch' <= OW.O_HSCOUNT \/ OW.O_HSCOUNT + 4 <= off) ->
    (k <> j \/ ((off + size_chunk ch' <= OW.O_FLAGS \/ OW.O_FLAGS + 2 <= off) /\ (off + size_chunk ch' <= OW.O_INTSTAT \/ OW.O_INTSTAT + 4 <= off))) ->
    Mem.load ch' g1 pool (k * OW.OSZ + off) = Mem.load ch' g pool (k * OW.OSZ + off).
  Proof using S Hd.
    intros ch' k off A B C1 C2. apply sl_in; [ exact A | exact B | ].
    destruct C1 as [C1 | C1]; [ left; exact C1 | ]. destruct C2 as [C2 | C2]; [ left; exact C2 | right; dz ].
  Qed.
  Lemma sl_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof using S Hp Hd.
    intros la Sl. apply (CoinOw.rings_d g g1 pool j j sl_two). intros z. apply PK.ld32_eq. exact (sl_sym _ la Sl ltac:(vm_compute; reflexivity)).
  Qed.

  (* what obj_w_star and obj_w_coin ask off the pool *)
  Lemma sl_env :
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol G id = Some b ->
       forall ch' z, Mem.load ch' g1 b z = Mem.load ch' g b z)
    /\ PK.surf_keep g g1 G /\ (OW.ctr_s_ok G g -> OW.ctr_s_ok G g1)
    /\ (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] -> Mem.load Mint32 g1 bm z = Mem.load Mint32 g bm z)
    /\ (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol G s = Some b ->
       forall ch' z, Mem.load ch' g1 b z = Mem.load ch' g b z).
  Proof using S Hp Hd Hbm_sym.
    split; [ | split; [ | split; [ | split ] ] ].
    - intros id b _ Hn Hs. apply (sl_sym id b Hs). destruct (Pos.eqb_spec id OLP._gObjectPool) as [-> | N]; [ vm_compute in Hn; discriminate Hn | reflexivity ].
    - assert (KG' : forall id b, In id OW.surf_gids -> Genv.find_symbol G id = Some b -> forall ch' z, Mem.load ch' g1 b z = Mem.load ch' g b z).
      { intros id b I Hs. apply (sl_sym id b Hs). unfold OW.surf_gids, FloorList.part_ids in I. cbn [In] in I.
        destruct I as [<- | [<- | [<- | [<- | []]]]]; vm_compute; reflexivity. }
      assert (KPn : forall Q, Ple (Genv.genv_next G) Q -> forall ch' z, Mem.load ch' g1 Q z = Mem.load ch' g Q z).
      { intros Q HQ ch' z. apply sl_out. intros ->. pose proof (Genv.genv_symb_range _ _ Hp). unfold Plt, Ple in *. lia. }
      intros pool' Sp. rewrite Hp in Sp. injection Sp as <-. split.
      + intros Cso. apply (OW.surf_obj_ok_ext G pool g g1); [ exact KG' | | | exact Cso ].
        * intros Q ? ? HQ _ _ ch' z _. exact (KPn Q HQ ch' z).
        * intros i0 j0 _ Hj0.
          assert (Hj' : 35 <= j0 <= 37)
            by (unfold OW.ANGV in Hj0; cbn [In] in Hj0; destruct Hj0 as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply sl_in; dz.
      + intros mv. apply (OW.cls_surf_ext G pool g g1 mv KG'). intros Q ? ? HQ _ _ ch' z _. exact (KPn Q HQ ch' z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ]. apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch' z. apply (sl_sym _ b Hs). vm_compute. reflexivity.
    - intros z _. apply (sl_sym _ bm Hbm_sym). vm_compute. reflexivity.
    - intros s b I Hs. destruct (ObjExit.scr_ids_ne3 s I) as (_ & N2). apply (sl_sym s b Hs). apply Pos.eqb_neq. exact N2.
  Qed.

  Lemma sl_mid : (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    (forall s, In s SK.mpc -> OW.runs G pool g j s = false) -> OW.obj_w G bm g1 -> mid_ok g g1.
  Proof using All.
    intros Hring Rx0 How1. pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (Hring la rs S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) as Hin.
    split; [ | split; [ exact sl_rings | split; [ exact sl_cmd | split ] ] ].
    - refine (SK.slot_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv [] nil_good pool j Hp Hj g g1 HP
                Hring Rx0 _ (BhvStep.nvB_store_c _ _ _ _ _ _ _ S _) (Mem.nextblock_store _ _ _ _ _ _ S) _ _ How1).
      + apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros z Hz (HK & _). unfold ObjCreate.KP in HK. unfold OW.OSZ in *.
        destruct HK as [HK | HK]; [ exact (HK eq_refl) | lia ].
      + destruct ch; exact I.
      + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        assert (Nk : j <> km).
        { intros <-. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C j Hj Lg) as (sm & _ & Es & ((b & Sb & Lb) & _)).
          pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R.
          unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lb in R. unfold OW.sym_is, OW.MARIOS in R.
          rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
        destruct (Kd0 j Hin Nk) as (t & Lt & It & _). exists t.
        split; [ rewrite sl_in; [ exact Lt | dz .. ] | split; [ exact It | ] ].
        destruct (proj1 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C j Hin) t Lt) as (P1 & P2 & _).
        split; intros E; [ pose proof (P1 E) as R; rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in R
                         | pose proof (P2 E) as R; rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in R ]; discriminate R.
      + intros _ a Ha. assert (Ha' : 35 <= a <= 37) by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        apply sl_in; dz.
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
      rewrite (sl_sym _ b Hs eq_refl). reflexivity.
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K. apply sl_out. exact (StepFree.kb_ne G _ pool Hp eq_refl b K).
  Qed.

  (* ---- the coin: activeFlags := 0, then oInteractStatus := 0 ---- *)
  Lemma coin_mid : (d = 116 \/ d = 308) -> OW.runs G pool g j OW.REDS = true ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    (exists s, Mem.load Mint32 g pool (j * OW.OSZ + OW.O_INTSTAT) = Some (Vint s) /\ Int.and s OW.INTERACTED <> Int.zero) ->
    Mem.load Mint16signed g1 pool (j * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero) -> mid_ok g g1.
  Proof using All.
    intros Hd2 Rr Hring S0 F0. destruct sl_env as (E1 & E2 & E3 & E4 & E5). pose proof HP as (_ & _ & _ & _ & _ & How).
    assert (Pj : forall x, OW.rc_pend G pool g x j = true).
    { intros x. destruct S0 as (s & Ls & Es). unfold OW.rc_pend. rewrite Rr.
      assert (Hdn : OW.rc_done pool g j = false); [ | rewrite Hdn; reflexivity ].
      unfold OW.rc_done, OW.ld32. rewrite !CM.load_eq, Ls.
      destruct (Mem.load Mint16signed g pool (j * OW.OSZ + OW.O_FLAGS)) as [[| f | | | |] |]; try reflexivity.
      destruct (Int.eq (Int.and f Int.one) Int.zero); [ | reflexivity ]. cbn [andb].
      destruct (Int.eq (Int.and s OW.INTERACTED) Int.zero) eqn:E; [ | reflexivity ].
      exfalso. apply Es. exact (Int.same_if_eq _ _ E). }
    apply sl_mid; [ exact Hring | | ].
    - intros s Hs. destruct (OW.runs G pool g j s) eqn:R; [ exfalso | reflexivity ].
      pose proof (CoinOw.runs_inj _ _ _ _ _ _ Rr R) as <-. vm_compute in Hs. repeat (destruct Hs as [Hs | Hs]; [ discriminate Hs | ]). exact Hs.
    - refine (CoinOw.obj_w_coin g g1 G pool j j sl_two (or_introl _) F0 S0 Rr Hp Hring bm E1 E2 E3 E4 E5 _ How).
      + apply sl_in; dz.
      + intros la rs Sl R ND RC _. apply (OW.rcount_ext G pool g g1 rs rs (incl_refl _)); [ | | | exact RC ].
        * intros x. apply sl_runs.
        * intros x. apply sl_in; dz.
        * intros x. apply OW.filter_len_mono. intros y _ E. destruct (Z.eq_dec y j) as [-> | N]; [ exact (Pj x) | ].
          rewrite <- E. symmetry. apply OW.rc_pend_ext; [ apply sl_runs | apply sl_in; dz .. ].
  Qed.

  (* ---- the hidden star's counter ---- *)
  Lemma star_mid : d = 244 -> size_chunk ch = 4 -> ch = Mint32 -> OW.runs G pool g j OW.HSTARS = true -> Int.signed i < 8 ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> OW.rcount_ok G pool g1 rs) -> mid_ok g g1.
  Proof using All.
    intros Ed _ Ech Rr I8 Hring RC1. destruct sl_env as (E1 & E2 & E3 & E4 & E5). pose proof HP as (_ & _ & _ & _ & _ & How).
    apply sl_mid; [ exact Hring | | ].
    - intros s Hs. destruct (OW.runs G pool g j s) eqn:R; [ exfalso | reflexivity ].
      pose proof (CoinOw.runs_inj _ _ _ _ _ _ Rr R) as <-. vm_compute in Hs. repeat (destruct Hs as [Hs | Hs]; [ discriminate Hs | ]). exact Hs.
    - refine (SO.obj_w_star g g1 G pool j _ _ Hp bm E1 E2 E3 E4 E5 (fun la rs Sl R _ _ _ => RC1 la rs Sl R) How).
      + intros ch' k off A B C. apply sl_in; [ exact A | exact B | dz ].
      + exists i. split; [ | exact I8 ]. pose proof S as S'. rewrite Ech, Ed in S'. exact (Mem.load_store_same _ _ _ _ _ _ S').
  Qed.

  (* ---- word 27 of a slot that is neither Mario nor a hidden star, listed or not ---- *)
  Lemma par_mid : d = 244 -> ch = Mint32 -> OW.runs G pool g j OW.MARIOS = false -> OW.runs G pool g j OW.HSTARS = false -> mid_ok g g1.
  Proof using All.
    intros Ed Ech Rm Rh. pose proof HP as (P1 & P2 & P3 & P4 & _ & P6). pose proof S as S'. rewrite Ech, Ed in S'.
    destruct (HsKeep.hs_pc lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool j Hp Hj g g1 Mint32 (Vint i) eq_refl I S'
                (conj P1 (conj P2 (conj P3 (conj P4 P6)))) Rm Rh) as (Q1 & Q2 & Q3 & Q4 & Q6).
    split; [ exact (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj (RenderKeep.phiw_surf_apart lp bm _ g1 Q2) Q6))))) | ].
    split; [ exact sl_rings | split; [ exact sl_cmd | split ] ].
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
      rewrite (sl_sym _ b Hs eq_refl). reflexivity.
    - apply (StepFree.sfr_ld lp bm g g1 P2). intros b z _ K. apply sl_out. exact (StepFree.kb_ne G _ pool Hp eq_refl b K).
  Qed.
  End SLOT.

  (* ---- 2. play_sound's stores ---- *)
  Section SND.
  Variables (WS : list ident) (RQ : ident).
  Hypothesis HWS : SK.ws_good WS = true.
  Hypothesis Hrq : In RQ WS.
  Hypothesis HSafeB_snd : forall b, Genv.find_symbol G RQ = Some b -> ~ SafeB b.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Definition gsym (b : block) : Prop := exists id, Genv.find_symbol G id = Some b.
  (* a store play_sound may do (WS its globals, RQ the requests): a number, or a global's address among the requests *)
  Definition snd_ok (ch : memory_chunk) (b : block) (v : val) : Prop :=
    (rgb lp WS b /\ NativeBulk.nptr ch v)
    \/ (Genv.find_symbol G RQ = Some b /\ exists bg o, v = Vptr bg o /\ gsym bg).
  Lemma snd_mid : forall g g1 ch b z v, Pobjc g ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k0 (concat rs)) ->
    (forall s, In s SK.mpc -> OW.runs G pool g k0 s = false) ->
    snd_ok ch b v -> Mem.store ch g b z v = Some g1 -> mid_ok g g1.
  Proof using All.
    intros g g1 ch b z v HP Hring Rx0 Hok S.
    assert (Rb : rgb lp WS b).
    { destruct Hok as [(R & _) | (Hs & _)]; [ exact R | exists RQ; split; [ exact Hrq | exact Hs ] ]. }
    assert (LG : forall b', ~ rgb lp WS b' -> forall ch' z', Mem.load ch' g1 b' z' = Mem.load ch' g b' z').
    { intros b' N ch' z'. apply (Mem.load_store_other _ _ _ _ _ _ S). left. intros ->. exact (N Rb). }
    pose proof (Mem.nextblock_store _ _ _ _ _ _ S) as NB.
    assert (NV : BhvStep.nvB gsym g g1).
    { apply (BhvStep.nvB_store_c _ _ _ _ _ _ _ S). destruct Hok as [(_ & N) | (_ & bg & o & -> & Hg)]; [ exact (N _) | destruct ch; first [ exact I | exact Hg ] ]. }
    pose proof HP as ((_ & _ & HM) & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (Hring la rs S2 Hr) as Hin.
    pose proof (SK.gl_pool lp WS HWS pool Hp g g1 LG) as Lpl.
    split; [ | split; [ exact (SK.gl_rings lp WS HWS pool Hp g g1 LG) | split; [ exact (SK.gl_cmd lp WS HWS pool Hp g g1 LG)
      | split; [ exact (SK.gl_tsa lp WS HWS g g1 LG) | exact (SK.gl_sfr lp bm WS HWS g g1 LG Hphi) ] ] ] ].
    assert (sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
    { intros k Hk E. assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
      pose proof (PreKeep.Uj k Hk) as U1. rewrite Eo, (PreKeep.Uj k0 Hk0) in U1. unfold OW.OSZ in U1. lia. }
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b1 & Sb & Lc) & _)).
      intros ->. pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R.
      unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
      rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof HWS as HW'. unfold SK.ws_good in HW'. apply andb_prop in HW' as [HW' _]. apply andb_prop in HW' as [W1 W2].
    assert (W3 : SpawnPc.ws_lv WS = true).
    { unfold SpawnPc.ws_lv. apply forallb_forall. intros x Hx. rewrite (proj1 (forallb_forall _ _) W2 x Hx). reflexivity. }
    assert (U' : Mem.unchanged_on (fun b' z' => ObjAlloc.AKEEP pool la fl bpg b' z'
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b' z' /\ ~ rgb lp WS b') g g1).
    { apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i _ (_ & _ & N). exact (N Rb). }
    assert (R7' : forall b0 ofs b' o', SafeB b0 -> Mem.loadv Mptr g1 (Vptr b0 ofs) = Some (Vptr b' o') -> SafeB b').
    { destruct Hok as [(_ & N) | (Hs & _)].
      - apply (BhvStep.closed_nvB SafeB (fun _ => False) g g1 (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (N _)) (fun b0 F => False_ind _ F)).
        + exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
        + intros b0 ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b0 ofs b' o' HM Hb0 L).
      - intros b0 ofs b' o' Hb0 L. cbn [Mem.loadv] in L. rewrite (Mem.load_store_other _ _ _ _ _ _ S) in L by (left; intros ->; exact (HSafeB_snd b Hs Hb0)).
        exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b0 ofs b' o' HM Hb0 L). }
    assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
              (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
    { intros gp Hcl _ Hsy. exists gp. split; [ intros b0 H; exact H | ].
      exact (ObjExit.nvB_closed gsym gp g g1 Hcl NV NB (fun b0 H => let (id, Hs) := H in Hsy id b0 Hs)). }
    assert (Av : ClearKeep.pflag = true -> forall a, In a OW.ANGV ->
      Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))) by (intros _ a _; apply Lpl).
    refine (SpawnPc.pobjc_core lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hp S2 S3 Hb WS W1
              g g1 k0 HP NB (proj1 NV) U' CL R7' Hk0 _ (fun Pf => or_intror (or_intror (Av Pf))) _ _ (SK.gl_ow lp bm Hbm_sym WS HWS g g1 LG How) _).
    - rewrite Lpl. destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
      assert (Nk : k0 <> km) by (intros <-; exact (Mne k0 Hk0 Lg eq_refl)).
      destruct (Kd0 k0 Hin Nk) as (t & Lt & It & _). exists t. split; [ exact Lt | split; [ exact It | ] ].
      destruct (proj1 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin) t Lt) as (P1 & P2 & _).
      split; intros E; [ pose proof (P1 E) as R; rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in R
                       | pose proof (P2 E) as R; rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in R ]; discriminate R.
    - intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. intros L. exact (Mne k0 Hk0 L eq_refl).
    - intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & _ & _ & Pk).
      rewrite L in Lu. rewrite (sv_inj k Rk ltac:(congruence)) in Pk.
      destruct Pk as [Pk | Pk]; [ rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in Pk | rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in Pk ]; discriminate Pk.
    - eapply SpawnPc.lvl1; try eassumption.
      eapply SpawnPc.aud1; eassumption.
  Qed.
  End SND.

  (* ---- 3. a store into a spawned slot (NativeRun.own_pc asks the running script outside sp_scripts) ---- *)
  Lemma kid_mid : forall go g g1 j d ch v c bs, Genv.find_symbol G BS._gCurrentObject = Some go -> 0 <= j < OW.NSLOT -> ClearKeep.pflag = false ->
    NS.kidf c = true -> Genv.find_symbol G c = Some bs ->
    Mem.load Mint32 g pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr bs Ptrofs.zero) ->
    Mem.load Mint32 g pool (j * OW.OSZ + OW.O_SIDX) = Some (Vint Int.zero) ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    NativeRun.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
    Mem.store ch g pool (j * OW.OSZ + d) v = Some g1 -> Pobjc g -> mid_ok g g1.
  Proof using All.
    intros go g g1 j d ch v c bs Hgo Rj Pf Kid Hbs L1 L2 Ri Od Nv Sg HP.
    destruct (NS.kidf_ok c Kid) as (w & _ & _ & _ & _ & _ & Hch & Hs1 & Hs2).
    destruct (SR.child_okf_cls _ _ Hch) as (Hlive & _ & (s & Is & Es & Ei & Ek) & Npin & _).
    assert (Npg : pool <> go) by (intros <-; pose proof (Genv.genv_vars_inj _ _ _ Hp Hgo) as Q; vm_compute in Q; discriminate Q).
    assert (V0 : BhvStep.Vo lp pool (j * OW.OSZ) g s).
    { split; [ exists bs | split ].
      - rewrite Es, Ei. split; [ exact Hbs | exact L1 ].
      - rewrite Ek. exact L2.
      - rewrite Ek. intros n f Hf. destruct n; discriminate Hf. }
    assert (Q0 : ObjFamily.Qfam (v_s s) s) by (rewrite Es; exact (ObjFamily.Qfam_start c s Es Hlive (fun H => Npin (SpawnOw.sink_pinned c H)))).
    assert (G0 : existsb (Pos.eqb (v_s s)) BhvStep.sp_scripts = false) by (rewrite Es; exact Hs1).
    assert (C0 : v_s s <> OW.COINF) by (rewrite Es; exact Hs2).
    destruct (NativeRun.okd_ok _ _ Od) as (D1 & D2 & D3 & _).
    assert (Off : forall i, j * OW.OSZ + d <= i < j * OW.OSZ + d + size_chunk ch -> ~ BhvStep.SFPn lp go pool (j * OW.OSZ) g pool i).
    { intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
      rewrite (PreKeep.Uj j Rj) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
      - apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
      - destruct (D3 r Hr); lia.
      - exact (Npg E).
      - exact (E eq_refl). }
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool (j * OW.OSZ) g) g g1) by exact (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg Off).
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg (Nv _)).
    assert (Hav : v_s s = OW.COINF -> Mem.unchanged_on (BhvStep.AVP pool (j * OW.OSZ)) g g1) by (intros E; destruct (C0 E)).
    split; [ | split; [ exact (GsfrKeep.rings1 lp go pool j s Hp Rj g g1 U Hav NB) | split; [ exact (GsfrKeep.cmd1 lp go pool j s Rj g g1 U Hav NB) |
      split; [ exact (GsfrKeep.tsa1 lp go pool j Hp g g1 U NB) | exact (GsfrKeep.sfr1 lp go pool j Hp g g1 U NB bm (proj1 (proj2 HP))) ] ] ] ].
    refine (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
        go pool j s s Hp Rj g g1 HP V0 _ Q0 G0 U NVg Hav NB).
    intros la' rs' Sl R. split; [ exact (Ri la' rs' Sl R) | ]. intros E. rewrite Pf in E. discriminate E.
  Qed.
End MID.
