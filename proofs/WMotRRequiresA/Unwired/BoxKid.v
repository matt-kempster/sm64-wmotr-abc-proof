(* BoxKid.v -- the box's children: a spawn, a store into the child's own slot and one into the seed or sMistParticles keep     *)
(* BoxRows.J_ and the box's own cells (Kb).  child_pc: GsfrKeep.gsfr_pc without the platform clause, then plat_still by hand   *)
(* (the platform is in ring 9, an ordinary child is not).                                                                     *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers behavior_actions behavior_data spawn_object platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame ObjInv ObjRows ObjCensus
  CtrCall SpawnOw SpawnNv FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree ObjStep ObjLoop NativeSpawn NativeBulk NativeRun GsfrKeep PreKeep RenderKeep PlatformKeep
  PostKeep NvTab FpuFloor TurnRow SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxTurn BoxRows TurnWalk LidLoop.
From SM64.Proofs Require SpawnBodies.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.
Module NS := NativeSpawn.
Module NR := NativeRun.
Module PK := PollKeep.

Lemma sp_ter : forallb (fun x => existsb (Pos.eqb x) BhvStep.sp_scripts) [OW.BOXS; OW.LIDS] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nmemb : forall x l, existsb (Pos.eqb x) l = false -> ~ In x l.
Proof. intros x l E H. rewrite (proj2 (existsb_exists _ _) (ex_intro _ x (conj H (Pos.eqb_refl x)))) in E. discriminate E. Qed.
Lemma c_names : forall c, In c (map v_s vm_tab) -> Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false.
Proof.
  assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true) by (vm_compute; reflexivity).
  intros c Tc. pose proof (proj1 (forallb_forall _ _) T c Tc) as E. apply andb_prop in E as [E1 E2].
  apply negb_true_iff in E1, E2. exact (conj E1 E2).
Qed.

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
Variables pool la0 : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl0 : Genv.find_symbol G object_list_processor._gObjectListArray = Some la0.
Notation VE := (NS.NE lp).
Let scrS : forall b, BhvStep.scr_b lp b -> SafeB b := TurnWalk.scr_s lp SafeB Hsyms.
Let gsvS := NvTab.gsv_safe lp SafeB Hsyms.

Section RAW.
Variables (go bcc : block) (kc : Z).
Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Hkc : 0 <= kc < OW.NSLOT.
Notation oc := (kc * OW.OSZ).
Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In kc (concat rs).
Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.
(* the first part of KidPin.pin_step_w: a spawn leaves another slot's cells from 104 on *)
Lemma so_cells : forall c w bsc, In c (map v_s vm_tab) -> Genv.find_symbol G c = Some bsc -> nth_error (BhvVM.words c) 0 = Some (Init_int32 w) ->
  0 <= ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10 ->
  forall m mdl t ms vr, NS.JS lp bm bc oc0 SafeB go pool bcc kc st0 nb0 X st m ->
  eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
  Ple (Mem.nextblock m) (Mem.nextblock ms) /\ forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oc + d) = Mem.load ch m pool (oc + d).
Proof using H12 Hbm Hbc Hp Hbcc Hkc HXr N12 Hsyms.
    intros c w bsc Tcs Hbsc Hw (W13 & W4 & W5 & W10) m mdl t ms vr HJ Hev.
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false ->
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (VE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (VE _ _ _ _ Hs Hp E2 E) ]. }
    assert (Rm : OW.rings m pool la = Some rs)
      by (rewrite (SR.t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS); exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : OW.free_list m pool fl = Some fs)
      by (rewrite (SR.t_free lp pool bcc fl kc Hp Hbcc Hf g m Ug VS); exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : OW.gfx_ok G pool m).
    { intros x Hx. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SR.tslot lp pool bcc kc Hp Hbcc g m Ug VS) by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SR.tsym lp pool bcc kc Hp Hbcc g m Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (c_names c Tcs) as Hcb.
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Tcs Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G m).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    destruct (NS.spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ mdl bsc Ptrofs.zero w t ms vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
    assert (Hin : In kc (concat rs)) by exact (HXr g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (R12 : ~ In kc (nth 12%nat rs [])).
    { intros H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12. exact (N12 Hid). }
    assert (Nk : k <> kc).
    { intros ->. destruct Tk as [(E & _) | (Ef & _ & (l & t0 & r0 & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 kc Nd kc Hin eq_refl).
      - apply R12. rewrite E. left. reflexivity. }
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ ~ LsContract.gblk G UnloadObj.ws_u b) m ms).
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 A2) ]. }
    assert (Vm : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block m x)
      by (intros id x Hs; exact (Plt_Ple_trans _ _ _ (VS _ _ Hs) (Ple_trans _ _ _ Hgn Hn))).
    assert (Vs : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
      by (intros id x Hs; exact (Plt_Ple_trans _ _ _ (Vm _ _ Hs) (Mem.unchanged_on_nextblock _ _ _ Uc))).
    (* the cells of another slot from 104 on *)
    assert (LE : forall ch j d, 0 <= j < OW.NSLOT -> j <> k -> 104 <= d -> d + size_chunk ch <= OW.OSZ ->
              Mem.load ch ms pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d)).
    { intros ch j d Hj Njk D1 D2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc (Vm _ _ Hp)). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (VE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (VE _ _ _ _ Hp Hl eq_refl K) | exact (VE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    split; [ exact (Mem.unchanged_on_nextblock _ _ _ Uc) | ]. intros ch d D1 D2. exact (LE ch kc d Hkc (fun E => Nk (eq_sym E)) D1 D2).
Qed.
End RAW.
Ltac gi := match goal with HM : In _ [NR.SEED; NR.MIST] |- _ => destruct HM as [<- | [<- | []]]; vm_compute; reflexivity end.
  Lemma glob_pc : forall MIST g ch b z v g1, In MIST [NR.SEED; NR.MIST] -> Pobjc g -> Genv.find_symbol G MIST = Some b -> (forall bp op, v <> Vptr bp op) ->
    Mem.store ch g b z v = Some g1 -> Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof using H12 Hbm Hbc Hp Hoc0.
    intros MIST g ch b z v g1 HM HP Hs Hv S. pose proof HP as (P1 & P2 & P3 & P4 & _ & P6). 
    assert (K1 : ClearKeep.gs_ok MIST = true) by gi. assert (K2 : existsb (Pos.eqb MIST) PollKeep.ow_ids = false) by gi.
    assert (K3 : existsb (Pos.eqb MIST) (map v_s vm_tab ++ OW.BH3) = false) by gi.
    destruct (ClearKeep.gstore_core lp H12 bm Hbm bc oc0 SafeB Hbc Hoc0 MIST b ch z v g g1 Hs K1 Hv S P1 P2 P3 P4)
      as (Q1 & Q2 & Q3 & Q4 & LO).
    assert (NI : forall id b', Genv.find_symbol G id = Some b' -> Pos.eqb id MIST = false -> b' <> b)
      by (intros id b' Hs' N; exact (VE _ _ _ _ Hs' Hs N)).
    assert (Npb : pool <> b) by exact (NI _ _ Hp ltac:(gi)).
    split; [ | split; [ | split; [ | split ] ] ].
    - split; [ exact Q1 | split; [ exact Q2 | split; [ exact Q3 | split; [ exact Q4 | split; [ exact (RenderKeep.phiw_surf_apart lp bm _ g1 Q2) | ] ] ] ] ].
      apply (PollKeep.obj_w_unch g g1 G bm); [ | | | | exact P6 ].
      + intros id' b' Hin Hs' ch' z'. apply LO. exact (NI id' b' Hs' (NR.nin_ne _ _ _ K2 Hin)).
      + intros b' Hb ch' z'. apply LO. intros ->. pose proof (Genv.genv_symb_range _ _ Hs). unfold Plt, Ple in *. lia.
      + intros z' _. apply LO. exact (NI _ _ Hbm ltac:(gi)).
      + intros s b' Hin Hs' ch' z'. apply LO. exact (NI s b' Hs' (NR.nin_ne _ _ _ K3 Hin)).
    - intros la Sl. apply (PK.rings_eq g g1).
      + intros ch' k off _ _ _ _ _. exact (LO _ _ _ Npb).
      + intros z'. apply PK.ld32_eq. intros ch' z''. exact (LO _ _ _ (NI _ _ Sl ltac:(gi))).
    - intros i. apply PK.ld32_eq. intros ch' z'. exact (LO _ _ _ Npb).
    - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b' |] eqn:Ht; [ | reflexivity ].
      rewrite LO; [ reflexivity | exact (NI _ _ Ht ltac:(gi)) ].
    - exact (StepFree.sfr_store lp bm g g1 _ _ b _ _ P2 Hs ltac:(gi) S).
  Qed.


  Lemma child_pc : forall go g j s ch d v g1, Genv.find_symbol G BS._gCurrentObject = Some go -> Pobjc g -> StepFree.pl9 G g -> 0 <= j < OW.NSLOT ->
    BhvStep.Vo lp pool (j * OW.OSZ) g s -> ObjFamily.Qfam (v_s s) s -> existsb (Pos.eqb (v_s s)) BhvStep.sp_scripts = false -> v_s s <> OW.COINF ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs)) ->
    NR.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v -> Mem.store ch g pool (j * OW.OSZ + d) v = Some g1 -> Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof using H12 Hbm Hbc Hp Hsyms.
    intros go g j s ch d v g1 Hgo HP P9 Rj V0 Q0 G0 C0 R0 Hd Nv Sg.
    assert (Npg : pool <> go) by exact (VE _ _ _ _ Hp Hgo eq_refl).
    destruct (NR.okd_ok _ _ Hd) as (D1 & D2 & D3 & _).
    assert (Off : forall i, j * OW.OSZ + d <= i < j * OW.OSZ + d + size_chunk ch -> ~ BhvStep.SFPn lp go pool (j * OW.OSZ) g pool i).
    { intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
      rewrite (PreKeep.Uj j Rj) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
      + apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
      + destruct (D3 r Hr); lia.
      + exact (Npg E).
      + exact (E eq_refl). }
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool (j * OW.OSZ) g) g g1) by exact (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg Off).
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg (Nv _)).
    assert (Hav : v_s s = OW.COINF -> Mem.unchanged_on (BhvStep.AVP pool (j * OW.OSZ)) g g1) by (intros E; destruct (C0 E)).
    pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6).
    assert (PO : @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off g) by exact (conj P1 (conj P2 (conj P3 (conj I (conj P5 P6))))).
    assert (P1' : @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off g1).
    { refine (@GsfrKeep.gsfr_pc lp ClearKeep.pf_off H12 bm Hbm bc oc0 SafeB Hbc scrS gsvS go pool j s s Hp Rj g g1 PO V0 _ Q0 G0 U NVg Hav NB).
      intros la' rs' Sl R. split; [ exact (R0 la' rs' Sl R) | ]. intros E. discriminate E. }
    assert (Pl : PlatformKeep.plat_still lp g1).
    { intros bp w Sb L. assert (Nb : bp <> pool) by exact (VE _ _ _ _ Sb Hp eq_refl).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Sg) in L by (left; exact Nb).
      destruct (P4 bp w Sb L) as [Z | (pb & po & -> & Spb & Hk & Hal)]; [ left; exact Z | right ].
      destruct (P9 bp _ Sb L) as [Z | (pool' & la & rs & k & Sp' & Sl & R & Rk & Ek & Ik)]; [ discriminate Z | ].
      rewrite Hp in Sp'. injection Sp' as <-. unfold OW.slot_v in Ek. injection Ek as -> ->.
      assert (Nk : k <> j).
      { intros ->. pose proof P6 as (pool' & la' & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & C).
        rewrite Hp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-.
        pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R in R1. injection R1 as <-.
        pose proof (proj1 (forallb_forall _ _) sp_ter) as T. cbn [In] in T.
        destruct (proj1 (proj2 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C)) 9%nat j (or_introl eq_refl) Ik) as [E | [E | E]];
          apply (proj1 (CtrCall.runs_Vo lp pool j g s _ V0)) in E; first [ exact (C0 E) | rewrite E in G0; rewrite T in G0 by auto; discriminate G0 ]. }
      exists pool, (Ptrofs.repr (k * OW.OSZ)). split; [ reflexivity | split; [ exact Hp | split; [ | exact Hal ] ] ].
      intros a Ha. rewrite <- (Hk a Ha). cbn [Mem.loadv]. apply (Mem.load_store_other _ _ _ _ _ _ Sg). right.
      assert (Ra : 35 <= a <= 37) by (cbn [In] in Ha; lia).
      assert (Eu : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr (136 + 4 * a))) = k * OW.OSZ + (136 + 4 * a)).
      { unfold Ptrofs.add. unfold OW.OSZ, OW.NSLOT in *. rewrite (Ptrofs.unsigned_repr (k * 608)), (Ptrofs.unsigned_repr (136 + 4 * a)) by (change Ptrofs.max_unsigned with 4294967295; lia).
        apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. }
      rewrite Eu. cbn [size_chunk]. unfold OW.OSZ in *. lia. }
    pose proof (GsfrKeep.rings1 lp go pool j s Hp Rj g g1 U Hav NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool j s Rj g g1 U Hav NB) as Cmd.
    destruct P1' as (Q1 & Q2 & Q3 & _ & Q5 & Q6).
    exact (conj (conj Q1 (conj Q2 (conj Q3 (conj Pl (conj Q5 Q6))))) (conj Rng (conj Cmd (conj (GsfrKeep.tsa1 lp go pool j Hp g g1 U NB) (GsfrKeep.sfr1 lp go pool j Hp g g1 U NB bm P2))))).
  Qed.

Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs0 : list (list Z)).
Hypothesis B : BoxRows.BX lp bm bc oc0 SafeB pool la0 bco bcc k0 m0 st0 rs0.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la0 9) pool k0).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la0 bco bcc k0 m0 st0).
Notation Kb := (BoxRows.Kb pool bco k0).
Notation CH := (NS.CH lp pool k0).
Let Hco := BoxRows.b_co B.
Let Hcc := BoxRows.b_cc B.
Let Hk0 := BoxRows.b_k B.
Let E0 := BoxRows.b_E B.
Notation Hst := (BoxRows.Hst lp bm bc oc0 SafeB pool la0 bco bcc k0 m0 st0 rs0 B).

Lemma xk_tr : forall g1 g2, Pobjc g1 -> Pobjc g2 -> (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g2 pool la = OW.rings g1 pool la) ->
  (forall j, OW.ld32 g2 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD)) -> OW.tsa G g2 = OW.tsa G g1 -> StepFree.sfr G g1 g2 -> XK g1 -> XK g2.
Proof using Hp.
  intros g1 g2 P1 P2 R C T F ((X1 & X2) & X3). split; [ split | ].
  - exact (ObjStep.xr_tr lp bm bc oc0 SafeB ObjLoop.ter_ls (ObjLoop.head_v la0 9) pool k0 g1 g2 X1 P2 R Hp).
  - apply (ObjStep.ter_abd_tr G m0 g1 g2 X2); [ | intros pool2 la2 Sp2 Sl2; exact (ObjStep.rings_some lp bm bc oc0 SafeB g1 pool2 la2 P1 Sp2 Sl2) ].
    apply ObjStep.ter_abd_same; [ exact T | | ].
    + intros pool2 la2 Sp2 Sl2. rewrite Hp in Sp2. injection Sp2 as <-. exact (R la2 Sl2).
    + intros pool2 j Sp2. rewrite Hp in Sp2. injection Sp2 as <-. unfold OW.sdyn, OW.runs. rewrite C. reflexivity.
  - exact (ObjStep.nxq_tr lp bm bc oc0 SafeB g1 g2 P2 F (ObjStep.r9_same lp pool g1 g2 Hp R) X3).
Qed.
Lemma xk_ring : forall g la rs, XK g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k0 (concat rs).
Proof using Hp Hl0 B. intros g la rs X S R. exact (LidLoop.x_ring lp bm pool la0 Hp Hl0 k0 m0 Hk0 g la rs X S R). Qed.
Lemma n12 : ~ In (v_s st0) ObjCensus.live12.
Proof using B. rewrite E0. apply nmemb. vm_compute. reflexivity. Qed.

Theorem box_spawn : forall m c mdl bsc t ms vr, J_ m -> NS.kidc c = true -> Genv.find_symbol G c = Some bsc ->
  eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
  J_ ms /\ Kb m ms /\ exists k, vr = OW.slot_v pool k /\ CH k ms.
Proof using All.
  intros m c mdl bsc t ms vr (J & st & I & V) Kc Sb Ev. pose proof J as (L & C & g & HG & U & N).
  assert (J1 : NS.JS lp bm bc oc0 SafeB bco pool bcc k0 st0 (Mem.nextblock g) XK st m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ exact V | exists g; exact (conj HG (conj (Ple_refl _) (conj U N))) ] ] ]. }
  assert (Gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b)
    by (intros x b Hx Hs; exact (gsvS x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs)).
  destruct (NS.spawn_step lp H12 bm Hbm bc oc0 SafeB Hbc scrS Gs bco pool bcc k0 Hco Hp Hcc Hk0 st0 (Mem.nextblock g) XK st (ex_intro _ st (conj eq_refl I))
    (ObjStep.xn_spawn lp bm bc oc0 SafeB _ (ObjStep.xt_spawn lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool (ObjLoop.head_v la0 9) k0 Hp Hk0)
    xk_ring (fun g1 g2 Ug Vg => PostKeep.vo_un lp pool oo g1 g2 st0 Hst Ug Vg) n12 (fun g1 Xg => proj1 (proj2 Xg))
    m k0 mdl c bsc t ms vr J1 Hk0 Sb Kc Ev) as ((_ & C' & V' & g' & HG' & _ & U' & N') & k & Ek & Ck & _).
  destruct (NS.kidc_kidf c Kc) as (Kf & _). destruct (NS.kidf_ok c Kf) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
  destruct (SR.child_okf_cls _ _ Hch) as (_ & _ & (s & Is & Es & _) & _).
  assert (Tc : In c (map v_s vm_tab)) by (rewrite <- Es; exact (in_map v_s _ _ Is)).
  destruct (so_cells bco bcc k0 Hcc Hk0 st0 (Mem.nextblock g) XK st xk_ring n12 c w bsc Tc Sb Hw (conj W13 (conj W4 (conj W5 W10))) m mdl t ms vr J1 Ev) as (Le & Ow).
  split; [ split | split; [ split | exists k; exact (conj Ek Ck) ] ].
  - split; [ exact (Ple_trans _ _ _ L Le) | split; [ exact C' | exists g'; exact (conj HG' (conj U' N')) ] ].
  - exists st. exact (conj I V').
  - intros _. exact C'.
  - intros ch d v0 Hd Lv. rewrite Ow by (unfold OW.OSZ; lia). exact Lv.
Qed.

(* one store: into a child, or into the seed or sMistParticles *)
Definition wh (m : mem) (ch : memory_chunk) (b : block) (z : Z) (v : val) : Prop :=
  (b = pool /\ exists j d, CH j m /\ z = j * OW.OSZ + d /\ NR.okd d (size_chunk ch) = true /\ NativeBulk.nptr ch v)
  \/ (exists id, In id [NR.SEED; NR.MIST] /\ Genv.find_symbol G id = Some b /\ (forall bp op, v <> Vptr bp op)).
Theorem box_put : forall m ch b z v m1, J_ m -> wh m ch b z v -> Mem.store ch m b z v = Some m1 -> J_ m1 /\ Kb m m1 /\ forall j, CH j m -> CH j m1.
Proof using All.
  intros m ch b z v m1 (J & st & I0 & HV) HW S. pose proof J as (Hn & Hcu & g & (HP & HVg & HX) & Ug & NV).
  pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & _ & _ & _ & _ & _ & C)).
  rewrite Hp in S1. injection S1 as <-.
  assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
    by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id x HP Hs)).
  assert (Rm : forall la' , Genv.find_symbol G OLP._gObjectListArray = Some la' -> OW.rings m pool la' = OW.rings g pool la')
    by (intros la' Sl; exact (SR.t_rings lp pool bcc la' k0 Hp Hcc Sl g m Ug VS)).
  assert (Npb : pool <> bcc) by exact (VE _ _ _ _ Hp Hcc eq_refl).
  assert (Npg : bco <> pool) by exact (VE _ _ _ _ Hco Hp eq_refl).
  assert (Hv : Mem.valid_block g b) by (destruct HW as [(-> & _) | (id & _ & Hs & _)]; [ exact (VS _ _ Hp) | exact (VS _ _ Hs) ]).
  destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 Ug NV Hv S) as (g1 & Sg & U1 & NV1).
  assert (Nbo : bco <> b /\ bcc <> b).
  { destruct HW as [(-> & _) | (id & HM & Hs & _)]; [ exact (conj Npg (not_eq_sym Npb)) | ].
    split; [ exact (VE _ _ _ _ Hco Hs ltac:(gi)) | exact (VE _ _ _ _ Hcc Hs ltac:(gi)) ]. }
  assert (KK : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1).
  { destruct HW as [(-> & j & d & (Hj & Nj & (c & bs & Kid & Hbs & L1 & L2) & Rj) & -> & Hd & Nv) | (id & HM & Hs & Nv)]; [ | exact (glob_pc id g ch b z v g1 HM HP Hs Nv Sg) ].
    destruct (NS.kidf_ok c Kid) as (w & _ & _ & _ & _ & _ & Hch & Hs1 & Hs2).
    destruct (SR.child_okf_cls _ _ Hch) as (Hlive & _ & (s & Is & Es & Ei & Ek) & Npin & _). rewrite <- Es in Hs1, Hs2.
    refine (child_pc bco g j s ch d v g1 Hco HP (proj2 (proj2 HX) eq_refl) Hj _ _ Hs1 Hs2 _ Hd Nv Sg).
    - assert (Lg : forall d, d = OW.O_CMD \/ d = OW.O_SIDX -> Mem.load Mint32 g pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
      { intros d' Hd'. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug (VS _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
        split; [ exact Npb | ]. intros (_ & Hz). unfold OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.OSZ in *. lia. }
      split; [ exists bs | split ].
      + rewrite Es, Ei. split; [ exact Hbs | ]. rewrite Lg by (left; reflexivity). exact L1.
      + rewrite Ek, Lg by (right; reflexivity). exact L2.
      + rewrite Ek. intros n f Hf. destruct n; discriminate Hf.
    - rewrite Es. exact (ObjFamily.Qfam_start c s Es Hlive (fun H => Npin (SpawnOw.sink_pinned c H))).
    - intros la' rs' Sl R. apply (Rj la' rs' Sl). rewrite (Rm la' Sl). exact R. }
  destruct KK as (HP1 & Rng & Cmd & Tsa & Sfr).
  assert (Off : b = pool -> exists j d, j <> k0 /\ 0 <= j < OW.NSLOT /\ z = j * OW.OSZ + d /\ 0 <= d /\ d + size_chunk ch <= 608 /\ (d + size_chunk ch <= 460 \/ 504 <= d)).
  { intros E. destruct HW as [(_ & j & d & (Hj & Nj & _) & -> & Hd & _) | (id & HM & Hs & _)].
    - destruct (NR.okd_ok _ _ Hd) as (D1 & D2 & _ & D4). exists j, d. exact (conj Nj (conj Hj (conj eq_refl (conj D1 (conj D2 D4))))).
    - exfalso. rewrite E in Hs. exact (VE _ _ _ _ Hp Hs ltac:(gi) eq_refl). }
  assert (LP : forall j' d', 0 <= j' < OW.NSLOT -> 460 <= d' -> d' + 4 <= 504 -> Mem.load Mint32 m1 pool (j' * OW.OSZ + d') = Mem.load Mint32 m pool (j' * OW.OSZ + d')).
  { intros j' d' Hj' D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ S). destruct (eq_block pool b) as [E | E]; [ right | left; exact E ].
    destruct (Off (eq_sym E)) as (j & d & _ & Hj & -> & E1 & E2 & E4). cbn [size_chunk]. unfold OW.OSZ in *. lia. }
  assert (LK : forall ch' d', 0 <= d' -> d' + size_chunk ch' <= 608 -> Mem.load ch' m1 pool (oo + d') = Mem.load ch' m pool (oo + d')).
  { intros ch' d' D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ S). destruct (eq_block pool b) as [E | E]; [ right | left; exact E ].
    destruct (Off (eq_sym E)) as (j & d & Nj & Hj & -> & E1 & E2 & _). pose proof Hk0. unfold OW.OSZ in *. lia. }
  assert (Cu1 : BhvStep.cur bco pool oo m1) by (unfold BhvStep.cur in *; rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hcu | left; exact (proj1 Nbo) ]).
  split; [ split | split; [ split | ] ].
  - split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ exact Cu1 | exists g1; split; [ split; [ exact HP1 | split ] | exact (conj U1 NV1) ] ] ].
    + apply (PostKeep.vo_un lp pool oo g g1 st0 Hst); [ | exact HVg ]. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H).
      destruct (Off E) as (j & d & Nj & Hj & -> & E1 & E2 & E4). unfold OW.O_CMD, OW.OSZ in *. lia.
    + exact (xk_tr g g1 HP HP1 Rng Cmd Tsa Sfr HX).
  - exists st. split; [ exact I0 | ]. destruct HV as ((bb & Hbb & L) & L2 & K). split; [ | split ].
    + exists bb. split; [ exact Hbb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; exact (proj2 Nbo) ].
    + rewrite LP; [ exact L2 | exact Hk0 | unfold OW.O_SIDX; lia .. ].
    + intros n f Hf. pose proof (PK.vm_depth st I0) as D.
      pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
      rewrite <- !Z.add_assoc. rewrite LP; [ | exact Hk0 | unfold OW.O_STK; lia .. ]. rewrite !Z.add_assoc. exact (K n f Hf).
  - intros _. exact Cu1.
  - intros ch' d' v0 Hd' L. rewrite LK by lia. exact L.
  - intros i (Hi & Ni & (c & bs & Kid & Hbs & L1 & L2) & Ri). split; [ exact Hi | split; [ exact Ni | split ] ].
    + exists c, bs. split; [ exact Kid | split; [ exact Hbs | ] ]. rewrite !LP by first [ exact Hi | unfold OW.O_CMD, OW.O_SIDX; lia ]. exact (conj L1 L2).
    + intros la' rs' Sl R. apply (Ri la' rs' Sl). rewrite (Rm la' Sl), <- (Rng la' Sl). rewrite <- R. symmetry.
      refine (SR.t_rings lp pool bcc la' k0 Hp Hcc Sl g1 m1 U1 _). intros id x Hs. exact (ObjInv.sym_valid lp bm bc oc0 SafeB g1 id x HP1 Hs).
Qed.
End D.
End S.
