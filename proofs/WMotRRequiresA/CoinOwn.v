(* CoinOwn.v -- a spawn (NativeSpawn.spawn_step) leaves the running slot's words from 104 on. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree FloorList.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
From SM64.Proofs.WMotRRequiresA Require NativeSpawn UnloadPc UnloadSharp CapAudio.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.

Module NS := NativeSpawn.
Module FP := FullPool.

Lemma hs_n12 : existsb (Pos.eqb OW.HSTARS) ObjCensus.live12 = false.
Proof. vm_compute. reflexivity. Qed.
Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs).
  Hypothesis HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 ->
    Vo g st0 -> Vo g1 st0.
  (* the running script is none of the ring 12 scripts *)
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.

  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation CH := (NS.CH lp pool kc).
  (* no surface names a free slot (ObjStep.nxq, carried for every script) *)
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Lemma Fr : forall m la fl rs k fs', JS m -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    Genv.find_symbol G OLP._gFreeObjectList = Some fl -> OW.rings m pool la = Some rs ->
    OW.free_list m pool fl = Some (k :: fs') -> SpawnOw.fresh G pool m rs k.
  Proof using HXn Hp Hbcc.
    intros m la fl rs k fs' (_ & _ & _ & g & (HP & _ & HX) & _ & U & _) Sl Sf R F.
    exact (NS.fresh_of lp bm bc0 oc0 SafeB pool bcc kc Hp Hbcc g m la fl rs k fs' HP (HXn g HX) U Sl Sf R F).
  Qed.

  Lemma Hst : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Lemma NE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.


  Theorem spawn_own : forall mh kp mdl c bsc t m' vr, JS mh -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> NS.kidc c = true ->
    eval_funcall function_entry2 G mh (Internal OH.f_spawn_object)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    forall ch d, 104 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (oc + d) = Mem.load ch mh pool (oc + d).
  Proof.
    intros mh kp mdl c bsc t m' vr HJ Hkp Hbsc Kid Hev.
    destruct (NS.kidc_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof (SR.child_ok_cls c _ Hch) as Hcls.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false ->
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch mh x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (NE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (NE _ _ _ _ Hs Hp E2 E) ]. }
    (* the lists, at mh *)
    assert (Rm : OW.rings mh pool la = Some rs)
      by (rewrite (SR.t_rings lp pool bcc la kc Hp Hbcc Hl g mh Ug VS); exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : OW.free_list mh pool fl = Some fs)
      by (rewrite (SR.t_free lp pool bcc fl kc Hp Hbcc Hf g mh Ug VS); exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : OW.gfx_ok G pool mh).
    { intros x Hx. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SR.tslot lp pool bcc kc Hp Hbcc g mh Ug VS) by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SR.tsym lp pool bcc kc Hp Hbcc g mh Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 mh gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    (* the child script's first word *)
    assert (Hcv : In c (map BhvVM.v_s vm_tab)).
    { destruct Hcls as (_ & _ & (s & Is & Es & _) & _). rewrite <- Es. exact (in_map _ _ _ Is). }
    assert (Hcb : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false).
    { assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) T c Hcv) as E. apply andb_prop in E as [E1 E2].
      apply negb_true_iff in E1, E2. exact (conj E1 E2). }
    assert (Lw : Mem.load Mint32 mh bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Hcv Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G mh).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    destruct (NS.spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl mh rs fs _ _ mdl bsc Ptrofs.zero w t m' vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk0 & Hk & Ev & R1' & F1' & G1' & Ur & HF).
    destruct (NS.spawn_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc kc Hgo Hp Hbcc Hkc st0 nb0 X st
                Hst' HXs HXr HVo N12 HXn mh kp mdl c bsc t m' vr HJ Hkp Hbsc Kid Hev) as (_ & k1 & Ev1 & (Hk1 & Nk1 & _) & _).
    assert (k1 = k) as ->.
    { rewrite Ev in Ev1. pose proof (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end) Ev1) as Q. cbv beta iota delta [OW.slot_v] in Q.
      rewrite !Ptrofs.unsigned_repr in Q by (change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia). unfold OW.OSZ in Q. lia. }
    pose proof (FullPool.took_unch lp pool la fl bpg mh rs fs m1 rs1 k fs1 Tk0) as U0r.
    assert (Vph : Mem.valid_block mh pool) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hp) (Ple_trans _ _ _ Hgn Hn)).
    intros ch d D1 D2.
    assert (REG : forall i, oc + d <= i < oc + d + size_chunk ch -> ObjAlloc.AKEEP pool la fl bpg pool i /\ ObjCreate.KP pool (k * OW.OSZ) pool i /\ ~ LsContract.gblk G UnloadObj.ws_u pool).
    { intros i Hi. unfold ObjAlloc.AKEEP, ObjAlloc.Gkeep, ObjAlloc.GCELL, ObjAlloc.RCELL, ObjCreate.KP.
      split; [ split | split; [ right; clear - Hi Hkc Hk Nk1 D1 D2; unfold OW.OSZ in *; lia | exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)) ] ].
      - intros [(_ & j & Hj & K) | (K & _)]; [ clear - K Hj Hi Hkc D1 D2; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ in *; lia | exact (NE _ _ _ _ Hp Hb eq_refl K) ].
      - intros [(_ & j & Hj & K) | [K | K]]; [ clear - K Hj Hi Hkc D1 D2; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ in *; lia | exact (NE _ _ _ _ Hp Hl eq_refl K) | exact (NE _ _ _ _ Hp Hf eq_refl K) ]. }
    rewrite <- (Mem.load_unchanged_on_1 _ _ _ ch pool (oc + d) U0r Vph REG).
    apply (Mem.load_unchanged_on_1 _ _ _ ch pool (oc + d) Ur); [ exact (Plt_Ple_trans _ _ _ Vph (Mem.unchanged_on_nextblock _ _ _ U0r)) | ].
    intros i Hi. destruct (REG i Hi) as (A & B & _). exact (conj A B).
  Qed.
End STEP.
