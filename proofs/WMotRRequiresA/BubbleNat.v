(* ======================================================================= *)
(* BubbleNat.v -- bhvObjectBubble's loop (GOAL 2 objects), in NativeOwn2.v's *)
(* form.  It spawns by spawn_object_at_origin, behind its own test of the    *)
(* free list, so it may run in ring 12.                                      *)
(*   orig_step  NativeSpawn.spawn_step_f for spawn_object_at_origin          *)
(*   bub_keep   native_res_on at bhvObjectBubble@13                          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision spawn_object area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjMake ObjCreate ObjGeo ObjCopy ObjOrigin ObjChild ObjDroplet FullPool PollKeep ClearKeep
  BhvStep ObjFamily ObjSelf NvTab ObjInv ObjCensus SpawnNv SpawnPc SpawnOw SpawnRow UnloadRows UnloadObj LsContract FfWorld AudioInv StepFree
  PostKeep NativeSweep NativeSpawn NativeBulk NativeRun NativeOwn NativeOwn2 TurnTab.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Import NativeSpawn NativeRun NativeOwn.

(* SpawnRow's later_y, create_y, alloc_y, sc_cells without the last copy *)
Lemma later_o : forall c dd v F0, SR.kp3 c dd = true -> In (c, dd, v) F0 ->
  In (c, dd, v) (ObjGeo.geo_facts (ObjCreate.kill ObjOrigin.D_AAI 1 (ObjCreate.kill ObjOrigin.D_AI 1 F0))).
Proof.
  intros c dd v F0 K H. unfold SR.kp3 in K.
  apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
  apply andb_prop in K3 as [K3 _]. apply andb_prop in K3 as [K3 _]. apply andb_prop in K3 as [K3 K6].
  apply andb_prop in K3 as [K3 K5]. apply andb_prop in K3 as [K3 K4].
  unfold ObjGeo.geo_facts. refine (SR.fx_y ObjGeo.CEG _ c dd v _ _ _ K6 (ObjGeo.ffx_ok _) _).
  apply SR.kill_y; [ exact K5 | ]. apply SR.kill_y; [ exact K4 | ]. apply SR.kill_y; [ exact K3 | ].
  apply SR.kill_y; [ exact K2 | ]. apply SR.kill_y; [ exact K1 | ]. exact H.
Qed.
Lemma create_o : forall c dd v l bv pv, SR.kp4 c dd = true -> In (c, dd, v) (ObjMake.cf0 bv) ->
  In (c, dd, v) (ObjOrigin.origin_facts l bv pv).
Proof.
  intros c dd v l bv pv K H. unfold SR.kp4 in K. apply andb_prop in K as [K K2]. apply andb_prop in K as [K K1].
  unfold ObjOrigin.origin_facts. apply later_o; [ exact K | ]. right. apply SR.kill_y; [ exact K1 | ].
  unfold ObjMake.create_facts. destruct (Z.eqb l 12); [ right; apply SR.kill_y; [ exact K2 | exact H ] | exact H ].
Qed.
Lemma alloc_o : forall c dd v l bv pv,
  SR.kp4 c dd && SR.kp c dd OW.O_CMD 4 && SR.kp c dd OW.O_BHV 4
    && existsb (ObjCreate.fact_eqb (c, dd, v)) ObjCreate.alloc_facts = true ->
  In (c, dd, v) (ObjOrigin.origin_facts l bv pv).
Proof.
  intros c dd v l bv pv K. apply andb_prop in K as [K A]. apply andb_prop in K as [K K2]. apply andb_prop in K as [K K1].
  apply create_o; [ exact K | ]. exact (ObjMake.cf_gen bv _ _ (ObjMake.inb_ok _ _ A) K1 K2).
Qed.
Lemma orig_cells : forall l bv pv, SR.fcells (ObjOrigin.origin_facts l bv pv) bv pv.
Proof.
  intros l bv pv. unfold SR.fcells.
  repeat match goal with |- _ /\ _ => refine (conj _ _) end;
    lazymatch goal with
    | |- In (_, OW.O_CMD, _) _ =>
        apply create_o; [ vm_compute; reflexivity | right; apply SR.kill_y; [ vm_compute; reflexivity | left; reflexivity ] ]
    | |- In (_, OW.O_BHV, _) _ => apply create_o; [ vm_compute; reflexivity | left; reflexivity ]
    | |- In (_, OW.O_PARENT, _) _ => apply later_o; [ vm_compute; reflexivity | left; reflexivity ]
    | |- _ => apply alloc_o; vm_compute; reflexivity
    end.
Qed.

Section OSTEP.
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
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation CH := (NS.CH lp pool kc).
  Notation noev := (NS.noev lp pool st0).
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
  Theorem orig_step : forall m kp ua mdl c bsc t m' vr, noev m -> JS m -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> kidc c = true ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_at_origin)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint ua; Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    JS m' /\ exists k, vr = OW.slot_v pool k /\ CH k m' /\ forall j, CH j m -> CH j m'.
  Proof.
    intros m kp ua mdl c bsc t m' vr Hne HJ Hkp Hbsc Kid Hev.
    destruct (kidc_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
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
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (NE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (NE _ _ _ _ Hs Hp E2 E) ]. }
    (* the lists, at m *)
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
    (* the child script's first word *)
    assert (Hcv : In c (map BhvVM.v_s vm_tab)).
    { destruct Hcls as (_ & _ & (s & Is & Es & _) & _). rewrite <- Es. exact (in_map _ _ _ Is). }
    assert (Hcb : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false).
    { assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) T c Hcv) as E. apply andb_prop in E as [E1 E2].
      apply negb_true_iff in E1, E2. exact (conj E1 E2). }
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Hcv Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G m).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ (Vint ua) (Vint mdl) bsc Ptrofs.zero w t m' vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
    (* the running slot is listed, and not in ring 12 *)
    assert (Hin : In kc (concat rs)) by exact (HXr g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (R12 : ~ In (v_s st0) ObjCensus.live12 -> ~ In kc (nth 12%nat rs [])).
    { intros N12 H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12. exact (N12 Hid). }
    assert (Nk : k <> kc).
    { intros ->. destruct Tk as [(E & _) | (Ef & _ & (l & t0 & r0 & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 kc Nd kc Hin eq_refl).
      - destruct Hne as [N12 | Hne]; [ | subst fs; exact (Hne fl Hf Fm) ].
        apply (R12 N12). rewrite E. left. reflexivity. }
    destruct (SR.cells_spawned m' pool k kp bsc _ Hkp (orig_cells _ _ _) HF) as (Hsp & Hav).
    assert (Hws2 : SR.ws_ok2 SR.ws2 = true) by (vm_compute; reflexivity).
    assert (U' : Mem.unchanged_on (SR.KW lp pool la fl bpg SR.ws2 k) m1 m').
    { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (A1 & A2 & _) _. exact (conj A1 A2). }
    assert (Hsc : exists b o, BhvStep.scr_b lp b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)).
    { destruct HV as ((bs & Hbs & Lcur) & _). exists bs, (Ptrofs.repr (4 * Z.of_nat (v_i st))).
      split; [ exact (BhvStep.scr_b_st lp st bs Hst Hbs) | exact Lcur ]. }
    assert (HN : forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S m -> SpawnNv.NI S m m').
    { intros S HS HSs HRC.
      destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as (bf & Sf & Ff).
      refine (proj1 (SpawnNv.s2_soao lp H12 S HS bf _ Sf Ff m m _ t m' vr Hev _ HRC (SpawnNv.NI_refl S m))).
      constructor; [ | constructor; [ | constructor; [ | constructor; [ | constructor ] ] ] ]; intros b o E; try discriminate E; injection E as <- _.
      - apply (proj2 (proj1 HRC) go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
        exact (HS BS._gCurrentObject go ltac:(vm_compute; reflexivity) Hgo).
      - apply HSs. exists c. exact (conj Hcv Hbsc). }
    destruct (SR.took_ghost lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs pool bcc la fl bpg kc
                Hp Hbcc Hl Hf Hb Hkc SR.ws2 SpawnPc.ws2_ok Hws2 (or_introl eq_refl) ltac:(vm_compute; reflexivity)
                g m m1 m' HP (Ple_trans _ _ _ Hgn Hn) Ug NV Hsc HN
                rs fs rs1 k fs1 (Z.to_nat (ObjMake.bhv_list w)) c bsc Tk U' Rm Fm Nk Hk ltac:(change OW.NLIST with 13%nat; lia) Hcls Hbsc
                (fun E => Fr m la fl rs k fs1 HJ Hl Hf Rm (eq_trans Fm (f_equal Some E))) R1 F1 G1 Hsp Hav)
      as (g1 & HP1 & En & U1 & NV1 & Uw & KX).
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m').
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 A2) ]. }
    (* cells of another slot *)
    assert (LE : forall ch j d, 0 <= j < OW.NSLOT -> j <> k -> 460 <= d -> d + size_chunk ch <= 524 ->
              Mem.load ch m' pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d)).
    { intros ch j d Hj Njk D1 D2.
      assert (Vp : Mem.valid_block m pool) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hp) (Ple_trans _ _ _ Hgn Hn)).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc Vp). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (NE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (NE _ _ _ _ Hp Hl eq_refl K) | exact (NE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    assert (LS : forall ch j d v, 0 <= j < OW.NSLOT -> j <> k -> 460 <= d -> d + size_chunk ch <= 524 ->
              Mem.load ch m pool (j * OW.OSZ + d) = Some v -> Mem.load ch m' pool (j * OW.OSZ + d) = Some v)
      by (intros ch j d v Hj Njk D1 D2 L; rewrite (LE ch j d Hj Njk D1 D2); exact L).
    assert (LG : forall id x ch z v, Genv.find_symbol G id = Some x -> x <> pool -> x <> la -> x <> fl -> x <> bpg ->
              ~ LsContract.gblk G UnloadObj.ws_u x -> Mem.load ch m x z = Some v -> Mem.load ch m' x z = Some v).
    { intros id x ch z v Hs N1 N2 N3 N4 N5 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Uc); [ | exact L ]. intros i _.
      split; [ split | split; [ left; exact N1 | exact N5 ] ].
      - intros [(K & _) | (K & _)]; [ exact (N1 K) | exact (N4 K) ].
      - intros [(K & _) | [K | K]]; [ exact (N1 K) | exact (N2 K) | exact (N3 K) ]. }
    assert (Len : (Z.to_nat (ObjMake.bhv_list w) < List.length rs1)%nat).
    { pose proof (proj1 (proj1 (ObjRing.rings_iff pool m la rs (NE _ _ _ _ Hp Hl eq_refl)) Rm)) as E.
      assert (E1 : List.length rs1 = OW.NLIST).
      { destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & _ & -> & _))]; [ exact E | rewrite ObjRing.upd_length; exact E ]. }
      rewrite E1. change OW.NLIST with 13%nat. lia. }
    split.
    - split; [ exact (Ple_trans _ _ _ Hn (Mem.unchanged_on_nextblock _ _ _ Uc)) | split; [ | split ] ].
      + unfold BhvStep.cur in *.
        apply (LG _ go _ _ _ Hgo (NE _ _ _ _ Hgo Hp eq_refl) (NE _ _ _ _ Hgo Hl eq_refl) (NE _ _ _ _ Hgo Hf eq_refl) (NE _ _ _ _ Hgo Hb eq_refl)
                 (UnloadObj.gblk_not G UnloadObj.ws_u _ go Hgo ltac:(vm_compute; reflexivity)) Hcu).
      + destruct HV as ((b & Hbb & L) & L2 & K). split; [ | split ].
        * exists b. split; [ exact Hbb | ].
          apply (LG _ bcc _ _ _ Hbcc (NE _ _ _ _ Hbcc Hp eq_refl) (NE _ _ _ _ Hbcc Hl eq_refl) (NE _ _ _ _ Hbcc Hf eq_refl)
                   (NE _ _ _ _ Hbcc Hb eq_refl) (UnloadObj.gblk_not G UnloadObj.ws_u _ bcc Hbcc ltac:(vm_compute; reflexivity)) L).
        * apply (LS Mint32 kc OW.O_SIDX _ Hkc (fun E => Nk (eq_sym E))); [ .. | exact L2 ]; unfold OW.O_SIDX; cbn [size_chunk]; lia.
        * intros n f Hfn. specialize (K n f Hfn).
          pose proof (PollKeep.vm_depth st Hst) as D. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hfn; discriminate)) as D1.
          assert (Ez : Mem.load Mint32 m' pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))
                       = Mem.load Mint32 m pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))).
          { rewrite <- !Z.add_assoc. apply (LE Mint32 kc _ Hkc (fun E => Nk (eq_sym E))); unfold OW.O_STK; cbn [size_chunk]; lia. }
          rewrite Ez. exact K.
      + exists g1. split; [ | split; [ rewrite En; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split; [ | exact (KX X HXs HX) ] ].
        apply (HVo g g1); [ | exact HVg ].
        apply (Mem.unchanged_on_implies _ _ _ _ Uw). intros b o (E & R) _. split; [ exact E | ]. unfold OW.O_CMD in R. lia.
    - exists k. split; [ exact Ev | split ].
      + split; [ exact Hk | split; [ exact Nk | split ] ].
        * exists c, bsc. destruct Hsp as (L1 & L2 & _). exact (conj Kid (conj Hbsc (conj L1 L2))).
        * intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
          apply (in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
      + intros j (Hj & Njc & (c' & b' & Lc & Sc & L1 & L2) & Rj).
        destruct (Z.eq_dec j k) as [-> | Njk].
        * split; [ exact Hk | split; [ exact Nk | split ] ].
          -- exists c, bsc. destruct Hsp as (K1 & K2 & _). exact (conj Kid (conj Hbsc (conj K1 K2))).
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             apply (in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
        * split; [ exact Hj | split; [ exact Njc | split ] ].
          -- exists c', b'. split; [ exact Lc | split; [ exact Sc | split ] ];
               (apply LS; [ exact Hj | exact Njk | .. | first [ exact L1 | exact L2 ] ]); unfold OW.O_CMD, OW.O_SIDX; cbn [size_chunk]; lia.
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             pose proof (Rj la rs Hl Rm) as I.
             apply in_upd; [ | intros I'; apply in_or_app; left; exact I' ].
             destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & E12 & -> & _))]; [ exact I | ].
             apply in_upd; [ exact I | ]. intros I'. rewrite E12 in I'. destruct I' as [E | I']; [ exfalso; exact (Njk (eq_sym E)) | exact I' ].
  Qed.
End OSTEP.

Definition SOOe : ident * (list kd * kd) := (OH._spawn_object_at_origin, ([KO; KM; KM; KS], KO)).
Definition bub_s := Eval vm_compute in srt (SOOe :: NativeOwn2.TE3) OB.f_bhv_object_bubble_loop [].
Definition BUB : ident := OB._bhv_object_bubble_loop.
Definition bub_sites : list NativeSweep.site := [(behavior_data._bhvObjectBubble, 13%nat, BUB)].
Lemma bub_open : forallb (fun x => existsb (NativeSweep.site_eqb x) TurnTab.row_sites) bub_sites = true.
Proof. vm_compute. reflexivity. Qed.

Section BKEEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hce : forall id co, CE ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_beh lp H12).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.

  Section ST.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis F1 : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Hypothesis Hnb : Ple (Genv.genv_next G) nb0.
  Definition J : mem -> Prop := NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st.
  Notation mono := (mono lp pool k).
  Notation Good := (Good lp pool k J).
  Notation TG := (TG lp pool k J).

  Lemma Hst0_in : In st0 vm_tab.
  Proof. clear - Hst0. destruct Hst0 as (s & <- & H). exact H. Qed.
  Lemma opsb : (forall m, J m -> BhvStep.cur go pool (k * OW.OSZ) m)
    /\ (forall m ch b z v m1, J m -> where_ok lp pool k m ch b z v -> NativeBulk.nptr ch v -> Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1)
    /\ (forall m j v, J m -> 0 <= j < OW.NSLOT -> Mem.load Mint32 m pool (j * OW.OSZ + 104) = Some v -> SLV pool v)
    /\ (forall m gm v, J m -> Genv.find_symbol G OLP._gMarioObject = Some gm -> Mem.load Mint32 m gm 0 = Some v -> SLV pool v)
    /\ (forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ mono m m1 /\ Ple nb0 b)
    /\ (forall m b lo hi m1, J m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> J m1 /\ mono m m1).
  Proof. eapply NativeOwn.ops; eassumption. Qed.
  Lemma chkb : forall so si ss sp rk T s, TG T -> chk CE T so si ss sp rk s = true -> SOK lp pool k J nb0 so si ss sp rk s.
  Proof. eapply NativeOwn.chk_s; eassumption. Qed.
  Lemma te3b : TG NativeOwn2.TE3.
  Proof. eapply NativeOwn2.te3x; eassumption. Qed.
  Lemma org_run : forall m args t m' vr, (exists b o l, args = Vptr b o :: l) -> NS.noev lp pool st0 m -> J m -> Forall2 (fun k0 v => kval lp pool k k0 m v) [KO; KM; KM; KS] args ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_at_origin) args t m' vr -> J m' /\ mono m m' /\ kval lp pool k KO m' vr.
  Proof.
    clear Hoc0. intros m args t m' vr Hvp Ne HJ Fa E0.
    inversion Fa as [ | k1 vp ks1 r1 K1 R1 ]; subst. inversion R1 as [ | k2 vm ks2 r2 K2 R2 ]; subst.
    inversion R2 as [ | k3 vs ks3 r3 K3 R3 ]; subst. inversion R3 as [ | k4 vz ks4 r4 K4 R4 ]; subst. inversion R4; subst. clear Fa R1 R2 R3 R4.
    destruct K2 as (ua & ->). destruct K3 as (mdl & ->). destruct K4 as (c & bs & Kid & Hbs & ->).
    destruct Hvp as (bp & op & lv & Ea). injection Ea as -> _.
    destruct (K1 bp op eq_refl) as (-> & (j & Hj & ->)).
    destruct (orig_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs
                (fun g0 la rs Hx Sl R => proj1 (HXr g0 la rs Hx Sl R))
                (fun g0 g1 Ux V0 => PostKeep.vo_un lp pool (k * OW.OSZ) g0 g1 st0 (PollKeep.vm_depth st0 Hst0_in) Ux V0) HXn
                m j ua mdl c bs t m' vr Ne HJ (obj_rng lp pool k Hk m j Hj) Hbs Kid E0) as (J2 & (kn & Ev & Ck' & Mo)).
    split; [ exact J2 | split; [ exact Mo | ] ]. subst vr. intros b0 o0 E1. unfold OW.slot_v in E1. injection E1 as <- <-.
    split; [ reflexivity | exists kn; split; [ right; exact Ck' | reflexivity ] ].
  Qed.

  Section TT.
  Variables (so si ss sp : list ident) (rk : kd).
  Notation TI := (TI lp pool k so si ss sp).
  Notation EE := (EE nb0).
  Notation xs := (exec_stmt function_entry2 G).
  Lemma org_call : forall e le m t le' m' out id tys r cc al, NS.noev lp pool st0 m ->
    (forall va, eval_exprlist G e le m al tys va -> exists b o l, va = Vptr b o :: l) ->
    xs e le m (Scall (Some id) (Evar OH._spawn_object_at_origin (Tfunction tys r cc)) al) t le' m' out -> EE e -> J m -> TI m le ->
    argsk so si ss [KO; KM; KM; KS] tys al = true -> setk so si ss sp id true false false = true ->
    J m' /\ mono m m' /\ TI m' le' /\ out = Out_normal.
  Proof.
    destruct opsb as (O1 & _). clear Hoc0. intros e le m t le' m' out id tys r cc al Ne Hv Ex Ee HJ HTI Ca Cs. inv Ex.
    match goal with H : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in H; injection H as <- <- <- end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
    { match goal with K : e ! _ = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K ltac:(vm_compute; reflexivity)) end. }
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => try discriminate A | _ => idtac end.
    match goal with A : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      pose proof (argsk_ok lp go pool k Hgo Hk J O1 nb0 so si ss sp _ Ee _ _ HJ HTI _ _ _ _ Ca A) as Fa end.
    match goal with A : eval_exprlist _ _ _ _ _ _ _, Sb : Genv.find_symbol _ _ = Some ?b0, Ff : Genv.find_funct _ _ = Some ?fd0, E0 : eval_funcall _ _ _ ?fd0 _ _ _ _ |- _ =>
      rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo b0 fd0 Sb Ff) in E0;
      destruct (org_run _ _ _ _ _ (Hv _ A) Ne HJ Fa E0) as (J1 & M1 & Kr) end.
    split; [ exact J1 | split; [ exact M1 | split; [ | reflexivity ] ] ]. cbn [set_opttemp].
    refine (ti_set lp pool k so si ss sp _ _ _ _ _ _ _ (ti_mono lp pool k so si ss sp _ _ _ M1 HTI) Cs (fun _ => Kr) _ _);
      intros E; discriminate E.
  Qed.
  End TT.

  Definition seq1 (s : statement) : statement := match s with Ssequence a _ => a | _ => Sskip end.
  Definition seq2 (s : statement) : statement := match s with Ssequence _ b => b | _ => Sskip end.
  Definition thn (s : statement) : statement := match s with Sifthenelse _ a _ => a | _ => Sskip end.
  (* `if (gFreeObjectList.next != NULL) { spawn; three stores }` *)
  Definition TST : statement := seq1 (thn (seq2 (seq2 (fn_body OB.f_bhv_object_bubble_loop)))).
  Notation SB := (SOK lp pool k J nb0 (fst (fst bub_s)) (snd (fst bub_s)) (snd bub_s)).

  Ltac cks HT Ee HJ HI Y N := lazymatch type of HI with NativeRun.TI _ _ _ ?so ?si ?ss ?sp _ _ =>
    lazymatch type of Y with exec_stmt _ _ _ _ _ ?s _ _ _ _ => let C := fresh "C" in
      assert (C : chk CE NativeOwn2.TE3 so si ss sp KA s = true) by (vm_compute; reflexivity);
      pose proof (chkb so si ss sp KA NativeOwn2.TE3 s HT C _ _ _ _ _ _ _ Y Ee HJ HI) as N; clear C end end.
  Lemma go_val : forall e le m v, NativeRun.EE nb0 e -> J m -> eval_expr G e le m (Evar OH._gCurrentObject (tptr TO)) v ->
    v = Vptr pool (Ptrofs.repr (k * OW.OSZ)).
  Proof.
    intros e le m v Ee HJ E. inv E. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
    { match goal with K : e ! _ = Some _ |- _ => destruct (ee_no _ _ _ _ _ Ee K ltac:(vm_compute; reflexivity)) end. }
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
      match goal with A : access_mode _ = _ |- _ => try discriminate A; injection A as <- | _ => idtac end.
    match goal with S : Genv.find_symbol _ OH._gCurrentObject = Some ?x |- _ =>
      change (Genv.find_symbol G BS._gCurrentObject = Some x) in S; rewrite Hgo in S; injection S as <- end.
    pose proof (proj1 opsb m HJ) as C. unfold BhvStep.cur in C.
    match goal with L : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in L;
      change (Ptrofs.unsigned Ptrofs.zero) with 0 in L; change Mptr with Mint32 in L; rewrite C in L; injection L as <- end.
    reflexivity.
  Qed.
  Lemma hd_ptr : forall e le m x b o al a r tys, a = Etempvar x (tptr TO) ->
    forall va, eval_exprlist G e (PTree.set x (Vptr b o) le) m (a :: al) (tptr r :: tys) va -> exists b0 o0 l, va = Vptr b0 o0 :: l.
  Proof.
    intros e le m x b o al a r tys -> va H. inv H.
    match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
      try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
    match goal with K : _ ! _ = Some _ |- _ => rewrite PTree.gss in K; injection K as <- end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => cbn in C; injection C as <- end. eauto.
  Qed.
  Lemma tst_ok : SOK lp pool k J nb0 (fst (fst bub_s)) (snd (fst bub_s)) [] (snd bub_s) KA TST.
  Proof.
    pose proof te3b as HT. intros e le m t le' m' out Ex Ee HJ HTI. unfold TST in Ex. cbn [seq1 seq2 thn fn_body OB.f_bhv_object_bubble_loop] in Ex.
    inv Ex; [ | match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => cks HT Ee HJ HTI Y N1; destruct N1 as (_ & _ & T1 & _); inv Y end.
    match goal with Y : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Y end.
    match goal with Y : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b eqn:Eb end.
    2: { match goal with Y : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => cks HT Ee HJ T1 Y N1; exact N1 end. }
    match goal with E : eval_expr _ _ _ ?mm (Efield _ _ _) _, C : eval_expr _ _ (PTree.set _ _ _) _ _ ?w, B : bool_val ?w _ _ = _ |- _ =>
      assert (Ne : NS.noev lp pool st0 mm)
        by (eapply NativeOwn.free_test; [ eassumption .. | exact Ee | reflexivity | exact E | reflexivity | reflexivity | reflexivity | exact (ex_intro _ w (conj C B)) ]);
      clear E C B end.
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Y into Ex end.
    match type of Ex with exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ => set (REST := s2) in Ex; inv Ex end.
    2: { exfalso. repeat match goal with
         | Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Y
         | Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y
         | Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence. }
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => inv Y end.
    2: { exfalso. repeat match goal with
         | Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Y
         | Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y
         | Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence. }
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ => inv Y end;
      [ | match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence ].
    match goal with Z : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _, Y : exec_stmt _ _ _ _ _ (Sset _ (Evar _ _)) _ _ _ _ |- _ =>
      cks HT Ee HJ T1 Y N1; destruct N1 as (_ & _ & T2 & _); inv Y; rename Z into Yc end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => pose proof (go_val _ _ _ _ Ee HJ E) as Ev end.
    lazymatch type of T2 with NativeRun.TI _ _ _ ?so ?si ?ss ?sp _ _ =>
      lazymatch type of Yc with exec_stmt _ _ _ ?lz ?mz (Scall (Some ?id) (Evar _ (Tfunction ?tys _ _)) ?al) _ _ _ _ =>
        assert (Hv : forall va, eval_exprlist G e lz mz al tys va -> exists b0 o0 l0, va = Vptr b0 o0 :: l0) by (rewrite Ev; eapply hd_ptr; reflexivity);
        assert (C : argsk so si ss [KO; KM; KM; KS] tys al = true) by (vm_compute; reflexivity);
        assert (D : setk so si ss sp id true false false = true) by (vm_compute; reflexivity);
        destruct (org_call so si ss sp _ _ _ _ _ _ _ _ _ _ _ _ Ne Hv Yc Ee HJ T2 C D) as (J2 & M2 & T3 & _); clear C D end end.
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ (Etempvar _ _)) _ _ _ _ |- _ =>
      cks HT Ee J2 T3 Y N1; destruct N1 as (J3 & M3 & T4 & _) end.
    match goal with Y : exec_stmt _ _ _ _ _ REST _ _ _ _ |- _ =>
      cks HT Ee J3 T4 Y N1; destruct N1 as (J4 & M4 & T5 & O) end.
    exact (conj J4 (conj (mono_tr _ _ _ _ _ _ (mono_tr _ _ _ _ _ _ M2 M3) M4) (conj T5 O))).
  Qed.

  Lemma bub_good : Good BUB [] KA.
  Proof.
    destruct opsb as (_ & _ & _ & _ & O5 & O6).
    assert (Fn : is_fn G BUB OB.f_bhv_object_bubble_loop)
      by (apply (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12)); vm_compute; reflexivity).
    refine (fun_ok_b lp pool k J nb0 O5 O6 (fst (fst bub_s)) (snd (fst bub_s)) (snd bub_s) _ _ _ _ Fn _ _); [ vm_compute; reflexivity | ].
    pose proof te3b as HT.
    pose proof tst_ok as K. unfold TST in K. cbn [seq1 seq2 thn fn_body OB.f_bhv_object_bubble_loop] in K.
    unfold OB.f_bhv_object_bubble_loop. cbn [fn_body fn_params].
    repeat first [ exact K | refine (chkb _ _ _ _ _ NativeOwn2.TE3 _ HT _); vm_compute; reflexivity | apply sok_seq | apply sok_if ].
  Qed.
  End ST.

  Theorem bub_keep : BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)) bub_sites.
  Proof.
    eapply NativeOwn.own_gen; try eassumption. intros s i f [E | []]; injection E as <- <- <-; split; [ vm_compute; reflexivity | ].
    intros st Hst Es HQ F1 Hncf Hnt Hnb. exact (bub_good st Hst HQ F1 Hncf Hnt Hnb).
  Qed.
End BKEEP.

