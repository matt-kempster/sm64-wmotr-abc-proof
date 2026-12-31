(* DwSpawn.v -- spawn_object of a plain child by a slot at a script whose height obj_w pins: SinkTurn.DW is kept, and so are the caller's own cells
   and every global that neither the object lists, the graph root nor the evicted object's sounds use. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow PostKeep StepFree FloorList
  ObjStep ObjExit SurfXf SurfVerts NativeSpawn SinkSwap SinkTurn NvTab.
From SM64.Proofs Require SpawnBodies.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
#[local] Existing Instance ClearKeep.pf_off.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.
Module NS := NativeSpawn.
(* a global spawn_object leaves alone *)
Definition quiet (id : ident) : bool := negb (existsb (Pos.eqb id) [OLP._gObjectPool; OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] || existsb (Pos.eqb id) UnloadObj.ws_u).
Lemma quiet_no : forall id, quiet id = true -> Pos.eqb id OLP._gObjectPool = false /\ Pos.eqb id OLP._gObjectListArray = false /\ Pos.eqb id OLP._gFreeObjectList = false
  /\ Pos.eqb id area._gObjParentGraphNode = false /\ existsb (Pos.eqb id) UnloadObj.ws_u = false.
Proof.
  intros id H. unfold quiet in H. apply negb_true_iff in H. apply orb_false_elim in H as (H & E5). cbn [existsb] in H.
  apply orb_false_elim in H as (E1 & H). apply orb_false_elim in H as (E2 & H). apply orb_false_elim in H as (E3 & H). apply orb_false_elim in H as (E4 & _).
  exact (conj E1 (conj E2 (conj E3 (conj E4 E5)))).
Qed.
Section S.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Hypothesis Hbc0 : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Variable Sd : ident.
  Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
  Hypothesis N12 : ~ In Sd ObjCensus.live12.
  Variables (ls : list nat) (hd : val).
  Notation DW := (SinkTurn.DW lp bm bc0 oc0 SafeB go pool bcc kc Sd ls hd).
  Notation V := (BhvStep.vmc G bcc pool oc).
  Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool kc).
  Notation VE := (NS.NE lp).
  Variables (c : ident) (bsc : block).
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Kid : NS.kidf c = true.
  Hypothesis Tc : exists s, v_s s = c /\ In s vm_tab.
  Hypothesis Ncf : c <> OW.COINFS.

  Lemma tcm : In c (map v_s vm_tab).
  Proof using Tc. destruct Tc as (s & E & I). rewrite <- E. exact (in_map v_s vm_tab s I). Qed.
  Lemma c_names : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false.
  Proof using Tc.
    assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
      by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) T c tcm) as E. apply andb_prop in E as [E1 E2]. apply negb_true_iff in E1, E2. exact (conj E1 E2).
  Qed.
  Theorem so_frame : forall m mdl t ms vr, DW m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
    (forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oc + d) = Mem.load ch m pool (oc + d))
    /\ forall id x ch z, Genv.find_symbol G id = Some x -> quiet id = true -> Mem.load ch ms x z = Mem.load ch m x z.
  Proof using All.
    intros m mdl t ms vr (nb0 & Hn & Hcu & g & (HP & HVg & HX) & Hgn & Ug & NV) Hev.
    destruct (NS.kidf_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & _). clear Kid.
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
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
    pose proof c_names as Hcb.
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc tcm Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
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
    destruct (NS.spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ mdl bsc Ptrofs.zero w t ms vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
    assert (Hin : In kc (concat rs)) by exact (proj1 (SinkTurn.xs_r lp bm pool kc Hp Hkc ls hd g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C))).
    assert (R12 : ~ In kc (nth 12%nat rs [])).
    { intros H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : Sd = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12. exact (N12 Hid). }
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
    split.
    { intros ch d D1 D2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc (Vm _ _ Hp)). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (VE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (VE _ _ _ _ Hp Hl eq_refl K) | exact (VE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    intros id x ch z Hs Q. destruct (quiet_no id Q) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (VE _ _ _ _ Hs Hp Q1) as M1. pose proof (VE _ _ _ _ Hs Hl Q2) as M2. pose proof (VE _ _ _ _ Hs Hf Q3) as M3. pose proof (VE _ _ _ _ Hs Hb Q4) as M4.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc (Vm _ _ Hs)). intros i _. split; [ split | split ].
    - intros [(K & _) | (K & _)]; [ exact (M1 K) | exact (M4 K) ].
    - intros [(K & _) | [K | K]]; [ exact (M1 K) | exact (M2 K) | exact (M3 K) ].
    - left. exact M1.
    - exact (UnloadObj.gblk_not G UnloadObj.ws_u id x Hs Q5).
  Qed.

  Theorem so_dw : forall m st mdl t ms vr, In st vm_tab -> DW m -> V m st ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr -> DW ms /\ V ms st.
  Proof using All.
    intros m st mdl t ms vr Ist (nb0 & L & Cu & g & HG & HR) Vm Hev.
    assert (Gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b)
      by (intros x b Hx Hs; exact (NvTab.gsv_safe lp SafeB Hsyms x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs)).
    pose proof (ObjStep.xn_spawn lp bm bc0 oc0 SafeB _ (ObjStep.xr_spawn lp bm bc0 oc0 SafeB ls) pool hd kc Hp Hkc) as Xp.
    assert (Xc : forall g la0 rs, XS g -> Genv.find_symbol G OLP._gObjectListArray = Some la0 -> OW.rings g pool la0 = Some rs -> In kc (concat rs))
      by (intros g0 la0 rs X Sl R; exact (proj1 (SinkTurn.xs_r lp bm pool kc Hp Hkc ls hd g0 la0 rs X Sl R))).
    assert (Hv : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 -> BhvStep.Vo lp pool oc g sd -> BhvStep.Vo lp pool oc g1 sd)
      by (intros g0 g1 U HV; exact (PostKeep.vo_un lp pool oc g0 g1 sd (Nat.le_0_l _) U HV)).
    assert (Hx : forall g, XS g -> StepFree.nr9 G g) by (intros g0 X; exact (proj1 (proj2 X))).
    assert (Tt : exists s, s = st /\ In s vm_tab) by (exists st; exact (conj eq_refl Ist)).
    destruct (NS.spawn_step_g lp H12 bm Hbm bc0 oc0 SafeB Hbc0 (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) Gs go pool bcc kc Hgo Hp Hbcc Hkc sd nb0 XS st Tt Xp Xc Hv Hx
      m kc mdl c bsc t ms vr (or_introl N12) (conj L (conj Cu (conj Vm (ex_intro _ g (conj HG HR))))) Hkc Hbsc Kid (fun E => False_ind _ (Ncf E)) Hev) as ((L1 & C1 & V1 & g1 & G1 & R1) & _).
    split; [ exists nb0; exact (conj L1 (conj C1 (ex_intro _ g1 (conj G1 R1)))) | exact V1 ].
  Qed.
End S.
