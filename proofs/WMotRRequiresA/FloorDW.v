(* FloorDW.v -- object_step's find_floor(x, y, z, &sObjFloor) keeps SinkTurn.DW, and what it finds. *)
From Coq Require Reals.
From Flocq Require IEEE754.Binary.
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

From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep ObjGlob ObjStepRun ObjStepGlb FloorSame.
From SM64.Generated Require obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require FloorList FloorHeight.
Module OB := SM64.Generated.obj_behaviors.

Lemma part_off : forall id, In id FloorList.part_ids -> existsb (Pos.eqb id) ObjGlob.xg = false /\ Pos.eqb id object_list_processor._gObjectPool = false /\ Pos.eqb id behavior_script._gCurBhvCommand = false.
Proof. intros id [<- | [<- | []]]; vm_compute; auto. Qed.
Lemma st_xg : forall id, In id FloorList.ff_statics -> In id ObjGlob.xg /\ Pos.eqb id obj_behaviors._sObjFloor = false.
Proof. intros id [<- | [<- | [<- | []]]]; (split; [ unfold ObjGlob.xg; cbn [In]; auto 10 | vm_compute; reflexivity ]). Qed.
Lemma st_pool : forall id, In id FloorList.ff_statics -> Pos.eqb id object_list_processor._gObjectPool = false.
Proof. intros id [<- | [<- | [<- | []]]]; vm_compute; reflexivity. Qed.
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

Notation DWA l := (l lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 S0 Sd Tsd Ssd P0 Pd L0 Ld C12 Cpb Nsk Nfl ls hd) (only parsing).
Notation scr_s := (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)).
Notation Xb := (fun b => exists id, In id ObjGlob.xg /\ Genv.find_symbol G id = Some b).
Notation R2 := (Flocq.IEEE754.Binary.B2R 24 128).
(* what a find_floor call reports: h and *pfloor *)
Definition hlow (h : float32) : Prop := Flocq.IEEE754.Binary.is_finite 24 128 h = true /\ Rdefinitions.Rle (Rbasic_fun.Rabs (R2 h)) (Rdefinitions.IZR 16384) /\ Rdefinitions.Rle (Rdefinitions.IZR (-8192)) (R2 h).
Definition found (h : float32) (fl : val) : Prop :=
  (h = FloorHeight.c11000 \/ hlow h) /\ (fl = Vint Int.zero \/ (exists b o, fl = Vptr b o /\ Ple (Genv.genv_next G) b) /\ hlow h).
Lemma pt_nx : forall b, FloorSame.partb lp b -> b <> pool /\ b <> bcc /\ ~ Xb b.
Proof using Hp Hcc.
  intros b (id & I & S). pose proof (part_off id I) as E.
  destruct E as (E1 & E2 & E3). split; [ exact (SinkTurn.ne lp _ _ _ _ S Hp E2) | split; [ exact (SinkTurn.ne lp _ _ _ _ S Hcc E3) | exact (ObjGlob.nX lp id b S E1) ] ].
Qed.
Lemma dyn_ns : forall id b, Genv.find_symbol G id = Some b -> ~ Ple (Genv.genv_next G) b.
Proof using. intros id b S L. pose proof (Genv.genv_symb_range _ _ S) as R. exact (Plt_strict _ (Plt_Ple_trans _ _ _ R L)). Qed.
Theorem dw_floor : forall m bf xv yv zv t m' vr, dwp m -> Genv.find_symbol G obj_behaviors._sObjFloor = Some bf ->
  eval_funcall function_entry2 G m (Ctypes.Internal surface_collision.f_find_floor) [xv; yv; zv; Vptr bf Ptrofs.zero] t m' vr ->
  dwp m' /\ (forall id b, Genv.find_symbol G id = Some b -> ~ In id (obj_behaviors._sObjFloor :: FloorList.ff_statics) -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) /\ exists h fl, vr = Vsingle h /\ Mem.load Mint32 m' bf 0 = Some fl /\ found h fl.
Proof using All.
  intros m bf xv yv zv t m' vr D Sf H. destruct (ghk m D) as (nb & g & L & _ & ((_ & Ph & _) & _) & (Hgn & U & _) & Va).
  pose proof (BuddyFit.phi_ff lp bm g Ph) as W. pose proof (Ple_trans _ _ _ Hgn L) as N.
  assert (Ag : forall b, Mem.valid_block g b -> FloorSame.rdb lp b -> forall ch z, Mem.load ch m b z = Mem.load ch g b z).
  { intros b V R ch z. assert (Q : b <> pool /\ b <> bcc).
    { destruct R as [Q | Q]; [ split; intros ->; [ exact (dyn_ns _ _ Hp Q) | exact (dyn_ns _ _ Hcc Q) ] | destruct (pt_nx b Q) as (Q1 & Q2 & _); exact (conj Q1 Q2) ]. }
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. split; [ exact (proj2 Q) | intros (E & _); exact (proj1 Q E) ]. }
  assert (Vm : Mem.valid_block m bf) by exact (Plt_Ple_trans _ _ _ (Va _ bf Sf) N).
  assert (Xf : Xb bf) by (exists obj_behaviors._sObjFloor; exact (conj (or_introl eq_refl) Sf)).
  assert (Af : FloorSame.av lp g bf) by (left; intros [Q | Q]; [ exact (dyn_ns _ _ Sf Q) | exact (proj2 (proj2 (pt_nx bf Q)) Xf) ]).
  assert (St : ~ FloorList.is_static G bf).
  { intros (id & I & S). exact (SinkTurn.ne lp _ _ _ _ S Sf (proj2 (st_xg id I)) eq_refl). }
  destruct (FloorSame.ff_same lp H12 bm g m W Va N Ag xv yv zv bf t m' vr Vm Af St H) as (K & NB & h & fl & -> & Lf & HP & Fl).
  split; [ | split ].
  - apply (DWA ObjStepGlb.dw_glb m m' D); [ | exact NB ]. refine (Mem.unchanged_on_implies _ _ _ _ K _). intros b z (V & X) _. split; [ exact V | split ].
    + intros (id & I & S). apply X. exists id. exact (conj (proj1 (st_xg id I)) S).
    + intros -> _. exact (X Xf).
  - intros id b S Ni ch z. assert (Vb : Mem.valid_block m b) by exact (Plt_Ple_trans _ _ _ (Va _ b S) N). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ K Vb). intros i _. split; [ exact Vb | split ].
    + intros (id2 & I & S2). rewrite (Genv.genv_vars_inj _ _ _ S S2) in Ni. exact (Ni (or_intror I)).
    + intros -> _. exact (Ni (or_introl (Genv.genv_vars_inj _ _ _ Sf S))).
  - exists h, fl. split; [ reflexivity | split; [ exact Lf | split ] ].
    + inversion HP; subst; [ left; reflexivity | right; eapply (FloorSame.hit_low lp bm g W); eassumption .. ].
    + destruct Fl as [-> | ((b & o & E & _ & Q) & Hh)]; [ left; reflexivity | right; split; [ exists b, o; exact (conj E Q) | exact (FloorSame.hit_low lp bm g W h Hh) ] ].
Qed.
End S.
