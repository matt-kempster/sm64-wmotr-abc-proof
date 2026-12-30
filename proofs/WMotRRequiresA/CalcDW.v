(* CalcDW.v -- calc_new_obj_vel_and_pos_y keeps SinkTurn.DW at any finite height and speed (dw_calc): MoveCalc.calc_J with CutDW.DN. *)
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario surface_collision.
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
From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn ObjGlob ObjStepRun ObjStepGlb ObjNat CutDW StepNv MoveCalc OrientFoot WpKit ObjAlloc LidReal.
From SM64.Proofs Require MathBodies MtxfBody SymbolicLinking.
From SM64.Generated Require obj_behaviors memory math_util surface_collision buffers surface_load.
Module OB := SM64.Generated.obj_behaviors.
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
Notation DN := (CutDW.DN lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Variables (bmp bpe bg : block).
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hpe : Genv.find_symbol G memory._gGfxPoolEnd = Some bpe.
Hypothesis Hgp : Genv.find_symbol G buffers._gGfxPools = Some bg.
Notation EN := (StepNv.EN bm bmp).
Definition GP (m : mem) : Prop := exists o, Mem.load Mint32 m bpe 0 = Some (Vptr bg o).
Definition Jc (N : block) (m : mem) : Prop := DN N m /\ EN m /\ GP m.
Lemma sne : forall i j b c, Genv.find_symbol G i = Some b -> Genv.find_symbol G j = Some c -> Pos.eqb i j = false -> b <> c.
Proof. intros i j b c A B E ->. apply Pos.eqb_neq in E. exact (E (Genv.genv_vars_inj _ _ _ A B)). Qed.
Lemma o_rng : 0 <= oo /\ oo + 608 <= 4294967295.
Proof. clear -Hk0. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *. lia. Qed.
Lemma jc_nb : forall N m, Jc N m -> Ple N (Mem.nextblock m) /\ Plt bg N /\ Plt pool N.
Proof. intros N m (D & _). split; [ exact (proj1 D) | ]. split; eapply (CutDW.dn_gv lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd); eassumption. Qed.
(* EN and GP read three old symbols off the slot and the display pool *)
Lemma jc_side : forall N m m' (F : SurfXf.reg), Jc N m -> SurfXf.fr F m m' -> (forall b i, F b i -> b = pool \/ b = bg \/ ~ Plt b N) -> EN m' /\ GP m'.
Proof.
  intros N m m' F (D & ((E1 & n & E2) & (o & Lp))) K R.
  assert (S : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false -> Pos.eqb id buffers._gGfxPools = false -> forall i, ~ F b i).
  { intros id b Sb A B i X. destruct (R _ _ X) as [E | [E | E]]; [ exact (sne _ _ _ _ Sb Hp A E) | exact (sne _ _ _ _ Sb Hgp B E) | exact (E (CutDW.dn_gv lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd N m id b D Sb)) ]. }
  split; [ split; [ | exists n ] | exists o ]; eapply SurfXf.fr_keep; try eassumption; intros i _; eapply S; first [ eassumption | reflexivity ].
Qed.
Lemma jc_slot : forall N m ch a v m', Jc N m -> (forall i, a <= i < a + size_chunk ch -> CutDW.okc i = true) -> BhvStep.cvok (NvTab.PVr lp m) ch v -> Mem.store ch m pool (oo + a) v = Some m' -> Jc N m'.
Proof.
  intros N m ch a v m' J A V S. split; [ exact (DWA CutDW.dn_st N m ch a v m' (proj1 J) A V S) | ].
  assert (K : SurfXf.fr (fun b _ => b = pool) m m') by (apply (SurfXf.fr_store _ _ _ _ _ _ _ S); intros; reflexivity).
  exact (jc_side N m m' _ J K (fun b i X => or_introl X)).
Qed.
Lemma jc_new : forall N m m', Jc N m -> SurfXf.fr (fun b _ => ~ Plt b N) m m' -> Jc N m'.
Proof.
  intros N m m' J K. split; [ | exact (jc_side N m m' _ J K (fun b i X => or_intror (or_intror X))) ].
  apply (DWA CutDW.dn_new N m m' (proj1 J) K). intros b o k p L. symmetry. apply (Mem.unchanged_on_perm _ _ _ (proj2 K)); [ split; [ | intros X; exact (X L) ] | ]; exact (Plt_Ple_trans _ _ _ L (proj1 (proj1 J))).
Qed.
Lemma xg_in : forall id, existsb (Pos.eqb id) ObjGlob.xg = true -> In id ObjGlob.xg.
Proof. intros id H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.
(* a call StepNv covers, whose frame is the display pool, its end pointer or new blocks *)
Lemma jc_call : forall N m id b fd vs t m' v (F : SurfXf.reg), Jc N m -> In (id, List.length vs) StepNv.IDS -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd vs t m' v -> SurfXf.fr F m m' -> (forall b i, F b i -> b = bpe \/ b = bg \/ ~ Plt b N) -> DN N m'.
Proof.
  intros N m id b fd vs t m' v F (D & E & _) I S Ff H K R. apply (DWA CutDW.dn_glob N m m' D).
  - eapply SurfXf.fr_impl; [ | exact K ]. intros b0 z _ X. destruct (R _ _ X) as [-> | [-> | Y]]; [ left; exists memory._gGfxPoolEnd | left; exists buffers._gGfxPools | right; exact Y ];
      (split; [ apply xg_in; vm_compute; reflexivity | assumption ]).
  - apply (CutDW.nvN_B N _ _ _ (proj1 D)). exact (StepNv.step_nv lp H12 Hsq bm bmp Hmp id b fd m vs t m' v SafeB I S Ff H (DWA CutDW.dn_safe N m D) E).
Qed.
Let Hcenv : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Lemma pin : forall q id f, Linking.linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Ctypes.Internal f)) -> MathGeomGated.resolves_to G id f.
Proof. intros q id f L D bf g S F. apply (ObjAlloc.fun_res lp q id f L D bf g S). rewrite Genv.find_funct_find_funct_ptr. exact F. Qed.
Lemma dms : (prog_defmap math_util.prog) ! math_util._atan2_lookup = Some (Gfun (Ctypes.Internal math_util.f_atan2_lookup))
  /\ (prog_defmap math_util.prog) ! math_util._atan2s = Some (Gfun (Ctypes.Internal math_util.f_atan2s))
  /\ (prog_defmap math_util.prog) ! math_util._mtxf_align_terrain_normal = Some (Gfun (Ctypes.Internal math_util.f_mtxf_align_terrain_normal))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_set = Some (Gfun (Ctypes.Internal math_util.f_vec3f_set))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_normalize = Some (Gfun (Ctypes.Internal math_util.f_vec3f_normalize))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_cross = Some (Gfun (Ctypes.Internal math_util.f_vec3f_cross)).
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma dmo : (prog_defmap OB.prog) ! OB._obj_orient_graph = Some (Gfun (Ctypes.Internal OB.f_obj_orient_graph))
  /\ (prog_defmap OB.prog) ! OB._calc_obj_friction = Some (Gfun (Ctypes.Internal OB.f_calc_obj_friction))
  /\ (prog_defmap memory.prog) ! memory._alloc_display_list = Some (Gfun (Ctypes.Internal memory.f_alloc_display_list)).
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Notation LM := (linked12_LO_math lp H12).
Lemma a2_int : forall va m v m', WpKit.calls G obj_behaviors._atan2s va m v m' -> m' = m /\ exists n, v = Vint n.
Proof.
  intros va m v m' (b & fd & t & Hs & Hff & Hev). pose proof dms as (D1 & D2 & _). rewrite (ObjAlloc.fun_res lp _ _ _ LM D2 b fd Hs Hff) in Hev.
  exact (MathBodies.atan2s_value_contract G (pin _ _ _ LM D1) _ _ _ _ _ Hev).
Qed.
Lemma sq_calls : forall va m v m', WpKit.calls G obj_behaviors._sqrtf va m v m' -> m' = m.
Proof. intros va m v m' (b & fd & t & Hs & Hff & Hev). exact (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t m' v Hs Hff Hev). Qed.
Lemma ga_pvr : forall m id b, NvTab.mem_id id NvTab.gsv = true -> Genv.find_symbol G id = Some b -> NvTab.PVr lp m b.
Proof. intros m id b I S Q L. exact (proj1 L id b I S). Qed.
Lemma jc_al : forall N m va t m' vr, Jc N m -> eval_funcall function_entry2 G m (Ctypes.Internal memory.f_alloc_display_list) [va] t m' vr -> Jc N m'.
Proof.
  intros N m va t m' vr J H. destruct J as (D & E & (o & Lp)) eqn:EJ. clear EJ. assert (J : Jc N m) by (split; [ exact D | split; [ exact E | exists o; exact Lp ] ]).
  destruct (OrientFoot.alloc_run G Hcenv m bpe bg o va t m' vr Hpe Lp H) as (K & Lp' & _). pose proof dmo as (_ & _ & D3).
  destruct (SymbolicLinking.linkorder_resolves_internal lp memory.prog _ _ (linked12_LO_memory lp H12) D3) as (b & Sb & Fb). set (fd := Ctypes.Internal memory.f_alloc_display_list) in *.
  split; [ | split; [ | exact Lp' ] ].
  - eapply (jc_call N m memory._alloc_display_list b fd [va] t m' vr _ J); try eassumption; [ right; left; reflexivity | rewrite Genv.find_funct_find_funct_ptr; exact Fb | intros b0 i X; left; exact X ].
  - destruct E as (E1 & n & E2). split; [ | exists n ]; (eapply SurfXf.fr_keep; [ exact K | eassumption | intros i _ X; cbv beta in X; refine (sne _ _ _ _ _ Hpe _ X); [ eassumption | reflexivity ] ]).
Qed.
Theorem dw_calc : forall m fl h vx vz y v g t m' vr, dwp m -> EN m -> GP m -> Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 m pool (oo + 176) = Some (Vsingle v) ->
  Mem.load Mfloat32 m pool (oo + 228) = Some (Vsingle g) -> Binary.is_finite 24 128 y = true -> Binary.is_finite 24 128 v = true -> Binary.is_finite 24 128 g = true -> MoveCalc.low h ->
  eval_funcall function_entry2 G m (Ctypes.Internal OB.f_calc_new_obj_vel_and_pos_y) [fl; Vsingle h; vx; vz] t m' vr ->
  dwp m' /\ EN m' /\ GP m' /\ SurfXf.fr (MoveCalc.Cr pool bpe bg oo) m m'
  /\ exists y' v', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v') /\ MoveCalc.low y' /\ Binary.is_finite 24 128 v' = true.
Proof.
  intros m fl h vx vz y v g t m' vr D E Gp Ly Lv Lg Fy Fv Fg Hh H. set (N := Mem.nextblock m).
  assert (J0 : Jc N m) by (split; [ exact (DWA CutDW.dn_in m D) | split; assumption ]). destruct o_rng as (O1 & O2). clearbody N.
  assert (X : Jc N m' /\ SurfXf.fr (MoveCalc.Cr pool bpe bg oo) m m' /\ exists y' v', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v') /\ MoveCalc.low y' /\ Binary.is_finite 24 128 v' = true).
  2: { destruct X as ((D' & E' & G') & K & R). split; [ exact (DWA CutDW.dn_out N m' D') | auto ]. }
  assert (LOB := linked12_LO_obj_behaviors lp H12).
  eapply (MoveCalc.calc_J G) with (bco := bco) (N := N) (J := Jc N); try eassumption; try exact (jc_nb N); try exact (jc_new N); try exact a2_int; try exact sq_calls; try exact (jc_al N).
   idtac.
  all: admit.
Admitted.
End S.
