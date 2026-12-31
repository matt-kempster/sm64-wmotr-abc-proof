(* CalcDW.v -- calc_new_obj_vel_and_pos_y keeps SinkTurn.DW at any finite height and speed (dw_calc): MoveCalc.calc_J with CutDW.DN. *)
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Memdata Maps Globalenvs.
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
From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn ObjGlob ObjStepRun ObjStepGlb ObjNat CutDW StepNv StepPins MoveCalc OrientFoot WpKit ObjAlloc LidReal.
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
Notation gv := (CutDW.dn_gv lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd).
Lemma jc_nb : forall N m, Jc N m -> Ple N (Mem.nextblock m) /\ Plt bg N /\ Plt pool N.
Proof. intros N m (D & _). exact (conj (proj1 D) (conj (gv N m _ bg D Hgp) (gv N m _ pool D Hp))). Qed.
(* EN and GP read three old symbols off the slot and the display pool *)
Lemma jc_side : forall N m m' (F : SurfXf.reg), Jc N m -> SurfXf.fr F m m' -> (forall b i, F b i -> b = pool \/ b = bg \/ ~ Plt b N) -> EN m' /\ GP m'.
Proof.
  intros N m m' F (D & ((E1 & n & E2) & (o & Lp))) K R.
  assert (S : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false -> Pos.eqb id buffers._gGfxPools = false -> forall i, ~ F b i).
  { intros id b Sb A B i X. destruct (R _ _ X) as [E | [E | E]]; [ exact (sne _ _ _ _ Sb Hp A E) | exact (sne _ _ _ _ Sb Hgp B E) | exact (E (gv N m id b D Sb)) ]. }
  split; [ split; [ | exists n ] | exists o ].
  - exact (SurfXf.fr_keep F m m' Mint32 bmp 0 _ K E1 (fun i _ => S _ bmp Hmp eq_refl eq_refl i)).
  - exact (SurfXf.fr_keep F m m' Mint32 bm 12 _ K E2 (fun i _ => S _ bm Hbm eq_refl eq_refl i)).
  - exact (SurfXf.fr_keep F m m' Mint32 bpe 0 _ K Lp (fun i _ => S _ bpe Hpe eq_refl eq_refl i)).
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
Lemma a2_int : forall va m v m', WpKit.calls G obj_behaviors._atan2s va m v m' -> m' = m /\ exists n, v = Vint n.
Proof.
  intros va m v m' (b & fd & t & Hs & Hff & Hev). rewrite (ObjAlloc.fun_res lp _ _ _ (linked12_LO_math lp H12) StepPins.dm2 b fd Hs Hff) in Hev.
  exact (MathBodies.atan2s_value_contract G (StepPins.r_lookup lp H12) _ _ _ _ _ Hev).
Qed.
Lemma sq_calls : forall va m v m', WpKit.calls G obj_behaviors._sqrtf va m v m' -> m' = m.
Proof. intros va m v m' (b & fd & t & Hs & Hff & Hev). exact (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t m' v Hs Hff Hev). Qed.
Lemma ga_pvr : forall m id b, CensusV2.mem_id id NvTab.gsv = true -> Genv.find_symbol G id = Some b -> NvTab.PVr lp m b.
Proof. intros m id b I S Q L. exact (proj1 L id b I S). Qed.
Lemma jc_al : forall N m va t m' vr, Jc N m -> eval_funcall function_entry2 G m (Ctypes.Internal memory.f_alloc_display_list) [va] t m' vr -> Jc N m'.
Proof.
  intros N m va t m' vr J H. pose proof J as (D & (E1 & n & E2) & (o & Lp)).
  destruct (OrientFoot.alloc_run G Hcenv m bpe bg o va t m' vr Hpe Lp H) as (K & Lp' & _).
  destruct (StepPins.has_alloc lp H12) as (b & Sb & Fb). revert H Fb. generalize (Ctypes.Internal memory.f_alloc_display_list). intros fd H Fb.
  split; [ | split; [ split; [ | exists n ] | exact Lp' ] ].
  - exact (jc_call N m memory._alloc_display_list b fd [va] t m' vr _ J (or_intror (or_introl eq_refl)) Sb Fb H K (fun b0 i X => or_introl X)).
  - exact (SurfXf.fr_keep _ m m' Mint32 bmp 0 _ K E1 (fun i _ => sne _ _ bmp bpe Hmp Hpe eq_refl)).
  - exact (SurfXf.fr_keep _ m m' Mint32 bm 12 _ K E2 (fun i _ => sne _ _ bm bpe Hbm Hpe eq_refl)).
Qed.
Lemma jc_cu : forall N m, Jc N m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Proof. intros N m (D & _). exact (CutDW.dn_cur lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd N m D). Qed.
Lemma ok4 : forall a, forallb CutDW.okc [a; a + 1; a + 2; a + 3] = true -> forall i, a <= i < a + 4 -> CutDW.okc i = true.
Proof. clear. intros a H i Hi. apply (proj1 (forallb_forall _ _) H i). cbn [In]. lia. Qed.
Lemma jc_st : forall N m a v m', Jc N m -> a = 164 \/ a = 176 \/ a = 184 -> Mem.store Mfloat32 m pool (oo + a) v = Some m' -> Jc N m'.
Proof. intros N m a v m' J [-> | [-> | ->]] S;
  [ exact (jc_slot N m Mfloat32 164 v m' J (ok4 164 eq_refl) Logic.I S) | exact (jc_slot N m Mfloat32 176 v m' J (ok4 176 eq_refl) Logic.I S) | exact (jc_slot N m Mfloat32 184 v m' J (ok4 184 eq_refl) Logic.I S) ]. Qed.
Lemma jc_yw : forall N m n m', Jc N m -> Mem.store Mint32 m pool (oo + 200) (Vint n) = Some m' -> Jc N m'.
Proof. intros N m n m' J S. exact (jc_slot N m Mint32 200 (Vint n) m' J (ok4 200 eq_refl) Logic.I S). Qed.
Lemma gfx_in : CensusV2.mem_id buffers._gGfxPools NvTab.gsv = true. Proof. clear. vm_compute. reflexivity. Qed.
Lemma jc_th : forall N m o m', Jc N m -> Mem.store Mint32 m pool (oo + 80) (Vptr bg o) = Some m' -> Jc N m'.
Proof. intros N m o m' J S. exact (jc_slot N m Mint32 80 (Vptr bg o) m' J (ok4 80 eq_refl) (ga_pvr m buffers._gGfxPools bg gfx_in Hgp) S). Qed.
Lemma jc_ag : forall N m o bu ou a b t m' vr, Jc N m -> ~ Plt bu N -> Mem.valid_block m bu ->
  eval_funcall function_entry2 G m (Ctypes.Internal math_util.f_mtxf_align_terrain_normal) [Vptr bg o; Vptr bu ou; a; b] t m' vr -> Jc N m'.
Proof.
  intros N m o bu ou a b t m' vr J Nu Vu H. pose proof J as (D & (E1 & n & E2) & (o1 & Lp)).
  assert (Vg : Mem.valid_block m bg) by exact (Plt_Ple_trans _ _ _ (gv N m _ bg D Hgp) (proj1 D)).
  pose proof (OrientFoot.align_fr G Hcenv sq_calls (StepPins.r_ap lp H12) m bg o bu ou a b t m' vr Vg Vu H) as K.
  destruct (StepPins.has_align lp H12) as (bf & Sb & Fb). revert H Fb. generalize (Ctypes.Internal math_util.f_mtxf_align_terrain_normal). intros fd H Fb.
  assert (R : forall b0 (i : Z), b0 = bg \/ b0 = bu -> b0 = bg \/ ~ Plt b0 N) by (intros b0 _ [-> | ->]; [ left; reflexivity | right; exact Nu ]).
  split.
  - exact (jc_call N m math_util._mtxf_align_terrain_normal bf fd [Vptr bg o; Vptr bu ou; a; b] t m' vr _ J (or_intror (or_intror (or_introl eq_refl))) Sb Fb H K (fun b0 i X => or_intror (R b0 i X))).
  - exact (jc_side N m m' _ J K (fun b0 i X => or_intror (R b0 i X))).
Qed.
Theorem dw_calc : forall m fl h vx vz y v g t m' vr, dwp m -> EN m -> GP m -> Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 m pool (oo + 176) = Some (Vsingle v) ->
  Mem.load Mfloat32 m pool (oo + 228) = Some (Vsingle g) -> Binary.is_finite 24 128 y = true -> Binary.is_finite 24 128 v = true -> Binary.is_finite 24 128 g = true -> MoveCalc.low h ->
  eval_funcall function_entry2 G m (Ctypes.Internal OB.f_calc_new_obj_vel_and_pos_y) [fl; Vsingle h; vx; vz] t m' vr ->
  dwp m' /\ EN m' /\ GP m' /\ SurfXf.fr (MoveCalc.Cr pool bpe bg oo) m m'
  /\ exists y' v', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v') /\ MoveCalc.low y' /\ Binary.is_finite 24 128 v' = true.
Proof.
  intros m fl h vx vz y v g t m' vr D E Gp Ly Lv Lg Fy Fv Fg Hh H. set (N := Mem.nextblock m).
  assert (J0 : Jc N m) by (exact (conj (DWA CutDW.dn_in m D) (conj E Gp))). destruct o_rng as (O1 & O2). clearbody N.
  assert (X : Jc N m' /\ SurfXf.fr (MoveCalc.Cr pool bpe bg oo) m m' /\ exists y' v', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v') /\ MoveCalc.low y' /\ Binary.is_finite 24 128 v' = true).
  2: { destruct X as ((D' & E' & G') & K & R). exact (conj (DWA CutDW.dn_out N m' D') (conj E' (conj G' (conj K R)))). }
  exact (MoveCalc.calc_J G Hcenv pool bco bpe bg oo Hco Hpe O1 O2 (sne _ _ _ _ Hgp Hpe eq_refl) (sne _ _ _ _ Hp Hpe eq_refl) (sne _ _ _ _ Hp Hgp eq_refl)
    (sne _ _ _ _ Hco Hp eq_refl) (sne _ _ _ _ Hco Hgp eq_refl) (sne _ _ _ _ Hco Hpe eq_refl)
    (StepPins.r_alloc lp H12) (StepPins.r_align lp H12) (StepPins.r_orient lp H12) (StepPins.r_friction lp H12) (StepPins.r_ap lp H12) sq_calls a2_int N (Jc N)
    (jc_cu N) (fun m1 J1 => proj2 (proj2 J1)) (jc_nb N) (jc_new N) (jc_st N) (jc_yw N) (jc_th N) (jc_al N) (jc_ag N) m fl h vx vz y v g t m' vr J0 Ly Lv Lg Fy Fv Fg Hh H).
Qed.
End S.
