(* StepDW.v -- object_step keeps SinkTurn.DW at any finite height, speed and gravity (dw_step): MoveStep.ostep with its callees over DW. *)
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
From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn ObjGlob ObjStepRun ObjStepGlb ObjNat CutDW StepNv StepPins MoveCalc OrientFoot WpKit ObjAlloc LidReal CalcDW FloorDW MoveFoot MoveStep MplatKeep WallFind FloorSame StepCalls SpawnStay.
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
Variable vc : val.   (* the running command: a native keeps it *)
Definition GP (m : mem) : Prop := CalcDW.GP bpe bg m /\ Mem.load Mint32 m bcc 0 = Some vc.
Definition P (m : mem) : Prop := dwp m /\ EN m /\ GP m.
Notation ncs b := (Genv.find_symbol G surface_collision._gNumCalls = Some b).
Notation evf := (eval_funcall function_entry2 G).
Notation F32 := (Binary.is_finite 24 128).
Notation fld m a y := (Mem.load Mfloat32 m pool (oo + a) = Some (Vsingle y)).
Notation ks := (MoveStep.ks pool oo).

(* ---- 1. find_wall_collisions on a fresh hitbox ---- *)
Lemma dw_fwcy : forall m, dwp m -> MoveFoot.fwc_y G m.
Proof using All.
  intros m D mm bF t m1 vr K NF VF H. destruct (ghk m D) as (nb & g & L & _ & ((_ & Ph & _) & _) & (Hgn & U & _) & Va).
  pose proof (BuddyFit.phi_ff lp bm g Ph) as W. pose proof (Ple_trans _ _ _ Hgn L) as N1. pose proof (Ple_trans _ _ _ N1 (proj1 K)) as N.
  assert (Ag : forall b, Mem.valid_block g b -> FloorSame.rdb lp b -> forall ch z, Mem.load ch mm b z = Mem.load ch g b z).
  { intros b V R ch z. rewrite (SurfXf.fr_load _ _ _ ch b z K (Plt_Ple_trans _ _ _ V N1) (fun _ _ X => X)). assert (Q : b <> pool /\ b <> bcc).
    { destruct R as [Q | Q]; [ split; intros ->; [ exact (FloorDW.dyn_ns lp _ _ Hp Q) | exact (FloorDW.dyn_ns lp _ _ Hcc Q) ] | destruct (FloorDW.pt_nx lp pool bcc Hp Hcc b Q) as (Q1 & Q2 & _); exact (conj Q1 Q2) ]. }
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. split; [ exact (proj2 Q) | intros (E & _); exact (proj1 Q E) ]. }
  assert (Ng : ~ Mem.valid_block g bF) by (intros V; exact (NF (Plt_Ple_trans _ _ _ V N1))).
  destruct (WallFind.fwc_contract G (FloorSame.av lp g) mm bF Ptrofs.zero (MplatKeep.cenv_G lp H12) (StepPins.r_fwl lp H12) (or_intror Ng) ltac:(vm_compute; discriminate)
    ltac:(intros b S; split; [ left; apply (FloorSame.st_rd lp); exists surface_collision._gNumCalls; split; [ right; right; left; reflexivity | exact S ] | intros ->; exact (Ng (Va _ _ S)) ])
    ltac:(intros id bp I S; split; [ exact (Plt_Ple_trans _ _ _ (Va _ _ S) N) | intros [Q | Q]; [ exact (Q (or_intror (ex_intro _ id (conj I S)))) | exact (Q (Va _ _ S)) ] ])
    ltac:(intros h0 Hd; exact (proj1 (FloorSame.wl lp g mm N Ag h0 (proj1 (FloorSame.dyn lp bm g W h0 (FloorSame.ph_g lp g mm Va Ag h0 Hd))))))
    _ _ _ H) as (_ & _ & _ & (U1 & _) & _).
  split; [ exact (Mem.unchanged_on_nextblock _ _ _ U1) | ]. refine (Mem.unchanged_on_implies _ _ _ _ U1 _). intros b z (V & X) _. split; [ exact V | ].
  change (Ptrofs.unsigned Ptrofs.zero) with 0. intros [(-> & R) | (S & _)]; apply X; [ left; split; [ reflexivity | change (Ptrofs.unsigned Ptrofs.zero) with 0 in R; clear -R; lia ] | right; exact S ].
Qed.

(* ---- 2. a call that writes only free cells of the slot and the wall counter ---- *)
Lemma sne : forall i j b c, Genv.find_symbol G i = Some b -> Genv.find_symbol G j = Some c -> Pos.eqb i j = false -> b <> c.
Proof. intros i j b c A B E ->. apply Pos.eqb_neq in E. exact (E (Genv.genv_vars_inj _ _ _ A B)). Qed.
Lemma side : forall m m' (Fr : ident -> Prop), EN m -> GP m -> (forall id b, Genv.find_symbol G id = Some b -> Fr id -> forall ch z v, Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v) ->
  Fr mario._gMarioState -> Fr level_update._gMarioStates -> Fr memory._gGfxPoolEnd -> Fr behavior_script._gCurBhvCommand -> EN m' /\ GP m'.
Proof.
  intros m m' Fr (E1 & n & E2) ((o & Lp) & Lc) K F1 F2 F3 F4. split; [ split; [ exact (K _ _ Hmp F1 _ _ _ E1) | exists n; exact (K _ _ Hbm F2 _ _ _ E2) ] | split; [ exists o; exact (K _ _ Hpe F3 _ _ _ Lp) | exact (K _ _ Hcc F4 _ _ _ Lc) ] ].
Qed.
Lemma slot_call : forall m id b fd vs t m' v (F : SurfXf.reg), P m -> In (id, List.length vs) StepNv.IDS -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  evf m fd vs t m' v -> SurfXf.fr F m m' -> (forall b i, F b i -> (b = pool /\ exists a, CutDW.okc a = true /\ i = oo + a) \/ ncs b) -> P m'.
Proof.
  intros m id b fd vs t m' v F (D & E & Gp) I S Ff H K R. pose proof (DWA CutDW.dn_in m D) as D1. split.
  - apply (DWA CutDW.dn_out (Mem.nextblock m)). apply (DWA CutDW.dn_slot _ m m' D1).
    + eapply SurfXf.fr_impl; [ | exact K ]. intros b0 z _ X. destruct (R _ _ X) as [Y | Y]; [ left; exact Y | right; left; exact Y ].
    + apply (CutDW.nvN_B _ _ _ _ (Ple_refl _)). exact (StepNv.step_nv lp H12 Hsq bm bmp Hmp id b fd m vs t m' v SafeB I S Ff H (DWA CutDW.dn_safe _ m D1) E).
  - apply (side m m' (fun i => Pos.eqb i object_list_processor._gObjectPool = false /\ Pos.eqb i surface_collision._gNumCalls = false) E Gp); try (split; reflexivity).
    intros i b0 Sb (N1 & N2) ch z w L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ K L). intros j _ X. destruct (R _ _ X) as [(-> & _) | Y]; [ exact (sne _ _ _ _ Sb Hp N1 eq_refl) | exact (sne _ _ _ _ Sb Y N2 eq_refl) ].
Qed.

(* ---- 3. the callees ---- *)
Let Hcenv : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Notation LO := (linked12_LO_obj_behaviors lp H12).
Lemma okw : forall a, 160 <= a < 172 \/ 200 <= a < 204 -> CutDW.okc a = true.
Proof.
  clear. intros a H. assert (C : 160 <= a < 164 \/ 164 <= a < 168 \/ 168 <= a < 172 \/ 200 <= a < 204) by lia.
  destruct C as [C | [C | [C | C]]]; [ exact (CalcDW.ok4 160 eq_refl a C) | exact (CalcDW.ok4 164 eq_refl a C) | exact (CalcDW.ok4 168 eq_refl a C) | exact (CalcDW.ok4 200 eq_refl a C) ].
Qed.
Lemma gvm : forall m id b, dwp m -> Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Proof. intros m id b D S. exact (CutDW.dn_gv lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd (Mem.nextblock m) m id b (DWA CutDW.dn_in m D) S). Qed.
Lemma o_rng : 0 <= oo /\ oo + 608 <= 4294967295.
Proof. clear -Hk0. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *. lia. Qed.
Lemma p_cu : forall m, P m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Proof. intros m (D & _). exact (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D). Qed.
Lemma a2 : forall va m v m', WpKit.calls G obj_behaviors._atan2s va m v m' -> m' = m.
Proof. intros va m v m' C. exact (proj1 (CalcDW.a2_int lp H12 va m v m' C)). Qed.
Ltac cal R C := let b := fresh "b" in let fd := fresh "fd" in let t := fresh "t" in let S := fresh "S" in let Ff := fresh "Ff" in let H := fresh "H" in let H0 := fresh "H0" in
  destruct C as (b & fd & t & S & Ff & H); pose proof H as H0; rewrite (OrientFoot.res_f G _ _ R b fd S Ff) in H0.
Lemma c_wall : forall m x y z vx vz w m', P m -> fld m 164 y -> WpKit.calls G OB._obj_find_wall [x; Vsingle y; z; vx; vz] m w m' -> P m' /\ ks MoveStep.rwl m m' /\ fld m' 164 y.
Proof.
  intros m x y z vx vz w m' Pm Ly C. cal (StepPins.pin lp _ _ _ LO StepPins.do4) C. destruct o_rng as (O1 & O2). pose proof Pm as (D & _).
  assert (Npc : forall c, ncs c -> c <> pool) by (intros c Sc; exact (sne _ _ _ _ Sc Hp eq_refl)).
  destruct (MoveFoot.wall_fr G Hcenv pool bco oo Hco (sne _ _ _ _ Hco Hp eq_refl) O1 O2 (StepPins.r_surface lp H12) a2 (MplatKeep.cenv_G lp H12) (StepPins.r_fwc lp H12)
    (fun Sc => sne _ _ _ _ Sc Hco eq_refl eq_refl) (fun Sc => Npc _ Sc eq_refl) m x y z vx vz t m' w (p_cu m Pm) (gvm _ _ _ D Hp) (dw_fwcy m D) (fun c Sc => gvm _ _ _ D Sc) H0) as (K & Y).
  split; [ | split; [ | exact (Y Ly) ] ].
  - refine (slot_call m _ b fd [x; Vsingle y; z; vx; vz] t m' w _ Pm (or_introl eq_refl) S Ff H K _). intros c i [(-> & R) | Sc]; [ left; split; [ reflexivity | ] | right; exact Sc ].
    exists (i - oo). split; [ apply okw; clear -R; lia | clear; lia ].
  - apply (MoveStep.ks_fr pool oo _ _ m m' K (gvm _ _ _ D Hp)). intros i [(_ & R) | Sc]; [ unfold MoveStep.rwl; clear -R; lia | destruct (Npc _ Sc eq_refl) ].
Qed.
Lemma c_steep : forall m fl h vx vz w m', P m -> WpKit.calls G OB._turn_obj_away_from_steep_floor [fl; h; vx; vz] m w m' ->
  P m' /\ ks MoveStep.ryw m m' /\ (w = Vint (Int.repr 0) \/ w = Vint (Int.repr 1) /\ fl <> Vint Int.zero).
Proof.
  intros m fl h vx vz w m' Pm C. cal (StepPins.pin lp _ _ _ LO StepPins.do5) C. destruct o_rng as (O1 & O2). pose proof Pm as (D & _).
  destruct (MoveFoot.steep_fr G Hcenv pool bco oo Hco (sne _ _ _ _ Hco Hp eq_refl) O1 O2 (StepPins.r_surface lp H12) a2 m fl h vx vz t m' w (p_cu m Pm) H0) as (K & Y).
  split; [ | split; [ | exact Y ] ].
  - refine (slot_call m _ b fd [fl; h; vx; vz] t m' w _ Pm (or_intror (or_intror (or_intror (or_introl eq_refl)))) S Ff H K _). intros c i (-> & R). left. split; [ reflexivity | ].
    exists (i - oo). split; [ apply okw; clear -R; lia | clear; lia ].
  - apply (MoveStep.ks_fr pool oo _ _ m m' K (gvm _ _ _ D Hp)). intros i (_ & R). unfold MoveStep.ryw. clear -R. lia.
Qed.
Lemma c_xz : forall m w m', P m -> WpKit.calls G OB._obj_update_pos_vel_xz [] m w m' -> P m' /\ ks MoveStep.rxz m m'.
Proof.
  intros m w m' Pm C. cal (StepPins.pin lp _ _ _ LO StepPins.do8) C. destruct o_rng as (O1 & O2). pose proof Pm as (D & _).
  pose proof (MoveFoot.xz_fr G Hcenv pool bco oo Hco (sne _ _ _ _ Hco Hp eq_refl) O1 O2 m t m' w (p_cu m Pm) H0) as K. split.
  - refine (slot_call m _ b fd [] t m' w _ Pm (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))) S Ff H K _). intros c i (-> & R). left. split; [ reflexivity | ].
    exists (i - oo). split; [ apply okw; clear -R; lia | clear; lia ].
  - apply (MoveStep.ks_fr pool oo _ _ m m' K (gvm _ _ _ D Hp)). intros i (_ & R). unfold MoveStep.rxz. clear -R. lia.
Qed.
Variable bf : block.
Hypothesis Hbf : Genv.find_symbol G obj_behaviors._sObjFloor = Some bf.
Lemma nst : forall id, existsb (Pos.eqb id) (obj_behaviors._sObjFloor :: FloorList.ff_statics) = false -> ~ In id (obj_behaviors._sObjFloor :: FloorList.ff_statics).
Proof. clear. intros id H I. assert (T : existsb (Pos.eqb id) (obj_behaviors._sObjFloor :: FloorList.ff_statics) = true) by (apply existsb_exists; exists id; exact (conj I (Pos.eqb_refl id))). congruence. Qed.
Lemma c_floor : forall m x y z w m', P m -> WpKit.calls G OB._find_floor [x; y; z; Vptr bf Ptrofs.zero] m w m' ->
  P m' /\ ks (fun _ => False) m m' /\ exists h fl, w = Vsingle h /\ Mem.load Mint32 m' bf 0 = Some fl /\ (fl = Vint Int.zero \/ MoveCalc.low h).
Proof.
  intros m x y z w m' Pm C. cal (StepPins.pin lp _ _ _ (linked12_LO_surf lp H12) StepPins.ds1) C. destruct Pm as (D & E & Gp).
  destruct (DWA FloorDW.dw_floor m bf x y z t m' w D Hbf H0) as (D' & K & h & fl & Ew & Lf & (_ & Fl)). split; [ split; [ exact D' | ] | split ].
  - apply (side m m' (fun i => existsb (Pos.eqb i) (obj_behaviors._sObjFloor :: FloorList.ff_statics) = false) E Gp); [ | reflexivity .. ].
    intros i c Sc Ni ch q v L. rewrite (K i c Sc (nst i Ni) ch q). exact L.
  - intros ch a _. exact (K _ pool Hp (nst object_list_processor._gObjectPool eq_refl) ch (oo + a)).
  - exists h, fl. split; [ exact Ew | split; [ exact Lf | ] ]. destruct Fl as [Fl | (_ & (F & _ & L))]; [ left; exact Fl | right; exact (conj F L) ].
Qed.
Lemma c_water : forall m x z w m', P m -> WpKit.calls G OB._find_water_level [x; z] m w m' -> m' = m /\ w = Vsingle (Float32.of_int (Int.repr (-11000))).
Proof.
  intros m x z w m' (D & _) C. cal (StepPins.pin lp _ _ _ (linked12_LO_surf lp H12) StepPins.ds2) C. split; [ exact (StepCalls.wat_same G _ _ _ _ _ H0) | ].
  assert (Ec : FloorHeight.c11000 = Float32.of_int (Int.repr (-11000))) by (apply SpawnStay.bits_inj; vm_compute; reflexivity). rewrite <- Ec. exact (GeoVals.wat_val G _ _ _ _ _ (SinkTurn.dw_env lp bm bc oc0 SafeB bco pool bcc k0 Hp Hcc Sd ls hd m D) H0).
Qed.
Lemma c_calc : forall m fl h vx vz y v g w m', P m -> fld m 164 y -> fld m 176 v -> fld m 228 g -> F32 y = true -> F32 v = true -> F32 g = true -> MoveCalc.low h ->
  WpKit.calls G OB._calc_new_obj_vel_and_pos_y [fl; Vsingle h; vx; vz] m w m' ->
  P m' /\ ks MoveCalc.rgc m m' /\ exists y' v', fld m' 164 y' /\ fld m' 176 v' /\ MoveCalc.low y' /\ F32 v' = true.
Proof.
  intros m fl h vx vz y v g w m' (D & E & (Gp & Lc)) Ly Lv Lg Fy Fv Fg Hh C. cal (StepPins.pin lp _ _ _ LO StepPins.do7) C.
  destruct (DWA CalcDW.dw_calc bmp bpe bg Hmp Hpe Hgp m fl h vx vz y v g t m' w D E Gp Ly Lv Lg Fy Fv Fg Hh H0) as (D' & E' & G' & K & R).
  split; [ refine (conj D' (conj E' (conj G' _))) | split; [ | exact R ] ].
  { apply (SurfXf.fr_keep _ _ _ _ _ _ _ K Lc). intros i _ [[X | X] | (X & _)]; [ exact (sne _ _ _ _ Hcc Hgp eq_refl X) | exact (sne _ _ _ _ Hcc Hpe eq_refl X) | exact (sne _ _ _ _ Hcc Hp eq_refl X) ]. }
  apply (MoveStep.ks_fr pool oo _ _ m m' K (gvm _ _ _ D Hp)). intros i [[X | X] | (_ & d & Rd & Ei)]; [ destruct (sne _ _ _ _ Hp Hgp eq_refl X) | destruct (sne _ _ _ _ Hp Hpe eq_refl X) | ].
  replace i with d by (clear -Ei; lia). exact Rd.
Qed.
Theorem dw_step : forall m y v g t m' vr, P m -> fld m 164 y -> fld m 176 v -> fld m 228 g -> MoveCalc.low y -> F32 v = true -> F32 g = true ->
  evf m (Ctypes.Internal OB.f_object_step) [] t m' vr -> P m' /\ ks MoveStep.rgs m m' /\ exists y' v', fld m' 164 y' /\ fld m' 176 v' /\ MoveCalc.low y' /\ F32 v' = true.
Proof.
  destruct o_rng as (O1 & O2).
  exact (MoveStep.ostep G Hcenv pool bco bf oo Hco Hbf O1 O2 P p_cu c_wall c_floor c_steep c_water c_calc c_xz (StepPins.pin lp _ _ _ LO StepPins.do9)).
Qed.
End S.
