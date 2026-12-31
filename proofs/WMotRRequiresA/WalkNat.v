(* WalkNat.v -- the walking 1-Up's two natives keep its turn's invariant (WalkTurn.nat_all). *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario behavior_data obj_behaviors object_helpers audio_external.
From SM64.Generated Require memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ClearKeep FpuFloor SinkPick SinkTurn SurfXf SurfVerts LidHold ObjLoop ObjPhase NativeBulk NativeRun DwCell DwSpawn SpawnerTurn NativeSpawn WalkRun WalkLoop WalkTurn CoinRun UpNat StepDW MoveStep NativeObj ObjStep SpawnRow StepFree TurnRow NonTerWalk ObjLists CoinStep FreeHole SndXc CoinMid FfWorld BuddyFit PollKeep LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation WK := behavior_data._bhv1UpWalking.
Notation F32 := (Binary.is_finite 24 128).
Lemma nk : ~ In (SinkPick.pick WK) ObjWorld.sink_ids. Proof. apply SinkPick.nmem. vm_compute. reflexivity. Qed.
Lemma gn : existsb (Pos.eqb (SinkPick.pick WK)) BhvStep.sp_scripts = false. Proof. vm_compute. reflexivity. Qed.
Lemma ncf : SinkPick.pick WK <> ObjWorld.COINF. Proof. intros E. vm_compute in E. discriminate E. Qed.
(* a cell of the slot that neither DW nor the 1-Up's own facts read *)
Definition okw (d n : Z) : bool := NativeRun.okd d n && forallb (fun a => (d + n <=? a) || (a + 4 <=? d)) [140; 164; 176; 228].

Lemma dm_step : (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! obj_behaviors._object_step = Some (Gfun (Ctypes.Internal obj_behaviors.f_object_step)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_air : (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! obj_behaviors._one_up_loop_in_air = Some (Gfun (Ctypes.Internal obj_behaviors.f_one_up_loop_in_air)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_fli : (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! obj_behaviors._obj_flicker_and_disappear = Some (Gfun (Ctypes.Internal obj_behaviors.f_obj_flicker_and_disappear)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap (Ctypes.program_of_program object_helpers.prog)) ! obj_behaviors._cur_obj_become_tangible = Some (Gfun (Ctypes.Internal object_helpers.f_cur_obj_become_tangible)).
Proof. vm_compute. reflexivity. Qed.
Lemma sd_free : FreeHole.free_s (SinkPick.pick WK) = true. Proof. vm_compute. reflexivity. Qed.
(* what play_sound writes is none of the globals the invariant reads *)
Lemma sg_ok : forallb (fun id => negb (existsb (Pos.eqb id) [object_list_processor._gObjectPool; mario._gMarioState; level_update._gMarioStates; memory._gGfxPoolEnd]))
  (audio_external._sSoundRequests :: SndXc.ps_globals) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kid_sp : NativeSpawn.kidf behavior_data._bhvSparkleSpawn = true. Proof. vm_compute. reflexivity. Qed.
Lemma tab_sp : exists s, v_s s = behavior_data._bhvSparkleSpawn /\ In s vm_tab.
Proof. destruct (SpawnerTurn.at0_get behavior_data._bhvSparkleSpawn vm_tab ltac:(vm_compute; reflexivity)) as (s & E & I). exists s. split; [ rewrite E; reflexivity | exact I ]. Qed.
Lemma ncf_sp : behavior_data._bhvSparkleSpawn <> ObjWorld.COINFS. Proof. intros E. vm_compute in E. discriminate E. Qed.
Section W.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Section SLOT.
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (ls : list nat) (hd : val).
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 (SinkPick.pick WK) ls hd).
Variables bmp bpe bg : block.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hpe : Genv.find_symbol G memory._gGfxPoolEnd = Some bpe.
Hypothesis Hgp : Genv.find_symbol G buffers._gGfxPools = Some bg.
Notation V := (BhvStep.vmc G bcc pool oo).
Notation WI := (WalkTurn.WI lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).
Notation WT X := (X lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk0 bmp bpe bg Hmp Hpe Hgp).
Notation nat_ok := (WalkTurn.nat_ok lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).

Lemma vm_c : forall m ch d v m1 st, In st vm_tab -> 0 <= d -> d + size_chunk ch <= 460 \/ 504 <= d -> Mem.store ch m pool (oo + d) v = Some m1 -> V m st -> V m1 st.
Proof using Hp Hcc.
  intros m ch d v m1 st It D0 Hd S ((b & Sb & Lc) & Li & Lk). pose proof (PollKeep.vm_depth st It) as Dp.
  split; [ exists b; split; [ exact Sb | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (SinkTurn.Nbp lp pool bcc Hp Hcc)); exact Lc ] | split ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; unfold ObjWorld.O_SIDX; cbn [size_chunk]; lia). exact Li.
  - intros n f E. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite E; discriminate)) as Ln.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; unfold ObjWorld.O_STK, BhvStep.OW.O_STK; cbn [size_chunk]; lia). exact (Lk n f E).
Qed.
Lemma dw_c : forall m ch d v m1, DW m -> NativeRun.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v -> Mem.store ch m pool (oo + d) v = Some m1 -> DW m1.
Proof using All.
  exact (DwCell.dw_cell lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc k0 Hco Hp Hcc Hk0 _ nk gn (WalkTurn.f_ld) ncf ls hd).
Qed.
(* a number in a cell nothing here reads *)
Lemma wi_c : forall st m ch d v m1, In st vm_tab -> WI st m -> okw d (size_chunk ch) = true -> NativeBulk.nptr ch v -> Mem.store ch m pool (oo + d) v = Some m1 -> WI st m1.
Proof using All.
  intros st m ch d v m1 It (I & Vm) Ok Nv S. unfold okw in Ok. apply andb_prop in Ok as (Ok & F). pose proof (proj1 (forallb_forall _ _) F) as F1.
  destruct (NativeRun.okd_ok _ _ Ok) as (D1 & _ & _ & D4). split; [ | exact (vm_c m ch d v m1 st It D1 D4 S Vm) ].
  refine (WT WalkTurn.ist_s 0 m m1 (dw_c m ch d v m1 (proj1 I) Ok Nv S) _ _ I).
  - exact (WT WalkTurn.g_st m _ _ _ _ S).
  - refine (WalkTurn.same_st pool k0 m ch d v m1 S _). intros x Ix.
    assert (Q : (d + size_chunk ch <=? x) || (x + 4 <=? d) = true).
    { unfold WalkTurn.ocell in Ix. destruct Ix as [-> | [-> | [-> | ->]]];
        [ exact (F1 140 (or_introl eq_refl)) | exact (F1 164 (or_intror (or_introl eq_refl))) | exact (F1 176 (or_intror (or_intror (or_introl eq_refl)))) | exact (F1 228 (or_intror (or_intror (or_intror (or_introl eq_refl))))) ]. }
    apply orb_prop in Q as [Q | Q]; apply Z.leb_le in Q; lia.
Qed.
(* a finite speed or gravity *)
Lemma wi_f : forall st m d f m1, In st vm_tab -> WI st m -> d = 176 \/ d = 228 -> F32 f = true -> Mem.store Mfloat32 m pool (oo + d) (Vsingle f) = Some m1 -> WI st m1.
Proof using All.
  intros st m d f m1 It (I & Vm) Hd Ff S. pose proof I as (D & Gl & (fl & Lf & Bf) & (y & Ly & By) & (v & Lv & Fv) & (g & Lg & Fg)).
  assert (Ok : NativeRun.okd d (size_chunk Mfloat32) = true) by (destruct Hd as [-> | ->]; reflexivity).
  split; [ | refine (vm_c m _ d _ m1 st It _ _ S Vm); [ lia | cbn [size_chunk]; lia ] ].
  assert (O : forall ch a, size_chunk ch = 4 -> a + 4 <= d \/ d + 4 <= a -> Mem.load ch m1 pool (oo + a) = Mem.load ch m pool (oo + a)).
  { intros ch a Sz H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Sz. cbn [size_chunk]. lia. }
  pose proof (Mem.load_store_same _ _ _ _ _ _ S) as Sm. cbn [Val.load_result] in Sm.
  split; [ exact (dw_c m _ d _ m1 D Ok (fun P => Logic.I) S) | split; [ exact (WalkTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 (WT WalkTurn.g_st m _ _ _ _ S) Gl) | ] ].
  split; [ exists fl; split; [ rewrite O; [ exact Lf | reflexivity | lia ] | exact Bf ] | split; [ exists y; split; [ rewrite O; [ exact Ly | reflexivity | lia ] | exact By ] | ] ].
  destruct Hd as [-> | ->].
  - split; [ exists f; exact (conj Sm Ff) | exists g; split; [ rewrite O; [ exact Lg | reflexivity | lia ] | exact Fg ] ].
  - split; [ exists v; split; [ rewrite O; [ exact Lv | reflexivity | lia ] | exact Fv ] | exists f; exact (conj Sm Ff) ].
Qed.
Lemma wi_cu : forall st m, WI st m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Proof using Hk0. intros st m (I & _). exact (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 (SinkPick.pick WK) ls hd m (proj1 I)). Qed.
Lemma o1 : 0 <= oo. Proof using Hk0. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *. lia. Qed.
Lemma o2 : oo + 608 <= 4294967295. Proof using Hk0. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *. lia. Qed.
Lemma wi_i : forall st, In st vm_tab -> forall m a i m1, WI st m -> In a [156; 196; 276; 332] -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m1 -> WI st m1.
Proof using All.
  intros st It m a i m1 I Ia S. refine (wi_c st m Mint32 a (Vint i) m1 It I _ (fun P => Logic.I) S).
  cbn [In] in Ia. destruct Ia as [<- | [<- | [<- | [<- | []]]]]; reflexivity.
Qed.
Lemma wi_fl : forall st, In st vm_tab -> forall m a f m1, WI st m -> In a [176; 184; 228; 368; 372] -> F32 f = true -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m1 -> WI st m1.
Proof using All.
  intros st It m a f m1 I Ia Ff S. cbn [In] in Ia. destruct Ia as [<- | [<- | [<- | [<- | [<- | []]]]]].
  - exact (wi_f st m 176 f m1 It I (or_introl eq_refl) Ff S).
  - exact (wi_c st m Mfloat32 184 _ m1 It I eq_refl (fun P => Logic.I) S).
  - exact (wi_f st m 228 f m1 It I (or_intror eq_refl) Ff S).
  - exact (wi_c st m Mfloat32 368 _ m1 It I eq_refl (fun P => Logic.I) S).
  - exact (wi_c st m Mfloat32 372 _ m1 It I eq_refl (fun P => Logic.I) S).
Qed.
Theorem ini_ok : nat_ok obj_behaviors.f_bhv_1up_common_init.
Proof using All.
  intros st m t m1 vr It I Ev.
  exact (WalkRun.ini_run G (LidReal.Hcs lp H12) pool bco oo Hco o1 o2 (WI st) (wi_cu st) (wi_i st It) (wi_fl st It) m t m1 vr I Ev).
Qed.
Notation evf := (eval_funcall function_entry2 G).
Lemma sin_w : forall st m bs, WI st m -> Genv.find_symbol G mario._gSineTable = Some bs -> forall z v, Mem.load Mfloat32 m bs z = Some v -> exists f, v = Vsingle f /\ SurfFloat.fb 1 f.
Proof using All.
  intros st m bs (I & _) Sb z v L. destruct (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 (SinkPick.pick WK) ls hd m (proj1 I)) as (nb & g & _ & _ & ((_ & Ph & _) & _) & HR & Va).
  destruct (BuddyFit.sine_tab G g (FfWorld.lvl_w_tabs _ _ (BuddyFit.phi_lvl lp bm g Ph)) bs Sb) as (_ & Lk & _).
  rewrite (SinkTurn.ld_gm lp pool bcc k0 Hp Hcc g m nb _ bs HR Va Sb eq_refl eq_refl) in L. exact (Lk z v L).
Qed.
Lemma wi_h : forall st, In st vm_tab -> forall m a v m1, WI st m -> a = 2 \/ a = 116 -> Mem.store Mint16signed m pool (oo + a) v = Some m1 -> WI st m1.
Proof using All.
  intros st It m a v m1 I [-> | ->] S; [ exact (wi_c st m Mint16signed 2 v m1 It I eq_refl (fun P => Logic.I) S) | exact (wi_c st m Mint16signed 116 v m1 It I eq_refl (fun P => Logic.I) S) ].
Qed.
Definition spark_ok : Prop := forall st m b t m1 vr, In st vm_tab -> WI st m -> Genv.find_symbol G behavior_data._bhvSparkleSpawn = Some b ->
  evf m (Ctypes.Internal object_helpers.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint (Int.repr 0); Vptr b Ptrofs.zero] t m1 vr -> WI st m1.
Theorem spark_run : spark_ok.
Proof using All.
  intros st m b t m1 vr It (I & Vm) Sb Ev. pose proof I as (D & Gl & Ow).
  destruct (DwSpawn.so_frame lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 (SinkPick.pick WK) WalkTurn.sd_12 ls hd behavior_data._bhvSparkleSpawn b Sb kid_sp tab_sp ncf_sp m _ t m1 vr D Ev) as (Fo & Fg).
  destruct (DwSpawn.so_dw lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 (SinkPick.pick WK) WalkTurn.sd_12 ls hd behavior_data._bhvSparkleSpawn b Sb kid_sp tab_sp ncf_sp m st _ t m1 vr It D Vm Ev) as (D1 & V1).
  split; [ | exact V1 ]. refine (WT WalkTurn.ist_s 0%nat m m1 D1 _ _ I).
  - intros x Hx v L. rewrite <- L. destruct Hx as [-> | [-> | ->]]; [ exact (Fg _ _ _ _ Hmp eq_refl) | exact (Fg _ _ _ _ Hbm eq_refl) | exact (Fg _ _ _ _ Hpe eq_refl) ].
  - intros ch x Ix Sz. unfold WalkTurn.ocell in Ix. apply Fo; rewrite ?Sz; unfold ObjWorld.OSZ; lia.
Qed.
(* the loop's four other callees *)
Definition step_ok : Prop := forall st m t m1 vr, In st vm_tab -> WI st m -> evf m (Ctypes.Internal obj_behaviors.f_object_step) [] t m1 vr -> WI st m1.
Definition snd_ok : Prop := forall st m i b t m1 vr, In st vm_tab -> WI st m -> Genv.find_symbol G obj_behaviors._gGlobalSoundSource = Some b ->
  evf m (Ctypes.Internal audio_external.f_play_sound) [Vint i; Vptr b Ptrofs.zero] t m1 vr -> WI st m1.
Definition int_ok : Prop := forall st m t m1 vr, In st vm_tab -> WI st m -> evf m (Ctypes.Internal obj_behaviors.f_bhv_1up_interact) [] t m1 vr -> WI st m1.
Definition vis_ok : Prop := forall st m d t m1 vr, In st vm_tab -> WI st m -> evf m (Ctypes.Internal obj_behaviors.f_set_object_visibility) [Vptr pool (Ptrofs.repr oo); d] t m1 vr -> WI st m1.
Theorem step_run : step_ok.
Proof using All.
  intros st m t m1 vr It (I & Vm) Ev. pose proof I as (D & (En & Gp) & (fl & Lf & Bf) & (y & Ly & By) & (v & Lv & Fv) & (g & Lg & Fg)). pose proof Vm as ((bs & Sb & Lc) & Li & Lk).
  destruct (BuddyFit.sym_ex lp obj_behaviors.prog obj_behaviors._sObjFloor (linked12_LO_obj_behaviors lp H12) ltac:(vm_compute; reflexivity)) as (bf & Hbf).
  destruct (StepDW.dw_step lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 WK (SinkPick.pick WK) WalkTurn.f_st (WalkTurn.sd_ex lp H12) WalkTurn.f_pw WalkTurn.f_pd WalkTurn.f_lw WalkTurn.f_ld
    WalkTurn.f_12 WalkTurn.f_pb WalkTurn.f_nk WalkTurn.f_nf ls hd bmp bpe bg Hmp Hpe Hgp _ bf Hbf m y v g t m1 vr (conj D (conj En (conj Gp Lc))) Ly Lv Lg By Fv Fg Ev) as ((D1 & E1 & G1 & Lc1) & K & y1 & v1 & Ly1 & Lv1 & By1 & Fv1).
  assert (O : forall ch a, 140 <= a /\ a + size_chunk ch <= 160 \/ 204 <= a -> Mem.load ch m1 pool (oo + a) = Mem.load ch m pool (oo + a)).
  { intros ch a Ha. apply K. intros i Hi R. unfold MoveStep.rgs in R. lia. }
  split.
  - split; [ exact D1 | split; [ exact (conj E1 G1) | split; [ | split; [ | split ] ] ] ].
    + exists fl. split; [ rewrite (O Mint32 140) by (cbn [size_chunk]; lia); exact Lf | exact Bf ].
    + exists y1. exact (conj Ly1 By1).
    + exists v1. exact (conj Lv1 Fv1).
    + exists g. split; [ rewrite (O Mfloat32 228) by lia; exact Lg | exact Fg ].
  - split; [ exists bs; exact (conj Sb Lc1) | split ].
    + rewrite <- Li. apply O. unfold ObjWorld.O_SIDX. lia.
    + intros n f E. pose proof (Lk n f E) as Q. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite E; discriminate)) as Ln.
      rewrite <- !Z.add_assoc in Q |- *. rewrite O; [ exact Q | unfold BhvStep.OW.O_STK, ObjWorld.O_STK; lia ].
Qed.
Notation sd := {| v_s := SinkPick.pick WK; v_i := 0%nat; v_k := [] |}.
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Section SJ.
Variable st : vst.
Hypothesis Tst : exists s, s = st /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Variable nb : block.
Notation JSg := (CoinStep.JSg lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS st).
Definition J (m : mem) : Prop := (exists g, JSg g m) /\ WalkTurn.GLB bm bmp bpe bg m /\ WalkTurn.OWN pool k0 m.
Lemma xs_n : forall g, XS g -> StepFree.nr9 G g. Proof using Type. intros g X. exact (proj1 (proj2 X)). Qed.
Notation gsv := (NvTab.gsv_safe lp SafeB Hsyms).
Lemma gs_s : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
Proof using Hsyms. intros x b Hx Hs. exact (gsv x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs). Qed.
Notation UP X := (X lp ClearKeep.pf_off H12 bm Hbm bc oc0 SafeB Hbc Hoc0 (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) gsv gs_s Hsyms (NativeObj.HSafeB_snd lp SafeB Hsyms)
  bco pool bcc k0 Hco Hp Hcc Hk0 sd nb XS WalkTurn.f_st (ObjStep.xn_spawn lp bm bc oc0 SafeB _ (ObjStep.xr_spawn lp bm bc oc0 SafeB ls) pool hd k0 Hp Hk0) (SinkTurn.xs_r lp bm pool k0 Hp Hk0 ls hd)
  (fun g g1 HP HP1 R _ _ F X0 => SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd g g1 HP HP1 R F X0) xs_n st Tst sd_free).
Lemma j_cu : forall m, J m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Proof using Type. intros m ((g & _ & Hc & _) & _). exact Hc. Qed.
Lemma j_own : forall m d v m1, J m -> d = 2 \/ d = 116 -> Mem.store Mint16signed m pool (oo + d) v = Some m1 -> J m1.
Proof using All.
  intros m d v m1 (A & B & C) Hd S. split; [ exact (UP (@UpNat.u_own) m d v m1 A Hd S) | split ].
  - exact (WalkTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 (WT WalkTurn.g_st m _ _ _ _ S) B).
  - refine (WalkTurn.own_s pool k0 m m1 (WalkTurn.same_st pool k0 m _ d v m1 S _) C). intros x Ix. unfold WalkTurn.ocell in Ix. cbn [size_chunk]. lia.
Qed.
Lemma j_lives : forall m i m1, J m -> Mem.store Mint8signed m bm 173 (Vint i) = Some m1 -> J m1.
Proof using All.
  intros m i m1 (A & B & C) S. split; [ exact (UP (@UpNat.u_lives) m i m1 A S) | split ].
  - refine (WalkTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 _ B). intros b _ v L. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | right; left ]. destruct (Pos.eqb b bm); cbn [size_chunk]; lia.
  - refine (WalkTurn.own_s pool k0 m m1 _ C). intros ch a _ _. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (SinkTurn.ne lp _ _ _ _ Hp Hbm eq_refl).
Qed.
Lemma j_snd : forall m ch b z v m1, J m -> CoinMid.snd_ok lp SndXc.ps_globals audio_external._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> J m1.
Proof using All.
  intros m ch b z v m1 (A & B & C) Ok S.
  assert (Hs : exists id, In id (audio_external._sSoundRequests :: SndXc.ps_globals) /\ Genv.find_symbol G id = Some b).
  { destruct Ok as [((id & I & Hs) & _) | (Hs & _)]; [ exists id; exact (conj (or_intror I) Hs) | exists audio_external._sSoundRequests; exact (conj (or_introl eq_refl) Hs) ]. }
  destruct Hs as (id & I & Hs). pose proof (proj1 (forallb_forall _ _) sg_ok id I) as N. cbv beta in N. apply negb_true_iff in N. cbn [existsb] in N.
  apply orb_false_elim in N as (N1 & N). apply orb_false_elim in N as (N2 & N). apply orb_false_elim in N as (N3 & N). apply orb_false_elim in N as (N4 & _).
  pose proof (SinkTurn.ne lp _ _ _ _ Hs Hp N1) as M1. pose proof (SinkTurn.ne lp _ _ _ _ Hs Hmp N2) as M2. pose proof (SinkTurn.ne lp _ _ _ _ Hs Hbm N3) as M3. pose proof (SinkTurn.ne lp _ _ _ _ Hs Hpe N4) as M4.
  split; [ exact (UP (@UpNat.u_snd) m ch b z v m1 A Ok S) | split ].
  - refine (WalkTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 _ B). intros x Hx w L. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left ].
    destruct Hx as [-> | [-> | ->]]; [ exact (not_eq_sym M2) | exact (not_eq_sym M3) | exact (not_eq_sym M4) ].
  - refine (WalkTurn.own_s pool k0 m m1 _ C). intros ch1 a _ _. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (not_eq_sym M1).
Qed.
Lemma j_low : forall m m1, J m -> Mem.unchanged_on (fun b _ => Plt b nb) m m1 -> J m1.
Proof using All.
  intros m m1 (A & B & C) U. pose proof A as (g & HJ).
  assert (K : forall id x ch z, Genv.find_symbol G id = Some x -> Mem.load ch m1 x z = Mem.load ch m x z).
  { intros id x ch z Hs. pose proof (CoinStep.vsg lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS st g m id x HJ Hs) as Vg. destruct HJ as (L1 & _ & _ & _ & L2 & _).
    pose proof (Plt_Ple_trans _ _ _ Vg L2) as Vn. exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Plt_Ple_trans _ _ _ Vn L1) (fun _ _ => Vn)). }
  split; [ exact (UP (@UpNat.u_low) m m1 A U) | split ].
  - refine (WalkTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 _ B). intros b Hb v L. rewrite <- L. destruct Hb as [-> | [-> | ->]]; [ exact (K _ _ _ _ Hmp) | exact (K _ _ _ _ Hbm) | exact (K _ _ _ _ Hpe) ].
  - refine (WalkTurn.own_s pool k0 m m1 _ C). intros ch a _ _. exact (K _ _ _ _ Hp).
Qed.
Lemma j_int : forall m t m1 vr, J m -> evf m (Ctypes.Internal obj_behaviors.f_bhv_1up_interact) [] t m1 vr -> J m1.
Proof using All.
  refine (UpNat.int_run lp H12 bco pool bm oo Hco (conj o1 o2) J (fun b => Ple nb b) j_cu (fun m gb b o Jm => UP (@UpNat.u_ms) m gb b o (proj1 Jm)) j_snd j_own j_lives _ _).
  - intros m lo hi m1 b HJ A. split; [ exact (j_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A)) | ].
    rewrite (Mem.alloc_result _ _ _ _ _ A). destruct HJ as ((g & Hn & _) & _). exact Hn.
  - intros m b lo hi m1 HJ Hb F. apply (j_low m m1 HJ). apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros o _ H. unfold Plt, Ple in *. lia.
Qed.
Lemma j_vis : forall m d t m1 vr, J m -> evf m (Ctypes.Internal obj_behaviors.f_set_object_visibility) [Vptr pool (Ptrofs.repr oo); d] t m1 vr -> J m1.
Proof using All.
  refine (UpNat.vis_run lp H12 bco pool bm oo Hco (conj o1 o2) J (fun b => Ple nb b) j_cu (fun m gb b o Jm => UP (@UpNat.u_ms) m gb b o (proj1 Jm)) j_snd j_own j_lives _ _).
  - intros m lo hi m1 b HJ A. split; [ exact (j_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A)) | ].
    rewrite (Mem.alloc_result _ _ _ _ _ A). destruct HJ as ((g & Hn & _) & _). exact Hn.
  - intros m b lo hi m1 HJ Hb F. apply (j_low m m1 HJ). apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros o _ H. unfold Plt, Ple in *. lia.
Qed.
End SJ.
Lemma wi_j : forall st m, WI st m -> exists nb, J st nb m.
Proof using All.
  intros st m ((D & Gl & Ow) & Vm). destruct (WT WalkTurn.dw_js m st D Vm) as (nb & Js). exists nb. exact (conj (proj1 (CoinStep.js_g lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS st m) Js) (conj Gl Ow)).
Qed.
Lemma j_wi : forall st nb m, J st nb m -> WI st m.
Proof using All.
  intros st nb m (Js & Gl & Ow). destruct (WT WalkTurn.js_dw nb m st (proj2 (CoinStep.js_g lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS st m) Js)) as (D & Vm). exact (conj (conj D (conj Gl Ow)) Vm).
Qed.
Lemma tst : forall st, In st vm_tab -> exists s, s = st /\ In s vm_tab. Proof using Type. intros st I. exists st. exact (conj eq_refl I). Qed.
Theorem int_kp : int_ok.
Proof using All. intros st m t m1 vr It I Ev. destruct (wi_j st m I) as (nb & Jm). exact (j_wi st nb m1 (j_int st (tst st It) nb m t m1 vr Jm Ev)). Qed.
Theorem vis_kp : vis_ok.
Proof using All. intros st m d t m1 vr It I Ev. destruct (wi_j st m I) as (nb & Jm). exact (j_wi st nb m1 (j_vis st (tst st It) nb m d t m1 vr Jm Ev)). Qed.
Theorem snd_kp : snd_ok.
Proof using All.
  intros st m i b t m1 vr It I Sb Ev. destruct (wi_j st m I) as (nb & Jm).
  exact (j_wi st nb m1 (CoinRun.snd_run lp H12 (J st nb) (j_snd st (tst st It) nb) m (Vint i) b _ t m1 vr Jm (fun P => Logic.I) (ex_intro _ _ Sb) Ev)).
Qed.
Theorem lop_ok : nat_ok obj_behaviors.f_bhv_1up_walking_loop.
Proof using All.
  intros st m t m1 vr It I Ev.
  destruct (BuddyFit.sym_ex lp mario.prog mario._gSineTable (linked12_LO_mario lp H12) ltac:(vm_compute; reflexivity)) as (bs & Sb).
  pose proof (linked12_LO_obj_behaviors lp H12) as LO. pose proof (linked12_LO_object_helpers lp H12) as LH.
  exact (WalkLoop.loop_run G (LidReal.Hcs lp H12) pool bco bs oo Hco Sb o1 o2 (WI st) (wi_cu st) (fun m => fun J => sin_w st m bs J Sb) (wi_i st It) (wi_fl st It) (wi_h st It)
    (LidReal.is_fn_of lp _ _ _ LO dm_step) (LidReal.is_fn_of lp _ _ _ LH LidReal.dm_so) (LidReal.is_fn_of lp _ _ _ (linked12_LO_audio_external lp H12) CoinRun.dm_ps)
    (LidReal.is_fn_of lp _ _ _ LO UpNat.dm_upi) (LidReal.is_fn_of lp _ _ _ LO UpNat.dm_vis) (LidReal.is_fn_of lp _ _ _ LO dm_air)
    (LidReal.is_fn_of lp _ _ _ LH dm_tan) (LidReal.is_fn_of lp _ _ _ LO dm_fli)
    (fun m t m1 vr => step_run st m t m1 vr It) (fun m b t m1 vr => spark_run st m b t m1 vr It) (fun m i b t m1 vr => snd_kp st m i b t m1 vr It) (fun m t m1 vr => int_kp st m t m1 vr It)
    (fun m d t m1 vr => vis_kp st m d t m1 vr It) m t m1 vr I Ev).
Qed.
End SLOT.
Lemma la_ex : exists la, Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Proof using H12. exact (BuddyFit.sym_ex lp object_list_processor.prog object_list_processor._gObjectListArray (ObjPhase.LO_olp lp H12) ltac:(vm_compute; reflexivity)). Qed.
Theorem ini_all : WalkTurn.nat_all lp bm bc oc0 SafeB obj_behaviors.f_bhv_1up_common_init.
Proof using All.
  intros pool bco bcc k0 ls hd bmp bpe bg Hp Hco Hcc Hk Hmp Hpe Hgp. destruct la_ex as (la & Hl). exact (ini_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
Qed.
Theorem lop_all : WalkTurn.nat_all lp bm bc oc0 SafeB obj_behaviors.f_bhv_1up_walking_loop.
Proof using All.
  intros pool bco bcc k0 ls hd bmp bpe bg Hp Hco Hcc Hk Hmp Hpe Hgp. destruct la_ex as (la & Hl). exact (lop_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
Qed.
Theorem walk_turn : WalkTurn.y_fin lp bm bc oc0 SafeB -> TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All. exact (WalkTurn.walk_turn_nt lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq ini_all lop_all). Qed.
End W.
