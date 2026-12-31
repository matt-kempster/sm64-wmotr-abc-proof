(* CapSet.v -- cap_set_hitbox keeps the wing cap's turn invariant, so bhvWingCap's turn follows from y_fin alone. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_helpers math_util mario audio_external object_list_processor behavior_script level_update behavior_data memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal MarioModel.MathGeomGated.
From SM64.Proofs Require Import HeightInvariant WMotRWorld NoAImpliesNoFlyLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BhvVM FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLists ObjLoop ObjPhase ClearKeep FpuFloor FpWalk BuddyFit BuddyCalls LidReal CoinRun NativeRun NativeBulk TrigNat ObjAlloc NonTerWalk TurnRow UpNat WalkLoop UpTurn UpKit CapLoop CapUp CapHit DwType DwCell FreeHole SinkTurn SinkPick TabDef Tabs ObjFlags.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Notation dmo id f := ((prog_defmap (Ctypes.program_of_program OB.prog)) ! id = Some (Gfun (Ctypes.Internal f))) (only parsing).
Lemma dm_hit : (prog_defmap (Ctypes.program_of_program OH.prog)) ! OB._obj_set_hitbox = Some (Gfun (Ctypes.Internal OH.f_obj_set_hitbox)). Proof. vm_compute. reflexivity. Qed.
Lemma ty_cap : FreeHole.ty_new (Int.repr 32).
Proof. unfold FreeHole.ty_new. split; [ vm_compute; tauto | split; [ | split ]; intros E; vm_compute in E; discriminate E ]. Qed.
Lemma tab_cap : In (OB._sCapHitbox, gvar_init OB.v_sCapHitbox) TabDef.tini_tab.
Proof. unfold TabDef.tini_tab. cbn [In]. tauto. Qed.
Lemma bit30 : Int.and (Int.shl (Int.repr 1) (Int.repr 30)) (ObjWorld.msk behavior_data._bhvWingCap) = Int.zero. Proof. vm_compute. reflexivity. Qed.
Notation WK := behavior_data._bhvWingCap.
Notation NT := [(OB._bhv_wing_cap_init, OB.f_bhv_wing_cap_init); (OB._bhv_wing_vanish_cap_loop, OB.f_bhv_wing_vanish_cap_loop)].
Notation cap_in := CapUp.cap_in.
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
Variables bmp bpe bg : block.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hpe : Genv.find_symbol G memory._gGfxPoolEnd = Some bpe.
Hypothesis Hgp : Genv.find_symbol G buffers._gGfxPools = Some bg.
Notation WI := (UpTurn.WI WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).
Notation nat_ok := (UpTurn.nat_ok WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd bmp bpe bg).
Notation K X := (X WK NT cap_in lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk0 bmp bpe bg Hmp Hpe Hgp).
Let O1 : 0 <= oo := UpKit.o1 k0 Hk0.
Let O2 : oo + 608 <= 4294967295 := UpKit.o2 k0 Hk0.
Lemma s_ty : forall st m m1, In st vm_tab -> WI st m -> Mem.store Mint32 m pool (oo + 304) (Vint (Int.repr 32)) = Some m1 -> WI st m1.
Proof using All.
  intros st m m1 It (I & Vm) S. split; [ | refine (UpKit.vm_c lp pool bcc Hp Hcc k0 m Mint32 304 _ m1 st It _ _ S Vm); [ lia | left; cbn [size_chunk]; lia ] ].
  refine (K UpTurn.ist_s 0%nat m m1 _ (K UpTurn.g_st m _ _ _ _ S) (UpTurn.same_st pool k0 m Mint32 304 _ m1 S _) I).
  - exact (DwType.dw_ty lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc k0 Hco Hp Hcc Hk0 _ (UpTurn.sd_free WK NT cap_in) ls hd m _ m1 (proj1 I) ty_cap S).
  - unfold UpTurn.ocell. cbn [size_chunk]. intros a Ia. lia.
Qed.
Lemma s_or : forall st m f m1, In st vm_tab -> WI st m -> Mem.load Mint32 m pool (oo + 140) = Some (Vint f) ->
  Mem.store Mint32 m pool (oo + 140) (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))) = Some m1 -> WI st m1.
Proof using All.
  intros st m f m1 It (I & Vm) L S. split; [ | refine (UpKit.vm_c lp pool bcc Hp Hcc k0 m Mint32 140 _ m1 st It _ _ S Vm); [ lia | left; cbn [size_chunk]; lia ] ].
  pose proof I as (D & Gl & (f0 & Lf & Bf) & (y & Ly & By) & (v & Lv & Bv) & (g & Lg & Bg)). rewrite L in Lf. injection Lf as <-.
  assert (O : forall a w, 144 <= a -> Mem.load Mfloat32 m pool (oo + a) = Some w -> Mem.load Mfloat32 m1 pool (oo + a) = Some w)
    by (intros a w Ha Lw; rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; cbn [size_chunk]; lia); exact Lw).
  split; [ exact (K UpKit.dw_c m Mint32 140 (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))) m1 D eq_refl (fun P => Logic.I) S) | split; [ exact (UpTurn.glb_s lp bm Hbm bmp bpe bg Hmp Hpe m m1 (K UpTurn.g_st m _ _ _ _ S) Gl) | ] ].
  split; [ | split; [ | split ] ].
  - eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (ObjFlags.flg_or _ _ _ Bf bit30) ].
  - exists y. exact (conj (O 164 _ ltac:(lia) Ly) By).
  - exists v. exact (conj (O 176 _ ltac:(lia) Lv) Bv).
  - exists g. exact (conj (O 228 _ ltac:(lia) Lg) Bg).
Qed.
Lemma l_ty : forall st m bh, WI st m -> Genv.find_symbol G OB._sCapHitbox = Some bh -> Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 32)).
Proof using All.
  intros st m bh (I & _) Sb. destruct (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 (SinkPick.pick WK) ls hd m (proj1 I)) as (nb & g & _ & _ & ((_ & Ph & _) & _) & HR & Va).
  rewrite (SinkTurn.ld_gm lp pool bcc k0 Hp Hcc g m nb _ bh HR Va Sb eq_refl eq_refl).
  destruct (Tabs.read_cell G g (FfWorld.lvl_w_tabs _ _ (BuddyFit.phi_lvl lp bm g Ph)) _ _ bh 0 (Init_int32 (Int.repr 32)) tab_cap Sb ltac:(left; reflexivity)) as (v & L & ->). exact L.
Qed.
Theorem set_ok : nat_ok OB.f_cap_set_hitbox.
Proof using All.
  intros st m t m1 vr It I Ev. pose proof (linked12_LO_obj_behaviors lp H12) as LO. pose proof (linked12_LO_object_helpers lp H12) as LH. pose proof (LidReal.Hcs lp H12) as Hce.
  destruct (linkorder_resolves_symbol lp OB.prog OB._sCapHitbox (Gvar OB.v_sCapHitbox) LO ltac:(vm_compute; reflexivity)) as (bh & Hbh).
  pose proof (LidReal.is_fn_of lp _ _ _ LH CapUp.dm_tan) as Ftan. pose proof (LidReal.is_fn_of lp _ _ _ LH dm_hit) as Fhit.
  assert (Wc : forall m, WI st m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (UpKit.wi_cu WK lp bm bc oc0 SafeB pool bco bcc k0 ls hd Hk0 bmp bpe bg st).
  assert (Ci : forall m a i m1, WI st m -> CapLoop.icell a = true -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m1 -> WI st m1)
    by exact (CapUp.c_i lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk0 bmp bpe bg Hmp Hpe Hgp st It).
  refine (CapHit.set_run G Hce (ObjAlloc.cenv_of lp _ LH) pool bco bh oo (Int.repr 32) Hco Hbh O1 O2 (WI st) Wc _ _ _ _ _ _ _ _ Ftan Fhit _ m t m1 vr I Ev).
  - exact (fun m J => l_ty st m bh J Hbh).
  - intros m2 ((_ & _ & (f & Lf & _) & _) & _). exists f. exact Lf.
  - exact (fun m f m1 J => s_or st m f m1 It J).
  - exact (fun m m1 J => s_ty st m m1 It J).
  - intros m2 a v m3 J Ha N S. refine (K UpKit.wi_c st m2 Mint32 a v m3 It J _ _ S).
    + destruct Ha as [-> | [-> | ->]]; reflexivity.
    + intros P. destruct v; try exact Logic.I. destruct (N _ _ eq_refl).
  - intros m2 a f m3 J Ha S. refine (K UpKit.wi_c st m2 Mfloat32 a _ m3 It J _ (fun P => Logic.I) S).
    destruct Ha as [-> | [-> | [-> | [-> | ->]]]]; reflexivity.
  - exact (fun m v m1 J S => K UpKit.wi_h st It m 116 v m1 J (or_intror eq_refl) S).
  - exact (fun m i m1 J S => Ci m 308 i m1 J eq_refl S).
  - exact (CapLoop.tan_run G Hce pool bco oo Hco O1 O2 (WI st) Wc Ci).
Qed.
End SLOT.
Theorem set_all : UpTurn.nat_all WK lp bm bc oc0 SafeB OB.f_cap_set_hitbox.
Proof using All.
  intros pool bco bcc k0 ls hd bmp bpe bg Hp Hco Hcc Hk Hmp Hpe Hgp. destruct (UpKit.la_ex lp H12) as (la & Hl).
  exact (set_ok pool la bco bcc Hp Hl Hco Hcc k0 ls hd Hk bmp bpe bg Hmp Hpe Hgp).
Qed.
Theorem wing_turn : UpTurn.y_fin WK lp bm bc oc0 SafeB ->
  TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' -> @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All. exact (CapUp.cap_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq set_all). Qed.
End W.
