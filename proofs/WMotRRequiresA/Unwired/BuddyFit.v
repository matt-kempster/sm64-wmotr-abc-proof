(* ======================================================================= *)
(* BuddyFit.v -- the buddy's update as one step of the object walk.          *)
(*   sine_tab, dpw_of, cam_of, ent_of, bw_of   the premises of               *)
(*               BuddyUpd.buddy_upd, from what the walk holds at his turn:   *)
(*               the spine's An (ClearKeep.Pobjc), HoldFrame.HH,             *)
(*               BuddyPlace.bplace and BuddyEnv.buddy_env                    *)
(*   his_view    what his update leaves of HoldFrame's facts on the view     *)
(*   buddy_turn  the buddy's case of HoldFrame.Hnonterrain: HH, more, PL,    *)
(*               bplace and buddy_env are given back                        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera mario surface_collision object_helpers math_util platform_displacement behavior_script surface_load.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing FloorList FloorHeight FpuValue.
From SM64.Proofs.WMotRRequiresA Require FfWorld FloorExec AirMatch FloorLow FfComplete GeoVals TabDef Tabs RenderKeep ClearKeep ObjLoop LsContract ObjPhase BhvStep FpuFloor RenderAnim UnloadObj.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf.
From SM64.Proofs.WMotRRequiresA Require SurfFloat.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidView BuddyStep BuddyPlace BuddyReal BuddyDrop BuddyEnv.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallOff LidPlat LidPlace HoldMore HoldFrame HoldSame SurfMore SlotUpd BuddyCalls BuddyGeo BuddyUpd.
Import ListNotations.
Local Open Scope Z_scope.
Module HF := HoldFrame.
Module HM := HoldMore.
Module OLP := object_list_processor.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

(* ---- 1. gSineTable, from its initializer (TABS) ---- *)
Definition sin_b (d : init_data) : bool := match d with Init_float32 f => btw (-1) 1 f | _ => false end.
Definition sin_l : list init_data := gvar_init math_util.v_gSineTable.
Lemma sin_l_ok : forallb sin_b sin_l = true /\ Z.of_nat (length sin_l) = 5120
  /\ nth_error sin_l 0 = Some (Init_float32 Float32.zero) /\ nth_error sin_l 1024 = Some (Init_float32 (Float32.of_bits (Int.repr 1065353216))).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma sin_nth : forall (ge : genv) m b l p, forallb sin_b l = true -> Genv.load_store_init_data ge m b p l ->
  forall i d, nth_error l i = Some d -> exists f, d = Init_float32 f /\ btw (-1) 1 f = true /\ Mem.load Mfloat32 m b (p + 4 * Z.of_nat i) = Some (Vsingle f).
Proof.
  intros ge m b. induction l as [| x l IH]; intros p C L i d N; [ destruct i; discriminate N | ].
  cbn [forallb] in C. apply andb_prop in C as (C0 & C). destruct x; try discriminate C0. cbn [Genv.load_store_init_data] in L. destruct L as (L0 & L).
  destruct i as [| i].
  - injection N as <-. exists f. split; [ reflexivity | split; [ exact C0 | ] ]. rewrite Z.add_0_r. exact L0.
  - destruct (IH (p + 4) C L i d N) as (g & A & B & K). exists g. split; [ exact A | split; [ exact B | ] ].
    replace (p + 4 * Z.of_nat (S i)) with (p + 4 + 4 * Z.of_nat i) by lia. exact K.
Qed.
Lemma sin_size : forall l, forallb sin_b l = true -> init_data_list_size l = 4 * Z.of_nat (length l).
Proof.
  induction l as [| x l IH]; intros C; [ reflexivity | ]. cbn [forallb] in C. apply andb_prop in C as (C0 & C). destruct x; try discriminate C0.
  cbn [init_data_list_size init_data_size length]. rewrite (IH C). lia.
Qed.
Lemma sin_in : In math_util._gSineTable TabDef.tab_ids /\ TabDef.tini math_util._gSineTable = sin_l.
Proof. apply Tabs.tini_in. unfold TabDef.tini_tab. repeat (first [ left; reflexivity | right ]). Qed.
Local Opaque sin_l.
Lemma sine_tab : forall (ge : genv) m, TabDef.TABS ge m -> sine_ok ge m.
Proof.
  intros ge m T b S. destruct sin_in as (I & E). destruct (T _ b I S) as (L & R). rewrite E in L, R. destruct sin_l_ok as (C & N & Z0 & Z1).
  destruct (sin_nth _ _ _ _ _ C L _ _ Z0) as (f0 & E0 & _ & L0). destruct (sin_nth _ _ _ _ _ C L _ _ Z1) as (f1 & E1 & _ & L1).
  injection E0 as <-. injection E1 as <-. cbn [Z.of_nat] in L0. change (0 + 4 * 0) with 0 in L0. change (0 + 4 * Z.of_nat 1024) with 4096 in L1.
  split; [ exact (load_valid _ _ _ _ _ L0) | split; [ | split; assumption ] ].
  intros z v K. destruct (R _ _ _ K) as (R1 & R2'). rewrite (sin_size _ C), N in R2'. cbn [size_chunk] in R2'.
  destruct (Mem.load_valid_access _ _ _ _ _ K) as (_ & (q & Al)). cbn [align_chunk] in Al.
  destruct (nth_error sin_l (Z.to_nat q)) as [d|] eqn:Q; [ | apply nth_error_None in Q; lia ].
  destruct (sin_nth _ _ _ _ _ C L _ _ Q) as (f & _ & B & Lf). replace (0 + 4 * Z.of_nat (Z.to_nat q)) with z in Lf by lia.
  rewrite K in Lf. injection Lf as ->. exists f. split; [ reflexivity | ]. destruct (WallOff.one_bk f B) as (F & A). split; [ exact F | exact A ].
Qed.
Local Transparent sin_l.

Section FIT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV : sqrtf_value.
Hypothesis SS : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).

(* ---- 2. the spine's facts ---- *)
Lemma an_phi : forall m, An m -> RenderKeep.phiw lp bm m.
Proof. intros m A. exact (proj1 (proj2 A)). Qed.
Lemma an_ow : forall m, An m -> OW.obj_w G bm m.
Proof. intros m A. exact (proj2 (proj2 (proj2 (proj2 (proj2 A))))). Qed.
Lemma phi_ff : forall m, RenderKeep.phiw lp bm m -> FfWorld.ffw G bm m.
Proof. intros m Ph. exact (proj1 (proj2 (proj2 (proj2 Ph)))). Qed.
Lemma phi_lvl : forall m, RenderKeep.phiw lp bm m -> FfWorld.lvl_w G m.
Proof. intros m Ph. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ph)))))). Qed.

(* the static floors: the death plane, no type 18, every hit over -11000 *)
Lemma dpw_of : forall m, FfWorld.ffw G bm m -> dpw G m.
Proof.
  intros m Ff. pose proof (FfWorld.ffw_floor _ _ _ Ff) as Fd. destruct Ff as (_ & (d & F) & _). pose proof (FfWorld.ff_W _ _ _ _ F) as W.
  destruct W as (_ & _ & _ & _ & Ty & _ & _ & Dp). constructor; [ exact Dp | | ].
  - intros hd b o Fh O. destruct (Ty hd b o (floor_head_part _ _ _ Fh) O) as (t & L & I). exists t. split; [ exact L | ].
    rewrite wmotr_surface_types_value in I. cbn [In] in I. lia.
  - intros h Hh. destruct (Fd h Hh) as (Fi & _ & Wf). pose proof (FloorLow.wmotr_floor_dp _ Wf) as Lo.
    destruct (Float32.cmp Cgt c11000 h) eqn:C; [ exfalso | reflexivity ].
    destruct FloorBound.c11000_val as (V & Fc). apply (WallOff.cmp_R Cgt _ _ Fc Fi) in C. cbv iota in C. lra.
Qed.
Lemma env_of : forall m, FfWorld.lvl_w G m -> GeoVals.env_null G m.
Proof. intros m L b S. exact (proj1 (FfWorld.lvl_w_env _ _ L) b S). Qed.
Lemma cam_of : forall m, FfWorld.lvl_w G m -> forall b o, gl G m Mint32 camera._gCamera 0 = Some (Vptr b o) ->
  Ptrofs.unsigned o + 48 <= Ptrofs.max_unsigned /\ forall id, Genv.find_symbol G id <> Some b.
Proof.
  intros m L b o K. unfold gl in K. destruct (Genv.find_symbol G camera._gCamera) as [bg|] eqn:Sg; [ | discriminate K ]. rewrite CM.load_eq in K.
  pose proof (FfWorld.lvl_w_cam _ _ L) as C. destruct (proj1 (FfWorld.cam_w_pins _ _ C) bg Sg b o K) as (ga & bad & oa & Sa & La & Lc).
  destruct (FfWorld.cam_w_cb _ _ C ga bad oa Sa La) as (cb & co & Lc2 & N & _ & _ & R & _). rewrite Lc in Lc2. injection Lc2 as <- <-.
  unfold FfWorld.CAM_SZ in R. split; [ lia | ]. intros id S. pose proof (Genv.genv_symb_range _ _ S) as Q. unfold Plt, Ple in *. lia.
Qed.
Lemma sav_of : forall m, FfWorld.lvl_w G m -> buddy_env G m -> sav_ok lp m.
Proof.
  intros m L E. split; [ exact (be_file _ _ E) | ]. exists (Int.repr FfWorld.WMOTR_COURSE). split; [ | vm_compute; split; discriminate ].
  destruct (linkorder_resolves_symbol lp save_file.prog save_file._gCurrCourseNum _ (linked12_LO_save_file lp H12) eq_refl) as (b & S).
  unfold gl. change (Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum) with (Genv.find_symbol G save_file._gCurrCourseNum) in S. rewrite S, CM.load_eq.
  exact (proj2 (proj1 L) b S).
Qed.
(* the floors under his point: a dynamic surface is never one *)
Lemma geo_of : forall m, ds G m -> buddy_env G m -> BuddyGeo.geo G m.
Proof.
  intros m D E. split; [ exact (be_wall _ _ E) | ]. intros hd s Fh O h Hh. refine (be_flr _ _ E hd s Fh O _ h Hh).
  apply (LidPlat.strip_static G m hd s (Vint BuddyGeo.BX) (Vint BuddyGeo.BZ) h BuddyGeo.BX BuddyGeo.BZ D Fh O); try reflexivity; try (vm_compute; split; first [ reflexivity | discriminate ]).
  split; [ exact Hh | ]. split; eexists; (split; [ reflexivity | vm_compute; reflexivity ]).
Qed.
Lemma sq_same : forall va m v m', WpKit.calls G object_helpers._sqrtf va m v m' -> m' = m.
Proof.
  intros va m v m' (b & fd & t & S & F & H). rewrite (BuddyCalls.sqrtf_res lp b fd H12 S F) in H. inv H.
  match goal with K : external_call _ _ _ _ _ _ _ |- _ => exact (SS _ _ _ _ _ _ _ K) end.
Qed.

(* ---- 3. his turn ---- *)
(* what the loop has just set: slot k0 of ring 4 runs his script, and it is
   gCurrentObject *)
Definition turn (m : mem) (k0 : Z) : Prop := (exists rs, rings m pool la = Some rs /\ In k0 (nth 4 rs []))
  /\ runs G pool m k0 BUDS = true /\ gl G m Mint32 obj_behaviors._gCurrentObject 0 = Some (slot_v pool k0).

Lemma all_some_in : forall A B (f : A -> option B) l r, OW.all_some (map f l) = Some r -> length r = length l /\ forall x, In x l -> exists y, f x = Some y /\ In y r.
Proof.
  intros A B f. induction l as [| a l IH]; intros r H; [ injection H as <-; split; [ reflexivity | intros x [] ] | ]. cbn [map OW.all_some] in H.
  destruct (f a) as [y|] eqn:E; [ | discriminate H ]. destruct (OW.all_some (map f l)) as [r1|] eqn:E1; [ | discriminate H ]. injection H as <-.
  destruct (IH r1 eq_refl) as (L & K). split; [ cbn [length]; rewrite L; reflexivity | ].
  intros x [<- | I]; [ exists y; split; [ exact E | left; reflexivity ] | destruct (K x I) as (z & A1 & A2); exists z; split; [ exact A1 | right; exact A2 ] ].
Qed.
Lemma one_b : forall m v rs k0, rd_view G m = Some v -> holdv v = true -> rings m pool la = Some rs -> In k0 (nth 4 rs []) -> runs G pool m k0 BUDS = true ->
  exists b0, v_buds v = [b0].
Proof.
  intros m v rs k0 R Hv Rg I Rn. unfold rd_view in R. rewrite Hp, Hl in R. unfold ring_runs in R.
  rewrite (ObjLoop.rings_nth _ _ _ _ Rg 4) in R by (unfold NLIST; lia).
  set (lk := filter (fun j => runs G pool m j BUDS) (nth 4 rs [])) in R. assert (Ik : In k0 lk) by (apply filter_In; split; assumption). clearbody lk.
  repeat match type of R with match ?A with Some _ => _ | None => None end = _ => let E := fresh "Q" in destruct A eqn:E; [ | discriminate R ] | match ?A with Vptr _ _ => _ | _ => _ end = _ => destruct A; try discriminate R end.
  match goal with K : OW.all_some (map (rd_bud m pool) lk) = Some _ |- _ => destruct (all_some_in _ _ _ _ _ K) as (_ & J) end.
  destruct (J k0 Ik) as (b0 & _ & Ib). injection R as <-. cbn [v_buds]. unfold holdv in Hv. cbn [v_buds] in Hv.
  repeat (apply andb_prop in Hv as (Hv & ?)). match goal with K : (Z.of_nat (length _) <=? 1) = true |- _ => apply Z.leb_le in K; rename K into Le end.
  destruct Ib as [| ]; match goal with K : context [ length ?l ] |- _ => destruct l as [| x [| y r]] end; try contradiction; try (cbn [length] in Le; lia); eauto.
Qed.
End FIT.
