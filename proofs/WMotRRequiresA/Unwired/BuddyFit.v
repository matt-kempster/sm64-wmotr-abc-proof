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

(* ---- 1b. what his update leaves of the stage facts on the view ---- *)
Section VIEW.
Variables (v : view) (b0 : bud).
Hypothesis Hb : v_buds v = [b0].
Variables (u : bool) (act st ob rc : Z) (b : bud).
Notation w := (vw v u act st ob rc b).
Hypothesis F : Fin v u act st ob rc b.
Lemma entry_far : entry v = true -> talk v = true -> False.
Proof.
  intros E T. unfold entry in E. apply andb_prop in E as (E & _). apply andb_prop in E as (_ & E). apply HM.feq_btw in E.
  unfold talk in T. apply andb_prop in T as (_ & T). unfold near in T. apply andb_prop in T as (T & _).
  destruct (WallOff.btw_v (-67) (-67) (v_ox v) ltac:(lia) ltac:(lia) E) as (_ & A). destruct (WallOff.btw_v 3500 3870 (v_ox v) ltac:(lia) ltac:(lia) T) as (_ & B). lra.
Qed.
(* Mario at the entry, the state as it was *)
Lemma ent_w : entry w = true -> act = v_act v /\ st = v_st v /\ entry v = true /\ held w = false.
Proof.
  intros E. pose proof E as E0. unfold entry in E. cbn [vw v_act v_ox v_oz] in E. apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2).
  apply Z.eqb_eq in E1. destruct F as (_ & _ & [(Ea & Es) | (Ea & _)] & _); [ | rewrite E1 in Ea; discriminate Ea ].
  split; [ exact Ea | split; [ exact Es | split ] ].
  - unfold entry. rewrite <- Ea, E1, E2, E3. reflexivity.
  - unfold held. cbn [vw v_act]. rewrite E1. reflexivity.
Qed.
Lemma unl_w : entry w = true -> forall l, In l (v_lids v) -> u = true -> v_unl v = true /\ held v = false.
Proof. intros E l I U. exact (proj1 (proj2 F) l I U (proj2 (proj2 (proj2 (ent_w E))))). Qed.
Lemma d0_w : forall l, d0 w l = true -> d0 v l = true /\ entry w = true.
Proof.
  intros l D. unfold d0 in D. apply andb_prop in D as (D & Bx). apply andb_prop in D as (D & E). split; [ | exact E ].
  unfold d0. rewrite D, (proj1 (proj2 (proj2 (ent_w E)))). exact Bx.
Qed.
Lemma gate_w : HF.gate w = true -> HF.gate v = true.
Proof.
  intros H. unfold HF.gate in H |- *. cbn [vw v_ox v_oz v_unl v_lids] in H. apply orb_prop in H as [H | H]; [ rewrite H; reflexivity | ].
  apply andb_prop in H as (H & X). apply andb_prop in H as (E & U). apply existsb_exists in X as (l & I & X).
  destruct (unl_w E l I U) as (U0 & _). apply orb_true_iff. right. rewrite (proj1 (proj2 (proj2 (ent_w E)))), U0. cbn [andb].
  apply existsb_exists. exists l. split; [ exact I | ]. apply orb_prop in X as [X | X]; [ rewrite (proj1 (d0_w l X)); reflexivity | rewrite X; apply orb_true_r ].
Qed.
Lemma weq_w : HF.weq v = true -> HF.weq w = true.
Proof.
  intros H. unfold HF.weq in *. cbn [vw v_sx v_sz v_ox v_oz]. destruct (HF.gate w) eqn:E; [ | reflexivity ]. rewrite (gate_w E) in H. exact H.
Qed.
Lemma nod0_w : HF.nod0 v = true -> HF.nod0 w = true.
Proof.
  intros H. unfold HF.nod0 in *. cbn [vw v_unl v_lids]. destruct (bool_dec u true) as [U | U]; [ | apply not_true_is_false in U; rewrite U; reflexivity ].
  apply orb_true_iff. right. apply forallb_forall. intros l I. destruct (d0 w l) eqn:D1; [ exfalso | reflexivity ].
  destruct (d0_w l D1) as (Dv & E). destruct (unl_w E l I U) as (U0 & _). rewrite U0 in H. cbn [negb orb] in H.
  pose proof (proj1 (forallb_forall _ _) H l I) as K. cbv beta in K. rewrite Dv in K. discriminate K.
Qed.
Lemma lead_w : HF.lead v = true -> HF.lead w = true.
Proof.
  intros H. unfold HF.lead in *. cbn [vw v_unl v_lids]. destruct (bool_dec u true) as [U | U]; [ | apply not_true_is_false in U; rewrite U; reflexivity ].
  apply orb_true_iff. right. apply forallb_forall. intros l I. change (HF.lag w l) with (HF.lag v l).
  destruct (proj2 (proj2 (proj2 (proj2 F))) l I U) as [U0 | C0].
  - rewrite U0 in H. cbn [negb orb] in H. exact (proj1 (forallb_forall _ _) H l I).
  - unfold HF.lag. rewrite C0. change (0 =? PREP) with false. rewrite andb_false_r. reflexivity.
Qed.
Lemma gent_w : HF.gent v = true -> HF.gent w = true.
Proof.
  intros H. unfold HF.gent in *. cbn [vw v_unl v_lids]. destruct (u && negb (held w) && existsb gone (v_lids v)) eqn:X; [ | reflexivity ]. cbn [implb].
  apply andb_prop in X as (X & G0). apply andb_prop in X as (U & Nh). apply negb_true_iff in Nh. pose proof G0 as G1. apply existsb_exists in G1 as (l & I & _).
  destruct (proj1 (proj2 F) l I U Nh) as (U0 & N0). rewrite U0, N0, G0 in H. cbn [negb andb implb] in H.
  destruct F as (_ & _ & [(Ea & _) | (_ & T & _)] & _); [ | destruct (entry_far H T) ]. unfold entry in *. cbn [vw v_act v_ox v_oz]. rewrite Ea. exact H.
Qed.
Lemma talk_w : talk w = true -> talk v = true.
Proof.
  intros H. destruct F as (_ & _ & [(Ea & Es) | (_ & T & _)] & _); [ | exact T ]. unfold talk in *. cbn [vw v_act v_st v_sx v_sz v_ox v_oz] in H. rewrite <- Ea, <- Es. exact H.
Qed.
End VIEW.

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
Lemma sym_ex : forall p id, Linking.linkorder p lp -> (match (prog_defmap p) ! id with Some _ => true | None => false end) = true -> exists b, Genv.find_symbol G id = Some b.
Proof. intros p id L H. destruct ((prog_defmap p) ! id) as [gd|] eqn:E; [ | discriminate H ]. exact (linkorder_resolves_symbol lp p id gd L E). Qed.
Lemma sav_of : forall m, FfWorld.lvl_w G m -> buddy_env G m -> sav_ok lp m.
Proof.
  intros m L E. split; [ exact (be_file _ _ E) | ]. exists (Int.repr FfWorld.WMOTR_COURSE). split; [ | vm_compute; split; discriminate ].
  destruct (sym_ex save_file.prog save_file._gCurrCourseNum (linked12_LO_save lp H12) ltac:(vm_compute; reflexivity)) as (b & S). unfold gl. rewrite S, CM.load_eq.
  exact (proj2 (proj1 L) b S).
Qed.
(* the floors under his point: a dynamic surface is never one *)
Lemma wal_of : forall m, HM.more G m -> HM.his_walls G m.
Proof. intros m (v & p & l & bk & _ & _ & _ & _ & _ & (_ & _ & W) & _). exact W. Qed.
Lemma geo_of : forall m, ds G m -> HM.more G m -> buddy_env G m -> BuddyGeo.geo G m.
Proof.
  intros m D Mo E. split; [ exact (wal_of m Mo) | split; [ | exact (proj1 (proj2 (be_flr _ _ E))) ] ]. intros hd s Fh O h Hh. refine (proj1 (be_flr _ _ E) hd s Fh O _ h Hh).
  assert (HX : 3000 < Int.signed BuddyGeo.BX <= 8192) by (vm_compute; split; [ reflexivity | discriminate ]).
  assert (HZ : 4400 < Int.signed BuddyGeo.BZ < 4970) by (vm_compute; split; reflexivity).
  assert (SX : s16v (Vint BuddyGeo.BX)) by (exists BuddyGeo.BX; split; [ reflexivity | vm_compute; reflexivity ]).
  assert (SZ : s16v (Vint BuddyGeo.BZ)) by (exists BuddyGeo.BZ; split; [ reflexivity | vm_compute; reflexivity ]).
  exact (LidPlat.strip_static G m hd s (Vint BuddyGeo.BX) (Vint BuddyGeo.BZ) h BuddyGeo.BX BuddyGeo.BZ D Fh O (conj Hh (conj SX SZ)) eq_refl eq_refl HX HZ).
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
  destruct (J k0 Ik) as (bx0 & _ & Ib). injection R as <-. cbn [v_buds]. unfold holdv in Hv. cbn [v_buds] in Hv.
  repeat (apply andb_prop in Hv as (Hv & ?)). match goal with K : (Z.of_nat (length _) <=? 1) = true |- _ => apply Z.leb_le in K; rename K into Le end.
  match type of Ib with In _ ?l => destruct l as [| x [| y r]] end; [ destruct Ib | exists x; reflexivity | cbn [length] in Le; lia ].
Qed.

Lemma in_all : forall (rs : list (list Z)) i k, In k (nth i rs []) -> In k (concat rs).
Proof.
  intros rs i k I. destruct (le_lt_dec (length rs) i) as [L | L]; [ rewrite nth_overflow in I by lia; destruct I | ].
  apply in_concat. exists (nth i rs []). exact (conj (nth_In _ _ L) I).
Qed.

(* EVERY PREMISE of BuddyUpd.buddy_core, at his turn *)
Record prem (m : mem) (k0 : Z) (v : view) (b0 : bud) (rs : list (list Z)) (bco bcc gmo bmp bob brc bsv : block) : Prop := {
  p_co : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco;
  p_cc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc;
  p_mo : Genv.find_symbol G OLP._gMarioObject = Some gmo;
  p_mp : Genv.find_symbol G mario._gMarioState = Some bmp;
  p_ob : Genv.find_symbol G camera._sObjectCutscene = Some bob;
  p_rc : Genv.find_symbol G camera._gRecentCutscene = Some brc;
  p_sv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv;
  p_ent : entq (PL := True) lp pool la bco gmo bm bmp m k0 v b0 rs;
  p_hv : holdv v = true;
  p_bw : SlotUpd.BW lp pool bco k0 m;
  p_vm : vm_ok G pool m k0;
  p_dw : dpw G m;
  p_home : buddy_at_home m pool k0 }.
Theorem prem_of : forall m k0, An m -> LidPlace.holdp G m -> HM.more G m -> bplace G m -> buddy_env G m -> turn m k0 ->
  exists v b0 rs bco bcc gmo bmp bob brc bsv, prem m k0 v b0 rs bco bcc gmo bmp bob brc bsv.
Proof.
  intros m k0 A (Hh & Pl) Mo Bp Ev ((rs & Rg & I0) & Rn & Cu).
  pose proof (an_phi m A) as Ph. pose proof (phi_ff m Ph) as Ff. pose proof (phi_lvl m Ph) as Lv. pose proof (dpw_of m Ff) as Dw.
  destruct (an_ow m A) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  assert (p1 = pool) as -> by congruence. assert (l1 = la) as -> by congruence.
  pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rg'. rewrite Rg in Rg'. injection Rg' as <-. pose proof (in_all rs 4 k0 I0) as Ic.
  pose proof Hh as (D & v & p2 & Rv & Sp2 & Hv & _). destruct (one_b m v rs k0 Rv Hv Rg I0 Rn) as (b0 & Eb).
  unfold gl in Cu. destruct (Genv.find_symbol G obj_behaviors._gCurrentObject) as [bco|] eqn:Sco; [ | discriminate Cu ]. rewrite CM.load_eq in Cu.
  destruct (sym_ex behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Scc).
  destruct (sym_ex mario.prog mario._gMarioState (linked12_LO_mario lp H12) ltac:(vm_compute; reflexivity)) as (bmp & Smp).
  destruct (sym_ex camera.prog camera._sObjectCutscene (linked12_LO_camera lp H12) ltac:(vm_compute; reflexivity)) as (bob & Sob).
  destruct (sym_ex camera.prog camera._gRecentCutscene (linked12_LO_camera lp H12) ltac:(vm_compute; reflexivity)) as (brc & Src).
  destruct (sym_ex save_file.prog save_file._gSaveBuffer (linked12_LO_save lp H12) ltac:(vm_compute; reflexivity)) as (bsv & Ssv).
  exists v, b0, rs, bco, bcc, gmo, bmp, bob, brc, bsv.
  assert (E : entq (PL := True) lp pool la bco gmo bm bmp m k0 v b0 rs /\ holdv v = true).
  { eapply (ent_ow lp pool la bco gmo bm bmp Hp Hl m k0 v b0 rs True fl gol sdp gdi bm fs C Hh Rv Eb I0 Rn Cu).
    - exact (be_ptr _ _ Ev bmp bm Smp Hms).
    - exact (cam_of m Lv).
    - exact (sav_of m Lv Ev).
    - exact (proj1 Ff).
    - exact S4.
    - exact I.
    - exact Pl.
    - exact Bp.
    - exact (geo_of m D Mo Ev).
    - exact (be_gfx _ _ Ev).
    - exact (sine_tab G m (FfWorld.lvl_w_tabs _ _ Lv)).
    - exact (env_of m Lv). }
  destruct E as (E & _). constructor; try assumption.
  - constructor.
    + exact (ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C).
    + exact (ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ C).
    + exact Cu.
    + exact (proj1 (ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) k0 Ic).
    + exact (proj2 (ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C)).
  - exact (ow_vm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Ic).
  - destruct Bp as (p3 & l3 & lk & bk & Sp3 & Sl3 & _ & RB & _ & HB). rewrite Hp in Sp3. injection Sp3 as <-. rewrite Hl in Sl3. injection Sl3 as <-.
    apply HB. unfold ring_runs in RB. rewrite (ObjLoop.rings_nth _ _ _ _ Rg 4) in RB by (unfold NLIST; lia). injection RB as <-. apply filter_In. split; assumption.
Qed.

(* ---- 4. the surfaces after his update ---- *)
(* the surface pool's block is there: the death plane is in it *)
Lemma pool_val : forall m P no, An m -> OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m -> Ple (Genv.genv_next G) P /\ Mem.valid_block m P.
Proof.
  intros m P no A (bn & Sn & Ln). pose proof (phi_ff m (an_phi m A)) as (_ & (d & F) & _). pose proof (FfWorld.ff_W _ _ _ _ F) as W.
  destruct W as (_ & _ & _ & Al & _ & _ & _ & Dp). destruct (an_ow m A) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so & Np & _ & (bn1 & Sn1 & Ln1) & _ & Ws). rewrite Sn in Sn1. injection Sn1 as <-. rewrite Ln in Ln1. injection Ln1 as <- <-.
  split; [ exact Np | ]. destruct (Dp 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Sb & L & (s & O & _) & _). cbn [Mem.loadv] in L.
  assert (Ip : In surface_collision._gStaticSurfacePartition part_ids) by (apply ObjPhase.existsb_in; vm_compute; reflexivity).
  destruct (Al hd s (ex_intro _ _ (ex_intro _ bp (ex_intro _ _ (conj Ip (conj Sb L))))) O) as (b & o & -> & V & _).
  destruct (Ws _ bp _ hd Ip Sb L) as (l & Wl & Fl). pose proof (swalk_on_list P no m hd _ O _ l Wl) as Il.
  destruct (proj1 (Forall_forall _ _) Fl _ Il) as (o' & Eq & _). injection Eq as -> ->. exact V.
Qed.

(* ---- 5. HIS TURN ---- *)
Section TURN.
Variables (m : mem) (k0 : Z) (v : view) (b0 : bud) (rs : list (list Z)) (bco bcc gmo bmp bob brc bsv : block).
Hypothesis A : An m.
Hypothesis P : prem m k0 v b0 rs bco bcc gmo bmp bob brc bsv.
Let E := p_ent _ _ _ _ _ _ _ _ _ _ _ _ P.
Notation WBk := (WB lp pool bm k0).
Variable m' : mem.
Hypothesis Fr : fr WBk m m'.
Hypothesis Rn' : runs G pool m' k0 BUDS = true.
Lemma t_gl : forall ch id b z, Genv.find_symbol G id = Some b -> offid id = true -> Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros ch id b z S N. apply (fr_load _ m m' ch b z Fr (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (e_nb _ _ _ _ _ _ _ _ _ _ _ _ E))).
  intros i _. exact (wb_gl lp pool bm Hp Hms k0 id b i S N).
Qed.
Lemma t_sf : HoldSame.SF lp m m'.
Proof.
  apply (HoldSame.sf_mk lp bm m m' (an_ow m A)).
  - intros id b z I S. apply (t_gl _ id b z S). destruct I as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  - intros Q no Gc ch z _. destruct (pool_val m Q no A Gc) as (Np & V). apply (fr_load _ m m' ch Q z Fr V). intros i _ W.
    destruct (wb_sym lp pool bm Hp Hms k0 Q i W) as (id & S). pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia.
  - intros id b z hd I S L. left. rewrite <- L. symmetry. apply (t_gl _ id b z S). destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
Qed.
Lemma t_rings : rings m' pool la = Some rs.
Proof.
  pose proof (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) as Rg. unfold rings in Rg |- *.
  rewrite (map_ext _ _ (fun i => k_ring lp pool la bco gmo bm bmp Hp Hl Hms m k0 v b0 rs E m' Fr i)). exact Rg.
Qed.
Lemma t_sl : forall ch j d, 0 <= j < NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> j <> k0 -> Mem.load ch m' pool (j * OSZ + d) = Mem.load ch m pool (j * OSZ + d).
Proof. intros ch j d Hj D1 D2 N. rewrite <- !CM.load_eq. exact (k_sl lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr ch j d Hj D1 D2 (or_introl N)). Qed.
Lemma t_r9 : forall k, HF.r9 pool la m k -> 0 <= k < NSLOT /\ k <> k0 /\ HF.r9 pool la m' k.
Proof.
  intros k (rs1 & R1 & I). rewrite (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) in R1. injection R1 as <-. destruct (r9 lp pool la bco gmo bm bmp m k0 v b0 rs E k I) as (Hk & N).
  split; [ exact Hk | split; [ exact N | exists rs; exact (conj t_rings I) ] ].
Qed.
Lemma t_S1 : forall w, rd_view G m' = Some w -> v_lids w = v_lids v -> HF.S1 lp pool la m -> HF.S1 lp pool la m'.
Proof.
  intros w Rw El H s x O S. destruct (HoldSame.sf_sobj lp m m' s t_sf O) as (O0 & So). rewrite So in S. destruct (H s x O0 S) as [-> | (k & Hk & -> & R9 & D)]; [ left; reflexivity | right ].
  exists k. destruct (t_r9 k R9) as (_ & N & R9'). split; [ exact Hk | split; [ reflexivity | split; [ exact R9' | ] ] ]. destruct D as [(g & L & T) | (v1 & l & Rv & I & Ek & Dl)]; [ left | right ].
  - exists g. split; [ | exact T ]. change (Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Some (Vint g)).
    rewrite (t_sl Mint16signed k O_FLAGS Hk); [ exact L | unfold O_FLAGS; lia | unfold O_FLAGS; cbn [size_chunk]; lia | exact N ].
  - exists w, l. split; [ exact Rw | split; [ | exact (conj Ek Dl) ] ]. rewrite El. rewrite (e_view _ _ _ _ _ _ _ _ _ _ _ _ E) in Rv. injection Rv as <-. exact I.
Qed.
Lemma t_PL : HF.PL lp pool la m -> HF.PL lp pool la m'.
Proof.
  intros H. unfold HF.PL. replace (gplat G m') with (gplat G m); [ | symmetry; exact (k_gl lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr Mint32 platform_displacement._gMarioPlatform 0 ltac:(vm_compute; reflexivity)) ].
  destruct H as [H | (k & Hk & L & R)]; [ left; exact H | right; exists k; split; [ exact Hk | split; [ exact L | exact (proj2 (proj2 (t_r9 k R))) ] ] ].
Qed.
Lemma t_off : forall c at_, HM.off_at G m c at_ -> HM.off_at G m' c at_.
Proof.
  intros c at_ H hd s x y z r (id & bp & I & S & L) O Q Fy F1 F2 b o Es.
  destruct (k_surf lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr) as (P1 & KP & K). destruct (K id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es' & V).
  destruct (H hd s x y z r (ex_intro _ id (ex_intro _ bp (conj I (conj S L0)))) O0 Q Fy F1 F2 b o Es) as (R & w & Rw & J).
  split; [ exact R | ]. exists w. split; [ | exact J ]. assert (b = P1) as -> by congruence. unfold WallOff.rd_wf in *. rewrite !CM.load_eq in *. rewrite !(fun ch z => KP ch z V). exact Rw.
Qed.
Lemma t_wal : HM.his_walls G m -> HM.his_walls G m'.
Proof.
  intros H hd s x y z r (id & bp & I & S & L) O Q Fy F1 F2 b o Es.
  destruct (k_surf lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr) as (P1 & KP & K). destruct (K id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es' & V).
  destruct (H hd s x y z r (ex_intro _ id (ex_intro _ bp (conj I (conj S L0)))) O0 Q Fy F1 F2 b o Es) as (R & w & Rw & J).
  split; [ exact R | ]. exists w. split; [ | exact J ]. assert (b = P1) as -> by congruence. unfold WallOff.rd_wf in *. rewrite !CM.load_eq in *. rewrite !(fun ch z => KP ch z V). exact Rw.
Qed.
(* HoldMore's clauses *)
Lemma t_more : forall u act st ob rc b, rd_view G m' = Some (vw v u act st ob rc b) -> Fin v u act st ob rc b ->
  tcells pool k0 m m' \/ BuddyUpd.T3 pool k0 m' /\ BuddyUpd.T4 pool k0 m' -> HM.more G m -> HM.more G m'.
Proof.
  intros u act st ob rc b Rw F Ty (v1 & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & Hx & Hd).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-. rewrite (e_view _ _ _ _ _ _ _ _ _ _ _ _ E) in Rv. injection Rv as <-.
  pose proof (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) as Rg.
  exists (vw v u act st ob rc b), pool, la, bk. split; [ exact Rw | split; [ exact Hp | split; [ exact Hl | split ] ] ].
  { rewrite (k_rr lp pool la bco gmo bm bmp Hp Hl Hms m k0 v b0 rs E m' Fr Rn' 4 BUDS ltac:(unfold NLIST; lia)). exact Rb. }
  split; [ | split; [ split; [ | split ] | split; [ | split ] ] ].
  - intros k I. unfold ring_runs in Rb. rewrite (ObjLoop.rings_nth _ _ _ _ Rg 4) in Rb by (unfold NLIST; lia). injection Rb as <-. pose proof I as I1. apply filter_In in I1 as (I1 & _).
    pose proof (ring_rng pool la m rs 4 k Rg ltac:(unfold NLIST; lia) I1) as Hk. destruct (Bt k I) as ((t & Lt & D) & Dn). unfold HM.bud_type.
    split; [ | rewrite <- Dn; pose proof (e_nb _ _ _ _ _ _ _ _ _ _ _ _ E) as Nb; apply (fr_load _ m m' Mfloat32 pool _ Fr (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) Nb)); intros i Hi;
      change HITBOX_DOWN_OFF with 520 in Hi; cbn [size_chunk] in Hi; apply (wb_slot lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E k (i - k * OSZ)); [ exact Hk | change OW.OSZ with OSZ in Hi; lia | change OW.OSZ with OSZ in Hi; lia | right; unfold ownw, ownb; change OW.OSZ with OSZ in Hi; lia ] ].
    destruct (Z.eq_dec k k0) as [-> | N].
    + destruct Ty as [K | (K3 & K4)].
      * exists t. split; [ rewrite <- Lt; apply (K Mint32); left; change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia | ].
        destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
        rewrite <- Ls. apply (K Mint32). right. change HM.O_SUBT with 400. cbn [size_chunk]. lia.
      * exists HM.TEXT. split; [ exact K3 | right; split; [ reflexivity | ] ]. exists HM.NPC. split; [ exact K4 | split; vm_compute; reflexivity ].
    + exists t. split; [ rewrite <- Lt; apply (t_sl Mint32 k O_INTERACT_TYPE Hk); [ change O_INTERACT_TYPE with 304; lia | change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia | exact N ] | ].
      destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
      rewrite <- Ls. apply (t_sl Mint32 k HM.O_SUBT Hk); [ change HM.O_SUBT with 400; lia | change HM.O_SUBT with 400; cbn [size_chunk]; lia | exact N ].
  - exact (t_off _ _ W1).
  - intros U NE En. cbn [vw v_unl v_lids] in U, NE. destruct (v_lids v) as [| l r] eqn:El; [ destruct (NE eq_refl) | ].
    destruct (unl_w v u act st ob rc b F En l ltac:(rewrite El; left; reflexivity) U) as (U0 & _).
    apply t_off. apply W2; [ exact U0 | discriminate | exact (proj1 (proj2 (proj2 (ent_w v u act st ob rc b F En)))) ].
  - exact (t_wal W3).
  - intros T. destruct Hy as (bs & y & Sb & Ly & By).
    { destruct T as [T | (U & NE & T)]; [ left; exact (talk_w v u act st ob rc b F T) | right ].
      cbn [vw v_unl v_lids] in U, NE. destruct (v_lids v) as [| l r] eqn:El; [ destruct (NE eq_refl) | ].
      destruct (unl_w v u act st ob rc b F T l ltac:(rewrite El; left; reflexivity) U) as (U0 & _).
      split; [ exact U0 | split; [ discriminate | exact (proj1 (proj2 (proj2 (ent_w v u act st ob rc b F T)))) ] ]. }
    exists bs, y. split; [ exact Sb | split; [ | exact By ] ]. rewrite <- Ly.
    pose proof (k_ms lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr Mfloat32 HM.M_PY ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as K.
    unfold gl in K. rewrite Sb, !CM.load_eq in K. exact K.
  - destruct Hx as (bg & b1 & o & r & h & Sg & Lg & Lr & Br & Lh & Bh). destruct (e_mar _ _ _ _ _ _ _ _ _ _ _ _ E) as (km & Ik & Lk).
    assert (bg = gmo) as -> by (rewrite (p_mo _ _ _ _ _ _ _ _ _ _ _ _ P) in Sg; congruence). rewrite Lk in Lg. unfold slot_v in Lg. injection Lg as <- <-.
    pose proof (ring_rng pool la m rs 0 km Rg ltac:(unfold NLIST; lia) Ik) as Hk.
    assert (Nk : km <> k0) by (intros ->; exact (nodup_concat_disj rs 0 4 k0 (e_nd _ _ _ _ _ _ _ _ _ _ _ _ E) ltac:(lia) Ik (e_in _ _ _ _ _ _ _ _ _ _ _ _ E))).
    exists gmo, pool, (Ptrofs.repr (km * OSZ)), r, h. split; [ exact Sg | split ].
    { rewrite (t_gl Mint32 _ gmo 0 Sg) by (vm_compute; reflexivity). exact Lk. }
    rewrite Ptrofs.unsigned_repr in * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
    split; [ rewrite <- Lr; apply (t_sl Mfloat32 km O_HRAD Hk); [ vm_compute; discriminate | vm_compute; discriminate | exact Nk ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    rewrite <- Lh. apply (t_sl Mfloat32 km HM.O_HHGT Hk); [ vm_compute; discriminate | vm_compute; discriminate | exact Nk ].
  - intros D. cbn [vw v_act v_st v_sx v_sz v_ox v_oz] in D |- *.
    assert (X : HM.is_dlg (v_act v) /\ (act = A_READ -> (v_act v = A_READ -> v_st v <= 23) -> st <= 23)).
    { destruct F as (_ & _ & [(-> & ->) | (-> & T & L)] & _); [ split; [ exact D | tauto ] | split; [ | intros _ _; exact L ] ].
      unfold talk in T. apply andb_prop in T as (T & _). apply andb_prop in T as (T & _).
      apply orb_prop in T as [T | T]; [ left | right; apply andb_prop in T as (T & _) ]; apply Z.eqb_eq in T; exact T. }
    destruct X as (Dv & Xs). destruct (Hd Dv) as (N & No & L & bs & y & Sb & Ly & By).
    split; [ exact N | split; [ exact No | split; [ intros E1; exact (Xs E1 L) | ] ] ]. exists bs, y. split; [ exact Sb | split; [ | exact By ] ]. rewrite <- Ly.
    pose proof (k_ms lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr Mfloat32 HM.M_PY ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as K.
    unfold gl in K. rewrite Sb, !CM.load_eq in K. exact K.
Qed.
End TURN.

(* the rings, gMarioObject and the other slots' script words (ObjLists) *)
Definition kept_lists (k0 : Z) (m m' : mem) : Prop := rings m' pool la = rings m pool la
  /\ (forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo -> Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0)
  /\ forall j, 0 <= j < NSLOT -> j <> k0 -> Mem.load Mint32 m' pool (j * OSZ + O_CMD) = Mem.load Mint32 m pool (j * OSZ + O_CMD)
    /\ Mem.load Mint32 m' pool (j * OSZ + 140) = Mem.load Mint32 m pool (j * OSZ + 140).
(* THE BUDDY'S CASE OF HoldFrame.Hnonterrain, before Mario's update (Sn0) or
   after it (Sn1): all of H, HoldMore's clauses, gMarioPlatform's, his place
   and what he asks besides *)
Theorem buddy_turn : forall i m k0 t m' vr, i = HF.Sn0 \/ i = HF.Sn1 ->
  An m -> HH i m -> HM.more G m -> bplace G m -> buddy_env G m -> turn m k0 ->
  eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr ->
  HH i m' /\ HM.more G m' /\ (HF.PL lp pool la m -> HF.PL lp pool la m') /\ bplace G m' /\ buddy_env G m' /\ turn m' k0 /\ kept_lists k0 m m'.
Proof.
  intros i m k0 t m' vr Hi A H Mo Bp Ev Tu X. pose proof H as (Hc & Hs). pose proof Hc as (Hh & St0).
  destruct (prem_of m k0 A Hh Mo Bp Ev Tu) as (v & b0 & rs & bco & bcc & gmo & bmp & bob & brc & bsv & P).
  pose proof P as [Sco Scc Smo Smp Sob Src Ssv E Hv Bw Vm Dw Hm].
  destruct (BuddyUpd.buddy_upd lp H12 SV SS sq_same pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hms Smp Sob Src Ssv m k0 v b0 rs t m' vr E Bw Vm Hh Bp (fun _ => Dw) X)
    as (Hh' & Bp' & _).
  destruct (BuddyUpd.buddy_core lp H12 SV SS sq_same pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hms Smp Sob Src Ssv m k0 v b0 rs E Hv Bw t m' vr X Vm Hm (fun _ => Dw))
    as (u & act & st & ob & rc & b & E' & F & Fr & Ty & _).
  pose proof (e_view _ _ _ _ _ _ _ _ _ _ _ _ E') as Rw. pose proof (e_run _ _ _ _ _ _ _ _ _ _ _ _ E') as Rn'. pose proof (e_view _ _ _ _ _ _ _ _ _ _ _ _ E) as Rv.
  assert (S1' : HF.S1 lp pool la m -> HF.S1 lp pool la m') by exact (t_S1 m k0 v b0 rs bco bcc gmo bmp bob brc bsv A P m' Fr _ Rw eq_refl).
  assert (PS : SavePin.pins G m').
  { destruct St0 as (_ & _ & ((fl & Lf & Df) & N1 & N2 & N3) & Lw & Sm). rewrite (SavePin.view_cut _ _ _ Rv) in Df, N1, N3. rewrite (SavePin.view_obj _ _ _ Rv) in N2.
    split; [ exact (proj1 (e_sav _ _ _ _ _ _ _ _ _ _ _ _ E')) | split; [ split; [ | unfold SavePin.cut_no; rewrite (SavePin.view_cut _ _ _ Rw), (SavePin.view_obj _ _ _ Rw); cbn [vw v_cut v_obj] ] | ] ].
    - exists fl. rewrite (SavePin.view_cut _ _ _ Rw). cbn [vw v_cut]. split; [ | exact Df ].
      unfold gl in Lf |- *. destruct (Genv.find_symbol G camera._gCameraMovementFlags) as [bfl|] eqn:Sfl; [ | discriminate Lf ]. rewrite CM.load_eq in Lf |- *.
      rewrite (t_gl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint16signed _ bfl 0 Sfl) by (vm_compute; reflexivity). exact Lf.
    - split; [ exact N1 | split; [ | exact N3 ] ]. destruct (proj1 (proj2 (proj2 (proj2 F)))) as [-> | Ob]; [ exact N2 | ]. intros Eo. injection Eo as ->. discriminate Ob.
    - assert (Hg : forall x, SavePin.hgt G m = Some x -> SavePin.hgt G m' = Some x).
      { intros x L. unfold SavePin.hgt. rewrite (k_ms lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr Mfloat32 SavePin.M_PY ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)). exact L. }
      split.
      + apply (SavePin.low_gl G m m' Hg); [ | exact Lw ]. intros w W Lo. rewrite Rw in W. injection W as <-. exists v. split; [ exact Rv | ].
        unfold SavePin.low_at in Lo |- *. apply andb_prop in Lo as (Lo & NE). apply andb_prop in Lo as (En & U). cbn [vw v_unl v_lids] in U, NE.
        destruct (v_lids v) as [| l r] eqn:El; [ discriminate NE | ].
        destruct (unl_w v u act st ob rc b F En l ltac:(rewrite El; left; reflexivity) U) as (U0 & _).
        rewrite U0, (proj1 (proj2 (proj2 (ent_w v u act st ob rc b F En)))). reflexivity.
      + apply (SavePin.same_y_gl G m m' Hg); [ | | exact Sm ].
        * intros x. apply (SavePin.hob_mk G m m' x).
          { intros y L. unfold gl in L |- *. rewrite Smo, CM.load_eq in L |- *. rewrite (t_gl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint32 _ gmo 0 Smo) by (vm_compute; reflexivity). exact L. }
          intros p1 k1 Sp1 Hk1 L1 Y1. rewrite Hp in Sp1. injection Sp1 as <-.
          destruct (e_mar _ _ _ _ _ _ _ _ _ _ _ _ E) as (km & Ik & Lk). unfold gl in L1. rewrite Smo, CM.load_eq in L1. rewrite Lk in L1.
          pose proof (ring_rng pool la m rs 0 km (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) ltac:(unfold NLIST; lia) Ik) as Hkm.
          assert (km = k1) as -> by (apply (OW.slot_v_inj pool km k1 Hkm Hk1); congruence).
          rewrite <- Y1. apply (t_sl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mfloat32 k1 164 Hk1); [ lia | cbn [size_chunk]; lia | ].
          intros ->. exact (nodup_concat_disj rs 0 4 k0 (e_nd _ _ _ _ _ _ _ _ _ _ _ _ E) ltac:(lia) Ik (e_in _ _ _ _ _ _ _ _ _ _ _ _ E)).
        * intros w W Nr. rewrite Rw in W. injection W as <-. exists v. exact (conj Rv Nr). }
  split; [ | split; [ | split; [ | split; [ exact Bp' | split; [ | split ] ] ] ] ].
  - split; [ split; [ exact Hh' | split; [ exact (HoldSame.sf_stat lp m m' (t_sf m k0 v b0 rs bco bcc gmo bmp bob brc bsv A P m' Fr) (proj1 St0)) | exact PS ] ] | ].
    destruct Hi as [-> | ->]; destruct Hs as ((v1 & Rv1 & Q) & S0); rewrite Rv in Rv1; injection Rv1 as <-; (split; [ | exact (S1' S0) ]); exists (vw v u act st ob rc b); (split; [ exact Rw | ]).
    + apply andb_prop in Q as (Q & Q4). apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & Q2). rewrite (lead_w v u act st ob rc b F Q4), (weq_w v u act st ob rc b F Q1), (gent_w v u act st ob rc b F Q2), (nod0_w v u act st ob rc b F Q3). reflexivity.
    + apply andb_prop in Q as (Q & Q4). apply andb_prop in Q as (Q1 & Q3). rewrite (lead_w v u act st ob rc b F Q4), (weq_w v u act st ob rc b F Q1), (nod0_w v u act st ob rc b F Q3). reflexivity.
  - exact (t_more m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Rn' u act st ob rc b Rw F Ty Mo).
  - exact (t_PL m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr).
  - constructor.
    + intros bp bs Sb1 Sb2. rewrite Smp in Sb1. injection Sb1 as <-. rewrite Hms in Sb2. injection Sb2 as <-. exact (e_ptr _ _ _ _ _ _ _ _ _ _ _ _ E').
    + exact (proj1 (e_sav _ _ _ _ _ _ _ _ _ _ _ _ E')).
    + destruct (e_geo _ _ _ _ _ _ _ _ _ _ _ _ E') as (_ & Gf & Gt). split; [ intros hd s Fh O _; exact (Gf hd s Fh O) | split; [ exact Gt | ] ].
      exact (k_top lp pool la bco gmo bm bmp Hp Hms m k0 v b0 rs E m' Fr _ _ _ _ _ (proj2 (proj2 (be_flr _ _ Ev)))).
    + exact (e_gfx _ _ _ _ _ _ _ _ _ _ _ _ E').
    + intros g Sg. rewrite (t_gl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint32 _ g 0 Sg); [ | vm_compute; reflexivity ].
      match goal with Ev : buddy_env G m |- _ => exact (be_rcs _ _ Ev g Sg) end.
  - split; [ exists rs; exact (conj (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E') (e_in _ _ _ _ _ _ _ _ _ _ _ _ E')) | split; [ exact Rn' | ] ].
    unfold gl. rewrite Sco, CM.load_eq. exact (e_cur _ _ _ _ _ _ _ _ _ _ _ _ E').
  - split; [ | split ].
    + rewrite (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E), (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E'). reflexivity.
    + intros g Sg. apply (t_gl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint32 _ g 0 Sg). vm_compute. reflexivity.
    + intros j Hj N. split; [ apply (t_sl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint32 j O_CMD Hj) | apply (t_sl m k0 v b0 rs bco bcc gmo bmp bob brc bsv P m' Fr Mint32 j 140 Hj) ];
        first [ exact N | vm_compute; discriminate ].
Qed.
End FIT.
