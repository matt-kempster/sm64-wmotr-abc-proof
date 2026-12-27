(* ======================================================================= *)
(* HoldUnl.v -- two holes of HoldFrame's body.  Not used by a capstone yet.  *)
(*   h_unload   Hunload: the unload leaves each list with its active slots  *)
(*              only (UnlWalk's cursor), the kept slots and what H reads      *)
(*              unchanged (KX, LidUnl.FK), so the view after it is            *)
(*              HoldFrame.drop                                              *)
(*   h_mplat    Hmplat: update_mario_platform writes gMarioPlatform and one  *)
(*              slot's platform field (MplatKeep.mplat_eff); the value is    *)
(*              NULL or a floor hit's object (LidFloor.mplat_hit)            *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjPhase ObjLoop RenderKeep ClearKeep ClearRun BlindKeep MplatKeep FfWorld
  UnloadRows UnloadSharp UnloadSi UnloadPc UnloadLoop UnloadObj AudioInv CapAudio.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldClear.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUnl LidUpd LidFloor LidPlat UnlWalk SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module PDg := platform_displacement.
Module SO := spawn_object.
Set Default Timeout 40.

(* ---- 1. lists ---- *)
Lemma flg_bit : forall a, Int.eq (Int.and a Int.one) Int.one = Z.testbit (Int.signed a) 0.
Proof.
  intros a. change (Z.testbit (Int.signed a) 0) with (Z.testbit (Int.signed a) (if zlt 0 Int.zwordsize then 0 else Int.zwordsize - 1)).
  assert (E : Int.and a Int.one = if Int.testbit a 0 then Int.one else Int.zero).
  { apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and, Int.bits_one by exact Hi. destruct (zeq i 0) as [-> | N]; cbn [proj_sumbool].
    - rewrite andb_true_r. destruct (Int.testbit a 0); [ rewrite Int.bits_one | rewrite Int.bits_zero ]; reflexivity.
    - rewrite andb_false_r. destruct (Int.testbit a 0); [ rewrite Int.bits_one; destruct (zeq i 0); [ contradiction | reflexivity ] | rewrite Int.bits_zero; reflexivity ]. }
  rewrite E. change (if zlt 0 Int.zwordsize then 0 else Int.zwordsize - 1) with 0.
  replace (Z.testbit (Int.signed a) 0) with (Int.testbit a 0) by (rewrite Int.bits_signed by lia; reflexivity).
  destruct (Int.testbit a 0); reflexivity.
Qed.
Lemma flt_all : forall (p : Z -> bool) l, Forall (fun k => p k = true) l -> filter p l = l.
Proof. intros p l F. induction F as [| k r Hk F IH]; [ reflexivity | ]. cbn [filter]. rewrite Hk, IH. reflexivity. Qed.
Lemma flt_comm : forall (p q : Z -> bool) l, filter p (filter q l) = filter q (filter p l).
Proof.
  intros p q l. induction l as [| k r IH]; [ reflexivity | ]. cbn [filter].
  destruct (p k) eqn:P, (q k) eqn:Q; cbn [filter]; rewrite ?P, ?Q, IH; reflexivity.
Qed.
Lemma all_flt : forall (B : Type) (f : Z -> option B) (p : Z -> bool) l ys, OW.all_some (map f l) = Some ys ->
  exists zs, OW.all_some (map f (filter p l)) = Some zs /\ incl zs ys /\ (length zs <= length ys)%nat
    /\ forall q : B -> bool, (forall k y, In k l -> f k = Some y -> p k = q y) -> zs = filter q ys.
Proof.
  intros B f p l. induction l as [| k r IH]; intros ys H; cbn [map OW.all_some] in H.
  - injection H as <-. exists []. cbn. split; [ reflexivity | split; [ apply incl_refl | split; [ lia | reflexivity ] ] ].
  - destruct (f k) as [y|] eqn:Fk; [ | discriminate H ]. destruct (OW.all_some (map f r)) as [ys'|]; [ | discriminate H ]. injection H as <-.
    destruct (IH ys' eq_refl) as (zs & E & I & Ln & Q). cbn [filter]. destruct (p k) eqn:P.
    + exists (y :: zs). cbn [map OW.all_some]. rewrite Fk, E. split; [ reflexivity | split; [ | split; [ cbn; lia | ] ] ].
      * intros b [<- | Ib]; [ left; reflexivity | right; exact (I b Ib) ].
      * intros q Hq. cbn [filter]. rewrite <- (Hq k y (or_introl eq_refl) Fk), P. f_equal. apply Q. intros; apply Hq; [ right | ]; assumption.
    + exists zs. split; [ exact E | split; [ intros b Ib; right; exact (I b Ib) | split; [ cbn; lia | ] ] ].
      intros q Hq. cbn [filter]. rewrite <- (Hq k y (or_introl eq_refl) Fk), P. apply Q. intros; apply Hq; [ right | ]; assumption.
Qed.
Lemma upd_in : forall (rs : list (list Z)) i l1 k l2 j, nth i rs [] = l1 ++ k :: l2 ->
  In j (concat (ObjRing.upd rs i (l1 ++ l2))) -> In j (concat rs).
Proof.
  intros rs. induction rs as [| r rs IH]; intros i l1 k l2 j E H; [ destruct i; destruct l1; discriminate E | ].
  destruct i as [| i]; cbn [ObjRing.upd concat nth] in *.
  - subst r. rewrite !in_app_iff in *. cbn [In]. tauto.
  - rewrite in_app_iff in *. destruct H as [H | H]; [ left; exact H | right; exact (IH i l1 k l2 j E H) ].
Qed.

(* the slot's cells a kept object keeps: all but the graph and list links *)
Definition sd (d n : Z) : Prop := 16 <= d /\ d + n <= 96 \/ 104 <= d /\ d + n <= 608.
Definition SdK (d : Z) : Prop := 16 <= d < 96 \/ 104 <= d < 608.
Ltac sds := cbv [sd size_chunk OW.O_CMD OW.O_FLAGS OW.O_ACTION OW.O_PREVACT OW.O_TIMER O_BSTAT O_INTST O_BROLE O_FVEL O_HRAD O_POSX O_POSZ raw RAW_OFF]; lia.

Section HU.
Variable lp : Clight.program.
Context {pf : ClearKeep.PFlag}.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).
Notation FK := (LidUnl.FK G pool).
Notation r9 := (HF.r9 pool la).
Notation act0 := (HF.act0 pool).

(* ---- 2. what a step keeps besides FK: the slots K, and gTimeStopState ---- *)
Definition KS (m0 m : mem) (j : Z) : Prop :=
  forall ch d, sd d (size_chunk ch) -> Mem.load ch m pool (j * OW.OSZ + d) = Mem.load ch m0 pool (j * OW.OSZ + d).
Definition KT (m0 m : mem) : Prop := forall bt, Genv.find_symbol G TS = Some bt -> Mem.load Mint32 m bt 0 = Mem.load Mint32 m0 bt 0.
Definition KX (K : Z -> Prop) (m0 m : mem) : Prop := (forall j, 0 <= j < OW.NSLOT -> K j -> KS m0 m j) /\ KT m0 m.
Lemma kx_off : forall m m' bt, (forall ch b z, b <> bt -> Mem.load ch m' b z = Mem.load ch m b z) -> bt <> pool ->
  Genv.find_symbol G TS <> Some bt -> KX (fun _ => True) m m'.
Proof.
  intros m m' bt L N T. split.
  - intros j _ _ ch d _. exact (L ch pool _ (not_eq_sym N)).
  - intros b Sb. apply L. intros ->. exact (T Sb).
Qed.

Lemma uo_kx : forall m rs i l1 k l2 t m' vr, Pc m -> OW.rings m pool la = Some rs -> (i < OW.NLIST)%nat -> nth i rs [] = l1 ++ k :: l2 ->
  eval_funcall function_entry2 G m (Internal SO.f_unload_object) [OW.slot_v pool k] t m' vr -> KX (fun j => j <> k) m m'.
Proof.
  intros m rs i l1 k l2 t m' vr HP R Hi El H. pose proof HP as (_ & Hphi & _ & _ & How).
  pose proof How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) in R. injection R as ->.
  destruct UnloadRows.dm_bpg as (gd & Hdm).
  destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
  pose proof Hphi as (_ & _ & _ & _ & _ & _ & Hlvl).
  pose proof (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud G m Hlvl)) as AI.
  pose proof (LidUnl.pc_nb lp bm bc oc0 SafeB m HP) as Nb.
  destruct (UnloadSharp.unload_sharp_real lp H12 pool la fl bpg Hp Hl S3 Hb m rs fs i l1 k l2 t m' vr
              (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)
              (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) Hi El
              (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C) AI Nb H)
    as (_ & _ & _ & _ & _ & U).
  assert (Ne : forall id b id' b', Genv.find_symbol G id = Some b -> Genv.find_symbol G id' = Some b' -> Pos.eqb id id' = false -> b <> b').
  { intros id b id' b' Sa Sb E ->. pose proof (Genv.genv_vars_inj G _ _ Sa Sb) as X. subst id'. rewrite Pos.eqb_refl in E. discriminate E. }
  assert (NS : forall id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) UnloadObj.ws_u = false -> CapAudio.ak lp UnloadObj.ws_u b z).
  { intros id b z Sb Q (g & Hg & Hs). pose proof (Genv.genv_vars_inj G _ _ Sb Hs) as X. subst g.
    assert (T : existsb (Pos.eqb id) UnloadObj.ws_u = true) by (apply existsb_exists; exists id; split; [ exact Hg | apply Pos.eqb_refl ]).
    rewrite T in Q. discriminate Q. }
  assert (V : forall id b, Genv.find_symbol G id = Some b -> Plt b (Mem.nextblock m))
    by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) Nb)).
  split.
  - intros j Hj Njk ch d D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Hp)). intros z' Hz.
    assert (Hk : k <> j) by exact (not_eq_sym Njk). unfold sd in D.
    unfold UnloadSharp.USK, ObjAlloc.Gkeep, ObjAlloc.GCELL, ObjAlloc.RCELL.
    split; [ | split; [ | split; [ | exact (NS _ _ _ Hp ltac:(vm_compute; reflexivity)) ] ] ].
    + right. intros d0 n0 Hin. assert (Hd : 2 <= d0 /\ d0 + n0 <= 118).
      { unfold UnloadSharp.UWL, UnloadSharp.W1L, UnloadSharp.W2L in Hin. cbn [app In] in Hin.
        repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin. }
      unfold OW.OSZ, ObjWorld.OSZ in *. destruct (Z.lt_trichotomy j k) as [Hlt | [-> | Hgt]]; [ left; nia | contradiction | right; nia ].
    + unfold OW.OSZ, ObjWorld.G_PREV, ObjWorld.G_CHILD, ObjWorld.OSZ in *. intros [(_ & j0 & _ & Q) | (E & _)].
      * destruct (Z.lt_trichotomy j0 j) as [Hlt | [-> | Hgt]]; nia.
      * exact (Ne _ _ _ _ Hp Hb ltac:(vm_compute; reflexivity) E).
    + unfold OW.OSZ, ObjWorld.O_NEXT, ObjWorld.O_PREV, ObjWorld.OSZ in *. intros [(_ & j0 & _ & Q) | [E | E]].
      * destruct (Z.lt_trichotomy j0 j) as [Hlt | [-> | Hgt]]; nia.
      * exact (Ne _ _ _ _ Hp Hl ltac:(vm_compute; reflexivity) E).
      * exact (Ne _ _ _ _ Hp S3 ltac:(vm_compute; reflexivity) E).
  - intros bt Sb. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Sb)). intros z' _.
    pose proof (Ne _ _ _ _ Sb Hp ltac:(vm_compute; reflexivity)) as N0.
    split; [ left; exact N0 | split; [ | split; [ | exact (NS _ _ _ Sb ltac:(vm_compute; reflexivity)) ] ] ].
    + intros [(E & _) | (E & _)]; [ exact (N0 E) | exact (Ne _ _ _ _ Sb Hb ltac:(vm_compute; reflexivity) E) ].
    + intros [(E & _) | [E | E]]; [ exact (N0 E) | exact (Ne _ _ _ _ Sb Hl ltac:(vm_compute; reflexivity) E) | exact (Ne _ _ _ _ Sb S3 ltac:(vm_compute; reflexivity) E) ].
Qed.

Lemma resp_kx : forall i m rs l1 k l2 t m' vr, (i < OW.NLIST)%nat -> Pc m -> OW.rings m pool la = Some rs -> nth i rs [] = l1 ++ k :: l2 ->
  eval_funcall function_entry2 G m (Internal OLP.f_set_object_respawn_info_bits) [OW.slot_v pool k; Vint (Int.repr 255)] t m' vr -> KX (fun _ => True) m m'.
Proof.
  intros i m rs l1 k l2 t m' vr Hi HP R El H.
  destruct (UnloadRows.slot_in lp pool la Hp Hl i Hi m rs l1 k l2 R El) as (Hk & Hin).
  destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m k _ t m' vr Hk H)
    as [-> | (tt & bt & o & ch & ii & Lt & Hch & Li & St)]; [ split; [ intros j _ _ ch d _ | intros b _ ]; reflexivity | ].
  destruct (UnloadRows.ow_at lp bm bc oc0 SafeB pool la Hp Hl m rs HP R) as (fl & gol & gmo & sdp & gdi & fs & S3 & C).
  destruct (OW.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ C k Hin) as (t0 & Lt0 & T1 & T2). rewrite Lt in Lt0. injection Lt0 as <-.
  assert (Q : forall id, Genv.find_symbol G id = Some bt -> existsb (Pos.eqb id) [OLP._gObjectPool; TS] = false -> bt <> pool /\ Genv.find_symbol G TS <> Some bt).
  { intros id Sb E. cbn [existsb] in E. apply orb_false_iff in E as [E1 E2]. apply orb_false_iff in E2 as [E2 _]. split.
    - intros ->. pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as X. rewrite X, Pos.eqb_refl in E1. discriminate E1.
    - intros St'. pose proof (Genv.genv_vars_inj G _ _ Sb St') as X. rewrite X, Pos.eqb_refl in E2. discriminate E2. }
  assert (B : bt <> pool /\ Genv.find_symbol G TS <> Some bt).
  { destruct Hch as [(E1 & ->) | (E2 & ->)].
    - destruct (T1 E1) as (b1 & o1 & Li1 & [(Sps & Eo) | (no1 & Gc & Ino)]); rewrite Li in Li1; injection Li1 as <- <-;
        [ exact (Q _ Sps ltac:(vm_compute; reflexivity)) | ].
      destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no2 & so2 & HPn & _ & (b2 & Hs2 & L2) & _).
      destruct Gc as (b1 & Hs1 & L1). rewrite Hs2 in Hs1. injection Hs1 as <-. rewrite L2 in L1. injection L1 as -> _.
      split; [ intros -> | intros X ]; [ pose proof (Genv.genv_symb_range _ _ Hp) as R0 | pose proof (Genv.genv_symb_range _ _ X) as R0 ]; unfold Plt, Ple in *; lia.
    - destruct (T2 E2) as (b1 & o1 & Li1 & Smo & _). rewrite Li in Li1. injection Li1 as <- <-. exact (Q _ Smo ltac:(vm_compute; reflexivity)). }
  apply (kx_off m m' bt); [ | exact (proj1 B) | exact (proj2 B) ].
  intros ch' b z N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
Qed.

(* ---- 3. the walk ---- *)
Section WALK.
Variables (m0 : mem) (rs0 : list (list Z)).
Hypothesis R0 : OW.rings m0 pool la = Some rs0.
Definition act (k : Z) : bool := match Mem.load Mint16signed m0 pool (k * OW.OSZ + OW.O_FLAGS) with Some (Vint g) => Z.testbit (Int.signed g) 0 | _ => false end.
Definition tso (m : mem) : Prop := forall bt x, Genv.find_symbol G TS = Some bt -> Mem.load Mint32 m0 bt 0 = Some (Vint x) ->
  exists y, Mem.load Mint32 m bt 0 = Some (Vint y) /\ same_t (Int.unsigned x) (Int.unsigned y).
Definition Inv (D : nat -> Prop) (m : mem) (rs : list (list Z)) : Prop :=
  (Pc m /\ OW.rings m pool la = Some rs) /\ FK m0 m /\ (forall j, In j (concat rs) -> 0 <= j < OW.NSLOT -> KS m0 m j) /\ tso m
  /\ (forall i, filter act (nth i rs []) = filter act (nth i rs0 [])) /\ (forall i, D i -> Forall (fun k => act k = true) (nth i rs [])).
Lemma tso_kt : forall m m', KT m m' -> tso m -> tso m'.
Proof. intros m m' K T bt x Sb L. destruct (T bt x Sb L) as (y & Ly & S). exists y. rewrite (K bt Sb). exact (conj Ly S). Qed.
Lemma in_ring : forall m rs i k, OW.rings m pool la = Some rs -> (i < OW.NLIST)%nat -> In k (nth i rs []) -> In k (concat rs) /\ 0 <= k < OW.NSLOT.
Proof.
  intros m rs i k R Hi I. apply in_split in I as (l1 & l2 & E). destruct (UnloadRows.slot_in lp pool la Hp Hl i Hi m rs l1 k l2 R E) as (A & B). exact (conj B A).
Qed.

Lemma inlist_inv : forall D idx m rs t m' vr, (idx < 13)%nat -> Inv D m rs ->
  eval_funcall function_entry2 G m (Internal OLP.f_unload_deactivated_objects_in_list) [ObjLoop.head_v la idx] t m' vr ->
  exists rs', Inv (fun i => D i \/ i = idx) m' rs'.
Proof.
  intros D idx m rs t m' vr Hidx HI H. assert (Hi : (idx < OW.NLIST)%nat) by (unfold OW.NLIST; exact Hidx).
  pose proof (UnloadSi.si_row_proved lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0) as Hsi.
  pose proof (UnloadPc.unl_row_proved lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0) as Hunl.
  destruct UnloadRows.dm_gco' as (gd & Hdm). destruct (linkorder_resolves_symbol lp OLP.prog _ gd (ObjPhase.LO_olp lp H12) Hdm) as (gco & Hgco).
  destruct (UnlWalk.inlist_all G (ObjLoop.cenv_olp lp H12) pool la gco (UnloadRows.Hpl lp pool la Hp Hl) Hgco idx Hi (Inv D) (fun k => act k = true))
    with (m := m) (rs := rs) (t := t) (m' := m') (vr := vr) as (rs' & HI' & Fa).
  - intros mx rx ((_ & R) & _). exact R.
  - intros mx rx k a ((_ & R) & _ & KK & _) In1 L E. destruct (in_ring mx rx idx k R Hi In1) as (Ic & Hk).
    unfold act. rewrite <- (KK k Ic Hk Mint16signed OW.O_FLAGS ltac:(sds)). rewrite L, <- flg_bit. exact E.
  - intros mx rx k my (WX & K & KK & T & Fl & Dd) In1 St.
    assert (X : KX (fun _ => True) mx my).
    { apply (kx_off mx my gco).
      - intros ch b z N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
      - intros E. rewrite E in Hgco. pose proof (Genv.genv_vars_inj G _ _ Hp Hgco) as X. vm_compute in X. discriminate X.
      - intros E. pose proof (Genv.genv_vars_inj G _ _ E Hgco) as X. vm_compute in X. discriminate X. }
    split; [ exact (UnloadRows.Wg lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 pool la gco Hp Hl Hgco idx mx rx k my WX In1 St) | split; [ | split; [ | split; [ exact (tso_kt _ _ (proj2 X) T) | exact (conj Fl Dd) ] ] ] ].
    + apply (LidUnl.FK_trans _ _ _ _ _ K). apply (LidUnl.FK_store G pool _ _ _ _ _ _ St). intros b z n Cf. left.
      exact (LidUnl.CF_ne G pool bm mx _ gco b z n (LidUnl.pc_ow lp bm bc oc0 SafeB mx (proj1 WX)) Hp Hgco ltac:(vm_compute; reflexivity) Cf).
    + intros j Ij Hj ch d Hd. rewrite (proj1 X j Hj I ch d Hd). exact (KK j Ij Hj ch d Hd).
  - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K & KK & T & Fl & Dd) El Ina Lg Hc.
    destruct (UnloadRows.Wresp lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsi pool la gco Hp Hl Hgco idx Hi
                b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Lg Hc) as (WY & Lg' & Ina').
    rewrite (ObjLoop.fun_olp lp H12 _ _ UnloadRows.dm_resp b fd Hs Hf) in Hc.
    pose proof (resp_kx idx mx rx l1 k l2 t1 my vr1 Hi (proj1 WX) (proj2 WX) El Hc) as X.
    split; [ | exact (conj Lg' Ina') ]. split; [ exact WY | split; [ | split; [ | split; [ exact (tso_kt _ _ (proj2 X) T) | exact (conj Fl Dd) ] ] ] ].
    + apply (LidUnl.FK_trans _ _ _ _ _ K).
      exact (LidUnl.resp_fk lp H12 bm bc oc0 SafeB pool Hp la gco idx mx rx l1 k l2 t1 my vr1 Hl Hi Hgco (proj1 WX) (proj2 WX) El Hc).
    + intros j Ij Hj ch d Hd. rewrite (proj1 X j Hj I ch d Hd). exact (KK j Ij Hj ch d Hd).
  - intros b fd Hs Hf mx rx l1 k l2 t1 my vr1 (WX & K & KK & T & Fl & Dd) El Ina Hc.
    pose proof (UnloadRows.Wunl lp H12 bm bc oc0 SafeB Hunl pool la Hp Hl idx Hi b fd Hs Hf mx rx l1 k l2 t1 my vr1 WX El Ina Hc) as WY.
    rewrite (ObjPhase.fun_of lp SO.prog _ _ (linked12_LO_spawn_object lp H12) UnloadObj.dm_uo b fd Hs Hf) in Hc.
    pose proof (uo_kx mx rx idx l1 k l2 t1 my vr1 (proj1 WX) (proj2 WX) Hi El Hc) as X.
    destruct (in_ring mx rx idx k (proj2 WX) Hi ltac:(rewrite El; apply in_or_app; right; left; reflexivity)) as (Ic & Hk).
    assert (Ak : act k = false).
    { destruct Ina as (a & La & Ea). unfold act. rewrite <- (KK k Ic Hk Mint16signed OW.O_FLAGS ltac:(sds)).
      rewrite La, <- flg_bit. exact Ea. }
    assert (Ln : (idx < length rx)%nat) by (destruct (le_lt_dec (length rx) idx) as [L | L]; [ rewrite nth_overflow in El by exact L; destruct l1; discriminate El | exact L ]).
    split; [ exact WY | split; [ | split; [ | split; [ exact (tso_kt _ _ (proj2 X) T) | split ] ] ] ].
    + apply (LidUnl.FK_trans _ _ _ _ _ K). exact (LidUnl.unl_fk lp H12 bm bc oc0 SafeB pool Hp la mx rx idx l1 k l2 t1 my vr1 Hl (proj1 WX) (proj2 WX) Hi El Hc).
    + intros j Ij Hj ch d Hd.
      assert (Njk : j <> k).
      { intros ->. destruct (UnloadRows.ow_at lp bm bc oc0 SafeB pool la Hp Hl mx rx (proj1 WX) (proj2 WX)) as (fl & gol & gmo & sdp & gdi & fs & S3 & C).
        pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd. apply NoDup_app_remove_r in Nd. revert Nd Ij.
        clear - El. revert idx El. induction rx as [| r rx IH]; intros idx El Nd Ij; [ destruct idx; destruct l1; discriminate El | ].
        destruct idx as [| idx]; cbn [ObjRing.upd concat nth] in *.
        - subst r. rewrite <- app_assoc in Nd. cbn [app] in Nd. apply NoDup_remove_2 in Nd. apply Nd. rewrite !in_app_iff in *. tauto.
        - apply in_app_iff in Ij as [Ij | Ij].
          + assert (Ik : In k (concat rx)).
            { apply in_concat. exists (nth idx rx []). split; [ apply nth_In | rewrite El; apply in_or_app; right; left; reflexivity ].
              destruct (le_lt_dec (length rx) idx) as [L | L]; [ rewrite nth_overflow in El by exact L; destruct l1; discriminate El | exact L ]. }
            clear - Nd Ij Ik. induction r as [| a r IH]; [ destruct Ij | ]. cbn [app] in Nd. inv Nd. destruct Ij as [-> | Ij]; [ apply H1, in_or_app; right; exact Ik | exact (IH H2 Ij) ].
          + apply (IH idx El); [ | exact Ij ]. clear - Nd. induction r as [| a r IH]; [ exact Nd | ]. cbn [app] in Nd. inv Nd. exact (IH H2). }
      rewrite (proj1 X j Hj Njk ch d Hd). exact (KK j (upd_in rx idx l1 k l2 j El Ij) Hj ch d Hd).
    + intros i. rewrite <- (Fl i). destruct (Nat.eq_dec i idx) as [-> | N]; [ | rewrite ObjRing.upd_nth_ne by exact N; reflexivity ].
      rewrite ObjRing.upd_nth_eq by exact Ln. rewrite El, !filter_app. cbn [filter]. rewrite Ak. reflexivity.
    + intros i Di. pose proof (Dd i Di) as Fi. destruct (Nat.eq_dec i idx) as [-> | N]; [ | rewrite ObjRing.upd_nth_ne by exact N; exact Fi ].
      rewrite ObjRing.upd_nth_eq by exact Ln. rewrite El in Fi. apply Forall_app in Fi as [F1 F2]. inv F2. apply Forall_app. split; assumption.
  - exact HI.
  - exact H.
  - exists rs'. destruct HI' as (A1 & A2 & A3 & A4 & A5 & A6). repeat (split; [ assumption | ]). intros i [Di | ->]; [ exact (A6 i Di) | exact Fa ].
Qed.

Definition Done (n i : nat) : Prop := exists j, (j < n)%nat /\ nth j OW.upd_order 0 = Z.of_nat i.
Lemma outer_inv : forall bf fd vargs t m' vr, Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
  Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Pc m0 -> eval_funcall function_entry2 G m0 fd vargs t m' vr -> exists rs, Inv (Done 10) m' rs.
Proof.
  intros bf fd vargs t m' vr Hs Hf HP H.
  refine (UnlWalk.unload_outer_n lp H12 bm (fun n mx => exists rs, Inv (Done n) mx rs) (LidUnl.FBl lp SafeB) _ _ _ _ _ bf fd m0 vargs t m' vr Hs Hf _ H).
  - intros n mx (rx & (HX & _) & _). exact (LidUnl.pc_ow lp bm bc oc0 SafeB mx HX).
  - intros n la' idx mx t1 my vr1 Hn Hix Hidx Hl' (rx & HX) Hc. rewrite Hl in Hl'. injection Hl' as <-.
    destruct (inlist_inv (Done n) idx mx rx t1 my vr1 Hidx HX Hc) as (ry & A1 & A2 & A3 & A4 & A5 & A6). exists ry. repeat (split; [ assumption | ]).
    intros i (j & Hj & E). apply A6. destruct (Nat.eq_dec j n) as [-> | N]; [ right; rewrite Hix in E; lia | left; exists j; split; [ lia | exact E ] ].
  - intros n mx b c my (rx & (HX & RX) & K & KK & T & Fl & Dd) Hb Cv St. exists rx.
    assert (LO : forall ch b' z, b' <> b -> Mem.load ch my b' z = Mem.load ch mx b' z) by (intros ch b' z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
    assert (Np : b <> pool) by (intros E; rewrite E in Hb; pose proof (Genv.genv_vars_inj G _ _ Hp Hb) as X; vm_compute in X; discriminate X).
    assert (Nl : b <> la) by (intros E; rewrite E in Hb; pose proof (Genv.genv_vars_inj G _ _ Hl Hb) as X; vm_compute in X; discriminate X).
    split; [ split; [ exact (UnloadRows.ts_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 mx b c my HX Hb St) | ] | split; [ | split; [ | split; [ | exact (conj Fl Dd) ] ] ] ].
    + rewrite (UnloadRows.rings_off pool la mx my b LO Np Nl). exact RX.
    + apply (LidUnl.FK_trans _ _ _ _ _ K). apply (LidUnl.FK_store G pool _ _ _ _ _ _ St). intros b' z n' Cf. left.
      exact (LidUnl.CF_ne G pool bm mx _ b b' z n' (LidUnl.pc_ow lp bm bc oc0 SafeB mx HX) Hp Hb ltac:(vm_compute; reflexivity) Cf).
    + intros j Ij Hj ch d Hd. rewrite (LO _ _ _ (not_eq_sym Np)). exact (KK j Ij Hj ch d Hd).
    + intros bt x Sb L. change (Genv.find_symbol G OLP._gTimeStopState = Some bt) in Sb. rewrite Hb in Sb. injection Sb as <-. destruct (T b x Hb L) as (y & Ly & S1 & S2).
      exists c. rewrite (Mem.load_store_same _ _ _ _ _ _ St). split; [ reflexivity | ]. rewrite (Cv y Ly).
      assert (Z1 : forall n1, 0 < n1 < 32 -> Z.testbit (Int.unsigned (Int.and y (Int.not Int.one))) n1 = Z.testbit (Int.unsigned y) n1).
      { intros n1 Hn. change (Int.testbit (Int.and y (Int.not Int.one)) n1 = Int.testbit y n1). change 32 with Int.zwordsize in Hn.
        rewrite Int.bits_and, Int.bits_not, Int.bits_one by lia. destruct (zeq n1 0); [ lia | ]. cbn [proj_sumbool negb]. apply andb_true_r. }
      split; rewrite Z1 by (unfold T_REQ, T_ACT; lia); assumption.
  - intros n b mx my (Hbf & Hsf) (rx & (HX & RX) & K & KK & T & Fl & Dd) (g & Hc & Hsy & Hgb) U. exists rx.
    assert (LO : forall ch b' z, b' <> b -> Plt b' (Genv.genv_next G) -> Mem.load ch my b' z = Mem.load ch mx b' z).
    { intros ch b' z N P. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ P (LidUnl.pc_nb lp bm bc oc0 SafeB mx HX)) | intros; exact N ]. }
    assert (Gn : forall id b', Genv.find_symbol G id = Some b' -> forall ch z, Mem.load ch my b' z = Mem.load ch mx b' z).
    { intros id b' Sb ch z. pose proof (Genv.genv_symb_range _ _ Sb) as Rg. apply LO; [ intros ->; unfold Plt, Ple in *; lia | exact Rg ]. }
    pose proof (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g mx my b Hc Hsy Hgb U Hsf _ _ (ClearKeep.ps_map lp mx my) HX) as HY.
    split; [ split; [ exact HY | ] | split; [ | split; [ | split; [ | exact (conj Fl Dd) ] ] ] ].
    + assert (Nb : forall id b', Genv.find_symbol G id = Some b' -> b' <> b) by (intros id b' Sb ->; pose proof (Genv.genv_symb_range _ _ Sb) as Rg; unfold Plt, Ple in *; lia).
      apply (ObjAlloc.rings_keep pool la (fun b' _ => b' <> b)) with (m := mx); [ intros; exact (Nb _ _ Hp) | intros; exact (Nb _ _ Hl) | exact (UnloadRows.Hpl lp pool la Hp Hl) | exact U | exact RX ].
    + apply (LidUnl.FK_trans _ _ _ _ _ K). apply (LidUnl.FK_unch G pool _ mx my (LidUnl.pc_nb lp bm bc oc0 SafeB mx HX) Hp U).
      intros b' z n' i Cf _ ->.
      assert (NSy : forall id, Genv.find_symbol G id = Some b -> False).
      { intros id Hs'. pose proof (Genv.genv_symb_range _ _ Hs') as R. unfold Plt, Ple in *. lia. }
      destruct Cf as [(id & _ & Hs') | [(no & (b1 & Hs1 & L1) & _) | [(-> & _) | (no & (b1 & Hs1 & L1) & _)]]]; [ exact (NSy _ Hs') | | exact (NSy _ Hp) | ].
      all: exact (BlindKeep.rch g mx Hc Mint32 b1 0 b no (BlindKeep.mp_sym lp g Hsy _ _ Hs1) L1 Hgb).
    + intros j Ij Hj ch d Hd. rewrite (Gn _ _ Hp). exact (KK j Ij Hj ch d Hd).
    + refine (tso_kt mx my _ T). intros bt Sb. exact (Gn _ _ Sb _ _).
  - intros n mx m1 b (rx & (HX & _) & _) Ha. pose proof HX as ((_ & _ & HM) & Hphi & _).
    pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
    pose proof (Mem.alloc_result _ _ _ _ _ Ha) as Eb. subst b.
    split; [ split | ].
    + exact Hgn.
    + intros Hsf. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB mx HM _ Hsf)).
    + exact (ObjPhase.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Ha).
  - exists rs0. split; [ exact (conj HP R0) | split; [ apply LidUnl.FK_refl | split; [ intros j _ _ ch d _; reflexivity | split; [ | split; [ reflexivity | intros i (j & Hj & _); lia ] ] ] ] ].
    intros bt x _ L. exists x. split; [ exact L | split; reflexivity ].
Qed.

(* ---- 4. what H reads after it ---- *)
Lemma ks_cm : forall m j ch d, KS m0 m j -> sd d (size_chunk ch) -> CM.load ch m pool (j * OW.OSZ + d) = CM.load ch m0 pool (j * OW.OSZ + d).
Proof. intros m j ch d K D. rewrite !CM.load_eq. exact (K ch d D). Qed.
Lemma ks_kd : forall m j, KS m0 m j -> LidUpd.KDg pool j SdK m0 m.
Proof.
  intros m j K ch d x W L. rewrite (K ch d); [ exact L | ]. pose proof (size_chunk_pos ch).
  pose proof (W d ltac:(lia)) as Q1. pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as Q2. unfold SdK, sd in *.
  destruct (Z_le_gt_dec 104 d) as [A | A]; [ right; lia | left; split; [ lia | ] ]. destruct (Z_le_gt_dec (d + size_chunk ch) 96) as [B | B]; [ exact B | ].
  pose proof (W 96 ltac:(lia)) as Q3. cbv beta in Q3. lia.
Qed.
Lemma fk_gl : forall m, FK m0 m -> forall ch id z, In id LidUnl.fk_ids -> gl G m ch id z = gl G m0 ch id z.
Proof.
  intros m (_ & L) ch id z I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. apply L. left. exists id. exact (conj I S).
Qed.
Lemma fk_cut : forall m z, RenderKeep.phiw lp bm m0 -> FK m0 m -> rd_cut G m0 = Some z -> rd_cut G m = Some z.
Proof.
  intros m z Ph K V. unfold rd_cut in *. rewrite (fk_gl m K) by inl. destruct (gl G m0 Mint32 CA._gCamera 0) as [[| i | | | | b o]|] eqn:E; try discriminate V; [ exact V | ].
  unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E. rewrite CM.load_eq in V |- *.
  rewrite (proj2 K); [ exact V | ]. right. right. right. exists o. split; [ exists bg; exact (conj Sg E) | split; [ exact (cam_dyn lp bm m0 Ph bg b o Sg E) | split; [ reflexivity | split; [ reflexivity | ] ] ] ].
  destruct (Mem.load Mint8unsigned m0 b (Ptrofs.unsigned o + C_CUT)) eqn:L; [ | discriminate V ].
  apply Mem.load_valid_access in L. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ exact L | constructor ].
Qed.
Lemma fk_sf : forall m, OW.obj_w G bm m0 -> FK m0 m -> SF lp m0 m.
Proof.
  intros m O K. pose proof K as (_ & L). pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & Gs & Gn & Ly & W).
  assert (Lh : forall id b o, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b o = Mem.load Mint32 m0 b o).
  { intros id b o I Sb. apply L. left. exists id. split; [ right; right; apply in_or_app; left; exact I | exact Sb ]. }
  assert (KN : same_pps lp m0 m).
  { intros id b z I Sb. apply L. left. exists id. split; [ destruct I as [<- | [<- | [<- | []]]]; inl | exact Sb ]. }
  destruct (plt P (Mem.nextblock m0)) as [V | V].
  - apply (sf_mk lp bm m0 m O KN).
    + intros P' no' Gn' ch z Hz. apply L. right. left. exists no'. split; [ exact Gn' | split; [ exact Hz | ] ].
      destruct Gn as (b1 & S1 & L1). destruct Gn' as (b2 & S2 & L2). rewrite S1 in S2. injection S2 as <-. rewrite L1 in L2. injection L2 as <- _. exact V.
    + intros id b o hd I Sb Ld. left. rewrite <- (Lh id b o I Sb). exact Ld.
  - assert (Xl : forall hd s l, OW.swalk P no m0 OW.SFUEL hd = Some l -> Forall (OW.surf_obj_at P so p1 m0) l -> on_list m hd s -> False).
    { intros hd s l Wl Fl Ol. pose proof (LidUnl.ol_back G pool m0 m P no K Gn hd s Ol _ l Wl) as O0. pose proof (OW.swalk_on_list P no m0 hd s O0 _ l Wl) as Is.
      destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & _ & Ob). apply V.
      destruct Ob as [Lx | (k' & _ & Lx & _)]; apply Mem.load_valid_access in Lx; eapply Mem.valid_access_valid_block; (eapply Mem.valid_access_implies; [ exact Lx | constructor ]). }
    assert (X : forall id b o hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b o = Some hd -> on_list m hd s -> False).
    { intros id b o hd s I Sb Ld Ol. rewrite (Lh id b o I Sb) in Ld. destruct (W id b _ hd I Sb Ld) as (l & Wl & Fl). exact (Xl hd s l Wl Fl Ol). }
    split.
    + intros s (hd & (id & b & o & I & Sb & Ld) & Ol). destruct (X id b _ hd s I Sb Ld Ol).
    + intros id b o hd s I Sb Ld Ol. destruct (X id b o hd s I Sb Ld Ol).
    + apply (sns_back lp bm m0 m O KN). intros P' no' _. right. intros b z hd s Sb Ld Ol.
      rewrite (KN _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sb) in Ld. destruct (W HF.SC._gStaticSurfacePartition b z hd ltac:(inl) Sb Ld) as (l & Wl & Fl).
      exact (Xl hd s l Wl Fl Ol).
    + intros X0 Z0 f Ys z (bp & hd & Sb & Ld & T). exfalso. destruct (W _ bp z hd (or_introl eq_refl) Sb Ld) as (l & Wl & Fl).
      assert (H0 : exists s, on_list m0 hd s) by (inversion T; subst; eexists; eapply ol_here; eassumption). destruct H0 as (s & O0).
      pose proof (OW.swalk_on_list P no m0 hd s O0 _ l Wl) as Is. destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & _ & Ob). apply V.
      destruct Ob as [Lx | (k' & _ & Lx & _)]; apply Mem.load_valid_access in Lx; eapply Mem.valid_access_valid_block; (eapply Mem.valid_access_implies; [ exact Lx | constructor ]).
Qed.

Variables (m : mem) (rs : list (list Z)).
Hypothesis HI : Inv (Done 10) m rs.
Hypothesis HPc : Pc m0.
Lemma done_ring : forall i, (exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat i) -> nth i rs [] = filter act (nth i rs0 []).
Proof. intros i D. destruct HI as (_ & _ & _ & _ & Fl & Dd). rewrite <- (Fl i). symmetry. apply flt_all. exact (Dd i D). Qed.
Lemma d9 : exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat 9.
Proof. exists 1%nat. split; [ lia | reflexivity ]. Qed.
Lemma d4 : exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat 4.
Proof. exists 5%nat. split; [ lia | reflexivity ]. Qed.
Lemma ks_ring : forall i k, (i < OW.NLIST)%nat -> In k (nth i rs []) -> KS m0 m k.
Proof.
  intros i k Hi I. pose proof HI as ((_ & R) & _ & KK & _). destruct (in_ring m rs i k R Hi I) as (Ic & Hk). exact (KK k Ic Hk).
Qed.
Lemma rr_drop : forall i id l, (i < OW.NLIST)%nat -> (exists j, (j < 10)%nat /\ nth j OW.upd_order 0 = Z.of_nat i) -> ring_runs G m0 pool la i id = Some l ->
  ring_runs G m pool la i id = Some (filter act l) /\ forall k, In k (filter act l) -> KS m0 m k.
Proof.
  intros i id l Hi D H. pose proof HI as ((_ & R) & _). unfold ring_runs in *. rewrite (ObjLoop.rings_nth _ _ _ _ R0 i Hi) in H. injection H as <-.
  rewrite (ObjLoop.rings_nth _ _ _ _ R i Hi). pose proof (done_ring i D) as E.
  assert (F : filter (fun k => OW.runs G pool m k id) (nth i rs []) = filter act (filter (fun k => OW.runs G pool m0 k id) (nth i rs0 []))).
  { rewrite flt_comm, <- E. apply filter_ext_in. intros k I. unfold OW.runs, OW.ld32. rewrite (ks_cm m k _ _ (ks_ring i k Hi I)) by sds. reflexivity. }
  split; [ rewrite F; reflexivity | ]. intros k I. rewrite <- F in I. apply filter_In in I as [I _]. exact (ks_ring i k Hi I).
Qed.
Lemma lid_ks : forall k, KS m0 m k -> rd_lid m pool k = rd_lid m0 pool k.
Proof. intros k S. unfold rd_lid, OW.ld32. cbv zeta. rewrite !(ks_cm m k _ _ S) by sds. reflexivity. Qed.
Lemma bud_ks : forall k, KS m0 m k -> rd_bud m pool k = rd_bud m0 pool k.
Proof. intros k S. unfold rd_bud. cbv zeta. rewrite !(ks_cm m k _ _ S) by sds. reflexivity. Qed.
Lemma act_live : forall k l, rd_lid m0 pool k = Some l -> act k = live l.
Proof.
  intros k l H. unfold rd_lid in H. cbv zeta in H. destruct (OW.ld32 m0 pool _) as [[]|]; try discriminate H. unfold act. rewrite CM.load_eq in H.
  destruct (Mem.load Mint16signed m0 pool (k * OW.OSZ + OW.O_FLAGS)) as [[]|]; cbn [zs] in H; try discriminate H.
  repeat match type of H with match ?a with _ => _ end = Some _ => destruct a; try discriminate H end. injection H as <-. reflexivity.
Qed.

Lemma tm_ok : tso m -> forall tm, zu (gl G m0 Mint32 object_list_processor._gTimeStopState 0) = Some tm ->
  exists t, zu (gl G m Mint32 object_list_processor._gTimeStopState 0) = Some t /\ same_t tm t.
Proof.
  intros T tm E. unfold gl in E |- *. unfold tso, TS in T. destruct (Genv.find_symbol G object_list_processor._gTimeStopState) as [bt|]; [ | discriminate E ].
  rewrite CM.load_eq in E |- *. specialize (T bt).
  destruct (Mem.load Mint32 m0 bt 0) as [[| x | | | |]|]; cbn [zu] in E; try discriminate E.
  destruct (T x eq_refl eq_refl) as (y & Ly & S). exists (Int.unsigned y). rewrite Ly. cbn [zu]. split; [ reflexivity | ].
  assert (E1 : Int.unsigned x = tm) by congruence. rewrite <- E1. exact S.
Qed.
Lemma view_drop : forall v, rd_view G m0 = Some v -> exists t bs, dok v t bs /\ rd_view G m = Some (drop v t bs).
Proof.
  intros v V. pose proof HI as ((HP & R) & K & _ & T & _). pose proof HPc as (_ & Ph & _). pose proof (LidUnl.pc_ow lp bm bc oc0 SafeB m0 HPc) as O.
  destruct (gmo_slot lp bm pool la Hp Hl m0 O) as (km & Hk & Mo).
  unfold rd_view in *. rewrite Hp, Hl in *. unfold rd_unl in *.
  assert (GE : forall ch id z, In id LidUnl.fk_ids -> gl G m ch id z = gl G m0 ch id z) by exact (fk_gl m K).
  assert (E1 : forall ch z, gl G m ch save_file._gCurrSaveFileNum z = gl G m0 ch save_file._gCurrSaveFileNum z) by (intros; apply GE; inl).
  assert (E2 : forall ch z, gl G m ch save_file._gCurrCourseNum z = gl G m0 ch save_file._gCurrCourseNum z) by (intros; apply GE; inl).
  assert (E3 : forall ch z, gl G m ch save_file._gSaveBuffer z = gl G m0 ch save_file._gSaveBuffer z) by (intros; apply GE; inl).
  assert (E4 : forall ch z, gl G m ch object_list_processor._gMarioObject z = gl G m0 ch object_list_processor._gMarioObject z) by (intros; apply GE; inl).
  assert (E5 : forall ch z, gl G m ch CA._gCutsceneTimer z = gl G m0 ch CA._gCutsceneTimer z) by (intros; apply GE; inl).
  assert (E6 : forall ch z, gl G m ch CA._sCutsceneShot z = gl G m0 ch CA._sCutsceneShot z) by (intros; apply GE; inl).
  assert (E7 : forall ch z, gl G m ch CA._sObjectCutscene z = gl G m0 ch CA._sObjectCutscene z) by (intros; apply GE; inl).
  assert (E8 : forall ch z, gl G m ch CA._gRecentCutscene z = gl G m0 ch CA._gRecentCutscene z) by (intros; apply GE; inl).
  assert (E9 : forall ch z, gl G m ch level_update._gMarioStates z = gl G m0 ch level_update._gMarioStates z) by (intros; apply GE; inl).
  rewrite E1, E2, E4, !E9, E5, E6, E7, E8.
  assert (E3' : forall z, zu (gl G m Mint8unsigned save_file._gSaveBuffer z) = zu (gl G m0 Mint8unsigned save_file._gSaveBuffer z)) by (intros; rewrite E3; reflexivity).
  destruct (zs (gl G m0 _ save_file._gCurrSaveFileNum 0)); [ | discriminate V ]. destruct (zs (gl G m0 _ save_file._gCurrCourseNum 0)); [ | discriminate V ].
  rewrite E3'. clear E1 E2 E3 E3' E4 E5 E6 E7 E8 E9 GE.
  rewrite Mo in V |- *. unfold OW.slot_v in V |- *. cbv beta iota in V |- *.
  rewrite Ptrofs.unsigned_repr in V |- * by (rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia).
  assert (Ps : forall d, d = O_POSX \/ d = O_POSZ -> CM.load Mfloat32 m pool (km * OW.OSZ + d) = CM.load Mfloat32 m0 pool (km * OW.OSZ + d)).
  { intros d D. rewrite !CM.load_eq. apply (proj2 K). right. right. left. split; [ reflexivity | exists km; split; [ exact Hk | ] ].
    destruct D as [-> | ->]; cbv [O_POSX O_POSZ raw RAW_OFF OW.OSZ size_chunk]; lia. }
  rewrite !Ps by tauto.
  assert (Tm : forall tm, zu (gl G m0 Mint32 object_list_processor._gTimeStopState 0) = Some tm -> exists t, zu (gl G m Mint32 object_list_processor._gTimeStopState 0) = Some t /\ same_t tm t).
  { exact (tm_ok T). }
  repeat match type of V with
  | match zu (gl G m0 Mint32 object_list_processor._gTimeStopState 0) with _ => _ end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (zu (gl G m0 Mint32 object_list_processor._gTimeStopState 0)) as [tm|]; [ | discriminate V ]. destruct (Tm tm eq_refl) as (t & -> & St).
  destruct (rd_cut G m0) as [cut|] eqn:Cu; [ | discriminate V ]. rewrite (fk_cut m cut Ph K Cu).
  repeat match type of V with
  | match ring_runs _ _ _ _ 9 _ with _ => _ end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (ring_runs G m0 pool la 9 OW.LIDS) as [lk|] eqn:R9; [ | discriminate V ]. destruct (ring_runs G m0 pool la 4 BUDS) as [bk|] eqn:R4; [ | discriminate V ].
  destruct (rr_drop 9 _ lk ltac:(unfold OW.NLIST; lia) d9 R9) as (-> & K9). destruct (rr_drop 4 _ bk ltac:(unfold OW.NLIST; lia) d4 R4) as (-> & K4).
  rewrite (map_ext_in _ (rd_lid m0 pool) (filter act lk)) by (intros k I; exact (lid_ks k (K9 k I))).
  rewrite (map_ext_in _ (rd_bud m0 pool) (filter act bk)) by (intros k I; exact (bud_ks k (K4 k I))).
  destruct (OW.all_some (map (rd_lid m0 pool) lk)) as [ls|] eqn:Al; [ | discriminate V ]. destruct (OW.all_some (map (rd_bud m0 pool) bk)) as [bs|] eqn:Ab; [ | discriminate V ].
  destruct (all_flt _ _ act lk ls Al) as (zs1 & -> & _ & _ & Q). rewrite (Q live) by (intros k y _; exact (act_live k y)).
  destruct (all_flt _ _ act bk bs Ab) as (zs2 & -> & I2 & L2 & _). injection V as <-.
  exists t, zs2. split; [ exact (conj (proj1 St) (conj (proj2 St) (conj I2 L2))) | reflexivity ].
Qed.

Lemma places_drop : LP.places G m0 -> LP.places G m.
Proof.
  intros (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-.
  destruct (rr_drop 9 _ lk ltac:(unfold OW.NLIST; lia) d9 RL) as (EL & KL). destruct (rr_drop 9 _ bk ltac:(unfold OW.NLIST; lia) d9 RB) as (EB & KB).
  exists pool, la, (filter act lk), (filter act bk). repeat (split; [ assumption | ]).
  split; intros j Ij; [ pose proof (KL j Ij) as S | pose proof (KB j Ij) as S ]; pose proof (ks_kd m j S) as KJ; apply filter_In in Ij as [Ij _].
  - destruct (HL j Ij) as (x & y & z & l1 & I & Rl & Pd & (Sc & St) & PG). exists x, y, z, l1. rewrite (lid_ks j S).
    split; [ exact I | split; [ exact Rl | split; [ exact (LU.plw_kd SdK _ m0 m KJ ltac:(unfold SdK, LU.PRd; intros; lia) Pd) | split; [ split | ] ] ] ].
    + exact (LU.scl_kd SdK m0 m _ KJ ltac:(unfold SdK; intros; lia) Sc).
    + exact (LU.stf_kd SdK m0 m KJ ltac:(unfold SdK; intros; lia) St).
    + intros Lv1. destruct (PG Lv1) as (P0 & P1).
      split; [ exact (LU.psf_kd SdK m0 m 0 _ _ KJ ltac:(unfold SdK; intros; lia) P0) | exact (LU.psf_kd SdK m0 m 1 _ _ KJ ltac:(unfold SdK; intros; lia) P1) ].
  - destruct (HB j Ij) as (x & y & z & l1 & I & Rl & Pd & Sc & BB). exists x, y, z, l1. rewrite (lid_ks j S).
    split; [ exact I | split; [ exact Rl | split; [ exact (LU.plw_kd SdK _ m0 m KJ ltac:(unfold SdK, LU.PRd; intros; lia) Pd) | split ] ] ].
    + intros A T. exact (LU.scl_kd SdK m0 m _ KJ ltac:(unfold SdK; intros; lia) (Sc A T)).
    + exact (LU.bxs_kd SdK m0 m _ _ KJ ltac:(unfold SdK, LU.PRb; intros; lia) BB).
Qed.
Lemma r9_drop : forall k, r9 m0 k -> act0 m0 k -> r9 m k /\ act0 m k.
Proof.
  intros k (rs1 & R1 & I) (g & Lg & Bg). rewrite R0 in R1. injection R1 as <-. pose proof HI as ((_ & R) & _).
  assert (I' : In k (nth 9 rs [])) by (rewrite (done_ring 9 d9); apply filter_In; split; [ exact I | unfold act; rewrite Lg; exact Bg ]).
  split; [ exists rs; exact (conj R I') | ]. exists g. split; [ | exact Bg ]. rewrite (ks_ring 9 k ltac:(unfold OW.NLIST; lia) I') by sds. exact Lg.
Qed.
End WALK.
End HU.

(* ---- 5. the two holes ---- *)
Section HOLES.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation core := (HF.core lp SavePin.Y_FL).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation S1 := (HF.S1 lp pool la).
Notation r9 := (HF.r9 pool la).
Notation act0 := (HF.act0 pool).

Theorem h_unload : forall bf fd m0 vargs t m vr v,
  Genv.find_symbol G OLP._unload_deactivated_objects = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  An m0 -> HH Sn1 m0 -> rd_view G m0 = Some v -> eval_funcall function_entry2 G m0 fd vargs t m vr ->
  (exists t1 bs, dok v t1 bs /\ rd_view G m = Some (drop v t1 bs)) /\ LP.places G m /\ ds G m /\ (forall k, off_box G pool m0 k -> off_box G pool m k)
  /\ (forall k, r9 m0 k -> act0 m0 k -> r9 m k /\ act0 m k)
  /\ (forall s, on_part G m s -> on_part G m0 s /\ sobj m s = sobj m0 s) /\ HF.stat0 lp m /\ SavePin.pins SavePin.Y_FL G m.
Proof.
  intros bf fd m0 vargs t m vr v S F HA HB V E. destruct HB as (((Hh & Pl) & Sc0 & Sa) & _). pose proof (HF.an_pc lp bm bc oc0 SafeB m0 HA) as HP.
  pose proof (HF.an_ow lp bm bc oc0 SafeB m0 HA) as O.
  assert (R : exists rs0, OW.rings m0 pool la = Some rs0).
  { pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & S1' & S2 & _ & _ & _ & _ & _ & C). rewrite Hp in S1'. injection S1' as <-. rewrite Hl in S2. injection S2 as <-.
    exists rs. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C). }
  destruct R as (rs0 & R0).
  destruct (@outer_inv lp ClearKeep.pf_off H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 pool la Hp Hl m0 rs0 R0 bf fd vargs t m vr S F HP E) as (rs & HI).
  pose proof (fk_sf lp bm pool m0 m O (proj1 (proj2 HI))) as Sf.
  split; [ exact (@view_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI HP v V) | ].
  split; [ exact (@places_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI Pl) | ].
  split; [ exact (sf_dsall lp m0 m Sf (proj1 Hh)) | split; [ intros k Ob; exact (sf_off lp pool m0 m k Sf Ob) | ] ].
  split; [ exact (@r9_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI) | ].
  split; [ intros s Os; exact (sf_sobj lp m0 m s Sf Os) | split; [ exact (sf_stat lp m0 m Sf Sc0) | ] ].
  refine (SavePin.pins_gl G m0 m _ _ _ _ _ _ Sa).
  - intros id x [-> | ->] L; (rewrite (fk_gl lp pool m0 m (proj1 (proj2 HI))); [ exact L | inl ]).
  - destruct (@view_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI HP v V) as (t1 & bs & _ & V1).
    rewrite (SavePin.view_cut G m _ V1), (SavePin.view_cut G m0 v V). reflexivity.
  - destruct (@view_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI HP v V) as (t1 & bs & _ & V1).
    rewrite (SavePin.view_obj G m _ V1), (SavePin.view_obj G m0 v V). reflexivity.
  - intros x L. unfold SavePin.hgt in *. rewrite (fk_gl lp pool m0 m (proj1 (proj2 HI))); [ exact L | inl ].
  - intros x. apply SavePin.hob_mk; [ intros y L; rewrite (fk_gl lp pool m0 m (proj1 (proj2 HI))); [ exact L | inl ] | ].
    intros p k Sp Hk _ L. rewrite Hp in Sp. injection Sp as <-. rewrite <- L. apply (proj2 (proj1 (proj2 HI))). right. right. left. split; [ reflexivity | exists k; split; [ exact Hk | ] ].
    unfold OW.OSZ; cbn [size_chunk]; lia.
  - destruct (@view_drop lp ClearKeep.pf_off bm bc oc0 SafeB pool la Hp Hl m0 rs0 R0 m rs HI HP v V) as (t1 & bs & _ & V1).
    apply (SavePin.low_vw G m0 m v _ V V1); [ | exact (fun X => X) ]. unfold SavePin.low_at. change (entry (HF.drop v t1 bs)) with (entry v). cbn [HF.drop v_unl v_lids].
    destruct (v_lids v) as [| l r]; [ exact (fun X => X) | intros X; apply andb_prop in X as (X & _); rewrite X; reflexivity ].
Qed.

Definition mpl_ids : list ident := ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool].
Theorem h_mplat2 : forall bf fd m vargs t m' vr v,
  Genv.find_symbol G OLP._update_mario_platform = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  An m -> core m -> rd_view G m = Some v -> eval_funcall function_entry2 G m fd vargs t m' vr ->
  (core m' /\ rd_view G m' = Some v /\ (S1 m -> S1 m') /\ (forall k, r9 m k -> r9 m' k)
  /\ (gplat G m' = Some nul \/ exists s x, on_part G m s /\ sobj m s = Some x /\ gplat G m' = Some x)
  /\ (near (v_ox v) (v_oz v) = true -> gplat G m' = Some nul))
  /\ SV lp pool m m' /\ SF lp m m' /\ (forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) mpl_ids = false -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
  /\ (forall j, Mem.load Mint32 m' pool (j * OW.OSZ + 400) = Mem.load Mint32 m pool (j * OW.OSZ + 400)).
Proof.
  intros bf fd m vargs t m' vr v S F HA Hc V E. pose proof (HF.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (HF.an_pc lp bm bc oc0 SafeB m HA) as HP.
  pose proof HP as (Mk & Ph & _).
  rewrite (HF.mp_fun lp H12 bf fd S F) in E.
  pose proof (OP.funcall_nil_args G m PDg.f_update_mario_platform vargs t m' vr eq_refl E) as Va. subst vargs.
  destruct (MplatKeep.mplat_eff lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 m t m' vr E Mk O) as (_ & _ & pool' & k & Sp' & Hk & _ & Eff).
  change (Genv.find_symbol G OLP._gObjectPool = Some pool') in Sp'. rewrite Hp in Sp'. injection Sp' as <-.
  assert (Pg : exists bgp, Genv.find_symbol G PDg._gMarioPlatform = Some bgp).
  { destruct (linkorder_resolves_symbol lp PDg.prog PDg._gMarioPlatform (Gvar PDg.v_gMarioPlatform) (linked12_LO_platform_displacement lp H12) eq_refl) as (b & Hb). exists b. exact Hb. }
  destruct Pg as (bgp & Sg). destruct (Eff bgp Sg) as (L & _).
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> ~ FloorList.is_static G b /\ b <> bgp /\ b <> pool).
  { intros b N. split; [ intros (id & _ & Hs) | split; intros -> ].
    - pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
    - pose proof (Genv.genv_symb_range _ _ Sg) as R. unfold Plt, Ple in *. lia.
    - pose proof (Genv.genv_symb_range _ _ Hp) as R. unfold Plt, Ple in *. lia. }
  assert (Kd : forall ch b z, Ple (Genv.genv_next G) b -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros ch b z N. destruct (Dy b N) as (A & B & C). exact (L ch b z A B (or_introl C)). }
  assert (Kg : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) (ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool]) = false ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b Sb Q ch z. rewrite existsb_app in Q. apply orb_false_iff in Q as [Q1 Q2]. cbn [existsb] in Q2. apply orb_false_iff in Q2 as [Q2 Q3]. apply orb_false_iff in Q3 as [Q3 _].
    apply L; [ exact (MplatKeep.not_static lp id b Sb Q1) | | left ]; intros ->.
    - pose proof (Genv.genv_vars_inj G _ _ Sb Sg) as X. rewrite X, Pos.eqb_refl in Q2. discriminate Q2.
    - pose proof (Genv.genv_vars_inj G _ _ Sb Hp) as X. rewrite X, Pos.eqb_refl in Q3. discriminate Q3. }
  assert (Kgl : forall id ch z, existsb (Pos.eqb id) (ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool]) = false -> gl G m' ch id z = gl G m ch id z).
  { intros id ch z Q. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:Sb; [ | reflexivity ]. rewrite !CM.load_eq. exact (Kg id b Sb Q ch z). }
  assert (Sv : SV lp pool m m').
  { constructor.
    - intros id b Hi Sb ch z. apply (Kg id b Sb). pose proof (proj1 (forallb_forall (fun j => negb (existsb (Pos.eqb j) (ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool]))) vids) ltac:(vm_compute; reflexivity) id Hi) as Q.
      cbv beta in Q. apply negb_true_iff in Q. exact Q.
    - intros ch z _. apply Kgl. vm_compute. reflexivity.
    - apply HoldSame.sp_pd. intros ch j d D. apply L; [ exact (MplatKeep.not_static lp _ pool Hp ltac:(vm_compute; reflexivity)) | exact (MplatKeep.sym_ne lp _ _ _ _ Hp Sg ltac:(vm_compute; reflexivity)) | right ].
      unfold pd, OW.OSZ in *. change ObjWorld.OSZ with 608. pose proof (size_chunk_pos ch). destruct (Z.lt_trichotomy j k) as [Hlt | [-> | Hgt]]; [ left; nia | lia | right; nia ].
    - unfold rd_cut. rewrite Kgl by (vm_compute; reflexivity). destruct (gl G m Mint32 CA._gCamera 0) as [[| | | | | cb co]|] eqn:Lc; try reflexivity.
      unfold gl in Lc. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sc; [ | discriminate Lc ]. rewrite CM.load_eq in Lc.
      rewrite !CM.load_eq, Kd; [ reflexivity | exact (cam_dyn lp bm m Ph bg cb co Sc Lc) ]. }
  assert (Sf : SF lp m m').
  { apply (sc_sf lp bm m m' O). intros ch b z [(id & Hi & Sb) | (no & (bg & Sn & Ln) & _)].
    - apply (Kg id b Sb). pose proof (proj1 (forallb_forall (fun j => negb (existsb (Pos.eqb j) (ff_statics ++ [PDg._gMarioPlatform; OLP._gObjectPool]))) (surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: part_ids)) ltac:(vm_compute; reflexivity) id Hi) as Q.
      cbv beta in Q. apply negb_true_iff in Q. exact Q.
    - exact (Kd ch b z (pool_dyn lp bm m O bg b no Sn Ln)). }
  assert (K4 : forall j, Mem.load Mint32 m' pool (j * OW.OSZ + 400) = Mem.load Mint32 m pool (j * OW.OSZ + 400)).
  { intros j. apply L; [ exact (MplatKeep.not_static lp _ pool Hp ltac:(vm_compute; reflexivity)) | exact (MplatKeep.sym_ne lp _ _ _ _ Hp Sg ltac:(vm_compute; reflexivity)) | right ].
    unfold OW.OSZ. change ObjWorld.OSZ with 608. cbn [size_chunk]. lia. }
  split; [ | exact (conj Sv (conj Sf (conj Kg K4))) ].
  destruct (view_t lp pool la Hp Hl m v V) as (T0 & X0 & Z0).
  assert (V' : rd_view G m' = Some v).
  { rewrite (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O Sv V); [ destruct v; reflexivity | | | ]; unfold TS, MS in *; rewrite Kgl by (vm_compute; reflexivity); assumption. }
  assert (Ky : forall x, SavePin.hgt G m = Some x -> SavePin.hgt G m' = Some x) by (intros x X; unfold SavePin.hgt in *; rewrite Kgl by (vm_compute; reflexivity); exact X).
  pose proof Hc as (((Hds & v1 & pl & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  destruct (gmo_slot lp bm pool la Hp Hl m O) as (km & Hkm & Mo). unfold gl in Mo. destruct (Genv.find_symbol G OLP._gMarioObject) as [bgmo|] eqn:Sm; [ | discriminate Mo ]. rewrite CM.load_eq in Mo.
  destruct (LidFloor.view_pos G m v bgmo pool km V Sm Hkm Mo) as (Lx & Lz).
  pose proof (LidFloor.mplat_hit lp H12 bm m t m' vr pool bgmo km _ _ E (LidUnl.pc_nb lp bm bc oc0 SafeB m HP) O Hp Sm Hkm Mo Lx Lz bgp Sg) as Hit.
  assert (Gp : gplat G m' = Mem.load Mint32 m' bgp 0) by (unfold gplat, gl; rewrite Sg, CM.load_eq; reflexivity).
  split; [ exact (hs_core lp pool la Hp Hl m m' v v Sv Sf Hc V V' Hv eq_refl (fun A B => conj A B) (sv_sav lp pool Hp m m' Sv Ky (SavePin.low_vw G m m' v v V V' (fun X => X) (fun X => X)))) | split; [ exact V' | ] ].
  split; [ exact (hs_S1 lp pool la Hl m m' v v Sv Sf V V' eq_refl) | split; [ intros j; exact (sv_r9 lp pool la Hl m m' j Sv) | ] ].
  rewrite Gp. split.
  - destruct Hit as [Z | (hd & s & h & x & FH & Ol & _ & So & Lp)]; [ left; exact Z | right ]. exists s, x. split; [ exists hd; exact (conj (floor_head_part _ _ _ FH) Ol) | exact (conj So Lp) ].
  - intros Nr. destruct Hit as [Z | (hd & s & h & x & FH & Ol & Ht & So & Lp)]; [ exact Z | ].
    rewrite (LidPlat.near_hit G m hd s _ _ h Hds FH Ol Nr Ht) in So. injection So as <-. exact Lp.
Qed.
Theorem h_mplat : forall bf fd m vargs t m' vr v,
  Genv.find_symbol G OLP._update_mario_platform = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  An m -> core m -> rd_view G m = Some v -> eval_funcall function_entry2 G m fd vargs t m' vr ->
  core m' /\ rd_view G m' = Some v /\ (S1 m -> S1 m') /\ (forall k, r9 m k -> r9 m' k)
  /\ (gplat G m' = Some nul \/ exists s x, on_part G m s /\ sobj m s = Some x /\ gplat G m' = Some x)
  /\ (near (v_ox v) (v_oz v) = true -> gplat G m' = Some nul).
Proof. intros bf fd m vargs t m' vr v S F HA Hc V E. exact (proj1 (h_mplat2 bf fd m vargs t m' vr v S F HA Hc V E)). Qed.
End HOLES.
