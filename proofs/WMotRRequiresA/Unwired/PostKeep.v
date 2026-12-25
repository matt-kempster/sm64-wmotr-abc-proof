(* ======================================================================= *)
(* PostKeep.v -- UNWIRED: BhvStep.post_keep, PROVED from ObjFlags.FLG: the  *)
(* code of cur_obj_update after the script loop (COU_POST) keeps the        *)
(* objects phase's invariant (GOAL 2 objects, 2026-12-25).                  *)
(*   TailRun.tail_run gives m -> mC -> m' (own slot, values, one counter). *)
(*   The ghost follows by ObjRows.fol (g's VM cells, mC's rest):            *)
(*     generic script   GsfrKeep.gsfr_pc (any flags);                       *)
(*     pinned script    PreKeep.hole_pc: FLG clears the moving flags, so    *)
(*                      only the gfx copies [26, 44), the face angles       *)
(*                      [208, 220), the timer cells and the render / active *)
(*                      flags change; at Mario's slot not the gfx copies;   *)
(*     the cannon       the same, from ObjInv.GPN's frame-boundary ghost    *)
(*                      (the tail's timer step is post_apt).                *)
(*   The room counter: ClearKeep.gstore_keep.                               *)
(* The step's ghost fact X must imply FLG (Xf) and be carried by a step     *)
(* that keeps the rings, the commands, the time stop and FLG (Xs).          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require FpuFloor ObjWorld PollKeep ClearKeep BhvStep ObjExit ObjFamily BhvKeep
  ObjSelf ObjFrame NvTab SpawnNv GsfrKeep SlotHole ObjInv ObjRows EnvSwap PreKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjFlags TailFoot TailPe PostWalk TailRun.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module PR := PreKeep.
Module PO := PostWalk.
Module TR := TailRun.
Module OF := ObjFlags.
Notation NoP := (fun _ : block => False).

(* ---- what a pinned slot's tail may write ---- *)
Definition PH (i : Z) : Prop := PO.TH i \/ PO.LH i \/ 26 <= i < 44 \/ 208 <= i < 220.
Lemma ph_B : forall i, PH i -> 0 <= i < OW.OSZ.
Proof. unfold PH, PO.TH, PO.LH, OW.OSZ. intros; lia. Qed.
Lemma ph_R : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ PH i.
Proof. unfold SlotHole.RDn, PH, PO.TH, PO.LH. intros; lia. Qed.
Lemma ph_S : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ PH i.
Proof. unfold SlotHole.SPW, PH, PO.TH, PO.LH. intros; lia. Qed.
Lemma ph_X : forall i, PH i -> TR.HX ObjFrame.XBn i /\ ~ 500 <= i < 502.
Proof.
  intros i H. split; [ split; [ exact (ph_B i H) | ] | unfold PH, PO.TH, PO.LH in H; lia ]. intros r Hr. unfold PH, PO.TH, PO.LH in H.
  unfold ObjFrame.XBn in Hr. cbn [In] in Hr.
  repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr.
Qed.
Lemma hol_pin : forall i, TR.Hol PO.XBp i -> PH i.
Proof.
  intros i [H | [H | (B & N)]]; [ left; exact H | right; left; exact H | right; right ].
  pose proof (N (0, 26) ltac:(unfold PO.XBp; cbn [In]; tauto)). pose proof (N (44, 208) ltac:(unfold PO.XBp; cbn [In]; tauto)).
  pose proof (N (220, 608) ltac:(unfold PO.XBp; cbn [In]; tauto)). cbn [fst snd] in *. lia.
Qed.
Lemma hol_pin0 : forall i, TR.Hol TailFoot.XBf i -> PH i /\ ~ 36 <= i < 40.
Proof.
  intros i H. assert (K : PO.TH i \/ PO.LH i \/ 208 <= i < 220).
  { destruct H as [H | [H | (B & N)]]; [ left; exact H | right; left; exact H | right; right ].
    pose proof (N (0, 208) ltac:(unfold TailFoot.XBf; cbn [In]; tauto)).
    pose proof (N (220, 608) ltac:(unfold TailFoot.XBf; cbn [In]; tauto)). cbn [fst snd] in *. lia. }
  unfold PH, PO.TH, PO.LH in *. lia.
Qed.
(* any flags: XBg and the delay timer *)
Definition XBq : list (Z * Z) := TailFoot.XBg ++ [(500, 502)].
Lemma mid_q : PO.mid_ck PO.kb_any XBq (TailFoot.T_gen ++ TailFoot.T_face ++ TailFoot.T_gfx) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hol_gen : forall i, TR.Hol XBq i -> (TR.HX ObjFrame.XBn i /\ ~ 500 <= i < 502) /\ ~ 276 <= i < 288.
Proof.
  intros i [H | [H | (B & N)]].
  - split; [ apply ph_X; left; exact H | unfold PO.TH in H; lia ].
  - split; [ apply ph_X; right; left; exact H | unfold PO.LH in H; lia ].
  - split; [ split; [ split; [ exact B | ] | ] | ].
    + intros r Hr. apply N. apply in_or_app. left. apply in_or_app. left. exact Hr.
    + apply (N (500, 502)). apply in_or_app. right. left. reflexivity.
    + apply (N (276, 288)). apply in_or_app. left. apply in_or_app. right. cbn [In]. tauto.
Qed.

(* the flag bits the tail tests, from the script's mask *)
Lemma kb_pin_ok : forall f, Int.and f OF.MOVES = Int.zero ->
  forall k b, PO.kb_pin k = Some b -> TailPe.Bf (Int.sign_ext 16 f) k = b.
Proof.
  intros f Hf k b H. unfold PO.kb_pin in H. destruct (existsb (Z.eqb k) [1; 2; 9; 11]) eqn:E; [ | discriminate H ].
  injection H as <-. apply existsb_exists in E as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. cbn [In] in Hx.
  destruct Hx as [<- | [<- | [<- | [<- | []]]]]; (apply (TR.bf_off OF.MOVES f _ Hf); vm_compute; reflexivity).
Qed.
Lemma kb_pin0_ok : forall f, Int.and f OF.MOVES0 = Int.zero ->
  forall k b, PO.kb_pin0 k = Some b -> TailPe.Bf (Int.sign_ext 16 f) k = b.
Proof.
  intros f Hf k b H. unfold PO.kb_pin0 in H. destruct (existsb (Z.eqb k) [0; 1; 2; 9; 11]) eqn:E; [ | discriminate H ].
  injection H as <-. apply existsb_exists in E as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. cbn [In] in Hx.
  destruct Hx as [<- | [<- | [<- | [<- | [<- | []]]]]]; (apply (TR.bf_off OF.MOVES0 f _ Hf); vm_compute; reflexivity).
Qed.
Lemma flg_sp' : forallb (fun s => existsb (Pos.eqb s) BhvStep.sp_scripts) OF.flg_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sp_split : forallb (fun s => Pos.eqb s OW.REDS || existsb (Pos.eqb s) OW.sp_scripts) BhvStep.sp_scripts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ex_in : forall s l, existsb (Pos.eqb s) l = true <-> In s l.
Proof.
  intros s l. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply Pos.eqb_eq in E. subst x. exact Hx.
  - intros H. exists s. split; [ exact H | apply Pos.eqb_refl ].
Qed.
Lemma reds_tab : In OW.REDS OW.tab_scripts.
Proof. apply ex_in. vm_compute. reflexivity. Qed.
(* special is a property of the family *)
Lemma sp_fam : forall s0 st, ObjFamily.Qfam s0 st -> existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = true ->
  existsb (Pos.eqb s0) BhvStep.sp_scripts = true.
Proof.
  intros s0 st HQ H. apply ex_in in H. pose proof (proj1 (forallb_forall _ _) sp_split _ H) as E. cbv beta in E.
  apply orb_prop in E as [E | E].
  - apply Pos.eqb_eq in E. rewrite (proj1 (ObjFamily.Qfam_tab s0 st OW.REDS reds_tab HQ) E).
    exact (proj1 BhvKeep.red_mario_sp).
  - apply ex_in in E. pose proof (proj1 (ObjFamily.Qfam_sp s0 st HQ) E) as E0.
    exact (proj1 (forallb_forall _ _) GsfrKeep.sp_sub s0 E0).
Qed.

(* the room counters are globals no clause reads *)
Lemma ctrs_ok : forallb (fun i => ClearKeep.gs_ok i && negb (existsb (Pos.eqb i) PK.ow_ids)
   && negb (existsb (Pos.eqb i) (map v_s vm_tab ++ ObjWorld.BH3))
   && negb (existsb (Pos.eqb i) [OLP._gObjectPool; BS._gCurBhvCommand; BS._gCurrentObject; OLP._gObjectListArray; surface_load._gTimeStopState]))
  PO.CTRS = true.
Proof. vm_compute. reflexivity. Qed.

(* slot oc's VM state survives any change off its VM cells [460, 500)
   (ObjStep.vo_unch, stated below ObjStep) *)
Lemma vo_un : forall lp pool oc m m1 st0, (List.length (v_k st0) <= 8)%nat ->
  Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) m m1 ->
  BhvStep.Vo lp pool oc m st0 -> BhvStep.Vo lp pool oc m1 st0.
Proof.
  intros lp pool oc m m1 st0 Hk0 U' HV. destruct HV as ((b & Hb & Hl) & Hsi & Hk).
  split; [ exists b; split; [ exact Hb | ] | split ].
  - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hl).
    intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. lia.
  - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ Hsi).
    intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_SIDX, OW.O_CMD in *. lia.
  - intros j f Hj. pose proof (Hk j f Hj) as Hf.
    assert (Hlt : (j < List.length (v_k st0))%nat) by (apply nth_error_Some; rewrite Hj; discriminate).
    assert (R : forall i, oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) <= i
                < oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st0)) - 1 - Z.of_nat j) + size_chunk Mint32 ->
                pool = pool /\ oc + OW.O_CMD <= i < oc + OW.O_CMD + 40).
    { intros i Hi. split; [ reflexivity | ]. cbn [size_chunk] in Hi. unfold OW.O_STK, OW.O_CMD in *. lia. }
    destruct f as [s0 i0 |];
      [ destruct Hf as (b0 & Hb0 & Hl0); exists b0; split; [ exact Hb0 | ] | destruct Hf as (c & Hl0); exists c ];
      exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U' R Hl0).
Qed.

Lemma runs_eq : forall (ge : genv) pool m m1 k s, OW.ld32 m1 pool (k * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) ->
  OW.runs ge pool m1 k s = OW.runs ge pool m k s.
Proof. intros ge pool m m1 k s E. unfold OW.runs. rewrite E. reflexivity. Qed.
Lemma runs_vo : forall lp pool k m st s, BhvStep.Vo lp pool (k * OW.OSZ) m st ->
  (OW.runs (lp_ge lp) pool m k s = true <-> v_s st = s).
Proof.
  intros lp pool k m st s ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. split.
  - intros R. destruct (Genv.find_symbol (lp_ge lp) s) as [b' |] eqn:Hs; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst b'. exact (Genv.genv_vars_inj _ _ _ Hb Hs).
  - intros <-. rewrite Hb. apply Pos.eqb_refl.
Qed.

(* FLG across a step that keeps the rings and the commands: each slot's
   field 1 is kept, or the clause holds there outright *)
Lemma flg_tr_g : forall (ge : genv) pool, Genv.find_symbol ge OLP._gObjectPool = Some pool -> forall g g1,
  (forall la, Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
  (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
  (forall j, 0 <= j -> OF.flg_at ge pool g1 j
     \/ Mem.load Mint32 g1 pool (j * OW.OSZ + OF.O_OFLAGS) = Mem.load Mint32 g pool (j * OW.OSZ + OF.O_OFLAGS)) ->
  OF.FLG ge g -> OF.FLG ge g1.
Proof.
  intros ge pool Hpool g g1 R C L. apply OF.flg_ext. intros pool' la rs' Sp Sl R1. rewrite Hpool in Sp. injection Sp as <-.
  assert (Hpl : pool <> la) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool Sl) as E; vm_compute in E; discriminate E).
  exists rs'. split; [ rewrite <- (R la Sl); exact R1 | ]. intros k Hk.
  pose proof (BhvKeep.ring_rng g1 pool la rs' k Hpl R1 Hk) as (Rk & _).
  destruct (L k Rk) as [F | E]; [ left; exact F | right ].
  split; [ exact Hk | split; [ | exact E ] ]. intros s _ Rs. rewrite <- (runs_eq ge pool g g1 k s (C k)). exact Rs.
Qed.

Section POST.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Hypothesis Hbg : bcc <> go.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  (* PERF TRAP: declaring  In st0 vm_tab  itself as a section hypothesis
     hangs here (its type is head-normalized: the whole table) *)
  Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
  Lemma Hst0 : In st0 vm_tab.
  Proof using Hst0'. destruct Hst0' as (s & <- & H). exact H. Qed.
  Hypothesis Xr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
  Hypothesis Xf : forall g, X g -> OF.FLG G g.
  Hypothesis Xs : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> (OF.FLG G g -> OF.FLG G g1) -> X g -> X g1.
  Notation cur := (BhvStep.cur go pool oc).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation GR := (ObjRows.GR lp pool oc bcc nb0).
  (* the ghost takes mC's bytes but at the cursor and slot k0's cells
     [460, 502) (the whole of BhvStep.Pfr's hole: the tail never writes the
     delay timer) *)
  Notation folv g m1 := (ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42).

  Lemma Koc : 0 <= oc <= 145312.
  Proof using Hk0. clear - Hk0. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
  Lemma sne : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 -> id1 <> id2 -> b1 <> b2.
  Proof using Type. clear. intros id1 id2 b1 b2 H1 H2 N ->. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)). Qed.

  Notation flg_tr := (flg_tr_g G pool Hpool).

  (* ---- the ghost at the loop's exit: a frame-boundary ghost g0, equal
     to the followed ghost g off the timer cells ---- *)
  Definition NF (g0 g m : mem) (sg : vst) : Prop :=
    Pobjc g0 /\ Vo g0 sg /\ X g0 /\ PR.CH pool k0 PO.TH NoP g0 g /\ GR g m /\ cur m /\ Ple nb0 (Mem.nextblock m)
    /\ In sg vm_tab /\ v_s sg = v_s st0.
  Definition side (st sg : vst) (g0 g m : mem) : Prop :=
    (v_s st0 <> OW.CANS /\ g = g0 /\ sg = st0 /\ (ObjInv.inP st -> ObjInv.inP st0) /\ ObjInv.HLk st0 pool oc st m)
    \/ (v_s st0 = OW.CANS /\ ((ObjInv.R8n st0 /\ sg = st0) \/ sg = ObjInv.s8)
        /\ exists a p t, OW.can_apt g pool oc a p t
             /\ OW.can_apt g0 pool oc a (fst (ObjInv.post_apt a p t)) (snd (ObjInv.post_apt a p t))).

  Lemma nf_in : forall st m, BhvStep.ext st ->
    ObjInv.INVxk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X st m -> exists g0 g sg, NF g0 g m sg /\ side st sg g0 g m.
  Proof using All.
    intros st m Hx (HA & HB). destruct (Pos.eq_dec (v_s st0) OW.CANS) as [E | N].
    - destruct (HA E) as (Hn & Hc & g & (g1 & a & p & t & H8 & U & NB & A1 & A2 & NV) & Hgr).
      assert (C : PR.CH pool k0 PO.TH NoP g1 g).
      { split; [ | split; [ exact NV | exact NB ] ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
        intros b o Hb _ (Eb & Ho). apply Hb. split; [ exact Eb | ]. unfold PO.TH.
        unfold OW.O_TIMER, OW.O_PREVACT, RAW_OFF in Ho. lia. }
      destruct H8 as [(R8 & Hp & HV & HX) | (Hp & HV & HX)].
      + exists g1, g, st0. split; [ exact (conj Hp (conj HV (conj HX (conj C (conj Hgr (conj Hc (conj Hn (conj Hst0 eq_refl)))))))) | ].
        right. split; [ exact E | split; [ left; exact (conj R8 eq_refl) | exists a, p, t; exact (conj A1 A2) ] ].
      + exists g1, g, ObjInv.s8. split; [ exact (conj Hp (conj HV (conj HX (conj C (conj Hgr (conj Hc (conj Hn (conj ObjInv.s8_tab (eq_sym E))))))))) | ].
        right. split; [ exact E | split; [ right; reflexivity | exists a, p, t; exact (conj A1 A2) ] ].
    - destruct (HB N) as (Hn & Hc & Hcp & Hh & g & Hg & Hgr).
      destruct Hg as [(_ & Hp & HV & HX) | [(Hw & _) | [(E & _) | [(E & _) | (E & _)]]]];
        [ | exfalso; exact (ObjInv.ext_nW st Hx Hw) | exfalso; exact (N E) .. ].
      exists g, g, st0. split; [ exact (conj Hp (conj HV (conj HX (conj (PR.ch_refl _ _ _ _ g) (conj Hgr (conj Hc (conj Hn (conj Hst0 eq_refl)))))))) | ].
      left. exact (conj N (conj eq_refl (conj eq_refl (conj Hcp Hh)))).
  Qed.

  (* ---- the exit ---- *)
  Lemma nf_out : forall st m g sg, Pobjc g -> Vo g sg -> X g -> GR g m -> cur m -> Ple nb0 (Mem.nextblock m) ->
    (v_s st0 <> OW.CANS /\ sg = st0 /\ (ObjInv.inP st -> ObjInv.inP st0) /\ ObjInv.HLk st0 pool oc st m)
    \/ (v_s st0 = OW.CANS /\ ((ObjInv.R8n st0 /\ sg = st0) \/ sg = ObjInv.s8)) ->
    ObjInv.INVok lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X st m.
  Proof using All.
    intros st m g sg Hp HV HX Hgr Hc Hn [(N & -> & Hcp & Hh) | (E & S)]; (split; intros K; [ | ]); try contradiction.
    - split; [ exact Hn | split; [ exact Hc | split; [ exact Hcp | split; [ exact Hh | ] ] ] ].
      exists g. split; [ left; split; [ intros E; contradiction | exact (conj Hp (conj HV HX)) ] | exact Hgr ].
    - split; [ exact Hn | split; [ exact Hc | exists g; split; [ | exact Hgr ] ] ].
      destruct S as [(R8 & ->) | ->]; [ left; exact (conj R8 (conj Hp (conj HV HX))) | right; exact (conj Hp (conj HV HX)) ].
  Qed.

  (* ---- values: every load-closed set of m is closed for the walker ---- *)
  Lemma lcs : forall g, Pobjc g -> NvTab.LC lp g SafeB.
  Proof using All.
    intros g ((_ & _ & HM) & _). split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
    - exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HM).
    - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HM Hb L).
  Qed.

  Lemma gr_lc : forall g0 g m S, PR.CH pool k0 PO.TH NoP g0 g -> GR g m -> Ple nb0 (Mem.nextblock m) ->
    NvTab.LC lp g0 S -> NvTab.LC lp m S.
  Proof using All.
    intros g0 g m S (_ & NV & NB) (Hgn & _ & V) Hn L.
    apply (NvTab.lc_step lp g m S (Ple_trans _ _ _ Hgn Hn) V).
    apply (NvTab.lc_step lp g0 g S); [ rewrite NB; apply Ple_refl | exact (NvTab.nvB_mono _ _ _ _ (fun b F => False_ind _ F) NV) | exact L ].
  Qed.

  Lemma rcs_m : forall g0 g m sg, NF g0 g m sg -> TR.RCs lp m.
  Proof using All.
    intros g0 g m sg (Hp & HV & HX & C & Hgr & Hcu & Hn & _).
    split; [ exists SafeB; exact (gr_lc g0 g m SafeB C Hgr Hn (lcs g0 Hp)) | ].
    intros S (Sg & _ & Sv & Sc). assert (HR : SpawnNv.R7 S m) by (split; [ exact Sv | exact Sc ]). split; [ exact HR | ].
    intros x b Hx Hs. unfold CensusV2.mem_id, NvTab.cs in Hx. cbn [existsb] in Hx. rewrite orb_false_r in Hx.
    apply Pos.eqb_eq in Hx. subst x.
    assert (HPl : S pool).
    { apply (proj2 HR go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
      apply (Sg BS._gCurrentObject go); [ vm_compute; reflexivity | exact Hgo ]. }
    destruct Hgr as (Hgn & U & _). destruct C as (U0 & _ & NB0).
    pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB g0 _ b Hp Hs) as Vb0.
    split; [ unfold Mem.valid_block in Vb0; rewrite <- NB0 in Vb0; exact (Plt_Ple_trans _ _ _ Vb0 (Ple_trans _ _ _ Hgn Hn)) | ].
    destruct Hp as (_ & _ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & CC).
    change object_list_processor._gMarioObject with mario._gMarioObject in S5.
    rewrite Hs in S5. injection S5 as <-. rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ CC) as (k & _ & L & _).
    assert (Nb : b <> bcc) by exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hs ltac:(vm_compute; reflexivity)).
    assert (Np : b <> pool) by exact (ClearKeep.symne_b _ _ _ _ _ Hpool Hs ltac:(vm_compute; reflexivity)).
    assert (Lm : Mem.load Mint32 m b 0 = Some (OW.slot_v pool k)).
    { eapply Mem.load_unchanged_on; [ exact U | | eapply Mem.load_unchanged_on; [ exact U0 | | exact L ] ].
      - intros i _. split; [ exact Nb | intros (E & _); exact (Np E) ].
      - intros i _ (E & _). exact (Np E). }
    intros v Lv. rewrite Lm in Lv. injection Lv as <-. intros bb oo E. injection E as <- _. exact HPl.
  Qed.

  (* ---- the ghost follows ---- *)
  Lemma fol_unch : forall (P : block -> Z -> Prop) g m m1, GR g m -> BhvStep.pback m m1 -> Mem.unchanged_on P m m1 ->
    Mem.unchanged_on P g (folv g m1).
  Proof using All.
    intros P g m m1 (_ & U & PB & _) PB1 P1. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (Hpb : pool <> bcc) by exact (fun E => Hbp (eq_sym E)).
    constructor.
    - rewrite ObjRows.fol_nb. apply Ple_refl.
    - intros b o k p Hs Hv'. rewrite ObjRows.fol_perm. unfold Mem.valid_block in Hv'.
      rewrite (PB1 b o k p (Plt_Ple_trans _ _ _ Hv' Lg)), (PB b o k p Hv'). tauto.
    - intros b o Hs Hr. pose proof (Mem.perm_valid_block _ _ _ _ _ Hr) as Vg.
      destruct (peq b bcc) as [-> | Hnb]; [ exact (ObjRows.fol_bc g m1 pool bcc (oc + OW.O_CMD) 42 Hpb o) | ].
      assert (Hr' : Mem.perm m b o Cur Readable) by exact (proj2 (PB b o Cur Readable Vg) Hr).
      pose proof (Mem.unchanged_on_contents _ _ _ P1 _ _ Hs Hr') as E1.
      destruct (peq b pool) as [-> | Hnp].
      + destruct (zle (oc + OW.O_CMD) o) as [L1 | L1]; [ destruct (zlt o (oc + OW.O_CMD + 42)) as [L2 | L2] | ].
        * exact (ObjRows.fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 42 o ltac:(cbn; lia)).
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (cbn; lia). rewrite E1.
          apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
          split; [ exact Hpb | intros (_ & Hz); unfold OW.O_CMD, OW.O_STK in *; lia ].
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (cbn; lia). rewrite E1.
          apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
          split; [ exact Hpb | intros (_ & Hz); unfold OW.O_CMD, OW.O_STK in *; lia ].
      + rewrite (ObjRows.fol_other g m1 pool bcc (oc + OW.O_CMD) 42 b o Hnp Hnb), E1.
        apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
        split; [ exact Hnb | intros (E & _); exact (Hnp E) ].
  Qed.

  (* no hole meets slot k0's VM cells (delay timer included) *)
  Definition HOK (H : Z -> Prop) : Prop := forall i, H i -> TR.HX ObjFrame.XBn i /\ ~ 500 <= i < 502.
  Lemma hok_vm : forall H i, HOK H -> 460 <= i < 502 -> ~ H i.
  Proof using Type.
    clear. intros H i HH Hi Hh. destruct (HH i Hh) as ((_ & N) & N2).
    pose proof (N (460, 500) ltac:(unfold ObjFrame.XBn; cbn [In]; tauto)) as N1. cbn [fst snd] in N1. lia.
  Qed.

  Lemma fol_nv : forall g m m1, GR g m -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> BhvStep.nvB (NvTab.PVr lp g) g (folv g m1).
  Proof using All.
    intros g m m1 (_ & U & PB & NC) (PB1 & NC1).
    pose proof (fun S => NvTab.lc_step lp g m S (Mem.unchanged_on_nextblock _ _ _ U) (conj PB NC)) as LS'.
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (Hpb : pool <> bcc) by exact (fun E => Hbp (eq_sym E)).
    split.
    - intros b o k p Hb. rewrite ObjRows.fol_perm. rewrite (PB1 b o k p (Plt_Ple_trans _ _ _ Hb Lg)), (PB b o k p Hb). tauto.
    - intros b o Hb Hr Hne. apply ObjRows.fol_perm in Hr as (_ & Hr1).
      assert (Hr0 : Mem.perm m b o Cur Readable) by exact (proj1 (PB1 b o Cur Readable (Plt_Ple_trans _ _ _ Hb Lg)) Hr1).
      assert (Fo : ZMap.get o ((Mem.mem_contents (folv g m1)) !! b) = ZMap.get o ((Mem.mem_contents m1) !! b)
                   \/ ZMap.get o ((Mem.mem_contents (folv g m1)) !! b) = ZMap.get o ((Mem.mem_contents g) !! b)).
      { destruct (peq b bcc) as [-> | Hnb]; [ right; exact (ObjRows.fol_bc g m1 pool bcc (oc + OW.O_CMD) 42 Hpb o) | ].
        destruct (peq b pool) as [-> | Hnp]; [ | left; exact (ObjRows.fol_other g m1 pool bcc (oc + OW.O_CMD) 42 b o Hnp Hnb) ].
        destruct (zle (oc + OW.O_CMD) o) as [L1 | L1]; [ destruct (zlt o (oc + OW.O_CMD + 42)) as [L2 | L2] | ].
        - right. exact (ObjRows.fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 42 o ltac:(cbn; lia)).
        - left. apply (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42). cbn. lia.
        - left. apply (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42). cbn. lia. }
      destruct Fo as [Fo | Fo]; [ | exfalso; exact (Hne Fo) ].
      rewrite Fo in Hne |- *.
      destruct (BhvStep.memval_eq_dec (ZMap.get o ((Mem.mem_contents m1) !! b)) (ZMap.get o ((Mem.mem_contents m) !! b))) as [E | E].
      + rewrite E in Hne |- *. apply (ObjRows.pmvok_mono (BhvStep.scr_b lp)); [ intros x Hx S HS; exact (proj1 (proj2 HS) x Hx) | exact (NC b o Hb Hr0 Hne) ].
      + apply (ObjRows.pmvok_mono (NvTab.PVr lp m)); [ intros x Hx S HS; exact (Hx S (LS' S HS)) | ].
        exact (NC1 b o (Plt_Ple_trans _ _ _ Hb Lg) Hr1 E).
  Qed.

  Lemma un_sfp : forall (H : Z -> Prop) m m1, (forall i, H i -> TR.HX ObjFrame.XBn i) -> TR.UN pool oc H m m1 ->
    Mem.unchanged_on (BhvStep.SFPn lp go pool oc m) m m1.
  Proof using All.
    intros H m m1 HH U. apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o S _ (-> & Hi).
    destruct (HH _ Hi) as (B & N). unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in S.
    rewrite (PR.Uj k0 Hk0) in S. destruct S as [(_ & [S | (r & Hr & S)]) | [E | (E & _)]].
    - apply S. unfold ObjFrame.OSZ. lia.
    - apply (N r Hr). lia.
    - exact (Hpg E).
    - exact (E eq_refl).
  Qed.

  Section STEP.
  Variables (g0 g m mC : mem) (sg : vst).
  Hypothesis HN : NF g0 g m sg.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp m) m mC.
  Hypothesis LN : Ple (Mem.nextblock m) (Mem.nextblock mC).
  Hypothesis KF : SlotHole.fb0 mC pool oc = SlotHole.fb0 m pool oc.
  Notation g2 := (folv g mC).

  Lemma st_vg : Mem.valid_block g0 pool /\ Mem.valid_block g pool /\ Mem.valid_block g bcc.
  Proof using HN Hpool Hbcc.
    destruct HN as (Hp & _ & _ & (_ & _ & NB) & _).
    pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB g0 _ _ Hp Hpool) as V. pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB g0 _ _ Hp Hbcc) as V1.
    unfold Mem.valid_block in *. rewrite NB. auto.
  Qed.

  Lemma st_gr : forall H, HOK H -> TR.UN pool oc H m mC -> GR g2 mC.
  Proof using All.
    intros H HH U. destruct HN as (_ & _ & _ & _ & Hgr & _). destruct st_vg as (_ & V & Vb).
    refine (ObjRows.fol_gr_n lp bm SafeB go pool oc bcc bcc Hpg Hbp nb0 X Hbg 42 g m mC ltac:(cbn; lia) Hgr LN _).
    intros b o Hb Hr. pose proof Hgr as (_ & Ug & _).
    assert (Vm : Mem.valid_block m b)
      by (destruct Hb as [-> | (-> & _)]; eapply Mem.valid_block_unchanged_on; eassumption).
    assert (Hs : ~ (b = pool /\ H (o - oc))).
    { intros (E & Hh). destruct Hb as [-> | (_ & Ho)]; [ exact (Hbp E) | ].
      apply (hok_vm H (o - oc) HH); [ | exact Hh ]. unfold OW.O_CMD in Ho. cbn in Ho. lia. }
    pose proof (proj2 (Mem.unchanged_on_perm _ _ _ U b o Cur Readable Hs Vm) Hr) as Hr0.
    exact (conj Hr0 (Mem.unchanged_on_contents _ _ _ U b o Hs Hr0)).
  Qed.
  Lemma st_nv : BhvStep.nvB (NvTab.PVr lp g) g g2.
  Proof using All.
    destruct HN as (_ & _ & _ & _ & Hgr & _). exact (fol_nv g m mC Hgr NV).
  Qed.
  Lemma st_lg : forall mm gg ch off, GR gg mm -> Mem.valid_block gg pool -> off + size_chunk ch <= OW.O_CMD ->
    Mem.load ch mm pool (oc + off) = Mem.load ch gg pool (oc + off).
  Proof using Hpg Hbp.
    intros mm gg ch off R V L. apply (ObjRows.ld_gr lp go pool oc bcc Hpg Hbp nb0 gg mm ch (oc + off) R V). left. clear - L. lia.
  Qed.
  Lemma st_fb : forall mm gg, GR gg mm -> Mem.valid_block gg pool -> SlotHole.fb0 mm pool oc = SlotHole.fb0 gg pool oc.
  Proof using Hpg Hbp.
    intros mm gg R V. unfold SlotHole.fb0. rewrite (st_lg mm gg Mint16signed OW.O_FLAGS R V) by (clear; unfold OW.O_FLAGS, OW.O_CMD; cbn [size_chunk]; lia).
    reflexivity.
  Qed.

  (* PERF TRAP: with the ghost written as ObjRows.fol, unification unfolds
     it; here it is any memory gn *)
  Lemma pin_core : forall gn H, (forall i, H i -> PH i) -> GR gn mC -> Mem.valid_block gn pool ->
    PR.CH pool k0 H (NvTab.PVr lp g0) g0 gn ->
    (v_s st0 = OW.MARIOS -> forall i, 36 <= i < 40 -> ~ H i) ->
    (v_s st0 = OW.CANS -> TR.APT pool k0 m mC /\ exists a p t, OW.can_apt g pool oc a p t
        /\ OW.can_apt g0 pool oc a (fst (ObjInv.post_apt a p t)) (snd (ObjInv.post_apt a p t))) ->
    Pobjc gn /\ Vo gn sg /\ X gn.
  Proof using All.
    intros gn H HP1 Hgr2 V2 CHg HM HC. pose proof HN as (Hp & HV & HX0 & C0 & Hgr & Hcu & Hn & Hsg & Es).
    destruct st_vg as (V0 & Vg & Vb).
    assert (B1 : forall i, H i -> 0 <= i < OW.OSZ) by exact (fun i Hi => ph_B i (HP1 i Hi)).
    assert (B2 : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ H i) by exact (fun a b i Hr Hi Hh => ph_R a b i Hr Hi (HP1 i Hh)).
    assert (B3 : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ H i) by exact (fun a b i Hr Hi Hh => ph_S a b i Hr Hi (HP1 i Hh)).
    pose proof (PR.h_cmd pool k0 H _ B1 B3 g0 gn CHg) as Cmd.
    pose proof (PR.h_rings lp pool k0 Hpool H _ B1 B3 g0 gn CHg) as Rng.
    assert (KT : OW.can_traj G pool g0 k0 -> OW.can_traj G pool gn k0).
    { destruct (Pos.eq_dec (v_s st0) OW.CANS) as [E | N].
      - destruct (HC E) as (HA & a & p & t & A1 & A2).
        assert (Am : OW.can_apt m pool oc a p t).
        { destruct A1 as (L1 & L2 & L3).
          split; [ | split ]; (rewrite (st_lg m g Mint32 _ Hgr Vg); [ eassumption | vm_compute; discriminate ]). }
        pose proof (HA a p t Am) as (M1 & M2 & M3). destruct A2 as (L1 & L2 & L3).
        rewrite (st_lg mC gn Mint32 _ Hgr2 V2) in M1 by (vm_compute; discriminate).
        rewrite (st_lg mC gn Mint32 _ Hgr2 V2) in M2 by (vm_compute; discriminate).
        rewrite (st_lg mC gn Mint32 _ Hgr2 V2) in M3 by (vm_compute; discriminate).
        apply (PR.traj_tr G pool g0 gn k0); [ | exact (Cmd k0) | ].
        + intros ch off Hin Hch. assert (Sz : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
          unfold O_POSX, O_POSY, O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in Hin. cbn [In] in Hin.
          apply (PR.h_k pool k0 H _ B1 B3 g0 gn CHg); rewrite ?Sz; unfold SlotHole.SPW, OW.OSZ;
            destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; lia.
        + left. intros off Hin. cbn [In] in Hin. destruct Hin as [<- | [<- | [<- | []]]];
            [ exact (eq_trans M1 (eq_sym L1)) | exact (eq_trans M2 (eq_sym L2)) | exact (eq_trans M3 (eq_sym L3)) ].
      - intros _ b o Hb L. exfalso. rewrite (Cmd k0) in L. destruct HV as ((b' & Hb' & L') & _).
        unfold OW.ld32 in L. rewrite CM.load_eq, L' in L. injection L as <- _. apply N. rewrite <- Es.
        exact (Genv.genv_vars_inj _ _ _ Hb' Hb). }
    assert (KF0 : SlotHole.fb0 gn pool oc = SlotHole.fb0 g0 pool oc).
    { rewrite <- (st_fb mC gn Hgr2 V2), KF, (st_fb m g Hgr Vg). unfold SlotHole.fb0.
      rewrite (TR.un_ld pool oc PO.TH g0 g Mint16signed OW.O_FLAGS (proj1 C0) V0) by (unfold OW.O_FLAGS, PO.TH; cbn [size_chunk]; intros; lia).
      reflexivity. }
    assert (HG0 : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
      Mem.load Mint32 g0 gmo 0 = Some (OW.slot_v pool k0) -> forall i, 36 <= i < 40 -> ~ H i).
    { intros gmo' Hs L. apply HM. rewrite <- Es.
      pose proof Hp as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
      rewrite Hpool in S1. injection S1 as <-. rewrite S5 in Hs. injection Hs as <-.
      destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Em & ((b & Sb & Lc) & _)).
      apply (runs_vo lp pool k0 g0 sg OW.MARIOS HV). unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc.
      unfold OW.sym_is, OW.MARIOS. rewrite <- Em, Sb. apply Pos.eqb_refl. }
    assert (HP2 : Pobjc gn).
    { refine (PR.hole_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym pool k0 Hpool Hk0 H (NvTab.PVr lp g0) B1 B2 B3 g0 gn CHg Hp
        (fun la rs Sl R => proj1 (Xr g0 la rs HX0 Sl R)) KT KF0 HG0 (fun b Hb => Hb SafeB (lcs g0 Hp)) _).
      intros gp Hcl Hsy b Hb. apply (Hb (fun b0 : block => gp b0 <> None)).
      split; [ intros x b0 _ Hs; exact (Hsy x b0 Hs) | split; [ intros b0 (id & _ & Hs); exact (Hsy id b0 Hs) | split ] ].
      - intros b0 Hb'. destruct (gp b0) as [[b1 d] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ Hcl E).
      - intros b0 ofs b' o' Hb' L. exact (closed_load gp g0 Mptr b0 _ _ Hcl Hb' L). }
    split; [ exact HP2 | split; [ exact (PR.h_vo lp pool k0 H _ B1 B3 g0 gn CHg sg (PK.vm_depth sg Hsg) HV) | ] ].
    refine (Xs g0 gn Hp HP2 Rng Cmd (PR.h_tsa lp pool k0 Hpool H _ g0 gn CHg) _ HX0).
    apply (flg_tr g0 gn Rng Cmd). intros j Hj. right.
    apply (PR.h_ld pool k0 H _ g0 gn CHg). intros _ i Hi Hh. pose proof (HP1 _ Hh) as Hh'.
    unfold PH, PO.TH, PO.LH, OF.O_OFLAGS, OW.OSZ in *. cbn [size_chunk] in Hi. lia.
  Qed.

  (* ---- a pinned slot ---- *)
  Theorem pin_step : forall H, (forall i, H i -> PH i) -> (forall i, PO.TH i -> H i) -> TR.UN pool oc H m mC ->
    (v_s st0 = OW.MARIOS -> forall i, 36 <= i < 40 -> ~ H i) ->
    (v_s st0 = OW.CANS -> TR.APT pool k0 m mC /\ exists a p t, OW.can_apt g pool oc a p t
        /\ OW.can_apt g0 pool oc a (fst (ObjInv.post_apt a p t)) (snd (ObjInv.post_apt a p t))) ->
    Pobjc g2 /\ Vo g2 sg /\ X g2.
  Proof using All.
    intros H HP1 HT U HM HC. pose proof HN as (Hp & HV & HX0 & C0 & Hgr & Hcu & Hn & Hsg & Es).
    destruct st_vg as (V0 & Vg & Vb).
    pose proof (st_gr H (fun i Hi => ph_X i (HP1 i Hi)) U) as Hgr2.
    assert (V2 : Mem.valid_block g2 pool) by exact Vg.
    assert (PM : forall b, NvTab.PVr lp g b -> NvTab.PVr lp g0 b).
    { intros b Hb S HS. apply (Hb S). destruct C0 as (_ & NV0 & NB0).
      apply (NvTab.lc_step lp g0 g S); [ rewrite NB0; apply Ple_refl | exact (NvTab.nvB_mono _ _ _ _ (fun b0 F => False_ind _ F) NV0) | exact HS ]. }
    assert (CH0 : PR.CH pool k0 H (NvTab.PVr lp g0) g0 g).
    { destruct C0 as (U0 & NV0 & NB0). split; [ | split; [ exact (NvTab.nvB_mono _ _ _ _ (fun b0 F => False_ind _ F) NV0) | exact NB0 ] ].
      exact (TR.un_mono pool oc PO.TH H g0 g HT U0). }
    assert (CH1 : PR.CH pool k0 H (NvTab.PVr lp g0) g g2).
    { split; [ exact (fol_unch _ g m mC Hgr (proj1 NV) U) | split; [ exact (NvTab.nvB_mono _ _ _ _ PM st_nv) | exact (ObjRows.fol_nb _ _ _ _ _ _) ] ]. }
    exact (pin_core _ H HP1 Hgr2 V2 (PR.ch_trans _ _ _ _ _ _ _ CH0 CH1) HM HC).
  Qed.

  (* ---- a generic slot, any flags ---- *)
  Theorem gen_step : forall st H, g = g0 -> sg = st0 -> ObjFamily.Qfam (v_s st0) st ->
    existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false ->
    HOK H -> (forall i, H i -> ~ 276 <= i < 288) -> TR.UN pool oc H m mC ->
    Pobjc g2 /\ Vo g2 sg /\ X g2.
  Proof using All.
    intros st H Eg Esg HQ Hgen HH HH2 U. pose proof HN as (Hp & HV & HX0 & _ & Hgr & _). rewrite <- Eg in Hp, HV, HX0. rewrite Esg in HV |- *.
    assert (U1 : Mem.unchanged_on (BhvStep.SFPn lp go pool oc g) g g2).
    { assert (UU : Mem.unchanged_on (fun b o => ~ (b = pool /\ H (o - oc))) g g2) by exact (fol_unch _ g m mC Hgr (proj1 NV) U).
      exact (un_sfp H g g2 (fun i Hi => proj1 (HH i Hi)) UU). }
    assert (UA : Mem.unchanged_on (BhvStep.AVP pool oc) g g2).
    { apply (fol_unch _ g m mC Hgr (proj1 NV)). apply (Mem.unchanged_on_implies _ _ _ _ U).
      intros b o (_ & Ho) _ (_ & Hi). apply (HH2 _ Hi). lia. }
    assert (NB : Mem.nextblock g2 = Mem.nextblock g) by exact (ObjRows.fol_nb _ _ _ _ _ _).
    assert (Hin : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
              In k0 (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])))
      by (intros la rs Sl R; exact (Xr g la rs HX0 Sl R)).
    assert (HP2 : Pobjc g2) by exact (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
      go pool k0 st0 st Hpool Hk0 g g2 Hp HV Hin HQ Hgen U1 st_nv (fun _ => UA) NB).
    split; [ exact HP2 | ].
    pose proof (GsfrKeep.rings1 lp go pool k0 st Hpool Hk0 g g2 U1 (fun _ => UA) NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool k0 st Hk0 g g2 U1 (fun _ => UA) NB) as Cmd.
    split.
    - apply (vo_un lp pool oc g g2 st0 (PK.vm_depth st0 Hst0)); [ | exact HV ].
      apply (Mem.unchanged_on_implies _ _ _ _ U1). intros b o (-> & Ho) _. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.obad.
      left. split; [ reflexivity | right ]. exists (460, 500). rewrite (PR.Uj k0 Hk0).
      split; [ unfold ObjFrame.XBn; cbn [In]; tauto | cbn [fst snd]; unfold OW.O_CMD in Ho; lia ].
    - refine (Xs g g2 Hp HP2 Rng Cmd (GsfrKeep.tsa1 lp go pool k0 Hpool g g2 U1 NB) _ HX0).
      apply (flg_tr g g2 Rng Cmd). intros j Hj. destruct (Z.eq_dec j k0) as [-> | Nj].
      + left. apply OF.flg_other. intros s Hs. destruct (OW.runs G pool g2 k0 s) eqn:R; [ exfalso | reflexivity ].
        rewrite (runs_eq G pool g g2 k0 s (Cmd k0)) in R. apply (runs_vo lp pool k0 g st0 s HV) in R. subst s.
        pose proof (proj1 (forallb_forall _ _) flg_sp' _ Hs) as K. cbv beta in K.
        rewrite ex_in in K. pose proof (proj1 (forallb_forall _ _) sp_split _ K) as E. cbv beta in E.
        apply orb_prop in E as [E | E].
        * apply Pos.eqb_eq in E. pose proof (proj2 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS reds_tab HQ) E) as E1.
          rewrite E1, (proj1 BhvKeep.red_mario_sp) in Hgen. discriminate Hgen.
        * apply ex_in in E. apply (proj2 (ObjFamily.Qfam_sp (v_s st0) st HQ)) in E.
          pose proof (proj1 (forallb_forall _ _) GsfrKeep.sp_sub _ E) as K1. cbv beta in K1. rewrite Hgen in K1. discriminate K1.
      + right. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (proj1 (proj2 st_vg))). intros i Hi. left. split; [ reflexivity | left ].
        unfold ObjSelf.own. rewrite (PR.Uj k0 Hk0). unfold ObjFrame.OSZ, OF.O_OFLAGS, OW.OSZ in *. cbn [size_chunk] in Hi. nia.
  Qed.
  End STEP.

  (* ---- the room counter ---- *)
  Lemma ctr_step : forall gg mC m' sg st, In sg vm_tab -> In st vm_tab -> Pobjc gg -> Vo gg sg -> X gg -> GR gg mC -> cur mC -> Vo mC st ->
    PO.CTR lp mC m' ->
    exists g3, Pobjc g3 /\ Vo g3 sg /\ X g3 /\ GR g3 m' /\ cur m' /\ Vo m' st /\ Mem.nextblock m' = Mem.nextblock mC
      /\ (ObjInv.HLk st0 pool oc st mC -> ObjInv.HLk st0 pool oc st m').
  Proof using All.
    intros gg mC m' sg st Hsg Hst Hp HV HX0 Hgr Hcu HVm [-> | (id & b & i & Hid & Hs & S)].
    { exists gg. exact (conj Hp (conj HV (conj HX0 (conj Hgr (conj Hcu (conj HVm (conj eq_refl (fun H => H)))))))). }
    pose proof (proj1 (forallb_forall _ _) ctrs_ok id Hid) as K. cbv beta in K.
    apply andb_prop in K as [K K4]. apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
    apply negb_true_iff in K2, K3, K4.
    assert (NE : forall x bx, In x [OLP._gObjectPool; BS._gCurBhvCommand; BS._gCurrentObject; OLP._gObjectListArray; surface_load._gTimeStopState] ->
              Genv.find_symbol G x = Some bx -> bx <> b).
    { intros x bx Hx Hb E. subst bx. assert (Ex : x = id) by exact (Genv.genv_vars_inj _ _ _ Hb Hs). subst x.
      apply ex_in in Hx. rewrite Hx in K4. discriminate K4. }
    assert (N1 : pool <> b) by (apply (NE _ _ ltac:(left; reflexivity) Hpool)).
    assert (N2 : bcc <> b) by (apply (NE _ _ ltac:(right; left; reflexivity) Hbcc)).
    assert (N3 : go <> b) by (apply (NE _ _ ltac:(right; right; left; reflexivity) Hgo)).
    destruct Hgr as (Hgn & U & V).
    destruct (ObjRows.gr_store _ _ gg mC Mint16signed b 0 (Vint i) m' U V (ObjInv.sym_valid lp bm bc oc0 SafeB gg _ _ Hp Hs) S) as (g3 & S3 & U3 & V3).
    assert (LD : forall mm mm', Mem.store Mint16signed mm b 0 (Vint i) = Some mm' -> forall ch bx z, bx <> b -> Mem.load ch mm' bx z = Mem.load ch mm bx z)
      by (intros mm mm' S0 ch bx z N; exact (Mem.load_store_other _ _ _ _ _ _ S0 _ _ _ (or_introl N))).
    assert (UU : forall mm mm', Mem.store Mint16signed mm b 0 (Vint i) = Some mm' ->
      Mem.unchanged_on (fun bx o => bx = pool) mm mm')
      by (intros mm mm' S0; apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S0); intros z _ E; exact (N1 (eq_sym E))).
    assert (VV : forall mm mm' s, In s vm_tab -> Mem.store Mint16signed mm b 0 (Vint i) = Some mm' -> Vo mm s -> Vo mm' s).
    { intros mm mm' s Hin S0 H. apply (vo_un lp pool oc mm mm' s (PK.vm_depth s Hin)); [ | exact H ].
      apply (Mem.unchanged_on_implies _ _ _ _ (UU _ _ S0)). intros bx o (E & _) _. exact E. }
    assert (HP3 : Pobjc g3).
    { pose proof Hp as (Q1 & Q2 & Q3 & Q4 & _ & Q6).
      destruct (ClearKeep.gstore_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id b Mint16signed 0 i gg g3 Hs K1 K2 K3 S3
                  (conj Q1 (conj Q2 (conj Q3 (conj Q4 Q6))))) as (P1 & P2 & P3 & P4 & P6).
      exact (conj P1 (conj P2 (conj P3 (conj P4 (conj (RenderKeep.phiw_surf_apart lp bm _ g3 P2) P6))))). }
    exists g3. split; [ exact HP3 | split; [ exact (VV _ _ _ Hsg S3 HV) | split; [ | split; [ | split; [ | split; [ exact (VV _ _ _ Hst S HVm) | split ] ] ] ] ] ].
    - assert (Rng : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g3 pool la = OW.rings gg pool la).
      { intros la Sl. apply BhvKeep.rings_link.
        - intros j _. rewrite !BhvKeep.ld32_load. split; apply (LD _ _ S3); exact N1.
        - intros z. rewrite !BhvKeep.ld32_load. apply (LD _ _ S3). apply (NE _ _ ltac:(right; right; right; left; reflexivity) Sl). }
      assert (Cmd : forall j, OW.ld32 g3 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 gg pool (j * OW.OSZ + OW.O_CMD))
        by (intros j; rewrite !BhvKeep.ld32_load; apply (LD _ _ S3); exact N1).
      refine (Xs gg g3 Hp HP3 Rng Cmd _ _ HX0).
      + unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt |] eqn:Et; [ | reflexivity ].
        rewrite (LD _ _ S3); [ reflexivity | ]. apply (NE _ _ ltac:(do 4 right; left; reflexivity) Et).
      + apply (flg_tr gg g3 Rng Cmd). intros j _. right. apply (LD _ _ S3). exact N1.
    - split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S3); exact Hgn | exact (conj U3 V3) ].
    - unfold BhvStep.cur in *. rewrite (LD _ _ S); [ exact Hcu | exact N3 ].
    - exact (Mem.nextblock_store _ _ _ _ _ _ S).
    - apply ObjInv.hl_mem. apply (ObjInv.lid_home_unch _ mC m' pool oc (UU _ _ S)). intros; reflexivity.
  Qed.

  (* ---- THE ROW ---- *)
  Theorem post_keep_pf : BhvStep.post_keep lp pool oc
    (ObjInv.INVxk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X)
    (ObjInv.INVok lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0)).
  Proof using All.
    intros b le m t le' m' out st HI HVm Hst HQ Hx H.
    pose proof (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ H (BhvStep.cou_ag b) PO.post_nofv) as H1. clear H.
    destruct (nf_in st m Hx HI) as (g0 & g & sg & HN & HS). clear HI.
    pose proof HN as (Hp & HV & HX0 & C0 & Hgr & Hcu & Hn & Hsg & Es).
    destruct (st_vg g0 g m sg HN) as (V0 & Vg & Vb).
    assert (Vm : Mem.valid_block m pool) by exact (Plt_Ple_trans _ _ _ Vg (Ple_trans _ _ _ (proj1 Hgr) Hn)).
    destruct (TR.tail_run lp H12 Hsq go pool bcc k0 Hgo Hpool Hk0 Hpg Hbp le m t le' m' out (conj Hcu Vm) (rcs_m g0 g m sg HN) H1)
      as (f & mC & Lf & (Hcu2 & _) & Ct & NV & LN & KF & HA & HU). clear H1.
    (* the footprint H of this slot's tail, and the followed ghost *)
    assert (K : exists H, HOK H /\ TR.UN pool oc H m mC
      /\ (Pobjc (folv g mC) /\ Vo (folv g mC) sg /\ X (folv g mC))
      /\ (ObjInv.HLk st0 pool oc st m -> ObjInv.HLk st0 pool oc st mC)).
    { destruct (existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts) eqn:Hgen.
      - (* pinned *)
        pose proof (sp_fam _ _ HQ Hgen) as Hsp0. pose proof (proj1 (ex_in _ _) Hsp0) as Hin0.
        pose proof (proj1 (forallb_forall _ _) OF.flg_sp _ Hin0) as Hfl. cbv beta in Hfl. apply ex_in in Hfl.
        assert (Fl : Int.and f (OF.msk (v_s st0)) = Int.zero).
        { pose proof Hp as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
          rewrite Hpool in S1. injection S1 as <-.
          pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
          destruct (Xf g0 HX0 pool la rs Hpool S2 Hr k0 (proj1 (Xr g0 la rs HX0 S2 Hr)) (v_s st0) Hfl
                      (proj2 (runs_vo lp pool k0 g0 sg _ HV) Es)) as (f' & L' & E').
          unfold OF.O_OFLAGS in L'.
          rewrite <- (TR.un_ld pool oc PO.TH g0 g Mint32 140 (proj1 C0) V0) in L' by (unfold PO.TH; cbn [size_chunk]; intros; lia).
          rewrite <- (st_lg m g Mint32 140 Hgr Vg) in L' by (unfold OW.O_CMD; cbn [size_chunk]; lia).
          rewrite Lf in L'. injection L' as ->. exact E'. }
        assert (HC : v_s st0 = OW.CANS -> TR.APT pool k0 m mC /\ exists a p t, OW.can_apt g pool oc a p t
                  /\ OW.can_apt g0 pool oc a (fst (ObjInv.post_apt a p t)) (snd (ObjInv.post_apt a p t))).
        { intros E. split; [ exact HA | ]. destruct HS as [(N & _) | (_ & _ & A)]; [ exact (False_ind _ (N E)) | exact A ]. }
        assert (HLp : forall H, (forall i, H i -> PH i) -> TR.UN pool oc H m mC -> ObjInv.HLk st0 pool oc st m -> ObjInv.HLk st0 pool oc st mC).
        { intros H HH U. apply ObjInv.hl_mem. apply (ObjInv.lid_home_unch _ m mC pool oc U).
          intros i Hi (_ & Hi'). apply HH in Hi'. unfold PH, PO.TH, PO.LH, OW.O_HOMEX, OW.O_HOMEZ, RAW_OFF in *. lia. }
        destruct (Pos.eq_dec (v_s st0) OW.MARIOS) as [Em | Nm].
        + assert (F0 : Int.and f OF.MOVES0 = Int.zero) by (rewrite Em in Fl; unfold OF.msk in Fl; rewrite Pos.eqb_refl in Fl; exact Fl).
          pose proof (HU _ _ _ PO.mid_pin0 (kb_pin0_ok f F0)) as U. pose proof (fun i Hi => proj1 (hol_pin0 i Hi)) as HH.
          exists (TR.Hol TailFoot.XBf). split; [ exact (fun i Hi => ph_X i (HH i Hi)) | split; [ exact U | split; [ | exact (HLp _ HH U) ] ] ].
          exact (pin_step g0 g m mC sg HN NV LN KF _ HH (fun i Hi => or_introl Hi) U (fun _ i Hi Hh => proj2 (hol_pin0 i Hh) Hi) HC).
        + pose proof (HU _ _ _ PO.mid_pin (kb_pin_ok f (OF.msk_moves _ _ Fl))) as U.
          exists (TR.Hol PO.XBp). split; [ exact (fun i Hi => ph_X i (hol_pin i Hi)) | split; [ exact U | split; [ | exact (HLp _ hol_pin U) ] ] ].
          exact (pin_step g0 g m mC sg HN NV LN KF _ hol_pin (fun i Hi => or_introl Hi) U (fun E => False_ind _ (Nm E)) HC).
      - (* generic *)
        assert (Nc : v_s st0 <> OW.CANS).
        { intros E. rewrite (ObjInv.Qk_can st0 st HQ E), ObjInv.P_sp in Hgen. discriminate Hgen. }
        destruct HS as [(_ & Eg & Esg & _) | (E & _)]; [ | exact (False_ind _ (Nc E)) ].
        pose proof (HU _ _ _ mid_q (fun k b0 (E : None = Some b0) => ltac:(discriminate E))) as U.
        exists (TR.Hol XBq). split; [ exact (fun i Hi => proj1 (hol_gen i Hi)) | split; [ exact U | split ] ].
        + exact (gen_step g0 g m mC sg HN NV LN KF st _ Eg Esg HQ Hgen (fun i Hi => proj1 (hol_gen i Hi)) (fun i Hi => proj2 (hol_gen i Hi)) U).
        + intros _. exact (ObjInv.hl_sp st0 pool oc st st mC HQ Hgen). }
    destruct K as (H & HH & U & (Hp2 & HV2 & HX2) & HL).
    pose proof (st_gr g0 g m mC sg HN NV LN KF H HH U) as Hgr2.
    assert (HVC : Vo mC st).
    { apply (vo_un lp pool oc m mC st (PK.vm_depth st Hst)); [ | exact HVm ].
      apply (Mem.unchanged_on_implies _ _ _ _ U). intros bx o (_ & Ho) _ (_ & Hi).
      apply (hok_vm H _ HH) in Hi; [ exact Hi | unfold OW.O_CMD in Ho; lia ]. }
    destruct (ctr_step (folv g mC) mC m' sg st Hsg Hst Hp2 HV2 HX2 Hgr2 Hcu2 HVC Ct)
      as (g3 & Hp3 & HV3 & HX3 & Hgr3 & Hcu3 & HVm' & NBm & HL3).
    split; [ | exact HVm' ].
    apply (nf_out st m' g3 sg Hp3 HV3 HX3 Hgr3 Hcu3); [ rewrite NBm; exact (Ple_trans _ _ _ Hn LN) | ].
    destruct HS as [(N & _ & Esg & Hcp & Hh) | (E & S & _)]; [ left | right; exact (conj E S) ].
    exact (conj N (conj Esg (conj Hcp (HL3 (HL Hh))))).
  Qed.
End POST.

(* ---- in the form ObjStep.cou_keeps_g asks: any ghost fact X0 carried by
   ObjStep.xf_st's steps and naming slot k's ring, with FLG added ---- *)
Theorem post_keep_flg : forall lp {pf : ClearKeep.PFlag}, linked12 lp -> FpuFloor.sqrtf_spec ->
  forall bm, Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  forall bc oc0 SafeB, Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc -> oc0 = Ptrofs.zero ->
  (forall b, BhvStep.scr_b lp b -> SafeB b) ->
  (forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b) ->
  forall go pool bcc k,
  Genv.find_symbol (lp_ge lp) BS._gCurrentObject = Some go -> Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool ->
  Genv.find_symbol (lp_ge lp) BS._gCurBhvCommand = Some bcc -> 0 <= k < OW.NSLOT ->
  forall st0 nb0 (X0 : mem -> Prop), In st0 vm_tab ->
  (forall g la rs, X0 g -> Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
     In k (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs []))) ->
  (forall g g1, ClearKeep.Pobjc lp bm bc oc0 SafeB g -> ClearKeep.Pobjc lp bm bc oc0 SafeB g1 ->
     (forall la, Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
     (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
     OW.tsa (lp_ge lp) g1 = OW.tsa (lp_ge lp) g -> X0 g -> X0 g1) ->
  BhvStep.post_keep lp pool (k * OW.OSZ)
    (ObjInv.INVxk lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 (fun g => X0 g /\ OF.FLG (lp_ge lp) g))
    (ObjInv.INVok lp bm bc oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 (fun g => X0 g /\ OF.FLG (lp_ge lp) g))
    (ObjFamily.Qfam (v_s st0)).
Proof.
  intros lp pf H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 HS1 HS2 go pool bcc k Hgo Hpool Hbcc Hk st0 nb0 X0 Hst0 Xr Xs.
  assert (NE : forall id1 id2 b1 b2, Genv.find_symbol (lp_ge lp) id1 = Some b1 -> Genv.find_symbol (lp_ge lp) id2 = Some b2 ->
            Pos.eqb id1 id2 = false -> b1 <> b2)
    by (intros id1 id2 b1 b2 H1 H2 N ->; rewrite (Genv.genv_vars_inj _ _ _ H1 H2), Pos.eqb_refl in N; discriminate N).
  apply (post_keep_pf lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 HS1 HS2 go pool bcc k Hgo Hpool Hbcc Hk
           (NE _ _ _ _ Hpool Hgo ltac:(vm_compute; reflexivity)) (NE _ _ _ _ Hbcc Hpool ltac:(vm_compute; reflexivity))
           (NE _ _ _ _ Hbcc Hgo ltac:(vm_compute; reflexivity)) st0 nb0 _ (ex_intro _ st0 (conj eq_refl Hst0))).
  - intros g la rs (H & _). exact (Xr g la rs H).
  - intros g (_ & H). exact H.
  - intros g g1 P1 P2 R C T F (H & HF). exact (conj (Xs g g1 P1 P2 R C T H) (F HF)).
Qed.
(* EOF *)
