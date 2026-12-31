(* ======================================================================= *)
(* HoldWalk.v -- the real update_terrain_objects keeps clause H.             *)
(*   sa_cur, ts_cur   TerWalk.cur_row for both loops, from HoldRow's rows    *)
(*   terrain_hold     HoldFrame's Hterrain, by TerWalk.ter_walk              *)
(* Hterow is not a new assumption: it is HeightFrame.Hobj_step_terrain, word  *)
(* for word (Pobjl there is Pobjc pf_on here).  That lemma rests on           *)
(* HeightFrame's own Section premises (Hobj_cou_t among them); it is filled   *)
(* when this file is wired in.                                                *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario surface_load behavior_script.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop StepFree ClearKeep CollWalk FpuFloor FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldTer HoldRow.
From SM64.Proofs.WMotRRequiresA Require SurfMore WallRow TerWalk LidView LidUpd SurfSame HoldBody SpawnWalk EnvUnl SavePin.
Import ListNotations.
Local Open Scope Z_scope.

Section WALK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation PW := (HoldTer.PW lp pool la).
Notation CL := (HoldTer.CL lp pool).
Notation done := (HoldRow.done lp pool la).
Hypothesis Hterow : HoldTer.ter_sp lp bm bc oc0 SafeB pool la false OLP.f_update_objects_starting_at /\ HoldTer.ter_sp lp bm bc oc0 SafeB pool la true OLP.f_update_objects_during_time_stop.
Definition PP (m : mem) : Prop := A m /\ PW m.

(* a ring's object: which script, and the slots still to run after it *)
Lemma at_ring : forall L m rs k pre post, (L = 11 \/ L = 9)%nat -> A m -> OW.rings m pool la = Some rs -> nth L rs [] = pre ++ k :: post ->
  0 <= k < OW.NSLOT /\ In k (nth L rs []) /\ nxt k (TerWalk.todo L rs (k :: post)) (TerWalk.todo L rs post)
  /\ (OW.runs G pool m k OW.COINF = true \/ L = 9%nat /\ (OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true)).
Proof.
  (* not from the row: TurnRow proves the row with this *)
  clear Hterow. intros L m rs k pre post HL HA Rg E. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & _).
  assert (I : In k (nth L rs [])) by (rewrite E; apply in_or_app; right; left; reflexivity).
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite Rg in R1. injection R1 as <-.
  destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  split; [ exact (LidView.ring_rng pool la m rs L k Rg ltac:(unfold OW.NLIST; destruct HL as [-> | ->]; lia) I) | split; [ exact I | split ] ].
  - unfold TerWalk.todo. destruct HL as [-> | ->]; cbn [Nat.eqb].
    + split; [ | auto ]. intros j J. split; [ exact J | intros ->; exact (CollWalk.nodup_disj rs 9 11 k Nr ltac:(discriminate) J I) ].
    + pose proof (CollWalk.nodup_nth rs 9 Nr) as N9. rewrite E in N9. apply NoDup_remove_2 in N9. split.
      * intros j J. split; [ right; exact J | intros ->; apply N9; apply in_or_app; right; exact J ].
      * intros j [<- | J] N; [ destruct (N eq_refl) | exact J ].
  - destruct (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) as (T1 & T2 & _).
    assert (HL' : (L = 9 \/ L = 11)%nat) by tauto. destruct (T2 L k HL' I) as [R | [R | R]]; [ right | right | left; exact R ].
    + split; [ | auto ]. apply (T1 L k I). unfold OW.sdyn. rewrite R. discriminate.
    + split; [ | auto ]. apply (T1 L k I). unfold OW.sdyn. destruct (OW.runs G pool m k OW.BOXS); [ discriminate | rewrite R; discriminate ].
Qed.
Lemma cu_out : forall L rs m' post, done rs (TerWalk.todo L rs post) m' ->
  PW m' /\ (forall rs', OW.rings m' pool la = Some rs' -> nth 9 rs' [] = nth 9 rs []) /\ CL (TerWalk.todo L rs post) m'.
Proof. intros L rs m' post (H1 & H2 & H3). auto. Qed.
(* what the terrain row assumes, at every object of the walk: PW has it *)
Lemma pw_qt : forall m, PW m -> StepFree.Qt G m.
Proof. intros m (_ & _ & P & S & _). exact (conj (HoldFrame.s1_nr9 lp pool la Hp Hl m S) (HoldFrame.pl_pl9 lp pool la Hp Hl m P)). Qed.
Lemma kb_v : forall m k, 0 <= k < OW.NSLOT -> (OW.tsa G m = false -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS) ->
  forall j, OW.tsa G m = false -> 0 <= j < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool j -> OW.ctrv G m + OW.sdyn G pool m j <= OW.NS + OW.DS.
Proof. intros m k Hk K j T Hj E. rewrite <- (CollWalk.slot_inj pool k j Hk Hj E). exact (K T). Qed.
Lemma to_v : forall L m rs k pre post, (L = 11 \/ L = 9)%nat -> OW.rings m pool la = Some rs -> nth L rs [] = pre ++ k :: post -> 0 <= k < OW.NSLOT ->
  CL (TerWalk.todo L rs (k :: post)) m ->
  forall j rs', OW.rings m pool la = Some rs' -> In j (nth 9 rs' []) -> OW.slot_v pool k = OW.slot_v pool j -> HoldTer.to_run lp pool j m.
Proof.
  clear Hterow. intros L m rs k pre post HL Rg E Hk HC j rs' Rg' I Ej. rewrite Rg in Rg'. injection Rg' as <-.
  exists (TerWalk.todo L rs (k :: post)). split; [ | exact HC ]. unfold TerWalk.todo. destruct HL as [-> | ->]; cbn [Nat.eqb]; [ exact I | ].
  left. exact (CollWalk.slot_inj pool k j Hk (LidView.ring_rng pool la m rs 9 j Rg ltac:(unfold OW.NLIST; lia) I) Ej).
Qed.
Lemma sa_cur : TerWalk.cur_row lp bm PP CL false OLP.f_update_objects_starting_at.
Proof.
  intros L hd v k pre post rs pool1 la1 le m t le' m' out HL (HA & HP) Ts In' Vb Kb Q1 Q2 Rg E Ev HC Hv Ho Hx.
  rewrite Hp in Q1. injection Q1 as <-. rewrite Hl in Q2. injection Q2 as <-. subst v.
  destruct (at_ring L m rs k pre post HL HA Rg E) as (Hk & I & Nx & Sc).
  destruct (proj1 Hterow hd _ le m t le' m' out HA HP Ts In' Vb (kb_v m k Hk Kb) (to_v L m rs k pre post HL Rg E Hk HC) Hv Ho Hx) as (HA' & In2 & Tp).
  assert (Il : L = 9%nat -> In k (TerWalk.todo L rs (k :: post))) by (intros ->; left; reflexivity).
  assert (D : done rs (TerWalk.todo L rs post) m').
  { assert (R : HoldRow.RUN lp bm pool la bc oc0 SafeB k m m') by (eapply sa_run; eassumption).
    destruct Sc as [Sc | (-> & [Sc | Sc])].
    - eapply proj1. eapply (coin_row lp H12 bm pool la Hp Hl bc oc0 SafeB) with (i := L); try eassumption. destruct HL as [-> | ->]; lia.
    - eapply proj1. eapply box_row with (lst := TerWalk.todo 9 rs (k :: post)); try eassumption; [ exact (Kb Ts) | exact (Il eq_refl) ].
    - eapply proj1. eapply lid_row with (lst := TerWalk.todo 9 rs (k :: post)); try eassumption; [ exact (Kb Ts) | exact (Il eq_refl) ]. }
  destruct (cu_out L rs m' post D) as (D1 & D2 & D3). exact (conj (conj HA' D1) (conj In2 (conj Tp (conj D2 D3)))).
Qed.
(* the object is frozen, and is no lid *)
Lemma cl_sub : forall m rs k lst lst', OW.rings m pool la = Some rs -> OW.runs G pool m k OW.LIDS = false -> nxt k lst lst' -> CL lst m -> CL lst' m.
Proof.
  intros m rs k lst lst' Rg N (J1 & J2) (v & V & X & Y & Z). exists v. split; [ exact V | split; [ intros x I J; exact (X x I (proj1 (J1 _ J))) | split ] ].
  - intros U x I D. apply J2; [ exact (Y U x I D) | ]. eapply not_lid; eassumption.
  - intros T j J. exact (Z T j (proj1 (J1 _ J))).
Qed.
Lemma ts_cur : TerWalk.cur_row lp bm PP CL true OLP.f_update_objects_during_time_stop.
Proof.
  intros L hd v k pre post rs pool1 la1 le m t le' m' out HL (HA & HP) Ts In' Vb Kb Q1 Q2 Rg E Ev HC Hv Ho Hx.
  rewrite Hp in Q1. injection Q1 as <-. rewrite Hl in Q2. injection Q2 as <-. subst v.
  destruct (at_ring L m rs k pre post HL HA Rg E) as (Hk & I & Nx & Sc).
  destruct (proj2 Hterow hd _ le m t le' m' out HA HP Ts In' Vb (kb_v m k Hk Kb) (to_v L m rs k pre post HL Rg E Hk HC) Hv Ho Hx) as (HA' & In2 & Tp).
  assert (D : done rs (TerWalk.todo L rs post) m').
  { destruct Sc as [Sc | (-> & Sc)].
    - assert (R : HoldRow.TW lp bm pool la bc oc0 SafeB m m' \/ HoldRow.RUN lp bm pool la bc oc0 SafeB k m m') by (eapply ts_run; eassumption).
      destruct R as [R | R].
      + split; [ | split ].
        * exact (tw_p _ _ _ _ _ _ _ _ _ R HP).
        * apply (tw_c _ _ _ _ _ _ _ _ _ R). eapply cl_sub; [ exact Rg | | exact Nx | exact HC ]. eapply not_lids; [ exact Sc | vm_compute; reflexivity ].
        * intros rs' R'. rewrite (rings_same lp pool la Hl m m' (tw_s _ _ _ _ _ _ _ _ _ R)), Rg in R'. injection R' as <-. reflexivity.
      + eapply proj1. eapply (coin_row lp H12 bm pool la Hp Hl bc oc0 SafeB) with (i := L); try eassumption. destruct HL as [-> | ->]; lia.
    - change (CL (k :: post) m) in HC. assert (X : PW m' /\ CL post m' /\ OW.rings m' pool la = Some rs) by (eapply proj1; eapply ts_frozen with (pre := pre) (k := k) (m := m) (le := le); eassumption).
      destruct X as (X1 & X2 & X3). split; [ exact X1 | split; [ exact X2 | ] ]. intros rs' R'. rewrite X3 in R'. injection R' as <-. reflexivity. }
  destruct (cu_out L rs m' post D) as (D1 & D2 & D3). exact (conj (conj HA' D1) (conj In2 (conj Tp (conj D2 D3)))).
Qed.

(* gObjectCounter = count: a global nothing here reads *)
Lemma ctr_tw : forall m b c m', A m -> Genv.find_symbol G OLP._gObjectCounter = Some b -> Mem.store Mint32 m b 0 (Vint c) = Some m' ->
  A m' /\ (PW m -> PW m') /\ forall l, CL l m -> CL l m'.
Proof.
  intros m b c m' HA Sb St. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & Ph).
  assert (HA' : A m').
  { pose proof (ClearKeep.ctr_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m b c m' Sb St) as K.
    pose proof (HoldBody.pj_pc lp bm bc oc0 SafeB ClearKeep.pf_on m HA) as Pm. exact (HoldBody.pc_pj lp bm bc oc0 SafeB ClearKeep.pf_on m' (K Pm)). }
  assert (KL : forall ch b' z, b' <> b -> Mem.load ch m' b' z = Mem.load ch m b' z) by (intros ch b' z N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  assert (Ne : forall id b', Genv.find_symbol G id = Some b' -> Pos.eqb id OLP._gObjectCounter = false -> b' <> b).
  { intros id b' S' Q ->. rewrite (Genv.genv_vars_inj G _ _ S' Sb), Pos.eqb_refl in Q. discriminate Q. }
  assert (Dy : forall b', Ple (Genv.genv_next G) b' -> b' <> b).
  { intros b' N ->. pose proof (Genv.genv_symb_range G _ Sb) as Q. unfold Ple, Plt in *. lia. }
  assert (Gi : forall l, forallb (fun id => negb (Pos.eqb id OLP._gObjectCounter)) l = true -> forall id b', In id l -> Genv.find_symbol G id = Some b' -> b' <> b).
  { intros l F id b' I S'. apply (Ne id b' S'). apply negb_true_iff. exact (proj1 (forallb_forall _ _) F id I). }
  destruct (off_sv lp bm Hbm_sym pool Hp (fun x => x = b) m m') as (Sv & Gp & _).
  { intros ch b' z N. exact (KL ch b' z N). }
  { apply Gi. vm_compute. reflexivity. }
  { exact (Ne _ _ Hbm_sym eq_refl). }
  { intros bg b' o Sg L. exact (Dy b' (cam_dyn lp bm m Ph bg b' o Sg L)). }
  assert (Lk : forall PB no bnp, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> SurfSame.LK lp PB no m m').
  { intros PB no bnp Sn Ln. split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl | split ].
    - intros g b' ch z I S'. apply KL. revert g b' I S'. apply Gi. vm_compute. reflexivity.
    - intros ch z _. apply KL. apply Dy. destruct (np_of lp bm m O) as (bnp1 & P1 & no1 & S1' & L1 & N1). rewrite Sn in S1'. injection S1' as <-. rewrite Ln in L1. injection L1 as <- _. exact N1. }
  split; [ exact HA' | ]. destruct (np_of lp bm m O) as (bnp & PB & no & Sn & Ln & _).
  assert (Gt : forall ch z, gl G m' ch TS z = gl G m ch TS z).
  { intros ch z. unfold gl. destruct (Genv.find_symbol G TS) as [bt|] eqn:Et; [ | reflexivity ]. rewrite !CM.load_eq. exact (KL ch bt z (Ne _ _ Et eq_refl)). }
  assert (Gm : forall ch z, gl G m' ch MS z = gl G m ch MS z).
  { intros ch z. unfold gl, MS. rewrite Hbm_sym, !CM.load_eq. exact (KL ch bm z (Ne _ _ Hbm_sym eq_refl)). }
  eapply same_keep; [ .. | exact Lk ]; try eassumption.
  - intros x X. unfold SavePin.hgt in *. change level_update._gMarioStates with MS in *. rewrite Gm. exact X.
  - exact (SurfSame.lk_sf lp PB no bnp Sn bm m O Ln m' (Lk PB no bnp Sn Ln)).
  - unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:Et; [ | reflexivity ].
    rewrite (KL Mint32 bt 0 (Ne _ _ Et eq_refl)). reflexivity.
  - apply pin_some. intros id b' x I S' Lx. rewrite (KL Mint32 b' 0 (Gi EnvUnl.two ltac:(vm_compute; reflexivity) id b' I S')). exact Lx.
  - intros v V. destruct (view_t lp pool la Hp Hl m v V) as (T1 & T2 & T3).
    rewrite (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O Sv V); [ destruct v; reflexivity | .. ]; rewrite ?Gt, ?Gm; assumption.
Qed.

(* the entry of the walk *)
Lemma ter_entry : forall EX : HF.stg -> mem -> Prop, (forall m, EX Sc m -> SpawnWalk.PIN lp m) -> forall m,
  HF.AA lp bm bc oc0 SafeB Sc m /\ HF.X5 lp bm bc oc0 SafeB pool la EX Sc m -> (PP m /\ OW.post_clear G m) /\ TerWalk.Cu9 lp CL m.
Proof.
  intros EX Pin m ((HA & Pc) & (HH & Hx)). apply Pin in Hx. cbn [HF.HH] in HH. destruct HH as (Co & (( v & V & W) & P) & (v1 & V1 & To) & Hs & Ls).
  rewrite V in V1. injection V1 as <-. apply andb_prop in W as [W We]. apply andb_prop in W as [Al Pv].
  assert (AlI : forall x, In x (v_lids v) -> live x = true) by (exact (proj1 (forallb_forall _ _) Al)).
  assert (HP : PW m).
  { split; [ exact Co | split; [ exists v; split; [ exact V | ] | split; [ exact P | split; [ exact Hs | split; [ | exact Hx ] ] ] ] ].
    - unfold vok. rewrite Pv, We, To, andb_true_r. cbn [andb]. unfold gent. destruct (existsb gone (v_lids v)) eqn:X; [ | rewrite andb_false_r; reflexivity ].
      exfalso. apply existsb_exists in X as (x & I & X). unfold gone in X. rewrite (AlI x I) in X. discriminate X.
    - intros E. specialize (Ls E). split; [ | exact (conj (SurfMore.LST_nbd G m Ls) (WallRow.lst_sep G m Ls)) ].
      destruct Ls as (PB & no & so & bnp & bsp & bna & bsa & bdp & LY & Np & S1' & S2 & S3 & S4 & S5 & L).
      exists PB, no, so, bnp, bsp, bna, bsa, bdp, OW.NN, OW.NN, OW.NS. repeat (split; [ assumption | ]). split; [ unfold OW.NN; lia | split; [ unfold OW.NN, OW.NP_CAP; lia | split; [ unfold OW.NS, OW.SP_CAP; lia | exact L ] ] ]. }
  split; [ exact (conj (conj HA HP) Pc) | ]. intros p1 l1 rs Q1 Q2 Rg. rewrite Hp in Q1. injection Q1 as <-. rewrite Hl in Q2. injection Q2 as <-.
    exists v. split; [ exact V | split; [ intros x I _; exact (AlI x I) | split ] ].
    + intros _ x I _. destruct (lids_of lp pool la Hp Hl m v rs x V Rg I) as (I9 & _). exact I9.
    + intros E k _ _ (s & Os & X). pose proof (SurfMore.LST_nil G m (Ls E) (proj1 (proj1 (proj2 Co))) s _ Os X) as Q. discriminate Q.
Qed.
(* Hterrain *)
Theorem terrain_both : forall EX : HF.stg -> mem -> Prop, (forall m, EX Sc m -> SpawnWalk.PIN lp m) ->
  ObjPhase.call_rel G (fun m => HF.AA lp bm bc oc0 SafeB Sc m /\ HF.X5 lp bm bc oc0 SafeB pool la EX Sc m) (fun m => HF.AA lp bm bc oc0 SafeB St m /\ HF.HH lp bm bc oc0 SafeB pool la St m) OLP._update_terrain_objects.
Proof.
  intros EX Pin bf fd m vargs t m' vr S F H Ev. pose proof (ter_entry EX Pin m H) as H0. clear H.
  destruct (TerWalk.ter_walk lp H12 bm PP CL (fun m0 H => proj1 (a_ow lp bm bc oc0 SafeB m0 (proj1 H))) sa_cur ts_cur) with (bf := bf) (fd := fd) (m := m) (vargs := vargs) (t := t) (m' := m') (vr := vr)
    as ((HA' & HP') & HC'); try assumption.
  - intros m0 b c m1 (X & Y) Sb St. destruct (ctr_tw m0 b c m1 X Sb St) as (X' & Y' & _). exact (conj X' (Y' Y)).
  - intros l m0 b c m1 (X & _) Y Sb St. destruct (ctr_tw m0 b c m1 X Sb St) as (_ & _ & Y'). exact (Y' l Y).
  - split; [ exact HA' | ]. destruct HP' as (Co' & (w & V' & W') & P' & Hs' & _). destruct HC' as (w1 & V1 & _ & N & _). rewrite V' in V1. injection V1 as <-.
    split; [ exact Co' | split; [ | exact (conj P' Hs') ] ]. exists w. split; [ exact V' | ]. unfold vok in W'. apply andb_prop in W' as [W' _]. rewrite W'. cbn [andb].
    unfold nod0, lead. destruct (v_unl w); [ cbn [negb orb] | reflexivity ].
    assert (L : forall x, In x (v_lids w) -> d0 w x = false /\ lag w x = false).
    { intros x I. apply orb_false_iff. change (late w x = false). destruct (late w x) eqn:D; [ destruct (N eq_refl x I D) | reflexivity ]. }
    apply andb_true_intro. split; apply forallb_forall; intros x I; destruct (L x I) as (L1 & L2); [ rewrite L1 | rewrite L2 ]; reflexivity.
Qed.
Theorem terrain_hold : forall EX : HF.stg -> mem -> Prop, (forall m, EX Sc m -> SpawnWalk.PIN lp m) ->
  ObjPhase.call_rel G (fun m => HF.AA lp bm bc oc0 SafeB Sc m /\ HF.X5 lp bm bc oc0 SafeB pool la EX Sc m) (HF.HH lp bm bc oc0 SafeB pool la St) OLP._update_terrain_objects.
Proof. intros EX Pin bf fd m vargs t m' vr S F H Ev. exact (proj2 (terrain_both EX Pin bf fd m vargs t m' vr S F H Ev)). Qed.
End WALK.
