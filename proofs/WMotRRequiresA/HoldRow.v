(* ======================================================================= *)
(* HoldRow.v -- the terrain walk's rows for clause H (HoldTer's PW and CL).  *)
(*   put_vok, put_d0   what a lid's update does to the stage facts           *)
(*   lids_of           the view's lids are ring 9's slots that run LIDS      *)
(*   row_keep          one object's update, from what its own theorem gives  *)
(*                     (Hk, the view, the lists) to PW and the cursor        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor behavior_script area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep FfWorld SurfLists SurfAdd SurfObj BhvVM BhvStep ObjStep CollWalk ObjRing CtrRow TabDef FpuFloor FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldTer.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidStep SurfMore SavePin HoldMore SurfSame StopFrz LidView LidUpd OtherKeep SlotUpd BoxLoad SpawnWalk BoxEntry LidEntry CoinEntry TabsSine EnvUnl.
Import ListNotations.
Local Open Scope Z_scope.
Module LS := LidStep.
Local Opaque CM.load.

(* ---- 1. a lid's update and the stage facts ---- *)
Definition vokp (p : option val) (v : view) : bool := platv v p && weq v && gent v && tsoff v.
Lemma put_gone : forall v l l', holdv v = true -> In l (v_lids v) -> live l = true -> LS.upd1 (v_unl v) l l' -> v_unl v = true -> gone l' = true ->
  d0 v l = true \/ held v = true.
Proof.
  intros v l l' H I L U Un Gn. pose proof (holdv_lid v l H I) as K. unfold lid_ok in K. rewrite Un in K.
  assert (N : gone l = false) by (unfold gone; rewrite L; reflexivity). rewrite N in K. cbn [andb] in K. rewrite orb_false_r in K.
  apply orb_true_iff in K as [K | K]; [ left; exact K | right ]. unfold d2 in K. apply andb_prop in K as [K _]. exact K.
Qed.
Lemma held_entry : forall v, held v = true -> entry v = true -> False.
Proof.
  intros v H E. unfold held in H. repeat (apply andb_prop in H as [H _]). unfold entry in E. repeat (apply andb_prop in E as [E _]).
  apply Z.eqb_eq in H, E. rewrite H in E. discriminate E.
Qed.
Lemma put_in : forall v l' x, In x (v_lids (LS.put v l')) -> x = l' \/ In x (v_lids v) /\ l_k x <> l_k l'.
Proof.
  intros v l' x I. cbn [LS.put v_lids] in I. apply in_map_iff in I as (y & E & I). destruct (l_k y =? l_k l') eqn:Q; [ left; auto | right ].
  subst y. apply Z.eqb_neq in Q. exact (conj I Q).
Qed.
Lemma put_other : forall v l' x, In x (v_lids v) -> l_k x <> l_k l' -> In x (v_lids (LS.put v l')).
Proof. intros v l' x I N. cbn [LS.put v_lids]. apply in_map_iff. exists x. apply Z.eqb_neq in N. rewrite N. auto. Qed.
Lemma put_d0 : forall v l', l_off l' = 32 -> forall x, In x (v_lids (LS.put v l')) -> d0 (LS.put v l') x = true -> In x (v_lids v) /\ d0 v x = true /\ l_k x <> l_k l'.
Proof.
  intros v l' O x I D. change (d0 (LS.put v l') x) with (d0 v x) in D. destruct (put_in v l' x I) as [-> | (I' & N)]; [ | auto ].
  unfold d0 in D. rewrite O in D. discriminate D.
Qed.
(* the updated lid is not late: gone, or its clock went one up (upd1) *)
Lemma upd_lag : forall v l l', holdv v = true -> In l (v_lids v) -> live l = true -> LS.upd1 (v_unl v) l l' -> v_unl v = true -> lag v l' = false.
Proof.
  intros v l l' H I L U Un. destruct (lag v l') eqn:G; [ exfalso | reflexivity ]. unfold lag in G.
  apply andb_prop in G as [G G3]. apply andb_prop in G as [L' Cp]. apply Z.eqb_eq in Cp. destruct (lclk l') as [c'|] eqn:C'; [ | discriminate G3 ]. apply Z.leb_le in G3.
  pose proof (holdv_lid v l H I) as K. unfold lid_ok in K. rewrite Un in K. destruct U as (_ & _ & U). rewrite Un in U.
  apply orb_true_iff in K as [K | K]; [ apply orb_true_iff in K as [K | K] | ].
  - unfold d0 in K. repeat (apply andb_prop in K as [K ?]). rewrite K in U. cbn [andb] in U. destruct U as (Lv & _). congruence.
  - apply andb_prop in K as [K _]. apply gone_live in K. congruence.
  - unfold d2 in K. apply andb_prop in K as [_ K]. destruct (lclk l) as [c|] eqn:C; [ | discriminate K ].
    unfold cam in K. rewrite Cp, Z.eqb_refl in K. apply andb_prop in K as [K K2]. apply Z.leb_le in K2.
    destruct ((l_off l =? 0) && true); [ destruct U as (Lv & _); congruence | ].
    unfold lclk in C, C'. rewrite L in C. rewrite L' in C'. pose proof (clk_step _ _ _ _ C) as S.
    pose proof (clk_cases _ _ _ _ C) as Cs. destruct (lid_next true (l_a l) (l_t l)) as [a'|] eqn:Nx; [ | destruct U as (Lv & _); congruence ].
    destruct U as (_ & T). assert (E : c' = c + 1); [ | lia ]. destruct Cs as [(E1 & E2 & Ec) | Cs].
    + rewrite E1 in Nx. injection Nx as <-. rewrite E2 in T. cbn in T. injection T as T1 T2 T3. rewrite T1, T2, T3 in C'. vm_compute in C'. injection C' as <-. lia.
    + rewrite LS.tailc_tail in T by lia. rewrite <- T in S. congruence.
Qed.
Lemma put_late : forall v l l', holdv v = true -> In l (v_lids v) -> live l = true -> LS.upd1 (v_unl v) l l' -> v_unl v = true ->
  forall x, In x (v_lids (LS.put v l')) -> late (LS.put v l') x = true -> In x (v_lids v) /\ late v x = true /\ l_k x <> l_k l'.
Proof.
  intros v l l' H I L U Un x Ix D. pose proof U as (_ & O & _). unfold late in *. apply orb_true_iff in D as [D | D].
  - destruct (put_d0 v l' O x Ix D) as (J & D' & N). rewrite D'. auto.
  - change (lag (LS.put v l') x) with (lag v x) in D. destruct (put_in v l' x Ix) as [-> | (J & N)]; [ | rewrite D, orb_true_r; auto ].
    rewrite (upd_lag v l l' H I L U Un) in D. discriminate D.
Qed.
Lemma put_vok : forall v l l' p, holdv v = true -> In l (v_lids v) -> live l = true -> LS.upd1 (v_unl v) l l' -> vokp p v = true -> vokp p (LS.put v l') = true.
Proof.
  intros v l l' p H I L U K. pose proof U as (_ & O & _). unfold vokp in *. apply andb_prop in K as [K Kt]. apply andb_prop in K as [K Kg]. apply andb_prop in K as [Kp Kw].
  assert (Ga : gate (LS.put v l') = true -> gate v = true).
  { unfold gate. change (v_ox (LS.put v l')) with (v_ox v). change (v_oz (LS.put v l')) with (v_oz v). change (entry (LS.put v l')) with (entry v). change (v_unl (LS.put v l')) with (v_unl v).
    intros G. apply orb_true_iff in G as [G | G]; apply orb_true_iff; [ left; exact G | right ]. apply andb_prop in G as [G X]. rewrite G. cbn [andb].
    apply andb_prop in G as [En Un]. apply existsb_exists in X as (x & Ix & X). apply existsb_exists. apply orb_true_iff in X as [X | X].
    - destruct (put_d0 v l' O x Ix X) as (J & D & _). exists x. rewrite D. auto.
    - destruct (put_in v l' x Ix) as [-> | (J & _)]; [ | exists x; rewrite X, orb_true_r; auto ].
      destruct (put_gone v l l' H I L U Un X) as [D | D]; [ exists l; rewrite D; auto | destruct (held_entry v D En) ]. }
  apply andb_true_intro; split; [ apply andb_true_intro; split; [ apply andb_true_intro; split | ] | ].
  - unfold platv in *. destruct (gate (LS.put v l')); [ rewrite (Ga eq_refl) in Kp; exact Kp | reflexivity ].
  - unfold weq in *. destruct (gate (LS.put v l')); [ rewrite (Ga eq_refl) in Kw; exact Kw | reflexivity ].
  - unfold gent in *. change (entry (LS.put v l')) with (entry v). change (v_unl (LS.put v l')) with (v_unl v). change (held (LS.put v l')) with (held v).
    destruct (v_unl v) eqn:Un; [ | reflexivity ]. destruct (held v) eqn:Hd; [ reflexivity | ]. cbn [andb negb] in *.
    destruct (existsb gone (v_lids (LS.put v l'))) eqn:X; [ | reflexivity ]. cbn [implb]. apply existsb_exists in X as (x & Ix & X).
    destruct (put_in v l' x Ix) as [-> | (J & _)].
    + rewrite <- Un in U. destruct (put_gone v l l' H I L U Un X) as [D | D]; [ | congruence ]. unfold d0 in D. repeat (apply andb_prop in D as [D ?]). assumption.
    + assert (Q : existsb gone (v_lids v) = true) by (apply existsb_exists; exists x; auto). rewrite Q in Kg. exact Kg.
  - unfold tsoff in *. change (v_unl (LS.put v l')) with (v_unl v). change (v_time (LS.put v l')) with (v_time v).
    cbn [LS.put v_lids]. rewrite map_length. exact Kt.
Qed.

Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation S1 := (HF.S1 lp pool la).
Notation core := (HF.core lp SavePin.Y_ENT).
Notation r9 := (HF.r9 pool la).
Notation act0 := (HF.act0 pool).
Notation dead := (HF.dead lp).
Notation PL := (HF.PL lp pool la).
Notation named := (HoldTer.named lp).
Notation LLS := (HoldTer.LLS lp).
Notation PW := (HoldTer.PW lp pool la).
Notation CL := (HoldTer.CL lp pool).

(* ---- 2. the view's lids ---- *)
Lemma all_some_out : forall {A} (f : Z -> option A) lk ls x, OW.all_some (map f lk) = Some ls -> In x ls -> exists k, In k lk /\ f k = Some x.
Proof.
  intros A f lk. induction lk as [| j lk IH]; intros ls x H I; cbn [map OW.all_some] in H; [ injection H as <-; destruct I | ].
  destruct (f j) as [y|] eqn:Fj; [ | discriminate H ]. destruct (OW.all_some (map f lk)) as [r|] eqn:R; [ | discriminate H ]. injection H as <-.
  destruct I as [-> | I]; [ exists j; split; [ left; reflexivity | exact Fj ] | destruct (IH r x eq_refl I) as (k & K & E); exists k; split; [ right; exact K | exact E ] ].
Qed.
Lemma lids_eq : forall m v rs, rd_view G m = Some v -> OW.rings m pool la = Some rs ->
  OW.all_some (map (rd_lid m pool) (filter (fun k => OW.runs G pool m k OW.LIDS) (nth 9 rs []))) = Some (v_lids v).
Proof.
  intros m v rs R Rg. unfold rd_view in R. rewrite Hp, Hl in R.
  repeat match type of R with match ?A with _ => _ end = Some _ => let Q := fresh "Q" in destruct A eqn:Q; try discriminate R end.
  injection R as <-. cbn [v_lids].
  match goal with Q : ring_runs _ _ _ _ 9 _ = Some ?lk, W : OW.all_some (map (rd_lid _ _) ?lk) = Some ?ls |- _ = Some ?ls =>
    unfold ring_runs in Q; rewrite (ObjLoop.rings_nth _ _ _ _ Rg 9 ltac:(unfold OW.NLIST; lia)) in Q; injection Q as <-; exact W end.
Qed.
Lemma lids_of : forall m v rs x, rd_view G m = Some v -> OW.rings m pool la = Some rs -> In x (v_lids v) ->
  In (l_k x) (nth 9 rs []) /\ OW.runs G pool m (l_k x) OW.LIDS = true /\ rd_lid m pool (l_k x) = Some x.
Proof.
  intros m v rs x R Rg I. destruct (all_some_out _ _ _ _ (lids_eq m v rs R Rg) I) as (k & K & E). apply filter_In in K as (K1 & K2).
  rewrite (LidView.rd_lid_k pool m k x E). auto.
Qed.
Lemma lid_in : forall m v rs k, rd_view G m = Some v -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.LIDS = true ->
  exists x, rd_lid m pool k = Some x /\ l_k x = k /\ In x (v_lids v).
Proof.
  intros m v rs k R Rg I Rk. pose proof (lids_eq m v rs R Rg) as E. assert (J : In k (filter (fun k => OW.runs G pool m k OW.LIDS) (nth 9 rs []))) by (apply filter_In; auto).
  destruct (rd_lid m pool k) as [x|] eqn:F.
  - exists x. split; [ reflexivity | split; [ exact (LidView.rd_lid_k pool m k x F) | exact (LidUpd.all_some_in _ _ _ _ _ E J F) ] ].
  - exfalso. revert E J. generalize (v_lids v). induction (filter (fun k => OW.runs G pool m k OW.LIDS) (nth 9 rs [])) as [| j r IH]; intros ls E J; [ destruct J | ].
    cbn [map OW.all_some] in E. destruct J as [-> | J]; [ rewrite F in E; discriminate E | ].
    destruct (rd_lid m pool j); [ | discriminate E ]. destruct (OW.all_some (map (rd_lid m pool) r)) as [q|]; [ exact (IH q eq_refl J) | discriminate E ].
Qed.

(* ---- 3. one object's update ---- *)
Definition QN (rs : list (list Z)) (m m' : mem) (k : Z) (x : val) : Prop :=
  named m x \/ x = HF.nul \/ (x = OW.slot_v pool k /\ In k (nth 9 rs []) /\ (act0 m' k \/ dead m' k)).
Theorem row_keep : forall rs k PB no so m m' v w lst lst',
  (forall id b, Genv.find_symbol G id = Some b -> b <> PB) ->
  core m' -> SpawnWalk.GFP lp m' -> OW.rings m pool la = Some rs -> 0 <= k < OW.NSLOT -> OtherKeep.Hk lp pool la PB no so rs k m m' ->
  rd_view G m = Some v -> rd_view G m' = Some w -> v_time w = v_time v -> (forall p, vokp p v = true -> vokp p w = true) ->
  (forall x, In x (v_lids v) -> l_k x <> k -> In x (v_lids w)) ->
  (forall x, In x (v_lids w) -> l_k x <> k -> In x (v_lids v)) ->
  (v_unl w = true -> forall x, In x (v_lids w) -> late w x = true -> v_unl v = true /\ In x (v_lids v) /\ late v x = true /\ l_k x <> k) ->
  (forall x, named m' x -> QN rs m m' k x) -> ~ named m (OW.slot_v pool k) -> (OW.tsa G m = false -> LLS m') ->
  PW m -> CL lst m -> (forall j, In j lst' -> In j lst /\ j <> k) -> (forall j, In j lst -> j <> k -> In j lst') ->
  OW.tsa G m' = OW.tsa G m /\ PW m' /\ CL lst' m' /\ (forall rs', OW.rings m' pool la = Some rs' -> nth 9 rs' [] = nth 9 rs []).
Proof.
  intros rs k PB no so m m' v w lst lst' Gl Co Gx Rg Hk0 K V V' Tm Vk L1 L2 D0 Nm Nk Ls HP HC J1 J2.
  pose proof HP as (Co0 & (v1 & V1 & W) & P & Hs & _). rewrite V in V1. injection V1 as <-.
  pose proof (pin_hk lp pool la PB no so rs k m m' Gl K Gx (proj2 (proj2 (proj2 (proj2 (proj2 HP)))))) as Pn.
  destruct K as [Ks Kg (rs' & R' & R9 & R4)].
  assert (K9 : forall j, r9 m j -> r9 m' j).
  { intros j (rs1 & E1 & I1). rewrite Rg in E1. injection E1 as <-. exists rs'. split; [ exact R' | rewrite R9; exact I1 ]. }
  assert (Gp : forall x, gplat G m = Some x -> gplat G m' = Some x).
  { intros x E. exact (OtherKeep.hk_gl lp pool la PB no so Gl rs k m m' Mint32 platform_displacement._gMarioPlatform 0 x (OtherKeep.Build_Hk _ _ _ _ _ _ _ _ _ _ Ks Kg (ex_intro _ rs' (conj R' (conj R9 R4)))) ltac:(vm_compute; reflexivity) E). }
  assert (Gq : gplat G m' = gplat G m).
  { destruct P as [E | (j & _ & E & _)]; rewrite E; exact (Gp _ E). }
  assert (T : OW.tsa G m' = OW.tsa G m).
  { rewrite (tsa_bit lp m _ (proj1 (view_t lp pool la Hp Hl m v V))), (tsa_bit lp m' _ (proj1 (view_t lp pool la Hp Hl m' w V'))), Tm. reflexivity. }
  split; [ exact T | split; [ | split ] ].
  - split; [ exact Co | split; [ | split; [ | split; [ | split; [ rewrite T; exact Ls | exact Pn ] ] ] ] ].
    + exists w. split; [ exact V' | ]. unfold vok in *. rewrite Gq. exact (Vk _ W).
    + destruct P as [E | (j & Hj & E & Rj)]; [ left; exact (Gp _ E) | right; exists j; exact (conj Hj (conj (Gp _ E) (K9 j Rj))) ].
    + intros s x Os Ox. destruct (Nm x (ex_intro _ s (conj Os Ox))) as [N | [N | (N & I & Q)]]; [ | left; exact N | right; exists k; repeat (split; [ assumption | ]) ].
      2: { split; [ | exact Q ]. exists rs'. split; [ exact R' | rewrite R9; exact I ]. }
      pose proof N as (s0 & Os0 & Ox0). destruct (Hs s0 x Os0 Ox0) as [-> | (j & Hj & -> & Rj & Q)]; [ left; reflexivity | right; exists j ].
      assert (Nj : j <> k) by (intros ->; exact (Nk N)). split; [ exact Hj | split; [ reflexivity | split; [ exact (K9 j Rj) | ] ] ].
      destruct Q as [(g & Lg & Zg) | (v2 & x2 & V2 & I2 & <- & D2)].
      * left. exists g. split; [ | exact Zg ]. destruct Rj as (rs1 & E1 & I1). rewrite Rg in E1. injection E1 as <-.
        refine (Ks 9%nat j (or_intror (or_intror eq_refl)) I1 Nj _ _ _ _ Lg). intros i Hi. unfold LidUpd.Dk, OW.O_FLAGS in *. cbn [size_chunk] in Hi. lia.
      * right. rewrite V in V2. injection V2 as <-. exists w, x2. exact (conj V' (conj (L1 x2 I2 Nj) (conj eq_refl D2))).
  - destruct HC as (v2 & V2 & A & B & C). rewrite V in V2. injection V2 as <-. exists w. split; [ exact V' | split; [ | split ] ].
    + intros x I J. destruct (J1 _ J) as (J' & N). exact (A x (L2 x I N) J').
    + intros U x I D. destruct (D0 U x I D) as (U' & I' & D' & N). exact (J2 _ (B U' x I' D') N).
    + rewrite T. intros E j J Hj N. destruct (J1 j J) as (J' & Nj). destruct (Nm _ N) as [N' | [N' | (N' & _)]].
      * exact (C E j J' Hj N').
      * discriminate N'.
      * exact (Nj (HF.slot_inj pool j k N' Hj Hk0)).
  - intros rs1 E. rewrite R' in E. injection E as <-. exact R9.
Qed.

(* ---- 4. the walk's invariant, and the two stores before the call ---- *)
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation LK := (SurfSame.LK lp).
Notation SV := (HoldSame.SV lp pool).
Lemma ph_facts : forall m, RenderKeep.phiw lp bm m -> FfWorld.cam_w G m /\ FfWorld.aud_w G m /\ TabDef.TABS G m /\ Ple (Genv.genv_next G) (Mem.nextblock m)
  /\ (forall b, Genv.find_symbol G save_file._gCurrCourseNum = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr FfWorld.WMOTR_COURSE)))
  /\ (forall bnp P no, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.valid_block m P).
Proof.
  intros m Ph. pose proof Ph as (_ & _ & _ & F & _ & _ & W). split; [ exact (FfWorld.lvl_w_cam _ _ W) | split; [ exact (FfWorld.lvl_w_aud _ _ W) | split; [ exact (FfWorld.lvl_w_tabs _ _ W) | ] ] ].
  split; [ exact (proj1 F) | split; [ exact (proj2 (proj1 W)) | ] ].
  intros bnp P no Snp Lnp. destruct F as (Gn & (d & FWF) & _).
  pose proof (ClosedFrame.cf_reach _ m (FfWorld.ff_HC _ _ _ _ FWF) _ _ _ _ _ (FfWorld.ff_HS _ _ _ _ FWF _ _ Snp) Lnp) as RP.
  destruct (plt P (Mem.nextblock m)) as [V | V]; [ exact V | exfalso; apply RP; exact (Mem.mi_freeblocks _ _ _ (proj2 (FfWorld.ff_HC _ _ _ _ FWF)) P V) ].
Qed.
(* a step that shows in nothing H reads *)
Record TW (m m' : mem) : Prop := {
  tw_a : A m';
  tw_s : SV m m';
  tw_k : forall PB no bnp, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> LK PB no m m';
  tw_t : OW.tsa G m' = OW.tsa G m;
  tw_p : PW m -> PW m';
  tw_c : forall l, CL l m -> CL l m';
  (* raw word 66 and the other globals NonTerWalk.EX reads *)
  tw_x : (forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k)
    /\ forall id b ch z, In id ([OLP._gMarioObject; HoldSame.MS; HoldSame.TS] ++ EnvUnl.two) -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z }.
Lemma np_of : forall m, OW.obj_w G bm m -> exists bnp PB no, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp /\ Mem.load Mint32 m bnp 0 = Some (Vptr PB no) /\ Ple (Genv.genv_next G) PB.
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & (bnp & Snp & Lnp) & _). exists bnp, P, no. auto.
Qed.
Lemma tw_tr : forall a b c, OW.obj_w G bm a -> TW a b -> TW b c -> TW a c.
Proof.
  intros a b c O [A1 S1' K1 T1 P1 C1 (X1 & Y1)] [A2 S2 K2 T2 P2 C2 (X2 & Y2)]. constructor; [ exact A2 | | | congruence | auto | auto | ].
  3:{ split.
    - intros k Hk x L. destruct (X1 k Hk x L) as (y & Ly & By). destruct (X2 k Hk y Ly) as (z & Lz & Bz). exists z. split; [ exact Lz | ]. unfold CollWalk.b66 in *. congruence.
    - intros id bl ch z I S. rewrite (Y2 id bl ch z I S). exact (Y1 id bl ch z I S). }
  - destruct S1' as [a1 a2 a3 a4]. destruct S2 as [b1 b2 b3 b4]. constructor.
    + intros id bl I S ch z. rewrite (b1 id bl I S). exact (a1 id bl I S ch z).
    + intros ch z Z0. rewrite (b2 ch z Z0). exact (a2 ch z Z0).
    + destruct a3 as (a3 & a5). destruct b3 as (b3 & b5). split; [ intros ch k d D; rewrite (b3 ch k d D); exact (a3 ch k d D) | ].
      intros k. destruct (b5 k) as [E | E]; [ rewrite E; exact (a5 k) | right; exact E ].
    + congruence.
  - intros PB no bnp S L. pose proof (K1 PB no bnp S L) as K. apply (SurfSame.lk_t lp PB no a b c K). apply (K2 PB no bnp S).
    destruct K as (_ & Kg & _). rewrite (Kg SL._sSurfaceNodePool bnp Mint32 0 ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) S). exact L.
Qed.
Lemma tw_of : forall go m m', Genv.find_symbol G BS._gCurrentObject = Some go -> A m -> A m' -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall ch b z, b <> go -> (b = pool -> exists j d, HoldSame.pd d (size_chunk ch) /\ z = j * OW.OSZ + d) -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m m' pool k) -> TW m m'.
Proof.
  intros go m m' Sgo HA HA' N KL K6. destruct (a_ow lp bm bc oc0 SafeB m HA) as (O & Ph).
  constructor; [ exact HA' | eapply two_sv; eassumption | intros PB no bnp S L; eapply two_lk; eassumption | eapply two_tsa; eassumption | | | split; [ exact K6 | ] ].
  - assert (Q : (PW m -> PW m') /\ forall l, CL l m -> CL l m') by (eapply two_keep; eassumption). exact (proj1 Q).
  - assert (Q : (PW m -> PW m') /\ forall l, CL l m -> CL l m') by (eapply two_keep; eassumption). exact (proj2 Q).
  - intros id b ch z I S. apply KL.
    + intros ->. pose proof (Genv.genv_vars_inj G _ _ S Sgo) as E. subst id. repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I.
    + intros ->. pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. repeat (destruct I as [I | I]; [ discriminate I | ]). destruct I.
Qed.
Lemma gco_tw : forall go k m m1, Genv.find_symbol G BS._gCurrentObject = Some go -> Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1 -> A m ->
  TW m m1 /\ Mem.load Mint32 m1 go 0 = Some (OW.slot_v pool k).
Proof.
  intros go k m m1 Sgo St HA. destruct (ObjStep.gco_step lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1 Sgo Hp St HA) as (HA1 & Hc1 & _).
  split; [ | exact Hc1 ]. apply (tw_of go m m1 Sgo HA HA1).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch b z N _. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.  - intros j _ x L. exists x. split; [ | reflexivity ]. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | ].
    left. intros E. subst go. pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q. discriminate Q.
Qed.
Lemma flg_tw : forall go k m m1 i, Genv.find_symbol G BS._gCurrentObject = Some go -> Mem.load Mint32 m go 0 = Some (OW.slot_v pool k) ->
  Mem.store Mint16signed m pool (k * OW.OSZ + 2) (Vint i) = Some m1 -> A m -> TW m m1 /\ Mem.load Mint32 m1 go 0 = Some (OW.slot_v pool k).
Proof.
  intros go k m m1 i Sgo Hc St HA. assert (N : pool <> go) by (intros E; subst go; pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q; vm_compute in Q; discriminate Q).
  destruct (ObjStep.flg_step lp bm Hbm_sym bc oc0 SafeB Hbc_sym go pool k m m1 i Hp N St HA Hc) as (HA1 & Hc1 & _).
  split; [ | exact Hc1 ]. apply (tw_of go m m1 Sgo HA HA1).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch b z _ Q. apply (Mem.load_store_other _ _ _ _ _ _ St). destruct (eq_block b pool) as [E | E]; [ right | left; exact E ].
    destruct (Q E) as (j & d & D & ->). unfold HoldSame.pd, OW.OSZ in *. pose proof (size_chunk_pos ch). cbn [size_chunk]. lia.
  - intros j _ x L. exists x. split; [ | reflexivity ]. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | ]. right. unfold OW.OSZ. cbn [size_chunk]. lia.
Qed.
Definition RUN (k : Z) (m m' : mem) : Prop := exists go m2 t vr, Genv.find_symbol G BS._gCurrentObject = Some go /\ TW m m2
  /\ Mem.load Mint32 m2 go 0 = Some (OW.slot_v pool k) /\ eval_funcall function_entry2 G m2 (Internal BS.f_cur_obj_update) [] t m' vr.
Ltac idne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.
Lemma upd_run : forall go k ta tb tc le m t le1 m1 t2 le2 m' o2, Genv.find_symbol G BS._gCurrentObject = Some go -> 0 <= k < OW.NSLOT -> tc <> ta -> A m ->
  Mem.load Mint32 m go 0 = Some (OW.slot_v pool k) -> exec_stmt function_entry2 G empty_env le m (ObjStep.FLG ta tb tc (ObjStep.OR5 tc)) t le1 m1 Out_normal ->
  exec_stmt function_entry2 G empty_env le1 m1 ObjStep.CALL t2 le2 m' o2 -> RUN k m m'.
Proof.
  intros go k ta tb tc le m t le1 m1 t2 le2 m' o2 Sgo Hk Ne HA Hc X1 X2.
  assert (N : pool <> go) by (intros E; subst go; pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q; vm_compute in Q; discriminate Q).
  assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.OR5 tc) _ _ _ _ _ _ Sgo Hoc N Ne eq_refl Hc X1) as (i & St & _).
  destruct (flg_tw go k m m1 i Sgo Hc St HA) as (T & Hc1).
  apply (ObjStep.x_call lp H12) in X2. destruct X2 as ((vr & Ev) & _). exists go, m1, t2, vr. auto.
Qed.
Lemma run_tw : forall k a b m', OW.obj_w G bm a -> TW a b -> RUN k b m' -> RUN k a m'.
Proof. intros k a b m' O T (go & m2 & t & vr & S & T2 & L & E). exists go, m2, t, vr. split; [ exact S | split; [ exact (tw_tr a b m2 O T T2) | auto ] ]. Qed.
Lemma sa_run : forall k le m t le' m' out, 0 <= k < OW.NSLOT -> A m -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_starting_at) Sskip) t le' m' out -> RUN k m m'.
Proof.
  intros k le m t le' m' out Hk HA Hv Hx. rewrite ObjStep.sa_shape in Hx. pose proof (proj1 (a_ow lp bm bc oc0 SafeB m HA)) as O.
  assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
  apply RenderAnim.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
    [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
  destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & St & -> & _).
  destruct (gco_tw go k m m1 Sgo St HA) as (T1 & Hc1). apply (run_tw k m m1 m' O T1).
  assert (N : pool <> go) by (intros E; subst go; pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q; vm_compute in Q; discriminate Q).
  assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Hne : OLP._t'3 <> OLP._t'1) by idne.
  apply RenderAnim.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
    [ | exfalso; destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.OR5 OLP._t'3) _ _ _ _ _ _ Sgo Hoc N Hne eq_refl Hc1 X3) as (_ & _ & E); exact (Xn E) ].
  apply RenderAnim.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
    [ | exfalso; destruct (ObjStep.x_call lp H12 _ _ _ _ _ _ X5) as (_ & E); exact (Xn E) ].
  inv X6. exact (upd_run go k _ _ _ _ _ _ _ _ _ _ _ _ Sgo Hk Hne (tw_a _ _ T1) Hc1 X3 X5).
Qed.
Lemma ts_run : forall k le m t le' m' out, 0 <= k < OW.NSLOT -> A m -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) Sskip) t le' m' out -> TW m m' \/ RUN k m m'.
Proof.
  intros k le m t le' m' out Hk HA Hv Hx. change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with ObjStep.TSL in Hx.
  rewrite ObjStep.ts_shape in Hx. destruct ObjStep.ts_pure as (P1 & P2). pose proof (proj1 (a_ow lp bm bc oc0 SafeB m HA)) as O.
  assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
  apply RenderAnim.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
    [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
  destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go & Sgo & St & -> & _).
  destruct (gco_tw go k m m1 Sgo St HA) as (T1 & Hc1).
  assert (N : pool <> go) by (intros E; subst go; pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q; vm_compute in Q; discriminate Q).
  assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Hne8 : OLP._t'8 <> OLP._t'6) by idne. assert (Hne5 : OLP._t'5 <> OLP._t'3) by idne.
  apply RenderAnim.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)]; [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3))) ].
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3) as (-> & _).
  apply RenderAnim.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)]; [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5))) ].
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5) as (-> & _).
  assert (B : forall tr lea leb mb o, exec_stmt function_entry2 G empty_env lea m1 (Sifthenelse (Etempvar OLP._unfrozen tint)
     (Ssequence (ObjStep.FLG OLP._t'6 OLP._t'7 OLP._t'8 (ObjStep.OR5 OLP._t'8)) ObjStep.CALL) (ObjStep.FLG OLP._t'3 OLP._t'4 OLP._t'5 (ObjStep.AND5 OLP._t'5))) tr leb mb o ->
     o = Out_normal /\ (TW m mb \/ RUN k m mb)).
  { intros tr lea leb mb o X. inv X. match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename H into XX; destruct b end.
    - apply RenderAnim.seq_inv in XX as [(ta & lec & ma & tb & XA & XB) | (XA & Xn)].
      + split; [ exact (proj2 (ObjStep.x_call lp H12 _ _ _ _ _ _ XB)) | right ]. apply (run_tw k m m1 mb O T1).
        exact (upd_run go k _ _ _ _ _ _ _ _ _ _ _ _ Sgo Hk Hne8 (tw_a _ _ T1) Hc1 XA XB).
      + exfalso. destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.OR5 OLP._t'8) _ _ _ _ _ _ Sgo Hoc N Hne8 eq_refl Hc1 XA) as (_ & _ & E). exact (Xn E).
    - destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.AND5 OLP._t'5) _ _ _ _ _ _ Sgo Hoc N Hne5 eq_refl Hc1 XX) as (i & S & E). split; [ exact E | left ].
      exact (tw_tr m m1 mb O T1 (proj1 (flg_tw go k m1 mb i Sgo Hc1 S (tw_a _ _ T1)))). }
  apply RenderAnim.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Xn)]; [ | exfalso; exact (Xn (proj1 (B _ _ _ _ _ X7))) ].
  inv X8. exact (proj2 (B _ _ _ _ _ X7)).
Qed.
(* ---- 5. the update itself, by script ---- *)
Lemma ow_c : forall m, OW.obj_w G bm m -> exists fl gol gmo sdp gdi rs fs, Genv.find_symbol G OLP._gFreeObjectList = Some fl /\ Genv.find_symbol G OLP._gObjectLists = Some gol
  /\ Genv.find_symbol G OLP._gMarioObject = Some gmo /\ OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs /\ OW.rings m pool la = Some rs.
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exists fl, gol, gmo, sdp, gdi, rs, fs. repeat (split; [ assumption | ]). exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C).
Qed.
Lemma pb_glob : forall PB, Ple (Genv.genv_next G) PB -> forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Proof. intros PB N id b Sb ->. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N)). Qed.
Lemma sm_qn : forall rs k m m' obj, SurfMore.SM G obj m m' -> QN rs m m' k obj -> forall x, named m' x -> QN rs m m' k x.
Proof.
  intros rs k m m' obj S Q x (s & Os & E). refine (SurfMore.sm_n _ _ _ _ S (QN rs m m' k) Q _ s x Os E).
  intros s1 x1 O1 E1. left. exists s1. exact (conj O1 E1).
Qed.
(* what holds of ring k's neighbours: the cursor's lists before and after *)
Definition nxt (k : Z) (lst lst' : list Z) : Prop := (forall j, In j lst' -> In j lst /\ j <> k) /\ (forall j, In j lst -> j <> k -> In j lst').
Definition done (rs : list (list Z)) (lst' : list Z) (m' : mem) : Prop :=
  PW m' /\ CL lst' m' /\ (forall rs', OW.rings m' pool la = Some rs' -> nth 9 rs' [] = nth 9 rs []).
(* what the object's own update did, for the facts beside H (HoldTerX) *)
Definition XR (Q : block -> ptrofs -> mem -> Prop) (rs : list (list Z)) (k : Z) (m m' : mem) : Prop := exists go m2 PB no so t vr,
  Genv.find_symbol G BS._gCurrentObject = Some go /\ TW m m2 /\ PW m2 /\ Mem.load Mint32 m2 go 0 = Some (OW.slot_v pool k)
  /\ eval_funcall function_entry2 G m2 (Internal BS.f_cur_obj_update) [] t m' vr
  /\ Ple (Genv.genv_next G) PB /\ OtherKeep.Hk lp pool la PB no so rs k m2 m' /\ SpawnWalk.GFP lp m'
  /\ (forall v, rd_view G m2 = Some v -> exists w, rd_view G m' = Some w /\ v_unl w = v_unl v /\ (v_lids w <> [] -> v_lids v <> []) /\ entry w = entry v /\ talk w = talk v /\ HoldMore.dlgv w = HoldMore.dlgv v)
  /\ Q PB no m2.
Lemma not_lid : forall m v rs k x, rd_view G m = Some v -> OW.rings m pool la = Some rs -> OW.runs G pool m k OW.LIDS = false -> In x (v_lids v) -> l_k x <> k.
Proof. intros m v rs k x V R N I E. destruct (lids_of m v rs x V R I) as (_ & Q & _). rewrite E in Q. congruence. Qed.
Lemma not_lids : forall m k id, OW.runs G pool m k id = true -> Pos.eqb id OW.LIDS = false -> OW.runs G pool m k OW.LIDS = false.
Proof.
  intros m k id R N. destruct (OW.runs G pool m k OW.LIDS) eqn:E; [ | reflexivity ]. rewrite (LidUpd.runs_inj lp pool m k _ _ R E), Pos.eqb_refl in N. discriminate N.
Qed.
(* Mario's slot is in ring 0, so an update of a slot of another ring leaves his object's height *)
Lemma hk_hob : forall rs k PB no so m m', Ple (Genv.genv_next G) PB -> OW.obj_w G bm m -> OW.rings m pool la = Some rs ->
  (exists i, (0 < i)%nat /\ In k (nth i rs [])) -> OtherKeep.Hk lp pool la PB no so rs k m m' -> forall x, SavePin.hob G m x -> SavePin.hob G m' x.
Proof.
  intros rs k PB no so m m' Np O Rg (i & Hi & Ik) K x (p1 & j & Sp & Hj & Mo & L). rewrite Hp in Sp. injection Sp as <-.
  destruct (ow_c m O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (j1 & I1 & L1 & _).
  pose proof (LidView.ring_rng pool la m rs 0 j1 Rg ltac:(unfold OW.NLIST; lia) I1) as Hj1.
  assert (j1 = j) as ->. { apply (OW.slot_v_inj pool j1 j Hj1 Hj). unfold gl in Mo. rewrite E5 in Mo. rewrite CM.load_eq in Mo. congruence. }
  assert (ND : NoDup (concat rs)). { pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Q. exact (NoDup_app_remove_r _ _ Q). }
  exists pool, j. split; [ exact Hp | split; [ exact Hj | split ] ].
  - exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m m' Mint32 OLP._gMarioObject 0 _ K ltac:(vm_compute; reflexivity) Mo).
  - refine (OtherKeep.hk0 lp pool la PB no so rs k m m' j Mfloat32 164 _ K I1 _ _ _ _ L); [ intros ->; exact (CollWalk.nodup_disj rs 0 i k ND ltac:(lia) I1 Ik) | cbn [size_chunk]; lia .. ].
Qed.
(* the view unchanged: a coin formation or a box *)
Lemma row_same : forall rs k PB no so m m' lst lst', Ple (Genv.genv_next G) PB -> SpawnWalk.GFP lp m' -> LP.holdp G m' -> SurfMore.st0 G m' /\ SurfMore.sns G m' ->
  OW.rings m pool la = Some rs -> 0 <= k < OW.NSLOT -> OtherKeep.Hk lp pool la PB no so rs k m m' -> (forall v, rd_view G m = Some v -> rd_view G m' = Some v) ->
  OW.runs G pool m k OW.LIDS = false -> (forall x, named m' x -> QN rs m m' k x) -> ~ named m (OW.slot_v pool k) -> (OW.tsa G m = false -> LLS m') ->
  PW m -> CL lst m -> nxt k lst lst' -> OW.obj_w G bm m -> (exists i, (0 < i)%nat /\ In k (nth i rs [])) -> done rs lst' m'.
Proof.
  intros rs k PB no so m m' lst lst' Np Gx HP' St Rg Hk0 K Vw NL Nm Nk Ls HP HC (J1 & J2) O Ik. pose proof HP as ((_ & _ & Sp) & (v & V & _) & _).
  assert (Co : core m').
  { split; [ exact HP' | split; [ exact St | ] ]. apply (SavePin.pins_gl G m m'); [ | rewrite (SavePin.view_cut G m v V), (SavePin.view_cut G m' v (Vw v V)); reflexivity | rewrite (SavePin.view_obj G m v V), (SavePin.view_obj G m' v (Vw v V)); reflexivity | intros x E; exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m m' Mfloat32 level_update._gMarioStates SavePin.M_PY x K ltac:(vm_compute; reflexivity) E) | exact (hk_hob rs k PB no so m m' Np O Rg Ik K) | exact (SavePin.low_vw G m m' v v V (Vw v V) (fun X => X) (fun X => X)) | exact Sp ].
    intros id x [-> | ->] E;
      [ exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m m' Mint16signed save_file._gCurrSaveFileNum 0 x K ltac:(vm_compute; reflexivity) E)
      | exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m m' Mint16signed CA._gCameraMovementFlags 0 x K ltac:(vm_compute; reflexivity) E) ]. }
  destruct (row_keep rs k PB no so m m' v v lst lst' (pb_glob PB Np) Co Gx Rg Hk0 K V (Vw v V) eq_refl (fun _ e => e) (fun _ i _ => i) (fun _ i _ => i)) as (_ & Q);
    try assumption.
  intros U x I D. exact (conj U (conj I (conj D (not_lid m v rs k x V Rg NL I)))).
Qed.
Theorem coin_row : forall rs k i m m' lst lst', RUN k m m' -> A m -> PW m -> OW.rings m pool la = Some rs -> (0 < i < 12)%nat -> In k (nth i rs []) ->
  OW.runs G pool m k OW.COINF = true -> CL lst m -> nxt k lst lst' -> done rs lst' m' /\ XR (fun PB no m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfSame.LK lp PB no m2 m' /\ exists bnp, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp /\ Mem.load Mint32 m2 bnp 0 = Some (Vptr PB no)) rs k m m'.
Proof.
  intros rs k i m m' lst lst' (go & m2 & t & vr & Sgo & T & Lc & Ev) HA HP Rg Hi Ik Rk HC Nx.
  pose proof (tw_a _ _ T) as HA2. destruct (a_ow lp bm bc oc0 SafeB m2 HA2) as (O & Ph).
  pose proof (tw_p _ _ T HP) as HP2. pose proof (tw_c _ _ T _ HC) as HC2.
  rewrite <- (rings_same lp pool la Hl m m2 (tw_s _ _ T)) in Rg. rewrite <- (runs_same lp pool m m2 k OW.COINF (tw_s _ _ T)) in Rk.
  destruct (ow_c m2 O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (ph_facts m2 Ph) as (Cam & Au & Ta & Nb & _ & VP).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  pose proof (LidView.ring_rng pool la m2 rs i k Rg ltac:(unfold OW.NLIST; lia) Ik) as Hk0.
  pose proof HP2 as (((Hh & Pl) & St & _) & _).
  destruct (CoinEntry.coin_hold_ow lp H12 Hsq pool la fl gol gmo sdp gdi bm go bnp bsp PB no so m2 rs fs k Hp Hl E3 E4 E5 Sgo Snp L2 (VP bnp PB no Snp L2) Ssp L1 O C Au Ta Nb
    (ex_intro _ i (conj Hi Ik)) Rk Lc Cam (proj2 (proj2 (proj2 (proj2 (proj2 HP2))))) t m' vr Ev (conj Hh Pl)) as (HP' & K & LKm & (_ & _ & SMk) & Vw & Gx & Sx).
  specialize (Gx (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HP2)))))))).
  pose proof (SurfSame.lk_sf lp PB no bnp Snp bm m2 O L2 m' LKm) as F.
  split; [ | exists go, m2, PB, no, so, t, vr; repeat (split; [ assumption | ]); split; [ intros v0 V0; exists v0; split; [ exact (Vw v0 V0) | split; [ reflexivity | split; [ exact (fun h => h) | split; [ reflexivity | split; reflexivity ] ] ] ] | exact (conj Sx (conj LKm (ex_intro _ bnp (conj Snp L2)))) ] ].
  apply (row_same rs k PB no so m2 m' lst lst'); try assumption.
  - exact (SurfMore.sm_0 _ _ _ _ SMk St).
  - exact (not_lids m2 k _ Rk ltac:(vm_compute; reflexivity)).
  - intros x N. left. eapply named_sf; eassumption.
  - eapply coin_unnamed; eassumption.
  - intros E. refine ((fun Q => _) (proj1 (proj2 (proj2 (proj2 (proj2 HP2)))) E)). eapply lls_lk; [ eassumption .. | | exact Q ]. intros PB1 no1 bnp1 S1' L1'. rewrite Snp in S1'. injection S1' as <-. rewrite L2 in L1'. injection L1' as <- <-. exact LKm.
  - exists i. split; [ lia | exact Ik ].
Qed.
(* room in the pools: the counts, from nbd and the loop's budget *)
Lemma room : forall m d, LLS m -> 0 <= d -> OW.ctrv G m + d <= OW.NS + OW.DS -> forall PB no so bnp bsp bna bsa bdp,
  Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Genv.find_symbol G SL._sSurfacePool = Some bsp -> Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna ->
  Genv.find_symbol G SL._gSurfacesAllocated = Some bsa -> Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  OW.pool_lay no so /\ exists lo n a, 2908 <= lo <= n /\ n <= OW.NP_CAP /\ 0 <= a <= OW.SP_CAP /\ SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m n a
    /\ n + 4 * d <= OW.NP_CAP /\ a + d <= OW.SP_CAP.
Proof.
  intros m d ((PB & no & so & bnp & bsp & bna & bsa & bdp & lo & n & a & LY & Np & S1' & S2 & S3 & S4 & S5 & B1 & B2 & B3 & L) & Nb & _) Hd Bd PB1 no1 so1 bnp1 bsp1 bna1 bsa1 bdp1 T1 T2 T3 T4 T5 Q1 Q2.
  rewrite S1' in T1. injection T1 as <-. rewrite S2 in T2. injection T2 as <-. rewrite S3 in T3. injection T3 as <-. rewrite S4 in T4. injection T4 as <-. rewrite S5 in T5. injection T5 as <-.
  pose proof (SurfObj.l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L) as W1. pose proof (SurfObj.l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L) as W2. rewrite Q1 in W1. rewrite Q2 in W2. injection W1 as -> ->. injection W2 as ->.
  split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]).
  pose proof (SurfObj.l_na _ _ _ _ _ _ _ _ _ _ _ _ _ L) as La. pose proof (SurfObj.l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L) as Lb.
  change OW.NP_CAP with 7000 in *. change OW.SP_CAP with 2300 in *.
  pose proof (Nb bna bsa n a S3 S4 ltac:(lia) B3 La Lb) as Q.
  unfold OW.ctrv in Bd. rewrite S4, Lb in Bd. rewrite Int.signed_repr in Bd by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (NSD : OW.NS + OW.DS <= 2300) by (vm_compute; discriminate). lia.
Qed.
Lemma run_ctr : forall m m2 k, TW m m2 -> OW.obj_w G bm m -> OW.ctrv G m2 + OW.sdyn G pool m2 k = OW.ctrv G m + OW.sdyn G pool m k.
Proof.
  intros m m2 k T O. destruct (np_of m O) as (bnp & PB & no & Snp & L & _). destruct (tw_k _ _ T PB no bnp Snp L) as (_ & Kg & _).
  unfold OW.sdyn. rewrite !(runs_same lp pool m m2 k _ (tw_s _ _ T)). f_equal. unfold OW.ctrv.
  destruct (Genv.find_symbol G SL._gSurfacesAllocated) as [b|] eqn:Sb; [ | reflexivity ].
  rewrite (Kg SL._gSurfacesAllocated b Mint32 0 ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) Sb). reflexivity.
Qed.
Theorem box_row : forall rs k m m' lst lst', RUN k m m' -> A m -> PW m -> OW.tsa G m = false -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) ->
  OW.runs G pool m k OW.BOXS = true -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> In k lst -> CL lst m -> nxt k lst lst' -> done rs lst' m' /\ XR (fun _ _ m2 => (OtherKeep.same_scr pool k m2 m' /\ ListRel.LSR G k m2 m') /\ SurfMore.SM G (OW.slot_v pool k) m2 m') rs k m m'.
Proof.
  intros rs k m m' lst lst' (go & m2 & t & vr & Sgo & T & Lc & Ev) HA HP Ts Rg Ik Rk Bd Il HC Nx.
  rewrite <- (run_ctr m m2 k T (proj1 (a_ow lp bm bc oc0 SafeB m HA))) in Bd. rewrite <- (tw_t _ _ T) in Ts.
  pose proof (tw_a _ _ T) as HA2. destruct (a_ow lp bm bc oc0 SafeB m2 HA2) as (O & Ph).
  pose proof (tw_p _ _ T HP) as HP2. pose proof (tw_c _ _ T _ HC) as HC2.
  rewrite <- (rings_same lp pool la Hl m m2 (tw_s _ _ T)) in Rg. rewrite <- (runs_same lp pool m m2 k OW.BOXS (tw_s _ _ T)) in Rk.
  destruct (ow_c m2 O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (ph_facts m2 Ph) as (Cam & Au & Ta & Nb & _ & VP).
  pose proof (LidView.ring_rng pool la m2 rs 9 k Rg ltac:(unfold OW.NLIST; lia) Ik) as Hk0.
  pose proof HP2 as (((Hh & Pl) & St & _) & _ & _ & _ & Ls & Pn). specialize (Ls Ts).
  unfold OW.sdyn in Bd. rewrite Rk in Bd. change OW.D_BOX with 12 in Bd.
  destruct (BoxEntry.box_hold_ow lp H12 Hsq Hsv pool la fl gol gmo sdp gdi bm go m2 rs fs k Hp Hl E3 E4 E5 Sgo C Au Ta Nb Ik Rk Lc Cam Pn) with (t := t) (m' := m') (vr := vr)
    as (HP' & PB & no & so & K & (_ & _ & SMk) & Vw & Al & Sx & (LY & Np & bnp & bsp & bna & bsa & bdp & S1' & S2 & S3 & S4 & S5 & lo & n & a & B1 & B2 & B3 & L) & Gx); [ | exact Ev | exact (conj Hh Pl) | ].
  { intros PB no so bnp bsp bna bsa bdp S1' S2 S3 S4 S5 L2 L1.
    destruct (room m2 12 Ls ltac:(lia) Bd PB no so bnp bsp bna bsa bdp S1' S2 S3 S4 S5 L2 L1) as (LY & lo & n & a & B1 & B2 & B3 & L & N1 & N2).
    split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]). intros _. split; [ exact (TabsSine.read_sine G m2 Ta) | lia ]. }
  split; [ | exists go, m2, PB, no, so, t, vr; repeat (split; [ assumption | ]); split; [ intros v0 V0; exists v0; split; [ exact (Vw v0 V0) | split; [ reflexivity | split; [ exact (fun h => h) | split; [ reflexivity | split; reflexivity ] ] ] ] | exact (conj Sx SMk) ] ].
  apply (row_same rs k PB no so m2 m' lst lst'); try assumption.
  - exact (SurfMore.sm_0 _ _ _ _ SMk St).
  - exact (not_lids m2 k _ Rk ltac:(vm_compute; reflexivity)).
  - destruct Al as [Al | Al].
    + apply (sm_qn rs k m2 m' (OW.slot_v pool k) SMk). right. right. split; [ reflexivity | split; [ exact Ik | left; exact Al ] ].
    + apply (sm_qn rs k m2 m' HF.nul (Al HF.nul)). right. left. reflexivity.
  - destruct HC2 as (_ & _ & _ & _ & N). exact (N Ts k Il Hk0).
  - intros _. split; [ | exact (conj (SurfMore.sm_b _ _ _ _ SMk (proj1 (proj2 Ls))) (proj1 (SurfMore.sm_w _ _ _ _ SMk (proj2 (proj2 Ls))))) ]. exists PB, no, so, bnp, bsp, bna, bsa, bdp, lo, n, a. repeat (split; [ assumption | ]). exact L.
  - exists 9%nat. split; [ lia | exact Ik ].
Qed.
Theorem lid_row : forall rs k m m' lst lst', RUN k m m' -> A m -> PW m -> OW.tsa G m = false -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) ->
  OW.runs G pool m k OW.LIDS = true -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> In k lst -> CL lst m -> nxt k lst lst' -> done rs lst' m' /\ XR (fun _ _ m2 => (OtherKeep.same_scr pool k m2 m' /\ LidUpd.KX G pool k m2 m') /\ SurfMore.SM G (OW.slot_v pool k) m2 m') rs k m m'.
Proof.
  intros rs k m m' lst lst' (go & m2 & t & vr & Sgo & T & Lc & Ev) HA HP Ts Rg Ik Rk Bd Il HC (J1 & J2).
  rewrite <- (run_ctr m m2 k T (proj1 (a_ow lp bm bc oc0 SafeB m HA))) in Bd. rewrite <- (tw_t _ _ T) in Ts.
  pose proof (tw_a _ _ T) as HA2. destruct (a_ow lp bm bc oc0 SafeB m2 HA2) as (O & Ph).
  pose proof (tw_p _ _ T HP) as HP2. pose proof (tw_c _ _ T _ HC) as HC2.
  rewrite <- (rings_same lp pool la Hl m m2 (tw_s _ _ T)) in Rg. rewrite <- (runs_same lp pool m m2 k OW.LIDS (tw_s _ _ T)) in Rk.
  destruct (ow_c m2 O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (ph_facts m2 Ph) as (Cam & Au & Ta & Nb & Cr & VP).
  pose proof (LidView.ring_rng pool la m2 rs 9 k Rg ltac:(unfold OW.NLIST; lia) Ik) as Hk0.
  pose proof HP2 as (((Hh & Pl) & St & Sp) & (v & V & W) & _ & _ & Ls & (_ & _ & Gx0)). specialize (Ls Ts).
  assert (Bd2 : OW.ctrv G m2 + 2 <= OW.NS + OW.DS).
  { unfold OW.sdyn in Bd. rewrite Rk in Bd. change OW.D_BOX with 12 in Bd. change OW.D_LID with 2 in Bd. destruct (OW.runs G pool m2 k OW.BOXS); lia. }
  destruct (lid_in m2 v rs k V Rg Ik Rk) as (l & Rl & Ek & Iv).
  pose proof Hh as (_ & v1 & p1 & V1 & _ & Hv & _). rewrite V in V1. injection V1 as <-.
  destruct HC2 as (v1 & V1 & Lv & Dv & Nn). rewrite V in V1. injection V1 as <-.
  pose proof (Lv l Iv ltac:(rewrite Ek; exact Il)) as Al.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  pose proof (proj1 Ls) as (_ & _ & _ & _ & _ & bna & bsa & bdp & _ & _ & _ & _ & _ & _ & _ & S3 & S4 & S5 & _).
  destruct (room m2 2 Ls ltac:(lia) Bd2 PB no so bnp bsp bna bsa bdp Snp Ssp S3 S4 S5 L2 L1) as (LY & lo & n & a & B1 & B2 & B3 & L & N1 & N2).
  assert (LD : LidUpd.LD0 lp PB no so bnp bsp bna bsa bdp m2).
  { split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]). intros _. split; [ exact (TabsSine.read_sine G m2 Ta) | lia ]. }
  assert (Sv : LidView.sav_ok lp m2).
  { split; [ exact (proj1 Sp) | ]. destruct (linkorder_resolves_symbol lp level_update.prog save_file._gCurrCourseNum _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (bc1 & Sc).
    change (Genv.find_symbol G save_file._gCurrCourseNum = Some bc1) in Sc.
    exists (Int.repr FfWorld.WMOTR_COURSE). split; [ unfold gl; rewrite Sc, CM.load_eq; exact (Cr bc1 Sc) | vm_compute; split; discriminate ]. }
  destruct (LidEntry.lid_hold_ow lp H12 Hsq Hsv pool la fl gol gmo sdp gdi bm go m2 rs fs k v l PB no so bnp bsp bna bsa bdp Hp Hl E3 E4 E5 Sgo Snp Ssp S3 S4 S5 L2 L1 C Au Nb Ik Rk Lc Cam
    Sv LD V Hv Rl Al t m' vr Ev (conj Hh Pl)) as (HP' & K & Rk' & XK & (lo' & n' & a' & B1' & B2' & B3' & L' & _ & _ & SMk) & l' & Rl' & V' & U & Hv' & Gx).
  pose proof (LidView.rd_lid_k pool m' k l' Rl') as Ek'. pose proof U as (_ & O32 & _).
  assert (Il' : In l' (v_lids (LS.put v l'))).
  { cbn [LS.put v_lids]. apply in_map_iff. exists l. rewrite Ek, Ek', Z.eqb_refl. auto. }
  assert (Q : act0 m' k \/ dead m' k).
  { destruct (live l') eqn:Lx; [ left | right; exists (LS.put v l'), l'; exact (conj V' (conj Il' (conj Ek' Lx))) ].
    destruct (LidView.rd_lid_inv pool m' k l' Rl') as (_ & (g & Lg & Eg) & _). rewrite CM.load_eq in Lg. exists g. split; [ exact Lg | rewrite <- Eg; exact Lx ]. }
  assert (Co : core m').
  { split; [ exact HP' | split; [ exact (SurfMore.sm_0 _ _ _ _ SMk St) | ] ]. apply (SavePin.pins_gl G m2 m'); [ | rewrite (SavePin.view_cut G m2 v V), (SavePin.view_cut G m' _ V'); reflexivity | rewrite (SavePin.view_obj G m2 v V), (SavePin.view_obj G m' _ V'); reflexivity | intros x E; exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m2 m' Mfloat32 level_update._gMarioStates SavePin.M_PY x K ltac:(vm_compute; reflexivity) E) | exact (hk_hob rs k PB no so m2 m' Np O Rg (ex_intro _ 9%nat (conj (Nat.lt_0_succ 8) Ik)) K) | | exact Sp ].
    2: { apply (SavePin.low_vw G m2 m' v _ V V'); [ | exact (fun X => X) ]. unfold SavePin.low_at. change (entry (LS.put v l')) with (entry v). change (v_unl (LS.put v l')) with (v_unl v).
         destruct (v_lids v); [ destruct Iv | intros X; apply andb_prop in X as (X & _); rewrite X; reflexivity ]. }
    intros id x [-> | ->] E;
      [ exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m2 m' Mint16signed save_file._gCurrSaveFileNum 0 x K ltac:(vm_compute; reflexivity) E)
      | exact (OtherKeep.hk_gl lp pool la PB no so (pb_glob PB Np) rs k m2 m' Mint16signed CA._gCameraMovementFlags 0 x K ltac:(vm_compute; reflexivity) E) ]. }
  pose proof (Gx Gx0) as Gx1.
  split; [ | exists go, m2, PB, no, so, t, vr; repeat (split; [ assumption | ]); split; [ intros v0 V0; rewrite V in V0; injection V0 as <-; exists (LS.put v l'); split; [ exact V' | split; [ reflexivity | split; [ intros N E; apply N; cbn [LS.put v_lids]; rewrite E; reflexivity | split; [ reflexivity | split; reflexivity ] ] ] ] | exact (conj XK SMk) ] ].
  destruct (row_keep rs k PB no so m2 m' v (LS.put v l') lst lst' (pb_glob PB Np) Co (Gx Gx0) Rg Hk0 K V V' eq_refl) as (_ & R); [ .. | exact R ]; try assumption.
  - intros p. exact (put_vok v l l' p Hv Iv Al U).
  - intros x I N. apply put_other; [ exact I | rewrite Ek'; exact N ].
  - intros x I N. destruct (put_in v l' x I) as [-> | (J & _)]; [ destruct (N Ek') | exact J ].
  - intros Un x I D. destruct (put_late v l l' Hv Iv Al U Un x I D) as (J & D' & N). rewrite Ek' in N. exact (conj Un (conj J (conj D' N))).
  - apply (sm_qn rs k m2 m' (OW.slot_v pool k) SMk). right. right. exact (conj eq_refl (conj Ik Q)).
  - exact (Nn Ts k Il Hk0).
  - intros _. split; [ | exact (conj (SurfMore.sm_b _ _ _ _ SMk (proj1 (proj2 Ls))) (proj1 (SurfMore.sm_w _ _ _ _ SMk (proj2 (proj2 Ls))))) ]. exists PB, no, so, bnp, bsp, bna, bsa, bdp, lo', n', a'. repeat (split; [ assumption | ]). exact L'.
  - exists v. exact (conj V (conj Lv (conj Dv Nn))).
Qed.
End ROW.
