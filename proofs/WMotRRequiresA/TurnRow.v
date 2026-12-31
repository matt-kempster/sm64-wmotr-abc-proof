(* ======================================================================= *)
(* TurnRow.v -- the objects rows of the two walks (HoldTer.ter_sp,          *)
(* NonTerWalk.step_sp) from two assumptions (GOAL 2 objects):               *)
(*   ObjStep.cou_keeps / cou_keeps_t   the open natives, one call at a      *)
(*       time, of every script outside TurnTab.tn_list;                     *)
(*   turns_nt / turns_ter   the WHOLE UPDATE (cur_obj_update) of a slot     *)
(*       running one of TurnTab.turn_scripts, from the memory where it      *)
(*       starts.                                                            *)
(* WHY whole updates: the natives of these scripts keep the invariant only  *)
(* because of facts the lid rule has at the update's START: the box and the *)
(* lid stand at home (P1), the surface counters are in range (P3),          *)
(* gGfxPoolEnd points into gGfxPools (P4).  A native row speaks of any call *)
(* memory with the invariant, so it was FALSE on phantom states; an update  *)
(* has one start, where the walk holds those facts.                         *)
(* TurnTab.never_scripts need no row: ObjLists.lists_ok (inside H5) and     *)
(* ow_ter say that no listed slot runs them (P10).                          *)
(* bhvMario (P7): FS at his stage has ListRel.red_live (NonTerWalk.cbs): no  *)
(* finished red coin is on a list, so none is among the slots he touches.   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  Memory Globalenvs Events Smallstep Maps ClightBigstep.
From SM64.Generated Require object_list_processor level_update mario behavior_script behavior_data.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs Require ActionValueFrame Taint.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop StepFree ObjStep ClearKeep CollWalk FpuFloor FpuValue TurnTab.
From SM64.Proofs.WMotRRequiresA Require LidHold HoldFrame HoldSame HoldTer HoldRow HoldWalk NonTerWalk ObjLists NativeSweep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := behavior_script.
Module NW := NonTerWalk.
Module HF := HoldFrame.

(* a ring of the other lists runs none of the never scripts *)
Definition never_chk (f : nat -> list ident) : bool :=
  forallb (fun L => forallb (fun s => negb (existsb (Pos.eqb s) TurnTab.never_scripts)) (f L)) ObjLists.nt_rings.
Lemma never_ok : never_chk NW.scripts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma never_no : forall f, never_chk f = true -> forall L s, In L ObjLists.nt_rings -> In s (f L) -> ~ In s TurnTab.never_scripts.
Proof.
  intros f C L s HL Hs N. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) C L HL) s Hs) as Q. cbv beta in Q.
  assert (T : existsb (Pos.eqb s) TurnTab.never_scripts = true) by (apply existsb_exists; exists s; split; [ exact N | apply Pos.eqb_refl ]).
  rewrite T in Q. discriminate Q.
Qed.

Section TURN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV0 : FpuValue.sqrtf_value.
Hypothesis SS0 : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).

Section ROWS.
Variables pool la : block.
(* THE TURN ROWS.  Terrain stage, objects running (in a time stop a box and a
   lid are frozen, HoldTer.ts_froz: no update): slot k of ring 9 is a box or a
   lid, under its surface budget, still to run in this frame (so a lid is live); PW is the walk's invariant (places, PIN's
   gGfxPoolEnd, LLS). *)
Definition turn_ter : Prop := forall k rs m m', A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true ->
  OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
  LidHold.gl G m Mint32 BS._gCurrentObject 0 = Some (OW.slot_v pool k) -> NW.cou lp m m' ->
  A m' /\ ObjStep.ter_abd G m m'.
(* The other lists, in a time stop or not: slot k of ring L runs a turn script
   id of that ring; FS is the walk's invariant at the ring's stage (places,
   gfx_ok, lists_ok; before Mario's update also what the detection left him). *)
Definition turn_nt : Prop := forall L k id m m', In L ObjLists.nt_rings -> In id TurnTab.turn_scripts ->
  NW.FS lp bm bc oc0 SafeB pool la (NW.si L) m -> NW.at_turn lp pool la m L k id -> NW.cou lp m m' ->
  An m' /\ exists rs, OW.rings m' pool la = Some rs /\ In k (nth L rs []).
End ROWS.
Definition at_syms (P : block -> block -> Prop) : Prop := forall pool la,
  Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la -> P pool la.
Definition turns_ter : Prop := at_syms turn_ter.
Definition turns_nt : Prop := at_syms turn_nt.

Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation PW := (HoldTer.PW lp pool la).

Lemma nt_dec : forall k m, ObjStep.nt_at lp pool k m \/ exists id, In id TurnTab.tn_list /\ OW.runs G pool m k id = true.
Proof.
  intros k m. unfold ObjStep.nt_at. generalize TurnTab.tn_list. induction l as [| a l [IH | (id & I & R)]].
  - left. intros id [].
  - destruct (OW.runs G pool m k a) eqn:E; [ right; exists a; split; [ left; reflexivity | exact E ] | left ].
    intros id [<- | I]; [ exact E | exact (IH id I) ].
  - right. exists id. split; [ right; exact I | exact R ].
Qed.
Lemma runs_one : forall m k x y, OW.runs G pool m k x = true -> OW.runs G pool m k y = true -> x = y.
Proof.
  intros m k x y R1 R2. unfold OW.runs in *. destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b o] |]; try discriminate R1.
  exact (Genv.genv_vars_inj G _ _ (OW.sym_is_sound _ _ _ R1) (OW.sym_is_sound _ _ _ R2)).
Qed.
(* slot k in ring L, as the rows name it *)
Lemma inr_of : forall ls m L k rs, OW.obj_w G bm m -> OW.rings m pool la = Some rs -> (L < OW.NLIST)%nat -> In L ls -> In k (nth L rs []) ->
  ObjLoop.in_ring_l G bm ls m (ObjLoop.head_v la L) (OW.slot_v pool k).
Proof.
  intros ls m L k rs (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C) R HL Hi Hk.
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R in R1. injection R1 as <-.
  split; [ | exists la, L; exact (conj Hl (conj Hi eq_refl)) ].
  exists pool, la, rs, L, k. split; [ | exact (conj HL (conj eq_refl (conj Hk eq_refl))) ].
  split; [ exact Hp | split; [ exact Hl | exists fl, gol, gmo, sdp, gdi, fs; repeat (split; [ assumption | ]); exact C ] ].
Qed.
Lemma of_inr : forall ls m hd v, (forall j, In j ls -> (j < OW.NLIST)%nat) -> ObjLoop.in_ring_l G bm ls m hd v ->
  exists L rs k, OW.rings m pool la = Some rs /\ (L < OW.NLIST)%nat /\ In L ls /\ hd = ObjLoop.head_v la L /\ In k (nth L rs []) /\ v = OW.slot_v pool k.
Proof.
  intros ls m hd v LL ((p1 & l1 & rs & i & k & (E1 & E2 & fl & gol & gmo & sdp & gdi & fs & Q) & Hi & Eh & Hk & Ev) & (l2 & j & E3 & Hj & Eh2)).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  change (Genv.find_symbol G OLP._gObjectListArray = Some l2) in E3. rewrite Hl in E3. injection E3 as <-.
  destruct Q as (_ & _ & _ & _ & _ & C). exists i, rs, k.
  split; [ exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) | split; [ exact Hi | ] ].
  assert (Ij : In i ls); [ | exact (conj Ij (conj Eh (conj Hk Ev))) ].
  rewrite (ObjStep.head_inj la i j Hi (LL j Hj) (eq_trans (eq_sym Eh) Eh2)). exact Hj.
Qed.
Lemma ter_lt : forall j, In j ObjLoop.ter_ls -> (j < OW.NLIST)%nat.
Proof. intros j [<- | [<- | []]]; unfold OW.NLIST; lia. Qed.
Lemma nt_lt : forall j, In j ObjLoop.nt_ls -> (j < OW.NLIST)%nat.
Proof. intros j H. unfold ObjLoop.nt_ls in H. cbn [In] in H. unfold OW.NLIST. lia. Qed.
Lemma coin_out : ~ In OW.COINF TurnTab.tn_list.
Proof. intros I. pose proof (proj2 (TurnTab.tn_in _) I) as T. vm_compute in T. discriminate T. Qed.
Lemma slot_rng : forall m rs L k, OW.rings m pool la = Some rs -> (L < OW.NLIST)%nat -> In k (nth L rs []) -> 0 <= k < OW.NSLOT.
Proof. intros m rs L k R HL I. exact (ObjLoop.ring_k m pool la rs L k R HL I). Qed.

(* ---- 1. the terrain stage ---- *)
Definition lp_of (b : bool) : function := if b then OLP.f_update_objects_during_time_stop else OLP.f_update_objects_starting_at.
(* the loops' two stores are nothing the bookkeeping sees *)
Lemma abd_st : forall m m', OW.tsa G m' = OW.tsa G m -> OW.rings m' pool la = OW.rings m pool la ->
  (forall k id, OW.runs G pool m' k id = OW.runs G pool m k id) -> ObjStep.ter_abd G m m'.
Proof.
  intros m m' T R C. apply ObjStep.ter_abd_same; [ exact T | | ].
  - intros p l E1 E2. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exact R.
  - intros p k E1. rewrite Hp in E1. injection E1 as <-. apply ObjStep.sdyn_runs. intros x. exact (C k x).
Qed.
Lemma a_ow : forall m, A m -> OW.obj_w G bm m.
Proof. intros m (_ & _ & _ & _ & _ & O). exact O. Qed.
Lemma an_ow : forall m, An m -> OW.obj_w G bm m.
Proof. intros m (_ & _ & _ & _ & _ & O). exact O. Qed.
Lemma ow_ring : forall m, OW.obj_w G bm m -> exists rs, OW.rings m pool la = Some rs.
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exists rs1. exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C).
Qed.
Lemma act_a : forall m, A m -> ActionValueFrame.action_sat Taint.not_tainted m bm.
Proof. exact (@ObjStep.pobj_act lp ClearKeep.pf_on bm bc oc0 SafeB). Qed.

(* a box or a lid: its turn row, or frozen *)
Lemma ter_turn : turn_ter pool la -> forall b k rs le m t le' m' out, A m -> PW m -> OW.tsa G m = b -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) ->
  OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true -> (OW.tsa G m = false -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS) -> HoldTer.to_run lp pool k m ->
  le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre (lp_of b)) Sskip) t le' m' out -> A m' /\ ObjStep.ter_abd G m m'.
Proof.
  intros Tn b k rs le m t le' m' out HA HP Ts R I D Bd Lv Hv Hx. pose proof (slot_rng m rs 9 k R ltac:(unfold OW.NLIST; lia) I) as Hk.
  destruct b; cbn [lp_of] in Hx.
  - assert (X : exists go m1 i, Genv.find_symbol G BS._gCurrentObject = Some go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
      /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m') by (eapply proj2; eapply HoldTer.ts_froz with (m := m) (le := le); eassumption).
    destruct X as (go & m1 & i & Sgo & S1 & S2).
    assert (N : pool <> go) by (intros E; subst go; pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q; vm_compute in Q; discriminate Q).
    destruct (ObjStep.gco_step lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1 Sgo Hp S1 HA) as (HA1 & Hc1 & R1).
    destruct (ObjStep.gco_side lp go pool m m1 _ Sgo Hp S1) as (C1 & T1).
    destruct (ObjStep.flg_step lp bm Hbm_sym bc oc0 SafeB Hbc_sym go pool k m1 m' i Hp N S2 HA1 Hc1) as (HA2 & _ & R2).
    destruct (ObjStep.flg_side lp pool k m1 m' i Hp S2) as (C2 & T2).
    split; [ exact HA2 | apply abd_st ].
    + congruence.
    + rewrite (R2 la Hl). exact (R1 la Hl).
    + intros j id. rewrite (ObjStep.runs_ld G pool m1 m' j id (C2 j)). exact (ObjStep.runs_ld G pool m m1 j id (C1 j)).
  - assert (X : HoldRow.RUN lp bm pool la bc oc0 SafeB k m m') by (eapply HoldRow.sa_run; eassumption).
    destruct X as (go & m2 & t2 & vr & Sgo & T & Lc & Ev).
    pose proof (HoldRow.tw_a _ _ _ _ _ _ _ _ _ T) as HA2. pose proof (HoldSame.sv_sv0 _ _ _ _ (HoldRow.tw_s _ _ _ _ _ _ _ _ _ T)) as S.
    pose proof (HoldSame.rings_same lp pool la Hl m m2 S) as R2.
    assert (Cr : OW.ctrv G m2 + OW.sdyn G pool m2 k = OW.ctrv G m + OW.sdyn G pool m k) by (eapply HoldRow.run_ctr; [ exact T | exact (a_ow m HA) ]).
    assert (Ts2 : OW.tsa G m2 = false) by (rewrite (HoldRow.tw_t _ _ _ _ _ _ _ _ _ T); exact Ts).
    assert (Rg2 : OW.rings m2 pool la = Some rs) by (rewrite R2; exact R).
    assert (D2 : OW.runs G pool m2 k OW.BOXS = true \/ OW.runs G pool m2 k OW.LIDS = true) by (rewrite !(HoldSame.runs_same lp pool m m2 k _ S); exact D).
    assert (Bd2 : OW.ctrv G m2 + OW.sdyn G pool m2 k <= OW.NS + OW.DS) by (rewrite Cr; exact (Bd Ts)).
    assert (Lv2 : HoldTer.to_run lp pool k m2) by (destruct Lv as (l0 & I0 & C0); exists l0; exact (conj I0 (HoldRow.tw_c _ _ _ _ _ _ _ _ _ T l0 C0))).
    assert (Cu : LidHold.gl G m2 Mint32 BS._gCurrentObject 0 = Some (OW.slot_v pool k))
      by (unfold LidHold.gl; rewrite Sgo, SM64.Proofs.Interp.CMem.load_eq; exact Lc).
    destruct (Tn k rs m2 m' HA2 (HoldRow.tw_p _ _ _ _ _ _ _ _ _ T HP) Ts2 Rg2 I D2 Bd2 Lv2 Cu (ex_intro _ t2 (ex_intro _ vr Ev))) as (HA' & Ab).
    split; [ exact HA' | ]. apply (ObjStep.ter_abd_tr G m m2 m'); [ apply abd_st | exact Ab | ].
    + exact (HoldRow.tw_t _ _ _ _ _ _ _ _ _ T).
    + exact R2.
    + intros j id. exact (HoldSame.runs_same lp pool m m2 j id S).
    + intros p l E1 E2. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exists rs. rewrite R2. exact R.
Qed.
Theorem ter_row : forall b, @ObjStep.ter_row_nt lp ClearKeep.pf_on bm bc oc0 SafeB (@ObjStep.nxq lp ClearKeep.pf_on) (lp_of b) ->
  ObjStep.ter_ctr_row G bm A (lp_of b) -> turn_ter pool la -> HoldTer.ter_sp lp bm bc oc0 SafeB pool la b (lp_of b).
Proof using All.
  intros b K Cr Tn hd v le m t le' m' out HA HP Ts In' Vb Kb Lv Hv Ho Hx.
  pose proof (Cr hd v le m t le' m' out HA In' Vb Hv Ho Hx) as Hc.
  destruct (of_inr _ m hd v ter_lt In') as (L & rs & k & R & HL & IL & Eh & Ik & Ev). subst v.
  pose proof (slot_rng m rs L k R HL Ik) as Hk.
  assert (X : A m' /\ ObjLoop.in_ring_l G bm ObjLoop.ter_ls m' hd (OW.slot_v pool k) /\ ObjStep.ter_abd G m m').
  { destruct (nt_dec k m) as [Nt | (id & Ii & Ri)].
    - exact (K hd pool k le m t le' m' out Hp Hk Nt HA (ObjStep.nxq_on lp m (HoldWalk.pw_qt lp pool la Hp Hl m HP)) In' Hv Hx).
    - assert (HL2 : (L = 11 \/ L = 9)%nat) by (unfold ObjLoop.ter_ls in IL; cbn [In] in IL; lia).
      destruct (in_split _ _ Ik) as (pre & post & Es).
      assert (Q : OW.runs G pool m k OW.COINF = true \/ L = 9%nat /\ (OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true))
        by (do 3 eapply proj2; eapply HoldWalk.at_ring; eassumption).
      destruct Q as [Q | (-> & Q)]; [ exfalso; apply coin_out; rewrite <- (runs_one m k _ _ Ri Q); exact Ii | ].
      destruct (ter_turn Tn b k rs le m t le' m' out HA HP Ts R Ik Q (fun E => Kb k E Hk eq_refl) (Lv k rs R Ik eq_refl) Hv Hx) as (HA' & Ab).
      split; [ exact HA' | split; [ | exact Ab ] ]. destruct (ow_ring m' (a_ow m' HA')) as (rs' & R'). rewrite Eh.
      apply (inr_of _ m' 9 k rs' (a_ow m' HA') R' HL IL).
      destruct (proj2 Ab pool la rs rs' Hp Hl R R') as (E1 & _). destruct (E1 9%nat IL) as (ext & Ex & _). rewrite Ex. apply in_or_app. left. exact Ik. }
  destruct X as (HA' & I2 & Ab). exact (conj HA' (conj I2 (ObjStep.ter_post_of G m m' _ Ab (Hc (act_a m' HA'))))).
Qed.

(* ---- 2. the other lists ---- *)
Theorem nt_row : forall f, In f NW.loops -> @ObjStep.step_row_nt lp ClearKeep.pf_off bm bc oc0 SafeB (@ObjStep.nxq lp ClearKeep.pf_off) ObjLoop.nt_ls f ->
  turn_nt pool la -> NW.step_sp lp bm bc oc0 SafeB pool la f.
Proof using All.
  intros f If K Tn L v le m t le' m' out HL (HA & H) In' Hv Ho Hx.
  destruct (of_inr _ m _ v nt_lt In') as (L' & rs & k & R & HL' & IL & Eh & Ik & Ev). subst v.
  pose proof (ObjStep.head_inj la L L' (nt_lt L HL) HL' Eh) as E. subst L'. pose proof (slot_rng m rs L k R HL' Ik) as Hk.
  destruct (nt_dec k m) as [Nt | (id & Ii & Ri)].
  - assert (S1m : HF.S1 lp pool la m) by (destruct H as ((_ & Hh) & _); unfold NW.si in Hh; destruct (Nat.eqb L 10 || Nat.eqb L 0); exact (proj2 Hh)).
    exact (K _ pool k le m t le' m' out Hp Hk Nt HA (ObjStep.nxq_off lp m (HF.s1_nr9 lp pool la Hp Hl m S1m)) In' Hv Hx).
  - assert (B : exists go m1 i m2, Genv.find_symbol G BS._gCurrentObject = Some go /\ pool <> go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
      /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m2 /\ (m' = m2 \/ NW.cou lp m2 m')) by (eapply NW.body; eassumption).
    destruct B as (go & m1 & i & m2 & Sgo & Npg & S1 & S2 & D).
    destruct (ObjStep.gco_step lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1 Sgo Hp S1 HA) as (HA1 & Hc1 & R1).
    destruct (ObjStep.gco_side lp go pool m m1 _ Sgo Hp S1) as (C1 & _).
    destruct (ObjStep.flg_step lp bm Hbm_sym bc oc0 SafeB Hbc_sym go pool k m1 m2 i Hp Npg S2 HA1 Hc1) as (HA2 & Hc2 & R2).
    destruct (ObjStep.flg_side lp pool k m1 m2 i Hp S2) as (C2 & _).
    assert (R' : OW.rings m2 pool la = Some rs) by (rewrite (R2 la Hl), (R1 la Hl); exact R).
    assert (X : An m' /\ exists rs', OW.rings m' pool la = Some rs' /\ In k (nth L rs' [])).
    { destruct D as [-> | X]; [ exact (conj HA2 (ex_intro _ rs (conj R' Ik))) | ].
      assert (Hm1 : NW.H5 lp bm bc oc0 SafeB pool la (NW.si L) m1).
      { eapply NW.glob_h5 with (id := BS._gCurrentObject) (m := m); try eassumption; [ exact (NW.si_n L) | vm_compute; reflexivity ]. }
      assert (Hm2 : NW.H5 lp bm bc oc0 SafeB pool la (NW.si L) m2) by (eapply NW.flg_h5 with (m := m1); try eassumption; exact (NW.si_n L)).
      assert (Ri2 : OW.runs G pool m2 k id = true)
        by (rewrite (ObjStep.runs_ld G pool m1 m2 k id (C2 k)), (ObjStep.runs_ld G pool m m1 k id (C1 k)); exact Ri).
      assert (Sc : exists id2, In id2 (NW.scripts L) /\ OW.runs G pool m2 k id2 = true)
        by (eapply NW.script_of; try eassumption; exact (proj1 (proj2 (proj2 (proj2 (proj2 Hm2)))))).
      destruct Sc as (id2 & Is & Rn). pose proof (runs_one m2 k _ _ Rn Ri2) as E. subst id2.
      apply (Tn L k id m2 m' HL); [ | exact (conj HA2 Hm2) | | exact X ].
      - unfold TurnTab.tn_list in Ii. apply in_app_or in Ii as [Ii | Ii]; [ exact Ii | destruct (never_no NW.scripts never_ok L id HL Is Ii) ].
      - split; [ exists rs; exact (conj R' Ik) | split; [ exact Rn | split; [ exact Is | ] ] ].
        eapply NW.cur_gl; eassumption. }
    destruct X as (HA' & rs' & R2' & Ik'). split; [ exact HA' | exact (inr_of _ m' L k rs' (an_ow m' HA') R2' HL' HL Ik') ].
Qed.
End TURN.

(* HOW MUCH IS ASSUMED WHOLE, and how many native sites are left: counts *)
Lemma turn_counts :
  (List.length NativeSweep.open_sites, List.length TurnTab.row_sites, List.length TurnTab.turn_scripts, List.length TurnTab.never_scripts)
  = (14, 0, 9, 1)%nat.
Proof. vm_compute. reflexivity. Qed.
