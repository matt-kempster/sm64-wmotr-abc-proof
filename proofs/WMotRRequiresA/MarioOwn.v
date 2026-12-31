(* ======================================================================= *)
(* MarioOwn.v -- the clauses of ObjWorld.ow_core that execute_mario_action  *)
(* keeps because it stores nothing there (docs/mario-turn-plan.md, group    *)
(* a), from the turn's start m0 to the memory m' the action leaves:         *)
(* MarioEnd.ENTRY m0 m, MarioFoot.MFw m m'.  The action is not walked again.*)
(*   own_mf     own_kept from the three frame facts EmaEmb proves            *)
(*   own_ema    own_kept in EmaTurn's context                                *)
(*   ema_ow     obj_w at m' (stage 2), by MarioRest.rest_ow and MarioSurf     *)
(* Clauses about every listed slot are here for the slots but his where the *)
(* frame says nothing of his cell (oInteractType, oAction, the node type) or the *)
(* script moved it before the action (the script's words, oFlags).          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug macro_special_objects.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop SurfXf BhvVM ClearKeep CollSlots MarioFoot FfKeepCheck PollKeep.
From SM64.Proofs.WMotRRequiresA Require NonTerWalk NonTerTurn LidPlace MarioRaw EmaKeep MarioEnd EmaPost EmaRest EmaEmb EmaTurn.
Import ListNotations.
Local Open Scope Z_scope.
From SM64.Proofs.WMotRRequiresA Require ObjStep ObjRows EmaCall BhvStep SurfSame CoinHold.
From SM64.Proofs.WMotRRequiresA Require ListRel EmaSurf SurfXf HoldFrame SurfSo EnvUnl PoolData FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import MarioRest.
From SM64.Proofs.WMotRRequiresA Require MarioSurf MarioSplice.
Notation bhvM := behavior_data._bhvMario.
Local Existing Instance ClearKeep.pf_off.
Set Default Timeout 120.

(* the frame record names every global obj_w reads but the pool *)
Lemma ow_all : forallb (fun i => EmaPost.gk_ok i || Pos.eqb i object_list_processor._gObjectPool) PollKeep.ow_ids = true.
Proof. vm_compute. reflexivity. Qed.

Ltac ks := unfold MarioFoot.offist, MarioFoot.MF_IST, ObjWorld.stk_cell, ObjWorld.O_BHV, ObjWorld.O_CMD, ObjWorld.O_SIDX, ObjWorld.O_STK, ObjWorld.O_ACTION, ObjWorld.O_HSCOUNT, ObjWorld.O_BP2,
  ObjWorld.O_FLAGS, ObjWorld.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, ObjWorld.O_BPARAMS, ObjWorld.O_SCALEY, ObjWorld.O_OFLAGS,
  HITBOX_H_OFF, ObjWorld.O_RTYPE, ObjWorld.O_RINFO, ObjWorld.O_PARENT, ObjWorld.O_COLL, ObjWorld.O_NCOLL, ObjWorld.O_COLLS,
  ObjWorld.O_TIMER, ObjWorld.O_PREVACT, ObjWorld.O_HOMEX, ObjWorld.O_HOMEY, ObjWorld.O_HOMEZ, RAW_OFF in *; cbn [size_chunk] in *; lia.
Ltac inl := solve [ repeat (first [ left; reflexivity | right ]) ].

(* ---- 1. a slot whose cells are kept but oInteractStatus ---- *)
Section J.
Variables (ge : genv) (pool : block) (m m' : mem) (j : Z).
Hypothesis K : forall d ch, MarioFoot.offist d ch -> Mem.load ch m' pool (j * ObjWorld.OSZ + d) = Mem.load ch m pool (j * ObjWorld.OSZ + d).
Lemma ld_u : forall d, MarioFoot.offist d Mint32 -> ObjWorld.ld32 m' pool (j * ObjWorld.OSZ + d) = ObjWorld.ld32 m pool (j * ObjWorld.OSZ + d).
Proof. intros d O. unfold ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq. exact (K d Mint32 O). Qed.
Lemma runs_u : forall id, ObjWorld.runs ge pool m' j id = ObjWorld.runs ge pool m j id.
Proof. intros id. unfold ObjWorld.runs. rewrite ld_u by ks. reflexivity. Qed.
Lemma vm_at_u : forall st, In st BhvVM.vm_tab -> ObjWorld.vm_at ge pool m j st -> ObjWorld.vm_at ge pool m' j st.
Proof.
  intros st I ((b & Hs & L1) & L2 & F). pose proof (PollKeep.vm_depth st I) as Dp.
  split; [ exists b; rewrite K by ks; exact (conj Hs L1) | split; [ rewrite K by ks; exact L2 | ] ].
  intros n f Hn. pose proof (F n f Hn) as Fn.
  assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  unfold ObjWorld.stk_cell in *. rewrite <- Z.add_assoc in *. rewrite K by ks. exact Fn.
Qed.
Lemma vm_u : ObjWorld.vm_ok ge pool m j -> ObjWorld.vm_ok ge pool m' j.
Proof. intros H. apply ObjWorld.vm_ok_at in H as (st & I & V). apply ObjWorld.vm_ok_at. exists st. exact (conj I (vm_at_u st I V)). Qed.
Lemma sp_u : ObjWorld.sp_vm ge pool m j -> ObjWorld.sp_vm ge pool m' j.
Proof. intros (st & I & S & V). exists st. exact (conj I (conj S (vm_at_u st I V))). Qed.
Lemma kind_u : ObjWorld.kind_ok pool m j -> ObjWorld.kind_ok pool m' j.
Proof.
  intros (t & Lt & I & P & C & Px & Cx). exists t.
  split; [ rewrite K by ks; exact Lt | split; [ exact I | split; [ | split; [ | split ] ] ] ]; intros E.
  - destruct (P E) as (base & top & Hb & L1 & L2 & L3). exists base, top. rewrite !K by ks. exact (conj Hb (conj L1 (conj L2 L3))).
  - destruct (C E) as (y & Hy & L). exists y. rewrite K by ks. exact (conj Hy L).
  - destruct (Px E) as (x & z & base & top & Hb & L1 & L2 & L3). exists x, z, base, top. rewrite !K by ks. exact (conj Hb (conj L1 (conj L2 L3))).
  - destruct (Cx E) as (x & z & y & dj & Hy & Hd & L1 & L2 & L3). exists x, z, y, dj. rewrite !K by ks. exact (conj Hy (conj Hd (conj L1 (conj L2 L3)))).
Qed.
Lemma pin_u : ObjWorld.pin_at ge pool m j -> ObjWorld.pin_at ge pool m' j.
Proof.
  apply (ObjWorld.pin_at_eq' ge pool m m' j (fun id _ => runs_u id)); [ | apply ld_u; ks ].
  intros ch d I C. assert (S : size_chunk ch = 4) by (destruct C as [-> | ->]; reflexivity). apply K. unfold MarioFoot.offist. rewrite S.
  unfold ObjWorld.pin_offs in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ ks | ]). destruct I.
Qed.
End J.

(* ---- 3. from the frame facts ---- *)
Section OWN.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm pool la fl gol gmo sdp gdi : block) (k0 : Z) (m m' : mem) (rs : list (list Z)) (fs : list Z).
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hsd : Genv.find_symbol G debug._sDebugPage = Some sdp.
Hypothesis Rk0 : 0 <= k0 < ObjWorld.NSLOT.
Hypothesis Kg : forall id b ch z, EmaPost.gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Hypothesis Ko : forall k d ch, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> MarioFoot.offist d ch -> Mem.load ch m' pool (k * ObjWorld.OSZ + d) = Mem.load ch m pool (k * ObjWorld.OSZ + d).
Hypothesis Kh : forall d ch, In (d, ch) EmaPost.hc -> Mem.load ch m' pool (k0 * ObjWorld.OSZ + d) = Mem.load ch m pool (k0 * ObjWorld.OSZ + d).
Hypothesis RUN : ObjWorld.runs G pool m' k0 bhvM = true.
Hypothesis RUN0 : ObjWorld.runs G pool m k0 bhvM = true.
Hypothesis Kmo : Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF.
(* his collided list, his respawn info *)
Hypothesis Kn : Mem.load Mint16signed m' pool (k0 * ObjWorld.OSZ + 118) = Mem.load Mint16signed m pool (k0 * ObjWorld.OSZ + 118).
Hypothesis Kc : forall i, 0 <= i < 4 -> Mem.load Mint32 m' pool (k0 * ObjWorld.OSZ + 120 + 4 * i) = Mem.load Mint32 m pool (k0 * ObjWorld.OSZ + 120 + 4 * i).
Hypothesis Kt : Mem.load Mint16signed m' pool (k0 * ObjWorld.OSZ + 502) = Mem.load Mint16signed m pool (k0 * ObjWorld.OSZ + 502).
Hypothesis Kr : Mem.load Mint32 m' pool (k0 * ObjWorld.OSZ + 604) = Mem.load Mint32 m pool (k0 * ObjWorld.OSZ + 604).
Hypothesis W : ObjWorld.ow_core G pool la fl gol gmo sdp gdi bm m rs fs.
Hypothesis I0 : In k0 (concat rs).
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (ObjWorld.slot_v pool k0).

Let Vr : ObjWorld.rings m pool la = Some rs := ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W.
Lemma rk : forall k, In k (concat rs) -> 0 <= k < ObjWorld.NSLOT.
Proof.
  intros k I. apply in_concat in I as (l & Il & Ik). apply (In_nth _ _ []) in Il as (i & Hi & <-).
  rewrite (EmaPost.all_len lp pool la Hp Hl m rs Vr) in Hi. exact (ObjLoop.ring_k _ _ _ _ i k Vr Hi Ik).
Qed.
Lemma rn : forall i k, In k (nth i rs []) -> In k (concat rs).
Proof. intros i k I. exact (ObjRing.nth_in_concat _ _ _ I). Qed.
Lemma run : forall k id, In k (concat rs) -> ObjWorld.runs G pool m' k id = ObjWorld.runs G pool m k id.
Proof. intros k id I. eapply EmaPost.k_run; try eassumption. exact (rk k I). Qed.
Lemma hc_all : forall k d ch, 0 <= k < ObjWorld.NSLOT -> In (d, ch) EmaPost.hc -> Mem.load ch m' pool (k * ObjWorld.OSZ + d) = Mem.load ch m pool (k * ObjWorld.OSZ + d).
Proof. intros k d ch R I. eapply EmaPost.ka; eassumption. Qed.
Lemma lbhv : forall k, 0 <= k < ObjWorld.NSLOT -> Mem.load Mint32 m' pool (k * ObjWorld.OSZ + ObjWorld.O_BHV) = Mem.load Mint32 m pool (k * ObjWorld.OSZ + ObjWorld.O_BHV).
Proof. intros k R. apply (hc_all k 524 Mint32 R). unfold EmaPost.hc. cbn [In]. tauto. Qed.
Lemma lflg : forall k, 0 <= k < ObjWorld.NSLOT -> Mem.load Mint16signed m' pool (k * ObjWorld.OSZ + ObjWorld.O_FLAGS) = Mem.load Mint16signed m pool (k * ObjWorld.OSZ + ObjWorld.O_FLAGS).
Proof. intros k R. apply (hc_all k 116 Mint16signed R). unfold EmaPost.hc. cbn [In]. tauto. Qed.
Lemma lpar : forall k, 0 <= k < ObjWorld.NSLOT -> Mem.load Mint32 m' pool (k * ObjWorld.OSZ + ObjWorld.O_PARENT) = Mem.load Mint32 m pool (k * ObjWorld.OSZ + ObjWorld.O_PARENT).
Proof. intros k R. apply (hc_all k 104 Mint32 R). unfold EmaPost.hc. cbn [In]. tauto. Qed.
Lemma isb : forall k id, 0 <= k < ObjWorld.NSLOT -> ObjWorld.is_bhv G pool m' k id -> ObjWorld.is_bhv G pool m k id.
Proof. intros k id R (b & S & L). exists b. rewrite (lbhv k R) in L. exact (conj S L). Qed.
Lemma isb' : forall k id, 0 <= k < ObjWorld.NSLOT -> ObjWorld.is_bhv G pool m k id -> ObjWorld.is_bhv G pool m' k id.
Proof. intros k id R (b & S & L). exists b. rewrite (lbhv k R). exact (conj S L). Qed.
(* his slot runs bhvMario, so no other script *)
Lemma his_run : forall x id, ObjWorld.runs G pool x k0 bhvM = true -> id <> bhvM -> ObjWorld.runs G pool x k0 id = false.
Proof.
  intros x id R N. unfold ObjWorld.runs, ObjWorld.sym_is in *. destruct (ObjWorld.ld32 x pool (k0 * ObjWorld.OSZ + ObjWorld.O_CMD)) as [[ | | | | | b o]|]; try reflexivity.
  destruct (Genv.find_symbol G bhvM) as [b1|] eqn:S1; [ | discriminate R ]. apply Pos.eqb_eq in R. subst b1.
  destruct (Genv.find_symbol G id) as [b2|] eqn:S2; [ | reflexivity ]. apply Pos.eqb_neq. intros ->. exact (N (Genv.genv_vars_inj G _ _ S2 S1)).
Qed.
(* nor has he the hidden star's oBehavior *)
Lemma his_nhs : ~ ObjWorld.is_bhv G pool m k0 ObjWorld.HSTARS.
Proof.
  intros H. pose proof (proj2 (proj2 (proj2 (proj2 (ObjWorld.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ W)))) k0 I0 H) as Q.
  rewrite (his_run m ObjWorld.HSTARS RUN0 ltac:(discriminate)) in Q. discriminate Q.
Qed.

Theorem own_mf : own_kept G pool la fl gol gmo sdp bm k0 m' rs fs.
Proof.
  pose proof W as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
    Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
  pose proof (fun k I N d ch O => Ko k d ch (rk k I) N O) as SK.
  assert (Rf : forall k, In k fs -> 0 <= k < ObjWorld.NSLOT /\ k <> k0).
  { intros k I. split; [ exact (ObjRing.fchain_range pool m fs (proj1 (proj2 (proj1 (ObjRing.free_list_iff pool m fl fs) Cf))) k I) | intros ->; exact (ObjRing.nodup_app_disj _ _ k0 (proj1 Cp) I0 I) ]. }
  constructor.
  - rewrite (Kg object_list_processor._gObjectLists gol Mint32 0 ltac:(vm_compute; reflexivity) Hgl). exact Cg.
  - refine (eq_trans _ Cr). eapply EmaPost.k_rings; eassumption.
  - refine (eq_trans _ Cf). eapply EmaPost.k_free; eassumption.
  - exact Cp.
  - intros k I. rewrite (lflg k (proj1 (Rf k I))). exact (Cfo k I).
  - destruct Cm as (k & I & L1 & L2 & Kd). exists k. split; [ exact I | split; [ rewrite (Kg object_list_processor._gMarioObject gmo Mint32 0 ltac:(vm_compute; reflexivity) Hmo); exact L1 | split; [ rewrite Kmo; exact L2 | ] ] ].
    assert (E : k = k0).
    { rewrite Lm in L1. assert (Q : ObjWorld.slot_v pool k0 = ObjWorld.slot_v pool k) by congruence. exact (eq_sym (ObjWorld.slot_v_inj pool k0 k Rk0 (rk k (rn 0 k I)) Q)). }
    subst k. intros j Ij N. exact (kind_u pool m m' j (SK j Ij N) (Kd j Ij N)).
  - intros k I. destruct (Cs k I) as (id & b & o & Il & S & L). destruct (Z.eq_dec k k0) as [-> | N].
    + destruct (EmaPost.run_word lp pool k0 m' RUN) as (b' & o' & S' & L'). destruct (EmaPost.run_word lp pool k0 m RUN0) as (b1 & o1 & S1 & L1).
      change (k0 * ObjWorld.OSZ + ObjWorld.O_CMD) with (k0 * ObjWorld.OSZ + 460) in *. rewrite S1 in S'. injection S' as <-. rewrite L1 in L. injection L as <- <-. exists id, b1, o'. exact (conj Il (conj S L')).
    + exists id, b, o. rewrite (SK k I N) by ks. exact (conj Il (conj S L)).
  - intros k I N bh t Ib Hb. apply (isb k bh (rk k I)) in Hb.
    destruct (Ca k I bh t Ib Hb) as (a & La & R). exists a. rewrite (SK k I N) by ks. exact (conj La R).
  - intros k I. destruct (Crd k I) as (N1 & R). split; [ intros H; exact (N1 (isb k _ (rk k I) H)) | ].
    intros H. apply (isb k _ (rk k I)) in H. destruct (Z.eq_dec k k0) as [-> | N].
    + exfalso. exact (his_nhs H).
    + rewrite (SK k I N) by ks. exact (R H).
  - rewrite (Kg debug._sDebugPage sdp Mint8signed 0 ltac:(vm_compute; reflexivity) Hsd). exact (proj1 Cdb).
  - intros k I. destruct (Cd12 k I) as (id & b & o & Il & S & L). destruct (Z.eq_dec k k0) as [-> | N].
    + destruct (EmaPost.run_word lp pool k0 m' RUN) as (b' & o' & S' & L'). destruct (EmaPost.run_word lp pool k0 m RUN0) as (b1 & o1 & S1 & L1).
      change (k0 * ObjWorld.OSZ + ObjWorld.O_CMD) with (k0 * ObjWorld.OSZ + 460) in *. rewrite S1 in S'. injection S' as <-. rewrite L1 in L. injection L as <- <-. exists id, b1, o'. exact (conj Il (conj S L')).
    + exists id, b, o. rewrite (SK k (rn 12 k I) N) by ks. exact (conj Il (conj S L)).
  - destruct Cct as (b & S & L). exists b. split; [ exact S | ]. intros j id H. rewrite (Kg behavior_script._BehaviorCmdTable b Mint32 _ ltac:(vm_compute; reflexivity) S). exact (L j id H).
  - intros k I N. exact (vm_u G pool m m' k (SK k I N) (Cvm k I)).
  - assert (E : forall id, filter (ObjWorld.is_bhv_b G pool m' id) (concat rs) = filter (ObjWorld.is_bhv_b G pool m id) (concat rs)).
    { intros id. apply filter_ext_in. intros k I. unfold ObjWorld.is_bhv_b, ObjWorld.ld32. rewrite !ObjWorld.CM.load_eq, (lbhv k (rk k I)). reflexivity. }
    unfold ObjWorld.coll_ok. rewrite !E. exact Cco.
  - destruct Cctr as (a & (b & S & L) & R). exists a. split; [ exists b; split; [ exact S | rewrite (Kg surface_load._gSurfacesAllocated b Mint32 0 ltac:(vm_compute; reflexivity) S); exact L ] | exact R ].
  - intros i k I. unfold ObjWorld.sdyn. rewrite !(run k _ (rn i k I)). exact (proj1 Cter i k I).
  - intros i k Hi I. rewrite !(run k _ (rn i k I)). exact (proj1 (proj2 Cter) i k Hi I).
  - rewrite (map_ext_in (ObjWorld.sdyn G pool m') (ObjWorld.sdyn G pool m)); [ exact (proj1 (proj2 (proj2 Cter))) | ].
    intros k I. unfold ObjWorld.sdyn. rewrite !(run k _ (rn 9 k I)). reflexivity.
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N].
    + apply ObjWorld.coll_set_other; apply (his_run m' _ RUN); discriminate.
    + apply (ObjWorld.coll_set_ext G pool m m' k); [ apply (SK k I N); ks | apply (SK k I N); ks | exact (proj1 (proj2 (proj2 (proj2 Cter))) k I) ].
  - eapply EmaPost.k_scr; eassumption.
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ eapply EmaRest.resp_mf; try eassumption; exact (Cresp k0 I) | ].
    destruct (Cresp k I) as (t & Lt & R1 & R2). exists t. rewrite !(SK k I N) by ks. split; [ exact Lt | split; [ | exact R2 ] ].
    intros Et. destruct (R1 Et) as (b & o & Lr & [H | (no & (bn & Sn & Ln) & H)]); exists b, o; (split; [ exact Lr | ]); [ left; exact H | right ].
    exists no. split; [ exists bn; split; [ exact Sn | rewrite (Kg surface_load._sSurfaceNodePool bn Mint32 0 ltac:(vm_compute; reflexivity) Sn); exact Ln ] | exact H ].
  - eapply EmaRest.gfx_mf; eassumption.
  - destruct Cpar as (P1 & P2). split; [ intros k R; rewrite (lpar k (rk k R)); exact (P1 k R) | ].
    intros k id I Ii R. rewrite (run k id I) in R. rewrite (lpar k (rk k I)). exact (P2 k id I Ii R).
  - intros k t I N L T. rewrite (SK k I N) in L by ks. exact (sp_u G pool m m' k (SK k I N) (proj1 Ccls k t I L T)).
  - intros k I. destruct (Cnco k I) as (n & Ln & Rn). exists n. split; [ | exact Rn ]. rewrite <- Ln. destruct (Z.eq_dec k k0) as [-> | N]; [ exact Kn | apply (SK k I N); ks ].
  - intros k Rk Lk i Ri. rewrite (Kg object_list_processor._gMarioObject gmo Mint32 0 ltac:(vm_compute; reflexivity) Hmo) in Lk. pose proof Lk as Lk0. rewrite Lm in Lk.
    assert (Q : ObjWorld.slot_v pool k0 = ObjWorld.slot_v pool k) by congruence. apply (ObjWorld.slot_v_inj pool k0 k Rk0 Rk) in Q. subst k.
    destruct (Cmco k0 Rk Lk0 i Ri) as (v & Lv & Sv). exists v. split; [ | exact Sv ]. change ObjWorld.O_COLLS with 120 in *. rewrite (Kc i Ri). exact Lv.
  - intros k bh I N Ib H. apply (isb k bh (rk k I)) in H.
    exact (sp_u G pool m m' k (SK k I N) (proj1 Ctie k bh I Ib H)).
  - intros k I N. exact (pin_u G pool m m' k (SK k I N) (Cpin k I)).
  - apply (ObjWorld.rc_tie_ext G pool m m' rs rs); [ | exact (proj1 (proj2 (proj2 Cc2))) ].
    intros k I. exact (conj I (conj (run k _ I) (conj (lbhv k (rk k I)) (fun X => X)))).
  - destruct (proj2 (proj2 (proj2 Cc2))) as ((j & Ij & Hj) & T). split.
    + exists j. split; [ exact Ij | ]. pose proof (rn _ j Ij) as Ic.
      assert (N : j <> k0) by (intros ->; pose proof (proj1 Hj) as Q; rewrite (his_run m ObjWorld.HSTARS RUN0 ltac:(discriminate)) in Q; discriminate Q).
      apply (ObjWorld.hsl_at_ext G pool m m' j (run j _ Ic) (lbhv j (rk j Ic))); [ | | | exact (lflg j (rk j Ic)) | exact Hj ]; apply (SK j Ic N); ks.
    + apply (ObjWorld.hs_tie_ext G pool m m' rs rs); [ | exact T ]. intros k I. exact (conj I (conj (run k _ I) (lbhv k (rk k I)))).
  - split.
    + intros k I. exact (ObjWorld.bhv_at_eq G pool m m' k (lbhv k (rk k I)) (proj1 Cbh k I)).
    + apply (ObjWorld.bh3_ok_ext G m m'); [ | exact (proj2 Cbh) ]. intros s b Is S. apply (Kg s b); [ | exact S ].
      assert (A : forallb EmaPost.gk_ok ObjWorld.BH3 = true) by (vm_compute; reflexivity). exact (proj1 (forallb_forall _ _) A s Is).
  - intros k I N. apply (ObjWorld.flg_at_ext G pool m m' k); [ intros s _ R; rewrite (run k s I) in R; exact R | apply (SK k I N); ks | intros s _ _; split; apply (SK k I N); ks | exact (Cfl k I) ].
  - intros k R N. pose proof (Ko k 0 Mint16signed R N ltac:(ks)) as E. rewrite Z.add_0_r in E. rewrite E. exact (Cn24 k R).
  - apply (ObjWorld.pca_ok_ext G pool m m' rs rs); [ | exact Cpca ]. intros k I P. split; [ exact I | split; [ | exact (lflg k (rk k I)) ] ].
    exact (ObjWorld.pc_run_ext G pool m' m k (fun id _ => eq_sym (run k id I)) P).
  - destruct Cfix as (Cfix & Cstp).
    assert (RA : forall j id, 0 <= j < ObjWorld.NSLOT -> ObjWorld.runs G pool m' j id = ObjWorld.runs G pool m j id) by (intros j id Rj; eapply EmaPost.k_run; eassumption).
    assert (NH : forall id, id <> bhvM -> ObjWorld.runs G pool m k0 id = false) by (intros id N; exact (his_run m id RUN0 N)).
    split; [ | split ].
    2: { intros i j Ii Ij Ri Rj. rewrite (run i _ Ii) in Ri. rewrite (run j _ Ij) in Rj. exact (proj1 Cstp i j Ii Ij Ri Rj). }
    2: { intros k j I R Rj L. rewrite (run k _ I) in R. rewrite (lpar k (rk k I)) in L. rewrite !(RA j _ Rj). exact (proj2 Cstp k j I R Rj L). }
    intros k I. destruct (Cfix k I) as (F1 & F2 & F3 & F4 & F5). unfold ObjWorld.fix_at. destruct (Z.eq_dec k k0) as [-> | N].
    + rewrite !(run k0 _ I), (NH ObjWorld.BOXS), (NH ObjWorld.LIDS), (NH ObjWorld.COINFS), (NH ObjWorld.REDS) by discriminate.
      split; [ intros [R | R]; discriminate R | split; [ | split; [ intros R; discriminate R | split; [ intros R; discriminate R | ] ] ] ].
      * intros s Es R. rewrite (run k0 _ I) in R. exact (isb' k0 _ (rk k0 I) (F2 s Es R)).
      * apply ObjWorld.sink_other. intros s Hs. rewrite (run k0 _ I). apply NH. intros ->. repeat (destruct Hs as [Hs | Hs]; [ discriminate Hs | ]). exact Hs.
    + rewrite !(run k _ I). split; [ | split; [ | split; [ | split ] ] ].
      * intros R a Ha. rewrite <- Z.add_assoc. rewrite (SK k I N); [ rewrite Z.add_assoc; exact (F1 R a Ha) | ].
        unfold ObjWorld.ANGV in Ha. cbn [In] in Ha. destruct Ha as [<- | [<- | [<- | []]]]; ks.
      * intros s Es R. rewrite (run k _ I) in R. exact (isb' k _ (rk k I) (F2 s Es R)).
      * intros R j Rj L. rewrite (lpar k (rk k I)) in L. rewrite !(RA j _ Rj). exact (F3 R j Rj L).
      * intros R. rewrite (SK k I N) by ks. exact (F4 R).
      * apply (ObjWorld.sink_at_ext G pool m m' k); [ intros s _; exact (run k s I) | | exact F5 ].
        intros s _ _. split; [ | split ]; apply (SK k I N); ks.
Qed.
End OWN.

(* no reachable script state has his command pointer at word 0 and a pushed stack (see ema_ow) *)
Lemma his_start : forall st, In st BhvVM.vm_tab -> BhvVM.v_s st = bhvM -> BhvVM.v_i st = 0%nat -> BhvVM.v_k st = [].
Proof.
  assert (A : forallb (fun st => negb (Pos.eqb (BhvVM.v_s st) bhvM && Nat.eqb (BhvVM.v_i st) 0) || match BhvVM.v_k st with [] => true | _ => false end) BhvVM.vm_tab = true) by (vm_compute; reflexivity).
  intros st I S K. pose proof (proj1 (forallb_forall _ _) A st I) as X. cbv beta in X. rewrite S, K, Pos.eqb_refl in X. cbn [andb negb orb Nat.eqb] in X.
  destruct (BhvVM.v_k st); [ reflexivity | discriminate X ].
Qed.

(* ---- 4. at Mario's turn ---- *)
(* what x may change of m': his raw words the copy writes, his script's cells *)
Definition TL (pool : block) (k0 : Z) : SurfXf.reg := fun b z => b = pool /\ (160 <= z - k0 * ObjWorld.OSZ < 288 \/ 460 <= z - k0 * ObjWorld.OSZ < 502).
Section EMA.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la fl gol gmo bco bcc bnp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem).
Hypothesis HA : @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m0.
Hypothesis Q : MarioRaw.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0.
Hypothesis Rk0 : 0 <= k0 < ObjWorld.NSLOT.
Hypothesis E : MarioEnd.ENTRY lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m.
Hypothesis F : MarioFoot.MFw G bm m m'.
Hypothesis U : CollSlots.used_slot bm m.
(* 2026-12-28, FOUND: obj_w is FALSE at m' itself in the first frame of his script: his command pointer still names word 0 (only
   cur_obj_update writes it, after the loop) while the stack holds BEGIN_LOOP's return address, and no state of vm_tab has both.
   So the theorem is about x: m' (or what the copy makes of it) with his script's cells as at the ghost g of MarioEnd.ENTRY,
   which has them from one state st0 *)
Variables (g x : mem) (st0 : BhvVM.vst).
Hypothesis Eg : BhvVM.v_s st0 = ObjWorld.MARIOS.
Hypothesis Rg : EmaCall.GRm lp pool bcc k0 m0 g m.
Hypothesis Hg : ObjRows.GP lp bm bc oc0 SafeB pool (k0 * ObjWorld.OSZ) st0 (EmaCall.XK lp Vundef pool k0) g.
Hypothesis Rx : SurfXf.fr (TL pool k0) m' x.
Hypothesis Dst : (List.length (BhvVM.v_k st0) <= 8)%nat.
(* his command pointer, stack index and the pushed words; not the bytes above the stack: g's may hold any old pointer *)
Definition LVC (d : Z) : Prop := d = 460 \/ d = 464 \/ exists n, 0 <= n < Z.of_nat (List.length (BhvVM.v_k st0)) /\ d = 468 + 4 * n.
Hypothesis Vx : forall d v, LVC d -> Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + d) = Some v -> Mem.load Mint32 x pool (k0 * ObjWorld.OSZ + d) = Some v.

Lemma mN : Ple (Genv.genv_next G) (Mem.nextblock m').
Proof.
  pose proof (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA) as N. refine (Ple_trans _ _ _ N (Ple_trans _ _ _ (proj1 (proj1 (proj2 (proj2 (proj2 E))))) _)). exact (MarioFoot.mf_nb _ _ _ _ (MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ F))).
Qed.
Lemma xg : forall id b ch z, id <> object_list_processor._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch x b z = Mem.load ch m' b z.
Proof.
  intros id b ch z N S. apply (SurfXf.fr_load _ _ _ _ _ _ Rx (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) mN)).
  intros i _ (X & _). subst b. exact (N (Genv.genv_vars_inj G _ _ S Hp)).
Qed.
Lemma xs : forall k d ch, 0 <= k < ObjWorld.NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> k <> k0 \/ d + size_chunk ch <= 160 \/ 288 <= d /\ d + size_chunk ch <= 460 \/ 502 <= d ->
  Mem.load ch x pool (k * ObjWorld.OSZ + d) = Mem.load ch m' pool (k * ObjWorld.OSZ + d).
Proof.
  intros k d ch Rk D0 D1 D. apply (SurfXf.fr_load _ _ _ _ _ _ Rx (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) mN)).
  intros i Hi (_ & X). change ObjWorld.OSZ with 608 in *. lia.
Qed.
Lemma xrun : ObjWorld.runs G pool x k0 bhvM = true.
Proof.
  pose proof (proj2 (ObjStep.runs_Vo lp pool k0 g st0 ObjWorld.MARIOS (proj1 (proj2 Hg))) Eg) as X. unfold ObjWorld.runs, ObjWorld.ld32 in *. rewrite ObjWorld.CM.load_eq in *.
  change ObjWorld.O_CMD with 460 in *. destruct (Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + 460)) as [v|] eqn:L; [ | discriminate X ].
  rewrite (Vx 460 v (or_introl eq_refl) L). exact X.
Qed.

(* m': the memory execute_mario_action leaves (EmaRow.ema_call's m') *)
Theorem own_ema : exists sdp gdi fs, Genv.find_symbol G debug._sDebugPage = Some sdp /\ Genv.find_symbol G debug._gDebugInfo = Some gdi
  /\ ObjWorld.ow_core G pool la fl gol gmo sdp gdi bm m0 rs fs /\ own_kept G pool la fl gol gmo sdp bm k0 x rs fs.
Proof.
  pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB m0 HA) as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. pose proof (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) as R2. rewrite R2 in R1. injection R1 as <-.
  exists sdp, gdi, fs. split; [ exact E6 | split; [ exact E7 | split; [ exact W | ] ] ].
  pose proof (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA) as N0. pose proof (proj1 (proj2 (proj2 (proj2 E)))) as Ren.
  pose proof (MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Rn0. pose proof (MarioRaw.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Lm.
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * ObjWorld.OSZ)))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  assert (Own : forall d ch, In (d, ch) FfKeepCheck.own_cells -> 502 <= d -> d + size_chunk ch <= 504 \/ 512 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k0 * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k0 * ObjWorld.OSZ + d))
    by exact (EmaTurn.own_c lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m m' HA Q Rk0 E F).
  assert (Bn : bm <> bcc /\ bm <> pool) by (split; intros ->; [ pose proof (Genv.genv_vars_inj G _ _ Hbm Hcc) as X | pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as X ]; discriminate X).
  pose proof (MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ F)) as Z0. pose proof (EmaKeep.u0 k0 Rk0) as U0.
  assert (Xh : forall d ch, In (d, ch) EmaPost.hc -> Mem.load ch x pool (k0 * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k0 * ObjWorld.OSZ + d)).
  { intros d ch I. rewrite <- (EmaEmb.c_h lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F Lo Rn0 d ch I). unfold EmaPost.hc in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; apply xs; [ exact Rk0 | lia | cbn [size_chunk]; lia | first [ right; left; cbn [size_chunk]; lia | do 3 right; lia ] ] | ]). destruct I. }
  apply (own_mf lp bm pool la fl gol gmo sdp gdi k0 m0 x rs fs Hp Hl Hf Hgl Hmo E6 Rk0
    (fun id b ch z Ei S => eq_trans (xg id b ch z ltac:(intros ->; vm_compute in Ei; discriminate Ei) S) (EmaEmb.c_g lp bm pool bcc k0 m0 m m' Hp Hcc N0 Ren F id b ch z Ei S))
    (fun k d ch Rk N O => eq_trans (xs k d ch Rk (proj1 O) (proj1 (proj2 O)) (or_introl N)) (EmaEmb.c_o lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F U Lo Rn0 k d ch Rk N O)) Xh xrun Rn0).
  - rewrite (xg level_update._gMarioStates bm Mint32 MARIOOBJ_OFF ltac:(discriminate) Hbm).
    rewrite (MarioFoot.mf_mo _ _ _ _ Z0), Lo. symmetry. rewrite <- Lo. symmetry. exact (EmaTurn.en_g lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m E bm Mint32 MARIOOBJ_OFF (proj1 Bn) (proj2 Bn) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) N0)).
  - rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). pose proof (MarioFoot.mf_num _ _ _ _ Z0 pool _ Lo) as X. unfold MarioFoot.same in X. rewrite U0 in X. change (k0 * ObjWorld.OSZ + 118) with (k0 * 608 + NUMCOLL_OFF). rewrite X.
    change (k0 * 608 + NUMCOLL_OFF) with (k0 * ObjWorld.OSZ + 118). eapply EmaEmb.en_pool; try eassumption; cbn [size_chunk]; lia.
  - intros i Ri. rewrite <- (Z.add_assoc (k0 * ObjWorld.OSZ) 120 (4 * i)), xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). rewrite Z.add_assoc.
    pose proof (MarioFoot.mf_coll _ _ _ _ Z0 pool _ i Lo Ri) as X. unfold MarioFoot.same in X. rewrite U0 in X. change (k0 * ObjWorld.OSZ + 120) with (k0 * 608 + COLL_OFF). rewrite X.
    change (k0 * 608 + COLL_OFF) with (k0 * ObjWorld.OSZ + 120). rewrite <- Z.add_assoc.
    eapply EmaEmb.en_pool; try eassumption; cbn [size_chunk]; lia.
  - rewrite xs by (first [ exact Rk0 | do 3 right; lia | cbn [size_chunk]; lia ]). apply (Own 502 Mint16signed); [ unfold FfKeepCheck.own_cells; cbn [In]; tauto | lia | left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
  - rewrite xs by (first [ exact Rk0 | do 3 right; lia | cbn [size_chunk]; lia ]). apply (Own 604 Mint32); [ unfold FfKeepCheck.own_cells; cbn [In]; tauto | lia | right; lia | cbn [size_chunk]; lia ].
  - exact W.
  - exact (ObjRing.nth_in_concat _ _ _ (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)).
  - exact Lm.
Qed.

(* ---- 5. the rest of obj_w: MarioFoot.mf_ist / mf_st / mf_use, the surface lists, the frame world after ---- *)
Lemma bit0 : forall w, Z.testbit (Int.signed w) 0 = true -> Int.and w Int.one = Int.one.
Proof.
  intros w H. assert (T : Int.testbit w 0 = true).
  { unfold Int.testbit. rewrite Z.bit0_odd in *. unfold Int.signed in H. destruct (zlt (Int.unsigned w) Int.half_modulus); [ exact H | ].
    rewrite Z.odd_sub in H. change (Z.odd Int.modulus) with false in H. rewrite xorb_false_r in H. exact H. }
  apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and by exact Hi. rewrite Int.bits_one. destruct (zeq i 0) as [-> | N]; [ rewrite T; reflexivity | apply andb_false_r ].
Qed.

Let N0 : Ple (Genv.genv_next G) (Mem.nextblock m0) := EmaTurn.N0 lp bm bc oc0 SafeB m0 HA.
Let Ren : SurfXf.fr (MarioEnd.EN pool bcc k0) m0 m := proj1 (proj2 (proj2 (proj2 E))).
Let Rn0 : ObjWorld.runs G pool m0 k0 bhvM = true := MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q.
Let Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * ObjWorld.OSZ))) := EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E.
Let Z0 := MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ F).
Let U0 := EmaKeep.u0 k0 Rk0.
Let Cg := EmaEmb.c_g lp bm pool bcc k0 m0 m m' Hp Hcc N0 Ren F.
Let Co := EmaEmb.c_o lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F U Lo Rn0.
Let Pn : pool <> bcc := EmaEmb.pne lp bm pool bcc k0 m0 m Hp Hcc Ren Lo Rn0.
Let Ep := EmaEmb.en_pool lp bm pool bcc k0 m0 m Hp Hcc N0 Ren Lo Rn0.

(* the words before the action write some of his own cells only (MarioEnd.EN) *)
Lemma en_c : forall d ch, 0 <= d -> d + size_chunk ch <= 608 ->
  d + size_chunk ch <= 140 \/ 160 <= d /\ d + size_chunk ch <= 336 \/ 512 <= d ->
  Mem.load ch m pool (k0 * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k0 * ObjWorld.OSZ + d).
Proof.
  intros d ch D0 D1 D. apply (SurfXf.fr_load _ _ _ _ _ _ Ren (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)). change ObjWorld.OSZ with 608 in *.
  intros i Hi [X | (_ & X)]; [ exact (Pn X) | ].
  cbv beta in X. change ObjWorld.OSZ with 608 in X. lia.
Qed.
Lemma his_c : forall d ch, In (d, ch) FfKeepCheck.own_cells -> d + size_chunk ch <= 140 \/ 160 <= d /\ d + size_chunk ch <= 336 \/ 512 <= d -> 0 <= d -> d + size_chunk ch <= 608 ->
  Mem.load ch m' pool (k0 * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k0 * ObjWorld.OSZ + d).
Proof. intros d ch I D D0 D1. rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 Lo d ch I). exact (en_c d ch D0 D1 D). Qed.
Lemma en_b : forall ch z, Mem.load ch m bm z = Mem.load ch m0 bm z.
Proof.
  intros ch z. apply (EmaTurn.en_g lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m E bm ch z).
  - intros ->. pose proof (Genv.genv_vars_inj G _ _ Hbm Hcc) as X. discriminate X.
  - intros ->. pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as X. discriminate X.
  - exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) N0).
Qed.
Lemma coll_en : forall k, 0 <= k < ObjWorld.NSLOT -> MarioFoot.in_coll m pool (Ptrofs.repr (k0 * ObjWorld.OSZ)) k -> collk pool k0 m0 k.
Proof.
  intros k R (n & i & Ln & Ri & R4 & L). exists i. split; [ lia | split ].
  { exists n. split; [ | exact (proj2 Ri) ]. rewrite U0 in Ln. change (k0 * 608 + NUMCOLL_OFF) with (k0 * ObjWorld.OSZ + 118) in Ln. rewrite en_c in Ln by (cbn [size_chunk]; lia). exact Ln. }
  rewrite U0 in L. change (k0 * 608 + COLL_OFF + 4 * i) with (k0 * ObjWorld.OSZ + 120 + 4 * i) in L.
  change ObjWorld.O_COLLS with 120. rewrite <- Z.add_assoc in L |- *. rewrite en_c in L by (cbn [size_chunk]; lia). exact L.
Qed.

(* the ghost g: his script's state, his flags and his oFlags come from its obj_w *)
Lemma gN : Ple (Genv.genv_next G) (Mem.nextblock g).
Proof. exact (EmaTurn.N0 lp bm bc oc0 SafeB g (proj1 Hg)). Qed.
Lemma gm_l : forall id b ch z, Genv.find_symbol G id = Some b -> b <> bcc -> (b = pool -> z + size_chunk ch <= k0 * ObjWorld.OSZ + 460 \/ k0 * ObjWorld.OSZ + 502 <= z) ->
  Mem.load ch m b z = Mem.load ch g b z.
Proof.
  intros id b ch z S Nc D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 (proj2 Rg)) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) gN)).
  intros i Hi. unfold BhvStep.Pfr. split; [ exact Nc | ]. intros (X & Y). specialize (D X). change ObjWorld.O_CMD with 460 in Y. change ObjWorld.O_STK with 468 in Y. lia.
Qed.
Lemma g_ow : exists sdp gdi rsg fsg, ObjWorld.ow_core G pool la fl gol gmo sdp gdi bm g rsg fsg /\ In k0 (concat rsg).
Proof.
  pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB g (proj1 Hg)) as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  exists sdp, gdi, rs1, fs. split; [ exact W | exact (proj2 (proj2 Hg) la rs1 Hl (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W)) ].
Qed.
Lemma x_140 : Mem.load Mint32 x pool (k0 * ObjWorld.OSZ + 140) = Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + 140).
Proof.
  rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]).
  rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 Lo 140 Mint32 ltac:(unfold FfKeepCheck.own_cells; inl)).
  apply (gm_l object_list_processor._gObjectPool pool _ _ Hp (fun X => Pn X)). intros _. left. cbn [size_chunk]. lia.
Qed.
Lemma x_116 : Mem.load Mint16signed x pool (k0 * ObjWorld.OSZ + 116) = Mem.load Mint16signed g pool (k0 * ObjWorld.OSZ + 116).
Proof.
  rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]).
  rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 Lo 116 Mint16signed ltac:(unfold FfKeepCheck.own_cells; inl)).
  apply (gm_l object_list_processor._gObjectPool pool _ _ Hp (fun X => Pn X)). intros _. left. cbn [size_chunk]. lia.
Qed.
Lemma dep_g : exists d, Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + 464) = Some (Vint d) /\ Int.signed d = Z.of_nat (List.length (BhvVM.v_k st0)) /\ Int.unsigned d = Z.of_nat (List.length (BhvVM.v_k st0)).
Proof.
  destruct (proj1 (proj2 Hg)) as (_ & (L & _)). change ObjWorld.O_SIDX with 464 in L. eexists. split; [ exact L | ].
  pose proof Dst. split; [ apply Int.signed_repr | apply Int.unsigned_repr ]; [ change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647 | change Int.max_unsigned with 4294967295 ]; lia.
Qed.
Lemma dep_st : forall st, In st BhvVM.vm_tab -> Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + 464) = Some (Vint (Int.repr (Z.of_nat (List.length (BhvVM.v_k st))))) ->
  List.length (BhvVM.v_k st) = List.length (BhvVM.v_k st0).
Proof.
  intros st Is L. destruct dep_g as (d & L1 & E1 & _). rewrite L in L1. injection L1 as <-. pose proof (PollKeep.vm_depth st Is).
  rewrite Int.signed_repr in E1 by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia.
Qed.
Lemma lvc_s : forall n, 0 <= n < Z.of_nat (List.length (BhvVM.v_k st0)) -> LVC (468 + 4 * n).
Proof. intros n R. right. right. exists n. exact (conj R eq_refl). Qed.
Lemma x_vm : ObjWorld.vm_ok G pool x k0.
Proof.
  destruct g_ow as (sdp & gdi & rsg & fsg & W & I). pose proof (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k0 I) as H.
  apply ObjWorld.vm_ok_at in H as (st & Is & ((b & Hs & L1) & L2 & Fr)). apply ObjWorld.vm_ok_at. exists st. split; [ exact Is | ].
  pose proof (PollKeep.vm_depth st Is) as Dp.
  split; [ exists b; split; [ exact Hs | apply (Vx 460); [ left; reflexivity | exact L1 ] ] | split; [ apply (Vx 464); [ right; left; reflexivity | exact L2 ] | ] ].
  intros n f Hn. pose proof (Fr n f Hn) as Fn. assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  unfold ObjWorld.stk_cell in *. rewrite <- Z.add_assoc in *. change ObjWorld.O_STK with 468 in *.
  assert (Y : exists w, Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + (468 + 4 * (Z.of_nat (List.length (BhvVM.v_k st)) - 1 - Z.of_nat n))) = Some w) by (destruct f; [ destruct Fn as (b1 & _ & Y) | destruct Fn as (c & Y) ]; eexists; exact Y).
  destruct Y as (w & Y). assert (B : 0 <= Z.of_nat (List.length (BhvVM.v_k st)) - 1 - Z.of_nat n < Z.of_nat (List.length (BhvVM.v_k st0))) by (rewrite <- (dep_st st Is L2); lia). rewrite (Vx _ w (lvc_s _ B) Y). rewrite Y in Fn. exact Fn.
Qed.
Lemma g_gmo : Mem.load Mint32 g gmo 0 = Some (ObjWorld.slot_v pool k0).
Proof.
  assert (Nc : gmo <> bcc) by (intros X; subst bcc; pose proof (Genv.genv_vars_inj G _ _ Hmo Hcc) as Y; discriminate Y).
  assert (Np : gmo <> pool) by (intros X; subst pool; pose proof (Genv.genv_vars_inj G _ _ Hmo Hp) as Y; discriminate Y).
  rewrite <- (gm_l _ gmo Mint32 0 Hmo Nc (fun X => False_ind _ (Np X))).
  rewrite (EmaTurn.en_g lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m E gmo Mint32 0 Nc Np (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hmo) N0)).
  exact (MarioRaw.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q).
Qed.
Lemma x_mact : Mem.load Mint32 x gmo 0 = Some (ObjWorld.slot_v pool k0) -> ObjWorld.mact_ok G pool gmo x.
Proof.
  intros Lx k R L. rewrite Lx in L. assert (X : ObjWorld.slot_v pool k0 = ObjWorld.slot_v pool k) by congruence. apply (ObjWorld.slot_v_inj pool k0 k Rk0 R) in X. subst k.
  destruct g_ow as (sdp & gdi & rsg & fsg & W & Ig). destruct (ObjWorld.ow_mact _ _ _ _ _ _ _ _ _ _ _ _ W k0 Rk0 g_gmo) as ((f & L1 & E1) & (b & S & (o & L2) & D)).
  split; [ exists f; split; [ rewrite <- L1; exact x_116 | exact E1 ] | ]. exists b. split; [ exact S | ].
  split; [ exists o; apply (Vx 460); [ left; reflexivity | exact L2 ] | ].
  intros d n Ld Hn. change ObjWorld.O_SIDX with 464 in *. change ObjWorld.O_STK with 468 in *.
  assert (Lg : Mem.load Mint32 g pool (k0 * ObjWorld.OSZ + 464) = Some (Vint d)).
  { destruct (proj1 (ObjWorld.vm_ok_at G pool g k0) (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k0 Ig)) as (st & _ & (_ & L3 & _)). change ObjWorld.O_SIDX with 464 in L3.
    rewrite (Vx 464 _ (or_intror (or_introl eq_refl)) L3) in Ld. rewrite <- Ld. exact L3. }
  rewrite <- Z.add_assoc. destruct (D d n Lg Hn) as [(o1 & Y) | (c & Y)]; rewrite <- Z.add_assoc in Y;
    [ left; exists o1 | right; exists c ]; exact (Vx _ _ (lvc_s n ltac:(destruct dep_g as (d1 & L4 & _ & E4); rewrite Lg in L4; injection L4 as <-; lia)) Y).
Qed.
Lemma x_flg : ObjWorld.flg_at G pool x k0.
Proof.
  destruct g_ow as (sdp & gdi & rsg & fsg & W & I). intros s Is R.
  assert (Rg0 : ObjWorld.runs G pool g k0 s = true).
  { destruct (proj1 (ObjWorld.vm_ok_at G pool g k0) (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k0 I)) as (st & _ & ((b & _ & L1) & _)). change ObjWorld.O_CMD with 460 in L1.
    unfold ObjWorld.runs, ObjWorld.ld32 in *. rewrite ObjWorld.CM.load_eq in *. change ObjWorld.O_CMD with 460 in *. rewrite (Vx 460 _ (or_introl eq_refl) L1) in R. rewrite L1. exact R. }
  destruct (ObjWorld.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ W k0 I s Is Rg0) as ((f & L & Ef) & Fv). split; [ exists f; split; [ rewrite <- L; exact x_140 | exact Ef ] | intros Iv; exfalso; assert (Nm : s <> bhvM) by (intros ->; repeat (destruct Iv as [Iv | Iv]; [ discriminate Iv | ]); exact Iv);
    assert (E0 : ObjWorld.runs G pool x k0 s = false) by (eapply his_run; first [ exact xrun | exact Nm | eassumption ]); rewrite E0 in R; discriminate R ].
Qed.

(* the caller's: the frame world after the action, red_live (H5 at Sn0), and his object's y *)
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Fw : FfWorld.ffw G bm m'.
Hypothesis RL : ListRel.red_live G m0.
Hypothesis Yx : exists y, Mem.load Mfloat32 x pool (k0 * ObjWorld.OSZ + O_POSY) = Some (Vsingle y) /\ MarioSplice.Yok y.

Theorem ema_ow : ObjWorld.obj_w G bm x.
Proof.
  destruct own_ema as (sdp & gdi & fs & E6 & E7 & W & A). exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs. do 7 (split; [ assumption | ]).
  pose proof Q as [Qh Qk Qi Qm Qx Qw Qg Qo Qn Qp Qb Qc Qs]. pose proof Qh as ((_ & _ & Qs1) & _).
  assert (Ic : In k0 (concat rs)) by exact (ObjRing.nth_in_concat _ _ _ Qi).
  assert (Vr : ObjWorld.rings m0 pool la = Some rs) by exact (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W).
  assert (Kw : forall id b ch z, In id PollKeep.ow_ids -> id <> object_list_processor._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch x b z = Mem.load ch m0 b z).
  { intros id b ch z I N S. rewrite (xg id b ch z N S). apply (Cg id b ch z); [ | exact S ]. pose proof (proj1 (forallb_forall _ _) ow_all id I) as X. cbv beta in X.
    apply orb_true_iff in X as [X | X]; [ exact X | apply Pos.eqb_eq in X; destruct (N X) ]. }
  assert (Ko : forall k d ch, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> 0 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 308 \/ 312 <= d ->
    Mem.load ch x pool (k * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k * ObjWorld.OSZ + d)).
  { intros k d ch R N D0 D1 D2. rewrite (xs k d ch R D0 D1 (or_introl N)). apply (Co k d ch R N). unfold MarioFoot.offist, MarioFoot.MF_IST. auto. }
  assert (Npl : pool <> la) by (intros X; subst la; pose proof (Genv.genv_vars_inj G _ _ Hl Hp) as Y; discriminate Y).
  assert (N9 : forall rs1 k, ObjWorld.rings m0 pool la = Some rs1 -> In k (nth 9 rs1 []) -> k <> k0).
  { intros rs1 k V1 I ->. rewrite Vr in V1. injection V1 as <-.
    exact (EmaTurn.ring0_ne rs fs k0 (proj1 (ObjWorld.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W)) Qi (in_or_app _ _ _ (or_intror I))). }
  (* the surface lists *)
  assert (Pt0 : ObjWorld.part_bd G m0) by exact (proj1 (proj2 (ObjWorld.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ W))).
  pose proof (EmaTurn.pc_en lp bm bc oc0 SafeB pool la bco bcc Hp Hcc PB no so k0 rs m0 m HA E Pt0) as Pt.
  assert (Ow : ObjWorld.obj_w G bm m0) by exact (NonTerWalk.an_ow lp bm bc oc0 SafeB m0 HA).
  assert (Kg : forall id b ch z, In id (save_file._gCurrSaveFileNum :: EnvUnl.two) -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z).
  { intros id b ch z I S. apply (Cg id b ch z); [ | exact S ]. unfold EnvUnl.two in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ vm_compute; reflexivity | ]). destruct I. }
  assert (Zb : forall id b z v, In id FloorList.part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some v -> 0 <= z <= Ptrofs.max_unsigned)
    by (intros id b z v I S L; apply (Pt id b z I S); rewrite L; discriminate).
  destruct (EmaSurf.surf_end lp bm PB no bnp m0 m m' Ow Snp Qn (MarioRel.l_l _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 E))) F Zb Kg) as (Y0 & Y1 & _).
  assert (Lnp : Mem.load Mint32 m' bnp 0 = Some (Vptr PB no)) by (rewrite (Cg surface_load._sSurfaceNodePool bnp Mint32 0 ltac:(vm_compute; reflexivity) Snp); exact Qn).
  assert (Vb : Mem.valid_block m' PB) by exact (Plt_Ple_trans _ _ _ Qp (Ple_trans _ _ _ (proj1 Ren) (MarioFoot.mf_nb _ _ _ _ Z0))).
  assert (Lk : SurfSame.LK lp PB no m' x).
  { refine (CoinHold.own_lk lp pool PB no Hp Gl k0 m' mN Vb (TL pool k0) m' x _ (Ple_refl _) Rx). intros b q (Eb & D). left. split; [ exact Eb | ]. change ObjWorld.OSZ with ObjWorld.OSZ. lia. }
  pose proof (EmaSurf.sf_tr lp m0 m' x Y0 (SurfSo.so_sf lp PB no bnp Snp m' x Y1 Lnp Lk)) as Y2. pose proof (SurfSo.so_lk lp PB no bnp Snp m' x Y1 Lnp Lk) as Y3.
  destruct (MarioSurf.surf_rest lp pool la k0 m0 x Y2 Y3 (ObjWorld.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) (proj2 (ObjWorld.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ W)) Qs1 N9) as (SOH & CSH).
  { intros id b ch z I S. rewrite (xg id b ch z) by (first [ exact S | cbn [In] in I; repeat (destruct I as [<- | I]; [ discriminate | ]); destruct I ]). apply (Cg id b ch z); [ | exact S ]. cbn [In] in I. repeat (destruct I as [<- | I]; [ vm_compute; reflexivity | ]). destruct I. }
  { exact Ko. }
  assert (Xb : forall ch z, Mem.load ch x bm z = Mem.load ch m' bm z) by (intros ch z; exact (xg level_update._gMarioStates bm ch z ltac:(discriminate) Hbm)).
  assert (Lo' : Mem.load Mint32 m' bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * ObjWorld.OSZ)))) by (rewrite (MarioFoot.mf_mo _ _ _ _ Z0); exact Lo).
  assert (Can : forall k, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> cannon_obj_ok m pool (k * 608) -> cannon_obj_ok m0 pool (k * ObjWorld.OSZ)).
  { intros k R N (y & Iy & Ly). exists y. split; [ exact Iy | ]. rewrite <- Ly. symmetry. apply (Ep k O_POSY Mfloat32 R); [ discriminate | discriminate | left; exact N ]. }
  assert (Ty : forall k, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> Mem.load Mint32 m pool (k * 608 + 304) = Mem.load Mint32 m0 pool (k * ObjWorld.OSZ + O_INTERACT_TYPE)).
  { intros k R N. apply (Ep k 304 Mint32 R); [ discriminate | discriminate | left; exact N ]. }
  assert (Ap : forall k, MarioFoot.apart_mo (Ptrofs.repr (k0 * ObjWorld.OSZ)) k -> k <> k0) by (intros k X ->; unfold MarioFoot.apart_mo in X; rewrite U0 in X; lia).
  apply (rest_ow G pool la fl gol gmo sdp gdi bm k0 m0 x rs fs W A Hmo Npl Rk0 Ic Qm Rn0 xrun Kw Ko).
  - change (Mem.load Mint16signed x pool (k0 * ObjWorld.OSZ + 0) = Mem.load Mint16signed m0 pool (k0 * ObjWorld.OSZ + 0)). rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). apply (his_c 0 Mint16signed); [ unfold FfKeepCheck.own_cells; inl | left; cbn [size_chunk]; lia | lia | cbn [size_chunk]; lia ].
  - change (Mem.load Mint16signed x pool (k0 * ObjWorld.OSZ + 116) = Mem.load Mint16signed m0 pool (k0 * ObjWorld.OSZ + 116)). rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). apply (his_c 116 Mint16signed); [ unfold FfKeepCheck.own_cells; inl | left; cbn [size_chunk]; lia | lia | cbn [size_chunk]; lia ].
  - change (Mem.load Mint32 x pool (k0 * ObjWorld.OSZ + 304) = Mem.load Mint32 m0 pool (k0 * ObjWorld.OSZ + 304)). rewrite xs by (first [ exact Rk0 | do 2 right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). apply (his_c 304 Mint32); [ unfold FfKeepCheck.own_cells; inl | right; left; cbn [size_chunk]; lia | lia | cbn [size_chunk]; lia ].
  - change (Mem.load Mint32 x pool (k0 * ObjWorld.OSZ + 332) = Mem.load Mint32 m0 pool (k0 * ObjWorld.OSZ + 332)). rewrite xs by (first [ exact Rk0 | do 2 right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). apply (his_c 332 Mint32); [ unfold FfKeepCheck.own_cells; inl | right; left; cbn [size_chunk]; lia | lia | cbn [size_chunk]; lia ].
  - change (Mem.load Mint32 x pool (k0 * ObjWorld.OSZ + 524) = Mem.load Mint32 m0 pool (k0 * ObjWorld.OSZ + 524)). rewrite xs by (first [ exact Rk0 | do 3 right; lia | cbn [size_chunk]; lia ]). apply (his_c 524 Mint32); [ unfold FfKeepCheck.own_cells; inl | right; right; lia | lia | cbn [size_chunk]; lia ].
  - split.
    { change ObjWorld.O_NCOLL with 118. rewrite xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]).
      pose proof (MarioFoot.mf_num _ _ _ _ Z0 pool _ Lo) as X. unfold MarioFoot.same in X. rewrite U0 in X. change (k0 * ObjWorld.OSZ + 118) with (k0 * 608 + NUMCOLL_OFF). rewrite X.
      change (k0 * 608 + NUMCOLL_OFF) with (k0 * ObjWorld.OSZ + 118). apply en_c; cbn [size_chunk]; lia. }
    intros i Ri. change ObjWorld.O_COLLS with 120. rewrite <- (Z.add_assoc (k0 * ObjWorld.OSZ) 120 (4 * i)), xs by (first [ exact Rk0 | right; left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ]). rewrite Z.add_assoc.
    pose proof (MarioFoot.mf_coll _ _ _ _ Z0 pool _ i Lo Ri) as X. unfold MarioFoot.same in X. rewrite U0 in X. change (k0 * ObjWorld.OSZ + 120) with (k0 * 608 + COLL_OFF). rewrite X.
    change (k0 * 608 + COLL_OFF) with (k0 * ObjWorld.OSZ + 120). rewrite <- Z.add_assoc. apply en_c; cbn [size_chunk]; lia.
  - intros k R N. change ObjWorld.O_INTSTAT with 308. rewrite (xs k 308 Mint32 R ltac:(lia) ltac:(cbn [size_chunk]; lia) (or_introl N)). destruct (MarioFoot.mf_ist _ _ _ _ Z0 U pool _ k Lo R (EmaKeep.apart k0 Rk0 k R N)) as [X | ([X | X] & _)].
    + left. unfold MarioFoot.same in X. refine (eq_trans X _). apply (Ep k MarioFoot.MF_IST Mint32 R); [ discriminate | discriminate | left; exact N ].
    + right. left. exact (coll_en k R X).
    + right. right. exact (Can k R N X).
  - intros z I. rewrite Xb. destruct (MarioFoot.mf_st _ _ _ _ Z0 pool _ z Lo I) as [X | (k & R & L)]; [ left; unfold MarioFoot.same in X; rewrite X; apply en_b | right; exists k; exact (conj R L) ].
  - intros a La Ia. rewrite Xb in La. rewrite Xb. destruct (MarioFoot.mf_use _ _ _ _ (MarioFoot.mf_z _ _ _ _ F) U a La Ia) as [((a0 & L0 & I0) & X) | (_ & p1 & mo & k & t & M & R & N & C & Lt & Ht & Lu)].
    + left. rewrite en_b in L0. unfold MarioFoot.same in X. rewrite en_b in X. exact (conj (ex_intro _ a0 (conj L0 I0)) X).
    + right. rewrite Lo in M. injection M as <- <-. pose proof (Ap k N) as Nk. rewrite (Ty k R Nk) in Lt.
      exists k. split; [ exact R | split; [ exact Nk | split; [ exact (coll_en k R C) | split; [ exists t; exact (conj Lt Ht) | exact Lu ] ] ] ].
  - intros k I R. destruct (proj1 (proj2 (proj2 (ObjWorld.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ W))) k I R) as (_ & I6).
    destruct RL as (p1 & l1 & rs1 & S1 & S2 & V1 & K). rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Vr in V1. injection V1 as <-.
    destruct (K k I6 Logic.I) as (b & o & Lb & T). apply runs_true in R as (b1 & o1 & Sb & L1). unfold ObjWorld.ld32 in L1. rewrite ObjWorld.CM.load_eq, Lb in L1. injection L1 as -> ->.
    destruct (T Sb pool Hp) as (w & Lw & Bw). right. exists w. exact (conj Lw (bit0 w Bw)).
  - exact x_vm.
  - apply x_mact. rewrite (Kw object_list_processor._gMarioObject gmo Mint32 0 ltac:(unfold PollKeep.ow_ids; inl) ltac:(discriminate) Hmo). exact Qm.
  - apply (MarioSurf.mario_row lp pool k0 bm m' x Fw Rk0 Lo'); [ .. | exact Yx ].
    + apply xs; [ exact Rk0 | ks | ks | do 3 right; ks ].
    + apply xs; [ exact Rk0 | ks | ks | do 3 right; ks ].
  - exact x_flg.
  - exact SOH.
  - exact CSH.
  - exact (MarioSurf.floor_rest lp pool bm m' x Fw Xb xg SOH).
Qed.
End EMA.
