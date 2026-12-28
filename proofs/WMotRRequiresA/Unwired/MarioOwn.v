(* ======================================================================= *)
(* MarioOwn.v -- the clauses of ObjWorld.ow_core that execute_mario_action  *)
(* keeps because it stores nothing there (docs/mario-turn-plan.md, group    *)
(* a), from the turn's start m0 to the memory m' the action leaves:         *)
(* MarioEnd.ENTRY m0 m, MarioFoot.MFw m m'.  The action is not walked again.*)
(*   own_kept   the clauses, one field each                                  *)
(*   own_mf     own_kept from the three frame facts EmaEmb proves            *)
(*   own_ema    own_kept in EmaTurn's context                                *)
(* Clauses about every listed slot are here for the slots but his where the *)
(* frame says nothing of his cell (oInteractType, the node type) or the     *)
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
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MF := MarioFoot.
Module EP := EmaPost.
Module EE := EmaEmb.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 120.

(* obj_w's globals the frame record does not name *)
Definition ow_miss : list ident := Eval vm_compute in filter (fun i => negb (EP.gk_ok i)) PollKeep.ow_ids.

Ltac ks := unfold MF.offist, MF.MF_IST, OW.stk_cell, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
  OW.O_FLAGS, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, OW.O_BPARAMS, OW.O_SCALEY, OW.O_OFLAGS,
  HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.O_PARENT, OW.O_COLL, OW.O_NCOLL, OW.O_COLLS,
  OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in *; cbn [size_chunk] in *; lia.
Ltac inl := solve [ repeat (first [ left; reflexivity | right ]) ].

(* ---- 1. a slot whose cells are kept but oInteractStatus ---- *)
Section J.
Variables (ge : genv) (pool : block) (m m' : mem) (j : Z).
Hypothesis K : forall d ch, MF.offist d ch -> Mem.load ch m' pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d).
Lemma ld_u : forall d, MF.offist d Mint32 -> OW.ld32 m' pool (j * OW.OSZ + d) = OW.ld32 m pool (j * OW.OSZ + d).
Proof. intros d O. unfold OW.ld32. rewrite !OW.CM.load_eq. exact (K d Mint32 O). Qed.
Lemma runs_u : forall id, OW.runs ge pool m' j id = OW.runs ge pool m j id.
Proof. intros id. unfold OW.runs. rewrite ld_u by ks. reflexivity. Qed.
Lemma vm_at_u : forall st, In st BhvVM.vm_tab -> OW.vm_at ge pool m j st -> OW.vm_at ge pool m' j st.
Proof.
  intros st I ((b & Hs & L1) & L2 & F). pose proof (PollKeep.vm_depth st I) as Dp.
  split; [ exists b; rewrite K by ks; exact (conj Hs L1) | split; [ rewrite K by ks; exact L2 | ] ].
  intros n f Hn. pose proof (F n f Hn) as Fn.
  assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *. rewrite K by ks. exact Fn.
Qed.
Lemma vm_u : OW.vm_ok ge pool m j -> OW.vm_ok ge pool m' j.
Proof. intros H. apply OW.vm_ok_at in H as (st & I & V). apply OW.vm_ok_at. exists st. exact (conj I (vm_at_u st I V)). Qed.
Lemma sp_u : OW.sp_vm ge pool m j -> OW.sp_vm ge pool m' j.
Proof. intros (st & I & S & V). exists st. exact (conj I (conj S (vm_at_u st I V))). Qed.
Lemma kind_u : OW.kind_ok pool m j -> OW.kind_ok pool m' j.
Proof.
  intros (t & Lt & I & P & C & Px & Cx). exists t.
  split; [ rewrite K by ks; exact Lt | split; [ exact I | split; [ | split; [ | split ] ] ] ]; intros E.
  - destruct (P E) as (base & top & Hb & L1 & L2 & L3). exists base, top. rewrite !K by ks. exact (conj Hb (conj L1 (conj L2 L3))).
  - destruct (C E) as (y & Hy & L). exists y. rewrite K by ks. exact (conj Hy L).
  - destruct (Px E) as (x & z & base & top & Hb & L1 & L2 & L3). exists x, z, base, top. rewrite !K by ks. exact (conj Hb (conj L1 (conj L2 L3))).
  - destruct (Cx E) as (x & z & y & dj & Hy & Hd & L1 & L2 & L3). exists x, z, y, dj. rewrite !K by ks. exact (conj Hy (conj Hd (conj L1 (conj L2 L3)))).
Qed.
Lemma pin_u : OW.pin_at ge pool m j -> OW.pin_at ge pool m' j.
Proof.
  apply (OW.pin_at_eq' ge pool m m' j (fun id _ => runs_u id)); [ | apply ld_u; ks ].
  intros ch d I C. assert (S : size_chunk ch = 4) by (destruct C as [-> | ->]; reflexivity). apply K. unfold MF.offist. rewrite S.
  unfold OW.pin_offs in I. cbn [In] in I. repeat (destruct I as [<- | I]; [ ks | ]). destruct I.
Qed.
End J.

(* ---- 2. what is kept ---- *)
Record own_kept (ge : genv) (pool la fl gol gmo sdp bm : block) (k0 : Z) (m : mem) (rs : list (list Z)) (fs : list Z) : Prop := {
  a_gol : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
  a_rings : OW.rings m pool la = Some rs;
  a_free : OW.free_list m pool fl = Some fs;
  a_part : NoDup (concat rs ++ fs) /\ Z.of_nat (List.length (concat rs ++ fs)) = OW.NSLOT;
  a_free_off : forall k, In k fs -> Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero);
  a_mario : exists k, In k (nth 0%nat rs []) /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k)
    /\ Mem.load Mint32 m bm MARIOOBJ_OFF = Some (OW.slot_v pool k) /\ (forall j, In j (concat rs) -> j <> k -> OW.kind_ok pool m j);
  a_script : forall k, In k (concat rs) -> OW.script_ok ge pool m k;
  a_act : forall k, In k (concat rs) -> OW.act_ok ge pool m k;
  a_red : forall k, In k (concat rs) -> OW.red_ok ge pool m k;
  a_dbg : Mem.load Mint8signed m sdp 0 = Some (Vint Int.zero);
  a_dry12 : forall k, In k (nth 12%nat rs []) -> OW.script12_ok ge pool m k;
  a_cmdtab : OW.cmdtab_ok ge m;
  a_vm : forall k, In k (concat rs) -> k <> k0 -> OW.vm_ok ge pool m k;
  a_coll : OW.coll_ok ge pool m rs;
  a_ctr : OW.ctr_s_ok ge m;
  (* ow_ter but the two meshes *)
  a_ter1 : forall i k, In k (nth i rs []) -> OW.sdyn ge pool m k <> 0 -> i = 9%nat;
  a_ter2 : forall i k, (i = 9 \/ i = 11)%nat -> In k (nth i rs []) ->
    OW.runs ge pool m k OW.BOXS = true \/ OW.runs ge pool m k OW.LIDS = true \/ OW.runs ge pool m k OW.COINF = true;
  a_ter3 : OW.sumz (map (OW.sdyn ge pool m) (nth 9 rs [])) <= OW.DS;
  a_ter4 : forall k, In k (concat rs) -> OW.coll_set ge pool m k;
  a_scr : OW.scr_ok ge m;
  a_resp : forall k, In k (concat rs) -> OW.resp_ok ge pool m k;
  a_gfx : OW.gfx_ok ge pool m;
  a_par : OW.par_ok ge pool m rs;
  a_cls1 : forall k t, In k (concat rs) -> k <> k0 -> Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) ->
    Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE -> OW.sp_vm ge pool m k;
  a_dp : OW.dp_ok ge m;
  a_ncoll : OW.ncoll_ok pool m rs;
  a_mcoll : OW.mcoll_ok pool gmo m;
  a_tie1 : forall k bh, In k (concat rs) -> In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> OW.sp_vm ge pool m k;
  a_pin : forall k, In k (concat rs) -> k <> k0 -> OW.pin_at ge pool m k;
  a_rctie : OW.rc_tie ge pool m rs;
  a_hsl : OW.hsl_ok ge pool m rs;
  a_bhv : OW.bhv_w ge pool m rs;
  a_flg : forall k, In k (concat rs) -> k <> k0 -> OW.flg_at ge pool m k;
  a_n24 : forall k, 0 <= k < OW.NSLOT -> k <> k0 -> Mem.load Mint16signed m pool (k * OW.OSZ) = Some (Vint (Int.repr 24));
  a_pca : OW.pca_ok ge pool m rs;
  a_fix : OW.fix_ok ge pool m rs }.

(* ---- 3. from the frame facts ---- *)
Lemma m_nsp : existsb (Pos.eqb bhvM) OW.sp_scripts = false.
Proof. vm_compute. reflexivity. Qed.

Section OWN.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm pool la fl gol gmo sdp gdi : block) (k0 : Z) (m m' : mem) (rs : list (list Z)) (fs : list Z).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hsd : Genv.find_symbol G debug._sDebugPage = Some sdp.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Kg : forall id b ch z, EP.gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Hypothesis Ko : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Hypothesis Kh : forall d ch, In (d, ch) EP.hc -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
Hypothesis RUN : OW.runs G pool m' k0 bhvM = true.
Hypothesis RUN0 : OW.runs G pool m k0 bhvM = true.
Hypothesis Kmo : Mem.load Mint32 m' bm MARIOOBJ_OFF = Mem.load Mint32 m bm MARIOOBJ_OFF.
(* his collided list, his respawn info *)
Hypothesis Kn : Mem.load Mint16signed m' pool (k0 * OW.OSZ + 118) = Mem.load Mint16signed m pool (k0 * OW.OSZ + 118).
Hypothesis Kc : forall i, 0 <= i < 4 -> Mem.load Mint32 m' pool (k0 * OW.OSZ + 120 + 4 * i) = Mem.load Mint32 m pool (k0 * OW.OSZ + 120 + 4 * i).
Hypothesis Kt : Mem.load Mint16signed m' pool (k0 * OW.OSZ + 502) = Mem.load Mint16signed m pool (k0 * OW.OSZ + 502).
Hypothesis Kr : Mem.load Mint32 m' pool (k0 * OW.OSZ + 604) = Mem.load Mint32 m pool (k0 * OW.OSZ + 604).
Hypothesis W : OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs.
Hypothesis I0 : In k0 (concat rs).
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0).

Let Vr : OW.rings m pool la = Some rs := OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W.
Lemma rk : forall k, In k (concat rs) -> 0 <= k < OW.NSLOT.
Proof.
  intros k I. apply in_concat in I as (l & Il & Ik). apply (In_nth _ _ []) in Il as (i & Hi & <-).
  rewrite (EP.all_len lp pool la k0 _ rs Vr) in Hi. exact (ObjLoop.ring_k _ _ _ _ i k Vr Hi Ik).
Qed.
Lemma rn : forall i k, In k (nth i rs []) -> In k (concat rs).
Proof. intros i k I. exact (ObjRing.nth_in_concat _ _ _ I). Qed.
Lemma run : forall k id, In k (concat rs) -> OW.runs G pool m' k id = OW.runs G pool m k id.
Proof. intros k id I. eapply EP.k_run; try eassumption. exact (rk k I). Qed.
Lemma hc_all : forall k d ch, 0 <= k < OW.NSLOT -> In (d, ch) EP.hc -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof. intros k d ch R I. eapply EP.ka; eassumption. Qed.
Lemma lbhv : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_BHV) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV).
Proof. intros k R. apply (hc_all k 524 Mint32 R). unfold EP.hc. cbn [In]. tauto. Qed.
Lemma lflg : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS) = Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS).
Proof. intros k R. apply (hc_all k 116 Mint16signed R). unfold EP.hc. cbn [In]. tauto. Qed.
Lemma lpar : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_PARENT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT).
Proof. intros k R. apply (hc_all k 104 Mint32 R). unfold EP.hc. cbn [In]. tauto. Qed.
Lemma isb : forall k id, 0 <= k < OW.NSLOT -> OW.is_bhv G pool m' k id -> OW.is_bhv G pool m k id.
Proof. intros k id R (b & S & L). exists b. rewrite (lbhv k R) in L. exact (conj S L). Qed.
Lemma isb' : forall k id, 0 <= k < OW.NSLOT -> OW.is_bhv G pool m k id -> OW.is_bhv G pool m' k id.
Proof. intros k id R (b & S & L). exists b. rewrite (lbhv k R). exact (conj S L). Qed.
(* his slot runs bhvMario, so no other script *)
Lemma his_run : forall x id, OW.runs G pool x k0 bhvM = true -> id <> bhvM -> OW.runs G pool x k0 id = false.
Proof.
  intros x id R N. unfold OW.runs, OW.sym_is in *. destruct (OW.ld32 x pool (k0 * OW.OSZ + OW.O_CMD)) as [[ | | | | | b o]|]; try reflexivity.
  destruct (Genv.find_symbol G bhvM) as [b1|] eqn:S1; [ | discriminate R ]. apply Pos.eqb_eq in R. subst b1.
  destruct (Genv.find_symbol G id) as [b2|] eqn:S2; [ | reflexivity ]. apply Pos.eqb_neq. intros ->. exact (N (Genv.genv_vars_inj G _ _ S2 S1)).
Qed.
Lemma his_nsp : ~ OW.sp_vm G pool m k0.
Proof.
  intros (st & _ & Is & (b & S & L) & _). assert (X : BhvVM.v_s st = bhvM).
  { destruct (Pos.eq_dec (BhvVM.v_s st) bhvM) as [E | N]; [ exact E | exfalso ]. pose proof (his_run m _ RUN0 N) as Q.
    unfold OW.runs, OW.ld32, OW.sym_is in Q. rewrite OW.CM.load_eq, L, S, Pos.eqb_refl in Q. discriminate Q. }
  rewrite X in Is. assert (T : existsb (Pos.eqb bhvM) OW.sp_scripts = true) by (apply existsb_exists; exists bhvM; split; [ exact Is | apply Pos.eqb_refl ]).
  rewrite m_nsp in T. discriminate T.
Qed.
(* nor has he a tied oBehavior *)
Lemma his_tie : forall bh, In bh OW.tie_bhvs -> ~ OW.is_bhv G pool m k0 bh.
Proof. intros bh I H. exact (his_nsp (proj1 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ W) k0 bh I0 I H)). Qed.

Theorem own_mf : own_kept G pool la fl gol gmo sdp bm k0 m' rs fs.
Proof.
  destruct W as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
    Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
  pose proof (fun k I N d ch O => Ko k d ch (rk k I) N O) as SK.
  assert (Rf : forall k, In k fs -> 0 <= k < OW.NSLOT /\ k <> k0).
  { intros k I. split; [ exact (ObjRing.fchain_range pool m fs (proj1 (proj2 (proj1 (ObjRing.free_list_iff pool m fl fs) Cf))) k I) | intros ->; exact (ObjRing.nodup_app_disj _ _ k0 (proj1 Cp) I0 I) ]. }
  constructor.
  - rewrite (Kg _ gol Mint32 0 ltac:(vm_compute; reflexivity) Hgl). exact Cg.
  - refine (eq_trans _ Cr). eapply EP.k_rings; eassumption.
  - refine (eq_trans _ Cf). eapply EP.k_free; eassumption.
  - exact Cp.
  - intros k I. rewrite (lflg k (proj1 (Rf k I))). exact (Cfo k I).
  - destruct Cm as (k & I & L1 & L2 & Kd). exists k. split; [ exact I | split; [ rewrite (Kg _ gmo Mint32 0 ltac:(vm_compute; reflexivity) Hmo); exact L1 | split; [ rewrite Kmo; exact L2 | ] ] ].
    assert (E : k = k0).
    { rewrite Lm in L1. assert (Q : OW.slot_v pool k0 = OW.slot_v pool k) by congruence. exact (eq_sym (OW.slot_v_inj pool k0 k Rk0 (rk k (rn 0 k I)) Q)). }
    subst k. intros j Ij N. exact (kind_u pool m m' j (SK j Ij N) (Kd j Ij N)).
  - intros k I. destruct (Cs k I) as (id & b & o & Il & S & L). destruct (Z.eq_dec k k0) as [-> | N].
    + destruct (EP.run_word lp pool k0 m' RUN) as (b' & o' & S' & L'). destruct (EP.run_word lp pool k0 m RUN0) as (b1 & o1 & S1 & L1).
      change (k0 * OW.OSZ + OW.O_CMD) with (k0 * OW.OSZ + 460) in *. rewrite S1 in S'. injection S' as <-. rewrite L1 in L. injection L as <- <-. exists id, b1, o'. exact (conj Il (conj S L')).
    + exists id, b, o. rewrite (SK k I N) by ks. exact (conj Il (conj S L)).
  - intros k I bh t Ib Hb. apply (isb k bh (rk k I)) in Hb. destruct (Z.eq_dec k k0) as [-> | N].
    + exfalso. refine (his_tie bh _ Hb). unfold OW.act_pairs in Ib. unfold OW.tie_bhvs. cbn [In] in Ib |- *.
      destruct Ib as [E | [E | [E | []]]]; injection E as <- _; tauto.
    + destruct (Ca k I bh t Ib Hb) as (a & La & R). exists a. rewrite (SK k I N) by ks. exact (conj La R).
  - intros k I. destruct (Crd k I) as (N1 & R). split; [ intros H; exact (N1 (isb k _ (rk k I) H)) | ].
    intros H. apply (isb k _ (rk k I)) in H. destruct (Z.eq_dec k k0) as [-> | N].
    + exfalso. refine (his_tie _ _ H). unfold OW.tie_bhvs. cbn [In]. tauto.
    + rewrite (SK k I N) by ks. exact (R H).
  - rewrite (Kg _ sdp Mint8signed 0 ltac:(vm_compute; reflexivity) Hsd). exact (proj1 Cdb).
  - intros k I. destruct (Cd12 k I) as (id & b & o & Il & S & L). destruct (Z.eq_dec k k0) as [-> | N].
    + destruct (EP.run_word lp pool k0 m' RUN) as (b' & o' & S' & L'). destruct (EP.run_word lp pool k0 m RUN0) as (b1 & o1 & S1 & L1).
      change (k0 * OW.OSZ + OW.O_CMD) with (k0 * OW.OSZ + 460) in *. rewrite S1 in S'. injection S' as <-. rewrite L1 in L. injection L as <- <-. exists id, b1, o'. exact (conj Il (conj S L')).
    + exists id, b, o. rewrite (SK k (rn 12 k I) N) by ks. exact (conj Il (conj S L)).
  - destruct Cct as (b & S & L). exists b. split; [ exact S | ]. intros j id H. rewrite (Kg _ b Mint32 _ ltac:(vm_compute; reflexivity) S). exact (L j id H).
  - intros k I N. exact (vm_u G pool m m' k (SK k I N) (Cvm k I)).
  - assert (E : forall id, filter (OW.is_bhv_b G pool m' id) (concat rs) = filter (OW.is_bhv_b G pool m id) (concat rs)).
    { intros id. apply filter_ext_in. intros k I. unfold OW.is_bhv_b, OW.ld32. rewrite !OW.CM.load_eq, (lbhv k (rk k I)). reflexivity. }
    unfold OW.coll_ok. rewrite !E. exact Cco.
  - destruct Cctr as (a & (b & S & L) & R). exists a. split; [ exists b; split; [ exact S | rewrite (Kg _ b Mint32 0 ltac:(vm_compute; reflexivity) S); exact L ] | exact R ].
  - intros i k I. unfold OW.sdyn. rewrite !(run k _ (rn i k I)). exact (proj1 Cter i k I).
  - intros i k Hi I. rewrite !(run k _ (rn i k I)). exact (proj1 (proj2 Cter) i k Hi I).
  - rewrite (map_ext_in (OW.sdyn G pool m') (OW.sdyn G pool m)); [ exact (proj1 (proj2 (proj2 Cter))) | ].
    intros k I. unfold OW.sdyn. rewrite !(run k _ (rn 9 k I)). reflexivity.
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N].
    + apply OW.coll_set_other; apply (his_run m' _ RUN); vm_compute; discriminate.
    + apply (OW.coll_set_ext G pool m m' k); [ apply (SK k I N); ks | apply (SK k I N); ks | exact (proj1 (proj2 (proj2 (proj2 Cter))) k I) ].
  - eapply EP.k_scr; eassumption.
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ eapply EmaRest.resp_mf; try eassumption; exact (Cresp k0 I) | ].
    destruct (Cresp k I) as (t & Lt & R1 & R2). exists t. rewrite !(SK k I N) by ks. split; [ exact Lt | split; [ | exact R2 ] ].
    intros Et. destruct (R1 Et) as (b & o & Lr & [H | (no & (bn & Sn & Ln) & H)]); exists b, o; (split; [ exact Lr | ]); [ left; exact H | right ].
    exists no. split; [ exists bn; split; [ exact Sn | rewrite (Kg _ bn Mint32 0 ltac:(vm_compute; reflexivity) Sn); exact Ln ] | exact H ].
  - eapply EmaRest.gfx_mf; eassumption.
  - destruct Cpar as (P1 & P2). split; [ intros k R; rewrite (lpar k R); exact (P1 k R) | ].
    intros k id I Ii R. rewrite (run k id I) in R. rewrite (lpar k (rk k I)). exact (P2 k id I Ii R).
  - intros k t I N L T. rewrite (SK k I N) in L by ks. exact (sp_u G pool m m' k (SK k I N) (proj1 Ccls k t I L T)).
  - apply (OW.dp_ok_ext G m m'); [ | exact Cdp ]. intros p b Ip S. apply (Kg p b); [ | exact S ].
    assert (A : forallb EP.gk_ok OW.dparams = true) by (vm_compute; reflexivity). exact (proj1 (forallb_forall _ _) A p Ip).
  - intros k I. destruct (Cnco k I) as (n & Ln & Rn). exists n. split; [ | exact Rn ]. rewrite <- Ln. destruct (Z.eq_dec k k0) as [-> | N]; [ exact Kn | apply (SK k I N); ks ].
  - intros k Rk Lk i Ri. rewrite (Kg _ gmo Mint32 0 ltac:(vm_compute; reflexivity) Hmo) in Lk. pose proof Lk as Lk0. rewrite Lm in Lk.
    assert (Q : OW.slot_v pool k0 = OW.slot_v pool k) by congruence. apply (OW.slot_v_inj pool k0 k Rk0 Rk) in Q. subst k.
    destruct (Cmco k0 Rk Lk0 i Ri) as (v & Lv & Sv). exists v. split; [ | exact Sv ]. change OW.O_COLLS with 120 in *. rewrite (Kc i Ri). exact Lv.
  - intros k bh I Ib H. apply (isb k bh (rk k I)) in H. destruct (Z.eq_dec k k0) as [-> | N]; [ exfalso; exact (his_tie bh Ib H) | ].
    exact (sp_u G pool m m' k (SK k I N) (proj1 Ctie k bh I Ib H)).
  - intros k I N. exact (pin_u G pool m m' k (SK k I N) (Cpin k I)).
  - apply (OW.rc_tie_ext G pool m m' rs rs); [ | exact (proj1 (proj2 (proj2 Cc2))) ].
    intros k I. exact (conj I (conj (run k _ I) (conj (lbhv k (rk k I)) (fun X => X)))).
  - destruct (proj2 (proj2 (proj2 Cc2))) as ((j & Ij & Hj) & T). split.
    + exists j. split; [ exact Ij | ]. pose proof (rn _ j Ij) as Ic.
      assert (N : j <> k0) by (intros ->; pose proof (proj1 Hj) as Q; rewrite (his_run m _ RUN0 ltac:(vm_compute; discriminate)) in Q; discriminate Q).
      apply (OW.hsl_at_ext G pool m m' j (run j _ Ic) (lbhv j (rk j Ic))); [ | | | exact (lflg j (rk j Ic)) | exact Hj ]; apply (SK j Ic N); ks.
    + apply (OW.hs_tie_ext G pool m m' rs rs); [ | exact T ]. intros k I. exact (conj I (conj (run k _ I) (lbhv k (rk k I)))).
  - split.
    + intros k I. exact (OW.bhv_at_eq G pool m m' k (lbhv k (rk k I)) (proj1 Cbh k I)).
    + apply (OW.bh3_ok_ext G m m'); [ | exact (proj2 Cbh) ]. intros s b Is S. apply (Kg s b); [ | exact S ].
      assert (A : forallb EP.gk_ok OW.BH3 = true) by (vm_compute; reflexivity). exact (proj1 (forallb_forall _ _) A s Is).
  - intros k I N. apply (OW.flg_at_ext G pool m m' k); [ intros s _ R; rewrite (run k s I) in R; exact R | apply (SK k I N); ks | exact (Cfl k I) ].
  - intros k R N. pose proof (Ko k 0 Mint16signed R N ltac:(ks)) as E. rewrite Z.add_0_r in E. rewrite E. exact (Cn24 k R).
  - apply (OW.pca_ok_ext G pool m m' rs rs); [ | exact Cpca ]. intros k I P. split; [ exact I | split; [ | exact (lflg k (rk k I)) ] ].
    exact (OW.pc_run_ext G pool m' m k (fun id _ => eq_sym (run k id I)) P).
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N].
    + apply OW.fix_other. intros id Ii. apply (his_run m' id RUN). intros ->. revert Ii. vm_compute. intuition discriminate.
    + apply (OW.fix_at_ext G pool m m' k); [ intros id _; exact (run k id I) | | | exact (lbhv k (rk k I)) | exact (lpar k (rk k I)) | | exact (Cfix k I) ].
      * intros j H. unfold OW.runs, OW.ld32 in H |- *. exact H.
      * intros _ a Ha. rewrite <- Z.add_assoc. apply (SK k I N). unfold OW.ANGV in Ha. cbn [In] in Ha. destruct Ha as [<- | [<- | [<- | []]]]; ks.
      * intros _. apply (SK k I N). ks.
Qed.
End OWN.

(* ---- 4. at Mario's turn ---- *)
Section EMA.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la fl gol gmo bco bcc bnp : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem).
Hypothesis HA : @ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off m0.
Hypothesis Q : MarioRaw.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs m0.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis E : MarioEnd.ENTRY lp bm bc oc0 SafeB pool la bco bcc PB no so k0 rs m0 m.
Hypothesis F : MF.MFw G bm m m'.
Hypothesis U : CollSlots.used_slot bm m.

(* m': the memory execute_mario_action leaves (EmaRow.ema_call's m') *)
Theorem own_ema : exists sdp fs, Genv.find_symbol G debug._sDebugPage = Some sdp /\ own_kept G pool la fl gol gmo sdp bm k0 m' rs fs.
Proof.
  pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB m0 HA) as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. pose proof (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) as R2. rewrite R2 in R1. injection R1 as <-.
  exists sdp, fs. split; [ exact E6 | ].
  pose proof (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA) as N0. pose proof (proj1 (proj2 (proj2 (proj2 E)))) as Ren.
  pose proof (MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Rn0. pose proof (MarioRaw.gs_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) as Lm.
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  assert (Own : forall d ch, In (d, ch) FfKeepCheck.own_cells -> 502 <= d -> d + size_chunk ch <= 504 \/ 512 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m0 pool (k0 * OW.OSZ + d))
    by exact (EmaTurn.own_c lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m m' HA Q Rk0 E F).
  assert (Bn : bm <> bcc /\ bm <> pool) by (split; intros ->; [ pose proof (Genv.genv_vars_inj G _ _ Hbm Hcc) as X | pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as X ]; discriminate X).
  pose proof (MF.mf_z _ _ _ _ F) as Z0. pose proof (EmaKeep.u0 k0 Rk0) as U0.
  apply (own_mf lp bm pool la fl gol gmo sdp gdi k0 m0 m' rs fs Hp Hl Hf Hgl Hmo E6 Rk0
    (EE.c_g lp bm pool bcc k0 m0 m m' Hp Hcc N0 Ren F) (EE.c_o lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F U Lo Rn0) (EE.c_h lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F Lo Rn0)
    (EE.run' lp bm pool bcc k0 m0 m m' Hp Hcc Rk0 N0 Ren F Lo Rn0) Rn0).
  - rewrite (MF.mf_mo _ _ _ _ Z0), Lo. symmetry. rewrite <- Lo. symmetry. exact (EmaTurn.en_g lp bm bc oc0 SafeB pool bcc PB no so k0 rs m0 m E bm Mint32 MARIOOBJ_OFF (proj1 Bn) (proj2 Bn) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) N0)).
  - pose proof (MF.mf_num _ _ _ _ Z0 pool _ Lo) as X. unfold MF.same in X. rewrite U0 in X. change (k0 * OW.OSZ + 118) with (k0 * 608 + NUMCOLL_OFF). rewrite X.
    exact (EE.en_pool lp pool bcc k0 m0 m Hp Hcc N0 Ren k0 118 Mint16signed Rk0 ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(cbn [size_chunk]; lia)).
  - intros i Ri. pose proof (MF.mf_coll _ _ _ _ Z0 pool _ i Lo Ri) as X. unfold MF.same in X. rewrite U0 in X. change (k0 * OW.OSZ + 120) with (k0 * 608 + COLL_OFF). rewrite X.
    change (k0 * 608 + COLL_OFF) with (k0 * OW.OSZ + 120). rewrite <- Z.add_assoc.
    exact (EE.en_pool lp pool bcc k0 m0 m Hp Hcc N0 Ren k0 (120 + 4 * i) Mint32 Rk0 ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(cbn [size_chunk]; lia)).
  - apply (Own 502 Mint16signed); [ unfold FfKeepCheck.own_cells; cbn [In]; tauto | lia | left; cbn [size_chunk]; lia | cbn [size_chunk]; lia ].
  - apply (Own 604 Mint32); [ unfold FfKeepCheck.own_cells; cbn [In]; tauto | lia | right; lia | cbn [size_chunk]; lia ].
  - exact W.
  - exact (ObjRing.nth_in_concat _ _ _ (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)).
  - exact Lm.
Qed.
End EMA.
