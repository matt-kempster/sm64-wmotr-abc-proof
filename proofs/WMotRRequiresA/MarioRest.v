(* ======================================================================= *)
(* MarioRest.v -- ObjWorld.ow_core at the memory m' Mario's action leaves,  *)
(* from ow_core at the turn's start m and the frame's facts                 *)
(* (docs/mario-turn-plan.md, groups b, c, d).  own_kept is group a          *)
(* (MarioOwn.own_mf).  Stated on two memories, so the copy (stage 3) and    *)
(* the tail (stage 5) can use it too.                                       *)
(*   listed    a slot that is not inactive is in a ring                     *)
(*   rest_ow   the clauses together                                         *)
(* Left to the caller: his script state (VMH, MAC, FL0), the surface lists  *)
(* (SOH, CSH) and m->floor (MSH).                                           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop SurfXf BhvVM PollKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 120.
Ltac ks := unfold OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2, OW.O_FLAGS, OW.OSZ,
  O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, HITBOX_H_OFF, OW.O_OFLAGS, OW.O_INTSTAT, RAW_OFF in *; cbn [size_chunk] in *; lia.

(* ---- 1. what is kept ---- *)
Record own_kept (ge : genv) (pool la fl gol gmo sdp bm : block) (k0 : Z) (m : mem) (rs : list (list Z)) (fs : list Z) : Prop := {
  a_gol : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero);
  a_rings : OW.rings m pool la = Some rs;
  a_free : OW.free_list m pool fl = Some fs;
  a_part : NoDup (concat rs ++ fs) /\ Z.of_nat (List.length (concat rs ++ fs)) = OW.NSLOT;
  a_free_off : forall k, In k fs -> Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero);
  a_mario : exists k, In k (nth 0%nat rs []) /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k)
    /\ Mem.load Mint32 m bm MARIOOBJ_OFF = Some (OW.slot_v pool k) /\ (forall j, In j (concat rs) -> j <> k -> OW.kind_ok pool m j);
  a_script : forall k, In k (concat rs) -> OW.script_ok ge pool m k;
  (* not his: obj_w does not say his oBehavior is bhvMario, so act_ok could ask of his oAction *)
  a_act : forall k, In k (concat rs) -> k <> k0 -> OW.act_ok ge pool m k;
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
  a_ncoll : OW.ncoll_ok pool m rs;
  a_mcoll : OW.mcoll_ok pool gmo m;
  a_tie1 : forall k bh, In k (concat rs) -> k <> k0 -> In bh OW.tie_bhvs -> OW.is_bhv ge pool m k bh -> OW.sp_vm ge pool m k;
  a_pin : forall k, In k (concat rs) -> k <> k0 -> OW.pin_at ge pool m k;
  a_rctie : OW.rc_tie ge pool m rs;
  a_hsl : OW.hsl_ok ge pool m rs;
  a_bhv : OW.bhv_w ge pool m rs;
  a_flg : forall k, In k (concat rs) -> k <> k0 -> OW.flg_at ge pool m k;
  a_n24 : forall k, 0 <= k < OW.NSLOT -> k <> k0 -> Mem.load Mint16signed m pool (k * OW.OSZ) = Some (Vint (Int.repr 24));
  a_pca : OW.pca_ok ge pool m rs;
  a_fix : OW.fix_ok ge pool m rs }.

(* ---- 2. two facts ---- *)
Lemma red_done : forall pool m k, (exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one) ->
  OW.rc_done pool m k = false.
Proof.
  intros pool m k (f & L & E). unfold OW.rc_done. rewrite OW.CM.load_eq, L. destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_INTSTAT)) as [[ | s | | | | ] | ]; try reflexivity.
  rewrite E. reflexivity.
Qed.
(* no cannon sits at coin #2's height *)
Lemma can_c2y : forall y, In y wmotr_cannon_list -> f32z (y - CANNON_SEAT) <> f32z OW.C2Y.
Proof.
  assert (A : forallb (fun y => negb (if Float32.eq_dec (Float32.of_int (Int.repr (y - CANNON_SEAT))) (Float32.of_int (Int.repr OW.C2Y)) then true else false)) wmotr_cannon_list = true) by (vm_compute; reflexivity).
  intros y I. pose proof (proj1 (forallb_forall _ _) A y I) as X. cbv beta in X. destruct (Float32.eq_dec _ _) as [E | E]; [ discriminate X | intros Q; unfold f32z in Q; injection Q as Q; exact (E Q) ].
Qed.

Lemma runs_true : forall ge pool m k id, OW.runs ge pool m k id = true <-> exists b o, Genv.find_symbol ge id = Some b /\ OW.ld32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros ge pool m k id. unfold OW.runs, OW.sym_is. split.
  - intros R. destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[ | | | | | b o]|]; try discriminate R.
    destruct (Genv.find_symbol ge id) as [b1|]; [ | discriminate R ]. apply Pos.eqb_eq in R. subst b1. exists b, o. auto.
  - intros (b & o & S & L). rewrite L, S. apply Pos.eqb_refl.
Qed.
Lemma all_len : forall pool la x rs, pool <> la -> OW.rings x pool la = Some rs -> List.length rs = OW.NLIST.
Proof. intros pool la x rs N E. exact (proj1 (proj1 (ObjRing.rings_iff pool x la rs N) E)). Qed.
Section REST.
Variables (ge : genv) (pool la fl gol gmo sdp gdi bm : block) (k0 : Z) (m m' : mem) (rs : list (list Z)) (fs : list Z).
Hypothesis W : OW.ow_core ge pool la fl gol gmo sdp gdi bm m rs fs.
Hypothesis A : own_kept ge pool la fl gol gmo sdp bm k0 m' rs fs.
Hypothesis Hgm : Genv.find_symbol ge OLP._gMarioObject = Some gmo.
Hypothesis Npl : pool <> la.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis I0 : In k0 (concat rs).
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0).
Hypothesis RUN : OW.runs ge pool m k0 bhvM = true.
Hypothesis RUN' : OW.runs ge pool m' k0 bhvM = true.
(* the globals *)
Hypothesis Kw : forall id b ch z, In id PollKeep.ow_ids -> id <> OLP._gObjectPool -> Genv.find_symbol ge id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
(* the other slots, all but oInteractStatus *)
Hypothesis Ko : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> 0 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 308 \/ 312 <= d ->
  Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
(* his node type, active flags, oInteractType, oAction, collided list, behavior *)
Hypothesis Kn : Mem.load Mint16signed m' pool (k0 * OW.OSZ + 0) = Mem.load Mint16signed m pool (k0 * OW.OSZ + 0).
Hypothesis Kf : Mem.load Mint16signed m' pool (k0 * OW.OSZ + OW.O_FLAGS) = Mem.load Mint16signed m pool (k0 * OW.OSZ + OW.O_FLAGS).
Hypothesis Kt : Mem.load Mint32 m' pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k0 * OW.OSZ + O_INTERACT_TYPE).
Hypothesis Ka : Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_ACTION) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_ACTION).
Hypothesis Kb : Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_BHV) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_BHV).
Hypothesis Kc : forall i, 0 <= i < 4 -> Mem.load Mint32 m' pool (k0 * OW.OSZ + OW.O_COLLS + 4 * i) = Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_COLLS + 4 * i).
(* slot k is in his collided list *)
Definition collk (k : Z) : Prop := exists i, 0 <= i < 4 /\ Mem.load Mint32 m pool (k0 * OW.OSZ + OW.O_COLLS + 4 * i) = Some (OW.slot_v pool k).
(* MarioFoot.mf_ist, mf_st, mf_use *)
Hypothesis Ki : forall k, 0 <= k < OW.NSLOT -> k <> k0 ->
  Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_INTSTAT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_INTSTAT) \/ collk k \/ cannon_obj_ok m pool (k * OW.OSZ).
Hypothesis Ks : forall z, In z [120; 124; 128; 132] -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z
  \/ exists k, 0 <= k < OW.NSLOT /\ Mem.load Mint32 m' bm z = Some (OW.slot_v pool k).
Hypothesis Ku : forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
  ((exists a0, Mem.load Mint32 m bm 12 = Some (Vint a0) /\ In (Int.unsigned a0) used_acts) /\ Mem.load Mint32 m' bm USED_OFF = Mem.load Mint32 m bm USED_OFF)
  \/ exists k, 0 <= k < OW.NSLOT /\ k <> k0 /\ collk k /\ OW.pty pool m k /\ Mem.load Mint32 m' bm USED_OFF = Some (OW.slot_v pool k).
(* a listed red coin keeps its oInteractStatus, or is active (ListRel.red_live) *)
Hypothesis RL : forall k, In k (concat rs) -> OW.runs ge pool m k OW.REDS = true ->
  Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_INTSTAT) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_INTSTAT)
  \/ exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one.
(* the caller's *)
Hypothesis VMH : OW.vm_ok ge pool m' k0.
Hypothesis MAC : OW.mact_ok ge pool gmo m'.
(* row 4 of the slot table: his oPosY is a number, his hitbox is one of two *)
Hypothesis MYC : forall o, OW.my_chk o (OW.rd_cells m' pool (k0 * OW.OSZ) OW.my_cells) = true.
Hypothesis FL0 : OW.flg_at ge pool m' k0.
Hypothesis SOH : OW.surf_obj_ok ge pool m'.
Hypothesis CSH : OW.cls_surf_at ge pool m' m'.
Hypothesis MSH : OW.msurf_ok ge bm m'.

Lemma rk : forall k, In k (concat rs) -> 0 <= k < OW.NSLOT.
Proof.
  intros k I. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr.
  apply in_concat in I as (l & Il & Ik). apply (In_nth _ _ []) in Il as (i & Hi & <-).
  rewrite (all_len pool la m rs Npl Vr) in Hi. exact (ObjLoop.ring_k _ _ _ _ i k Vr Hi Ik).
Qed.
Lemma other : forall x id, OW.runs ge pool x k0 bhvM = true -> id <> bhvM -> OW.runs ge pool x k0 id = false.
Proof.
  intros x id R N. destruct (OW.runs ge pool x k0 id) eqn:E; [ | reflexivity ]. exfalso. apply N.
  apply runs_true in R as (b & o & S & L). apply runs_true in E as (b1 & o1 & S1 & L1). rewrite L in L1. injection L1 as <- <-. exact (Genv.genv_vars_inj ge _ _ S1 S).
Qed.
Lemma kruns : forall k id, 0 <= k < OW.NSLOT -> OW.runs ge pool m' k id = OW.runs ge pool m k id.
Proof.
  intros k id R. destruct (Z.eq_dec k k0) as [-> | N].
  - destruct (Pos.eq_dec id bhvM) as [-> | Ne]; [ congruence | rewrite (other m' id RUN' Ne), (other m id RUN Ne); reflexivity ].
  - unfold OW.runs, OW.ld32. rewrite !OW.CM.load_eq, (Ko k OW.O_CMD Mint32 R N); [ reflexivity | .. ]; ks.
Qed.
Lemma kflag : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS) = Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS).
Proof. intros k R. destruct (Z.eq_dec k k0) as [-> | N]; [ exact Kf | apply (Ko k _ _ R N); ks ]. Qed.
Lemma ktype : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m' pool (k * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE).
Proof. intros k R. destruct (Z.eq_dec k k0) as [-> | N]; [ exact Kt | apply (Ko k _ _ R N); ks ]. Qed.
Lemma kgmo : Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0.
Proof. apply (Kw OLP._gMarioObject gmo); [ unfold PollKeep.ow_ids; cbn [In]; auto 20 | discriminate | exact Hgm ]. Qed.
Lemma inw : forall id, existsb (Pos.eqb id) PollKeep.ow_ids = true -> In id PollKeep.ow_ids.
Proof. intros id E. apply existsb_exists in E as (x & I & Ex). apply Pos.eqb_eq in Ex. subst x. exact I. Qed.
Ltac kw S := match type of S with Genv.find_symbol _ ?i = Some ?b => rewrite (Kw i b _ _ (inw i ltac:(vm_compute; reflexivity)) ltac:(discriminate) S) end.

(* the partition: a slot that is not free is listed *)
Lemma listed : forall j, 0 <= j < OW.NSLOT -> ~ OW.off0 pool m j -> In j (concat rs).
Proof.
  intros j R N. destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & Len).
  assert (Rf : forall k, In k fs -> 0 <= k < OW.NSLOT).
  { exact (ObjRing.fchain_range pool m fs (proj1 (proj2 (proj1 (ObjRing.free_list_iff pool m fl fs) (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W))))). }
  assert (I : In j (concat rs ++ fs)).
  { apply (NoDup_length_incl Nd (l' := map Z.of_nat (seq 0 240))).
    - rewrite map_length, seq_length. change OW.NSLOT with 240 in Len. lia.
    - intros x Ix. apply in_app_or in Ix. assert (Rx : 0 <= x < OW.NSLOT) by (destruct Ix as [Ix | Ix]; [ exact (rk x Ix) | exact (Rf x Ix) ]).
      change OW.NSLOT with 240 in Rx. rewrite <- (Z2Nat.id x) by lia. apply in_map, in_seq. lia.
    - change OW.NSLOT with 240 in R. rewrite <- (Z2Nat.id j) by lia. apply in_map, in_seq. lia. }
  apply in_app_or in I as [I | I]; [ exact I | ]. exfalso. exact (N (OW.off0_zero pool m j (OW.ow_free_off _ _ _ _ _ _ _ _ _ _ _ _ W j I))).
Qed.
Lemma coll_nc2 : forall k, 0 <= k < OW.NSLOT -> collk k -> OW.nc2 ge pool m k.
Proof. intros k R (i & Ri & L). exact (OW.ow_mc2 _ _ _ _ _ _ _ _ _ _ _ _ W k0 i k Rk0 Lm Ri R L). Qed.

(* his script state is bhvMario's *)
Lemma his_st : exists st, In st BhvVM.vm_tab /\ BhvVM.v_s st = bhvM /\ OW.vm_at ge pool m' k0 st.
Proof.
  destruct (proj1 (OW.vm_ok_at ge pool m' k0) VMH) as (st & I & V). exists st. split; [ exact I | split; [ | exact V ] ].
  destruct V as ((b & S & L) & _). apply runs_true in RUN' as (b1 & o1 & S1 & L1). unfold OW.ld32 in L1. rewrite ?OW.CM.load_eq in L1. rewrite L in L1. injection L1 as <- _.
  exact (Genv.genv_vars_inj ge _ _ S S1).
Qed.
Lemma sp0 : OW.sp_vm ge pool m' k0.
Proof.
  destruct his_st as (st & I & E & V). exists st. split; [ exact I | split; [ rewrite E | exact V ] ].
  assert (X : existsb (Pos.eqb bhvM) OW.sp_scripts = true) by (vm_compute; reflexivity).
  apply existsb_exists in X as (x & Ix & Ex). apply Pos.eqb_eq in Ex. rewrite Ex. exact Ix.
Qed.

Lemma pin0 : OW.pin_at ge pool m' k0.
Proof.
  destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 I0) as (T & _).
  assert (O : forall x id, OW.runs ge pool x k0 bhvM = true -> id <> bhvM -> forall b o, Genv.find_symbol ge id = Some b -> OW.ld32 x pool (k0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> False).
  { intros x id R N b o S L. assert (X : OW.runs ge pool x k0 id = true) by (apply runs_true; exists b, o; exact (conj S L)). rewrite (other x id R N) in X. discriminate X. }
  split; [ | split; [ | split; [ | split ] ] ].
  - intros t Lt. rewrite Kt in Lt. destruct (T t Lt) as (T1 & T2 & _ & T4).
    split; [ intros E; rewrite kruns by exact Rk0; exact (T1 E) | split; [ intros E; rewrite kruns by exact Rk0; exact (T2 E) | split; [ | intros E; rewrite kruns by exact Rk0; exact (T4 E) ] ] ].
    intros R. rewrite (other m' OW.CANS RUN' ltac:(discriminate)) in R. discriminate R.
  - intros R. rewrite (other m' OW.POLES RUN' ltac:(discriminate)) in R. discriminate R.
  - intros b o S L. destruct (O m' OW.CANS RUN' ltac:(discriminate) b o S L).
  - intros b o S L. destruct (O m' OW.CANS RUN' ltac:(discriminate) b o S L).
  - unfold OW.tab_at. apply forallb_forall. intros r Ir.
    assert (N : OW.tr_s r <> bhvM \/ OW.tr_cells r = OW.my_cells /\ OW.tr_chk r = OW.my_chk).
    { unfold OW.slot_tab in Ir. cbn [In] in Ir. repeat (destruct Ir as [<- | Ir]; [ first [ left; discriminate | right; split; reflexivity ] | ]). destruct Ir. }
    unfold OW.row_b. destruct (Genv.find_symbol ge (OW.tr_s r)) as [b | ] eqn:S; [ | reflexivity ].
    destruct (OW.ld32 m' pool (k0 * OW.OSZ + OW.O_CMD)) as [[ | | | | | b1 o1 ] | ] eqn:L; try reflexivity.
    destruct N as [N | (E1 & E2)]; [ | rewrite E1, E2, MYC; apply orb_true_r ].
    destruct (Pos.eqb_spec b1 b) as [-> | Ne]; [ destruct (O m' _ RUN' N b o1 S L) | reflexivity ].
Qed.

Lemma coin_keep : forall k, In k (concat rs) -> OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
Proof.
  intros k I C. pose proof (rk k I) as R. pose proof C as (Rr & _ & (Px & Py & Pz) & _).
  assert (N : k <> k0) by (intros ->; rewrite (other m OW.REDS RUN ltac:(discriminate)) in Rr; discriminate Rr).
  apply (OW.coin2_at_ext ge pool m m' k (kruns k _ R)); [ .. | exact C ].
  1-5: apply (Ko k _ _ R N); ks.
  destruct (Ki k R N) as [E | [E | (y & Iy & Ly)]]; [ exact E | | ]; exfalso.
  - exact (proj1 (coll_nc2 k R E) Rr Py).
  - rewrite Py in Ly. apply (can_c2y y Iy). symmetry. congruence.
Qed.

Lemma rcount' : OW.rcount_ok ge pool m' rs.
Proof.
  destruct (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ W) as (_ & C & _).
  assert (Pd : forall j k, In k (concat rs) -> OW.rc_pend ge pool m' j k = OW.rc_pend ge pool m j k).
  { intros j k I. pose proof (rk k I) as R. unfold OW.rc_pend. rewrite (kruns k _ R). destruct (OW.runs ge pool m k OW.REDS) eqn:Er; [ | reflexivity ].
    destruct (RL k I Er) as [Es | (f & Lf & Ef)].
    { assert (D : OW.rc_done pool m' k = OW.rc_done pool m k) by (unfold OW.rc_done, OW.ld32; rewrite !OW.CM.load_eq, (kflag k R), Es; reflexivity). rewrite D. reflexivity. }
    rewrite (red_done pool m k (ex_intro _ f (conj Lf Ef))), (red_done pool m' k); [ reflexivity | ].
    exists f. rewrite (kflag k R). exact (conj Lf Ef). }
  intros j c Rj Rr Lc. rewrite (kruns j _ Rj) in Rr.
  assert (N : j <> k0) by (intros ->; rewrite (other m OW.HSTARS RUN ltac:(discriminate)) in Rr; discriminate Rr).
  rewrite (Ko j _ _ Rj N) in Lc by (ks).
  unfold OW.rc_cnt. rewrite (filter_ext_in _ _ (concat rs) (Pd j)). exact (C j c Rj Rr Lc).
Qed.

Lemma tie2 : forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
  exists k, 0 <= k < OW.NSLOT /\ Mem.load Mint32 m' bm USED_OFF = Some (OW.slot_v pool k)
    /\ OW.sp_vm ge pool m' k /\ In k (concat rs) /\ OW.pc_run ge pool m' k.
Proof.
  assert (SP : forall k, 0 <= k < OW.NSLOT -> OW.pc_run ge pool m k -> In k (concat rs) -> k <> k0 /\ (OW.sp_vm ge pool m k -> OW.sp_vm ge pool m' k) /\ OW.pc_run ge pool m' k).
  { intros k R P I. assert (N : k <> k0).
    { intros ->. destruct P as [P | P]; [ rewrite (other m OW.POLES RUN ltac:(discriminate)) in P | rewrite (other m OW.CANS RUN ltac:(discriminate)) in P ]; discriminate P. }
    split; [ exact N | split; [ | exact (OW.pc_run_ext ge pool m m' k (fun id _ => kruns k id R) P) ] ].
    intros (st & Is & Ss & V). exists st. split; [ exact Is | split; [ exact Ss | ] ]. destruct V as ((b & Hs & L1) & L2 & F). pose proof (PollKeep.vm_depth st Is) as Dp.
    split; [ exists b; rewrite (Ko k _ _ R N) by (ks); exact (conj Hs L1)
           | split; [ rewrite (Ko k _ _ R N) by (ks); exact L2 | ] ].
    intros n f Hn. pose proof (F n f Hn) as Fn. assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *. rewrite (Ko k _ _ R N) by (ks). exact Fn. }
  intros a La Ia. destruct (Ku a La Ia) as [((a0 & L0 & I1) & E) | (k & R & N & C & Ty & E)].
  - destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ W) a0 L0 I1) as (k & R & Lu & Sp & I & P). destruct (SP k R P I) as (_ & S & P').
    exists k. split; [ exact R | split; [ rewrite E; exact Lu | split; [ exact (S Sp) | exact (conj I P') ] ] ].
  - assert (I : In k (concat rs)) by exact (listed k R (proj2 (coll_nc2 k R C) Ty)).
    destruct Ty as (t & Lt & Ht). pose proof (proj1 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ W) k t I Lt Ht) as Sp.
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k I) as (T & _). destruct (T t Lt) as (T1 & T2 & _).
    assert (P : OW.pc_run ge pool m k) by (destruct Ht as [Ht | Ht]; [ left; exact (T1 Ht) | right; exact (T2 Ht) ]).
    destruct (SP k R P I) as (_ & S & P'). exists k. split; [ exact R | split; [ exact E | split; [ exact (S Sp) | exact (conj I P') ] ] ].
Qed.

Theorem rest_ow : OW.ow_core ge pool la fl gol gmo sdp gdi bm m' rs fs.
Proof.
  destruct A as [Ag Ar Af Ap Afo Am As Aac Ard Adb Ad12 Act Avm Aco Actr At1 At2 At3 At4 Asc Ars Agx Apa Acl Anc Amc Ati Api Arc Ahs Abh Afl An2 Apc Afx].
  assert (Kgc : forall id ch v, existsb (Pos.eqb id) PollKeep.ow_ids = true -> id <> OLP._gObjectPool -> OW.gcell ge id ch v m -> OW.gcell ge id ch v m').
  { intros id ch v E N (b & S & L). exists b. split; [ exact S | ]. rewrite (Kw id b ch 0 (inw id E) N S). exact L. }
  assert (Msh : forall id l, existsb (Pos.eqb id) PollKeep.ow_ids = true -> id <> OLP._gObjectPool -> OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
  { intros id l E N (b & S & L). exists b. split; [ exact S | ]. intros j x H. rewrite (Kw id b _ _ (inw id E) N S). exact (L j x H). }
  constructor; try assumption.
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ | exact (Aac k I N) ].
    intros bh t Ib Hb. rewrite Ka. apply (OW.ow_act _ _ _ _ _ _ _ _ _ _ _ _ W k0 I bh t Ib).
    unfold OW.is_bhv in *. rewrite <- Kb. exact Hb.
  - split; [ exact Adb | ]. apply (OW.dflags_ok_ext ge m m'); [ | exact (proj2 (OW.ow_debug _ _ _ _ _ _ _ _ _ _ _ _ W)) ]. intros b S. kw S. reflexivity.
  - intros z I. destruct (Ks z I) as [E | (k & R & L)]; [ rewrite E; exact (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ W z I) | ].
    exists (OW.slot_v pool k). split; [ exact L | right; exists k; exact (conj R eq_refl) ].
  - destruct (OW.ow_order _ _ _ _ _ _ _ _ _ _ _ _ W) as (b & S & L). exists b. split; [ exact S | ]. intros j Rj. kw S. exact (L j Rj).
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ exact VMH | exact (Avm k I N) ].
  - destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (P & no & so & G & C1 & C2 & C3 & C4 & C5). exists P, no, so.
    split; [ exact G | ]. repeat split; (apply Kgc; [ vm_compute; reflexivity | discriminate | assumption ]).
  - destruct (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ W) as (_ & _ & _ & _ & M1 & M2).
    split; [ exact At1 | split; [ exact At2 | split; [ exact At3 | split; [ exact At4 | split ] ] ] ]; (apply Msh; [ vm_compute; reflexivity | discriminate | assumption ]).
  - intros k R L. rewrite kgmo, Lm in L. assert (Q : OW.slot_v pool k0 = OW.slot_v pool k) by congruence. apply (OW.slot_v_inj pool k0 k Rk0 R) in Q. subst k.
    exact his_st.
  - apply (OW.anim_ok_ext ge m m'); [ | exact (OW.ow_anim _ _ _ _ _ _ _ _ _ _ _ _ W) ]. intros t b It S ch z.
    assert (X : forallb (fun t => existsb (Pos.eqb t) PollKeep.ow_ids && negb (Pos.eqb t OLP._gObjectPool)) OW.anim_ids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) X t It) as Y. cbv beta in Y. apply andb_prop in Y as (Y1 & Y2). apply negb_true_iff, Pos.eqb_neq in Y2. exact (Kw t b ch z (inw t Y1) Y2 S).
  - split; [ | exact CSH ]. intros k t I L T. destruct (Z.eq_dec k k0) as [-> | N]; [ exact sp0 | exact (Acl k t I N L T) ].
  - apply (OW.dp_ok_ext ge m m'); [ | exact (OW.ow_dp _ _ _ _ _ _ _ _ _ _ _ _ W) ]. intros t b It S ch z.
    assert (X : forallb (fun t => existsb (Pos.eqb t) PollKeep.ow_ids && negb (Pos.eqb t OLP._gObjectPool)) OW.dparams = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) X t It) as Y. cbv beta in Y. apply andb_prop in Y as (Y1 & Y2). apply negb_true_iff, Pos.eqb_neq in Y2. exact (Kw t b ch z (inw t Y1) Y2 S).
  - split; [ | exact tie2 ]. intros k bh I Ib H. destruct (Z.eq_dec k k0) as [-> | N]; [ exact sp0 | exact (Ati k bh I N Ib H) ].
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ exact pin0 | exact (Api k I N) ].
  - split; [ | split; [ exact rcount' | exact (conj Arc Ahs) ] ].
    destruct (proj1 (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ W)) as (k & I & C). exists k. exact (conj I (coin_keep k I C)).
  - apply (OW.mc2_keep ge pool gmo m m' kgmo); [ | | | exact (OW.ow_mc2 _ _ _ _ _ _ _ _ _ _ _ _ W) ].
    + intros k i j R L Ri Rj Lj. left. rewrite Lm in L. assert (Q : OW.slot_v pool k0 = OW.slot_v pool k) by congruence. apply (OW.slot_v_inj pool k0 k Rk0 R) in Q. subst k.
      rewrite <- (Kc i Ri). exact Lj.
    + intros j R Rr. rewrite (kruns j _ R) in Rr. split; [ exact Rr | ].
      assert (N : j <> k0) by (intros ->; rewrite (other m OW.REDS RUN ltac:(discriminate)) in Rr; discriminate Rr).
      apply (Ko j _ _ R N); ks.
    + intros j R (t & Lt & Ht) (f & Lf & Ef). rewrite (ktype j R) in Lt. rewrite (kflag j R) in Lf. split; [ exists t; exact (conj Lt Ht) | exists f; exact (conj Lf Ef) ].
  - intros k I. destruct (Z.eq_dec k k0) as [-> | N]; [ exact FL0 | exact (Afl k I N) ].
  - intros k R. destruct (Z.eq_dec k k0) as [-> | N]; [ | exact (An2 k R N) ]. rewrite Z.add_0_r in Kn. rewrite Kn. exact (OW.ow_n24 _ _ _ _ _ _ _ _ _ _ _ _ W k0 R).
Qed.
End REST.
