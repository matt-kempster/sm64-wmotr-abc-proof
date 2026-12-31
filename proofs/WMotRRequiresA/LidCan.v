(* LidCan.v -- what obj_w asks of a listed slot running bhvCannon at its first word, from the cells the lid's init leaves there.    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require behavior_data.
From SM64.Proofs Require Import HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjCensus ObjCreate ObjMake ObjOrigin ObjCopy SpawnRow SurfXf LidStep NativeSweep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.
Notation cn0 := {| v_s := OW.CANS; v_i := 0%nat; v_k := [] |}.
Definition is0 (s : vst) : bool := Pos.eqb (v_s s) OW.CANS && Nat.eqb (v_i s) 0 && match v_k s with [] => true | _ => false end.
Lemma cn_in : exists s, s = cn0 /\ In s vm_tab.
Proof.
  assert (E : existsb is0 vm_tab = true) by (vm_compute; reflexivity). apply existsb_exists in E as [[s i k] [I Q]]. unfold is0 in Q. cbn [v_s v_i v_k] in Q.
  apply andb_prop in Q as (Q & Qk). apply andb_prop in Q as (Qs & Qi). apply Pos.eqb_eq in Qs. apply Nat.eqb_eq in Qi. destruct k; [ | discriminate Qk ]. subst s i.
  exists cn0. exact (conj eq_refl I).
Qed.
Lemma memb : forall x l, existsb (Pos.eqb x) l = true -> In x l.
Proof. intros x l H. apply existsb_exists in H as (y & I & E). apply Pos.eqb_eq in E. subst y. exact I. Qed.
Lemma cn_sp : In OW.CANS OW.sp_scripts. Proof. apply memb. vm_compute. reflexivity. Qed.
Lemma cn_live : In OW.CANS OW.live_bhvs. Proof. apply memb. vm_compute. reflexivity. Qed.
Lemma cn_bhv : In OW.CANS OW.bhv_ids. Proof. apply memb. vm_compute. reflexivity. Qed.
Lemma cn_out : forallb (fun s => negb (Pos.eqb s OW.CANS)) ([OW.BOXS; OW.LIDS; OW.HSTARS; OW.MARIOS; OW.COINFS; OW.REDS; OW.POLES; OW.TEXTS; OW.COINF] ++ OW.sink_ids ++ OW.pbc_ids) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cn_ne : forall s, In s ([OW.BOXS; OW.LIDS; OW.HSTARS; OW.MARIOS; OW.COINFS; OW.REDS; OW.POLES; OW.TEXTS; OW.COINF] ++ OW.sink_ids ++ OW.pbc_ids) -> s <> OW.CANS.
Proof. intros s I E. pose proof (proj1 (forallb_forall _ _) cn_out s I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. discriminate Q. Qed.

(* the cells: slot k is a new bhvCannon at a lid's place; its rawData is still 0 *)
Definition actv (pool : block) (m : mem) (k : Z) : Prop := exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = Int.one.
Record fresh_can (pool : block) (m : mem) (k : Z) (bc : block) : Prop := {
  fc_cmd : Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bc Ptrofs.zero);
  fc_idx : Mem.load Mint32 m pool (k * OW.OSZ + OW.O_SIDX) = Some (Vint Int.zero);
  fc_bhv : Mem.load Mint32 m pool (k * OW.OSZ + OW.O_BHV) = Some (Vptr bc Ptrofs.zero);
  fc_typ : Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint Int.zero);
  fc_flg : Mem.load Mint32 m pool (k * OW.OSZ + OW.O_OFLAGS) = Some (Vint Int.zero);
  fc_act : actv pool m k;
  fc_apt : OW.can_apt m pool (k * OW.OSZ) Int.zero Int.zero Int.zero;
  fc_pos : exists x y z, In (x, y, z) OW.cannon_lid_xyz /\ OW.can_pos m pool (k * OW.OSZ) x y z }.

Section C.
Variables (ge : genv) (pool : block) (m : mem) (k : Z) (bc : block).
Hypothesis Sb : Genv.find_symbol ge OW.CANS = Some bc.
Hypothesis F : fresh_can pool m k bc.
Lemma fc_run : OW.runs ge pool m k OW.CANS = true.
Proof using All. unfold OW.runs, OW.sym_is, OW.ld32. rewrite OW.CM.load_eq, (fc_cmd _ _ _ _ F), Sb. apply Pos.eqb_refl. Qed.
Lemma fc_only : forall s, OW.runs ge pool m k s = true -> s = OW.CANS.
Proof using All.
  intros s R. unfold OW.runs, OW.sym_is, OW.ld32 in R. rewrite OW.CM.load_eq, (fc_cmd _ _ _ _ F) in R. destruct (Genv.find_symbol ge s) as [b |] eqn:E; [ | discriminate R ].
  apply Pos.eqb_eq in R. subst b. exact (Genv.genv_vars_inj _ _ _ E Sb).
Qed.
Lemma fc_no : forall s, In s ([OW.BOXS; OW.LIDS; OW.HSTARS; OW.MARIOS; OW.COINFS; OW.REDS; OW.POLES; OW.TEXTS; OW.COINF] ++ OW.sink_ids ++ OW.pbc_ids) -> OW.runs ge pool m k s = false.
Proof using All. intros s I. destruct (OW.runs ge pool m k s) eqn:R; [ | reflexivity ]. destruct (cn_ne s I (fc_only s R)). Qed.
Lemma fc_vm : OW.vm_at ge pool m k cn0.
Proof using All.
  split; [ exists bc; split; [ exact Sb | exact (fc_cmd _ _ _ _ F) ] | split; [ exact (fc_idx _ _ _ _ F) | intros n f E; destruct n; discriminate E ] ].
Qed.
Lemma fc_sp : OW.sp_vm ge pool m k.
Proof using All. destruct cn_in as (s & E & I). exists s. split; [ exact I | rewrite E; exact (conj cn_sp fc_vm) ]. Qed.
Theorem fc_ow : OW.kind_ok pool m k /\ OW.act_ok ge pool m k /\ OW.pin_at ge pool m k /\ OW.script_ok ge pool m k /\ OW.vm_ok ge pool m k
  /\ OW.bhv_at ge pool m k /\ OW.flg_at ge pool m k /\ OW.fix_at ge pool m k /\ OW.red_ok ge pool m k.
Proof using All.
  destruct (fc_pos _ _ _ _ F) as (x & y & z & I & P).
  assert (B : OW.is_bhv ge pool m k OW.CANS) by (exists bc; exact (conj Sb (fc_bhv _ _ _ _ F))).
  destruct (NativeSweep.LidSpawn.lid_spawn_ok ge pool m k bc x y z Sb) as (K & A & Pn);
    [ unfold OW.ld32; rewrite OW.CM.load_eq; exact (fc_cmd _ _ _ _ F) | exact (fc_typ _ _ _ _ F) | exact (fc_apt _ _ _ _ F) | exact I | exact P | ].
  split; [ exact K | split; [ exact A | split; [ exact Pn | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - exists OW.CANS, bc, Ptrofs.zero. exact (conj cn_live (conj Sb (fc_cmd _ _ _ _ F))).
  - destruct cn_in as (s & E & Is). exists s. split; [ exact Is | rewrite E; exact fc_vm ].
  - exists OW.CANS. exact (conj cn_bhv B).
  - intros s Hs R. apply fc_only in R. subst s. split; [ exists Int.zero; split; [ exact (fc_flg _ _ _ _ F) | apply Int.and_zero_l ] | ].
    intros V. destruct (cn_ne OW.CANS); [ | reflexivity ]. apply in_or_app. right. apply in_or_app. left. exact (OW.vel_sink _ V).
  - split; [ | split; [ | split; [ | split ] ] ].
    + intros [R | R]; rewrite fc_no in R by (cbn [In app]; auto 10); discriminate R.
    + intros s _ R. apply fc_only in R. subst s. exact B.
    + intros R; rewrite fc_no in R by (cbn [In app]; auto 10); discriminate R.
    + intros R; rewrite fc_no in R by (cbn [In app]; auto 10); discriminate R.
    + apply OW.sink_other. intros s Hs. apply fc_no. apply in_or_app. right. apply in_or_app. left. exact Hs.
  - assert (N : forall id, OW.is_bhv ge pool m k id -> id = OW.CANS).
    { intros id (b & S & L). rewrite (fc_bhv _ _ _ _ F) in L. injection L as <-. exact (Genv.genv_vars_inj _ _ _ S Sb). }
    split; [ intros H; apply N in H; vm_compute in H; discriminate H | intros H; apply N in H; vm_compute in H; discriminate H ].
Qed.
End C.

(* spawn_object's facts (KidPin.pin_step gives them) and the init's own stores (LidSpawn.init_vals) make the cells *)
Lemma new_cells : forall bv pv, let L := ObjCopy.cpa_facts (ObjOrigin.origin_facts 6 bv pv) in
  In (Mint32, 140, ObjCreate.SC (Vint Int.zero)) L /\ In (Mint32, 332, ObjCreate.SC (Vint Int.zero)) L /\ In (Mint32, 396, ObjCreate.SC (Vint Int.zero)) L
  /\ In (Mint32, 340, ObjCreate.SC (Vint Int.zero)) L /\ In (Mint32, 304, ObjCreate.SC (Vint Int.zero)) L.
Proof. intros bv pv. refine (conj _ (conj _ (conj _ (conj _ _)))); apply SpawnRow.alloc_y; vm_compute; reflexivity. Qed.
Lemma new_act : forall bv pv, In (Mint16signed, OW.O_FLAGS, ObjCreate.SC (Vint (Int.repr 257))) (ObjCopy.cpa_facts (ObjOrigin.origin_facts 6 bv pv)).
Proof.
  intros bv pv. unfold ObjOrigin.origin_facts. apply SpawnRow.later_y; [ vm_compute; reflexivity | ]. right. apply SpawnRow.kill_y; [ vm_compute; reflexivity | ].
  exact (ObjMake.cf0_flags bv).
Qed.
Theorem fresh_of : forall pool ms m' k oo bc pv x y z, 0 <= k < OW.NSLOT -> k * OW.OSZ + 608 <= oo \/ oo + 608 <= k * OW.OSZ ->
  ObjCreate.facts ms pool (k * OW.OSZ) (OW.slot_v pool k) (ObjCopy.cpa_facts (ObjOrigin.origin_facts 6 (Vptr bc Ptrofs.zero) pv)) ->
  SurfXf.fr (LidStep.Rd pool oo (k * OW.OSZ)) ms m' -> In (x, y, z) OW.cannon_lid_xyz -> OW.can_pos m' pool (k * OW.OSZ) x y z -> fresh_can pool m' k bc.
Proof.
  intros pool ms m' k oo bc pv x y z Hk D Fa Fr I P.
  assert (K : forall ch d v, 0 <= d -> d + size_chunk ch <= 160 \/ (172 <= d /\ d + size_chunk ch <= 324) \/ (328 <= d /\ d + size_chunk ch <= 608) ->
    In (ch, d, ObjCreate.SC v) (ObjCopy.cpa_facts (ObjOrigin.origin_facts 6 (Vptr bc Ptrofs.zero) pv)) -> Mem.load ch m' pool (k * OW.OSZ + d) = Some v).
  { intros ch d v D0 D1 In0. apply Fa in In0. cbn [ObjCreate.ival] in In0. apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fr In0). intros i Hi Q.
    unfold LidStep.Rd, SurfXf.rng in Q. lia. }
  pose proof (SpawnRow.sc_cells 6 (Vptr bc Ptrofs.zero) pv) as (C1 & C2 & C3 & _). destruct (new_cells (Vptr bc Ptrofs.zero) pv) as (N1 & N2 & N3 & N4 & N5).
  constructor.
  - refine (K _ _ _ _ _ C1); [ unfold OW.O_CMD; lia | unfold OW.O_CMD; cbn [size_chunk]; lia ].
  - refine (K _ _ _ _ _ C2); [ unfold OW.O_SIDX; lia | unfold OW.O_SIDX; cbn [size_chunk]; lia ].
  - refine (K _ _ _ _ _ C3); [ unfold OW.O_BHV; lia | unfold OW.O_BHV; cbn [size_chunk]; lia ].
  - refine (K _ _ _ _ _ N5); [ lia | cbn [size_chunk]; lia ].
  - refine (K _ _ _ _ _ N1); [ lia | cbn [size_chunk]; lia ].
  - exists (Int.repr 257). split; [ refine (K _ _ _ _ _ (new_act _ _)); [ unfold OW.O_FLAGS; lia | unfold OW.O_FLAGS; cbn [size_chunk]; lia ] | vm_compute; reflexivity ].
  - split; [ | split ]; [ refine (K _ _ _ _ _ N2) | refine (K _ _ _ _ _ N3) | refine (K _ _ _ _ _ N4) ]; first [ lia | cbn [size_chunk]; lia ].
  - exists x, y, z. exact (conj I P).
Qed.
