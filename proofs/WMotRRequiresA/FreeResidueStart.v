(* spine-root: GOAL-2 coverage -- the rest of the capstone's start premise under a change of the free object slots' old data (FreeResidue). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update mario interaction platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal SpawnInit.
From SM64.Proofs Require Import ActionValueFrame.
From SM64.Proofs Require Import HeightInvariant FrameSplit Generic.ClosedMem NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FfWorld RenderKeep ClearKeep.
From SM64.Proofs.WMotRRequiresA Require Import PoolData.
From SM64.Proofs.WMotRRequiresA Require RegRange AnimWorld AnimKeep PollKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FreeResidue PlatformKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module FR := FreeResidue.

Section START.
Variable lp : Clight.program.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop) (pool : block).
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
Hypothesis Hpool : Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool.
Variables m m' : mem.
Hypothesis Off : forall b ch z, b <> pool -> Mem.load ch m' b z = Mem.load ch m b z.

Lemma ne_pool : forall id b, Genv.find_symbol (lp_ge lp) id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false -> b <> pool.
Proof.
  intros id b Hs N. eapply (Genv.global_addresses_distinct (lp_ge lp)); [ | exact Hs | exact Hpool ]. apply Pos.eqb_neq. exact N.
Qed.

Lemma knock_ne : forall gid, mem_id gid knockback_table_ids = true -> Pos.eqb gid object_list_processor._gObjectPool = false.
Proof.
  intros gid H. destruct (Pos.eqb gid object_list_processor._gObjectPool) eqn:E; [ | reflexivity ].
  apply Pos.eqb_eq in E. subst gid. vm_compute in H. discriminate H.
Qed.

(* the residue's pointers: a pointer read from the pool names a SafeB block (R7) *)
Theorem mwf_residue :
  (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
  (forall ofs b o, SafeB pool -> Mem.load Mptr m' pool (Ptrofs.unsigned ofs) = Some (Vptr b o) -> SafeB b) ->
  MWF_real lp bm bc oc0 SafeB m -> MWF_real lp bm bc oc0 SafeB m'.
Proof.
  intros V P M. assert (Nbm : bm <> pool) by exact (ne_pool _ bm Hbm eq_refl).
  assert (Nbc : bc <> bm)
    by (eapply (Genv.global_addresses_distinct (lp_ge lp)); [ | exact Hbc | exact Hbm ]; apply Pos.eqb_neq; reflexivity).
  apply (MWF_real_transfer lp bm bc oc0 SafeB Nbc m m' V); [ | | | | exact M ].
  - pose proof (mwf_real_inp lp bm bc oc0 SafeB m M) as I. unfold AGates.input_a_clear in *. intros v L. rewrite (Off bm _ _ Nbm) in L. exact (I v L).
  - intros ch b ofs v H L. rewrite Off in L; [ exact L | ].
    destruct H as [(-> & _) | [-> | [H | [H | [H | [(gid & Hg & H) | H]]]]]];
      [ exact Nbm | exact (ne_pool _ _ Hbc eq_refl) | exact (ne_pool _ _ H eq_refl) .. | exact (ne_pool _ _ H (knock_ne gid Hg)) | exact (ne_pool _ _ H eq_refl) ].
  - intros b ofs b' o' Sb L. destruct (eq_block b pool) as [-> | N]; [ exact (P _ _ _ Sb L) | ].
    cbn [Mem.loadv] in L. rewrite (Off b _ _ N) in L. exact (mwf_real_chase_step lp bm bc oc0 SafeB m b ofs b' o' M Sb L).
  - apply (mwf_real_aud_keep lp bm bc oc0 SafeB m m' M). intros ch b z (g & Hg & Hs) _. apply Off. apply (ne_pool g b Hs).
    destruct (Pos.eqb g object_list_processor._gObjectPool) eqn:E; [ | reflexivity ]. apply Pos.eqb_eq in E. subst g.
    assert (X : existsb (Pos.eqb object_list_processor._gObjectPool) maud_ids = true)
      by (apply existsb_exists; eexists; split; [ exact Hg | apply Pos.eqb_refl ]).
    vm_compute in X. discriminate X.
Qed.

(* gMarioPlatform is NULL at a real entry (spawn_objects_from_info, US: clear_mario_platform), or names a listed slot *)
Theorem plat_residue : forall rs, FR.residue pool rs m m' ->
  (forall bp k, Genv.find_symbol (lp_ge lp) platform_displacement._gMarioPlatform = Some bp -> 0 <= k < OW.NSLOT ->
     Mem.load Mint32 m bp 0 = Some (OW.slot_v pool k) -> In k (concat rs)) ->
  PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m'.
Proof.
  intros rs R Q H bp v Hs L. rewrite (Off bp _ _ (ne_pool _ bp Hs eq_refl)) in L.
  destruct (H bp v Hs L) as [Z | (pb & po & -> & Hpb & Hk & X)]; [ left; exact Z | right ].
  exists pb, po. split; [ reflexivity | split; [ exact Hpb | split; [ | exact X ] ] ].
  assert (pb = pool) as -> by (rewrite Hpool in Hpb; injection Hpb as <-; reflexivity).
  destruct X as (j & Hj & Ej). change 240 with OW.NSLOT in Hj. change 608 with OW.OSZ in Ej.
  assert (Ep : po = Ptrofs.repr (j * OW.OSZ)) by (rewrite <- Ej, Ptrofs.repr_unsigned; reflexivity).
  assert (Hl : In j (concat rs)) by (apply (Q bp j Hs Hj); rewrite L; f_equal; unfold OW.slot_v; rewrite Ep; reflexivity).
  intros k Hin. rewrite <- (Hk k Hin). cbn [Mem.loadv].
  assert (B : 136 + 4 * k = 276 \/ 136 + 4 * k = 280 \/ 136 + 4 * k = 284) by (cbn [In] in Hin; lia).
  assert (Bj : 0 <= j * OW.OSZ + (136 + 4 * k) <= Ptrofs.max_unsigned)
    by (change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (E : Ptrofs.unsigned (Ptrofs.add po (Ptrofs.repr (136 + 4 * k))) = j * OW.OSZ + (136 + 4 * k)).
  { unfold Ptrofs.add. rewrite Ej, (Ptrofs.unsigned_repr (136 + 4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
    apply Ptrofs.unsigned_repr. exact Bj. }
  rewrite E. apply (FR.re_list _ _ _ _ R j Hl); cbn [size_chunk]; unfold OW.OSZ; lia.
Qed.
End START.

(* ---- ONE STORE OF OLD DATA ---- *)
(* a cell of an object slot that no list holds, past the header, activeFlags apart *)
Definition free_cell (rs : list (list Z)) (ch : memory_chunk) (k off : Z) : Prop :=
  0 <= k < OW.NSLOT /\ ~ In k (concat rs) /\ 104 <= off /\ off + size_chunk ch <= OW.OSZ
  /\ (off + size_chunk ch <= OW.O_FLAGS \/ OW.O_FLAGS + 2 <= off).
(* a block the program names, or one that a named global points into (the main pool: gStaticSurfacePartition's nodes) *)
Definition named (ge : genv) (m : mem) (b : block) : Prop := exists id bg, Genv.find_symbol ge id = Some bg
  /\ (b = bg \/ exists z o, Mem.load Mint32 m bg z = Some (Vptr b o)).
Definition old_val (ge : genv) (SafeB : block -> Prop) (m : mem) (v : val) : Prop :=
  forall b o, v = Vptr b o -> SafeB b /\ named ge m b.

(* gMarioPlatform is NULL: clear_mario_platform, called by the entry *)
Definition plat_null (ge : genv) (m : mem) : Prop :=
  forall bp, Genv.find_symbol ge platform_displacement._gMarioPlatform = Some bp -> Mem.load Mint32 m bp 0 = Some (Vint Int.zero).

Section STORE.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop) (pool : block).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hpool : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Variables (rs : list (list Z)) (m m2 : mem) (ch0 : memory_chunk) (k0 off0 : Z) (v0 : val).
Hypothesis FC : free_cell rs ch0 k0 off0.
Hypothesis OV : old_val G SafeB m v0.
Hypothesis St : Mem.store ch0 m pool (k0 * OW.OSZ + off0) v0 = Some m2.
Hypothesis Rng : forall k, In k (concat rs) -> 0 <= k < OW.NSLOT.

Lemma s_off : forall b ch z, b <> pool -> Mem.load ch m2 b z = Mem.load ch m b z.
Proof. intros b ch z N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N. Qed.
Lemma s_res : FR.residue pool rs m m2.
Proof.
  destruct FC as (K & NI & O1 & O2 & O3). unfold OW.OSZ, OW.NSLOT, OW.O_FLAGS in *. pose proof (size_chunk_pos ch0) as Z0. constructor.
  - exact s_off.
  - intros k Hk ch off A B. apply (Mem.load_store_other _ _ _ _ _ _ St). right. unfold OW.OSZ in *.
    assert (k <> k0) by (intros ->; exact (NI Hk)). lia.
  - intros k ch off Hk A B. apply (Mem.load_store_other _ _ _ _ _ _ St). right. unfold OW.OSZ in *. pose proof (size_chunk_pos ch).
    destruct (Z.lt_total k k0) as [L | [-> | L]]; lia.
  - intros k Hk. apply (Mem.load_store_other _ _ _ _ _ _ St). right. unfold OW.OSZ, OW.O_FLAGS in *. cbn [size_chunk].
    destruct (Z.lt_total k k0) as [L | [-> | L]]; lia.
Qed.
Lemma s_list : forall k, In k (concat rs) -> forall ch z, k * OW.OSZ <= z -> z + size_chunk ch <= k * OW.OSZ + OW.OSZ ->
  Mem.load ch m2 pool z = Mem.load ch m pool z.
Proof.
  intros k Hk ch z A B. replace z with (k * OW.OSZ + (z - k * OW.OSZ)) by lia. apply (FR.re_list _ _ _ _ s_res k Hk); lia.
Qed.
Lemma s_un : forall k, In k (concat rs) -> Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ.
Proof. intros k Hk. pose proof (Rng k Hk). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. unfold OW.OSZ, OW.NSLOT in *. lia. Qed.
Lemma s_nb : Ple (Mem.nextblock m) (Mem.nextblock m2).
Proof. rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl. Qed.
Lemma s_perm : forall b o k p, Plt b (Mem.nextblock m) -> Mem.perm m b o k p -> Mem.perm m2 b o k p.
Proof. intros b o k p _ Hp. exact (Mem.perm_store_1 _ _ _ _ _ _ St _ _ _ _ Hp). Qed.
Lemma s_bm : bm <> pool.
Proof. exact (ne_pool lp pool Hpool _ bm Hbm eq_refl). Qed.

Lemma s_mwf : MWF_real lp bm bc oc0 SafeB m -> MWF_real lp bm bc oc0 SafeB m2.
Proof.
  intros M. apply (mwf_residue lp bm bc oc0 SafeB pool Hbm Hbc Hpool m m2 s_off (fun b => Mem.store_valid_block_1 _ _ _ _ _ _ St b)); [ | exact M ].
  intros z b o Sb L. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St L) as [(E & _) | D].
  - exact (proj1 (OV b o E)).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ St) in L by exact D. exact (mwf_real_chase_step lp bm bc oc0 SafeB m pool z b o M Sb L).
Qed.

Section PHI.
Hypothesis Hf : ffw G bm m.
Hypothesis Tie : OW.tie_ok G pool bm m rs.
Variable km : Z.
Hypothesis Hkm : In km (concat rs).
Hypothesis Lkm : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (OW.slot_v pool km).
Hypothesis Coll : forall i v, 0 <= i < 4 -> OW.coll_in pool m km i -> Mem.load Mint32 m pool (km * OW.OSZ + OW.O_COLLS + 4 * i) = Some v ->
  v = Vnullptr \/ exists j, In j (concat rs) /\ v = OW.slot_v pool j.

Lemma s_mo : forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> mb = pool /\ Ptrofs.unsigned mo = km * OW.OSZ.
Proof. intros mb mo L. rewrite Lkm in L. injection L as <- <-. exact (conj eq_refl (s_un km Hkm)). Qed.
(* a load inside Mario's object *)
Lemma s_ml : forall mb mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> forall ch z,
  Ptrofs.unsigned mo <= z -> z + size_chunk ch <= Ptrofs.unsigned mo + OW.OSZ -> Mem.load ch m2 mb z = Mem.load ch m mb z.
Proof. intros mb mo L ch z A B. destruct (s_mo mb mo L) as (-> & E). rewrite E in *. exact (s_list km Hkm ch z A B). Qed.

Ltac rng := unfold MARIOOBJ_OFF, NUMCOLL_OFF, COLL_OFF, O_INTERACT_STATUS, O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, POLEPOS_OFF,
  FFW_COLL, FFW_THROW, FFW_HH, FFW_HD, OW.OSZ, RAW_OFF in *; cbn [size_chunk]; lia.

Lemma s_hi : forall R, height_invariant bm R m -> height_invariant bm R m2.
Proof.
  intros R (A & c & (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8) & Hb). pose proof s_bm as N.
  split; [ intros v L; rewrite s_off in L by exact N; exact (A v L) | ]. exists c. split; [ | exact Hb ].
  unfold read_cells. rewrite !s_off by exact N. repeat (split; [ assumption | ]).
  exists bo, oo. split; [ exact H7 | ]. rewrite (s_ml bo oo H7); [ exact H8 | unfold OFS_GFXY; rng .. ].
Qed.
Lemma s_ww : wmotr_world bm m -> wmotr_world bm m2.
Proof.
  intros (W1 & W2 & W3 & W4 & W5 & W6 & (mb & mo & s & n & L1 & L2 & L3 & L4 & L5 & L6)). pose proof s_bm as N.
  destruct Hf as (_ & (d & F) & _). split; [ exact I | split; [ exact I | ] ].
  split; [ | split; [ | split; [ | split ] ] ]; try (rewrite s_off by exact N; assumption).
  - intros v L. rewrite s_off in L by exact N. destruct (W3 v L) as [Z | (x & o & t & -> & Hl & Hin)]; [ left; exact Z | right ].
    exists x, o, t. split; [ reflexivity | split; [ | exact Hin ] ]. rewrite s_off; [ exact Hl | ].
    change FLOOR_OFF with FFW_FLOOR in L. pose proof (ff_Spl _ _ _ _ F x o L) as P. pose proof (Genv.genv_symb_range _ _ Hpool) as Q.
    unfold Plt, Ple in *. lia.
  - pose proof (s_ml mb mo L1) as K. exists mb, mo, s, n. rewrite s_off by exact N. rewrite !K by rng.
    refine (conj L1 (conj L2 (conj L3 (conj L4 (conj L5 _))))). intros i v Hi L. rewrite K in L by rng.
    destruct (L6 i v Hi L) as (x & o & t & -> & Hl & Hin & Hp & Hcn). destruct (s_mo mb mo L1) as (-> & Emo). rewrite Emo in *.
    destruct (Coll i (Vptr x o)) as [Z | (j & Hj & Ej)]; [ lia | exists n; exact (conj L4 (proj2 Hi)) | exact L | discriminate Z | ].
    injection Ej as -> ->. pose proof (s_un j Hj) as Uj. exists pool, (Ptrofs.repr (j * OW.OSZ)), t. rewrite Uj in *.
    assert (Kj : forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> Mem.load ch m2 pool (j * OW.OSZ + off) = Mem.load ch m pool (j * OW.OSZ + off))
      by (intros; apply (s_list j Hj); lia).
    split; [ reflexivity | split; [ rewrite Kj by rng; exact Hl | split; [ exact Hin | split ] ] ].
    + intros Ht. destruct (Hp Ht) as (base & top & Hb & K1 & K2 & K3). exists base, top. rewrite !Kj by rng. tauto.
    + intros Ht. destruct (Hcn Ht) as (y & Hy & K1). exists y. rewrite Kj by rng. tauto.
Qed.
Lemma s_ma : mobj_apart bm m -> mobj_apart bm m2.
Proof.
  intros A mb mo L. rewrite s_off in L by exact s_bm. destruct (A mb mo L) as (A1 & A2 & A3). split; [ exact A1 | split ].
  - intros off sb so Hoff L2. rewrite s_off in L2 by exact s_bm. exact (A2 off sb so Hoff L2).
  - intros j cb co Hj L2. rewrite (s_ml mb mo L) in L2 by rng. exact (A3 j cb co Hj L2).
Qed.
Lemma s_uo : used_ok bm m -> used_ok bm m2.
Proof.
  intros U a La. rewrite s_off in La by exact s_bm.
  assert (E : In (Int.unsigned a) used_acts -> exists k, In k (concat rs) /\ Mem.load Mint32 m bm USED_OFF = Some (OW.slot_v pool k))
    by (intros Ha; destruct (proj2 Tie a La Ha) as (k & _ & Lu & _ & Ik & _); exists k; exact (conj Ik Lu)).
  assert (Q : In (Int.unsigned a) used_acts -> used_ok bm m2).
  { intros Ha. destruct (E Ha) as (k & Ik & Lu). revert U. apply used_ok_keep.
    - intros o ch _. exact (s_off bm ch o s_bm).
    - intros ub uo L _ z Hz. rewrite Lu in L. injection L as <- <-. rewrite (s_un k Ik). apply (s_list k Ik); destruct Hz as [-> | [-> | ->]]; rng.
    - intros mb mo L. apply (s_ml mb mo L); rng.
    - intros mb mo L i Hi. apply (s_ml mb mo L); rng. }
  assert (La2 : Mem.load Mint32 m2 bm 12 = Some (Vint a)) by (rewrite s_off by exact s_bm; exact La).
  split; intros Ha.
  - exact (proj1 (Q (or_intror Ha) a La2) Ha).
  - exact (proj2 (Q (or_introl (eq_sym Ha)) a La2) Ha).
Qed.
Lemma s_lw : lvl_w G m -> lvl_w G m2.
Proof.
  intros LW. apply (lvl_w_unch G m m2); [ | | exact LW ].
  - intros b ch z Hb. apply s_off. exact (lvl_rd_not_sym G m b _ pool LW (or_introl Hb) Hpool ltac:(vm_compute; reflexivity)).
  - intros ab Hs z _. apply s_off. exact (ne_pool lp pool Hpool _ ab Hs eq_refl).
Qed.

Section FF.
Variable d : ffw_wit.
Hypothesis F : ffw_facts G bm m d.
Lemma s_bo : fw_bo d = pool.
Proof. pose proof (ff_Spool _ _ _ _ F) as E. rewrite Hpool in E. injection E as <-. reflexivity. Qed.
Lemma s_keepR : RegRange.keepR (ff_rl_of bm d) m m2.
Proof. intros ch b z _ Nr. apply s_off. rewrite <- s_bo. exact (ffw_roff_bo bm d _ _ _ Nr). Qed.
(* closed_by: the value's pointer names a mapped block *)
Lemma s_closed : closed_by (fw_gp d) m2.
Proof.
  pose proof (ff_HC _ _ _ _ F) as C. pose proof (ff_HS _ _ _ _ F) as HS.
  refine (store_mapped_closed (fw_gp d) m ch0 pool _ v0 m2 C (flat_bg _ m pool C (HS _ _ Hpool)) _ St).
  destruct v0 as [| | | | | b o]; try constructor. destruct (proj2 (OV b o eq_refl)) as (id & bg & Sg & D).
  assert (M : fw_gp d b <> None).
  { destruct D as [-> | (z & o' & L)]; [ exact (HS id bg Sg) | ]. pose proof (flat_bg _ m bg C (HS id bg Sg)) as Eg.
    destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ (proj2 C) L Eg) as (v' & _ & J). inversion J; subst. congruence. }
  econstructor; [ exact (flat_bg _ m b C M) | rewrite Ptrofs.add_zero; reflexivity ].
Qed.
Lemma s_facts : ffw_facts G bm m2 d.
Proof.
  pose proof (Wff_keep2 G m m2 _ s_nb s_perm s_keepR _ _ (fun b H => H) (ff_W _ _ _ _ F)) as W2'.
  pose proof (wptr_keep_rl G bm m m2 d F (proj1 Hf) s_keepR) as WK. pose proof s_closed as HC2'. pose proof s_nb as Hnb'. pose proof s_bm as N.
  assert (SL2 : floor_slot G bm m2) by exact (floor_slot_next G bm m m2 WK (slot_next_kept G bm m m2 (ff_Slot _ _ _ _ F) (s_off bm _ _ N))).
  assert (AC2 : area_cur G bm m2) by exact (area_cur_next G bm m m2 WK (s_off bm _ _ N) (ff_Acur _ _ _ _ F)).
  assert (Nab : fw_ab d <> pool) by exact (ne_pool lp pool Hpool _ _ (ff_S5 _ _ _ _ F) eq_refl).
  pose proof (s_ml _ _ (ff_Lo _ _ _ _ F)) as K. pose proof F as F0. destruct F0.
  constructor;
    first [ assumption | exact SL2 | exact AC2 | exact HC2' | exact W2'
          | (eapply wfl_mono; [ exact Hnb' | eassumption ])
          | apply (wblk_mono _ _ _ _ _ Hnb'); assumption
          | rewrite (s_off bm) by exact N; assumption
          | rewrite (s_off (fw_ab d)) by exact Nab; assumption
          | rewrite !K by rng; assumption
          | let sb := fresh "sb" in let so := fresh "so" in let Hl := fresh "Hl" in
            intros sb so Hl; rewrite (s_off bm) in Hl by exact N;
            match goal with H : forall sb' so', Mem.load _ m _ _ = _ -> _ |- _ => exact (H _ _ Hl) end
          | let j := fresh "j" in let cb := fresh "cb" in let co := fresh "co" in let Hj := fresh "Hj" in let Hl := fresh "Hl" in
            intros j cb co Hj Hl; rewrite K in Hl by rng;
            match goal with H : forall j' cb' co', 0 <= j' < 4 -> _ -> _ |- _ => exact (H j cb co Hj Hl) end ].
Qed.
End FF.
Lemma s_ffw : ffw G bm m2.
Proof.
  destruct Hf as (Hgn & (d & F) & FD). split; [ exact (Ple_trans _ _ _ Hgn s_nb) | split; [ exists d; exact (s_facts d F) | ] ].
  exact (floor_data_keep2 G m m2 _ s_nb s_perm (s_keepR d F) _ (ff_W _ _ _ _ F) (wptr_keep_rl G bm m m2 d F Hgn (s_keepR d F)) FD).
Qed.
Lemma s_aw : AnimWorld.anim_w G bm m -> AnimWorld.anim_w G bm m2.
Proof.
  intros AW. pose proof Hf as (_ & (d & F) & _). pose proof s_bm as N.
  assert (Nab : fw_ab d <> pool) by exact (ne_pool lp pool Hpool _ _ (ff_S5 _ _ _ _ F) eq_refl).
  apply (AnimKeep.anim_w_keep G bm m m2 d F AW s_nb s_perm (s_keepR d F)); try (apply s_off; assumption).
  right. split; [ apply s_off; exact N | split; [ exact (s_off _ _ _ Nab) | split ] ].
  - intros o ch H. apply (s_ml _ _ (ff_Lo _ _ _ _ F)); cbn in H; repeat (destruct H as [H | H]; [ injection H as <- <-; rng | ]); destruct H.
  - intros k rel ch v _ _. apply s_off. rewrite <- (s_bo d F). exact (ff_D3 _ _ _ _ F).
Qed.
Theorem s_phiw : phiw lp bm m -> phiw lp bm m2.
Proof.
  intros (Hh & Hw & Hmo & _ & Hu & Haw & Hl).
  exact (conj (s_hi _ Hh) (conj (s_ww Hw) (conj (s_ma Hmo) (conj s_ffw (conj (s_uo Hu) (conj (s_aw Haw) (s_lw Hl))))))).
Qed.
End PHI.
End STORE.

(* the ring lists of m, and the start premise with obj_refs beside it *)
Definition start_refs (lp : Clight.program) (bm : block) (MWF : mem -> Prop) (m : mem) : Prop :=
  mem_ok_lp bm MWF m /\ phiw lp bm m /\ PlatformKeep.plat_still lp m /\ OW.obj_w (lp_ge lp) bm m /\ FR.obj_refs (lp_ge lp) m
  /\ plat_null (lp_ge lp) m.

Theorem residue_keep : forall lp bm bc oc0 SafeB pool la rs m m2 ch k off v,
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm -> Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc ->
  Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol (lp_ge lp) object_list_processor._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> free_cell rs ch k off -> old_val (lp_ge lp) SafeB m v ->
  Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 ->
  start_refs lp bm (MWF_real lp bm bc oc0 SafeB) m -> start_refs lp bm (MWF_real lp bm bc oc0 SafeB) m2.
Proof.
  intros lp bm bc oc0 SafeB pool la rs m m2 ch k off v Hbm Hbc Hp Hl Cr FC OV St ((Hv & Hsat & HM) & Hphi & Hst & How & Hr & Hn).
  pose proof (FR.rings_rng m pool la rs Cr) as Rng. pose proof (s_res pool rs m m2 ch k off v FC St) as R. pose proof (s_bm lp bm pool Hbm Hp) as Nb.
  assert (OR : FR.obj_residue (lp_ge lp) m m2).
  { intros p' la' rs' S1 S2 C'. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Cr in C'. injection C' as <-. exact R. }
  destruct (FR.obj_w_residue (lp_ge lp) bm m m2) as (How2 & Hr2); [ intros p' S1; rewrite Hp in S1; injection S1 as <-; exact Nb | exact Hr | exact OR | exact How | ].
  split; [ split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Hv) | split; [ | exact (s_mwf lp bm bc oc0 SafeB pool Hbm Hbc Hp m m2 ch k off v OV St HM) ] ] | ].
  { intros a La. cbn [Mem.loadv] in *. rewrite (s_off pool m m2 ch k off v St bm _ _ Nb) in La. exact (Hsat a La). }
  split; [ | split; [ | split; [ exact How2 | split; [ exact Hr2 | ] ] ] ].
  - destruct How as (p' & la' & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Cr'. rewrite Cr in Cr'. injection Cr' as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hk & Lg & Lb & _). apply FR.in_nth_concat in Hk.
    apply (s_phiw lp bm SafeB pool Hbm Hp rs m m2 ch k off v FC OV St Rng (proj1 (proj2 (proj2 (proj2 Hphi)))) (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) km Hk Lb); [ | exact Hphi ].
    intros i w Hi Ci L. destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km (Rng km Hk) Lg i Hi) as (w' & L' & [Z | (j & Hj & Ej)]); rewrite L in L'; injection L' as <-;
      [ left; exact Z | right; exists j; split; [ | exact Ej ] ]. subst w.
    exact (FR.rf_mario _ _ _ _ _ (Hr pool la gmo rs Hp Hl S5 Cr) km i j (Rng km Hk) Lg Hi Ci Hj L).
  - apply (plat_residue lp pool Hp m m2 (s_off pool m m2 ch k off v St) rs R); [ | exact Hst ].
    intros bp j Sb _ L. rewrite (Hn bp Sb) in L. discriminate L.
  - intros bp Sb. rewrite (s_off pool m m2 ch k off v St bp _ _ (ne_pool lp pool Hp _ bp Sb eq_refl)). exact (Hn bp Sb).
Qed.
