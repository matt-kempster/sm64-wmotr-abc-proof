(* ======================================================================= *)
(* PoleHold.v -- the pole's update: the relation is made again after a push. *)
(*   frB, frB_back   the push changes gMarioStates' block only, both ways    *)
(*   pp       a load kept from m0 to m is kept from (m0 pushed) to (m        *)
(*            pushed), but for one that straddles his x or z (OtherKeep.xz_ok) *)
(*   push_on     the two stores can be made on m0 too (ScriptHold.PBK)       *)
(*   cst_push    CST from m0 to m gives CST from (m0 pushed) to (m pushed)   *)
(*   pole_run    the whole update: from g, m0 or m0 pushed while Mario's     *)
(*               object is neither beside the buddy nor at the entry, to m'  *)
(*               ScriptHold.CONC holds                                       *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera area surface_load level_update.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FpuValue WMotRWorld RenderAnim ObjLoop BhvStep FpuFloor LinkWalk PoleNative.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA Require LidUpd SurfSame SpawnWalk CoinHold ListRel PoleNat ScriptHold.
Import ListNotations.
Local Open Scope Z_scope.
Module CH := CoinHold.
Module SCH := ScriptHold.
Module LU := LidUpd.
Set Default Timeout 25.

(* the check (ScriptEntry.pole_chk) *)
Lemma chk_pole : SCH.scr_tab BhvVM.vm_tab ObjWorld.POLES = true /\ SCH.scr_oth ObjWorld.POLES = true.
Proof. vm_compute. split; reflexivity. Qed.

Section POLE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la fl gol bco bcc bm PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Variable bpg : block.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (k0 k2 : Z) (rs : list (list Z)).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation S0 := ObjWorld.POLES.
Notation push2 := (PoleNative.push2 bm).
Notation oo := (k0 * OSZ).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Definition B : reg := fun b _ => b = bm.

Lemma frB : forall a c, push2 a c -> fr B a c /\ Mem.nextblock c = Mem.nextblock a.
Proof.
  intros a c (x & z & m1 & S1 & S2). split.
  - apply (fr_trans _ a m1); [ apply (fr_store _ _ _ _ _ _ _ S1) | apply (fr_store _ _ _ _ _ _ _ S2) ]; intros q _; reflexivity.
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ S2). exact (Mem.nextblock_store _ _ _ _ _ _ S1).
Qed.
Lemma frB_back : forall a c, push2 a c -> fr B c a.
Proof.
  intros a c P. destruct (frB a c P) as ((_ & U) & N). split; [ rewrite N; apply Ple_refl | ]. constructor.
  - rewrite N. apply Ple_refl.
  - intros b o k p (V & Nb) V1. assert (V0 : Mem.valid_block a b) by (unfold Mem.valid_block in *; rewrite <- N; exact V).
    symmetry. exact (Mem.unchanged_on_perm _ _ _ U b o k p (conj V0 Nb) V0).
  - intros b o (V & Nb) R. assert (V0 : Mem.valid_block a b) by (unfold Mem.valid_block in *; rewrite <- N; exact V).
    symmetry. apply (Mem.unchanged_on_contents _ _ _ U b o (conj V0 Nb)). exact (proj2 (Mem.unchanged_on_perm _ _ _ U b o Cur Readable (conj V0 Nb) V0) R).
Qed.
Lemma pp : forall x z a a1 a2 m m1 m2 ch b q v,
  Mem.store Mfloat32 a bm 60 (Vsingle x) = Some a1 -> Mem.store Mfloat32 a1 bm 68 (Vsingle z) = Some a2 ->
  Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1 -> Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m2 ->
  xz_ok lp ch b q -> (Mem.load ch a b q = Some v -> Mem.load ch m b q = Some v) -> Mem.load ch a2 b q = Some v -> Mem.load ch m2 b q = Some v.
Proof.
  intros x z a a1 a2 m m1 m2 ch b q v A1 A2 M1 M2 X K L. pose proof (size_chunk_pos ch) as Sz.
  assert (D : b <> bm \/ b = bm) by (destruct (peq b bm); auto).
  assert (Off : (b <> bm \/ (q + size_chunk ch <= 60 \/ 72 <= q \/ (64 <= q /\ q + size_chunk ch <= 68))) -> Mem.load ch m2 b q = Some v).
  { intros O. assert (O1 : b <> bm \/ q + size_chunk ch <= 60 \/ 60 + size_chunk Mfloat32 <= q) by (cbn [size_chunk]; destruct O as [O | O]; [ left; exact O | right; lia ]).
    assert (O2 : b <> bm \/ q + size_chunk ch <= 68 \/ 68 + size_chunk Mfloat32 <= q) by (cbn [size_chunk]; destruct O as [O | O]; [ left; exact O | right; lia ]).
    rewrite (Mem.load_store_other _ _ _ _ _ _ M2 _ _ _ O2), (Mem.load_store_other _ _ _ _ _ _ M1 _ _ _ O1). apply K.
    rewrite (Mem.load_store_other _ _ _ _ _ _ A2 _ _ _ O2), (Mem.load_store_other _ _ _ _ _ _ A1 _ _ _ O1) in L. exact L. }
  destruct D as [D | ->]; [ exact (Off (or_introl D)) | ].
  destruct (X Hbm) as [O | [O | [O | (-> & [-> | ->])]]]; [ apply Off; right; lia | apply Off; right; lia | apply Off; right; lia | | ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ A2) in L by (right; left; cbn [size_chunk]; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ A1) in L.
    rewrite (Mem.load_store_other _ _ _ _ _ _ M2) by (right; left; cbn [size_chunk]; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ M1). exact L.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ A2) in L. rewrite (Mem.load_store_same _ _ _ _ _ _ M2). exact L.
Qed.
(* the two stores, made on the older memory *)
Lemma push_on : forall a m x z m1 m2, SCH.PBK lp a m -> Mem.valid_block a bm ->
  Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1 -> Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m2 ->
  exists a1 a2, Mem.store Mfloat32 a bm 60 (Vsingle x) = Some a1 /\ Mem.store Mfloat32 a1 bm 68 (Vsingle z) = Some a2.
Proof.
  intros a m x z m1 m2 K V M1 M2. destruct (K bm Hbm V) as (_ & P).
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ M1) as (R1 & Al1). destruct (Mem.store_valid_access_3 _ _ _ _ _ _ M2) as (R2 & Al2).
  destruct (Mem.valid_access_store a Mfloat32 bm 60 (Vsingle x)) as (a1 & A1); [ split; [ intros o Ho; exact (P o (R1 o Ho)) | exact Al1 ] | ].
  destruct (Mem.valid_access_store a1 Mfloat32 bm 68 (Vsingle z)) as (a2 & A2).
  { split; [ | exact Al2 ]. intros o Ho. apply (Mem.perm_store_1 _ _ _ _ _ _ A1). apply P. exact (Mem.perm_store_2 _ _ _ _ _ _ M1 _ _ _ _ (R2 o Ho)). }
  exists a1, a2. exact (conj A1 A2).
Qed.
(* ---- the relation, made again after the push ---- *)
Notation CSTb := (@SCH.CST 12%nat lp pool la fl gol bco PB no so S0 k0 rs).
Notation KS := (LU.KDg pool k0 (fun d => 460 <= d < 500)).
Lemma ldo : forall a c, push2 a c -> forall ch b q, b <> bm -> Mem.load ch c b q = Mem.load ch a b q.
Proof.
  intros a c (x & z & m1 & S1 & S2) ch b q N. rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (left; exact N). exact (Mem.load_store_other _ _ _ _ _ _ S1 _ _ _ (or_introl N)).
Qed.
Lemma nbm : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id level_update._gMarioStates = false -> b <> bm.
Proof. intros id b S N ->. pose proof (Genv.genv_vars_inj G _ _ S Hbm) as E. subst id. rewrite Pos.eqb_refl in N. discriminate N. Qed.
Lemma npl : pool <> bm. Proof. exact (nbm _ _ Hp eq_refl). Qed.
Lemma nla : la <> bm. Proof. exact (nbm _ _ Hl eq_refl). Qed.
Lemma ring_p : forall a c, push2 a c -> forall r, rings a pool la = Some r -> rings c pool la = Some r.
Proof.
  intros a c P r R. refine (ObjAlloc.rings_keep pool la (fun b _ => b <> bm) _ _ a c r _ _ R).
  - intros _ _ _ _. exact npl.
  - intros _. exact nla.
  - intros E. revert E. ne Hp Hl.
  - refine (Mem.unchanged_on_implies _ _ _ _ (proj2 (proj1 (frB a c P))) _). intros b q N V. exact (conj V N).
Qed.
Lemma ring_b : forall a c, push2 a c -> forall r, rings c pool la = Some r -> rings a pool la = Some r.
Proof.
  intros a c P r R. refine (ObjAlloc.rings_keep pool la (fun b _ => b <> bm) _ _ c a r _ _ R).
  - intros _ _ _ _. exact npl.
  - intros _. exact nla.
  - intros E. revert E. ne Hp Hl.
  - refine (Mem.unchanged_on_implies _ _ _ _ (proj2 (frB_back a c P)) _). intros b q N V. exact (conj V N).
Qed.
Lemma bset_nm : forallb (fun g => negb (Pos.eqb g level_update._gMarioStates)) (OLP._gMarioObject :: LinkWalk.bset ++ SurfObj.ldr ++ map BhvVM.v_s BhvVM.vm_tab ++ BH3) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nmi : forall g b, In g (OLP._gMarioObject :: LinkWalk.bset ++ SurfObj.ldr ++ map BhvVM.v_s BhvVM.vm_tab ++ BH3) -> Genv.find_symbol G g = Some b -> b <> bm.
Proof. intros g b I S. apply (nbm g b S). apply negb_true_iff. exact (proj1 (forallb_forall _ _) bset_nm g I). Qed.
Lemma lsr_p : forall a c, (forall r, rings a pool la = Some r -> rings c pool la = Some r) -> (forall ch b q, b <> bm -> Mem.load ch c b q = Mem.load ch a b q) -> ListRel.LSR G k0 a c.
Proof.
  intros a c R L. apply (ListRel.lsr_keep G k0 pool la Hp Hl a c R).
  - intros g b v Ig S H. rewrite L; [ exact H | ]. apply (nmi g b); [ | exact S ]. destruct Ig as [-> | Ig]; [ left; reflexivity | right; apply in_or_app; left; exact Ig ].
  - intros k v _ _ H. rewrite L; [ exact H | exact npl ].
  - intros k v _ _ _ H. rewrite L; [ exact H | exact npl ].
Qed.
Lemma bw_p : forall a c, push2 a c -> BW lp pool bco k0 a -> BW lp pool bco k0 c.
Proof.
  intros a c P [B1 (bt & St & B2) B3 B4 B5]. pose proof (ldo a c P) as L. constructor.
  - intros s bs i d S Is N. destruct (B1 s bs i d S Is N) as (v & Lv & Q). exists v. split; [ | exact Q ]. rewrite L; [ exact Lv | ].
    apply (nmi s bs); [ | exact S ]. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. exact Is.
  - exists bt. split; [ exact St | ]. intros j id1 Hj. destruct (B2 j id1 Hj) as (hb & Sh & Lh). exists hb. split; [ exact Sh | ]. rewrite L; [ exact Lh | exact (nbm _ _ St eq_refl) ].
  - rewrite L; [ exact B3 | exact (nbm _ _ Hco eq_refl) ].
  - apply (bhv_at_eq G pool a c k0); [ apply L; exact npl | exact B4 ].
  - intros id3 I3. destruct (B5 id3 I3) as (b3 & v3 & S3 & L3 & V3). exists b3, v3. split; [ exact S3 | split; [ | exact V3 ] ]. rewrite L; [ exact L3 | ].
    apply (nmi id3 b3); [ | exact S3 ]. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact I3.
Qed.
Lemma pole_f : SCH.stb S0 = false /\ SCH.pbs S0 = false /\ SCH.need_sp S0 = false.
Proof. destruct (SCH.pol_eq S0 eq_refl) as (A & _ & B). exact (conj A (conj B (SCH.pol_ns S0 eq_refl))). Qed.
Lemma cst_push : forall x z a a1 a2 m m1 m2,
  Mem.store Mfloat32 a bm 60 (Vsingle x) = Some a1 -> Mem.store Mfloat32 a1 bm 68 (Vsingle z) = Some a2 ->
  Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1 -> Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m2 ->
  CSTb a k2 m -> CSTb a2 k2 m2.
Proof.
  intros x z a a1 a2 m m1 m2 A1 A2 M1 M2 (([N H K B Gc] & X & (_ & (_ & Px) & Gx)) & _). destruct pole_f as (Es & Ep & En).
  assert (PA : push2 a a2) by (exists x, z, a1; exact (conj A1 A2)). assert (PM : push2 m m2) by (exists x, z, m1; exact (conj M1 M2)).
  pose proof (ldo a a2 PA) as LA. pose proof (ldo m m2 PM) as LM. destruct (Px eq_refl) as (Pd & Pk). pose proof npl as Np.
  pose proof (proj2 (frB a a2 PA)) as NA. pose proof (proj2 (frB m m2 PM)) as NM.
  assert (KDp : forall k D, LU.KDg pool k D a m -> LU.KDg pool k D a2 m2).
  { intros k D Kd ch d v W L. rewrite LM by exact Np. rewrite LA in L by exact Np. exact (Kd ch d v W L). }
  split; [ | intros Q; rewrite En in Q; discriminate Q ]. split; [ constructor | split; [ | split; [ | split; [ split | ] ] ] ].
  - rewrite NA, NM. exact N.
  - destruct H as [H1 H2 (rs' & R' & H3)]. constructor.
    + intros i j Hi I Nj. exact (KDp j _ (H1 i j Hi I Nj)).
    + intros ch b q v V1 V2 V3 V4 L. refine (pp x z a a1 a2 m m1 m2 ch b q v A1 A2 M1 M2 V3 (H2 ch b q v V1 V2 V3 _) L).
      destruct V4 as [V4 | V4]; [ left; exact V4 | right ]. intros Gz. destruct (V4 Gz) as (o & E). exists o. unfold gl in *.
      destruct (Genv.find_symbol G camera._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E |- *. rewrite <- LA by exact (nbm _ _ Sg eq_refl). exact E.
    + exists rs'. exact (conj (ring_p m m2 PM rs' R') H3).
  - destruct K as (K1 & K2 & K3). split; [ rewrite NA, NM; exact K1 | split ].
    + intros g b ch q I S. assert (Nb : b <> bm) by (apply (nmi g b); [ right; apply in_or_app; right; apply in_or_app; left; exact I | exact S ]). rewrite LM, LA by exact Nb. exact (K2 g b ch q I S).
    + intros ch q Hq. assert (Nb : PB <> bm) by (intros E; exact (Gl _ _ Hbm (eq_sym E))). rewrite LM, LA by exact Nb. exact (K3 ch q Hq).
  - exact (bw_p m m2 PM B).
  - intros _ bpe bg S1 S2. destruct (Gx bpe bg S1 S2) as (o & L). exists o. rewrite LM; [ exact L | ].
    intros E. subst bpe. pose proof (Genv.genv_vars_inj G _ _ S1 Hbm) as Q. discriminate Q.
  - refine (ListRel.lsr_trans _ _ a2 a m2 (lsr_p a2 a (ring_b a a2 PA) _) (ListRel.lsr_trans _ _ a m m2 X (lsr_p m m2 (ring_p m m2 PM) LM))). intros ch b q Nb. symmetry. exact (LA ch b q Nb).
  - intros Q. rewrite Ep in Q. discriminate Q.
  - intros Q. rewrite Es in Q. discriminate Q.
  - intros _. split; [ exact (KDp k0 _ Pd) | ]. intros b S V. rewrite Hbm in S. injection S as <-.
    destruct (Pk bm Hbm (Mem.store_valid_block_2 _ _ _ _ _ _ A1 _ (Mem.store_valid_block_2 _ _ _ _ _ _ A2 _ V))) as (V1 & Q1).
    split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ M2 _ (Mem.store_valid_block_1 _ _ _ _ _ _ M1 _ V1)) | ].
    intros o W. apply (Mem.perm_store_1 _ _ _ _ _ _ A2), (Mem.perm_store_1 _ _ _ _ _ _ A1), Q1. exact (Mem.perm_store_2 _ _ _ _ _ _ M1 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ M2 _ _ _ _ W)).
  - refine (SCH.gx_fr lp _ m m2 (proj1 (frB m m2 PM)) _ Gx). intros b S q E. exact (nbm _ _ S eq_refl E).
Qed.

(* ---- the whole update ---- *)
Hypothesis SV : FpuValue.sqrtf_value.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Variables (gmo : block) (m0 : mem) (km : Z) (x1 z1 : float32).
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Hypothesis PBv : Mem.valid_block m0 PB.
Hypothesis Rn0 : runs G pool m0 k0 S0 = true.
Hypothesis Vk0 : vm_ok G pool m0 k0.
Hypothesis Bw0 : BW lp pool bco k0 m0.
Hypothesis Gx0 : SpawnWalk.GFP lp m0.
Hypothesis Wk0 : forall id bp z hd, In id FloorList.part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m0 bp z = Some hd ->
  exists l, swalk PB no m0 SFUEL hd = Some l.
Hypothesis Ik : In km (nth 0 rs []).
Hypothesis Nk : km <> k0.
Hypothesis Rk : 0 <= km < NSLOT.
Hypothesis Lm : Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km).
Hypothesis Lx : Mem.load Mfloat32 m0 pool (km * OSZ + 160) = Some (Vsingle x1).
Hypothesis Lz : Mem.load Mfloat32 m0 pool (km * OSZ + 168) = Some (Vsingle z1).
Variables (px pz b h : Z).
Hypothesis Ip : In (px, pz, b, h) WMotRLevel.wmotr_pole_xz_list.
Hypothesis Lpx : Mem.load Mfloat32 m0 pool (oo + 160) = Some (WMotRWorld.f32z px).
Hypothesis Lpz : Mem.load Mfloat32 m0 pool (oo + 168) = Some (WMotRWorld.f32z pz).
Definition Qp (m : mem) : Prop := PoleNat.by_him x1 z1 = false /\ exists g, push2 m0 g /\ CSTb g k2 m.
Lemma base_g : forall g, push2 m0 g -> rings g pool la = Some rs /\ Ple (Genv.genv_next G) (Mem.nextblock g) /\ Mem.valid_block g PB /\ runs G pool g k0 S0 = true.
Proof.
  intros g P. pose proof (proj2 (frB m0 g P)) as N. split; [ exact (ring_p m0 g P rs Vr) | split; [ rewrite N; exact N0 | split; [ unfold Mem.valid_block in *; rewrite N; exact PBv | ] ] ].
  rewrite <- Rn0. unfold runs, ld32. rewrite !CM.load_eq, (ldo m0 g P) by exact npl. reflexivity.
Qed.
Lemma q_cu : forall m m', fr (CU pool bcc k0) m m' -> Qp m -> Qp m'.
Proof.
  intros m m' R (By & g & P & C). split; [ exact By | exists g; split; [ exact P | ] ]. destruct (base_g g P) as (R1 & N1 & V1 & _).
  refine (@SCH.cst_cu 12%nat lp pool la fl bpg gol bco bcc PB no so Hp Hl Hf Hb Hgl Hco Hcc Gl S0 (fun _ => eq_refl) k0 rs g Hk0 R1 N1 V1 k2 _ m m' R C).
  intros E. rewrite (proj1 pole_f) in E. discriminate E.
Qed.
Lemma q_bw : forall m, Qp m -> BW lp pool bco k0 m.
Proof. intros m (_ & g & _ & C). exact (@SCH.cst_bw 12%nat lp pool la fl gol bco PB no so S0 k0 rs g k2 m C). Qed.
Lemma q_pu : forall m t m1 vr, eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_pole_base_loop) [] t m1 vr -> CSTb m0 k2 m ->
  m1 = m \/ (Qp m1 /\ KS m m1 /\ CH.Bc bcc m m1).
Proof.
  intros m t m1 vr Ev C. pose proof C as (([N H K Bw] & X & (_ & (_ & Px) & Gx)) & _). destruct (Px eq_refl) as (Pd & Pk).
  assert (KM : forall d v, d = 160 \/ d = 168 -> Mem.load Mfloat32 m0 pool (km * OSZ + d) = Some v -> Mem.load Mfloat32 m pool (km * OSZ + d) = Some v).
  { intros d v Hd L. refine (OtherKeep.hk0 lp pool la PB no so rs k0 m0 m km Mfloat32 d v H Ik Nk _ _ _ L); cbn [size_chunk]; lia. }
  assert (KP : forall d v, d = 160 \/ d = 168 -> Mem.load Mfloat32 m0 pool (oo + d) = Some v -> Mem.load Mfloat32 m pool (oo + d) = Some v).
  { intros d v Hd L. apply (Pd Mfloat32 d v); [ | exact L ]. cbn [size_chunk]. intros i Hi. unfold SCH.PXd. lia. }
  assert (Lm1 : Mem.load Mint32 m gmo 0 = Some (slot_v pool km)) by (refine (OtherKeep.hk_gb lp pool la PB no so Gl rs k0 m0 m Mint32 _ gmo 0 _ H _ Hmo Lm); vm_compute; reflexivity).
  destruct (PoleNat.loop_run lp H12 SV Hsq bm bco gmo pool oo (km * OSZ) m x1 z1 px pz b h Hbm Hco Hmo ltac:(unfold OSZ, NSLOT in *; lia) ltac:(unfold OSZ, NSLOT in *; lia) (bw_o _ _ _ _ _ Bw) Lm1
    (KM 160 _ (or_introl eq_refl) Lx) (KM 168 _ (or_intror eq_refl) Lz) Ip (KP 160 _ (or_introl eq_refl) Lpx) (KP 168 _ (or_intror eq_refl) Lpz) t m1 vr Ev) as [E | (P & By)]; [ left; exact E | right ].
  pose proof P as (x & z & mA & M1 & M2). destruct (push_on m0 m x z mA m1 Pk (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) N0) M1 M2) as (a1 & a2 & A1 & A2).
  split; [ | split ].
  - split; [ exact By | exists a2 ]. split; [ exists x, z, a1; exact (conj A1 A2) | exact (cst_push x z m0 a1 a2 m mA m1 A1 A2 M1 M2 C) ].
  - intros ch d v _ L. rewrite (ldo m m1 P) by exact npl. exact L.
  - intros ch q v L. rewrite (ldo m m1 P); [ exact L | exact (nbm _ _ Hcc eq_refl) ].
Qed.
Theorem pole_run : forall t m' vr, eval_funcall function_entry2 G m0 (Internal SCH.BS.f_cur_obj_update) [] t m' vr ->
  exists g, (g = m0 \/ (push2 m0 g /\ PoleNat.by_him x1 z1 = false)) /\ SCH.CONC lp pool la PB no so k0 rs g m'.
Proof.
  intros t m' vr Ev. destruct pole_f as (Es & Ep & En). destruct chk_pole as (Ck & _).
  assert (St : SCH.stb S0 = true -> SCH.STM lp pool k0 k2 m0 /\ k2 <> k0 /\ 0 <= k2 < NSLOT /\ In k2 (nth 6 rs [])) by (intros E; rewrite Es in E; discriminate E).
  assert (Pa : In S0 ObjWorld.pbc_ids -> exists j, 0 <= j < NSLOT /\ Mem.load Mint32 m0 pool (oo + 104) = Some (slot_v pool j)) by (intros I; rewrite (SCH.pbs_in S0 I) in Ep; discriminate Ep).
  assert (Sp : SCH.need_sp S0 = true -> SCH.SH.SpW lp pool bco la fl gol k0 rs m0) by (intros E; rewrite En in E; discriminate E).
  pose proof (@SCH.script_run 12%nat lp H12 Hsq pool la fl bpg gol bco bcc PB no so Hp Hl Hf Hb Hgl Hco Hcc Gl S0 Ck (fun _ => eq_refl)) as Run.
  specialize (Run k0 rs m0 Hk0 Vr N0 PBv k2 St). specialize (Run Qp q_cu). specialize (Run q_bw). specialize (Run (fun _ => q_pu)). specialize (Run Pa Wk0). specialize (Run Rn0 Vk0 Bw0 Gx0).
  specialize (Run Sp t m' vr Ev). clear Sp Pa St Ck. destruct Run as (m3 & I3 & T3).
  destruct I3 as [C | (_ & By & g & P & C)].
  - exists m0. split; [ left; reflexivity | ]. exact (@SCH.core_tail 12%nat lp H12 Hsq pool la bco bcc PB no so Hp Hl Hco Hcc Gl S0 (fun _ => eq_refl) k0 rs m0 Hk0 Vr N0 PBv k2 Rn0 m3 m' C T3).
  - exists g. split; [ right; exact (conj P By) | ]. destruct (base_g g P) as (R1 & N1 & V1 & Rn1).
      refine (@SCH.core_tail 12%nat lp H12 Hsq pool la bco bcc PB no so Hp Hl Hco Hcc Gl S0 (fun _ => eq_refl) k0 rs g Hk0 R1 N1 V1 k2 Rn1 m3 m' (proj1 C) _).
      destruct T3 as (st' & bF & le & t3 & le3 & m6 & out & E1 & E2 & E3 & Nv & E4). exists st', bF, le, t3, le3, m6, out.
      split; [ exact E1 | split; [ exact E2 | split; [ exact E3 | split; [ | exact E4 ] ] ] ]. unfold Mem.valid_block in *. rewrite (proj2 (frB m0 g P)). exact Nv.
Qed.
End POLE.
