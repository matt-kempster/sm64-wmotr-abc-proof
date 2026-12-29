(* RedCall.v -- bhvRedCoin@7: the run of bhv_red_coin_init (find_floor, two searches, parentObj, obj_set_hitbox) *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers obj_behaviors surface_collision behavior_data object_list_processor behavior_script.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs Require FpuFloor MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjSelf ObjFrame ObjWorld NearAny ObjAlloc LidReal BuddyCalls SpawnNv PollKeep PreKeep.
From SM64.Proofs.WMotRRequiresA Require RedRun RedVals NearBhv.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OB := obj_behaviors.
Module SC := surface_collision.
Module BD := behavior_data.

Definition X0 : list (Z * Z) := [(0, 608)].
Definition ff_tab : list ObjFrame.s_cand := Eval vm_compute in
  ObjFrame.s_rounds (Some ObjFrame.allow_n) X0 6
    (filter (fun c => let '(f, _, _) := c in ObjSelf.mem_i f [SC._find_floor_from_list; SC._find_floor]) ObjFrame.s_start).
Lemma ff_tab_ok : forallb (ObjFrame.s_ent_ok (Some ObjFrame.allow_n) X0 (ObjFrame.s_tab_of ff_tab)) ff_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ff_in : exists i, In (SC._find_floor, i, [ObjSelf.KAny; ObjSelf.KAny; ObjSelf.KAny; ObjSelf.KNp]) ff_tab.
Proof. eexists. unfold ff_tab. cbn [In]. tauto. Qed.

(* the bytes of the slot the call writes *)
Definition Hol (d : Z) : Prop := 104 <= d < 108 \/ RedRun.Pr d.

Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Let Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12).
Variables (pool go la : block) (k : Z).
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hgo : Genv.find_symbol G behavior_script._gCurrentObject = Some go.
Hypothesis Hk : 0 <= k < OW.NSLOT.
Hypothesis Npg : go <> pool.
Notation oc := (k * OW.OSZ).
Notation rg := (rgb lp ObjFrame.allow_n).
Definition RGN (D : Z -> Prop) : reg := fun b z => (b = pool /\ D (z - oc)) \/ rg b.
Definition St (D : Z -> Prop) (m mx : mem) : Prop := fr (RGN D) m mx /\ BhvStep.nvB (fun b => b = pool) m mx.
Section DD.
Variable D : Z -> Prop.
Notation St := (St D).

Lemma st_refl : forall m, St m m.
Proof. intros m. split; [ apply fr_refl | apply BhvStep.nvB_refl ]. Qed.
Lemma st_trans : forall a b c, St a b -> St b c -> St a c.
Proof.
  intros a b c (F1 & N1) (F2 & N2). split; [ exact (fr_trans _ _ _ _ F1 F2) | exact (BhvStep.nvB_trans _ _ _ _ N1 N2 (proj1 F1)) ].
Qed.
(* a step that changes no block of its start *)
Lemma st_new : forall m mx, Ple (Mem.nextblock m) (Mem.nextblock mx) -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mx -> St m mx.
Proof.
  intros m mx L U. split.
  - split; [ exact L | ]. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (V & _) _. exact V.
  - split; [ intros b o w p V; split; intros H; apply (Mem.unchanged_on_perm _ _ _ U b o w p V V); exact H | ].
    intros b o V R Hne. exfalso. apply Hne. apply (Mem.unchanged_on_contents _ _ _ U b o V).
    apply (Mem.unchanged_on_perm _ _ _ U b o Cur Readable V V). exact R.
Qed.

Lemma ff_step : forall m x y z db t m' vr,  Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)) -> Mem.valid_block m pool -> db <> pool -> db <> go ->
  (forall m0, St m0 m -> ~ Mem.valid_block m0 db -> Mem.valid_block m0 go -> Mem.valid_block m0 pool ->
    calls G SC._find_floor [x; y; z; Vptr db Ptrofs.zero] m vr m' -> eval_funcall function_entry2 G m (Internal SC.f_find_floor) [x; y; z; Vptr db Ptrofs.zero] t m' vr -> St m0 m').
Proof.
  intros m x y z db t m' vr Lc Vp Npl Ngo m0 (F0 & N0) Nv0 Vg0 Vp0 (b & fd & t0 & S & Ff & _) H.
  destruct ff_in as (i & Hin).
  assert (E0 : (Internal SC.f_find_floor) = fd) by exact (eq_sym (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12) MtxfBody.surf_dm_ff2 _ _ S Ff)).
  assert (A3 : ~ ObjSelf.PB (Some ObjFrame.allow_n) G (Mem.nextblock m0) pool go db).
  { intros [E | (_ & L & _)]; [ exact (Ngo E) | exact (Nv0 L) ]. }
  assert (U : ObjSelf.SFR (Some ObjFrame.allow_n) X0 G (Mem.nextblock m0) pool go (Ptrofs.repr oc) ObjFrame.OSZ m m').
  { refine (ObjFrame.obj_body_frame_x lp H12 Hsq pool go (Ptrofs.repr oc) Hp Hgo _
              (Some ObjFrame.allow_n) X0 (Mem.nextblock m0) ff_tab ff_tab_ok
              _ i _ b fd m _ t m' vr Hin S Ff ltac:(rewrite <- E0; exact H) _ Lc _).
    - rewrite (PreKeep.Uj k Hk). unfold ObjFrame.OSZ, OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
    - repeat (apply Forall2_cons || apply Forall2_nil); cbn [ObjSelf.karg ObjSelf.karg3]; try exact I.
      intros b0 o0 E. injection E as <- <-. exact (conj Npl A3).
    - split; [ exact Vp | ]. intros b0 [-> | (_ & L & _)]; [ exact (fr_valid _ _ _ _ F0 Vg0) | exact (Plt_Ple_trans _ _ _ L (proj1 F0)) ]. }
  split.
  - split; [ exact (Ple_trans _ _ _ (proj1 F0) (Mem.unchanged_on_nextblock _ _ _ U)) | ].
    refine (Mem.unchanged_on_trans _ _ _ _ (proj2 F0) _). refine (Mem.unchanged_on_implies _ _ _ _ U _).
    intros b0 z0 (V & N) _. destruct (peq b0 pool) as [-> | Np0].
    + left. split; [ reflexivity | ]. unfold ObjSelf.own, ObjSelf.obad. rewrite (PreKeep.Uj k Hk).
      destruct (zle oc z0) as [L1 | L1]; [ destruct (zlt z0 (oc + 608)) as [L2 | L2] | ]; [ right | left; unfold ObjFrame.OSZ; lia .. ].
      exists (0, 608). split; [ left; reflexivity | cbn [fst snd]; lia ].
    + right. right. split; [ exact Np0 | split; [ exact V | ] ]. intros K. apply N. right. exact K.
  - destruct N0 as (PB0 & NC0).
    pose proof (SpawnNv.ff_CV G (SpawnNv.np_ffl lp H12) (fun b0 => b0 = pool) m0 m _ t m' vr db Ptrofs.zero H eq_refl Nv0 (conj (proj1 F0) NC0)) as C'.
    pose proof (SpawnNv.ps_ff lp H12 b fd S Ff _ _ _ _ _ ltac:(rewrite <- E0; exact H)) as K.
    exact (SpawnNv.NI_nvB _ _ _ (SpawnNv.NI_PK _ _ _ _ (conj (conj (proj1 F0) NC0) PB0) C' K)).
Qed.
End DD.
Lemma st_mono : forall (D D' : Z -> Prop) m mx, (forall d, D d -> D' d) -> St D m mx -> St D' m mx.
Proof.
  intros D D' m mx I (F & N). split; [ | exact N ]. refine (fr_impl _ _ _ _ _ F). intros b z _ [(E & H) | H]; [ left; exact (conj E (I _ H)) | right; exact H ].
Qed.
Lemma rg_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ObjFrame.allow_n = false -> ~ rg b.
Proof.
  intros id b S N (id' & Hid & S'). destruct (Pos.eq_dec id id') as [<- | Ne]; [ | exact (Genv.global_addresses_distinct G Ne S S' eq_refl) ].
  assert (T : existsb (Pos.eqb id) ObjFrame.allow_n = true) by (apply existsb_exists; exists id; exact (conj Hid (Pos.eqb_refl _))). congruence.
Qed.
Lemma ne_pool : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false -> b <> pool.
Proof. intros id b S N ->. apply Pos.eqb_neq in N. exact (Genv.global_addresses_distinct G N S Hp eq_refl). Qed.

Hypothesis Hla : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Definition PD (d : Z) : Prop := 104 <= d < 108.

Variables (f t0 : int).
(* NP: what the caller knows of a listed slot whose oBehavior is one of the two stars *)
Variable NP : Z -> Prop.
Definition nos (v : val) : Prop := v = Vint (Int.repr 0) \/ exists j, 0 <= j < OW.NSLOT /\ v = OW.slot_v pool j /\ NP j.
Definition np6 (m : mem) (R6 : list Z) : Prop := forall j, In j R6 -> 0 <= j < OW.NSLOT -> exists v, Mem.load Mint32 m pool (j * OW.OSZ + 524) = Some v
  /\ (forall s b, s = BD._bhvHiddenRedCoinStar \/ s = BD._bhvBowserCourseRedCoinStar -> Genv.find_symbol G s = Some b -> v = Vptr b Ptrofs.zero -> NP j).
Record EF (m : mem) : Prop := {
  e_gl : exists b, Genv.find_symbol G OH._gObjectLists = Some b /\ Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero);
  e_r6 : exists R6, OW.ring_i m pool la 6 = Some R6 /\ np6 m R6;
  e_w : forall s b, s = BD._bhvHiddenRedCoinStar \/ s = BD._bhvBowserCourseRedCoinStar -> Genv.find_symbol G s = Some b ->
    Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216));
  e_fl : Mem.load Mint32 m pool (oc + 140) = Some (Vint f);
  e_ty : Mem.load Mint32 m pool (oc + 304) = Some (Vint t0);
  e_sc : Mem.load Mfloat32 m pool (oc + 48) = Some (Vsingle (Float32.of_bits (Int.repr 1065353216)));
  e_hb : exists b d h l, Genv.find_symbol G OB._sRedCoinHitbox = Some b /\ Mem.load Mint32 m b 0 = Some (Vint (Int.repr 16))
    /\ Mem.load Mint8unsigned m b 4 = Some (Vint Int.zero) /\ Mem.load Mint8signed m b 5 = Some (Vint d)
    /\ Mem.load Mint8signed m b 6 = Some (Vint h) /\ Mem.load Mint8signed m b 7 = Some (Vint l) }.
Record EN (m : mem) : Prop := { e_go : Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)); e_f :> EF m }.
Definition okid (id : ident) : bool := negb (existsb (Pos.eqb id) ObjFrame.allow_n) && negb (Pos.eqb id object_list_processor._gObjectPool)
  && negb (Pos.eqb id behavior_script._gCurBhvCommand).
Section KEEP.
Variables (m mx : mem).
Hypothesis kg : forall ch id b z v, Genv.find_symbol G id = Some b -> okid id = true -> Mem.load ch m b z = Some v -> Mem.load ch mx b z = Some v.
Hypothesis kp : forall ch z v, (forall i, z <= i < z + size_chunk ch -> ~ (104 <= i - oc < 108 \/ 460 <= i - oc < 502)) ->
  Mem.load ch m pool z = Some v -> Mem.load ch mx pool z = Some v.
Lemma kr : forall R6, Mem.valid_block m pool -> OW.ring_i m pool la 6 = Some R6 -> OW.ring_i mx pool la 6 = Some R6.
Proof.
  intros R6 Vp. unfold OW.ring_i. unfold OW.ld32. rewrite !Interp.CMem.load_eq. intros Rg.
  assert (Kl : forall z v, Mem.load Mint32 m la z = Some v -> Mem.load Mint32 mx la z = Some v)
    by (intros z v; exact (kg _ _ _ _ _ Hla ltac:(vm_compute; reflexivity))).
  destruct (Mem.load Mint32 m la _) as [nx|] eqn:Ln; [ | discriminate Rg ]. rewrite (Kl _ _ Ln).
  assert (K : forall n nx l pb po, OW.ring_from m pool la (Z.of_nat 6 * OW.NODESZ) (Vptr pb po) nx n = Some l -> OW.ring_from mx pool la (Z.of_nat 6 * OW.NODESZ) (Vptr pb po) nx n = Some l).
  2:{ exact (K _ _ _ _ _ Rg). }
  clear Ln Rg nx. induction n as [| n IH]; intros nx l pb po Q; [ discriminate Q | ].
  cbn [OW.ring_from] in Q |- *. destruct nx as [| | | | | b o]; try discriminate Q. destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) (Z.of_nat 6 * OW.NODESZ)).
  - unfold OW.ld32 in *. rewrite Interp.CMem.load_eq in *. destruct (Mem.load Mint32 m la (Z.of_nat 6 * OW.NODESZ + OW.O_PREV)) as [pp|] eqn:Lp; [ rewrite (Kl _ _ Lp); exact Q | ].
    cbn [OW.veqb] in Q; discriminate Q.
  - destruct (eq_block b pool) as [-> |]; [ | discriminate Q ]. destruct (OW.slot_of (Ptrofs.unsigned o)) as [j|] eqn:Eo; [ | discriminate Q ].
    destruct (NearAny.slot_split pool la (not_eq_sym (ne_pool _ _ Hla ltac:(vm_compute; reflexivity))) _ _ Eo) as (Eo' & Rj).
    assert (Kj : forall d v, d = OW.O_PREV \/ d = OW.O_NEXT -> Mem.load Mint32 m pool (Ptrofs.unsigned o + d) = Some v -> Mem.load Mint32 mx pool (Ptrofs.unsigned o + d) = Some v).
    { intros d v Hd. apply kp. intros i Hi. rewrite Eo' in Hi. unfold OW.O_PREV, OW.O_NEXT, OW.OSZ, size_chunk in *. nia. }
    unfold OW.ld32 in *. rewrite !Interp.CMem.load_eq in *.
    destruct (Mem.load Mint32 m pool (Ptrofs.unsigned o + OW.O_PREV)) as [p|] eqn:Lp; [ | discriminate Q ]. destruct (Mem.load Mint32 m pool (Ptrofs.unsigned o + OW.O_NEXT)) as [nx|] eqn:Lx; [ | discriminate Q ].
    rewrite (Kj _ _ (or_introl eq_refl) Lp), (Kj _ _ (or_intror eq_refl) Lx). destruct (OW.veqb p (Vptr pb po)); [ | discriminate Q ].
    destruct (OW.ring_from m pool la _ (Vptr pool o) nx n) as [l'|] eqn:E; [ | discriminate Q ].
    rewrite (IH _ _ _ _ E). exact Q.
Qed.
Lemma ef_keep : EF m -> EF mx.
Proof.
  intros E. constructor.
  - destruct (e_gl _ E) as (b & S & L). exists b. split; [ exact S | exact (kg _ _ _ _ _ S ltac:(vm_compute; reflexivity) L) ].
  - destruct (e_r6 _ E) as (R6 & R & N6). exists R6. split; [ exact (kr _ (load_valid _ _ _ _ _ (e_fl _ E)) R) | ].
    intros j Ij Hj. destruct (N6 j Ij Hj) as (v & L & Nv). exists v. split; [ | exact Nv ]. apply kp; [ | exact L ].
    intros i Hi. cbn [size_chunk] in Hi. unfold OW.OSZ in *. nia.
  - intros s b Hs S. pose proof (e_w _ E s b Hs S) as L. destruct Hs as [-> | ->]; exact (kg _ _ _ _ _ S ltac:(vm_compute; reflexivity) L).
  - apply kp; [ intros i; cbn [size_chunk]; lia | exact (e_fl _ E) ].
  - apply kp; [ intros i; cbn [size_chunk]; lia | exact (e_ty _ E) ].
  - apply kp; [ intros i; cbn [size_chunk]; lia | exact (e_sc _ E) ].
  - destruct (e_hb _ E) as (b & d & h & l & S & L1 & L2 & L3 & L4 & L5). exists b, d, h, l. split; [ exact S | ].
    repeat split; refine (kg _ _ _ _ _ S _ _); try eassumption; vm_compute; reflexivity.
Qed.
End KEEP.
Lemma en_keep : forall m mx, St PD m mx -> EN m -> EN mx.
Proof.
  intros m mx S1 [Lg E].
  assert (kg : forall ch id b z v, Genv.find_symbol G id = Some b -> okid id = true -> Mem.load ch m b z = Some v -> Mem.load ch mx b z = Some v).
  { intros ch id b z v S N L. unfold okid in N. apply andb_prop in N as (N & _). apply andb_prop in N as (N1 & N2). apply negb_true_iff in N1, N2.
    refine (fr_keep _ _ _ _ _ _ _ (proj1 S1) L _). intros i _ [(E0 & _) | R]; [ exact (ne_pool _ _ S N2 E0) | exact (rg_ne _ _ S N1 R) ]. }
  split; [ exact (kg _ _ _ _ _ Hgo ltac:(vm_compute; reflexivity) Lg) | ]. apply (ef_keep m mx kg); [ | exact E ].
  intros ch z v N L. refine (fr_keep _ _ _ _ _ _ _ (proj1 S1) L _).
    intros i Hi [(_ & R) | R]; [ exact (N i Hi (or_introl R)) | exact (rg_ne _ _ Hp ltac:(vm_compute; reflexivity) R) ].
Qed.
Lemma sq_same : forall va m v m', calls G OH._sqrtf va m v m' -> m' = m.
Proof.
  intros va m v m' (b & fd & t & S & F & H). rewrite (BuddyCalls.sqrtf_res lp b fd H12 S F) in H. inv H.
  match goal with K : external_call _ _ _ _ _ _ _ |- _ => exact (Hsq _ _ _ _ _ _ _ K) end.
Qed.
Lemma dm_near : (prog_defmap OH.prog) ! OH._cur_obj_nearest_object_with_behavior = Some (Gfun (Internal OH.f_cur_obj_nearest_object_with_behavior)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_hit : (prog_defmap OH.prog) ! OH._obj_set_hitbox = Some (Gfun (Internal OH.f_obj_set_hitbox)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap OH.prog) ! OH._cur_obj_become_tangible = Some (Gfun (Internal OH.f_cur_obj_become_tangible)).
Proof. vm_compute. reflexivity. Qed.
Lemma near_step : forall m s b v m', EN m -> s = BD._bhvHiddenRedCoinStar \/ s = BD._bhvBowserCourseRedCoinStar -> Genv.find_symbol G s = Some b ->
  calls G OH._cur_obj_nearest_object_with_behavior [Vptr b Ptrofs.zero] m v m' -> St PD m m' /\ nos v.
Proof.
  intros m s b v m' E Hs Sb (bf & fd & t & S & Ff & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_near _ _ S Ff) in H.
  pose proof (e_w _ E s b Hs Sb) as Lb. destruct (e_r6 _ E) as (R6 & R & N6). destruct (e_gl _ E) as (bg & Sg & Lg).
  assert (Vl : Mem.valid_block m la).
  { unfold OW.ring_i, OW.ld32 in R. rewrite !Interp.CMem.load_eq in R. destruct (Mem.load Mint32 m la (Z.of_nat 6 * OW.NODESZ + OW.O_NEXT)) as [nx|] eqn:L; [ exact (load_valid _ _ _ _ _ L) | discriminate R ]. }
  destruct (NearBhv.near6 lp H12 sq_same pool la b m R6 t m' v (not_eq_sym (ne_pool _ _ Hla ltac:(vm_compute; reflexivity))) Vl (load_valid _ _ _ _ _ (e_fl _ E))) as (U & N); try assumption.
  - intros b0 S0. assert (b0 = bg) as -> by congruence. exact (conj (load_valid _ _ _ _ _ Lg) Lg).
  - exact (load_valid _ _ _ _ _ Lb).
  - split; [ | destruct N as [-> | (j & Rj & -> & Ij & Hb)]; [ left; reflexivity | right; exists j; split; [ exact Rj | split; [ reflexivity | ] ];
        destruct (N6 j Ij Rj) as (v0 & L0 & Nv); refine (Nv s b Hs Sb _); unfold NearBhv.HB in Hb; congruence ] ]. apply st_new; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | exact U ].
Qed.
(* parentObj := what the search returned *)
Lemma par_step : forall m v m', nos v -> Mem.store Mint32 m pool (oc + 104) v = Some m' ->
  St PD m m' /\ Mem.load Mint32 m' pool (oc + 104) = Some v.
Proof.
  intros m v m' N S. split.
  - split; [ apply (fr_store _ _ _ _ _ _ _ S); intros i Hi; left; split; [ reflexivity | unfold PD; cbn [size_chunk] in Hi; lia ] | ].
    apply (BhvStep.nvB_store_c _ _ _ _ _ _ _ S). destruct N as [-> | (j & _ & -> & _)]; [ exact I | reflexivity ].
  - pose proof (Mem.load_store_same _ _ _ _ _ _ S) as L. destruct N as [-> | (j & _ & -> & _)]; exact L.
Qed.
Definition Res (m m' : mem) : Prop := St Hol m m'
  /\ (Mem.load Mint32 m' pool (oc + 304) = Some (Vint t0) \/ Mem.load Mint32 m' pool (oc + 304) = Some (Vint (Int.repr 16)))
  /\ Mem.load Mfloat32 m' pool (oc + 520) = Some (Vsingle Float32.zero)
  /\ (exists v, nos v /\ Mem.load Mint32 m' pool (oc + 104) = Some v)
  /\ (Mem.load Mint32 m' pool (oc + 140) = Some (Vint f) \/ Mem.load Mint32 m' pool (oc + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))))).
Lemma hit_step : forall m mx bh v x m', St PD m mx -> EN mx -> nos v -> Mem.load Mint32 mx pool (oc + 104) = Some v ->
  Genv.find_symbol G OB._sRedCoinHitbox = Some bh ->
  calls G OH._obj_set_hitbox [Vptr pool (Ptrofs.repr oc); Vptr bh (Ptrofs.repr 0)] mx x m' -> Res m m'.
Proof.
  intros m mx bh v x m' S1 E N Lp Sbh (bf & fd & t & S & Ff & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_hit _ _ S Ff) in H.
  destruct (e_hb _ E) as (b & d & h & l & Sb & L1 & L2 & L3 & L4 & L5). assert (b = bh) as -> by congruence.
  pose proof (ne_pool _ _ Sb ltac:(vm_compute; reflexivity)) as Nb.
  assert (Ro : 0 <= oc /\ oc + 608 <= 4294967295) by (clear - Hk; unfold OW.NSLOT, OW.OSZ in *; lia).
  pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_tan) as Ft.
  destruct (RedRun.hit_red G Hcenv Hcoh pool go oc Hgo Ro Npg Ft mx bh t m' x _ f t0 (e_go _ E) Nb L1 L2 (e_fl _ E) (e_ty _ E) (e_sc _ E) H) as (F & Ty & Dn & Fl).
  destruct (RedVals.hit_nv G Hcenv Hcoh pool go oc Hgo Ro Npg Ft mx bh t m' x _ d h l f (e_go _ E) Nb L1 L3 L4 L5 (e_fl _ E) H) as (NV & _).
  split; [ | split; [ exact Ty | split; [ exact Dn | split; [ | exact Fl ] ] ] ].
  - apply (st_trans Hol _ mx); [ exact (st_mono PD Hol _ _ (fun d H => or_introl H) S1) | ]. split.
    + refine (fr_impl _ _ _ _ _ F). intros b0 z _ (-> & P). left. split; [ reflexivity | right; exact P ].
    + refine (BhvStep.nvB_mono _ _ _ _ _ NV). intros b0 [].
  - exists v. split; [ exact N | ]. refine (fr_keep _ _ _ _ _ _ _ F Lp _). intros i Hi (_ & P). cbn [size_chunk] in Hi. unfold RedRun.Pr in P. lia.
Qed.
Lemma ff_call : forall m m1 x y z db v m', EN m -> St PD m m1 -> ~ Mem.valid_block m db ->
  calls G SC._find_floor [x; y; z; Vptr db (Ptrofs.repr 0)] m1 v m' -> St PD m m'.
Proof.
  intros m m1 x y z db v m' E S1 Nv C. pose proof C as (b & fd & t & S & Ff & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_surf lp H12) MtxfBody.surf_dm_ff2 _ _ S Ff) in H.
  pose proof (load_valid _ _ _ _ _ (e_go _ E)) as Vg. pose proof (load_valid _ _ _ _ _ (e_fl _ E)) as Vp.
  refine (ff_step PD m1 x y z db t m' v (e_go _ (en_keep _ _ S1 E)) (fr_valid _ _ _ _ (proj1 S1) Vp) _ _ m S1 Nv Vg Vp C H); intros ->; contradiction.
Qed.
Ltac gls := let b := fresh "bs" in let S := fresh "Sb" in intros b S; match type of S with Genv.find_symbol _ _ = Some _ => idtac end.
Ltac g4 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | (split; [ reflexivity | ]) | gls ]; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma fo_par : fo1 (prog_comp_env OH.prog) OB._Object OB._parentObj 104 = true.
Proof. vm_compute. reflexivity. Qed.
Definition isnp (v : val) : Prop := match v with Vint _ | Vptr _ _ => True | _ => False end.
Lemma wp_par : forall e y rhs v (Q : post) L m, fnd L y = Some (Vptr pool (Ptrofs.repr oc)) -> 0 <= oc /\ oc + 608 <= 4294967295 -> isnp v ->
  (exists a, typeof rhs = tptr a) -> (forall le w, agree L le -> eval_expr G e le m rhs w -> w = v) ->
  (forall m', Mem.store Mint32 m pool (oc + 104) v = Some m' -> Q Out_normal L m') ->
  wp G e (Sassign (Efield (Ederef (Etempvar y (tptr (Tstruct OB._Object noattr))) (Tstruct OB._Object noattr)) OB._parentObj (tptr (Tstruct OB._Object noattr))) rhs) Q L m.
Proof.
  intros e y rhs v Q L m Fy Ro Iv (a & Ty) Hr H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  match goal with K : eval_expr _ _ _ _ rhs _ |- _ => apply (Hr _ _ A) in K; subst end.
  match goal with K : sem_cast _ _ _ _ = Some ?w |- _ => rewrite Ty in K; assert (w = v) as -> by (destruct v; try contradiction; cbn in K; congruence); clear K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
    match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
  match goal with C : _ ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ fo_par Hcoh C) in F; injection F as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le' ! y = Some _ |- _ => rewrite (A _ _ Fy) in K; injection K as <- <- end.
  match goal with K : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end;
    match goal with K : access_mode (Tstruct _ _) = _ |- _ => try discriminate K end.
  match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end;
    match goal with K : access_mode (tptr _) = _ |- _ => try discriminate K; injection K as <- end.
  match goal with K : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in K; apply H; rewrite <- K; f_equal end.
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 104), (Ptrofs.unsigned_repr oc) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity.
Qed.
Lemma rh_t : forall e L m x v ty, fnd L x = Some v -> forall le w, agree L le -> eval_expr G e le m (Etempvar x ty) w -> w = v.
Proof. intros e L m x v ty F le w A X. inv X; [ rewrite (A _ _ F) in *; congruence | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
Lemma rh_0 : forall e L m le w, agree L le -> eval_expr G e le m (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) w -> w = Vint (Int.repr 0).
Proof.
  intros e L m le w A X. inv X; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K2 end ] end.
  match goal with K : sem_cast _ _ _ _ = Some _ |- _ => cbn in K; congruence end.
Qed.
Ltac nosl := first [ left; reflexivity | right; eexists; split; [ eassumption | split; [ reflexivity | assumption ] ] ].
Ltac pst S := match type of S with Mem.store _ ?mm _ _ _ = Some ?mm' => match goal with S13 : St PD ?m mm, E : EN ?m |- _ =>
  let S4 := fresh "S4" in let L4 := fresh "Lpar" in let S14 := fresh "S14" in let E4 := fresh "E4" in
  apply par_step in S as (S4 & L4); [ | nosl ]; pose proof (st_trans _ _ _ _ S13 S4) as S14; pose proof (en_keep _ _ S14 E) as E4; pose proof (e_go _ E4) end end.
Ltac par := eapply wp_par; [ reflexivity | assumption | | eexists; reflexivity | first [ apply rh_t; reflexivity | apply rh_0 ] | ]; [ exact I | let m1 := fresh "mp" in let S := fresh "Sp" in intros m1 S; pst S; evs ].
Ltac cas := let w := fresh "w" in let E := fresh "E" in intros w E; match type of E with sem_cast (Vptr _ _) (tarray _ _) _ _ = _ => cbn in E; injection E as <-; evs end.
Ltac g5 := repeat (first [ par | progress (change (Int.eq (Int.repr 0) (Int.repr 0)) with true; cbn [negb]) | stp | progress (unfold vK at 1; evs) | gl | ldk | (split; [ reflexivity | ]) | gls | cas | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma res_free : forall m mz db mf, EN m -> Res m mz -> ~ Mem.valid_block m db -> Mem.free mz db 0 4 = Some mf -> Res m mf.
Proof.
  intros m mz db mf E ((F & N) & Ty & Dn & (v & Nv & Lv) & Fl) V Fr.
  assert (Np : pool <> db) by (intros <-; exact (V (load_valid _ _ _ _ _ (e_fl _ E)))).
  assert (K : forall ch z, Mem.load ch mf pool z = Mem.load ch mz pool z) by (intros ch z; exact (Mem.load_free _ _ _ _ _ Fr _ _ _ (or_introl Np))).
  unfold Res. split; [ split | rewrite !K; split; [ exact Ty | split; [ exact Dn | split; [ exists v; exact (conj Nv Lv) | exact Fl ] ] ] ].
  - split; [ rewrite (Mem.nextblock_free _ _ _ _ _ Fr); exact (proj1 F) | ]. refine (Mem.unchanged_on_trans _ _ _ _ (proj2 F) _).
    apply (Mem.free_unchanged_on _ _ _ _ _ _ Fr). intros i _ (Vb & _). exact (V Vb).
  - exact (BhvStep.nvB_free_new _ _ _ _ _ _ _ N V (proj1 F) Fr).
Qed.
Ltac g3 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | ldu | (split; [ reflexivity | ]) | progress anyv | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem red_init_run : forall m t m' vr, EN m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_red_coin_init) [] t m' vr -> Res m m'.
Proof.
  intros m t m' vr E H.
  pattern vr, m'. match goal with |- ?Q vr m' => refine (fn_wpv G OB.f_bhv_red_coin_init [] m t m' vr Q H _) end. clear H.
  intros e m1 Al. unfold OB.f_bhv_red_coin_init in Al |- *. cbn [fn_vars fn_body fn_params fn_return] in Al |- *. inv Al.
  match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end. match goal with X : Mem.alloc m 0 _ = (?mm, ?bb) |- _ => rename X into A; rename bb into db; rename mm into m1 end.
  pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as Nv.
  assert (S1 : St PD m m1) by (apply st_new; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A) ]).
  pose proof (en_keep _ _ S1 E) as E1. pose proof (e_go _ E1) as Lc1.
  match goal with |- wp _ _ _ ?q _ _ => set (Post := q) end. evs.
  assert (Sgo : Genv.find_symbol G OB._gCurrentObject = Some go) by exact Hgo.
  g3. intros vf m2 C2. apply (ff_call _ _ _ _ _ _ _ _ E S1 Nv) in C2. clear S1 E1 Lc1 A. pose proof (en_keep _ _ C2 E) as E2. pose proof (e_go _ E2) as Lc2.
  assert (Ro : 0 <= oc /\ oc + 608 <= 4294967295) by (clear - Hk; unfold OW.NSLOT, OW.OSZ in *; lia).
  g5. intros v5 m3 C3. apply (near_step _ _ _ _ _ E2 (or_introl eq_refl) Sb) in C3 as (S3 & N3).
  pose proof (st_trans _ _ _ _ C2 S3) as S13. pose proof (en_keep _ _ S13 E) as E3. pose proof (e_go _ E3) as Lc3. clear C2 E2 Lc2 S3 Sb.
  destruct N3 as [-> | (j & Hj & -> & Pj)]; [ | unfold OW.slot_v in * ].
  all: g5.
  1: intros v6 m4 C4; match goal with S : Genv.find_symbol _ OB._bhvBowserCourseRedCoinStar = Some _ |- _ => apply (near_step _ _ _ _ _ E3 (or_intror eq_refl) S) in C4 as (S4 & N4); clear S end;
    pose proof (st_trans _ _ _ _ S13 S4) as S14; pose proof (en_keep _ _ S14 E) as E4; pose proof (e_go _ E4) as Lc4; clear S13 E3 Lc3 S4;
    (destruct N4 as [-> | (j4 & Hj4 & -> & Pj4)]; [ | unfold OW.slot_v in * ]).
  all: g5.
  all: match goal with S : Genv.find_symbol _ OB._sRedCoinHitbox = Some ?bh, L : Mem.load Mint32 ?mx pool (oc + 104) = Some ?v, E9 : EN ?mx, S9 : St PD ?m0 ?mx, V9 : ~ Mem.valid_block ?m0 _ |- _ =>
    intros x9 m9 C9; assert (R9 : Res m0 m9) by (refine (hit_step _ _ _ _ _ _ S9 E9 _ L S C9); nosl) end.
  all: unfold Post; evs; intros mf Fr.
  all:
    change (blocks_of_env G (PTree.set OB._dummyFloor (db, tptr (Tstruct OB._Surface noattr)) empty_env)) with [(db, 0, 4)] in Fr;
    cbn [Mem.free_list] in Fr; match type of Fr with match ?q with _ => _ end = _ => destruct q eqn:Fq; [ injection Fr as -> | discriminate Fr ] end;
    exact (res_free _ _ _ _ E R9 Nv Fq).
Qed.
End RUN.
