(* BoxPart.v -- the calls of the box's actions 1 and 4 that spawn ordinary children keep BoxRows.J_ and the box's cells: the  *)
(* rotating mark, the sound spawner, the triangles, the mist (BoxRows.mark_row, snd_row, tri_row, mist_row).                   *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Generated Require surface_load object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario spawn_sound.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WpKit SurfLeaves SurfRead.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjKit LidReal ObjDroplet BuddyCalls ObjStep ObjLoop ClearKeep BhvStep FpuFloor NativeSpawn NativeRun NativeBulk.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxRows BoxKid.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module OH := object_helpers.
Module BS := behavior_script.
Module BD := behavior_data.
Module NS := NativeSpawn.
Module NR := NativeRun.

Definition np (v : val) : Prop := forall b o, v <> Vptr b o.
Definition nof (t : type) : bool := match t with Tfloat _ _ | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => true | _ => false end.
Lemma np_i : forall i, np (Vint i). Proof. discriminate. Qed.
Lemma np_nptr : forall ch v, np v -> NativeBulk.nptr ch v.
Proof. intros ch v N P. destruct v; try (destruct ch; exact I). destruct (N _ _ eq_refl). Qed.
Local Opaque Mem.weak_valid_pointer.
Lemma nof_np : forall v t1 t2 m w, nof t2 = true -> sem_cast v t1 t2 m = Some w -> np w.
Proof.
  intros v t1 t2 m w N H b o ->. pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ H) as E. subst v.
  unfold sem_cast in H. destruct (classify_cast t1 t2) eqn:C; try discriminate H;
    repeat match type of H with (if ?x then _ else _) = _ => destruct x; try discriminate H end;
    destruct t2 as [ | [] [] | | [] | | | | | ]; try discriminate N; destruct t1 as [ | [] [] | | [] | | | | | ]; cbn in C; discriminate C.
Qed.
Lemma cst_np : forall m v t1 t2 (Q : val -> Prop), (np v \/ nof t2 = true) -> (forall w, np w -> Q w) -> cst m v t1 t2 Q.
Proof.
  intros m v t1 t2 Q N H.
  assert (G : forall w, sem_cast v t1 t2 m = Some w -> Q w).
  { intros w E. apply H. destruct N as [N | N]; [ exact (NR.np_cast _ _ _ _ _ E N) | exact (nof_np _ _ _ _ _ N E) ]. }
  unfold cst. destruct v; try exact G.
  - destruct t2 as [ | [] [] | | | | | | | ]; try exact G; match goal with |- if ?c then _ else _ => destruct c; [ apply H; apply np_i | exact G ] end.
  - destruct t2; try exact G. destruct (isp t1); [ | exact G ]. destruct N as [N | N]; [ destruct (N _ _ eq_refl) | discriminate N ].
Qed.
Lemma cst_int : forall m v t1 (Q : val -> Prop), np v -> (forall i, Q (Vint i)) -> cst m v t1 tint Q.
Proof.
  intros m v t1 Q N H. assert (G : forall w, sem_cast v t1 tint m = Some w -> Q w) by (intros w E; destruct (NR.i32_cast _ _ _ _ _ _ E N) as (i & ->); apply H).
  unfold cst, tint. destruct v; try exact G. destruct (sint t1); [ apply H | exact G ].
Qed.
Lemma bop_np : forall ge m op t1 t2 v1 v2 (Q : val -> Prop), classify_add t1 t2 = add_default -> NR.npb op t1 t2 = true -> (forall w, np w -> Q w) -> bop ge m op t1 t2 v1 v2 Q.
Proof.
  intros ge m op t1 t2 v1 v2 Q C N H.
  assert (G : forall w, sem_binary_operation ge op v1 t1 v2 t2 m = Some w -> Q w) by (intros w E; apply H; exact (NR.npb_ok _ _ _ N _ _ _ _ _ E)).
  unfold bop. rewrite C. destruct op; destruct v1, v2; try exact G;
    repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ibin ?a ?b ?c with _ => _ end] => destruct (ibin a b c) end;
    first [ exact G | apply H; apply np_i ].
Qed.
Lemma ld_np : forall m b z v m1, Mem.store Mint32 m b z v = Some m1 -> np v -> exists u, np u /\ Mem.load Mint32 m1 b z = Some u.
Proof. intros m b z v m1 S N. exists (Val.load_result Mint32 v). split; [ destruct v; try discriminate; exact N | exact (Mem.load_store_same _ _ _ _ _ _ S) ]. Qed.
(* a struct's field, by its composite: loaded, no pointer; a global's, stored *)
Lemma wp_set_fld : forall ge ce d x p pt sn sa f ty ch (Q : post) L m, (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 ce sn f d = true -> access_mode ty = By_value ch -> NR.npch ch = true -> (forall v, np v -> Q Out_normal (up x v L) m) ->
  wp ge empty_env (Sset x (Efield (Ederef (Etempvar p pt) (Tstruct sn sa)) f ty)) Q L m.
Proof.
  intros ge ce d x p pt sn sa f ty ch Q L m Hce F Am Nc H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (Nv : np v); [ | exists (up x v L); exact (conj (agree_up _ _ _ _ A) (H v Nv)) ]; inv E end.
  match goal with E : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv E end; cbn [typeof] in *;
    match goal with T : Tstruct _ _ = _ |- _ => first [ discriminate T | injection T as <- <- ] end.
  match goal with C : _ ! sn = Some _, X : field_offset _ _ _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F Hce C) in X; injection X as <- <- end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
  match goal with A1 : access_mode ty = By_value ?c, L1 : Mem.loadv ?c _ _ = Some _ |- _ => assert (c = ch) by congruence; subst c; exact (NR.load_np _ _ _ _ _ Nc L1) end.
Qed.
Lemma wp_asg_fld : forall ge ce d x bx sn sa f ty ch a2 (Q : post) L m, (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 ce sn f d = true -> access_mode ty = By_value ch -> nof ty = true -> Genv.find_symbol ge x = Some bx ->
  (forall z v m1, np v -> Mem.store ch m bx z v = Some m1 -> Q Out_normal L m1) ->
  wp ge empty_env (Sassign (Efield (Evar x (Tstruct sn sa)) f ty) a2) Q L m.
Proof.
  intros ge ce d x bx sn sa f ty ch a2 Q L m Hce F Am Nc Sx H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  match goal with E : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv E end; cbn [typeof] in *;
    match goal with T : Tstruct _ _ = _ |- _ => first [ discriminate T | injection T as <- <- ] end.
  match goal with C : _ ! sn = Some _, X : field_offset _ _ _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F Hce C) in X; injection X as <- <- end.
  match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
  cbn [typeof] in *. match goal with D : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv D; try match goal with M : access_mode (Tstruct _ _) = _ |- _ => discriminate M end end;
    try match goal with X : load_bitfield (Tstruct _ _) _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with E : eval_lvalue _ _ _ _ (Evar _ _) ?l _ _ |- _ => assert (l = bx) by (inv E; [ match goal with E1 : empty_env ! _ = Some _ |- _ => unfold empty_env in E1; rewrite PTree.gempty in E1; discriminate E1 end | congruence ]); subst l; clear E end.
  match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; try congruence end.
  match goal with A1 : access_mode ty = By_value ?c, S1 : Mem.storev ?c _ _ _ = Some _, C1 : sem_cast _ _ ty _ = Some _ |- _ =>
    assert (c = ch) by congruence; subst c; exact (H _ _ _ (nof_np _ _ _ _ _ Nc C1) S1) end.
Qed.
Lemma lsub0 : forall L, lsub [] L. Proof. intros L x v F. discriminate F. Qed.
Lemma kids_ok : forallb NS.kidc [BD._bhvRotatingExclamationMark; BD._bhvSoundSpawner; BD._bhvBreakBoxTriangle; BD._bhvWhitePuffExplosion] = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs0 : list (list Z)).
Hypothesis B : BoxRows.BX lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs0.
Notation oo := (k0 * OW.OSZ).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0).
Notation Kb := (BoxRows.Kb pool bco k0).
Notation CH := (NS.CH lp pool k0).
Definition Rl (a m : mem) : Prop := J_ m /\ Kb a m.
Definition mono (a b : mem) : Prop := forall j, CH j a -> CH j b.
Lemma kb_tr : forall a b c, Kb a b -> Kb b c -> Kb a c.
Proof using. intros a b c (A1 & A2) (B1 & B2). split; [ auto | ]. intros ch d v H L. exact (B2 ch d v H (A2 ch d v H L)). Qed.
Lemma rl_refl : forall a, J_ a -> Rl a a.
Proof using. intros a J. split; [ exact J | split; auto ]. Qed.
Lemma rl_cur : forall a m, Rl a m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
Proof using. intros a m (((_ & C & _) & _) & _). exact C. Qed.
Lemma rl_child : forall a m k ch d v m1, Rl a m -> CH k m -> NR.okd d (size_chunk ch) = true -> np v -> Mem.store ch m pool (k * OW.OSZ + d) v = Some m1 -> Rl a m1 /\ CH k m1.
Proof using All.
  intros a m k ch d v m1 (J & K) C O N S.
  destruct (BoxKid.box_put lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B m ch pool (k * OW.OSZ + d) v m1 J) as (J1 & K1 & M1); [ | exact S | ].
  - left. split; [ reflexivity | exists k, d; exact (conj C (conj eq_refl (conj O (np_nptr _ _ N)))) ].
  - exact (conj (conj J1 (kb_tr _ _ _ K K1)) (M1 k C)).
Qed.
Lemma rl_glob : forall a m id ch b z v m1, In id [NR.SEED; NR.MIST] -> Genv.find_symbol G id = Some b -> Rl a m -> np v -> Mem.store ch m b z v = Some m1 -> Rl a m1 /\ mono m m1.
Proof using All.
  intros a m id ch b z v m1 I Sb (J & K) N S.
  destruct (BoxKid.box_put lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B m ch b z v m1 J) as (J1 & K1 & M1); [ | exact S | ].
  - right. exists id. exact (conj I (conj Sb N)).
  - exact (conj (conj J1 (kb_tr _ _ _ K K1)) M1).
Qed.
Lemma rl_spawn : forall a m c i bsc v m1, Rl a m -> NS.kidc c = true -> Genv.find_symbol G c = Some bsc ->
  calls G OH._spawn_object [Vptr pool (Ptrofs.repr oo); Vint i; Vptr bsc Ptrofs.zero] m v m1 -> Rl a m1 /\ exists k, v = OW.slot_v pool k /\ CH k m1.
Proof using All.
  intros a m c i bsc v m1 (J & K) Kc Sb (b & fd & t & S & F & H).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so _ _ S F) in H.
  destruct (BoxKid.box_spawn lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B m c i bsc t m1 v J Kc Sb H) as (J1 & K1 & X).
  exact (conj (conj J1 (kb_tr _ _ _ K K1)) X).
Qed.
Theorem mark_ok : forall m va t m' vr, (exists i rb, va = [Vptr pool (Ptrofs.repr oo); Vint i; Vptr rb Ptrofs.zero] /\ Genv.find_symbol G BA._bhvRotatingExclamationMark = Some rb) ->
  J_ m -> eval_funcall function_entry2 G m (Internal OH.f_spawn_object) va t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m va t m' vr (i & rb & -> & Srb) J H.
  destruct (BoxKid.box_spawn lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs0 B m BD._bhvRotatingExclamationMark i rb t m' vr J ltac:(vm_compute; reflexivity) Srb H) as (J1 & K1 & _).
  exact (conj J1 K1).
Qed.

(* the random callees *)
Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => first [ ldk | intros ? _ ]
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- vK _ _ _ _ => unfold vK at 1
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- _ /\ _ => split; [ reflexivity | ] end.
Ltac cnv := lazymatch goal with |- forall v : val, sem_cast ?u ?a ?b ?mx = Some v -> _ => let v := fresh "v" in let E := fresh "E" in let N := fresh "N" in intros v E;
  first [ pose proof (nof_np u a b mx v eq_refl E) as N | assert (N : np v) by (apply (NR.np_cast _ _ _ _ _ E); first [ assumption | apply np_i | discriminate ]) ]; clear E; evs end.
Ltac bany := repeat (first [ lazymatch goal with |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _ end | lazymatch goal with |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro end ]; evs).
Ltac u1 := first [ stp | un1 | progress bany ]; evs.
Definition RD (a m : mem) (v : val) (m' : mem) : Prop := Rl a m' /\ mono m m' /\ np v.
Lemma ru_ok : forall a m v m', Rl a m -> calls G BS._random_u16 [] m v m' -> RD a m v m'.
Proof using All.
  intros a m v m' R (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12) BuddyCalls.dm_ru _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv.
  assert (M0 : mono m m) by (intros j C; exact C).
  assert (Kq : forall mc bg z v1 m1, Rl a mc /\ mono m mc -> Genv.find_symbol G BS._gRandomSeed16 = Some bg -> np v1 -> Mem.store Mint16unsigned mc bg z v1 = Some m1 -> Rl a m1 /\ mono m m1).
  { intros mc bg z v1 m1 (R1 & M1) Sg N S. destruct (rl_glob a mc BS._gRandomSeed16 _ bg z v1 m1 (or_introl eq_refl) Sg R1 N S) as (R2 & M2). split; [ exact R2 | ]. intros j C. exact (M2 j (M1 j C)). }
  pose proof (conj R M0) as Rm. clear R M0.
  fstart BS.f_random_u16.
  Ltac sd Kq := repeat first [ cnv | lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any; evs end
    | lazymatch goal with |- cst _ _ _ _ _ => apply cst_np; [ right; reflexivity | intros ? ?; evs ] end
    | lazymatch goal with |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ =>
        let m1 := fresh "mm" in let S := fresh "S" in intros m1 S;
        match goal with Fr : Rl _ _ /\ _, Sg : Genv.find_symbol _ _ = Some _ |- _ => let F' := fresh "Fr" in let Nv := fresh "Nv" in match type of S with Mem.store _ _ _ _ ?v1 = _ =>
          assert (Nv : np v1) by (first [ assumption | apply np_i ]); pose proof (Kq _ _ _ _ _ Fr Sg Nv S) as F'; clear Fr S Sg Nv end end end
    | u1 ].
  sd Kq; unfold Post, RD; evs; sd Kq; try (match goal with Fr : Rl _ _ /\ _ |- _ => destruct Fr; split; [ assumption | split; [ assumption | first [ assumption | apply np_i ] ] ] end).
Qed.
Lemma rf_ok : forall a m v m', Rl a m -> calls G BS._random_float [] m v m' -> RD a m v m'.
Proof using All.
  intros a m v m' R (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12) BuddyCalls.dm_rf _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv.
  fstart BS.f_random_float. stp. stp. stp. intros w m1 C. apply (ru_ok a m _ _ R) in C. evs. sany. stp. bany. apply cst_np; [ right; reflexivity | ]. intros u Nu. destruct C as (C1 & C2 & _). exact (conj C1 (conj C2 Nu)).
Qed.
Lemma r32_ok : forall a m d v m', Rl a m -> calls G OH._random_f32_around_zero [d] m v m' -> RD a m v m'.
Proof using All.
  intros a m d v m' R (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_rf32 _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv.
  fstart OH.f_random_f32_around_zero. stp. stp. intros w m1 C. apply (rf_ok a m _ _ R) in C. evs. stp. bany. apply cst_np; [ right; reflexivity | ]. intros u Nu. destruct C as (C1 & C2 & _). exact (conj C1 (conj C2 Nu)).
Qed.

Ltac npa := first [ assumption | apply np_i | discriminate ].
(* a store into the child *)
Ltac stc := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S;
  match type of S with Mem.store ?ch ?mc pool ?z ?v = Some _ => match goal with R : Rl ?a mc, C : CH ?k mc |- _ =>
    let f := eval pattern (k * OW.OSZ) in z in match f with ?g _ => let d := eval vm_compute in (g 0) in
      replace z with (k * OW.OSZ + d) in S by lia;
      let R' := fresh "R" in let C' := fresh "C" in
      destruct (rl_child a mc k ch d v m1 R C ltac:(vm_compute; reflexivity) ltac:(npa) S) as (R' & C');
      try (match ch with Mint32 => let L := fresh "Ls" in let u := fresh "u" in let Nu := fresh "Nu" in destruct (ld_np _ _ _ v _ S ltac:(npa)) as (u & Nu & L) end); clear R C S end end end; evs.
Ltac cnp := lazymatch goal with |- cst _ ?v _ _ _ => apply cst_np; [ first [ right; reflexivity | left; npa ] | intros ? ?; evs ] end.
Ltac csp := lazymatch goal with |- forall v, sem_cast (Vptr ?b ?o) _ _ _ = Some v -> _ =>
  let p := fresh "p" in let E := fresh "Ep" in intros p E; change (Some (Vptr b o) = Some p) in E; injection E as <- end.
Ltac syg := match goal with K : Genv.find_symbol ?g ?x = Some ?b0 |- forall b : block, Genv.find_symbol ?g ?x' = Some b -> _ => let b := fresh "b" in let E := fresh "E" in
    change x' with x; intros b E; rewrite K in E; injection E as <-
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ? end.
Ltac bnp := lazymatch goal with |- bop _ _ _ _ _ _ _ _ => apply bop_np; [ reflexivity | reflexivity | intros ? ?; evs ] end.
Ltac w1 := first [ lazymatch goal with |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any end | stp | progress (unfold vK at 1; evs) | syg | ldk | csp | lazymatch goal with |- _ = _ /\ _ => split; [ reflexivity | ] end | cnv | stc | cnp | bnp | lazymatch goal with |- forall v : val, Mem.load ?ch _ _ _ = Some v -> _ => match ch with Mint32 => fail 1 | _ => intros ? _ end | |- forall v : val, cst _ _ _ _ _ => intro end ].
Ltac ws := repeat (w1; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma ch_rng : forall k m, CH k m -> 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295.
Proof using. intros k m (H & _). unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
Lemma sc_ok : forall a m k v w m', Rl a m -> CH k m -> calls G OH._obj_scale [OW.slot_v pool k; v] m w m' -> Rl a m'.
Proof using All.
  intros a m k v w m' R C (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_scale _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv. pose proof (ch_rng k m C) as Ro. unfold OW.slot_v in H.
  fstart OH.f_obj_scale. ws. all: unfold Post; evs; assumption.
Qed.
Lemma dm_sxyz : (prog_defmap OH.prog) ! OH._obj_scale_xyz = Some (Gfun (Internal OH.f_obj_scale_xyz)).
Proof using. vm_compute. reflexivity. Qed.
Lemma sx_ok : forall a m k v1 v2 v3 w m', Rl a m -> CH k m -> calls G OH._obj_scale_xyz [OW.slot_v pool k; v1; v2; v3] m w m' -> Rl a m'.
Proof using All.
  intros a m k v1 v2 v3 w m' R C (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_sxyz _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv. pose proof (ch_rng k m C) as Ro. unfold OW.slot_v in H.
  fstart OH.f_obj_scale_xyz. ws. all: unfold Post; evs; assumption.
Qed.
(* after a call *)
Ltac spw := let v := fresh "v" in let m1 := fresh "mm" in let E := fresh in intros v m1 E;
  match type of E with calls _ _ [_; _; Vptr ?b _] _ _ _ => match goal with R : Rl ?a ?mc, Sb : Genv.find_symbol _ ?c = Some b |- _ => let R' := fresh "R" in let k := fresh "k" in let C := fresh "C" in let Ro := fresh "Ro" in
    let Kc := fresh in assert (Kc : NS.kidc c = true) by (vm_compute; reflexivity); destruct (rl_spawn a mc c _ b v m1 R Kc Sb E) as (R' & k & -> & C); clear R Sb E; pose proof (ch_rng k _ C) as Ro; unfold OW.slot_v; evs end end.
Ltac rnd ok := let v := fresh "v" in let m1 := fresh "mm" in let E := fresh in intros v m1 E;
  match goal with R : Rl ?a ?mc |- _ => apply (ok a mc) in E; [ | exact R ]; let R' := fresh "R" in let M := fresh "M" in let N := fresh "N" in destruct E as (R' & M & N); clear R;
    repeat match goal with C : CH ?k mc |- _ => apply M in C end; clear M end; evs.

Theorem snd_ok : forall m i t m' vr, J_ m -> eval_funcall function_entry2 G m (Internal spawn_sound.f_create_sound_spawner) [Vint i] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m i t m' vr J H. pose proof (rl_refl m J) as R. pose proof (rl_cur _ _ R) as Lc.
  pose proof (LidReal.Hcs lp H12) as Hcenv. pose proof (BoxRows.b_co B : Genv.find_symbol G spawn_sound._gCurrentObject = Some bco) as Sco.
  fstart spawn_sound.f_create_sound_spawner. ws. spw. ws.
  all: unfold Post; evs; assumption.
Qed.
(* the loops: what an iteration needs of the temps *)
Ltac lkn := match goal with S : lsub ?L0 ?L |- wp _ _ _ _ ?L _ => apply (wp_weak _ _ _ _ _ _ _ S); clear S end.
Theorem tri_ok : forall m v1 i2 v3 v4 t m' vr, np v4 -> J_ m -> eval_funcall function_entry2 G m (Internal BA.f_spawn_triangle_break_particles) [v1; Vint i2; v3; v4] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m v1 i2 v3 v4 t m' vr N4 J H. pose proof (rl_refl m J) as R.
  pose proof (LidReal.Hcs lp H12) as Hcenv. pose proof (BoxRows.b_co B : Genv.find_symbol G BA._gCurrentObject = Some bco) as Sco.
  fstart BA.f_spawn_triangle_break_particles. stp. stp.
  set (L0 := [(BA._triModel, Vint i2); (BA._triAnimState, v4)]).
  apply wp_loop with (I := fun L mx => lsub L0 L /\ Rl m mx); [ split; [ known | exact R ] | ].
  clear R. intros L mx (Hs & R). lkn. unfold L0. pose proof (rl_cur _ _ R) as Lc.
  stp. apply BuddyCalls.wp_if_any; [ stp | stp; unfold Post; evs; exact R ].
  ws. spw. clear Lc. ws. rnd ru_ok. ws. rnd ru_ok. ws. rnd r32_ok. ws. all: try (rnd rf_ok; ws).
  all: let v := fresh in let m1 := fresh in let E := fresh in intros v m1 E; match goal with R1 : Rl ?a ?mc, C1 : CH ?k ?mc |- _ => apply (sc_ok a mc k _ _ _ R1 C1) in E end.
  all: evs; sany; split; [ known | assumption ].
Qed.

Definition IT : list (ident * Z) := [(BA._bhvParam, 0); (BA._count, 1); (BA._model, 2); (BA._offsetY, 3); (BA._sizeBase, 12); (BA._sizeRange, 16)].
Lemma it_all : forallb (fun p => fo1 (prog_comp_env OH.prog) BA._SpawnParticlesInfo (fst p) (snd p)) IT = true.
Proof using. vm_compute. reflexivity. Qed.
Lemma it_ok : forall f d, In (f, d) IT -> fo1 (prog_comp_env OH.prog) BA._SpawnParticlesInfo f d = true.
Proof using. intros f d H. exact (proj1 (forallb_forall _ _) it_all (f, d) H). Qed.
Lemma ce_oh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof using H12. exact (ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12)). Qed.
Lemma inf_set : forall f d x p pt sa ty ch (Q : post) L m, In (f, d) IT -> access_mode ty = By_value ch -> NR.npch ch = true -> (forall v, np v -> Q Out_normal (up x v L) m) ->
  wp G empty_env (Sset x (Efield (Ederef (Etempvar p pt) (Tstruct BA._SpawnParticlesInfo sa)) f ty)) Q L m.
Proof using H12. intros f d x p pt sa ty ch Q L m I A N H. exact (wp_set_fld G _ d x p pt _ sa f ty ch Q L m ce_oh (it_ok f d I) A N H). Qed.
Lemma inf_asg : forall f d sa ty ch bx a2 (Q : post) L m, In (f, d) IT -> access_mode ty = By_value ch -> nof ty = true -> Genv.find_symbol G NR.MIST = Some bx ->
  (forall z v m1, np v -> Mem.store ch m bx z v = Some m1 -> Q Out_normal L m1) ->
  wp G empty_env (Sassign (Efield (Evar BA._sMistParticles (Tstruct BA._SpawnParticlesInfo sa)) f ty) a2) Q L m.
Proof using H12. intros f d sa ty ch bx a2 Q L m I A N S H. exact (wp_asg_fld G _ d _ bx _ sa f ty ch a2 Q L m ce_oh (it_ok f d I) A N S H). Qed.
(* a load from the particle record *)
Ltac inf := lazymatch goal with |- wp _ _ (Sset _ (Efield (Ederef (Etempvar OH._info _) _) ?f _)) _ _ _ =>
  match f with
  | OH._bhvParam => eapply (inf_set f 0); [ cbn; tauto | reflexivity | reflexivity | intros ? ?; evs ]
  | OH._count => eapply (inf_set f 1); [ cbn; tauto | reflexivity | reflexivity | intros ? ?; evs ]
  | OH._model => eapply (inf_set f 2); [ cbn; tauto | reflexivity | reflexivity | intros ? ?; evs ]
  | _ => sany end end.
Ltac cin := lazymatch goal with |- cst _ ?v tuchar tint _ => apply cst_int; [ assumption | intro; evs ] end.
Ltac wi := repeat (first [ inf | cin | w1 ]; rewrite ?add_repr; cbn [Z.add]; evs).
Lemma dm_part : (prog_defmap OH.prog) ! OH._cur_obj_spawn_particles = Some (Gfun (Internal OH.f_cur_obj_spawn_particles)).
Proof using. vm_compute. reflexivity. Qed.
Lemma part_ok : forall a m vi v m', Rl a m -> calls G OH._cur_obj_spawn_particles [vi] m v m' -> Rl a m'.
Proof using All.
  intros a m vi v m' R (bl & fd & t & S & F & H). rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_part _ _ S F) in H. clear S F bl fd.
  pose proof (LidReal.Hcs lp H12) as Hcenv. pose proof (BoxRows.b_co B : Genv.find_symbol G OH._gCurrentObject = Some bco) as Sco.
  fstart OH.f_cur_obj_spawn_particles. stp. inf.
  apply wp_mid with (R := fun o (_ : lenv) mx => o = Out_normal /\ mx = m); [ wi; split; reflexivity | ]. intros o1 L1 mx (-> & ->).
  apply wp_mid with (R := fun o (_ : lenv) mx => o = Out_normal /\ mx = m); [ wi; split; reflexivity | ]. intros o2 L2 mx (-> & ->).
  stp. sany.
  apply wp_loop with (I := fun (_ : lenv) mx => Rl a mx); [ exact R | ].
  clear R. intros L mx R. apply (wp_weak _ _ _ _ _ _ _ (lsub0 L)). pose proof (rl_cur _ _ R) as Lc.
  stp. apply BuddyCalls.wp_if_any; [ stp | stp; unfold Post; evs; exact R ].
  wi. rnd rf_ok. clear Lc. pose proof (rl_cur _ _ R0) as Lc. wi. spw. clear Lc. wi. rnd ru_ok. wi. rnd rf_ok. wi. rnd rf_ok. wi.
  let v1 := fresh in let m1 := fresh in let E := fresh in intros v1 m1 E; match goal with R1 : Rl ?a ?mc, C1 : CH ?k ?mc |- _ => apply (sx_ok a mc k _ _ _ _ _ R1 C1) in E end.
  evs. sany. assumption.
Qed.
Ltac asg := lazymatch goal with |- wp _ _ (Sassign (Efield _ ?f _) _) _ _ _ =>
  match goal with Sm : Genv.find_symbol _ NR.MIST = Some _, R : Rl ?a ?mc |- _ =>
    let d := match f with BA._count => constr:(1) | BA._offsetY => constr:(3) | BA._sizeBase => constr:(12) | BA._sizeRange => constr:(16) end in
    eapply (inf_asg f d); [ cbn; tauto | reflexivity | reflexivity | exact Sm | ];
    let S := fresh in let N := fresh in let R' := fresh "R" in intros ? ? ? N S; destruct (rl_glob a mc NR.MIST _ _ _ _ _ (or_intror (or_introl eq_refl)) Sm R N S) as (R' & _); clear R N S; evs end end.
Theorem mist_ok : forall m v1 v2 v3 t m' vr, J_ m -> eval_funcall function_entry2 G m (Internal BA.f_spawn_mist_particles_variable) [v1; v2; v3] t m' vr -> J_ m' /\ Kb m m'.
Proof using All.
  intros m v1 v2 v3 t m' vr J H. pose proof (rl_refl m J) as R. pose proof (LidReal.Hcs lp H12) as Hcenv.
  destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog BA._sMistParticles (Gvar BA.v_sMistParticles) (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (bx & Sm).
  change (Genv.find_symbol G NR.MIST = Some bx) in Sm.
  fstart BA.f_spawn_mist_particles_variable.
  repeat (first [ asg | lazymatch goal with |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply BuddyCalls.wp_if_any end | stp ]; evs).
  all: unfold vK at 1; evs; intros b Sb.
  all: repeat match goal with |- forall v, sem_cast _ _ _ _ = Some v -> _ => intros ? _ end; intros vr1 mz C; match goal with R1 : Rl ?a ?mc |- _ => apply (part_ok a mc _ _ _ R1) in C end; unfold Post; evs; exact C.
Qed.
End D.
Theorem mark_row_ok : BoxRows.mark_row lp bm bc oc0 SafeB pool la.
Proof using All. intros bco bcc k0 m0 st0 rs B m va t m' vr P J _ H. exact (mark_ok bco bcc k0 m0 st0 rs B m va t m' vr P J H). Qed.
Theorem snd_row_ok : BoxRows.snd_row lp bm bc oc0 SafeB pool la.
Proof using All. intros bco bcc k0 m0 st0 rs B m va t m' vr (i & ->) J _ H. exact (snd_ok bco bcc k0 m0 st0 rs B m i t m' vr J H). Qed.
Theorem tri_row_ok : BoxRows.tri_row lp bm bc oc0 SafeB pool la.
Proof using All. intros bco bcc k0 m0 st0 rs B m va t m' vr (v1 & i & v3 & v4 & -> & N) J _ H. exact (tri_ok bco bcc k0 m0 st0 rs B m v1 i v3 v4 t m' vr N J H). Qed.
Theorem mist_row_ok : BoxRows.mist_row lp bm bc oc0 SafeB pool la.
Proof using All. intros bco bcc k0 m0 st0 rs B m va t m' vr (v1 & v2 & v3 & ->) J _ H. exact (mist_ok bco bcc k0 m0 st0 rs B m v1 v2 v3 t m' vr J H). Qed.
End S.
