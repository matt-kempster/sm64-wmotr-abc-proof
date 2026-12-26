(* ======================================================================= *)
(* StepCalls.v -- the callees of perform_air_quarter_step and                *)
(* perform_air_step, as footprints (SurfXf.fr) over their real bodies.       *)
(*   cp_run      vec3f_copy(d, s): d's three values are s's, d only          *)
(*   sset_run    vec3s_set(d, ..): the six bytes at d only                   *)
(*   ff_fr       find_floor: the result cell and find_floor's statics        *)
(*   vfc_fr      vec3f_find_ceil: the result cell and gNumCalls              *)
(*   wat_same    find_water_level: memory unchanged                          *)
(*   world, w_keep   what the wall and floor searches read is off Mario's    *)
(*               state and the statics, so his step does not change it       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario math_util level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay.
Import ListNotations.
Module MU := math_util.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).

Definition rgn (b0 : block) (lo sz : Z) : reg := fun b i => b = b0 /\ lo <= i < lo + sz.

(* a call whose arguments are read by hand *)
Lemma wp_call_ev : forall ge e opt g targs tres cc al (Q : post) L m, e ! g = None ->
  (forall le vargs, agree L le -> eval_exprlist ge e le m al targs vargs -> forall vres m', calls ge g vargs m vres m' ->
     Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
  wp ge e (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
Proof.
  intros ge e opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
  match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  exists (match opt with Some x => up x vres L | None => L end). split.
  - destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ].
  - match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (H _ _ A E) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
Qed.
(* an array read as a pointer *)
Lemma lv_arr : forall ge e le m a ty n v (P : block -> ptrofs -> Prop), typeof a = tarray ty n ->
  match a with Efield _ _ _ | Evar _ _ => True | _ => False end ->
  (forall b o bf, eval_lvalue ge e le m a b o bf -> bf = Full /\ P b o) -> eval_expr ge e le m a v -> exists b o, v = Vptr b o /\ P b o.
Proof.
  intros ge e le m a ty n v P T Sh LV H. destruct H; try contradiction. destruct (LV _ _ _ H) as (-> & K). rewrite T in H0.
  inv H0; match goal with A : access_mode _ = _ |- _ => try discriminate A end. eauto.
Qed.

(* ---- tactics for the runs ---- *)
Ltac vk := unfold vK; evs.
Ltac flat := change Archi.ptr64 with false in *; cbv iota in *.
Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Ltac keepst S := match type of S with Mem.store Mfloat32 _ ?b ?z (Vsingle ?f) = Some ?m' =>
    assert (Mem.load Mfloat32 m' b z = Some (Vsingle f)) by exact (Mem.load_store_same _ _ _ _ _ _ S) | _ => idtac end; carry S.

(* closed integer tests *)
Ltac ck := repeat match goal with |- context [Int.eq ?a ?b] =>
  let r := eval vm_compute in (Int.eq a b) in lazymatch r with true => idtac | false => idtac end; change (Int.eq a b) with r end; cbn [negb andb orb]; evs.
Ltac gkn := let v := fresh "v" in let E := fresh "E" in intros v E; try change Mptr with Mint32 in E;
  match type of E with Mem.load _ _ _ ?z = _ => let z' := eval vm_compute in z in change z with z' in E end;
  match goal with K : Mem.load ?ch ?m ?b ?z = Some _ |- _ => match type of E with Mem.load ch m b z = _ => rewrite K in E; injection E as <- end end; evs.
Ltac zst S := match type of S with Mem.store _ _ _ ?z _ = _ => let z' := eval vm_compute in z in change z with z' in S end.
Ltac bv := let b := fresh "b" in let E := fresh "E" in intros b E;
  match type of E with bool_val (Vint ?i) _ _ = _ => change (Some (negb (Int.eq i Int.zero)) = Some b) in E;
    let r := eval vm_compute in (negb (Int.eq i Int.zero)) in change (negb (Int.eq i Int.zero)) with r in E end; injection E as <-; cbv iota.
Ltac cmpv c := let r := eval vm_compute in c in let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch r with true => change (Some (Vint Int.one) = Some v) in E | false => change (Some (Vint Int.zero) = Some v) in E end; injection E as <-; evs.
Lemma ole_f : forall (ce : composite_env) m a w (A B : Prop), (forall g, w = Vsingle g -> Float32.cmp Cle a g = true -> A) -> B ->
  forall v, sem_binary_operation ce Ole (Vsingle a) tfloat w tfloat m = Some v -> cond v tint m A B.
Proof.
  intros ce m a w A B HA HB v H. destruct w; try discriminate H.
  match type of H with _ => change (Some (Val.of_bool (Float32.cmp Cle a f)) = Some v) in H end.
  injection H as <-. destruct (Float32.cmp Cle a f) eqn:E; [ exact (HA _ eq_refl E) | exact HB ].
Qed.
Lemma ole_b : forall ge m a w (A B : Prop), (forall g, w = Vsingle g -> Float32.cmp Cle a g = true -> A) -> B ->
  bop ge m Ole tfloat tfloat (Vsingle a) w (fun v => cond v tint m A B).
Proof. intros ge m a w A B HA HB. exact (ole_f ge m a w A B HA HB). Qed.
Ltac any1 := lazymatch goal with
  | |- bop _ _ Ole _ _ (Vsingle _) _ _ =>
      apply ole_b; [ let g := fresh "g" in let Eg := fresh "Eg" in let Cg := fresh "Cg" in intros g Eg Cg; first [ injection Eg as <- | subst ] | ]
  | |- forall v, sem_binary_operation _ Ole (Vsingle _) _ _ _ _ = Some v -> cond _ _ _ _ _ =>
      apply ole_f; [ let g := fresh "g" in let Eg := fresh "Eg" in let Cg := fresh "Cg" in intros g Eg Cg; first [ injection Eg as <- | subst ] | ]
  | |- cst _ _ _ _ _ => first [ apply cst_any; intros ? ]
  | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros ?
  | |- cond _ _ _ _ _ => apply cond_any
  | |- forall v, sem_binary_operation _ Oshl (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.shl a b)) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ Oand (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.and a b)) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ Oeq (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ => cmpv (Int.eq a b)
  | |- forall v, sem_binary_operation _ One (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ => cmpv (negb (Int.eq a b))
  | |- forall v, sem_cast (Vint ?a) _ (Tint IBool _ _) _ = Some v -> _ => cmpv (negb (Int.eq a Int.zero))
  | |- forall v, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v, sem_cast (Vsingle _) _ _ _ = Some v -> _ => fcast
  | |- forall b, bool_val (Vint _) _ _ = Some b -> _ => bv
  | |- forall m', Mem.store _ _ _ _ _ = Some m' -> _ => let m1 := fresh "ms" in let S := fresh "S" in intros m1 S; zst S; keepst S
  | |- _ /\ _ => split
  end; evs.
(* MarioState fields, by offset *)
Ltac fgt ge Hcm bm X d := eapply (get_g ge _ bm X _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm _ bm X); [ vm_compute; reflexivity | assumption ] | exact I | reflexivity | lia | clo; reflexivity | ].
Ltac fgte ge Hcm bm X d0 i := eapply (get_g ge _ bm X _ (d0 + 4 * i)); [ intros ? ? ? ? ? ?; eapply (el_lv ge Hcm _ bm X); [ vm_compute; reflexivity | lia | lia | assumption ] | exact I | reflexivity | lia | clo; reflexivity | ].
Ltac fpt ge Hcenv Hcm bm X d := eapply (put_g ge Hcenv _ bm X _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm _ bm X); [ vm_compute; reflexivity | assumption ] | reflexivity | lia | clo; reflexivity | ].
Ltac fpte ge Hcenv Hcm bm X d0 i := eapply (put_g ge Hcenv _ bm X _ (d0 + 4 * i)); [ intros ? ? ? ? ? ?; eapply (el_lv ge Hcm _ bm X); [ vm_compute; reflexivity | lia | lia | assumption ] | reflexivity | lia | clo; reflexivity | ].

Section CALLS.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).

Ltac keepstv S := match type of S with Mem.store ?ch _ ?b ?z ?w = Some ?m' =>
    assert (Mem.load ch m' b z = Some (Val.load_result ch w)) by exact (Mem.load_store_same _ _ _ _ _ _ S);
    cbn [Val.load_result] in * | _ => idtac end; carry S.
Ltac pst := let m1 := fresh "mp" in let S := fresh "S" in split; [ reflexivity | ]; evs; try fcast; intros m1 S; ofs S; keepstv S.
Ltac frl := repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end; frs.

(* ---- 1. vec3f_copy, vec3s_set ---- *)
Section CP.
Variables (m : mem) (bd bs : block) (od os : Z) (x y z : float32).
Hypothesis Rd : 0 <= od <= 1000000.
Hypothesis Rs : 0 <= os <= 1000000.
Hypothesis Vd : Mem.valid_block m bd.
Hypothesis Ne : bd <> bs.
Hypothesis Lx : Mem.load Mfloat32 m bs os = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bs (os + 4) = Some (Vsingle y).
Hypothesis Lz : Mem.load Mfloat32 m bs (os + 8) = Some (Vsingle z).
Theorem cp_run : forall t m' vr, evf m (Internal MU.f_vec3f_copy) [Vptr bd (Ptrofs.repr od); Vptr bs (Ptrofs.repr os)] t m' vr ->
  fr (rgn bd od 12) m m' /\ Mem.load Mfloat32 m' bd od = Some (Vsingle x)
  /\ Mem.load Mfloat32 m' bd (od + 4) = Some (Vsingle y) /\ Mem.load Mfloat32 m' bd (od + 8) = Some (Vsingle z).
Proof using All.
  intros t m' vr H. fstartv MU.f_vec3f_copy.
  match goal with A1 : Mem.alloc m 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (Nd : bF <> bd) by (intros ->; exact (NF Vd)). assert (Nd' : bd <> bF) by congruence.
  assert (Ns : bF <> bs) by (intros ->; exact (NF (load_valid _ _ _ _ _ Lx))). assert (Ns' : bs <> bF) by congruence.
  assert (Ne' : bs <> bd) by congruence.
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Lx) as Ax; pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Ly) as Ay;
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Lz) as Az.
  stp. stp. vk. pst. flat.
  stp. stp. stp. vk. ldk. evs. stp. stp. ldk. evs. stp. pst.
  stp. stp. stp. vk. ldk. evs. stp. stp. ldk. evs. stp. pst.
  stp. stp. stp. vk. ldk. evs. stp. stp. ldk. evs. stp. pst.
  stp. vk. unfold Post. evs. intros mf Hf.
  assert (Ff : fr (fun b' _ => b' = bF) mp2 mf).
  { eapply fr_impl; [ | exact (fr_frees _ _ _ Hf) ]. intros b' i _ I. inb I; congruence. }
  split.
  - apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al | ].
    eapply fr_trans; [ | eapply fr_impl; [ | exact Ff ]; intros b' i _ ->; right; exact NF ].
    unfold rgn. frl; first [ right; assumption | left; split; [ reflexivity | cbn [size_chunk] in *; lia ] ].
  - split; [ | split ]; (eapply fr_keep; [ exact Ff | | intros i _ E; exact (Nd' E) ]);
      match goal with K : Mem.load _ ?M ?bb ?z1 = Some ?w |- Mem.load _ ?M ?bb ?z2 = Some ?w => replace z2 with z1 by lia; exact K end.
Qed.
End CP.

Ltac sst := stp; stp; stp; vk; ldk; evs; stp; split; [ reflexivity | ]; evs; apply cst_any; let v := fresh "v" in let m1 := fresh "m" in let S := fresh "S" in intros v m1 S; ofs S; carry S.
Theorem sset_run : forall m bd od vx vy vz t m' vr, 0 <= od <= 100000000 -> Mem.valid_block m bd ->
  evf m (Internal MU.f_vec3s_set) [Vptr bd (Ptrofs.repr od); vx; vy; vz] t m' vr -> fr (rgn bd od 6) m m'.
Proof using HC Hcenv.
  intros m bd od vx vy vz t m' vr Rd Vd H. fstartv MU.f_vec3s_set.
  match goal with A1 : Mem.alloc m 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (Nd : bF <> bd) by (intros ->; exact (NF Vd)). assert (Nd' : bd <> bF) by congruence.
  stp. stp. vk. pst. flat.
  do 3 sst.
  stp. vk. unfold Post. evs. intros mf Hf. apply fr_frees in Hf.
  apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al | ].
  eapply fr_trans; [ | eapply fr_impl; [ | exact Hf ]; intros b' i _ I; inb I; subst; right; exact NF ].
  unfold rgn. frl; first [ right; assumption | left; split; [ reflexivity | cbn [size_chunk] in *; lia ] ].
Qed.

(* vec3f_copy as a footprint only: the source is any pointer *)
Theorem cp_fr : forall m bd od vs t m' vr, 0 <= od <= 100000000 -> Mem.valid_block m bd ->
  evf m (Internal MU.f_vec3f_copy) [Vptr bd (Ptrofs.repr od); vs] t m' vr -> fr (rgn bd od 12) m m'.
Proof using HC Hcenv.
  intros m bd od vs t m' vr Rd Vd H. fstartv MU.f_vec3f_copy.
  match goal with A1 : Mem.alloc m 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (Nd : bF <> bd) by (intros ->; exact (NF Vd)). assert (Nd' : bd <> bF) by congruence.
  stp. stp. vk. pst. flat.
  do 3 (stp; stp; stp; vk; ldk; evs; stp; apply wp_seta; intros ?; evs; stp; split; [ reflexivity | ]; evs; apply cst_any;
        let S := fresh "S" in intros ? ? S; ofs S; carry S).
  stp. vk. unfold Post. evs. intros mf Hf. apply fr_frees in Hf.
  apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al | ].
  eapply fr_trans; [ | eapply fr_impl; [ | exact Hf ]; intros b' i _ I; inb I; subst; right; exact NF ].
  unfold rgn. frl; first [ right; assumption | left; split; [ reflexivity | cbn [size_chunk] in *; lia ] ].
Qed.

(* ---- 2. what the searches read is off Mario's state and the statics ---- *)
Variable bm : block.
Definition W (b : block) : Prop := b = bm \/ is_static ge b.
Record world (m : mem) : Prop := {
  w_st : forall b, is_static ge b -> Mem.valid_block m b;
  w_pt : forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp -> Mem.valid_block m bp /\ ~ W bp;
  w_rg : forall c hd, wall_hd ge m c hd -> 0 <= c <= Ptrofs.max_unsigned;
  w_ls : forall hd, part_head ge m hd -> wf_list m W hd;
  w_sf : forall hd b o, part_head ge m hd -> on_list m hd (Vptr b o) -> Mem.valid_block m b /\ ~ W b }.
(* no wall of the cell of (x, z) pushes a point there, at any height *)
Definition quiet (m : mem) (x z : float32) : Prop := grid x z /\ exists c, cell_of x z = Some c /\ forall hd s y r,
  wall_hd ge m c hd -> on_list m hd s -> F32 y = true -> F32 r = true -> Float32.cmp Cle r f50 = true -> smiss m s x y z r.

Lemma wh_ph : forall m c hd, wall_hd ge m c hd -> 0 <= c <= Ptrofs.max_unsigned -> part_head ge m hd.
Proof.
  intros m c hd (id & bp & I & S & L) R. exists id, bp, (Ptrofs.repr c). split; [ exact I | split; [ exact S | ] ].
  cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by exact R. exact L.
Qed.

(* m0: the memory of the caller; mm: later, after changes to Mario's state,
   the statics and blocks m0 does not have *)
Section TR.
Variables m0 mm : mem.
Hypothesis WO : world m0.
Hypothesis Fr : fr (fun b _ => W b) m0 mm.
Definition Av (b : block) : Prop := W b \/ ~ Mem.valid_block m0 b.
Lemma tr_ld : forall ch b z, Mem.valid_block m0 b -> ~ W b -> Mem.load ch mm b z = Mem.load ch m0 b z.
Proof using Fr. intros ch b z V N. apply (fr_load _ _ _ _ _ _ Fr V). intros i _. exact N. Qed.
Lemma tr_wh : forall c hd, wall_hd ge mm c hd -> wall_hd ge m0 c hd.
Proof using WO Fr.
  intros c hd (id & bp & I & S & L). destruct (w_pt _ WO _ _ I S) as (V & N). rewrite (tr_ld _ _ _ V N) in L. exists id, bp. auto.
Qed.
Lemma tr_ph : forall hd, part_head ge mm hd -> part_head ge m0 hd.
Proof using WO Fr.
  intros hd (id & bp & o & I & S & L). destruct (w_pt _ WO _ _ I S) as (V & N). cbn [Mem.loadv] in L. rewrite (tr_ld _ _ _ V N) in L. exists id, bp, o. auto.
Qed.
Lemma tr_un : Mem.unchanged_on (keep m0 W) m0 mm.
Proof using Fr. eapply Mem.unchanged_on_implies; [ exact (proj2 Fr) | ]. intros b i (V & N) _. split; assumption. Qed.
Lemma tr_ol : forall hd s, part_head ge mm hd -> on_list mm hd s -> on_list m0 hd s.
Proof using WO Fr. intros hd s P. exact (on_list_back m0 W hd (w_ls _ WO _ (tr_ph _ P)) mm s tr_un). Qed.
Lemma tr_wf0 : forall (Q : block -> Prop) hd, (forall b, Mem.valid_block m0 b -> ~ W b -> ~ Q b) -> wf_list m0 W hd -> wf_list mm Q hd.
Proof using Fr.
  intros Q hd HQ H. induction H as [ | bn on nx V N L _ IH ]; [ constructor | ]. apply wf_cons with nx; [ exact (fr_valid _ _ _ _ Fr V) | exact (HQ _ V N) | | exact IH ].
  cbn [Mem.loadv] in *. rewrite (tr_ld _ _ _ V N). exact L.
Qed.
Lemma tr_wf : forall hd, part_head ge mm hd -> wf_list mm Av hd.
Proof using WO Fr. intros hd P. apply tr_wf0; [ intros b V N [K | K]; [ exact (N K) | exact (K V) ] | exact (w_ls _ WO _ (tr_ph _ P)) ]. Qed.
Lemma tr_world : world mm.
Proof using WO Fr.
  split.
  - intros b S. exact (fr_valid _ _ _ _ Fr (w_st _ WO _ S)).
  - intros id bp I S. destruct (w_pt _ WO _ _ I S) as (V & N). split; [ exact (fr_valid _ _ _ _ Fr V) | exact N ].
  - intros c hd H. exact (w_rg _ WO _ _ (tr_wh _ _ H)).
  - intros hd P. apply tr_wf0; [ auto | exact (w_ls _ WO _ (tr_ph _ P)) ].
  - intros hd b o P O. destruct (w_sf _ WO _ _ _ (tr_ph _ P) (tr_ol _ _ P O)) as (V & N). split; [ exact (fr_valid _ _ _ _ Fr V) | exact N ].
Qed.
Lemma tr_lists : lists_ok ge mm.
Proof using WO Fr.
  split; [ intros id bp I S; exact (proj1 (w_pt _ tr_world _ _ I S)) | ].
  intros c hd H. apply tr_wf0; [ intros b _ _ [] | ]. apply (w_ls _ WO). exact (wh_ph _ _ _ (tr_wh _ _ H) (w_rg _ WO _ _ (tr_wh _ _ H))).
Qed.
Lemma tr_quiet : forall x z, quiet m0 x z -> quiet mm x z.
Proof using WO Fr.
  intros x z (Gr & c & Ec & Q). split; [ exact Gr | ]. exists c. split; [ exact Ec | ]. intros hd s y r H O Fy Fr0 Hr.
  pose proof (tr_wh _ _ H) as H0. pose proof (wh_ph _ _ _ H (w_rg _ WO _ _ H0)) as P. pose proof (tr_ol _ _ P O) as O0.
  intros b o ->. destruct (Q hd _ y r H0 O0 Fy Fr0 Hr b o eq_refl) as (R & w & Wf & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  destruct (w_sf _ WO _ _ _ (tr_ph _ P) O0) as (V & N). unfold rd_wf in *. rewrite !CM.load_eq in *. rewrite !(tr_ld _ _ _ V N). exact Wf.
Qed.
End TR.
Lemma quiet_clean : forall m x y z r, quiet m x z -> F32 y = true -> F32 r = true -> Float32.cmp Cle r f50 = true -> clean ge m x y z r.
Proof. intros m x y z r (_ & c & Ec & Q) Fy Fr Hr c' hd s Ec' H O. rewrite Ec in Ec'. injection Ec' as <-. exact (Q hd s y r H O Fy Fr Hr). Qed.

(* ---- 3. the floor and ceiling searches ---- *)
Hypothesis Hffl : ffl_pinned ge.
Hypothesis Hfcl : fcl_pinned ge.
Hypothesis Rfc : resolves_to ge mario._find_ceil surface_collision.f_find_ceil.
Definition stat : reg := fun b _ => is_static ge b.
Section FIND.
Variables (m0 mm : mem) (bp : block) (op : Z).
Hypothesis WO : world m0.
Hypothesis Fr : fr (fun b _ => W b) m0 mm.
Hypothesis Np : ~ Mem.valid_block m0 bp.
Hypothesis Vp : Mem.valid_block mm bp.
Hypothesis Rp : 0 <= op <= 1000000.
Lemma fnd_st : forall b, is_static ge b -> Av m0 b /\ b <> bp.
Proof using WO Np. intros b S. split; [ left; right; exact S | intros ->; exact (Np (w_st _ WO _ S)) ]. Qed.
Lemma fnd_pt : forall id b, In id part_ids -> Genv.find_symbol ge id = Some b -> Mem.valid_block mm b /\ ~ Av m0 b.
Proof using WO Fr.
  intros id b I S. destruct (w_pt _ WO _ _ I S) as (V & N). split; [ exact (fr_valid _ _ _ _ Fr V) | intros [K | K]; [ exact (N K) | exact (K V) ] ].
Qed.
Theorem ff_fr : forall xv yv zv t m' vr, evf mm (Internal surface_collision.f_find_floor) [xv; yv; zv; Vptr bp (Ptrofs.repr op)] t m' vr ->
  (exists h, vr = Vsingle h) /\ fr (fun b i => rgn bp op 4 b i \/ is_static ge b) mm m'.
Proof using All.
  intros xv yv zv t m' vr H.
  destruct (ff_value_contract ge (Av m0) HC Hffl mm xv yv zv bp (Ptrofs.repr op) t m' vr (or_intror Np) Vp fnd_st fnd_pt (tr_wf m0 mm WO Fr) H)
    as (_ & _ & _ & (U & _) & _ & E). split; [ exact E | ].
  split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. eapply Mem.unchanged_on_implies; [ exact U | ].
  intros b i (V & N) _. split; [ exact V | ]. intros [(-> & R) | (id & sz & I & S & _)]; apply N.
  - left. rewrite Ptrofs.unsigned_repr in R by num. split; [ reflexivity | exact R ].
  - right. exists id. split; [ | exact S ]. unfold ff_cells in I. unfold ff_statics. cbn [In] in I |- *.
    destruct I as [E1 | [E1 | [E1 | []]]]; injection E1 as <- _; auto.
Qed.
Lemma stc_st : forall b, is_static_c ge b -> is_static ge b.
Proof. intros b (id & [<- | []] & Hs). eexists. split; [ | exact Hs ]. unfold ff_statics. cbn [In]. auto. Qed.
Theorem fc_fr : forall xv yv zv t m' vr, evf mm (Internal surface_collision.f_find_ceil) [xv; yv; zv; Vptr bp (Ptrofs.repr op)] t m' vr ->
  (exists h, vr = Vsingle h) /\ fr (fun b i => rgn bp op 4 b i \/ is_static ge b) mm m'.
Proof using All.
  intros xv yv zv t m' vr H.
  destruct (fc_value_contract ge (Av m0) HC Hfcl mm xv yv zv bp (Ptrofs.repr op) t m' vr (or_intror Np) Vp (fun b S => fnd_st b (stc_st b S)) fnd_pt (tr_wf m0 mm WO Fr) H)
    as (_ & _ & _ & (U & _) & _ & E). split; [ exact E | ].
  split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. eapply Mem.unchanged_on_implies; [ exact U | ].
  intros b i (V & N) _. split; [ exact V | ]. intros [(-> & R) | (id & lo & hi & I & S & _)]; apply N.
  - left. rewrite Ptrofs.unsigned_repr in R by num. split; [ reflexivity | exact R ].
  - right. apply stc_st. exists id. split; [ | exact S ]. unfold fc_cells in I. unfold fc_statics. cbn [In] in I |- *.
    destruct I as [E1 | []]; injection E1 as <- _ _; auto.
Qed.
End FIND.
Section VFC.
Variables (m0 mm : mem) (bp : block) (op : Z).
Hypothesis WO : world m0.
Hypothesis Fr : fr (fun b _ => W b) m0 mm.
Hypothesis Np : ~ Mem.valid_block m0 bp.
Hypothesis Vp : Mem.valid_block mm bp.
Hypothesis Rp : 0 <= op <= 1000000.
Lemma fc_fr0 : forall m, fr (fun b _ => W b) m0 m -> Mem.valid_block m bp -> forall xv yv zv t m' vr,
  evf m (Internal surface_collision.f_find_ceil) [xv; yv; zv; Vptr bp (Ptrofs.repr op)] t m' vr ->
  (exists h, vr = Vsingle h) /\ fr (fun b i => rgn bp op 4 b i \/ is_static ge b) m m'.
Proof using All. intros m F V. exact (fc_fr m0 m bp op WO F Np V Rp). Qed.
Lemma Rfc' : forall b fd, Genv.find_symbol ge mario._find_ceil = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal surface_collision.f_find_ceil.
Proof using Rfc. intros b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (Rfc _ _ S F). Qed.
Theorem vfc_fr : forall pv hv t m' vr, evf mm (Internal mario.f_vec3f_find_ceil) [pv; hv; Vptr bp (Ptrofs.repr op)] t m' vr ->
  fr (fun b i => rgn bp op 4 b i \/ is_static ge b) mm m'.
Proof using All.
  intros pv hv t m' vr H. fstartv mario.f_vec3f_find_ceil.
  stp. stp. apply wp_seta. intros ?. evs. stp. apply wp_seta. intros ?. evs.
  match goal with A1 : Mem.alloc mm 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end.
  assert (NF : ~ Mem.valid_block mm bF) by (eapply Mem.fresh_block_alloc; exact Al).
  stp. apply cst_any. intros ?. apply bop_any. intros ?. apply cst_any. intros ?. apply cst_any. intros ?.
  callee Rfc' m1 EV. apply (fc_fr0 mA) in EV as (_ & F1);
    [ | eapply fr_trans; [ exact Fr | eapply fr_alloc; exact Al ] | exact (fr_valid _ _ _ _ (fr_alloc (fun _ _ => False) _ _ _ _ Al) Vp) ].
  stp. unfold Post. evs. apply cst_any. intros ? mf Hf.
  apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al | ].
  eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; intros ? ? _ K; left; exact K | ].
  eapply fr_impl; [ | exact (fr_frees _ _ _ Hf) ]. intros b' i _ I. inb I; subst; right; exact NF.
Qed.
End VFC.
Lemma wat_nc : nc_chk (fn_body surface_collision.f_find_water_level) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem wat_same : forall m vargs t m' vr, evf m (Internal surface_collision.f_find_water_level) vargs t m' vr -> m' = m.
Proof using.
  intros m vargs t m' vr H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [surface_collision.f_find_water_level fn_vars] in Ha; inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (nc_walk _ _ _ _ _ _ _ _ _ Hx wat_nc) as -> end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end. reflexivity.
Qed.
End CALLS.
