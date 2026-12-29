(* NearBhv.v -- NearAny.near6, saying which slot is returned: NULL, or a listed slot whose oBehavior is the script asked for *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers memory.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FpuValue.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyCalls.
From SM64.Proofs.WMotRRequiresA Require BuddyFloat BuddyNear.
Import BuddyNear.
Import ListNotations.
Local Open Scope Z_scope.
Module GM := SM64.Generated.memory.
Local Opaque CM.load.

From SM64.Generated Require behavior_data.
Section NEAR6.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Let Hoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := cenv_of lp _ (linked12_LO_object_helpers lp H12).
Hypothesis Hsq : forall va m v m', calls G OH._sqrtf va m v m' -> m' = m.
Lemma dst6 : forall va m v m', calls G OH._dist_between_objects va m v m' -> m' = m.
Proof. exact (dst_mem lp H12 Hsq). Qed.
Lemma seg6 : forall b o m v m', calls G OH._segmented_to_virtual [Vptr b o] m v m' -> m' = m /\ v = Vptr b o.
Proof. exact (seg_real lp H12). Qed.
Lemma lst6 : forall b m v m', Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)) ->
  calls G OH._get_object_list_from_behavior [Vptr b Ptrofs.zero] m v m' -> m' = m /\ v = Vint (Int.repr 6).
Proof.
  intros b m v m' L (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_lst _ _ S F) in H. clear S F bl fd.
  Ltac shr := lazymatch goal with |- forall v, sem_binary_operation ?g Oshr (Vint ?a) ?t1 (Vint ?b) ?t2 ?m = Some v -> _ =>
    let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.shru a b)) = Some v) in E; injection E as <- end.
  change Ptrofs.zero with (Ptrofs.repr 0) in H. fstart OH.f_get_object_list_from_behavior.
  repeat first [ stp | ldk; evs | shr; evs | cmpv; evs | casb; evs
    | progress (change (Int.shru (Int.repr 393216) (Int.repr 24)) with (Int.repr 0); change (Int.shru (Int.repr 393216) (Int.repr 16)) with (Int.repr 6);
        change (Int.and (Int.repr 6) (Int.repr 65535)) with (Int.repr 6); ieq; unfold Val.of_bool, Vtrue, Vfalse; evs) ].
  all: try (unfold Post; evs; repeat first [ casb; evs ]; split; reflexivity).
Qed.

Section WALK.
Variables (pool la bl : block) (m : mem) (R6 : list Z).
Hypothesis Npl : pool <> la.
Hypothesis Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero).
Hypothesis Lbl : Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 393216)).
Hypothesis R6_ring : ring_i m pool la 6 = Some R6.
Notation HD := (Vptr la (Ptrofs.repr 624)).
Definition HB (k : Z) : Prop := Mem.load Mint32 m pool (k * OSZ + 524) = Some (Vptr bl Ptrofs.zero).
Definition nos (v : val) : Prop := v = Vint (Int.repr 0) \/ exists k, 0 <= k < NSLOT /\ v = slot_v pool k /\ In k R6 /\ HB k.
Definition env0 (dv cur c md : val) : lenv :=
  [(OH._obj, cur); (OH._listHead, HD); (OH._behaviorAddr, Vptr bl Ptrofs.zero); (OH._dist, dv); (OH._closestObj, c); (OH._minDist, md)].
Definition INV (dv : val) (L : lenv) (mm : mem) : Prop :=
  mm = m /\ exists prev cur n l c md, ring_from m pool la 624 prev cur n = Some l /\ incl l R6 /\ nos c /\ lsub (env0 dv cur c md) L.
Lemma slot_split : forall o k, slot_of o = Some k -> o = k * OSZ /\ 0 <= k < NSLOT.
Proof.
  intros o k H. unfold slot_of in H. destruct ((0 <=? o) && (o <? NSLOT * OSZ) && (o mod OSZ =? 0)) eqn:E; [ | discriminate H ]. injection H as <-.
  apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Z.eqb_eq in E3.
  unfold OSZ, NSLOT in *. pose proof (Z.div_mod o 608 ltac:(lia)). split; [ lia | ]. split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ].
Qed.
Lemma ring_step : forall prev cur n l, ring_from m pool la 624 prev cur n = Some l ->
  cur = HD /\ l = [] \/ exists k l' nx n', cur = slot_v pool k /\ 0 <= k < NSLOT /\ l = k :: l'
    /\ Mem.load Mint32 m pool (k * OSZ + 96) = Some nx /\ ring_from m pool la 624 cur nx n' = Some l'.
Proof.
  intros prev cur n l H. destruct n as [| n]; [ discriminate H | ]. cbn [ring_from] in H. destruct cur as [| | | | | b o]; try discriminate H.
  destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) 624) eqn:Eh.
  - apply andb_prop in Eh as (E1 & E2). destruct (eq_block b la) as [-> |]; [ | discriminate E1 ]. apply Z.eqb_eq in E2.
    destruct (veqb _ _); [ | discriminate H ]. injection H as <-. left. split; [ | reflexivity ]. rewrite <- E2, Ptrofs.repr_unsigned. reflexivity.
  - right. destruct (eq_block b pool) as [-> |]; [ | discriminate H ]. destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:Es; [ | discriminate H ].
    apply slot_split in Es as (Eo & Rk). rewrite Eo in H. unfold ld32 in H. rewrite !CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_PREV)) as [p|]; [ | discriminate H ]. destruct (Mem.load Mint32 m pool (k * OSZ + O_NEXT)) as [nx|] eqn:En; [ | discriminate H ].
    destruct (veqb p prev); [ | discriminate H ]. destruct (ring_from _ _ _ _ _ nx n) as [l'|] eqn:Er; [ | discriminate H ]. injection H as <-.
    assert (Ec : Vptr pool o = slot_v pool k) by (unfold slot_v; rewrite <- Eo, Ptrofs.repr_unsigned; reflexivity).
    exists k, l', nx, n. split; [ exact Ec | split; [ exact Rk | split; [ reflexivity | split; [ exact En | exact Er ] ] ] ].
Qed.
Lemma lv_next : forall le t ty b z, le ! t = Some (Vptr b (Ptrofs.repr z)) -> 0 <= z -> z + 96 <= 4294967295 ->
  LV G empty_env le m (Efield (Ederef (Etempvar t ty) (Tstruct OH._ObjectNode noattr)) OH._next (tptr (Tstruct OH._ObjectNode noattr))) b (Ptrofs.repr (z + 96)).
Proof.
  intros le t ty b z L Z0 Z1. replace (Ptrofs.repr (z + 96)) with (padd (Ptrofs.repr z) 96) by (unfold padd; rewrite Ptrofs.unsigned_repr by num; reflexivity).
  eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact fo_nx | exact Hoh ].
Qed.
Lemma lv_onext : forall le t ty b z, le ! t = Some (Vptr b (Ptrofs.repr z)) -> 0 <= z -> z + 96 <= 4294967295 ->
  LV G empty_env le m (Efield (Efield (Ederef (Etempvar t ty) (Tstruct OH._Object noattr)) OH._header (Tstruct OH._ObjectNode noattr)) OH._next (tptr (Tstruct OH._ObjectNode noattr))) b (Ptrofs.repr (z + 96)).
Proof.
  intros le t ty b z L Z0 Z1. replace (Ptrofs.repr (z + 96)) with (padd (padd (Ptrofs.repr z) 0) 96)
    by (unfold padd; rewrite (Ptrofs.unsigned_repr z) by num; rewrite Z.add_0_r, Ptrofs.unsigned_repr by num; reflexivity).
  eapply lv_fld; [ eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact fo_hd | exact Hoh ] | exact I | reflexivity | exact fo_nx | exact Hoh ].
Qed.

Lemma fo_bv : fo1 (prog_comp_env OH.prog) OH._Object OH._behavior 524 = true. Proof. vm_compute. reflexivity. Qed.
Lemma lv_bhv : forall le t ty b z T, le ! t = Some (Vptr b (Ptrofs.repr z)) -> 0 <= z -> z + 524 <= 4294967295 ->
  LV G empty_env le m (Efield (Ederef (Etempvar t ty) (Tstruct OH._Object noattr)) OH._behavior T) b (Ptrofs.repr (z + 524)).
Proof.
  intros le t ty b z T L Z0 Z1. replace (Ptrofs.repr (z + 524)) with (padd (Ptrofs.repr z) 524) by (unfold padd; rewrite Ptrofs.unsigned_repr by num; reflexivity).
  eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact fo_bv | exact Hoh ].
Qed.
Lemma eq_k : forall mm v t1 t2 r, sem_binary_operation G Oeq v (tptr t1) (Vptr bl Ptrofs.zero) (tptr t2) mm = Some r -> r = Vfalse \/ v = Vptr bl Ptrofs.zero.
Proof.
  intros mm v t1 t2 r E. unfold sem_binary_operation, sem_cmp in E. cbn [classify_cmp typeconv tptr] in E. unfold cmp_ptr in E.
  destruct Archi.ptr64 eqn:A64; [ discriminate A64 | ]. unfold Val.cmpu_bool in E. rewrite A64 in E.
  destruct v as [| i | | | | b o]; try discriminate E.
  - destruct (_ && _) in E; [ | discriminate E ]. cbn in E. injection E as <-. left. reflexivity.
  - destruct (eq_block b bl) as [-> | N].
    + destruct (_ && _) in E; [ | discriminate E ]. cbn in E. injection E as <-. destruct (Ptrofs.eq o Ptrofs.zero) eqn:Q; [ right | left; reflexivity ].
      rewrite (Ptrofs.same_if_eq _ _ Q). reflexivity.
    + destruct (_ && _) in E; [ | discriminate E ]. cbn in E. injection E as <-. left. reflexivity.
Qed.
Lemma cst_pp : forall mm v t1 a1 t2 a2 (K : val -> Prop), K v -> cst mm v (Tpointer t1 a1) (Tpointer t2 a2) K.
Proof.
  intros mm v t1 a1 t2 a2 K H. unfold cst. destruct v; try (intros v' E; cbn in E; first [ discriminate E | injection E as <-; exact H ]); exact H.
Qed.
Lemma add_head : forall t2 v, sem_binary_operation G Oadd (Vptr la Ptrofs.zero) (tptr (Tstruct OH._ObjectNode noattr)) (Vint (Int.repr 6)) t2 m = Some v ->
  t2 = tuint -> v = HD.
Proof.
  intros t2 v E ->. change (sem_binary_operation G Oadd (Vptr la Ptrofs.zero) (tptr (Tstruct OH._ObjectNode noattr)) (Vint (Int.repr 6)) tuint m)
    with (sem_add_ptr_int G (Tstruct OH._ObjectNode noattr) Unsigned (Vptr la Ptrofs.zero) (Vint (Int.repr 6))) in E.
  unfold sem_add_ptr_int in E.
  assert (Sz : sizeof G (Tstruct OH._ObjectNode noattr) = 104) by exact (sz1_lift _ _ _ _ sz_node Hoh).
  rewrite Sz in E. injection E as <-. reflexivity.
Qed.

(* one object's test: the best so far is kept, or becomes this object *)
Definition after (k : Z) (dv cur c md : val) : post := fun o L mm => o = Out_normal /\ mm = m /\
  exists c' md', lsub (env0 dv cur c' md') L /\ (c' = c /\ md' = md \/ c' = cur /\ HB k).
Ltac fin1 := unfold after; split; [ reflexivity | split; [ reflexivity | do 2 eexists; split; [ known | auto ] ] ].
Ltac sb1 := lazymatch goal with
  | |- wp _ _ (Sset OH._closestObj _) _ _ _ => stp
  | |- wp _ _ (Sset _ _) _ _ _ => sany
  | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs
  | _ => u1 end.
Definition f_test : statement := match fn_body OH.f_cur_obj_find_nearest_object_with_behavior with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Sloop (Ssequence _ (Ssequence s _)) _) _))))) => s | _ => Sskip end.

Lemma test_any : forall dv k c md L, 0 <= k < NSLOT -> lsub (env0 dv (slot_v pool k) c md) L -> wp G empty_env f_test (after k dv (slot_v pool k) c md) L m.
Proof.
  intros dv k c md L Rk Ls. apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold slot_v. let s := eval cbv beta iota delta [f_test fn_body OH.f_cur_obj_find_nearest_object_with_behavior Swhile] in f_test in change f_test with s.
  set (Q := after _ _ _ _). unfold env0. stp.
  pose proof Rk as Rk'. unfold NSLOT, OSZ in Rk'.
  eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 524))).
  { intros le A. apply lv_bhv; [ apply A; cbn [fnd]; clo; reflexivity | unfold OSZ; lia | unfold OSZ; lia ]. }
  { exact I. } { reflexivity. }
  intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). evs.
  apply wp_if; [ exact Hcenv | ]. evs. unfold bop. cbn [classify_add typeconv].
  destruct v; intros r Er; apply eq_k in Er; (destruct Er as [-> | Hv]; [ unfold Vfalse; evs; ieq; evs; unfold Q; stp; fin1 | try discriminate Hv ]).
  injection Hv as -> ->.
  match goal with |- cond ?r ?t ?mm ?A ?B => enough (A /\ B) as [WA WB] by (unfold cond; destruct r; first [ destruct (sint t); [ destruct (Int.eq _ _) | ] | idtac ]; try assumption; intros [|] _; assumption) end.
  split; [ | unfold Q; stp; fin1 ].
  repeat sb1.
  all: try (unfold Q; fin1).
  all: intros w m1 C; apply dst6 in C; subst m1; evs; repeat sb1; unfold Q; fin1.
Qed.
Theorem find_any : forall db t m' vr, eval_funcall function_entry2 G m (Internal OH.f_cur_obj_find_nearest_object_with_behavior) [Vptr bl Ptrofs.zero; Vptr db Ptrofs.zero] t m' vr ->
  (exists v, Mem.store Mfloat32 m db 0 v = Some m') /\ nos vr.
Proof.
  intros db t m' vr H. fstart OH.f_cur_obj_find_nearest_object_with_behavior.
  stp. stp. stp. intros w m1 C. apply seg6 in C as (-> & ->). evs. stp. stp. stp. repeat first [ casb; evs | fop | stp ].
  intros w m1 C. apply (lst6 _ _ _ _ Lbl) in C as (-> & ->). evs. stp. stp. intros bgl Sg. evs. pose proof (Lgl bgl Sg) as Lg. ldk. evs. stp.
  intros v E. apply add_head in E; [ | reflexivity ]. subst v. evs.
  (* obj = listHead->next *)
  pose proof R6_ring as Rg. unfold ring_i, ld32 in Rg. rewrite CM.load_eq in Rg. change (Z.of_nat 6 * NODESZ) with 624 in Rg.
  destruct (Mem.load Mint32 m la (624 + O_NEXT)) as [nx|] eqn:Ln; [ | discriminate Rg ]. change (624 + O_NEXT) with (624 + 96) in Ln.
  stp. stp. eapply (wp_setl G empty_env _ _ Mint32 la (Ptrofs.repr (624 + 96))).
  { intros le A. apply lv_next; [ apply A; cbn [fnd]; clo; reflexivity | lia | lia ]. }
  { exact I. } { reflexivity. }
  intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by num. rewrite Ln in Lv. injection Lv as <-. evs.
  stp. apply cst_pp. evs.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists c md, nos c /\ lsub [(OH._dist, Vptr db Ptrofs.zero); (OH._closestObj, c); (OH._minDist, md)] L).
  - unfold Swhile. apply (wp_loop G empty_env (INV (Vptr db Ptrofs.zero))).
    + split; [ reflexivity | ]. exists HD, nx, WFUEL, R6. do 2 eexists. split; [ exact Rg | split; [ intros x Hx; exact Hx | split; [ left; reflexivity | known ] ] ].
    + clear nx Ln Rg. intros L mm (-> & prev & cur & n & l & c & md & Rf & Il & B & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold env0.
      destruct (ring_step _ _ _ _ Rf) as [(-> & ->) | (k & l' & nx & n' & -> & Rk & -> & Ln & Rf')].
      * stp. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vfalse. evs. stp.
        split; [ reflexivity | split; [ reflexivity | ] ]. exists c, md. split; [ exact B | known ].
      * pose proof Rk as Rk'. unfold NSLOT, OSZ in Rk', Ln.
        stp. unfold slot_v at 1. stp. cp. rewrite (proj2 (Pos.eqb_neq _ _) Npl). cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp.
        apply wp_mid with (R := fun o L1 mm => o = Out_normal /\ mm = m /\ exists c' md', nos c' /\ lsub (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c' md') L1).
        { change (wp G empty_env f_test (fun o L1 mm => o = Out_normal /\ mm = m /\ exists c' md', nos c' /\ lsub (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c' md') L1)
            (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c md) m).
          eapply wp_impl; [ apply (test_any (Vptr db Ptrofs.zero) k c md _ Rk); intros x v F; exact F | ]. intros o L1 mm (Eo & Em & c' & md' & Ls & D). repeat (split; [ assumption | ]).
          exists c', md'. split; [ destruct D as [(-> & _) | (-> & Hb)]; [ exact B | right; exists k; exact (conj Rk (conj eq_refl (conj (Il k (or_introl eq_refl)) Hb))) ] | exact Ls ]. }
        intros o L1 mm (-> & -> & c' & md' & B' & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L B c md. unfold env0, slot_v.
        stp. eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 96))).
        { intros le A. apply lv_onext; [ apply A; cbn [fnd]; clo; reflexivity | unfold OSZ; lia | unfold OSZ; lia ]. }
        { exact I. } { reflexivity. }
        intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). change (k * OSZ) with (k * 608) in Lv. rewrite Ln in Lv. injection Lv as <-. evs.
        stp. apply cst_pp. evs. stp. split; [ reflexivity | ]. exists (slot_v pool k), nx, n', l', c', md'.
        split; [ exact Rf' | split; [ intros x Hx; exact (Il x (or_intror Hx)) | split; [ exact B' | unfold env0; known ] ] ].
  - intros o L mm (-> & -> & c & md & B & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. stp. stp.
    split; [ reflexivity | ]. apply cst_any. intros w m1 S. change (Ptrofs.unsigned Ptrofs.zero) with 0 in S. stp. unfold Post. evs.
    assert (Fin : (exists v, Mem.store Mfloat32 m db 0 v = Some m1) /\ nos c) by (split; [ exists w; exact S | exact B ]).
    apply cst_pp. exact Fin.
Qed.
End WALK.

Theorem near6 : forall pool la bl m R6 t m' vr, pool <> la -> Mem.valid_block m la -> Mem.valid_block m pool ->
  (forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.valid_block m b /\ Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero)) ->
  Mem.valid_block m bl -> Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 393216)) -> ring_i m pool la 6 = Some R6 ->
  eval_funcall function_entry2 G m (Internal OH.f_cur_obj_nearest_object_with_behavior) [Vptr bl Ptrofs.zero] t m' vr ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m' /\ nos pool bl m R6 vr.
Proof.
  intros pool la bl m R6 t m' vr Npl Vla Vp Hg Vb Lb Rg H.
  pattern vr, m'. match goal with |- ?Q vr m' => refine (fn_wpv G OH.f_cur_obj_nearest_object_with_behavior [Vptr bl (Ptrofs.repr 0)] m t m' vr Q H _) end. clear H.
  intros e m1 Al. unfold OH.f_cur_obj_nearest_object_with_behavior in Al |- *. cbn [fn_vars fn_body fn_params fn_return] in Al |- *. inv Al.
  match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end. match goal with X : Mem.alloc m 0 _ = (?mm, ?bb) |- _ => rename X into A; rename bb into db; rename mm into m1 end.
  change (sizeof G tfloat) with 4 in A. pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as Nv.
  set (P := fun (b : block) (_ : Z) => Mem.valid_block m b).
  assert (U1 : Mem.unchanged_on P m m1) by exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A).
  assert (KL : forall ch b z v, Mem.valid_block m b -> Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v) by (intros ch b z v V L; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U1 (fun _ _ => V) L)).
  match goal with |- wp _ _ _ ?q _ _ => set (Post := q) end. evs. stp. stp. stp. intros w m2 (bf & fd & t2 & S & F & H).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_fnd _ _ S F) in H. clear S F bf fd.
  assert (R1 : ring_i m1 pool la 6 = Some R6).
  { unfold ring_i in *. unfold ld32 in *. rewrite CM.load_eq in *. destruct (Mem.load Mint32 m la _) as [nx|] eqn:Ln; [ | discriminate Rg ]. rewrite (KL _ _ _ _ Vla Ln).
    assert (K : forall n nx l pb po, ring_from m pool la (Z.of_nat 6 * NODESZ) (Vptr pb po) nx n = Some l -> ring_from m1 pool la (Z.of_nat 6 * NODESZ) (Vptr pb po) nx n = Some l).
    2:{ exact (K _ _ _ _ _ Rg). }
    clear Ln Rg nx. induction n as [| n IH]; intros nx l pb po Q; [ discriminate Q | ].
    cbn [ring_from] in Q |- *. destruct nx as [| | | | | b o]; try discriminate Q. destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) (Z.of_nat 6 * NODESZ)).
    - unfold ld32 in *. rewrite CM.load_eq in *. destruct (Mem.load Mint32 m la (Z.of_nat 6 * NODESZ + O_PREV)) as [pp|] eqn:Lp; [ rewrite (KL _ _ _ _ Vla Lp); exact Q | ].
      cbn [veqb] in Q; discriminate Q.
    - destruct (eq_block b pool) as [-> |]; [ | discriminate Q ]. destruct (slot_of (Ptrofs.unsigned o)); [ | discriminate Q ]. unfold ld32 in *. rewrite !CM.load_eq in *.
      destruct (Mem.load Mint32 m pool (Ptrofs.unsigned o + O_PREV)) as [p|] eqn:Lp; [ | discriminate Q ]. destruct (Mem.load Mint32 m pool (Ptrofs.unsigned o + O_NEXT)) as [nx|] eqn:Lx; [ | discriminate Q ].
      rewrite (KL _ _ _ _ Vp Lp), (KL _ _ _ _ Vp Lx). destruct (veqb p (Vptr pb po)); [ | discriminate Q ]. destruct (ring_from m pool la _ (Vptr pool o) nx n) as [l'|] eqn:E; [ | discriminate Q ].
      rewrite (IH _ _ _ _ E). exact Q. }
  destruct (find_any pool la bl m1 R6 Npl (fun b Sb => KL _ _ _ _ (proj1 (Hg b Sb)) (proj2 (Hg b Sb))) (KL _ _ _ _ Vb Lb) R1 db t2 m2 w H) as ((vd & Sd) & Res).
  assert (U2 : Mem.unchanged_on P m1 m2) by (apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sd); intros i _ V; exact (Nv V)).
  evs. stp. stp. unfold Post. evs. apply cst_pp. intros mf Fr.
  assert (Fr' : Mem.free m2 db 0 4 = Some mf).
  { change (blocks_of_env G (PTree.set OH._dist (db, tfloat) empty_env)) with [(db, 0, 4)] in Fr. cbn [Mem.free_list] in Fr. destruct (Mem.free m2 db 0 4); [ exact Fr | discriminate Fr ]. }
  split; [ | destruct Res as [E0 | (j & Rj & Ej & Ij & Hj)]; [ left; exact E0 | right; exists j; split; [ exact Rj | split; [ exact Ej | split; [ exact Ij | ] ] ] ];
    unfold HB in *; rewrite <- Hj; symmetry; exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 Vp (fun _ _ => Vp)) ]. refine (Mem.unchanged_on_trans _ _ _ _ U1 (Mem.unchanged_on_trans _ _ _ _ U2 _)). apply (Mem.free_unchanged_on _ _ _ _ _ _ Fr'). intros i _ V. exact (Nv V).
Qed.
End NEAR6.
