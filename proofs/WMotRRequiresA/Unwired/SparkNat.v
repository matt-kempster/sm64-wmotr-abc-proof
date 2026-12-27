(* ======================================================================= *)
(* SparkNat.v -- bhvSparkleSpawn's one native, and bhvSmallParticle's two    *)
(* (the plunge bubble's children, list 12 too), keep SpawnWalk's invariant   *)
(* from ANY list, list 12 too (ScriptHold's rows for a ring-12 slot).        *)
(*   A spawn with no free slot evicts list 12's head, which could be the     *)
(*   running slot itself; try_to_spawn_object looks at the free list first,  *)
(*   so it never evicts (LinkWalk.ROOM, SpawnWalk.spawn_wr).                 *)
(*   so_run     spawn_object with room                                       *)
(*   try_w      try_to_spawn_object, room or not                             *)
(*   spark_w    each of SNATS, with LinkWalk.RLim any number                 *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area behavior_data memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc SpawnNv BhvVM BhvStep RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require OtherTab ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
Module RA := RenderAnim.

Definition SPARKS : ident := behavior_data._bhvSparkleSpawn.
Definition SMALLP : ident := behavior_data._bhvSmallParticle.
Definition SLOOP : ident := BO._bhv_sparkle_spawn_loop.
Definition SPKS : list ident := [SPARKS; SMALLP].
Definition SBOD : list (ident * function) := [(SLOOP, BO.f_bhv_sparkle_spawn_loop); (BO._bhv_particle_init, BO.f_bhv_particle_init); (BO._bhv_particle_loop, BO.f_bhv_particle_loop)].
Definition SNATS : list ident := [SLOOP; BO._bhv_particle_init; BO._bhv_particle_loop].
(* ---- 1. the checks ---- *)
Definition nof (T : list (ident * nat * list ak)) : atab := map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) T ++ [].
Definition snm : list ident := [OH._obj_translate_xyz_random; OH._obj_scale_random; OH._random_float; OH._random_f32_around_zero; OH._random_u16;
  OH._obj_scale; OH._obj_scale_xyz; OH._obj_copy_pos_and_angle; OH._obj_copy_pos; OH._obj_copy_angle; OH._obj_mark_for_deletion;
  OH._obj_translate_xz_random; OH._find_water_level; BO._scale_bubble_sin].
Definition stb0 : list (ident * nat * list ak) := Eval vm_compute in filter (fun c => mem_i (fst (fst c)) snm) OtherTab.otab.
Lemma stb0_ok : forallb (w_ent_ok [] (nof stb0)) stb0 = true.
Proof. vm_compute. reflexivity. Qed.
Definition fst_s (s : statement) : statement := match s with Ssequence a _ => a | _ => Sskip end.
Definition snd_s (s : statement) : statement := match s with Ssequence _ b => b | _ => Sskip end.
Notation CEH := (prog_comp_env OH.prog).
Notation hchk sf rf s := (w_chk [] bset CEH (nof stb0) lrft [] [] (sf, []) [OH._behavior] [] [] rf s).
Notation SF1 := [OH._t'1; OH._obj].
Lemma so_chk : hchk SF1 false (snd_s (fst_s (fn_body OH.f_spawn_object))) = true /\ hchk SF1 true (snd_s (fn_body OH.f_spawn_object)) = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition TB : statement := match snd_s (fn_body OH.f_try_to_spawn_object) with Sifthenelse _ a _ => a | _ => Sskip end.
Lemma try_chk : hchk SF1 false (snd_s (fst_s TB)) = true /\ hchk SF1 true (snd_s TB) = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition TRY : ident := OH._try_to_spawn_object.
Definition btab : atab := (TRY, [any; any; any; any; AB]) :: nof stb0.
Lemma loop_chk : forallb (fun c => w_fun [] bset (prog_comp_env BO.prog) btab [TRY] false [] (snd c)) SBOD = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. the runs ---- *)
Section SPARK.
  Context {LM : RLim}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables R9 R4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WI := (WInv lp pool gB la fl gol k0 nb0 Q R9 R4).
  Notation WR := (WRel lp pool k0 nb0 Q []).
  Notation TW sf := (Tw lp pool gB k0 nb0 Q [] [] [] (sf, []) [OH._behavior] []).
  Notation AKW := (akw lp pool gB k0 nb0 Q []).
  Notation SLW := (slotw pool k0 Q []).
  Notation EE := (EI XA4 G nb0 pool gB [] empty_env).
  Lemma ee0 : EE.
  Proof. split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]. Qed.
  Lemma ceh_ext : cext G CEH.
  Proof. intros id co Hco. exact (linkorder_comp_env_extends lp _ id co (oLO lp H12 21 OH.prog eq_refl) Hco). Qed.
  Lemma nof_good : forall f ks, a_find f (nof stb0) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_good lp pool gB la fl gol k0 nb0 Q [] R9 R4 (nof stb0) lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. destruct (a_find_split stb0 [] f ks H) as [(i & Hin) | Hl']; [ | discriminate Hl' ].
    pose proof (proj1 (forallb_forall _ _) stb0_ok _ Hin) as Hc. unfold w_ent_ok, s_body in Hc.
    destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
    destruct ((prog_defmap p) ! f) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hc.
    left. exists fn, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
    - exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i p Hn) Edm Hs Hff).
    - intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
  Qed.
  (* a statement of the two bodies, checked *)
  Lemma h_stmt : forall le m s t le' m' out rf, exec_stmt function_entry2 G empty_env le m s t le' m' out -> hchk SF1 rf s = true -> TW SF1 le -> WI m ->
    WI m' /\ WR m m' /\ TW SF1 le' /\ (forall v ty, out = Out_return (Some (v, ty)) -> rf = true -> SLW v).
  Proof.
    intros le m s t le' m' out rf X C T I.
    exact (proj2 (proj1 (w_mutual lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] R9 R4 HQ eq_refl (nof stb0) lrft nof_good) _ _ _ _ _ _ _ _ X)
      CEH [] [] (SF1, []) [OH._behavior] [] [] rf ceh_ext C T ee0 I).
  Qed.
  Definition r_sem (fd : Clight.fundef) (ks : list ak) : Prop := forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
    Forall2 AKW ks vargs -> WI m -> ROOM pool fl m -> WI m' /\ WR m m' /\ SLW vres.
  (* a call of the one function that needs room *)
  Lemma h_call : forall le m f ks tys tr cc al t le' m' out, exec_stmt function_entry2 G empty_env le m (Scall (Some OH._t'1) (Evar f (Tfunction tys tr cc)) al) t le' m' out ->
    (forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> r_sem fd ks) ->
    w_args [] bset CEH [] [] (SF1, []) [OH._behavior] [] ks tys (map (sub []) al) = true -> TW SF1 le -> WI m -> ROOM pool fl m ->
    WI m' /\ WR m m' /\ TW SF1 le'.
  Proof.
    intros le m f ks tys tr cc al t le' m' out X Sem C T I R.
    assert (HL : SpawnNv.LV [] (Mem.nextblock m) empty_env).
    { split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ] ]. }
    destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL eq_refl X) as (b & fd & va & vr & S1 & F1 & A1 & Q1 & ->).
    pose proof (largs_sound lp pool gB Hp HgB k0 Hk0 nb0 Q [] HQ CEH ceh_ext [] [] (SF1, []) [OH._behavior] [] [] empty_env le m T ee0 al _ va ks A1 C) as Va.
    destruct (Sem b fd S1 F1 m va t m' vr Q1 Va I R) as (I' & R' & V). split; [ exact I' | split; [ exact R' | ] ]. cbn [set_opttemp].
    apply (tm_set lp pool gB k0 nb0 Q [] [] [] (SF1, []) [OH._behavior] [] le T OH._t'1 vr eq_refl); intros Hm; try discriminate Hm. exact V.
  Qed.
  Lemma ret_slot : forall out ty vr m, outcome_result_value out ty vr m -> (forall v t0, out = Out_return (Some (v, t0)) -> SLW v) -> SLW vr.
  Proof.
    intros out ty vr m Hor H b o E. subst vr. destruct out as [ | | | [[v' t']|] ]; cbn in Hor; try (destruct ty; try contradiction; discriminate Hor).
    destruct Hor as (_ & Hc). pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) as ->. exact (H _ _ eq_refl b o eq_refl).
  Qed.
  Lemma spawn_r : forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> r_sem fd [any; any; any; AB].
  Proof.
    intros b fd S F m va t m' vr Ev Va I R.
    destruct (spawn_wr lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] R9 R4 eq_refl b fd S F m va t m' vr Ev Va I R) as (A & B & C). exact (conj A (conj B (C eq_refl))).
  Qed.
  Lemma so_run : forall b fd, Genv.find_symbol G OH._spawn_object = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> r_sem fd [any; any; AB].
  Proof.
    intros b fd S F m va t m' vr Ev Va I R. assert (Efd : fd = Internal OH.f_spawn_object) by (refine (is_fn lp H12 21 _ _ _ _ _ S F); vm_compute; reflexivity).
    rewrite Efd in Ev. apply ObjAlloc.fcall_inv0 in Ev as (le & le' & out & Hb0 & Hx & Hr); [ | reflexivity ].
    pose proof (w_entry lp pool gB k0 nb0 Q [] [] [] (SF1, []) [OH._behavior] [] (fn_params OH.f_spawn_object) [any; any; AB] (fn_temps OH.f_spawn_object) va le eq_refl eq_refl eq_refl Va Hb0) as T.
    change (fn_body OH.f_spawn_object) with (Ssequence (Ssequence (fst_s (fst_s (fn_body OH.f_spawn_object))) (snd_s (fst_s (fn_body OH.f_spawn_object)))) (snd_s (fn_body OH.f_spawn_object))) in Hx.
    destruct so_chk as (C1 & C2).
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
    - apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | destruct (Hne eq_refl) ].
      destruct (h_call _ _ _ [any; any; any; AB] _ _ _ _ _ _ _ _ X3 spawn_r eq_refl T I R) as (I3 & R3 & T3).
      destruct (h_stmt _ _ _ _ _ _ _ false X4 C1 T3 I3) as (I1 & R1 & T1 & _). destruct (h_stmt _ _ _ _ _ _ _ true X2 C2 T1 I1) as (I2 & R2 & _ & V2).
      split; [ exact I2 | split; [ exact (wrel_trans _ _ _ _ _ _ _ _ _ (wrel_trans _ _ _ _ _ _ _ _ _ R3 R1) R2) | ] ]. exact (ret_slot _ _ _ _ Hr (fun v t0 E => V2 v t0 E eq_refl)).
    - exfalso. apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & _)]; [ apply RA.set_inv in X4 as (_ & _ & _ & _ & E) | inv X3 ]; congruence.
  Qed.
  (* the free list's test *)
  Lemma fo_nx : forall co, (genv_cenv G) ! OH._ObjectNode = Some co -> field_offset G OH._next (co_members co) = Errors.OK (96, Full).
  Proof. apply (RA.fo_ok_lift CEH); [ vm_compute; reflexivity | exact ceh_ext ]. Qed.
  Lemma ev_free : forall m le v, eval_expr G empty_env le m (Efield (Evar OH._gFreeObjectList (Tstruct OH._ObjectNode noattr)) OH._next (tptr (Tstruct OH._ObjectNode noattr))) v ->
    Mem.load Mint32 m fl 96 = Some v.
  Proof.
    intros m le v H. inv H. match goal with X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv X end;
      match goal with Ht : typeof _ = _ |- _ => cbn in Ht; try discriminate Ht end.
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
    match goal with Hf0 : field_offset _ _ (co_members ?co) = Errors.OK _, Hc : _ ! _ = Some ?co |- _ => rewrite (fo_nx _ Hc) in Hf0; injection Hf0; intros; subst end.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
    match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => apply RA.lv_gvar in X as (Sf & -> & ->); [ | apply PTree.gempty ] end.
    pose proof (eq_trans (eq_sym Hf) Sf) as Q0. injection Q0 as <-.
    match goal with Hd2 : deref_loc (typeof (Evar _ _)) _ _ _ _ _ |- _ => inv Hd2 end; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    match goal with Hd : Mem.loadv _ _ _ = _ |- _ => exact Hd end.
  Qed.
  Lemma room : forall m v ty b, Mem.load Mint32 m fl 96 = Some v -> sem_binary_operation G One v (tptr (Tstruct OH._ObjectNode noattr)) Vnullptr (tptr tvoid) m = Some b ->
    bool_val b ty m = Some true -> ty = tint -> ROOM pool fl m.
  Proof.
    intros m v ty b L E B ->. right. intros fs Fr ->. unfold OW.free_list, OW.ld32 in Fr. change OW.O_NEXT with 96 in Fr. rewrite OW.CM.load_eq, L in Fr.
    assert (Z0 : v = Vnullptr).
    { unfold OW.WFUEL in Fr. cbn [OW.free_from] in Fr. unfold OW.veqb in Fr. destruct (Val.eq v Vnullptr) as [X | X]; [ exact X | exfalso ].
      repeat match type of Fr with match ?x with _ => _ end = _ => destruct x; try discriminate Fr end. }
    subst v. cbn in E. injection E as <-. cbn in B. discriminate B.
  Qed.
  Lemma try_w : forall b fd, Genv.find_symbol G TRY = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem lp pool gB la fl gol k0 nb0 Q [] R9 R4 fd [any; any; any; any; AB] true.
  Proof.
    intros b fd S F m va t m' vr Ev Va I. assert (Efd : fd = Internal OH.f_try_to_spawn_object) by (refine (is_fn lp H12 21 _ _ _ _ _ S F); vm_compute; reflexivity).
    rewrite Efd in Ev. apply ObjAlloc.fcall_inv0 in Ev as (le & le' & out & Hb0 & Hx & Hr); [ | reflexivity ].
    pose proof (w_entry lp pool gB k0 nb0 Q [] [] [] (SF1, []) [OH._behavior] [] (fn_params OH.f_try_to_spawn_object) [any; any; any; any; AB] (fn_temps OH.f_try_to_spawn_object) va le eq_refl eq_refl eq_refl Va Hb0) as T.
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | apply RA.set_inv in X1 as (_ & _ & _ & _ & E); contradiction ].
    destruct (h_stmt _ _ _ _ _ _ _ false X1 eq_refl T I) as (I1 & R1 & T1 & _). apply RA.set_inv in X1 as (v & Ev1 & -> & -> & _). apply ev_free in Ev1.
    apply RA.if_inv in X2 as (w & c & Ec & Bc & X2). apply RA.ev_binop in Ec as (v1 & v2 & E1 & E2 & Ec). apply RA.ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
    apply RA.ev_cast in E2 as (v3 & E3 & Cc). apply RA.ev_const in E3. subst v3. cbn in Cc. injection Cc as <-.
    destruct c.
    2:{ apply RA.ret_inv in X2 as (-> & u & Eu & ->). apply RA.ev_cast in Eu as (v3 & E3 & Cc). apply RA.ev_const in E3. subst v3. cbn in Cc. injection Cc as <-.
        split; [ exact I | split; [ apply wrel_refl | intros _ ] ]. apply (ret_slot _ _ _ _ Hr). intros v0 t0 E. injection E as <- _. intros b0 o0 E. discriminate E. }
    pose proof (room m v _ w Ev1 Ec Bc eq_refl) as R. destruct try_chk as (C1 & C2).
    change (exec_stmt function_entry2 G empty_env (PTree.set OH._t'2 v le) m (Ssequence (Ssequence (fst_s (fst_s TB)) (snd_s (fst_s TB))) (snd_s TB)) t2 le' m' out) in X2.
    apply RA.seq_inv in X2 as [(t4 & le4 & m4 & t5 & X4 & X5) | (X4 & Hne)].
    - apply RA.seq_inv in X4 as [(t6 & le6 & m6 & t7 & X6 & X7) | (X6 & Hne)]; [ | destruct (Hne eq_refl) ].
      destruct (h_call _ _ _ [any; any; AB] _ _ _ _ _ _ _ _ X6 so_run eq_refl T1 I R) as (I3 & R3 & T3).
      destruct (h_stmt _ _ _ _ _ _ _ false X7 C1 T3 I3) as (I4 & R4' & T4 & _). destruct (h_stmt _ _ _ _ _ _ _ true X5 C2 T4 I4) as (I2 & R2 & _ & V2).
      split; [ exact I2 | split; [ exact (wrel_trans _ _ _ _ _ _ _ _ _ (wrel_trans _ _ _ _ _ _ _ _ _ R3 R4') R2) | intros _ ] ]. exact (ret_slot _ _ _ _ Hr (fun v0 t0 E => V2 v0 t0 E eq_refl)).
    - exfalso. apply RA.seq_inv in X4 as [(t6 & le6 & m6 & t7 & X6 & X7) | (X6 & _)]; [ apply RA.set_inv in X7 as (_ & _ & _ & _ & E) | inv X6 ]; congruence.
  Qed.
  (* THE NATIVE *)
  Theorem spark_w : forall c m t m' vr, In c SBOD -> eval_funcall function_entry2 G m (Internal (snd c)) [] t m' vr -> WI m -> WI m' /\ WR m m'.
  Proof.
    intros c m t m' vr Ic Ev I.
    assert (Good : forall f ks, a_find f btab = Some ks -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
      w_good lp pool gB la fl gol k0 nb0 Q [] R9 R4 btab [TRY] fd ks (mem_i f [TRY])).
    { intros f ks H b fd S F. right. unfold btab, a_find in H. cbn [find fst] in H. unfold mem_i. cbn [existsb]. rewrite orb_false_r. destruct (Pos.eqb TRY f) eqn:E.
      - apply Pos.eqb_eq in E. subst f. cbn [option_map snd] in H. injection H as <-. rewrite Pos.eqb_refl. exact (try_w b fd S F).
      - rewrite Pos.eqb_sym, E. intros m0 va t0 m1 v0 Ev0 Va I0.
        destruct (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] R9 R4 HQ eq_refl (nof stb0) lrft nof_good fd ks _ (nof_good f ks H b fd S F) m0 va t0 m1 v0 Ev0 Va I0) as (A & B & _).
        split; [ exact A | split; [ exact B | intros X; discriminate X ] ]. }
    assert (Gl : w_good lp pool gB la fl gol k0 nb0 Q [] R9 R4 btab [TRY] (Internal (snd c)) [] false).
    { left. eexists. eexists. split; [ reflexivity | split; [ | exact (proj1 (forallb_forall _ _) loop_chk c Ic) ] ]. intros id co Hco. exact (linkorder_comp_env_extends lp _ id co (oLO lp H12 9 BO.prog eq_refl) Hco). }
    destruct (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] R9 R4 HQ eq_refl btab [TRY] Good _ _ _ Gl m [] t m' vr Ev (Forall2_nil _) I) as (A & B & _). exact (conj A B).
  Qed.
End SPARK.
Lemma spark_fn : forall lp, linked12 lp -> forall f b fd, In f SNATS -> Genv.find_symbol (lp_ge lp) f = Some b -> Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
  exists c, In c SBOD /\ fd = Internal (snd c).
Proof.
  intros lp H12 f b fd I S F. unfold SNATS in I. cbn [In] in I. unfold SBOD. destruct I as [<- | [<- | [<- | []]]].
  - exists (SLOOP, BO.f_bhv_sparkle_spawn_loop). split; [ left; reflexivity | ]. refine (is_fn lp H12 9 _ _ _ _ _ S F). vm_compute. reflexivity.
  - exists (BO._bhv_particle_init, BO.f_bhv_particle_init). split; [ right; left; reflexivity | ]. refine (is_fn lp H12 9 _ _ _ _ _ S F). vm_compute. reflexivity.
  - exists (BO._bhv_particle_loop, BO.f_bhv_particle_loop). split; [ right; right; left; reflexivity | ]. refine (is_fn lp H12 9 _ _ _ _ _ S F). vm_compute. reflexivity.
Qed.
