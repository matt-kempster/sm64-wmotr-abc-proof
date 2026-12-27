(* ======================================================================= *)
(* MpiBreak (GOAL 2, 2026-12-25): interact_breakable's handler row, PROVED *)
(* from the generated bodies.                                              *)
(*                                                                         *)
(* determine_interaction by value (di_val): it returns an integer; one     *)
(* that passes the handler's test (& 0x8F) comes only from an attacking or *)
(* an airborne action, and INT_HIT_FROM_BELOW (128) only when the action   *)
(* is not ACT_SLIDE_KICK and vel[1] < 0 is false.  So the handler either   *)
(* keeps every value cell, or, in an action that is no pole / cannon one,  *)
(*   - ACT_PUNCHING becomes ACT_MOVE_PUNCHING (both grounded), and / or    *)
(*   - vel[1] := +0 on a hit from below (HeightMoveCatalog.S_slow).        *)
(* bounce_off_object (pos[1] := the box's top) is never called: its case   *)
(* INT_HIT_FROM_ABOVE = 64 is outside the 0x8F test.                       *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Reals Lra Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors.
From SM64.Generated Require mario level_update object_list_processor interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal.
From SM64.Proofs.WMotRRequiresA Require InteractFoot InteractPole MpiKeep CollWalk FloorBound ObjLoop.
From SM64.Proofs Require AudioBodies MtxfBody.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(* ---- constant int expressions ---- *)
Fixpoint cev (e : expr) : option int :=
  match e with
  | Econst_int i t => if IF.teq t tint then Some i else None
  | Ebinop op a b t =>
      if IF.teq t tint then
        match cev a, cev b with
        | Some x, Some y =>
            match op with
            | Oshl => if Int.ltu y Int.iwordsize then Some (Int.shl x y) else None
            | Oor => Some (Int.or x y)
            | _ => None
            end
        | _, _ => None
        end
      else None
  | _ => None
  end.

Lemma cev_ok : forall ge le m e i, cev e = Some i ->
  typeof e = tint /\ forall v, eval_expr ge empty_env le m e v -> v = Vint i.
Proof.
  intros ge le m. induction e; intros z H; cbn [cev] in H; try discriminate H.
  - destruct (IF.teq t tint) eqn:T; [| discriminate H]. apply IF.teq_ok in T. subst t. injection H as <-.
    split; [reflexivity |]. intros v Hv. exact (ev_const _ _ _ _ _ _ _ Hv).
  - destruct (IF.teq t tint) eqn:T; [| discriminate H]. apply IF.teq_ok in T. subst t.
    destruct (cev e1) as [x |]; [| discriminate H]. destruct (cev e2) as [y |]; [| discriminate H].
    destruct (IHe1 x eq_refl) as (T1 & V1). destruct (IHe2 y eq_refl) as (T2 & V2).
    split; [reflexivity |]. intros v Hv. apply ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    rewrite (V1 _ E1), (V2 _ E2), T1, T2 in E3.
    destruct b; try discriminate H.
    + injection H as <-. cbn in E3. injection E3 as <-. reflexivity.
    + destruct (Int.ltu y Int.iwordsize) eqn:L; [| discriminate H]. injection H as <-.
      cbn in E3. unfold sem_shl, sem_shift in E3. cbn in E3. rewrite L in E3. injection E3 as <-. reflexivity.
Qed.

(* the check, as a boolean (an int's vm normal form carries its range proof) *)
Definition cevb (e : expr) (z : int) : bool := match cev e with Some x => Int.eq x z | None => false end.
Lemma cevb_ok : forall e z, cevb e z = true -> cev e = Some z.
Proof.
  intros e z H. unfold cevb in H. destruct (cev e) as [x |]; [| discriminate H].
  apply Int.same_if_eq in H. subst x. reflexivity.
Qed.

(* x & (constant), x an unsigned temp *)
Lemma ev_mask : forall ge le m x e z i v, cevb e z = true -> le ! x = Some (Vint i) ->
  eval_expr ge empty_env le m (Ebinop Oand (Etempvar x tuint) e tuint) v -> v = Vint (Int.and i z).
Proof.
  intros ge le m x e z i v Hc Hx Hv. apply cevb_ok in Hc. destruct (cev_ok ge le m e z Hc) as (T & V).
  apply ev_binop in Hv as (v1 & v2 & E1 & E2 & E3). apply ev_temp in E1. rewrite Hx in E1. injection E1 as <-.
  rewrite (V _ E2), T in E3. cbn in E3. injection E3 as <-. reflexivity.
Qed.

Ltac mask Ev z Hx :=
  lazymatch type of Ev with
  | eval_expr ?G _ ?L ?M (Ebinop Oand (Etempvar ?x tuint) ?e tuint) ?v =>
      let H := fresh in
      assert (H : cevb e z = true) by (vm_compute; reflexivity);
      apply (ev_mask G L M x e z _ v H Hx) in Ev; clear H; subst v
  end.

(* x == z, x an unsigned temp *)
Lemma ev_eqc : forall ge le m x z i v, le ! x = Some (Vint i) ->
  eval_expr ge empty_env le m (Ebinop Oeq (Etempvar x tuint) (Econst_int z tint) tint) v ->
  v = Val.of_bool (Int.eq i z).
Proof.
  intros ge le m x z i v Hx Hv.
  apply ev_binop in Hv as (v1 & v2 & E1 & E2 & E3). apply ev_temp in E1. rewrite Hx in E1. injection E1 as <-.
  apply ev_const in E2. subst v2. cbn in E3. injection E3 as <-. reflexivity.
Qed.

Lemma ev_castb : forall ge le m e v t, eval_expr ge empty_env le m (Ecast e t) v ->
  exists v1, eval_expr ge empty_env le m e v1 /\ sem_cast v1 (typeof e) t m = Some v.
Proof.
  intros ge le m e v t H. inv H; [eauto |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
Qed.

Lemma bv_int : forall n t m b, t = tint \/ t = tuint -> bool_val (Vint n) t m = Some b -> b = negb (Int.eq n Int.zero).
Proof. intros n t m b [-> | ->] H; cbn in H; injection H as <-; reflexivity. Qed.
Lemma bv_bool : forall x m b, bool_val (Val.of_bool x) tint m = Some b -> b = x.
Proof. intros x m b H. destruct x; cbn in H; injection H as <-; reflexivity. Qed.

(* m->vel[1] is inside the struct *)
Lemma vel1 : 0 <= 72 /\ 0 < IF.esz tfloat /\ 0 <= Int.signed (Int.repr 1)
  /\ 72 + IF.esz tfloat * Int.signed (Int.repr 1) + IF.esz tfloat <= 1024.
Proof. vm_compute. repeat split; discriminate. Qed.

Ltac le_s :=
  repeat first [ rewrite PTree.gss
               | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity) ].

(* t := (x == z1) ? 1 : (bool)(x == z2), both false *)
Definition or2 (t x : ident) (z1 z2 : int) : statement :=
  Sifthenelse (Ebinop Oeq (Etempvar x tuint) (Econst_int z1 tint) tint)
    (Sset t (Econst_int (Int.repr 1) tint))
    (Sset t (Ecast (Ebinop Oeq (Etempvar x tuint) (Econst_int z2 tint) tint) tbool)).
Lemma or2_no : forall ge t x z1 z2 i le m tr le' m' out, le ! x = Some (Vint i) ->
  Int.eq i z1 = false -> Int.eq i z2 = false ->
  exec_stmt function_entry2 ge empty_env le m (or2 t x z1 z2) tr le' m' out ->
  le' = PTree.set t (Vint Int.zero) le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge t x z1 z2 i le m tr le' m' out Hx E1 E2 H. unfold or2 in H.
  apply if_inv in H as (v & b & Ev & Bv & H). rewrite (ev_eqc _ _ _ _ _ _ _ Hx Ev), E1 in Bv.
  apply (bv_bool false) in Bv. subst b.
  apply set_inv in H as (w & Ew & -> & -> & ->). apply ev_castb in Ew as (w1 & Ew & Cw).
  rewrite (ev_eqc _ _ _ _ _ _ _ Hx Ew), E2 in Cw. cbn in Cw. injection Cw as <-. auto.
Qed.

(* the parts of determine_interaction *)
Definition di_big : statement :=
  match fn_body INT.f_determine_interaction with
  | Ssequence _ (Ssequence _ (Ssequence a _)) => a | _ => Sskip end.
Definition di_last : statement :=
  match fn_body INT.f_determine_interaction with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence a _))) => a | _ => Sskip end.
Lemma di_shape : fn_body INT.f_determine_interaction =
  Ssequence (Sset INT._interaction (Econst_int (Int.repr 0) tint))
    (Ssequence (Sset INT._action (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._action tuint))
       (Ssequence di_big (Ssequence di_last (Sreturn (Some (Etempvar INT._interaction tuint)))))).
Proof. reflexivity. Qed.

(* interaction only ever set to a constant of L; m, action never set *)
Definition ds_set (L : list Z) (x : ident) (a : expr) : bool :=
  if Pos.eqb x INT._interaction
  then match cev a with Some z => IF.zmem (Int.unsigned z) L | None => false end
  else negb (Pos.eqb x INT._m) && negb (Pos.eqb x INT._action).
Definition ds_call (o : option ident) (a : expr) (al : list expr) : bool :=
  match o, a with
  | Some x, Evar fid (Tfunction _ _ _) =>
      Pos.eqb fid INT._mario_obj_angle_to_object && negb (Pos.eqb x INT._m) && negb (Pos.eqb x INT._action)
      && negb (Pos.eqb x INT._interaction)
  | _, _ => false
  end.
Definition ds_chk (L : list Z) (s : statement) : bool :=
  AudioBodies.lw_chk (ds_set L) (fun _ _ => false) ds_call s.

Ltac eqc Ev i Hx :=
  lazymatch type of Ev with
  | eval_expr ?G _ ?L ?M (Ebinop Oeq (Etempvar ?x tuint) (Econst_int ?z tint) tint) ?v =>
      let H := fresh in
      assert (H : L ! x = Some (Vint i)) by (first [exact Hx | le_s; exact Hx]);
      apply (ev_eqc G L M x z i v H) in Ev; clear H; subst v
  end.

Section MB.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
  Notation NP := (fun _ : Z => False).
  Notation KV := (KV bm pb NP).
  Notation GN := (GN lp).
  Notation VG := (VG lp bm pb NP).
  Notation VM := (VM lp bm pb NP).
  Notation xs := (exec_stmt function_entry2 ge empty_env).

  Lemma vg_moa : VG INT._mario_obj_angle_to_object.
  Proof. apply (vg_of_kg lp bm pb Hbm Hpb NP 0); [lia | intros ? [] |]. intros m G. apply (IF.kg_moa lp H12); [exact Hbm | unfold IF.NSL; lia | intros ? []]. Qed.
  Lemma vg_ps : VG INT._play_sound.
  Proof. apply (vg_of_kg lp bm pb Hbm Hpb NP 0); [lia | intros ? [] |]. intros m G. apply (IF.kg_ps lp H12); [exact Hbm | unfold IF.NSL; lia | intros ? []]. Qed.
  Lemma vg_csh : VG INT._set_camera_shake_from_hit.
  Proof. apply (vg_of_kg lp bm pb Hbm Hpb NP 0); [lia | intros ? [] |]. intros m G. apply (IF.kg_csh lp H12); [exact Hbm | unfold IF.NSL; lia | intros ? []]. Qed.
  Lemma vm_msfv : VM INT._mario_set_forward_vel.
  Proof.
    refine (vm_body lp H12 bm pb Hbm Hpb NP [] [] _ mario.f_mario_set_forward_vel _
              (IF.fun_mario lp H12 _ _ IF.dm_msfv) eq_refl eq_refl ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) _ _); intros g [].
  Qed.

  (* ==================================================================== *)
  (* determine_interaction, by value                                       *)
  (* ==================================================================== *)
  Definition DS (a : int) (L : list Z) (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero) /\ le ! INT._action = Some (Vint a)
    /\ exists i, le ! INT._interaction = Some (Vint i) /\ In (Int.unsigned i) L.

  Lemma ds_walk : forall a L le m s t le' m' out, xs le m s t le' m' out ->
    ds_chk L s = true -> DS a L le -> GN m -> KV m m' /\ DS a L le'.
  Proof.
    intros a L le m s t le' m' out Hx Hc HP G.
    destruct (AudioBodies.lw_walk ge empty_env (fun m1 => KV m m1 /\ GN m1) (DS a L)
                (ds_set L) (fun _ _ => false) ds_call) with
      (e1 := empty_env) (le := le) (m := m) (s := s) (t := t) (le' := le') (m' := m') (out := out)
      as ((A & _) & B); auto.
    - intros id e le0 m1 v Hs (P1 & P2 & i & P3 & P4) _ Ev. unfold ds_set in Hs.
      destruct (Pos.eqb id INT._interaction) eqn:Ei.
      + apply Pos.eqb_eq in Ei. subst id. destruct (cev e) as [z |] eqn:Ez; [| discriminate Hs].
        rewrite (proj2 (cev_ok ge le0 m1 e z Ez) _ Ev).
        split; [le_s; exact P1 |]. split; [le_s; exact P2 |].
        exists z. split; [apply PTree.gss | exact (IF.zmem_in _ _ Hs)].
      + apply Pos.eqb_neq in Ei. apply andb_prop in Hs as [N1 N2].
        apply negb_true_iff, Pos.eqb_neq in N1. apply negb_true_iff, Pos.eqb_neq in N2.
        split; [rewrite PTree.gso by congruence; exact P1 |].
        split; [rewrite PTree.gso by congruence; exact P2 |].
        exists i. split; [rewrite PTree.gso by congruence; exact P3 | exact P4].
    - intros. discriminate.
    - intros o e al le0 m1 t0 le1 m2 out0 Hok (P1 & P2 & i & P3 & P4) Hx0 (A & B).
      unfold ds_call in Hok. destruct o as [x |]; [| discriminate Hok].
      destruct e; try discriminate Hok. destruct t1; try discriminate Hok.
      apply andb_prop in Hok as [Hok N3]. apply andb_prop in Hok as [Hok N2]. apply andb_prop in Hok as [N0 N1].
      apply Pos.eqb_eq in N0. subst.
      apply negb_true_iff, Pos.eqb_neq in N1. apply negb_true_iff, Pos.eqb_neq in N2. apply negb_true_iff, Pos.eqb_neq in N3.
      apply call_inv in Hx0 as (tya & tyr & cco & vf & vargs & fd & vres & _ & Evf & _ & Hff & _ & Hcall & -> & _).
      destruct (CollWalk.evf ge m1 le0 _ _ vf Evf eq_refl) as (bf & Hsf & ->).
      pose proof (vg_moa bf fd Hsf Hff _ _ _ _ _ B Hcall) as C.
      split; [exact (conj (kv_trans _ _ _ _ _ _ A C) (kv_gn _ _ _ _ _ _ C B)) |]. cbn [set_opttemp].
      split; [rewrite PTree.gso by congruence; exact P1 |].
      split; [rewrite PTree.gso by congruence; exact P2 |].
      exists i. split; [rewrite PTree.gso by congruence; exact P3 | exact P4].
    - split; [apply kv_refl | exact G].
  Qed.

  Lemma seq_n : forall le m s1 s2 t le' m' out, xs le m (Ssequence s1 s2) t le' m' out ->
    IP.sl s1 = true -> exists t1 le1 m1 t2, xs le m s1 t1 le1 m1 Out_normal /\ xs le1 m1 s2 t2 le' m' out.
  Proof.
    intros le m s1 s2 t le' m' out H Hs. apply seq_inv in H as [H | (H & N)]; [exact H |].
    exfalso. exact (N (IP.sl_normal _ _ _ _ _ _ _ _ _ H Hs)).
  Qed.
  Ltac sq H Ha :=
    apply seq_n in H; [| vm_compute; reflexivity];
    let t1 := fresh "t" in let le1 := fresh "le" in let m1 := fresh "m" in let t2 := fresh "t" in
    destruct H as (t1 & le1 & m1 & t2 & Ha & H).

  Ltac sqn H Ha L M :=
    apply seq_n in H; [| vm_compute; reflexivity];
    let t1 := fresh "t" in let t2 := fresh "t" in
    destruct H as (t1 & L & M & t2 & Ha & H).

  Ltac dschk H L N :=
    lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
      assert (N : ds_chk L s = true) by (vm_compute; reflexivity) end.
  Ltac vkchk H vg vm N :=
    lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
      assert (N : vk_chk vg vm s = true) by (vm_compute; reflexivity) end.

  Definition SKi : int := Int.repr 25168042.

  (* a slide kick answers INT_SLIDE_KICK *)
  Lemma big_sk : forall le m t le' m' out, le ! INT._action = Some (Vint SKi) ->
    xs le m di_big t le' m' out -> le' ! INT._interaction = Some (Vint (Int.repr 16)).
  Proof.
    intros le m t le' m' out Ha H. cbv [di_big INT.f_determine_interaction fn_body] in H.
    apply if_inv in H as (v & b & Ev & Bv & H).
    mask Ev (Int.repr 8388608) Ha.
    apply bv_int in Bv; [| right; reflexivity]. replace b with true in H by (rewrite Bv; vm_compute; reflexivity). clear Bv b.
    (* PUNCHING, MOVE_PUNCHING, JUMP_KICK *)
    sq H A. sq A HA1.
    match type of HA1 with exec_stmt _ _ _ ?L ?M _ ?T ?L' ?M' ?O =>
      change (xs L M (or2 INT._t'10 INT._action (Int.repr 8389504) (Int.repr 8389719)) T L' M' O) in HA1 end.
    apply (or2_no ge INT._t'10 INT._action (Int.repr 8389504) (Int.repr 8389719) SKi _ _ _ _ _ _ Ha eq_refl eq_refl) in HA1 as (-> & -> & _).
    apply if_inv in A as (v & b & Ev & Bv & A). apply ev_temp in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
    cbn in Bv. injection Bv as <-.
    apply set_inv in A as (w & Ew & -> & -> & _). apply ev_castb in Ew as (w1 & Ew & Cw).
    eqc Ew SKi Ha.
    replace (Int.eq SKi (Int.repr 25168044)) with false in Cw by reflexivity. cbn in Cw. injection Cw as <-.
    apply if_inv in H as (v & b & Ev & Bv & H). apply ev_temp in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
    cbn in Bv. injection Bv as <-.
    (* GROUND_POUND, TWIRLING *)
    sq H A.
    match type of A with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Ha2 : L ! INT._action = Some (Vint SKi)) by (le_s; exact Ha); generalize dependent L end.
    intros L2 A Ha2.
    match type of A with exec_stmt _ _ _ ?L ?M _ ?T ?L' ?M' ?O =>
      change (xs L M (or2 INT._t'9 INT._action (Int.repr 8390825) (Int.repr 276826276)) T L' M' O) in A end.
    apply (or2_no ge INT._t'9 INT._action (Int.repr 8390825) (Int.repr 276826276) SKi _ _ _ _ _ _ Ha2 eq_refl eq_refl) in A as (-> & -> & _).
    apply if_inv in H as (v & b & Ev & Bv & H). apply ev_temp in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
    cbn in Bv. injection Bv as <-.
    (* GROUND_POUND_LAND, TWIRL_LAND *)
    sq H A.
    match type of A with exec_stmt _ _ _ ?L ?M _ ?T ?L' ?M' ?O =>
      change (xs L M (or2 INT._t'8 INT._action (Int.repr 8389180) (Int.repr 411042360)) T L' M' O) in A end.
    apply (or2_no ge INT._t'8 INT._action (Int.repr 8389180) (Int.repr 411042360) SKi) in A as (-> & -> & _); [| le_s; exact Ha2 | reflexivity | reflexivity].
    apply if_inv in H as (v & b & Ev & Bv & H). apply ev_temp in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
    cbn in Bv. injection Bv as <-.
    (* SLIDE_KICK *)
    sq H A.
    apply if_inv in A as (v & b & Ev & Bv & A).
    eqc Ev SKi Ha2.
    replace (Int.eq SKi (Int.repr 25168042)) with true in Bv by reflexivity. cbn in Bv. injection Bv as <-.
    apply set_inv in A as (w & Ew & -> & -> & _). apply ev_const in Ew. subst w.
    apply if_inv in H as (v & b & Ev' & Bv & H). apply ev_temp in Ev'. rewrite PTree.gss in Ev'. injection Ev' as <-.
    cbn in Bv. injection Bv as <-.
    apply set_inv in H as (w & Ew & -> & _). rewrite PTree.gss.
    match type of Ew with eval_expr _ _ ?L ?M ?e _ =>
      assert (HC : cevb e (Int.repr 16) = true) by (vm_compute; reflexivity);
      apply (proj2 (cev_ok ge L M e (Int.repr 16) (cevb_ok _ _ HC))) in Ew end. subst w. reflexivity.
  Qed.

  Definition flg (a : int) : bool :=
    negb (Int.eq (Int.and a (Int.repr 8388608)) Int.zero) || negb (Int.eq (Int.and a (Int.repr 2048)) Int.zero).

  Lemma flg_used : forall a, flg a = true -> ~ In (Int.unsigned a) used_acts.
  Proof.
    intros a H I.
    assert (X : forallb (fun z => negb (flg (Int.repr z))) used_acts = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in X. specialize (X _ I). rewrite Int.repr_unsigned, H in X. discriminate X.
  Qed.

  (* what the caller learns of the result i *)
  Definition DI (a : int) (vy : float32) (i : int) : Prop :=
    (i <> Int.zero -> flg a = true)
    /\ (Int.unsigned i = 128 -> a <> SKi /\ Float32.cmp Clt vy Float32.zero = false).

  Theorem di_val : forall m a vy v2 t m' vr, GN m ->
    Mem.load Mint32 m bm 12 = Some (Vint a) -> Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    eval_funcall function_entry2 ge m (Internal INT.f_determine_interaction) [Vptr bm Ptrofs.zero; v2] t m' vr ->
    exists i, vr = Vint i /\ DI a vy i.
  Proof.
    intros m a vy v2 t m' vr G La Lv H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [INT.f_determine_interaction fn_params] in (fn_params INT.f_determine_interaction) in
    change (fn_params INT.f_determine_interaction) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity); generalize dependent L end.
    intros le0 Hx Lm. rewrite di_shape in Hx.
    sq Hx A. apply set_inv in A as (w & Ew & -> & -> & _). apply ev_const in Ew. subst w.
    sq Hx A. apply set_inv in A as (w & Ew & -> & -> & _).
    assert (LmE : (PTree.set INT._interaction (Vint (Int.repr 0)) le0) ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; exact Lm).
    pose proof (IF.ev_mf lp bm m _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) LmE Ew) as Lw. clear LmE. rewrite La in Lw. injection Lw as <-. clear Ew.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (D0 : DS a [0; 1; 2; 4; 8; 16; 32] L);
        [split; [le_s; exact Lm | split; [apply PTree.gss | exists (Int.repr 0); split; [le_s; reflexivity | cbn; tauto]]] |];
      assert (I0 : L ! INT._interaction = Some (Vint (Int.repr 0))) by (le_s; reflexivity);
      generalize dependent L end.
    intros le1 Hx D0 I0. clear Lm le0.
    apply seq_inv in Hx as [(tB & leB & mB & uB & HB & Hx) | (HB & N)].
    2: { exfalso. exact (N (IP.sl_normal _ _ _ _ _ _ _ _ _ HB ltac:(vm_compute; reflexivity))). }
    dschk HB [0; 1; 2; 4; 8; 16; 32] HCB.
    destruct (ds_walk a _ _ _ _ _ _ _ _ HB HCB D0 G) as (KB & P1 & P2 & i1 & P3 & P4).
    assert (S1 : a = SKi -> i1 = Int.repr 16).
    { intros ->. pose proof (big_sk _ _ _ _ _ _ (proj1 (proj2 D0)) HB) as X. rewrite P3 in X. injection X as ->. reflexivity. }
    assert (F1 : i1 <> Int.zero -> flg a = true).
    { intros N1. unfold flg. destruct (Int.eq (Int.and a (Int.repr 8388608)) Int.zero) eqn:E; [| reflexivity].
      exfalso. apply N1. cbv [di_big INT.f_determine_interaction fn_body] in HB.
      apply if_inv in HB as (v & b & Ev & Bv & HB).
      mask Ev (Int.repr 8388608) (proj1 (proj2 D0)).
      apply bv_int in Bv; [| right; reflexivity]. rewrite E in Bv. cbn [negb] in Bv. subst b.
      apply skip_inv in HB as (_ & -> & _). rewrite I0 in P3. injection P3 as <-. reflexivity. }
    pose proof (kv_gn _ _ _ _ _ _ KB G) as G1.
    assert (Lv1 : Mem.load Mfloat32 mB bm 76 = Some (Vsingle vy)).
    { refine (kv_load bm pb NP _ _ _ _ _ KB _ Lv). intros j Hj. cbn in Hj. exists (76, 80). split; [cbn; tauto | cbn; lia]. }
    clear HB KB D0 I0 le1 La Lv G H.
    (* the airborne part *)
    sqn Hx HL leL mL.
    assert (R : exists i, leL ! INT._interaction = Some (Vint i) /\ DI a vy i).
    { cbv [di_last INT.f_determine_interaction fn_body] in HL. clear Hx.
      sq HL A. apply if_inv in A as (v & b & Ev & Bv & A).
      eqc Ev i1 P3. apply bv_bool in Bv. subst b.
      pose proof (Int.eq_spec i1 (Int.repr 0)) as E0.
      destruct (Int.eq i1 (Int.repr 0)).
      2: { (* already answered *)
           apply set_inv in A as (w & Ew & -> & -> & _). apply ev_const in Ew. subst w.
           apply if_inv in HL as (v' & b' & Ev' & Bv' & HL). apply ev_temp in Ev'. rewrite PTree.gss in Ev'. injection Ev' as <-.
           cbn in Bv'. injection Bv' as <-. apply skip_inv in HL as (_ & -> & _).
           exists i1. split; [le_s; exact P3 |]. split; [intros _; exact (F1 E0) |].
           intros E. exfalso. rewrite E in P4. cbn [In] in P4. lia. }
      subst i1.
      assert (NS : a <> SKi) by (intros E; specialize (S1 E); discriminate S1).
      apply set_inv in A as (w & Ew & -> & -> & _). apply ev_castb in Ew as (w1 & Ew & Cw).
      mask Ew (Int.repr 2048) P2.
      cbn in Cw. injection Cw as <-.
      apply if_inv in HL as (v' & b' & Ev' & Bv' & HL). apply ev_temp in Ev'. rewrite PTree.gss in Ev'. injection Ev' as <-.
      destruct (Int.eq (Int.and a (Int.repr 2048)) Int.zero) eqn:EA; cbn in Bv'; injection Bv' as <-.
      { apply skip_inv in HL as (_ & -> & _). exists (Int.repr 0). split; [le_s; exact P3 |].
        split; [intros X; exfalso; exact (X eq_refl) | intros X; discriminate X]. }
      assert (FA : flg a = true) by (unfold flg; rewrite EA, orb_true_r; reflexivity).
      sq HL A. apply set_inv in A as (w & Ew & -> & -> & _).
      match type of Ew with eval_expr _ _ ?L _ _ _ =>
        assert (LmE : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; exact P1) end.
      pose proof (IP.ev_marr lp bm _ _ INT._vel tfloat 3 noattr (Int.repr 1) (tptr tfloat) 72 Mfloat32 w
                    (IP.fo_vel lp H12) eq_refl LmE (proj1 vel1) (proj1 (proj2 vel1)) (proj1 (proj2 (proj2 vel1))) (proj2 (proj2 (proj2 vel1))) Ew) as Lw.
      change (72 + IF.esz tfloat * Int.signed (Int.repr 1)) with 76 in Lw. rewrite Lv1 in Lw. injection Lw as <-. clear Ew.
      apply if_inv in HL as (v'' & b'' & Ev'' & Bv'' & HL).
      apply ev_binop in Ev'' as (x1 & x2 & X1 & X2 & X3). apply ev_temp in X1. rewrite PTree.gss in X1. injection X1 as <-.
      assert (x2 = Vsingle Float32.zero) as ->.
      { inv X2; [reflexivity |]. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end. }
      cbn in X3. injection X3 as <-. apply bv_bool in Bv''. subst b''.
      destruct (Float32.cmp Clt vy Float32.zero) eqn:EC.
      - match type of HL with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (D : DS a [0; 64] L) end.
        { split; [le_s; exact P1 | split; [le_s; exact P2 | exists (Int.repr 0); split; [le_s; exact P3 | cbn; tauto]]]. }
        dschk HL [0; 64] HC. destruct (ds_walk a _ _ _ _ _ _ _ _ HL HC D G1) as (_ & _ & _ & i & I1 & I2).
        exists i. split; [exact I1 |]. split; [intros _; exact FA |]. intros E. exfalso. rewrite E in I2. cbn [In] in I2. lia.
      - match type of HL with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (D : DS a [0; 128] L) end.
        { split; [le_s; exact P1 | split; [le_s; exact P2 | exists (Int.repr 0); split; [le_s; exact P3 | cbn; tauto]]]. }
        dschk HL [0; 128] HC. destruct (ds_walk a _ _ _ _ _ _ _ _ HL HC D G1) as (_ & _ & _ & i & I1 & I2).
        exists i. split; [exact I1 |]. split; [intros _; exact FA |]. intros _. auto. }
    destruct R as (i & Li & HD). exists i. split; [| exact HD].
    apply ret_inv in Hx as (_ & rv & Erv & ->). apply ev_temp in Erv. rewrite Li in Erv. injection Erv as <-.
    destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. reflexivity.
  Qed.

  (* ==================================================================== *)
  (* the value cells, and what the attack leaves in them                   *)
  (* ==================================================================== *)
  Definition VS (a s t : int) (y v : float32) (m : mem) : Prop :=
    Mem.load Mint32 m bm 12 = Some (Vint a) /\ Mem.load Mint16unsigned m bm 24 = Some (Vint s)
    /\ Mem.load Mint16unsigned m bm 26 = Some (Vint t) /\ Mem.load Mfloat32 m bm 64 = Some (Vsingle y)
    /\ Mem.load Mfloat32 m bm 76 = Some (Vsingle v).

  Lemma vs_kv : forall a s t y v m m', KV m m' -> VS a s t y v m -> VS a s t y v m'.
  Proof.
    intros a s t y v m m' K (A & B & C & D & E).
    assert (X : forall p ch d w, In p VRL -> fst p <= d -> d + size_chunk ch <= snd p ->
              Mem.load ch m bm d = Some w -> Mem.load ch m' bm d = Some w).
    { intros p ch d w Hp H1 H2 L. refine (kv_load bm pb NP _ _ _ _ _ K _ L). intros i Hi. exists p. split; [exact Hp | lia]. }
    unfold VRL in X.
    split; [apply (X (12, 16)); cbn; auto; lia |].
    split; [apply (X (24, 28)); cbn; auto; lia |].
    split; [apply (X (24, 28)); cbn; auto; lia |].
    split; [apply (X (64, 68)); cbn; auto; lia |].
    apply (X (76, 80)); cbn; auto 6; lia.
  Qed.

  (* if (m->action == ACT_PUNCHING) m->action = ACT_MOVE_PUNCHING *)
  Definition punched (a a' : int) : Prop := a' = a \/ (a = Int.repr 8389504 /\ a' = Int.repr 8389719).
  Definition st_punch (x : ident) : statement :=
    Ssequence (Sset x (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._action tuint))
      (Sifthenelse (Ebinop Oeq (Etempvar x tuint) (Econst_int (Int.repr 8389504) tint) tint)
         (Sassign (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._action tuint)
            (Econst_int (Int.repr 8389719) tint)) Sskip).

  Lemma punch_ok : forall x le m t le' m' out a s tm y v, x <> INT._m -> GN m ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> VS a s tm y v m -> xs le m (st_punch x) t le' m' out ->
    le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ GN m' /\ exists a', punched a a' /\ VS a' s tm y v m' /\ (a' = a -> m' = m).
  Proof.
    intros x le m t le' m' out a s tm y v Nx G Lm (A & B & C & D & E) H. unfold st_punch in H.
    sq H S0. apply set_inv in S0 as (w & Ew & -> & -> & _).
    pose proof (IF.ev_mf lp bm m _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) Lm Ew) as Lw.
    rewrite A in Lw. injection Lw as <-.
    assert (Lm1 : (PTree.set x (Vint a) le) ! INT._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by congruence; exact Lm).
    apply if_inv in H as (vv & b & Ev & Bv & H).
    eqc Ev a (PTree.gss x (Vint a) le). apply bv_bool in Bv. subst b.
    pose proof (Int.eq_spec a (Int.repr 8389504)) as Ea. destruct (Int.eq a (Int.repr 8389504)).
    - destruct (IP.st_mf lp bm _ _ _ tuint _ 12 Mint32 _ _ _ _ (IF.fo_act lp H12) eq_refl ltac:(lia) Lm1 H)
        as (-> & _ & w2 & w3 & E2 & E3 & S).
      apply ev_const in E2. subst w2. cbn in E3. injection E3 as <-.
      split; [exact Lm1 |]. split; [unfold MpiVal.GN; rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact G |].
      exists (Int.repr 8389719). split; [right; auto |].
      split; [| intros X; rewrite Ea in X; discriminate X].
      split; [exact (Mem.load_store_same _ _ _ _ _ _ S) |].
      repeat split; rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia); assumption.
    - apply skip_inv in H as (-> & -> & _). split; [exact Lm1 |]. split; [exact G |].
      exists a. split; [left; reflexivity | split; [repeat split; assumption | reflexivity]].
  Qed.

  Lemma bba_val : forall m i t m' vr a s tm y v, GN m -> VS a s tm y v m ->
    eval_funcall function_entry2 ge m (Internal INT.f_bounce_back_from_attack) [Vptr bm Ptrofs.zero; i] t m' vr ->
    GN m' /\ exists a', punched a a' /\ VS a' s tm y v m'.
  Proof.
    intros m i t m' vr a s tm y v G HV H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    let p := eval cbv [INT.f_bounce_back_from_attack fn_params] in (fn_params INT.f_bounce_back_from_attack) in
    change (fn_params INT.f_bounce_back_from_attack) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity); generalize dependent L end.
    intros le0 Hx Lm. cbv [INT.f_bounce_back_from_attack fn_body] in Hx.
    assert (WG : forall g, In g [INT._play_sound; INT._set_camera_shake_from_hit] -> VG g)
      by (intros g [<- | [<- | []]]; [exact vg_ps | exact vg_csh]).
    assert (WM : forall g, In g [INT._mario_set_forward_vel] -> VM g) by (intros g [<- | []]; exact vm_msfv).
    sqn Hx A leA mA.
    assert (R : leA ! INT._m = Some (Vptr bm Ptrofs.zero) /\ GN mA /\ exists a', punched a a' /\ VS a' s tm y v mA).
    { clear Hx. apply if_inv in A as (vv & b & _ & _ & A). destruct b.
      2: { apply skip_inv in A as (-> & -> & _). split; [exact Lm | split; [exact G |]].
           exists a. split; [left; reflexivity | exact HV]. }
      sqn A P leP mP.
      match type of P with exec_stmt _ _ _ ?L ?M _ ?T ?L' ?M' ?O => change (xs L M (st_punch INT._t'4) T L' M' O) in P end.
      assert (Nt : INT._t'4 <> INT._m) by (apply Pos.eqb_neq; vm_compute; reflexivity).
      destruct (punch_ok INT._t'4 _ _ _ _ _ _ _ _ _ _ _ Nt G Lm HV P) as (Lm1 & G1 & a' & Pa & V1 & _).
      vkchk A [INT._play_sound; INT._set_camera_shake_from_hit] [INT._mario_set_forward_vel] HC.
      destruct (vk_walk lp H12 bm pb Hbm Hpb NP _ _ WG WM _ _ _ _ _ _ _ A HC Lm1 G1) as (K & Lm2).
      split; [exact Lm2 |]. split; [exact (kv_gn _ _ _ _ _ _ K G1) |]. exists a'. split; [exact Pa | exact (vs_kv _ _ _ _ _ _ _ K V1)]. }
    destruct R as (Lm1 & G1 & a' & Pa & V1).
    vkchk Hx [INT._play_sound; INT._set_camera_shake_from_hit] [INT._mario_set_forward_vel] HC.
    destruct (vk_walk lp H12 bm pb Hbm Hpb NP _ _ WG WM _ _ _ _ _ _ _ Hx HC Lm1 G1) as (K & _).
    split; [exact (kv_gn _ _ _ _ _ _ K G1) |]. exists a'. split; [exact Pa | exact (vs_kv _ _ _ _ _ _ _ K V1)].
  Qed.

  (* attack_object stores only o->oInteractStatus *)
  Lemma atk_val : forall k m v t m' vr, 0 <= k < 240 ->
    eval_funcall function_entry2 ge m (Internal INT.f_attack_object) [Vptr pb (Ptrofs.repr (k * 608)); v] t m' vr -> KV m m'.
  Proof.
    intros k m v t m' vr Hk H.
    pose proof (IF.bm_pb lp bm pb Hbm Hpb) as Nbp.
    refine (AudioBodies.lw_body_frame ge (KV m) INT.f_attack_object
              (fun le => le ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608)))) IF.ao_set_ok IF.ao_store_ok
              (fun _ _ _ => false) eq_refl ltac:(vm_compute; reflexivity) _ _ _ m _ t m' vr H _ (kv_refl bm pb NP m)).
    - intros x a le m1 w Hok P _ _. unfold IF.ao_set_ok in Hok. apply negb_true_iff, Pos.eqb_neq in Hok.
      rewrite PTree.gso by congruence. exact P.
    - intros lv rhs le m1 t1 le1 m2 out Hok P Hx HQ. refine (kv_trans _ _ _ _ _ _ HQ _).
      unfold IF.ao_store_ok in Hok.
      destruct (IF.raw_shape lv) as [[[[x fu] ety] idx] |] eqn:Er; [| discriminate Hok].
      apply IF.raw_shape_ok in Er as (-> & Hidx).
      apply andb_prop in Hok as [Hok _]. apply andb_prop in Hok as [Hok Hx0].
      apply andb_prop in Hok as [Hfu Hty]. apply Pos.eqb_eq in Hx0. subst x.
      assert (Hu : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
                     union_field_offset ge fu (co_members co) = OK (0, Full)).
      { repeat rewrite orb_true_iff in Hfu.
        destruct Hfu as [[E | E] | E]; apply Pos.eqb_eq in E; subst fu;
          [exact (IF.ufo_s lp H12) | exact (IF.ufo_u lp H12) | exact (IF.ufo_f lp H12)]. }
      assert (Hin : In ety [tint; tuint; tfloat]).
      { repeat rewrite orb_true_iff in Hty.
        destruct Hty as [[E | E] | E]; apply IF.teq_ok in E; subst ety; cbn [In]; tauto. }
      assert (exists ch, access_mode ety = By_value ch) as (ch & Ham).
      { destruct Hin as [<- | [<- | [<- | []]]]; cbn; eauto. }
      apply assign_inv in Hx as (b & o & bf & v2 & w & Hl & _ & _ & As & _ & _).
      destruct (CollWalk.lv_rawk lp H12 m1 le INT._o fu ety idx b o bf Hu Hl) as (b0 & o0 & Hxv & -> & Hs).
      cbn [typeof] in As. apply (store_by_value ge ety _ _ _ _ _ _ _ Ham eq_refl) in As.
      rewrite P in Hxv. injection Hxv as <- <-.
      destruct (IF.raw_k3 lp pb b k idx o m1 ety Hk Hidx Hin Hs) as (-> & _).
      exact (kv_store_out bm pb NP _ _ _ _ _ _ As (or_introl (not_eq_sym Nbp)) (or_intror (fun _ X => X))).
    - intros. discriminate.
    - intros le1 Hb.
      let p := eval cbv [INT.f_attack_object fn_params] in (fn_params INT.f_attack_object) in
      change (fn_params INT.f_attack_object) with p in Hb.
      cbn [bind_parameter_temps] in Hb. injection Hb as <-. le_s. reflexivity.
  Qed.

  Lemma hob_val : forall m o t m' vr a s tm y v, GN m -> VS a s tm y v m ->
    eval_funcall function_entry2 ge m (Internal INT.f_hit_object_from_below) [Vptr bm Ptrofs.zero; o] t m' vr ->
    VS a s tm y Float32.zero m'.
  Proof.
    intros m o t m' vr a s tm y v G (A & B & C & D & E) H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    let p := eval cbv [INT.f_hit_object_from_below fn_params] in (fn_params INT.f_hit_object_from_below) in
    change (fn_params INT.f_hit_object_from_below) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity); generalize dependent L end.
    intros le0 Hx Lm. cbv [INT.f_hit_object_from_below fn_body] in Hx.
    sqn Hx S1 leS mS.
    destruct (IP.st_marr lp bm _ _ INT._vel tfloat 3 noattr (Int.repr 1) (tptr tfloat) _ 72 Mfloat32 _ _ _ _
                (IP.fo_vel lp H12) eq_refl Lm (proj1 vel1) (proj1 (proj2 vel1)) (proj1 (proj2 (proj2 vel1))) (proj2 (proj2 (proj2 vel1))) S1)
      as (-> & _ & w2 & w3 & E2 & E3 & S).
    change (72 + IF.esz tfloat * Int.signed (Int.repr 1)) with 76 in S.
    assert (w2 = Vsingle Float32.zero) as ->.
    { inv E2; [reflexivity |]. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end. }
    cbn in E3. injection E3 as <-.
    assert (G1 : GN mS) by (unfold MpiVal.GN; rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact G).
    vkchk Hx [INT._set_camera_shake_from_hit] (@nil ident) HC.
    destruct (vk_walk lp H12 bm pb Hbm Hpb NP [INT._set_camera_shake_from_hit] [] ltac:(intros g [<- | []]; exact vg_csh) ltac:(intros g [])
                _ _ _ _ _ _ _ Hx HC Lm G1) as (K & _).
    apply (vs_kv _ _ _ _ _ _ _ K).
    repeat split; first [exact (Mem.load_store_same _ _ _ _ _ _ S)
                        | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia); assumption].
  Qed.

  (* ==================================================================== *)
  (* THE ROW                                                               *)
  (* ==================================================================== *)
  Definition brk_body : statement :=
    match fn_body INT.f_interact_breakable with
    | Ssequence _ (Ssequence (Sifthenelse _ a _) _) => a | _ => Sskip end.

  Lemma f32z : Binary.is_finite 24 128 Float32.zero = true /\ R2 Float32.zero = 0%R.
  Proof. split; reflexivity. Qed.

  Lemma brk_body_val : forall km m k i a s tm y v le m1 t le' m' out,
    0 <= km < 240 -> GN m -> AT bm pb km m -> IF.coll_at pb km m k ->
    IF.Inv lp bm pb km m AUD 1 m1 -> VS a s tm y v m ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> le ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608))) ->
    le ! INT._interaction = Some (Vint i) -> Int.unsigned i <> 64 ->
    xs le m1 brk_body t le' m' out ->
    exists a' v', punched a a' /\ (v' = v \/ (Int.unsigned i = 128 /\ v' = Float32.zero)) /\ VS a' s tm y v' m'.
  Proof.
    intros km m k i a s tm y v le m1 t le' m' out Hkm G (_ & Hmo & Hcl) Hk HI HV Lm Lo Li N64 Hx.
    cbv [brk_body INT.f_interact_breakable fn_body] in Hx.
    (* attack_object *)
    sqn Hx A leA mA.
    apply call_inv in A as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-. cbn [set_opttemp] in *.
    destruct (CollWalk.evf ge m1 le _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & E2 & C2).
    injection E as <- <-. apply ev_temp in E1. rewrite Lo in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    rewrite (IF.fun_int lp H12 _ _ IF.dm_atk _ _ Hsf Hff) in Hcall.
    pose proof (kv_trans _ _ _ _ _ _ (kv_inv lp bm pb Hbm Hpb NP km AUD m m1 Hkm (fun _ X => False_ind _ X) G HI) (atk_val _ _ _ _ _ _ (proj1 Hk) Hcall)) as K2.
    pose proof (vs_kv _ _ _ _ _ _ _ K2 HV) as V2. pose proof (kv_gn _ _ _ _ _ _ K2 G) as G2.
    clear Evf Eal Hcall Hsf Hff HI K2 HV G Hmo Hcl.
    (* bounce_back_from_attack *)
    sqn Hx A leB mB.
    apply call_inv in A as (tya & tyr & cco & vf & vargs & fd' & vres' & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-. cbn [set_opttemp] in *.
    destruct (CollWalk.evf ge mA le _ _ vf Evf eq_refl) as (bf' & Hsf & ->).
    rewrite (IF.fun_int lp H12 _ _ IF.dm_bba _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2' & u1 & u2' & E & -> & E1 & C1 & E2' & C2').
    injection E as <- <-. apply ev_temp in E1. rewrite Lm in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    destruct (bba_val _ _ _ _ _ _ _ _ _ _ G2 V2 Hcall) as (G3 & a' & Pa & V3).
    (* m->interactObj = o *)
    sqn Hx A leC mC.
    vkchk A (@nil ident) (@nil ident) HC.
    destruct (vk_walk lp H12 bm pb Hbm Hpb NP [] [] ltac:(intros g []) ltac:(intros g []) _ _ _ _ _ _ _ A HC Lm G3)
      as (K4 & _).
    destruct (IP.st_mf lp bm _ _ _ IF.tObjx _ 120 Mint32 _ _ _ _ (IP.fo_io lp H12) eq_refl ltac:(lia) Lm A) as (-> & _ & _).
    pose proof (vs_kv _ _ _ _ _ _ _ K4 V3) as V4. pose proof (kv_gn _ _ _ _ _ _ K4 G3) as G4.
    (* the switch, then return 1 *)
    assert (SW : forall t9 le9 m9 out9, xs le mC (match brk_body with
        | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence b _))) => b | _ => Sskip end) t9 le9 m9 out9 ->
        exists v', (v' = v \/ (Int.unsigned i = 128 /\ v' = Float32.zero)) /\ VS a' s tm y v' m9).
    { intros t9 le9 m9 out9 Hs. cbv [brk_body INT.f_interact_breakable fn_body] in Hs. inv Hs.
      match goal with Hv : eval_expr _ _ _ _ _ _ |- _ => apply ev_temp in Hv; rewrite Li in Hv; injection Hv as <- end.
      match goal with Hv : sem_switch_arg _ _ = Some _ |- _ => cbn in Hv; injection Hv as <- end.
      match goal with Hv : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hv into Hc end.
      unfold select_switch in Hc. cbn [select_switch_case select_switch_default] in Hc.
      destruct (zeq 64 (Int.unsigned i)) as [E64 | _]; [exfalso; exact (N64 (eq_sym E64)) |].
      destruct (zeq 128 (Int.unsigned i)) as [E128 | _].
      2: { cbn in Hc. apply skip_inv in Hc as (-> & _). exists v. auto. }
      exists Float32.zero. split; [right; auto |]. cbn [seq_of_labeled_statement] in Hc.
      assert (HH : forall t8 le8 m8 out8, xs le mC
        (Scall None (Evar INT._hit_object_from_below
             (Tfunction ((tptr IF.tMSx) :: IF.tObjx :: nil) tvoid cc_default))
             [Etempvar INT._m (tptr IF.tMSx); Etempvar INT._o IF.tObjx]) t8 le8 m8 out8 -> VS a' s tm y Float32.zero m8 /\ out8 = Out_normal).
      { intros t8 le8 m8 out8 Hh.
        apply call_inv in Hh as (tya & tyr & cco & vf & vargs & fd2 & vres2 & Hcf2 & Evf2 & Eal2 & Hff2 & _ & Hcall2 & -> & ->).
        cbn in Hcf2. injection Hcf2 as <- <- <-.
        destruct (CollWalk.evf ge mC le _ _ vf Evf2 eq_refl) as (bf2 & Hsf2 & ->).
        rewrite (IF.fun_int lp H12 _ _ IF.dm_hob _ _ Hsf2 Hff2) in Hcall2.
        destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal2) as (ty3 & ty4 & w3 & w4 & u3 & u4 & E & -> & E3 & C3 & _ & _).
        injection E as <- <-. apply ev_temp in E3. rewrite Lm in E3. injection E3 as <-. cbn in C3. injection C3 as <-.
        split; [exact (hob_val _ _ _ _ _ _ _ _ _ _ G4 V4 Hcall2) | reflexivity]. }
      apply seq_inv in Hc as [(ta & lea & ma & tb & Hc & Hr) | (Hc & Nc)].
      - apply seq_inv in Hc as [(tc & lec & mc & td & Hh & Hk2) | (Hh & _)].
        + apply IF.brk_inv in Hk2 as (_ & _ & X). discriminate X.
        + destruct (HH _ _ _ _ Hh) as (X & _). cbn in Hr. apply skip_inv in Hr as (-> & _). exact X.
      - apply seq_inv in Hc as [(tc & lec & mc & td & Hh & Hk2) | (Hh & _)].
        + apply IF.brk_inv in Hk2 as (-> & _ & _). exact (proj1 (HH _ _ _ _ Hh)).
        + exact (proj1 (HH _ _ _ _ Hh)). }
    apply seq_inv in Hx as [(ta & lea & ma & tb & Hs & Hr) | (Hs & _)].
    - apply ret_inv in Hr as (-> & _). destruct (SW _ _ _ _ Hs) as (v' & HA1 & A2). exists a', v'. auto.
    - destruct (SW _ _ _ _ Hs) as (v' & HA1 & A2). exists a', v'. auto.
  Qed.

  Theorem breakable_row : hrow lp bm pb MWF False INT._interact_breakable INT.f_interact_breakable.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev.
    pose proof HA as (Hkm & Hmo & Hcl).
    pose proof (w_gn lp bm m FW) as Hgn. pose proof (w_held lp bm m FW) as Hhe. pose proof (w_ridden lp bm m FW) as Hri.
    pose proof (w_act lp bm m FW) as Hac.
    pose proof (clk_call lp bm pb Hpb _ _ _ _ _ _ Hev (h_args bm pb ty k)) as HK.
    assert (HI : IF.Inv lp bm pb km m AUD 0 m').
    { exact (proj1 (IF.breakable_hcon lp H12 bm pb km m AUD 0 Hbm Hpb Hkm Hgn Hmo Hcl (incl_refl _) eq_refl Hhe Hri Hac
                      m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (IF.own0 _ _ _ _ k eq_refl Hk) Lt Hev)). }
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & _).
    assert (V0 : VS (c_action c) (c_state c) (c_timer c) (c_posy c) (c_vely c) m) by (repeat split; assumption).
    destruct (IF.fentry_r lp _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbp & Hx & _).
    let p := eval cbv [INT.f_interact_breakable fn_params] in (fn_params INT.f_interact_breakable) in
    change (fn_params INT.f_interact_breakable) with p in Hbp.
    cbn [bind_parameter_temps] in Hbp. injection Hbp as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity);
      assert (Lo : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608)))) by (le_s; reflexivity);
      generalize dependent L end.
    intros le0 Hx Lm Lo. cbv [INT.f_interact_breakable fn_body] in Hx.
    (* interaction = determine_interaction(m, o) *)
    sqn Hx A leA mA. sqn A HA1 leD mD.
    apply call_inv in HA1 as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-. cbn [set_opttemp] in *.
    destruct (CollWalk.evf ge m le0 _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    pose proof (IF.Inv_refl lp bm pb km m AUD 1) as I0.
    assert (HI1 : IF.Inv lp bm pb km m AUD 1 mD).
    { refine (proj1 ((IF.kg_di lp H12 bm pb km m AUD 1 Hbm Hkm (incl_refl _)) bf fd Hsf Hff _ m _ _ mD vres (conj I0 eq_refl) Hcall)). }
    rewrite (IF.fun_int lp H12 _ _ IF.dm_detint _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & CC1 & E2 & CC2).
    injection E as <- <-. apply ev_temp in E1. rewrite Lm in E1. injection E1 as <-. cbn in CC1. injection CC1 as <-.
    destruct (di_val _ _ _ _ _ _ _ Hgn C1 C5 Hcall) as (i & -> & D1 & D2).
    apply set_inv in A as (w & Ew & -> & -> & _). apply ev_temp in Ew. rewrite PTree.gss in Ew. injection Ew as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm1 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; exact Lm);
      assert (Lo1 : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608)))) by (le_s; exact Lo);
      assert (Li1 : L ! INT._interaction = Some (Vint i)) by apply PTree.gss;
      generalize dependent L end.
    intros le1' Hx Lm1 Lo1 Li1.
    assert (CASES : m' = mD \/ (Int.and i (Int.repr 143) <> Int.zero /\ exists t2 le2 out2, xs le1' mD brk_body t2 le2 m' out2)).
    { assert (IFS : forall t2 le2 m2 out2, xs le1' mD (match fn_body INT.f_interact_breakable with
          | Ssequence _ (Ssequence s _) => s | _ => Sskip end) t2 le2 m2 out2 ->
          m2 = mD \/ (Int.and i (Int.repr 143) <> Int.zero /\ xs le1' mD brk_body t2 le2 m2 out2)).
      { intros tz lez mz outz H2. cbv [INT.f_interact_breakable fn_body] in H2.
        apply if_inv in H2 as (vv & b & Ev & Bv & H2).
        mask Ev (Int.repr 143) Li1.
        apply bv_int in Bv; [| right; reflexivity]. subst b.
        destruct (Int.eq (Int.and i (Int.repr 143)) Int.zero) eqn:E143; cbn [negb] in H2.
        - apply skip_inv in H2 as (-> & _). left. reflexivity.
        - right. split; [| exact H2]. intros X. rewrite X, Int.eq_true in E143. discriminate E143. }
      apply seq_inv in Hx as [(ta & lea & ma & tb & H2 & Hr) | (H2 & _)].
      - apply ret_inv in Hr as (-> & _). destruct (IFS _ _ _ _ H2) as [X | (X & Y)]; [left; exact X | right; split; [exact X | eauto]].
      - destruct (IFS _ _ _ _ H2) as [X | (X & Y)]; [left; exact X | right; split; [exact X | eauto]]. }
    destruct CASES as [-> | (NZ & t9 & le9 & out9 & HB)].
    { exact (same_out lp bm pb Hbm Hpb km m mD c HA FW HIn HF Hc HI1 HK). }
    assert (N64 : Int.unsigned i <> 64).
    { intros X. apply NZ. rewrite <- (Int.repr_unsigned i), X. reflexivity. }
    assert (NI : i <> Int.zero) by (intros ->; apply NZ; reflexivity).
    pose proof (flg_used _ (D1 NI)) as Nu.
    destruct (brk_body_val km m k i _ _ _ _ _ _ _ _ _ _ _ Hkm Hgn HA Hk HI1 V0 Lm1 Lo1 Li1 N64 HB)
      as (a' & v' & Pa & Pv & (W1 & W2 & W3 & W4 & W5)).
    refine (fin_other lp bm pb Hbm Hpb km m m' c a' (c_state c) (c_timer c) v' HA FW HIn HF Hc HI HK W1 W2 W3 W4 W5 _ _ _).
    3: { destruct Pa as [-> | (_ & ->)]; intros I; [left; reflexivity |].
         exfalso. vm_compute in I. destruct I as [I | [I | []]]; discriminate I. }
    { destruct Pa as [-> | (_ & ->)]; [exact Nu |].
      apply flg_used. vm_compute. reflexivity. }
    set (c1 := mkCells a' (c_state c) (c_timer c) (c_posy c) (c_vely c) (c_floorh c) (c_gfxy c)).
    assert (M1 : MCh c c1).
    { destruct Pa as [-> | (Ea & ->)]; [| exact (punch_move c Hb Ea)].
      unfold c1. destruct c; apply rt_refl. }
    destruct Pv as [-> | (E128 & ->)]; [exact M1 |].
    refine (rt_trans _ _ _ _ _ M1 (rt_step _ _ _ _ _)).
    destruct (D2 E128) as (NSK & Hlt).
    destruct Hb as ((R1 & Rf & R3 & R4 & R5 & R6 & Rv) & _). destruct f32z as (Z1 & Z2).
    pose proof (FloorBound.cmp_lt_false _ _ Rf Z1 Hlt) as Hge. rewrite Z2 in Hge.
    split.
    { unfold InRange. cbn [c_posy c_vely c_gfxy c_floorh].
      split; [exact R1 | split; [exact Z1 | split; [exact R3 | split; [exact R4 | split; [exact R5 |
        split; [exact R6 | rewrite Z2; lra]]]]]]. }
    apply S_slow; unfold c1; cbn [c_action c_state c_timer c_posy c_vely c_floorh c_gfxy]; try reflexivity.
    - destruct Pa as [-> | (_ & ->)]; [exact NSK | discriminate].
    - rewrite Z2. exact Hge.
  Qed.
End MB.
