(* ======================================================================= *)
(* FfhGhost.v -- find_floor_height's run, followed by a ghost (GOAL 2      *)
(* objects, M25; DROP_TO_FLOOR's keep, RestKeep).                          *)
(*                                                                         *)
(* ObjFloorH.ffh_foot says WHERE the run writes (the three statics of      *)
(* find_floor); the object step's ghost memory must also follow WHAT it    *)
(* writes.  Walked here on the real bodies (generated/surface_collision.v: *)
(* f_find_floor_height, f_find_floor): the run's only stores into a block  *)
(* older than the call are int stores into the three statics, at offset 0  *)
(*   gFindFloorIncludeSurfaceIntangible = FALSE;                           *)
(*   gNumFindFloorMisses += 1;  gNumCalls.floor += 1;                      *)
(* so the ghost g that agrees with the real memory (off P's complement)    *)
(* takes the same int stores (ss) and still agrees (ffh_ghost).            *)
(* Nothing is assumed of the entry memory but that the statics are         *)
(* allocated in the ghost.                                                 *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs Events Errors.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop BhvStep ObjRows.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module RA := RenderAnim.
Module SC := SM64.Generated.surface_collision.

(* g with int stores at offset 0 of find_floor's statics *)
Inductive ss (ge : genv) (g : mem) : mem -> Prop :=
| ss_0 : ss ge g g
| ss_s : forall g1 id b ch i g2, ss ge g g1 -> In id ff_statics -> Genv.find_symbol ge id = Some b ->
    Mem.store ch g1 b 0 (Vint i) = Some g2 -> ss ge g g2.

Lemma ss_nb : forall ge g g1, ss ge g g1 -> Mem.nextblock g1 = Mem.nextblock g.
Proof.
  intros ge g g1 H. induction H as [| g1 id b ch i g2 _ IH _ _ S]; [ reflexivity | ].
  rewrite (Mem.nextblock_store _ _ _ _ _ _ S). exact IH.
Qed.

Section FG.
  Variable ge : genv.
  Hypothesis HC : cenv_has ge.
  Hypothesis Hpin : ffl_pinned ge.
  Variables (P : block -> Z -> Prop) (Q : block -> Prop) (g : mem).
  Hypothesis Vs : forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b -> Mem.valid_block g b.

  Definition trk (M : mem) : Prop :=
    exists g1, ss ge g g1 /\ Mem.unchanged_on P g1 M /\ BhvStep.nvB Q g1 M.

  Lemma trk_nb : forall M, trk M -> Ple (Mem.nextblock g) (Mem.nextblock M).
  Proof.
    intros M (g1 & Hs & U & _). rewrite <- (ss_nb _ _ _ Hs). exact (Mem.unchanged_on_nextblock _ _ _ U).
  Qed.

  (* a step that changes only a block newer than the ghost *)
  Lemma trk_new : forall M M' b, ~ Mem.valid_block g b ->
    Mem.unchanged_on (fun b' _ => b' <> b) M M' -> trk M -> trk M'.
  Proof.
    intros M M' b Nb UM (g1 & Hs & U & (PB & NC)). pose proof (ss_nb _ _ _ Hs) as En.
    assert (NE : forall b', Plt b' (Mem.nextblock g1) -> b' <> b /\ Mem.valid_block M b').
    { intros b' Hv. split.
      - intros ->. apply Nb. unfold Mem.valid_block. rewrite <- En. exact Hv.
      - exact (Plt_Ple_trans _ _ _ Hv (Mem.unchanged_on_nextblock _ _ _ U)). }
    exists g1. split; [ exact Hs | split; [ | split ] ].
    - constructor.
      + exact (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ U) (Mem.unchanged_on_nextblock _ _ _ UM)).
      + intros b' o k p HP Hv. destruct (NE b' Hv) as (N1 & V1).
        exact (iff_trans (Mem.unchanged_on_perm _ _ _ U b' o k p HP Hv) (Mem.unchanged_on_perm _ _ _ UM b' o k p N1 V1)).
      + intros b' o HP Hr. destruct (NE b' (Mem.perm_valid_block _ _ _ _ _ Hr)) as (N1 & V1).
        rewrite (Mem.unchanged_on_contents _ _ _ UM b' o N1
                   (proj1 (Mem.unchanged_on_perm _ _ _ U b' o _ _ HP (Mem.perm_valid_block _ _ _ _ _ Hr)) Hr)).
        exact (Mem.unchanged_on_contents _ _ _ U b' o HP Hr).
    - intros b' o k p Hv. destruct (NE b' Hv) as (N1 & V1).
      exact (iff_trans (iff_sym (Mem.unchanged_on_perm _ _ _ UM b' o k p N1 V1)) (PB b' o k p Hv)).
    - intros b' o Hv Hr Hne. destruct (NE b' Hv) as (N1 & V1).
      pose proof (proj2 (Mem.unchanged_on_perm _ _ _ UM b' o _ _ N1 V1) Hr) as Hr0.
      pose proof (Mem.unchanged_on_contents _ _ _ UM b' o N1 Hr0) as Ec.
      rewrite Ec in Hne |- *. exact (NC b' o Hv Hr0 Hne).
  Qed.

  (* an int store into a static: the ghost takes it too *)
  Lemma trk_static : forall M M' id b ch i, In id ff_statics -> Genv.find_symbol ge id = Some b ->
    Mem.store ch M b 0 (Vint i) = Some M' -> trk M -> trk M'.
  Proof.
    intros M M' id b ch i Hin Hs S (g1 & Hg & U & NV).
    assert (V1 : Mem.valid_block g1 b)
      by (unfold Mem.valid_block; rewrite (ss_nb _ _ _ Hg); exact (Vs id b Hin Hs)).
    destruct (ObjRows.gr_store P Q g1 M ch b 0 (Vint i) M' U NV V1 S) as (g2 & S2 & U2 & NV2).
    exists g2. split; [ exact (ss_s ge g g1 id b ch i g2 Hg Hin Hs S2) | exact (conj U2 NV2) ].
  Qed.

  Variables (bpf : block) (opf : ptrofs) (bH bD : block).
  Hypothesis Nf : ~ Mem.valid_block g bpf.
  Hypothesis NH : ~ Mem.valid_block g bH.
  Hypothesis ND : ~ Mem.valid_block g bD.
  Local Notation e := (ffe bH bD).

  Definition IG (le : temp_env) (M : mem) : Prop :=
    le ! SC._pfloor = Some (Vptr bpf opf) /\ trk M.

  Lemma g_set : forall x a R, x <> SC._pfloor -> tri ge e IG (Sset x a) IG R.
  Proof.
    intros x a R N. apply tri_set. intros le M v (Hp & T) _.
    split; [ rewrite PTree.gso by exact (not_eq_sym N); exact Hp | exact T ].
  Qed.

  (* the written cell: a block newer than the ghost, or a static at offset 0
     that takes an int *)
  Definition aok (lhs rhs : expr) : Prop := forall le M b ofs bf v v', IG le M ->
    eval_lvalue ge e le M lhs b ofs bf -> eval_expr ge e le M rhs v ->
    sem_cast v (typeof rhs) (typeof lhs) M = Some v' ->
    ~ Mem.valid_block g b
    \/ (bf = Full /\ ofs = Ptrofs.zero /\ exists id ch i, In id ff_statics /\ Genv.find_symbol ge id = Some b
        /\ access_mode (typeof lhs) = By_value ch /\ v' = Vint i).

  Lemma g_assign : forall lhs rhs R, aok lhs rhs -> tri ge e IG (Sassign lhs rhs) IG R.
  Proof.
    intros lhs rhs R A. apply tri_assign. intros le M b ofs bf v v' M' HI Hl Hr Hc Ha.
    destruct (A le M b ofs bf v v' HI Hl Hr Hc) as [Nb | (-> & -> & id & ch & i & Hin & Hs & Ham & ->)];
      destruct HI as (Hp & T); split; try exact Hp.
    - exact (trk_new M M' b Nb (assign_loc_frame _ _ _ _ _ _ _ _ Ha) T).
    - inv Ha; try congruence.
      match goal with H : access_mode _ = By_value ?c |- _ => rewrite Ham in H; injection H as <- end.
      match goal with H : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in H; rewrite Ptrofs.unsigned_zero in H; exact (trk_static M M' id b ch i Hin Hs H T) end.
  Qed.

  Lemma a_H : forall ty rhs, aok (Evar SC._height ty) rhs.
  Proof. intros ty rhs le M b ofs bf v v' _ Hl _ _. left. rewrite (lv_H ge bH bD _ _ _ _ _ _ Hl). exact NH. Qed.
  Lemma a_D : forall ty rhs, aok (Evar SC._dynamicHeight ty) rhs.
  Proof. intros ty rhs le M b ofs bf v v' _ Hl _ _. left. rewrite (lv_D ge bH bD _ _ _ _ _ _ Hl). exact ND. Qed.
  Lemma a_pf : forall t1 t2 rhs, aok (Ederef (Etempvar SC._pfloor t1) t2) rhs.
  Proof.
    intros t1 t2 rhs le M b ofs bf v v' (Hp & _) Hl _ _. left. inv Hl.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in Ht; rewrite Hp in Ht; injection Ht as <- _ end.
    exact Nf.
  Qed.

  (* the statics' right-hand sides are ints: a constant, or t + 1 *)
  Lemma v_add : forall le M t ty n v, ty = tint \/ ty = tshort ->
    eval_expr ge e le M (Ebinop Oadd (Etempvar t ty) (Econst_int n tint) tint) v -> exists i, v = Vint i.
  Proof.
    intros le M t ty n v Hty H.
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end ].
    match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) ?w |- _ => apply RA.ev_const in H2; subst w end.
    match goal with Hb : sem_binary_operation _ _ ?w _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; destruct Hty as [-> | ->]; destruct w; cbn in Hb; try discriminate Hb;
      injection Hb as <-; eexists; reflexivity end.
  Qed.

  Lemma cast_i : forall i ty M v, ty = tint \/ ty = tshort -> sem_cast (Vint i) tint ty M = Some v ->
    exists j, v = Vint j.
  Proof. intros i ty M v [-> | ->] H; cbn in H; injection H as <-; eexists; reflexivity. Qed.

  Lemma acc_i : forall ty, ty = tint \/ ty = tshort -> exists ch, access_mode ty = By_value ch.
  Proof. intros ty [-> | ->]; eexists; reflexivity. Qed.

  Definition rhs_i (rhs : expr) : Prop := typeof rhs = tint
    /\ forall le M v, eval_expr ge e le M rhs v -> exists i, v = Vint i.

  Lemma r_c : forall n, rhs_i (Econst_int n tint).
  Proof. intros n. split; [ reflexivity | ]. intros le M v H. apply RA.ev_const in H. subst v. eexists; reflexivity. Qed.
  Lemma r_a : forall t ty n, ty = tint \/ ty = tshort -> rhs_i (Ebinop Oadd (Etempvar t ty) (Econst_int n tint) tint).
  Proof. intros t ty n Hty. split; [ reflexivity | ]. intros le M v H. exact (v_add le M t ty n v Hty H). Qed.

  Lemma a_st : forall x ty rhs, In x ff_statics -> ty = tint \/ ty = tshort -> rhs_i rhs -> aok (Evar x ty) rhs.
  Proof.
    intros x ty rhs Hin Hty (Et & Hr) le M b ofs bf v v' _ Hl Hv Hc. right.
    destruct (lv_static ge bH bD x _ _ _ _ _ _ Hin Hl) as (Hs & -> & ->).
    destruct (Hr le M v Hv) as (i & ->). rewrite Et in Hc. cbn [typeof] in Hc |- *.
    destruct (cast_i i ty M v' Hty Hc) as (j & ->). destruct (acc_i ty Hty) as (ch & Ha).
    split; [ reflexivity | split; [ reflexivity | exists x, ch, j; auto ] ].
  Qed.

  Lemma a_calls : forall rhs, rhs_i rhs ->
    aok (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._floor tshort) rhs.
  Proof.
    intros rhs (Et & Hr) le M b ofs bf v v' _ Hl Hv Hc. right.
    destruct (lv_calls_floor ge bH bD HC _ _ _ _ _ Hl) as (Hs & -> & ->).
    destruct (Hr le M v Hv) as (i & ->). rewrite Et in Hc. cbn [typeof] in Hc |- *.
    destruct (cast_i i tshort M v' (or_intror eq_refl) Hc) as (j & ->).
    split; [ reflexivity | split; [ reflexivity | exists SC._gNumCalls, Mint16signed, j ] ].
    split; [ right; right; left; reflexivity | split; [ exact Hs | split; reflexivity ] ].
  Qed.

  (* find_floor_from_list's only store is the height cell its last argument
     names: one of the two locals *)
  Lemma g_call : forall tk tres cc loc a0 a1 a2 a3 R,
    loc = SC._height \/ loc = SC._dynamicHeight -> tk <> SC._pfloor ->
    tri ge e IG
      (Scall (Some tk)
         (Evar SC._find_floor_from_list
            (Tfunction [tptr (Tstruct SC._SurfaceNode noattr); tint; tint; tint; tptr tfloat] tres cc))
         [a0; a1; a2; a3; Eaddrof (Evar loc tfloat) (tptr tfloat)]) IG R.
  Proof.
    intros tk tres cc loc a0 a1 a2 a3 R Hloc Ntk le M t le' M' out (Hp & T) H.
    assert (Hn : e ! SC._find_floor_from_list = None) by (apply ffe_other; intro HH; cbv in HH; discriminate HH).
    destruct (ffl_call _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hpin Hn H)
      as (node & x & y & z & ph & fl0 & Hargs & -> & -> & Hres).
    left. split; [ reflexivity | ].
    split; [ rewrite PTree.gso by exact (not_eq_sym Ntk); exact Hp | ].
    destruct Hres as [(-> & _) | (_ & h & Hst & _)]; [ exact T | ].
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
    match goal with Ha : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ =>
      inv Ha; [ | match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end ] end.
    match goal with Hc : sem_cast _ (typeof (Eaddrof _ _)) _ _ = Some _ |- _ =>
      cbn [typeof] in Hc; apply cast_ptr_same in Hc; subst end.
    cbn [Mem.storev] in Hst.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) ?bb _ _ |- _ =>
      assert (Nb : ~ Mem.valid_block g bb)
        by (destruct Hloc as [-> | ->]; [ rewrite (lv_H ge bH bD _ _ _ _ _ _ Hl); exact NH
                                        | rewrite (lv_D ge bH bD _ _ _ _ _ _ Hl); exact ND ]);
      apply (trk_new M M' bb Nb); [ | exact T ] end.
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Hst). intros i _ N. exact (N eq_refl).
  Qed.

  Ltac nid := let HH := fresh in intro HH; cbv in HH; discriminate HH.
  Ltac ins := cbn [In ff_statics]; repeat (first [ left; reflexivity | right ]).
  Ltac ity := first [ left; reflexivity | right; reflexivity ].
  Ltac rok := first [ apply r_c | apply r_a; ity ].
  Ltac walk :=
    lazymatch goal with
    | |- tri _ _ _ (Ssequence _ _) _ _ => eapply tri_seq; [ walk | walk ]
    | |- tri _ _ _ (Sifthenelse _ _ _) _ _ => eapply tri_ite; [ walk | walk ]
    | |- tri _ _ _ Sskip _ _ => eapply tri_skip
    | |- tri _ _ _ (Sreturn _) _ _ => eapply tri_ret; let HH := fresh in intros ? ? HH; exact (proj2 HH)
    | |- tri _ _ _ (Scall _ _ _) _ _ => eapply g_call; [ ity | nid ]
    | |- tri _ _ _ (Sset _ _) _ _ => eapply g_set; nid
    | |- tri _ _ _ (Sassign _ _) _ _ => eapply g_assign;
        first [ exact (a_H _ _) | exact (a_D _ _) | exact (a_pf _ _ _)
              | apply a_calls; rok | apply a_st; [ ins | ity | rok ] ]
    end.

  Lemma ff_tri : tri ge e IG (fn_body SC.f_find_floor) IG (fun _ M => trk M).
  Proof. cbn [fn_body SC.f_find_floor]. walk. Qed.
End FG.

(* find_floor: &local, a block newer than the ghost, is its only pointer *)
Lemma ff_ghost : forall (ge : genv), cenv_has ge -> ffl_pinned ge ->
  forall P Q g, (forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b -> Mem.valid_block g b) ->
  forall m xv yv zv bpf opf t m' vres, ~ Mem.valid_block g bpf -> trk ge P Q g m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor) [xv; yv; zv; Vptr bpf opf] t m' vres ->
  trk ge P Q g m'.
Proof.
  intros ge HC Hpin P Q g Vs m xv yv zv bpf opf t m' vres Nf T H.
  pose proof (trk_nb ge P Q g m T) as Hle.
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_floor fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with
  | A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB
  end.
  assert (NH : ~ Mem.valid_block g bH).
  { intros V. apply (Mem.fresh_block_alloc _ _ _ _ _ HA1). exact (Plt_Ple_trans _ _ _ V Hle). }
  assert (ND : ~ Mem.valid_block g bD).
  { intros V. apply (Mem.fresh_block_alloc _ _ _ _ _ HA2). apply (Mem.valid_block_alloc _ _ _ _ _ HA1).
    exact (Plt_Ple_trans _ _ _ V Hle). }
  assert (TB : trk ge P Q g mB).
  { apply (trk_new ge P Q g mA mB bD ND (Mem.alloc_unchanged_on _ _ _ _ _ _ HA2)).
    exact (trk_new ge P Q g m mA bH NH (Mem.alloc_unchanged_on _ _ _ _ _ _ HA1) T). }
  match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ =>
    assert (HI : IG ge P Q g bpf opf L mB)
      by (cbn [bind_parameter_temps SC.f_find_floor fn_params] in Hb; injection Hb as <-;
          split; [ ptg; reflexivity | exact TB ]) end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ ?M3 _ |- _ =>
    assert (T3 : trk ge P Q g M3)
      by (destruct (ff_tri ge HC Hpin P Q g Vs bpf opf bH bD Nf NH ND _ _ _ _ _ _ HI Hx) as [(_ & (_ & T3)) | (_ & T3)]; exact T3) end.
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ =>
    first [ change (Mem.free_list M [(bH, 0, 4); (bD, 0, 4)] = Some R) in Hf
          | change (Mem.free_list M [(bD, 0, 4); (bH, 0, 4)] = Some R) in Hf ];
    cbn [Mem.free_list] in Hf end.
  assert (FR : forall M M1 b, ~ Mem.valid_block g b -> Mem.free M b 0 4 = Some M1 -> trk ge P Q g M -> trk ge P Q g M1).
  { intros M M1 b Nb F TM. apply (trk_new ge P Q g M M1 b Nb); [ | exact TM ].
    apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros i _ N. exact (N eq_refl). }
  match goal with Hf : (match Mem.free ?M ?b1 0 4 with Some _ => _ | None => _ end) = Some _ |- _ =>
    destruct (Mem.free M b1 0 4) as [M4 |] eqn:F1; [ | discriminate Hf ];
    assert (T4 : trk ge P Q g M4) by exact (FR M M4 b1 ltac:(assumption) F1 T3) end.
  match goal with Hf : (match Mem.free ?M ?b1 0 4 with Some _ => _ | None => _ end) = Some _ |- _ =>
    destruct (Mem.free M b1 0 4) as [M5 |] eqn:F2; [ injection Hf as <- | discriminate Hf ];
    exact (FR M M5 b1 ltac:(assumption) F2 T4) end.
Qed.

Theorem ffh_ghost : forall (ge : genv), cenv_has ge -> ffl_pinned ge ->
  (forall b fd, Genv.find_symbol ge SC._find_floor = Some b ->
     Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal SC.f_find_floor) ->
  forall P Q g, (forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b -> Mem.valid_block g b) ->
  forall m xv yv zv t m' vres,
  Mem.unchanged_on P g m -> BhvStep.nvB Q g m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor_height) [xv; yv; zv] t m' vres ->
  exists g1, ss ge g g1 /\ Mem.unchanged_on P g1 m' /\ BhvStep.nvB Q g1 m'.
Proof.
  intros ge HC Hpin Hffr P Q g Vs m xv yv zv t m' vres U NV H.
  assert (T : trk ge P Q g m) by (exists g; split; [ apply ss_0 | exact (conj U NV) ]).
  pose proof (trk_nb ge P Q g m T) as Hle.
  change (trk ge P Q g m').
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_floor_height fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (NF : ~ Mem.valid_block g bF).
  { intros V. apply (Mem.fresh_block_alloc _ _ _ _ _ HA). exact (Plt_Ple_trans _ _ _ V Hle). }
  assert (TA : trk ge P Q g mA) by exact (trk_new ge P Q g m mA bF NF (Mem.alloc_unchanged_on _ _ _ _ _ _ HA) T).
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx into X0 end.
  cbn [fn_body SC.f_find_floor_height] in X0.
  apply RA.seq_inv in X0 as [(q1 & qe1 & qm1 & q2 & X1 & X2) | (X1 & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X1 eq_refl)) ].
  apply RA.seq_inv in X1 as [(q3 & qe3 & qm3 & q4 & X3 & X4) | (X3 & Xn)];
    [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X3 eq_refl)) ].
  apply RA.set_inv in X4 as (v4 & _ & -> & -> & _).
  apply RA.ret_inv in X2 as (-> & _).
  apply RA.call_inv in X3 as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  match type of Evf with eval_expr _ ?E _ _ (Evar _ ?ty) _ =>
    assert (He0 : E ! SC._find_floor = None)
      by (rewrite PTree.gso by (let HH := fresh in intro HH; cbv in HH; discriminate HH); apply PTree.gempty);
    destruct (RA.ev_fun ge E mA _ _ ty vf He0 eq_refl Evf) as (bf & Hsf & ->) end.
  rewrite (Hffr bf fd Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with Ea : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Ea end;
    try (match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end).
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end.
  all: match goal with Hg : (PTree.set _ _ _) ! _ = _ |- _ => rewrite PTree.gss in Hg end.
  2: discriminate.
  match goal with Hg : Some (bF, _) = Some (?y, _) |- _ => injection Hg; intros; subst y end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; apply cast_ptr_same in Hc; subst end.
  pose proof (ff_ghost ge HC Hpin P Q g Vs _ _ _ _ bF _ _ _ _ NF TA Hcall) as TB.
  match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ =>
    change (Mem.free_list M [(bF, 0, 4)] = Some R) in Hf; cbn [Mem.free_list] in Hf;
    destruct (Mem.free M bF 0 4) as [M5 |] eqn:F1; [ injection Hf as <- | discriminate Hf ];
    apply (trk_new ge P Q g M M5 bF NF); [ | exact TB ] end.
  apply (Mem.free_unchanged_on _ _ _ _ _ _ F1). intros i _ N. exact (N eq_refl).
Qed.
