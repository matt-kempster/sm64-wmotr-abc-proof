(* ======================================================================= *)
(* NtWalk.v -- the real update_non_terrain_objects, walked with a predicate   *)
(* per list and per node.  ObjLoop.nonterrain_keeps carries one P; clause H   *)
(* needs one before Mario's update and another after it (HoldFrame, header 3). *)
(*   step_L    one object's step: from Pi at the node to Pi at the next one   *)
(*             (the node or the list head), as the memory after it links it   *)
(*   in_list_pi  update_objects_in_list(list L), both loops, from step_L      *)
(*   nt_walk   P n before position n of sObjectListUpdateOrder (2 .. 9: lists *)
(*             10, 0, 5, 4, 2, 6, 8, 12) gives P 10 after the call            *)
(* The steps are ObjLoop's, with the position kept.  Not used by a capstone   *)
(* yet.                                                                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Globalenvs Events
  Cop Ctypes Clight ClightBigstep Clightdefs.
From SM64.Generated Require object_list_processor surface_load.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim ObjLoop.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Local Notation fo_next := (ObjLoop.fo_next lp H12).
  Local Notation fun_olp := (ObjLoop.fun_olp lp H12).
  Local Notation il_branch_q := (ObjLoop.il_branch_q lp H12).
  Local Notation sz_node := (ObjLoop.sz_node lp H12).
  Local Notation head_nt := (ObjLoop.head_nt lp).
  Local Notation call_il_nr := (ObjLoop.call_il_nr lp bm).
  Ltac kill_abn :=
    match goal with
    | A : exec_stmt _ _ _ _ _ ?s _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        exfalso; exact (Hn (plain_out _ _ _ _ _ _ _ _ _ A eq_refl))
    end.

  (* ---- 1. one list ---- *)
  Definition inL (L : nat) (m : mem) (hd v : val) : Prop :=
    in_ring G bm m hd v /\ exists la, Genv.find_symbol G OLP._gObjectListArray = Some la /\ hd = head_v la L.
  Lemma next_L : forall L m hd v, inL L m hd v ->
    exists b o nx, v = Vptr b o /\ Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 96))) = Some nx /\ (nx = hd \/ inL L m hd nx).
  Proof.
    intros L m hd v (Hr & Hh). destruct (ring_next G bm m hd v Hr) as (b & o & nx & E & Hl & Hn). exists b, o, nx.
    split; [ exact E | split; [ exact Hl | ] ]. destruct Hn as [-> | Hn]; [ left; reflexivity | right; exact (conj Hn Hh) ].
  Qed.
  Lemma hd_L : forall L m hd v, inL L m hd v -> exists b o, hd = Vptr b o.
  Proof. intros L m hd v (_ & la & _ & ->). unfold head_v. eauto. Qed.
  Section LIST.
    Variable L : nat.
    Variable Pi : val -> mem -> Prop.
    Definition step_L (f : function) : Prop := forall hd v le m t le' m' out, Pi v m -> inL L m hd v ->
      le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
      exec_stmt function_entry2 G empty_env le m (app_seq (loop_pre f) Sskip) t le' m' out ->
      inL L m' hd v /\ forall b o nx, v = Vptr b o -> Mem.loadv Mint32 m' (Vptr b (Ptrofs.add o (Ptrofs.repr 96))) = Some nx -> Pi nx m'.
    Hypothesis Hsa : step_L OLP.f_update_objects_starting_at.
    Hypothesis Hts : step_L OLP.f_update_objects_during_time_stop.
    Lemma sa_pi : forall m hd v0 t m' vr, Pi v0 m -> (v0 = hd \/ inL L m hd v0) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_starting_at) [hd; v0] t m' vr -> Pi hd m' /\ exists c, vr = Vint c.
    Proof.
      exact (fn_loop_keeps_ix G Pi (inL L) (next_L L) (hd_L L) fo_next (loop_pre OLP.f_update_objects_starting_at) sa_ns sa_nb Hsa
               OLP.f_update_objects_starting_at eq_refl eq_refl eq_refl sa_shape).
    Qed.
    Lemma ts_pi : forall m hd v0 t m' vr, Pi v0 m -> (v0 = hd \/ inL L m hd v0) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_during_time_stop) [hd; v0] t m' vr -> Pi hd m' /\ exists c, vr = Vint c.
    Proof.
      exact (fn_loop_keeps_ix G Pi (inL L) (next_L L) (hd_L L) fo_next (loop_pre OLP.f_update_objects_during_time_stop) ts_ns ts_nb Hts
               OLP.f_update_objects_during_time_stop eq_refl eq_refl eq_refl ts_shape).
    Qed.
    Theorem in_list_pi : forall m la t m' vr, Genv.find_symbol G OLP._gObjectListArray = Some la -> is_head G bm m (head_v la L) ->
      (forall nx, nx = head_v la L \/ inL L m (head_v la L) nx -> Pi nx m) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_in_list) [head_v la L] t m' vr ->
      Pi (head_v la L) m' /\ exists c, vr = Vint c.
    Proof.
      intros m la t m' vr Sla Hh He Hev.
      remember (Internal OLP.f_update_objects_in_list) as fd eqn:Efd. remember [head_v la L] as va eqn:Eva.
      destruct Hev as [mm ff vargs tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
        [ injection Efd as Eff; subst ff | discriminate Efd ]. subst vargs.
      destruct Hfe as [_ _ _ Hav Hb].
      cbn [fn_vars OLP.f_update_objects_in_list] in Hav. inversion Hav; subst ee mm1; subst e m; rename mm into m.
      cbn [fn_params OLP.f_update_objects_in_list bind_parameter_temps] in Hb. injection Hb as <-.
      unfold OLP.f_update_objects_in_list in Hx. cbn [fn_body] in Hx.
      destruct (head_next G bm m (head_v la L) Hh) as (bh & oh & nx & Ehd & Hlh & Hnx).
      apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
        [ | exfalso; exact (Xn (plain_out _ _ _ _ _ _ _ _ _ X1 eq_refl)) ].
      apply set_inv in X1 as (nv & Env & -> & -> & _).
      destruct (ev_fld G empty_env m _ OLP._objList OLP._ObjectNode OLP._next tnode nv Mint32 96 fo_next eq_refl Env)
        as (b & o & Hbo & Hl).
      rewrite PTree.gss in Hbo. assert (Ehd2 : head_v la L = Vptr b o) by congruence. clear Hbo. rewrite Ehd2 in Ehd. injection Ehd as <- <-.
      rewrite Hl in Hlh. injection Hlh as <-.
      assert (Hnx' : nv = head_v la L \/ inL L m (head_v la L) nv).
      { destruct Hnx as [E | E]; [ left; exact E | right; split; [ exact E | exists la; split; [ exact Sla | reflexivity ] ] ]. }
      pose proof (He nv Hnx') as HPn.
      apply seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
        [ | exfalso; exact (Xn (plain_out _ _ _ _ _ _ _ _ _ X3 eq_refl)) ].
      apply seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
        [ | exfalso; exact (Xn (plain_out _ _ _ _ _ _ _ _ _ X5 eq_refl)) ].
      apply set_inv in X5 as (w & Ew & -> & -> & _).
      apply if_inv in X6 as (cv & bb & Ecv & Bb & X6).
      assert (K : Pi (head_v la L) m3 /\ exists c, le3 ! OLP._count = Some (Vint c)).
      { destruct bb.
        - destruct (il_branch_q (Pi (head_v la L)) _ _ _ _ _ _ _ _ _ (head_v la L) nv dm_sa
                      (fun t0 m0' vr0 Hc => sa_pi m _ _ t0 m0' vr0 HPn Hnx' Hc)
                      X6 ltac:(getnorm_tac) ltac:(getnorm_tac)) as (HP3 & _ & Hc3).
          exact (conj HP3 Hc3).
        - destruct (il_branch_q (Pi (head_v la L)) _ _ _ _ _ _ _ _ _ (head_v la L) nv dm_ts
                      (fun t0 m0' vr0 Hc => ts_pi m _ _ t0 m0' vr0 HPn Hnx' Hc)
                      X6 ltac:(getnorm_tac) ltac:(getnorm_tac)) as (HP3 & _ & Hc3).
          exact (conj HP3 Hc3). }
      destruct K as (HP3 & c & Hc3).
      apply ret_inv in X4 as (-> & rv & Erv & ->). apply ev_temp in Erv. rewrite Hc3 in Erv. injection Erv as <-.
      cbn [fn_return OLP.f_update_objects_in_list outcome_result_value] in Hor. destruct Hor as (_ & Hcast).
      destruct (cast_tint _ _ _ Hcast) as (c' & ->).
      cbn in Hfr. injection Hfr as <-.
      split; [ exact HP3 | eauto ].
    Qed.
  End LIST.

  (* ---- 2. the eight lists ---- *)
  Section NT.
    Variable P : nat -> mem -> Prop.
    Hypothesis HPow : forall n m, P n m -> OW.obj_w G bm m.
    (* one list, from its head *)
    Hypothesis Hlist : forall n idx m la t m' vr, (2 <= n < 10)%nat -> nth n OW.upd_order 0 = Z.of_nat idx -> P n m ->
      Genv.find_symbol G OLP._gObjectListArray = Some la -> is_head G bm m (head_v la idx) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_in_list) [head_v la idx] t m' vr -> P (S n) m' /\ exists c, vr = Vint c.
    Hypothesis Hctr : forall n m b c m', P n m -> Genv.find_symbol G OLP._gObjectCounter = Some b ->
      Mem.store Mint32 m b 0 (Vint c) = Some m' -> P n m'.
    (* the frame block (filler[4]): ObjPhase's frame rows *)
    Variable FB : block -> Prop.
    Hypothesis Hblind : forall n b m m', FB b -> P n m -> ObjPhase.noref G b m ->
      Mem.unchanged_on (fun b' _ => b' <> b) m m' -> P n m'.
    Hypothesis Hfresh : forall n m m1 b, P n m -> Mem.alloc m 0 4 = (m1, b) ->
      FB b /\ ObjPhase.noref G b m /\ ObjPhase.noref G b m1.

    Lemma call_ix : forall n e le m t le' m' out tmpl tmp a idx,
      (2 <= n < 10)%nat -> nth n OW.upd_order 0 = Z.of_nat idx -> P n m -> e ! OLP._gObjectLists = None -> e ! OLP._update_objects_in_list = None ->
      (idx < 13)%nat -> typeof a = tint ->
      (forall gv v, eval_expr G e (PTree.set tmpl gv le) m a v -> v = Vint (Int.repr (Z.of_nat idx))) ->
      exec_stmt function_entry2 G e le m
        (Ssequence (Sset tmpl (Evar OLP._gObjectLists tnode))
           (Scall (Some tmp) (Evar OLP._update_objects_in_list (Tfunction [tnode] tint cc_default))
              [Ebinop Oadd (Etempvar tmpl tnode) a tnode])) t le' m' out ->
      P (S n) m' /\ out = Out_normal /\ exists c gv, le' = PTree.set tmp (Vint c) (PTree.set tmpl gv le).
    Proof.
      intros n e le m t le' m' out tmpl tmp a idx Hn2 Eidx HP He1 He2 Hidx Hta Ha H.
      apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn)]; [ | kill_abn ].
      apply set_inv in H1 as (gv & Egv & -> & -> & _).
      destruct (ev_gvar G e m le OLP._gObjectLists tnode gv Mint32 He1 eq_refl Egv) as (bg & Hbg & Hlg).
      destruct (HPow n m HP) as (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc).
      rewrite Hbg in S4. injection S4 as <-.
      cbn [Mem.loadv] in Hlg. rewrite Ptrofs.unsigned_zero, (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ Hc) in Hlg.
      injection Hlg as <-.
      apply call_inv in H2 as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
      cbn in Hcf. injection Hcf as <- <- <-.
      destruct (ev_fun G e m _ OLP._update_objects_in_list (Tfunction [tnode] tint cc_default) vf He2 eq_refl Evf)
        as (bf & Hs & ->).
      rewrite (fun_olp _ _ dm_il bf fd Hs Hff) in Hcall.
      destruct (exl1 _ _ _ _ _ _ _ Eal) as (ty1 & v1 & w1 & E1 & -> & Ev1 & C1). injection E1 as <-.
      apply ev_binop in Ev1 as (x1 & x2 & X1 & X2 & X3).
      apply ev_temp in X1. rewrite PTree.gss in X1. injection X1 as <-.
      rewrite (Ha _ _ X2) in X3. cbn [typeof] in X3. rewrite Hta in X3.
      assert (E : sem_binary_operation G Oadd (Vptr la Ptrofs.zero) tnode (Vint (Int.repr (Z.of_nat idx))) tint m
                  = Some (Vptr la (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof G (Tstruct OLP._ObjectNode noattr)))
                                                                    (Ptrofs.of_ints (Int.repr (Z.of_nat idx))))))) by reflexivity.
      rewrite E, sz_node, (ofs_idx _ Hidx) in X3. injection X3 as <-.
      cbn [typeof] in C1. apply cast_tnode in C1. subst w1.
      assert (Hh : is_head G bm m (head_v la idx)).
      { exists pool, la, rs, idx. split; [ | split; [ unfold OW.NLIST; lia | reflexivity ] ].
        split; [ exact S1 | split; [ exact S2 | ] ]. exists fl, bg, gmo, sdp, gdi, fs. tauto. }
      destruct (Hlist n idx m la _ m' vres Hn2 Eidx HP S2 Hh Hcall) as (HP' & c & ->).
      split; [ exact HP' | split; [ reflexivity | exists c, (Vptr la Ptrofs.zero); reflexivity ] ].
    Qed.

    Section Frame.
      Variable fb : block.
      Variable e : env.
      Hypothesis He1 : e ! OLP._gObjectLists = None.
      Hypothesis He2 : e ! OLP._update_objects_in_list = None.
      Hypothesis He3 : e ! OLP._gObjectCounter = None.
      Hypothesis He4 : e ! OLP._sObjectListUpdateOrder = None.

      (* the frame block, allocated and private, rides along (nrv) *)
      Definition Pf (n : nat) (m : mem) : Prop := P n m /\ ObjPhase.nrv G fb m.

      Lemma ctr_and : forall n m b c m', Pf n m -> Genv.find_symbol G OLP._gObjectCounter = Some b ->
        Mem.store Mint32 m b 0 (Vint c) = Some m' -> Pf n m'.
      Proof.
        intros n m b c m' (HP & Hv & Hn) Hs Hst.
        refine (conj (Hctr _ _ _ _ _ HP Hs Hst) (conj (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ Hv) _)).
        refine (ObjPhase.noref_store_sym _ _ _ _ _ _ _ _ (ex_intro _ _ Hs) _ Hst Hn).
        intros x o E. discriminate E.
      Qed.

      Lemma pow_f : forall n m, Pf n m -> OW.obj_w G bm m.
      Proof. intros n m H. exact (HPow n m (proj1 H)). Qed.

      Definition Knt (le : temp_env) (m : mem) : Prop :=
        exists n, Pf n m /\ le ! OLP._i = Some (Vint (Int.repr (Z.of_nat n))) /\ (2 <= n <= 10)%nat.

      Lemma it_nt : forall le m t le1 m1 out,
        exec_stmt function_entry2 G e le m (Ssequence nt_head nt_rest) t le1 m1 out -> Knt le m ->
        (out = Out_break /\ Pf 10 m1) \/ (out = Out_normal /\ Knt le1 m1).
      Proof.
        intros le m t le1 m1 out H (n & HP & Hi & Hn).
        destruct (HPow n m (proj1 HP)) as (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & Hc).
        destruct (OW.ow_order _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (ob & Hob & Hord).
        apply seq_inv in H as [(t1 & le2 & m2 & t2 & H1 & H2) | (H1 & Hn')].
        2: { destruct (head_nt _ _ _ _ _ _ _ n ob He4 Hob Hord Hi Hn H1) as (-> & _ & [(-> & ->) | (_ & E & _)]);
             [ left; split; [ reflexivity | exact HP ] | exfalso; exact (Hn' E) ]. }
        destruct (head_nt _ _ _ _ _ _ _ n ob He4 Hob Hord Hi Hn H1) as (-> & Hi2 & [(_ & E) | (Hlt & _ & Hli)]);
          [ discriminate E | ].
        unfold nt_rest, nt_loop_body, OLP.f_update_non_terrain_objects in H2. cbn [fn_body] in H2.
        apply seq_inv in H2 as [(t3 & le3 & m3 & t4 & H3 & H4) | (H3 & Hn')]; [ | kill_abn ].
        apply seq_inv in H3 as [(t5 & le5 & m5 & t6 & H5 & H6) | (H5 & Hn')]; [ | kill_abn ].
        destruct (nt_idx n ltac:(lia)) as (idx & Eidx & Hin & Hidx).
        assert (Ha : forall gv v, eval_expr G e (PTree.set OLP._t'4 gv le2) m (Etempvar OLP._listIndex tint) v ->
                       v = Vint (Int.repr (Z.of_nat idx))).
        { intros gv v Ev. apply ev_temp in Ev. rewrite PTree.gso in Ev by neq. rewrite Hli in Ev.
          injection Ev as <-. f_equal. f_equal. exact Eidx. }
        pose proof (call_il_nr e le2 m _ _ _ _ OLP._t'4 OLP._t'2 (Etempvar OLP._listIndex tint) idx fb
                      (HPow n m (proj1 HP)) (proj2 HP) He1 He2 Hidx eq_refl Ha H5) as HN5.
        destruct (call_ix n e le2 m _ _ _ _ OLP._t'4 OLP._t'2 (Etempvar OLP._listIndex tint) idx
                    (conj (proj1 Hn) Hlt) Eidx (proj1 HP) He1 He2 Hidx eq_refl Ha H5) as (HP5a & _ & c & gv & ->).
        assert (HP5 : Pf (S n) m5) by exact (conj HP5a HN5).
        apply seq_inv in H6 as [(t7 & le7 & m7 & t8 & H7 & H8) | (H7 & Hn')]; [ | kill_abn ].
        apply set_inv in H7 as (w & _ & -> & -> & _).
        assert (Ha2 : forall v, eval_expr G e (PTree.set OLP._t'3 w (PTree.set OLP._t'2 (Vint c) (PTree.set OLP._t'4 gv le2))) m5
                          (Ebinop Oadd (Etempvar OLP._t'3 tuint) (Etempvar OLP._t'2 tint) tuint) v -> exists c', v = Vint c').
        { intros v Ev. apply ev_binop in Ev as (y1 & y2 & Y1 & Y2 & Y3).
          apply ev_temp in Y2. rewrite PTree.gso, PTree.gss in Y2 by neq. injection Y2 as <-.
          cbn [typeof] in Y3. exact (add_u_i _ _ _ _ _ Y3). }
        destruct (ObjLoop.ctr_set lp (Pf (S n)) (ctr_and (S n)) _ _ _ _ _ _ _ _ HP5 He3 Ha2 (or_intror eq_refl) H8) as (HP8 & -> & _).
        apply set_inv in H4 as (vi & Evi & -> & -> & ->).
        apply ev_binop in Evi as (z1 & z2 & Z1 & Z2 & Z3).
        apply ev_temp in Z1. rewrite !PTree.gso in Z1 by neq. rewrite Hi2, Hi in Z1. injection Z1 as <-.
        apply ev_const in Z2. subst z2. cbn [typeof] in Z3.
        assert (E : sem_binary_operation G Oadd (Vint (Int.repr (Z.of_nat n))) tint (Vint (Int.repr 1)) tint m3
                    = Some (Vint (Int.add (Int.repr (Z.of_nat n)) (Int.repr 1)))) by reflexivity.
        rewrite E in Z3. injection Z3 as <-.
        right; split; [ reflexivity | ].
        exists (S n); split; [ exact HP8 | split; [ rewrite PTree.gss, (add1 n ltac:(lia)); reflexivity | lia ] ].
      Qed.

      Lemma loop_nt : forall le m t le' m' out,
        exec_stmt function_entry2 G e le m (Sloop (Ssequence nt_head nt_rest) Sskip) t le' m' out ->
        Knt le m -> Pf 10 m' /\ out = Out_normal.
      Proof.
        intros le m t le' m' out H. pose proof it_nt as IT.
        remember (Sloop (Ssequence nt_head nt_rest) Sskip) as S eqn:ES.
        revert ES. induction H; intros ES HK; try discriminate ES; injection ES as E1 E2; subst.
        - destruct (IT _ _ _ _ _ _ H HK) as [(-> & HP1) | (-> & _)]; inv H0. split; [ exact HP1 | reflexivity ].
        - apply skip_inv in H1 as (_ & _ & ->). inv H2.
        - destruct (IT _ _ _ _ _ _ H HK) as [(-> & HP1) | (-> & HK1)]; [ inv H0 | ].
          apply skip_inv in H1 as (-> & -> & _).
          eapply IHexec_stmt3; eauto.
      Qed.
    End Frame.

    Ltac envtac := rewrite PTree.gso by neq; apply PTree.gempty.

    (* update_non_terrain_objects: PROVED from the per-object rows *)
    Theorem nt_walk : ObjPhase.call_rel G (P 2%nat) (P 10%nat) OLP._update_non_terrain_objects.
    Proof.
      intros bf fd m vargs t m' vr Hs Hf HP Hev.
      rewrite (fun_olp _ _ dm_nt bf fd Hs Hf) in Hev.
      remember (Internal OLP.f_update_non_terrain_objects) as fd' eqn:Efd.
      destruct Hev as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
        [ injection Efd as Eff; subst ff | discriminate Efd ].
      destruct Hfe as [_ _ _ Hav Hb].
      cbn [fn_vars OLP.f_update_non_terrain_objects] in Hav.
      inversion Hav as [ | e0 m0 id0 ty0 vs0 m1 b1 m2 e2 Hal Hrest ]; subst.
      inversion Hrest; subst.
      change (sizeof G (tarray tuchar 4)) with 4 in Hal.
      destruct (Hfresh _ _ _ _ HP Hal) as (Hfb & Hn0 & Hn1).
      match type of Hal with Mem.alloc _ 0 4 = (?mx, _) => rename mx into ma end.
      assert (HP1 : P 2%nat ma).
      { apply (Hblind 2%nat b1 _ _ Hfb HP Hn0).
        apply (Mem.unchanged_on_implies (fun _ _ => True)); [ | intros; exact I ].
        exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Hal). }
      rewrite nt_shape in Hx.
      apply seq_inv in Hx as [(t1 & le1 & m3 & t2 & X1 & X2) | (X1 & Xn)]; [ | kill_abn ].
      apply set_inv in X1 as (iv & Eiv & -> & -> & _). apply ev_const in Eiv. subst iv.
      destruct (loop_nt b1 (PTree.set OLP._filler (b1, tarray tuchar 4) empty_env)
                  ltac:(envtac) ltac:(envtac) ltac:(envtac) ltac:(envtac) _ _ _ _ _ _ X2)
        as ((HP2 & _ & Hn2) & _).
      { exists 2%nat. split; [ exact (conj HP1 (conj (Mem.valid_new_block _ _ _ _ _ Hal) Hn1)) | split; [ apply PTree.gss | lia ] ]. }
      change (blocks_of_env G (PTree.set OLP._filler (b1, tarray tuchar 4) empty_env)) with [(b1, 0, 4)] in Hfr.
      apply ObjPhase.free_list_one in Hfr.
      apply (Hblind 10%nat b1 _ _ Hfb HP2 Hn2).
      apply (Mem.free_unchanged_on _ _ _ _ _ _ Hfr). intros i _ N. exact (N eq_refl).
    Qed.
  End NT.
End Walk.
