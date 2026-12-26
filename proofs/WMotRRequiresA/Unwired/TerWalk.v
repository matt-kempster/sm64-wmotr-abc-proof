(* ======================================================================= *)
(* TerWalk.v -- the real update_terrain_objects (ring 11, then ring 9),      *)
(* walked with a CURSOR.  ObjLoop.terrain_keeps_ix carries one P; clause H   *)
(* also needs a fact about the ring 9 slots still to run (`every lid from    *)
(* here on is live'): once a lid has been removed no single P says it.       *)
(*   Cu l m      the caller's fact; l = the ring 9 slots still to run        *)
(*   cur_row     one object's step: ObjLoop.ter_row's claims, ring 9 as it   *)
(*               was, and Cu for the rest; the first loop runs only outside  *)
(*               a time stop, the second only in one (tsa)                   *)
(*   ter_walk    P, Cu of all of ring 9 and post_clear, to P and Cu []       *)
(* The steps are ObjLoop's TerrainIx, with the cursor beside the budget.     *)
(* Not used by a capstone yet.                                               *)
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
  Local Notation inr_L := (ObjLoop.inr_L lp bm).
  Local Notation next_L := (ObjLoop.next_L lp bm).
  Local Notation hd_L := (ObjLoop.hd_L lp bm).
  Local Notation ow_rs := (ObjLoop.ow_rs lp bm).
  Local Notation pool_la := (ObjLoop.pool_la lp).
  Local Notation sdyn_nonneg := (ObjLoop.sdyn_nonneg lp).
  Local Notation fo_next := (ObjLoop.fo_next lp H12).
  Local Notation fun_olp := (ObjLoop.fun_olp lp H12).
  Local Notation il_branch_q := (ObjLoop.il_branch_q lp H12).
  Local Notation ctr_set := (ObjLoop.ctr_set lp).
  Local Notation sz_node := (ObjLoop.sz_node lp H12).
  Local Notation tmp_int := (ObjLoop.tmp_int lp).
  Ltac kill_abn :=
    match goal with
    | A : exec_stmt _ _ _ _ _ ?s _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        exfalso; exact (Hn (plain_out _ _ _ _ _ _ _ _ _ A eq_refl))
    end.
    Variable P : mem -> Prop.
    Variable Cu : list Z -> mem -> Prop.
    Hypothesis HPow : forall m, P m -> OW.obj_w G bm m.
    (* the slots of ring 9 still to run, seen from list L with suffix suf *)
    Definition todo (L : nat) (rs : list (list Z)) (suf : list Z) : list Z := if Nat.eqb L 11 then nth 9 rs [] else suf.
    Definition cur_row (b : bool) (f : function) : Prop :=
      forall L hd v k pre post rs pool la le m t le' m' out, (L = 11 \/ L = 9)%nat ->
        P m -> OW.tsa G m = b -> in_ring_l G bm ter_ls m hd v -> vbud G m v ->
        (* vbud does not say that ITS slot number is in range; this one is k *)
        (OW.tsa G m = false -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS) ->
        Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
        OW.rings m pool la = Some rs -> nth L rs [] = pre ++ k :: post -> v = OW.slot_v pool k ->
        Cu (todo L rs (k :: post)) m ->
        le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
        exec_stmt function_entry2 G empty_env le m (app_seq (loop_pre f) Sskip) t le' m' out ->
        P m' /\ in_ring_l G bm ter_ls m' hd v /\ ter_post G m m' v
        /\ (forall rs', OW.rings m' pool la = Some rs' -> nth 9 rs' [] = nth 9 rs []) /\ Cu (todo L rs post) m'.
    Hypothesis Hsa : cur_row false OLP.f_update_objects_starting_at.
    Hypothesis Hts : cur_row true OLP.f_update_objects_during_time_stop.
    Hypothesis Hctr : forall m b c m', P m -> Genv.find_symbol G OLP._gObjectCounter = Some b ->
      Mem.store Mint32 m b 0 (Vint c) = Some m' -> P m'.
    Hypothesis Hctu : forall l m b c m', P m -> Cu l m -> Genv.find_symbol G OLP._gObjectCounter = Some b ->
      Mem.store Mint32 m b 0 (Vint c) = Some m' -> Cu l m'.

    (* ObjLoop.bud, and Cu of what is left *)
    Definition Bd (L : nat) (v : val) (m : mem) : Prop :=
      exists pool la rs suf,
        Genv.find_symbol G OLP._gObjectPool = Some pool
        /\ Genv.find_symbol G OLP._gObjectListArray = Some la
        /\ OW.rings m pool la = Some rs /\ suf_at pool la L (nth L rs []) v suf
        /\ (OW.tsa G m = true
            \/ OW.ctrv G m + OW.sumz (map (OW.sdyn G pool m) suf)
               + (if Nat.eqb L 11 then OW.sumz (map (OW.sdyn G pool m) (nth 9 rs [])) else 0)
               <= OW.NS + OW.DS)
        /\ Cu (todo L rs suf) m.
    Definition Pi (L : nat) (v : val) (m : mem) : Prop := P m /\ Bd L v m.
    Definition Pib (b : bool) (L : nat) (v : val) (m : mem) : Prop := Pi L v m /\ OW.tsa G m = b.
    Definition entC (L : nat) (m : mem) : Prop :=
      forall la nx, Genv.find_symbol G OLP._gObjectListArray = Some la ->
        Mem.load Mint32 m la (Z.of_nat L * OW.NODESZ + OW.O_NEXT) = Some nx -> Bd L nx m.
    Definition Cu9 (m : mem) : Prop := forall pool la rs, Genv.find_symbol G OLP._gObjectPool = Some pool ->
      Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> Cu (nth 9 rs []) m.

    Lemma step_ix : forall bt f, cur_row bt f -> forall L, (L = 11 \/ L = 9)%nat ->
      forall hd v le m t le' m' out, Pib bt L v m -> inr_L L m hd v ->
      le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
      exec_stmt function_entry2 G empty_env le m (app_seq (loop_pre f) Sskip) t le' m' out ->
      inr_L L m' hd v /\ forall b o nx, v = Vptr b o ->
        Mem.loadv Mint32 m' (Vptr b (Ptrofs.add o (Ptrofs.repr 96))) = Some nx -> Pib bt L nx m'.
    Proof.
      intros bt f Hrow L HL hd v le m t le' m' out ((HP & pool & la & rs & suf & Sp & Sla & Hrs & (pre & Epre & Ev) & Hb & HC) & Hts0)
        (Hin & Hhd) Hv Ho Hx.
      assert (HLt : (L < OW.NLIST)%nat) by (unfold OW.NLIST; destruct HL as [-> | ->]; lia).
      (* the cursor is a node: its suffix is k :: post *)
      destruct suf as [| k post].
      { exfalso. cbn [first_v] in Ev.
        destruct Hin as ((pool' & la' & rs' & i & k' & Ha & _ & _ & _ & Ev') & _).
        destruct Ha as (Sp' & _). rewrite Sp in Sp'. injection Sp' as <-.
        rewrite Ev in Ev'. unfold OW.slot_v in Ev'. injection Ev' as E _. exact (pool_la _ _ Sp Sla (eq_sym E)). }
      cbn [first_v] in Ev.
      assert (Hk : In k (nth L rs [])) by (rewrite Epre; apply in_or_app; right; left; reflexivity).
      pose proof (ring_k _ _ _ _ _ _ Hrs HLt Hk) as Hkr.
      assert (Hvb : vbud G m v).
      { destruct Hb as [Ht | Hb]; [ left; exact Ht | right ]. exists pool, k.
        split; [ exact Sp | split; [ exact Ev | ] ].
        cbn [map] in Hb. rewrite sumz_cons in Hb.
        pose proof (sumz_nonneg (OW.sdyn G pool m) post (sdyn_nonneg pool m)) as N1.
        pose proof (sumz_nonneg (OW.sdyn G pool m) (nth 9 rs []) (sdyn_nonneg pool m)) as N2.
        destruct (Nat.eqb L 11); lia. }
      assert (Hkb : OW.tsa G m = false -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS).
      { intros Et. destruct Hb as [Hb | Hb]; [ rewrite Et in Hb; discriminate Hb | ].
        cbn [map] in Hb. rewrite sumz_cons in Hb.
        pose proof (sumz_nonneg (OW.sdyn G pool m) post (sdyn_nonneg pool m)) as N1.
        pose proof (sumz_nonneg (OW.sdyn G pool m) (nth 9 rs []) (sdyn_nonneg pool m)) as N2.
        destruct (Nat.eqb L 11); lia. }
      destruct (Hrow L hd v k pre post rs pool la le m t le' m' out HL HP Hts0 Hin Hvb Hkb Sp Sla Hrs Epre Ev HC Hv Ho Hx) as (HP' & Hin' & Hpost & H9 & HC').
      split; [ exact (conj Hin' Hhd) | ].
      intros b o nx Evb Hl.
      destruct (ow_rs m' pool la (HPow m' HP') Sp Sla) as (rs' & _ & _ & _ & _ & _ & _ & Hrs' & _).
      destruct (Hpost pool la rs rs' Sp Sla Hrs Hrs') as (Ha & Hbb & Hc & Hd).
      destruct (Ha L ltac:(unfold ter_ls; destruct HL as [-> | ->]; cbn; tauto)) as (ext & Eext & Fext).
      pose proof (rings_nth _ _ _ _ Hrs' L HLt) as Hri'.
      destruct (ring_i_order _ _ _ _ _ Hri') as (_ & Hsucc).
      assert (E' : nth L rs' [] = pre ++ k :: (post ++ ext))
        by (rewrite Eext, Epre, <- app_assoc; reflexivity).
      pose proof (Hsucc pre k (post ++ ext) E') as Hlk.
      rewrite Ev in Evb. unfold OW.slot_v in Evb. injection Evb as <- <-.
      cbn [Mem.loadv] in Hl. rewrite add96 in Hl by (unfold OW.OSZ, OW.NSLOT in *; try rewrite maxu; lia).
      unfold OW.O_NEXT in Hlk. rewrite Hlk in Hl. injection Hl as <-.
      split; [ | rewrite Hd; exact Hts0 ]. split; [ exact HP' | ].
      exists pool, la, rs', (post ++ ext).
      split; [ exact Sp | split; [ exact Sla | split; [ exact Hrs' | split; [ | split ] ] ] ].
      - exists (pre ++ [k]). split; [ rewrite E', <- app_assoc; reflexivity | reflexivity ].
      - rewrite Hd. destruct (OW.tsa G m) eqn:Et; [ left; reflexivity | right ].
        destruct Hb as [Hb | Hb]; [ first [ discriminate Hb | rewrite Et in Hb; discriminate Hb ] | ].
        specialize (Hc k Hkr Ev). unfold OW.dyn in Hc. rewrite Et in Hc.
        assert (Hpost_in : forall k', In k' post -> In k' (nth 11 rs []) \/ In k' (nth 9 rs [])).
        { intros k' Hk'. assert (In k' (nth L rs [])) by (rewrite Epre; apply in_or_app; right; right; exact Hk').
          destruct HL as [-> | ->]; [ left | right ]; assumption. }
        rewrite map_app, sumz_app, (sumz_zero (OW.sdyn G pool m') ext (fun k' Hk' => proj1 (Forall_forall _ _) Fext k' Hk')).
        rewrite (sumz_ext (OW.sdyn G pool m') (OW.sdyn G pool m) post (fun k' Hk' => Hbb k' (Hpost_in k' Hk'))).
        cbn [map] in Hb. rewrite sumz_cons in Hb.
        destruct HL as [-> | ->]; cbn [Nat.eqb] in Hb |- *; [ | lia ].
        destruct (Ha 9%nat ltac:(unfold ter_ls; cbn; tauto)) as (ext9 & E9 & F9).
        rewrite E9, map_app, sumz_app, (sumz_zero (OW.sdyn G pool m') ext9 (fun k' Hk' => proj1 (Forall_forall _ _) F9 k' Hk')).
        rewrite (sumz_ext (OW.sdyn G pool m') (OW.sdyn G pool m) (nth 9 rs []) (fun k' Hk' => Hbb k' (or_intror Hk'))).
        lia.
      - unfold todo in HC' |- *. rewrite (H9 rs' Hrs'). destruct HL as [-> | ->]; cbn [Nat.eqb] in HC' |- *; [ exact HC' | ].
        assert (Ex : ext = []).
        { pose proof (H9 rs' Hrs') as E9. rewrite E', Epre in E9. apply app_inv_head in E9. injection E9 as E9.
          rewrite <- (app_nil_r post) in E9 at 2. exact (app_inv_head _ _ _ E9). }
        rewrite Ex, app_nil_r. exact HC'.
    Qed.

    Lemma sa_keeps_ix : forall L, (L = 11 \/ L = 9)%nat -> forall m hd v0 t m' vr, Pib false L v0 m ->
      (v0 = hd \/ inr_L L m hd v0) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_starting_at) [hd; v0] t m' vr ->
      Pib false L hd m' /\ exists c, vr = Vint c.
    Proof.
      intros L HL.
      exact (fn_loop_keeps_ix G (Pib false L) (inr_L L) (next_L L) (hd_L L) fo_next
               (loop_pre OLP.f_update_objects_starting_at) sa_ns sa_nb (step_ix _ _ Hsa L HL)
               OLP.f_update_objects_starting_at eq_refl eq_refl eq_refl sa_shape).
    Qed.
    Lemma ts_keeps_ix : forall L, (L = 11 \/ L = 9)%nat -> forall m hd v0 t m' vr, Pib true L v0 m ->
      (v0 = hd \/ inr_L L m hd v0) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_during_time_stop) [hd; v0] t m' vr ->
      Pib true L hd m' /\ exists c, vr = Vint c.
    Proof.
      intros L HL.
      exact (fn_loop_keeps_ix G (Pib true L) (inr_L L) (next_L L) (hd_L L) fo_next
               (loop_pre OLP.f_update_objects_during_time_stop) ts_ns ts_nb (step_ix _ _ Hts L HL)
               OLP.f_update_objects_during_time_stop eq_refl eq_refl eq_refl ts_shape).
    Qed.

    (* the gate of update_objects_in_list reads what the loader reads *)
    Lemma gate_tsa : forall le m g cv bb, Genv.find_symbol G OLP._gTimeStopState = Some g ->
      Mem.load Mint32 m g 0 = Some cv -> le ! OLP._t'3 = Some cv ->
      forall x, eval_expr G empty_env le m (Eunop Onotbool (Ebinop Oand (Etempvar OLP._t'3 tuint)
        (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 6) tint) tint) tuint) tint) x ->
      bool_val x tint m = Some bb -> OW.tsa G m = negb bb.
    Proof.
      intros le m g cv bb Sg Lg Lt x Ev Bv.
      apply (ObjLoop.ev_unop lp) in Ev as (v1 & Ev & Eu). apply ev_binop in Ev as (a1 & a2 & A1 & A2 & Eb).
      apply ev_temp in A1. rewrite Lt in A1. injection A1 as <-.
      apply ev_binop in A2 as (c1 & c2 & C1 & C2 & Es). apply ev_const in C1, C2. subst c1 c2.
      assert (Q : sem_binary_operation G Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 6)) tint m = Some (Vint (Int.shl (Int.repr 1) (Int.repr 6)))) by reflexivity.
      cbn [typeof] in Es, Eb, Eu. rewrite Q in Es. injection Es as <-. clear Q.
      destruct cv as [| i | | | | bp op ];
        try (match type of Eb with ?L = _ => assert (Q : L = None) by reflexivity; rewrite Q in Eb; discriminate Eb end).
      assert (Q : sem_binary_operation G Oand (Vint i) tuint (Vint (Int.shl (Int.repr 1) (Int.repr 6))) tint m
                  = Some (Vint (Int.and i (Int.shl (Int.repr 1) (Int.repr 6))))) by reflexivity.
      rewrite Q in Eb. injection Eb as <-. clear Q.
      change (Int.shl (Int.repr 1) (Int.repr 6)) with (Int.repr 64) in Eu.
      unfold OW.tsa. change surface_load._gTimeStopState with OLP._gTimeStopState. rewrite Sg, Lg.
      assert (Q : sem_unary_operation Onotbool (Vint (Int.and i (Int.repr 64))) tuint m = Some (Val.of_bool (Int.eq (Int.and i (Int.repr 64)) Int.zero))).
      { unfold sem_unary_operation, sem_notbool, bool_val. cbn [classify_bool typeconv remove_attributes change_attributes tuint]. cbn.
        destruct (Int.eq (Int.and i (Int.repr 64)) Int.zero); reflexivity. }
      rewrite Q in Eu. injection Eu as <-.
      destruct (Int.eq (Int.and i (Int.repr 64)) Int.zero); injection Bv as <-; reflexivity.
    Qed.

    Theorem in_list_keeps_ix : forall L, (L = 11 \/ L = 9)%nat -> forall m la t m' vr, P m -> entC L m ->
      Genv.find_symbol G OLP._gObjectListArray = Some la -> is_head G bm m (head_v la L) ->
      eval_funcall function_entry2 G m (Internal OLP.f_update_objects_in_list) [head_v la L] t m' vr ->
      Pi L (head_v la L) m' /\ exists c, vr = Vint c.
    Proof.
      intros L HL m la t m' vr HP He Sla Hh Hev.
      assert (Hin : hd_in G ter_ls (head_v la L))
        by (exists la, L; split; [ exact Sla | split; [ unfold ter_ls; destruct HL as [-> | ->]; cbn; tauto | reflexivity ] ]).
      assert (HLt : (L < 13)%nat) by (destruct HL as [-> | ->]; lia).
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
      (* the entry facts at the first node *)
      assert (HPn : Pi L nv m).
      { split; [ exact HP | apply (He la nv Sla) ].
        unfold head_v in Ehd2. injection Ehd2 as <- <-.
        cbn [Mem.loadv] in Hl. rewrite add96 in Hl by (unfold OW.NODESZ; try rewrite maxu; lia).
        exact Hl. }
      assert (Hnx' : nv = head_v la L \/ inr_L L m (head_v la L) nv).
      { destruct Hnx as [E | E]; [ left; exact E | right ].
        split; [ exact (conj E Hin) | exists la; split; [ exact Sla | reflexivity ] ]. }
      apply seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
        [ | exfalso; exact (Xn (plain_out _ _ _ _ _ _ _ _ _ X3 eq_refl)) ].
      apply seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
        [ | exfalso; exact (Xn (plain_out _ _ _ _ _ _ _ _ _ X5 eq_refl)) ].
      apply set_inv in X5 as (w & Ew & -> & -> & _).
      apply if_inv in X6 as (cv & bb & Ecv & Bb & X6).
      destruct (ev_gvar G empty_env m _ OLP._gTimeStopState tuint w Mint32 (PTree.gempty _ _) eq_refl Ew) as (g & Sg & Lg).
      cbn [Mem.loadv] in Lg. rewrite Ptrofs.unsigned_zero in Lg.
      pose proof (gate_tsa _ m g w bb Sg Lg (PTree.gss _ _ _) cv Ecv Bb) as Ts.
      assert (K : Pi L (head_v la L) m3 /\ exists c, le3 ! OLP._count = Some (Vint c)).
      { destruct bb.
        - destruct (il_branch_q (Pib false L (head_v la L)) _ _ _ _ _ _ _ _ _ (head_v la L) nv dm_sa
                      (fun t0 m0' vr0 Hc => sa_keeps_ix L HL m _ _ t0 m0' vr0 (conj HPn Ts) Hnx' Hc)
                      X6 ltac:(getnorm_tac) ltac:(getnorm_tac)) as (HP3 & _ & Hc3).
          exact (conj (proj1 HP3) Hc3).
        - destruct (il_branch_q (Pib true L (head_v la L)) _ _ _ _ _ _ _ _ _ (head_v la L) nv dm_ts
                      (fun t0 m0' vr0 Hc => ts_keeps_ix L HL m _ _ t0 m0' vr0 (conj HPn Ts) Hnx' Hc)
                      X6 ltac:(getnorm_tac) ltac:(getnorm_tac)) as (HP3 & _ & Hc3).
          exact (conj (proj1 HP3) Hc3). }
      destruct K as (HP3 & c & Hc3).
      apply ret_inv in X4 as (-> & rv & Erv & ->). apply ev_temp in Erv. rewrite Hc3 in Erv. injection Erv as <-.
      cbn [fn_return OLP.f_update_objects_in_list outcome_result_value] in Hor. destruct Hor as (_ & Hcast).
      destruct (cast_tint _ _ _ Hcast) as (c' & ->).
      cbn in Hfr. injection Hfr as <-.
      split; [ exact HP3 | eauto ].
    Qed.

    Lemma entC11 : forall m, P m -> OW.post_clear G m -> Cu9 m -> entC 11 m.
    Proof.
      intros m HP Hpc H9 la nx Sla Hl. destruct (ObjLoop.ent11 lp bm P HPow m HP Hpc la nx Sla Hl) as (pool & la' & rs & suf & Sp & Sl & R & A & B).
      exists pool, la', rs, suf. exact (conj Sp (conj Sl (conj R (conj A (conj B (H9 pool la' rs Sp Sl R)))))).
    Qed.
    Lemma entC9 : forall m la, Genv.find_symbol G OLP._gObjectListArray = Some la -> Bd 11 (head_v la 11) m -> entC 9 m.
    Proof.
      intros m la Sla (pool & la' & rs & suf & Sp & Sl & R & A & B & C) la2 nx S2 Hl.
      destruct (ObjLoop.ent9 lp m la Sla ltac:(exists pool, la', rs, suf; auto) la2 nx S2 Hl) as (pool1 & la1 & rs1 & suf1 & Sp1 & Sl1 & R1 & A1 & B1).
      rewrite Sp in Sp1. injection Sp1 as <-. rewrite Sl in Sl1. injection Sl1 as <-. rewrite R in R1. injection R1 as <-. rewrite Sl in S2. injection S2 as <-.
      (* list 9 is entered at its head: the suffix is the whole ring *)
      destruct (ring_i_order _ _ _ _ _ (rings_nth _ _ _ _ R 9 ltac:(unfold OW.NLIST; lia))) as (H0 & _).
      rewrite H0 in Hl. injection Hl as <-. exists pool, la', rs, (nth 9 rs []).
      split; [ exact Sp | split; [ exact Sl | split; [ exact R | split; [ exists []; split; reflexivity | split; [ | exact C ] ] ] ] ].
      destruct suf as [| k post];
        [ | exfalso; destruct A as (pre & _ & Ev); cbn [first_v] in Ev; unfold head_v, OW.slot_v in Ev; injection Ev as E _;
            rewrite Sla in Sl; injection Sl as <-; exact (pool_la _ _ Sp Sla (eq_sym E)) ].
      destruct B as [Ht | Hb]; [ left; exact Ht | right ].
      cbn [Nat.eqb map] in Hb |- *. unfold OW.sumz in Hb |- *. cbn [fold_right] in Hb. lia.
    Qed.
    (* at the head nothing is left to run *)
    Lemma bd_end : forall m la, Genv.find_symbol G OLP._gObjectListArray = Some la -> Bd 9 (head_v la 9) m -> Cu [] m.
    Proof.
      intros m la Sla (pool & la' & rs & suf & Sp & Sl & R & A & _ & C). rewrite Sla in Sl. injection Sl as <-.
      destruct suf as [| k post]; [ exact C | ].
      exfalso. destruct A as (pre & _ & Ev). cbn [first_v] in Ev. unfold head_v, OW.slot_v in Ev. injection Ev as E _. exact (pool_la _ _ Sp Sla (eq_sym E)).
    Qed.
    Lemma Hctr_ix : forall L hd m b c m', Pi L hd m -> Genv.find_symbol G OLP._gObjectCounter = Some b ->
      Mem.store Mint32 m b 0 (Vint c) = Some m' -> Pi L hd m'.
    Proof.
      intros L hd m b c m' (HP & (pool & la & rs & suf & Sp & Sl & R & A & B & C)) Hs Hst. split; [ exact (Hctr _ _ _ _ HP Hs Hst) | ].
      pose proof (ObjLoop.ctr_K lp _ _ _ _ Hs Hst) as K. rename Sl into Sla.
      assert (Kp : forall ch z, Mem.load ch m' pool z = Mem.load ch m pool z)
        by (apply (K _ _ Sp); vm_compute; discriminate).
      assert (Kl : forall ch z, Mem.load ch m' la z = Mem.load ch m la z)
        by (apply (K _ _ Sla); vm_compute; discriminate).
      assert (Kp' : forall z, OW.ld32 m' pool z = OW.ld32 m pool z)
        by (intros z; rewrite !ld32_eq; apply Kp).
      assert (Kl' : forall z, OW.ld32 m' la z = OW.ld32 m la z)
        by (intros z; rewrite !ld32_eq; apply Kl).
      assert (Es : forall k, OW.sdyn G pool m' k = OW.sdyn G pool m k)
        by (intros k; unfold OW.sdyn, OW.runs; rewrite !Kp'; reflexivity).
      assert (Et : OW.tsa G m' = OW.tsa G m).
      { unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:Ht; [ | reflexivity ].
        rewrite (K _ _ Ht); [ reflexivity | vm_compute; discriminate ]. }
      assert (Ec : OW.ctrv G m' = OW.ctrv G m).
      { unfold OW.ctrv. destruct (Genv.find_symbol G surface_load._gSurfacesAllocated) as [ba|] eqn:Ha; [ | reflexivity ].
        rewrite (K _ _ Ha); [ reflexivity | vm_compute; discriminate ]. }
      exists pool, la, rs, suf. rewrite (rings_ext m m' pool la Kp' Kl'), Et, Ec.
      rewrite !(map_ext _ _ Es).
      exact (conj Sp (conj Sla (conj R (conj A (conj B (Hctu _ _ _ _ _ HP C Hs Hst)))))).
    Qed.

    Lemma call_il_ix : forall e le m t le' m' out tmpl tmp a idx,
      (idx = 11 \/ idx = 9)%nat -> P m -> entC idx m ->
      e ! OLP._gObjectLists = None -> e ! OLP._update_objects_in_list = None -> typeof a = tint ->
      (forall gv v, eval_expr G e (PTree.set tmpl gv le) m a v -> v = Vint (Int.repr (Z.of_nat idx))) ->
      exec_stmt function_entry2 G e le m
        (Ssequence (Sset tmpl (Evar OLP._gObjectLists tnode))
           (Scall (Some tmp) (Evar OLP._update_objects_in_list (Tfunction [tnode] tint cc_default))
              [Ebinop Oadd (Etempvar tmpl tnode) a tnode])) t le' m' out ->
      (exists la, Genv.find_symbol G OLP._gObjectListArray = Some la /\ Pi idx (head_v la idx) m')
      /\ out = Out_normal /\ exists c gv, le' = PTree.set tmp (Vint c) (PTree.set tmpl gv le).
    Proof.
      intros e le m t le' m' out tmpl tmp a idx HL HP He He1 He2 Hta Ha H.
      assert (Hidx : (idx < 13)%nat) by (destruct HL as [-> | ->]; lia).
      apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn)]; [ | kill_abn ].
      apply set_inv in H1 as (gv & Egv & -> & -> & _).
      destruct (ev_gvar G e m le OLP._gObjectLists tnode gv Mint32 He1 eq_refl Egv) as (bg & Hbg & Hlg).
      destruct (HPow m HP) as (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc).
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
      destruct (in_list_keeps_ix idx HL m la _ m' vres HP He S2 Hh Hcall) as (HP' & c & ->).
      split; [ exists la; exact (conj S2 HP') | split; [ reflexivity | exists c, (Vptr la Ptrofs.zero); reflexivity ] ].
    Qed.

    Theorem ter_walk : ObjPhase.call_rel G (fun m => (P m /\ OW.post_clear G m) /\ Cu9 m) (fun m => P m /\ Cu [] m) OLP._update_terrain_objects.
    Proof.
      intros bf fd m vargs t m' vr Hs Hf ((HP & Hpc) & HC9) Hev.
      rewrite (fun_olp _ _ dm_ter bf fd Hs Hf) in Hev.
      remember (Internal OLP.f_update_terrain_objects) as fd' eqn:Efd.
      destruct Hev as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
        [ injection Efd as Eff; subst ff | discriminate Efd ].
      destruct Hfe as [_ _ _ Hav Hb].
      cbn [fn_vars OLP.f_update_terrain_objects] in Hav. inversion Hav; subst ee mm1; subst e m; rename mm into m.
      unfold OLP.f_update_terrain_objects in Hx. cbn [fn_body] in Hx.
      apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)]; [ | kill_abn ].
      apply seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)]; [ | kill_abn ].
      destruct (call_il_ix _ _ _ _ _ _ _ _ _ (Econst_int (Int.repr 11) tint) 11%nat (or_introl eq_refl) HP
                  (entC11 _ HP Hpc HC9) (PTree.gempty _ _) (PTree.gempty _ _)
                  eq_refl (fun gv v Ev => ev_const _ _ _ _ _ _ _ Ev) X3)
        as ((la & Sla & HP3) & _ & c3 & gv3 & ->).
      destruct (ctr_set (Pi 11 (head_v la 11)) (Hctr_ix 11 (head_v la 11)) _ _ _ _ _ _ _ _ HP3 (PTree.gempty _ _)
                  (fun v Ev => tmp_int _ _ _ _ _ _ _ (PTree.gss _ _ _) Ev)
                  (or_introl eq_refl) X4) as (HP1 & -> & _).
      apply seq_inv in X2 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)]; [ | kill_abn ].
      destruct (call_il_ix _ _ _ _ _ _ _ _ _ (Econst_int (Int.repr 9) tint) 9%nat (or_intror eq_refl) (proj1 HP1)
                  (entC9 _ la Sla (proj2 HP1)) (PTree.gempty _ _) (PTree.gempty _ _)
                  eq_refl (fun gv v Ev => ev_const _ _ _ _ _ _ _ Ev) X5)
        as ((la5 & Sla5 & HP5) & _ & c5 & gv5 & ->).
      assert (HE : P m5 /\ Cu [] m5) by exact (conj (proj1 HP5) (bd_end _ la5 Sla5 (proj2 HP5))).
      destruct (ctr_set (fun m0 => P m0 /\ Cu [] m0) (fun m0 b0 c0 m0' Q S0 St => conj (Hctr _ _ _ _ (proj1 Q) S0 St) (Hctu _ _ _ _ _ (proj1 Q) (proj2 Q) S0 St)) _ _ _ _ _ _ _ _ HE (PTree.gempty _ _)
                  (fun v Ev => tmp_int _ _ _ _ _ _ _ (PTree.gss _ _ _) Ev)
                  (or_introl eq_refl) X6) as (HP6 & -> & _).
      cbn in Hfr. injection Hfr as <-. exact HP6.
    Qed.
End Walk.
