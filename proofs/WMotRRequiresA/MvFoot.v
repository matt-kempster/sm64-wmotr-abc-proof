(* ====================================================================== *)
(* MvFoot (GOAL 2): where mtxf_align_terrain_triangle writes.             *)
(*                                                                        *)
(* align_with_floor (mario_actions_moving.c) calls it on                  *)
(* sFloorAlignMatrix[m->unk00].  CamFootKit's class walker, run on the    *)
(* real bodies: memory changes only in sFloorAlignMatrix and find_floor's *)
(* three counters (and in blocks born during the call).  The counters are *)
(* bounded to the byte (cnt_w): the walks' regions of them are no larger, *)
(* so find_floor is a leaf here, proved from its own body (ff_leaf).      *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Bool Classical_Prop.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Errors.
From SM64.Generated Require mario math_util surface_collision mario_actions_moving.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound ObjTable.
From SM64.Proofs Require Import LocalVarsSurface.
From SM64.Proofs Require MtxfBody FpuFloor SpawnBodies SurfaceBodies MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require CamFootInst.
Import ListNotations.
Local Open Scope Z_scope.

Module MU := math_util.
Module SC := surface_collision.
Module MOV := mario_actions_moving.

Definition al_FP : list ident := [].   (* no whole block: the matrix is a byte range *)
(* the counters, and how many bytes from 0 find_floor writes *)
Definition cnts : list (ident * Z) :=
  [(SC._gFindFloorIncludeSurfaceIntangible, 2); (SC._gNumFindFloorMisses, 4); (SC._gNumCalls, 2)].
Definition al_XP : list ident := map fst cnts.
Definition ff_sig : fsig := ([fA; fA; fA; fF], fA).
Definition al_leaf : ftab :=
  [(SC._find_floor, ff_sig);
   (MU._vec3f_set, ([fFC 12; fA; fA; fA], fFC 12)); (MU._vec3f_cross, ([fFC 12; fA; fA], fFC 12));
   (MU._find_vector_perpendicular_to_plane, ([fFC 12; fA; fA; fA], fFC 12));
   (MU._vec3f_normalize, ([fFC 12], fFC 12))].
Definition al_walk : list (ident * nat * fsig) :=
  [(MU._mtxf_align_terrain_triangle, 13%nat, ([fC 64; fA; fA; fA], fN))].
Definition al_tab : ftab := map (fun e => let '(fid, _, s) := e in (fid, s)) al_walk ++ al_leaf.
(* find_floor_from_list: its own table *)
Definition ffl_sig : fsig := ([fA; fA; fA; fA; fF], fA).
Definition ffl_tab : ftab := [(SC._find_floor_from_list, ffl_sig)].
Lemma ffl_chk : fchk (prog_comp_env SC.prog) al_FP [] ffl_tab [] ffl_sig SC.f_find_floor_from_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition al_ent_ok (e : ident * nat * fsig) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p => match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchk (prog_comp_env p) al_FP [] al_tab [] s f
      | _ => false end
  | None => false end.
Lemma al_walk_ok : forallb al_ent_ok al_walk = true.
Proof. vm_compute. reflexivity. Qed.

Section AF.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Let ge := lp_ge lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  (* the matrix written: 64 bytes at c0 of cb (sFloorAlignMatrix's block) *)
  Variables (cb : block) (c0 : Z) (nl : block).
  Hypothesis Hc0 : 0 <= c0 /\ c0 + 64 <= Ptrofs.max_unsigned.
  Hypothesis Hcbc : forall g, In g al_XP -> Genv.find_symbol ge g <> Some cb.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hcbnl : Plt cb nl.

  Let al_SZ := Hc0.
  Lemma al_Pfp : forall x c, pin_of x [] = Some c -> mem_idf x al_FP = false.
  Proof. intros x c H. discriminate H. Qed.
  Lemma al_Pcb : forall x c b, pin_of x [] = Some c -> Genv.find_symbol ge x = Some b -> b <> cb.
  Proof. intros x c b H. discriminate H. Qed.

  (* the counters' bytes find_floor does not write are as at the start *)
  Variable ms : mem.
  Definition Rk (b : block) (z : Z) : Prop :=
    exists g n, In (g, n) cnts /\ Genv.find_symbol ge g = Some b /\ ~ (0 <= z < n).
  Definition CInv (m : mem) : Prop := Mem.unchanged_on Rk ms m.

  Lemma cnt_not_FP : forall g n, In (g, n) cnts -> mem_idf g al_FP = false.
  Proof.
    intros g n H. cbn [cnts In] in H.
    repeat (destruct H as [H | H]; [injection H as <- <-; vm_compute; reflexivity |]). destruct H.
  Qed.
  Lemma Rk_not_A0 : forall b z, Rk b z -> ~ A0 ge al_FP cb c0 64 nl b z.
  Proof.
    intros b z (g & n & Hg & Hs & _) [(g' & Hg' & Hs') | [A | (Eb & _)]].
    - assert (E : g' = g) by (eapply Genv.genv_vars_inj; eassumption). subst g'.
      rewrite (cnt_not_FP _ _ Hg) in Hg'. discriminate Hg'.
    - exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Hs) A)).
    - rewrite Eb in Hs. exact (Hcbc g (in_map fst _ _ Hg) Hs).
  Qed.
  Lemma CInv_ok : forall m m', Ple nl (Mem.nextblock m) ->
      Mem.unchanged_on (fun b z => ~ (FB0 ge al_FP b \/ Ple nl b \/ (b = cb /\ c0 <= z < c0 + 64)) /\
                                    ~ (exists x c, pin_of x [] = Some c /\ Genv.find_symbol ge x = Some b /\ 0 <= z < 4))
        m m' -> CInv m -> CInv m'.
  Proof.
    intros m m' _ U I. eapply Mem.unchanged_on_trans; [exact I |].
    eapply Mem.unchanged_on_implies; [exact U |]. intros b z R _. split; [exact (Rk_not_A0 b z R) |].
    intros (x & c & Hp & _). discriminate Hp.
  Qed.

  Notation frA := (FR ge al_FP [] cb c0 64 nl al_XP).
  Notation stA := (St ge al_FP [] cb c0 64 nl CInv).
  Notation okA := (vokm ge al_FP cb c0 64 nl).

  (* ---- find_floor ---- *)
  Lemma surf_LO : linkorder SC.prog lp.
  Proof. exact (linked12_LO_surf lp H12). Qed.

  Lemma ffl_tab_good : TabGood ge al_FP [] ffl_tab [] (fun _ _ => False).
  Proof.
    intros fid s Hf b fd Hs Hff. unfold ft_find, ffl_tab in Hf. cbn [find fst] in Hf.
    destruct (Pos.eqb SC._find_floor_from_list fid) eqn:E; [| discriminate Hf].
    apply Pos.eqb_eq in E. subst fid. cbv beta iota in Hf. injection Hf as <-.
    destruct (linkorder_resolves_funct lp _ _ _ surf_LO SurfaceBodies.surf_dm_ffl) as (b' & Hs' & Hff').
    unfold ge, lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-.
    rewrite Hff' in Hff. injection Hff as <-.
    left. exists SC.f_find_floor_from_list, (prog_comp_env SC.prog).
    split; [reflexivity | split; [| exact ffl_chk]].
    intros id c Hc'. exact (linkorder_comp_env_extends lp _ id c surf_LO Hc').
  Qed.

  Lemma ffl_spec : forall b fd, Genv.find_symbol ge SC._find_floor_from_list = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    fspec ge al_FP [] cb c0 64 nl al_XP CInv fd ffl_sig.
  Proof.
    intros b fd Hs Hff.
    exact (cf_good_spec ge al_FP [] cb c0 64 nl al_SZ HG al_Pfp al_Pcb al_XP CInv CInv_ok
             ffl_tab [] (fun _ _ => False) (fun _ _ F => False_ind _ F) ffl_tab_good
             (fun ty s Hf => match Hf in _ = o return match o with Some _ => _ | None => True end with eq_refl => I end)
             fd _ (ffl_tab_good SC._find_floor_from_list _ eq_refl b fd Hs Hff)).
  Qed.

  Definition ff_locs : list ident := map fst (fn_vars SC.f_find_floor).
  Definition ff_set (id : ident) (a : expr) : bool := negb (Pos.eqb id SC._pfloor).
  Definition ff_store (l r : expr) : bool :=
    match l with
    | Evar x ty => MtxfBody.is_byval ty &&
        (mem_idf x ff_locs || existsb (fun p => Pos.eqb x (fst p) && Z.leb (chunk_size_of ty) (snd p)) cnts)
    | Efield (Evar x (Tstruct sid _)) f ty => MtxfBody.is_byval ty && negb (mem_idf x ff_locs)
        && existsb (fun p => Pos.eqb x (fst p) && Z.leb (chunk_size_of ty) (snd p)) cnts
        && match (prog_comp_env SC.prog) ! sid with
           | Some co => complete_members (prog_comp_env SC.prog) (co_members co) &&
                        match field_offset (prog_comp_env SC.prog) f (co_members co) with
                        | OK (0, Full) => true | _ => false end
           | None => false end
    | Ederef (Etempvar x _) ty => MtxfBody.is_byval ty && Pos.eqb x SC._pfloor
    | _ => false
    end.
  Definition ff_call (o : option ident) (a : expr) (al : list expr) : bool :=
    match o with Some x => negb (Pos.eqb x SC._pfloor) | None => true end &&
    match a, al with
    | Evar f (Tfunction [_; _; _; _; tptr] _ _), [_; _; _; _; Eaddrof (Evar x _) _] =>
        Pos.eqb f SC._find_floor_from_list && negb (mem_idf f ff_locs) && mem_idf x ff_locs
    | _, _ => false
    end.
  Lemma ff_chk : SpawnBodies.sw_chk ff_set ff_store ff_call (fun _ => true) (fn_body SC.f_find_floor) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma st_same : forall m m', stA m -> Mem.nextblock m' = Mem.nextblock m -> CInv m' -> stA m'.
  Proof.
    intros m m' (_ & Hn) Nb I. split; [split; [intros x c b Hp; discriminate Hp | exact I] | rewrite Nb; exact Hn].
  Qed.

  (* a counter's store *)
  Lemma store_cnt : forall ch m b z v m' g n, Mem.store ch m b z v = Some m' ->
    In (g, n) cnts -> Genv.find_symbol ge g = Some b -> z = 0 -> size_chunk ch <= n -> stA m ->
    frA m m' /\ stA m'.
  Proof.
    intros ch m b z v m' g n Hst Hg Hs -> Hn HS. pose proof HS as ((_ & I) & _).
    split; [split; [exact (PK_store _ _ _ _ _ _ Hst) |] |].
    - eapply Mem.store_unchanged_on; [exact Hst |]. intros i _ (_ & _ & N). apply N.
      exists g. split; [| exact Hs]. apply CamFootInst.In_mem_idf. exact (in_map fst _ _ Hg).
    - apply (st_same m); [exact HS | exact (Mem.nextblock_store _ _ _ _ _ _ Hst) |].
      eapply Mem.unchanged_on_trans; [exact I |].
      eapply Mem.store_unchanged_on; [exact Hst |]. intros i Hi (g' & n' & Hg' & Hs' & R).
      assert (E : g' = g) by (eapply Genv.genv_vars_inj; eassumption). subst g'.
      assert (n' = n).
      { clear - Hg Hg'. cbn [cnts In] in Hg, Hg'.
        repeat (destruct Hg as [Hg | Hg]; [injection Hg as <- <-; repeat (destruct Hg' as [Hg' | Hg'];
          [try discriminate Hg'; injection Hg' as <-; reflexivity |]); destruct Hg' |]). destruct Hg. }
      subst n'. apply R. lia.
  Qed.

  Lemma cnt_of : forall x k, existsb (fun p => Pos.eqb x (fst p) && Z.leb k (snd p)) cnts = true ->
    exists n, In (x, n) cnts /\ k <= n.
  Proof.
    intros x k H. apply existsb_exists in H as ([g n] & Hg & H). cbn [fst snd] in H.
    apply andb_true_iff in H as [E L]. apply Pos.eqb_eq in E. subst g. apply Z.leb_le in L. eauto.
  Qed.

  Lemma ff_leaf : fspec ge al_FP [] cb c0 64 nl al_XP CInv (Internal SC.f_find_floor) ff_sig.
  Proof.
    unfold fspec, ff_sig. intros m vargs t m3 vres Hev Hva Hs.
    inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => rename He into Hentry end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hor end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into Hfree end.
    match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hb into Hx end.
    refine (cf_wrap ge al_FP [] cb c0 64 nl HG al_Pfp al_Pcb al_XP CInv CInv_ok _ _ _ _ _ _ _ _ _ _ _ Hentry Hor Hfree Hs _).
    intros Hs1.
    inv Hentry.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    pose proof Hs as (_ & Hnl).
    pose proof (av_blocks ge _ _ _ _ _ nl Hav
                  ltac:(intros x b ty Hx0; rewrite PTree.gempty in Hx0; discriminate Hx0) Hnl) as Hblk.
    assert (HeL : forall x, mem_idf x ff_locs = true -> exists b ty, e ! x = Some (b, ty)).
    { intros x Hl. apply (alloc_variables_in_bound _ _ _ _ _ _ Hav). unfold mem_idf in Hl.
      apply existsb_exists in Hl as (y & Hy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Hy. }
    assert (HeN : forall x, mem_idf x ff_locs = false -> e ! x = None).
    { intros x Hl. rewrite (alloc_variables_unbound _ _ _ _ _ _ Hav x); [apply PTree.gempty |].
      intros Hy. pose proof (CamFootInst.In_mem_idf _ _ Hy) as Ht. unfold ff_locs in Hl. congruence. }
    assert (N1 : Ple (Mem.nextblock m) (Mem.nextblock m1)) by exact (proj1 (av_old ge _ _ _ _ _ Hav)).
    set (P := fun le : temp_env => forall v, le ! SC._pfloor = Some v -> okA m1 fF v).
    assert (HP1 : P le1).
    { inversion Hva as [| c1 v1 cs1 vs1 _ H1']; subst. inversion H1' as [| c2 v2 cs2 vs2 _ H2']; subst.
      inversion H2' as [| c3 v3 cs3 vs3 _ H3']; subst. inversion H3' as [| c4 v4 cs4 vs4 K4 H4']; subst.
      inversion H4'; subst. cbn [fn_params SC.f_find_floor bind_parameter_temps] in Hbp. injection Hbp as <-.
      intros v Hv. rewrite PTree.gss in Hv. injection Hv as <-.
      exact (fvok_mono _ _ _ _ _ _ _ _ _ _ N1 K4). }
    set (SI := fun mm => frA m1 mm /\ stA mm).
    assert (Hloc : forall x tx le mm loc ofs bf, mem_idf x ff_locs = true ->
              eval_lvalue ge e le mm (Evar x tx) loc ofs bf ->
              ofs = Ptrofs.zero /\ Ple nl loc /\ Plt loc (Mem.nextblock m1)).
    { intros x tx le mm loc ofs bf Hl Hv. destruct (HeL _ Hl) as (b & ty & He).
      inv Hv; [| congruence]. split; [reflexivity |]. eapply Hblk; eassumption. }
    destruct (SpawnBodies.sw_walk ge e SI P (fun _ => True) ff_set ff_store ff_call (fun _ => true))
      with (e1 := e) (le := le1) (m := m1) (s := fn_body SC.f_find_floor) (t := t) (le' := le2) (m' := m2) (out := out)
      as ((HF2 & HS2) & _).
    - (* set *)
      intros id a le mm v Hok HP0 _ _ w Hw. unfold ff_set in Hok. apply negb_true_iff, Pos.eqb_neq in Hok.
      rewrite PTree.gso in Hw by congruence. exact (HP0 w Hw).
    - (* store *)
      intros l r le mm t0 le' m' out0 Hok HP0 Hx0 (HF0 & HS0).
      assert (W : frA mm m' /\ stA m').
      { inv Hx0. unfold ff_store in Hok.
        destruct l; try discriminate Hok.
        - (* a variable *)
          apply andb_true_iff in Hok as [Hbv Hok].
          match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
            destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & Hfull) end.
          destruct (mem_idf i ff_locs) eqn:El.
          + match goal with Hv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (Hloc _ _ _ _ _ _ _ El Hv) as (-> & L1 & _) end.
            refine (store_A0 ge al_FP [] cb c0 64 nl HG al_Pfp al_Pcb al_XP CInv CInv_ok _ _ _ _ _ _ Hst _ HS0).
            intros j _. right; left. exact L1.
          + cbn [orb] in Hok. destruct (cnt_of _ _ Hok) as (n & Hg & Hn).
            match goal with Hv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hv end; [rewrite (HeN _ El) in *; discriminate |].
            refine (store_cnt _ _ _ _ _ _ i n Hst Hg _ (Ptrofs.unsigned_zero) _ HS0); [assumption |].
            rewrite (proj1 (Hfull eq_refl)). exact Hn.
        - (* *pfloor *)
          destruct l; try discriminate Hok. apply andb_true_iff in Hok as [Hbv Ex]. apply Pos.eqb_eq in Ex. subst i.
          match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
            destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & _) end.
          match goal with Hv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hv end.
          match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hv end;
            [| match goal with Hv : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hv end].
          refine (store_A0 ge al_FP [] cb c0 64 nl HG al_Pfp al_Pcb al_XP CInv CInv_ok _ _ _ _ _ _ Hst _ HS0).
          intros j _. match goal with Hg : le' ! _ = Some (Vptr ?bb ?oo) |- _ =>
            pose proof (HP0 _ Hg bb oo eq_refl) as X end.
          cbn [fpc] in X. destruct X as [X | (X & _)]; [left; exact X | right; left; exact X].
        - (* gNumCalls.floor *)
          destruct l; try discriminate Hok. destruct t1; try discriminate Hok.
          apply andb_true_iff in Hok as [Hok Hfo]. apply andb_true_iff in Hok as [Hok Hc].
          apply andb_true_iff in Hok as [Hbv El]. apply negb_true_iff in El.
          destruct ((prog_comp_env SC.prog) ! i1) as [co |] eqn:Eco; [| discriminate Hfo].
          apply andb_true_iff in Hfo as [Hcm Hfo].
          destruct (field_offset (prog_comp_env SC.prog) i (co_members co)) as [[z bf0] |] eqn:Efo; [| discriminate Hfo].
          destruct z; try discriminate Hfo. destruct bf0; try discriminate Hfo.
          match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
            destruct (assign_store _ _ _ _ _ _ _ _ Ha Hbv) as (ch & v' & Hst & Hfull) end.
          destruct (cnt_of _ _ Hc) as (n & Hg & Hn).
          match goal with Hv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hv end;
            cbn [typeof] in *; try congruence.
          match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
          match goal with Hv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv end; [rewrite (HeN _ El) in *; discriminate |].
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
            try (match goal with Ha : access_mode _ = _ |- _ => discriminate Ha end).
          match goal with H1 : Tstruct _ _ = Tstruct _ _ |- _ => injection H1; intros; subst end.
          pose proof (linkorder_comp_env_extends lp _ _ _ surf_LO Eco) as Eco2.
          change (prog_comp_env lp) with (genv_cenv ge) in Eco2.
          match goal with H1 : _ ! ?id0 = Some ?c0, H2 : field_offset _ i (co_members ?c0) = _ |- _ =>
            lazymatch c0 with co => fail | _ => rewrite Eco2 in H1; injection H1 as <- end end.
          match goal with H1 : field_offset _ _ _ = OK (?d, ?b0) |- _ => is_var d;
            change (genv_cenv ge) with (prog_comp_env lp) in H1;
            rewrite (linkorder_field_offset_agree lp _ _ _ surf_LO Hcm) in H1; rewrite Efo in H1; injection H1 as <- <- end.
          refine (store_cnt _ _ _ _ _ _ i0 n Hst Hg _ _ _ HS0);
            [assumption | reflexivity |].
          rewrite (proj1 (Hfull eq_refl)). exact Hn. }
      destruct W as (W1 & W2). split; [exact (FR_trans ge al_FP [] cb c0 64 nl al_XP _ _ _ HF0 W1) | exact W2].
    - (* call *)
      intros o a al le mm t0 le' m' out0 Hok HP0 Hx0 (HF0 & HS0).
      unfold ff_call in Hok. apply andb_true_iff in Hok as [Ho Hok].
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hok.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hok.
      destruct targs as [| ty1 [| ty2 [| ty3 [| ty4 [| ty5 [|]]]]]]; try discriminate Hok.
      destruct al as [| a1 [| a2 [| a3 [| a4 [| a5 [|]]]]]]; try discriminate Hok;
        try (destruct a5; try discriminate Hok; destruct a5; discriminate Hok).
      destruct a5 as [ | | | | | | | a5' aty | | | | | | ]; try discriminate Hok.
      destruct a5' as [ | | | | x xty | | | | | | | | | ]; try discriminate Hok.
      apply andb_true_iff in Hok as [Hok Hxl]. apply andb_true_iff in Hok as [Hf Hfl].
      apply Pos.eqb_eq in Hf. subst fid. apply negb_true_iff in Hfl.
      inv Hx0.
      match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
      match goal with Hee : eval_expr _ _ _ _ (Evar _ _) ?vf |- _ =>
        destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hee (HeN _ Hfl)) as (lf & Hsy & ->) end.
      match goal with Hff : Genv.find_funct _ _ = Some ?fd, Hfc : eval_funcall _ _ _ ?fd ?va _ _ ?vr |- _ =>
        assert (HA : Forall2 (okA mm) [fA; fA; fA; fA; fF] va);
        [| destruct (ffl_spec lf fd Hsy Hff _ _ _ _ _ Hfc HA HS0) as (F3 & S3 & _);
           split; [split; [exact (FR_trans ge al_FP [] cb c0 64 nl al_XP _ _ _ HF0 F3) | exact S3] |];
           destruct o as [y |]; cbn [set_opttemp]; [| exact HP0];
           intros w Hw; apply negb_true_iff, Pos.eqb_neq in Ho; rewrite PTree.gso in Hw by congruence; exact (HP0 w Hw)] end.
      repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
      match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
      do 4 (constructor; [intros bb oo _; exact I |]). constructor; [| constructor].
      match goal with Hv : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Hv end;
        [| match goal with Hv : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hv end].
      match goal with Hv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (Hloc _ _ _ _ _ _ _ Hxl Hv) as (-> & L1 & L2) end.
      intros bb oo E. subst.
      match goal with Hc : sem_cast _ _ _ _ = Some (Vptr _ _) |- _ =>
        pose proof (sem_cast_vptr_inv _ _ _ _ _ _ Hc) as X; injection X as <- <- end.
      cbn [fpc]. right. split; [exact L1 | exact (Plt_Ple_trans _ _ _ L2 (FR_nb _ _ _ _ _ _ _ _ _ _ HF0))].
    - intros; exact I.
    - exact Hx.
    - reflexivity.
    - exact ff_chk.
    - exact HP1.
    - split; [apply FR_refl | exact Hs1].
    - split; [exact HF2 | split; [exact HS2 |]].
      destruct out as [| | | [[v ty] |]]; cbn; try exact I. intros bb oo _. exact I.
  Qed.

  Definition alLeaf (fd : Clight.fundef) (s : fsig) : Prop :=
    exists fid b, ft_find fid al_leaf = Some s /\ Genv.find_symbol ge fid = Some b /\
                  Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.

  Lemma al_math : forall fid f b fd,
      (prog_defmap math_util.prog) ! fid = Some (Gfun (Internal f)) ->
      Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      fd = Internal f.
  Proof.
    intros fid f b fd Hdm Hs Hff.
    destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_math lp H12) Hdm) as (b' & Hs' & Hff').
    unfold ge, lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-.
    rewrite Hff' in Hff. injection Hff as <-. reflexivity.
  Qed.

  Let shadow := shadow_leaf_c ge al_FP [] cb c0 64 nl al_SZ HG al_Pfp al_Pcb al_XP CInv CInv_ok Hcbnl.

  Definition sq_cok (ds : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
    MtxfBody.sq_call_ok a al && match o with Some x => negb (mem_idf x ds) | None => true end.
  Definition nocall (o : option ident) (a : expr) (al : list expr) : bool := false.

  Lemma al_leaf_ok : forall fd s, alLeaf fd s -> fspec ge al_FP [] cb c0 64 nl al_XP CInv fd s.
  Proof.
    intros fd s (fid & b & Hf & Hs & Hff).
    unfold ft_find, al_leaf in Hf. cbn [find fst] in Hf.
    destruct (Pos.eqb SC._find_floor fid) eqn:E0.
    { apply Pos.eqb_eq in E0. subst fid. cbv beta iota in Hf; injection Hf as <-.
      destruct (linkorder_resolves_funct lp _ _ _ surf_LO MtxfBody.surf_dm_ff2) as (b' & Hs' & Hff').
      pose proof (eq_trans (eq_sym Hs) Hs') as E'. injection E' as <-.
      pose proof (eq_trans (eq_sym Hff) Hff') as E'. injection E' as ->. exact ff_leaf. }
    destruct (Pos.eqb MU._vec3f_set fid) eqn:E1.
    { apply Pos.eqb_eq in E1. subst fid. cbv beta iota in Hf; injection Hf as <-.
      rewrite (al_math MU._vec3f_set MU.f_vec3f_set b fd ltac:(vm_compute; reflexivity) Hs Hff).
      refine (shadow MU.f_vec3f_set _ _ 12 (CamFootInst.ptr_temps MU.f_vec3f_set) _ _
                (match fn_body MU.f_vec3f_set with Ssequence _ r => r | _ => Sskip end)
                nocall _ eq_refl eq_refl eq_refl _ _ _ _);
        [intros; discriminate | vm_compute; reflexivity ..]. }
    destruct (Pos.eqb MU._vec3f_cross fid) eqn:E2.
    { apply Pos.eqb_eq in E2. subst fid. cbv beta iota in Hf; injection Hf as <-.
      rewrite (al_math MU._vec3f_cross MU.f_vec3f_cross b fd ltac:(vm_compute; reflexivity) Hs Hff).
      refine (shadow MU.f_vec3f_cross _ _ 12 MtxfBody.cross_dts _ _
                (match fn_body MU.f_vec3f_cross with Ssequence _ r => r | _ => Sskip end)
                nocall _ eq_refl eq_refl eq_refl _ _ _ _);
        [intros; discriminate | vm_compute; reflexivity ..]. }
    destruct (Pos.eqb MU._find_vector_perpendicular_to_plane fid) eqn:E3.
    { apply Pos.eqb_eq in E3. subst fid. cbv beta iota in Hf; injection Hf as <-.
      rewrite (al_math MU._find_vector_perpendicular_to_plane MU.f_find_vector_perpendicular_to_plane b fd
                 ltac:(vm_compute; reflexivity) Hs Hff).
      refine (shadow MU.f_find_vector_perpendicular_to_plane _ _ 12 MtxfBody.fvptp_dts _ _
                (match fn_body MU.f_find_vector_perpendicular_to_plane with Ssequence _ r => r | _ => Sskip end)
                nocall _ eq_refl eq_refl eq_refl _ _ _ _);
        [intros; discriminate | vm_compute; reflexivity ..]. }
    destruct (Pos.eqb MU._vec3f_normalize fid) eqn:E4.
    { apply Pos.eqb_eq in E4. subst fid. cbv beta iota in Hf; injection Hf as <-.
      rewrite (al_math MU._vec3f_normalize MU.f_vec3f_normalize b fd ltac:(vm_compute; reflexivity) Hs Hff).
      refine (shadow MU.f_vec3f_normalize _ _ 12 MtxfBody.norm_dts _ _
                (match fn_body MU.f_vec3f_normalize with Ssequence _ r => r | _ => Sskip end)
                (sq_cok MtxfBody.norm_dts) _ eq_refl eq_refl eq_refl _ _ _ _);
        [| vm_compute; reflexivity ..].
      intros bd o a al le mm t le' mm' out Hc Hx.
      unfold sq_cok in Hc. apply andb_true_iff in Hc as [Hc Ho].
      split; [exact (MtxfBody.sq_call_memid lp H12 Hsq bd o a al le mm t le' mm' out Hc Hx) |].
      intros x Hd. inv Hx. destruct o as [y |]; cbn [set_opttemp]; [| reflexivity].
      apply PTree.gso. intros ->. rewrite Hd in Ho. discriminate Ho. }
    cbv beta iota in Hf; discriminate Hf.
  Qed.

  Lemma al_tab_good : TabGood ge al_FP [] al_tab [] alLeaf.
  Proof.
    intros fid s Hf b fd Hs Hff.
    unfold al_tab in Hf. destruct (CamFootInst.ft_find_app _ _ _ _ Hf) as [Hw | Hl].
    - destruct (CamFootInst.ft_find_walk _ _ _ Hw) as (i & Hin).
      pose proof (proj1 (forallb_forall _ _) al_walk_ok _ Hin) as Hc.
      unfold al_ent_ok in Hc.
      destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
      destruct ((prog_defmap p) ! fid) as [[[f|ef]|v]|] eqn:Edm; try discriminate Hc.
      left. exists f, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
      + destruct (linkorder_resolves_funct lp _ _ _ (CamFootInst.cfLO lp H12 i p Hn) Edm) as (b' & Hs' & Hff').
        unfold ge, lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-.
        rewrite Hff' in Hff. injection Hff as <-. reflexivity.
      + intros id c Hc'. exact (linkorder_comp_env_extends lp p id c (CamFootInst.cfLO lp H12 i p Hn) Hc').
    - right. exists fid, b. split; [ exact Hl | split; [ exact Hs | exact Hff ] ].
  Qed.

  Lemma al_it_good : ItGood ge al_FP [] al_tab [] alLeaf.
  Proof. intros ty s Hf. discriminate Hf. Qed.
End AF.

(* THE FOOTPRINT: outside the matrix's 64 bytes and the counters' written
   bytes, nothing valid changes *)
Definition al_kept (ge : genv) (bfa : block) (o : Z) (b : block) (z : Z) : Prop :=
  ~ (b = bfa /\ o <= z < o + 64)
  /\ forall g n, In (g, n) cnts -> Genv.find_symbol ge g = Some b -> ~ (0 <= z < n).

Theorem mtxf_foot : forall lp, linked12 lp -> FpuFloor.sqrtf_spec ->
  forall m bfa o p y r t m' vres,
  (forall g b, Genv.find_symbol (lp_ge lp) g = Some b -> Plt b (Mem.nextblock m)) ->
  Genv.find_symbol (lp_ge lp) MOV._sFloorAlignMatrix = Some bfa ->
  Ptrofs.unsigned o + 64 <= Ptrofs.max_unsigned ->
  eval_funcall function_entry2 (lp_ge lp) m (Internal MU.f_mtxf_align_terrain_triangle)
    [Vptr bfa o; p; y; r] t m' vres ->
  PK m m' /\ Mem.unchanged_on (al_kept (lp_ge lp) bfa (Ptrofs.unsigned o)) m m'.
Proof.
  intros lp H12 Hsq m bfa o p y r t m' vres HG Hs Ho Hev.
  set (nl := Mem.nextblock m) in *. set (c0 := Ptrofs.unsigned o) in *.
  assert (Hc0 : 0 <= c0 /\ c0 + 64 <= Ptrofs.max_unsigned)
    by (split; [exact (proj1 (Ptrofs.unsigned_range o)) | exact Ho]).
  assert (Hcbc : forall g, In g al_XP -> Genv.find_symbol (lp_ge lp) g <> Some bfa).
  { intros g Hg E. pose proof (Genv.genv_vars_inj _ _ _ E Hs) as X. subst g. revert Hg.
    intros Hg. pose proof (CamFootInst.In_mem_idf _ _ Hg) as X. vm_compute in X. discriminate X. }
  destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_math lp H12) MtxfBody.mu_dm_mtxf) as (bf & Hsf & Hff).
  pose proof (HG _ _ Hs) as Hcb.
  pose proof (cf_good_spec (lp_ge lp) al_FP [] bfa c0 64 nl Hc0 HG al_Pfp (al_Pcb lp bfa)
                al_XP (CInv lp m) (CInv_ok lp bfa c0 nl Hcbc HG m)
                al_tab [] (alLeaf lp) (al_leaf_ok lp H12 Hsq bfa c0 nl Hc0 Hcbc HG Hcb m) (al_tab_good lp H12) (al_it_good lp)
                (Internal MU.f_mtxf_align_terrain_triangle) _
                (al_tab_good lp H12 MU._mtxf_align_terrain_triangle _ eq_refl bf _ Hsf Hff)) as Hsp.
  destruct (Hsp m _ t m' vres Hev) as ((PKm & U) & ((_ & CI) & _) & _).
  - constructor; [intros bb oo E; injection E as <- <-; split; [reflexivity | fold c0; lia] |].
    do 3 (constructor; [intros bb oo _; exact I |]). constructor.
  - split; [split; [intros x c b Hp; discriminate Hp | apply Mem.unchanged_on_refl] | apply Ple_refl].
  - split; [exact PKm |].
    (* the counters' blocks by CInv, the others by the walk *)
    split; [exact (proj1 PKm) | |].
    + intros b z k q _ V. exact (proj1 (proj2 PKm) b z k q V).
    + intros b z (N1 & N2) Hp.
      destruct (classic (FB0 (lp_ge lp) al_XP b)) as [(g & Hg & Hsg) | NX].
      * apply (Mem.unchanged_on_contents _ _ _ CI); [| exact Hp].
        unfold mem_idf, al_XP in Hg. apply existsb_exists in Hg as (g' & Hin & Eg). apply Pos.eqb_eq in Eg. subst g'.
        apply in_map_iff in Hin as ([g0 n] & E & Hin). cbn [fst] in E. subst g0.
        exists g, n. split; [exact Hin | split; [exact Hsg | exact (N2 _ _ Hin Hsg)]].
      * apply (Mem.unchanged_on_contents _ _ _ U); [| exact Hp]. split; [| split; [| exact NX]].
        -- intros [(g & Hg & Hsg) | [A | A]]; [discriminate Hg | exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Mem.perm_valid_block _ _ _ _ _ Hp) A)) | exact (N1 A)].
        -- intros (x & c & Hpn & _). discriminate Hpn.
Qed.
