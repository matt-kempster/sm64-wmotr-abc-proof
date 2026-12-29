(* ======================================================================= *)
(* MpiWall (GOAL 2, 2026-12-25): check_kick_or_punch_wall's row, PROVED    *)
(* from the generated bodies.                                              *)
(*                                                                         *)
(* rarw_stp: resolve_and_return_wall_collisions, called on a local of the  *)
(* caller, writes only that local, its own WallCollisionData and           *)
(* find_wall_collisions' statics (GeoCalls.Stp, WallFind.fwc_contract).    *)
(* The rest of the body names no local (strip: it runs the same in the     *)
(* empty environment), so InteractFoot's walk gives the footprint and      *)
(* MpiVal's the value cells: either all of them and Mario's object are     *)
(* kept (fin_kv, any action), or ACT_PUNCHING becomes ACT_MOVE_PUNCHING.   *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors Linking.
From SM64.Generated Require mario level_update object_list_processor interaction surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue RealFrameLinked LinkedTwelve NoAImpliesNoFlyLinked.
From SM64.Proofs Require NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal MpiBreak.
From SM64.Proofs.WMotRRequiresA Require InteractFoot InteractPole CollWalk ObjLoop.
From SM64.Proofs.WMotRRequiresA Require RegRange AnimKeep FloorList FloorHeight FloorExec WallList WallFind GeoCalls AirXc.
From SM64.Proofs Require AudioBodies MarioModel.MathGeomGated.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module GC := GeoCalls.
Module SC := SM64.Generated.surface_collision.

(* ---- a statement that names no local runs the same in empty_env ---- *)
Section STRIP.
  Variable xs0 : list ident.
  Fixpoint nve (a : expr) : bool :=
    match a with
    | Evar y _ => negb (existsb (Pos.eqb y) xs0)
    | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ => nve a
    | Ebinop _ a b _ => nve a && nve b
    | _ => true
    end.
  Fixpoint nvs (s : statement) : bool :=
    match s with
    | Sskip | Sbreak | Scontinue | Sreturn None => true
    | Sassign a b => nve a && nve b
    | Sset _ a | Sreturn (Some a) => nve a
    | Scall _ a al => nve a && forallb nve al
    | Ssequence a b => nvs a && nvs b
    | Sifthenelse c a b => nve c && (nvs a && nvs b)
    | _ => false
    end.

  Variable ge : genv.
  Variable e : env.
  Hypothesis He : forall y, existsb (Pos.eqb y) xs0 = false -> e ! y = None.

  Lemma strip_el : forall le m,
    (forall a v, eval_expr ge e le m a v -> nve a = true -> eval_expr ge empty_env le m a v)
    /\ (forall a b o bf, eval_lvalue ge e le m a b o bf -> nve a = true -> eval_lvalue ge empty_env le m a b o bf).
  Proof.
    intros le m. apply eval_expr_lvalue_ind; intros; cbn [nve] in *;
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
      try (econstructor; eauto; fail).
    (* a local *) exfalso.
      match goal with H : negb _ = true |- _ => apply negb_true_iff in H; pose proof (He _ H) end. congruence.
  Qed.

  Lemma strip_e : forall le m a v, eval_expr ge e le m a v -> nve a = true -> eval_expr ge empty_env le m a v.
  Proof. intros le m. exact (proj1 (strip_el le m)). Qed.
  Lemma strip_l : forall le m a b o bf, eval_lvalue ge e le m a b o bf -> nve a = true ->
    eval_lvalue ge empty_env le m a b o bf.
  Proof. intros le m. exact (proj2 (strip_el le m)). Qed.

  Lemma strip_al : forall le m al tys vs, eval_exprlist ge e le m al tys vs -> forallb nve al = true ->
    eval_exprlist ge empty_env le m al tys vs.
  Proof.
    intros le m al tys vs H. induction H; intros N; cbn [forallb] in N; [constructor |].
    apply andb_prop in N as [N1 N2]. econstructor; [exact (proj1 (strip_el _ _) _ _ H N1) | eassumption | auto].
  Qed.

  Lemma strip : forall le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    nvs s = true -> exec_stmt function_entry2 ge empty_env le m s t le' m' out.
  Proof.
    intros le m s t le' m' out H. remember e as e0 eqn:E. induction H; subst e0; intros N; cbn [nvs] in N;
      try discriminate N;
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
      try (econstructor; eauto using strip_al, strip_e, strip_l; fail).
    eapply exec_Sifthenelse; [eauto using strip_e | eassumption |].
    apply IHexec_stmt; [reflexivity | assumption | destruct b; assumption].
  Qed.
End STRIP.

(* a; (b; (c; (d; p))) ends in p from a; b; c; d, or in a prefix of it *)
Lemma seq_assoc4 : forall e ge le m a b c d p t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b (Ssequence c (Ssequence d p)))) t le' m' out ->
  (exists t1 le1 m1 t2, exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b (Ssequence c d))) t1 le1 m1 Out_normal
     /\ exec_stmt function_entry2 ge e le1 m1 p t2 le' m' out)
  \/ exists t1 le1 out1, exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b (Ssequence c d))) t1 le1 m' out1.
Proof.
  intros e ge le m a b c d p t le' m' out H.
  apply seq_inv in H as [(ta & la & ma & ua & A & H) | (A & N)]; [| right; do 3 eexists; apply exec_Sseq_2; eassumption].
  apply seq_inv in H as [(tb & lb & mb & ub & B & H) | (B & N)];
    [| right; do 3 eexists; eapply exec_Sseq_1; [exact A | apply exec_Sseq_2; eassumption]].
  apply seq_inv in H as [(tc & lc & mc & uc & C & H) | (C & N)];
    [| right; do 3 eexists; eapply exec_Sseq_1; [exact A | eapply exec_Sseq_1; [exact B | apply exec_Sseq_2; eassumption]]].
  apply seq_inv in H as [(td & ld & md & ud & D & H) | (D & N)].
  - left. do 4 eexists. split; [| exact H].
    eapply exec_Sseq_1; [exact A | eapply exec_Sseq_1; [exact B | eapply exec_Sseq_1; [exact C | exact D]]].
  - right. do 3 eexists. eapply exec_Sseq_1; [exact A | eapply exec_Sseq_1; [exact B | eapply exec_Sseq_1; [exact C | exact D]]].
Qed.

(* ---- stores through a local array, or a pointer temp plus a constant ---- *)
Lemma lv_arr : forall ge e le m x ety n a i pt b o bf bD t0, e ! x = Some (bD, t0) ->
  eval_lvalue ge e le m (Ederef (Ebinop Oadd (Evar x (Tarray ety n a)) (Econst_int i tint) pt) ety) b o bf -> b = bD.
Proof.
  intros ge e le m x ety n a i pt b o bf bD t0 Hx H. inv H.
  match goal with H1 : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply ev_binop in H1 as (v1 & v2 & E1 & E2 & E3) end.
  apply ev_const in E2. subst v2.
  inv E1. match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [| congruence].
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
  match goal with H1 : e ! x = Some _ |- _ => rewrite Hx in H1; injection H1 as <- _ end.
  cbn in E3. injection E3 as <- _. reflexivity.
Qed.
Lemma lv_ptr : forall ge e le m x ety i pt b o bf bD oD, le ! x = Some (Vptr bD oD) ->
  eval_lvalue ge e le m (Ederef (Ebinop Oadd (Etempvar x (tptr ety)) (Econst_int i tint) pt) ety) b o bf -> b = bD.
Proof.
  intros ge e le m x ety i pt b o bf bD oD Hx H. inv H.
  match goal with H1 : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply ev_binop in H1 as (v1 & v2 & E1 & E2 & E3) end.
  apply ev_const in E2. subst v2. apply ev_temp in E1. rewrite Hx in E1. injection E1 as <-.
  cbn in E3. injection E3 as <- _. reflexivity.
Qed.
Lemma lv_loc : forall ge e le m x S a f ty b o bf bD t0, e ! x = Some (bD, t0) ->
  eval_lvalue ge e le m (Efield (Evar x (Tstruct S a)) f ty) b o bf -> b = bD.
Proof.
  intros ge e le m x S a f ty b o bf bD t0 Hx H.
  destruct (RealFrameValue.eval_lvalue_Efield_base _ _ _ _ _ _ _ _ _ _ H) as (o0 & Hb).
  inv Hb. match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [| congruence].
  match goal with H1 : e ! x = Some _ |- _ => rewrite Hx in H1; injection H1 as <- _ end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end. reflexivity.
Qed.

(* ---- the checks of the two walks ---- *)
Definition rw_set (x : ident) (_ : expr) : bool := negb (Pos.eqb x mario._pos).
Definition rw_sto (lv _ : expr) : bool :=
  match lv with
  | Efield (Evar x (Tstruct _ _)) _ _ => Pos.eqb x mario._collisionData
  | Ederef (Ebinop Oadd (Etempvar x tx) (Econst_int _ ti) _) ety =>
      Pos.eqb x mario._pos && IF.teq tx (tptr ety) && IF.teq ti tint && IF.teq ety tfloat
  | _ => false
  end.
Definition rw_cal (o : option ident) (a : expr) (al : list expr) : bool :=
  match o, a, al with
  | Some t, Evar f (Tfunction [Tpointer _ _] _ _), [Eaddrof (Evar x _) (Tpointer _ _)] =>
      negb (Pos.eqb t mario._pos) && Pos.eqb f mario._find_wall_collisions && Pos.eqb x mario._collisionData
  | _, _, _ => false
  end.
Lemma rw_chk : AudioBodies.lw_chk rw_set rw_sto rw_cal (fn_body mario.f_resolve_and_return_wall_collisions) = true.
Proof. vm_compute. reflexivity. Qed.

Definition kp_set (x : ident) (_ : expr) : bool := negb (Pos.eqb x INT._m) && negb (Pos.eqb x INT._o).
Definition kp_sto (lv _ : expr) : bool :=
  match lv with
  | Ederef (Ebinop Oadd (Evar x (Tarray ety' _ _)) (Econst_int _ ti) _) ety =>
      Pos.eqb x INT._detector && IF.teq ti tint && IF.teq ety' ety
  | _ => false
  end.
Definition kp_cal (o : option ident) (a : expr) (al : list expr) : bool :=
  match o, a, al with
  | Some t, Evar f (Tfunction [Tpointer _ _; Tfloat Ctypes.F32 _; Tfloat Ctypes.F32 _] _ _), Evar x (Tarray _ _ _) :: _ =>
      negb (Pos.eqb t INT._m) && negb (Pos.eqb t INT._o)
      && Pos.eqb f INT._resolve_and_return_wall_collisions && Pos.eqb x INT._detector
  | _, _, _ => false
  end.

(* check_kick_or_punch_wall: up to the wall call, and after it *)
Definition kp_in : statement :=
  match fn_body INT.f_check_kick_or_punch_wall with Ssequence _ (Sifthenelse _ a _) => a | _ => Sskip end.
Definition kp_pre : statement :=
  match kp_in with
  | Ssequence a (Ssequence b (Ssequence c (Ssequence d _))) => Ssequence a (Ssequence b (Ssequence c d)) | _ => Sskip end.
Definition kp_post : statement :=
  match kp_in with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ p))) => p | _ => Sskip end.
Lemma kp_chk : AudioBodies.lw_chk kp_set kp_sto kp_cal kp_pre = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dm_rarw : (prog_defmap mario.prog) ! mario._resolve_and_return_wall_collisions
  = Some (Gfun (Internal mario.f_resolve_and_return_wall_collisions)).
Proof. vm_compute. reflexivity. Qed.

Section MW.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
  Notation xs := (exec_stmt function_entry2 ge empty_env).
  Notation Stp := (GC.Stp ge bm).

  Let LOs : linkorder SC.prog lp := linked12_LO_surf lp H12.
  Let HC : FloorList.cenv_has ge := AirXc.cenv_has_link lp LOs.
  Let Rwl : WallFind.wfl_pinned ge := AirXc.res_link lp _ _ _ LOs AirXc.dm_wfl.
  Let Rfw : MathGeomGated.resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions :=
    AirXc.res_link lp _ _ _ LOs AirXc.dm_fw.

  (* the world's collision partition at the call *)
  Section WALL.
    Variable m0 : mem.
    Variable gp : meminj.
    Variable rl : list (option val).
    Hypothesis Hsr : forall b, FloorList.is_static ge b -> RegRange.rblk rl b.
    Hypothesis Hbr : RegRange.rblk rl bm.
    Hypothesis W : AnimKeep.WffB ge m0 gp rl.
    Notation S0 := (Stp [] m0).

    (* find_wall_collisions on a block m0 does not have *)
    Lemma fwc_stp : forall mm bF t m' vr, S0 mm -> ~ Mem.valid_block m0 bF ->
      eval_funcall function_entry2 ge mm (Internal SC.f_find_wall_collisions) [Vptr bF Ptrofs.zero] t m' vr -> S0 m'.
    Proof.
      intros mm bF t m' vr S NF Hcall.
      assert (Pt : forall id bp, In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
                Mem.valid_block mm bp /\ ~ (RegRange.rblk rl bp \/ bp = bF)).
      { intros id bp Hi Hs. destruct (GC.w_part ge gp rl m0 id bp W Hi Hs) as (Vb & Nb).
        split; [exact (GC.stp_valid ge bm _ _ _ _ S Vb) |]. intros [R | ->]; [exact (Nb R) | exact (NF Vb)]. }
      destruct (WallFind.fwc_contract ge (fun b => RegRange.rblk rl b \/ b = bF) mm bF Ptrofs.zero HC Rwl
                  (or_intror eq_refl) ltac:(vm_compute; discriminate)
                  ltac:(intros b Hs;
                        assert (Sb : FloorList.is_static ge b)
                          by (exists SC._gNumCalls; split; [cbn; tauto | exact Hs]);
                        split; [left; exact (Hsr b Sb) | intros ->; exact (NF (GC.w_static ge gp rl m0 bF W Sb))])
                  Pt
                  ltac:(intros hd (id & bp & o0 & Hi & Hs & Hl);
                        destruct (GC.w_part ge gp rl m0 id bp W Hi Hs) as (Vb & Nb);
                        assert (Hp : FloorList.part_head ge m0 hd)
                          by (exists id, bp, o0; split; [exact Hi |]; split; [exact Hs |];
                              cbn [Mem.loadv] in Hl |- *;
                              rewrite <- (GC.stp_nr ge bm rl Hsr Hbr _ _ _ _ _ _ S Vb Nb); exact Hl);
                        assert (Wm0 : FloorList.wf_list m0 (fun b => RegRange.rblk rl b \/ b = bF) hd)
                          by (apply (FloorHeight.wf_weaken m0 _ _ hd (GC.w_wf ge gp rl m0 hd W Hp)); intros b Hv N [R | ->];
                              [exact (N R) | exact (NF Hv)]);
                        refine (FfWorld.wf_fwd2 m0 mm rl (GC.stp_nb ge bm _ _ _ S)
                                  (fun ch b z Hv N => GC.stp_nr ge bm rl Hsr Hbr _ _ _ ch b z S Hv N) _ hd _ Wm0);
                        intros b N R; exact (N (or_introl R)))
                  _ _ _ Hcall) as (_ & _ & _ & (U & Pm) & _).
      apply (GC.stp_ext ge bm _ _ _ _ S).
      + eapply Mem.unchanged_on_implies; [exact U |].
        intros b z (Vb & (Ns & _)) Vb'. split; [exact Vb' |].
        intros [(-> & _) | (Hs & _)]; [exact (NF Vb) |].
        apply Ns. exists SC._gNumCalls. split; [cbn; tauto | exact Hs].
      + intros b9 i9 k9 p9 Vb. exact (Pm b9 i9 k9 p9 (GC.stp_valid ge bm _ _ _ _ S Vb)).
    Qed.

    Lemma rarw_stp : forall m bD oD o r t m' vr, S0 m -> ~ Mem.valid_block m0 bD ->
      eval_funcall function_entry2 ge m (Internal mario.f_resolve_and_return_wall_collisions) [Vptr bD oD; o; r] t m' vr ->
      S0 m'.
    Proof.
      intros m bD oD o r t m' vr S ND H. inv H.
      match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
      match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
        cbn [mario.f_resolve_and_return_wall_collisions fn_vars] in Ha; inv Ha end.
      match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
      match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
      assert (NF : ~ Mem.valid_block m0 bF).
      { intros V. exact (Mem.fresh_block_alloc _ _ _ _ _ HA (GC.stp_valid ge bm _ _ _ _ S V)). }
      match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
        cbn [bind_parameter_temps mario.f_resolve_and_return_wall_collisions fn_params] in Hb; injection Hb as <- end.
      match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
        rename Hx into X0; set (e := E) in *; set (le0 := L) in * end.
      match goal with Hf : Mem.free_list ?M _ = Some _ |- _ => rename Hf into HF, M into mZ end.
      assert (He : e ! mario._collisionData = Some (bF, Tstruct mario._WallCollisionData noattr)) by apply PTree.gss.
      assert (P0 : le0 ! mario._pos = Some (Vptr bD oD)) by (subst le0; le_s; reflexivity).
      assert (Q : S0 mZ).
      { refine (proj1 (AudioBodies.lw_walk ge e S0 (fun le => le ! mario._pos = Some (Vptr bD oD)) rw_set rw_sto rw_cal
                  _ _ _ _ _ _ _ _ _ _ _ X0 eq_refl rw_chk P0 (GC.stp_trans ge bm _ _ _ _ S (GC.alloc_stp ge bm _ _ _ _ _ _ HA)))).
        - intros id a le mm v Hs P _ _. unfold rw_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
          rewrite PTree.gso by congruence. exact P.
        - intros lv rhs le mm t0 le' mm' out0 Hs P X S1.
          apply assign_inv in X as (b & ofs & bf & v2 & v & L & _ & _ & A & _ & _).
          enough (NB : ~ Mem.valid_block m0 b) by exact (GC.al_stp ge bm _ _ _ _ _ _ _ _ _ S1 NB A).
          unfold rw_sto in Hs. destruct lv; try discriminate Hs.
          + destruct lv; try discriminate Hs. destruct b0; try discriminate Hs.
            destruct lv1; try discriminate Hs. destruct lv2; try discriminate Hs.
            apply andb_prop in Hs as [Hs E4]. apply andb_prop in Hs as [Hs E3]. apply andb_prop in Hs as [E1 E2].
            apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. apply IF.teq_ok in E4. subst.
            rewrite (lv_ptr _ _ _ _ _ _ _ _ _ _ _ _ _ P L). exact ND.
          + destruct lv; try discriminate Hs. destruct t2; try discriminate Hs. apply Pos.eqb_eq in Hs. subst.
            rewrite (lv_loc _ _ _ _ _ _ _ _ _ _ _ _ _ _ He L). exact NF.
        - intros optid a al le mm t0 le' mm' out0 Hs P X S1. unfold rw_cal in Hs.
          repeat match type of Hs with
            | match ?x with _ => _ end = true => destruct x; try discriminate Hs
            end.
          apply andb_true_iff in Hs as (Hs & E3). apply andb_true_iff in Hs as (E1 & E2).
          apply Pos.eqb_eq in E2, E3. subst. apply negb_true_iff, Pos.eqb_neq in E1.
          apply call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
          cbn in Hcf. injection Hcf as <- <- <-.
          apply ev_fun in Evf as (bf & Hsf & ->);
            [| subst e; rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty | reflexivity].
          rewrite (Rfw _ _ Hsf Hff) in Hcall.
          split; [| cbn [set_opttemp]; rewrite PTree.gso by congruence; exact P].
          inv Eal. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
          match goal with Ea : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Ea end;
            [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
          match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
            [| rewrite He in *; discriminate].
          match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
          match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
          exact (fwc_stp _ _ _ _ _ S1 NF Hcall). }
      change (blocks_of_env ge e) with [(bF, 0, sizeof ge (Tstruct mario._WallCollisionData noattr))] in HF.
      cbn [Mem.free_list] in HF.
      match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
        destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
      injection HF as <-.
      exact (GC.free_stp ge bm _ _ _ _ _ _ _ Q NF F1).
    Qed.

    Definition PM (le : temp_env) : Prop := le ! INT._m = Some (Vptr bm Ptrofs.zero) /\ le ! INT._o = None.

    Lemma pre_stp : forall bD t0 le m t le' m' out, ~ Mem.valid_block m0 bD ->
      exec_stmt function_entry2 ge (PTree.set INT._detector (bD, t0) empty_env) le m kp_pre t le' m' out ->
      PM le -> S0 m -> S0 m' /\ PM le'.
    Proof.
      intros bD t0 le m t le' m' out ND X P S. set (e := PTree.set INT._detector (bD, t0) empty_env) in *.
      assert (He : e ! INT._detector = Some (bD, t0)) by apply PTree.gss.
      refine (AudioBodies.lw_walk ge e S0 PM kp_set kp_sto kp_cal _ _ _ _ _ _ _ _ _ _ _ X eq_refl kp_chk P S).
      - intros id a le1 mm v Hs (P1 & P2) _ _. unfold kp_set in Hs. apply andb_prop in Hs as [N1 N2].
        apply negb_true_iff, Pos.eqb_neq in N1. apply negb_true_iff, Pos.eqb_neq in N2.
        split; rewrite PTree.gso by congruence; assumption.
      - intros lv rhs le1 mm t1 le2 mm' out0 Hs _ X1 S1.
        apply assign_inv in X1 as (b & ofs & bf & v2 & v & L & _ & _ & A & _ & _).
        enough (b = bD) as -> by exact (GC.al_stp ge bm _ _ _ _ _ _ _ _ _ S1 ND A).
        unfold kp_sto in Hs. destruct lv; try discriminate Hs. destruct lv; try discriminate Hs.
        destruct b0; try discriminate Hs. destruct lv1; try discriminate Hs. destruct t4; try discriminate Hs.
        destruct lv2; try discriminate Hs.
        apply andb_prop in Hs as [Hs E3]. apply andb_prop in Hs as [E1 E2].
        apply Pos.eqb_eq in E1. apply IF.teq_ok in E2. apply IF.teq_ok in E3. subst.
        exact (lv_arr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ He L).
      - intros optid a al le1 mm t1 le2 mm' out0 Hs (P1 & P2) X1 S1. unfold kp_cal in Hs.
        repeat match type of Hs with
          | match ?x with _ => _ end = true => destruct x; try discriminate Hs
          end.
        apply andb_prop in Hs as [Hs E4]. apply andb_prop in Hs as [Hs E3]. apply andb_prop in Hs as [N1 N2].
        apply Pos.eqb_eq in E3, E4. subst. apply negb_true_iff, Pos.eqb_neq in N1. apply negb_true_iff, Pos.eqb_neq in N2.
        apply call_inv in X1 as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        apply ev_fun in Evf as (bf & Hsf & ->);
          [| subst e; rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty | reflexivity].
        rewrite (IF.fun_mario lp H12 _ _ dm_rarw _ _ Hsf Hff) in Hcall.
        split; [| cbn [set_opttemp]; split; rewrite PTree.gso by congruence; assumption].
        inv Eal.
        match goal with Hl : eval_exprlist _ _ _ _ _ _ ?vl |- _ => inv Hl end.
        match goal with Hl : eval_exprlist _ _ _ _ _ _ ?vl |- _ => inv Hl end.
        match goal with Hl : eval_exprlist _ _ _ _ _ _ ?vl |- _ => inv Hl end.
        match goal with Ea : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Ea end.
        match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
          [| rewrite He in *; discriminate].
        match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
          match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
        exact (rarw_stp _ _ _ _ _ _ _ _ S1 ND Hcall).
    Qed.
  End WALL.

  (* what leaves m0 through Stp [] is inside InteractFoot's footprint *)
  Lemma stc_nk : forall b, FloorList.is_static ge b ->
    exists id, Genv.find_symbol ge id = Some b /\ ~ In id IF.mpi_kept_a.
  Proof.
    intros b (id & Hi & Hs). exists id. split; [exact Hs |]. apply IF.imem_nin.
    assert (X : forallb (fun i => negb (IF.imem i IF.mpi_kept_a)) FloorList.ff_statics = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in X. exact (proj1 (negb_true_iff _) (X id Hi)).
  Qed.

  Lemma stp_inv : forall km BX m m', GN lp m -> Stp [] m m' -> IF.Inv lp bm pb km m AUD BX m'.
  Proof.
    intros km BX m m' G (U & P).
    assert (Nbm : ~ FloorList.is_static ge bm).
    { intros H. destruct (stc_nk _ H) as (id & Hs & N). apply N. rewrite (IF.sym_inj lp _ _ _ Hs Hbm).
      unfold IF.mpi_kept_a, IF.mpi_kept. cbn [app In]. tauto. }
    assert (Vbm : Mem.valid_block m bm) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) G).
    split; [| split].
    - eapply Mem.unchanged_on_implies; [exact U |]. intros b z N _. split; [| intros _ d s []].
      intros Hs. apply N. right. right. left. destruct (stc_nk _ Hs) as (id & Hs' & Nk). exists id.
      split; [exact Hs' |]. unfold IF.mpi_kept_a in Nk. split; intros X; apply Nk; apply in_or_app; [left | right]; exact X.
    - split; [ intros a L; left; rewrite <- L; symmetry | intros z _; left ];
        exact (GC.stp_bm ge bm Nbm [] m m' Mint32 _ (conj U P) Vbm eq_refl).
    - intros b o k p Hp. exact (proj1 (P b o k p (Mem.perm_valid_block _ _ _ _ _ Hp)) Hp).
  Qed.

  Lemma free_inv : forall km BX m m1 b lo hi m2, IF.Inv lp bm pb km m AUD BX m1 -> GN lp m ->
    ~ Mem.valid_block m b -> Mem.free m1 b lo hi = Some m2 -> IF.Inv lp bm pb km m AUD BX m2.
  Proof.
    intros km BX m m1 b lo hi m2 (U & A & P) G N F.
    assert (Vbm : Mem.valid_block m bm) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) G).
    assert (Nb : bm <> b) by (intros <-; exact (N Vbm)).
    split; [| split].
    - refine (Mem.unchanged_on_trans _ _ _ _ U _). eapply Mem.free_unchanged_on; [exact F |].
      intros i _ X. apply X. right. right. right. exact N.
    - destruct A as (A & O). split.
      + intros a L. apply A. rewrite <- L. symmetry. exact (Mem.load_free _ _ _ _ _ F _ _ _ (or_introl Nb)).
      + intros z Hz. rewrite (Mem.load_free _ _ _ _ _ F _ _ _ (or_introl Nb)). exact (O z Hz).
    - intros b1 o k p Hp. apply (Mem.perm_free_1 _ _ _ _ _ F); [| exact (P _ _ _ _ Hp)].
      left. intros ->. exact (N (Mem.perm_valid_block _ _ _ _ _ Hp)).
  Qed.

  (* ---- after the wall call ---- *)
  Definition c_kp : IF.HC := IF.mkHC [] [] [] [] [] [] [] [INT._mario_set_forward_vel] [INT._play_sound].
  Lemma kp_post_chk : IF.hw_chk c_kp kp_post = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma kp_post_nvs : nvs [INT._detector] kp_post = true.
  Proof. vm_compute. reflexivity. Qed.

  Section POST.
    Variable km : Z.
    Hypothesis Hkm : 0 <= km < 240.
    Notation PX := (fun o : Z => km * 608 <= o < km * 608 + 608).
    Notation KV := (KV bm pb PX).

    Lemma vg_ps1 : VG lp bm pb PX INT._play_sound.
    Proof.
      apply (vg_of_kg lp bm pb Hbm Hpb PX km _ Hkm); [auto |]. intros m G.
      apply (IF.kg_ps lp H12); [exact Hbm | exact Hkm | intros ? []].
    Qed.
    Lemma vm_msfv1 : VM lp bm pb PX INT._mario_set_forward_vel.
    Proof.
      refine (vm_body lp H12 bm pb Hbm Hpb PX [] [] _ mario.f_mario_set_forward_vel _
                (IF.fun_mario lp H12 _ _ IF.dm_msfv) eq_refl eq_refl ltac:(vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity) _ _); intros g [].
    Qed.

    Definition vg1 := [INT._play_sound].
    Definition vm1 := [INT._mario_set_forward_vel].
    Lemma wk : forall le m s t le' m' out, xs le m s t le' m' out -> vk_chk vg1 vm1 s = true ->
      le ! INT._m = Some (Vptr bm Ptrofs.zero) -> GN lp m ->
      KV m m' /\ GN lp m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero).
    Proof.
      intros le m s t le' m' out H C L G.
      destruct (vk_walk lp H12 bm pb Hbm Hpb PX vg1 vm1 ltac:(intros g [<- | []]; exact vg_ps1)
                  ltac:(intros g [<- | []]; exact vm_msfv1) _ _ _ _ _ _ _ H C L G) as (K & L').
      split; [exact K |]. split; [exact (kv_gn _ _ _ _ _ _ K G) | exact L'].
    Qed.

    (* the arm that may store m->action: the punch test, then only kept cells *)
    Definition kp_arm : statement :=
      match kp_post with Sifthenelse _ (Ssequence _ (Sifthenelse _ a _)) _ => a | _ => Sskip end.
    Definition kp_rest : statement := match kp_arm with Ssequence _ r => r | _ => Sskip end.
    Definition kp_air : statement :=
      match kp_post with Sifthenelse _ (Ssequence _ (Sifthenelse _ _ b)) _ => b | _ => Sskip end.
    Definition kp_test : statement :=
      match kp_post with Sifthenelse _ (Ssequence a _) _ => a | _ => Sskip end.
    Definition kp_c1 : expr := match kp_post with Sifthenelse c _ _ => c | _ => Econst_int Int.zero tint end.
    Definition kp_c2 : expr :=
      match kp_post with Sifthenelse _ (Ssequence _ (Sifthenelse c _ _)) _ => c | _ => Econst_int Int.zero tint end.
    Lemma kp_post_shape : kp_post =
      Sifthenelse kp_c1 (Ssequence kp_test (Sifthenelse kp_c2 (Ssequence (st_punch INT._t'9) kp_rest) kp_air)) Sskip.
    Proof. reflexivity. Qed.
    Lemma kp_chks : vk_chk vg1 vm1 kp_test = true /\ vk_chk vg1 vm1 kp_rest = true /\ vk_chk vg1 vm1 kp_air = true
      /\ IP.sl kp_test = true /\ IP.sl (st_punch INT._t'9) = true.
    Proof. repeat split; vm_compute; reflexivity. Qed.

    Lemma post_val : forall le m t le' m' out a s tm y v, GN lp m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
      VS bm a s tm y v m -> xs le m kp_post t le' m' out ->
      KV m m' \/ (a = Int.repr 8389504 /\ VS bm (Int.repr 8389719) s tm y v m').
    Proof.
      intros le m t le' m' out a s tm y v G Lm HV H. destruct kp_chks as (K1 & K2 & K3 & K4 & K5).
      rewrite kp_post_shape in H. apply if_inv in H as (vv & b & _ & _ & H). destruct b.
      2: { apply skip_inv in H as (-> & _). left. apply kv_refl. }
      apply (seq_n lp) in H as (t1 & le1 & m1 & t2 & A & H); [| exact K4].
      destruct (wk _ _ _ _ _ _ _ A K1 Lm G) as (KA & G1 & L1).
      apply if_inv in H as (vv2 & b & _ & _ & H). destruct b.
      2: { left. exact (kv_trans _ _ _ _ _ _ KA (proj1 (wk _ _ _ _ _ _ _ H K3 L1 G1))). }
      apply (seq_n lp) in H as (t3 & le2 & m2 & t4 & P & H); [| exact K5].
      assert (KNP : forall x z, KV x z -> MpiVal.KV bm pb (fun _ => False) x z).
      { intros x z K. apply (Mem.unchanged_on_implies _ _ _ _ K). intros b0 o0 [X | (_ & [])] _. left. exact X. }
      pose proof (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ KA) HV) as V1.
      assert (Nt : INT._t'9 <> INT._m) by (apply Pos.eqb_neq; vm_compute; reflexivity).
      destruct (punch_ok lp H12 bm INT._t'9 _ _ _ _ _ _ _ _ _ _ _ Nt G1 L1 V1 P) as (L2 & G2 & a' & Pa & V2 & E).
      pose proof (proj1 (wk _ _ _ _ _ _ _ H K2 L2 G2)) as KB.
      destruct Pa as [Ea | (Ea & ->)].
      - left. rewrite (E Ea) in KB. exact (kv_trans _ _ _ _ _ _ KA KB).
      - right. split; [exact Ea |]. exact (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ KB) V2).
    Qed.
  End POST.

  (* ==================================================================== *)
  (* THE CALL, CUT AT THE WALL CALL: up to it nothing old changes but       *)
  (* find_wall_collisions' statics; then kp_post, or nothing; then the      *)
  (* local detector is freed                                               *)
  (* ==================================================================== *)
  Lemma ckpw_split : forall m t m' vr, fworld lp bm m ->
    eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
    exists m1 mZ bD, ~ Mem.valid_block m bD /\ Stp [] m m1
      /\ (mZ = m1 \/ exists le1 t1 le2 out1, PM le1 /\ xs le1 m1 kp_post t1 le2 mZ out1)
      /\ Mem.free mZ bD 0 (sizeof ge (tarray tfloat 3)) = Some m'.
  Proof.
    intros m t m' vr FW Hev. pose proof (w_gn lp bm m FW) as G.
    assert (FD : exists d, FfWorld.ffw_facts ge bm m d) by (destruct FW as (_ & _ & _ & _ & (_ & X & _) & _); exact X).
    destruct FD as (d & F).
    assert (Hsr : forall b, FloorList.is_static ge b -> RegRange.rblk (AnimKeep.ff_rlB bm d) b).
    { intros b (id & Hin & Hs). apply (AnimKeep.ff_rlB_sym ge bm m d id b F); [| exact Hs].
      unfold FloorList.ff_statics in Hin. unfold FfWorld.ffw_reg_ids. cbn [In] in Hin |- *.
      destruct Hin as [<- | [<- | [<- | []]]]; auto. }
    assert (Hbr : RegRange.rblk (AnimKeep.ff_rlB bm d) bm) by apply AnimKeep.ff_rlB_bm.
    pose proof (AnimKeep.WffB_of _ _ _ _ _ (FfWorld.ff_W _ _ _ _ F)) as WW.
    assert (Vbm : Mem.valid_block m bm) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) G).
    (* the frame: one local, detector *)
    inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [INT.f_check_kick_or_punch_wall fn_vars] in Ha; inv Ha end.
    match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
    match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bD, A1 into HA1, M1 into mA end.
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ HA1) as ND.
    pose proof (GC.alloc_stp ge bm [] _ _ _ _ _ HA1) as SA.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [bind_parameter_temps INT.f_check_kick_or_punch_wall fn_params] in Hb; injection Hb as <- end.
    match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
      rename Hx into X0; assert (P0 : PM L) by (split; [apply PTree.gss | vm_compute; reflexivity]);
      set (e := E) in *; generalize dependent L end.
    intros le0 X0 P0.
    match goal with Hf : Mem.free_list ?M _ = Some _ |- _ => rename Hf into HF1, M into mZ end.
    assert (Q : exists m1, Stp [] m m1 /\ (mZ = m1 \/ exists le1 t1 le2 out1, PM le1 /\ xs le1 m1 kp_post t1 le2 mZ out1)).
    { assert (He : forall y, existsb (Pos.eqb y) [INT._detector] = false -> e ! y = None).
      { intros y Hy. cbn [existsb] in Hy. rewrite orb_false_r in Hy. apply Pos.eqb_neq in Hy.
        subst e. rewrite PTree.gso by exact Hy. apply PTree.gempty. }
      cbv [INT.f_check_kick_or_punch_wall fn_body] in X0.
      apply seq_inv in X0 as [(t1 & le1 & m1 & t2 & A & X0) | (A & _)];
        apply set_inv in A as (w & _ & -> & -> & _); [| exists mA; auto].
      assert (P1 : PM (PTree.set INT._t'3 w le0)).
      { destruct P0 as (Q1 & Q2). split; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); assumption. }
      apply if_inv in X0 as (vv & b & _ & _ & X0). destruct b.
      2: { apply skip_inv in X0 as (-> & _). exists mA. auto. }
      apply (seq_assoc4 e) in X0 as [(t3 & le3 & m3 & t4 & A & X1) | (t3 & le3 & out3 & A)].
      - destruct (pre_stp m _ _ Hsr Hbr WW _ _ _ _ _ _ _ _ ND A P1 SA) as (S1 & P3).
        exists m3. split; [exact S1 |]. right. exists le3, t4. do 2 eexists. split; [exact P3 |].
        exact (strip _ _ _ He _ _ _ _ _ _ _ X1 kp_post_nvs).
      - destruct (pre_stp m _ _ Hsr Hbr WW _ _ _ _ _ _ _ _ ND A P1 SA) as (S1 & _). exists mZ. auto. }
    destruct Q as (m1 & S1 & R).
    change (blocks_of_env ge e) with [(bD, 0, sizeof ge (tarray tfloat 3))] in HF1.
    cbn [Mem.free_list] in HF1.
    match type of HF1 with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
      destruct (Mem.free a b c d) as [m5 |] eqn:F1; [| discriminate HF1] end.
    injection HF1 as ->.
    exists m1, mZ, bD. auto.
  Qed.

  (* ==================================================================== *)
  (* THE ROW                                                               *)
  (* ==================================================================== *)
  (* his x, y and z, and every other slot's oInteractStatus, are kept; no dialog starts; his action and actionState are
     kept, or his action goes from ACT_PUNCHING to ACT_MOVE_PUNCHING *)
  Definition WAL (m m' : mem) : Prop := Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 /\ (exists km, AT bm pb km m /\ OTH bm pb km m m') /\ @MarioFoot.MFtg False True ge bm m m'
    /\ (Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 /\ Mem.load Mint16unsigned m' bm 24 = Mem.load Mint16unsigned m bm 24
        \/ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 8389504)) /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 8389719))).
  Theorem ckpw_both : forall m t m' vr c, NoAImpliesNoFlyLinked.mem_ok_lp bm MWF m -> fworld lp bm m -> mpi_in bm m -> FR bm m -> NoAImpliesNoFlyLinked.mem_ok_lp bm MWF m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
      OUT lp bm False m m' c /\ WAL m m'.
  Proof.
    intros m t m' vr c Hok FW HIn HF _ Hc Hb Hev.
    pose proof HIn as (CS & SK).
    destruct (at_ lp bm pb Hpb m FW CS) as (km & HA). pose proof HA as (Hkm & Hmo & Hcl).
    pose proof (w_gn lp bm m FW) as G.
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & _).
    set (B := - 1 - km). assert (B1 : (B <=? 0) = true) by exact (bx1 km (proj1 Hkm)). assert (B0 : B <= 0) by exact (proj1 (Z.leb_le _ _) B1).
    assert (Fin : OUT lp bm False m m' c -> IF.Inv lp bm pb km m AUD B m' ->
              (Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 /\ Mem.load Mint16unsigned m' bm 24 = Mem.load Mint16unsigned m bm 24
               \/ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 8389504)) /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 8389719))) -> OUT lp bm False m m' c /\ WAL m m').
    { intros O I X. split; [exact O |]. split; [exact (out_y lp bm _ _ _ O Hc) |]. split; [exists km; split; [exact HA | exact (oth_inv lp bm pb Hbm Hpb km km m m' (proj1 Hkm) FW HA I)] |].
      split; [exact (proj1 O) | exact X]. }
    assert (Kva : forall PX, MpiVal.KV bm pb PX m m' ->
              Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 /\ Mem.load Mint16unsigned m' bm 24 = Mem.load Mint16unsigned m bm 24).
    { intros PX K. change OFS_ACTION with 12 in C1. change OFS_ASTATE with 24 in C2. rewrite C1, C2.
      split; [refine (kv_load bm pb PX _ _ _ _ _ K _ C1) | refine (kv_load bm pb PX _ _ _ _ _ K _ C2)]; cbn [size_chunk]; intros i Hi;
        [exists (12, 16) | exists (24, 28)]; cbn; intuition lia. }
    pose proof (clk_call lp bm pb Hpb _ _ _ _ _ _ Hev
                  ltac:(intros v [<- | []]; left; reflexivity)) as HK.
    assert (Vbm : Mem.valid_block m bm) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) G).
    destruct (ckpw_split m t m' vr FW Hev) as (m1 & mZ & bD & ND & S1 & R & F1). clear Hev.
    assert (HP : forall o, km * 608 <= o < km * 608 + 608 -> km * 608 <= o < km * 608 + 608) by auto.
    pose proof (stp_inv km 1 _ _ G S1) as I1.
    pose proof (kv_inv lp bm pb Hbm Hpb _ km AUD m m1 Hkm HP G I1) as K1.
    assert (KF : MpiVal.KV bm pb (fun o => km * 608 <= o < km * 608 + 608) m mZ ->
                 MpiVal.KV bm pb (fun o => km * 608 <= o < km * 608 + 608) m m').
    { intros K. assert (Vpb : Mem.valid_block m pb) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hpb) G).
      refine (kv_trans _ _ _ _ _ _ K _). eapply Mem.free_unchanged_on; [exact F1 |].
      intros i _ [(-> & _) | (-> & _)]; [exact (ND Vbm) | exact (ND Vpb)]. }
    destruct R as [-> | (leA & tA & leB & outA & (P1 & P2) & X1)].
    { refine (Fin (fin_kv lp bm pb Hbm Hpb _ km m m' c HA FW HIn HF Hc (free_inv km 0 _ _ _ _ _ _ (stp_inv km 0 _ _ G S1) G ND F1)
               HK HP (KF K1)) (free_inv km B _ _ _ _ _ _ (stp_inv km B _ _ G S1) G ND F1) (or_introl (Kva _ (KF K1)))). }
    assert (I3 : IF.Inv lp bm pb km m AUD B m').
    { refine (free_inv km B _ mZ _ _ _ _ _ G ND F1).
      refine (proj1 (proj1 (IF.hw_walk lp H12 bm pb km m AUD B Hbm Hpb Hkm G Hmo Hcl (incl_refl _) B1
                (w_held lp bm m FW) (w_ridden lp bm m FW) (w_act lp bm m FW) c_kp 0 (Mem.load Mint32 m1 bm 164)
                _ _ _ _ _ _ _ _ _ _ _ _ X1 eq_refl kp_post_chk _ (conj (stp_inv km B _ _ G S1) eq_refl)))).
      - intros g [].
      - intros g [].
      - intros g [<- | []]. apply (IF.ka_msfv lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact G | exact Hmo | exact Hcl | exact (incl_refl _) | exact B1 | exact (w_held lp bm m FW) | exact (w_ridden lp bm m FW) | exact (w_act lp bm m FW)].
      - intros g [<- | []]. apply (IF.kg_ps lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact G | exact Hmo | exact Hcl | exact (incl_refl _) | exact B1 | exact (w_held lp bm m FW) | exact (w_ridden lp bm m FW) | exact (w_act lp bm m FW)].
      - apply IF.pt_gen; [exact Hkm | exact P1 | intros v Hv; rewrite P2 in Hv; discriminate Hv | intros y w []]. }
    pose proof (IF.inv_wide lp bm pb km m AUD B m' B0 I3) as I2.
    assert (V0 : VS bm (c_action c) (c_state c) (c_timer c) (c_posy c) (c_vely c) m) by (repeat split; assumption).
    assert (KNP : forall x z, MpiVal.KV bm pb (fun o => km * 608 <= o < km * 608 + 608) x z -> MpiVal.KV bm pb (fun _ => False) x z).
    { intros x z K. apply (Mem.unchanged_on_implies _ _ _ _ K). intros b0 o0 [X | (_ & [])] _. left. exact X. }
    pose proof (kv_gn _ _ _ _ _ _ K1 G) as G1.
    destruct (post_val km Hkm _ _ _ _ _ _ _ _ _ _ _ G1 P1 (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ K1) V0) X1)
      as [K2 | (Ea & (W1 & W2 & W3 & W4 & W5))].
    { exact (Fin (fin_kv lp bm pb Hbm Hpb _ km m m' c HA FW HIn HF Hc I2 HK HP (KF (kv_trans _ _ _ _ _ _ K1 K2))) I3 (or_introl (Kva _ (KF (kv_trans _ _ _ _ _ _ K1 K2))))). }
    assert (LF : forall ch d v, Mem.load ch mZ bm d = Some v -> Mem.load ch m' bm d = Some v).
    { intros ch d0 v L. rewrite <- L. apply (Mem.load_free _ _ _ _ _ F1). left. intros ->. exact (ND Vbm). }
    refine (Fin _ I3 (or_intror (conj (eq_trans C1 (f_equal (fun i => Some (Vint i)) Ea)) (LF _ _ _ W1)))).
    refine (fin_other lp bm pb Hbm Hpb km m m' c (Int.repr 8389719) (c_state c) (c_timer c) (c_vely c)
              HA FW HIn HF Hc I2 HK (LF _ _ _ W1) (LF _ _ _ W2) (LF _ _ _ W3) (LF _ _ _ W4) (LF _ _ _ W5) _
              (punch_move c Hb Ea) _).
    { apply flg_used. vm_compute. reflexivity. }
    intros I. exfalso. vm_compute in I. destruct I as [I | [I | []]]; discriminate I.
  Qed.
  Theorem ckpw_ok : ckpw_row lp bm MWF.
  Proof. intros m t m' vr c A B C D E F G H. exact (proj1 (ckpw_both m t m' vr c A B C D E F G H)). Qed.
End MW.
