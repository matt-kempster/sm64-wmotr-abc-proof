(* ======================================================================= *)
(* MpiPush (GOAL 2, 2026-12-25): push_mario_out_of_object, from its        *)
(* generated body.                                                         *)
(*                                                                         *)
(* push_stp: the call writes m->pos[0], m->pos[2], its own locals and the  *)
(* collision statics, nothing else (GeoCalls.Stp).  sqrtf leaves memory    *)
(* alone (FpuFloor.sqrtf_spec), atan2s stores nothing.                     *)
(* f32_find_wall_collision gets &x, &m->pos[1], &z with x, z locals; it    *)
(* stores pos[1]'s own value back (wloc_stp), so pos[1]'s bytes are kept;  *)
(* find_floor writes the local floor pointer (floc_stp).                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Memdata Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors Linking.
From SM64.Generated Require mario level_update object_list_processor interaction surface_collision math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue RealFrameLinked LinkedTwelve NoAImpliesNoFlyLinked.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim MpiRows MpiVal MpiBreak MpiWall.
From SM64.Proofs.WMotRRequiresA Require InteractFoot InteractPole CollWalk ObjLoop FpuFloor.
From SM64.Proofs.WMotRRequiresA Require FfWorld FloorList FloorHeight FloorExec WallList WallFind GeoCalls GeoVals AirXc.
From SM64.Proofs Require AudioBodies MathBodies MarioModel.MathGeomGated MtxfBody.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module GV := GeoVals.

(* ---- storing the float a cell already holds changes no byte ---- *)
Lemma bytes_int : forall l, bytes_of_int (length l) (int_of_bytes l) = l.
Proof.
  induction l as [| b l IH]; [reflexivity |]. cbn [length int_of_bytes bytes_of_int].
  pose proof (Byte.unsigned_range b) as R. change Byte.modulus with 256 in R.
  f_equal.
  - rewrite <- (Byte.repr_unsigned b) at 2. apply Byte.eqm_samerepr. exists (int_of_bytes l).
    change Byte.modulus with 256. lia.
  - replace ((Byte.unsigned b + int_of_bytes l * 256) / 256) with (int_of_bytes l); [exact IH |].
    rewrite Z.div_add by lia. rewrite (Z.div_small _ _ R). reflexivity.
Qed.

Lemma dec_enc : forall l y, length l = 4%nat -> decode_val Mfloat32 l = Vsingle y -> encode_val Mfloat32 (Vsingle y) = l.
Proof.
  intros l y Hn H. unfold decode_val in H. destruct (proj_bytes l) as [bl |] eqn:E; [| discriminate H].
  apply inj_proj_bytes in E. subst l. injection H as <-. cbn [encode_val]. f_equal.
  rewrite Float32.to_of_bits. unfold inj_bytes in Hn. rewrite map_length in Hn.
  assert (L : length (rev_if_be bl) = 4%nat) by (rewrite rev_if_be_length; exact Hn).
  unfold encode_int, decode_int. pose proof (int_of_bytes_range (rev_if_be bl)) as R. rewrite L in R.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; change (two_p (Z.of_nat 4 * 8)) with 4294967296 in R; lia).
  rewrite <- L, bytes_int. apply rev_if_be_involutive.
Qed.

Lemma same_store : forall m b d y m', Mem.load Mfloat32 m b d = Some (Vsingle y) ->
  Mem.store Mfloat32 m b d (Vsingle y) = Some m' -> Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  intros m b d y m' L S. constructor.
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ S). apply Ple_refl.
  - intros b0 o k p _ _. split; [exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _) | exact (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _)].
  - intros b0 o _ _. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S).
    destruct (peq b0 b) as [-> | N]; [rewrite PMap.gss | rewrite PMap.gso by exact N; reflexivity].
    apply Mem.load_result in L. symmetry in L. change (size_chunk_nat Mfloat32) with 4%nat in L.
    set (c := (Mem.mem_contents m) !! b) in *.
    rewrite (dec_enc _ _ (Mem.getN_length _ _ _) L).
    assert (E : Mem.getN 4 d (Mem.setN (Mem.getN 4 d c) d c) = Mem.getN 4 d c).
    { transitivity (Mem.getN (length (Mem.getN 4 d c)) d (Mem.setN (Mem.getN 4 d c) d c));
        [rewrite Mem.getN_length; reflexivity | apply Mem.getN_setN_same]. }
    destruct (zlt o d) as [O | O]; [apply Mem.setN_outside; lia |].
    destruct (zlt o (d + 4)) as [O' | O'].
    2: { apply Mem.setN_outside. rewrite Mem.getN_length. lia. }
    revert E. generalize (Mem.setN (Mem.getN 4 d c) d c). intros c2 E. cbn [Mem.getN] in E.
    injection E as E0 E1 E2 E3.
    assert (X : o = d \/ o = d + 1 \/ o = d + 1 + 1 \/ o = d + 1 + 1 + 1) by lia.
    destruct X as [-> | [-> | [-> | ->]]]; assumption.
Qed.

(* ---- push_mario_out_of_object's body ---- *)
Definition PWS : list (Z * Z) := [(60, 4); (68, 4)].
Definition ps_set (x : ident) (_ : expr) : bool := negb (Pos.eqb x INT._m).
Definition ps_sto (lv rhs : expr) : bool :=
  match lv with
  | Evar x _ => Pos.eqb x INT._newMarioX || Pos.eqb x INT._newMarioZ
  | Ederef (Ebinop Oadd (Efield (Ederef (Etempvar x tx) ts) f (Tarray ety' _ _)) (Econst_int i ti) _) ety =>
      Pos.eqb x INT._m && IF.teq tx (tptr IF.tMSx) && IF.teq ts IF.tMSx && Pos.eqb f INT._pos
      && IF.teq ety' tfloat && IF.teq ety tfloat && IF.teq ti tint
      && (Int.eq i (Int.repr 0) || Int.eq i (Int.repr 2))
      && match rhs with Etempvar _ _ => true | _ => false end
  | _ => false
  end.
Definition ps_cal (o : option ident) (a : expr) (al : list expr) : bool :=
  match o with Some x => negb (Pos.eqb x INT._m) | None => true end
  && match a with
     | Evar f (Tfunction targs _ _) =>
         Pos.eqb f INT._sqrtf || Pos.eqb f INT._atan2s
         || (Pos.eqb f INT._f32_find_wall_collision
             && match targs with
                | [Tpointer _ _; Tpointer _ _; Tpointer _ _; _; _] =>
                    match al with
                    | [Eaddrof (Evar x _) (Tpointer _ _);
                       Ebinop Oadd (Efield (Ederef (Etempvar y ty) ts) g (Tarray ety _ _)) (Econst_int i ti) (Tpointer _ _);
                       Eaddrof (Evar z _) (Tpointer _ _); _; _] =>
                        Pos.eqb x INT._newMarioX && Pos.eqb z INT._newMarioZ
                        && Pos.eqb y INT._m && IF.teq ty (tptr IF.tMSx) && IF.teq ts IF.tMSx && Pos.eqb g INT._pos
                        && IF.teq ety tfloat && IF.teq ti tint && Int.eq i (Int.repr 1)
                    | _ => false
                    end
                | _ => false
                end)
         || (Pos.eqb f INT._find_floor
             && match targs with
                | [_; _; _; Tpointer _ _] =>
                    match al with [_; _; _; Eaddrof (Evar x _) (Tpointer _ _)] => Pos.eqb x INT._floor | _ => false end
                | _ => false
                end)
     | _ => false
     end.
Lemma ps_chk : AudioBodies.lw_chk ps_set ps_sto ps_cal (fn_body INT.f_push_mario_out_of_object) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dm_f32w : (prog_defmap SC.prog) ! INT._f32_find_wall_collision = Some (Gfun (Internal SC.f_f32_find_wall_collision)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ffI : (prog_defmap SC.prog) ! INT._find_floor = Some (Gfun (Internal SC.f_find_floor)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_a2I : (prog_defmap math_util.prog) ! INT._atan2s = Some (Gfun (Internal math_util.f_atan2s)).
Proof. vm_compute. reflexivity. Qed.

Lemma ev_loc : forall ge e le m x t b0 t0 a v w ta, e ! x = Some (b0, t0) ->
  eval_expr ge e le m (Eaddrof (Evar x t) (Tpointer ta a)) v ->
  forall tb a', sem_cast v (Tpointer ta a) (Tpointer tb a') m = Some w -> w = Vptr b0 Ptrofs.zero.
Proof.
  intros ge e le m x t b0 t0 a v w ta He Ev tb a' Hc. inv Ev.
  2: { match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end. }
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [| congruence].
  match goal with Hx : e ! x = Some _ |- _ => rewrite He in Hx; injection Hx as <- _ end.
  cbn in Hc. injection Hc as <-. reflexivity.
Qed.

Ltac zc := first [apply Z.leb_le; vm_compute; reflexivity | apply Z.ltb_lt; vm_compute; reflexivity].

Section PU.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation Stp := (GC.Stp ge bm).

  Let LOs : linkorder SC.prog lp := linked12_LO_surf lp H12.
  Let HC : FloorList.cenv_has ge := AirXc.cenv_has_link lp LOs.
  Let Rwl : WallFind.wfl_pinned ge := AirXc.res_link lp _ _ _ LOs AirXc.dm_wfl.
  Let Rfl : FloorList.ffl_pinned ge := AirXc.res_link lp _ _ _ LOs AirXc.dm_ffl.
  Let Rfw : MathGeomGated.resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions :=
    AirXc.res_link lp _ _ _ LOs AirXc.dm_fw.
  Let Rat : MathGeomGated.resolves_to ge math_util._atan2_lookup math_util.f_atan2_lookup :=
    AirXc.res_link lp _ _ _ (linked12_LO_math lp H12) AirXc.dm_al.

  Variable m0 : mem.
  Variable gp : meminj.
  Variable rl : list (option val).
  Hypothesis Hsr : forall b, FloorList.is_static ge b -> FloorExec.rblk rl b.
  Hypothesis Hbr : FloorExec.rblk rl bm.
  Hypothesis Nbm : ~ FloorList.is_static ge bm.
  Hypothesis W : FloorExec.Wff ge m0 gp FfWorld.SZ_SURFACE rl.
  Hypothesis V0 : Mem.valid_block m0 bm.
  Variable y : float32.
  Hypothesis Y0 : Mem.load Mfloat32 m0 bm 64 = Some (Vsingle y).
  Notation S0 := (Stp PWS m0).

  Lemma s0_y : forall mm, S0 mm -> Mem.load Mfloat32 mm bm 64 = Some (Vsingle y).
  Proof. intros mm S. rewrite (GC.stp_bm ge bm Nbm _ _ _ Mfloat32 64 S V0 eq_refl). exact Y0. Qed.

  Lemma s0_part : forall mm bF, S0 mm -> ~ Mem.valid_block m0 bF -> forall id bp,
    In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.valid_block mm bp /\ ~ (FloorExec.rblk rl bp \/ bp = bF).
  Proof.
    intros mm bF S NF id bp Hi Hs. destruct (GC.w_part ge gp rl m0 id bp W Hi Hs) as (Vb & Nb).
    split; [exact (GC.stp_valid ge bm _ _ _ _ S Vb) |]. intros [R | ->]; [exact (Nb R) | exact (NF Vb)].
  Qed.
  Lemma s0_wf : forall mm bF, S0 mm -> ~ Mem.valid_block m0 bF -> forall hd, FloorList.part_head ge mm hd ->
    FloorList.wf_list mm (fun b => FloorExec.rblk rl b \/ b = bF) hd.
  Proof.
    intros mm bF S NF hd (id & bp & o0 & Hi & Hs & Hl).
    destruct (GC.w_part ge gp rl m0 id bp W Hi Hs) as (Vb & Nb).
    assert (Hp : FloorList.part_head ge m0 hd).
    { exists id, bp, o0. split; [exact Hi |]. split; [exact Hs |]. cbn [Mem.loadv] in Hl |- *.
      rewrite <- (GC.stp_nr ge bm rl Hsr Hbr _ _ _ _ _ _ S Vb Nb). exact Hl. }
    assert (Wm0 : FloorList.wf_list m0 (fun b => FloorExec.rblk rl b \/ b = bF) hd).
    { apply (FloorHeight.wf_weaken m0 _ _ hd (GC.w_wf ge gp rl m0 hd W Hp)). intros b Hv N [R | ->];
        [exact (N R) | exact (NF Hv)]. }
    refine (FfWorld.wf_fwd2 m0 mm rl (GC.stp_nb ge bm _ _ _ S)
              (fun ch b z Hv N => GC.stp_nr ge bm rl Hsr Hbr _ _ _ ch b z S Hv N) _ hd _ Wm0).
    intros b N R. exact (N (or_introl R)).
  Qed.
  Lemma s0_st : forall bF, ~ Mem.valid_block m0 bF -> forall b, FloorList.is_static ge b ->
    (FloorExec.rblk rl b \/ b = bF) /\ b <> bF.
  Proof.
    intros bF NF b Sb. split; [left; exact (Hsr b Sb) | intros ->; exact (NF (GC.w_static ge gp rl m0 bF W Sb))].
  Qed.

  (* ---- find_floor(x, y, z, &floor), floor a local ---- *)
  Lemma floc_stp : forall mm xv yv zv bF t m' vr, S0 mm -> ~ Mem.valid_block m0 bF -> Mem.valid_block mm bF ->
    eval_funcall function_entry2 ge mm (Internal SC.f_find_floor) [xv; yv; zv; Vptr bF Ptrofs.zero] t m' vr ->
    S0 m' /\ Ple (Mem.nextblock mm) (Mem.nextblock m').
  Proof.
    intros mm xv yv zv bF t m' vr S NF VF H.
    destruct (FloorList.ff_value_contract ge (fun b => FloorExec.rblk rl b \/ b = bF) HC Rfl mm xv yv zv bF Ptrofs.zero
                t m' vr (or_intror eq_refl) VF (s0_st bF NF) (s0_part mm bF S NF) (s0_wf mm bF S NF) H)
      as (_ & _ & _ & (U & P) & _ & _).
    split; [| exact (Mem.unchanged_on_nextblock _ _ _ U)].
    apply (GC.stp_ext ge bm _ _ _ _ S).
    - eapply Mem.unchanged_on_implies; [exact U |].
      intros b z (Vb & (Ns & _)) Vb'. split; [exact Vb' |].
      intros [(-> & _) | (id & sz & Hin & Hs & _)]; [exact (NF Vb) |].
      apply Ns. exists id. split; [| exact Hs].
      unfold FloorList.ff_cells in Hin. unfold FloorList.ff_statics. cbn [In] in Hin |- *.
      destruct Hin as [E | [E | [E | []]]]; injection E as <- _; auto.
    - intros b i k p Vb. exact (P b i k p (GC.stp_valid ge bm _ _ _ _ S Vb)).
  Qed.

  (* ---- f32_find_wall_collision(&x, &m->pos[1], &z, ..), x and z locals ---- *)
  Lemma wloc_stp : forall m bX bZ o r t m' vr, S0 m -> ~ Mem.valid_block m0 bX -> ~ Mem.valid_block m0 bZ ->
    Mem.valid_block m bX -> Mem.valid_block m bZ ->
    eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
      [Vptr bX Ptrofs.zero; Vptr bm (Ptrofs.repr 64); Vptr bZ Ptrofs.zero; o; r] t m' vr ->
    S0 m' /\ Ple (Mem.nextblock m) (Mem.nextblock m').
  Proof.
    intros m bX bZ o r t m' vr S NX NZ VX VZ H. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [SC.f_f32_find_wall_collision fn_vars] in Ha; inv Ha end.
    match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
    match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ HA) as NFm.
    assert (NF : ~ Mem.valid_block m0 bF) by (intros V; exact (NFm (GC.stp_valid ge bm _ _ _ _ S V))).
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [bind_parameter_temps SC.f_f32_find_wall_collision fn_params] in Hb; injection Hb as <- end.
    match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
      rename Hx into X0; set (e := E) in *; set (le0 := L) in * end.
    match goal with Hf : Mem.free_list ?M _ = Some _ |- _ => rename Hf into HF, M into mZ end.
    assert (He : e ! SC._collision = Some (bF, Tstruct SC._WallCollisionData noattr)) by apply PTree.gss.
    assert (NbF : bF <> bm) by (intros ->; exact (NF V0)).
    assert (NbX : bX <> bF) by (intros ->; exact (NFm VX)).
    assert (NbZ : bZ <> bF) by (intros ->; exact (NFm VZ)).
    assert (Hco : forall f d, field_offset ge f WallList.wcd_members = OK (d, Full) ->
              forall co, (genv_cenv ge) ! SC._WallCollisionData = Some co ->
                field_offset ge f (co_members co) = OK (d, Full))
      by (intros f d F co Hc; exact (WallList.wcd_ofs ge co f d HC Hc F)).
    set (yu := fun v => v = Vsingle y \/ v = Vundef).
    set (P := fun le : temp_env =>
           le ! SC._xPtr = Some (Vptr bX Ptrofs.zero) /\ le ! SC._yPtr = Some (Vptr bm (Ptrofs.repr 64))
           /\ le ! SC._zPtr = Some (Vptr bZ Ptrofs.zero)
           /\ forall x v, GV.YT x = true -> le ! x = Some v -> yu v).
    set (Q := fun mm => S0 mm /\ Mem.valid_block mm bF /\ Ple (Mem.nextblock m) (Mem.nextblock mm)
           /\ forall v, Mem.load Mfloat32 mm bF 4 = Some v -> yu v).
    assert (P0 : P le0).
    { subst le0. split; [| split; [| split]];
        try (repeat first [rewrite PTree.gss; reflexivity | rewrite PTree.gso by (intros HH; discriminate HH)]).
      intros x v Hx L. right. unfold GV.YT in Hx. apply orb_true_iff in Hx as [Hx | Hx]; apply Pos.eqb_eq in Hx; subst x;
        cbn in L; injection L as <-; reflexivity. }
    assert (Q0 : Q mA).
    { split; [exact (GC.stp_trans ge bm _ _ _ _ S (GC.alloc_stp ge bm _ _ _ _ _ _ HA)) |].
      split; [exact (Mem.valid_new_block _ _ _ _ _ HA) |].
      split; [exact (Mem.unchanged_on_nextblock _ _ _ (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ HA)) |].
      intros v L. right. exact (Mem.load_alloc_same _ _ _ _ _ HA _ _ _ L). }
    (* a store into a block m0 does not have, off the local's y *)
    assert (KY : forall mm ch b ofs v mm', Mem.store ch mm b ofs v = Some mm' -> ~ Mem.valid_block m0 b ->
               b <> bF \/ ofs + size_chunk ch <= 4 \/ 8 <= ofs -> Q mm -> Q mm').
    { intros mm ch b ofs v mm' St Nb Hr (S1 & Vf & NB & L2). split; [| split; [| split]].
      - apply (GC.stp_ext ge bm _ _ _ _ S1).
        + eapply Mem.store_unchanged_on; [exact St |]. intros i _ (Vi & _). exact (Nb Vi).
        + intros b1 i k p _. destruct (BodyFrame.st_gen _ _ _ _ _ _ St) as (_ & Pm). exact (iff_sym (Pm b1 i k p)).
      - exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Vf).
      - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). exact NB.
      - intros w Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ St) in Lw; [exact (L2 w Lw) |].
        cbn [size_chunk]. destruct Hr as [N | [N | N]]; [left; congruence | right; lia | right; lia]. }
    assert (R : Q mZ).
    { refine (proj1 (AudioBodies.lw_walk ge e Q P GV.yset GV.ysto GV.ycal _ _ _
                _ _ _ _ _ _ _ _ X0 eq_refl GV.ywall_chk P0 Q0)).
      - (* set *)
        intros id a le mm v Hs (P1 & P2 & P3 & P4) (S1 & _ & _ & L2) Ev. pose proof (s0_y mm S1) as L1.
        unfold GV.yset in Hs. apply andb_true_iff in Hs as (Hx & Hy). apply negb_true_iff in Hx.
        assert (NXT : forall x, In x GC.XT -> x <> id).
        { intros x Hin ->. assert (T : existsb (Pos.eqb id) GC.XT = true)
            by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]). congruence. }
        split; [rewrite PTree.gso; [exact P1 | apply NXT; left; reflexivity] |].
        split; [rewrite PTree.gso; [exact P2 | apply NXT; right; left; reflexivity] |].
        split; [rewrite PTree.gso; [exact P3 | apply NXT; right; right; left; reflexivity] |].
        intros x w Yx Lx. destruct (peq x id) as [-> | Nx]; [| rewrite PTree.gso in Lx by exact Nx; exact (P4 x w Yx Lx)].
        rewrite PTree.gss in Lx. injection Lx as <-. rewrite Yx in Hy. cbn [negb orb] in Hy.
        destruct a as [| | | | | | lb lty | | | | | lb lf lty | |]; try discriminate Hy.
        + destruct lb as [| | | | | x' tx | | | | | | | |]; try discriminate Hy.
          destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
          apply Pos.eqb_eq in Hy. subst x'.
          inv Ev. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
            apply ev_temp in Ht; rewrite P2 in Ht; injection Ht as <- <- end.
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
            match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
          match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
          match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl;
            change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64 in Hl; rewrite L1 in Hl; injection Hl as <- end.
          left. reflexivity.
        + destruct lb as [| | | | x' tx | | | | | | | | |]; try discriminate Hy.
          destruct tx as [| | | | | | | sid [[] [|]] |]; try discriminate Hy.
          destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
          apply andb_true_iff in Hy as (Hy & E3). apply andb_true_iff in Hy as (E1 & E2).
          apply Pos.eqb_eq in E1, E2, E3. subst x' sid lf.
          inv Ev. match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
            destruct (GV.loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ (GV.wfo_y ge)) Hl) as (-> & -> & ->) end.
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
            match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
          match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
          match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl;
            rewrite GV.od in Hl by lia; exact (L2 _ Hl) end.
      - (* store *)
        intros lv rhs le mm t0 le' mm' out0 Hs (P1 & P2 & P3 & P4) X HQ.
        apply assign_inv in X as (b & ofs & bf & v2 & v & L & Er & Cs & A & _ & _).
        assert (YR : GV.yrhs rhs = true -> typeof rhs = tfloat /\ yu v2).
        { intros Hy. unfold GV.yrhs in Hy. destruct rhs as [| | | | | t1 ty1 | | | | | | | |]; try discriminate Hy.
          destruct ty1 as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
          apply ev_temp in Er. exact (conj eq_refl (P4 _ _ Hy Er)). }
        unfold GV.ysto in Hs.
        destruct lv as [| | | | | | lb lty | | | | | lb lf lty | |]; try discriminate Hs.
        + destruct lb as [| | | | | x tx | | | | | | | |]; try discriminate Hs.
          destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hs.
          inv L. match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_temp in Ht; rename Ht into Lx end.
          pose proof (GV.by_val ge _ _ _ _ _ _ Mfloat32 A eq_refl) as St.
          apply orb_true_iff in Hs as [Hs | Hs]; [apply orb_true_iff in Hs as [Hs | Hs] |].
          * apply Pos.eqb_eq in Hs. subst x. rewrite P1 in Lx. injection Lx as <- <-. exact (KY _ _ _ _ _ _ St NX (or_introl NbX) HQ).
          * apply Pos.eqb_eq in Hs. subst x. rewrite P3 in Lx. injection Lx as <- <-. exact (KY _ _ _ _ _ _ St NZ (or_introl NbZ) HQ).
          * apply andb_true_iff in Hs as (Hs & Hy). apply Pos.eqb_eq in Hs. subst x.
            rewrite P2 in Lx. injection Lx as <- <-. destruct (YR Hy) as (Tr & Yv).
            rewrite Tr in Cs. cbn [typeof] in Cs. apply GV.cast_fu in Cs as (-> & Nu).
            destruct Yv as [-> | Yv]; [| contradiction].
            destruct HQ as (S1 & Vf & NB & L2).
            change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64 in St.
            pose proof (same_store _ _ _ _ _ (s0_y mm S1) St) as U.
            split; [| split; [| split]].
            -- apply (GC.stp_ext ge bm _ _ _ _ S1); [eapply Mem.unchanged_on_implies; [exact U | intros; exact I] |].
               intros b1 i k p _. destruct (BodyFrame.st_gen _ _ _ _ _ _ St) as (_ & Pm). exact (iff_sym (Pm b1 i k p)).
            -- exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Vf).
            -- rewrite (Mem.nextblock_store _ _ _ _ _ _ St). exact NB.
            -- intros w Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ St) in Lw by (left; exact NbF). exact (L2 w Lw).
        + destruct lb as [| | | | x tx | | | | | | | | |]; try discriminate Hs.
          destruct tx as [| | | | | | | sid sa |]; try discriminate Hs.
          apply andb_true_iff in Hs as (Hs & Hf). apply andb_true_iff in Hs as (E1 & E2).
          apply Pos.eqb_eq in E1, E2. subst x sid.
          destruct (Pos.eqb_spec lf SC._y) as [-> | _].
          * destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hf.
            destruct (GV.loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ (GV.wfo_y ge)) L) as (-> & -> & ->).
            pose proof (GV.by_val ge _ _ _ _ _ _ Mfloat32 A eq_refl) as St. rewrite GV.od in St by lia.
            destruct (YR Hf) as (Tr & Yv). rewrite Tr in Cs. cbn [typeof] in Cs. apply GV.cast_fu in Cs as (-> & Nu).
            destruct Yv as [-> | Yv]; [| contradiction].
            destruct HQ as (S1 & Vf & NB & L2). split; [| split; [| split]].
            -- apply (GC.stp_ext ge bm _ _ _ _ S1).
               ++ eapply Mem.store_unchanged_on; [exact St |]. intros i _ (Vi & _). exact (NF Vi).
               ++ intros b i k p _. destruct (BodyFrame.st_gen _ _ _ _ _ _ St) as (_ & Pm). exact (iff_sym (Pm b i k p)).
            -- exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Vf).
            -- rewrite (Mem.nextblock_store _ _ _ _ _ _ St). exact NB.
            -- intros w Lw. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in Lw. injection Lw as <-. left. reflexivity.
          * destruct (GV.wfo lf) as [d |] eqn:Fo; [| discriminate Hf].
            destruct (access_mode lty) as [ch | | |] eqn:Am; try discriminate Hf.
            destruct (GV.wfo_ok ge _ _ Fo) as (Fd & Rd).
            destruct (GV.loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ Fd) L) as (-> & -> & ->).
            pose proof (GV.by_val ge _ _ _ _ _ _ ch A Am) as St. rewrite GV.od in St by lia.
            refine (KY _ _ _ _ _ _ St NF (or_intror _) HQ).
            apply orb_true_iff in Hf as [Hf | Hf]; apply Z.leb_le in Hf; lia.
      - (* the call *)
        intros optid a al le mm t0 le' mm' out0 Hs P1 X (S1 & Vf & NB & L2).
        unfold GV.ycal in Hs. apply andb_true_iff in Hs as (Hs & Ho).
        unfold GC.wcal in Hs.
        repeat match type of Hs with
          | match ?x with _ => _ end = true => destruct x; try discriminate Hs
          end.
        apply andb_true_iff in Hs as (Hs & E3). apply andb_true_iff in Hs as (E1 & E2).
        apply Pos.eqb_eq in E2, E3. subst. apply negb_true_iff in E1, Ho.
        apply call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        apply ev_fun in Evf as (bf & Hsf & ->);
          [| subst e; rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty | reflexivity].
        rewrite (Rfw _ _ Hsf Hff) in Hcall.
        split.
        2: { cbn [set_opttemp]. destruct P1 as (P1 & P2 & P3 & P4).
             assert (NXT : forall x, In x GC.XT -> x <> i).
             { intros x Hin ->. assert (T : existsb (Pos.eqb i) GC.XT = true)
                 by (apply existsb_exists; exists i; split; [exact Hin | apply Pos.eqb_refl]). congruence. }
             split; [rewrite PTree.gso; [exact P1 | apply NXT; left; reflexivity] |].
             split; [rewrite PTree.gso; [exact P2 | apply NXT; right; left; reflexivity] |].
             split; [rewrite PTree.gso; [exact P3 | apply NXT; right; right; left; reflexivity] |].
             intros x w Yx Lx. rewrite PTree.gso in Lx by (intros ->; congruence). exact (P4 x w Yx Lx). }
        inv Eal. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
        match goal with Ea : eval_expr _ _ _ _ (Eaddrof _ _) _, Hc : sem_cast _ _ _ _ = Some _ |- _ =>
          pose proof (ev_loc _ _ _ _ _ _ _ _ _ _ _ _ He Ea _ _ Hc) as Eq; subst end.
        destruct (WallFind.fwc_contract ge (fun b => FloorExec.rblk rl b \/ b = bF) mm bF Ptrofs.zero HC Rwl
                    (or_intror eq_refl) ltac:(vm_compute; discriminate)
                    ltac:(intros b Hs; apply (s0_st bF NF); exists SC._gNumCalls; split; [cbn; tauto | exact Hs])
                    (s0_part mm bF S1 NF) (s0_wf mm bF S1 NF) _ _ _ Hcall) as (_ & _ & _ & (U & Pm) & _).
        assert (NSF : forall b, Genv.find_symbol ge SC._gNumCalls = Some b -> FloorList.is_static ge b)
          by (intros b Hs; exists SC._gNumCalls; split; [cbn; tauto | exact Hs]).
        split; [| split; [| split]].
        + apply (GC.stp_ext ge bm _ _ _ _ S1).
          * eapply Mem.unchanged_on_implies; [exact U |].
            intros b z (Vb & (Ns & _)) Vb'. split; [exact Vb' |].
            intros [(-> & _) | (Hs & _)]; [exact (NF Vb) | exact (Ns (NSF _ Hs))].
          * intros b9 i9 k9 p9 Vb. exact (Pm b9 i9 k9 p9 (GC.stp_valid ge bm _ _ _ _ S1 Vb)).
        + exact (Mem.valid_block_unchanged_on _ _ _ _ U Vf).
        + exact (Ple_trans _ _ _ NB (Mem.unchanged_on_nextblock _ _ _ U)).
        + intros w Lw. apply L2. rewrite <- Lw. symmetry.
          eapply Mem.load_unchanged_on_1; [exact U | exact Vf |].
          intros z Hz. cbn [size_chunk] in Hz. split; [exact Vf |].
          change (Ptrofs.unsigned Ptrofs.zero) with 0.
          intros [(_ & Rz) | (Hs & _)]; [change (Ptrofs.unsigned Ptrofs.zero) with 0 in Rz; lia |
                                         exact (NF (GC.w_static ge gp rl m0 bF W (NSF _ Hs)))]. }
    change (blocks_of_env ge e) with [(bF, 0, sizeof ge (Tstruct SC._WallCollisionData noattr))] in HF.
    cbn [Mem.free_list] in HF.
    match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
      destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
    injection HF as <-. destruct R as (R1 & _ & R3 & _).
    split; [exact (GC.free_stp ge bm _ _ _ _ _ _ _ R1 NF F1) |].
    rewrite (Mem.nextblock_free _ _ _ _ _ F1). exact R3.
  Qed.

  (* ==================================================================== *)
  (* push_mario_out_of_object                                              *)
  (* ==================================================================== *)
  Lemma ev_pos1 : forall e le m n a pt tb a' a2 v w, (forall x, existsb (Pos.eqb x) [INT._floor; INT._newMarioX; INT._newMarioZ] = false -> e ! x = None) ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._pos (Tarray tfloat n a))
                           (Econst_int (Int.repr 1) tint) (Tpointer pt a')) v ->
    sem_cast v (Tpointer pt a') (Tpointer tb a2) m = Some w -> w = Vptr bm (Ptrofs.repr 64).
  Proof.
    intros e le m n a pt tb a' a2 v w He Lm Ev Hc.
    apply (strip_e _ ge e He) in Ev; [| vm_compute; reflexivity].
    assert (X : exists b o, v = Vptr b o).
    { pose proof Ev as Ev'. apply ev_binop in Ev' as (v1 & v2 & E1 & E2 & E3). apply ev_const in E2. subst v2.
      inv E1. match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).
      cbn in E3. injection E3 as <-. eauto. }
    destruct X as (b & o & ->). cbn in Hc. injection Hc as <-.
    assert (L : eval_lvalue ge empty_env le m (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx)
                  INT._pos (Tarray tfloat n a)) (Econst_int (Int.repr 1) tint) (Tpointer pt a')) tfloat) b o Full)
      by (constructor; exact Ev).
    destruct (IF.lv_marr lp bm le m INT._pos tfloat n a (Int.repr 1) (Tpointer pt a') b o Full 60 (IP.fo_pos lp H12) Lm
                ltac:(lia) ltac:(zc) ltac:(zc) ltac:(zc) L) as (-> & Eo & _).
    rewrite <- (Ptrofs.repr_unsigned o), Eo. reflexivity.
  Qed.

  Theorem push_stp : forall o pad t m' vr,
    eval_funcall function_entry2 ge m0 (Internal INT.f_push_mario_out_of_object) [Vptr bm Ptrofs.zero; o; pad] t m' vr ->
    S0 m'.
  Proof.
    intros o pad t m' vr H. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [INT.f_push_mario_out_of_object fn_vars] in Ha; inv Ha end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
    match goal with A1 : Mem.alloc m0 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
      rename b1 into bF, b2 into bX, b3 into bZ, A1 into HA1, A2 into HA2, A3 into HA3, M1 into mA, M2 into mB, M3 into mC end.
    pose proof (GC.alloc_stp ge bm PWS _ _ _ _ _ HA1) as SA.
    pose proof (GC.stp_trans ge bm _ _ _ _ SA (GC.alloc_stp ge bm PWS _ _ _ _ _ HA2)) as SB.
    pose proof (GC.stp_trans ge bm _ _ _ _ SB (GC.alloc_stp ge bm PWS _ _ _ _ _ HA3)) as SC0.
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ HA1) as NF.
    assert (NX : ~ Mem.valid_block m0 bX)
      by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (GC.stp_valid ge bm _ _ _ _ SA V))).
    assert (NZ : ~ Mem.valid_block m0 bZ)
      by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ HA3 (GC.stp_valid ge bm _ _ _ _ SB V))).
    assert (VF : Mem.valid_block mC bF)
      by (exact (Mem.valid_block_alloc _ _ _ _ _ HA3 _ (Mem.valid_block_alloc _ _ _ _ _ HA2 _ (Mem.valid_new_block _ _ _ _ _ HA1)))).
    assert (VX : Mem.valid_block mC bX) by (exact (Mem.valid_block_alloc _ _ _ _ _ HA3 _ (Mem.valid_new_block _ _ _ _ _ HA2))).
    assert (VZ : Mem.valid_block mC bZ) by (exact (Mem.valid_new_block _ _ _ _ _ HA3)).
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [bind_parameter_temps INT.f_push_mario_out_of_object fn_params] in Hb; injection Hb as <- end.
    match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
      rename Hx into X0; set (e := E) in *; assert (P0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity);
      set (le0 := L) in * end.
    match goal with Hf : Mem.free_list ?M _ = Some _ |- _ => rename Hf into HF, M into mZ end.
    assert (EF : e ! INT._floor = Some (bF, tptr (Tstruct INT._Surface noattr))) by (subst e; le_s; reflexivity).
    assert (EX : e ! INT._newMarioX = Some (bX, tfloat)) by (subst e; le_s; reflexivity).
    assert (EZ : e ! INT._newMarioZ = Some (bZ, tfloat)) by (subst e; le_s; reflexivity).
    assert (He : forall x, existsb (Pos.eqb x) [INT._floor; INT._newMarioX; INT._newMarioZ] = false -> e ! x = None).
    { intros x Hx. cbn [existsb] in Hx. apply orb_false_iff in Hx as (E1 & Hx). apply orb_false_iff in Hx as (E2 & Hx).
      apply orb_false_iff in Hx as (E3 & _). apply Pos.eqb_neq in E1, E2, E3.
      subst e. rewrite !PTree.gso by assumption. apply PTree.gempty. }
    clearbody e.
    set (Q := fun mm => S0 mm /\ Ple (Mem.nextblock mC) (Mem.nextblock mm)).
    assert (R : Q mZ).
    { refine (proj1 (AudioBodies.lw_walk ge e Q (fun le => le ! INT._m = Some (Vptr bm Ptrofs.zero)) ps_set ps_sto ps_cal _ _ _
                _ _ _ _ _ _ _ _ X0 eq_refl ps_chk P0 (conj SC0 (Ple_refl _)))).
      - intros id a le mm v Hs P _ _. unfold ps_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
        rewrite PTree.gso by congruence. exact P.
      - intros lv rhs le mm t0 le' mm' out0 Hs P X (S1 & NB). unfold ps_sto in Hs.
        repeat match type of Hs with
          | match ?x with _ => _ end = true => destruct x; try discriminate Hs
          end.
        + (* a local *)
          apply assign_inv in X as (b & ofs & bf & v2 & v & L & _ & _ & A & _ & _).
          assert (NV : ~ Mem.valid_block m0 b).
          { apply orb_true_iff in Hs as [Hs | Hs]; apply Pos.eqb_eq in Hs; subst; inv L; congruence. }
          split; [exact (GC.al_stp ge bm _ _ _ _ _ _ _ _ _ S1 NV A) |].
          destruct (BodyFrame.al_gen _ _ _ _ _ _ _ _ A) as (U & _ & _).
          exact (Ple_trans _ _ _ NB (Mem.unchanged_on_nextblock _ _ _ U)).
        + (* m->pos[0], m->pos[2] *)
          repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
          repeat match goal with Ht : IF.teq _ _ = true |- _ => apply IF.teq_ok in Ht; subst end.
          repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
          match goal with Hi : (_ || _) = true |- _ => rename Hi into Hi0 end.
          match goal with Hr : match ?r with _ => _ end = true |- _ => destruct r; try discriminate Hr end.
          apply (strip _ ge e He) in X; [| vm_compute; reflexivity].
          apply orb_true_iff in Hi0 as [Hi0 | Hi0].
          * apply Int.same_if_eq in Hi0; subst.
            destruct (IP.st_marr lp bm _ _ INT._pos tfloat _ _ (Int.repr 0) _ _ 60 Mfloat32 _ _ _ _ (IP.fo_pos lp H12) eq_refl P
                        ltac:(lia) ltac:(zc) ltac:(zc) ltac:(zc) X) as (_ & _ & v2 & v & _ & _ & St).
            change (60 + IF.esz tfloat * Int.signed (Int.repr 0)) with 60 in St.
            split; [exact (GC.st_stp ge bm PWS _ _ Mfloat32 60 _ _ S1 eq_refl St)
                   | rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact NB].
          * apply Int.same_if_eq in Hi0; subst.
            destruct (IP.st_marr lp bm _ _ INT._pos tfloat _ _ (Int.repr 2) _ _ 60 Mfloat32 _ _ _ _ (IP.fo_pos lp H12) eq_refl P
                        ltac:(lia) ltac:(zc) ltac:(zc) ltac:(zc) X) as (_ & _ & v2 & v & _ & _ & St).
            change (60 + IF.esz tfloat * Int.signed (Int.repr 2)) with 68 in St.
            split; [exact (GC.st_stp ge bm PWS _ _ Mfloat32 68 _ _ S1 eq_refl St)
                   | rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact NB].
      - intros optid a al le mm t0 le' mm' out0 Hs P X (S1 & NB). unfold ps_cal in Hs. apply andb_prop in Hs as [Ho Hs].
        destruct a as [| | | | i ft | | | | | | | | |]; try discriminate Hs. destruct ft as [| | | | | | targs_ tres_ cc_ | |]; try discriminate Hs.
        apply call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        split.
        2: { destruct optid as [x |]; cbn [set_opttemp]; [| exact P]. apply negb_true_iff, Pos.eqb_neq in Ho.
             rewrite PTree.gso by congruence. exact P. }
        assert (EV : existsb (Pos.eqb i) [INT._floor; INT._newMarioX; INT._newMarioZ] = false ->
                  exists bf, Genv.find_symbol ge i = Some bf /\ vf = Vptr bf Ptrofs.zero)
          by (intros N; apply ev_fun in Evf; [exact Evf | exact (He _ N) | reflexivity]).
        assert (VV : forall b, Mem.valid_block mC b -> Mem.valid_block mm b)
          by (intros b Hb; exact (Plt_Ple_trans _ _ _ Hb NB)).
        apply orb_true_iff in Hs as [Hs | Hs]; [apply orb_true_iff in Hs as [Hs | Hs];
          [apply orb_true_iff in Hs as [Hs | Hs]; apply Pos.eqb_eq in Hs; subst i |] |].
        + destruct (EV eq_refl) as (bf & Hsf & ->).
          rewrite (MtxfBody.sqrtf_memid lp H12 Hsq bf fd _ _ _ _ _ Hsf Hff Hcall). exact (conj S1 NB).
        + destruct (EV eq_refl) as (bf & Hsf & ->).
          rewrite (IF.fun_tu lp _ _ _ (linked12_LO_math lp H12) dm_a2I _ _ Hsf Hff) in Hcall.
          rewrite (MathBodies.cpure2_funcall_memid ge math_util.f_atan2s eq_refl MathGeomGated.atan2s_cpure2_chk Rat _ _ _ _ _ Hcall).
          exact (conj S1 NB).
        + (* the wall call *)
          apply andb_prop in Hs as [Hf Hs]. apply Pos.eqb_eq in Hf. subst i. destruct (EV eq_refl) as (bf & Hsf & ->).
          repeat match type of Hs with
            | match ?x with _ => _ end = true => destruct x; try discriminate Hs
            end.
          repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
          repeat match goal with Ht : IF.teq _ _ = true |- _ => apply IF.teq_ok in Ht; subst end.
          repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
          repeat match goal with Hp : Int.eq _ _ = true |- _ => apply Int.same_if_eq in Hp; subst end.
          repeat match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
            rewrite (IF.fun_tu lp _ _ _ LOs dm_f32w _ _ Hsf Hff) in Hcall.
            match goal with Ea : eval_expr _ _ _ _ (Eaddrof (Evar INT._newMarioX _) _) ?v, Hc : sem_cast ?v _ _ _ = Some _ |- _ =>
              pose proof (ev_loc _ _ _ _ _ _ _ _ _ _ _ _ EX Ea _ _ Hc); subst end.
            match goal with Ea : eval_expr _ _ _ _ (Eaddrof (Evar INT._newMarioZ _) _) ?v, Hc : sem_cast ?v _ _ _ = Some _ |- _ =>
              pose proof (ev_loc _ _ _ _ _ _ _ _ _ _ _ _ EZ Ea _ _ Hc); subst end.
            match goal with Ea : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) ?v, Hc : sem_cast ?v _ _ _ = Some _ |- _ =>
              pose proof (ev_pos1 _ _ _ _ _ _ _ _ _ _ _ He P Ea Hc); subst end.
            destruct (wloc_stp _ _ _ _ _ _ _ _ S1 NX NZ (VV _ VX) (VV _ VZ) Hcall) as (S2 & N2).
            exact (conj S2 (Ple_trans _ _ _ NB N2)).
        + (* find_floor *)
          apply andb_prop in Hs as [Hf Hs]. apply Pos.eqb_eq in Hf. subst i. destruct (EV eq_refl) as (bf & Hsf & ->).
          destruct targs_ as [| q1 [| q2 [| q3 [| q4 [| q5 q6]]]]]; try discriminate Hs;
            [| exfalso; destruct q4; discriminate Hs].
          destruct q4; try discriminate Hs.
          destruct al as [| a1 [| a2 [| a3 [| a4 [| a5 a6]]]]]; try discriminate Hs.
          2: { exfalso. destruct a4; try discriminate Hs. destruct a4; try discriminate Hs. match type of Hs with match ?x with _ => _ end = true => destruct x; discriminate Hs end. }
          destruct a4; try discriminate Hs. destruct a4; try discriminate Hs.
          match type of Hs with match ?x with _ => _ end = true => destruct x; try discriminate Hs end.
          apply Pos.eqb_eq in Hs. subst.
          repeat match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
          rewrite (IF.fun_tu lp _ _ _ LOs dm_ffI _ _ Hsf Hff) in Hcall.
          match goal with Ea : eval_expr _ _ _ _ (Eaddrof (Evar INT._floor _) _) ?v, Hc : sem_cast ?v _ _ _ = Some _ |- _ =>
            pose proof (ev_loc _ _ _ _ _ _ _ _ _ _ _ _ EF Ea _ _ Hc); subst end.
          destruct (floc_stp _ _ _ _ _ _ _ _ S1 NF (VV _ VF) Hcall) as (S2 & N2). exact (conj S2 (Ple_trans _ _ _ NB N2)). }
    destruct R as (R1 & _).
    assert (FL : forall l m1 m2, S0 m1 -> Mem.free_list m1 l = Some m2 ->
              (forall b lo hi, In (b, lo, hi) l -> ~ Mem.valid_block m0 b) -> S0 m2).
    { induction l as [| ((b & lo) & hi) l IH]; intros m1 m2 S1 F N; cbn [Mem.free_list] in F.
      - injection F as <-. exact S1.
      - destruct (Mem.free m1 b lo hi) as [m3 |] eqn:F1; [| discriminate F].
        refine (IH m3 m2 (GC.free_stp ge bm _ _ _ _ _ _ _ S1 (N b lo hi (or_introl eq_refl)) F1) F _).
        intros b1 l1 h1 Hi. exact (N b1 l1 h1 (or_intror Hi)). }
    refine (FL _ _ _ R1 HF _).
    intros b lo hi Hi. unfold blocks_of_env in Hi. apply in_map_iff in Hi as ((x & (b1 & t1)) & E & Hi).
    apply PTree.elements_complete in Hi. unfold block_of_binding in E. injection E as <- _ _.
    destruct (existsb (Pos.eqb x) [INT._floor; INT._newMarioX; INT._newMarioZ]) eqn:Ex; [| rewrite (He _ Ex) in Hi; discriminate Hi].
    cbn [existsb] in Ex. apply orb_true_iff in Ex as [Ex | Ex]; [apply Pos.eqb_eq in Ex; subst; congruence |].
    apply orb_true_iff in Ex as [Ex | Ex]; [apply Pos.eqb_eq in Ex; subst; congruence |].
    apply orb_true_iff in Ex as [Ex | Ex]; [apply Pos.eqb_eq in Ex; subst; congruence | discriminate Ex].
  Qed.
End PU.
