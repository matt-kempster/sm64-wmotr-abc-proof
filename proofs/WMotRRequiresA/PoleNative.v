(* ======================================================================= *)
(* PoleNative.v -- THE POLE'S LOOP NATIVE, bhvPoleGrabbing word 9          *)
(* (GOAL 2 objects, 2026-11-30, C11).                                      *)
(*                                                                         *)
(* bhv_pole_base_loop (behavior_actions.c), walked on the link:            *)
(*   if (o->oPosY - 10 < gMarioObject->oPosY                               *)
(*       && gMarioObject->oPosY < o->oPosY + o->hitboxHeight + 30          *)
(*       && o->oTimer > 10 && !(gMarioStates[0].action & ACT_FLAG_ON_POLE))*)
(*     cur_obj_push_mario_away(70.0f);                                     *)
(* cur_obj_push_mario_away (object_helpers.c) computes Mario's relative    *)
(* x / z, calls sqrtf (memory unchanged: TRUST 4.1, FpuFloor.sqrtf_spec)   *)
(* and, inside the radius, stores two binary32 values into                 *)
(* gMarioStates[0].pos[0] (@60) and pos[2] (@68).  So (pole_eff) the       *)
(* call either leaves the memory unchanged or is exactly those two float   *)
(* stores -- nothing else, no allocation.                                  *)
(*                                                                         *)
(* pos_store_core: a binary32 store into Mario's pos[0] / pos[2] keeps     *)
(* every conjunct of Pobjc (mem_ok, PhiW, the A bit, the platform fact,    *)
(* the floor apartness, obj_w): none of them reads those cells.            *)
(* The site keep itself (the objects step invariant ObjInv.INVk) is in    *)
(* NativeDone.v.                                                           *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal AGates SpawnInit HeightInvariant WMotRWorld NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor RenderKeep FfWorld AnimWorld.
From SM64.Generated Require behavior_actions object_helpers platform_displacement level_update mario math_util.
From SM64.Proofs.WMotRRequiresA Require RenderAnim PlatformWalk PlatformEff PlatformKeep CollWalk ObjPhase
  ClearKeep PollKeep ObjWorld.
From SM64.Proofs Require MtxfBody ObjExtBodies NoAImpliesNoFlyTwelve.
Import ListNotations.
Local Open Scope Z_scope.

Module OH := object_helpers.
Module BA := behavior_actions.
Module PD := platform_displacement.
Module RA := RenderAnim.

(* ---------------------------------------------------------------------- *)
(* 1. The walk.                                                            *)
(* ---------------------------------------------------------------------- *)
Section Walk.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Hypothesis Hsq : sqrtf_spec.
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.

  (* the two-store effect *)
  Definition push2 (m m' : mem) : Prop :=
    exists x z m1, Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1
      /\ Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m'.

  Lemma pure_or : forall (e : env) le m s t le' m' out,
    exec_stmt function_entry2 G e le m s t le' m' out -> CollWalk.pure s = true -> m' = m.
  Proof. intros e le m s t le' m' out H Hp. exact (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H Hp). Qed.

  (* t = sqrtf(...): memory unchanged (TRUST 4.1) *)
  Lemma call_sq : forall le m tmp ty args t le' m' out,
    exec_stmt function_entry2 G empty_env le m (Scall (Some tmp) (Evar OH._sqrtf ty) args) t le' m' out ->
    access_mode ty = By_reference ->
    m' = m /\ out = Out_normal.
  Proof.
    intros le m tmp ty args t le' m' out H Ha.
    apply RA.call_inv in H as (tya & tyr & cc & vf & vargs & fd & vres & _ & Evf & _ & Hff & _ & Hcall & _ & ->).
    destruct (CollWalk.evf G m le OH._sqrtf _ vf Evf Ha) as (bf & Hs & ->).
    change OH._sqrtf with math_util._sqrtf in Hs.
    rewrite (MtxfBody.sqrtf_memid lp H12 Hsq bf fd m vargs t m' vres Hs Hff Hcall).
    split; reflexivity.
  Qed.

  (* gMarioStates[0].pos[k] = <float expr>; *)
  Lemma asg_pos : forall le m k a t le' m' out, 0 <= k < 3 ->
    exec_stmt function_entry2 G empty_env le m
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd
         (Evar OH._gMarioStates (tarray (Tstruct OH._MarioState noattr) 0))
         (Econst_int (Int.repr 0) tint) (tptr (Tstruct OH._MarioState noattr)))
         (Tstruct OH._MarioState noattr)) OH._pos (tarray tfloat 3))
         (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat) a) t le' m' out -> typeof a = tfloat ->
    out = Out_normal /\ exists x, Mem.store Mfloat32 m bm (60 + 4 * k) (Vsingle x) = Some m'.
  Proof.
    intros le m k a t le' m' out Hk H Ht.
    apply RA.assign_inv in H as (b & o & bf & v2 & v & Hlv & _ & Hc & Has & _ & ->).
    split; [ reflexivity | ].
    apply (PlatformWalk.lv_mpos G (PlatformKeep.plat_cenv lp H12) empty_env m le k b o bf (PTree.gempty _ _)) in Hlv
      as (Hs & -> & ->).
    change PD._gMarioStates with level_update._gMarioStates in Hs. rewrite Hbm_sym in Hs. injection Hs as <-.
    cbn [typeof] in Hc. rewrite Ht in Hc.
    destruct (PlatformWalk.cast_ff_id v2 v m Hc) as (f & -> & ->).
    exists f.
    pose proof (RA.store_by_value G tfloat m bm _ Full (Vsingle f) m' Mfloat32 eq_refl eq_refl Has) as S.
    rewrite (PlatformWalk.mpos_ofs G k Hk) in S. exact S.
  Qed.

  Lemma dm_push : (prog_defmap OH.prog) ! OH._cur_obj_push_mario_away
                  = Some (Gfun (Internal OH.f_cur_obj_push_mario_away)).
  Proof. vm_compute. reflexivity. Qed.

  (* cur_obj_push_mario_away(r): nothing, or the two float stores *)
  Lemma push_eff : forall m vargs t m' vr,
    eval_funcall function_entry2 G m (Internal OH.f_cur_obj_push_mario_away) vargs t m' vr ->
    m' = m \/ push2 m m'.
  Proof.
    intros m vargs t m' vr Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & H).
    unfold OH.f_cur_obj_push_mario_away in H; cbn [fn_body] in H.
    apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H) | (H1 & _)];
      [ | left; exact (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) ].
    pose proof (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) as E. subst m1. clear H1.
    apply RA.seq_inv in H as [(t3 & le3 & m3 & t4 & H1 & H) | (H1 & _)];
      [ | left; exact (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) ].
    pose proof (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) as E. subst m3. clear H1.
    apply RA.seq_inv in H as [(t5 & le5 & m5 & t6 & H1 & H) | (H1 & Hn)].
    2: { exfalso. apply RA.seq_inv in H1 as [(t7 & le7 & m7 & t8 & _ & H2) | (H2 & Hn2)].
         - apply RA.set_inv in H2 as (_ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn2 (proj2 (call_sq _ _ _ _ _ _ _ _ _ H2 eq_refl))). }
    assert (E : m5 = m).
    { apply RA.seq_inv in H1 as [(t7 & le7 & m7 & t8 & H2 & H3) | (H2 & Hn2)].
      - apply RA.set_inv in H3 as (_ & _ & _ & -> & _). exact (proj1 (call_sq _ _ _ _ _ _ _ _ _ H2 eq_refl)).
      - exfalso. exact (Hn2 (proj2 (call_sq _ _ _ _ _ _ _ _ _ H2 eq_refl))). }
    subst m5. clear H1.
    apply RA.if_inv in H as (vc & c & _ & _ & H). destruct c; cbv iota in H.
    2: { apply RA.skip_inv in H as (-> & _). left. reflexivity. }
    right.
    apply RA.seq_inv in H as [(t7 & le7 & m7 & t8 & H1 & H2) | (H1 & Hn)].
    2: { exfalso. apply RA.seq_inv in H1 as [(t9 & le9 & m9 & t10 & _ & H3) | (H3 & Hn3)].
         - exact (Hn (proj1 (asg_pos _ _ 0 _ _ _ _ _ ltac:(lia) H3 eq_refl))).
         - apply RA.set_inv in H3 as (_ & _ & _ & _ & E). exact (Hn3 E). }
    apply RA.seq_inv in H1 as [(t9 & le9 & m9 & t10 & H3 & H4) | (H3 & Hn3)].
    2: { exfalso. apply RA.set_inv in H3 as (_ & _ & _ & _ & E). exact (Hn3 E). }
    apply RA.set_inv in H3 as (_ & _ & _ & -> & _).
    destruct (asg_pos _ _ 0 _ _ _ _ _ ltac:(lia) H4 eq_refl) as (_ & x & S1).
    apply RA.seq_inv in H2 as [(t11 & le11 & m11 & t12 & H5 & H6) | (H5 & Hn5)].
    2: { exfalso. apply RA.set_inv in H5 as (_ & _ & _ & _ & E). exact (Hn5 E). }
    apply RA.set_inv in H5 as (_ & _ & _ & -> & _).
    destruct (asg_pos _ _ 2 _ _ _ _ _ ltac:(lia) H6 eq_refl) as (_ & z & S2).
    exists x, z, m7. split; [ exact S1 | exact S2 ].
  Qed.

  Lemma dm_pole : (prog_defmap BA.prog) ! BA._bhv_pole_base_loop
                  = Some (Gfun (Internal BA.f_bhv_pole_base_loop)).
  Proof. vm_compute. reflexivity. Qed.

  (* bhv_pole_base_loop(): nothing, or the push's two float stores *)
  Theorem pole_eff : forall m vargs t m' vr,
    eval_funcall function_entry2 G m (Internal BA.f_bhv_pole_base_loop) vargs t m' vr ->
    m' = m \/ push2 m m'.
  Proof.
    intros m vargs t m' vr Hev.
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & _ & H).
    unfold BA.f_bhv_pole_base_loop in H; cbn [fn_body] in H.
    apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H) | (H1 & _)];
      [ | left; exact (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) ].
    pose proof (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) as E. subst m1. clear H1.
    apply RA.if_inv in H as (vc & c & _ & _ & H). destruct c; cbv iota in H.
    2: { apply RA.skip_inv in H as (-> & _). left. reflexivity. }
    apply RA.seq_inv in H as [(t3 & le3 & m3 & t4 & H1 & H) | (H1 & _)];
      [ | left; exact (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) ].
    pose proof (pure_or _ _ _ _ _ _ _ _ H1 eq_refl) as E. subst m3. clear H1.
    apply RA.if_inv in H as (vc2 & c2 & _ & _ & H). destruct c2; cbv iota in H.
    2: { apply RA.skip_inv in H as (-> & _). left. reflexivity. }
    apply RA.call_inv in H as (tya & tyr & cc & vf & va & fd & vres & _ & Evf & _ & Hff & _ & Hcall & _ & _).
    destruct (CollWalk.evf G m le3 _ _ vf Evf eq_refl) as (bf & Hs & ->).
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_push bf fd Hs Hff) in Hcall.
    exact (push_eff _ _ _ _ _ Hcall).
  Qed.
End Walk.

(* ---------------------------------------------------------------------- *)
(* 2. A binary32 store into Mario's pos[0] / pos[2] keeps Pobjc.          *)
(* ---------------------------------------------------------------------- *)
Section Keep.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc oc0 SafeB).

  Lemma st_loads : forall g z x g1, (z = 60 \/ z = 68) -> Mem.store Mfloat32 g bm z (Vsingle x) = Some g1 ->
    (forall ch b o, b <> bm -> Mem.load ch g1 b o = Mem.load ch g b o)
    /\ (forall ch o, PlatformEff.bmw ch o -> Mem.load ch g1 bm o = Mem.load ch g bm o).
  Proof.
    intros g z x g1 Hz St. split.
    - intros ch b o Nb. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact Nb.
    - intros ch o Hw. apply (Mem.load_store_other _ _ _ _ _ _ St). right. unfold PlatformEff.bmw in Hw.
      destruct Hw as [Hw | [Hw | (-> & ->)]]; cbn [size_chunk] in *; lia.
  Qed.

  Lemma sym_not_bm : forall id b, Genv.find_symbol G id = Some b -> id <> level_update._gMarioStates -> b <> bm.
  Proof. intros id b Hs Ne ->. exact (Genv.global_addresses_distinct G Ne Hs Hbm_sym eq_refl). Qed.

  Theorem pos_store_core : forall g z x g1, (z = 60 \/ z = 68) ->
    Mem.store Mfloat32 g bm z (Vsingle x) = Some g1 -> Pobjl g -> Pobjl g1.
  Proof.
    intros g z x g1 Hz St (Ok & Hphi & HD & Hst & _ & How).
    destruct (st_loads g z x g1 Hz St) as (LO & LM).
    destruct (ClearKeep.Hsp lp H12 bm Hbm_sym bc oc0 Hbc_sym Hoc0) as (init & Hspawn).
    pose proof (spawn_Hbc_bm lp init bm bc oc0 Hspawn) as Hbc_bm.
    assert (Hval : forall b, Mem.valid_block g b -> Mem.valid_block g1 b)
      by (intros b Hb; exact (Mem.store_valid_block_1 _ _ _ _ _ _ St b Hb)).
    assert (Ok1 : mem_ok_lp bm MWF g1).
    { destruct Ok as (Hv & Hs & HM).
      split; [ exact (Hval _ Hv) | split ].
      - intros v Hl. apply Hs. rewrite <- Hl. symmetry. apply LM. left. cbn. lia.
      - apply (MWF_real_transfer lp bm bc oc0 SafeB Hbc_bm g g1); [ exact Hval | | | | | exact HM ].
        + pose proof HM as (_ & R1 & _). intros v Hl. apply R1. rewrite <- Hl. symmetry. apply LM. left. cbn. lia.
        + intros ch b ofs v Hrow Hl. rewrite <- Hl. symmetry.
          destruct Hrow as [ (-> & Hc') | Hrow ].
          * apply LM. unfold PlatformEff.bmw. unfold bm_row_cell in Hc'.
            destruct Hc' as [(_ & Hc') | [(Hc' & _) | (Hc' & _)]]; [ left; lia | right; left; lia | right; left; lia ].
          * apply LO.
            destruct Hrow as [ -> | [ Hs' | [ Hs' | [ Hs' | [ (gid & Hk & Hs') | Hs' ] ] ] ] ].
            -- exact Hbc_bm.
            -- exact (sym_not_bm _ _ Hs' ltac:(vm_compute; discriminate)).
            -- exact (sym_not_bm _ _ Hs' ltac:(vm_compute; discriminate)).
            -- exact (sym_not_bm _ _ Hs' ltac:(vm_compute; discriminate)).
            -- exact (sym_not_bm _ _ Hs' (proj1 (PlatformKeep.kt_ne gid Hk))).
            -- exact (sym_not_bm _ _ Hs' ltac:(vm_compute; discriminate)).
        + intros b ofs b' o' Sb Hld.
          pose proof HM as (_ & _ & _ & _ & _ & _ & _ & R7 & _).
          cbn in Hld.
          destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St Hld) as [ (Evv & _) | Hdis ].
          * discriminate Evv.
          * apply (R7 b ofs b' o' Sb). cbn.
            rewrite <- Hld. symmetry. eapply Mem.load_store_other; [ exact St | exact Hdis ].
        + apply (maud_w_store_np _ _ _ _ _ _ _ St). intros bb oo E. discriminate E. }
    assert (Hphi1 : phiw lp bm g1).
    { pose proof Hphi as (_ & _ & _ & Hf & _).
      pose proof Hf as (Hgn & (d & FWF) & FD).
      pose proof (ff_Lo _ _ _ _ FWF) as Lmo. unfold FFW_OBJ in Lmo.
      assert (Bmb : bm <> fw_bo d) by exact (not_eq_sym (ff_D1 _ _ _ _ FWF)).
      assert (NB : Ple (Mem.nextblock g) (Mem.nextblock g1))
        by (rewrite (Mem.nextblock_store _ _ _ _ _ _ St); apply Ple_refl).
      assert (PM : forall b o k p, Plt b (Mem.nextblock g) -> Mem.perm g b o k p -> Mem.perm g1 b o k p)
        by (intros b o k p _ Hp; exact (Mem.perm_store_1 _ _ _ _ _ _ St _ _ _ _ Hp)).
      assert (CL : forall gp0, closed_by gp0 g -> gp0 (fw_bo d) <> None ->
                (forall id0 b, Genv.find_symbol G id0 = Some b -> gp0 b <> None) ->
                exists gp', (forall b, gp0 b <> None -> gp' b <> None) /\ closed_by gp' g1).
      { intros gp0 HC0 _ HS0. exists gp0. split; [ intros b H; exact H | ].
        refine (store_mapped_closed gp0 g Mfloat32 bm z (Vsingle x) g1 HC0
                  (ClearKeep.flat_bg gp0 g bm HC0 (HS0 _ _ Hbm_sym)) _ St).
        constructor. }
      refine (k_all_w lp bm [] (fun _ H => match H with end) (fun _ H => match H with end) g g1 (fw_bo d) (fw_oo d)
                Lmo NB PM _ (fun ch o H => LM ch o (bmk_bmw ch o H)) Hbm_sym
                (fun H => match H with ex_intro _ _ (conj Hin _) => match Hin with end end) Bmb
                (fun b H => match H with ex_intro _ _ (conj Hin _) => match Hin with end end) CL _ Hphi
                (phiw_surf_apart lp bm _ g Hphi)).
      - intros ch' b z' _ Nb _. exact (LO _ _ _ Nb).
      - intros bt0 ot0 k0 _ _ _ (f & Rf & L64) _ _. exists f. split; [ exact Rf | ].
        rewrite (LO _ _ _ (not_eq_sym Bmb)). exact L64. }
    split; [ exact Ok1 | split; [ exact Hphi1 | split; [ | split; [ | split ] ] ] ].
    - pose proof Ok as (_ & _ & HM). pose proof HM as (_ & _ & R2 & _).
      rewrite <- HD. unfold a_down_real. rewrite (LM Mptr 156) by (right; left; lia).
      destruct (Mem.load Mptr g bm 156) as [v' |] eqn:E; [ | reflexivity ].
      destruct v'; try reflexivity.
      destruct (R2 _ _ eq_refl) as (-> & _).
      rewrite (LO _ _ _ Hbc_bm). reflexivity.
    - refine (ClearKeep.ps_map lp _ _ Hst _). clear Hst. intros Hst bp v' Hbp Hl0.
      rewrite (LO _ _ _ (sym_not_bm _ _ Hbp ltac:(vm_compute; discriminate))) in Hl0.
      destruct (Hst bp v' Hbp Hl0) as [Hz0 | (pb & po & -> & Hpb & Hk & Hal)]; [ left; exact Hz0 | right ].
      exists pb, po. split; [ reflexivity | split; [ exact Hpb | split; [ | exact Hal ] ] ].
      intros k Hk0. cbn [Mem.loadv] in *.
      rewrite (LO _ _ _ (sym_not_bm _ _ Hpb ltac:(vm_compute; discriminate))). exact (Hk k Hk0).
    - exact (phiw_surf_apart lp bm _ g1 Hphi1).
    - apply (PollKeep.obj_w_unch g g1 G bm); [ | | | | exact How ].
      + intros id b Hin Hs ch z'. apply LO. intros ->.
        assert (Ei : id = level_update._gMarioStates) by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hbm_sym ]).
        subst id. unfold PollKeep.ow_ids in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [E | Hin]; [ vm_compute in E; discriminate E | ]). exact Hin.
      + intros b Hb ch z'. apply LO. intros ->.
        pose proof (Genv.genv_symb_range _ _ Hbm_sym) as R. unfold Plt, Ple in *. lia.
      + intros z' Hz'. apply LM.
        assert (Ez : z' + 4 <= 60 \/ 72 <= z')
          by (destruct Hz' as [-> | Hz']; [ unfold MARIOOBJ_OFF; lia | cbn [In] in Hz'; lia ]).
        destruct Ez as [Ez | Ez]; [ left; cbn [size_chunk]; exact Ez | right; left; exact Ez ].
      + intros s b Hin Hs ch z'. apply LO. intros ->.
        assert (Ei : s = level_update._gMarioStates) by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hbm_sym ]).
        subst s. refine (PollKeep.not_in_of_existsb _ _ _ Hin). vm_compute. reflexivity.
  Qed.

  Theorem push2_keep : forall g g1, push2 bm g g1 -> Pobjl g -> Pobjl g1.
  Proof.
    intros g g1 (x & z & gm & S1 & S2) HP.
    exact (pos_store_core gm 68 z g1 (or_intror eq_refl) S2 (pos_store_core g 60 x gm (or_introl eq_refl) S1 HP)).
  Qed.
End Keep.
