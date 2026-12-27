(* ======================================================================= *)
(* ChildRun.v -- the script command 28 (SPAWN_CHILD) cut at its two calls:   *)
(* spawn_object_at_origin, then obj_copy_pos_and_angle, then the cursor's    *)
(* store.  ObjChild.child_real's inversion without its spawn facts, so that  *)
(* ScriptHold can give each call to the table walk (SpawnHold.tof_sem).      *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs Events Errors.
From SM64.Generated Require object_helpers behavior_script.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjGeo ObjOrigin ObjCopy ObjChild.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module RA := RenderAnim.
Module OH := SM64.Generated.object_helpers.
Module BS := SM64.Generated.behavior_script.

Section LINKED.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Theorem child_split : forall bc go,
    Genv.find_symbol G BS._gCurBhvCommand = Some bc -> Genv.find_symbol G BS._gCurrentObject = Some go ->
    forall m cs co bs vgo t m' vr,
    Mem.load Mint32 m bc 0 = Some (Vptr cs co) -> Mem.load Mint32 m go 0 = Some vgo ->
    Mem.loadv Mint32 m (Vptr cs (Ptrofs.add co (Ptrofs.repr 8))) = Some (Vptr bs Ptrofs.zero) ->
    eval_funcall function_entry2 G m (Internal BS.f_bhv_cmd_spawn_child) [] t m' vr ->
    exists b1 f1 w2 w3 t1 ms vk, Genv.find_symbol G OH._spawn_object_at_origin = Some b1 /\ Genv.find_funct G (Vptr b1 Ptrofs.zero) = Some f1
      /\ eval_funcall function_entry2 G m f1 [vgo; w2; w3; Vptr bs Ptrofs.zero] t1 ms vk
      /\ exists b2 f2 x t2 m7 r2, Genv.find_symbol G OH._obj_copy_pos_and_angle = Some b2 /\ Genv.find_funct G (Vptr b2 Ptrofs.zero) = Some f2
        /\ eval_funcall function_entry2 G ms f2 [vk; x] t2 m7 r2
        /\ (Mem.load Mint32 m7 bc 0 = Some (Vptr cs co) ->
              vr = Vint (Int.repr 0) /\ Mem.store Mint32 m7 bc 0 (Vptr cs (Ptrofs.add co (Ptrofs.repr 12))) = Some m').
  Proof.
    intros bc go Hbc Hgc m cs co bs vgo t m' vr Hc0 Hcu Hw8 H.
    destruct (fcall_inv0 G BS.f_bhv_cmd_spawn_child m _ t m' vr eq_refl H) as (le & le' & out & Hbd & Hx & Hov).
    rewrite SCB_eq in Hx.
    (* model *)
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)];
      [ | destruct (so_mem _ _ _ _ _ _ _ _ _ X1 eq_refl) as (_ & E); contradiction ].
    destruct (so_mem _ _ _ _ _ _ _ _ _ X1 eq_refl) as (-> & _).
    (* behavior *)
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)];
      [ | destruct (so_mem _ _ _ _ _ _ _ _ _ X3 eq_refl) as (_ & E); contradiction ].
    unfold P2 in X3.
    apply RA.seq_inv in X3 as [(ta & lea & ma & tb & A1 & A2) | (A1 & Hne)];
      [ | apply RA.set_inv in A1 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in A1 as (v5 & E5 & -> & -> & _).
    destruct (RA.ev_gvar G empty_env m le1 _ (tptr tuint) v5 Mint32 (PTree.gempty _ _) eq_refl E5) as (b5 & Hb5 & Hl5).
    rewrite Hbc in Hb5. injection Hb5 as <-. cbn [Mem.loadv] in Hl5. rewrite Ptrofs.unsigned_zero, Hc0 in Hl5.
    injection Hl5 as <-. clear E5.
    apply RA.seq_inv in A2 as [(tc & lec & mc & td & A3 & A4) | (A3 & Hne)];
      [ | apply RA.set_inv in A3 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in A3 as (v6 & E6 & -> & -> & _).
    pose proof (ld_idx G _ m BS._t'5 2 cs co v6 (PTree.gss _ _ _) E6) as L6.
    assert (E8 : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 2)) = Ptrofs.repr 8) by reflexivity.
    rewrite E8, Hw8 in L6. injection L6 as <-. clear E6.
    apply RA.set_inv in A4 as (vb & Eb & -> & -> & _).
    inv Eb; [ | match goal with Hq : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hq end ].
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _, Hcs : sem_cast _ _ _ _ = Some _ |- _ =>
      apply RA.ev_temp in Ht; rewrite PTree.gss in Ht; injection Ht as <-;
      cbn [typeof] in Hcs; assert (Ecs : sem_cast (Vptr bs Ptrofs.zero) tuint (tptr tvoid) m = Some (Vptr bs Ptrofs.zero)) by reflexivity;
      rewrite Ecs in Hcs; injection Hcs as <- end.
    set (le4 := PTree.set BS._behavior (Vptr bs Ptrofs.zero) _) in X4.
    assert (Hbh : le4 ! BS._behavior = Some (Vptr bs Ptrofs.zero)) by (unfold le4; apply PTree.gss).
    clearbody le4.
    (* child = spawn_object_at_origin(gCurrentObject, 0, model, behavior) *)
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)];
      [ | exfalso; apply Hne; exact (nb_normal _ _ _ _ _ _ _ _ _ X5 eq_refl) ].
    unfold P3 in X5.
    apply RA.seq_inv in X5 as [(te & lee & me & tf & A5 & A6) | (A5 & Hne)];
      [ | exfalso; apply Hne; exact (nb_normal _ _ _ _ _ _ _ _ _ A5 eq_refl) ].
    apply RA.seq_inv in A5 as [(tg & leg & mg & th & A7 & A8) | (A7 & Hne)];
      [ | apply RA.set_inv in A7 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in A7 as (v4 & E4 & -> & -> & _).
    destruct (RA.ev_gvar G empty_env _ _ _ (tptr OTB) v4 Mint32 (PTree.gempty _ _) eq_refl E4) as (b4 & Hb4 & Hl4).
    rewrite Hgc in Hb4. injection Hb4 as <-. cbn [Mem.loadv] in Hl4. rewrite Ptrofs.unsigned_zero, Hcu in Hl4.
    injection Hl4 as <-. clear E4.
    unfold SPC in A8.
    apply RA.call_inv in A8 as (tyargs & tyres & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcl & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    match type of Evf with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
      destruct (RA.ev_fun G empty_env _ _ _ ty vf (PTree.gempty _ _) eq_refl Evf) as (bf & Hsf & ->) end.
    destruct (exl4f _ _ _ _ _ _ _ _ _ _ Eal)
      as (t1' & t2' & t3' & t4' & u1 & u2 & u3 & u4 & w1 & w2 & w3 & w4 & Ety & -> & Eu1 & Cu1 & _ & _ & _ & _ & Eu4 & Cu4).
    injection Ety as <- <- <- <-.
    apply RA.ev_temp in Eu4. rewrite PTree.gso in Eu4 by RA.neq. rewrite Hbh in Eu4. injection Eu4 as <-.
    cbn [typeof] in Cu4. apply RA.cast_ptr_id in Cu4. subst w4.
    apply RA.ev_temp in Eu1. rewrite PTree.gss in Eu1. injection Eu1 as <-.
    cbn [typeof] in Cu1. apply RA.cast_ptr_id in Cu1. subst w1.
    exists bf, fd, w2, w3. do 3 eexists. split; [ exact Hsf | split; [ exact Hff | split; [ exact Hcl | ] ] ].
    apply RA.set_inv in A6 as (v & Hv & -> & -> & _).
    apply RA.ev_temp in Hv. cbn [set_opttemp] in Hv. rewrite PTree.gss in Hv. injection Hv as <-.
    set (le6 := PTree.set BS._child (vres) _) in X6.
    assert (Hch : le6 ! BS._child = Some (vres)) by (unfold le6; apply PTree.gss).
    clearbody le6.
    apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Hne)];
      [ | exfalso; apply Hne; exact (nb_normal _ _ _ _ _ _ _ _ _ X7 eq_refl) ].
    unfold P4 in X7.
    apply RA.seq_inv in X7 as [(ti & lei & mi & tj & A9 & A10) | (A9 & Hne)];
      [ | apply RA.set_inv in A9 as (_ & _ & _ & _ & E'); contradiction ].
    apply RA.set_inv in A9 as (v3 & _ & -> & -> & _).
    unfold CPC in A10.
    apply RA.call_inv in A10 as (tyargs2 & tyres2 & cc2 & vf2 & vargs2 & fd2 & vres2 & Hcf2 & Evf2 & Eal2 & Hff2 & _ & Hcl2 & -> & _).
    cbn in Hcf2. injection Hcf2 as <- <- <-.
    match type of Evf2 with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
      destruct (RA.ev_fun G empty_env _ _ _ ty vf2 (PTree.gempty _ _) eq_refl Evf2) as (bf2 & Hsf2 & ->) end.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal2) as (ta1 & tb1 & y1 & y2 & z1 & z2 & Ea2 & -> & Ey1 & Cy1 & _ & _).
    injection Ea2 as <- <-.
    apply RA.ev_temp in Ey1. rewrite PTree.gso in Ey1 by RA.neq. rewrite Hch in Ey1. injection Ey1 as <-.
    cbn [typeof] in Cy1. apply RA.cast_ptr_id in Cy1. subst z1.
    exists bf2, fd2, z2. do 3 eexists. split; [ exact Hsf2 | split; [ exact Hff2 | split; [ exact Hcl2 | ] ] ]. intros Lc7.
    apply RA.seq_inv in X8 as [(t9 & le9 & m9 & t10 & X9 & X10) | (X9 & Hne)];
      [ | exfalso; apply Hne; exact (nb_normal _ _ _ _ _ _ _ _ _ X9 eq_refl) ].
    unfold P5 in X9.
    apply RA.seq_inv in X9 as [(tk & lek & mk & tl & A11 & A12) | (A11 & Hne)];
      [ | apply RA.set_inv in A11 as (_ & _ & _ & _ & E'); contradiction ].
    apply RA.set_inv in A11 as (v2 & E2 & -> & -> & _).
    destruct (RA.ev_gvar G empty_env m7 _ _ (tptr tuint) v2 Mint32 (PTree.gempty _ _) eq_refl E2) as (b2 & Hb2 & Hl2).
    rewrite Hbc in Hb2. injection Hb2 as <-. cbn [Mem.loadv] in Hl2. rewrite Ptrofs.unsigned_zero, Lc7 in Hl2.
    injection Hl2 as <-. clear E2.
    apply RA.assign_inv in A12 as (b' & o' & bf' & vv2 & vv & Hlv & Evv & Hcv & Has & -> & _).
    apply (RA.lv_gvar G empty_env m7) in Hlv as (Hb' & -> & ->); [ | apply PTree.gempty ].
    rewrite Hbc in Hb'. injection Hb' as <-.
    pose proof (RA.store_by_value _ (tptr tuint) _ _ _ _ _ _ Mint32 eq_refl eq_refl Has) as Hs.
    rewrite Ptrofs.unsigned_zero in Hs.
    apply RA.ev_binop in Evv as (x1 & x2 & Y1 & Y2 & Y3).
    apply RA.ev_temp in Y1. rewrite PTree.gss in Y1. injection Y1 as <-.
    apply RA.ev_const in Y2. subst x2. cbn [typeof] in Y3, Hcv.
    assert (E3 : sem_binary_operation G Oadd (Vptr cs co) (tptr tuint) (Vint (Int.repr 3)) tint m7
                 = Some (Vptr cs (Ptrofs.add co (Ptrofs.repr 12)))) by reflexivity.
    rewrite E3 in Y3. injection Y3 as <-. apply RA.cast_ptr_id in Hcv. subst vv.
    (* return 0 *)
    unfold RET0 in X10. apply RA.ret_inv in X10 as (-> & v9 & Ev9 & ->).
    apply RA.ev_const in Ev9. subst v9.
    cbn [outcome_result_value fn_return BS.f_bhv_cmd_spawn_child typeof] in Hov. destruct Hov as (_ & Hov).
    cbn in Hov. injection Hov as <-.
    split; [ reflexivity | exact Hs ].
  Qed.
End LINKED.
