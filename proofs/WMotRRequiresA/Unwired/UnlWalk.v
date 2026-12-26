(* ======================================================================= *)
(* UnlWalk.v -- the end-of-frame unload, walked with a cursor.               *)
(* UnloadLoop.inlist_ok and UnloadKeep.unload_outer keep one invariant and   *)
(* do not say that every inactive slot leaves.  Here:                        *)
(*   inlist_all      after unload_deactivated_objects_in_list every slot     *)
(*                   left in the ring passed the active test                 *)
(*   unload_outer_n  the invariant may name how many lists are done, and the *)
(*                   last store is gTimeStopState &= ~1                      *)
(* The two walks are those files' proofs with the cursor added.              *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs Events Errors.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc UnloadLoop.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module RA := RenderAnim.
Module OLP := SM64.Generated.object_list_processor.

Section INL.
  Variable ge : genv.
  Hypothesis Hco : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables pool la gco : block.
  Hypothesis Hpl : pool <> la.
  Hypothesis Hgco : Genv.find_symbol ge OLP._gCurrentObject = Some gco.
  Variable i : nat.
  Hypothesis Hi : (i < NLIST)%nat.
  Notation xs := (exec_stmt function_entry2 ge empty_env).
  Notation HV := (UnloadLoop.HV la i).
  Ltac lk := repeat first [ rewrite PTree.gss | rewrite PTree.gso by neq0 ]; first [ reflexivity | assumption ].
  Variable W : mem -> list (list Z) -> Prop.
  Variable Q : Z -> Prop.
  Hypothesis Wr : forall m rs, W m rs -> rings m pool la = Some rs.
  Hypothesis Wa : forall m rs k a, W m rs -> In k (nth i rs []) ->
    Mem.load Mint16signed m pool (k * OSZ + O_FLAGS) = Some (Vint a) -> Int.eq (Int.and a Int.one) Int.one = true -> Q k.
  Hypothesis Wg : forall m rs k m', W m rs -> In k (nth i rs []) ->
    Mem.store Mint32 m gco 0 (slot_v pool k) = Some m' -> W m' rs.
  Hypothesis Wresp : forall b fd, Genv.find_symbol ge OLP._set_object_respawn_info_bits = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m rs l1 k l2 t m' vr, W m rs -> nth i rs [] = l1 ++ k :: l2 -> inactive pool m k ->
      Mem.load Mint32 m gco 0 = Some (slot_v pool k) ->
      eval_funcall function_entry2 ge m fd [slot_v pool k; Vint (Int.repr 255)] t m' vr ->
      W m' rs /\ Mem.load Mint32 m' gco 0 = Some (slot_v pool k) /\ inactive pool m' k.
  Hypothesis Wunl : forall b fd, Genv.find_symbol ge OLP._unload_object = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    forall m rs l1 k l2 t m' vr, W m rs -> nth i rs [] = l1 ++ k :: l2 -> inactive pool m k ->
      eval_funcall function_entry2 ge m fd [slot_v pool k] t m' vr -> W m' (upd rs i (l1 ++ l2)).
  Definition Dn (m : mem) : Prop := exists rs, W m rs /\ Forall Q (nth i rs []).
  Definition Kin (le : temp_env) (m : mem) : Prop :=
    exists rs l1 l2, W m rs /\ nth i rs [] = l1 ++ l2
      /\ le ! OLP._objList = Some HV /\ le ! OLP._obj = Some (next_of pool HV l2) /\ Forall Q l1.
  Notation fo_onx := (UnloadLoop.fo_onx ge Hco).
  Notation fo_afl := (UnloadLoop.fo_afl ge Hco).
  Notation rd_gco := (UnloadLoop.rd_gco ge gco Hgco).
  Notation call0 := (UnloadLoop.call0 ge).

  Lemma it_in : forall le m t le1 m1 out,
    xs le m (Ssequence (Sifthenelse (Ebinop One (Etempvar OLP._objList ObjLoop.tnode) (Etempvar OLP._obj ObjLoop.tnode) tint) Sskip Sbreak)
                 (match fn_body OLP.f_unload_deactivated_objects_in_list with
                  | Ssequence _ (Ssequence (Sloop (Ssequence _ b) _) _) => b | _ => Sskip end)) t le1 m1 out ->
    Kin le m -> (out = Out_break /\ Dn m1 \/ (out = Out_normal /\ Kin le1 m1)).
  Proof.
    intros le m t le1 m1 out H (rs & l1 & l2 & HW & El & Hol & Hob & FQ).
    apply RA.seq_inv in H as [(t1 & le2 & m2 & t2 & C1 & B) | (C1 & Hn)].
    2: { apply RA.if_inv in C1 as (v & b & Ev & Bv & C1). destruct b.
         - apply RA.skip_inv in C1 as (_ & _ & E). exfalso; exact (Hn E).
         - inv C1. left. split; [ reflexivity | ]. exists rs. split; [ exact HW | ].
           destruct l2 as [| k l2]; [ rewrite El, app_nil_r; exact FQ | exfalso ].
           apply RA.ev_binop in Ev as (x1 & x2 & X1 & X2 & X3).
           apply RA.ev_temp in X1. apply RA.ev_temp in X2. rewrite Hol in X1. rewrite Hob in X2. cbn [next_of] in X2.
           injection X1 as <-. injection X2 as <-. cbn [typeof] in X3. unfold HV, slot_v in X3.
           unfold sem_binary_operation, sem_cmp, cmp_ptr in X3. cbn in X3. unfold Val.cmpu_bool in X3. unfold Archi.ptr64 in X3.
           destruct (eq_block la pool) as [E | _]; [ exact (Hpl (eq_sym E)) | ].
           match type of X3 with context [ if ?c then _ else _ ] => destruct c end; cbn in X3; [ | discriminate X3 ].
           injection X3 as <-. cbn in Bv. discriminate Bv. }
    apply RA.if_inv in C1 as (v & b & Ev & Bv & C1).
    destruct b; [ | inv C1 ].
    apply RA.skip_inv in C1 as (-> & -> & _).
    destruct l2 as [| k l2].
    { exfalso. apply RA.ev_binop in Ev as (x1 & x2 & X1 & X2 & X3).
      apply RA.ev_temp in X1. apply RA.ev_temp in X2. rewrite Hol in X1. rewrite Hob in X2. cbn [next_of] in X2.
      injection X1 as <-. injection X2 as <-. cbn [typeof] in X3.
      apply ObjLoop.cmp_self in X3. subst v. cbn in Bv. discriminate Bv. }
    pose proof (proj2 (proj1 (rings_iff pool m la rs Hpl) (Wr _ _ HW)) i Hi) as (_ & Hc & _).
    rewrite El in Hc. destruct (chain_mid _ _ _ _ _ _ _ Hc) as (Hk & _).
    assert (Hin : In k (nth i rs [])) by (rewrite El; apply in_or_app; right; left; reflexivity).
    cbn [fn_body OLP.f_unload_deactivated_objects_in_list] in B.
    (* gCurrentObject = obj *)
    apply RA.seq_inv in B as [(t3 & le3 & m3 & t4 & B1 & B2) | (B1 & Hn)]; [ | kill_sq0 B1 Hn ].
    apply RA.assign_inv in B1 as (b0 & o0 & bf0 & v2 & v0 & Lv & Ev2 & Hc0 & As & -> & _).
    destruct (RA.lv_gvar ge empty_env m le _ _ _ _ _ (PTree.gempty _ _) Lv) as (Hs0 & -> & ->).
    rewrite Hgco in Hs0. injection Hs0 as <-.
    apply RA.ev_cast in Ev2 as (w & Ew & C). apply RA.ev_temp in Ew. rewrite Hob in Ew. injection Ew as <-.
    cbn [typeof] in C. apply RA.cast_ptr_id in C. subst v2.
    cbn [typeof] in Hc0. apply RA.cast_ptr_id in Hc0. subst v0.
    pose proof (RA.store_by_value ge (tptr (Tstruct OLP._Object noattr)) m gco Ptrofs.zero Full _ m3 Mint32 eq_refl eq_refl As) as St.
    rewrite Ptrofs.unsigned_zero in St.
    pose proof (Wg _ _ _ _ HW Hin St) as HW3.
    assert (Lg : Mem.load Mint32 m3 gco 0 = Some (slot_v pool k))
      by (rewrite (Mem.load_store_same _ _ _ _ _ _ St); reflexivity).
    (* obj = obj->next *)
    apply RA.seq_inv in B2 as [(t5 & le5 & m5 & t6 & B3 & B4) | (B3 & Hn)]; [ | kill_sq0 B3 Hn ].
    apply RA.set_inv in B3 as (nv & Env & -> & -> & _).
    destruct (RA.ev_fld ge empty_env m3 _ OLP._obj OLP._ObjectNode OLP._next ObjLoop.tnode nv Mint32 O_NEXT fo_onx eq_refl Env)
      as (b5 & o5 & Hy & Ln).
    rewrite Hob in Hy. cbn [next_of] in Hy. unfold sv, slot_v in Hy. injection Hy as <- <-.
    cbn [Mem.loadv] in Ln. rewrite slot_fld in Ln by (exact Hk || (unfold O_NEXT, OSZ; lia)).
    pose proof (proj2 (proj1 (rings_iff pool m3 la rs Hpl) (Wr _ _ HW3)) i Hi) as (_ & Hc3 & _).
    rewrite El in Hc3. destruct (chain_mid _ _ _ _ _ _ _ Hc3) as (_ & Ln3).
    unfold ld32 in Ln3. rewrite CM.load_eq, Ln in Ln3. injection Ln3 as ->.
    (* t'1 = gCurrentObject; t'2 = t'1->activeFlags *)
    apply RA.seq_inv in B4 as [(t7 & le7 & m7 & t8 & B5 & B6) | (B5 & Hn)]; [ | kill_sq0 B5 Hn ].
    destruct (rd_gco _ _ _ _ _ _ _ _ Lg B5) as (-> & -> & _).
    apply RA.seq_inv in B6 as [(t9 & le9 & m9 & t10 & B7 & B8) | (B7 & Hn)]; [ | kill_sq0 B7 Hn ].
    apply RA.set_inv in B7 as (fv & Efv & -> & -> & _).
    destruct (RA.ev_fld ge empty_env m3 _ OLP._t'1 OLP._Object OLP._activeFlags tshort fv Mint16signed O_FLAGS fo_afl eq_refl Efv)
      as (b6 & o6 & Hy & Lf).
    rewrite PTree.gss in Hy. unfold slot_v in Hy. injection Hy as <- <-.
    cbn [Mem.loadv] in Lf. rewrite slot_fld in Lf by (exact Hk || (unfold O_FLAGS, OSZ; lia)).
    set (le9 := PTree.set OLP._t'2 fv (PTree.set OLP._t'1 (slot_v pool k) (PTree.set OLP._obj (next_of pool HV l2) le))) in *.
    assert (Kn : Q k -> forall le' m', W m' rs -> le' ! OLP._objList = Some HV -> le' ! OLP._obj = Some (next_of pool HV l2) ->
                   Kin le' m').
    { intros Qk le' m' HW' Ho1 Ho2. exists rs, (l1 ++ [k]), l2. rewrite <- app_assoc. repeat (split; [ assumption | ]). apply Forall_app. split; [ exact FQ | exact (Forall_cons _ Qk (Forall_nil _)) ]. }
    apply RA.if_inv in B8 as (cv & cb & Ecv & Bcv & B8). destruct cb.
    all: pose proof (Mem.load_type _ _ _ _ _ Lf) as Ty;
      apply RA.ev_binop in Ecv as (y1 & y2 & Y1 & Y2 & Y3);
      apply RA.ev_binop in Y1 as (z1 & z2 & Z1 & Z2 & Z3);
      apply RA.ev_temp in Z1; unfold le9 in Z1; rewrite PTree.gss in Z1; injection Z1 as <-;
      apply RA.ev_binop in Z2 as (w1 & w2 & W1 & W2 & W3); apply RA.ev_const in W1; apply RA.ev_const in W2; subst w1 w2;
      assert (Ew : z2 = Vint Int.one) by (vm_compute in W3; injection W3 as <-; reflexivity); subst z2;
      apply RA.ev_binop in Y2 as (q1 & q2 & Q1 & Q2 & Q3); apply RA.ev_const in Q1; apply RA.ev_const in Q2; subst q1 q2;
      assert (Eq : y2 = Vint Int.one) by (vm_compute in Q3; injection Q3 as <-; reflexivity); subst y2;
      destruct fv as [| a | | | |]; try (cbn in Ty; contradiction); try (cbn in Z3; discriminate Z3);
      cbn in Z3; injection Z3 as <-; cbn in Y3; injection Y3 as <-.
    2: { apply RA.skip_inv in B8 as (-> & -> & ->). right. split; [ reflexivity | ].
         apply Kn; [ | exact HW3 | | ]; [ | unfold le9; lk .. ]. apply (Wa m3 rs k a HW3 Hin Lf).
         destruct (Int.eq (Int.and a Int.one) Int.one) eqn:E; [ reflexivity | cbn in Bcv; discriminate Bcv ]. }
    assert (Ina : inactive pool m3 k).
    { exists a. split; [ exact Lf | ].
      destruct (Int.eq (Int.and a Int.one) Int.one) eqn:E; [ cbn in Bcv; discriminate Bcv | reflexivity ]. }
    (* the respawn branch, then the unload *)
    apply RA.seq_inv in B8 as [(u1 & lu1 & mu1 & u2 & R1 & R2) | (R1 & Hn)]; [ | kill_sq0 R1 Hn ].
    assert (RS : exists le' m', W m' rs /\ Mem.load Mint32 m' gco 0 = Some (slot_v pool k) /\ inactive pool m' k
                   /\ lu1 = le' /\ mu1 = m' /\ le' ! OLP._objList = Some HV /\ le' ! OLP._obj = Some (next_of pool HV l2)).
    { apply RA.seq_inv in R1 as [(u3 & lu3 & mu3 & u4 & R3 & R4) | (R3 & Hn)]; [ | kill_sq0 R3 Hn ].
      destruct (rd_gco _ _ _ _ _ _ _ _ Lg R3) as (-> & -> & _).
      apply RA.seq_inv in R4 as [(u5 & lu5 & mu5 & u6 & R5 & R6) | (R5 & Hn)]; [ | kill_sq0 R5 Hn ].
      apply RA.set_inv in R5 as (rv & _ & -> & -> & _).
      apply RA.if_inv in R6 as (dv & db & _ & _ & R6). destruct db.
      - apply RA.seq_inv in R6 as [(u7 & lu7 & mu7 & u8 & R7 & R8) | (R7 & Hn)]; [ | kill_sq0 R7 Hn ].
        destruct (rd_gco _ _ _ _ _ _ _ _ Lg R7) as (-> & -> & _).
        destruct (call0 _ _ _ _ _ _ _ _ _ R8) as (b & fd & va & vr & Hs & Hf & Ea & Ex & -> & _).
        inv Ea. match goal with H2 : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H2 end.
        match goal with H3 : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H3 end.
        repeat match goal with
               | Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in Ht; rewrite PTree.gss in Ht; injection Ht as <-
               | Ht : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply RA.ev_const in Ht; subst
               end.
        repeat match goal with Hq : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hq end.
        match goal with Hq : sem_cast (slot_v pool k) _ _ _ = Some _ |- _ => apply RA.cast_ptr_id in Hq; subst end.
        match goal with Hq : sem_cast (Vint _) _ _ _ = Some _ |- _ => vm_compute in Hq; injection Hq as <- end.
        destruct (Wresp b fd Hs Hf m3 rs l1 k l2 _ _ vr HW3 El Ina Lg Ex) as (HW' & Lg' & Ina').
        do 2 eexists. split; [ exact HW' | split; [ exact Lg' | split; [ exact Ina' | split; [ reflexivity | split; [ reflexivity | ] ] ] ] ].
        unfold le9. split; lk.
      - apply RA.skip_inv in R6 as (-> & -> & _).
        do 2 eexists. split; [ exact HW3 | split; [ exact Lg | split; [ exact Ina | split; [ reflexivity | split; [ reflexivity | ] ] ] ] ].
        unfold le9. split; lk. }
    destruct RS as (le' & m' & HW' & Lg' & Ina' & -> & -> & Ho1 & Ho2).
    apply RA.seq_inv in R2 as [(u3 & lu3 & mu3 & u4 & R3 & R4) | (R3 & Hn)]; [ | kill_sq0 R3 Hn ].
    destruct (rd_gco _ _ _ _ _ _ _ _ Lg' R3) as (-> & -> & _).
    destruct (call0 _ _ _ _ _ _ _ _ _ R4) as (b & fd & va & vr & Hs & Hf & Ea & Ex & -> & ->).
    inv Ea. match goal with H2 : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H2 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
    match goal with Hq : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hq; apply RA.cast_ptr_id in Hq; subst end.
    pose proof (Wunl b fd Hs Hf m' rs l1 k l2 _ _ vr HW' El Ina' Ex) as HW1.
    right. split; [ reflexivity | ].
    assert (Hlen : List.length rs = NLIST) by exact (proj1 (proj1 (rings_iff pool m3 la rs Hpl) (Wr _ _ HW3))).
    exists (upd rs i (l1 ++ l2)), l1, l2. split; [ exact HW1 | split; [ apply upd_nth_eq; rewrite Hlen; exact Hi | ] ].
    split; [ | split; [ | exact FQ ] ]; rewrite PTree.gso by RA.neq; assumption.
  Qed.
  Lemma loop_in : forall le m t le' m' out,
    xs le m (Sloop (Ssequence il_c il_b) Sskip) t le' m' out ->
    Kin le m -> Dn m' /\ out = Out_normal.
  Proof.
    intros le m t le' m' out H.
    remember (Sloop (Ssequence il_c il_b) Sskip) as S eqn:ES.
    remember empty_env as e0 eqn:Ee.
    revert ES Ee. induction H; intros ES Ee HK; try discriminate ES; injection ES as E1 E2; subst.
    - destruct (it_in _ _ _ _ _ _ H HK) as [(-> & HW) | (-> & _)]; inv H0. split; [ exact HW | reflexivity ].
    - apply RA.skip_inv in H1 as (_ & _ & ->). inv H2.
    - destruct (it_in _ _ _ _ _ _ H HK) as [(-> & _) | (-> & HK1)]; [ inv H0 | ].
      apply RA.skip_inv in H1 as (-> & -> & _).
      eapply IHexec_stmt3; eauto.
  Qed.

  (* unload_deactivated_objects_in_list(&gObjectListArray[i]) keeps W *)
  Theorem inlist_all : forall m rs t m' vr, W m rs ->
    eval_funcall function_entry2 ge m (Internal OLP.f_unload_deactivated_objects_in_list) [HV] t m' vr ->
    Dn m'.
  Proof.
    intros m rs t m' vr HW H.
    apply fcall_inv0 in H as (le & le' & out & Hb & Hx & _); [ | reflexivity ].
    cbn [bind_parameter_temps fn_params OLP.f_unload_deactivated_objects_in_list] in Hb. injection Hb as <-.
    rewrite il_shape in Hx.
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)]; [ | kill_sq0 X1 Xn ].
    apply RA.set_inv in X1 as (v1 & Ev1 & -> & -> & _).
    destruct (RA.ev_fld ge empty_env m _ OLP._objList OLP._ObjectNode OLP._next ObjLoop.tnode v1 Mint32 O_NEXT fo_onx eq_refl Ev1)
      as (b1 & o1 & Hy & L1).
    rewrite PTree.gss in Hy. unfold HV in Hy. injection Hy as <- <-.
    cbn [Mem.loadv] in L1.
    rewrite uadd0 in L1 by (unfold hoff, O_NEXT, NODESZ, NLIST in *; rewrite ?maxu32; lia).
    pose proof (proj2 (proj1 (rings_iff pool m la rs Hpl) (Wr _ _ HW)) i Hi) as (Ln & _).
    unfold ld32 in Ln. rewrite CM.load_eq, L1 in Ln. injection Ln as ->.
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)].
    - destruct (loop_in _ _ _ _ _ _ X3) as (HW' & _).
      { exists rs, [], (nth i rs []). split; [ exact HW | split; [ reflexivity | ] ].
        split; [ rewrite PTree.gso by neq0; apply PTree.gss | split; [ apply PTree.gss | apply Forall_nil ] ]. }
      apply RA.ret_inv in X4 as (-> & _). exact HW'.
    - exfalso. apply Xn. refine (proj2 (loop_in _ _ _ _ _ _ X3 _)).
      exists rs, [], (nth i rs []). split; [ exact HW | split; [ reflexivity | ] ].
      split; [ rewrite PTree.gso by neq0; apply PTree.gss | split; [ apply PTree.gss | apply Forall_nil ] ].
  Qed.
End INL.

From SM64.Proofs.WMotRRequiresA Require Import RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import UnloadKeep.
From SM64.Proofs.WMotRRequiresA Require ObjPhase ObjStores.
Module OW := SM64.Proofs.WMotRRequiresA.ObjWorld.
Section OUTER.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Notation dm_udl := UnloadKeep.dm_udl.
  Notation head_ud := (UnloadKeep.head_ud lp).
  Ltac kill_abn :=
    match goal with
    | A : exec_stmt _ _ _ _ _ ?s _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        exfalso; exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ A eq_refl))
    end.
  Section Frame.
      Variable P : nat -> mem -> Prop.
      Hypothesis HPow : forall n m, P n m -> OW.obj_w G bm m.
      Hypothesis Hil : forall n la idx m t m' vr, (n < 10)%nat -> nth n OW.upd_order 0 = Z.of_nat idx -> (idx < 13)%nat ->
        Genv.find_symbol G OLP._gObjectListArray = Some la -> P n m ->
        eval_funcall function_entry2 G m (Internal OLP.f_unload_deactivated_objects_in_list)
          [ObjLoop.head_v la idx] t m' vr -> P (S n) m'.
      Hypothesis Hts : forall n m b c m', P n m -> Genv.find_symbol G OLP._gTimeStopState = Some b ->
        (forall x, Mem.load Mint32 m b 0 = Some (Vint x) -> c = Int.and x (Int.not Int.one)) ->
        Mem.store Mint32 m b 0 (Vint c) = Some m' -> P n m'.
      Variable e : env.
      Hypothesis He1 : e ! OLP._gObjectLists = None.
      Hypothesis He2 : e ! OLP._unload_deactivated_objects_in_list = None.
      Hypothesis He4 : e ! OLP._sObjectListUpdateOrder = None.
      Definition Kud (le : temp_env) (m : mem) : Prop :=
        exists n, P n m /\ le ! OLP._i = Some (Vint (Int.repr (Z.of_nat n))) /\ (n <= 10)%nat.
      Lemma it_ud : forall le m t le1 m1 out,
        exec_stmt function_entry2 G e le m (Ssequence ud_head ud_rest) t le1 m1 out -> Kud le m ->
        (out = Out_break /\ P 10%nat m1 \/ (out = Out_normal /\ Kud le1 m1)).
      Proof.
        intros le m t le1 m1 out H (n & HP & Hi & Hn).
        destruct (HPow n m HP) as (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc).
        destruct (OW.ow_order _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (ob & Hob & Hord).
        apply seq_inv in H as [(t1 & le2 & m2 & t2 & H1 & H2) | (H1 & Hn')].
        2: { destruct (head_ud _ _ _ _ _ _ _ n ob He4 Hob Hord Hi Hn H1) as (-> & _ & [(-> & ->) | (_ & E & _)]);
             [ left; split; [ reflexivity | exact HP ] | exfalso; exact (Hn' E) ]. }
        destruct (head_ud _ _ _ _ _ _ _ n ob He4 Hob Hord Hi Hn H1) as (-> & Hi2 & [(_ & E) | (Hlt & _ & Hli)]);
          [ discriminate E | ].
        destruct (ud_idx n Hlt) as (idx & Eidx & Hidx).
        unfold ud_rest, ud_loop_body, OLP.f_unload_deactivated_objects in H2. cbn [fn_body] in H2.
        apply seq_inv in H2 as [(t3 & le3 & m3 & t4 & H3 & H4) | (H3 & Hn')]; [ | kill_abn ].
        apply seq_inv in H3 as [(t5 & le5 & m5 & t6 & H5 & H6) | (H5 & Hn')]; [ | kill_abn ].
        apply set_inv in H5 as (gv & Egv & -> & -> & _).
        destruct (ev_gvar G e m le2 OLP._gObjectLists ObjLoop.tnode gv Mint32 He1 eq_refl Egv) as (bg & Hbg & Hlg).
        rewrite Hbg in S4. injection S4 as <-.
        cbn [Mem.loadv] in Hlg. rewrite Ptrofs.unsigned_zero, (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ Hc) in Hlg.
        injection Hlg as <-.
        apply call_inv in H6 as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        destruct (ev_fun G e m _ OLP._unload_deactivated_objects_in_list (Tfunction [tptr (Tstruct OLP._ObjectNode noattr)] tint cc_default) vf He2 eq_refl Evf) as (bf & Hs & ->).
        rewrite (ObjLoop.fun_olp lp H12 _ _ dm_udl bf fd Hs Hff) in Hcall.
        destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & v1 & w1 & E1 & -> & Ev1 & C1). injection E1 as <-.
        apply ev_binop in Ev1 as (x1 & x2 & X1 & X2 & X3).
        apply ev_temp in X1. rewrite PTree.gss in X1. injection X1 as <-.
        apply ev_temp in X2. rewrite PTree.gso in X2 by neq. rewrite Hli, Eidx in X2. injection X2 as <-.
        cbn [typeof] in X3.
        assert (E : sem_binary_operation G Oadd (Vptr la Ptrofs.zero) (tptr (Tstruct OLP._ObjectNode noattr)) (Vint (Int.repr (Z.of_nat idx))) tint m
                    = Some (Vptr la (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof G (Tstruct OLP._ObjectNode noattr)))
                                                                      (Ptrofs.of_ints (Int.repr (Z.of_nat idx))))))) by reflexivity.
        rewrite E, (ObjLoop.sz_node lp H12), (ObjLoop.ofs_idx _ Hidx) in X3. injection X3 as <-.
        cbn [typeof] in C1. apply ObjLoop.cast_tnode in C1. subst w1.
        pose proof (Hil n la idx m _ m3 vres Hlt Eidx Hidx S2 HP Hcall) as HP3.
        apply set_inv in H4 as (vi & Evi & -> & -> & ->).
        apply ev_binop in Evi as (z1 & z2 & Z1 & Z2 & Z3).
        apply ev_temp in Z1. cbn [set_opttemp] in Z1. rewrite !PTree.gso in Z1 by neq. rewrite Hi2, Hi in Z1. injection Z1 as <-.
        apply ev_const in Z2. subst z2. cbn [typeof] in Z3.
        assert (E2 : sem_binary_operation G Oadd (Vint (Int.repr (Z.of_nat n))) tint (Vint (Int.repr 1)) tint m3
                    = Some (Vint (Int.add (Int.repr (Z.of_nat n)) (Int.repr 1)))) by reflexivity.
        rewrite E2 in Z3. injection Z3 as <-.
        right; split; [ reflexivity | ].
        exists (S n). split; [ exact HP3 | split; [ rewrite PTree.gss, (ObjLoop.add1 n ltac:(lia)); reflexivity | lia ] ].
      Qed.

      Lemma loop_ud : forall le m t le' m' out,
        exec_stmt function_entry2 G e le m (Sloop (Ssequence ud_head ud_rest) Sskip) t le' m' out ->
        Kud le m -> P 10%nat m' /\ out = Out_normal.
      Proof.
        intros le m t le' m' out H. pose proof it_ud as IT.
        remember (Sloop (Ssequence ud_head ud_rest) Sskip) as S eqn:ES.
        revert ES. induction H; intros ES HK; try discriminate ES; injection ES as E1 E2; subst.
        - destruct (IT _ _ _ _ _ _ H HK) as [(-> & HP1) | (-> & _)]; inv H0. split; [ exact HP1 | reflexivity ].
        - apply skip_inv in H1 as (_ & _ & ->). inv H2.
        - destruct (IT _ _ _ _ _ _ H HK) as [(-> & _) | (-> & HK1)]; [ inv H0 | ].
          apply skip_inv in H1 as (-> & -> & _).
          eapply IHexec_stmt3; eauto.
      Qed.

      (* t'2 = gTimeStopState; gTimeStopState = t'2 & ~1 *)
      Lemma tail_ud : forall le m t le' m' out, P 10%nat m ->
        e ! OLP._gTimeStopState = None ->
        exec_stmt function_entry2 G e le m ud_tail t le' m' out -> P 10%nat m' /\ out = Out_normal.
      Proof.
        intros le m t le' m' out HP He H.
        unfold ud_tail, OLP.f_unload_deactivated_objects in H. cbn [fn_body] in H.
        apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn')]; [ | kill_abn ].
        apply set_inv in H1 as (tv & Etv & -> & -> & _).
        apply assign_inv in H2 as (b & o & bf & v2 & v & Hlv & Ev & Hcast & Has & -> & ->).
        destruct (lv_gvar G e m _ _ _ _ _ _ He Hlv) as (Hs & -> & ->).
        apply ev_binop in Ev as (y1 & y2 & Y1 & Y2 & Y3).
        apply ev_temp in Y1. rewrite PTree.gss in Y1. injection Y1 as <-.
        cbn [typeof] in Y3.
        assert (Hv : exists c, v2 = Vint c /\ forall x, tv = Vint x -> c = Int.and x (Int.not Int.one)).
        { assert (Ey : y2 = Vint (Int.not Int.one)).
          { inversion Y2; subst; [ | match goal with L : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inversion L end ].
            match goal with E1 : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply ev_binop in E1 as (r1 & r2 & R1 & R2 & R3) end.
            apply ev_const in R1. apply ev_const in R2. subst r1 r2.
            match goal with S1 : sem_unary_operation _ ?v _ _ = Some _ |- _ => assert (Ev1 : v = Vint Int.one) by (vm_compute in R3; injection R3 as <-; reflexivity); rewrite Ev1 in S1; cbn in S1; injection S1 as <-; reflexivity end. }
          subst y2. destruct tv; cbn in Y3; try (unfold Archi.ptr64 in Y3; cbn in Y3); try discriminate Y3;
            injection Y3 as <-; eexists; (split; [ reflexivity | ]); intros x E; try discriminate E; injection E as <-; reflexivity. }
        destruct Hv as (c & -> & Cv). cbn [typeof] in Hcast. cbn in Hcast. injection Hcast as <-.
        pose proof (store_by_value G tuint m b Ptrofs.zero Full (Vint c) m' Mint32 eq_refl eq_refl Has) as Hst.
        rewrite Ptrofs.unsigned_zero in Hst.
        refine (conj (Hts _ _ _ _ _ HP Hs _ Hst) eq_refl).
        match type of Etv with eval_expr _ _ ?l ?mm _ _ => destruct (ev_gvar G e mm l OLP._gTimeStopState tuint tv Mint32 He eq_refl Etv) as (bt & Hbt & Ltv) end.
        cbn [Mem.loadv] in Ltv. rewrite Ptrofs.unsigned_zero in Ltv. rewrite Hs in Hbt. injection Hbt as <-.
        intros x L. rewrite Ltv in L. exact (Cv x (f_equal (fun o => match o with Some v => v | None => Vundef end) L)).
      Qed.
  End Frame.

  Ltac envtac := rewrite PTree.gso by neq; apply PTree.gempty.
  Theorem unload_outer_n : forall (P : nat -> mem -> Prop) (FB : block -> Prop),
    (forall n m, P n m -> OW.obj_w G bm m) ->
    (forall n la idx m t m' vr, (n < 10)%nat -> nth n OW.upd_order 0 = Z.of_nat idx -> (idx < 13)%nat ->
      Genv.find_symbol G OLP._gObjectListArray = Some la -> P n m ->
      eval_funcall function_entry2 G m (Internal OLP.f_unload_deactivated_objects_in_list)
        [ObjLoop.head_v la idx] t m' vr -> P (S n) m') ->
    (forall n m b c m', P n m -> Genv.find_symbol G OLP._gTimeStopState = Some b ->
      (forall x, Mem.load Mint32 m b 0 = Some (Vint x) -> c = Int.and x (Int.not Int.one)) ->
      Mem.store Mint32 m b 0 (Vint c) = Some m' -> P n m') ->
    (forall n b m m', FB b -> P n m -> ObjPhase.noref G b m ->
      Mem.unchanged_on (fun b' _ => b' <> b) m m' -> P n m') ->
    (forall n m m1 b, P n m -> Mem.alloc m 0 4 = (m1, b) ->
      FB b /\ ObjPhase.noref G b m /\ ObjPhase.noref G b m1) ->
    forall bf fd m vargs t m' vr, Genv.find_symbol G OLP._unload_deactivated_objects = Some bf ->
      Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> P O m ->
      eval_funcall function_entry2 G m fd vargs t m' vr -> P 10%nat m'.
  Proof.
      intros P FB HPow Hil Hts Hblind Hfresh bf fd m vargs t m' vr Hs Hf HP Hev.
      rewrite (ObjLoop.fun_olp lp H12 _ _ dm_ud bf fd Hs Hf) in Hev.
      remember (Internal OLP.f_unload_deactivated_objects) as fd' eqn:Efd.
      destruct Hev as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
        [ injection Efd as Eff; subst ff | discriminate Efd ].
      destruct Hfe as [_ _ _ Hav Hb].
      cbn [fn_vars OLP.f_unload_deactivated_objects] in Hav.
      inversion Hav as [ | e0 m0 id0 ty0 vs0 m1 b1 m2 e2 Hal Hrest ]; subst.
      inversion Hrest; subst.
      change (sizeof G (tarray tuchar 4)) with 4 in Hal.
      destruct (Hfresh _ _ _ _ HP Hal) as (Hfb & Hn0 & Hn1).
      match type of Hal with Mem.alloc _ 0 4 = (?mx, _) => rename mx into ma end.
      assert (HP1 : P O ma).
      { apply (Hblind _ b1 _ _ Hfb HP Hn0).
        apply (Mem.unchanged_on_implies (fun _ _ => True)); [ | intros; exact I ].
        exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Hal). }
      (* the body keeps P and b1's nrv; the free keeps contents *)
      set (P' := fun n0 m0 => P n0 m0 /\ ObjPhase.nrv G b1 m0).
      assert (HPow' : forall n0 m0, P' n0 m0 -> OW.obj_w G bm m0) by (intros n0 m0 (Hp & _); exact (HPow n0 m0 Hp)).
      assert (Hil' : forall n0 la idx m0 t0 m0' vr0, (n0 < 10)%nat -> nth n0 OW.upd_order 0 = Z.of_nat idx -> (idx < 13)%nat ->
        Genv.find_symbol G OLP._gObjectListArray = Some la -> P' n0 m0 ->
        eval_funcall function_entry2 G m0 (Internal OLP.f_unload_deactivated_objects_in_list)
          [ObjLoop.head_v la idx] t0 m0' vr0 -> P' (S n0) m0').
      { intros n0 la idx m0 t0 m0' vr0 Hn9 Hix Hidx Hla (Hp & Hn) Hc. split.
        - exact (Hil n0 la idx m0 t0 m0' vr0 Hn9 Hix Hidx Hla Hp Hc).
        - apply (ObjPhase.nrv_funcall _ _ _ _ _ _ _ _ Hc); [ | exact Hn ].
          intros g Hcg Hsg. constructor; [ exact (ObjPhase.vok_sym_ptr _ _ _ _ _ _ Hcg Hsg Hla) | constructor ]. }
      assert (Hts' : forall n0 m0 b c m0', P' n0 m0 -> Genv.find_symbol G OLP._gTimeStopState = Some b ->
        (forall x, Mem.load Mint32 m0 b 0 = Some (Vint x) -> c = Int.and x (Int.not Int.one)) ->
        Mem.store Mint32 m0 b 0 (Vint c) = Some m0' -> P' n0 m0').
      { intros n0 m0 b c m0' (Hp & Hv & Hn) Hbt Cv St. split; [ exact (Hts n0 m0 b c m0' Hp Hbt Cv St) | split ].
        - exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Hv).
        - refine (ObjPhase.noref_store_sym _ _ _ _ _ _ _ _ (ex_intro _ _ Hbt) _ St Hn). intros x o E. discriminate E. }
      assert (HQ1 : P' O ma) by exact (conj HP1 (conj (Mem.valid_new_block _ _ _ _ _ Hal) Hn1)).
      rewrite ud_shape in Hx.
      apply seq_inv in Hx as [(t1 & le1 & m3 & t2 & X1 & X2) | (X1 & Xn)]; [ | kill_abn ].
      apply set_inv in X1 as (iv & Eiv & -> & -> & _). apply ev_const in Eiv. subst iv.
      set (e := PTree.set OLP._filler (b1, tarray tuchar 4) empty_env) in *.
      apply seq_inv in X2 as [(t3 & le3 & m4 & t4 & X3 & X4) | (X3 & Xn)].
      2: { exfalso. apply Xn. refine (proj2 (loop_ud P' HPow' Hil' e ltac:(unfold e; envtac) ltac:(unfold e; envtac) ltac:(unfold e; envtac) _ _ _ _ _ _ X3 _)).
           exists 0%nat; split; [ exact HQ1 | split; [ apply PTree.gss | lia ] ]. }
      destruct (loop_ud P' HPow' Hil' e ltac:(unfold e; envtac) ltac:(unfold e; envtac) ltac:(unfold e; envtac) _ _ _ _ _ _ X3) as (HP4 & _).
      { exists 0%nat; split; [ exact HQ1 | split; [ apply PTree.gss | lia ] ]. }
      destruct (tail_ud P' Hts' e _ _ _ _ _ _ HP4 ltac:(unfold e; envtac) X4) as ((HP5 & _ & Hn5) & _).
      change (blocks_of_env G e) with [(b1, 0, 4)] in Hfr.
      apply ObjPhase.free_list_one in Hfr.
      apply (Hblind _ b1 _ _ Hfb HP5 Hn5).
      apply (Mem.free_unchanged_on _ _ _ _ _ _ Hfr). intros i _ N. exact (N eq_refl).
  Qed.
End OUTER.
