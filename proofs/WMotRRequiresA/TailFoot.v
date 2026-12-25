(* ======================================================================= *)
(* TailFoot.v -- what the calls of cur_obj_update's tail (BhvStep.COU_POST) *)
(* store (GOAL 2 objects, 2026-12-25; for Unwired/PostKeep.v).              *)
(*   mul_spec / rot_spec  mtxf_mul and mtxf_rotate_zxy_and_translate change *)
(*             the 64 bytes at their first argument only; mtxf_mul (through *)
(*             mtxf_copy's 16 word copies of its local) stores no pointer.  *)
(*   tail_foot  each callee against a small walk table (ObjSelf, the two    *)
(*             matrix routines as KMat leaves): own slot only, off the      *)
(*             protected cells of the table's XB.                           *)
(*   tail_val   each callee stores no pointer but into every load-closed    *)
(*             set (NvTab).                                                 *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script math_util object_helpers.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 MWFReal SpawnBodies.
From SM64.Proofs Require FpuFloor MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjSelf ObjFrame ObjKit ObjTable SpawnNv NvTab RenderAnim ObjWalk ObjPhase.
From SM64.Proofs Require FpuFloor MtxfBody SymbolicLinking.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module MU := SM64.Generated.math_util.
Module OH := SM64.Generated.object_helpers.
Module BS := SM64.Generated.behavior_script.
Module RA := RenderAnim.
Ltac tne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.
Notation NoP := (fun _ : block => False).

(* ---------------------------------------------------------------------- *)
(* 1. A block whose readable bytes hold no pointer.                        *)
(* ---------------------------------------------------------------------- *)
Definition TN (m : mem) (tb : block) : Prop := forall o, Mem.perm m tb o Cur Readable ->
  BhvStep.pmvok NoP (ZMap.get o ((Mem.mem_contents m) !! tb)).

Lemma getN_in : forall n p c mv, In mv (Mem.getN n p c) -> exists i, p <= i < p + Z.of_nat n /\ mv = ZMap.get i c.
Proof.
  induction n as [| n IH]; intros p c mv H; [ destruct H | ].
  cbn [Mem.getN] in H. destruct H as [<- | H]; [ exists p; split; [ lia | reflexivity ] | ].
  destruct (IH _ _ _ H) as (i & Hi & E). exists i. split; [ lia | exact E ].
Qed.

Lemma tn_load : forall m tb ch o v, TN m tb -> Mem.load ch m tb o = Some v -> BhvStep.pvok NoP v.
Proof.
  intros m tb ch o v H L. destruct v as [ | | | | | b0 o0 ]; try exact I.
  pose proof (Mem.load_result _ _ _ _ _ L) as D.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (Rp & _).
  assert (P0 : 0 < size_chunk ch) by (destruct ch; reflexivity).
  destruct (size_chunk_nat ch) as [| n] eqn:En; [ rewrite size_chunk_conv, En in P0; cbn in P0; lia | ].
  pose proof (BhvStep.decode_ptr_frag ch _ b0 o0 (ZMap.get o ((Mem.mem_contents m) !! tb)) (eq_sym D)
                ltac:(rewrite ?En; left; reflexivity)) as (q & k & E).
  pose proof (H o (Rp o ltac:(lia))) as K. rewrite E in K. exact K.
Qed.

Lemma tn_store : forall m tb ch b o v m', TN m tb -> Mem.store ch m b o v = Some m' -> BhvStep.cvok NoP ch v -> TN m' tb.
Proof.
  intros m tb ch b o v m' H S Hv i Hr. pose proof (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hr) as Hr0.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ S). rewrite PMap.gsspec.
  destruct (peq tb b) as [-> | N]; [ | exact (H i Hr0) ].
  destruct (zle o i) as [L | L];
    [ destruct (zlt i (o + Z.of_nat (List.length (encode_val ch v)))) as [L' | L'] | ].
  - apply (BhvStep.encode_cvok NoP ch v); [ exact Hv | ]. apply Mem.setN_in. lia.
  - rewrite Mem.setN_outside by lia. exact (H i Hr0).
  - rewrite Mem.setN_outside by lia. exact (H i Hr0).
Qed.

Local Transparent Mem.alloc.
Lemma tn_alloc : forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> TN m' b.
Proof.
  intros m lo hi m' b A o _. unfold Mem.alloc in A. injection A as <- <-. cbn [Mem.mem_contents].
  rewrite PMap.gss, ZMap.gi. exact I.
Qed.
Local Opaque Mem.alloc.

(* the 64 bytes at a pointer *)
Definition reg (vd : val) (b : block) (o : Z) : Prop :=
  exists d0, vd = Vptr b d0 /\ Ptrofs.unsigned d0 <= o < Ptrofs.unsigned d0 + 64.
Definition regok (vd : val) : Prop := forall b d0, vd = Vptr b d0 -> Ptrofs.unsigned d0 + 64 <= Ptrofs.max_unsigned.

Lemma reg_store : forall vd ch m b d0 k v m', regok vd -> vd = Vptr b d0 -> 0 <= k -> k + size_chunk ch <= 64 ->
  Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add d0 (Ptrofs.repr k))) v = Some m' ->
  Mem.unchanged_on (fun b o => ~ reg vd b o) m m'.
Proof.
  intros vd ch m b d0 k v m' R E K1 K2 S. pose proof (R b d0 E) as R0.
  pose proof (Ptrofs.unsigned_range d0) as R1.
  assert (P0 : 0 < size_chunk ch) by (destruct ch; reflexivity).
  apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. apply Hn. exists d0. split; [ exact E | ].
  assert (Eu : Ptrofs.unsigned (Ptrofs.add d0 (Ptrofs.repr k)) = Ptrofs.unsigned d0 + k).
  { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr k) by lia. apply Ptrofs.unsigned_repr. lia. }
  lia.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. mtxf_copy: 16 word copies.                                           *)
(* ---------------------------------------------------------------------- *)
Section MTX.
  Variable ge : genv.
  Notation xs := (exec_stmt function_entry2 ge).

  Definition cp_if : statement :=
    Sifthenelse (Ebinop Olt (Etempvar MU._i tint) (Econst_int (Int.repr 16) tint) tint) Sskip Sbreak.
  Definition cp_mv : statement :=
    Ssequence (Ssequence (Ssequence (Ssequence
        (Sset MU._t'1 (Etempvar MU._d (tptr tuint)))
        (Sset MU._d (Ebinop Oadd (Etempvar MU._t'1 (tptr tuint)) (Econst_int (Int.repr 1) tint) (tptr tuint))))
        (Sset MU._t'2 (Etempvar MU._s (tptr tuint))))
        (Sset MU._s (Ebinop Oadd (Etempvar MU._t'2 (tptr tuint)) (Econst_int (Int.repr 1) tint) (tptr tuint))))
      (Ssequence (Sset MU._t'3 (Ederef (Etempvar MU._t'2 (tptr tuint)) tuint))
                 (Sassign (Ederef (Etempvar MU._t'1 (tptr tuint)) tuint) (Etempvar MU._t'3 tuint))).
  Definition cp_inc : statement :=
    Sset MU._i (Ebinop Oadd (Etempvar MU._i tint) (Econst_int (Int.repr 1) tint) tint).
  Lemma cp_body : fn_body MU.f_mtxf_copy =
    Ssequence (Sset MU._d (Ecast (Etempvar MU._dest (tptr (tarray tfloat 4))) (tptr tuint)))
      (Ssequence (Sset MU._s (Ecast (Etempvar MU._src (tptr (tarray tfloat 4))) (tptr tuint)))
        (Ssequence (Sset MU._i (Econst_int (Int.repr 0) tint)) (Sloop (Ssequence cp_if cp_mv) cp_inc))).
  Proof. reflexivity. Qed.

  Variables (vd : val) (tb : block) (m0 : mem).

  Definition CI (m : mem) : Prop :=
    TN m tb /\ BhvStep.nvB NoP m0 m /\ Mem.nextblock m = Mem.nextblock m0
    /\ (regok vd -> Mem.unchanged_on (fun b o => ~ reg vd b o) m0 m).
  Definition CJ (n : Z) (le : temp_env) (m : mem) : Prop :=
    0 <= n <= 16 /\ le ! MU._i = Some (Vint (Int.repr n))
    /\ (forall v, le ! MU._s = Some v -> exists o, v = Vptr tb o)
    /\ (forall v, le ! MU._d = Some v -> forall b o, v = Vptr b o -> exists d0, vd = Vptr b d0 /\ o = Ptrofs.add d0 (Ptrofs.repr (4 * n)))
    /\ CI m.

  Lemma ci_store : forall ch m b d0 k v m', CI m -> vd = Vptr b d0 -> 0 <= k -> k + size_chunk ch <= 64 ->
    BhvStep.cvok NoP ch v ->
    Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add d0 (Ptrofs.repr k))) v = Some m' -> CI m'.
  Proof using Type.
    intros ch m b d0 k v m' (A & B & C & D) E K1 K2 Hv S.
    split; [ exact (tn_store _ _ _ _ _ _ _ A S Hv) | split; [ | split ] ].
    - apply (BhvStep.nvB_trans _ _ _ _ B (BhvStep.nvB_store_c _ _ _ _ _ _ _ S Hv)). rewrite C. apply Ple_refl.
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ S). exact C.
    - intros Hreg. exact (Mem.unchanged_on_trans _ _ _ _ (D Hreg) (reg_store vd ch m b d0 k v m' Hreg E K1 K2 S)).
  Qed.

  Lemma add4 : forall v1 v m, sem_binary_operation ge Oadd v1 (tptr tuint) (Vint (Int.repr 1)) tint m = Some v ->
    forall b o, (v = Vptr b o -> exists o1, v1 = Vptr b o1 /\ o = Ptrofs.add o1 (Ptrofs.repr 4))
      /\ (v1 = Vptr b o -> v = Vptr b (Ptrofs.add o (Ptrofs.repr 4))).
  Proof using Type.
    intros v1 v m H b o. cbn in H. unfold sem_add in H.
    change (classify_add (tptr tuint) tint) with (add_case_pi tuint Signed) in H. cbv iota beta in H.
    unfold sem_add_ptr_int in H. change (complete_type ge tuint) with true in H. cbv iota in H.
    change (Ptrofs.mul (Ptrofs.repr (sizeof ge tuint)) (ptrofs_of_int Signed (Int.repr 1))) with (Ptrofs.repr 4) in H.
    destruct v1; cbn in H; try discriminate H; injection H as <-; split; intros E; try discriminate E;
      injection E as <- <-; [ exists i; split; reflexivity | reflexivity ].
  Qed.

  Ltac gs H := repeat first [ rewrite PTree.gss in H | rewrite PTree.gso in H by tne ].

  Lemma cp_step : forall n le m t le' m' out, CJ n le m -> xs empty_env le m cp_mv t le' m' out -> n < 16 ->
    out = Out_normal /\ (exists v, le' ! MU._i = Some v /\ v = Vint (Int.repr n))
    /\ CJ (n + 1) (PTree.set MU._i (Vint (Int.repr (n + 1))) le') m'.
  Proof using Type.
    intros n le m t le' m' out (Hn & Li & Ls & Ld & HI) H Hlt. unfold cp_mv in H.
    assert (SQ : forall a b le m t le' m' out, xs empty_env le m (Ssequence a b) t le' m' out -> ObjLoop.plain a = true ->
              exists t1 le1 m1 t2, xs empty_env le m a t1 le1 m1 Out_normal /\ xs empty_env le1 m1 b t2 le' m' out).
    { intros a b l0 q0 t0 l1 q1 o1 X P. apply RA.seq_inv in X as [X | (X & N)]; [ exact X | ].
      exfalso. exact (N (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X P)). }
    apply SQ in H as (? & ? & ? & ? & H & H2); [ | reflexivity ].
    apply SQ in H as (? & ? & ? & ? & H & X4); [ | reflexivity ].
    apply SQ in H as (? & ? & ? & ? & H & X3); [ | reflexivity ].
    apply SQ in H as (? & ? & ? & ? & X1 & X2); [ | reflexivity ].
    apply SQ in H2 as (? & ? & ? & ? & X5 & X6); [ | reflexivity ].
    apply RA.set_inv in X1 as (v1 & E1 & -> & -> & _). apply RA.ev_temp in E1.
    apply RA.set_inv in X2 as (v2 & E2 & -> & -> & _).
    apply RA.set_inv in X3 as (v3 & E3 & -> & -> & _). apply RA.ev_temp in E3. gs E3.
    apply RA.set_inv in X4 as (v4 & E4 & -> & -> & _).
    apply RA.set_inv in X5 as (v5 & E5 & -> & -> & _).
    apply RA.ev_binop in E2 as (u1 & u2 & U1 & U2 & U3). apply RA.ev_temp in U1. gs U1. injection U1 as <-.
    apply RA.ev_const in U2. subst u2. cbn [typeof] in U3.
    apply RA.ev_binop in E4 as (w1 & w2 & W1 & W2 & W3). apply RA.ev_temp in W1. gs W1. injection W1 as <-.
    apply RA.ev_const in W2. subst w2. cbn [typeof] in W3.
    destruct (Ls v3 E3) as (os & ->).
    (* the loaded word: no pointer *)
    assert (Hv5 : BhvStep.pvok NoP v5).
    { inv E5. match goal with HL : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv HL end.
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in He; gs He; injection He as <- <- end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => exact (tn_load _ _ _ _ _ (proj1 HI) Hl) end. }
    apply RA.assign_inv in X6 as (b & o & bf & v6 & v7 & HL & He & Hc & Ha & -> & ->).
    apply RA.ev_temp in He. gs He. injection He as <-.
    assert (v7 = v5) as -> by (destruct v5; cbn in Hc; try discriminate Hc; try (injection Hc as <-; reflexivity); destruct Hv5).
    inv HL. match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in He; gs He; injection He as -> end.
    destruct (Ld _ E1 b o eq_refl) as (d0 & Evd & Eo). subst o.
    apply (RA.store_by_value ge tuint _ _ _ _ _ _ Mint32 eq_refl eq_refl) in Ha.
    pose proof (ci_store Mint32 m b d0 (4 * n) v5 m' HI Evd ltac:(lia) ltac:(change (size_chunk Mint32) with 4; lia) Hv5 Ha) as HI'.
    split; [ reflexivity | split ].
    - exists (Vint (Int.repr n)). split; [ | reflexivity ].
      rewrite !PTree.gso by tne. exact Li.
    - split; [ lia | split; [ apply PTree.gss | split; [ | split; [ | exact HI' ] ] ] ].
      + intros v Hv. gs Hv. injection Hv as <-. exists (Ptrofs.add os (Ptrofs.repr 4)).
        exact (proj2 (add4 _ _ _ W3 tb os) eq_refl).
      + intros v Hv b' o' Ev. gs Hv. injection Hv as <-.
        destruct (proj1 (add4 _ _ _ U3 b' o') Ev) as (o1 & Eo1 & ->). injection Eo1 as <- <-.
        exists d0. split; [ exact Evd | ]. replace (4 * (n + 1)) with (4 * n + 4) by lia. rewrite ObjSelf.add_oc. reflexivity.
  Qed.

  Lemma cp_loop : forall e le m s t le' m' out, xs e le m s t le' m' out -> e = empty_env ->
    s = Sloop (Ssequence cp_if cp_mv) cp_inc -> forall n, CJ n le m -> CI m'.
  Proof using Type.
    assert (HD : forall n le m t le' m' out, CJ n le m -> xs empty_env le m (Ssequence cp_if cp_mv) t le' m' out ->
              (out = Out_break /\ m' = m) \/ (out = Out_normal /\ n < 16
                 /\ CJ (n + 1) (PTree.set MU._i (Vint (Int.repr (n + 1))) le') m' /\ le' ! MU._i = Some (Vint (Int.repr n)))).
    { intros n le m t le' m' out HJ H. pose proof HJ as (Hn & Li & _).
      apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Nn)].
      - apply RA.if_inv in H1 as (v & b & Ev & Bv & H1).
        destruct b; [ | inv H1 ]. apply RA.skip_inv in H1 as (-> & -> & _).
        right. apply RA.ev_binop in Ev as (v1 & v2 & E1 & E2 & E3).
        apply RA.ev_temp in E1. rewrite Li in E1. injection E1 as <-. apply RA.ev_const in E2. subst v2.
        cbn in E3. injection E3 as <-.
        assert (Hlt : n < 16).
        { cbn in Bv. unfold Int.lt in Bv. rewrite !Int.signed_repr in Bv by (cbn; lia).
          destruct (zlt n 16); [ assumption | ]. cbn in Bv. discriminate Bv. }
        destruct (cp_step n le m t2 le' m' out HJ H2 Hlt) as (-> & (v & Lv & ->) & HJ').
        exact (conj eq_refl (conj Hlt (conj HJ' Lv))).
      - apply RA.if_inv in H1 as (v & b & Ev & Bv & H1).
        destruct b; inv H1; [ exfalso; exact (Nn eq_refl) | left; split; reflexivity ]. }
    intros e le m s t le' m' out H. induction H; intros Ee Es nn HJ; try discriminate Es; subst e; injection Es as -> ->.
    - destruct (HD _ _ _ _ _ _ _ HJ H) as [(-> & ->) | (-> & _)]; [ exact (proj2 (proj2 (proj2 (proj2 HJ)))) | ].
      match goal with Hb : out_break_or_return _ _ |- _ => inv Hb end.
    - destruct (HD _ _ _ _ _ _ _ HJ H) as [(-> & ->) | (-> & Hlt & HJ' & _)].
      + match goal with Hb : out_normal_or_continue _ |- _ => inv Hb end.
      + unfold cp_inc in *. match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply RA.set_inv in Hx as (? & _ & _ & -> & ->) end.
        match goal with Hb : out_break_or_return _ _ |- _ => inv Hb end.
    - destruct (HD _ _ _ _ _ _ _ HJ H) as [(-> & ->) | (-> & Hlt & HJ' & Li)].
      + match goal with Hb : out_normal_or_continue _ |- _ => inv Hb end.
      + unfold cp_inc in H1. apply RA.set_inv in H1 as (v & Ev & -> & -> & _).
        apply RA.ev_binop in Ev as (v1 & v2 & E1 & E2 & E3).
        apply RA.ev_temp in E1. rewrite Li in E1. injection E1 as <-. apply RA.ev_const in E2. subst v2.
        cbn in E3. injection E3 as <-.
        assert (Ei : Int.add (Int.repr nn) (Int.repr 1) = Int.repr (nn + 1)).
        { rewrite Int.add_unsigned. destruct HJ as (Hn & _). rewrite !Int.unsigned_repr by (cbn; lia). reflexivity. }
        rewrite Ei in *. exact (IHexec_stmt3 eq_refl eq_refl (nn + 1) HJ').
  Qed.

  Lemma copy_spec : forall ts m t m' vr, CI m ->
    eval_funcall function_entry2 ge m (Internal MU.f_mtxf_copy) [vd; Vptr tb ts] t m' vr -> CI m'.
  Proof using Type.
    intros ts m t m' vr HI H. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables ?a ?b ?c _ ?d ?e |- _ => change (alloc_variables a b c [] d e) in Ha; inv Ha end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ =>
      assert (Ld : L ! MU._dest = Some vd) by (cbn in Hb; injection Hb as <-; reflexivity);
      assert (Lsr : L ! MU._src = Some (Vptr tb ts)) by (cbn in Hb; injection Hb as <-; reflexivity); clear Hb end.
    match goal with Hx0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx0 into Hx end.
    rewrite cp_body in Hx.
    apply RA.seq_inv in Hx as [(? & ? & ? & ? & X1 & Hx) | (X1 & N)];
      [ | exfalso; exact (N (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X1 eq_refl)) ].
    apply RA.set_inv in X1 as (v1 & E1 & -> & -> & _).
    apply RA.seq_inv in Hx as [(? & ? & ? & ? & X1 & Hx) | (X1 & N)];
      [ | exfalso; exact (N (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X1 eq_refl)) ].
    apply RA.set_inv in X1 as (v2 & E2 & -> & -> & _).
    apply RA.seq_inv in Hx as [(? & ? & ? & ? & X1 & Hx) | (X1 & N)];
      [ | exfalso; exact (N (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X1 eq_refl)) ].
    apply RA.set_inv in X1 as (v3 & E3 & -> & -> & _). apply RA.ev_const in E3. subst v3.
    apply RA.ev_cast in E1 as (u1 & E1 & C1). apply RA.ev_temp in E1. rewrite Ld in E1. injection E1 as <-.
    apply RA.ev_cast in E2 as (u2 & E2 & C2). apply RA.ev_temp in E2. gs E2. rewrite Lsr in E2. injection E2 as <-.
    cbn in C2. injection C2 as <-.
    refine (cp_loop _ _ _ _ _ _ _ _ Hx eq_refl eq_refl 0 _).
    split; [ lia | split; [ apply PTree.gss | split; [ | split; [ | exact HI ] ] ] ].
    - intros v Hv. gs Hv. injection Hv as <-. exists ts. reflexivity.
    - intros v Hv b o Ev. gs Hv. injection Hv as <-.
      pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ (eq_trans C1 (f_equal Some Ev))) as E.
      exists o. split; [ exact E | rewrite Ptrofs.add_zero; reflexivity ].
  Qed.
End MTX.

(* ---------------------------------------------------------------------- *)
(* 3. mtxf_mul, mtxf_rotate_zxy_and_translate.                             *)
(* ---------------------------------------------------------------------- *)
Definition m44 : type := tarray (tarray tfloat 4) 4.
Definition pm4 : type := tptr (tarray tfloat 4).
Definition mul_set (id : ident) (_ : expr) : bool := negb (Pos.eqb id MU._dest).
Definition mul_store (l _ : expr) : bool :=
  match l with
  | Ederef (Ebinop Oadd (Ederef (Ebinop Oadd (Evar x t1) (Econst_int _ ti1) tp1) t2) (Econst_int _ ti2) tp2) t3 =>
      Pos.eqb x MU._temp && proj_sumbool (type_eq t1 m44) && proj_sumbool (type_eq ti1 tint) && proj_sumbool (type_eq tp1 pm4)
      && proj_sumbool (type_eq t2 (tarray tfloat 4)) && proj_sumbool (type_eq ti2 tint) && proj_sumbool (type_eq tp2 (tptr tfloat))
      && proj_sumbool (type_eq t3 tfloat)
  | _ => false
  end.
Definition mul_call (r : option ident) (a : expr) (al : list expr) : bool :=
  match r, a, al with
  | None, Evar f ty, [Etempvar d td; Evar x tx] =>
      Pos.eqb f MU._mtxf_copy && proj_sumbool (type_eq ty (Tfunction [pm4; pm4] tvoid cc_default))
      && proj_sumbool (type_eq td pm4) && Pos.eqb d MU._dest && Pos.eqb x MU._temp && proj_sumbool (type_eq tx m44)
  | _, _, _ => false
  end.
Lemma mul_chk : sw_chk mul_set mul_store mul_call (fun _ => false) (fn_body MU.f_mtxf_mul) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dm_copy : (prog_defmap MU.prog) ! MU._mtxf_copy = Some (Gfun (Internal MU.f_mtxf_copy)).
Proof. vm_compute. reflexivity. Qed.

Ltac kr :=
  try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end);
  try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).

Section LEAF.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).

  Lemma temp_lv : forall e le m x n1 n2 tb b o bf, e ! x = Some (tb, m44) ->
    eval_lvalue G e le m (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd (Evar x m44) (Econst_int n1 tint) pm4) (tarray tfloat 4))
       (Econst_int n2 tint) (tptr tfloat)) tfloat) b o bf -> b = tb /\ bf = Full.
  Proof using Type.
    intros e le m x n1 n2 tb b o bf He H. inv H.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply RA.ev_const in E2. subst v2. inv E1.
    match goal with HL : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply (MtxfBody.arr_lvalue_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL) in He end.
    subst loc. match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; kr.
    cbn in E3. injection E3 as <- _. split; reflexivity.
  Qed.

  Theorem mul_spec : forall vd va vb m t m' vr,
    eval_funcall function_entry2 G m (Internal MU.f_mtxf_mul) [vd; va; vb] t m' vr ->
    Ple (Mem.nextblock m) (Mem.nextblock m') /\ BhvStep.nvB NoP m m'
    /\ (regok vd -> Mem.unchanged_on (fun b o => ~ reg vd b o) m m').
  Proof using H12.
    intros vd va vb m t m' vr H. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables ?a ?b ?c _ ?d ?e |- _ => change (alloc_variables a b c [(MU._temp, m44)] d e) in Ha; inv Ha end.
    match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ =>
      assert (Ld : L ! MU._dest = Some vd) by (cbn in Hb; injection Hb as <-; reflexivity); clear Hb end.
    match goal with A : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename A into HA, M1 into m1, b1 into tb end.
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ HA) as Hfr.
    pose proof (Mem.nextblock_alloc _ _ _ _ _ HA) as Hnb.
    match goal with Hx0 : exec_stmt _ _ ?E0 _ m1 _ _ _ ?M2 _ |- _ => rename Hx0 into Hx, M2 into m2; set (e := E0) in * end.
    assert (He : e ! MU._temp = Some (tb, m44)) by apply PTree.gss.
    pose (MI := fun mm : mem => TN mm tb /\ BhvStep.nvB NoP m1 mm /\ Mem.nextblock mm = Mem.nextblock m1
      /\ (regok vd -> Mem.unchanged_on (fun b o => ~ reg vd b o /\ b <> tb) m1 mm)).
    assert (HI : MI m2).
    { refine (proj1 (sw_walk G e MI (fun le => le ! MU._dest = Some vd) (fun _ => True) mul_set mul_store mul_call (fun _ => false)
                _ _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl mul_chk Ld _)).
      - intros id a le q v Hs Hp _ _. unfold mul_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
        rewrite PTree.gso by exact (fun E => Hs (eq_sym E)). exact Hp.
      - intros l rhs le q t0 le' q' ou Hs _ X (T1 & T2 & T3 & T4).
        unfold mul_store in Hs.
        repeat match type of Hs with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate Hs end.
        repeat (apply andb_prop in Hs as [Hs ?]).
        repeat match goal with K : proj_sumbool _ = true |- _ => apply proj_sumbool_true in K; subst end.
        apply Pos.eqb_eq in Hs. subst.
        apply RA.assign_inv in X as (b & o & bf & v6 & v7 & HL & _ & _ & Ha & _ & _).
        destruct (temp_lv _ _ _ _ _ _ _ _ _ _ He HL) as (-> & ->).
        apply (RA.store_by_value G tfloat _ _ _ _ _ _ Mfloat32 eq_refl eq_refl) in Ha.
        split; [ exact (tn_store _ _ _ _ _ _ _ T1 Ha I) | split; [ | split ] ].
        + apply (BhvStep.nvB_trans _ _ _ _ T2 (BhvStep.nvB_store_c NoP _ _ _ _ _ _ Ha I)). rewrite T3. apply Ple_refl.
        + rewrite (Mem.nextblock_store _ _ _ _ _ _ Ha). exact T3.
        + intros R. refine (Mem.unchanged_on_trans _ _ _ _ (T4 R) _).
          apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Ha). intros i _ (_ & N). exact (N eq_refl).
      - intros r a al le q t0 le' q' ou Hs Hp X (T1 & T2 & T3 & T4).
        unfold mul_call in Hs.
        repeat match type of Hs with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate Hs end.
        repeat (apply andb_prop in Hs as [Hs ?]).
        repeat match goal with K : proj_sumbool _ = true |- _ => apply proj_sumbool_true in K; subst
                             | K : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in K; subst end.
        apply RA.call_inv in X as (tyargs & tyres & cconv & vf & vargs & fd & vres & Hcf & Hvf & Hal & Hff & _ & Hev & -> & _).
        split; [ | exact Hp ].
        cbn in Hcf. injection Hcf as <- <- <-.
        apply RA.ev_fun in Hvf as (bf & Hbf & ->); [ | unfold e; rewrite PTree.gso by tne; apply PTree.gempty | reflexivity ].
        inv Hal. match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end.
        match goal with K : eval_exprlist _ _ _ _ [] _ _ |- _ => inv K end.
        match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in K; rewrite Hp in K; injection K as <- end.
        match goal with K : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply (MtxfBody.evar_arr_val _ _ _ _ _ _ _ _ _ _ _ K) in He; subst end.
        match goal with K : sem_cast vd _ _ _ = Some ?w |- _ =>
          assert (w = vd) as -> by (destruct vd; cbn in K; try discriminate K; injection K as <-; reflexivity) end.
        match goal with K : sem_cast (Vptr tb _) _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
        rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) dm_copy bf fd Hbf Hff) in Hev.
        assert (C0 : CI vd tb q q).
        { split; [ exact T1 | split; [ apply BhvStep.nvB_refl | split; [ reflexivity | intros _; apply Mem.unchanged_on_refl ] ] ]. }
        destruct (copy_spec G vd tb q _ _ _ _ _ C0 Hev) as (S1 & S2 & S3 & S4).
        split; [ exact S1 | split; [ | split; [ congruence | ] ] ].
        + apply (BhvStep.nvB_trans _ _ _ _ T2 S2). rewrite T3. apply Ple_refl.
        + intros R. refine (Mem.unchanged_on_trans _ _ _ _ (T4 R) _).
          exact (Mem.unchanged_on_implies _ _ _ _ (S4 R) (fun b o N _ => proj1 N)).
      - intros a le q v Hs. discriminate Hs.
      - split; [ exact (tn_alloc _ _ _ _ _ HA) | split; [ apply BhvStep.nvB_refl | split; [ reflexivity | intros _; apply Mem.unchanged_on_refl ] ] ]. }
    destruct HI as (_ & I2 & I3 & I4).
    match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ =>
      change (Mem.free_list M [(tb, 0, 64)] = Some R) in Hf; cbn [Mem.free_list] in Hf;
      destruct (Mem.free M tb 0 64) as [M5 |] eqn:F1; [ injection Hf as <- | discriminate Hf ] end.
    assert (L2 : Ple (Mem.nextblock m) (Mem.nextblock m2)) by (rewrite I3, Hnb; apply Ple_succ).
    assert (L1 : Ple (Mem.nextblock m) (Mem.nextblock m1)) by (rewrite Hnb; apply Ple_succ).
    split; [ rewrite (Mem.nextblock_free _ _ _ _ _ F1); exact L2 | split ].
    - refine (BhvStep.nvB_free_new _ _ _ _ _ _ _ (BhvStep.nvB_trans _ _ _ _ (BhvStep.nvB_alloc _ _ _ _ _ _ HA) I2 L1) Hfr L2 F1).
    - intros R. apply (Mem.unchanged_on_implies (fun b o => ~ reg vd b o /\ b <> tb)).
      + apply (Mem.unchanged_on_trans _ _ m1); [ exact (Mem.alloc_unchanged_on _ _ _ _ _ _ HA) | ].
        apply (Mem.unchanged_on_trans _ _ m2); [ exact (I4 R) | ].
        apply (Mem.free_unchanged_on _ _ _ _ _ _ F1). intros i _ (_ & N). exact (N eq_refl).
      + intros b o N V. split; [ exact N | intros ->; exact (Hfr V) ].
  Qed.
End LEAF.

Definition rot_store (l _ : expr) : bool :=
  match access_mode (typeof l), ObjSelf.lad (prog_comp_env MU.prog) [MU._dest] l with
  | By_value ch, Some d => (0 <=? d) && (d + size_chunk ch <=? 64)
  | _, _ => false
  end.
Lemma rot_chk : sw_chk mul_set rot_store (fun _ _ _ => false) (fun _ => false) (fn_body MU.f_mtxf_rotate_zxy_and_translate) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma small_max : 1000 <= Ptrofs.max_unsigned.
Proof. vm_compute. discriminate. Qed.

(* the four tail callees that go through a matrix: the own-slot walk with the
   two matrix routines as leaves *)
Definition mat_leaves : ObjSelf.stab :=
  [(MU._mtxf_mul, [ObjSelf.KMat; ObjSelf.KAny; ObjSelf.KAny]);
   (MU._mtxf_rotate_zxy_and_translate, [ObjSelf.KMat; ObjSelf.KAny; ObjSelf.KAny])].
Definition m_tab (l : list ObjFrame.s_cand) : ObjSelf.stab := ObjFrame.s_tab_of l ++ mat_leaves.

Lemma dm_mul : (prog_defmap MU.prog) ! MU._mtxf_mul = Some (Gfun (Internal MU.f_mtxf_mul)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rot : (prog_defmap MU.prog) ! MU._mtxf_rotate_zxy_and_translate = Some (Gfun (Internal MU.f_mtxf_rotate_zxy_and_translate)).
Proof. vm_compute. reflexivity. Qed.

Section MAT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Variables pool gB : block.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol G ObjSelf.GCO = Some gB.

  Lemma mu_cext : ObjSelf.cext G (prog_comp_env MU.prog).
  Proof using H12. intros id co Hc. exact (SymbolicLinking.linkorder_comp_env_extends lp MU.prog id co (linked12_LO_math lp H12) Hc). Qed.

  Theorem rot_spec : forall vd va vb m t m' vr,
    eval_funcall function_entry2 G m (Internal MU.f_mtxf_rotate_zxy_and_translate) [vd; va; vb] t m' vr ->
    (forall b o, vd = Vptr b o -> b = pool) -> regok vd -> Mem.unchanged_on (fun b o => ~ reg vd b o) m m'.
  Proof using H12 Hpool HgB.
    intros vd va vb m t m' vr H Hp R. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ =>
      assert (Ld : L ! MU._dest = Some vd) by (cbn in Hb; injection Hb as <-; reflexivity); clear Hb end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match goal with Hx0 : exec_stmt _ _ _ _ ?m1 _ _ _ ?m2 _ |- _ => rename Hx0 into Hx; rename m1 into ma, m2 into mb end.
    refine (proj1 (sw_walk G empty_env (fun mm => Mem.unchanged_on (fun b o => ~ reg vd b o) ma mm)
              (fun le => le ! MU._dest = Some vd) (fun _ => True) mul_set rot_store (fun _ _ _ => false) (fun _ => false)
              _ _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl rot_chk Ld (Mem.unchanged_on_refl _ _))).
    - intros id a le q v Hs Hq _ _. unfold mul_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
      rewrite PTree.gso by exact (fun E => Hs (eq_sym E)). exact Hq.
    - intros l rhs le q t0 le' q' ou Hs Hq X U. refine (Mem.unchanged_on_trans _ _ _ _ U _). clear U.
      unfold rot_store in Hs. destruct (access_mode (typeof l)) as [ch | | |] eqn:Ea; try discriminate Hs.
      destruct (ObjSelf.lad (prog_comp_env MU.prog) [MU._dest] l) as [d |] eqn:El; [ | discriminate Hs ].
      apply andb_prop in Hs as [K1 K2]. apply Z.leb_le in K1. apply Z.leb_le in K2.
      apply RA.assign_inv in X as (b & o & bf & v6 & v7 & HL & _ & _ & Ha & _ & _).
      assert (EI0 : ObjSelf.EI None G xH pool gB [] empty_env).
      { split; [ intros x b1 ty Hy; unfold empty_env in Hy; rewrite PTree.gempty in Hy; discriminate Hy | intros x Hy; discriminate Hy ]. }
      assert (W : forall oc, (forall b0 d0, vd = Vptr b0 d0 -> d0 = oc) -> b = pool /\ o = Ptrofs.add oc (Ptrofs.repr d) /\ bf = Full).
      { intros oc Hoc.
        assert (TI0 : ObjSelf.TI None G xH pool gB oc [MU._dest] [] le).
        { intros x v Hy. split; [ | intros Hm; discriminate Hm ].
          intros Hm. cbn [ObjSelf.mem_i existsb] in Hm. rewrite orb_false_r in Hm. apply Pos.eqb_eq in Hm. subst x.
          rewrite Hq in Hy. injection Hy as <-. intros b1 o1 E1. exact (conj (Hp _ _ E1) (Hoc _ _ E1)). }
        exact (proj1 (proj2 (proj2 (ObjSelf.s_eval None G xH pool gB oc Hpool HgB _ mu_cext _ _ _ _ _ TI0 [] EI0) _ _ _ _ HL)) d El). }
      pose proof (size_chunk_pos ch) as Sp.
      assert (PV : exists b0 d0, vd = Vptr b0 d0).
      { destruct vd as [ | i0 | i0 | i0 | i0 | b0 d0 ]; [ .. | exists b0, d0; reflexivity ]; exfalso;
          destruct (W Ptrofs.zero ltac:(intros ? ? EE; discriminate EE)) as (_ & O1 & _);
          destruct (W Ptrofs.one ltac:(intros ? ? EE; discriminate EE)) as (_ & O2 & _);
          rewrite O1 in O2; apply (f_equal Ptrofs.unsigned) in O2;
          rewrite !Ptrofs.add_unsigned, Ptrofs.unsigned_zero, Ptrofs.unsigned_one, !(Ptrofs.unsigned_repr d) in O2 by (pose proof small_max; lia);
          rewrite !Ptrofs.unsigned_repr in O2 by (pose proof small_max; lia); lia. }
      destruct PV as (b0 & d0 & ->). rewrite (Hp _ _ eq_refl) in *.
      destruct (W d0 ltac:(intros ? ? EE; injection EE as _ <-; reflexivity)) as (-> & -> & ->).
      apply (RA.store_by_value G _ _ _ _ _ _ _ ch Ea eq_refl) in Ha.
      exact (reg_store _ _ _ _ _ _ _ _ R eq_refl K1 K2 Ha).
    - intros r a al le q t0 le' q' ou Hs. discriminate Hs.
    - intros a le q v Hs. discriminate Hs.
  Qed.


  Lemma f3_inv : forall (P : ObjSelf.skind -> val -> Prop) a b c vl, Forall2 P [a; b; c] vl ->
    exists x1 x2 x3, vl = [x1; x2; x3] /\ P a x1.
  Proof using Type.
    intros P a b c vl H. inversion H as [| ? x1 ? l1 P1 F1]; subst. inversion F1 as [| ? x2 ? l2 P2 F2]; subst.
    inversion F2 as [| ? x3 ? l3 P3 F3]; subst. inversion F3; subst. exists x1, x2, x3. split; [ reflexivity | exact P1 ].
  Qed.

  Section TABM.
  Variable oc : ptrofs.
  Hypothesis Hoc : Ptrofs.unsigned oc + 608 <= Ptrofs.max_unsigned.
  Variable XA : option (list ident).
  Variable XB : list (Z * Z).
  Variable nb0 : block.
  Variable T : list ObjFrame.s_cand.
  Hypothesis HW : forallb (ObjFrame.s_ent_ok XA XB (m_tab T)) T = true.
  Notation KARG := (ObjSelf.karg XA XB G nb0 pool gB oc 608).
  Notation SFR := (ObjSelf.SFR XA XB G nb0 pool gB oc 608).

  Definition mLeaf (fd : Clight.fundef) (ks : list ObjSelf.skind) : Prop :=
    exists f, ObjSelf.st_find f (ObjFrame.s_leaves ++ mat_leaves) = Some ks /\ exists b,
      Genv.find_symbol G f = Some b /\ Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd.

  Lemma mat_reg : forall v m m', KARG ObjSelf.KMat v -> (regok v -> Mem.unchanged_on (fun b o => ~ reg v b o) m m') -> SFR m m'.
  Proof using Hoc Hpool HgB.
    intros v m m' K U.
    assert (R : regok v).
    { intros b d0 E. destruct (K b d0 E) as (_ & d & -> & D1 & D2 & _).
      rewrite (ObjSelf.ptr_off 608 oc d Hoc) by lia. lia. }
    apply (Mem.unchanged_on_implies _ _ _ _ (U R)). intros b o S _ (d0 & E & I).
    destruct (K b d0 E) as (-> & d & -> & D1 & D2 & D3).
    rewrite (ObjSelf.ptr_off 608 oc d Hoc) in I by lia.
    destruct S as [(_ & [N | (r & Hr & N)]) | N].
    - apply N. unfold ObjSelf.own. lia.
    - apply (ObjSelf.hits_sound XB d 64 r (o - Ptrofs.unsigned oc) D3 Hr); lia.
    - exact (ObjSelf.pool_not_PB XA G nb0 pool gB Hpool HgB N).
  Qed.

  Lemma m_leaf_ok : forall fd ks, mLeaf fd ks ->
      forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
      Forall2 KARG ks vargs -> ObjSelf.SI pool gB oc m -> ObjSelf.GV XA G nb0 pool gB m -> SFR m m'.
  Proof using H12 Hsq Hoc Hpool HgB.
    intros fd ks (f & Hf & b & Hs & Hff) m vargs t m' vres Hev Hva _ _.
    unfold ObjSelf.st_find, mat_leaves, ObjFrame.s_leaves in Hf. cbn [app find fst snd] in Hf.
    destruct (Pos.eqb math_util._sqrtf f) eqn:E1; [ apply Pos.eqb_eq in E1; subst f | ].
    { rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev). apply Mem.unchanged_on_refl. }
    destruct (Pos.eqb MU._mtxf_mul f) eqn:E2; [ apply Pos.eqb_eq in E2; subst f | ].
    { injection Hf as <-. destruct (f3_inv _ _ _ _ _ Hva) as (x1 & x2 & x3 & -> & H1).
      rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) dm_mul b fd Hs Hff) in Hev.
      exact (mat_reg _ _ _ H1 (proj2 (proj2 (mul_spec lp H12 _ _ _ _ _ _ _ Hev)))). }
    destruct (Pos.eqb MU._mtxf_rotate_zxy_and_translate f) eqn:E3; [ apply Pos.eqb_eq in E3; subst f | discriminate Hf ].
    injection Hf as <-. destruct (f3_inv _ _ _ _ _ Hva) as (x1 & x2 & x3 & -> & H1).
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) dm_rot b fd Hs Hff) in Hev.
    exact (mat_reg _ _ _ H1 (rot_spec _ _ _ _ _ _ _ Hev (fun b0 o E => proj1 (H1 b0 o E)))).
  Qed.

  Lemma m_in_good : forall f i ks, In (f, i, ks) T ->
      forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
      ObjSelf.sGood XA XB G 608 (m_tab T) mLeaf fd ks.
  Proof using H12 HW.
    intros f i ks Hin b fd Hs Hff.
    pose proof (proj1 (forallb_forall _ _) HW _ Hin) as Hc.
    unfold ObjFrame.s_ent_ok, ObjFrame.s_body in Hc.
    destruct (nth_error ObjTable.lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
    destruct ((prog_defmap p) ! f) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hc.
    left. exists fn, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
    - exact (ObjPhase.fun_of lp p f _ (ObjKit.oLO lp H12 i p Hn) Edm b fd Hs Hff).
    - intros id co Hco. exact (SymbolicLinking.linkorder_comp_env_extends lp p id co (ObjKit.oLO lp H12 i p Hn) Hco).
  Qed.

  Theorem tail_frame : forall fid i ks b fd m vargs t m' vres, In (fid, i, ks) T ->
      Genv.find_symbol G fid = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
      eval_funcall function_entry2 G m fd vargs t m' vres ->
      Forall2 KARG ks vargs -> ObjSelf.SI pool gB oc m -> ObjSelf.GV XA G nb0 pool gB m -> SFR m m'.
  Proof using H12 HW Hsq Hoc Hpool HgB.
    intros fid i ks b fd m vargs t m' vres Hin Hs Hff Hev Hva Hsi Hgv.
    refine (ObjSelf.s_fun_frame XA XB G nb0 pool gB oc 608 Hpool HgB Hoc (m_tab T) mLeaf m_leaf_ok _ ks fd m vargs t m' vres
              (m_in_good fid i ks Hin b fd Hs Hff) Hev Hva Hsi Hgv).
    intros f ks0 Hf b0 fd0 Hs0 Hff0. unfold m_tab, ObjFrame.s_tab_of in Hf. rewrite <- app_assoc in Hf.
    destruct (ObjSelf.st_find_split T _ f ks0 Hf) as [(i0 & Hi) | Hl].
    - exact (m_in_good f i0 ks0 Hi b0 fd0 Hs0 Hff0).
    - right. exists f. split; [ exact Hl | exists b0; exact (conj Hs0 Hff0) ].
  Qed.
  End TABM.
End MAT.

(* the tables: the tail's callees, by which cells they may write *)
Notation KS := ObjSelf.KSelf (only parsing).
Notation KA := ObjSelf.KAny (only parsing).
Definition XBg : list (Z * Z) := ObjFrame.XBn ++ [(116, 118); (276, 288); (332, 344); (396, 400); (0, 4)].
Definition T_gen : list ObjFrame.s_cand :=
 [(OH._obj_apply_scale_to_matrix, 21%nat, [KA; ObjSelf.KNp; KA]);
  (OH._obj_apply_scale_to_transform, 21%nat, [KS]);
  (OH._cur_obj_scale, 21%nat, [KA]);
  (OH._cur_obj_move_xz_using_fvel_and_yaw, 21%nat, []);
  (OH._cur_obj_move_y_with_terminal_vel, 21%nat, []);
  (OH._obj_build_transform_from_pos_and_angle, 21%nat, [KS; KA; KA]);
  (OH._obj_set_throw_matrix_from_transform, 21%nat, [KS]);
  (OH._obj_build_transform_relative_to_parent, 21%nat, [KS])].
Definition XBf : list (Z * Z) := [(0, 208); (220, 608)].
Definition T_face : list ObjFrame.s_cand := [(OH._obj_set_face_angle_to_move_angle, 21%nat, [KS])].
Definition XBx : list (Z * Z) := [(0, 26); (44, 608)].
Definition T_gfx : list ObjFrame.s_cand := [(BS._obj_update_gfx_pos_and_angle, 42%nat, [KS])].
Definition XBr : list (Z * Z) := [(0, 2); (4, 608)].
Definition T_ren : list ObjFrame.s_cand :=
  [(OH._cur_obj_enable_rendering, 21%nat, []); (OH._cur_obj_disable_rendering, 21%nat, [])].
Lemma T_gen_ok : forallb (ObjFrame.s_ent_ok (Some []) XBg (m_tab T_gen)) T_gen = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T_face_ok : forallb (ObjFrame.s_ent_ok (Some []) XBf (m_tab T_face)) T_face = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T_gfx_ok : forallb (ObjFrame.s_ent_ok (Some []) XBx (m_tab T_gfx)) T_gfx = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T_ren_ok : forallb (ObjFrame.s_ent_ok (Some []) XBr (m_tab T_ren)) T_ren = true.
Proof. vm_compute. reflexivity. Qed.
