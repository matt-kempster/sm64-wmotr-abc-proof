(* ======================================================================= *)
(*  OpTopMarioInputsGas.v — `f_find_poison_gas_level` returns -11000.0f    *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List Lia.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.Linked Require Import OpTopMarioInputsPure.
Local Open Scope Z_scope.
Local Opaque surface_collision.prog prog_comp_env.
Module SC := surface_collision.
Definition pg_neg11000 : float32 := Float32.of_int (Int.repr (-11000)).
Definition pg_keep : list ident := [SC._gasLevel; SC._numRegions; SC._i; SC._p; SC._val].
Definition pg_val_branch : statement := Sifthenelse (Ebinop Oge (Etempvar SC._val tshort) (Econst_int (Int.repr 50) tint) tint) (Ssequence
      (Ssequence (Sset SC._t'10 (Ederef (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
                 (Sset SC._loX (Ecast (Etempvar SC._t'10 tshort) tfloat))) (Ssequence
        (Ssequence (Sset SC._t'9 (Ederef (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 2) tint) (tptr tshort)) tshort))
                   (Sset SC._loZ (Ecast (Etempvar SC._t'9 tshort) tfloat))) (Ssequence
          (Ssequence (Sset SC._t'8 (Ederef (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 3) tint) (tptr tshort)) tshort))
                     (Sset SC._hiX (Ecast (Etempvar SC._t'8 tshort) tfloat))) (Ssequence
            (Ssequence (Sset SC._t'7 (Ederef (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 4) tint) (tptr tshort)) tshort))
                       (Sset SC._hiZ (Ecast (Etempvar SC._t'7 tshort) tfloat))) (Ssequence (Ssequence (Ssequence (Ssequence
                    (Sifthenelse (Ebinop Olt (Etempvar SC._loX tfloat) (Etempvar SC._x tfloat) tint)
                      (Sset SC._t'2 (Ecast (Ebinop Olt (Etempvar SC._x tfloat) (Etempvar SC._hiX tfloat) tint) tbool)) (Sset SC._t'2 (Econst_int (Int.repr 0) tint)))
                    (Sifthenelse (Etempvar SC._t'2 tint) (Sset SC._t'3 (Ecast (Ebinop Olt (Etempvar SC._loZ tfloat) (Etempvar SC._z tfloat) tint) tbool))
                      (Sset SC._t'3 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar SC._t'3 tint)
                    (Sset SC._t'4 (Ecast (Ebinop Olt (Etempvar SC._z tfloat) (Etempvar SC._hiZ tfloat) tint) tbool)) (Sset SC._t'4 (Econst_int (Int.repr 0) tint))))
                (Sifthenelse (Etempvar SC._t'4 tint)
                  (Sset SC._t'5 (Ecast (Ebinop Oeq (Ebinop Omod (Etempvar SC._val tshort) (Econst_int (Int.repr 10) tint) tint) (Econst_int (Int.repr 0) tint) tint) tbool))
                  (Sset SC._t'5 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar SC._t'5 tint) (Ssequence
                  (Ssequence (Sset SC._t'6 (Ederef (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 5) tint) (tptr tshort)) tshort))
                             (Sset SC._gasLevel (Ecast (Etempvar SC._t'6 tshort) tfloat))) Sbreak) Sskip)))))) Sskip.
Definition pg_loop : statement := Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar SC._i tint) (Etempvar SC._numRegions tint) tint) Sskip Sbreak) (Ssequence
        (Ssequence (Sset SC._t'11 (Ederef (Etempvar SC._p (tptr tshort)) tshort)) (Sset SC._val (Ecast (Etempvar SC._t'11 tshort) tshort))) (Ssequence pg_val_branch
          (Sset SC._p (Ebinop Oadd (Etempvar SC._p (tptr tshort)) (Econst_int (Int.repr 6) tint) (tptr tshort))))))
    (Sset SC._i (Ebinop Oadd (Etempvar SC._i tint) (Econst_int (Int.repr 1) tint) tint)).
Lemma pg_loop_matches_body : fn_body SC.f_find_poison_gas_level = Ssequence (Sset SC._gasLevel (Ecast (Eunop Oneg (Econst_int (Int.repr 11000) tint) tint) tfloat))
      (Ssequence (Sset SC._p (Evar SC._gEnvironmentRegions (tptr tshort))) (Ssequence
          (Sifthenelse (Ebinop One (Etempvar SC._p (tptr tshort)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Ssequence (Ssequence
                (Ssequence (Sset SC._t'1 (Etempvar SC._p (tptr tshort))) (Sset SC._p (Ebinop Oadd (Etempvar SC._t'1 (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort))))
                (Sset SC._numRegions (Ederef (Etempvar SC._t'1 (tptr tshort)) tshort))) (Ssequence (Sset SC._i (Econst_int (Int.repr 0) tint)) pg_loop)) Sskip)
          (Sreturn (Some (Etempvar SC._gasLevel tfloat))))).
Proof. vm_compute; reflexivity. Qed.
Local Ltac inv_ev := repeat match goal with
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
Local Lemma pg_sem_ge_50_true : forall ge (vid : int) m v, sem_binary_operation ge Oge (Vint vid) tshort (Vint (Int.repr 50)) tint m = Some v ->
  bool_val v tint m = Some true -> Int.signed vid >= 50.
Proof.
  intros ge vid m v Hsem Hbv.
  change (sem_binary_operation ge Oge (Vint vid) tshort (Vint (Int.repr 50)) tint m) with (Some (Val.of_bool (negb (Int.lt vid (Int.repr 50))))) in Hsem.
  inv Hsem; unfold bool_val in Hbv; cbn [classify_bool] in Hbv.
  destruct (Int.lt vid (Int.repr 50)) eqn:Hlt.
  - cbn in Hbv; change (Int.eq Int.zero Int.zero) with true in Hbv; discriminate.
  - unfold Int.lt in Hlt; destruct (zlt (Int.signed vid) (Int.signed (Int.repr 50))); [discriminate |].
    change (Int.signed (Int.repr 50)) with 50 in *; lia.
Qed.
Local Lemma pg_sem_mod_10_eq_0 : forall ge (vid : int) m v1 v2, Int.eq (Int.mods vid (Int.repr 10)) Int.zero = false ->
  sem_binary_operation ge Omod (Vint vid) tshort (Vint (Int.repr 10)) tint m = Some v1 -> sem_binary_operation ge Oeq v1 tint (Vint (Int.repr 0)) tint m = Some v2 ->
  sem_cast v2 tint tbool m = Some (Vint Int.zero).
Proof.
  intros ge vid m v1 v2 Hf Hm He.
  change (sem_binary_operation ge Omod (Vint vid) tshort (Vint (Int.repr 10)) tint m)
    with (if orb (Int.eq (Int.repr 10) Int.zero) (andb (Int.eq vid (Int.repr Int.min_signed)) (Int.eq (Int.repr 10) Int.mone))
          then None else Some (Vint (Int.mods vid (Int.repr 10)))) in Hm.
  change (Int.eq (Int.repr 10) Int.zero) with false in Hm; change (Int.eq (Int.repr 10) Int.mone) with false in Hm.
  rewrite Bool.andb_false_r in Hm; cbn [orb] in Hm; inv Hm.
  change (sem_binary_operation ge Oeq (Vint (Int.mods vid (Int.repr 10))) tint (Vint (Int.repr 0)) tint m)
    with (Some (Val.of_bool (Int.eq (Int.mods vid (Int.repr 10)) Int.zero))) in He.
  inv He; rewrite Hf; reflexivity.
Qed.
Local Lemma pg_sem_lt_eval : forall ge (a b : int) m v, sem_binary_operation ge Olt (Vint a) tint (Vint b) tint m = Some v -> v = Val.of_bool (Int.lt a b).
Proof.
  intros ge a b m v H; change (sem_binary_operation ge Olt (Vint a) tint (Vint b) tint m) with (Some (Val.of_bool (Int.lt a b))) in H; inv H; reflexivity.
Qed.
Local Lemma pg_null_ne_false : forall ge m1 v1 b, sem_binary_operation ge One (Vint Int.zero) (tptr tshort)
    (match sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m1 with Some v => v | None => Vint (Int.repr 0) end) (tptr tvoid) m1 = Some v1 ->
  bool_val v1 tint m1 = Some b -> b = false.
Proof.
  intros ge m1 v1 b H_ne H_bv.
  change (sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m1) with (Some (Vint Int.zero)) in H_ne.
  cbn [sem_binary_operation sem_cmp classify_cmp Archi.ptr64 Val.cmpu_bool] in H_ne; inv H_ne.
  cbn [bool_val classify_bool] in H_bv; unfold sem_cmp, cmp_ptr in H_bv; change Archi.ptr64 with false in H_bv; cbn in H_bv.
  change (Int.eq Int.zero Int.zero) with true in H_bv; cbn in H_bv; destruct b; [discriminate | reflexivity].
Qed.
Lemma pg_val_branch_skips : forall (ge : genv) e le m vid t le' m' out, le ! SC._gasLevel = Some (Vsingle pg_neg11000) -> le ! SC._val = Some (Vint vid) ->
  Int.sign_ext 16 vid = vid -> (Int.signed vid < 50 \/ Z.rem (Int.signed vid) 10 <> 0) -> exec_stmt function_entry2 ge e le m pg_val_branch t le' m' out ->
  m' = m /\ t = E0 /\ out = Out_normal /\ le' ! SC._gasLevel = Some (Vsingle pg_neg11000) /\
  le' ! SC._numRegions = le ! SC._numRegions /\ le' ! SC._i = le ! SC._i /\ le' ! SC._p = le ! SC._p.
Proof.
  intros ge e le m vid t le' m' out Hgas Hval Hse Hcond Hexec.
  unfold pg_val_branch in Hexec; inv Hexec; destruct b; [| inv H11; repeat split; auto].
  assert (Hge50 : Int.signed vid >= 50).
  { inv_ev; match goal with Hl : _ ! SC._val = Some _ |- _ => rewrite Hval in Hl; inv Hl end.
    match goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _, Hb : bool_val _ _ _ = Some true |- _ => exact (pg_sem_ge_50_true _ vid m _ Hs Hb) end. }
  assert (Hrem_nz : Z.rem (Int.signed vid) 10 <> 0) by (destruct Hcond; [lia | exact H]).
  assert (Hrem_f : Int.eq (Int.mods vid (Int.repr 10)) Int.zero = false).
  { unfold Int.mods; change (Int.signed (Int.repr 10)) with 10; apply Int.eq_false; intro Heq; apply Hrem_nz.
    pose proof (f_equal Int.signed Heq) as Hs; rewrite Int.signed_zero, Int.signed_repr in Hs; [exact Hs |].
    pose proof (Z.rem_bound_abs (Int.signed vid) 10 ltac:(lia)); assert (Int.min_signed = -2147483648) by (vm_compute; reflexivity);
    assert (Int.max_signed = 2147483647) by (vm_compute; reflexivity); lia. } assert (Hpeel : forall le0 s1 s2 t0 le2 m2 o2,
             exec_stmt function_entry2 ge e le0 m (Ssequence s1 s2) t0 le2 m2 o2 -> stmt_only_set_outside pg_keep s1 = true ->
             exists le1 t2, exec_stmt function_entry2 ge e le1 m s2 t2 le2 m2 o2 /\ t0 = t2 /\ (forall k, In k pg_keep -> le1 ! k = le0 ! k)).
  { intros le0 s1 s2 t0 le2 m2 o2 Hseq Hs1; inv Hseq; match goal with Hx : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
        pose proof (tmi_exec_pure_preserves_temps pg_keep _ _ _ _ _ _ _ _ _ Hx Hs1) as (-> & -> & Ho & HK) end; [match goal with Hy : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
         eexists; eexists; exact (conj Hy (conj (E0_left _) HK)) end | congruence]. } assert (Ht5_0 : forall lb t0 lc m0 o0, lb ! SC._val = Some (Vint vid) ->
             exec_stmt function_entry2 ge e lb m (Sifthenelse (Etempvar SC._t'4 tint)
                 (Sset SC._t'5 (Ecast (Ebinop Oeq (Ebinop Omod (Etempvar SC._val tshort) (Econst_int (Int.repr 10) tint) tint) (Econst_int (Int.repr 0) tint) tint) tbool))
                 (Sset SC._t'5 (Econst_int (Int.repr 0) tint))) t0 lc m0 o0 -> m0 = m /\ t0 = E0 /\ o0 = Out_normal /\ lc ! SC._t'5 = Some (Vint Int.zero) /\
             (forall k, In k pg_keep -> lc ! k = lb ! k)).
  { intros lb t0 lc m0 o0 Hvl Hc; inv Hc; match goal with Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; cbn iota in Hx end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'5 _) _ _ _ _ |- _ => inv Hs end; inv_ev.
    - match goal with Hl : _ ! SC._val = Some _ |- _ => rewrite Hvl in Hl; inv Hl end; cbn [typeof] in *.
      match goal with Hm : sem_binary_operation _ Omod _ _ _ _ _ = Some _, He : sem_binary_operation _ Oeq _ _ _ _ _ = Some _, Hc' : sem_cast _ _ _ _ = Some _ |- _ =>
        rewrite (pg_sem_mod_10_eq_0 ge vid _ _ _ Hrem_f Hm He) in Hc'; inv Hc' end.
      repeat split; auto; [rewrite PTree.gss; reflexivity | intros k Hk; rewrite PTree.gso; [reflexivity | intro Heq; subst k; cbn in Hk; intuition discriminate]].
    - repeat split; auto; [rewrite PTree.gss; reflexivity | intros k Hk; rewrite PTree.gso; [reflexivity | intro Heq; subst k; cbn in Hk; intuition discriminate]]. }
  destruct (Hpeel _ _ _ _ _ _ _ H11 ltac:(vm_compute; reflexivity)) as (l1 & Ht1 & Hs2 & -> & HK1);
  destruct (Hpeel _ _ _ _ _ _ _ Hs2 ltac:(vm_compute; reflexivity)) as (l2 & Ht2 & Hs3 & -> & HK2);
  destruct (Hpeel _ _ _ _ _ _ _ Hs3 ltac:(vm_compute; reflexivity)) as (l3 & Ht3 & Hs4 & -> & HK3);
  destruct (Hpeel _ _ _ _ _ _ _ Hs4 ltac:(vm_compute; reflexivity)) as (l4 & Ht4 & Hs5 & -> & HK4).
  inv Hs5; (match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse (Etempvar SC._t'4 tint) _ _)) _ _ _ _ |- _ =>
       destruct (Hpeel _ _ _ _ _ _ _ Ha ltac:(vm_compute; reflexivity)) as (l4b & Ht4b & H5b & -> & HK4b) end); assert (Hv4b : l4b ! SC._val = Some (Vint vid))
      by (rewrite (HK4b SC._val ltac:(cbn; tauto)), (HK4 SC._val ltac:(cbn; tauto)), (HK3 SC._val ltac:(cbn; tauto)), (HK2 SC._val ltac:(cbn; tauto)),
                  (HK1 SC._val ltac:(cbn; tauto)); exact Hval); pose proof (Ht5_0 _ _ _ _ _ Hv4b H5b) as (-> & -> & Ho & Ht5 & HK5); [| congruence].
  match goal with Hb : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'5 tint) _ Sskip) _ _ _ _ |- _ => inv Hb end.
  inv_ev; match goal with Hl : _ ! SC._t'5 = Some _ |- _ => rewrite Ht5 in Hl; inv Hl end.
  cbn [bool_val classify_bool] in *.
  match goal with Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
    destruct bb; cbn iota in Hx; [change (Int.eq Int.zero Int.zero) with true in *; discriminate | inv Hx] end.
  subst; repeat split; try reflexivity; auto; match goal with |- _ ! ?x = _ => rewrite (HK5 x ltac:(cbn; tauto)), (HK4b x ltac:(cbn; tauto)),
              (HK4 x ltac:(cbn; tauto)), (HK3 x ltac:(cbn; tauto)), (HK2 x ltac:(cbn; tauto)), (HK1 x ltac:(cbn; tauto)); (exact Hgas || reflexivity) end.
Qed.
Lemma pg_loop_no_hit : forall (ge : genv) e m b_er o_er nreg, 0 <= Int.signed nreg -> Ptrofs.unsigned o_er + 2 + 12 * Int.signed nreg <= Ptrofs.modulus ->
  (forall k, 0 <= k < Int.signed nreg -> exists vid, Mem.load Mint16signed m b_er (Ptrofs.unsigned o_er + 2 + 12 * k) = Some (Vint vid) /\
     (Int.signed vid < 50 \/ Z.rem (Int.signed vid) 10 <> 0)) -> forall rem i le t le' m' out, rem = Z.to_nat (Int.signed nreg - i) -> 0 <= i <= Int.signed nreg ->
    le ! SC._gasLevel = Some (Vsingle pg_neg11000) -> le ! SC._numRegions = Some (Vint nreg) -> le ! SC._i = Some (Vint (Int.repr i)) ->
    le ! SC._p = Some (Vptr b_er (Ptrofs.add o_er (Ptrofs.repr (2 + 12 * i)))) -> exec_stmt function_entry2 ge e le m pg_loop t le' m' out ->
    m' = m /\ t = E0 /\ out = Out_normal /\ le' ! SC._gasLevel = Some (Vsingle pg_neg11000).
Proof.
  intros ge e m b_er o_er nreg Hnr Hbd Hall rem.
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  assert (Himax : Int.max_signed = 2147483647) by (vm_compute; reflexivity).
  assert (Himin : Int.min_signed = -2147483648) by (vm_compute; reflexivity).
  assert (Hnr_rng : 0 <= Int.signed nreg <= 2147483647) by (pose proof (Int.signed_range nreg); lia).
  induction rem as [| rem IH]; intros i le t le' m' out Hrem Hi Hgas Hnum Hli Hlp Hexec.
  - assert (Hieq : i = Int.signed nreg) by lia; subst i.
    assert (Hlt_f : Int.lt nreg nreg = false) by (unfold Int.lt; rewrite zlt_false by lia; reflexivity).
    assert (Hskip_br : forall t0 le0 le1 m0 m1 o0, le0 ! SC._i = Some (Vint (Int.repr (Int.signed nreg))) -> le0 ! SC._numRegions = Some (Vint nreg) ->
               exec_stmt function_entry2 ge e le0 m0 (Sifthenelse (Ebinop Olt (Etempvar SC._i tint) (Etempvar SC._numRegions tint) tint) Sskip Sbreak)
                 t0 le1 m1 o0 -> le1 = le0 /\ m1 = m0 /\ t0 = E0 /\ o0 = Out_break).
    { intros t0 le0 le1 m0 m1 o0 Hi' Hn' Hif; inv Hif; inv_ev.
      match goal with H1 : _ ! SC._i = Some _, H2 : _ ! SC._numRegions = Some _ |- _ => rewrite Hi' in H1; rewrite Hn' in H2; inv H1; inv H2 end.
      rewrite Int.repr_signed in *; match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => pose proof (pg_sem_lt_eval _ _ _ _ _ Hs) as -> end.
      rewrite Hlt_f in *; cbn [Val.of_bool bool_val classify_bool] in *.
      destruct b; [change (Int.eq Int.zero Int.zero) with true in *; discriminate |].
      match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; auto end. }
    inv Hexec; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end; match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        pose proof (Hskip_br _ _ _ _ _ _ Hli Hnum Hif) as (Hle1 & Hm1 & Ht1 & Ho1); subst; try discriminate Ho1 end; match goal with
      | Hk : out_break_or_return _ _ |- _ => inv Hk
      | Hk : out_normal_or_continue Out_break |- _ => inv Hk
      | Hk : out_normal_or_continue _ |- _ => inv Hk
      | Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_break |- _ => inv Hst end; try discriminate; repeat split; auto.
    all: try (match goal with Hk : out_normal_or_continue Out_break |- _ => inv Hk end).
    all: try (match goal with Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_break |- _ => inv Hst end).
    all: try discriminate; repeat split; auto.
  - assert (Hilt : i < Int.signed nreg) by lia.
    assert (Hoi : Ptrofs.unsigned (Ptrofs.add o_er (Ptrofs.repr (2 + 12 * i))) = Ptrofs.unsigned o_er + 2 + 12 * i)
      by (pose proof (Ptrofs.unsigned_range o_er); rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (2 + 12 * i)) by (rewrite Hmax; lia); rewrite Ptrofs.unsigned_repr by (rewrite Hmax; lia); lia).
    assert (Hstep : forall t0 le1 m1 o1, exec_stmt function_entry2 ge e le m (match pg_loop with Sloop b _ => b | _ => Sskip end) t0 le1 m1 o1 ->
               m1 = m /\ t0 = E0 /\ o1 = Out_normal /\ le1 ! SC._gasLevel = Some (Vsingle pg_neg11000) /\
               le1 ! SC._numRegions = Some (Vint nreg) /\ le1 ! SC._i = Some (Vint (Int.repr i)) /\
               le1 ! SC._p = Some (Vptr b_er (Ptrofs.add o_er (Ptrofs.repr (2 + 12 * (i + 1)))))).
    { intros t0 le1 m1 o1 Hb; cbn [pg_loop] in Hb; inv Hb.
      - match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end; inv_ev.
        match goal with H1 : _ ! SC._i = Some _, H2 : _ ! SC._numRegions = Some _ |- _ => rewrite Hli in H1; rewrite Hnum in H2; inv H1; inv H2 end.
        match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => pose proof (pg_sem_lt_eval _ _ _ _ _ Hs) as -> end.
        unfold Int.lt in *; rewrite (Int.signed_repr i) in * by lia; rewrite zlt_true in * by lia; cbn [Val.of_bool bool_val classify_bool] in *.
        destruct b; [| try discriminate; try (cbn in *; discriminate)].
        match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
        assert (Hget_val : forall lb mb tb lc mc oc, lb ! SC._p = Some (Vptr b_er (Ptrofs.add o_er (Ptrofs.repr (2 + 12 * i)))) ->
                   (forall k, 0 <= k < Int.signed nreg -> exists vid, Mem.load Mint16signed mb b_er (Ptrofs.unsigned o_er + 2 + 12 * k) = Some (Vint vid) /\
                      (Int.signed vid < 50 \/ Z.rem (Int.signed vid) 10 <> 0)) -> exec_stmt function_entry2 ge e lb mb
                     (Ssequence (Sset SC._t'11 (Ederef (Etempvar SC._p (tptr tshort)) tshort)) (Sset SC._val (Ecast (Etempvar SC._t'11 tshort) tshort))) tb lc mc oc ->
                   exists vid, tb = E0 /\ mc = mb /\ oc = Out_normal /\ Mem.load Mint16signed mb b_er (Ptrofs.unsigned o_er + 2 + 12 * i) = Some (Vint vid) /\
                               (Int.signed vid < 50 \/ Z.rem (Int.signed vid) 10 <> 0) /\ lc ! SC._val = Some (Vint vid) /\
                               (forall k, k <> SC._t'11 -> k <> SC._val -> lc ! k = lb ! k)).
        { intros lb mb tb lc mc oc Hlp0 Hall0 Hgv.
          inv Hgv; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
          match goal with H1 : exec_stmt _ _ _ _ _ (Sset SC._t'11 _) _ _ _ _ |- _ => inv H1 end.
          match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
          match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
          inv_ev; match goal with Hl0 : _ ! SC._p = Some _ |- _ => rewrite Hlp0 in Hl0; inv Hl0 end.
          destruct (Hall0 i ltac:(lia)) as (vid & Hvid & Hcond).
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
          match goal with Ha : access_mode tshort = By_value _ |- _ => change (access_mode tshort) with (By_value Mint16signed) in Ha; inv Ha end.
          match goal with Hm0 : Mem.loadv Mint16signed _ _ = Some _ |- _ =>
            unfold Mem.loadv in Hm0; match type of Hm0 with Mem.load _ _ _ ?z = _ => replace z with (Ptrofs.unsigned o_er + 2 + 12 * i) in Hm0 by (rewrite <- Hoi; reflexivity) end;
            rewrite Hvid in Hm0; inv Hm0 end.
          match goal with H2 : exec_stmt _ _ _ _ _ (Sset SC._val _) _ _ _ _ |- _ => inv H2 end.
          inv_ev; rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
          assert (Hse_vid : Int.sign_ext 16 vid = vid)
            by (pose proof (Mem.load_cast _ _ _ _ _ Hvid) as Hc; change (Val.load_result Mint16signed (Vint vid)) with (Vint (Int.sign_ext 16 vid)) in Hc; injection Hc; intro Heq; symmetry; exact Heq).
          match goal with Hsc : sem_cast (Vint vid) _ tshort _ = Some _ |- _ => cbn [typeof sem_cast] in Hsc; inv Hsc end.
          rewrite ?Hse_vid in *; exists vid; repeat split; try reflexivity; try (rewrite PTree.gss; reflexivity);
            try (intros k N1 N2; rewrite !PTree.gso by (exact N2 || exact N1 || exact (not_eq_sym N2) || exact (not_eq_sym N1)); reflexivity); auto. }
        match goal with Hr0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => inv Hr0 end;
          [| match goal with Hgv : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'11 _) _) _ _ _ _ |- _ =>
               destruct (Hget_val _ _ _ _ _ _ Hlp Hall Hgv) as (_ & _ & _ & Ho & _); congruence end].
        match goal with Hgv : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'11 _) _) _ _ _ _ |- _ =>
          destruct (Hget_val _ _ _ _ _ _ Hlp Hall Hgv) as (vid & -> & -> & _ & Hvid & Hcond & Hvl & Hkp) end.
        assert (Hse_vid : Int.sign_ext 16 vid = vid)
          by (pose proof (Mem.load_cast _ _ _ _ _ Hvid) as Hc; change (Val.load_result Mint16signed (Vint vid)) with (Vint (Int.sign_ext 16 vid)) in Hc; injection Hc; intro Heq; symmetry; exact Heq).
        match goal with Hpg : exec_stmt _ _ _ _ _ (Ssequence pg_val_branch _) _ _ _ _ |- _ => inv Hpg end; match goal with Hvb : exec_stmt _ _ _ _ _ pg_val_branch _ _ _ _ |- _ =>
            pose proof (pg_val_branch_skips ge e _ _ vid _ _ _ _ ltac:(rewrite Hkp by discriminate; exact Hgas) Hvl Hse_vid Hcond Hvb)
              as (-> & -> & Ho & Hg1 & Hn1 & Hi1 & Hp1) end; [| congruence].
        match goal with Hp : exec_stmt _ _ _ _ _ (Sset SC._p _) _ _ _ _ |- _ => inv Hp end.
        inv_ev; rewrite Hkp in Hp1 by discriminate; match goal with Hv1 : _ ! SC._p = Some _ |- _ => rewrite Hp1 in Hv1; inv Hv1 end.
        match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
          unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
        rewrite ?PTree.gso by discriminate; rewrite ?PTree.gss.
        repeat split; try reflexivity; [exact Hg1 | rewrite Hn1, Hkp by discriminate; exact Hnum | rewrite Hi1, Hkp by discriminate; exact Hli |].
        match goal with Hx : _ ! SC._p = Some v1, Hy : match v1 with _ => _ end = Some v |- _ => rewrite Hlp in Hx; inv Hx; inv Hy end.
        f_equal; f_equal; rewrite Ptrofs.add_assoc; f_equal; change (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 6))) with (Ptrofs.repr 12).
        replace (2 + 12 * (i + 1)) with ((2 + 12 * i) + 12) by lia.
        match goal with |- Ptrofs.add (Ptrofs.repr ?x) _ = _ => replace x with (2 + 12 * i) by reflexivity end.
        unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr (2 + 12 * i)) by (pose proof (Ptrofs.unsigned_range o_er); rewrite Hmax; lia);
          rewrite (Ptrofs.unsigned_repr 12) by (rewrite Hmax; lia); reflexivity.
      - match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hif; inv_ev; match goal with H1 : _ ! SC._i = Some _, H2 : _ ! SC._numRegions = Some _ |- _ => rewrite Hli in H1; rewrite Hnum in H2; inv H1; inv H2 end;
          match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => pose proof (pg_sem_lt_eval _ _ _ _ _ Hs) as -> end;
          unfold Int.lt in *; rewrite (Int.signed_repr i) in * by lia; rewrite zlt_true in * by lia; cbn [Val.of_bool bool_val classify_bool] in *;
          destruct b; [match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; congruence end | try discriminate; try (cbn in *; discriminate)] end. } inv Hexec.
    + match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        destruct (Hstep _ _ _ _ Hb) as (_ & _ & Ho & _); subst; match goal with Hk : out_break_or_return _ _ |- _ => inv Hk end end.
    + match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        destruct (Hstep _ _ _ _ Hb); match goal with Hinc : exec_stmt _ _ _ _ _ (Sset SC._i _) _ _ _ _ |- _ => inv Hinc end;
        match goal with Hk : out_break_or_return _ _ |- _ => inv Hk end end.
      all: try (match goal with Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_break |- _ => inv Hst end).
      all: try (match goal with Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ (Out_return _) |- _ => inv Hst end).
      all: try discriminate.
    + match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => destruct (Hstep _ _ _ _ Hb) as (-> & -> & _ & Hg1 & Hn1 & Hi1 & Hp1) end.
      match goal with Hinc : exec_stmt _ _ _ _ _ (Sset SC._i _) _ _ _ _ |- _ => inv Hinc end.
      inv_ev; rewrite Hi1 in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        unfold sem_binary_operation, sem_add, sem_binarith, sem_cast in Hs; cbn [typeof classify_add classify_binarith] in Hs;
        match type of Hs with ?lhs = _ => replace lhs with (Some (Vint (Int.add (Int.repr i) (Int.repr 1)))) in Hs by reflexivity end; inv Hs end.
      match goal with Hlp0 : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
        eapply (IH (i + 1)); [lia | lia | | | | | exact Hlp0]; try (rewrite PTree.gso by discriminate; assumption) end.
      rewrite PTree.gss; f_equal; f_equal; rewrite Int.add_unsigned, (Int.unsigned_repr 1) by (change Int.max_unsigned with 4294967295; lia).
      replace (Int.unsigned (Int.repr i)) with i by (rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity); reflexivity.
Qed.
Theorem tmi_find_poison_gas_level_neg11000 : forall (ge : genv) m b_env vargs t m' vres,
  Genv.find_symbol ge SC._gEnvironmentRegions = Some b_env -> env_regions_no_poison_gas m b_env ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_poison_gas_level) vargs t m' vres ->
  vres = Vsingle pg_neg11000 /\ t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m' /\ Mem.nextblock m' = Pos.succ (Mem.nextblock m).
Proof.
  intros ge m b_env vargs t m' vres Hsym Henv Hcall.
  inv Hcall; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars SC.f_find_poison_gas_level = [(SC._filler, tarray tuchar 4)]) by (vm_compute; reflexivity).
  rewrite Hvars in *; repeat match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end; cbn [blocks_of_env] in *.
  destruct (exec_stmt_pure_no_mem _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity)) as [-> ->].
  match goal with Ha : Mem.alloc _ _ _ = _ |- _ => rename Ha into H_al end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into H_fl end.
  change (blocks_of_env ge (PTree.set SC._filler (b1, tarray tuchar 4) empty_env)) with ((b1, 0, 4) :: nil) in H_fl.
  cbn [Mem.free_list] in H_fl; destruct (Mem.free m1 b1 0 4) as [mf|] eqn:H_fr; [inv H_fl | discriminate].
  assert (Hunch : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m') by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact H_al |];
        eapply Mem.free_unchanged_on; [exact H_fr | intros o _ Hvb; exact (Mem.fresh_block_alloc _ _ _ _ _ H_al Hvb)]).
  assert (Hnb : Mem.nextblock m' = Pos.succ (Mem.nextblock m)) by (rewrite (Mem.nextblock_free _ _ _ _ _ H_fr); exact (Mem.nextblock_alloc _ _ _ _ _ H_al)).
  assert (Hvb_env : Mem.valid_block m b_env)
    by (destruct Henv as [Hl | (b_er & o_er & nreg & Hl & _)]; eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hl) 0 ltac:(cbn [size_chunk Mptr Archi.ptr64]; lia))).
  assert (Hld_eq : forall ch b o, Mem.valid_block m b -> Mem.load ch m1 b o = Mem.load ch m b o) by (intros ch b o Hvb; eapply Mem.load_alloc_unchanged; [exact H_al | exact Hvb]).
  rewrite pg_loop_matches_body in H1.
  inv H1; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with Hg : exec_stmt _ _ _ _ _ (Sset SC._gasLevel _) _ _ _ _ |- _ => inv Hg end; inv_ev.
  match goal with Hn : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ => inv Hn; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end] end; inv_ev.
  match goal with Hu : sem_unary_operation Oneg _ _ _ = Some _ |- _ => cbn [typeof sem_unary_operation sem_neg] in Hu; inv Hu end.
  match goal with Hsc : sem_cast _ _ tfloat _ = Some _ |- _ => cbn [typeof sem_cast cast_int_float] in Hsc; inv Hsc end.
  change (Vsingle (Float32.of_int (Int.neg (Int.repr 11000)))) with (Vsingle pg_neg11000) in *.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._p _) _) _ _ _ _ |- _ => inv Hs; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Hp : exec_stmt _ _ _ _ _ (Sset SC._p _) _ _ _ _ |- _ => inv Hp end.
  match goal with He : eval_expr _ _ _ _ (Evar SC._gEnvironmentRegions _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gEnvironmentRegions _) _ _ _ |- _ => inv Hl; [rewrite PTree.gso in * by discriminate; rewrite PTree.gempty in *; discriminate |] end.
  assert (H_loc_eq : loc = b_env) by congruence; subst loc.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  match goal with Ha : access_mode (tptr tshort) = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
  match goal with Hl0 : Mem.loadv Mptr _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hl0; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hl0; rewrite (Hld_eq Mptr b_env 0 Hvb_env) in Hl0; rename Hl0 into H_env_ld end.
  split; [| split; [reflexivity | split; [exact Hunch | exact Hnb]]].
  match goal with Hif_seq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => rename Hif_seq into H_ifseq end.
  destruct Henv as [Hnull | (b_er & o_er & nreg & Hptr & Hnr & Hbd & Hnld & Hall)].
  - rewrite Hnull in H_env_ld; inv H_env_ld; inv H_ifseq; (match goal with Hif0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif0 end);
      inv_ev; (match goal with Hp0 : _ ! SC._p = Some _ |- _ => rewrite PTree.gss in Hp0; inv Hp0 end);
      (match goal with Hsc : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hsc; inv Hsc end);
      (match goal with Hs : sem_binary_operation _ One _ _ _ _ _ = Some _, Hbv : bool_val _ _ _ = Some _ |- _ =>
         cbn [typeof] in Hs, Hbv; pose proof (pg_null_ne_false _ _ _ _ Hs Hbv) as -> end);
      (match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end); [| congruence].
    match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
    inv_ev; rewrite PTree.gso, PTree.gss in * by discriminate; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => unfold outcome_result_value in Ho; change (fn_return SC.f_find_poison_gas_level) with tfloat in Ho;
      destruct Ho as [_ Ho]; cbn [typeof sem_cast] in Ho; inv Ho end; unfold pg_neg11000; reflexivity.
  - rewrite Hptr in H_env_ld; inv H_env_ld.
    assert (Hvb_er : Mem.valid_block m b_er)
      by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hnld) (Ptrofs.unsigned o_er) ltac:(cbn [size_chunk]; lia))).
    assert (Hbr : forall le0 tb lc mb ob, le0 ! SC._gasLevel = Some (Vsingle pg_neg11000) -> le0 ! SC._p = Some (Vptr b_er o_er) ->
               exec_stmt function_entry2 ge (PTree.set SC._filler (b1, tarray tuchar 4) empty_env) le0 m1 (Ssequence (Ssequence
                     (Ssequence (Sset SC._t'1 (Etempvar SC._p (tptr tshort)))
                                (Sset SC._p (Ebinop Oadd (Etempvar SC._t'1 (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort))))
                     (Sset SC._numRegions (Ederef (Etempvar SC._t'1 (tptr tshort)) tshort))) (Ssequence (Sset SC._i (Econst_int (Int.repr 0) tint)) pg_loop)) tb lc mb ob ->
               ob = Out_normal /\ lc ! SC._gasLevel = Some (Vsingle pg_neg11000)).
    { intros le0 tb lc mb ob Hg0 Hp0 Hb0.
      assert (Hdr : forall la ta lc0 mc0 oc0, la ! SC._gasLevel = Some (Vsingle pg_neg11000) -> la ! SC._p = Some (Vptr b_er o_er) ->
                 exec_stmt function_entry2 ge (PTree.set SC._filler (b1, tarray tuchar 4) empty_env) la m1 (Ssequence (Ssequence (Sset SC._t'1 (Etempvar SC._p (tptr tshort)))
                                (Sset SC._p (Ebinop Oadd (Etempvar SC._t'1 (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort))))
                     (Sset SC._numRegions (Ederef (Etempvar SC._t'1 (tptr tshort)) tshort))) ta lc0 mc0 oc0 ->
                 ta = E0 /\ mc0 = m1 /\ oc0 = Out_normal /\ lc0 ! SC._gasLevel = Some (Vsingle pg_neg11000) /\
                 lc0 ! SC._numRegions = Some (Vint nreg) /\ lc0 ! SC._p = Some (Vptr b_er (Ptrofs.add o_er (Ptrofs.repr 2)))).
      { intros la ta lc0 mc0 oc0 Hga Hpa Hdr0.
        inv Hdr0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
          inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end];
          match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end end].
        match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'1 _) _) _ _ _ _ |- _ => inv Hs; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end] end.
        match goal with Ht1 : exec_stmt _ _ _ _ _ (Sset SC._t'1 _) _ _ _ _ |- _ => inv Ht1 end.
        inv_ev; match goal with Hl0 : _ ! SC._p = Some _ |- _ => rewrite Hpa in Hl0; inv Hl0 end.
        match goal with Hp2 : exec_stmt _ _ _ _ _ (Sset SC._p _) _ _ _ _ |- _ => inv Hp2 end.
        inv_ev; rewrite PTree.gss in *.
        match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
          unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
        match goal with Hn : exec_stmt _ _ _ _ _ (Sset SC._numRegions _) _ _ _ _ |- _ => inv Hn end.
        match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
        match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
        inv_ev; match goal with Hl0 : _ ! SC._t'1 = Some _ |- _ => rewrite PTree.gso, PTree.gss in Hl0 by discriminate; inv Hl0 end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| cbn [access_mode] in *; discriminate | cbn [access_mode] in *; discriminate] end.
        match goal with Ha : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Ha; inv Ha end.
        match goal with Hl0 : Mem.loadv Mint16signed _ (Vptr ?bb ?oo) = Some _ |- _ =>
          unfold Mem.loadv in Hl0; rewrite (Hld_eq Mint16signed bb (Ptrofs.unsigned oo) Hvb_er), Hnld in Hl0; inv Hl0 end.
        match goal with Hx : Some (Vptr _ _) = Some ?vv1, Hy : match ?vv1 with _ => _ end = Some _ |- _ => inv Hx; inv Hy end.
        rewrite ?PTree.gso by discriminate; rewrite ?PTree.gss; repeat split; try reflexivity; [exact Hga |].
        change (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1))) with (Ptrofs.repr 2); rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity. }
      inv Hb0; match goal with Hdr0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
                 destruct (Hdr _ _ _ _ _ Hg0 Hp0 Hdr0) as (-> & -> & Ho & Hga & Hna & Hpa) end; [| congruence].
      match goal with Hsi : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._i _) _) _ _ _ _ |- _ => inv Hsi; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end] end.
      match goal with Hi0 : exec_stmt _ _ _ _ _ (Sset SC._i _) _ _ _ _ |- _ => inv Hi0 end; inv_ev.
      match goal with Hlp0 : exec_stmt _ _ _ ?le_lp _ pg_loop ?t_lp ?le_o ?m_o ?o_lp |- _ => pose proof (pg_loop_no_hit ge _ _ _ _ nreg Hnr Hbd
                      (fun k Hk => match Hall k Hk with ex_intro _ vid (conj Hv Hc) => ex_intro _ vid (conj (eq_trans (Hld_eq Mint16signed _ _ Hvb_er) Hv) Hc) end)
                      (Z.to_nat (Int.signed nreg - 0)) 0 le_lp t_lp le_o m_o o_lp eq_refl ltac:(lia)
                      ltac:(rewrite PTree.gso by discriminate; exact Hga) ltac:(rewrite PTree.gso by discriminate; exact Hna)
                      ltac:(rewrite PTree.gss; reflexivity) ltac:(rewrite PTree.gso by discriminate; exact Hpa) Hlp0) as (_ & _ & Ho' & Hg_out) end.
      exact (conj Ho' Hg_out). } inv H_ifseq.
    + match goal with Hif0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif0 end.
      assert (Hg_out : le0 ! SC._gasLevel = Some (Vsingle pg_neg11000))
        by (destruct b; [match goal with Hb0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => apply Hbr in Hb0; [exact (proj2 Hb0) | rewrite PTree.gso, PTree.gss by discriminate; reflexivity | rewrite PTree.gss; reflexivity] end |
                         match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; rewrite PTree.gso, PTree.gss by discriminate; reflexivity end]).
      match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
      inv_ev; rewrite Hg_out in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
      match goal with Ho : outcome_result_value _ _ _ _ |- _ => unfold outcome_result_value in Ho; change (fn_return SC.f_find_poison_gas_level) with tfloat in Ho;
        destruct Ho as [_ Ho]; cbn [typeof sem_cast] in Ho; inv Ho end; unfold pg_neg11000; reflexivity.
    + match goal with Hif0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif0 end.
      destruct b; [match goal with Hb0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => apply Hbr in Hb0; [destruct Hb0 as [Ho _]; congruence | rewrite PTree.gso, PTree.gss by discriminate; reflexivity | rewrite PTree.gss; reflexivity] end |
                   match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end].
Qed.
