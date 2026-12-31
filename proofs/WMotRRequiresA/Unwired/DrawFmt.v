(* ======================================================================= *)
(* DrawFmt.v (unwired: waits for the drawing calls in the frame,             *)
(* docs/drawing-plan.md) -- int_pow, format_integer and parse_width_field as  *)
(* the HUD calls them: base 10, width at most 2, the formats "%d", "%0d" and  *)
(* "%02d".  format_integer writes dest[0 .. 14] and the length and nothing    *)
(* else, for every n: 10^12 mod 2^32 > 2^31 ends the digit count at 12.       *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require print.
From SM64.Proofs.WMotRRequiresA Require Import WpKit.
From SM64.Proofs.WMotRRequiresA Require Import DrawPool.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module PR := print.

(* what is left to run, folded: the goal of a long run stays small *)
Definition kq (ge : genv) (e : env) (b : statement) (Q : post) : post := fun o L m => match o with Out_normal => wp ge e b Q L m | _ => Q o L m end.
Definition kc (ge : genv) (e : env) (a b : statement) (Q : post) : post := fun o L m =>
  match o with Out_normal => wp ge e (Sloop a b) Q L m | Out_break => Q Out_normal L m | Out_return _ => Q o L m | Out_continue => False end.
Definition kb (ge : genv) (e : env) (a b : statement) (Q : post) : post := fun o L m =>
  match o with Out_normal | Out_continue => wp ge e b (kc ge e a b Q) L m | Out_break => Q Out_normal L m | Out_return _ => Q o L m end.
Lemma wp_unroll : forall ge e a b (Q : post) L m, wp ge e a (kb ge e a b Q) L m -> wp ge e (Sloop a b) Q L m.
Proof.
  intros ge e a b Q L m H le t le' m' out A X. inv X.
  - match goal with X : exec_stmt _ _ _ _ _ a _ _ _ _ |- _ => destruct (H _ _ _ _ _ A X) as (L1 & A1 & K) end. exists L1. split; [ exact A1 | ].
    match goal with O : out_break_or_return _ _ |- _ => inv O; exact K end.
  - match goal with X : exec_stmt _ _ _ _ _ a _ _ _ _ |- _ => destruct (H _ _ _ _ _ A X) as (L1 & A1 & K) end.
    match goal with O : out_normal_or_continue _ |- _ => inv O end;
      match goal with X : exec_stmt _ _ _ _ _ b _ _ _ _ |- _ => destruct (K _ _ _ _ _ A1 X) as (L2 & A2 & K2) end; exists L2; (split; [ exact A2 | ]);
      match goal with O : out_break_or_return _ _ |- _ => inv O; exact K2 end.
  - match goal with X : exec_stmt _ _ _ _ _ a _ _ _ _ |- _ => destruct (H _ _ _ _ _ A X) as (L1 & A1 & K) end.
    match goal with O : out_normal_or_continue _ |- _ => inv O end;
      match goal with X : exec_stmt _ _ _ _ _ b _ _ _ _ |- _ => destruct (K _ _ _ _ _ A1 X) as (L2 & A2 & K2) end;
      match goal with X : exec_stmt _ _ _ _ _ (Sloop a b) _ _ _ _ |- _ => exact (K2 _ _ _ _ _ A2 X) end.
Qed.

(* closed ints in the goal, as literals *)
Ltac isz z := lazymatch z with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac cint t := let z := eval vm_compute in (Int.unsigned t) in isz z;
  lazymatch t with Int.repr z => fail | _ => idtac end;
  replace t with (Int.repr z) by (apply Int.same_if_eq; vm_compute; reflexivity).
Ltac cb t := let r := eval vm_compute in t in lazymatch r with true => idtac | false => idtac end; change t with r.
Ltac nrm := repeat match goal with
  | |- context [Int.sign_ext ?n ?a] => cint (Int.sign_ext n a)
  | |- context [Int.zero_ext ?n ?a] => cint (Int.zero_ext n a)
  | |- context [Int.add ?a ?b] => cint (Int.add a b)
  | |- context [Int.sub ?a ?b] => cint (Int.sub a b)
  | |- context [Int.mul ?a ?b] => cint (Int.mul a b)
  | |- context [Int.eq ?a ?b] => cb (Int.eq a b)
  | |- context [Int.lt ?a ?b] => cb (Int.lt a b) end.

(* a; b with P between them *)
Ltac mid P := lazymatch goal with |- wp ?g ?e (Ssequence ?a ?b) ?Q ?L ?m => apply (wp_mid g e a b (fun o L1 m1 => o = Out_normal /\ P L1 m1) Q L m); [ | try (let mx := fresh "mx" in rename m1 into mx); intros ? L1 m1 (-> & HP) ] end.
(* char op int *)
Lemma uc_bin : forall ge op a b r v m, ibin op a b = Some r -> sem_binary_operation ge op (Vint a) tuchar (Vint b) tint m = Some v -> v = Vint r.
Proof.
  intros ge op a b r v m R H.
  assert (E : sem_binary_operation ge op (Vint a) tuchar (Vint b) tint m = ires op a b) by (destruct op; first [ discriminate R | reflexivity ]).
  rewrite E in H. exact (ires_ok _ _ _ _ _ R H).
Qed.
(* char pointer plus or minus int *)
Lemma eqm_of_ints : forall j, -2147483648 <= j <= 2147483647 -> Ptrofs.eqm (Ptrofs.unsigned (Ptrofs.of_ints (Int.repr j))) j.
Proof. intros j H. unfold Ptrofs.of_ints. rewrite Int.signed_repr by num. apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. Qed.
Lemma c_add : forall ge b z j m v, -2147483648 <= j <= 2147483647 ->
  sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr z)) (tptr tuchar) (Vint (Int.repr j)) tint m = Some v -> v = Vptr b (Ptrofs.repr (z + j)).
Proof.
  intros ge b z j m v Hj H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; [ apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | ].
  rewrite Ptrofs.mul_commut. change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_one. exact (eqm_of_ints j Hj).
Qed.
Lemma c_sub : forall ge b z j m v, -2147483648 <= j <= 2147483647 ->
  sem_binary_operation ge Osub (Vptr b (Ptrofs.repr z)) (tptr tuchar) (Vint (Int.repr j)) tint m = Some v -> v = Vptr b (Ptrofs.repr (z - j)).
Proof.
  intros ge b z j m v Hj H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sub; [ apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | ].
  rewrite Ptrofs.mul_commut. change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_one. exact (eqm_of_ints j Hj).
Qed.
Ltac cp := let v := fresh "v" in let E := fresh "E" in intros v E; first [ apply c_add in E | apply c_sub in E ]; [ subst v; evs | lia ].
Ltac bv1 := let v := fresh "v" in let E := fresh "E" in intros v E; eapply uc_bin in E; [ | reflexivity ]; subst v; evs.
(* a value that does not matter *)
Ltac av := repeat lazymatch goal with |- sem_cast _ _ _ _ = _ -> _ => intros _ | |- sem_binary_operation _ _ _ _ _ _ _ = _ -> _ => intros _ | |- forall _ : val, _ => intros ? | |- cst _ _ _ _ _ => apply cst_any | |- bop _ _ _ _ _ _ _ _ => apply bop_any end.
Section FMT.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hpow : forall b fd, Genv.find_symbol ge PR._int_pow = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal PR.f_int_pow.

  Theorem pow_ok : forall m k t m' v, 0 <= k <= 100 ->
    eval_funcall function_entry2 ge m (Internal PR.f_int_pow) [Vint (Int.repr 10); Vint (Int.repr k)] t m' v -> m' = m /\ v = Vint (Int.repr (10 ^ k)).
  Proof.
    intros m k t m' v Hk H. fstart PR.f_int_pow. stps.
    apply (wp_loop _ _ (fun L m1 => m1 = m /\ exists j, 0 <= j <= k /\ fnd L PR._n = Some (Vint (Int.repr 10)) /\ fnd L PR._exponent = Some (Vint (Int.repr k))
      /\ fnd L PR._i = Some (Vint (Int.repr j)) /\ fnd L PR._result = Some (Vint (Int.repr (10 ^ j))))).
    { split; [ reflexivity | ]. exists 0. split; [ lia | ]. evs. repeat split; reflexivity. }
    intros L m1 (-> & j & Hj & F1 & F2 & F3 & F4).
    apply (wp_weak _ _ _ _ _ [(PR._n, Vint (Int.repr 10)); (PR._exponent, Vint (Int.repr k)); (PR._i, Vint (Int.repr j)); (PR._result, Vint (Int.repr (10 ^ j)))]);
      [ apply fnd_all; repeat constructor; assumption | ]. clear L F1 F2 F3 F4.
    stps. rewrite lt_repr by lia. destruct (Z.ltb_spec j k) as [ C | C ]; evs.
    - stps. split; [ reflexivity | ]. exists (j + 1). split; [ lia | ]. evs. repeat split; [ rewrite add_repr; reflexivity | ].
      do 2 f_equal. rewrite Z.pow_add_r by lia. change (10 ^ 1) with 10. unfold Int.mul. apply Int.eqm_samerepr.
      rewrite (Z.mul_comm (10 ^ j)). apply Int.eqm_mult; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
    - stps. unfold Post, retQ. evs. replace j with k by lia. split; reflexivity.
  Qed.

  Lemma ldp : forall m b z v ch, Mem.load ch m b z = Some v -> Mem.valid_block m b.
  Proof. intros m b z v ch L. apply (Mem.valid_access_valid_block _ ch _ z). apply Mem.valid_access_implies with Readable; [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ]. Qed.
  Lemma un_st : forall (P : block -> Z -> Prop) ch m m1 m2 b z v, Mem.unchanged_on P m m1 -> Mem.store ch m1 b z v = Some m2 ->
    (forall i, z <= i < z + size_chunk ch -> ~ P b i) -> Mem.unchanged_on P m m2.
  Proof. intros P ch m m1 m2 b z v U S H. apply (Mem.unchanged_on_trans _ _ _ _ U). exact (Mem.store_unchanged_on _ _ _ _ _ _ _ S H). Qed.
  Lemma osub : forall b o t a i m v, sem_binary_operation ge Osub (Vptr b o) (Tpointer (Tint I8 t noattr) a) (Vint i) tint m = Some v -> v = Vptr b (Ptrofs.sub o (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints i))).
  Proof. intros b o t a i m v H. destruct t; cbn in H; injection H as <-; reflexivity. Qed.

  (* what format_integer may write: the length and dest[0 .. 14] *)
  Definition FP (pb : block) (d : Z) (bl : block) (b : block) (z : Z) : Prop := b <> bl /\ ~ (b = pb /\ d <= z < d + 15).
  Definition padl : statement := Ssequence (Sset PR._len (Econst_int (Int.repr 0) tint))
    (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar PR._len tint) (Ebinop Osub (Etempvar PR._width tuchar) (Etempvar PR._numDigits tint) tint) tint) Sskip Sbreak)
        (Sassign (Ederef (Ebinop Oadd (Etempvar PR._dest (tptr tuchar)) (Etempvar PR._len tint) (tptr tuchar)) tuchar) (Etempvar PR._pad tuchar)))
      (Sset PR._len (Ebinop Oadd (Etempvar PR._len tint) (Econst_int (Int.repr 1) tint) tint))).
  Section BODY.
  Variables (m : mem) (pb bl : block) (d w : Z).
  Hypothesis Hd : 0 <= d <= 4294967250.
  Hypothesis Hw : 0 <= w <= 2.
  Notation U := (Mem.unchanged_on (FP pb d bl) m).
  Lemma Od : forall m1 m2 z v1, U m1 -> Mem.store Mint8unsigned m1 pb z v1 = Some m2 -> d <= z < d + 15 -> U m2.
  Proof. intros m1 m2 z v1 H S Hz. apply (un_st _ _ _ _ _ _ _ _ H S). intros i Hi (_ & N). cbn [size_chunk] in Hi. apply N. split; [ reflexivity | lia ]. Qed.
  (* what the body knows: n, the sign flag, numDigits and len *)
  Definition EL (n : int) (g k l : Z) : lenv := [(PR._n, Vint n); (PR._base, Vint (Int.repr 10)); (PR._dest, Vptr pb (Ptrofs.repr d)); (PR._totalLength, Vptr bl Ptrofs.zero);
    (PR._width, Vint (Int.repr w)); (PR._negative, Vint (Int.repr g)); (PR._len, Vint (Int.repr l)); (PR._numDigits, Vint (Int.repr k))].
  Definition OK (P : lenv -> Prop) : post := fun o L1 m1 => o = Out_normal /\ U m1 /\ P L1.
  Lemma pad_ok : forall n g k l m1, U m1 -> 0 <= k < w -> wp ge empty_env padl (OK (lsub (EL n g k (w - k)))) (EL n g k l) m1.
  Proof.
    intros n g k l m1 H Hk. unfold padl, EL. stp. stp.
    apply (wp_loop _ _ (fun L m1 => U m1 /\ exists j, 0 <= j <= w - k /\ lsub (EL n g k j) L)).
    { split; [ exact H | ]. exists 0. split; [ lia | unfold EL; known ]. }
    clear m1 H. intros L m1 (H & j & Hj & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L. unfold EL. stps. bv1.
    rewrite sub_repr, lt_repr by lia. destruct (Z.ltb_spec j (w - k)) as [ C | C ]; evs; stps.
    - cp. split; [ reflexivity | ]. av. intros m2 S. ofs S. stps. split; [ apply (Od _ _ _ _ H S); lia | ].
      exists (j + 1). split; [ lia | rewrite add_repr; unfold EL; known ].
    - unfold OK. split; [ reflexivity | split; [ exact H | replace (w - k) with j by lia; unfold EL; known ] ].
  Qed.
  End BODY.

  Lemma sgn_neg : forall n, Int.lt n Int.zero = true -> 0 <= Int.unsigned (Int.neg n) <= 2147483648.
  Proof.
    intros n H. unfold Int.lt in H. destruct (zlt (Int.signed n) (Int.signed Int.zero)) as [ C | C ]; [ | discriminate H ]. rewrite Int.signed_zero in C.
    pose proof (Int.signed_range n) as R. change Int.min_signed with (-2147483648) in R.
    assert (E : Int.neg n = Int.repr (- Int.signed n)) by (rewrite <- (Int.repr_signed n) at 1; apply Int.neg_repr).
    rewrite E, Int.unsigned_repr by num. lia.
  Qed.
  Lemma sgn_pos : forall n, Int.lt n Int.zero = false -> 0 <= Int.unsigned n <= 2147483648.
  Proof.
    intros n H. unfold Int.lt in H. destruct (zlt (Int.signed n) (Int.signed Int.zero)) as [ C | C ]; [ discriminate H | ]. rewrite Int.signed_zero in C.
    pose proof (Int.signed_range n) as R. rewrite <- (Int.repr_signed n), Int.unsigned_repr by num. num.
  Qed.
  Lemma u_gt : forall a b m v, sem_binary_operation ge Ogt (Vint a) tuint (Vint b) tuint m = Some v -> v = Vint (b2i (Int.ltu b a)).
  Proof. intros a b m v H. assert (E : sem_binary_operation ge Ogt (Vint a) tuint (Vint b) tuint m = Some (Val.of_bool (Int.ltu b a))) by reflexivity.
    rewrite E in H. injection H as <-. destruct (Int.ltu b a); reflexivity. Qed.
  Theorem fmt_ok : forall m n pb d bl w zp t m' v, 0 <= d <= 4294967250 -> 0 <= w <= 2 ->
    eval_funcall function_entry2 ge m (Internal PR.f_format_integer) [Vint n; Vint (Int.repr 10); Vptr pb (Ptrofs.repr d); Vptr bl Ptrofs.zero; Vint (Int.repr w); Vint zp] t m' v ->
    Mem.unchanged_on (FP pb d bl) m m'.
  Proof.
    intros m n pb d bl w zp t m' v Hd Hw H. fstart PR.f_format_integer. do 6 stp.
    mid (fun (L1 : lenv) (m1 : mem) => m1 = m /\ lsub (EL pb bl d w n 0 0 0) L1).
    { apply wp_if_any; apply wp_set_any; intros vp; (split; [ reflexivity | split; [ reflexivity | nrm; unfold EL; known ] ]). }
    destruct HP as (-> & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1.
    mid (fun (L1 : lenv) (m1 : mem) => Mem.unchanged_on (FP pb d bl) m m1 /\ lsub [(PR._totalLength, Vptr bl Ptrofs.zero)] L1).
    2: { destruct HP as (U & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. stps. intros v1 E1. evs. stps. split; [ reflexivity | ]. av. intros m2 S.
         unfold Post, retQ. evs. apply (un_st _ _ _ _ _ _ _ _ U S). intros i Hi (N & _). exact (N eq_refl). }
    clear Post. pose proof (Mem.unchanged_on_refl (FP pb d bl) m) as U0. unfold EL. stp. rewrite negb_involutive. destruct (Int.eq n (Int.repr 0)) eqn:En.
    - (* n = 0 *)
      stp. stp.
      mid (fun (L1 : lenv) (m1 : mem) => Mem.unchanged_on (FP pb d bl) m m1 /\ exists l, 0 <= l <= 2 /\ lsub (EL pb bl d w n 0 1 l) L1).
      { stp. bv1. rewrite lt_repr by lia. destruct (Z.ltb_spec 1 w) as [ C | C ]; evs.
        - eapply wp_impl; [ exact (pad_ok m pb bl d w Hd Hw n 0 1 0 m U0 ltac:(lia)) | ]. intros o L1 m1 (-> & U1 & HL). split; [ reflexivity | split; [ exact U1 | ] ].
          exists (w - 1). split; [ lia | exact HL ].
        - stps. split; [ reflexivity | split; [ exact U0 | ] ]. exists 0. split; [ lia | unfold EL; known ]. }
      destruct HP as (U & l & Hl & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. unfold EL. stps. cp. split; [ reflexivity | ]. av. intros m2 S. ofs S.
      split; [ reflexivity | split; [ apply (Od m pb bl d _ _ _ _ U S); lia | known ] ].
    - mid (fun (L1 : lenv) (m1 : mem) => m1 = m /\ exists n' g, 0 <= Int.unsigned n' <= 2147483648 /\ 0 <= g <= 1 /\ lsub (EL pb bl d w n' g 0 0) L1).
      { stp. change (Int.repr 0) with Int.zero at 1. destruct (Int.lt n Int.zero) eqn:Sn; evs; stps.
        - intros v1 E1. cbn in E1. injection E1 as <-. evs. stps. nrm. split; [ reflexivity | split; [ reflexivity | ] ]. exists (Int.neg n), 1.
          split; [ exact (sgn_neg n Sn) | split; [ lia | unfold EL; known ] ].
        - split; [ reflexivity | split; [ reflexivity | ] ]. exists n, 0. split; [ exact (sgn_pos n Sn) | split; [ lia | unfold EL; known ] ]. }
      destruct HP as (-> & n' & g & Hn & Hg & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1 n En.
      mid (fun (L1 : lenv) (m1 : mem) => m1 = m /\ exists k, 0 <= k <= 12 /\ lsub (EL pb bl d w n' g k 0) L1).
      { apply (wp_loop _ _ (fun L m1 => m1 = m /\ exists k, 0 <= k <= 12 /\ lsub (EL pb bl d w n' g k 0) L)).
        { split; [ reflexivity | ]. exists 0. split; [ lia | unfold EL; known ]. }
        intros L m1 (-> & k & Hk & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L. unfold EL. stps.
        intros vr m1 (b & fd & t0 & F1 & F2 & Ev). rewrite (Hpow _ _ F1 F2) in Ev. apply pow_ok in Ev; [ | lia ]. destruct Ev as (-> & ->). evs. stps.
        intros v2 E2. apply u_gt in E2. subst v2. evs.
        destruct (Int.ltu n' (Int.repr (10 ^ k))) eqn:Lt; evs; stps.
        - split; [ reflexivity | split; [ reflexivity | ] ]. exists k. split; [ exact Hk | unfold EL; known ].
        - split; [ reflexivity | ]. exists (k + 1). split; [ | rewrite add_repr; unfold EL; known ].
          assert (k <> 12); [ | lia ]. intros ->. unfold Int.ltu in Lt. change (Int.unsigned (Int.repr (10 ^ 12))) with 3567587328 in Lt.
          destruct (zlt (Int.unsigned n') 3567587328); [ discriminate Lt | lia ]. }
      destruct HP as (-> & k & Hk & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1.
      mid (fun (L1 : lenv) (m1 : mem) => Mem.unchanged_on (FP pb d bl) m m1 /\ exists l, 0 <= l <= 2 /\ lsub (EL pb bl d w n' g k l) L1).
      { unfold EL. stp. bv1. rewrite lt_repr by lia. destruct (Z.ltb_spec k w) as [ C | C ]; evs.
        - mid (fun (L1 : lenv) (m1 : mem) => Mem.unchanged_on (FP pb d bl) m m1 /\ lsub (EL pb bl d w n' g k (w - k)) L1).
          { exact (pad_ok m pb bl d w Hd Hw n' g k 0 m U0 ltac:(lia)). }
          destruct HP as (U & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. unfold EL. apply wp_if_any; stps; (split; [ reflexivity | split; [ exact U | ] ]).
          + exists (w - k - 1). split; [ lia | rewrite sub_repr; unfold EL; known ].
          + exists (w - k). split; [ lia | unfold EL; known ].
        - stps. split; [ reflexivity | split; [ exact U0 | ] ]. exists 0. split; [ lia | unfold EL; known ]. }
      destruct HP as (U & l & Hl & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1.
      mid (fun (L1 : lenv) (m1 : mem) => Mem.unchanged_on (FP pb d bl) m m1 /\ exists l, 0 <= l <= 3 /\ lsub (EL pb bl d w n' g k l) L1).
      { unfold EL. apply wp_if_any; stps.
        - cp. split; [ reflexivity | ]. av. intros m2 S. ofs S. stps. split; [ reflexivity | split; [ apply (Od m pb bl d _ _ _ _ U S); lia | ] ].
          exists (l + 1). split; [ lia | rewrite add_repr; unfold EL; known ].
        - split; [ reflexivity | split; [ exact U | ] ]. exists l. split; [ lia | unfold EL; known ]. }
      clear U l Hl. destruct HP as (U & l & Hl & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. unfold EL. stps.
      set (LI := fun i => [(PR._base, Vint (Int.repr 10)); (PR._dest, Vptr pb (Ptrofs.repr d)); (PR._totalLength, Vptr bl Ptrofs.zero);
        (PR._len, Vint (Int.repr l)); (PR._numDigits, Vint (Int.repr k)); (PR._i, Vint (Int.repr i))]).
      apply (wp_loop _ _ (fun L m1 => Mem.unchanged_on (FP pb d bl) m m1 /\ exists i, -1 <= i <= k - 1 /\ lsub (LI i) L)).
      { split; [ exact U | ]. exists (k - 1). split; [ lia | rewrite sub_repr; unfold LI; known ]. }
      clear m1 U. intros L m1 (U & i & Hi & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L. unfold LI. stps.
      rewrite lt_repr by lia. destruct (Z.ltb_spec i 0) as [ C | C ]; evs; stps.
      + split; [ reflexivity | split; [ exact U | known ] ].
      + intros vr m2 (b & fd & t0 & F1 & F2 & Ev). rewrite (Hpow _ _ F1 F2) in Ev. apply pow_ok in Ev; [ | lia ]. destruct Ev as (-> & ->). evs. stp. stp.
        apply wp_set_any. intros vd. evs.
        apply (wp_mid _ _ _ _ (fun o L1 m2 => o = Out_normal /\ Mem.unchanged_on (FP pb d bl) m m2 /\ lsub (LI i) L1)).
        * apply wp_if_any; stps; cp; rewrite sub_repr; cp; cp; (split; [ reflexivity | ]); av; intros m2 S; ofs S;
            (split; [ reflexivity | split; [ apply (Od m pb bl d _ _ _ _ U S); lia | unfold LI; known ] ]).
        * intros o L1 m2 (-> & U2 & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. unfold LI. apply wp_set_any. intros vn. evs. stps.
          split; [ exact U2 | ]. exists (i - 1). split; [ lia | rewrite sub_repr; unfold LI; known ].
  Qed.
  (* its first test reads n as an int *)
  Lemma fmt_int : forall m vn vs t m' v, eval_funcall function_entry2 ge m (Internal PR.f_format_integer) (vn :: vs) t m' v -> length vs = 5%nat -> exists n, vn = Vint n.
  Proof.
    intros m vn vs t m' v H Lv. do 5 (destruct vs as [ | ? vs ]; [ discriminate Lv | ]). destruct vs; [ | discriminate Lv ].
    destruct vn; try (eexists; reflexivity).
    all: fstart PR.f_format_integer; do 6 stp; apply wp_seq; apply wp_if_any; apply wp_set_any; intros vp; evs; do 2 stp; intros ? E2; discriminate E2.
  Qed.
End FMT.

(* one step of a run whose ints and offsets are all known: ld loads in the context, blocks apart by hypothesis *)
Ltac cptr := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-;
  repeat match goal with |- context [Vptr ?b ?o] => lazymatch o with Ptrofs.repr _ => fail | Ptrofs.zero => fail | _ => idtac end;
    let z := eval vm_compute in (Ptrofs.unsigned o) in isz z; replace o with (Ptrofs.repr z) by (apply Ptrofs.same_if_eq; vm_compute; reflexivity) end.
Ltac ub := let v := fresh "v" in let E := fresh "E" in intros v E;
  match type of E with sem_binary_operation _ ?op (Vint ?a) _ (Vint ?b) _ _ = Some ?v => change (ires op a b = Some v) in E; eapply ires_ok in E; [ | reflexivity ]; subst v end.
Ltac uca := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-.
Ltac clm m := repeat match goal with K : Mem.load _ m _ _ = _ |- _ => clear K end.
(* H : P b i is absurd for the block or byte i just stored *)
Ltac offP H := destruct H as (? & ? & ? & ?); solve [ congruence | contradiction ].
(* the store S: the invariant U : unchanged_on P m0 m, the cell itself, the other known cells *)
Ltac sts := let m1 := fresh "m" in let S := fresh "S" in let K := fresh "K" in intros m1 S; ofs S; carry S;
  pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K; revert K; nrm; intros K;
  match type of S with Mem.store _ ?m _ _ _ = _ => clm m;
    match goal with U : Mem.unchanged_on ?P ?m0 m |- _ => let U' := fresh "U" in
      assert (U' : Mem.unchanged_on P m0 m1) by (apply (un_st _ _ _ _ _ _ _ _ U S); let H := fresh in intros ? _ H; offP H); clear U S end end.
Ltac cst1 := first [ progress nrm | lazymatch goal with
  | |- wp ?g ?e (Ssequence ?a ?b) ?Q ?L ?m => apply (wp_seq g e a b Q L m); change (wp g e a (kq g e b Q) L m)
  | |- wp _ _ (Sloop _ _) _ _ _ => apply wp_unroll
  | |- kq _ _ _ _ _ _ _ => unfold kq
  | |- kc _ _ _ _ _ _ _ _ => unfold kc
  | |- kb _ _ _ _ _ _ _ _ => unfold kb
  | |- wp _ _ _ _ _ _ => stp
  | |- forall _, Mem.load _ _ _ _ = Some _ -> _ => ldk
  | |- forall _, sem_binary_operation _ _ (Vptr _ _) _ _ _ _ = Some _ -> _ => cptr
  | |- forall _, sem_binary_operation _ _ (Vint _) _ (Vint _) _ _ = Some _ -> _ => ub
  | |- forall _, sem_cast _ _ _ _ = Some _ -> _ => uca
  | |- forall _, sem_unary_operation _ _ _ _ = Some _ -> _ => uca
  | |- vK _ _ _ _ => unfold vK
  | |- Full = Full /\ _ => split; [ reflexivity | ]
  | |- forall _, Mem.store _ _ _ _ _ = Some _ -> _ => sts end ]; evs.

(* the three formats, with srcIndex, width and zeroPad after the call at srcIndex 1 *)
Definition PW : list (list Z * (Z * Z * Z)) := [([37; 100; 0], (1, 0, 0)); ([37; 48; 100; 0], (2, 0, 1)); ([37; 48; 50; 100; 0], (3, 2, 1))].
Section PARSE.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Definition bytes (m : mem) (b : block) (l : list Z) : Prop := forall k c, nth_error l k = Some c -> Mem.load Mint8unsigned m b (Z.of_nat k) = Some (Vint (Int.repr c)).
  Definition P3 (m : mem) (bi bw bz b : block) (_ : Z) : Prop := Mem.valid_block m b /\ b <> bi /\ b <> bw /\ b <> bz.
  Theorem parse_ok : forall m bs bi bw bz l i w z t m' v, In (l, (i, w, z)) PW -> bytes m bs l ->
    bs <> bi -> bs <> bw -> bs <> bz -> bi <> bw -> bi <> bz -> bw <> bz ->
    Mem.load Mint32 m bi 0 = Some (Vint (Int.repr 1)) -> Mem.load Mint8unsigned m bw 0 = Some (Vint (Int.repr 0)) -> Mem.load Mint8signed m bz 0 = Some (Vint (Int.repr 0)) ->
    eval_funcall function_entry2 ge m (Internal PR.f_parse_width_field) [Vptr bs Ptrofs.zero; Vptr bi Ptrofs.zero; Vptr bw Ptrofs.zero; Vptr bz Ptrofs.zero] t m' v ->
    Mem.unchanged_on (P3 m bi bw bz) m m' /\ Mem.load Mint32 m' bi 0 = Some (Vint (Int.repr i)) /\ Mem.load Mint8unsigned m' bw 0 = Some (Vint (Int.repr w))
      /\ Mem.load Mint8signed m' bz 0 = Some (Vint (Int.repr z)).
  Proof.
    intros m bs bi bw bz l i w z t m' v Il By N1 N2 N3 N4 N5 N6 Li Lw Lz H.
    pattern v, m'. match goal with |- ?Q v m' => refine (fn_wpv ge _ _ _ _ _ _ Q H _) end. clear H v m' t.
    intros e m1 Al. inv Al. match goal with X : alloc_variables _ _ _ _ _ _ |- _ => inv X end.
    match goal with A : Mem.alloc _ _ _ = (_, ?b) |- _ => rename b into bd; rename A into Al end.
    pose proof (Mem.alloc_unchanged_on (P3 m bi bw bz) _ _ _ _ _ Al) as U.
    assert (Kd : forall ch b x vl, Mem.load ch m b x = Some vl -> b <> bd /\ Mem.load ch m1 b x = Some vl).
    { intros ch b x vl L. split; [ | rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Al _ _ _ (ldp _ _ _ _ _ L)); exact L ].
      intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Al (ldp _ _ _ _ _ L)). }
    assert (Vd : ~ Mem.valid_block m bd) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al).
    apply Kd in Li as (D1 & Li). apply Kd in Lw as (D2 & Lw). apply Kd in Lz as (D3 & Lz).
    assert (D4 : bs <> bd). { destruct Il as [ E | [ E | [ E | [] ] ] ]; injection E as <- _ _ _; exact (proj1 (Kd _ _ _ _ (By 0%nat _ eq_refl))). }
    assert (Fin : forall m2 mf, Mem.unchanged_on (P3 m bi bw bz) m m2 -> Mem.load Mint32 m2 bi 0 = Some (Vint (Int.repr i)) -> Mem.load Mint8unsigned m2 bw 0 = Some (Vint (Int.repr w)) ->
      Mem.load Mint8signed m2 bz 0 = Some (Vint (Int.repr z)) -> Mem.free_list m2 (blocks_of_env ge (PTree.set PR._digits (bd, tarray tschar 12) empty_env)) = Some mf ->
      Mem.unchanged_on (P3 m bi bw bz) m mf /\ Mem.load Mint32 mf bi 0 = Some (Vint (Int.repr i)) /\ Mem.load Mint8unsigned mf bw 0 = Some (Vint (Int.repr w)) /\ Mem.load Mint8signed mf bz 0 = Some (Vint (Int.repr z))).
    { intros m2 mf U2 L1 L2 L3 Fr. change (blocks_of_env ge (PTree.set PR._digits (bd, tarray tschar 12) empty_env)) with [(bd, 0, 12)] in Fr. cbn [Mem.free_list] in Fr.
      destruct (Mem.free m2 bd 0 12) eqn:Fe; [ | discriminate Fr ]. injection Fr as ->. split.
      - apply (Mem.unchanged_on_trans _ _ _ _ U2). apply (Mem.free_unchanged_on _ _ _ _ _ _ Fe). intros x _ (V & _). exact (Vd V).
      - repeat split; rewrite (Mem.load_free _ _ _ _ _ Fe) by (left; congruence); assumption. }
    set (Post := retQ (fn_return PR.f_parse_width_field) _).
    assert (Pn : forall L m2, Mem.unchanged_on (P3 m bi bw bz) m m2 -> Mem.load Mint32 m2 bi 0 = Some (Vint (Int.repr i)) -> Mem.load Mint8unsigned m2 bw 0 = Some (Vint (Int.repr w)) ->
      Mem.load Mint8signed m2 bz 0 = Some (Vint (Int.repr z)) -> Post Out_normal L m2 /\ Post (Out_return None) L m2)
      by (intros L m2 A1 A2 A3 A4; split; intros mf Fr; exact (Fin m2 mf A1 A2 A3 A4 Fr)).
    clearbody Post. clear Fin Al.
    unfold PR.f_parse_width_field. cbn [fn_body fn_params]. evs. change Ptrofs.zero with (Ptrofs.repr 0).
    destruct Il as [ E | [ E | [ E | [] ] ] ]; injection E as <- <- <- <-.
    - pose proof (proj2 (Kd _ _ _ _ (By 0%nat _ eq_refl))) as B0. pose proof (proj2 (Kd _ _ _ _ (By 1%nat _ eq_refl))) as B1. pose proof (proj2 (Kd _ _ _ _ (By 2%nat _ eq_refl))) as B2.
      clear By Kd. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *. repeat cst1. first [ refine (proj1 (Pn _ _ _ _ _ _)) | refine (proj2 (Pn _ _ _ _ _ _)) ]; assumption.
    - pose proof (proj2 (Kd _ _ _ _ (By 0%nat _ eq_refl))) as B0. pose proof (proj2 (Kd _ _ _ _ (By 1%nat _ eq_refl))) as B1. pose proof (proj2 (Kd _ _ _ _ (By 2%nat _ eq_refl))) as B2. pose proof (proj2 (Kd _ _ _ _ (By 3%nat _ eq_refl))) as B3.
      clear By Kd. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *. repeat cst1. first [ refine (proj1 (Pn _ _ _ _ _ _)) | refine (proj2 (Pn _ _ _ _ _ _)) ]; assumption.
    - pose proof (proj2 (Kd _ _ _ _ (By 0%nat _ eq_refl))) as B0. pose proof (proj2 (Kd _ _ _ _ (By 1%nat _ eq_refl))) as B1. pose proof (proj2 (Kd _ _ _ _ (By 2%nat _ eq_refl))) as B2. pose proof (proj2 (Kd _ _ _ _ (By 3%nat _ eq_refl))) as B3. pose proof (proj2 (Kd _ _ _ _ (By 4%nat _ eq_refl))) as B4.
      clear By Kd. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *. repeat cst1. first [ refine (proj1 (Pn _ _ _ _ _ _)) | refine (proj2 (Pn _ _ _ _ _ _)) ]; assumption.
  Qed.
End PARSE.
