(* ====================================================================== *)
(* TailPe.v -- (part of post_keep): a piece of straight Clight            *)
(* whose branches test bits of one short temp (cur_obj_update's objFlags), *)
(* run as a FUNCTION with that temp as its parameter and the decided      *)
(* branches cut out.  So the whole-body walkers (ObjSelf's own-slot frame, *)
(* NvTab's stored values) apply to the tail of cur_obj_update, from any   *)
(* temps, under what is known of the flags.                               *)
(* ====================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Proofs.WMotRRequiresA Require RenderAnim.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module RA := RenderAnim.

Definition mi (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.
Lemma mi_in : forall x l, mi x l = true <-> In x l.
Proof.
  intros x l. unfold mi. rewrite existsb_exists. split.
  - intros (y & H & E). apply Pos.eqb_eq in E. subst. exact H.
  - intros H. exists x. split; [ exact H | apply Pos.eqb_refl ].
Qed.

Fixpoint tm (ds : list ident) (a : expr) : bool :=
  match a with
  | Etempvar t _ => mi t ds
  | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Ederef a1 _ | Efield a1 _ _ => tm ds a1
  | Ebinop _ a1 a2 _ => tm ds a1 && tm ds a2
  | _ => true
  end.

Section PE.
  Variable OF : ident.
  Variable kb : Z -> option bool.

  Definition bitc (a : expr) : option int :=
    match a with
    | Ebinop Oand (Etempvar x (Tint I16 Signed _)) (Ebinop Oshl (Econst_int one (Tint I32 Signed _)) (Econst_int k (Tint I32 Signed _)) (Tint I32 Signed _)) (Tint I32 Signed _) =>
        if Pos.eqb x OF && Int.eq one Int.one && Int.ltu k Int.iwordsize then Some k else None
    | _ => None
    end.
  Definition known (a : expr) : option bool :=
    match bitc a with Some k => kb (Int.unsigned k) | None => None end.

  Fixpoint pe (ds : list ident) (s : statement) : option (statement * list ident) :=
    match s with
    | Sskip => Some (Sskip, ds)
    | Sset t a => if tm ds a && negb (Pos.eqb t OF) then Some (Sset t a, t :: ds) else None
    | Sassign l r => if tm ds l && tm ds r then Some (Sassign l r, ds) else None
    | Scall o a al =>
        if tm ds a && forallb (tm ds) al && match o with Some t => negb (Pos.eqb t OF) | None => true end
        then Some (Scall o a al, match o with Some t => t :: ds | None => ds end) else None
    | Ssequence a b =>
        match pe ds a with
        | Some (a', d1) => match pe d1 b with Some (b', d2) => Some (Ssequence a' b', d2) | None => None end
        | None => None
        end
    | Sifthenelse c a b =>
        if tm ds c then
          match known c with
          | Some true => pe ds a
          | Some false => pe ds b
          | None => match pe ds a, pe ds b with
                    | Some (a', _), Some (b', _) => Some (Sifthenelse c a' b', ds)
                    | _, _ => None
                    end
          end
        else None
    | _ => None
    end.

  Lemma pe_incl : forall s ds s' d', pe ds s = Some (s', d') -> incl ds d'.
  Proof using Type.
    induction s; intros ds s' d' H; cbn [pe] in H; try discriminate H.
    - injection H as _ <-. apply incl_refl.
    - destruct (_ && _); [ injection H as _ <-; apply incl_refl | discriminate H ].
    - destruct (_ && _); [ injection H as _ <-; apply incl_tl, incl_refl | discriminate H ].
    - destruct (_ && _); [ injection H as _ <-; destruct o; [ apply incl_tl | ]; apply incl_refl | discriminate H ].
    - destruct (pe ds s1) as [[a' d1] |] eqn:E1; [ | discriminate H ].
      destruct (pe d1 s2) as [[b' d2] |] eqn:E2; [ | discriminate H ]. injection H as _ <-.
      exact (incl_tran (IHs1 _ _ _ E1) (IHs2 _ _ _ E2)).
    - destruct (tm ds e); [ | discriminate H ]. destruct (known e) as [[|] |]; [ exact (IHs1 _ _ _ H) | exact (IHs2 _ _ _ H) | ].
      destruct (pe ds s1) as [[a' d1] |]; [ | discriminate H ]. destruct (pe ds s2) as [[b' d2] |]; [ | discriminate H ].
      injection H as _ <-. apply incl_refl.
  Qed.

  Variable ge : genv.
  Definition AG (ds : list ident) (le l0 : temp_env) : Prop := forall x, In x ds -> l0 ! x = le ! x.

  Lemma ev_ag : forall e ds le l0 m, AG ds le l0 ->
    (forall a v, eval_expr ge e le m a v -> tm ds a = true -> eval_expr ge e l0 m a v)
    /\ (forall a b o bf, eval_lvalue ge e le m a b o bf -> tm ds a = true -> eval_lvalue ge e l0 m a b o bf).
  Proof using Type.
    intros e ds le l0 m HA. apply eval_expr_lvalue_ind; intros; cbn [tm] in *;
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end;
      try (econstructor; solve [ eauto ]).
    constructor. rewrite HA by (apply mi_in; assumption). assumption.
  Qed.
  Lemma evl_ag : forall e ds le l0 m, AG ds le l0 -> forall al tys vl, eval_exprlist ge e le m al tys vl ->
    forallb (tm ds) al = true -> eval_exprlist ge e l0 m al tys vl.
  Proof using Type.
    intros e ds le l0 m HA al tys vl H. induction H; intros Hc; [ constructor | ].
    cbn [forallb] in Hc. apply andb_prop in Hc as [H3 H4].
    econstructor; [ exact (proj1 (ev_ag _ _ _ _ _ HA) _ _ H H3) | eassumption | exact (IHeval_exprlist H4) ].
  Qed.

  Variable f : int.
  Definition Bf (k : Z) : bool := negb (Int.eq (Int.and f (Int.shl Int.one (Int.repr k))) Int.zero).
  Hypothesis KB : forall k b, kb k = Some b -> Bf k = b.

  Lemma known_ok : forall e le m c v b k, le ! OF = Some (Vint f) -> known c = Some k ->
    eval_expr ge e le m c v -> bool_val v (typeof c) m = Some b -> b = k.
  Proof using KB.
    intros e le m c v b k HO Hk Hv Hb. unfold known in Hk. destruct (bitc c) as [i |] eqn:Hc; [ | discriminate Hk ].
    unfold bitc in Hc.
    repeat match type of Hc with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate Hc end.
    destruct (_ && _) eqn:H1 in Hc; [ | discriminate Hc ]. injection Hc as <-.
    apply andb_prop in H1 as [H1 L]. apply andb_prop in H1 as [H1 H2]. apply Pos.eqb_eq in H1. subst.
    apply Int.same_if_eq in H2. subst.
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3). apply RA.ev_temp in E1. rewrite HO in E1. injection E1 as <-.
    apply RA.ev_binop in E2 as (v3 & v4 & E4 & E5 & E6). apply RA.ev_const in E4, E5. subst v3 v4.
    cbn [typeof] in *. unfold sem_binary_operation, sem_shl, sem_shift in E6. cbn [classify_shift typeconv] in E6.
    cbn in E6. rewrite L in E6. injection E6 as <-. cbn in E3. injection E3 as <-.
    cbn in Hb. injection Hb as <-. rewrite <- (KB _ _ Hk). unfold Bf. rewrite Int.repr_unsigned. reflexivity.
  Qed.

  Lemma AG_set : forall ds le l0 t v, AG ds le l0 -> AG (t :: ds) (PTree.set t v le) (PTree.set t v l0).
  Proof using Type.
    intros ds le l0 t v H x [-> | Hx]; [ rewrite !PTree.gss; reflexivity | ].
    destruct (peq x t) as [-> | N]; [ rewrite !PTree.gss; reflexivity | rewrite !PTree.gso by exact N; exact (H x Hx) ].
  Qed.

  Theorem pe_sim : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    forall ds s' d' l0, pe ds s = Some (s', d') -> AG ds le l0 -> le ! OF = Some (Vint f) ->
    exists l0', exec_stmt function_entry2 ge e l0 m s' t l0' m' out /\ out = Out_normal /\ AG d' le' l0' /\ le' ! OF = Some (Vint f).
  Proof using KB.
    intros e le m s t le' m' out H. induction H; intros ds s' d' l0 HP HA HO; cbn [pe] in HP; try discriminate HP.
    - injection HP as <- <-. exists l0. split; [ constructor | auto ].
    - destruct (_ && _) eqn:HT in HP; [ | discriminate HP ]. injection HP as <- <-. apply andb_prop in HT as [T1 T2].
      exists l0. split; [ | auto ].
      econstructor; [ exact (proj2 (ev_ag _ _ _ _ _ HA) _ _ _ _ H T1) | exact (proj1 (ev_ag _ _ _ _ _ HA) _ _ H0 T2) | eassumption | eassumption ].
    - destruct (_ && _) eqn:HT in HP; [ | discriminate HP ]. injection HP as <- <-. apply andb_prop in HT as [T1 T2].
      apply negb_true_iff, Pos.eqb_neq in T2.
      exists (PTree.set id v l0). split; [ constructor; exact (proj1 (ev_ag _ _ _ _ _ HA) _ _ H T1) | split; [ reflexivity | split; [ exact (AG_set _ _ _ _ _ HA) | ] ] ].
      rewrite PTree.gso by exact (fun E => T2 (eq_sym E)). exact HO.
    - destruct (_ && _) eqn:HT in HP; [ | discriminate HP ]. injection HP as <- <-.
      apply andb_prop in HT as [T1 T3]. apply andb_prop in T1 as [T1 T2].
      exists (set_opttemp optid vres l0). split; [ | split; [ reflexivity | split ] ].
      + econstructor; [ eassumption | exact (proj1 (ev_ag _ _ _ _ _ HA) _ _ H0 T1) | exact (evl_ag _ _ _ _ _ HA _ _ _ H1 T2) | eassumption .. ].
      + destruct optid; [ exact (AG_set _ _ _ _ _ HA) | exact HA ].
      + destruct optid as [i |]; cbn [set_opttemp]; [ | exact HO ].
        apply negb_true_iff, Pos.eqb_neq in T3. rewrite PTree.gso by exact (fun E => T3 (eq_sym E)). exact HO.
    - destruct (pe ds s1) as [[a' d1] |] eqn:E1; [ | discriminate HP ].
      destruct (pe d1 s2) as [[b' d2] |] eqn:E2; [ | discriminate HP ]. injection HP as <- <-.
      destruct (IHexec_stmt1 _ _ _ _ E1 HA HO) as (l1 & X1 & _ & A1 & O1).
      destruct (IHexec_stmt2 _ _ _ _ E2 A1 O1) as (l2 & X2 & N2 & A2 & O2).
      exists l2. split; [ econstructor; eassumption | auto ].
    - destruct (pe ds s1) as [[a' d1] |] eqn:E1; [ | discriminate HP ].
      destruct (IHexec_stmt _ _ _ _ E1 HA HO) as (l1 & _ & N & _). contradiction.
    - destruct (tm ds a) eqn:Ta; [ | discriminate HP ].
      destruct (known a) as [k |] eqn:Hk.
      + rewrite <- (known_ok _ _ _ _ _ _ _ HO Hk H H0) in HP. destruct b; exact (IHexec_stmt _ _ _ _ HP HA HO).
      + destruct (pe ds s1) as [[a' d1] |] eqn:E1; [ | discriminate HP ]. destruct (pe ds s2) as [[b' d2] |] eqn:E2; [ | discriminate HP ].
        injection HP as <- <-.
        assert (R : exists l0' d3, exec_stmt function_entry2 ge e l0 m (if b then a' else b') t l0' m' out
                  /\ out = Out_normal /\ AG d3 le' l0' /\ incl ds d3 /\ le' ! OF = Some (Vint f)).
        { destruct b.
          - destruct (IHexec_stmt _ _ _ _ E1 HA HO) as (l1 & X & N & A1 & O1). exists l1, d1. exact (conj X (conj N (conj A1 (conj (pe_incl _ _ _ _ E1) O1)))).
          - destruct (IHexec_stmt _ _ _ _ E2 HA HO) as (l1 & X & N & A1 & O1). exists l1, d2. exact (conj X (conj N (conj A1 (conj (pe_incl _ _ _ _ E2) O1)))). }
        destruct R as (l1 & d3 & X & N & A1 & I1 & O1). exists l1.
        split; [ | split; [ exact N | split; [ exact (fun x Hx => A1 x (I1 x Hx)) | exact O1 ] ] ].
        econstructor; [ exact (proj1 (ev_ag _ _ _ _ _ HA) _ _ H Ta) | eassumption | exact X ].
  Qed.

  (* the piece as a function of its flags *)
  Definition FS (Ts : list (ident * type)) (s : statement) : Clight.function :=
    {| fn_return := tvoid; fn_callconv := cc_default; fn_params := [(OF, tshort)]; fn_vars := []; fn_temps := Ts; fn_body := s |}.
End PE.

Theorem pe_call : forall OF kb ge f Ts le m s t le' m' out s' d',
  exec_stmt function_entry2 ge empty_env le m s t le' m' out -> le ! OF = Some (Vint f) ->
  (forall k b, kb k = Some b -> Bf f k = b) -> pe OF kb [OF] s = Some (s', d') -> mi OF (map fst Ts) = false ->
  eval_funcall function_entry2 ge m (Internal (FS OF Ts s')) [Vint f] t m' Vundef.
Proof.
  intros OF kb ge f Ts le m s t le' m' out s' d' H HO KB HP HT.
  destruct (pe_sim OF kb ge f KB _ _ _ _ _ _ _ _ H _ _ _ (PTree.set OF (Vint f) (create_undef_temps Ts)) HP) as (l1 & X & -> & _).
  - intros x [<- | []]. rewrite PTree.gss. symmetry. exact HO.
  - exact HO.
  - eapply eval_funcall_internal with (e := empty_env) (m1 := m); [ | exact X | reflexivity | reflexivity ].
    constructor; [ constructor | constructor; [ intros [] | constructor ] | | constructor | reflexivity ].
    intros x y [<- | []] Hy <-. cbn in Hy. assert (E : mi OF (map fst Ts) = true) by (apply mi_in; exact Hy). congruence.
Qed.
