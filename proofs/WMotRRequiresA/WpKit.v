(* ===================================================================== *)
(* WpKit: a small forward calculator for the bodies of surface_load.c    *)
(* (GOAL 2, the object loader's contract; 2026-12-25).                    *)
(*                                                                       *)
(* wp s Q L m : every big-step run of the statement s from memory m and  *)
(* a temp environment that agrees with the list L ends in an outcome,    *)
(* known temps and memory satisfying Q.  Partial correctness: the run is *)
(* a hypothesis, never claimed to exist.                                 *)
(* evP a K : whatever value a evaluates to satisfies K; the unsupported  *)
(* forms fall back to "every value", so evP is sound with no side        *)
(* condition.  Pointer offsets come out as Ptrofs.repr of a Z sum.       *)
(* chain W m m' : m' is m after a list of stores, each allowed by W.     *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_load.
Import ListNotations.
Local Open Scope Z_scope.

Module SL := surface_load.

Definition lenv := list (ident * val).
Fixpoint fnd (L : lenv) (x : ident) : option val :=
  match L with [] => None | (y, v) :: r => if Pos.eqb x y then Some v else fnd r x end.
Fixpoint up (x : ident) (v : val) (L : lenv) : lenv :=
  match L with
  | [] => [(x, v)]
  | (y, w) :: r => if Pos.eqb x y then (x, v) :: r else (y, w) :: up x v r
  end.
Definition agree (L : lenv) (le : temp_env) : Prop := forall x v, fnd L x = Some v -> le ! x = Some v.

Lemma fnd_up : forall x v L y, fnd (up x v L) y = if Pos.eqb y x then Some v else fnd L y.
Proof.
  intros x v L y. induction L as [| (z, w) r IH]; cbn [up fnd].
  - destruct (Pos.eqb y x); reflexivity.
  - destruct (Pos.eqb x z) eqn:E; cbn [fnd].
    + apply Pos.eqb_eq in E. subst z. destruct (Pos.eqb y x); reflexivity.
    + rewrite IH. destruct (Pos.eqb y z) eqn:F; [ | reflexivity ].
      apply Pos.eqb_eq in F. subst z. rewrite Pos.eqb_sym, E. reflexivity.
Qed.
Lemma agree_up : forall x v L le, agree L le -> agree (up x v L) (PTree.set x v le).
Proof.
  intros x v L le A y w H. rewrite fnd_up in H. rewrite PTree.gsspec. destruct (peq y x) as [-> | N].
  - rewrite Pos.eqb_refl in H. exact H.
  - apply Pos.eqb_neq in N. rewrite N in H. exact (A y w H).
Qed.

(* ---------------------------------------------------------------------- *)
(* Store chains.                                                            *)
(* ---------------------------------------------------------------------- *)
Definition wr := memory_chunk -> block -> Z -> val -> Prop.
Inductive chain (W : wr) : mem -> mem -> Prop :=
| ch_nil : forall m, chain W m m
| ch_cons : forall m ch b z v m1 m2, W ch b z v -> Mem.store ch m b z v = Some m1 -> chain W m1 m2 -> chain W m m2.

Lemma chain_one : forall (W : wr) m ch b z v m1, W ch b z v -> Mem.store ch m b z v = Some m1 -> chain W m m1.
Proof. intros. eapply ch_cons; eauto. apply ch_nil. Qed.
Lemma chain_app : forall (W : wr) m m1 m2, chain W m m1 -> chain W m1 m2 -> chain W m m2.
Proof. intros W m m1 m2 H. induction H; intros K; [ exact K | eapply ch_cons; eauto ]. Qed.
Lemma chain_snoc : forall (W : wr) m m1 ch b z v m2, chain W m m1 -> W ch b z v ->
  Mem.store ch m1 b z v = Some m2 -> chain W m m2.
Proof. intros. eapply chain_app; [ eassumption | eapply chain_one; eassumption ]. Qed.
Lemma chain_impl : forall (W W' : wr) m m', (forall ch b z v, W ch b z v -> W' ch b z v) -> chain W m m' -> chain W' m m'.
Proof. intros W W' m m' I H. induction H; [ apply ch_nil | eapply ch_cons; eauto ]. Qed.
(* any property each allowed store keeps *)
Lemma chain_keep : forall (W : wr) (P : mem -> Prop) m m',
  (forall m1 ch b z v m2, W ch b z v -> P m1 -> Mem.store ch m1 b z v = Some m2 -> P m2) ->
  chain W m m' -> P m -> P m'.
Proof. intros W P m m' K H. induction H as [ | m0 ch0 b0 z0 v0 m1 m2 HW S C IH ]; intros H0; [ exact H0 | ].
  apply IH. exact (K _ _ _ _ _ _ HW H0 S). Qed.
Lemma chain_load : forall (W : wr) ch b z m m',
  (forall ch' b' z' v', W ch' b' z' v' -> b' <> b \/ z + size_chunk ch <= z' \/ z' + size_chunk ch' <= z) ->
  chain W m m' -> Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros W ch b z m m' D H. induction H as [ | m0 ch0 b0 z0 v0 m1 m2 HW S C IH ]; [ reflexivity | ].
  rewrite IH. apply (Mem.load_store_other _ _ _ _ _ _ S).
  destruct (D _ _ _ _ HW) as [N | N]; [ left; congruence | right; exact N ].
Qed.
Lemma chain_unch : forall (W : wr) (P : block -> Z -> Prop) m m',
  (forall ch b z v i, W ch b z v -> z <= i < z + size_chunk ch -> ~ P b i) ->
  chain W m m' -> Mem.unchanged_on P m m'.
Proof.
  intros W P m m' D H. induction H as [ | m0 ch0 b0 z0 v0 m1 m2 HW S C IH ]; [ apply Mem.unchanged_on_refl | ].
  eapply Mem.unchanged_on_trans; [ | exact IH ]. eapply Mem.store_unchanged_on; [ exact S | ].
  intros i Hi. exact (D _ _ _ _ i HW Hi).
Qed.
Lemma chain_perm : forall W m m', chain W m m' -> forall b o k p, Mem.perm m' b o k p <-> Mem.perm m b o k p.
Proof.
  intros W m m' H. induction H as [ | m0 ch0 b0 z0 v0 m1 m2 HW S C IH ]; intros b o k p; [ tauto | ].
  rewrite IH. split; [ eapply Mem.perm_store_2; eauto | eapply Mem.perm_store_1; eauto ].
Qed.
Lemma chain_next : forall W m m', chain W m m' -> Mem.nextblock m' = Mem.nextblock m.
Proof. intros W m m' H. induction H; [ reflexivity | rewrite IHchain; eapply Mem.nextblock_store; eauto ]. Qed.

(* ---------------------------------------------------------------------- *)
(* Layout, checked against the generated composite environment.             *)
(* ---------------------------------------------------------------------- *)
Definition FT : list (ident * ident * Z) :=
  [ (SL._Surface, SL._type, 0); (SL._Surface, SL._force, 2); (SL._Surface, SL._flags, 4);
    (SL._Surface, SL._room, 5); (SL._Surface, SL._lowerY, 6); (SL._Surface, SL._upperY, 8);
    (SL._Surface, SL._vertex1, 10); (SL._Surface, SL._vertex2, 16); (SL._Surface, SL._vertex3, 22);
    (SL._Surface, SL._normal, 28); (SL._Surface, SL._originOffset, 40); (SL._Surface, SL._object, 44);
    (SL.__769, SL._x, 0); (SL.__769, SL._y, 4); (SL.__769, SL._z, 8);
    (SL._SurfaceNode, SL._next, 0); (SL._SurfaceNode, SL._surface, 4);
    (SL._Object, SL._header, 0); (SL._Object, SL._rawData, 136); (SL._Object, SL._activeFlags, 116);
    (SL._Object, SL._behavior, 524); (SL._Object, SL._collisionData, 536); (SL._Object, SL._transform, 540);
    (SL._ObjectNode, SL._gfx, 0); (SL._GraphNodeObject, SL._node, 0); (SL._GraphNodeObject, SL._scale, 44);
    (SL._GraphNodeObject, SL._throwMatrix, 80); (SL._GraphNode, SL._flags, 2);
    (SL._Object, SL._hitboxRadius, 504); (SL._Object, SL._hitboxHeight, 508); (SL._Object, SL._hurtboxRadius, 512);
    (SL._Object, SL._hurtboxHeight, 516); (SL._Object, SL._hitboxDownOffset, 520) ].
(* the union rawData: every member at 0 *)
Definition UT : list (ident * ident) := [ (SL.__764, SL._asF32); (SL.__764, SL._asS32); (SL.__764, SL._asU32) ].
Definition uofs (U f : ident) : bool := existsb (fun p => Pos.eqb (fst p) U && Pos.eqb (snd p) f) UT.
Definition ST : list (ident * Z) := [ (SL._Surface, 48); (SL._SurfaceNode, 8) ].

Definition fofs (S f : ident) : option Z :=
  option_map snd (find (fun p => Pos.eqb (fst (fst p)) S && Pos.eqb (snd (fst p)) f) FT).
Fixpoint szT (t : type) : option Z :=
  match t with
  | Tint I16 _ _ => Some 2
  | Tint I32 _ _ => Some 4
  | Tfloat F32 _ => Some 4
  | Tarray t' n _ => match szT t' with Some z => Some (z * Z.max 0 n) | None => None end
  | Tstruct sn _ => option_map snd (find (fun p => Pos.eqb (fst p) sn) ST)
  | _ => None
  end.

(* over any environment, so that no tactic reduces the generated one *)
Definition fo1 (ce : composite_env) (sn f : ident) (d : Z) : bool :=
  match ce ! sn with
  | Some co => match field_offset ce f (co_members co) with
               | OK (z, Full) => Z.eqb z d | _ => false end
               && complete_members ce (co_members co)
  | None => false end.
Definition uo1 (ce : composite_env) (sn f : ident) : bool :=
  match ce ! sn with
  | Some co => match union_field_offset ce f (co_members co) with
               | OK (z, Full) => Z.eqb z 0 | _ => false end
               && complete_members ce (co_members co)
  | None => false end.
Definition sz1 (ce : composite_env) (sn : ident) (d : Z) : bool :=
  match ce ! sn with Some co => Z.eqb (co_sizeof co) d | None => false end.
Lemma FT_ok : forallb (fun p => fo1 (prog_comp_env SL.prog) (fst (fst p)) (snd (fst p)) (snd p)) FT = true.
Proof. vm_compute. reflexivity. Qed.
Lemma UT_ok : forallb (fun p => uo1 (prog_comp_env SL.prog) (fst p) (snd p)) UT = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ST_ok : forallb (fun p => sz1 (prog_comp_env SL.prog) (fst p) (snd p)) ST = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fo1_lift : forall (ce ce' : composite_env) sn f d co, fo1 ce sn f d = true ->
  (forall id co, ce ! id = Some co -> ce' ! id = Some co) -> ce' ! sn = Some co ->
  field_offset ce' f (co_members co) = OK (d, Full).
Proof.
  intros ce ce' sn f d co K Hx Hc. unfold fo1 in K.
  destruct (ce ! sn) as [co0|] eqn:C; [ | discriminate K ].
  rewrite (Hx _ _ C) in Hc. injection Hc as <-. apply andb_prop in K as (K & Cm).
  rewrite (field_offset_stable ce ce' Hx f (co_members co0) Cm).
  destruct (field_offset ce f (co_members co0)) as [(z, [|])|]; try discriminate K.
  apply Z.eqb_eq in K. subst z. reflexivity.
Qed.
Lemma uo1_lift : forall (ce ce' : composite_env) sn f co, uo1 ce sn f = true ->
  (forall id co, ce ! id = Some co -> ce' ! id = Some co) -> ce' ! sn = Some co ->
  union_field_offset ce' f (co_members co) = OK (0, Full).
Proof.
  intros ce ce' sn f co K Hx Hc. unfold uo1 in K.
  destruct (ce ! sn) as [co0|] eqn:C; [ | discriminate K ].
  rewrite (Hx _ _ C) in Hc. injection Hc as <-. apply andb_prop in K as (K & Cm).
  rewrite (union_field_offset_stable ce ce' Hx f (co_members co0) Cm).
  destruct (union_field_offset ce f (co_members co0)) as [(z, [|])|]; try discriminate K.
  apply Z.eqb_eq in K. subst z. reflexivity.
Qed.
Lemma sz1_lift : forall (ce ce' : composite_env) sn d, sz1 ce sn d = true ->
  (forall id co, ce ! id = Some co -> ce' ! id = Some co) ->
  match ce' ! sn with Some co => co_sizeof co | None => 0 end = d.
Proof.
  intros ce ce' sn d K Hx. unfold sz1 in K. destruct (ce ! sn) as [co0|] eqn:C; [ | discriminate K ].
  rewrite (Hx _ _ C). apply Z.eqb_eq. exact K.
Qed.
Lemma fo1_tab : forall ce T sn f d, forallb (fun p => fo1 ce (fst (fst p)) (snd (fst p)) (snd p)) T = true ->
  option_map snd (find (fun p : ident * ident * Z => Pos.eqb (fst (fst p)) sn && Pos.eqb (snd (fst p)) f) T) = Some d ->
  fo1 ce sn f d = true.
Proof.
  intros ce T sn f d A H. destruct (find _ T) as [((s0, f0), d0)|] eqn:F in H; [ | discriminate H ]. cbn in H. injection H as ->.
  apply find_some in F as (I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2).
  apply Pos.eqb_eq in E1, E2. subst s0 f0. exact (proj1 (forallb_forall _ _) A _ I).
Qed.
Lemma sz1_tab : forall ce T sn d, forallb (fun p => sz1 ce (fst p) (snd p)) T = true ->
  option_map snd (find (fun p : ident * Z => Pos.eqb (fst p) sn) T) = Some d -> sz1 ce sn d = true.
Proof.
  intros ce T sn d A H. destruct (find _ T) as [(s0, d0)|] eqn:F in H; [ | discriminate H ]. cbn in H. injection H as ->.
  apply find_some in F as (I & E). cbn [fst] in E. apply Pos.eqb_eq in E. subst s0. exact (proj1 (forallb_forall _ _) A _ I).
Qed.

(* ---------------------------------------------------------------------- *)
(* Values.                                                                  *)
(* ---------------------------------------------------------------------- *)
Definition b2i (c : bool) : int := if c then Int.one else Int.zero.
Lemma b2i_eq : forall c, Int.eq (b2i c) Int.zero = negb c.
Proof. intros [|]; reflexivity. Qed.

(* a signed-int-typed operand (what the usual conversions leave as int) *)
Definition sint (t : type) : bool :=
  match t with Tint I32 Signed _ | Tint I16 Signed _ | Tint I8 Signed _ => true | _ => false end.
Definition isp (t : type) : bool := match t with Tpointer _ _ => true | _ => false end.

Definition ibin (op : binary_operation) (a b : int) : option int :=
  match op with
  | Oadd => Some (Int.add a b) | Osub => Some (Int.sub a b) | Omul => Some (Int.mul a b)
  | Oand => Some (Int.and a b) | Oor => Some (Int.or a b)
  | Oeq => Some (b2i (Int.eq a b)) | One => Some (b2i (negb (Int.eq a b)))
  | Olt => Some (b2i (Int.lt a b)) | Ogt => Some (b2i (Int.lt b a))
  | Ole => Some (b2i (negb (Int.lt b a))) | Oge => Some (b2i (negb (Int.lt a b)))
  | _ => None
  end.

Definition padd (o : ptrofs) (d : Z) : ptrofs := Ptrofs.repr (Ptrofs.unsigned o + d).

Section EV.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

Lemma fofs_ok : forall sn f d co, fofs sn f = Some d -> (genv_cenv ge) ! sn = Some co ->
  field_offset ge f (co_members co) = OK (d, Full).
Proof. intros sn f d co H. exact (fo1_lift _ _ sn f d co (fo1_tab _ FT sn f d FT_ok H) Hcenv). Qed.

Lemma uofs_ok : forall sn f co, uofs sn f = true -> (genv_cenv ge) ! sn = Some co ->
  union_field_offset ge f (co_members co) = OK (0, Full).
Proof.
  intros sn f co H C. unfold uofs in H. apply existsb_exists in H as ((s0, f0) & I & E). cbn [fst snd] in E.
  apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1, E2. subst s0 f0.
  exact (uo1_lift _ _ sn f co (proj1 (forallb_forall _ _) UT_ok _ I) Hcenv C).
Qed.
Lemma szT_ok : forall t z, szT t = Some z -> sizeof ge t = z.
Proof.
  induction t; intros d H; cbn [szT] in H; try discriminate H.
  - destruct i; try discriminate H; injection H as <-; reflexivity.
  - destruct f; try discriminate H; injection H as <-; reflexivity.
  - destruct (szT t) as [z0|]; [ | discriminate H ]. injection H as <-. cbn [sizeof].
    rewrite (IHt _ eq_refl). reflexivity.
  - cbn [sizeof]. exact (sz1_lift _ _ i d (sz1_tab _ ST i d ST_ok H) Hcenv).
Qed.

Section M.
Variable e : env.
Variable m : mem.

Definition cst (v : val) (t1 t2 : type) (K : val -> Prop) : Prop :=
  match v, t2 with
  | Vint i, Tint I32 _ _ => if sint t1 then K (Vint i) else forall v', sem_cast v t1 t2 m = Some v' -> K v'
  | Vint i, Tint I16 Signed _ =>
      if sint t1 then K (Vint (Int.sign_ext 16 i)) else forall v', sem_cast v t1 t2 m = Some v' -> K v'
  | Vint i, Tint I8 Signed _ =>
      if sint t1 then K (Vint (Int.sign_ext 8 i)) else forall v', sem_cast v t1 t2 m = Some v' -> K v'
  | Vint _, Tpointer _ _ => if (sint t1 || isp t1)%bool then K v else forall v', sem_cast v t1 t2 m = Some v' -> K v'
  | Vptr _ _, Tpointer _ _ => if isp t1 then K v else forall v', sem_cast v t1 t2 m = Some v' -> K v'
  | _, _ => forall v', sem_cast v t1 t2 m = Some v' -> K v'
  end.

Lemma cst_ok : forall v t1 t2 v' K, sem_cast v t1 t2 m = Some v' -> cst v t1 t2 K -> K v'.
Proof.
  intros v t1 t2 v' K H C. unfold cst in C.
  destruct v; try exact (C _ H).
  - destruct t2; try exact (C _ H).
    + destruct i0; try exact (C _ H).
      * destruct s; try exact (C _ H).
        destruct (sint t1) eqn:E; [ | exact (C _ H) ].
        destruct t1 as [ | [] [] | | | | | | | ]; try discriminate E; cbn in H; injection H as <-; exact C.
      * destruct s; try exact (C _ H).
        destruct (sint t1) eqn:E; [ | exact (C _ H) ].
        destruct t1 as [ | [] [] | | | | | | | ]; try discriminate E; cbn in H; injection H as <-; exact C.
      * destruct (sint t1) eqn:E; [ | exact (C _ H) ].
        destruct t1 as [ | [] [] | | | | | | | ]; try discriminate E; cbn in H; injection H as <-; exact C.
    + destruct (sint t1 || isp t1)%bool eqn:E; [ | exact (C _ H) ].
      destruct t1 as [ | [] [] | | | | | | | ]; try discriminate E; cbn in H; injection H as <-; exact C.
  - destruct t2; try exact (C _ H).
    destruct (isp t1) eqn:E; [ | exact (C _ H) ].
    destruct t1; try discriminate E; cbn in H; injection H as <-; exact C.
Qed.

Definition bop (op : binary_operation) (t1 t2 : type) (v1 v2 : val) (K : val -> Prop) : Prop :=
  let gen := forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v in
  match op, classify_add t1 t2 with
  | Oadd, add_case_pi ty Signed =>
      match v1, v2, szT ty with
      | Vptr b o, Vint i, Some z => K (Vptr b (padd o (z * Int.signed i)))
      | _, _, _ => gen
      end
  | _, _ =>
      match v1, v2 with
      | Vint a, Vint b =>
          if (sint t1 && sint t2)%bool
          then match ibin op a b with Some r => K (Vint r) | None => gen end
          else match op with
               | One => if (isp t1 && isp t2)%bool then K (Vint (b2i (negb (Int.eq a b)))) else gen
               | _ => gen
               end
      | Vptr _ _, Vint b =>
          match op with
          | One => if (isp t1 && isp t2 && Int.eq b Int.zero)%bool then K (Vint Int.one) else gen
          | _ => gen
          end
      | _, _ => gen
      end
  end.

Lemma padd_mul : forall o z i,
  Ptrofs.add o (Ptrofs.mul (Ptrofs.repr z) (ptrofs_of_int Signed i)) = padd o (z * Int.signed i).
Proof.
  intros. unfold padd, ptrofs_of_int, Ptrofs.of_ints.
  apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; [ apply Ptrofs.eqm_refl | ].
  unfold Ptrofs.mul. apply Ptrofs.eqm_sym. apply Ptrofs.eqm_unsigned_repr_r.
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_unsigned_repr.
Qed.
Lemma padd_add : forall o d, Ptrofs.add o (Ptrofs.repr d) = padd o d.
Proof.
  intros. unfold padd, Ptrofs.add. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [ apply Ptrofs.eqm_refl | apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr ].
Qed.

Definition ires (op : binary_operation) (a b : int) : option val :=
  match op with
  | Oadd => Some (Vint (Int.add a b)) | Osub => Some (Vint (Int.sub a b)) | Omul => Some (Vint (Int.mul a b))
  | Oand => Some (Vint (Int.and a b)) | Oor => Some (Vint (Int.or a b))
  | Oeq => Some (Val.of_bool (Int.eq a b)) | One => Some (Val.of_bool (negb (Int.eq a b)))
  | Olt => Some (Val.of_bool (Int.lt a b)) | Ogt => Some (Val.of_bool (Int.lt b a))
  | Ole => Some (Val.of_bool (negb (Int.lt b a))) | Oge => Some (Val.of_bool (negb (Int.lt a b)))
  | _ => None
  end.
Lemma ires_ok : forall op a b r v, ibin op a b = Some r -> ires op a b = Some v -> v = Vint r.
Proof.
  assert (B : forall c, Val.of_bool c = Vint (b2i c)) by (intros [|]; reflexivity).
  intros op a b r v I H. destruct op; try discriminate I; cbn [ibin ires] in I, H;
    injection I as <-; injection H as <-; first [ reflexivity | apply B ].
Qed.
Lemma ibin_ok : forall op a b r t1 t2 v, sint t1 = true -> sint t2 = true -> ibin op a b = Some r ->
  sem_binary_operation ge op (Vint a) t1 (Vint b) t2 m = Some v -> v = Vint r.
Proof.
  intros op a b r t1 t2 v S1 S2 I H.
  assert (T : forall t, sint t = true -> exists sz at_, t = Tint sz Signed at_ /\ (sz = I8 \/ sz = I16 \/ sz = I32)).
  { intros t S. destruct t as [ | sz sg a0 | | | | | | | ]; try discriminate S.
    destruct sz, sg; try discriminate S; eauto 6. }
  destruct (T _ S1) as (z1 & a1 & -> & Z1). destruct (T _ S2) as (z2 & a2 & -> & Z2). clear T S1 S2.
  (assert (E : sem_binary_operation ge op (Vint a) (Tint z1 Signed a1) (Vint b) (Tint z2 Signed a2) m = ires op a b)
    by (destruct Z1 as [-> | [-> | ->]]; destruct Z2 as [-> | [-> | ->]]; destruct op; first [ discriminate I | reflexivity ]);
   rewrite E in H; exact (ires_ok _ _ _ _ _ I H)).
Qed.

Lemma bop_ok : forall op t1 t2 v1 v2 v K, sem_binary_operation ge op v1 t1 v2 t2 m = Some v ->
  bop op t1 t2 v1 v2 K -> K v.
Proof.
  intros op t1 t2 v1 v2 v K H B. unfold bop in B.
  assert (R : match v1, v2 with
      | Vint a, Vint b =>
          if (sint t1 && sint t2)%bool
          then match ibin op a b with Some r => K (Vint r) | None => forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v end
          else match op with
               | One => if (isp t1 && isp t2)%bool then K (Vint (b2i (negb (Int.eq a b)))) else forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v
               | _ => forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v
               end
      | Vptr _ _, Vint b =>
          match op with
          | One => if (isp t1 && isp t2 && Int.eq b Int.zero)%bool then K (Vint Int.one) else forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v
          | _ => forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v
          end
      | _, _ => forall v, sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> K v
      end -> K v).
  { intros C. destruct v1; try exact (C _ H); destruct v2; try exact (C _ H).
    - destruct (sint t1 && sint t2)%bool eqn:S.
      + apply andb_prop in S as (S1 & S2). destruct (ibin op i i0) eqn:I; [ | exact (C _ H) ].
        rewrite (ibin_ok _ _ _ _ _ _ _ S1 S2 I H). exact C.
      + destruct op; try exact (C _ H).
        destruct (isp t1 && isp t2)%bool eqn:P; [ | exact (C _ H) ]. apply andb_prop in P as (P1 & P2).
        destruct t1; try discriminate P1; destruct t2; try discriminate P2.
        change (Some (Val.of_bool (negb (Int.eq i i0))) = Some v) in H. injection H as <-.
        revert C. unfold b2i. destruct (Int.eq i i0); exact (fun C => C).
    - destruct op; try exact (C _ H).
      destruct (isp t1 && isp t2 && Int.eq i0 Int.zero)%bool eqn:P; [ | exact (C _ H) ].
      apply andb_prop in P as (P & P3). apply andb_prop in P as (P1 & P2).
      destruct t1; try discriminate P1; destruct t2; try discriminate P2.
      change (option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) Cne (Vptr b i) (Vint i0)) = Some v) in H.
      unfold Val.cmpu_bool in H. change Archi.ptr64 with false in H. rewrite P3 in H. cbn [andb] in H.
      match type of H with context [if ?c then _ else _] => destruct c; [ | discriminate H ] end.
      injection H as <-. exact C. }
  destruct op; try exact (R B).
  destruct (classify_add t1 t2) as [ty si | ty | si ty | ty | ] eqn:Cl; try exact (R B).
  destruct si; [ | exact (R B) ].
  destruct v1; try exact (B _ H). destruct v2; try exact (B _ H).
  destruct (szT ty) as [z|] eqn:Z; [ | exact (B _ H) ].
  cbn [sem_binary_operation] in H. unfold sem_add in H. rewrite Cl in H. cbn [sem_add_ptr_int] in H.
  rewrite (szT_ok _ _ Z), padd_mul in H. injection H as <-. exact B.
Qed.

Variable L : lenv.

Definition drf (t : type) (b : block) (o : ptrofs) (bf : bitfield) (K : val -> Prop) : Prop :=
  match bf with
  | Full => match access_mode t with
    | By_value ch => forall v, Mem.load ch m b (Ptrofs.unsigned o) = Some v -> K v
    | By_reference | By_copy => K (Vptr b o)
    | By_nothing => True
    end
  | _ => forall v, K v
  end.

Definition lk := block -> ptrofs -> bitfield -> Prop.
Definition vK (x : ident) (K : lk) : Prop :=
  match e ! x with
  | Some (b, _) => K b (Ptrofs.repr 0) Full
  | None => forall b, Genv.find_symbol ge x = Some b -> K b (Ptrofs.repr 0) Full end.
Definition dK (v : val) (K : lk) : Prop := match v with Vptr b o => K b o Full | _ => True end.
Definition fK (t1 : type) (f : ident) (v : val) (K : lk) : Prop :=
  match v with
  | Vptr b o => match t1 with
                | Tstruct sn _ => match fofs sn f with Some d => K b (padd o d) Full | None => forall o' bf, K b o' bf end
                | Tunion un _ => if uofs un f then K b (padd o 0) Full else forall o' bf, K b o' bf
                | _ => forall o' bf, K b o' bf end
  | _ => True end.

Fixpoint evP (a : expr) (K : val -> Prop) {struct a} : Prop :=
  match a with
  | Econst_int i _ => K (Vint i)
  | Econst_float f _ => K (Vfloat f)
  | Econst_single f _ => K (Vsingle f)
  | Etempvar x _ => match fnd L x with Some v => K v | None => forall v, K v end
  | Eunop op a1 _ => evP a1 (fun v1 => forall v, sem_unary_operation op v1 (typeof a1) m = Some v -> K v)
  | Ebinop op a1 a2 _ => evP a1 (fun v1 => evP a2 (fun v2 => bop op (typeof a1) (typeof a2) v1 v2 K))
  | Ecast a1 ty => evP a1 (fun v1 => cst v1 (typeof a1) ty K)
  | Evar x ty => vK x (fun b o bf => drf ty b o bf K)
  | Ederef a1 ty => evP a1 (fun v => dK v (fun b o bf => drf ty b o bf K))
  | Efield a1 f ty => evP a1 (fun v => fK (typeof a1) f v (fun b o bf => drf ty b o bf K))
  | Eaddrof (Evar x _) _ => vK x (fun b o _ => K (Vptr b o))
  | Eaddrof (Ederef a1 _) _ => evP a1 (fun v => dK v (fun b o _ => K (Vptr b o)))
  | Eaddrof (Efield a1 f _) _ => evP a1 (fun v => fK (typeof a1) f v (fun b o _ => K (Vptr b o)))
  | _ => forall v, K v
  end.
Definition lvP (a : expr) (K : lk) : Prop :=
  match a with
  | Evar x _ => vK x K
  | Ederef a1 _ => evP a1 (fun v => dK v K)
  | Efield a1 f _ => evP a1 (fun v => fK (typeof a1) f v K)
  | _ => forall b o bf, K b o bf
  end.

Variable le : temp_env.
Hypothesis Ag : agree L le.

Lemma ev_ok : 
  (forall a v, eval_expr ge e le m a v -> forall K, evP a K -> K v)
  /\ (forall a b o bf, eval_lvalue ge e le m a b o bf -> forall K, lvP a K -> K b o bf).
Proof.
  apply eval_expr_lvalue_ind; intros.
  - exact H.
  - exact H.
  - exact H.
  - exact (H _).
  - cbn [evP] in H0. destruct (fnd L id) eqn:F; [ | exact (H0 _) ].
    pose proof (Ag _ _ F). replace v with v0 by congruence. exact H0.
  - destruct a; try exact (H1 _); cbn [evP] in H1; exact (H0 (fun b o _ => K (Vptr b o)) H1).
  - cbn [evP] in H2. exact (H0 _ H2 _ H1).
  - cbn [evP] in H4. exact (bop_ok _ _ _ _ _ _ _ H3 (H2 _ (H0 _ H4))).
  - cbn [evP] in H2. exact (cst_ok _ _ _ _ _ H1 (H0 _ H2)).
  - exact (H _).
  - exact (H _).
  - (* a load *)
    assert (D : forall ty, typeof a = ty -> lvP a (fun b o bf => drf ty b o bf K) -> K v).
    { intros ty Et Hl. pose proof (H0 _ Hl) as D. cbn beta in D. rewrite Et in H1. unfold drf in D.
      destruct H1 as [ch v0 AM LD | AM | AM | sz sg ps wd v0 LB].
      - rewrite AM in D. exact (D _ LD).
      - rewrite AM in D. exact D.
      - rewrite AM in D. exact D.
      - exact (D _). }
    inv H; cbn [evP] in H2; exact (D _ eq_refl H2).
  - cbn [lvP] in H0. unfold vK in H0. rewrite H in H0. exact H0.
  - cbn [lvP] in H1. unfold vK in H1. rewrite H in H1. exact (H1 _ H0).
  - cbn [lvP] in H1. exact (H0 _ H1).
  - cbn [lvP] in H4. pose proof (H0 _ H4) as D. cbn beta in D. unfold fK in D. rewrite H1 in D.
    destruct (fofs id i) as [d|] eqn:F; [ | exact (D _ _) ].
    rewrite (fofs_ok _ _ _ _ F H2) in H3. injection H3 as <- <-. rewrite padd_add. exact D.
  - cbn [lvP] in H4. pose proof (H0 _ H4) as D. cbn beta in D. unfold fK in D. rewrite H1 in D.
    destruct (uofs id i) eqn:F; [ | exact (D _ _) ].
    rewrite (uofs_ok _ _ _ F H2) in H3. injection H3 as <- <-. rewrite padd_add. exact D.
Qed.

Fixpoint evPL (al : list expr) (tl : list type) (K : list val -> Prop) : Prop :=
  match al, tl with
  | [], [] => K []
  | a :: al', t :: tl' => evP a (fun v => cst v (typeof a) t (fun v' => evPL al' tl' (fun vl => K (v' :: vl))))
  | _, _ => True
  end.
Lemma evL_ok : forall al tl vl, eval_exprlist ge e le m al tl vl -> forall K, evPL al tl K -> K vl.
Proof.
  intros al tl vl H. induction H as [ | a bl ty tyl v1 v2 vl E C EL IH ]; intros K P; [ exact P | ].
  cbn [evPL] in P. exact (IH _ (cst_ok _ _ _ _ _ C (proj1 ev_ok _ _ E _ P))).
Qed.
End M.

(* ---------------------------------------------------------------------- *)
(* Statements.                                                              *)
(* ---------------------------------------------------------------------- *)
Section STM.
Variable e : env.
Notation xs := (exec_stmt function_entry2 ge e).
Definition post := outcome -> lenv -> mem -> Prop.

Definition wp (s : statement) (Q : post) (L : lenv) (m : mem) : Prop :=
  forall le t le' m' out, agree L le -> xs le m s t le' m' out -> exists L', agree L' le' /\ Q out L' m'.

Lemma wp_weak : forall s (Q : post) L L' m, (forall x v, fnd L' x = Some v -> fnd L x = Some v) -> wp s Q L' m -> wp s Q L m.
Proof. intros s Q L L' m S H le t le' m' out A X. exact (H le t le' m' out (fun x v F => A x v (S x v F)) X). Qed.
Lemma wp_impl : forall s (Q Q' : post) L m, wp s Q L m -> (forall o L m, Q o L m -> Q' o L m) -> wp s Q' L m.
Proof. intros s Q Q' L m H I le t le' m' out A X. destruct (H _ _ _ _ _ A X) as (L' & A' & K). exists L'. auto. Qed.

Lemma wp_skip : forall (Q : post) L m, Q Out_normal L m -> wp Sskip Q L m.
Proof. intros Q L m H le t le' m' out A X. inv X. eauto. Qed.
Lemma wp_break : forall (Q : post) L m, Q Out_break L m -> wp Sbreak Q L m.
Proof. intros Q L m H le t le' m' out A X. inv X. eauto. Qed.
Lemma wp_ret : forall a (Q : post) L m, evP e m L a (fun v => Q (Out_return (Some (v, typeof a))) L m) -> wp (Sreturn (Some a)) Q L m.
Proof.
  intros a Q L m H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ _ |- _ => exists L; exact (conj A (proj1 (ev_ok e _ L _ A) _ _ E _ H)) end.
Qed.
Lemma wp_ret0 : forall (Q : post) L m, Q (Out_return None) L m -> wp (Sreturn None) Q L m.
Proof. intros Q L m H le t le' m' out A X. inv X. eauto. Qed.
Lemma wp_set : forall x a (Q : post) L m, evP e m L a (fun v => Q Out_normal (up x v L) m) -> wp (Sset x a) Q L m.
Proof.
  intros x a Q L m H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ =>
    exists (up x v L); exact (conj (agree_up _ _ _ _ A) (proj1 (ev_ok e _ L _ A) _ _ E _ H)) end.
Qed.
Lemma wp_seq : forall a b (Q : post) L m,
  wp a (fun o L1 m1 => match o with Out_normal => wp b Q L1 m1 | _ => Q o L1 m1 end) L m -> wp (Ssequence a b) Q L m.
Proof.
  intros a b Q L m H le t le' m' out A X. inv X.
  - match goal with X1 : xs _ _ a _ _ _ _, X2 : xs _ _ b _ _ _ _ |- _ =>
      destruct (H _ _ _ _ _ A X1) as (L1 & A1 & K); exact (K _ _ _ _ _ A1 X2) end.
  - match goal with X1 : xs _ _ a _ _ _ _ |- _ =>
      destruct (H _ _ _ _ _ A X1) as (L1 & A1 & K); exists L1; split; [ exact A1 | ]; destruct out; congruence || exact K end.
Qed.
(* a seam: a statement's effect stated once, whatever its branches *)
Lemma wp_mid : forall a b (R Q : post) L m, wp a R L m ->
  (forall o L1 m1, R o L1 m1 -> match o with Out_normal => wp b Q L1 m1 | _ => Q o L1 m1 end) -> wp (Ssequence a b) Q L m.
Proof. intros. apply wp_seq. eapply wp_impl; eassumption. Qed.

Definition cond (v : val) (t : type) (m : mem) (P1 P2 : Prop) : Prop :=
  match v with
  | Vint i => if sint t then (if Int.eq i Int.zero then P2 else P1)
              else forall b, bool_val v t m = Some b -> if b then P1 else P2
  | _ => forall b, bool_val v t m = Some b -> if b then P1 else P2
  end.
Lemma cond_ok : forall v t m P1 P2 b, bool_val v t m = Some b -> cond v t m P1 P2 -> if b then P1 else P2.
Proof.
  intros v t m P1 P2 b H C. unfold cond in C. destruct v; try exact (C _ H).
  destruct (sint t) eqn:S; [ | exact (C _ H) ].
  destruct t as [ | [] [] | | | | | | | ]; try discriminate S; cbn in H; injection H as <-;
    destruct (Int.eq i Int.zero); exact C.
Qed.
Lemma wp_if : forall c a b (Q : post) L m, evP e m L c (fun v => cond v (typeof c) m (wp a Q L m) (wp b Q L m)) ->
  wp (Sifthenelse c a b) Q L m.
Proof.
  intros c a b Q L m H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ _, B : bool_val _ _ _ = Some ?bb, X : xs _ _ _ _ _ _ _ |- _ =>
    pose proof (cond_ok _ _ _ _ _ _ B (proj1 (ev_ok e _ L _ A) _ _ E _ H)) as W; destruct bb; exact (W _ _ _ _ _ A X) end.
Qed.
Lemma wp_assign : forall a1 a2 ch (Q : post) L m, access_mode (typeof a1) = By_value ch ->
  lvP e m L a1 (fun b o bf => bf = Full /\ evP e m L a2 (fun v2 => cst m v2 (typeof a2) (typeof a1)
     (fun v => forall m', Mem.store ch m b (Ptrofs.unsigned o) v = Some m' -> Q Out_normal L m'))) ->
  wp (Sassign a1 a2) Q L m.
Proof.
  intros a1 a2 ch Q L m AM H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  lazymatch goal with E1 : eval_lvalue _ _ _ _ _ _ _ _, E2 : eval_expr _ _ _ _ _ _, C : sem_cast _ _ _ _ = Some _ |- _ =>
    pose proof (proj2 (ev_ok e _ L _ A) _ _ _ _ E1 _ H) as K1; cbn beta in K1; destruct K1 as (Kf & Hq);
    pose proof (cst_ok _ _ _ _ _ _ C (proj1 (ev_ok e _ L _ A) _ _ E2 _ Hq)) as K; cbn beta in K end.
  subst bf. match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; [ | congruence ] end.
  apply K. match goal with A1 : access_mode _ = By_value ?c |- _ => assert (c = ch) by congruence; subst c end. assumption.
Qed.

(* a call of the global g *)
Definition calls (g : ident) (vargs : list val) (m : mem) (vres : val) (m' : mem) : Prop :=
  exists b fd t, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd
    /\ eval_funcall function_entry2 ge m fd vargs t m' vres.
Lemma wp_call : forall opt g targs tres cc al (Q : post) L m, e ! g = None ->
  evPL e m L al targs (fun vargs => forall vres m', calls g vargs m vres m' ->
     Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
  wp (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
Proof.
  intros opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
  match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  exists (match opt with Some x => up x vres L | None => L end). split.
  - destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ].
  - match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (evL_ok e _ L _ A _ _ _ E _ H) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
Qed.

(* a loop, by an invariant *)
Lemma wp_loop : forall (I : lenv -> mem -> Prop) a b (Q : post) L m, I L m ->
  (forall L m, I L m -> wp a (fun o L1 m1 => match o with
       | Out_normal | Out_continue => wp b (fun o2 L2 m2 => match o2 with
            | Out_normal => I L2 m2 | Out_break => Q Out_normal L2 m2 | Out_return _ => Q o2 L2 m2 | Out_continue => False end) L1 m1
       | Out_break => Q Out_normal L1 m1
       | Out_return _ => Q o L1 m1 end) L m) ->
  wp (Sloop a b) Q L m.
Proof.
  intros I a b Q L m HI St le t le' m' out A X.
  remember (Sloop a b) as s eqn:Es. remember e as e0 eqn:Ee. revert L A HI Es Ee.
  induction X; intros La Aa HI Es Ee; try discriminate Es; injection Es as -> ->; subst e0.
  - destruct (St _ _ HI _ _ _ _ _ Aa X) as (L1 & A1 & K). exists L1. split; [ exact A1 | ].
    match goal with O : out_break_or_return _ _ |- _ => inv O; exact K end.
  - destruct (St _ _ HI _ _ _ _ _ Aa X1) as (L1 & A1 & K).
    match goal with O : out_normal_or_continue _ |- _ => 
    assert (K' : wp b (fun o2 L2 m2 => match o2 with
            | Out_normal => I L2 m2 | Out_break => Q Out_normal L2 m2 | Out_return _ => Q o2 L2 m2 | Out_continue => False end) L1 m1)
      by (inv O; exact K) end.
    destruct (K' _ _ _ _ _ A1 X2) as (L2 & A2 & K2). exists L2. split; [ exact A2 | ].
    match goal with O : out_break_or_return _ _ |- _ => inv O; exact K2 end.
  - destruct (St _ _ HI _ _ _ _ _ Aa X1) as (L1 & A1 & K).
    match goal with O : out_normal_or_continue _ |- _ => 
    assert (K' : wp b (fun o2 L2 m2 => match o2 with
            | Out_normal => I L2 m2 | Out_break => Q Out_normal L2 m2 | Out_return _ => Q o2 L2 m2 | Out_continue => False end) L1 m1)
      by (inv O; exact K) end.
    destruct (K' _ _ _ _ _ A1 X2) as (L2 & A2 & K2). exact (IHX3 _ A2 K2 eq_refl eq_refl).
Qed.
End STM.

(* ---------------------------------------------------------------------- *)
(* A function without memory-resident locals.                               *)
(* ---------------------------------------------------------------------- *)
Fixpoint binds (ps : list (ident * type)) (vs : list val) : lenv :=
  match ps, vs with (x, _) :: ps', v :: vs' => (x, v) :: binds ps' vs' | _, _ => [] end.
Lemma bind_other : forall ps vs le le', bind_parameter_temps ps vs le = Some le' ->
  forall x, ~ In x (var_names ps) -> le' ! x = le ! x.
Proof.
  induction ps as [| (y, t) ps IH]; intros [| v vs] le le' H x N; cbn [bind_parameter_temps] in H; try discriminate H.
  - injection H as ->. reflexivity.
  - cbn [var_names map fst] in N. rewrite (IH _ _ _ H x (fun K => N (or_intror K))).
    apply PTree.gso. intros ->. apply N. left. reflexivity.
Qed.
Lemma binds_agree : forall ps vs le le', list_norepet (var_names ps) -> bind_parameter_temps ps vs le = Some le' ->
  agree (binds ps vs) le'.
Proof.
  induction ps as [| (y, t) ps IH]; intros [| v vs] le le' N H x w F; cbn [bind_parameter_temps binds fnd] in *; try discriminate.
  cbn [var_names map fst] in N. inversion N as [| ? ? N1 N2]; subst.
  destruct (Pos.eqb x y) eqn:E.
  - apply Pos.eqb_eq in E. subst y. injection F as <-. rewrite (bind_other _ _ _ _ H _ N1). apply PTree.gss.
  - exact (IH _ _ _ N2 H _ _ F).
Qed.
Definition retQ (rt : type) (Q : val -> mem -> Prop) : post := fun o _ m =>
  match o with
  | Out_normal | Out_return None => Q Vundef m
  | Out_return (Some (v, ty)) => cst m v ty rt (fun v' => Q v' m)
  | _ => True
  end.
Theorem fn_wp : forall f vargs m t m' vres (Q : val -> mem -> Prop), fn_vars f = [] ->
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
  wp empty_env (fn_body f) (retQ (fn_return f) Q) (binds (fn_params f) vargs) m -> Q vres m'.
Proof.
  intros f vargs m t m' vres Q V H W. inv H.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => destruct Hfe as [_ NP _ AL BP] end.
  rewrite V in AL. inv AL.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as -> end.
  match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (W _ _ _ _ _ (binds_agree _ _ _ _ NP BP) X) as (L' & _ & K) end.
  match goal with O : outcome_result_value _ _ _ _ |- _ => unfold retQ in K; destruct out as [ | | | [(v0, ty)|] ]; cbn in O;
    try contradiction; try (destruct (fn_return f); try contradiction; subst; exact K) end.
  match goal with O : _ <> Tvoid /\ _ |- _ => destruct O as (_ & C) end. exact (cst_ok _ _ _ _ _ _ C K).
Qed.
(* with memory-resident locals: the body runs from the allocated memory, and
   what it leaves is freed *)
Theorem fn_wpv : forall f vargs m t m' vres (Q : val -> mem -> Prop),
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
  (forall e m1, alloc_variables ge empty_env m (fn_vars f) e m1 ->
    wp e (fn_body f) (retQ (fn_return f) (fun v m2 => forall mf, Mem.free_list m2 (blocks_of_env ge e) = Some mf -> Q v mf))
       (binds (fn_params f) vargs) m1) -> Q vres m'.
Proof.
  intros f vargs m t m' vres Q H W. inv H.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => destruct Hfe as [_ NP _ AL BP] end.
  match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (W _ _ AL _ _ _ _ _ (binds_agree _ _ _ _ NP BP) X) as (L' & _ & K) end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => revert Hf end. generalize m'. clear m'.
  match goal with O : outcome_result_value _ _ _ _ |- _ => unfold retQ in K; destruct out as [ | | | [(v0, ty)|] ]; cbn in O;
    try contradiction; try (destruct (fn_return f); try contradiction; subst; exact K) end.
  match goal with O : _ <> Tvoid /\ _ |- _ => destruct O as (_ & C) end. exact (cst_ok _ _ _ _ _ _ C K).
Qed.

Lemma wp_switch : forall e a sl (Q : post) L m,
  evP e m L a (fun v => forall n, sem_switch_arg v (typeof a) = Some n ->
    wp e (seq_of_labeled_statement (select_switch n sl)) (fun o => Q (outcome_switch o)) L m) ->
  wp e (Sswitch a sl) Q L m.
Proof.
  intros e a sl Q L m H le t le' m' out A X. inv X.
  match goal with E : eval_expr _ _ _ _ _ _, S : sem_switch_arg _ _ = Some _, X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    exact (proj1 (ev_ok e _ L _ A) _ _ E _ H _ S _ _ _ _ _ A X) end.
Qed.
End EV.

(* only a value whose head is known is looked into *)
Arguments cst m !v t1 !t2 K.
Arguments bop ge m op t1 t2 !v1 !v2 K.
Arguments dK !v K.
Arguments fK t1 f !v K.
Arguments cond !v t m P1 P2.
Lemma bop_any : forall ge m op t1 t2 v1 v2 (K : val -> Prop), (forall v, K v) -> bop ge m op t1 t2 v1 v2 K.
Proof.
  intros. unfold bop. destruct op; destruct (classify_add t1 t2) as [ ? [|] | | | | ]; destruct v1, v2;
    repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match szT ?t with _ => _ end] => destruct (szT t)
      | |- context [match ibin ?a ?b ?c with _ => _ end] => destruct (ibin a b c) end; auto.
Qed.
Lemma cst_any : forall m v t1 t2 (K : val -> Prop), (forall v, K v) -> cst m v t1 t2 K.
Proof.
  intros. unfold cst. destruct v; auto; destruct t2; auto; try destruct i0; try destruct s; auto;
    match goal with |- if ?c then _ else _ => destruct c; auto end.
Qed.
Lemma cond_any : forall v t m (P1 P2 : Prop), P1 -> P2 -> cond v t m P1 P2.
Proof.
  intros. unfold cond. destruct v; try (intros [|] _; assumption).
  destruct (sint t); [ destruct (Int.eq i Int.zero); assumption | intros [|] _; assumption ].
Qed.

(* ---------------------------------------------------------------------- *)
(* Tactics.                                                                 *)
(* ---------------------------------------------------------------------- *)
Ltac clo := repeat match goal with
  | |- context [Pos.eqb ?x ?y] => let r := eval vm_compute in (Pos.eqb x y) in change (Pos.eqb x y) with r
  | |- context [fofs ?s ?f] => let r := eval vm_compute in (fofs s f) in change (fofs s f) with r
  | |- context [szT ?t] => let r := eval vm_compute in (szT t) in change (szT t) with r
  | |- context [Int.eq (Int.repr ?a) Int.zero] =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      let r := eval vm_compute in (Int.eq (Int.repr a) Int.zero) in
      lazymatch r with true => idtac | false => idtac end; change (Int.eq (Int.repr a) Int.zero) with r
  | |- context [Int.eq Int.one Int.zero] => change (Int.eq Int.one Int.zero) with false
  | |- context [Int.eq Int.zero Int.zero] => change (Int.eq Int.zero Int.zero) with true
  | |- context [Int.eq Int.zero (Int.repr 0)] => change (Int.eq Int.zero (Int.repr 0)) with true
  | |- context [Int.eq (b2i ?c) Int.zero] => rewrite (b2i_eq c)
  | |- context [Mptr] => change Mptr with Mint32
  | |- context [uofs ?s ?f] => let r := eval vm_compute in (uofs s f) in change (uofs s f) with r
  | |- context [(PTree.set ?y ?v ?e) ! ?x] =>
      first [ constr_eq x y; rewrite (PTree.gss x v e)
            | rewrite (PTree.gso v e (i := x) (j := y)) by (apply Pos.eqb_neq; vm_compute; reflexivity) ]
  | |- context [empty_env ! ?x] => change (empty_env ! x) with (@None (block * type))
  end.
Ltac evs := repeat progress (
  cbn [evP lvP evPL vK dK fK drf cst bop cond fnd up binds typeof access_mode classify_add typeconv remove_attributes
       change_attributes tptr tint tshort tschar tfloat tdouble tarray tvoid tbool tuint tuchar tushort noattr sint isp ibin andb orb negb fst snd option_map retQ fn_return fn_params fn_body]; clo).
Ltac num := change Ptrofs.max_unsigned with 4294967295 in *; change Int.max_unsigned with 4294967295 in *;
  change Int.max_signed with 2147483647 in *; change Int.min_signed with (-2147483648) in *; lia.
Ltac ofs E := unfold padd in E; repeat match type of E with
  | context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) in E by num
  | context [Ptrofs.unsigned (Ptrofs.repr ?x)] => rewrite (Ptrofs.unsigned_repr x) in E by num end.
Ltac ofsg := unfold padd; repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) by num
  | |- context [Ptrofs.unsigned (Ptrofs.repr ?x)] => rewrite (Ptrofs.unsigned_repr x) by num end.
(* a load whose value is known / unknown *)
Ltac ldk := let v := fresh "v" in let E := fresh "E" in intros v E; ofs E;
  match goal with K : Mem.load ?ch ?m ?b ?z = Some _ |- _ =>
    match type of E with Mem.load ch m b ?z' = Some _ => replace z' with z in E by num; rewrite K in E; injection E as <- end end.
Ltac stp := lazymatch goal with
  | |- wp _ _ Sskip _ _ _ => apply wp_skip
  | |- wp _ _ Sbreak _ _ _ => apply wp_break
  | |- wp _ _ (Sreturn (Some _)) _ _ _ => apply wp_ret; [ assumption | ]
  | |- wp _ _ (Sreturn None) _ _ _ => apply wp_ret0
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_set; [ assumption | ]
  | |- wp _ _ (Ssequence _ _) _ _ _ => apply wp_seq
  | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if; [ assumption | ]
  | |- wp _ _ (Sassign _ _) _ _ _ => eapply wp_assign; [ assumption | reflexivity | ]
  | |- wp _ _ (Scall _ _ _) _ _ _ => apply wp_call; [ assumption | reflexivity | ]
  end; evs.
Ltac stps := repeat stp.
(* a global's address, known *)
Ltac gl := let b := fresh "b" in let E := fresh "E" in intros b E;
  match goal with K : Genv.find_symbol _ ?x = Some _ |- _ =>
    match type of E with Genv.find_symbol _ x = _ => rewrite K in E; injection E as <- end end.
Ltac stm := split; [ reflexivity | ]; evs.
Ltac dj := first [ left; congruence | right; cbn [size_chunk] in *; num ].
(* known loads across a store S *)
Ltac carry S := match type of S with Mem.store ?ch ?m ?b ?z ?v = Some ?m' =>
  repeat match goal with K : Mem.load ?ch' m ?b' ?z' = Some ?w |- _ =>
    lazymatch goal with _ : Mem.load ch' m' b' z' = Some w |- _ => fail | _ =>
      assert (Mem.load ch' m' b' z' = Some w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | dj ]) end end end.
Ltac auto1 := first [ stp | gl | ldk | (split; [ reflexivity | ]) ]; evs.
Ltac fstart f := match goal with H : eval_funcall _ ?ge ?m (Internal f) ?va ?t ?m' ?vr |- _ =>
  pattern vr, m'; match goal with |- ?Q vr m' =>
  refine (fn_wp ge f va m t m' vr Q eq_refl H _); clear H;
  let rt := eval cbn [fn_return f] in (fn_return f) in change (fn_return f) with rt;
  let q := fresh "Post" in set (q := retQ rt Q); unfold f; cbn [fn_body fn_params]; evs end end.
(* a store: name it, normalize its address, move the known loads over it *)
Ltac sto m1 S := intros m1 S; ofs S; carry S.
(* what a list of known temps says about a larger one *)
Definition lsub (L0 L : lenv) : Prop := forall x v, fnd L0 x = Some v -> fnd L x = Some v.
Lemma fnd_all : forall L0 L, Forall (fun p => fnd L (fst p) = Some (snd p)) L0 -> lsub L0 L.
Proof.
  unfold lsub. induction L0 as [| (y, w) r IH]; intros L H x v F; cbn [fnd] in F; [ discriminate F | ].
  inversion H as [| ? ? H1 H2]; subst. cbn [fst snd] in H1. destruct (Pos.eqb x y) eqn:E.
  - apply Pos.eqb_eq in E. subst y. injection F as <-. exact H1.
  - exact (IH L H2 x v F).
Qed.
Ltac known := apply fnd_all; repeat (first [ apply Forall_nil | apply Forall_cons ]); cbn [fst snd fnd]; clo; reflexivity.
Lemma sext_small : forall k, -32768 <= k < 32768 -> Int.sign_ext 16 (Int.repr k) = Int.repr k.
Proof.
  intros k H. assert (R : -32768 <= Int.signed (Int.repr k) < 32768)
    by (rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); exact H).
  pose proof (Int.sign_ext_range 16 (Int.repr k) ltac:(change Int.zwordsize with 32; lia)) as B. cbn in B.
  rewrite <- (Int.repr_signed (Int.sign_ext 16 (Int.repr k))).
  pose proof (Int.eqmod_sign_ext' 16 (Int.repr k) ltac:(change Int.zwordsize with 32; lia)) as E.
  assert (E2 : Zbits.eqmod (two_p 16) (Int.signed (Int.sign_ext 16 (Int.repr k))) (Int.signed (Int.repr k))).
  { eapply Zbits.eqmod_trans; [ eapply Zbits.eqmod_divides; [ apply Int.eqm_signed_unsigned | exists (two_p 16); reflexivity ] | ].
    eapply Zbits.eqmod_trans; [ first [ exact E | apply Zbits.eqmod_sym; exact E ] | ].
    apply Zbits.eqmod_sym. eapply Zbits.eqmod_divides; [ apply Int.eqm_signed_unsigned | exists (two_p 16); reflexivity ]. }
  destruct E2 as (q & E2). change (two_p 16) with 65536 in E2. change (two_p (16 - 1)) with 32768 in B.
  rewrite Int.signed_repr in E2, R by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  f_equal. change (two_power_pos 15) with 32768 in B. lia.
Qed.
Lemma load_s16 : forall m b z v, Mem.load Mint16signed m b z = Some v -> v = Vundef \/ exists i, v = Vint i /\ -32768 <= Int.signed i < 32768.
Proof.
  intros m b z v H. pose proof (Mem.load_type _ _ _ _ _ H) as T. pose proof (Mem.load_cast _ _ _ _ _ H) as C.
  cbn in C, T. destruct v; try contradiction; try discriminate C; [ left; reflexivity | right ].
  exists i. split; [ reflexivity | ]. injection C as C. rewrite C.
  pose proof (Int.sign_ext_range 16 i ltac:(change Int.zwordsize with 32; lia)) as B. change (two_p (16 - 1)) with 32768 in B. lia.
Qed.
(* step into a call whose callee is known *)
Ltac callee F m1 EV := let vr := fresh "vr" in let b := fresh "b" in let fd := fresh "fd" in let t := fresh "t" in
  let F1 := fresh "F1" in let F2 := fresh "F2" in
  intros vr m1 (b & fd & t & F1 & F2 & EV); rewrite (F _ _ F1 F2) in EV; clear F1 F2 b fd.

(* small signed ints *)
Lemma lt_repr : forall a b, -32768 <= a < 65536 -> -32768 <= b < 65536 -> Int.lt (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold Int.lt. rewrite !Int.signed_repr by num.
  destruct (zlt a b) as [H | H]; symmetry; [ apply Z.ltb_lt | apply Z.ltb_ge ]; lia.
Qed.
Lemma add_repr : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof. intros. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.
Lemma sub_repr : forall a b, Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof. intros. apply Int.eqm_samerepr. apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.
Lemma div_ev : forall ce m t c d, sint t = true -> 0 <= c <= 65535 -> 1 <= d <= 65535 ->
  sem_binary_operation ce Odiv (Vint (Int.repr c)) t (Vint (Int.repr d)) tint m = Some (Vint (Int.repr (c / d)))
  /\ sem_binary_operation ce Omod (Vint (Int.repr c)) t (Vint (Int.repr d)) tint m = Some (Vint (Int.repr (c mod d))).
Proof.
  intros ce m t c d S Hc Hd.
  assert (E0 : Int.eq (Int.repr d) Int.zero = false).
  { apply Int.eq_false. intros E. apply (f_equal Int.signed) in E. rewrite Int.signed_zero, Int.signed_repr in E by num. lia. }
  assert (E1 : Int.eq (Int.repr d) Int.mone = false).
  { apply Int.eq_false. intros E. apply (f_equal Int.signed) in E. rewrite Int.signed_mone, Int.signed_repr in E by num. lia. }
  assert (B : forall op f, (op = Odiv /\ f = Int.divs) \/ (op = Omod /\ f = Int.mods) ->
     sem_binary_operation ce op (Vint (Int.repr c)) t (Vint (Int.repr d)) tint m
     = if Int.eq (Int.repr d) Int.zero || Int.eq (Int.repr c) (Int.repr Int.min_signed) && Int.eq (Int.repr d) Int.mone
       then None else Some (Vint (f (Int.repr c) (Int.repr d)))).
  { intros op f [(-> & ->) | (-> & ->)];
      (destruct t as [ | sz sg a0 | | | | | | | ]; try discriminate S; destruct sz, sg; try discriminate S; reflexivity). }
  rewrite (B Odiv Int.divs) by auto. rewrite (B Omod Int.mods) by auto. rewrite E0, E1, andb_false_r. cbn [orb].
  unfold Int.divs, Int.mods. rewrite !Int.signed_repr by num.
  rewrite Z.quot_div_nonneg, Z.rem_mod_nonneg by lia. split; reflexivity.
Qed.
Definition w16 (z : Z) : Z := (z + 32768) mod 65536 - 32768.
Lemma w16_rng : forall z, -32768 <= w16 z < 32768.
Proof. intros z. unfold w16. pose proof (Z.mod_pos_bound (z + 32768) 65536). lia. Qed.
Lemma sext_w16 : forall z, Int.sign_ext 16 (Int.repr z) = Int.repr (w16 z).
Proof.
  intros z. rewrite <- (sext_small (w16 z) (w16_rng z)).
  apply Int.sign_ext_equal_if_zero_equal; [ reflexivity | ].
  rewrite !Int.zero_ext_and by lia. change (two_p 16 - 1) with 65535.
  change (Int.repr 65535) with (Int.sub (Int.repr 65536) Int.one).
  assert (P2 : Int.is_power2 (Int.repr 65536) = Some (Int.repr 16)) by (vm_compute; reflexivity).
  rewrite <- !(Int.modu_and _ _ _ P2). unfold Int.modu. change (Int.unsigned (Int.repr 65536)) with 65536. f_equal.
  assert (G : forall y, Int.unsigned (Int.repr y) mod 65536 = y mod 65536).
  { intros y. rewrite Int.unsigned_repr_eq. change Int.modulus with (65536 * 65536).
    symmetry. apply Znumtheory.Zmod_div_mod; [ lia | lia | exists 65536; reflexivity ]. }
  rewrite !G. unfold w16. replace ((z + 32768) mod 65536 - 32768) with (z + (- ((z + 32768) / 65536)) * 65536)
    by (pose proof (Z_div_mod_eq_full (z + 32768) 65536); lia).
  symmetry. apply Z_mod_plus_full.
Qed.
Lemma w16_id : forall z, -32768 <= z < 32768 -> w16 z = z.
Proof. intros z H. unfold w16. rewrite Z.mod_small by lia. lia. Qed.
