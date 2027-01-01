(* ======================================================================= *)
(* DrawCbWalk.v (unwired: the drawing calls are not in the frame yet,        *)
(* docs/drawing-plan.md step 7) -- DrawWalk with pointers that are not        *)
(* into a whole static block: a geo callback writes cells of its node, of     *)
(* the node's sibling, of an object.                                         *)
(*   bs j   the places a base pointer of number j may name                    *)
(*   CP j d base j plus d bytes;  CI z: the integer z                         *)
(*   LK     loads with a known class: a global (LG), a cell of a base (LF);   *)
(*          off all stores, so they give what they gave at the start          *)
(*   GB     arrays whose element 0 is a base                                  *)
(*   W      the cells (base, offset, size) a store may hit; size 0: a cursor,  *)
(*          a pointer cell that holds nothing but tracked pointers             *)
(*   vcb    cells whose values are followed: a node's flags (2, 2), which keep *)
(*          0 to 2047, and, if LK has a CV load, the node's objNode (28, 4),   *)
(*          which keeps NULL or a place of base 9                              *)
(* m0 is the memory the callback is entered with.                             *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk PollFlank.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Inductive ccl := KAny | KGood | CP (j : nat) (d : Z) | CI (z : int) | CV.
Inductive lsrc := LG (g : ident) | LF (j : nat) (d : Z).
Record crow := { c_f : Clight.function; c_cl : list ccl; c_rs : ccl; c_nd : list (ident * ccl) }.
Definition ccl_eqb (a b : ccl) : bool :=
  match a, b with
  | KAny, KAny | KGood, KGood | CV, CV => true
  | CP j d, CP j' d' => Nat.eqb j j' && (d =? d')
  | CI z, CI z' => Int.eq z z'
  | _, _ => false
  end.
Lemma ccl_eqb_ok : forall a b, ccl_eqb a b = true -> a = b.
Proof.
  intros [ | | j d | z | ] [ | | j' d' | z' | ] H; try discriminate H; try reflexivity; cbn in H.
  - apply andb_prop in H as (A & B). apply Nat.eqb_eq in A. apply Z.eqb_eq in B. congruence.
  - apply Int.same_if_eq in H. congruence.
Qed.
Definition lsrc_eqb (a b : lsrc) : bool :=
  match a, b with LG g, LG g' => Pos.eqb g g' | LF j d, LF j' d' => Nat.eqb j j' && (d =? d') | _, _ => false end.
Lemma lsrc_eqb_ok : forall a b, lsrc_eqb a b = true -> a = b.
Proof.
  intros [ g | j d ] [ g' | j' d' ] H; try discriminate H; cbn in H; [ apply Pos.eqb_eq in H; congruence | ].
  apply andb_prop in H as (A & B). apply Nat.eqb_eq in A. apply Z.eqb_eq in B. congruence.
Qed.
Fixpoint getc (x : ident) (l : list (ident * ccl)) : option ccl :=
  match l with [] => None | (y, c) :: l' => if Pos.eqb x y then Some c else getc x l' end.
Lemma getc_in : forall x l c, getc x l = Some c -> In (x, c) l.
Proof.
  intros x l c. induction l as [ | (y, c') l IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec x y) as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.
Fixpoint fofs (S f : ident) (FO : list (ident * ident * Z)) : option Z :=
  match FO with [] => None | (S', f', z) :: l => if Pos.eqb S S' && Pos.eqb f f' then Some z else fofs S f l end.
Lemma fofs_in : forall S f FO z, fofs S f FO = Some z -> In (S, f, z) FO.
Proof.
  intros S f FO z. induction FO as [ | ((S', f'), z') l IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec S S') as [ -> | N ]; cbn [andb] in H; [ | right; exact (IH H) ].
  destruct (Pos.eqb_spec f f') as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.

Definition ptrt (ty : type) : bool := match ty with Tpointer _ _ => true | _ => false end.
(* the size of a scalar element *)
Definition ssz (ty : type) : option Z :=
  match ty with Tint I8 _ _ => Some 1 | Tint I16 _ _ => Some 2 | Tint I32 _ _ => Some 4 | Tfloat F32 _ => Some 4 | Tpointer _ _ => Some 4 | _ => None end.
Lemma ssz_ok : forall ce ty s, ssz ty = Some s -> sizeof ce ty = s.
Proof. intros ce ty s H. destruct ty as [ | [] ? ? | | [] ? | | | | | ]; try discriminate H; injection H as <-; reflexivity. Qed.
Definition i32t (ty : type) : bool := match ty with Tint I32 _ _ => true | _ => false end.
Definition intt (ty : type) : bool := match ty with Tint IBool _ _ => false | Tint _ _ _ => true | _ => false end.
Definition sgt (ty : type) : bool := match ty with Tint I32 Signed _ | Tint I8 _ _ | Tint I16 _ _ => true | _ => false end.
Definition cmpz (op : binary_operation) (x y : int) : option bool :=
  match op with Oeq => Some (Int.cmp Ceq x y) | One => Some (Int.cmp Cne x y) | Olt => Some (Int.cmp Clt x y)
  | Ogt => Some (Int.cmp Cgt x y) | Ole => Some (Int.cmp Cle x y) | Oge => Some (Int.cmp Cge x y) | _ => None end.
Lemma cmpz_ok : forall ce op x y tx ty m b, sgt tx = true -> sgt ty = true -> cmpz op x y = Some b ->
  sem_binary_operation ce op (Vint x) tx (Vint y) ty m = Some (Val.of_bool b).
Proof.
  intros ce op x y tx ty m b A B C. destruct op; try discriminate C; injection C as <-;
    destruct tx as [ | [] [] ? | | | | | | | ]; try discriminate A; destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate B; reflexivity.
Qed.

(* a statement that ends normally *)
Fixpoint nrm (s : statement) : bool :=
  match s with Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true | Ssequence a b => nrm a && nrm b | _ => false end.
Lemma nrm_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> nrm s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros N; try discriminate N; try reflexivity; cbn [nrm] in N; apply andb_prop in N as (N1 & N2); auto.
Qed.

Definition vcb (LK : list (lsrc * memory_chunk * ccl)) (j : nat) (d n : Z) : bool :=
  (d =? 2) && (n =? 2) || existsb (fun l => match snd l with CV => true | _ => false end) LK && Nat.eqb j 0 && (d =? 28) && (n =? 4).
Definition chd (d : Z) : memory_chunk := if d =? 2 then Mint16signed else Mint32.
Definition fok (v : val) : Prop := forall i, v = Vint i -> 0 <= Int.signed i < 2048.
Lemma vcb_sz : forall LK j d n, vcb LK j d n = true -> n = size_chunk (chd d) /\ n <> 0.
Proof.
  intros LK j d n H. unfold vcb in H. apply orb_true_iff in H as [ H | H ]; apply andb_prop in H as (A & B); [ | apply andb_prop in A as (_ & A) ];
    apply Z.eqb_eq in A, B; subst; split; try reflexivity; lia.
Qed.
Definition rg (z : int) : bool := (0 <=? Int.unsigned z) && (Int.unsigned z <? 2048).
Definition kst (e : expr) : option int := match e with
  | Econst_int z _ => Some z
  | Ebinop Oshl (Econst_int a ta) (Econst_int b tb) _ => if sgt ta && sgt tb && Int.ltu b Int.iwordsize then Some (Int.shl a b) else None
  | _ => None end.
(* a value in 0 to 2047, if the temp tt is *)
Fixpoint fv (tt : option ident) (e : expr) : bool :=
  match kst e with Some z => rg z | None =>
  match e with
  | Etempvar t _ => match tt with Some t' => Pos.eqb t t' | None => false end
  | Ebinop Oand a b _ => sgt (typeof a) && sgt (typeof b) && (fv tt a || fv tt b)
  | Ebinop Oor a b _ => sgt (typeof a) && sgt (typeof b) && fv tt a && fv tt b
  | _ => false end end.
(* the same place, read before t is set and written after *)
Fixpoint samel (t : ident) (a l : expr) : bool :=
  match a, l with
  | Efield a1 f ty, Efield l1 f' ty' => samel t a1 l1 && Pos.eqb f f' && proj_sumbool (type_eq ty ty')
      && match typeof a1 with Tstruct _ _ | Tunion _ _ => true | _ => false end
  | Ederef (Etempvar x tx) ty, Ederef (Etempvar x' tx') ty' => Pos.eqb x x' && negb (Pos.eqb x t) && proj_sumbool (type_eq tx tx') && proj_sumbool (type_eq ty ty')
  | _, _ => false end.
Lemma samel_ty : forall t a l, samel t a l = true -> typeof a = typeof l.
Proof.
  intros t a l H. destruct a; try discriminate H; destruct l; try discriminate H; cbn [samel] in H; try (destruct a; discriminate H).
  - destruct a; try discriminate H. destruct l; try discriminate H. apply andb_prop in H as (_ & H). apply proj_sumbool_true in H. exact H.
  - apply andb_prop in H as (H & _). apply andb_prop in H as (_ & H). apply proj_sumbool_true in H. exact H.
Qed.
Ltac nolv := match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
Lemma samel_ok : forall ge e le m t v a l b o bf b' o' bf', samel t a l = true -> eval_lvalue ge e le m a b o bf -> eval_lvalue ge e (PTree.set t v le) m l b' o' bf' ->
  b' = b /\ o' = o /\ bf' = bf.
Proof.
  intros ge e le m t v a. induction a; intros l b' o' bf' b2 o2 bf2 H E E'; destruct l; try discriminate H; cbn [samel] in H; try (destruct a; discriminate H).
  - destruct a; try discriminate H. destruct l; try discriminate H. apply andb_prop in H as (H & _). apply andb_prop in H as (H & _). apply andb_prop in H as (H1 & H2).
    apply Pos.eqb_eq in H1. apply negb_true_iff, Pos.eqb_neq in H2. subst. inv E. inv E'.
    repeat match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end.
    match goal with X : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gso in X by exact H2 end.
    match goal with X : ?y = Some (Vptr _ _), Y : ?y = Some (Vptr _ _) |- _ => rewrite X in Y; injection Y as -> -> end. auto.
  - apply andb_prop in H as (H & H4). apply andb_prop in H as (H & _). apply andb_prop in H as (H1 & H2). apply Pos.eqb_eq in H2. subst.
    pose proof (samel_ty _ _ _ H1) as Ty. rewrite Ty in H4.
    assert (V : forall le0 x w, eval_expr ge e le0 m x w -> typeof x = typeof l -> (exists t0 x0 y0, x = Efield x0 y0 t0) \/ (exists x0 y0, x = Ederef x0 y0) ->
      exists b1 o1, eval_lvalue ge e le0 m x b1 o1 Full /\ w = Vptr b1 o1).
    { intros le0 x w X Tx Sh. assert (Y : exists b1 o1 bf1, eval_lvalue ge e le0 m x b1 o1 bf1 /\ deref_loc (typeof x) m b1 o1 bf1 w) by (destruct Sh as [ (? & ? & ? & ->) | (? & ? & ->) ]; inv X; eauto).
      destruct Y as (b1 & o1 & bf1 & Y & D). rewrite Tx in D. inv D; try (destruct (typeof l); discriminate); [ eauto | ].
      match goal with X : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv X; destruct (typeof l); discriminate end. }
    assert (Sa : (exists t0 x0 y0, a = Efield x0 y0 t0) \/ (exists x0 y0, a = Ederef x0 y0)) by (destruct a; try discriminate H1; eauto 6).
    assert (Sl : (exists t0 x0 y0, l = Efield x0 y0 t0) \/ (exists x0 y0, l = Ederef x0 y0)) by (destruct a; try discriminate H1; destruct l; try discriminate H1; try (destruct a; discriminate H1); eauto 6).
    inv E; inv E'; repeat match goal with X : eval_expr _ _ _ _ a _ |- _ => destruct (V _ _ _ X Ty Sa) as (? & ? & ? & ?); clear X
        | X : eval_expr _ _ _ _ l _ |- _ => destruct (V _ _ _ X eq_refl Sl) as (? & ? & ? & ?); clear X end;
      repeat match goal with X : Vptr _ _ = Vptr _ _ |- _ => injection X as ? ?; subst end;
      match goal with X : eval_lvalue _ _ le _ _ _ _ _, Y : eval_lvalue _ _ _ _ l _ _ _ |- _ => destruct (IHa _ _ _ _ _ _ _ H1 X Y) as (-> & -> & _) end;
      rewrite Ty in *; repeat match goal with X : typeof l = _, Y : typeof l = _ |- _ => rewrite X in Y; try discriminate Y; injection Y as ? ?; subst end;
      split; [ reflexivity | split; congruence | reflexivity | split; congruence ].
Qed.
Lemma rg_sz : forall i, rg i = true -> Int.size i <= 11.
Proof. intros i H. apply andb_prop in H as (A & B). assert (X : 11 >= Int.size i) by (apply Int.size_interval_2; [ lia | change (two_p 11) with 2048; lia ]). lia. Qed.
Lemma sz_rg : forall i, Int.size i <= 11 -> 0 <= Int.unsigned i < 2048.
Proof.
  intros i H. pose proof (Int.size_interval_1 i) as (A & B). split; [ exact A | ]. apply (Z.lt_le_trans _ _ _ B). change 2048 with (two_p 11). apply two_p_monotone.
  split; [ exact (proj1 (Int.size_range i)) | exact H ].
Qed.
Lemma sgn11 : forall i, 0 <= Int.unsigned i < 2048 -> Int.signed i = Int.unsigned i.
Proof. intros i H. apply Int.signed_eq_unsigned. change Int.max_signed with 2147483647. lia. Qed.
Lemma sx11 : forall i, Int.size i <= 11 -> Int.sign_ext 16 i = i.
Proof.
  intros i H. apply Int.same_bits_eq. intros k Hk. rewrite Int.bits_sign_ext by exact Hk. destruct (zlt k 16); [ reflexivity | ].
  rewrite !Int.bits_size_2 by lia. reflexivity.
Qed.
Lemma fv_ok : forall ge e le m tt a v, fv tt a = true -> (forall t w i, tt = Some t -> le ! t = Some w -> w = Vint i -> Int.size i <= 11) -> eval_expr ge e le m a v ->
  forall i, v = Vint i -> Int.size i <= 11.
Proof.
  intros ge e le m tt a. induction a; intros v H Ht E i0 ->; cbn [fv kst] in H; try discriminate H.
  - inv E; [ | nolv ]. exact (rg_sz _ H).
  - inv E; [ | nolv ]. destruct tt as [ t' | ]; [ | discriminate H ]. apply Pos.eqb_eq in H. subst t'. eapply Ht; eauto.
  - assert (K : forall x y, sgt (typeof x) = true -> sgt (typeof y) = true -> forall vx vy op, sem_binary_operation ge op vx (typeof x) vy (typeof y) m = Some (Vint i0) ->
      op = Oand \/ op = Oor -> exists p q, vx = Vint p /\ vy = Vint q /\ i0 = match op with Oand => Int.and p q | _ => Int.or p q end).
    { intros x y Sx Sy vx vy op S Hop. destruct (typeof x) as [ | [] [] ? | | | | | | | ]; try discriminate Sx; destruct (typeof y) as [ | [] [] ? | | | | | | | ]; try discriminate Sy;
        destruct Hop as [ -> | -> ]; destruct vx; try discriminate S; destruct vy; try discriminate S; injection S as <-; eauto. }
    inv E; [ | nolv ]. match goal with X : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => rename X into S end.
    match goal with X : eval_expr _ _ _ _ a1 _, Y : eval_expr _ _ _ _ a2 _ |- _ => rename X into Q1; rename Y into Q2 end. destruct b; try discriminate H.
    + apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). destruct (K _ _ H1 H2 _ _ _ S (or_introl eq_refl)) as (p & q & -> & -> & ->).
      pose proof (Int.size_and p q) as Z0. apply orb_true_iff in H3 as [ H3 | H3 ]; [ pose proof (IHa1 _ H3 Ht Q1 _ eq_refl) | pose proof (IHa2 _ H3 Ht Q2 _ eq_refl) ]; lia.
    + apply andb_prop in H as (H & H4'). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). destruct (K _ _ H1 H2 _ _ _ S (or_intror eq_refl)) as (p & q & -> & -> & ->).
      pose proof (Int.size_or p q). pose proof (IHa1 _ H3 Ht Q1 _ eq_refl). pose proof (IHa2 _ H4' Ht Q2 _ eq_refl). lia.
    + destruct a1 as [ z1 t1 | | | | | | | | | | | | | ]; try discriminate H. destruct a2 as [ z2 t2 | | | | | | | | | | | | | ]; try discriminate H.
      destruct (sgt t1) eqn:S1; [ | discriminate H ]. destruct (sgt t2) eqn:S2; [ | discriminate H ]. cbn [andb] in H. destruct (Int.ltu z2 Int.iwordsize) eqn:Lt; [ | discriminate H ].
      inv Q1; [ | nolv ]. inv Q2; [ | nolv ]. apply rg_sz in H. cbn [typeof] in S. cbn [sem_binary_operation] in S. unfold sem_shl, sem_shift in S.
      destruct t1 as [ | [] [] ? | | | | | | | ]; try discriminate S1; destruct t2 as [ | [] [] ? | | | | | | | ]; try discriminate S2; cbn in S; rewrite Lt in S; injection S as <-; exact H.
Qed.

Section CHK.
  Variables WG PG : list ident.
  Variables FO UO : list (ident * ident * Z).
  Variable LK : list (lsrc * memory_chunk * ccl).
  Variable GB : list (ident * nat).
  Variable W : list (nat * Z * Z).
  (* taken by contract: argument classes and result *)
  Variable SP : list (ident * (list ccl * ccl)).
  Variable T : list (ident * crow).
  Section BODY.
    Variables (lv fl sl : list ident) (nd : list (ident * ccl)).
    (* p != NULL, with p NULL *)
    Definition nulz (op : binary_operation) (a1 a2 : expr) (ty : type) : option int :=
      match op, a1, a2, ty with
      | One, Etempvar t (Tpointer _ _), Ecast (Econst_int z0 (Tint I32 Signed _)) (Tpointer _ _), Tint I32 Signed _ =>
          match getc t nd with Some (CI z) => if Int.eq z Int.zero && Int.eq z0 Int.zero then Some Int.zero else None | _ => None end
      | _, _, _, _ => None end.
    (* constants *)
    Fixpoint cst (a : expr) : option int :=
      match a with
      | Econst_int z ty => if i32t ty then Some z else None
      | Etempvar t ty => if intt ty then match getc t nd with Some (CI z) => Some z | _ => None end else None
      | Ecast a1 ty => if i32t ty && intt (typeof a1) then cst a1 else
          match ty, typeof a1, cst a1 with Tint IBool _ _, Tint I32 _ _, Some z => if Int.eq z Int.zero then Some z else None | _, _, _ => None end
      | Ebinop op a1 a2 ty => match nulz op a1 a2 ty with Some z => Some z | None =>
          if sgt (typeof a1) && sgt (typeof a2) && i32t ty then
          match cst a1, cst a2 with Some x, Some y => match cmpz op x y with Some b => Some (if b then Int.one else Int.zero) | None => None end | _, _ => None end else None end
      | _ => None
      end.
    Definition bplus (r : option (nat * Z)) (z : Z) : option (nat * Z) := match r with Some (j, d) => Some (j, d + z) | None => None end.
    Definition elty (ty : type) : option type := match ty with Tarray t _ _ | Tpointer t _ => Some t | _ => None end.
    Definition binp (p : option (nat * Z)) (a1 a2 : expr) : option (nat * Z) :=
      match a2 with
      | Econst_int n (Tint I32 Signed _) =>
          match elty (typeof a1) with Some ty => match ssz ty with Some s => bplus p (s * Int.signed n) | None => None end | None => None end
      | Etempvar t (Tint I32 _ _) =>
          match a1 with
          | Evar g (Tarray _ _ _) =>
              if mem_id g lv then None else match getc t nd, find (fun p => Pos.eqb g (fst p)) GB with
              | Some (CI z), Some (_, j) => if Int.eq z Int.zero then Some (j, 0) else None | _, _ => None end
          | _ => None end
      | _ => None
      end.
    (* as a value, as a place *)
    Fixpoint pp (a : expr) : option (nat * Z) * option (nat * Z) :=
      match a with
      | Etempvar t _ => (match getc t nd with Some (CP j d) => Some (j, d) | _ => None end, None)
      | Ecast a1 ty => (if ptrt ty && ptrt (typeof a1) then fst (pp a1) else None, None)
      | Eaddrof a1 _ => (snd (pp a1), None)
      | Ederef a1 ty => let p := fst (pp a1) in (match ty with Tarray _ _ _ => p | _ => None end, p)
      | Efield a1 f ty =>
          let p := match typeof a1 with
            | Tstruct Sn _ => match fofs Sn f FO with Some z => bplus (snd (pp a1)) z | None => None end
            | Tunion Sn _ => match fofs Sn f UO with Some z => bplus (snd (pp a1)) z | None => None end
            | _ => None end in
          (match ty with Tarray _ _ _ => p | _ => None end, p)
      | Ebinop op a1 a2 _ => (match op with Oadd => binp (fst (pp a1)) a1 a2 | _ => None end, None)
      | _ => (None, None)
      end.
    Definition pe (a : expr) := fst (pp a).
    Definition pl (a : expr) := snd (pp a).
    Definition is_cp (c : ccl) (r : option (nat * Z)) : bool := match c, r with CP j d, Some (j', d') => Nat.eqb j j' && (d =? d') | _, _ => false end.
    Definition ldc (ty : type) (s : lsrc) (c : ccl) : bool :=
      match access_mode ty with
      | By_value ch => existsb (fun p => let '(s', ch', c') := p in lsrc_eqb s s' && proj_sumbool (chunk_eq ch ch') && ccl_eqb c c') LK
      | _ => false end.
    Fixpoint link (c : ccl) (a : expr) : bool :=
      match a with
      | Evar g ty => negb (mem_id g lv) && ldc ty (LG g) c
      | Ecast a1 ty => ptrt ty && ptrt (typeof a1) && link c a1
      | Efield _ _ ty | Ederef _ ty => match pl a with Some (j, d) => ldc ty (LF j d) c | None => false end
      | _ => false
      end.
    Definition gxc (a : expr) : bool := gx WG lv fl a.
    Definition clc (c : ccl) (a : expr) : bool :=
      match c with
      | KAny => true
      | KGood => gxc a
      | CP _ _ => is_cp c (pe a) || link c a
      | CI z => match cst a with Some y => Int.eq y z | None => false end || link c a
      | CV => match a with
          | Etempvar t _ => match getc t nd with Some CV => true | _ => false end
          | Ecast (Econst_int z _) (Tpointer _ _) => Int.eq z Int.zero
          | _ => link c a end
      end.
    (* the place of a cursor *)
    Definition cur (a : expr) : bool :=
      match pl a with Some (j, d) => is32 (typeof a) && existsb (fun p => let '(j', d', n) := p in Nat.eqb j j' && (d =? d') && (n =? 0)) W | None => false end.
    Definition curl (a : expr) : bool := match a with Evar _ _ | Ederef _ _ => cur a | _ => false end.
    Definition set_c (id : ident) (a : expr) : bool :=
      (set_chk WG PG [] lv fl [] sl id a || curl a && negb (mem_id id sl)) && match getc id nd with Some c => clc c a | None => true end.
    Definition argc (c : ccl) (a : expr) (ty : type) : bool :=
      match c with CI z => match cst a with Some y => Int.eq y z | None => false end && intt (typeof a) && i32t ty | CV => false | _ => clc c a end.
    Fixpoint argsc (cs : list ccl) (al : list expr) (tys : list type) : bool :=
      match cs, al, tys with
      | [], [], [] => true
      | c :: cs', a :: al', ty :: tys' => argc c a ty && argsc cs' al' tys'
      | _, _, _ => false
      end.
    Definition resc (o : option ident) (c : ccl) : bool :=
      match o with
      | None => true
      | Some id => (mem_id id fl || ccl_eqb c KGood) && negb (mem_id id sl) && match getc id nd with Some c' => ccl_eqb c c' | None => true end
      end.
    Definition callc (o : option ident) (fid : ident) (tys : list type) (al : list expr) : bool :=
      negb (mem_id fid lv) &&
      (existsb (fun p => Pos.eqb fid (fst p) && argsc (c_cl (snd p)) al tys && resc o (c_rs (snd p))) T
       || existsb (fun p => Pos.eqb fid (fst p) && argsc (fst (snd p)) al tys && resc o (snd (snd p))) SP).
    Definition stw (l : expr) : bool :=
      match pl l, access_mode (typeof l) with
      | Some (j, d), By_value ch => existsb (fun p => let '(j', d', n) := p in Nat.eqb j j' && (d =? d') && (size_chunk ch =? n)) W
      | _, _ => false
      end.
    (* the value stored in a followed cell *)
    Definition sto (tt : option ident) (l r : expr) : bool :=
      match pl l, access_mode (typeof l) with
      | Some (j, d), By_value ch => negb (vcb LK j d (size_chunk ch)) || proj_sumbool (chunk_eq ch (chd d)) &&
          (if d =? 2 then fv tt r && sgt (typeof r) else clc CV r && ptrt (typeof l) && ptrt (typeof r))
      | _, _ => false
      end.
    (* t := x->flags; x->flags := f (t) *)
    Definition sqv (a b : statement) : bool :=
      match a, b with Sset t a1, Sassign l r => set_c t a1 && samel t a1 l && stw l && sto (Some t) l r | _, _ => false end.
    (* leaves the function *)
    Fixpoint ret (s : statement) : bool :=
      match s with
      | Sreturn _ => true
      | Ssequence a b => ret a || nrm a && match b with Sreturn _ => true | _ => false end
      | Sifthenelse c a b => match cst c with Some z => if Int.eq z Int.zero then ret b else ret a | None => ret a && ret b end
      | Sswitch a ls => match cst a with Some z => i32t (typeof a) && match lret (Int.unsigned z) ls with Some b => b | None => false end | None => false end
      | _ => false
      end
    with lret (z : Z) (ls : labeled_statements) : option bool :=
      match ls with LSnil => None | LScons (Some c) s r => if zeq c z then Some (ret s) else lret z r | LScons None _ r => lret z r end.
    Variable rs : ccl.
    Fixpoint ck (s : statement) : bool :=
      match s with
      | Sskip | Sbreak | Scontinue | Sgoto _ => true
      | Sassign l r => FW.hlv WG lv fl l || stw l && sto None l r || cur l && gxc r || (from lv PG l && isp (typeof l) && isp (typeof r) && px sl r)
      | Sset id a => set_c id a
      | Scall o (Evar fid (Tfunction tys _ _)) al => callc o fid tys al
      | Scall _ _ _ | Sbuiltin _ _ _ _ => false
      | Ssequence a b => sqv a b || ck a && (ret a || ck b)
      | Sloop a b => ck a && ck b
      | Sifthenelse c a b => match cst c with Some z => if Int.eq z Int.zero then ck b else ck a | None => ck a && ck b end
      | Sswitch a ls => match cst a with
          | Some z => if i32t (typeof a) then match lcas (Int.unsigned z) ls with Some b => b | None => ldef ls end else lck ls
          | None => lck ls end
      | Slabel _ a => ck a
      | Sreturn None => true
      | Sreturn (Some a) => argc rs a tint
      end
    with lck (ls : labeled_statements) : bool :=
      match ls with LSnil => true | LScons _ s r => ck s && lck r end
    with lcas (z : Z) (ls : labeled_statements) : option bool :=
      match ls with LSnil => None | LScons (Some c) s r => if zeq c z then Some (ck s && (ret s || lck r)) else lcas z r | LScons None _ r => lcas z r end
    with ldef (ls : labeled_statements) : bool :=
      match ls with LSnil => true | LScons None s r => ck s && lck r | LScons (Some _) _ r => ldef r end.
  End BODY.
  Definition T' : tab := map (fun p => (fst p, {| r_f := c_f (snd p); r_gp := []; r_rg := ccl_eqb (c_rs (snd p)) KGood; r_nl := [] |})) T.
  (* for the guess only: a load of a cursor looks like a load of a pointer global *)
  Fixpoint pgl (pg : ident) (cu : expr -> bool) (s : statement) : statement :=
    match s with
    | Sset id a => if cu a then Sset id (Evar pg (Tpointer Tvoid noattr)) else s
    | Ssequence a b => Ssequence (pgl pg cu a) (pgl pg cu b)
    | Sloop a b => Sloop (pgl pg cu a) (pgl pg cu b)
    | Sifthenelse c a b => Sifthenelse c (pgl pg cu a) (pgl pg cu b)
    | _ => s
    end.
  Definition plist (r : crow) : list (ident * ccl) := combine (map fst (fn_params (c_f r))) (c_cl r).
  Definition nd_c (r : crow) : list (ident * ccl) :=
    c_nd r ++ filter (fun p => match snd p with CP _ _ | CI _ => true | _ => false end) (plist r).
  Definition fl_c (r : crow) : list ident :=
    inf WG PG T' (lvsF (c_f r)) 30 (map fst (filter (fun p => negb (ccl_eqb (snd p) KGood)) (plist r)))
      (pgl (hd 1%positive PG) (curl (lvsF (c_f r)) (nd_c r)) (fn_body (c_f r))).
  Definition sl_c (r : crow) : list ident := sl_of PG {| r_f := c_f r; r_gp := []; r_rg := false; r_nl := [] |}.
  Definition par_c (r : crow) (fl sl : list ident) (nd : list (ident * ccl)) : bool :=
    Nat.eqb (length (fn_params (c_f r))) (length (c_cl r))
    && forallb (fun p => (ccl_eqb (snd p) KGood || mem_id (fst p) fl) && negb (mem_id (fst p) sl)
         && match getc (fst p) nd with Some c => ccl_eqb (snd p) c | None => true end) (plist r).
  Definition crow_chk (r : crow) : bool :=
    let fl := fl_c r in let sl := sl_c r in let nd := nd_c r in par_c r fl sl nd
    && match c_rs r with CI _ => match fn_return (c_f r) with Tint I32 _ _ => true | _ => false end | _ => true end
    && ck (lvsF (c_f r)) fl sl nd (c_rs r) (fn_body (c_f r)).
  Definition cb_chk : bool := forallb (fun p => crow_chk (snd p)) T.
  Definition cb_bad : list ident := map fst (filter (fun p => negb (crow_chk (snd p))) T).
End CHK.

Section RUN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables WP WG PG : list ident.
  Variables FO UO : list (ident * ident * Z).
  Variable LK : list (lsrc * memory_chunk * ccl).
  Variable GB : list (ident * nat).
  Variable W : list (nat * Z * Z).
  Variable SP : list (ident * (list ccl * ccl)).
  Variable T : list (ident * crow).
  Variable m0 : mem.
  Variable bs : nat -> block -> ptrofs -> Prop.

  Definition plus (o : ptrofs) (d : Z) : ptrofs := Ptrofs.add o (Ptrofs.repr d).
  Definition Wc (b : block) (i : Z) : Prop :=
    exists j d n o, In (j, d, n) W /\ bs j b o /\ Ptrofs.unsigned (plus o d) <= i < Ptrofs.unsigned (plus o d) + (if n =? 0 then 4 else n).
  Definition srcl (s : lsrc) (b : block) (o : ptrofs) : Prop :=
    match s with LG g => Genv.find_symbol ge g = Some b /\ o = Ptrofs.zero | LF j d => exists o0, bs j b o0 /\ o = plus o0 d end.
  Definition vcl (c : ccl) (v : val) : Prop :=
    match c with
    | KAny => True
    | KGood => HPv lp WG m0 v
    | CP j d => forall b o', v = Vptr b o' -> exists o, bs j b o /\ o' = plus o d
    | CI z => v = Vundef \/ v = Vint z
    | CV => v = Vundef \/ v = Vint Int.zero \/ exists b o, v = Vptr b o /\ bs 9 b o
    end.
  Definition JK (m : mem) : Prop := Ple (Mem.nextblock m0) (Mem.nextblock m) /\
    forall s ch c b o, In (s, ch, c) LK -> srcl s b o -> Mem.load ch m b (Ptrofs.unsigned o) = Mem.load ch m0 b (Ptrofs.unsigned o).
  (* a followed cell holds a value of its kind *)
  Definition CKv (d : Z) (v : val) : Prop := if d =? 2 then fok v else v = Vint Int.zero \/ exists b o, v = Vptr b o /\ bs 9 b o.
  Definition CK (d : Z) (m : mem) (b : block) (z : Z) : Prop := forall v, Mem.load (chd d) m b z = Some v -> CKv d v.
  Definition JF (m : mem) : Prop := forall j d n b o, In (j, d, n) W -> vcb LK j d n = true -> bs j b o ->
    CK d m0 b (Ptrofs.unsigned (plus o d)) -> CK d m b (Ptrofs.unsigned (plus o d)).
  Definition JU (m : mem) : Prop := (forall j d b o v, In (j, d, 0) W -> bs j b o -> Mem.load Mint32 m b (Ptrofs.unsigned (plus o d)) = Some v -> HPv lp WG m0 v) /\ JF m.
  (* their bytes *)
  Definition Vc (b : block) (i : Z) : Prop := exists j d n o, In (j, d, n) W /\ vcb LK j d n = true /\ bs j b o /\ Ptrofs.unsigned (plus o d) <= i < Ptrofs.unsigned (plus o d) + n.
  Definition JL (m : mem) : Prop := JK m /\ JU m.
  Notation Invc := (Inv lp WP PG [] m0 JL).
  Notation Relc := (Rel lp WP WG PG [] m0 Wc JL).

  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hwp : forallb (fun g => mem_id g WG) WP = true.
  Hypothesis Dwp : disj PG WG = true.
  Hypothesis Hfo : forall S f z co d bf, In (S, f, z) FO -> (genv_cenv ge) ! S = Some co -> field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) ->
    d = z /\ bf = Full.
  Hypothesis Huo : forall S f z co d bf, In (S, f, z) UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) ->
    d = z /\ bf = Full.
  Hypothesis Htab : cb_chk WG PG FO UO LK GB W SP T = true.
  Hypothesis Hres : forall id r, In (id, r) T ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (c_f r)).
  Hypothesis Hsp : forall fid cs c b fd m vs t m' v, In (fid, (cs, c)) SP -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Invc m -> Forall2 vcl cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> Relc m m' /\ vcl c v.
  Hypothesis Hlk : forall s ch c b o v, In (s, ch, c) LK -> srcl s b o -> Mem.load ch m0 b (Ptrofs.unsigned o) = Some v -> vcl c v.
  Hypothesis Hoff : forall s ch c b o i, In (s, ch, c) LK -> srcl s b o -> Ptrofs.unsigned o <= i < Ptrofs.unsigned o + size_chunk ch ->
    Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp PG b /\ ~ Wc b i.
  Hypothesis Hwc : forall b i, Wc b i -> ~ PB lp PG b.
  Hypothesis Hgb : forall g j b, In (g, j) GB -> Genv.find_symbol ge g = Some b -> bs j b Ptrofs.zero.

  (* a table has no cursor, or one cursor and nothing else *)
  Hypothesis Hcu : forall j d b o, In (j, d, 0) W -> bs j b o ->
    Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ forall j' d' n b' o', In (j', d', n) W -> bs j' b' o' -> n = 0 /\ b' = b /\ plus o' d' = plus o d.

  (* a followed cell overlaps no other *)
  Hypothesis Hvc : forall j d n b o, In (j, d, n) W -> vcb LK j d n = true -> bs j b o -> Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\
    forall j' d' n' o', In (j', d', n') W -> bs j' b o' -> (d' = d /\ n' = n /\ vcb LK j' d' n' = true /\ Ptrofs.unsigned (plus o' d') = Ptrofs.unsigned (plus o d)) \/
      Ptrofs.unsigned (plus o' d') + (if n' =? 0 then 4 else n') <= Ptrofs.unsigned (plus o d) \/ Ptrofs.unsigned (plus o d) + n <= Ptrofs.unsigned (plus o' d').
  Lemma JF_refl : JF m0.
  Proof. intros j d n b o _ _ _ H. exact H. Qed.
  Lemma JF_keep : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> Mem.unchanged_on Vc m m' -> JF m -> JF m'.
  Proof.
    intros m m' N U J j d n b o I V B H0 v L. apply (J _ _ _ _ _ I V B H0). rewrite <- L. symmetry. destruct (vcb_sz _ _ _ _ V) as (Sz & _).
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (proj1 (Hvc _ _ _ _ _ I V B)) N) | ].
    intros i Hi. rewrite <- Sz in Hi. exists j, d, n, o. auto.
  Qed.
  Lemma JF_store : forall ch m b o1 v m' j d, In (j, d, size_chunk ch) W -> bs j b o1 -> Mem.store ch m b (Ptrofs.unsigned (plus o1 d)) v = Some m' ->
    (vcb LK j d (size_chunk ch) = true -> ch = chd d /\ (CK d m b (Ptrofs.unsigned (plus o1 d)) -> CKv d (Val.load_result ch v))) -> JF m -> JF m'.
  Proof.
    intros ch m b o1 v m' j d I B St H J j' d' n' b' o' I' V' B' H0 w L. specialize (J _ _ _ _ _ I' V' B' H0). destruct (vcb_sz _ _ _ _ V') as (Sz & _).
    destruct (eq_block b' b) as [ -> | Nb ]; [ | apply J; rewrite <- L; symmetry; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact Nb ].
    destruct (Hvc _ _ _ _ _ I' V' B') as (_ & _ & X). pose proof (size_chunk_pos ch) as Pc.
    destruct (X _ _ _ _ I B) as [ (-> & En & Vj & Eo) | Y ].
    - rewrite Eo in *. destruct (H Vj) as (Ec & K). rewrite <- Ec in L. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in L. injection L as <-. exact (K J).
    - apply J. rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ St). right. rewrite <- Sz. destruct (size_chunk ch =? 0) eqn:Z0; [ apply Z.eqb_eq in Z0; lia | ]. lia.
  Qed.

  Lemma JL_keep : forall m m', Mem.unchanged_on (fun b i => R lp WG PG m0 b i /\ ~ Wc b i) m m' -> JK m -> JK m'.
  Proof.
    intros m m' U (N & J). split; [ exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ U)) | ].
    intros s ch c b o I S. rewrite <- (J _ _ _ _ _ I S). destruct (Hoff _ _ _ _ _ (Ptrofs.unsigned o) I S) as (V & _); [ pose proof (size_chunk_pos ch); lia | ].
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ unfold Mem.valid_block in *; exact (Plt_Ple_trans _ _ _ V N) | ].
    intros i Hi. destruct (Hoff _ _ _ _ _ i I S Hi) as (_ & A & B & C). split; [ split; assumption | exact C ].
  Qed.
  Lemma HjxL : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JL m -> JL m'.
  Proof.
    intros m m' U (K & J). split; [ revert K; apply JL_keep; eapply Mem.unchanged_on_implies; [ exact U | ]; intros b i (A & _) _; exact A | ].
    destruct J as (J & Jf). split; [ | revert Jf; apply JF_keep; [ exact (proj1 K) | eapply Mem.unchanged_on_implies; [ exact U | ]; intros b i (j & d & n & o & I & V & B & Hi) _;
      destruct (Hvc _ _ _ _ _ I V B) as (_ & N & _); split; [ exact N | apply (Hwc b i); exists j, d, n, o; rewrite (proj2 (Z.eqb_neq n 0) (proj2 (vcb_sz _ _ _ _ V))); auto ] ] ].
    intros j d b o v I B L. destruct (Hcu _ _ _ _ I B) as (V & N & _). apply (J _ _ _ _ _ I B). rewrite <- L. symmetry.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ V (proj1 K)) | ].
    intros i Hi. split; [ exact N | ]. apply (Hwc b i). exists j, d, 0, o. auto.
  Qed.
  (* where the stores go to a cell other than a cursor, there is no cursor *)
  Lemma JU_none : forall j d n b o m, In (j, d, n) W -> bs j b o -> n <> 0 -> JF m -> JU m.
  Proof. intros j d n b o m I B N Jf. split; [ | exact Jf ]. intros j0 d0 b0 o0 v I0 B0. destruct (Hcu _ _ _ _ I0 B0) as (_ & _ & X). destruct (X _ _ _ _ _ I B) as (X1 & _). destruct (N X1). Qed.

  Lemma wc_store : forall ty ch m b o v m', Invc m -> access_mode ty = By_value ch ->
    (forall i, Ptrofs.unsigned o <= i < Ptrofs.unsigned o + size_chunk ch -> Wc b i) -> JU m' -> assign_loc ge ty m b o Full v m' -> Relc m m'.
  Proof.
    intros ty ch m b o v m' I Am H Ju A. inv A; try congruence.
    match goal with X : access_mode ty = By_value ?c |- _ => assert (c = ch) by congruence; subst c end.
    match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rename X into St end.
    assert (U : Mem.unchanged_on (fun b' i => ~ Wc b' i) m m').
    { eapply Mem.store_unchanged_on; [ exact St | ]. intros i Hi N. exact (N (H i Hi)). }
    assert (Np : ~ PB lp PG b) by (apply (Hwc b (Ptrofs.unsigned o)); apply H; pose proof (size_chunk_pos ch); lia).
    split.
    - constructor.
      + exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
      + intros g bg G S. destruct (i_pg _ _ _ _ _ _ _ I g bg G S) as (w & Lw & Sw). exists w. split; [ | exact Sw ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact Lw | ]. left. intros ->. apply Np. exists g. split; assumption.
      + intros g bg w G. destruct G.
      + refine (conj (JL_keep _ _ _ (proj1 (i_jx _ _ _ _ _ _ _ I))) Ju). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & N) _. exact N.
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & _ & N) _. exact N.
  Qed.

  Definition St (fl sl : list ident) (nd : list (ident * ccl)) (le : temp_env) : Prop :=
    Pt lp WP WG m0 fl [] sl le /\ forall t c v, getc t nd = Some c -> le ! t = Some v -> v = Vundef \/ vcl c v.

  Lemma plus_plus : forall o d z, Ptrofs.add (plus o d) (Ptrofs.repr z) = plus o (d + z).
  Proof. intros o d z. unfold plus. rewrite Ptrofs.add_assoc. f_equal. rewrite Ptrofs.add_unsigned. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sym, Ptrofs.eqm_add; apply Ptrofs.eqm_unsigned_repr. Qed.
  (* a pointer passes through an i32 cast, so only for the constants *)
  Lemma intr_cast : forall ty ty' z v m v', intt ty = true -> i32t ty' = true -> v = Vundef \/ v = Vint z -> sem_cast v ty ty' m = Some v' -> v' = Vint z.
  Proof.
    intros ty ty' z v m v' A B D C. destruct ty as [ | [] ? ? | | | | | | | ]; try discriminate A; destruct ty' as [ | [] ? ? | | | | | | | ]; try discriminate B;
      destruct D as [ -> | -> ]; cbn in C; try discriminate C; injection C as <-; reflexivity.
  Qed.

  Section EX.
    Variables (lv fl sl : list ident) (nd : list (ident * ccl)) (e : env) (le : temp_env) (m : mem).
    Hypothesis HE : FW.Env lp WG m0 lv e.
    Hypothesis HS : St fl sl nd le.
    Hypothesis HI : Invc m.

    Lemma nulz_ok : forall op a1 a2 ty z v, nulz nd op a1 a2 ty = Some z -> eval_expr ge e le m (Ebinop op a1 a2 ty) v -> v = Vundef \/ v = Vint z.
    Proof.
      intros op a1 a2 ty z v C E. destruct op; try discriminate C. destruct a1 as [ | | | | | t tt | | | | | | | | ]; try discriminate C.
      destruct tt as [ | | | | t1 at1 | | | | ]; try discriminate C. destruct a2 as [ | | | | | | | | | | a2 tc | | | ]; try discriminate C.
      destruct a2 as [ z0 tz | | | | | | | | | | | | | ]; try discriminate C. destruct tz as [ | [] [] ? | | | | | | | ]; try discriminate C.
      destruct tc as [ | | | | t2 at2 | | | | ]; try discriminate C. destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate C.
      cbn [nulz] in C. destruct (getc t nd) as [ [ | | | y | ] | ] eqn:G; try discriminate C. destruct (Int.eq y Int.zero && Int.eq z0 Int.zero) eqn:Z; [ | discriminate C ].
      injection C as <-. apply andb_prop in Z as (Z1 & Z2). apply Int.same_if_eq in Z1, Z2. subst y z0. inv E; [ | nolv ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end. match goal with X : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in X; injection X as <- end.
      match goal with X : le ! t = Some _, Sb : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (proj2 HS _ _ _ G X) as [ -> | [ -> | -> ] ]; cbn in Sb; try discriminate Sb; rename Sb into Sb' end.
      right. vm_compute in Sb'. injection Sb' as <-. reflexivity.
    Qed.

    Lemma cst_ok : forall a z v, cst nd a = Some z -> eval_expr ge e le m a v -> v = Vundef \/ v = Vint z.
    Proof.
      induction a; intros z v C E; try discriminate C; cbn [cst] in C.
      - destruct (i32t t); [ | discriminate C ]. injection C as <-. inv E; [ right; reflexivity | nolv ].
      - destruct (intt t); [ | discriminate C ]. destruct (getc i nd) as [ [ | | | y | ] | ] eqn:G; try discriminate C. injection C as ->.
        inv E; [ | nolv ]. destruct (proj2 HS _ _ _ G ltac:(eassumption)) as [ X | X ]; [ left; exact X | exact X ].
      - destruct (nulz nd b a1 a2 t) as [ z0 | ] eqn:Nz; [ injection C as ->; exact (nulz_ok _ _ _ _ _ _ Nz E) | ].
        destruct (sgt (typeof a1)) eqn:S1; [ | discriminate C ]. destruct (sgt (typeof a2)) eqn:S2; [ | discriminate C ]. destruct (i32t t); [ | discriminate C ]. cbn [andb] in C.
        destruct (cst nd a1) as [ x | ]; [ | discriminate C ]. destruct (cst nd a2) as [ y | ]; [ | discriminate C ].
        destruct (cmpz b x y) as [ r | ] eqn:K; [ | discriminate C ]. injection C as <-. inv E; [ | nolv ].
        match goal with X : eval_expr _ _ _ _ a1 _, Y : eval_expr _ _ _ _ a2 _, Z : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
          pose proof (IHa1 _ _ eq_refl X) as A1; pose proof (IHa2 _ _ eq_refl Y) as A2; rename Z into Sb end.
        destruct A1 as [ -> | -> ]; destruct A2 as [ -> | -> ]; try (rewrite (cmpz_ok _ _ _ _ _ _ _ _ S1 S2 K) in Sb; injection Sb as <-; right; destruct r; reflexivity).
        all: exfalso; clear - S1 S2 K Sb; destruct b; try discriminate K; destruct (typeof a1) as [ | [] [] ? | | | | | | | ]; try discriminate S1;
          destruct (typeof a2) as [ | [] [] ? | | | | | | | ]; try discriminate S2; discriminate Sb.
      - destruct (i32t t && intt (typeof a)) eqn:I12.
        2: { destruct t as [ | [] ? ? | | | | | | | ]; try discriminate C. destruct (typeof a) as [ | [] ? ? | | | | | | | ] eqn:Ty; try discriminate C.
             destruct (cst nd a) as [ y | ] eqn:K; [ | discriminate C ]. destruct (Int.eq y Int.zero) eqn:Y; [ | discriminate C ]. injection C as ->. apply Int.same_if_eq in Y. subst z.
             inv E; [ | nolv ]. match goal with X : eval_expr _ _ _ _ a _, Ca : sem_cast _ _ _ _ = Some _ |- _ => destruct (IHa _ _ eq_refl X) as [ -> | -> ]; rewrite Ty in Ca; cbn in Ca; [ discriminate Ca | ]; try rewrite Int.eq_true in Ca; injection Ca as <-; right; reflexivity end. }
        apply andb_prop in I12 as (I1 & I2). inv E; [ | nolv ].
        match goal with X : sem_cast _ _ _ _ = Some _, Y : eval_expr _ _ _ _ a _ |- _ => right; exact (intr_cast _ _ _ _ _ _ I2 I1 (IHa _ _ C Y) X) end.
    Qed.

    Lemma bplus_inv : forall r z j d, bplus r z = Some (j, d) -> exists d0, r = Some (j, d0) /\ d = d0 + z.
    Proof. intros [ (j0, d0) | ] z j d H; [ injection H as <- <-; eauto | discriminate H ]. Qed.
    Lemma arr_ref : forall a ty n at0 v, typeof a = Tarray ty n at0 -> eval_expr ge e le m a v -> (match a with Efield _ _ _ | Ederef _ _ => True | _ => False end) ->
      exists b o bf, eval_lvalue ge e le m a b o bf /\ v = Vptr b o.
    Proof.
      intros a ty n at0 v Ty E Sh. destruct a; try contradiction; inv E;
        match goal with L : eval_lvalue _ _ _ _ _ ?b ?o ?bf, D : deref_loc _ _ _ _ _ _ |- _ => exists b, o, bf; split; [ exact L | ];
          cbn [typeof] in *; subst; inv D; cbn [access_mode] in *; try discriminate; try reflexivity end;
        match goal with X : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv X end.
    Qed.

    Lemma fld_ok : forall a f ty b0 o' bf j d,
      (forall b o' bf j d, eval_lvalue ge e le m a b o' bf -> snd (pp FO UO GB lv nd a) = Some (j, d) -> bf = Full /\ exists o, bs j b o /\ o' = plus o d) ->
      snd (pp FO UO GB lv nd (Efield a f ty)) = Some (j, d) -> eval_lvalue ge e le m (Efield a f ty) b0 o' bf -> bf = Full /\ exists o, bs j b0 o /\ o' = plus o d.
    Proof.
      intros a f ty b0 o' bf j d IH C L. cbn [pp snd] in C.
      assert (X : forall b o j d, eval_expr ge e le m a (Vptr b o) -> access_mode (typeof a) = By_copy -> snd (pp FO UO GB lv nd a) = Some (j, d) -> exists o1, bs j b o1 /\ o = plus o1 d).
      { intros b o j1 d1 Ev Am P. destruct a; try discriminate P; inv Ev;
          match goal with L1 : eval_lvalue _ _ _ _ _ _ _ _, D : deref_loc _ _ _ _ _ _ |- _ =>
            destruct (IH _ _ _ _ _ L1 P) as (-> & Y); cbn [typeof] in *; inv D; try congruence; exact Y end. }
      inv L; match goal with Ty : typeof a = _ |- _ => rewrite Ty in C; rewrite Ty in X end;
        destruct (fofs _ _ _) as [ z | ] eqn:F; try discriminate C; apply fofs_in in F; destruct (bplus_inv _ _ _ _ C) as (d0 & P & ->);
        match goal with E1 : eval_expr _ _ _ _ a _ |- _ => destruct (X _ _ _ _ E1 eq_refl P) as (o1 & B & ->) end.
      - match goal with K : _ ! _ = Some _, D : field_offset _ _ _ = OK _ |- _ => destruct (Hfo _ _ _ _ _ _ F K D) as (-> & ->) end.
        split; [ reflexivity | exists o1; split; [ exact B | apply plus_plus ] ].
      - match goal with K : _ ! _ = Some _, D : union_field_offset _ _ _ = OK _ |- _ => destruct (Huo _ _ _ _ _ _ F K D) as (-> & ->) end.
        split; [ reflexivity | exists o1; split; [ exact B | apply plus_plus ] ].
    Qed.

    Lemma pp_ok : forall a,
      (forall v j d, eval_expr ge e le m a v -> fst (pp FO UO GB lv nd a) = Some (j, d) -> vcl (CP j d) v)
      /\ (forall b o' bf j d, eval_lvalue ge e le m a b o' bf -> snd (pp FO UO GB lv nd a) = Some (j, d) -> bf = Full /\ exists o, bs j b o /\ o' = plus o d).
    Proof.
      induction a; (split; [ intros v j d E C b0 o' Ev; subst v | intros b0 o' bf j d E C ]); try discriminate C.
      - (* temp *)
        cbn [pp fst] in C. destruct (getc i nd) as [ [ | | j0 d0 | | ] | ] eqn:G; try discriminate C. injection C as -> ->.
        inv E; [ | nolv ]. destruct (proj2 HS _ _ _ G ltac:(eassumption)) as [ X | X ]; [ discriminate X | exact (X _ _ eq_refl) ].
      - (* deref, value *)
        cbn [pp fst] in C. destruct t eqn:Et; try discriminate C.
        destruct (arr_ref (Ederef a (Tarray t0 z a0)) _ _ _ _ eq_refl E I) as (b1 & o1 & bf & L & X). injection X as <- <-. inv L.
        match goal with X : eval_expr _ _ _ _ a _ |- _ => exact (proj1 IHa _ _ _ X C _ _ eq_refl) end.
      - (* deref, place *)
        cbn [pp snd] in C. inv E. split; [ reflexivity | ]. match goal with X : eval_expr _ _ _ _ a _ |- _ => exact (proj1 IHa _ _ _ X C _ _ eq_refl) end.
      - (* addrof *)
        cbn [pp fst] in C. inv E; [ | nolv ]. match goal with X : eval_lvalue _ _ _ _ a _ _ _ |- _ => exact (proj2 (proj2 IHa _ _ _ _ _ X C)) end.
      - (* binop *)
        destruct b; try discriminate C. inv E; [ | nolv ].
        match goal with X : eval_expr _ _ _ _ a1 ?w, Y : eval_expr _ _ _ _ a2 ?u, Z : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => rename X into E1; rename Y into E2; rename Z into Sb; rename w into v1; rename u into v2 end.
        cbn [pp fst] in C. unfold binp in C. destruct a2 as [ n tn | | | | | tm tt | | | | | | | | ]; try discriminate C.
        + destruct tn as [ | [] [] ta | | | | | | | ]; try discriminate C. destruct (elty (typeof a1)) as [ ty | ] eqn:Ty; [ | discriminate C ].
          destruct (ssz ty) as [ s | ] eqn:Sz; [ | discriminate C ]. destruct (bplus_inv _ _ _ _ C) as (d0 & P & ->). inv E2; [ | nolv ].
          assert (X : exists o1, v1 = Vptr b0 o1 /\ o' = Ptrofs.add o1 (Ptrofs.repr (s * Int.signed n))).
          { pose proof (ssz_ok (prog_comp_env lp) _ _ Sz) as Sz'. clear - Sb Sz' Ty.
            assert (M : Ptrofs.mul (Ptrofs.repr s) (Ptrofs.of_ints n) = Ptrofs.repr (s * Int.signed n)).
            { unfold Ptrofs.of_ints, Ptrofs.mul. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. }
            destruct (typeof a1) as [ | | | | t1 at1 | t1 z1 at1 | | | ]; try discriminate Ty; injection Ty as ->;
              destruct v1; cbn in Sb; try discriminate Sb; injection Sb as <- <-; rewrite Sz', M; eexists; split; reflexivity. }
          destruct X as (o1 & -> & ->). destruct (proj1 IHa1 _ _ _ E1 P _ _ eq_refl) as (o & B & ->). exists o. split; [ exact B | apply plus_plus ].
        + destruct tt as [ | [] sg ta | | | | | | | ]; try discriminate C. destruct a1 as [ | | | | g tg | | | | | | | | | ]; try discriminate C.
          destruct tg as [ | | | | | ty z at0 | | | ]; try discriminate C. destruct (mem_id g lv) eqn:Lv; [ discriminate C | ].
          destruct (getc tm nd) as [ [ | | | z0 | ] | ] eqn:G; try discriminate C. destruct (find (fun p => Pos.eqb g (fst p)) GB) as [ (g', j') | ] eqn:F; [ | discriminate C ].
          destruct (Int.eq z0 Int.zero) eqn:Z; [ | discriminate C ]. apply Int.same_if_eq in Z. subst z0. injection C as -> <-.
          apply find_some in F as (F & G'). cbn [fst] in G'. apply Pos.eqb_eq in G'. subst g'.
          inv E2; [ | nolv ]. destruct (proj2 HS _ _ _ G ltac:(eassumption)) as [ X | [ X | X ] ]; subst v2; cbn in Sb; try discriminate Sb; [ destruct v1; discriminate Sb | destruct v1; discriminate Sb | ].
          inv E1. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (glob_lv _ _ _ _ _ HE _ _ _ _ _ _ _ Lv L) as (Sy & -> & ->) end.
          match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof access_mode] in *; try discriminate end.
          cbn in Sb. (match type of Sb with (if ?c then _ else _) = _ => destruct c | _ => idtac end); try discriminate Sb; injection Sb as <- <-. exists Ptrofs.zero. split; [ exact (Hgb _ _ _ F Sy) | ].
          unfold plus. f_equal. replace (ptrofs_of_int sg Int.zero) with Ptrofs.zero by (destruct sg; reflexivity). rewrite Ptrofs.mul_zero. reflexivity.
      - (* cast *)
        cbn [pp fst] in C. destruct (ptrt t && ptrt (typeof a)); [ | discriminate C ]. inv E; [ | nolv ].
        match goal with X : sem_cast _ _ _ _ = Some _ |- _ => apply (sem_cast_vptr_inv _ _ _ _ _ _) in X; subst end.
        match goal with X : eval_expr _ _ _ _ a _ |- _ => exact (proj1 IHa _ _ _ X C _ _ eq_refl) end.
      - (* field, value *)
        assert (Ta : exists ty z at0, t = Tarray ty z at0) by (cbn [pp fst] in C; destruct t; try discriminate C; eauto). destruct Ta as (ty & z & at0 & ->).
        destruct (arr_ref (Efield a i (Tarray ty z at0)) _ _ _ _ eq_refl E I) as (b1 & o1 & bf & L & X). injection X as <- <-.
        exact (proj2 (fld_ok _ _ _ _ _ _ _ _ (proj2 IHa) C L)).
      - exact (fld_ok _ _ _ _ _ _ _ _ (proj2 IHa) C E).
    Qed.

    Lemma ldc_ok : forall ty s c b o v, ldc LK ty s c = true -> srcl s b o -> deref_loc ty m b o Full v -> vcl c v.
    Proof.
      intros ty s c b o v H S D. unfold ldc in H. destruct (access_mode ty) as [ ch | | | ] eqn:Am; try discriminate H.
      apply existsb_exists in H as (((s', ch'), c') & I & H). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply lsrc_eqb_ok in H1. apply ccl_eqb_ok in H3. destruct (chunk_eq ch ch') as [ <- | ]; [ | discriminate H2 ]. subst s' c'.
      inv D; try congruence. match goal with X : access_mode ty = By_value ?k |- _ => assert (k = ch) by congruence; subst k end.
      match goal with X : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in X; rewrite (proj2 (proj1 (i_jx _ _ _ _ _ _ _ HI)) _ _ _ _ _ I S) in X; exact (Hlk _ _ _ _ _ _ I S X) end.
    Qed.
    Lemma cast_vcl : forall c v1 v ty ty' m1, (forall z, c <> CI z) -> c <> CV -> sem_cast v1 ty ty' m1 = Some v -> vcl c v1 -> vcl c v.
    Proof.
      intros c v1 v ty ty' m1 N N2 C H. destruct c as [ | | j d | z | ]; [ exact I | | | destruct (N z eq_refl) | destruct (N2 eq_refl) ]; intros b o ->;
        apply (sem_cast_vptr_inv _ _ _ _ _ _) in C; subst v1; exact (H b o eq_refl).
    Qed.
    Lemma link_ok : forall a c v, link FO UO LK GB lv nd c a = true -> eval_expr ge e le m a v -> vcl c v \/ v = Vundef.
    Proof.
      assert (PL : forall a c v, (match a with Efield _ _ _ | Ederef _ _ => True | _ => False end) ->
        match pl FO UO GB lv nd a with Some (j, d) => ldc LK (typeof a) (LF j d) c | None => false end = true -> eval_expr ge e le m a v -> vcl c v).
      { intros a c v Sh H E. destruct (pl FO UO GB lv nd a) as [ (j, d) | ] eqn:P; [ | discriminate H ]. destruct a; try contradiction; inv E;
          match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (proj2 (pp_ok _) _ _ _ _ _ L P) as (-> & o & B & ->) end;
          (eapply ldc_ok; [ exact H | exists o; split; [ exact B | reflexivity ] | assumption ]). }
      induction a; intros c v H E; try discriminate H; try (left; match type of E with eval_expr _ _ _ _ ?x _ => exact (PL x _ _ I H E) end).
      - cbn [link] in H. apply andb_prop in H as (N & H). apply negb_true_iff in N. inv E.
        match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (glob_lv _ _ _ _ _ HE _ _ _ _ _ _ _ N L) as (Sy & -> & ->) end.
        left. eapply ldc_ok; [ exact H | split; [ exact Sy | reflexivity ] | assumption ].
      - cbn [link] in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). inv E; [ | nolv ].
        match goal with X : eval_expr _ _ _ _ a _ |- _ => destruct (IHa _ _ H3 X) as [ Y | -> ] end;
          match goal with X : sem_cast ?w _ _ _ = Some _ |- _ => rename X into Ca end;
          destruct (typeof a); try discriminate H2; destruct t; try discriminate H1; [ | discriminate Ca ].
        left. destruct c as [ | | j d | z | ]; [ exact I | exact (cast_vcl KGood _ _ _ _ _ ltac:(discriminate) ltac:(discriminate) Ca Y) | exact (cast_vcl (CP j d) _ _ _ _ _ ltac:(discriminate) ltac:(discriminate) Ca Y) | | ].
        2: { destruct Y as [ -> | [ -> | (b1 & o1 & -> & B1) ] ]; cbn in Ca; [ discriminate Ca | | ]; injection Ca as <-; right; [ left; reflexivity | right; exists b1, o1; auto ]. }
        destruct Y as [ -> | -> ]; cbn in Ca; [ discriminate Ca | injection Ca as <-; right; reflexivity ].
    Qed.
    Lemma clc_ok : forall c a v, clc WG FO UO LK GB lv fl nd c a = true -> eval_expr ge e le m a v -> v = Vundef \/ vcl c v.
    Proof.
      intros c a v H E. destruct c as [ | | j d | z | ]; cbn [clc] in H.
      - right; exact I.
      - right. exact (gx_ok _ _ _ _ _ _ _ _ _ HE _ _ _ _ (proj1 HS) H E).
      - apply orb_true_iff in H as [ H | H ]; [ | destruct (link_ok _ _ _ H E); tauto ]. right. unfold pe in H.
        destruct (fst (pp FO UO GB lv nd a)) as [ (j', d') | ] eqn:P; [ | discriminate H ]. cbn in H. apply andb_prop in H as (A & B).
        apply Nat.eqb_eq in A. apply Z.eqb_eq in B. subst j' d'. exact (proj1 (pp_ok a) _ _ _ E P).
      - apply orb_true_iff in H as [ H | H ]; [ | destruct (link_ok _ _ _ H E); tauto ]. destruct (cst nd a) as [ y | ] eqn:P; [ | discriminate H ].
        apply Int.same_if_eq in H. subst y. right. exact (cst_ok _ _ _ P E).
      - assert (K : link FO UO LK GB lv nd CV a = true -> v = Vundef \/ vcl CV v) by (intros K; destruct (link_ok _ _ _ K E); tauto).
        destruct a as [ | | | | | t ty | | | | | a ty | | | ]; try exact (K H).
        + destruct (getc t nd) as [ [ | | | | ] | ] eqn:G; try discriminate H. inv E; [ | nolv ]. exact (proj2 HS _ _ _ G ltac:(eassumption)).
        + destruct a as [ z tz | | | | | | | | | | | | | ]; try exact (K H). destruct ty as [ | | | | t at0 | | | | ]; try exact (K H). apply Int.same_if_eq in H. subst z.
          inv E; [ | nolv ]. match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv ] end.
          match goal with X : sem_cast _ _ _ _ = Some _ |- _ => rename X into Ca end. cbn [typeof] in Ca.
          destruct tz as [ | [] [] ? | ? ? | [] ? | | | | | ]; cbn in Ca; try discriminate Ca; injection Ca as <-; right; right; left; reflexivity.
    Qed.
    Lemma argc_ok : forall c a v v' ty m1, argc WG FO UO LK GB lv fl nd c a ty = true -> eval_expr ge e le m a v -> sem_cast v (typeof a) ty m1 = Some v' -> vcl c v'.
    Proof.
      intros c a v v' ty m1 H E C. unfold argc in H.
      assert (K : (forall z, c <> CI z) -> c <> CV -> clc WG FO UO LK GB lv fl nd c a = true -> vcl c v').
      { intros N N2 H'. destruct (clc_ok _ _ _ H' E) as [ -> | Y ]; [ | exact (cast_vcl _ _ _ _ _ _ N N2 C Y) ].
        destruct c as [ | | j d | z | ]; [ exact I | | | destruct (N z eq_refl) | destruct (N2 eq_refl) ]; intros b o ->; apply (sem_cast_vptr_inv _ _ _ _ _ _) in C; discriminate C. }
      destruct c as [ | | j d | z | ]; try (exact (K ltac:(discriminate) ltac:(discriminate) H)); [ | discriminate H ].
      apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). destruct (cst nd a) as [ y | ] eqn:P; [ | discriminate H1 ].
      apply Int.same_if_eq in H1. subst y. right. exact (intr_cast _ _ _ _ _ _ H2 H3 (cst_ok _ _ _ P E) C).
    Qed.
    Lemma argsc_ok : forall cs al tys vl, argsc WG FO UO LK GB lv fl nd cs al tys = true -> eval_exprlist ge e le m al tys vl -> Forall2 vcl cs vl.
    Proof.
      intros cs al tys vl H E. revert cs H. induction E; intros [ | c cs ] Hc; try discriminate Hc; [ constructor | ].
      cbn [argsc] in Hc. apply andb_prop in Hc as (Hc1 & Hc2). constructor; [ eapply argc_ok; eassumption | exact (IHE _ Hc2) ].
    Qed.
    Lemma cst_ty : forall a z, cst nd a = Some z -> exists sz sg at0, typeof a = Tint sz sg at0.
    Proof.
      intros a z H. destruct a; try discriminate H; cbn [cst typeof] in *.
      - destruct t; try discriminate H; eauto.
      - destruct t as [ | [] ? ? | | | | | | | ]; try discriminate H; eauto.
      - destruct (nulz nd b a1 a2 t) as [ z0 | ] eqn:Nz.
        { unfold nulz in Nz. destruct b; try discriminate Nz. destruct a1; try discriminate Nz. destruct t0; try discriminate Nz. destruct a2; try discriminate Nz. destruct a2; try discriminate Nz.
          destruct t2 as [ | [] [] ? | | | | | | | ]; try discriminate Nz. destruct t1; try discriminate Nz. destruct t as [ | [] [] ? | | | | | | | ]; try discriminate Nz. eauto. }
        destruct t as [ | [] ? ? | | | | | | | ]; try (destruct (sgt (typeof a1) && sgt (typeof a2)); discriminate H); eauto; rewrite andb_false_r in H; discriminate H.
      - destruct t as [ | [] ? ? | | | | | | | ]; try discriminate H; eauto.
    Qed.
    Lemma cst_bool : forall a z v b, cst nd a = Some z -> eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b -> b = negb (Int.eq z Int.zero).
    Proof.
      intros a z v b H E B. destruct (cst_ty _ _ H) as (sz & sg & at0 & Ty). rewrite Ty in B.
      destruct (cst_ok _ _ _ H E) as [ -> | -> ]; destruct sz, sg; cbn in B; congruence.
    Qed.

    Lemma cur_ok : forall l b o bf, cur FO UO GB W lv nd l = true -> eval_lvalue ge e le m l b o bf ->
      bf = Full /\ access_mode (typeof l) = By_value Mint32 /\ exists j d o1, In (j, d, 0) W /\ bs j b o1 /\ o = plus o1 d.
    Proof.
      intros l b o bf H L. unfold cur in H. destruct (pl FO UO GB lv nd l) as [ (j, d) | ] eqn:P; [ | discriminate H ]. apply andb_prop in H as (Am & H).
      apply existsb_exists in H as (((j', d'), n) & I & H). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2, H3. subst j' d' n. destruct (proj2 (pp_ok l) _ _ _ _ _ L P) as (-> & o1 & B & ->).
      split; [ reflexivity | split; [ exact (is32_am _ Am) | eauto 7 ] ].
    Qed.
    Lemma curl_ok : forall a v, curl FO UO GB W lv nd a = true -> eval_expr ge e le m a v -> HPv lp WG m0 v.
    Proof.
      intros a v H E.
      assert (X : exists b o bf, eval_lvalue ge e le m a b o bf /\ deref_loc (typeof a) m b o bf v) by (destruct a; try discriminate H; inv E; eauto).
      destruct X as (b & o & bf & L & D). assert (H' : cur FO UO GB W lv nd a = true) by (destruct a; try discriminate H; exact H).
      destruct (cur_ok _ _ _ _ H' L) as (-> & Am & j & d & o1 & I & B & ->). inv D; try congruence.
      match goal with X : access_mode _ = By_value ?k |- _ => assert (k = Mint32) by congruence; subst k end.
      exact (proj1 (proj2 (i_jx _ _ _ _ _ _ _ HI)) _ _ _ _ _ I B ltac:(eassumption)).
    Qed.
    Lemma cu_store : forall l b o bf v1 v ty m1 m', cur FO UO GB W lv nd l = true -> eval_lvalue ge e le m l b o bf -> HPv lp WG m0 v1 -> sem_cast v1 ty (typeof l) m1 = Some v ->
      assign_loc ge (typeof l) m b o bf v m' -> Relc m m'.
    Proof.
      intros l b o bf v1 v ty m1 m' H L Hv Ca A. destruct (cur_ok _ _ _ _ H L) as (-> & Am & j & d & o1 & I & B & ->).
      refine (wc_store _ _ _ _ _ _ _ HI Am _ _ A); [ intros i Hi; exists j, d, 0, o1; auto | ].
      split; [ | intros j' d' n' b' o' I' V' B'; destruct (Hcu _ _ _ _ I B) as (_ & _ & X); destruct (X _ _ _ _ _ I' B') as (-> & _); destruct (proj2 (vcb_sz _ _ _ _ V') eq_refl) ].
      intros j' d' b' o' w I' B' Lw. destruct (Hcu _ _ _ _ I B) as (_ & _ & X). destruct (X _ _ _ _ _ I' B') as (_ & -> & E). rewrite E in Lw.
      inv A; try congruence. match goal with X : access_mode _ = By_value ?k |- _ => assert (k = Mint32) by congruence; subst k end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rewrite (Mem.load_store_same _ _ _ _ _ _ X) in Lw end.
      injection Lw as <-. intros b2 o2 Q. assert (Xv : v = Vptr b2 o2) by (unfold Val.load_result in Q; change Archi.ptr64 with false in Q; destruct v; congruence). rewrite Xv in Ca.
      apply (sem_cast_vptr_inv _ _ _ _ _ _) in Ca. exact (Hv _ _ Ca).
    Qed.

    Lemma set_c_ok : forall id a v, set_c WG PG FO UO LK GB W lv fl sl nd id a = true -> eval_expr ge e le m a v -> St fl sl nd (PTree.set id v le).
    Proof.
      intros id a v H E. unfold set_c in H. apply andb_prop in H as (H1 & H2). split.
      - apply orb_true_iff in H1 as [ H1 | H1 ]; [ eapply set_ok; try eassumption; try reflexivity; exact (proj1 HS) | ].
        apply andb_prop in H1 as (H1 & H3). apply negb_true_iff in H3. apply Pt_set; [ exact (proj1 HS) | intros _; exact (curl_ok _ _ H1 E) | discriminate | congruence ].
      - intros t c w G L. destruct (peq t id) as [ -> | N ]; [ | rewrite PTree.gso in L by exact N; exact (proj2 HS _ _ _ G L) ].
        rewrite PTree.gss in L. injection L as <-. rewrite G in H2. exact (clc_ok _ _ _ H2 E).
    Qed.
    Lemma stw_ok : forall tt l r b o bf v2 v m', stw FO UO GB W lv nd l = true -> sto WG FO UO LK GB lv fl nd tt l r = true -> eval_lvalue ge e le m l b o bf ->
      (forall t w, tt = Some t -> le ! t = Some w -> access_mode (typeof l) = By_value Mint16signed -> bf = Full -> CK 2 m b (Ptrofs.unsigned o) -> fok w) ->
      eval_expr ge e le m r v2 -> sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m b o bf v m' -> Relc m m'.
    Proof.
      intros tt l r b o bf v2 v m' H H' L Ht Er Ca A. unfold stw in H. unfold sto in H'. destruct (pl FO UO GB lv nd l) as [ (j, d) | ] eqn:P; [ | discriminate H ].
      destruct (access_mode (typeof l)) as [ ch | | | ] eqn:Am; try discriminate H.
      apply existsb_exists in H as (((j', d'), n) & Iw & H). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2, H3. subst j' d' n. destruct (proj2 (pp_ok l) _ _ _ _ _ L P) as (-> & o1 & B & ->).
      assert (Nz : size_chunk ch <> 0) by (pose proof (size_chunk_pos ch); lia).
      refine (wc_store _ _ _ _ _ _ _ HI Am _ (JU_none _ _ _ _ _ _ Iw B Nz _) A); [ intros i Hi; exists j, d, (size_chunk ch), o1; rewrite (proj2 (Z.eqb_neq _ _) Nz); auto | ].
      inv A; try congruence. match goal with X : access_mode _ = By_value ?k |- _ => assert (k = ch) by congruence; subst k end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rename X into St0 end.
      refine (JF_store _ _ _ _ _ _ _ _ Iw B St0 _ (proj2 (proj2 (i_jx _ _ _ _ _ _ _ HI)))).
      intros Vb. rewrite Vb in H'. cbn [negb orb] in H'. apply andb_prop in H' as (Hc & H'). apply proj_sumbool_true in Hc. split; [ exact Hc | ]. intros K. unfold CKv, CK in *. subst ch.
      unfold chd in *. destruct (d =? 2) eqn:D2.
      - apply Z.eqb_eq in D2. subst d. apply andb_prop in H' as (F & Sg).
        assert (X : forall i, v2 = Vint i -> Int.size i <= 11).
        { eapply fv_ok; [ exact F | | exact Er ]. intros t w i Et Lt ->. specialize (Ht _ _ Et Lt eq_refl eq_refl). apply rg_sz. unfold rg.
          assert (Q : fok (Vint i)) by (apply Ht; intros v0 L0; exact (K v0 L0)). specialize (Q i eq_refl). pose proof (Int.unsigned_range i) as R0.
          assert (Int.unsigned i < 2048) by (unfold Int.signed in Q; destruct (zlt (Int.unsigned i) Int.half_modulus); [ lia | change Int.modulus with 4294967296 in *; lia ]). lia. }
        destruct (typeof l) as [ | [] [] ? | ? ? | [] ? | | | | | ]; try discriminate Am.
        destruct (typeof r) as [ | [] [] ? | | | | | | | ]; try discriminate Sg; destruct v2 as [ | i | | | | ]; try discriminate Ca; injection Ca as <-;
          (intros q Q; injection Q as <-; specialize (X i eq_refl); rewrite !(sx11 _ X); apply sz_rg in X; rewrite (sgn11 _ X); exact X).
      - apply andb_prop in H' as (H' & P2). apply andb_prop in H' as (Cv & P1). destruct (typeof l); try discriminate P1. destruct (typeof r); try discriminate P2.
        destruct (clc_ok _ _ _ Cv Er) as [ -> | [ -> | [ -> | (b2 & o2 & -> & B2) ] ] ]; cbn in Ca; try discriminate Ca; injection Ca as <-; cbn; [ left; reflexivity | right; exists b2, o2; auto ].
    Qed.
  End EX.

  Lemma resc_ok : forall fl sl nd o c v le, resc fl sl nd o c = true -> vcl c v -> St fl sl nd le -> St fl sl nd (set_opttemp o v le).
  Proof.
    intros fl sl nd [ id | ] c v le H V S; [ | exact S ]. cbn [resc set_opttemp] in *. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply negb_true_iff in H2. split.
    - apply Pt_set; [ exact (proj1 S) | | discriminate | congruence ]. intros N. rewrite N in H1. apply ccl_eqb_ok in H1. subst c. exact V.
    - intros t c' w G L. destruct (peq t id) as [ -> | N ]; [ | rewrite PTree.gso in L by exact N; exact (proj2 S _ _ _ G L) ].
      rewrite PTree.gss in L. injection L as <-. rewrite G in H3. apply ccl_eqb_ok in H3. subst c'. right. exact V.
  Qed.

  (* the statements that leave the function *)
  Lemma ret_ok : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    forall lv fl sl nd, FW.Env lp WG m0 lv e -> St fl sl nd le -> ret nd s = true -> exists v, out = Out_return v.
  Proof.
    intros e le m s t le' m' out H. induction H; intros lv fl sx nd HE HS C; try discriminate C; eauto.
    - (* seq *) cbn [ret] in C. apply orb_true_iff in C as [ C | C ]; [ destruct (IHexec_stmt1 _ _ _ _ HE HS C) as (v & X); discriminate X | ].
      apply andb_prop in C as (_ & C). destruct s2; try discriminate C. match goal with X : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv X; eauto end.
    - cbn [ret] in C. apply orb_true_iff in C as [ C | C ]; [ exact (IHexec_stmt _ _ _ _ HE HS C) | ].
      apply andb_prop in C as (C1 & _). destruct (H0 (nrm_ok _ _ _ _ _ _ _ _ _ H C1)).
    - (* if *) cbn [ret] in C. apply (IHexec_stmt _ _ _ _ HE HS). destruct (cst nd a) as [ z | ] eqn:K.
      + assert (B : b = negb (Int.eq z Int.zero)) by (eapply cst_bool; eassumption). subst b. destruct (Int.eq z Int.zero); exact C.
      + apply andb_prop in C as (C1 & C2). destruct b; assumption.
    - (* switch *)
      change (match cst nd a with Some z => i32t (typeof a) && match lret nd (Int.unsigned z) sl with Some b => b | None => false end | None => false end = true) in C.
      destruct (cst nd a) as [ z | ] eqn:K; [ | discriminate C ]. apply andb_prop in C as (Ty & C).
      assert (N : n = Int.unsigned z).
      { assert (B : v = Vundef \/ v = Vint z) by (eapply cst_ok; eassumption). destruct B as [ -> | -> ]; destruct (typeof a) as [ | [] [] ? | | | | | | | ]; try discriminate Ty; cbn in H0; congruence. }
      subst n. destruct (lret nd (Int.unsigned z) sl) as [ b | ] eqn:L; [ | discriminate C ]. subst b.
      assert (X : exists c s r, select_switch (Int.unsigned z) sl = LScons c s r /\ ret nd s = true).
      { unfold select_switch. clear - L. assert (Y : exists c s r, select_switch_case (Int.unsigned z) sl = Some (LScons c s r) /\ ret nd s = true).
        { revert L. induction sl as [ | [ c | ] s r IH ]; cbn; intros L; [ discriminate L | | exact (IH L) ].
          destruct (zeq c (Int.unsigned z)); [ injection L as L; eauto 6 | exact (IH L) ]. }
        destruct Y as (c & s & r & -> & R). eauto. }
      destruct X as (c & s & r & Sw & R). rewrite Sw in IHexec_stmt. assert (R' : ret nd (seq_of_labeled_statement (LScons c s r)) = true) by (cbn [seq_of_labeled_statement ret]; rewrite R; reflexivity).
      destruct (IHexec_stmt _ _ _ _ HE HS R') as (v' & ->). eauto.
  Qed.

  Lemma lck_seq : forall lv fl sl nd rs ls, lck WG PG FO UO LK GB W SP T lv fl sl nd rs ls = true ->
    ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement ls) = true.
  Proof.
    intros lv fl sl nd rs. induction ls as [ | c s r IH ]; intros H; [ reflexivity | ]. apply andb_prop in H as (A & B).
    change (sqv WG PG FO UO LK GB W lv fl sl nd s (seq_of_labeled_statement r) ||ck WG PG FO UO LK GB W SP T lv fl sl nd rs s && (ret nd s || ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement r)) = true).
    apply orb_true_iff. right.
    rewrite (IH B), orb_true_r. rewrite andb_true_r. exact A.
  Qed.
  Lemma lck_sel : forall lv fl sl nd rs n ls,
    match lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls with Some b => b | None => ldef WG PG FO UO LK GB W SP T lv fl sl nd rs ls end = true ->
    ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement (select_switch n ls)) = true.
  Proof.
    intros lv fl sl nd rs n ls H. unfold select_switch.
    assert (A : match select_switch_case n ls with
      | Some l => lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls = Some (match l with LSnil => true | LScons _ s r => ck WG PG FO UO LK GB W SP T lv fl sl nd rs s && (ret nd s || lck WG PG FO UO LK GB W SP T lv fl sl nd rs r) end)
      | None => lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls = None end).
    { clear H. induction ls as [ | [ c | ] s r IH ]; cbn; [ reflexivity | | exact IH ]. destruct (zeq c n); [ reflexivity | exact IH ]. }
    destruct (select_switch_case n ls) as [ [ | c s r ] | ]; rewrite A in H; [ reflexivity | | ].
    { apply andb_prop in H as (H1 & H2). change (sqv WG PG FO UO LK GB W lv fl sl nd s (seq_of_labeled_statement r) || ck WG PG FO UO LK GB W SP T lv fl sl nd rs s && (ret nd s || ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement r)) = true). apply orb_true_iff. right. rewrite H1. cbn [andb]. apply orb_true_iff in H2 as [ -> | H2 ]; [ reflexivity | ].
      rewrite (lck_seq _ _ _ _ _ _ H2). apply orb_true_r. }
    clear A. apply lck_seq. induction ls as [ | [ c | ] s r IH ]; cbn in *; [ reflexivity | exact (IH H) | exact H ].
  Qed.
  Lemma lck_all : forall lv fl sl nd rs n ls, lck WG PG FO UO LK GB W SP T lv fl sl nd rs ls = true ->
    match lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls with Some b => b | None => ldef WG PG FO UO LK GB W SP T lv fl sl nd rs ls end = true.
  Proof.
    intros lv fl sl nd rs n. induction ls as [ | [ c | ] s r IH ]; intros H; [ reflexivity | | ]; pose proof H as H0; cbn in H; apply andb_prop in H as (_ & H); specialize (IH H); cbn [lcas ldef].
    - destruct (zeq c n); [ | exact IH ]. apply andb_prop in H0 as (A & B). apply andb_true_intro. split; [ exact A | apply orb_true_iff; right; exact B ].
    - destruct (lcas _ _ _ _ _ _ _ _ _ _ _ _ _ _ n r); [ exact IH | exact H0 ].
  Qed.

  Definition Roc (rs : ccl) (out : outcome) : Prop := forall v ty v' ty' m, out = Out_return (Some (v, ty)) ->
    match rs with CI _ => i32t ty' = true | _ => True end -> sem_cast v ty ty' m = Some v' -> vcl rs v'.
  Lemma vcl_undef : forall c, vcl c Vundef.
  Proof. intros [ | | j d | z | ]; cbn; [ exact I | intros b o X; discriminate X | intros b o X; discriminate X | left; reflexivity | left; reflexivity ]. Qed.

  Lemma entry_c : forall r fl sl nd m vs e le m1, par_c r fl sl nd = true -> Invc m -> Forall2 vcl (c_cl r) vs ->
    (forall t, mem_id t sl = true -> True) ->
    function_entry2 ge (c_f r) vs m e le m1 -> FW.Env lp WG m0 (lvsF (c_f r)) e /\ St fl sl nd le /\ Relc m m1.
  Proof.
    intros r fl sl nd m vs e le m1 C I A _ E. inv E. unfold par_c in C. apply andb_prop in C as (Le & C).
    split; [ exact (FW.entry_env lp WG m0 _ _ _ _ ltac:(eassumption) (i_nb _ _ _ _ _ _ _ I)) | ]. split.
    - assert (B0 : St fl sl nd (create_undef_temps (fn_temps (c_f r)))).
      { split; [ split; [ apply FW.undef_Pt | split; intros t v _ Ht; apply MtxfBody.create_undef_temps_get in Ht; left; exact Ht ] | ].
        intros t c v _ Ht. apply MtxfBody.create_undef_temps_get in Ht. left; exact Ht. }
      revert B0. match goal with B : bind_parameter_temps _ _ ?te = Some le |- _ => revert B; generalize te end.
      unfold plist in C. revert A C Le. generalize (c_cl r) as cs. generalize (fn_params (c_f r)) as ps. intros ps cs. revert vs cs.
      induction ps as [ | (id, ty) ps IH ]; intros vs cs A C Le te B P; destruct vs as [ | v vs ]; cbn in B; try discriminate B; [ injection B as <-; exact P | ].
      destruct cs as [ | c cs ]; [ discriminate Le | ]. cbn in Le. inv A. cbn [map combine forallb fst snd] in C. apply andb_prop in C as (C1 & C2).
      apply andb_prop in C1 as (C1 & C4). apply andb_prop in C1 as (C1 & C3). apply negb_true_iff in C3.
      refine (IH vs cs ltac:(assumption) C2 Le _ B _). split.
      + apply Pt_set; [ exact (proj1 P) | | discriminate | congruence ]. intros N. rewrite N, orb_false_r in C1. apply ccl_eqb_ok in C1. subst c. assumption.
      + intros t c' w G L. destruct (peq t id) as [ -> | N ]; [ | rewrite PTree.gso in L by exact N; exact (proj2 P _ _ _ G L) ].
        rewrite PTree.gss in L. injection L as <-. rewrite G in C4. apply ccl_eqb_ok in C4. subst c'. right. assumption.
    - eapply Inv_hb; [ exact Hglob | exact Dwp | reflexivity | exact HjxL | exact I | ].
      match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rename X into Av end. clear - Av. revert Av.
      generalize empty_env as e0. generalize (fn_vars (c_f r)) as vars. intros vars e0 Av. induction Av as [ | e0 m id ty vars m1 b1 m2 e2 Ha Hr IH ]; [ apply Mem.unchanged_on_refl | ].
      exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) IH).
  Qed.

  Definition callc_ok (fd : fundef) (vs : list val) (rs : ccl) : Prop :=
    exists id r, In (id, r) T /\ fd = Internal (c_f r) /\ Forall2 vcl (c_cl r) vs /\ rs = c_rs r.

  Theorem walk_ok :
    (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
       forall lv fl sl nd rs, FW.Env lp WG m0 lv e -> St fl sl nd le -> ck WG PG FO UO LK GB W SP T lv fl sl nd rs s = true -> Invc m ->
       Relc m m' /\ St fl sl nd le' /\ Roc rs out)
    /\ (forall m fd vs t m' v, eval_funcall function_entry2 ge m fd vs t m' v ->
       forall rs, callc_ok fd vs rs -> Invc m -> Relc m m' /\ vcl rs v).
  Proof.
    assert (RN : forall rs out, (forall v ty, out <> Out_return (Some (v, ty))) -> Roc rs out) by (intros rs out N v ty v' ty' m E; destruct (N v ty E)).
    assert (RR : forall m, Invc m -> Relc m m) by (intros m I; apply Rel_refl; exact I).
    assert (RT : forall a b c, Relc a b -> Relc b c -> Relc a c) by (intros a b c; apply Rel_trans).
    apply exec_stmt_funcall_ind.
    - intros e le m lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ exact P | apply RN; discriminate ] ].
    - (* assign *)
      intros e le m a1 a2 loc ofs bf v2 v m' El Er Ca As lv fl sl nd rs HE P C I. cbn [ck] in C.
      split; [ | split; [ exact P | apply RN; discriminate ] ].
      apply orb_true_iff in C as [ C | C ]; [ apply orb_true_iff in C as [ C | C ]; [ apply orb_true_iff in C as [ C | C ] | ] | ].
      + eapply hb_store; [ exact Hglob | exact Dwp | reflexivity | exact HjxL | exact I | eapply glv_ok; [ exact HE | exact (proj1 P) | exact C | exact El ] | exact As ].
      + apply andb_prop in C as (C & C2). eapply stw_ok; try eassumption. discriminate.
      + apply andb_prop in C as (C1 & C2). eapply cu_store; try eassumption. exact (gx_ok _ _ _ _ _ _ _ _ _ HE _ _ _ _ (proj1 P) C2 Er).
      + apply andb_prop in C as (C & C2). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C4).
        destruct (from_inv _ _ _ C1) as (g & ty & -> & G & N & Am). cbn [typeof] in *.
        destruct (glob_lv _ _ _ _ _ HE _ _ _ _ _ _ _ N El) as (Sy & -> & ->).
        assert (Sv : SPv lp WP v).
        { destruct (typeof a2); try discriminate C3. destruct ty; try discriminate C4.
          assert (X : v2 = Vundef \/ SPv lp WP v2) by (eapply px_ok; [ exact (proj1 P) | exact C2 | exact Er ]).
          destruct X as [ -> | (g1 & b1 & o1 & G1 & S1 & ->) ]; cbn in Ca; try discriminate Ca. injection Ca as <-. exists g1, b1, o1. auto. }
        eapply pg_store; [ exact Hglob | reflexivity | exact HjxL | exact I | exact G | exact Sy | exact Am | exact Sv | exact As ].
    - (* set *)
      intros e le m id a v Ev lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ | apply RN; discriminate ] ].
      eapply set_c_ok; eassumption.
    - (* call *)
      intros e le m o a al tyargs tyres cc vf vargs f t m' vres Cf Ea El Ff Ty Ev IH lv fl sl nd rs HE P C I.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate C. destruct fty as [ | | | | | | ta tr tc | | ]; try discriminate C.
      cbn [ck] in C. unfold callc in C. apply andb_prop in C as (N & C). apply negb_true_iff in N.
      assert (S : exists b, vf = Vptr b Ptrofs.zero /\ Genv.find_symbol ge fid = Some b).
      { inv Ea. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (glob_lv _ _ _ _ _ HE _ _ _ _ _ _ _ N L) as (S & -> & ->) end.
        exists loc. split; [ | exact S ]. match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn in *; try discriminate end. reflexivity. }
      destruct S as (b & -> & S). injection Cf as -> -> ->.
      assert (X : exists c, resc fl sl nd o c = true /\ Relc m m' /\ vcl c vres).
      { apply orb_true_iff in C as [ C | C ]; apply existsb_exists in C as ((fid', r) & It & C); cbn [fst snd] in C; apply andb_prop in C as (C & C2); apply andb_prop in C as (C0 & C1);
          apply Pos.eqb_eq in C0; subst fid'.
        - exists (c_rs r). split; [ exact C2 | ]. destruct (Hres _ _ It) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->.
          apply IH; [ | exact I ]. exists fid, r. split; [ exact It | split; [ reflexivity | split; [ | reflexivity ] ] ]. eapply argsc_ok; eassumption.
        - destruct r as (cs, c). exists c. split; [ exact C2 | ]. refine (Hsp _ _ _ _ _ _ _ _ _ _ It S Ff I _ Ev). eapply argsc_ok; eassumption. }
      destruct X as (c & X1 & X2 & X3). split; [ exact X2 | split; [ exact (resc_ok _ _ _ _ _ _ _ X1 X3 P) | apply RN; discriminate ] ].
    - intros. discriminate.
    - (* seq *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out E1 IH1 E2 IH2 lv fl sl nd rs HE P C I. cbn [ck] in C. apply orb_true_iff in C as [ C | C ].
      { destruct s1 as [ | | t0 a1 | | | | | | | | | | | ]; try discriminate C. destruct s2 as [ | l r | | | | | | | | | | | | ]; try discriminate C. cbn [sqv] in C.
        apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). inv E1. inv E2.
        match goal with X : eval_expr _ _ _ _ a1 _ |- _ => rename X into Ea end. pose proof (set_c_ok _ _ _ _ _ _ _ HE P I _ _ _ C1 Ea) as P1.
        split; [ | split; [ exact P1 | apply RN; discriminate ] ].
        eapply (stw_ok _ _ _ _ _ _ _ HE P1 I (Some t0)); try eassumption.
        intros t w Q Lt Am Hb K. injection Q as <-. rewrite PTree.gss in Lt. injection Lt as <-.
        assert (X : exists b1 o1 bf1, eval_lvalue ge e le m1 a1 b1 o1 bf1 /\ deref_loc (typeof a1) m1 b1 o1 bf1 v) by (destruct a1; try discriminate C2; inv Ea; eauto).
        destruct X as (b1 & o1 & bf1 & X & D). match goal with Y : eval_lvalue _ _ _ _ l _ _ _ |- _ => destruct (samel_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ C2 X Y) as (-> & -> & ->) end.
        rewrite (samel_ty _ _ _ C2) in D. inv D; try congruence. match goal with Y : access_mode _ = By_value ?k |- _ => assert (k = Mint16signed) by congruence; subst k end. apply (K v). assumption. }
      apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). apply orb_true_iff in C2 as [ C2 | C2 ].
      { destruct (ret_ok _ _ _ _ _ _ _ _ E1 _ _ _ _ HE P C2) as (v & X). discriminate X. }
      destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & O2). split; [ exact (RT _ _ _ R1 R2) | split; assumption ].
    - intros e le m s1 s2 t1 le1 m1 out E1 IH1 No lv fl sl nd rs HE P C I. cbn [ck] in C. apply orb_true_iff in C as [ C | C ].
      { destruct s1; try discriminate C. inv E1. destruct (No eq_refl). }
      apply andb_prop in C as (C1 & _). exact (IH1 _ _ _ _ _ HE P C1 I).
    - (* if *)
      intros e le m a s1 s2 v1 b t le' m' out Ev B _ IH lv fl sl nd rs HE P C I. apply (IH _ _ _ _ _ HE P); [ | exact I ]. cbn [ck] in C.
      destruct (cst nd a) as [ z | ] eqn:K.
      + assert (X : b = negb (Int.eq z Int.zero)) by (eapply cst_bool; eassumption). subst b. destruct (Int.eq z Int.zero); exact C.
      + apply andb_prop in C as (C1 & C2). destruct b; assumption.
    - intros e le m lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ exact P | apply RN; discriminate ] ].
    - (* return a *)
      intros e le m a v Ev lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ exact P | ] ].
      intros v1 ty v' ty' m1 X Hi Ca. injection X as <- <-. cbn [ck] in C.
      assert (C' : argc WG FO UO LK GB lv fl nd rs a ty' = true).
      { unfold argc in *. destruct rs; try exact C. apply andb_prop in C as (C & _). rewrite C, Hi. reflexivity. }
      eapply argc_ok; eassumption.
    - intros e le m lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ exact P | apply RN; discriminate ] ].
    - intros e le m lv fl sl nd rs HE P C I. split; [ exact (RR _ I) | split; [ exact P | apply RN; discriminate ] ].
    - intros e le m s1 s2 t le' m' out' out _ IH1 Ob lv fl sl nd rs HE P C I. apply andb_prop in C as (C1 & _).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & O1). split; [ exact R1 | split; [ exact P1 | ] ]. inv Ob; [ apply RN; discriminate | exact O1 ].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Ob lv fl sl nd rs HE P C I. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & O2).
      split; [ exact (RT _ _ _ R1 R2) | split; [ exact P2 | ] ]. inv Ob; [ apply RN; discriminate | exact O2 ].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 lv fl sl nd rs HE P C I. pose proof C as C0. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & _).
      destruct (IH3 _ _ _ _ _ HE P2 C0 (proj1 R2)) as (R3 & P3 & O3). split; [ exact (RT _ _ _ R1 (RT _ _ _ R2 R3)) | split; assumption ].
    - (* switch *)
      intros e le m a t v n ls le1 m1 out Ev Sw _ IH lv fl sl nd rs HE P C I.
      assert (X : ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement (select_switch n ls)) = true).
      { apply lck_sel. cbn [ck] in C. destruct (cst nd a) as [ z | ] eqn:K; [ | exact (lck_all _ _ _ _ _ _ _ C) ]. destruct (i32t (typeof a)) eqn:Ty; [ | exact (lck_all _ _ _ _ _ _ _ C) ].
        assert (B : v = Vundef \/ v = Vint z) by (eapply cst_ok; eassumption).
        assert (N : n = Int.unsigned z) by (destruct B as [ -> | -> ]; destruct (typeof a) as [ | [] [] ? | | | | | | | ]; try discriminate Ty; cbn in Sw; congruence).
        subst n. exact C. }
      destruct (IH _ _ _ _ _ HE P X I) as (R1 & P1 & O1). split; [ exact R1 | split; [ exact P1 | ] ].
      destruct out; try exact O1; apply RN; discriminate.
    - (* internal *)
      intros m f vs t e le1 le2 m1 m2 out v m3 En _ IH Ov Fr rs (id & r & It & Fd & A & ->) I. injection Fd as ->.
      pose proof Htab as Ht. unfold cb_chk in Ht. rewrite forallb_forall in Ht. specialize (Ht _ It). cbn [snd] in Ht.
      unfold crow_chk in Ht. apply andb_prop in Ht as (Ht & C). apply andb_prop in Ht as (Pc & Rt).
      destruct (entry_c _ _ _ _ _ _ _ _ _ Pc I A (fun _ _ => Logic.I) En) as (HE & P & R1).
      destruct (IH _ _ _ _ _ HE P C (proj1 R1)) as (R2 & _ & O2). split.
      + apply (RT _ _ _ (RT _ _ _ R1 R2)). eapply Inv_hb; [ exact Hglob | exact Dwp | reflexivity | exact HjxL | exact (proj1 R2) | ].
        apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros x b ty Hx z N. exact (N (proj1 HE x b ty Hx)).
      + destruct out as [ | | | [ (v', ty') | ] ]; cbn [outcome_result_value] in Ov.
        4: { destruct Ov as (_ & Ov). refine (O2 _ _ _ _ _ eq_refl _ Ov). destruct (c_rs r); try exact Logic.I. destruct (fn_return (c_f r)) as [ | [] ? ? | | | | | | | ]; try discriminate Rt; reflexivity. }
        all: destruct (fn_return (c_f r)); try discriminate Ov; try contradiction; subst v; apply vcl_undef.
    - intros m ef ta tr cc vs t v m' _ rs (id & r & _ & Fd & _) _. discriminate Fd.
  Qed.

  Lemma rel_unch : forall m m', (forall j d, ~ In (j, d, 0) W) -> Invc m -> Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ HB lp WG m0 b /\ ~ Wc b i) m m' -> Mem.unchanged_on Vc m m' -> Relc m m'.
  Proof.
    intros m m' Nc I U Uv.
    assert (V : forall b, Mem.valid_block m0 b -> Mem.valid_block m b) by (intros b; unfold Mem.valid_block; intros V; exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I))).
    split; [ constructor | ].
    - exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I g b G S) as (w & Lw & Sw). exists w. split; [ | exact Sw ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lw ]. intros i _. split; [ exact (V _ (Hglob _ _ S)) | split; [ eapply glob_nHB; eassumption | ] ].
      intros X. apply (Hwc _ _ X). exists g. split; assumption.
    - intros g b v G. destruct G.
    - destruct (i_jx _ _ _ _ _ _ _ I) as ((N & J) & _ & Jf). split; [ | split; [ intros j d b o v X; destruct (Nc _ _ X) | exact (JF_keep _ _ N Uv Jf) ] ]. split; [ exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ U)) | ].
      intros s ch c b o Il Sr. rewrite <- (J _ _ _ _ _ Il Sr).
      destruct (Hoff _ _ _ _ _ (Ptrofs.unsigned o) Il Sr) as (Vb & _); [ pose proof (size_chunk_pos ch); lia | ].
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (V _ Vb) | ].
      intros i Hi. destruct (Hoff _ _ _ _ _ i Il Sr Hi) as (_ & A & B & C). split; [ exact (V _ Vb) | split; assumption ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (Vb & (A & _) & C) _. split; [ exact (V _ Vb) | split; assumption ].
  Qed.
End RUN.

(* vec3s_copy and its kin: dest lives in memory, the stores go through it *)
Section VEC.
  Variable ge : genv.
  Variable d : ident.
  Variable S : list ident.
  Variable ty : type.
  Variable s1 : Z.
  Variable m0 : mem.
  Variable v0 : val.
  Definition vx3 (i : int) : bool := Int.eq i Int.zero || Int.eq i Int.one || Int.eq i (Int.repr 2).
  Fixpoint vk (s : statement) : bool :=
    match s with
    | Sskip | Sreturn _ => true
    | Ssequence a b => vk a && vk b
    | Sifthenelse _ a b => vk a && vk b
    | Sset t a => negb (mem_id t S) || match a with Evar x (Tpointer _ _) => Pos.eqb x d | _ => false end
    | Sassign (Ederef (Ebinop Oadd (Etempvar t (Tpointer ty1 _)) (Econst_int i (Tint I32 Signed _)) _) ty2) _ =>
        mem_id t S && vx3 i && proj_sumbool (type_eq ty1 ty) && proj_sumbool (type_eq ty2 ty)
    | _ => false
    end.
  Definition VC (b : block) (i : Z) : Prop :=
    exists o k, v0 = Vptr b o /\ (k = 0 \/ k = 1 \/ k = 2) /\ Ptrofs.unsigned (plus o (s1 * k)) <= i < Ptrofs.unsigned (plus o (s1 * k)) + s1.
  Variable bd : block.
  Variable ch : memory_chunk.
  Hypothesis Ht : ssz ty = Some s1.
  Hypothesis Hch : access_mode ty = By_value ch /\ size_chunk ch = s1 /\ (ch = Mint16signed \/ ch = Mfloat32).
  Hypothesis Hbd : ~ Mem.valid_block m0 bd.
  Definition KD (m : mem) : Prop := (forall b o, Mem.load Mint32 m bd 0 = Some (Vptr b o) -> v0 = Vptr b o)
    /\ Mem.unchanged_on (fun b i => Mem.valid_block m0 b /\ ~ VC b i) m0 m.
  Definition SD (le : temp_env) : Prop := forall t b o, mem_id t S = true -> le ! t = Some (Vptr b o) -> v0 = Vptr b o.
  Lemma vk_ok : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    e ! d = Some (bd, tptr ty) -> vk s = true -> SD le -> KD m -> SD le' /\ KD m'.
  Proof.
    intros e le m s t le' m' out H. induction H; intros He C A K; try discriminate C; try (split; assumption).
    - (* assign *)
      split; [ exact A | ]. destruct a1 as [ | | | | | | a1 ty2 | | | | | | | ]; try discriminate C. destruct a1 as [ | | | | | | | | | op a1 a3 ty3 | | | | ]; try discriminate C.
      destruct op; try discriminate C. destruct a1 as [ | | | | | t tt | | | | | | | | ]; try discriminate C. destruct tt as [ | | | | ty1 at1 | | | | ]; try discriminate C.
      destruct a3 as [ i ti | | | | | | | | | | | | | ]; try discriminate C. destruct ti as [ | [] [] ? | | | | | | | ]; try discriminate C.
      cbn [vk] in C. apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
      destruct (type_eq ty1 ty) as [ -> | ]; [ | discriminate C3 ]. destruct (type_eq ty2 ty) as [ -> | ]; [ | discriminate C4 ].
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : sem_binary_operation _ _ ?w _ _ _ _ = Some _ |- _ => destruct w; cbn in X; try discriminate X; rename X into Sb end.
      injection Sb as <- <-. match goal with X : le ! t = Some _ |- _ => pose proof (A _ _ _ C1 X) as V end.
      assert (O : exists k, (k = 0 \/ k = 1 \/ k = 2) /\ Ptrofs.mul (Ptrofs.repr (sizeof (genv_cenv ge) ty)) (Ptrofs.of_ints i) = Ptrofs.repr (s1 * k)).
      { rewrite (ssz_ok _ _ _ Ht). unfold vx3 in C2. apply orb_true_iff in C2 as [ C2 | C2 ]; [ apply orb_true_iff in C2 as [ C2 | C2 ] | ]; apply Int.same_if_eq in C2; subst i; [ exists 0 | exists 1 | exists 2 ]; (split; [ tauto | ]);
          destruct Hch as (_ & <- & [ -> | -> ]); reflexivity. }
      destruct O as (k & Hk & O). rewrite O in *. destruct Hch as (Am & Sz & Cc).
      match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inv X; cbn [typeof] in *; try congruence end.
      match goal with X : access_mode ty = By_value ?c |- _ => assert (c = ch) by congruence; subst c end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rename X into St end. destruct K as (K1 & K2). split.
      + intros b0 o0 L. edestruct Mem.load_pointer_store as [ (_ & X & _) | X ]; [ exact St | exact L | destruct Cc as [ -> | -> ]; contradiction | ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ St) in L; [ exact (K1 _ _ L) | exact X ].
      + apply (Mem.unchanged_on_trans _ _ _ _ K2). eapply Mem.store_unchanged_on; [ exact St | ]. intros j Hj (_ & N). apply N. do 2 eexists. split; [ exact V | split; [ exact Hk | ] ]. rewrite Sz in Hj. exact Hj.
    - (* set *)
      split; [ | exact K ]. intros t b o T L. destruct (peq t id) as [ -> | N ]; [ | rewrite PTree.gso in L by exact N; exact (A _ _ _ T L) ].
      rewrite PTree.gss in L. injection L as ->. cbn [vk] in C. rewrite T in C. cbn [negb orb] in C. destruct a as [ | | | | x tx | | | | | | | | | ]; try discriminate C.
      destruct tx as [ | | | | tx ax | | | | ]; try discriminate C. apply Pos.eqb_eq in C. subst x. inv H.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L; [ | congruence ] end. match goal with X : e ! d = Some _, Y : e ! d = Some _ |- _ => rewrite X in Y; injection Y as <- _ end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof access_mode] in *; try discriminate end.
      match goal with X : By_value _ = By_value _ |- _ => injection X as <- end. apply (proj1 K). assumption.
    - apply andb_prop in C as (C1 & C2). destruct (IHexec_stmt1 He C1 A K) as (A1 & K1). exact (IHexec_stmt2 He C2 A1 K1).
    - apply andb_prop in C as (C1 & C2). exact (IHexec_stmt He C1 A K).
    - apply andb_prop in C as (C1 & C2). destruct b; auto.
  Qed.
End VEC.

Theorem vec_frame : forall ge f d S ty s1 ch ps body m v0 vs t m' v,
  fn_vars f = [(d, tptr ty)] -> fn_params f = (d, tptr ty) :: ps -> fn_body f = Ssequence (Sassign (Evar d (tptr ty)) (Etempvar d (tptr ty))) body ->
  forallb (fun t => negb (mem_id t (d :: map fst ps))) S = true ->
  vk d S ty body = true -> ssz ty = Some s1 -> access_mode ty = By_value ch /\ size_chunk ch = s1 /\ (ch = Mint16signed \/ ch = Mfloat32) ->
  eval_funcall function_entry2 ge m (Internal f) (v0 :: vs) t m' v ->
  Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ VC s1 v0 b i) m m'.
Proof.
  intros ge f d S ty s1 ch ps body m v0 vs t m' v Fv Fp Fb Sd C Sz Hch E. inv E.
  match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rewrite Fv in X; inv X end.
  match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end.
  match goal with X : Mem.alloc _ _ _ = (?mm, ?b) |- _ => rename X into Al; rename b into bd; rename mm into ma end.
  match goal with X : bind_parameter_temps _ _ _ = Some ?l |- _ => rename X into Bp; rename l into le1 end.
  match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rewrite Fb in X; rename X into Ex end.
  assert (Nv : ~ Mem.valid_block m bd) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al).
  assert (Ld : le1 ! d = Some v0 /\ forall t, mem_id t S = true -> le1 ! t = None \/ le1 ! t = Some Vundef).
  { rewrite Fp in Bp. cbn [bind_parameter_temps] in Bp.
    match goal with X : list_norepet (var_names (fn_params f)) |- _ => rewrite Fp in X; cbn in X; inv X; rename H2 into Nd end.
    assert (G : forall ps vs te le, bind_parameter_temps ps vs te = Some le -> forall x, ~ In x (map fst ps) -> le ! x = te ! x).
    { clear. induction ps as [ | (y, ty) ps IH ]; intros vs te le B x N; destruct vs; cbn in B; try discriminate B; [ congruence | ].
      rewrite (IH _ _ _ B x) by (intros K; apply N; right; exact K). apply PTree.gso. intros ->. apply N. left. reflexivity. }
    split.
    - rewrite (G _ _ _ _ Bp) by assumption. apply PTree.gss.
    - intros t0 T. rewrite forallb_forall in Sd. specialize (Sd _ (MtxfBody.mem_id_In _ _ T)). apply negb_true_iff in Sd.
      assert (N : ~ In t0 (d :: map fst ps)) by (intros K; rewrite (in_mem _ _ K) in Sd; discriminate Sd).
      rewrite (G _ _ _ _ Bp) by (intros K; apply N; right; exact K). rewrite PTree.gso by (intros ->; apply N; left; reflexivity).
      destruct ((create_undef_temps (fn_temps f)) ! t0) as [ w | ] eqn:L; [ | left; reflexivity ]. apply MtxfBody.create_undef_temps_get in L. subst w. right. reflexivity. }
  destruct Ld as (Ld & Lu).
  assert (A0 : SD S v0 le1) by (intros t0 b o T L; destruct (Lu _ T) as [ X | X ]; rewrite X in L; discriminate L).
  assert (U1 : Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ VC s1 v0 b i) m ma) by exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Al).
  assert (D0 : (PTree.set d (bd, tptr ty) empty_env) ! d = Some (bd, tptr ty)) by apply PTree.gss.
  assert (As : forall le' m3 tr oc, exec_stmt function_entry2 ge (PTree.set d (bd, tptr ty) empty_env) le1 ma (Sassign (Evar d (tptr ty)) (Etempvar d (tptr ty))) tr le' m3 oc ->
     oc = Out_normal /\ le' = le1 /\ KD s1 m v0 bd m3).
  { intros le' m3 tr oc X. inv X. split; [ reflexivity | split; [ reflexivity | ] ].
    match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L; [ | congruence ] end.
    match goal with X : _ ! d = Some (_, _) |- _ => rewrite D0 in X; injection X as <- end.
    match goal with X : eval_expr _ _ _ _ _ _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
    match goal with X : _ ! d = Some ?w |- _ => rewrite Ld in X; injection X as X; subst w end.
    match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inv X; cbn [typeof access_mode] in *; try discriminate end.
    match goal with X : access_mode (tptr _) = By_value ?c |- _ => change (By_value Mint32 = By_value c) in X; injection X as X; subst c end.
    match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rewrite Ptrofs.unsigned_zero in X; rename X into St end.
    split.
    - intros b o L. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in L. unfold Val.load_result in L. change Archi.ptr64 with false in L.
      match goal with X : sem_cast _ _ _ _ = Some ?w |- _ => assert (w = Vptr b o) by (destruct w; congruence); subst w; apply (sem_cast_vptr_inv _ _ _ _ _ _) in X; exact X end.
    - apply (Mem.unchanged_on_trans _ _ _ _ U1). eapply Mem.store_unchanged_on; [ exact St | ]. intros i _ (V & _). exact (Nv V). }
  assert (K2 : KD s1 m v0 bd m2).
  { inv Ex.
    - match goal with X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => destruct (As _ _ _ _ X) as (_ & -> & K) end.
      match goal with X : exec_stmt _ _ _ _ _ body _ _ _ _ |- _ => exact (proj2 (vk_ok ge d S ty s1 m v0 bd ch Sz Hch _ _ _ _ _ _ _ _ X D0 C A0 K)) end.
    - match goal with X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => destruct (As _ _ _ _ X) as (-> & _) end. congruence. }
  apply (Mem.unchanged_on_trans _ _ _ _ (proj2 K2)).
  match goal with X : Mem.free_list _ _ = Some _ |- _ => pose proof (PollFlank.free_env_unch ge _ m2 _ (fun b i => Mem.valid_block m b /\ ~ VC s1 v0 b i) X) as U end.
  apply U. intros x b ty0 Hx i (V & _). destruct (peq x d) as [ -> | N ]; [ rewrite D0 in Hx; injection Hx as <- _; exact (Nv V) | ].
  rewrite PTree.gso in Hx by exact N. unfold empty_env in Hx. rewrite PTree.gempty in Hx. discriminate Hx.
Qed.
