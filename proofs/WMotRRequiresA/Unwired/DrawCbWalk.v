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
(*   W      the cells (base, offset, size) a store may hit                    *)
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

Inductive ccl := KAny | KGood | CP (j : nat) (d : Z) | CI (z : int).
Inductive lsrc := LG (g : ident) | LF (j : nat) (d : Z).
Record crow := { c_f : Clight.function; c_cl : list ccl; c_rs : ccl; c_nd : list (ident * ccl) }.
Definition ccl_eqb (a b : ccl) : bool :=
  match a, b with
  | KAny, KAny | KGood, KGood => true
  | CP j d, CP j' d' => Nat.eqb j j' && (d =? d')
  | CI z, CI z' => Int.eq z z'
  | _, _ => false
  end.
Lemma ccl_eqb_ok : forall a b, ccl_eqb a b = true -> a = b.
Proof.
  intros [ | | j d | z ] [ | | j' d' | z' ] H; try discriminate H; try reflexivity; cbn in H.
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
    (* constants *)
    Fixpoint cst (a : expr) : option int :=
      match a with
      | Econst_int z ty => if i32t ty then Some z else None
      | Etempvar t ty => if intt ty then match getc t nd with Some (CI z) => Some z | _ => None end else None
      | Ecast a1 ty => if i32t ty && intt (typeof a1) then cst a1 else None
      | Ebinop op a1 a2 ty => if sgt (typeof a1) && sgt (typeof a2) && i32t ty then
          match cst a1, cst a2 with Some x, Some y => match cmpz op x y with Some b => Some (if b then Int.one else Int.zero) | None => None end | _, _ => None end else None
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
      end.
    Definition set_c (id : ident) (a : expr) : bool :=
      set_chk WG PG [] lv fl [] sl id a && match getc id nd with Some c => clc c a | None => true end.
    Definition argc (c : ccl) (a : expr) (ty : type) : bool :=
      match c with CI z => match cst a with Some y => Int.eq y z | None => false end && intt (typeof a) && i32t ty | _ => clc c a end.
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
    (* leaves the function *)
    Fixpoint ret (s : statement) : bool :=
      match s with
      | Sreturn _ => true
      | Ssequence a _ => ret a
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
      | Sassign l r => FW.hlv WG lv fl l || stw l || (from lv PG l && isp (typeof l) && isp (typeof r) && px sl r)
      | Sset id a => set_c id a
      | Scall o (Evar fid (Tfunction tys _ _)) al => callc o fid tys al
      | Scall _ _ _ | Sbuiltin _ _ _ _ => false
      | Ssequence a b => ck a && (ret a || ck b)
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
      match ls with LSnil => None | LScons (Some c) s r => if zeq c z then Some (ck s && lck r) else lcas z r | LScons None _ r => lcas z r end
    with ldef (ls : labeled_statements) : bool :=
      match ls with LSnil => true | LScons None s r => ck s && lck r | LScons (Some _) _ r => ldef r end.
  End BODY.
  Definition T' : tab := map (fun p => (fst p, {| r_f := c_f (snd p); r_gp := []; r_rg := ccl_eqb (c_rs (snd p)) KGood; r_nl := [] |})) T.
  Definition plist (r : crow) : list (ident * ccl) := combine (map fst (fn_params (c_f r))) (c_cl r).
  Definition fl_c (r : crow) : list ident :=
    inf WG PG T' (lvsF (c_f r)) 30 (map fst (filter (fun p => negb (ccl_eqb (snd p) KGood)) (plist r))) (fn_body (c_f r)).
  Definition nd_c (r : crow) : list (ident * ccl) :=
    c_nd r ++ filter (fun p => match snd p with CP _ _ | CI _ => true | _ => false end) (plist r).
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
    exists j d n o, In (j, d, n) W /\ bs j b o /\ Ptrofs.unsigned (plus o d) <= i < Ptrofs.unsigned (plus o d) + n.
  Definition srcl (s : lsrc) (b : block) (o : ptrofs) : Prop :=
    match s with LG g => Genv.find_symbol ge g = Some b /\ o = Ptrofs.zero | LF j d => exists o0, bs j b o0 /\ o = plus o0 d end.
  Definition vcl (c : ccl) (v : val) : Prop :=
    match c with
    | KAny => True
    | KGood => HPv lp WG m0 v
    | CP j d => forall b o', v = Vptr b o' -> exists o, bs j b o /\ o' = plus o d
    | CI z => v = Vundef \/ v = Vint z
    end.
  Definition JL (m : mem) : Prop := Ple (Mem.nextblock m0) (Mem.nextblock m) /\
    forall s ch c b o, In (s, ch, c) LK -> srcl s b o -> Mem.load ch m b (Ptrofs.unsigned o) = Mem.load ch m0 b (Ptrofs.unsigned o).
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

  Lemma JL_keep : forall m m', Mem.unchanged_on (fun b i => R lp WG PG m0 b i /\ ~ Wc b i) m m' -> JL m -> JL m'.
  Proof.
    intros m m' U (N & J). split; [ exact (Ple_trans _ _ _ N (Mem.unchanged_on_nextblock _ _ _ U)) | ].
    intros s ch c b o I S. rewrite <- (J _ _ _ _ _ I S). destruct (Hoff _ _ _ _ _ (Ptrofs.unsigned o) I S) as (V & _); [ pose proof (size_chunk_pos ch); lia | ].
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ unfold Mem.valid_block in *; exact (Plt_Ple_trans _ _ _ V N) | ].
    intros i Hi. destruct (Hoff _ _ _ _ _ i I S Hi) as (_ & A & B & C). split; [ split; assumption | exact C ].
  Qed.
  Lemma HjxL : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JL m -> JL m'.
  Proof. intros m m' U. apply JL_keep. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (A & _) _. exact A. Qed.

  Lemma wc_store : forall ty ch m b o v m', Invc m -> access_mode ty = By_value ch ->
    (forall i, Ptrofs.unsigned o <= i < Ptrofs.unsigned o + size_chunk ch -> Wc b i) -> assign_loc ge ty m b o Full v m' -> Relc m m'.
  Proof.
    intros ty ch m b o v m' I Am H A. inv A; try congruence.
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
      + refine (JL_keep _ _ _ (i_jx _ _ _ _ _ _ _ I)). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & N) _. exact N.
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
    Ltac nolv := match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.

    Lemma cst_ok : forall a z v, cst nd a = Some z -> eval_expr ge e le m a v -> v = Vundef \/ v = Vint z.
    Proof.
      induction a; intros z v C E; try discriminate C; cbn [cst] in C.
      - destruct (i32t t); [ | discriminate C ]. injection C as <-. inv E; [ right; reflexivity | nolv ].
      - destruct (intt t); [ | discriminate C ]. destruct (getc i nd) as [ [ | | | y ] | ] eqn:G; try discriminate C. injection C as ->.
        inv E; [ | nolv ]. destruct (proj2 HS _ _ _ G ltac:(eassumption)) as [ X | X ]; [ left; exact X | exact X ].
      - destruct (sgt (typeof a1)) eqn:S1; [ | discriminate C ]. destruct (sgt (typeof a2)) eqn:S2; [ | discriminate C ]. destruct (i32t t); [ | discriminate C ]. cbn [andb] in C.
        destruct (cst nd a1) as [ x | ]; [ | discriminate C ]. destruct (cst nd a2) as [ y | ]; [ | discriminate C ].
        destruct (cmpz b x y) as [ r | ] eqn:K; [ | discriminate C ]. injection C as <-. inv E; [ | nolv ].
        match goal with X : eval_expr _ _ _ _ a1 _, Y : eval_expr _ _ _ _ a2 _, Z : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
          pose proof (IHa1 _ _ eq_refl X) as A1; pose proof (IHa2 _ _ eq_refl Y) as A2; rename Z into Sb end.
        destruct A1 as [ -> | -> ]; destruct A2 as [ -> | -> ]; try (rewrite (cmpz_ok _ _ _ _ _ _ _ _ S1 S2 K) in Sb; injection Sb as <-; right; destruct r; reflexivity).
        all: exfalso; clear - S1 S2 K Sb; destruct b; try discriminate K; destruct (typeof a1) as [ | [] [] ? | | | | | | | ]; try discriminate S1;
          destruct (typeof a2) as [ | [] [] ? | | | | | | | ]; try discriminate S2; discriminate Sb.
      - destruct (i32t t) eqn:I1; [ | discriminate C ]. destruct (intt (typeof a)) eqn:I2; [ | discriminate C ]. cbn [andb] in C. inv E; [ | nolv ].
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
        cbn [pp fst] in C. destruct (getc i nd) as [ [ | | j0 d0 | ] | ] eqn:G; try discriminate C. injection C as -> ->.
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
          destruct (getc tm nd) as [ [ | | | z0 ] | ] eqn:G; try discriminate C. destruct (find (fun p => Pos.eqb g (fst p)) GB) as [ (g', j') | ] eqn:F; [ | discriminate C ].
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
      match goal with X : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in X; rewrite (proj2 (i_jx _ _ _ _ _ _ _ HI) _ _ _ _ _ I S) in X; exact (Hlk _ _ _ _ _ _ I S X) end.
    Qed.
    Lemma cast_vcl : forall c v1 v ty ty' m1, (forall z, c <> CI z) -> sem_cast v1 ty ty' m1 = Some v -> vcl c v1 -> vcl c v.
    Proof.
      intros c v1 v ty ty' m1 N C H. destruct c as [ | | j d | z ]; [ exact I | | | destruct (N z eq_refl) ]; intros b o ->;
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
        left. destruct c as [ | | j d | z ]; [ exact I | exact (cast_vcl KGood _ _ _ _ _ ltac:(discriminate) Ca Y) | exact (cast_vcl (CP j d) _ _ _ _ _ ltac:(discriminate) Ca Y) | ].
        destruct Y as [ -> | -> ]; cbn in Ca; [ discriminate Ca | injection Ca as <-; right; reflexivity ].
    Qed.
    Lemma clc_ok : forall c a v, clc WG FO UO LK GB lv fl nd c a = true -> eval_expr ge e le m a v -> v = Vundef \/ vcl c v.
    Proof.
      intros c a v H E. destruct c as [ | | j d | z ]; cbn [clc] in H.
      - right; exact I.
      - right. exact (gx_ok _ _ _ _ _ _ _ _ _ HE _ _ _ _ (proj1 HS) H E).
      - apply orb_true_iff in H as [ H | H ]; [ | destruct (link_ok _ _ _ H E); tauto ]. right. unfold pe in H.
        destruct (fst (pp FO UO GB lv nd a)) as [ (j', d') | ] eqn:P; [ | discriminate H ]. cbn in H. apply andb_prop in H as (A & B).
        apply Nat.eqb_eq in A. apply Z.eqb_eq in B. subst j' d'. exact (proj1 (pp_ok a) _ _ _ E P).
      - apply orb_true_iff in H as [ H | H ]; [ | destruct (link_ok _ _ _ H E); tauto ]. destruct (cst nd a) as [ y | ] eqn:P; [ | discriminate H ].
        apply Int.same_if_eq in H. subst y. right. exact (cst_ok _ _ _ P E).
    Qed.
    Lemma argc_ok : forall c a v v' ty m1, argc WG FO UO LK GB lv fl nd c a ty = true -> eval_expr ge e le m a v -> sem_cast v (typeof a) ty m1 = Some v' -> vcl c v'.
    Proof.
      intros c a v v' ty m1 H E C. unfold argc in H.
      assert (K : (forall z, c <> CI z) -> clc WG FO UO LK GB lv fl nd c a = true -> vcl c v').
      { intros N H'. destruct (clc_ok _ _ _ H' E) as [ -> | Y ]; [ | exact (cast_vcl _ _ _ _ _ _ N C Y) ].
        destruct c as [ | | j d | z ]; [ exact I | | | destruct (N z eq_refl) ]; intros b o ->; apply (sem_cast_vptr_inv _ _ _ _ _ _) in C; discriminate C. }
      destruct c as [ | | j d | z ]; try (exact (K ltac:(discriminate) H)).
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
      - destruct t as [ | [] ? ? | | | | | | | ]; try (destruct (sgt (typeof a1) && sgt (typeof a2)); discriminate H); eauto; rewrite andb_false_r in H; discriminate H.
      - destruct t as [ | [] ? ? | | | | | | | ]; try discriminate H; eauto.
    Qed.
    Lemma cst_bool : forall a z v b, cst nd a = Some z -> eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b -> b = negb (Int.eq z Int.zero).
    Proof.
      intros a z v b H E B. destruct (cst_ty _ _ H) as (sz & sg & at0 & Ty). rewrite Ty in B.
      destruct (cst_ok _ _ _ H E) as [ -> | -> ]; destruct sz, sg; cbn in B; congruence.
    Qed.

    Lemma set_c_ok : forall id a v, set_c WG PG FO UO LK GB lv fl sl nd id a = true -> eval_expr ge e le m a v -> St fl sl nd (PTree.set id v le).
    Proof.
      intros id a v H E. unfold set_c in H. apply andb_prop in H as (H1 & H2). split.
      - eapply set_ok; try eassumption; try reflexivity. exact (proj1 HS).
      - intros t c w G L. destruct (peq t id) as [ -> | N ]; [ | rewrite PTree.gso in L by exact N; exact (proj2 HS _ _ _ G L) ].
        rewrite PTree.gss in L. injection L as <-. rewrite G in H2. exact (clc_ok _ _ _ H2 E).
    Qed.
    Lemma stw_ok : forall l b o bf v m', stw FO UO GB W lv nd l = true -> eval_lvalue ge e le m l b o bf -> assign_loc ge (typeof l) m b o bf v m' -> Relc m m'.
    Proof.
      intros l b o bf v m' H L A. unfold stw in H. destruct (pl FO UO GB lv nd l) as [ (j, d) | ] eqn:P; [ | discriminate H ].
      destruct (access_mode (typeof l)) as [ ch | | | ] eqn:Am; try discriminate H.
      apply existsb_exists in H as (((j', d'), n) & Iw & H). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2, H3. subst j' d' n. destruct (proj2 (pp_ok l) _ _ _ _ _ L P) as (-> & o1 & B & ->).
      refine (wc_store _ _ _ _ _ _ _ HI Am _ A). intros i Hi. exists j, d, (size_chunk ch), o1. split; [ exact Iw | split; [ exact B | exact Hi ] ].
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
    - (* seq *) destruct (IHexec_stmt1 _ _ _ _ HE HS C) as (v & X). discriminate X.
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
      destruct X as (c & s & r & Sw & R). rewrite Sw in IHexec_stmt. destruct (IHexec_stmt _ _ _ _ HE HS R) as (v' & ->). eauto.
  Qed.

  Lemma lck_seq : forall lv fl sl nd rs ls, lck WG PG FO UO LK GB W SP T lv fl sl nd rs ls = true ->
    ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement ls) = true.
  Proof.
    intros lv fl sl nd rs. induction ls as [ | c s r IH ]; intros H; [ reflexivity | ]. apply andb_prop in H as (A & B).
    change (ck WG PG FO UO LK GB W SP T lv fl sl nd rs s && (ret nd s || ck WG PG FO UO LK GB W SP T lv fl sl nd rs (seq_of_labeled_statement r)) = true).
    rewrite (IH B), orb_true_r. rewrite andb_true_r. exact A.
  Qed.
  Lemma lck_sel : forall lv fl sl nd rs n ls,
    match lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls with Some b => b | None => ldef WG PG FO UO LK GB W SP T lv fl sl nd rs ls end = true ->
    lck WG PG FO UO LK GB W SP T lv fl sl nd rs (select_switch n ls) = true.
  Proof.
    intros lv fl sl nd rs n ls H. unfold select_switch.
    assert (A : match select_switch_case n ls with Some l => lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls = Some (lck WG PG FO UO LK GB W SP T lv fl sl nd rs l)
      | None => lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls = None end).
    { clear H. induction ls as [ | [ c | ] s r IH ]; cbn; [ reflexivity | | exact IH ]. destruct (zeq c n); [ reflexivity | exact IH ]. }
    destruct (select_switch_case n ls); rewrite A in H; [ exact H | ]. clear A.
    induction ls as [ | [ c | ] s r IH ]; cbn in *; [ reflexivity | exact (IH H) | exact H ].
  Qed.
  Lemma lck_all : forall lv fl sl nd rs n ls, lck WG PG FO UO LK GB W SP T lv fl sl nd rs ls = true ->
    match lcas WG PG FO UO LK GB W SP T lv fl sl nd rs n ls with Some b => b | None => ldef WG PG FO UO LK GB W SP T lv fl sl nd rs ls end = true.
  Proof.
    intros lv fl sl nd rs n. induction ls as [ | [ c | ] s r IH ]; intros H; [ reflexivity | | ]; pose proof H as H0; cbn in H; apply andb_prop in H as (_ & H); specialize (IH H); cbn [lcas ldef].
    - destruct (zeq c n); [ exact H0 | exact IH ].
    - destruct (lcas _ _ _ _ _ _ _ _ _ _ _ _ _ _ n r); [ exact IH | exact H0 ].
  Qed.

  Definition Roc (rs : ccl) (out : outcome) : Prop := forall v ty v' ty' m, out = Out_return (Some (v, ty)) ->
    match rs with CI _ => i32t ty' = true | _ => True end -> sem_cast v ty ty' m = Some v' -> vcl rs v'.
  Lemma vcl_undef : forall c, vcl c Vundef.
  Proof. intros [ | | j d | z ]; cbn; [ exact I | intros b o X; discriminate X | intros b o X; discriminate X | left; reflexivity ]. Qed.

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
      apply orb_true_iff in C as [ C | C ]; [ apply orb_true_iff in C as [ C | C ] | ].
      + eapply hb_store; [ exact Hglob | exact Dwp | reflexivity | exact HjxL | exact I | eapply glv_ok; [ exact HE | exact (proj1 P) | exact C | exact El ] | exact As ].
      + eapply stw_ok; eassumption.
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
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out E1 IH1 _ IH2 lv fl sl nd rs HE P C I. cbn [ck] in C. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). apply orb_true_iff in C2 as [ C2 | C2 ].
      { destruct (ret_ok _ _ _ _ _ _ _ _ E1 _ _ _ _ HE P C2) as (v & X). discriminate X. }
      destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & O2). split; [ exact (RT _ _ _ R1 R2) | split; assumption ].
    - intros e le m s1 s2 t1 le1 m1 out _ IH1 _ lv fl sl nd rs HE P C I. apply andb_prop in C as (C1 & _). exact (IH1 _ _ _ _ _ HE P C1 I).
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
      assert (X : lck WG PG FO UO LK GB W SP T lv fl sl nd rs (select_switch n ls) = true).
      { apply lck_sel. cbn [ck] in C. destruct (cst nd a) as [ z | ] eqn:K; [ | exact (lck_all _ _ _ _ _ _ _ C) ]. destruct (i32t (typeof a)) eqn:Ty; [ | exact (lck_all _ _ _ _ _ _ _ C) ].
        assert (B : v = Vundef \/ v = Vint z) by (eapply cst_ok; eassumption).
        assert (N : n = Int.unsigned z) by (destruct B as [ -> | -> ]; destruct (typeof a) as [ | [] [] ? | | | | | | | ]; try discriminate Ty; cbn in Sw; congruence).
        subst n. exact C. }
      destruct (IH _ _ _ _ _ HE P (lck_seq _ _ _ _ _ _ X) I) as (R1 & P1 & O1). split; [ exact R1 | split; [ exact P1 | ] ].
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
End RUN.
