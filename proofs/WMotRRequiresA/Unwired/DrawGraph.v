(* ======================================================================= *)
(* DrawGraph.v (unwired: the drawing calls are not in the frame yet,         *)
(* docs/drawing-plan.md step 7) -- the scene graph walk, over any program    *)
(* that resolves the names to these bodies.                                  *)
(*   ND     the nodes the walk can reach, fixed for one drawing               *)
(*   Graph  the clause: read in m0, the memory the drawing starts from.       *)
(*          next and children of a node are NULL or nodes; the link bytes     *)
(*          (type, next, children) are off everything the drawing writes, so   *)
(*          they still hold m0's values whenever the walk reads them           *)
(*   thr    throwMatrix of an object node: the one cell of the invariant       *)
(*          the walk changes; afterwards it is as before or NULL (TH)          *)
(*   GT     the walk's own functions; LF calls taken by contract, where CTy z  *)
(*          is "a node of type z" (what the dispatch on the type gives)        *)
(* A NULL node needs no case: the callee's first load is stuck.                *)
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

Inductive cls := CAny | CGood | CNode | CTy (z : Z).
(* body, node temps (the parameter among them), temps holding a pointer the walk may write through *)
Record grow := { g_f : Clight.function; g_nd : list ident; g_gd : list ident }.
Definition O_THR : Z := 80.
Definition isptr (ty : type) : bool := match ty with Tpointer _ a => negb (attr_volatile a) | _ => false end.
Definition iss16 (ty : type) : bool := match access_mode ty with By_value Mint16signed => true | _ => false end.
Fixpoint find_g {A : Type} (x : ident) (T : list (ident * A)) : option A :=
  match T with [] => None | (y, r) :: T' => if Pos.eqb x y then Some r else find_g x T' end.
Lemma find_g_in : forall A x (T : list (ident * A)) r, find_g x T = Some r -> In (x, r) T.
Proof.
  intros A x T r. induction T as [ | (y, s) T IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec x y) as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.
Fixpoint find_fo (S f : ident) (FO : list (ident * ident * Z)) : option Z :=
  match FO with [] => None | (S', f', z) :: l => if Pos.eqb S S' && Pos.eqb f f' then Some z else find_fo S f l end.
Lemma find_fo_in : forall S f FO z, find_fo S f FO = Some z -> In (S, f, z) FO.
Proof.
  intros S f FO z. induction FO as [ | ((S', f'), z') l IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec S S') as [ -> | N ]; cbn [andb] in H; [ | right; exact (IH H) ].
  destruct (Pos.eqb_spec f f') as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.

Section CHK.
  Variable WG : list ident.
  Variable FO : list (ident * ident * Z).
  Variable GT : list (ident * grow).
  Variable LF : list (ident * (list cls * bool)).
  (* a temp under pointer casts *)
  Fixpoint strip (a : expr) : option ident :=
    match a with
    | Etempvar x ty => if isptr ty then Some x else None
    | Ecast a1 ty => if isptr ty && isptr (typeof a1) then strip a1 else None
    | _ => None
    end.
  (* the lvalue (temp x) + d *)
  Fixpoint npath (a : expr) : option (ident * Z) :=
    match a with
    | Ederef p _ => match strip p with Some x => Some (x, 0) | None => None end
    | Efield a1 f _ =>
        match typeof a1 with
        | Tstruct St _ => match npath a1, find_fo St f FO with Some (x, d), Some z => Some (x, d + z) | _, _ => None end
        | _ => None
        end
    | _ => None
    end.
  Section BODY.
    Variables (lv fl nd : list ident).
    Definition nx (a : expr) : bool :=
      match strip a with
      | Some x => mem_id x nd
      | None => match npath a with Some (x, d) => mem_id x nd && ((d =? 8) || (d =? 16)) && isptr (typeof a) | None => false end
      end.
    Definition tagx (a : expr) : option ident :=
      match npath a with Some (x, d) => if mem_id x nd && (d =? 0) && iss16 (typeof a) then Some x else None | None => None end.
    Definition ends_brk (s : statement) : bool := match s with Ssequence _ Sbreak => true | _ => false end.
    (* tf: temp t holds the type of node x.  ts: node x has type c *)
    Definition after (s : statement) : option (ident * ident) :=
      match s with Sset t a => match tagx a with Some x => if Pos.eqb t x then None else Some (t, x) | None => None end | _ => None end.
    Definition arg_chk (ts : option (ident * Z)) (c : cls) (a : expr) : bool :=
      match c with
      | CAny => true
      | CGood => FW.hx WG lv fl a
      | CNode => nx a
      | CTy z => match strip a, ts with Some x, Some (y, c') => Pos.eqb x y && (z =? c') | _, _ => false end
      end.
    Definition nodal (c : cls) : bool := match c with CNode | CTy _ => true | _ => false end.
    Fixpoint args_chk (ts : option (ident * Z)) (cs : list cls) (tys : list type) (al : list expr) : bool :=
      match cs, tys, al with
      | [], [], [] => true
      | c :: cs', ty :: tys', a :: al' => (negb (nodal c) || (isptr ty && isptr (typeof a))) && arg_chk ts c a && args_chk ts cs' tys' al'
      | _, _, _ => false
      end.
    Definition res_chk (o : option ident) (g : bool) : bool :=
      match o with None => true | Some id => (mem_id id fl || g) && negb (mem_id id nd) end.
    Definition call_chk (ts : option (ident * Z)) (o : option ident) (fid : ident) (tys : list type) (al : list expr) : bool :=
      negb (mem_id fid lv) &&
      match find_g fid GT with
      | Some _ => args_chk ts [CNode] tys al && res_chk o false
      | None => match find_g fid LF with Some (cs, g) => args_chk ts cs tys al && res_chk o g | None => false end
      end.
    Definition eqc (c : expr) (tf : option (ident * ident)) : option (ident * Z) :=
      match c, tf with
      | Ebinop Oeq (Etempvar t (Tint I16 Signed _)) (Econst_int z (Tint I32 Signed _)) _, Some (t', x) =>
          if Pos.eqb t t' then Some (x, Int.unsigned z) else None
      | _, _ => None
      end.
    Definition thr_chk (ts : option (ident * Z)) (l r : expr) : bool :=
      match npath l, ts with
      | Some (x, d), Some (y, c) => Pos.eqb x y && (d =? O_THR) && (c =? 24) && isptr (typeof l)
          && match r with Ecast (Econst_int z (Tint I32 Signed _)) ty => Int.eq z Int.zero && isptr ty | _ => false end
      | _, _ => false
      end.
    Fixpoint chk (tf : option (ident * ident)) (ts : option (ident * Z)) (s : statement) : bool :=
      match s with
      | Sskip | Sbreak | Scontinue | Sreturn None => true
      | Sassign l r => FW.hlv WG lv fl l || thr_chk ts l r
      | Sset id a => if mem_id id nd then mem_id id fl && nx a else mem_id id fl || FW.hx WG lv fl a
      | Scall o (Evar fid (Tfunction tys _ _)) al => call_chk ts o fid tys al
      | Ssequence a b => chk None ts a && (ends_brk a || chk (after a) None b)
      | Sloop a b => chk None None a && chk None None b
      | Sifthenelse c a b => chk None (eqc c tf) a && chk None None b
      | Sswitch (Etempvar t (Tint I16 Signed _)) ls => match tf with Some (t', x) => Pos.eqb t t' && swchk x ls | None => false end
      | _ => false
      end
    (* each entry point with its own type; a case that ends in a break hides the cases behind it *)
    with swchk (x : ident) (ls : labeled_statements) : bool :=
      match ls with
      | LSnil => true
      | LScons (Some c) s r => chk None (Some (x, c)) s && ends_brk s && swchk x r
      | LScons None s r => chk None None s && ends_brk s && swchk x r
      end.
  End BODY.
  Definition lvsG (f : Clight.function) : list ident := map fst (fn_vars f).
  Definition flG (r : grow) : list ident :=
    filter (fun x => negb (mem_id x (g_gd r))) (map fst (fn_params (g_f r)) ++ map fst (fn_temps (g_f r))).
  Definition grow_chk (r : grow) : bool :=
    match fn_params (g_f r) with
    | [(p, _)] => mem_id p (g_nd r) && mem_id p (flG r) && chk (lvsG (g_f r)) (flG r) (g_nd r) None None (fn_body (g_f r))
    | _ => false
    end.
  Definition g_chk : bool := forallb (fun p => grow_chk (snd p)) GT.
  Definition g_bad : list ident := map fst (filter (fun p => negb (grow_chk (snd p))) GT).
End CHK.

Section RUN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables WP WG PG : list ident.
  Variable FO : list (ident * ident * Z).
  Variable GT : list (ident * grow).
  Variable LF : list (ident * (list cls * bool)).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JZ : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.

  Definition at_ (o : ptrofs) (d : Z) : Z := Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)).
  Definition tagv (b : block) (o : ptrofs) (z : Z) : Prop := exists i, Mem.load Mint16signed m0 b (at_ o 0) = Some (Vint i) /\ Int.unsigned i = z.
  Definition NDv (v : val) : Prop := v = Vint Int.zero \/ exists b o, v = Vptr b o /\ ND b o.
  Definition LK : list (Z * Z) := [(0, 2); (8, 4); (16, 4)].
  Definition Lk (b : block) (i : Z) : Prop := exists o d n, ND b o /\ In (d, n) LK /\ at_ o d <= i < at_ o d + n.
  Notation HBx := (HB lp WG m0).
  Notation PBx := (PB lp PG).
  Record Graph : Prop := {
    g_lk : forall b i, Lk b i -> Mem.valid_block m0 b /\ ~ HBx b /\ ~ PBx b;
    g_next : forall b o d v, ND b o -> d = 8 \/ d = 16 -> Mem.load Mint32 m0 b (at_ o d) = Some v -> NDv v;
    g_thr : forall b o, ND b o -> tagv b o 24 -> Mem.valid_block m0 b /\ ~ HBx b /\ ~ PBx b /\
      forall i, at_ o O_THR <= i < at_ o O_THR + 4 -> SR b i /\ ~ Lk b i;
    g_sep : forall b o o', ND b o -> tagv b o 24 -> ND b o' -> tagv b o' 24 ->
      at_ o O_THR = at_ o' O_THR \/ at_ o O_THR + 4 <= at_ o' O_THR \/ at_ o' O_THR + 4 <= at_ o O_THR }.
  Definition JX (m : mem) : Prop := Mem.unchanged_on Lk m0 m /\ JZ m.
  Notation Invx := (Inv lp WP PG [] m0 JX).
  Notation Relx := (Rel lp WP WG PG [] m0 SR JX).
  Definition TH (m m' : mem) : Prop := forall b o, ND b o -> tagv b o 24 ->
    Mem.load Mint32 m' b (at_ o O_THR) = Mem.load Mint32 m b (at_ o O_THR) \/ Mem.load Mint32 m' b (at_ o O_THR) = Some (Vint Int.zero).
  Definition RG (m m' : mem) : Prop := Relx m m' /\ TH m m'.

  Hypothesis HG : Graph.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Dwp : disj PG WG = true.
  Hypothesis Hjz : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JZ m -> JZ m'.
  Hypothesis Hjt : forall b o m m', ND b o -> tagv b o 24 -> Mem.store Mint32 m b (at_ o O_THR) (Vint Int.zero) = Some m' -> JZ m -> JZ m'.
  Hypothesis Hfo : forall S f z co d bf, In (S, f, z) FO -> (genv_cenv ge) ! S = Some co -> field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) ->
    d = z /\ bf = Full.
  Hypothesis Htab : g_chk WG FO GT LF = true.
  Hypothesis Hres : forall id r, In (id, r) GT ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (g_f r)).
  Definition clv (c : cls) (v : val) : Prop :=
    match c with CAny => True | CGood => HPv lp WG m0 v | CNode => NDv v | CTy z => exists b o, v = Vptr b o /\ ND b o /\ tagv b o z end.
  Hypothesis Hlf : forall fid cs g b fd m vs t m' v, In (fid, (cs, g)) LF -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Invx m -> Forall2 clv cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> RG m m' /\ (g = true -> HPv lp WG m0 v).

  Lemma HjxG : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Proof.
    intros m m' U (L & J). split; [ | exact (Hjz _ _ U J) ]. apply (Mem.unchanged_on_trans _ _ _ _ L).
    eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i K _. destruct (g_lk HG b i K) as (_ & A & B). split; assumption.
  Qed.
  Lemma inv_hb : forall m m', Invx m -> Mem.unchanged_on (fun b _ => ~ HBx b) m m' -> Relx m m'.
  Proof. intros m m' I U. eapply Inv_hb; try eassumption; try reflexivity. exact HjxG. Qed.
  Lemma valid_in : forall m b, Invx m -> Mem.valid_block m0 b -> Mem.valid_block m b.
  Proof. intros m b I V. unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I)). Qed.
  Lemma rg_hb : forall m m', Invx m -> Mem.unchanged_on (fun b _ => ~ HBx b) m m' -> RG m m'.
  Proof.
    intros m m' I U. split; [ exact (inv_hb _ _ I U) | ]. intros b o N T. destruct (g_thr HG b o N T) as (V & H & _). left.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (valid_in _ _ I V)). intros i _. exact H.
  Qed.
  Lemma rg_refl : forall m, Invx m -> RG m m.
  Proof. intros m I. apply (rg_hb _ _ I). apply Mem.unchanged_on_refl. Qed.
  Lemma rg_trans : forall a b c, RG a b -> RG b c -> RG a c.
  Proof.
    intros a b c (R1 & T1) (R2 & T2). split; [ eapply Rel_trans; eassumption | ]. intros x o N T.
    destruct (T2 x o N T) as [ E | E ]; [ | right; exact E ]. rewrite E. exact (T1 x o N T).
  Qed.
  Lemma rg_inv : forall a b, RG a b -> Invx b.
  Proof. intros a b ((I & _) & _). exact I. Qed.

  Lemma rg_thr : forall b o m m', Invx m -> ND b o -> tagv b o 24 -> Mem.store Mint32 m b (at_ o O_THR) (Vint Int.zero) = Some m' -> RG m m'.
  Proof.
    intros b o m m' I N T S. destruct (g_thr HG b o N T) as (V & H & P & C).
    set (X := fun (b' : block) i => b' <> b \/ ~ (at_ o O_THR <= i < at_ o O_THR + 4)).
    assert (U : Mem.unchanged_on X m m').
    { eapply Mem.store_unchanged_on; [ exact S | ]. intros i Hi [ A | A ]; [ exact (A eq_refl) | exact (A Hi) ]. }
    assert (I' : Invx m').
    { constructor.
      - exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
      - intros g b' G Sy. destruct (i_pg _ _ _ _ _ _ _ I g b' G Sy) as (v & L & Sv). exists v. split; [ | exact Sv ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. left. intros ->. apply P. exists g. split; assumption.
      - intros g b' v [].
      - destruct (i_jx _ _ _ _ _ _ _ I) as (L & J). split; [ | exact (Hjt _ _ _ _ N T S J) ].
        apply (Mem.unchanged_on_trans _ _ _ _ L). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i K _.
        destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi; exact (proj2 (C i Hi) K) | left; exact Nb ]. }
    split; [ split; [ exact I' | ] | ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & _ & K) _.
      destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi; exact (K (proj1 (C i Hi))) | left; exact Nb ].
    - intros b' o' N' T'. destruct (eq_block b' b) as [ -> | Nb ].
      + destruct (g_sep HG b o o' N T N' T') as [ E | D ].
        * right. rewrite <- E. exact (Mem.load_store_same _ _ _ _ _ _ S).
        * left. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
      + left. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact Nb.
  Qed.

  (* a link read in m reads m0's value *)
  Lemma lk_load : forall m b o d n ch v, Invx m -> ND b o -> In (d, n) LK -> size_chunk ch = n -> Mem.load ch m b (at_ o d) = Some v -> Mem.load ch m0 b (at_ o d) = Some v.
  Proof.
    intros m b o d n ch v I N K Z L. destruct (i_jx _ _ _ _ _ _ _ I) as (U & _).
    assert (A : forall i, at_ o d <= i < at_ o d + size_chunk ch -> Lk b i) by (intros i Hi; exists o, d, n; split; [ exact N | split; [ exact K | rewrite <- Z; exact Hi ] ]).
    rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact A ].
    apply (g_lk HG b (at_ o d)). apply A. pose proof (size_chunk_pos ch). lia.
  Qed.

  Definition NP (nd : list ident) (le : temp_env) : Prop := forall t v, mem_id t nd = true -> le ! t = Some v -> v = Vundef \/ NDv v.
  Definition FP (fl : list ident) (le : temp_env) : Prop := DrawWalk.Pt lp WP WG m0 fl [] [] le.
  Definition PF (tf : option (ident * ident)) (le : temp_env) : Prop :=
    match tf with None => True | Some (t, x) => exists b o v, le ! x = Some (Vptr b o) /\ ND b o /\ le ! t = Some v /\ (v = Vundef \/ exists i, v = Vint i /\ tagv b o (Int.unsigned i)) end.
  Definition PS (ts : option (ident * Z)) (le : temp_env) : Prop :=
    match ts with None => True | Some (x, c) => exists b o, le ! x = Some (Vptr b o) /\ ND b o /\ tagv b o c end.

  Lemma cast_pp : forall v ty1 ty2 m v', isptr ty1 = true -> isptr ty2 = true -> sem_cast v ty1 ty2 m = Some v' -> v' = v /\ v <> Vundef.
  Proof.
    intros v ty1 ty2 m v' A B C. destruct ty1; try discriminate A. destruct ty2; try discriminate B.
    cbn in C. destruct v; try discriminate C; injection C as <-; split; [ reflexivity | discriminate | reflexivity | discriminate ].
  Qed.
  Lemma ptr_am : forall ty, isptr ty = true -> access_mode ty = By_value Mint32.
  Proof. intros [] H; try discriminate H. reflexivity. Qed.

  Section EX.
    Variables (lv fl nd : list ident) (e : env) (le : temp_env) (m : mem).
    Hypothesis HE : FW.Env lp WG m0 lv e.
    Hypothesis HP : FP fl le.
    Hypothesis HN : NP nd le.
    Hypothesis HI : Invx m.
    Lemma gxG : forall a v, FW.hx WG lv fl a = true -> eval_expr ge e le m a v -> HPv lp WG m0 v.
    Proof. intros a v G E. exact (proj1 (FW.hx_sound lp WG m0 lv fl [] e le m HE (proj1 HP) a) v E G). Qed.
    Lemma glvG : forall a loc ofs bf, FW.hlv WG lv fl a = true -> eval_lvalue ge e le m a loc ofs bf -> HBx loc.
    Proof. intros a loc ofs bf G E. exact (proj2 (FW.hx_sound lp WG m0 lv fl [] e le m HE (proj1 HP) a) loc ofs bf E G). Qed.
    Lemma strip_ok : forall a x v, strip a = Some x -> eval_expr ge e le m a v -> le ! x = Some v /\ isptr (typeof a) = true.
    Proof.
      induction a; intros x v S E; try discriminate S; cbn [strip] in S.
      - destruct (isptr t) eqn:P; [ injection S as -> | discriminate S ].
        inv E; [ split; assumption | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      - destruct (isptr t) eqn:P; [ | discriminate S ]. destruct (isptr (typeof a)) eqn:Q; [ | discriminate S ]. cbn [andb] in S.
        inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : eval_expr _ _ _ _ a ?w, Y : sem_cast ?w _ _ _ = Some _ |- _ =>
          destruct (cast_pp _ _ _ _ _ Q P Y) as (-> & _); split; [ exact (proj1 (IHa _ _ S X)) | exact P ] end.
    Qed.
    Lemma npath_ok : forall a x d bl w bf, npath FO a = Some (x, d) -> eval_lvalue ge e le m a bl w bf ->
      bf = Full /\ exists o, le ! x = Some (Vptr bl o) /\ w = Ptrofs.add o (Ptrofs.repr d).
    Proof.
      induction a as [ | | | | | | a IHa t | | | | | a IHa f t | | ]; intros x d bl w bf S E; try discriminate S; cbn [npath] in S.
      - destruct (strip a) as [ y | ] eqn:Y; [ injection S as -> <- | discriminate S ]. inv E. split; [ reflexivity | ].
        exists w. split; [ exact (proj1 (strip_ok _ _ _ Y ltac:(eassumption))) | symmetry; apply Ptrofs.add_zero ].
      - destruct (typeof a) as [ | | | | | | | Sn sa | ] eqn:Ta; try discriminate S.
        destruct (npath FO a) as [ (y, d1) | ] eqn:Na; [ | discriminate S ]. destruct (find_fo Sn f FO) as [ z | ] eqn:F; [ | discriminate S ].
        injection S as -> <-. apply find_fo_in in F.
        inv E; [ | congruence ].
        match goal with X : typeof a = Tstruct _ _ |- _ => rewrite Ta in X; injection X as <- <- end.
        match goal with C : _ ! Sn = Some _, D : field_offset _ _ _ = OK _ |- _ => destruct (Hfo _ _ _ _ _ _ F C D) as (-> & ->) end.
        split; [ reflexivity | ].
        assert (L : exists bf', eval_lvalue ge e le m a bl ofs bf').
        { match goal with X : eval_expr _ _ _ _ a _ |- _ => inv X; cbn [npath] in Na; try discriminate Na end.
          match goal with D : deref_loc _ _ _ _ _ _ |- _ => rewrite Ta in D; inv D; try discriminate end.
          1: eexists; eassumption. match goal with X : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv X end. }
        destruct L as (bf' & L). destruct (IHa _ _ _ _ _ eq_refl L) as (_ & o & Lo & ->). exists o. split; [ exact Lo | ].
        rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sym.
        apply Ptrofs.eqm_add; apply Ptrofs.eqm_unsigned_repr.
    Qed.
    Lemma ld32 : forall a x d v, npath FO a = Some (x, d) -> isptr (typeof a) = true -> eval_expr ge e le m a v ->
      exists b o, le ! x = Some (Vptr b o) /\ Mem.load Mint32 m b (at_ o d) = Some v.
    Proof.
      intros a x d v P A E. inv E; cbn [npath] in P; try discriminate P.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (-> & o & Lo & ->) end.
      exists loc, o. split; [ exact Lo | ]. apply ptr_am in A.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end. assumption.
    Qed.
    Lemma nx_ok : forall a v, nx FO nd a = true -> eval_expr ge e le m a v -> v = Vundef \/ NDv v.
    Proof.
      intros a v H E. unfold nx in H. destruct (strip a) as [ x | ] eqn:Sa; [ exact (HN _ _ H (proj1 (strip_ok _ _ _ Sa E))) | ].
      destruct (npath FO a) as [ (x, d) | ] eqn:P; [ | discriminate H ]. apply andb_prop in H as (H & A). apply andb_prop in H as (H & D).
      destruct (ld32 _ _ _ _ P A E) as (b & o & Lx & L). right.
      destruct (HN _ _ H Lx) as [ X | [ X | (b' & o' & X & N) ] ]; try discriminate X. injection X as <- <-.
      assert (D' : d = 8 \/ d = 16) by (apply orb_true_iff in D as [ D | D ]; apply Z.eqb_eq in D; auto).
      apply (g_next HG b o d v N D'). apply (lk_load m b o d 4 Mint32 v HI N); [ | reflexivity | exact L ].
      unfold LK. cbn [In]. destruct D' as [ -> | -> ]; auto.
    Qed.
    Lemma tagx_ok : forall a x v, tagx FO nd a = Some x -> eval_expr ge e le m a v ->
      exists b o, le ! x = Some (Vptr b o) /\ ND b o /\ (v = Vundef \/ exists i, v = Vint i /\ tagv b o (Int.unsigned i)).
    Proof.
      intros a x v H E. unfold tagx in H. destruct (npath FO a) as [ (y, d) | ] eqn:P; [ | discriminate H ].
      destruct (mem_id y nd && (d =? 0) && iss16 (typeof a)) eqn:C; [ injection H as -> | discriminate H ].
      apply andb_prop in C as (C & A). apply andb_prop in C as (C & D). apply Z.eqb_eq in D. subst d.
      assert (A' : access_mode (typeof a) = By_value Mint16signed).
      { unfold iss16 in A. destruct (access_mode (typeof a)) as [ [] | | | ]; try discriminate A. reflexivity. }
      inv E; cbn [npath] in P; try discriminate P.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (-> & o & Lo & ->) end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint16signed) by congruence; subst c end.
      match goal with X : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in X; rename X into L end.
      destruct (HN _ _ C Lo) as [ X | [ X | (b' & o' & X & N) ] ]; try discriminate X. injection X as <- <-.
      exists loc, o. split; [ exact Lo | split; [ exact N | ] ].
      pose proof (Mem.load_cast _ _ _ _ _ L) as Ty. cbn in Ty. destruct v as [ | i | | | | ]; try discriminate Ty; [ left; reflexivity | right ].
      exists i. split; [ reflexivity | ]. exists i. split; [ | reflexivity ].
      apply (lk_load m loc o 0 2 Mint16signed _ HI N); [ left; reflexivity | reflexivity | exact L ].
    Qed.
    Lemma args_okG : forall ts cs tys al vl, PS ts le -> args_chk WG FO lv fl nd ts cs tys al = true -> eval_exprlist ge e le m al tys vl -> Forall2 clv cs vl.
    Proof.
      intros ts cs tys al vl HS H E. revert cs H. induction E as [ | a al ty tyl v1 v vl Ea C El IH ]; intros [ | c cs ] H; try discriminate H; [ constructor | ].
      cbn [args_chk] in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). constructor; [ | exact (IH _ H3) ].
      destruct c as [ | | | z ]; cbn [arg_chk nodal negb orb] in H1, H2; cbn [clv].
      - exact I.
      - intros b o ->. apply (sem_cast_vptr_inv _ _ _ _ _ _) in C. subst v1. exact (gxG _ _ H2 Ea b o eq_refl).
      - apply andb_prop in H1 as (P1 & P2). destruct (cast_pp _ _ _ _ _ P2 P1 C) as (-> & Nu).
        destruct (nx_ok _ _ H2 Ea) as [ -> | N ]; [ destruct (Nu eq_refl) | exact N ].
      - apply andb_prop in H1 as (P1 & P2). destruct (cast_pp _ _ _ _ _ P2 P1 C) as (-> & _).
        destruct (strip a) as [ x | ] eqn:Sa; [ | discriminate H2 ]. destruct ts as [ (y, c') | ]; [ | discriminate H2 ].
        apply andb_prop in H2 as (Q1 & Q2). apply Pos.eqb_eq in Q1. apply Z.eqb_eq in Q2. subst y c'.
        destruct HS as (b & o & Lx & N & T). rewrite (proj1 (strip_ok _ _ _ Sa Ea)) in Lx. injection Lx as ->. exists b, o. auto.
    Qed.
    Lemma thr_ok : forall ts l r loc ofs bf v2 v m', PS ts le -> thr_chk FO ts l r = true -> eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
      sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m loc ofs bf v m' -> RG m m'.
    Proof.
      intros ts l r loc ofs bf v2 v m' HS H El Er C A. unfold thr_chk in H.
      destruct (npath FO l) as [ (x, d) | ] eqn:P; [ | discriminate H ]. destruct ts as [ (y, c) | ]; [ | discriminate H ].
      apply andb_prop in H as (H & H5). apply andb_prop in H as (H & H4). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply Pos.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst y d c.
      destruct (npath_ok _ _ _ _ _ _ P El) as (-> & o & Lo & ->). destruct HS as (b & o' & Lx & N & T). rewrite Lo in Lx. injection Lx as <- <-.
      destruct r as [ | | | | | | | | | | r1 ty | | | ]; try discriminate H5. destruct r1 as [ z tz | | | | | | | | | | | | | ]; try discriminate H5.
      destruct tz as [ | [] [] ? | | | | | | | ]; try discriminate H5. apply andb_prop in H5 as (Z & Pt). apply Int.same_if_eq in Z. subst z.
      assert (v2 = Vint Int.zero).
      { inv Er; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
        destruct ty; try discriminate Pt. match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. reflexivity. }
      subst v2. cbn [typeof] in C. destruct (cast_pp _ _ _ _ _ Pt H4 C) as (-> & _). apply ptr_am in H4.
      inv A; try congruence. match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => exact (rg_thr _ _ _ _ HI N T X) end.
    Qed.
    Lemma eqc_ok : forall tf c ts v b, PF tf le -> eqc c tf = ts -> eval_expr ge e le m c v -> bool_val v (typeof c) m = Some b -> b = true -> PS ts le.
    Proof.
      intros tf c ts v b HF H E B ->. subst ts. unfold eqc.
      destruct c as [ | | | | | | | | | op a1 a2 ty | | | | ]; try exact I. destruct op; try exact I.
      destruct a1 as [ | | | | | t tt | | | | | | | | ]; try exact I. destruct tt as [ | [] [] ta | | | | | | | ]; try exact I.
      destruct a2 as [ z tz | | | | | | | | | | | | | ]; try exact I. destruct tz as [ | [] [] tza | | | | | | | ]; try exact I.
      destruct tf as [ (t', x) | ]; [ | exact I ]. destruct (Pos.eqb_spec t t') as [ <- | _ ]; [ | exact I ].
      destruct HF as (b & o & w & Lx & N & Lt & W).
      inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : le ! t = Some ?u |- _ => assert (u = w) by congruence; subst u end.
      match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename X into Op end.
      destruct W as [ -> | (i & -> & T) ]; [ cbn in Op; discriminate Op | ].
      change (Some (Val.of_bool (Int.eq i z)) = Some v) in Op. injection Op as <-. exists b, o. split; [ exact Lx | split; [ exact N | ] ].
      destruct (Int.eq i z) eqn:Q; [ apply Int.same_if_eq in Q; subst z; exact T | ].
      exfalso. cbn [typeof] in B. destruct ty as [ | [] [] ? | | [] ? | | | | | ]; vm_compute in B; congruence.
    Qed.
  End EX.

  Lemma sw_sel : forall lv fl nd x n ls, swchk WG FO GT LF lv fl nd x ls = true ->
    exists ts, chk WG FO GT LF lv fl nd None ts (seq_of_labeled_statement (select_switch n ls)) = true /\ (ts = None \/ ts = Some (x, n)).
  Proof.
    intros lv fl nd x n ls H. unfold select_switch.
    assert (D : exists ts, chk WG FO GT LF lv fl nd None ts (seq_of_labeled_statement (select_switch_default ls)) = true /\ (ts = None \/ ts = Some (x, n))).
    { revert H. induction ls as [ | c s r IH ]; intros H; [ exists None; split; [ reflexivity | left; reflexivity ] | ].
      destruct c as [ c | ]; cbn [swchk] in H; apply andb_prop in H as (H & H3); [ exact (IH H3) | ].
      apply andb_prop in H as (H1 & H2). exists None. split; [ | left; reflexivity ].
      apply andb_true_intro; split; [ exact H1 | apply orb_true_intro; left; exact H2 ]. }
    assert (C : forall ls', select_switch_case n ls = Some ls' -> chk WG FO GT LF lv fl nd None (Some (x, n)) (seq_of_labeled_statement ls') = true).
    { clear D. revert H. induction ls as [ | c s r IH ]; intros H ls' E; [ discriminate E | ]. cbn [select_switch_case] in E.
      destruct c as [ c | ]; cbn [swchk] in H; apply andb_prop in H as (H & H3); [ | exact (IH H3 _ E) ].
      destruct (zeq c n) as [ -> | _ ]; [ | exact (IH H3 _ E) ]. injection E as <-. apply andb_prop in H as (H1 & H2).
      apply andb_true_intro; split; [ exact H1 | apply orb_true_intro; left; exact H2 ]. }
    destruct (select_switch_case n ls) as [ ls' | ]; [ exists (Some (x, n)); split; [ exact (C _ eq_refl) | right; reflexivity ] | exact D ].
  Qed.

  Lemma fp_set : forall fl le id v, FP fl le -> (mem_id id fl = false -> HPv lp WG m0 v) -> FP fl (PTree.set id v le).
  Proof. intros fl le id v P H. apply Pt_set; [ exact P | exact H | discriminate | discriminate ]. Qed.
  Lemma np_set : forall nd le id v, NP nd le -> (mem_id id nd = true -> v = Vundef \/ NDv v) -> NP nd (PTree.set id v le).
  Proof.
    intros nd le id v P H t w Ht L. destruct (peq t id) as [ -> | N ]; [ rewrite PTree.gss in L; injection L as <-; exact (H Ht) | ].
    rewrite PTree.gso in L by exact N. exact (P _ _ Ht L).
  Qed.

  Lemma entryG : forall r m v e le m1, grow_chk WG FO GT LF r = true -> Invx m -> NDv v -> function_entry2 ge (g_f r) [v] m e le m1 ->
    FW.Env lp WG m0 (lvsG (g_f r)) e /\ FP (flG r) le /\ NP (g_nd r) le /\ RG m m1.
  Proof.
    intros r m v e le m1 C I N E. unfold grow_chk in C. destruct (fn_params (g_f r)) as [ | (p, pt) [ | ] ] eqn:Ps; try discriminate C.
    apply andb_prop in C as (C & _). apply andb_prop in C as (C1 & C2). inv E. rewrite Ps in *.
    match goal with B : bind_parameter_temps _ _ _ = Some le |- _ => cbn in B; injection B as <- end.
    match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rename X into Av end.
    split; [ exact (FW.entry_env lp WG m0 _ _ _ _ Av (i_nb _ _ _ _ _ _ _ I)) | split; [ | split ] ].
    - apply fp_set; [ | intros X; congruence ]. split; [ apply FW.undef_Pt | split; intros t w X; discriminate X ].
    - apply np_set; [ | intros _; right; exact N ]. intros t w _ Ht. left. exact (MtxfBody.create_undef_temps_get _ _ _ Ht).
    - apply (rg_hb _ _ I). clear - Av. revert Av.
      generalize empty_env as e0. generalize (fn_vars (g_f r)) as vars. intros vars e0 Av. induction Av as [ | e0 m id ty vars m1 b1 m2 e2 Ha Hr IH ]; [ apply Mem.unchanged_on_refl | ].
      exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) IH).
  Qed.

  Theorem run_g :
    (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
       forall lv fl nd tf ts, FW.Env lp WG m0 lv e -> FP fl le -> NP nd le -> PF tf le -> PS ts le -> chk WG FO GT LF lv fl nd tf ts s = true -> Invx m ->
       RG m m' /\ FP fl le' /\ NP nd le')
    /\ (forall m fd vs t m' v, eval_funcall function_entry2 ge m fd vs t m' v ->
       forall id r, In (id, r) GT -> fd = Internal (g_f r) -> Forall2 clv [CNode] vs -> Invx m -> RG m m').
  Proof.
    apply exec_stmt_funcall_ind.
    - intros e le m lv fl nd tf ts HE P N F S C I. split; [ exact (rg_refl _ I) | split; assumption ].
    - (* assign *)
      intros e le m a1 a2 loc ofs bf v2 v m' El Er Ca As lv fl nd tf ts HE P N F S C I. cbn [chk] in C. split; [ | split; assumption ].
      apply orb_true_iff in C as [ C | C ]; [ | eapply thr_ok; eassumption ].
      apply (rg_hb _ _ I). assert (HL : HBx loc) by (eapply glvG; eassumption).
      eapply Mem.unchanged_on_implies; [ eapply assign_off; exact As | ]. intros b z Nb _ ->. exact (Nb HL).
    - (* set *)
      intros e le m id a v Ev lv fl nd tf ts HE P N F S C I. cbn [chk] in C. split; [ exact (rg_refl _ I) | ].
      destruct (mem_id id nd) eqn:Mn.
      + apply andb_prop in C as (C1 & C2). split; [ apply (fp_set _ _ _ _ P); congruence | ].
        apply (np_set _ _ _ _ N). intros _. exact (nx_ok _ _ _ _ N I _ _ C2 Ev).
      + split; [ | apply (np_set _ _ _ _ N); congruence ]. apply (fp_set _ _ _ _ P). intros Mf. rewrite Mf in C. exact (gxG _ _ _ _ _ HE P _ _ C Ev).
    - (* call *)
      intros e le m o a al tyargs tyres cc vf vargs f t m' vres Cf Ea El Ff Ty Ev IH lv fl nd tf ts HE P N F S C I.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate C. destruct fty as [ | | | | | | ta tr tc | | ]; try discriminate C.
      cbn [chk] in C. unfold call_chk in C. apply andb_prop in C as (Nf & C). apply negb_true_iff in Nf. injection Cf as -> -> ->.
      assert (Sy : exists b, vf = Vptr b Ptrofs.zero /\ Genv.find_symbol ge fid = Some b).
      { destruct HE as (_ & En & _). inv Ea. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
        - match goal with H : e ! fid = Some _ |- _ => rewrite (En fid Nf) in H; discriminate H end.
        - exists loc. split; [ | assumption ]. match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn in *; try discriminate end. reflexivity. }
      destruct Sy as (b & -> & Sy).
      assert (X : exists g, res_chk fl nd o g = true /\ RG m m' /\ (g = true -> HPv lp WG m0 vres)).
      { destruct (find_g fid GT) as [ r | ] eqn:Fr.
        - apply andb_prop in C as (C1 & C2). exists false. split; [ exact C2 | ]. apply find_g_in in Fr. split; [ | discriminate ].
          destruct (Hres _ _ Fr) as (b' & S' & F'). rewrite Sy in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->.
          exact (IH _ _ Fr eq_refl (args_okG _ _ _ _ _ _ HE P N I _ _ _ _ _ S C1 El) I).
        - destruct (find_g fid LF) as [ (cs, g) | ] eqn:Fs; [ | discriminate C ]. apply andb_prop in C as (C1 & C2). exists g. split; [ exact C2 | ].
          exact (Hlf _ _ _ _ _ _ _ _ _ _ (find_g_in _ _ _ _ Fs) Sy Ff I (args_okG _ _ _ _ _ _ HE P N I _ _ _ _ _ S C1 El) Ev). }
      destruct X as (g & X1 & X2 & X3). split; [ exact X2 | ]. destruct o as [ id | ]; cbn [set_opttemp]; [ | split; assumption ].
      cbn [res_chk] in X1. apply andb_prop in X1 as (Y1 & Y2). apply negb_true_iff in Y2.
      split; [ apply (fp_set _ _ _ _ P); intros Mf; rewrite Mf in Y1; exact (X3 Y1) | apply (np_set _ _ _ _ N); congruence ].
    - (* builtin *) intros. discriminate.
    - (* seq *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out E1 IH1 _ IH2 lv fl nd tf ts HE P N F S C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ None _ HE P N Logic.I S C1 I) as (R1 & P1 & N1).
      apply orb_true_iff in C2 as [ B | C2 ].
      { exfalso. destruct s1; try discriminate B. destruct s1_2; try discriminate B. inv E1; [ match goal with X : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv X end | congruence ]. }
      assert (F1 : PF (after FO nd s1) le1).
      { destruct s1; try exact Logic.I. cbn [after]. destruct (tagx FO nd e0) as [ x | ] eqn:Tx; [ | exact Logic.I ].
        destruct (Pos.eqb_spec i x) as [ -> | Nx ]; [ exact Logic.I | ]. inv E1.
        match goal with X : eval_expr _ _ _ _ e0 _ |- _ => destruct (tagx_ok _ _ _ _ N I _ _ _ Tx X) as (b & o & Lx & Nd & W) end.
        exists b, o, v. rewrite PTree.gso by congruence. rewrite PTree.gss. auto. }
      destruct (IH2 _ _ _ _ None HE P1 N1 F1 Logic.I C2 (rg_inv _ _ R1)) as (R2 & P2 & N2). split; [ exact (rg_trans _ _ _ R1 R2) | split; assumption ].
    - (* seq, stopped *)
      intros e le m s1 s2 t1 le1 m1 out _ IH1 _ lv fl nd tf ts HE P N F S C I. cbn [chk] in C. apply andb_prop in C as (C1 & _).
      exact (IH1 _ _ _ None _ HE P N Logic.I S C1 I).
    - (* if *)
      intros e le m a s1 s2 v1 b t le' m' out Ev B _ IH lv fl nd tf ts HE P N F S C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      destruct b; [ | exact (IH _ _ _ None None HE P N Logic.I Logic.I C2 I) ].
      assert (S1 : PS (eqc a tf) le) by (eapply eqc_ok; [ exact F | reflexivity | exact Ev | exact B | reflexivity ]).
      exact (IH _ _ _ None _ HE P N Logic.I S1 C1 I).
    - intros e le m lv fl nd tf ts HE P N F S C I. split; [ exact (rg_refl _ I) | split; assumption ].
    - (* return a *) intros. discriminate.
    - intros e le m lv fl nd tf ts HE P N F S C I. split; [ exact (rg_refl _ I) | split; assumption ].
    - intros e le m lv fl nd tf ts HE P N F S C I. split; [ exact (rg_refl _ I) | split; assumption ].
    - (* loop, stopped in 1 *)
      intros e le m s1 s2 t le' m' out' out _ IH1 _ lv fl nd tf ts HE P N F S C I. cbn [chk] in C. apply andb_prop in C as (C1 & _).
      exact (IH1 _ _ _ None None HE P N Logic.I Logic.I C1 I).
    - (* loop, stopped in 2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 _ lv fl nd tf ts HE P N F S C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ None None HE P N Logic.I Logic.I C1 I) as (R1 & P1 & N1). destruct (IH2 _ _ _ None None HE P1 N1 Logic.I Logic.I C2 (rg_inv _ _ R1)) as (R2 & P2 & N2).
      split; [ exact (rg_trans _ _ _ R1 R2) | split; assumption ].
    - (* loop again *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 lv fl nd tf ts HE P N F S C I. pose proof C as C0. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ None None HE P N Logic.I Logic.I C1 I) as (R1 & P1 & N1). destruct (IH2 _ _ _ None None HE P1 N1 Logic.I Logic.I C2 (rg_inv _ _ R1)) as (R2 & P2 & N2).
      destruct (IH3 _ _ _ None None HE P2 N2 Logic.I Logic.I C0 (rg_inv _ _ R2)) as (R3 & P3 & N3).
      split; [ exact (rg_trans _ _ _ R1 (rg_trans _ _ _ R2 R3)) | split; assumption ].
    - (* switch *)
      intros e le m a t v n ls le1 m1 out Ev Sw _ IH lv fl nd tf ts HE P N F S C I. cbn [chk] in C.
      destruct a as [ | | | | | y ty | | | | | | | | ]; try discriminate C. destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate C.
      destruct tf as [ (y', x) | ]; [ | discriminate C ]. apply andb_prop in C as (Y & C). apply Pos.eqb_eq in Y. subst y'.
      destruct (sw_sel _ _ _ _ n _ C) as (ts' & C' & T'). apply (IH _ _ _ None ts' HE P N Logic.I); [ | exact C' | exact I ].
      destruct T' as [ -> | -> ]; [ exact Logic.I | ]. destruct F as (b & o & w & Lx & Nd & Lt & W).
      inv Ev; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with X : le ! y = Some ?u |- _ => assert (u = w) by congruence; subst u end.
      destruct W as [ -> | (i & -> & T) ]; cbn in Sw; [ discriminate Sw | ]. injection Sw as <-. exists b, o. auto.
    - (* internal *)
      intros m f vs t e le1 le2 m1 m2 out v m3 En _ IH Ov Fr id r It Fd A I. injection Fd as ->. inv A.
      match goal with X : Forall2 clv [] _ |- _ => inv X end. match goal with X : clv CNode _ |- _ => cbn [clv] in X; rename X into Nv end.
      pose proof Htab as Ht. unfold g_chk in Ht. rewrite forallb_forall in Ht. specialize (Ht _ It). cbn [snd] in Ht.
      destruct (entryG _ _ _ _ _ _ Ht I Nv En) as (HE & P & N & R1).
      unfold grow_chk in Ht. destruct (fn_params (g_f r)) as [ | (p, pt) [ | ] ]; try discriminate Ht. apply andb_prop in Ht as (_ & C).
      destruct (IH _ _ _ None None HE P N Logic.I Logic.I C (rg_inv _ _ R1)) as (R2 & _ & _).
      apply (rg_trans _ _ _ (rg_trans _ _ _ R1 R2)). apply (rg_hb _ _ (rg_inv _ _ R2)).
      apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros x b ty Hx z Nb. exact (Nb (proj1 HE x b ty Hx)).
    - (* external *) intros m ef ta tr cc vs t v m' _ id r _ Fd. discriminate Fd.
  Qed.

  Theorem graph_call : forall id r b fd m v t m' res, In (id, r) GT -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    NDv v -> Invx m -> eval_funcall function_entry2 ge m fd [v] t m' res -> RG m m'.
  Proof.
    intros id r b fd m v t m' res It S F N I E. destruct (Hres _ _ It) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
    apply (proj2 run_g _ _ _ _ _ _ E id r It eq_refl); [ | exact I ]. constructor; [ exact N | constructor ].
  Qed.
End RUN.
