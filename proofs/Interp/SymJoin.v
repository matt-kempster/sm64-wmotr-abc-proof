(* ====================================================================== *)
(* SymJoin: a driver over SymExec2 for bodies whose paths would multiply.  *)
(*                                                                        *)
(* jx runs a statement like SymExec2.sx_stmt, with two differences:       *)
(*   - after the first part of a sequence its normal paths are joined     *)
(*     (jgroup), so independent branches in a row do not multiply; first  *)
(*     the temporaries nothing later reads are dropped and the paths'     *)
(*     clobbered regions are pooled, since both would keep paths apart;   *)
(*   - a loop may be run by an invariant instead of round by round: the   *)
(*     cells hk, the regions hcl and every temporary the loop assigns are *)
(*     forgotten (fresh names), the body is run once from that state, and *)
(*     every path back to the loop head must be an instance of it         *)
(*     (jinst).  So a loop that spins on an unknown counter still has a   *)
(*     finite answer: its terminating runs leave from the forgotten       *)
(*     state.                                                             *)
(* Everything else is sx_stmt.  jx_sound / jx_call_sound: the same        *)
(* coverage statement as SymExec2.sx_sound.                               *)
(* ====================================================================== *)

From Coq Require Import ZArith List Bool Lia.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Cop Clight ClightBigstep.
From SM64.Proofs Require Import Interp.SymExec2.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x => b | None => None end)
  (at level 200, x name, a at level 100, b at level 200).

Definition ckey : Type := (positive * Z * memory_chunk)%type.

(* the temporaries a statement may set *)
Fixpoint temps_set (s : statement) : list ident :=
  match s with
  | Sset id _ => [id]
  | Scall (Some id) _ _ => [id]
  | Sbuiltin (Some id) _ _ _ => [id]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => temps_set a ++ temps_set b
  | Sswitch _ l => ltemps_set l
  | Slabel _ a => temps_set a
  | _ => nil
  end
with ltemps_set (l : labeled_statements) : list ident :=
  match l with LSnil => nil | LScons _ a r => temps_set a ++ ltemps_set r end.

(* the temporaries a statement may read *)
Fixpoint etemps (a : expr) : list ident :=
  match a with
  | Etempvar id _ => [id]
  | Ederef b _ | Eaddrof b _ | Eunop _ b _ | Ecast b _ | Efield b _ _ => etemps b
  | Ebinop _ b c _ => etemps b ++ etemps c
  | _ => nil
  end.
Fixpoint uses (s : statement) : list ident :=
  match s with
  | Sset _ a => etemps a
  | Sassign a b => etemps a ++ etemps b
  | Scall _ a l => etemps a ++ flat_map etemps l
  | Sbuiltin _ _ _ l => flat_map etemps l
  | Ssequence a b | Sloop a b => uses a ++ uses b
  | Sifthenelse c a b => etemps c ++ uses a ++ uses b
  | Sreturn (Some a) => etemps a
  | Sswitch a l => etemps a ++ luses l
  | Slabel _ a => uses a
  | _ => nil
  end
with luses (l : labeled_statements) : list ident :=
  match l with LSnil => nil | LScons _ a r => uses a ++ luses r end.

(* le on the names ks only *)
Definition restr (ks : list ident) (le : PTree.t sval) : PTree.t sval :=
  fold_right (fun id acc => match le ! id with Some a => PTree.set id a acc | None => acc end)
    (PTree.empty _) ks.
Lemma restr_in : forall ks le id a, (restr ks le) ! id = Some a -> le ! id = Some a.
Proof.
  induction ks as [| k ks IH]; intros le id a H; cbn [restr fold_right] in H; [rewrite PTree.gempty in H; discriminate H |].
  destruct (le ! k) as [b |] eqn:Ek; [| exact (IH _ _ _ H)].
  rewrite PTree.gsspec in H. destruct (peq id k) as [-> |]; [congruence | exact (IH _ _ _ H)].
Qed.

(* the paths' clobbered regions, pooled; only the names ks kept *)
Definition cl_all (ps : list spath) : list positive :=
  nodup Pos.eq_dec (flat_map (fun p : spath => let '(_, g, _) := p in g_cl g) ps).
Definition trim (ks : list ident) (U : list positive) (p : spath) : spath :=
  let '(le, g, o) := p in (restr ks le, mkg (g_sm g) (g_pc g) (g_nx g) (g_loc g) U, o).

(* what a loop invariant forgets: the cells, those of them that are
   integers whenever the loop head is reached, and the clobbered regions *)
Record jhav : Type := mkjh { jh_ints : list ckey; jh_cells : list ckey; jh_cl : list positive }.

Definition slot : Type := (positive * (ckey * bool + ident))%type.
Fixpoint number {A : Type} (n : positive) (l : list A) : list (positive * A) :=
  match l with nil => nil | a :: r => (n, a) :: number (Pos.succ n) r end.
Fixpoint nxt {A : Type} (n : positive) (l : list A) : positive :=
  match l with nil => n | _ :: r => nxt (Pos.succ n) r end.

Lemma nxt_le : forall A (l : list A) n, Ple n (nxt n l).
Proof.
  induction l as [| a l IH]; intros n; cbn [nxt]; [apply Ple_refl |].
  eapply Ple_trans; [apply Ple_succ | apply IH].
Qed.
Lemma number_rng : forall A (l : list A) n k a, In (k, a) (number n l) -> Ple n k /\ Plt k (nxt n l).
Proof.
  induction l as [| b l IH]; intros n k a H; cbn [number nxt] in *; [destruct H |].
  destruct H as [H | H].
  - injection H as <- <-. split; [apply Ple_refl |].
    pose proof (nxt_le _ l (Pos.succ n)). unfold Ple, Plt in *; lia.
  - destruct (IH _ _ _ H) as (P & Q). split; [unfold Ple in *; lia | exact Q].
Qed.
Lemma number_find : forall A (l : list A) n k a, In (k, a) (number n l) ->
  find (fun x : positive * A => Pos.eqb (fst x) k) (number n l) = Some (k, a).
Proof.
  induction l as [| b l IH]; intros n k a H; cbn [number find fst] in *; [destruct H |].
  destruct H as [H | H].
  - injection H as <- <-. rewrite Pos.eqb_refl. reflexivity.
  - destruct (Pos.eqb_spec n k) as [-> | _]; [| exact (IH _ _ _ H)].
    exfalso. destruct (number_rng _ _ _ _ _ H) as (P & _). unfold Ple in P; lia.
Qed.
Lemma number_in : forall A (l : list A) n a, In a l -> exists k, In (k, a) (number n l).
Proof.
  induction l as [| b l IH]; intros n a H; [destruct H |]. cbn [number].
  destruct H as [-> | H]; [exists n; left; reflexivity |].
  destruct (IH (Pos.succ n) a H) as (k & I). exists k. right. exact I.
Qed.
Lemma number_in' : forall A (l : list A) n k a, In (k, a) (number n l) -> In a l.
Proof.
  induction l as [| b l IH]; intros n k a H; cbn [number] in H; [destruct H |].
  destruct H as [H | H]; [injection H as _ <-; left; reflexivity | right; exact (IH _ _ _ H)].
Qed.

Lemma nlt_le : forall a n n', nlt n a -> Ple n n' -> nlt n' a.
Proof.
  induction a; cbn; intros n1 n2 H L; try tauto; try (unfold Plt, Ple in *; lia); eauto.
  destruct H; split; eauto.
Qed.
Lemma sok_le : forall nb n n' a, sok nb n a -> Ple n n' -> sok nb n' a.
Proof. intros nb n n' a [H1 H2] L. split; [exact (nlt_le _ _ _ H1 L) | exact H2]. Qed.

Section JX.
Variable ge : genv.
Variable nbase : positive.
Variable R0 : list (positive * Z).
Variable gtab : list (ident * positive).
Variable kv : list (positive * Z * memory_chunk * sval).
Variable xc : ident -> option xcontract.
Variable jkeys : list (positive * Z * memory_chunk).
Variable mergef : ident -> bool.
Variable jloops : bool.
Variable fu : nat.              (* fuel for the parts sx_stmt runs *)
Variable jsig : gst -> list fact.   (* jx joins two paths only when these agree *)
Variable jh : option jhav.      (* None: loops run round by round *)

Local Notation SX := (sx_stmt ge nbase R0 gtab kv xc jkeys mergef jloops fu).
Local Notation LD := (sload nbase R0 kv).
Local Notation JG := (jgroup nbase R0 kv jkeys).

Definition is_norm (p : spath) : bool := match p with (_, _, SOnormal) => true | _ => false end.

(* ---- the loop's forgotten state ---- *)
Definition slots (h : jhav) (ts : list ident) : list (ckey * bool + ident) :=
  map (fun k => inl (k, true)) (jh_ints h) ++ map (fun k => inl (k, false)) (jh_cells h) ++ map inr ts.

Definition h_keys (h : jhav) : list ckey := jh_ints h ++ jh_cells h.
Definition jkeep (h : jhav) (e : sentry) : bool :=
  negb (existsb (key_eq (skey e)) (h_keys h)).

Definition sl_mem (x : slot) : list sentry :=
  match x with (n, inl ((r, o, ch), _)) => [(r, o, ch, Sfresh n)] | _ => nil end.
Definition sl_fact (x : slot) : list fact :=
  match x with (n, inl (_, true)) => [Fbits (Sfresh n) Int.zero] | _ => nil end.
Definition sl_temp (le : PTree.t sval) (x : slot) : PTree.t sval :=
  match x with (n, inr id) => PTree.set id (Sfresh n) le | _ => le end.

Definition jforget (h : jhav) (ts : list ident) (le : PTree.t sval) (g : gst) : PTree.t sval * gst :=
  let L := number (g_nx g) (slots h ts) in
  (fold_left sl_temp L le,
   mkg (flat_map sl_mem L ++ filter (jkeep h) (g_sm g)) (flat_map sl_fact L ++ g_pc g)
       (nxt (g_nx g) (slots h ts)) (g_loc g) (jh_cl h ++ g_cl g)).

Definition int_of (g : gst) (a : sval) : bool :=
  match a with
  | Sconst (Vint _) => true
  | _ => existsb (fun f => match f with Fbits b _ => sbeq b a | _ => false end) (g_pc g)
  end.

(* path (le1, g1) is an instance of jforget h ts le g *)
Definition jinst (h : jhav) (ts : list ident) (le : PTree.t sval) (g : gst)
    (le1 : PTree.t sval) (g1 : gst) : bool :=
  (if list_eq_dec Pos.eq_dec (g_loc g1) (g_loc g) then true else false)
  && forallb (fun r => existsb (Pos.eqb r) (jh_cl h ++ g_cl g)) (g_cl g1)
  && forallb (fun e => existsb (key_eq (skey e)) (h_keys h ++ map skey (g_sm g))) (g_sm g1)
  && forallb (fun k : ckey => let '(r, o, ch) := k in
       inb nbase R0 g r o ch &&
       match LD g1 r o ch with Some a => negb (loc_ptr nbase a) | None => false end) (h_keys h)
  && forallb (fun k : ckey => let '(r, o, ch) := k in
       match LD g1 r o ch with Some a => int_of g1 a | None => false end) (jh_ints h)
  && forallb (fun e : sentry => let '(r, o, ch, a) := e in
       negb (jkeep h e) || match LD g1 r o ch with Some b => sbeq b a | None => false end) (g_sm g)
  && forallb (fun id => match le1 ! id with Some a => negb (loc_ptr nbase a) | None => false end) ts
  && forallb (fun x : ident * sval => existsb (Pos.eqb (fst x)) ts
       || match le1 ! (fst x) with Some a => sbeq a (snd x) | None => false end) (PTree.elements le).

(* one round from the forgotten state: exits (left), back edges (right) *)
Definition jround (se : PTree.t (positive * type)) (le : PTree.t sval) (g : gst) (s1 s2 : statement)
    : option (list (spath + spath)) :=
  let? ps1 := SX se le g s1 in
  oflat (fun (p : spath) =>
    let '(le1, g1, o1) := p in
    match o1 with
    | SObreak => Some [inl (le1, g1, SOnormal)]
    | SOreturn _ => Some [inl p]
    | SOnormal | SOcontinue =>
        let? ps2 := SX se le1 g1 s2 in
        Some (flat_map (fun (q : spath) =>
          let '(le2, g2, o2) := q in
          match o2 with
          | SOnormal => [inr q]
          | SObreak => [inl (le2, g2, SOnormal)]
          | SOreturn _ => [inl q]
          | SOcontinue => nil
          end) ps2)
    end) ps1.

Definition jloop (h : jhav) (se : PTree.t (positive * type)) (le : PTree.t sval) (g : gst)
    (s1 s2 : statement) : option (list spath) :=
  let ts := filter (fun id => match le ! id with Some _ => true | None => false end)
              (nodup Pos.eq_dec (temps_set s1 ++ temps_set s2)) in
  if jinst h ts le g le g then
    let '(leI, gI) := jforget h ts le g in
    let? rs := jround se leI gI s1 s2 in
    if forallb (fun p : spath => let '(le1, g1, _) := p in jinst h ts le g le1 g1) (lbacks rs)
    then Some (JG (lexits rs)) else None
  else None.

Fixpoint cins (k : list fact) (p : spath) (acc : list (list fact * list spath)) : list (list fact * list spath) :=
  match acc with
  | nil => [(k, [p])]
  | (k', l) :: r => if list_eq_dec fact_eq k k' then (k', l ++ [p]) :: r else (k', l) :: cins k p r
  end.
Definition classes (ps : list spath) : list (list fact * list spath) :=
  fold_right (fun p acc => cins (let '(_, g, _) := p in jsig g) p acc) nil ps.
Definition JGT (ks : list ident) (ps : list spath) : list spath :=
  flat_map (fun kl => JG (snd kl)) (classes (map (trim ks (cl_all ps)) ps)).

(* K: the names read after s *)
Fixpoint jx (s : statement) (K : list ident) (se : PTree.t (positive * type)) (le : PTree.t sval) (g : gst)
    {struct s} : option (list spath) :=
  match s with
  | Ssequence s1 s2 =>
      let K1 := nodup Pos.eq_dec (uses s2 ++ K) in
      let? ps1 := jx s1 K1 se le g in
      let? ps2 := oflat (fun p : spath => let '(le1, g1, _) := p in jx s2 K se le1 g1)
                        (JGT K1 (filter is_norm ps1)) in
      Some (filter (fun p => negb (is_norm p)) ps1 ++ ps2)
  | Sifthenelse a s1 s2 =>
      let? c := sx_expr ge nbase R0 gtab kv se le g a in
      match decide (g_pc g) c (typeof a) with
      | Some b => if b then jx s1 K se le g else jx s2 K se le g
      | None =>
          if loc_ptr nbase c then None else
          let? p1 := jx s1 K se le (add_fact g (Fbool c (typeof a) true)) in
          let? p2 := jx s2 K se le (add_fact g (Fbool c (typeof a) false)) in
          Some (p1 ++ p2)
      end
  | Sloop s1 s2 =>
      match jh with
      | Some h => jloop h se le g s1 s2
      | None => SX se le g (Sloop s1 s2)
      end
  | _ => SX se le g s
  end.

Definition jx_call (g : gst) (fd : fundef) (args : list sval) : option (list cpath) :=
  match fd with
  | Internal f =>
      if list_norepet_dec ident_eq (var_names f.(fn_vars)) then
      if list_norepet_dec ident_eq (var_names f.(fn_params)) then
      if list_disjoint_dec ident_eq (var_names f.(fn_params)) (var_names f.(fn_temps)) then
        let '(se, g1) := salloc f.(fn_vars) (PTree.empty _) g in
        let? le := sbind f.(fn_params) args (sundef f.(fn_temps)) in
        let? ps := jx f.(fn_body) nil se le g1 in
        omap (fun (p : spath) =>
                let '(_, g2, out) := p in
                let? r := sresult nbase out f.(fn_return) in
                Some (sfree nbase (g_loc g) g2, r)) ps
      else None else None else None
  | External _ _ _ _ => None
  end.

(* ================================================================ *)
(* SOUNDNESS                                                          *)
(* ================================================================ *)
Variable m0 : mem.
Variable uf : positive -> list (option val) -> Prop.
Variable gp : meminj.
Hypothesis gp_old : forall b x, gp b = Some x -> Plt b (Mem.nextblock m0).
Hypothesis m0_closed : forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v.

Local Notation MM := (MMg ge nbase R0 gtab kv m0 uf gp).
Local Notation PMx := (PM ge nbase R0 gtab kv m0 uf gp).
Local Notation CMx := (CM ge nbase R0 gtab kv m0 uf gp).
Local Notation DEN := (den ge m0).
Local Notation TOK := (temps_ok ge nbase m0).

Hypothesis xc_sound : forall id k args g cps fd E m vargs t m' vres,
  xc id = Some k -> k args g = Some cps -> sfun_lookup ge id = Some fd ->
  MM E m g -> Forall2 (fun a v => DEN E a = Some v /\ sok nbase (g_nx g) a) args vargs ->
  eval_funcall function_entry2 ge m fd vargs t m' vres ->
  exists c, In c cps /\ CMx E (g_nx g) (g_loc g) m' vres c.

Lemma SX_sound : forall se le g s ps E e tle m t tle' m' out,
  SX se le g s = Some ps -> MM E m g -> env_match E (g_loc g) se e -> TOK E (g_nx g) tle le ->
  exec_stmt function_entry2 ge e tle m s t tle' m' out ->
  exists p, In p ps /\ PMx E (g_nx g) (g_loc g) tle' m' out p.
Proof.
  exact (proj1 (sx_sound ge nbase R0 gtab kv xc jkeys mergef jloops m0 uf gp gp_old m0_closed xc_sound fu)).
Qed.

Lemma key_eq_sp : forall a b, key_eq a b = true -> a = b.
Proof.
  intros [[r o] ch] [[r' o'] ch'] H. unfold key_eq in H.
  destruct (chunk_eq ch ch') as [-> |]; [| rewrite andb_false_r in H; discriminate H].
  rewrite andb_true_r in H. apply andb_true_iff in H as [A B].
  apply Pos.eqb_eq in A. apply Z.eqb_eq in B. subst. reflexivity.
Qed.
Lemma sbeq_sp : forall a b, sbeq a b = true -> a = b.
Proof. intros a b H. unfold sbeq in H. destruct (sval_eq a b); [assumption | discriminate H]. Qed.

(* the temporaries a statement does not set are kept *)
Section LOOP.
Variables (h : jhav) (ts : list ident) (le : PTree.t sval) (g : gst) (E : senv).
Local Notation n0 := (g_nx g).
Local Notation L := (number (g_nx g) (slots h ts)).
Local Notation leI := (fst (jforget h ts le g)).
Local Notation gI := (snd (jforget h ts le g)).

(* the forgotten names' values, read off the memory and the temporaries *)
Definition jrho (E1 : senv) (m1 : mem) (tle1 : temp_env) (k : positive) : option val :=
  if Pos.ltb k n0 then e_rho E1 k else
  match find (fun x : slot => Pos.eqb (fst x) k) L with
  | Some (_, inl ((r, o, ch), _)) => Mem.load ch m1 (e_blk E1 r) (addr E1 r o)
  | Some (_, inr id) => tle1 ! id
  | None => None
  end.
Definition jenv (E1 : senv) (m1 : mem) (tle1 : temp_env) : senv :=
  mke (e_blk E1) (e_base E1) (jrho E1 m1 tle1).

Lemma leI_spec : forall (l : list slot) le0 id a, (fold_left sl_temp l le0) ! id = Some a ->
  (exists k, In (k, inr id) l /\ a = Sfresh k)
  \/ (le0 ! id = Some a /\ forall k, ~ In (k, inr id) l).
Proof.
  induction l as [| [n [[k b] | i]] l IH]; intros le0 id a H; cbn [fold_left sl_temp] in H.
  - right. split; [exact H | intros k []].
  - destruct (IH _ _ _ H) as [(k0 & I & ->) | (H0 & N)].
    + left. exists k0. split; [right; exact I | reflexivity].
    + right. split; [exact H0 |]. intros k0 [X | X]; [discriminate X | exact (N _ X)].
  - destruct (IH _ _ _ H) as [(k0 & I & ->) | (H0 & N)].
    + left. exists k0. split; [right; exact I | reflexivity].
    + rewrite PTree.gsspec in H0. destruct (peq id i) as [-> | Ne].
      * left. exists n. injection H0 as <-. split; [left; reflexivity | reflexivity].
      * right. split; [exact H0 |]. intros k0 [X | X]; [injection X as _ X; congruence | exact (N _ X)].
Qed.

Hypothesis OLD : forall r o ch sv, In (r, o, ch, sv) (g_sm g) -> sok nbase n0 sv.
Hypothesis INB : forall r o ch sv, In (r, o, ch, sv) (g_sm g) -> inb nbase R0 g r o ch = true.
Hypothesis NB0 : Ple nbase n0.
Hypothesis EOK : env_ok ge nbase R0 gtab kv m0 gp E.
Hypothesis PCE : forall f, In f (g_pc g) -> fact_nlt n0 f /\ fact_holds ge R0 m0 uf E f.
Hypothesis LOCn : forall r, In r (g_loc g) -> Plt r n0.
Hypothesis TME : forall id a, le ! id = Some a -> sok nbase n0 a.

Lemma jinst_sound : forall E1 m1 tle1 le1 g1,
  jinst h ts le g le1 g1 = true -> Ext E E1 n0 -> Ple n0 (g_nx g1) ->
  MM E1 m1 g1 -> TOK E1 (g_nx g1) tle1 le1 ->
  let E2 := jenv E1 m1 tle1 in Ext E E2 n0 /\ MM E2 m1 gI /\ TOK E2 (g_nx gI) tle1 leI.
Proof.
  intros E1 m1 tle1 le1 g1 J X LN MM1 TM1 E2.
  unfold jinst in J. repeat rewrite andb_true_iff in J.
  destruct J as (((((((J1 & J2) & J3) & J4) & J5) & J6) & J7) & J8).
  destruct (list_eq_dec Pos.eq_dec (g_loc g1) (g_loc g)) as [GL |]; [| discriminate J1]. clear J1.
  rewrite forallb_forall in J2, J3, J4, J5, J6, J7, J8.
  pose proof MM1 as (EO1 & NB1 & ENT1 & FR1 & VP1 & NX1 & PC1 & LOC1 & LINJ1).
  assert (X2 : Ext E E2 n0).
  { intros k Hk. destruct (X k Hk) as (A & B & C). unfold E2, jenv, jrho; cbn [e_blk e_base e_rho].
    replace (Pos.ltb k n0) with true by (symmetry; apply Pos.ltb_lt; exact Hk). auto. }
  assert (LX : Ple n0 (nxt n0 (slots h ts))) by apply nxt_le.
  assert (RH : forall k x, In (k, x) L -> e_rho E2 k = match x with
      | inl ((r, o, ch), _) => Mem.load ch m1 (e_blk E1 r) (addr E1 r o) | inr id => tle1 ! id end).
  { intros k x I. destruct (number_rng _ _ _ _ _ I) as (P & _).
    unfold E2, jenv, jrho; cbn [e_rho].
    replace (Pos.ltb k n0) with false by (symmetry; apply Pos.ltb_ge; exact P).
    match goal with |- context [find ?f ?l] =>
      replace (find f l) with (Some (k, x)) by (symmetry; exact (number_find _ _ _ _ _ I)) end.
    destruct x as [[[[r o] ch] b] | id]; reflexivity. }
  assert (HK : forall r o ch b, In (inl ((r, o, ch), b)) (slots h ts) -> In (r, o, ch) (h_keys h)).
  { intros r o ch b I. unfold slots in I. unfold h_keys. apply in_or_app.
    apply in_app_or in I as [I | I].
    - apply in_map_iff in I as (x & Ex & I). injection Ex as -> _. left; exact I.
    - apply in_app_or in I as [I | I]; apply in_map_iff in I as (x & Ex & I); [injection Ex as -> _; right; exact I | discriminate Ex]. }
  assert (HI : forall r o ch, In (inl ((r, o, ch), true)) (slots h ts) -> In (r, o, ch) (jh_ints h)).
  { intros r o ch I. unfold slots in I. apply in_app_or in I as [I | I].
    - apply in_map_iff in I as (x & Ex & I). injection Ex as ->. exact I.
    - apply in_app_or in I as [I | I]; apply in_map_iff in I as (x & Ex & I); discriminate Ex. }
  assert (HT : forall id, In (inr id) (slots h ts) -> In id ts).
  { intros id I. unfold slots in I. apply in_app_or in I as [I | I]; [apply in_map_iff in I as (x & Ex & I); discriminate Ex |].
    apply in_app_or in I as [I | I]; apply in_map_iff in I as (x & Ex & I); [discriminate Ex | injection Ex as ->; exact I]. }
  assert (LDk : forall r o ch, In (r, o, ch) (h_keys h) -> exists a, LD g1 r o ch = Some a
              /\ loc_ptr nbase a = false /\ Mem.load ch m1 (e_blk E1 r) (addr E1 r o) = DEN E1 a
              /\ sok nbase (g_nx g1) a /\ inb nbase R0 g r o ch = true).
  { intros r o ch I. specialize (J4 _ I). cbv beta iota in J4. apply andb_true_iff in J4 as [IB J4].
    destruct (LD g1 r o ch) as [a |] eqn:El; [| discriminate J4]. apply negb_true_iff in J4.
    destruct (sload_sound ge nbase R0 gtab kv xc mergef m0 uf gp gp_old E1 m1 g1 r o ch a MM1 El) as (D & Sk).
    exists a. auto 10. }
  assert (EO2 : env_ok ge nbase R0 gtab kv m0 gp E2).
  { eapply (env_ok_ext ge nbase R0 gtab kv m0 gp); [exact EOK | eapply Ext_mono; [exact X2 | exact NB0] |].
    intros k v H. unfold E2, jenv, jrho in H; cbn [e_rho] in H.
    destruct (Pos.ltb k n0) eqn:Lt.
    { destruct EO1 as (_ & _ & _ & _ & _ & A6). exact (A6 _ _ H). }
    match type of H with match ?F with _ => _ end = _ => destruct F as [[k' x] |] eqn:Ef; [| discriminate H] end.
    apply find_some in Ef as (I & _).
    pose proof (number_in' _ _ _ _ _ I) as I'.
    destruct x as [[[[r o] ch] b] | id].
    - destruct (LDk r o ch (HK _ _ _ _ I')) as (a & _ & NL & D & Sk & _). rewrite D in H.
      eapply (sok_old ge nbase R0 gtab kv m0 gp gp_old m0_closed); [exact EO1 | exact Sk | exact NL | exact H].
    - specialize (J7 _ (HT _ I')). cbv beta in J7. destruct (le1 ! id) as [a |] eqn:Ea; [| discriminate J7].
      apply negb_true_iff in J7. destruct (TM1 id a Ea) as (w & T1 & D & Sk). rewrite T1 in H. injection H as ->.
      eapply (sok_old ge nbase R0 gtab kv m0 gp gp_old m0_closed); [exact EO1 | exact Sk | exact J7 | exact D]. }
  split; [exact X2 |]. split.
  - unfold MMg. unfold jforget; cbn [fst snd g_nx g_loc g_sm g_pc g_cl].
    split; [exact EO2 |]. split; [exact (Ple_trans _ _ _ NB0 LX) |].
    split; [| split; [| split; [exact VP1 | split; [exact NX1 | split; [| split]]]]].
    + (* the cells *)
      intros r o ch sv I. apply in_app_or in I as [I | I].
      * apply in_flat_map in I as ([k x] & Ix & I). destruct x as [[[[r' o'] ch'] b] | id]; [| destruct I].
        cbn [sl_mem In] in I. destruct I as [I | []]. injection I as -> -> -> <-.
        pose proof (number_in' _ _ _ _ _ Ix) as I'. destruct (number_rng _ _ _ _ _ Ix) as (_ & Pk).
        destruct (LDk r o ch (HK _ _ _ _ I')) as (a & _ & _ & _ & _ & IB).
        split; [rewrite <- IB; apply inb_loc; reflexivity |].
        split; [split; [exact Pk | exact Logic.I] |].
        cbn [den]. rewrite (RH _ _ Ix). reflexivity.
      * apply filter_In in I as (I & Kp).
        split; [rewrite <- (INB _ _ _ _ I); apply inb_loc; reflexivity |].
        split; [eapply sok_le; [exact (OLD _ _ _ _ I) | exact LX] |].
        specialize (J6 _ I). cbv beta iota in J6. rewrite Kp in J6. cbn [negb orb] in J6.
        destruct (LD g1 r o ch) as [b |] eqn:El; [| discriminate J6]. apply sbeq_sp in J6. subst b.
        destruct (sload_sound ge nbase R0 gtab kv xc mergef m0 uf gp gp_old E1 m1 g1 r o ch sv MM1 El) as (D & _).
        change (e_blk E2 r) with (e_blk E1 r). change (addr E2 r o) with (addr E1 r o). rewrite D.
        pose proof (proj1 (OLD _ _ _ _ I)) as N.
        rewrite (den_ext ge m0 E E1 n0 sv N X). symmetry. exact (den_ext ge m0 E E2 n0 sv N X2).
    + (* the frame *)
      intros b z ch Hb D C. apply FR1; [exact Hb | |].
      * intros e I. specialize (J3 _ I). apply existsb_exists in J3 as (k & Ik & Ek).
        apply key_eq_sp in Ek. rewrite Ek.
        assert (D2 : exists e2, In e2 (flat_map sl_mem L ++ filter (jkeep h) (g_sm g)) /\ skey e2 = k).
        { assert (KH : In k (h_keys h) -> exists e2, In e2 (flat_map sl_mem L ++ filter (jkeep h) (g_sm g)) /\ skey e2 = k).
          { intros Ih. destruct k as [[r o] c0].
            assert (Is : exists b0, In (inl ((r, o, c0), b0)) (slots h ts)).
            { unfold h_keys in Ih. apply in_app_or in Ih as [Ih | Ih];
                [exists true | exists false]; unfold slots; apply in_or_app;
                [left | right; apply in_or_app; left]; apply in_map_iff; exists (r, o, c0); auto. }
            destruct Is as (b0 & Is). destruct (number_in _ _ n0 _ Is) as (n & In0).
            exists (r, o, c0, Sfresh n). split; [| reflexivity].
            apply in_or_app; left. apply in_flat_map. exists (n, inl ((r, o, c0), b0)). split; [exact In0 | left; reflexivity]. }
          apply in_app_or in Ik as [Ik | Ik]; [exact (KH Ik) |].
          apply in_map_iff in Ik as (e2 & Es & I2).
          destruct (jkeep h e2) eqn:Kp.
          - exists e2. split; [apply in_or_app; right; apply filter_In; auto | exact Es].
          - unfold jkeep in Kp. apply negb_false_iff in Kp. apply existsb_exists in Kp as (k2 & I3 & E3).
            apply key_eq_sp in E3. apply KH. rewrite <- Es, E3. exact I3. }
        destruct D2 as (e2 & I2 & <-). exact (D e2 I2).
      * intros r I. specialize (J2 _ I). apply existsb_exists in J2 as (r' & I' & Er).
        apply Pos.eqb_eq in Er. subst r'. exact (C r I').
    + (* the facts *)
      intros f I. apply in_app_or in I as [I | I].
      * apply in_flat_map in I as ([k x] & Ix & I). destruct x as [[[[r o] ch] b] | id]; [| destruct I].
        destruct b; [| destruct I]. cbn [sl_fact In] in I. destruct I as [<- | []].
        pose proof (number_in' _ _ _ _ _ Ix) as I'. destruct (number_rng _ _ _ _ _ Ix) as (_ & Pk).
        split; [exact Pk |]. cbn [fact_holds den]. rewrite (RH _ _ Ix).
        specialize (J5 _ (HI _ _ _ I')). cbv beta iota in J5.
        destruct (LD g1 r o ch) as [a |] eqn:El; [| discriminate J5].
        destruct (sload_sound ge nbase R0 gtab kv xc mergef m0 uf gp gp_old E1 m1 g1 r o ch a MM1 El) as (D & _).
        rewrite D.
        assert (Q : exists i, DEN E1 a = Some (Vint i)).
        { assert (Q2 : existsb (fun f => match f with Fbits b _ => sbeq b a | _ => false end) (g_pc g1) = true ->
                       exists i, DEN E1 a = Some (Vint i)).
          { intros Q. apply existsb_exists in Q as (f & If & Q). destruct f; try discriminate Q.
            apply sbeq_sp in Q. subst t. destruct (PC1 _ If) as (_ & (i & Di & _)). exists i; exact Di. }
          unfold int_of in J5. destruct a; try exact (Q2 J5). destruct v; try exact (Q2 J5).
          eexists; reflexivity. }
        destruct Q as (i & ->). exists i. split; [reflexivity | apply Int.and_zero].
      * destruct (PCE f I) as (N & H). split.
        -- destruct f; cbn [fact_nlt] in *; try (eapply nlt_le; [exact N | exact LX]).
           eapply Forall_impl; [| exact N]. intros a Ha. eapply nlt_le; [exact Ha | exact LX].
        -- eapply fact_holds_ext; [exact EOK | exact X2 | exact NB0 | exact N | exact H].
    + intros r I. rewrite <- GL in I. destruct (LOC1 r I) as (A & B & C). split; [exact A |].
      split; [| exact C]. rewrite GL in I. pose proof (LOCn r I). unfold Plt, Ple in *; lia.
    + rewrite <- GL. exact LINJ1.
  - unfold jforget; cbn [fst snd g_nx]. intros id a H.
    destruct (leI_spec _ _ _ _ H) as [(k & Ik & ->) | (H0 & N)].
    + pose proof (number_in' _ _ _ _ _ Ik) as I'. destruct (number_rng _ _ _ _ _ Ik) as (_ & Pk).
      specialize (J7 _ (HT _ I')). cbv beta in J7. destruct (le1 ! id) as [a |] eqn:Ea; [| discriminate J7].
      destruct (TM1 id a Ea) as (w & T1 & D & Sk). exists w. split; [exact T1 |].
      split; [cbn [den]; rewrite (RH _ _ Ik); exact T1 | split; [exact Pk | exact Logic.I]].
    + pose proof (PTree.elements_correct _ _ H0) as Ie. specialize (J8 _ Ie). cbn [fst snd] in J8.
      apply orb_true_iff in J8 as [J8 | J8].
      { exfalso. apply existsb_exists in J8 as (id' & Ii & Ei). apply Pos.eqb_eq in Ei. subst id'.
        destruct (number_in _ (slots h ts) n0 (inr id)) as (k & Ik).
        - unfold slots. apply in_or_app; right. apply in_or_app; right. apply in_map. exact Ii.
        - exact (N _ Ik). }
      destruct (le1 ! id) as [b |] eqn:Eb; [| discriminate J8]. apply sbeq_sp in J8. subst b.
      destruct (TM1 id a Eb) as (w & T1 & D & _). exists w. split; [exact T1 |].
      pose proof (TME _ _ H0) as Sk. split; [| eapply sok_le; [exact Sk | exact LX]].
      rewrite (den_ext ge m0 E E2 n0 a (proj1 Sk) X2), <- (den_ext ge m0 E E1 n0 a (proj1 Sk) X). exact D.
Qed.
End LOOP.

Lemma jgroup_PMx : forall E0 n0 gl tle m out ps p, In p ps -> PMx E0 n0 gl tle m out p ->
  exists q, In q (JG ps) /\ PMx E0 n0 gl tle m out q.
Proof. intros. eapply jgroup_PM; eassumption. Qed.

Lemma MM_state : forall E m g, MM E m g ->
  env_ok ge nbase R0 gtab kv m0 gp E /\ Ple nbase (g_nx g)
  /\ (forall r o ch sv, In (r, o, ch, sv) (g_sm g) -> inb nbase R0 g r o ch = true /\ sok nbase (g_nx g) sv)
  /\ (forall f, In f (g_pc g) -> fact_nlt (g_nx g) f /\ fact_holds ge R0 m0 uf E f)
  /\ (forall r, In r (g_loc g) -> Plt r (g_nx g)).
Proof.
  intros E m g (EO & NB & ENT & _ & _ & _ & PC & LOC & _).
  split; [exact EO | split; [exact NB | split; [| split; [exact PC |]]]].
  - intros r o ch sv I. destruct (ENT _ _ _ _ I) as (A & B & _). exact (conj A B).
  - intros r I. destruct (LOC r I) as (_ & B & _). exact B.
Qed.

Lemma jloop_sound : forall h se le g s1 s2 ps E e tle m t tle' m' out,
  jloop h se le g s1 s2 = Some ps -> MM E m g -> env_match E (g_loc g) se e -> TOK E (g_nx g) tle le ->
  exec_stmt function_entry2 ge e tle m (Sloop s1 s2) t tle' m' out ->
  exists p, In p ps /\ PMx E (g_nx g) (g_loc g) tle' m' out p.
Proof.
  intros h se le g s1 s2 ps E e tle m t tle' m' out H M0 EM TM Hx.
  unfold jloop in H. set (ts := filter _ (nodup Pos.eq_dec (temps_set s1 ++ temps_set s2))) in *.
  destruct (jinst h ts le g le g) eqn:J0; [| discriminate H].
  destruct (jforget h ts le g) as [leI gI] eqn:JF.
  destruct (jround se leI gI s1 s2) as [rs |] eqn:JR; [| discriminate H].
  destruct (forallb _ (lbacks rs)) eqn:JB; [| discriminate H]. injection H as <-.
  rewrite forallb_forall in JB.
  destruct (MM_state _ _ _ M0) as (EO & NB & ENT & PC & LC).
  assert (TME : forall id a, le ! id = Some a -> sok nbase (g_nx g) a)
    by (intros id a Ha; destruct (TM id a Ha) as (_ & _ & _ & Sk); exact Sk).
  assert (INST : forall E1 m1 tle1 le1 g1, jinst h ts le g le1 g1 = true -> Ext E E1 (g_nx g) ->
            Ple (g_nx g) (g_nx g1) -> MM E1 m1 g1 -> TOK E1 (g_nx g1) tle1 le1 ->
            exists E2, Ext E E2 (g_nx g) /\ MM E2 m1 gI /\ TOK E2 (g_nx gI) tle1 leI).
  { intros E1 m1 tle1 le1 g1 J X Ln M1 T1.
    pose proof (jinst_sound h ts le g E (fun r o ch sv I => proj2 (ENT r o ch sv I))
                  (fun r o ch sv I => proj1 (ENT r o ch sv I)) NB EO PC LC TME E1 m1 tle1 le1 g1 J X Ln M1 T1) as Q.
    cbv zeta in Q. rewrite JF in Q. cbn [fst snd] in Q. eexists; exact Q. }
  assert (GLI : g_loc gI = g_loc g) by (unfold jforget in JF; injection JF as <- <-; reflexivity).
  assert (NXI : Ple (g_nx g) (g_nx gI)) by (unfold jforget in JF; injection JF as <- <-; apply nxt_le).
  destruct (INST E m tle le g J0 (Ext_refl _ _) (Ple_refl _) M0 TM) as (E2 & X2 & M2 & T2).
  clear J0 M0 TM.
  (* every run of the loop from the forgotten state *)
  assert (KEY : forall s tle m t tle' m' out, exec_stmt function_entry2 ge e tle m s t tle' m' out ->
            s = Sloop s1 s2 ->
            forall E2, Ext E E2 (g_nx g) -> MM E2 m gI -> TOK E2 (g_nx gI) tle leI ->
            exists p, In p (lexits rs) /\ PMx E (g_nx g) (g_loc g) tle' m' out p).
  2: { destruct (KEY _ _ _ _ _ _ _ Hx eq_refl E2 X2 M2 T2) as (p & Ip & Pp). exact (jgroup_PMx _ _ _ _ _ _ _ _ Ip Pp). }
  clear E2 X2 M2 T2 Hx tle m t tle' m' out.
  assert (STEP : forall tle m E2, Ext E E2 (g_nx g) -> MM E2 m gI -> TOK E2 (g_nx gI) tle leI ->
     forall t1 tle1 m1 out1, exec_stmt function_entry2 ge e tle m s1 t1 tle1 m1 out1 ->
     (out_normal_or_continue out1 -> forall t2 tle2 m2 out2, exec_stmt function_entry2 ge e tle1 m1 s2 t2 tle2 m2 out2 ->
        (forall out, out_break_or_return out2 out -> exists p, In p (lexits rs) /\ PMx E (g_nx g) (g_loc g) tle2 m2 out p)
        /\ (out2 = Out_normal -> exists E3, Ext E E3 (g_nx g) /\ MM E3 m2 gI /\ TOK E3 (g_nx gI) tle2 leI))
     /\ (forall out, out_break_or_return out1 out -> exists p, In p (lexits rs) /\ PMx E (g_nx g) (g_loc g) tle1 m1 out p)).
  { intros tle m E2 X2 M2 T2 t1 tle1 m1 out1 H1.
    unfold jround in JR. destruct (SX se leI gI s1) as [ps1 |] eqn:P1; [| discriminate JR].
    assert (EMI : env_match E2 (g_loc gI) se e) by (rewrite GLI; eapply env_match_ext; eassumption).
    destruct (SX_sound _ _ _ _ _ _ _ _ _ _ _ _ _ P1 M2 EMI T2 H1) as ([[sl1 sg1] so1] & I1 & PM1).
    rewrite GLI in PM1. assert (PM1' : PMx E (g_nx g) (g_loc g) tle1 m1 out1 (sl1, sg1, so1)) by (eapply PM_trans; eassumption).
    destruct (oflat_in _ _ _ _ JR I1) as (r1 & F1 & Inc1). cbv beta iota in F1.
    assert (EXIT : forall q, In (inl q) r1 -> In q (lexits rs)).
    { intros q I. unfold lexits. apply in_flat_map. exists (inl q). split; [exact (Inc1 _ I) | left; reflexivity]. }
    destruct PM1' as (E3 & X3 & M3 & T3 & O3 & L3 & G3).
    split.
    - intros HN t2 tle2 m2 out2 H2.
      assert (EM3 : env_match E3 (g_loc sg1) se e) by (rewrite G3; eapply env_match_ext; eassumption).
      assert (Q : exists ps2, SX se sl1 sg1 s2 = Some ps2 /\ r1 = flat_map (fun q : spath => let '(sl2, sg2, o2) := q in
                          match o2 with
                          | SOnormal => [inr q] | SObreak => [inl (sl2, sg2, SOnormal)]
                          | SOreturn _ => [inl q] | SOcontinue => nil end) ps2).
      { inversion HN; subst; destruct so1; cbn in O3; try contradiction; cbv beta iota in F1;
          destruct (SX se sl1 sg1 s2) as [ps2 |]; try discriminate F1; injection F1 as <-; eauto. }
      destruct Q as (ps2 & P2 & Er).
      destruct (SX_sound _ _ _ _ _ _ _ _ _ _ _ _ _ P2 M3 EM3 T3 H2) as ([[sl2 sg2] so2] & I2 & PM2).
      rewrite G3 in PM2. assert (PM2' : PMx E (g_nx g) (g_loc g) tle2 m2 out2 (sl2, sg2, so2)) by (eapply PM_trans; eassumption).
      destruct PM2' as (E4 & X4 & M4 & T4 & O4 & L4 & G4).
      split.
      + intros out HB. inversion HB; subst.
        * destruct so2; cbn in O4; try contradiction.
          exists (sl2, sg2, SOnormal). split.
          -- apply EXIT. apply in_flat_map. exists (sl2, sg2, SObreak). split; [exact I2 | left; reflexivity].
          -- exists E4. cbn. auto 10.
        * destruct so2 as [ | | | ov2]; cbn in O4; try (destruct ov as [[? ?] |]; cbn in O4; contradiction).
          exists (sl2, sg2, SOreturn ov2). split.
          -- apply EXIT. apply in_flat_map. exists (sl2, sg2, SOreturn ov2). split; [exact I2 | left; reflexivity].
          -- exists E4. auto 10.
      + intros ->. destruct so2; cbn in O4; try contradiction.
        assert (IB : In (sl2, sg2, SOnormal) (lbacks rs)).
        { unfold lbacks. apply in_flat_map. exists (inr (sl2, sg2, SOnormal)). split; [| left; reflexivity].
          apply Inc1. subst r1. apply in_flat_map. exists (sl2, sg2, SOnormal). split; [exact I2 | left; reflexivity]. }
        specialize (JB _ IB). cbv beta iota in JB. exact (INST _ _ _ _ _ JB X4 L4 M4 T4).
    - intros out HB. inversion HB; subst.
      + destruct so1; cbn in O3; try contradiction. cbv beta iota in F1. injection F1 as <-.
        exists (sl1, sg1, SOnormal). split; [apply EXIT; left; reflexivity |]. exists E3. cbn. auto 10.
      + destruct so1 as [ | | | ov1]; cbn in O3; try (destruct ov as [[? ?] |]; cbn in O3; contradiction).
        cbv beta iota in F1. injection F1 as <-.
        exists (sl1, sg1, SOreturn ov1). split; [apply EXIT; left; reflexivity |]. exists E3. auto 10. }
  induction 1; intros Es E2 X2 M2 T2; try discriminate Es; injection Es as -> ->.
  - destruct (STEP _ _ _ X2 M2 T2 _ _ _ _ H) as (_ & B). exact (B _ H0).
  - destruct (STEP _ _ _ X2 M2 T2 _ _ _ _ H) as (A & _). destruct (A H0 _ _ _ _ H1) as (B & _). exact (B _ H2).
  - destruct (STEP _ _ _ X2 M2 T2 _ _ _ _ H) as (A & _). destruct (A H0 _ _ _ _ H1) as (_ & B).
    destruct (B eq_refl) as (E3 & X3 & M3 & T3). exact (IHexec_stmt3 EM STEP eq_refl E3 X3 M3 T3).
Qed.

(* a trimmed path still describes the outcome *)
Lemma trim_PMx : forall ks U E0 n0 gl tle m out le g o, (forall r, In r (g_cl g) -> In r U) ->
  PMx E0 n0 gl tle m out (le, g, o) -> PMx E0 n0 gl tle m out (trim ks U (le, g, o)).
Proof.
  intros ks U E0 n0 gl tle m out le g o HU (E & X & (EO & NB & ENT & FR & R) & T & O & Ln & G).
  exists E. split; [exact X |]. cbn [g_nx g_loc]. split; [| split; [| auto]].
  - unfold MMg; cbn [g_nx g_loc g_sm g_pc g_cl].
    split; [exact EO | split; [exact NB | split; [| split; [| exact R]]]].
    + intros r a ch sv I. destruct (ENT r a ch sv I) as (IB & S). split; [| exact S].
      rewrite <- IB. apply inb_loc. reflexivity.
    + intros b z ch Hb D C. apply FR; [exact Hb | exact D |]. intros r I. exact (C r (HU r I)).
  - intros id a H. exact (T id a (restr_in _ _ _ _ H)).
Qed.

Lemma cins_in : forall k p acc, exists kl, In kl (cins k p acc) /\ In p (snd kl).
Proof.
  induction acc as [| (k', l) r (kl & I & P)]; cbn [cins].
  - exists (k, [p]). split; left; reflexivity.
  - destruct (list_eq_dec fact_eq k k').
    + exists (k', l ++ [p]). split; [left; reflexivity |]. apply in_or_app. right. left. reflexivity.
    + exists kl. split; [right; exact I | exact P].
Qed.
Lemma cins_keep : forall k p q acc kl, In kl acc -> In q (snd kl) ->
  exists kl', In kl' (cins k p acc) /\ In q (snd kl').
Proof.
  induction acc as [| (k', l) r IH]; intros kl I P; [destruct I |]. cbn [cins].
  destruct (list_eq_dec fact_eq k k').
  - destruct I as [<- | I].
    + exists (k', l ++ [p]). split; [left; reflexivity |]. apply in_or_app. left. exact P.
    + exists kl. split; [right; exact I | exact P].
  - destruct I as [<- | I].
    + exists (k', l). split; [left; reflexivity | exact P].
    + destruct (IH kl I P) as (kl' & I' & P'). exists kl'. split; [right; exact I' | exact P'].
Qed.
Lemma classes_in : forall ps p, In p ps -> exists kl, In kl (classes ps) /\ In p (snd kl).
Proof.
  induction ps as [| q ps IH]; intros p I; [destruct I |]. unfold classes in *. cbn [fold_right].
  destruct I as [-> | I]; [apply cins_in |].
  destruct (IH p I) as (kl & A & B). exact (cins_keep _ _ _ _ _ A B).
Qed.

Lemma JGT_PMx : forall ks E0 n0 gl tle m out ps p, In p ps -> PMx E0 n0 gl tle m out p ->
  exists q, In q (JGT ks ps) /\ PMx E0 n0 gl tle m out q.
Proof.
  intros ks E0 n0 gl tle m out ps [[le g] o] I H.
  destruct (classes_in _ _ (in_map (trim ks (cl_all ps)) _ _ I)) as (kl & A & B).
  assert (T : PMx E0 n0 gl tle m out (trim ks (cl_all ps) (le, g, o))).
  2: { destruct (jgroup_PMx _ _ _ _ _ _ _ _ B T) as (q & Q1 & Q2). exists q. split; [| exact Q2].
       unfold JGT. apply in_flat_map. exists kl. split; assumption. }
  refine (trim_PMx _ _ _ _ _ _ _ _ _ _ _ _ H).
  intros r Ir. unfold cl_all. apply nodup_In. apply in_flat_map. exists (le, g, o). split; assumption.
Qed.

Theorem jx_sound : forall s K se le g ps E e tle m t tle' m' out,
  jx s K se le g = Some ps -> MM E m g -> env_match E (g_loc g) se e -> TOK E (g_nx g) tle le ->
  exec_stmt function_entry2 ge e tle m s t tle' m' out ->
  exists p, In p ps /\ PMx E (g_nx g) (g_loc g) tle' m' out p.
Proof.
  induction s; intros K se le g ps E e' tle m t0 tle' m' out Hs M0 EM TM Hx; cbn [jx] in Hs;
    try (eapply SX_sound; eassumption).
  - (* Ssequence *)
    set (K1 := nodup Pos.eq_dec (uses s2 ++ K)) in *.
    destruct (jx s1 K1 se le g) as [ps1 |] eqn:P1; [| discriminate Hs].
    destruct (oflat _ (JGT K1 (filter is_norm ps1))) as [ps2 |] eqn:P2; [| discriminate Hs]. injection Hs as <-.
    inversion Hx; subst.
    + match goal with H1 : exec_stmt _ _ _ _ _ s1 _ _ _ Out_normal, H2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
        rename H1 into X1; rename H2 into X2 end.
      destruct (IHs1 _ _ _ _ _ _ _ _ _ _ _ _ _ P1 M0 EM TM X1) as (p1 & I1 & PM1).
      assert (N1 : In p1 (filter is_norm ps1)).
      { apply filter_In. split; [exact I1 |]. destruct p1 as [[a b] c]. destruct PM1 as (E9 & _ & _ & _ & O & _).
        destruct c; cbn in O; try contradiction; reflexivity. }
      destruct (JGT_PMx K1 _ _ _ _ _ _ _ _ N1 PM1) as ([[sl1 sg1] so1] & I1' & (E1 & Y1 & M1 & T1 & O1 & L1 & G1)).
      destruct (oflat_in _ _ _ _ P2 I1') as (r & F & Inc). cbv beta iota in F.
      assert (EM1 : env_match E1 (g_loc sg1) se e').
      { rewrite G1. eapply env_match_ext; [exact EM | exact Y1 |]. exact (proj2 (proj2 (proj2 (proj2 (MM_state _ _ _ M0))))). }
      destruct (IHs2 _ _ _ _ _ _ _ _ _ _ _ _ _ F M1 EM1 T1 X2) as (p2 & I2 & PM2).
      exists p2. split; [apply in_or_app; right; exact (Inc _ I2) |].
      rewrite G1 in PM2. eapply PM_trans; eassumption.
    + match goal with H1 : exec_stmt _ _ _ _ _ s1 _ _ _ ?o, HN : ?o <> Out_normal |- _ =>
        destruct (IHs1 _ _ _ _ _ _ _ _ _ _ _ _ _ P1 M0 EM TM H1) as (p1 & I1 & PM1); rename HN into HN0 end.
      exists p1. split; [| exact PM1]. apply in_or_app; left. apply filter_In. split; [exact I1 |].
      destruct p1 as [[a b] c]. destruct PM1 as (E9 & _ & _ & _ & O & _).
      destruct c; try reflexivity. destruct out as [ | | | [[? ?] |]]; cbn in O; try contradiction; congruence.
  - (* Sifthenelse *)
    destruct (sx_expr ge nbase R0 gtab kv se le g e) as [c |] eqn:Ec; [| discriminate Hs].
    inversion Hx; subst.
    match goal with HE : eval_expr _ _ _ _ e _, HB : bool_val _ _ _ = Some _,
        HX : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
        rename HE into HE0; rename HB into HB0; rename HX into HX0 end.
    assert (Dc : DEN E c = Some v1 /\ sok nbase (g_nx g) c) by (eapply sx_expr_sound; eassumption).
    destruct Dc as (Dc & Sc).
    destruct (decide (g_pc g) c (typeof e)) as [b' |] eqn:Dd.
    + assert (b' = b) by (eapply decide_sound; eassumption). subst b'.
      destruct b; [eapply IHs1 | eapply IHs2]; eassumption.
    + destruct (loc_ptr nbase c) eqn:LP; [discriminate Hs |].
      destruct (jx s1 K se le (add_fact g (Fbool c (typeof e) true))) as [p1 |] eqn:P1; [| discriminate Hs].
      destruct (jx s2 K se le (add_fact g (Fbool c (typeof e) false))) as [p2 |] eqn:P2; [| discriminate Hs].
      injection Hs as <-.
      assert (FF : fact_nlt (g_nx g) (Fbool c (typeof e) b) /\ fact_holds ge R0 m0 uf E (Fbool c (typeof e) b))
        by (eapply split_fact_sound; eassumption).
      destruct FF as (FN & FH).
      assert (MMb : MM E m (add_fact g (Fbool c (typeof e) b))) by (eapply MMg_add_fact; eassumption).
      destruct b.
      * destruct (IHs1 _ _ _ _ _ _ _ _ _ _ _ _ _ P1 MMb EM TM HX0) as (p & Hin & R).
        exists p. split; [apply in_or_app; left; exact Hin | exact R].
      * destruct (IHs2 _ _ _ _ _ _ _ _ _ _ _ _ _ P2 MMb EM TM HX0) as (p & Hin & R).
        exists p. split; [apply in_or_app; right; exact Hin | exact R].
  - (* Sloop *)
    destruct jh as [h |]; [eapply jloop_sound; eassumption | eapply SX_sound; eassumption].
Qed.

Theorem jx_call_sound : forall g fd args cps E m vargs t m' vres,
  jx_call g fd args = Some cps -> MM E m g ->
  Forall2 (fun a v => DEN E a = Some v /\ sok nbase (g_nx g) a) args vargs ->
  eval_funcall function_entry2 ge m fd vargs t m' vres ->
  exists c, In c cps /\ CMx E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros g fd args cps E m vargs t m' vres Hc MM0 FA Hx.
  destruct fd as [f |]; cbn [jx_call] in Hc; [| discriminate Hc].
  destruct (list_norepet_dec _ _); [| discriminate Hc].
  destruct (list_norepet_dec _ _); [| discriminate Hc].
  destruct (list_disjoint_dec _ _ _); [| discriminate Hc].
  destruct (salloc (fn_vars f) (PTree.empty _) g) as [se g1] eqn:Sa.
  destruct (sbind (fn_params f) args (sundef (fn_temps f))) as [le |] eqn:Eb; [| discriminate Hc].
  destruct (jx (fn_body f) nil se le g1) as [ps |] eqn:Ep; [| discriminate Hc].
  inversion Hx; subst.
  match goal with
  | HE : function_entry2 _ _ _ _ _ _ _, HB : exec_stmt _ _ _ _ _ _ _ _ _ _,
    HR : outcome_result_value _ _ _ _, HF : Mem.free_list _ _ = Some _ |- _ =>
    inversion HE as [N1 N2 N3 HA HBd]; subst;
    rename HB into HB0; rename HR into HR0; rename HF into HF0
  end.
  assert (EM0 : env_match E (g_loc g) (PTree.empty _) empty_env)
    by (intros id; rewrite !PTree.gempty; exact I).
  edestruct salloc_sound as (E1 & newl & X1 & MM1 & EM1 & L1 & G1 & NW & SE);
    [ | | | exact Sa | exact HA | exact MM0 | exact EM0 | ]; try eassumption.
  match type of HBd with _ = Some ?tl =>
    assert (TM1 : TOK E1 (g_nx g1) tl le)
      by (eapply sbind_ok; [ eapply Forall2_den_ext; eauto | apply sundef_ok | exact Eb | exact HBd ]) end.
  destruct (jx_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ep MM1 EM1 TM1 HB0)
    as ([[le' g2] so] & Hin & (E2 & X2 & MM2 & TM2 & O & L2 & G2)).
  destruct (omap_in _ _ _ _ Hc Hin) as (y & Fy & Iy). cbv beta iota in Fy.
  destruct (sresult nbase so (fn_return f)) as [r |] eqn:Sr; [| discriminate Fy]. injection Fy as <-.
  assert (Q : DEN E2 r = Some vres /\ sok nbase (g_nx g2) r) by (eapply sresult_sound; eassumption).
  destruct Q as (Dr & Srk).
  exists (sfree nbase (g_loc g) g2, r). split; [exact Iy |].
  exists E2. split; [eapply Ext_trans; [exact X1 | exact X2 | exact L1] |].
  split; [| split; [exact Dr | split; [exact Srk | split; [eapply Ple_trans; eauto | reflexivity]]]].
  eapply sfree_sound; [exact gp_old | exact MM2 | | exact HF0 |].
  + rewrite G2, G1. intros x Ix. apply in_or_app. right. exact Ix.
  + intros b lo hi Ib. destruct (blocks_of_env_in _ _ _ _ _ Ib) as (id & ty & Eid).
    specialize (EM1 id). rewrite Eid in EM1.
    destruct (se ! id) as [[r0 ty0] |] eqn:Sid; [| contradiction].
    destruct EM1 as (-> & _ & Ir0). exists r0.
    destruct (SE id r0 ty0 Sid) as [Hn | Hn]; [rewrite PTree.gempty in Hn; discriminate |].
    pose proof (proj2 (proj2 (proj2 (proj2 (MM_state _ _ _ MM0))))) as LC0.
    pose proof (proj2 (proj2 (proj2 (proj2 (MM_state _ _ _ MM1))))) as LC1.
    split; [rewrite G2; exact Ir0 | split].
    * intro Ig. pose proof (LC0 _ Ig). pose proof (NW r0 Hn). unfold Plt, Ple in *. lia.
    * destruct (X2 r0 (LC1 _ Ir0)) as (B & _). auto.
Qed.
End JX.
