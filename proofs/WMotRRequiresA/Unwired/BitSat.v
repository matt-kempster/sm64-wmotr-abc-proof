(* BitSat.v -- `sat': add to a symbolic state the fact Fbits (value, mask) for every written cell whose value is a clean term with constants or-ed on. *)
(* A join (SymExec2.join2, SymJoin) gives a cell that differs on its two paths a new name and keeps a fact only when both paths list it, so *)
(* `p | DUST' joined with `p' forgets that both lack the water bits.  Joining `sat g1' with `sat g2' keeps it.  A join must call `sat': *)
(* a contract cannot, because `if (..) m->particleFlags |= ..' ends in no call. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Ctypes Cop Clight.
From SM64.Proofs Require Import Interp.SymExec2.
Import ListNotations.

Definition i32 (t : type) : bool := match t with Tint I32 _ _ => true | _ => false end.
Definition cz (n k : int) : bool := Int.eq (Int.and n k) Int.zero.
Fixpoint bz (pc : list fact) (k : int) (s : sval) : bool :=
  known_zero pc s k || match s with
  | Sconst (Vint n) => cz n k
  | Sbinop Oor a t1 (Sconst (Vint n)) t2 => i32 t1 && i32 t2 && cz n k && bz pc k a
  | Scast a t1 t2 => i32 t1 && i32 t2 && bz pc k a
  | _ => false end.
Definition sat (ks : list int) (g : gst) : gst :=
  add_facts g (flat_map (fun k => flat_map (fun c : positive * Z * memory_chunk * sval => if bz (g_pc g) k (snd c) then [Fbits (snd c) k] else []) (g_sm g)) ks).

Section S.
Variables (ge : genv) (nbase : positive) (R0 : list (positive * Z)) (gtab : list (ident * positive)) (kv : list (positive * Z * memory_chunk * sval)).
Variables (m0 : mem) (uf : positive -> list (option val) -> Prop) (gp : meminj).
Lemma cz_t : forall n k, cz n k = true -> Int.and n k = Int.zero.
Proof. intros n k H. unfold cz in H. pose proof (Int.eq_spec (Int.and n k) Int.zero) as S. rewrite H in S. exact S. Qed.
Lemma or32 : forall t1 t2 i n, i32 t1 = true -> i32 t2 = true -> sem_binary_operation ge Oor (Vint i) t1 (Vint n) t2 m0 = Some (Vint (Int.or i n)).
Proof.
  intros t1 t2 i n H1 H2. destruct t1 as [ | [ | | | ] s1 a1 | | | | | | | ]; try discriminate H1. destruct t2 as [ | [ | | | ] s2 a2 | | | | | | | ]; try discriminate H2.
  destruct s1, s2; reflexivity.
Qed.
Lemma cast32 : forall t1 t2 i, i32 t1 = true -> i32 t2 = true -> sem_cast (Vint i) t1 t2 m0 = Some (Vint i).
Proof.
  intros t1 t2 i H1 H2. destruct t1 as [ | [ | | | ] s1 a1 | | | | | | | ]; try discriminate H1. destruct t2 as [ | [ | | | ] s2 a2 | | | | | | | ]; try discriminate H2.
  reflexivity.
Qed.
Lemma bz_sound : forall E pc k, (forall f, In f pc -> fact_holds ge R0 m0 uf E f) -> forall s, bz pc k s = true ->
  exists i, den ge m0 E s = Some (Vint i) /\ Int.and i k = Int.zero.
Proof.
  intros E pc k PC. induction s; intros H; cbn [bz] in H; apply orb_true_iff in H as [ H | H ]; try discriminate H; try exact (known_zero_sound ge R0 m0 uf E _ _ _ H PC).
  - destruct v; try discriminate H. exists i. split; [ reflexivity | exact (cz_t _ _ H) ].
  - destruct op; try discriminate H. destruct s2 as [ [ | n | | | | ] | | | | | | | | | ]; try discriminate H.
    apply andb_true_iff in H as (H & Ha). apply andb_true_iff in H as (H & Hn). apply andb_true_iff in H as (H1 & H2).
    destruct (IHs1 Ha) as (i & D & A). exists (Int.or i n). split; [ cbn [den]; rewrite D; exact (or32 _ _ _ _ H1 H2) | ].
    rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut k i), (Int.and_commut k n), A, (cz_t _ _ Hn). apply Int.or_idem.
  - apply andb_true_iff in H as (H & Ha). apply andb_true_iff in H as (H1 & H2).
    destruct (IHs Ha) as (i & D & A). exists i. split; [ cbn [den]; rewrite D; exact (cast32 _ _ _ H1 H2) | exact A ].
Qed.
Theorem sat_MMg : forall ks E m g, MMg ge nbase R0 gtab kv m0 uf gp E m g -> MMg ge nbase R0 gtab kv m0 uf gp E m (sat ks g).
Proof.
  intros ks E m g MM. apply MMg_add_facts; [ exact MM | ]. intros f I. pose proof MM as (_ & _ & ENT & _ & _ & _ & PC & _).
  apply in_flat_map in I as (k & _ & I). apply in_flat_map in I as ((((r & o) & ch) & sv) & Ic & I). cbn [snd] in I.
  destruct (bz (g_pc g) k sv) eqn:B; [ | destruct I ]. destruct I as [ <- | [] ]. split.
  - exact (proj1 (proj1 (proj2 (ENT r o ch sv Ic)))).
  - exact (bz_sound E _ k (fun f I => proj2 (PC f I)) sv B).
Qed.
End S.
