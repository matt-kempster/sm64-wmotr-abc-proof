(* ======================================================================= *)
(* DrawNode.v (unwired, docs/drawing-plan.md step 7) -- what a callback's    *)
(* base pointers name, in the terms of m0, the memory the drawing starts from *)
(* HOLE: DrawCall.NodeOk is not proved from this yet (drawing-plan section 6). *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario_misc object_helpers behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawCall.
From SM64.Proofs.WMotRRequiresA Require DrawCbWalk DrawCb.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* the loads that give a base: a typed global, next, gBodyStates's entry, objNode *)
Definition lk_ok (l : CW.lsrc * memory_chunk * CW.ccl) : bool :=
  match l with
  | (CW.LG g, Mint32, CW.CP j 0) => existsb (fun p => Pos.eqb g (fst p) && (snd p =? match j with 2%nat => 24 | 3%nat => 302 | _ => 0 end)) G_TG
  | (CW.LF i d, Mint32, CW.CP j 0) => match i, j with 0%nat, 1%nat | 1%nat, 1%nat => d =? 8 | 4%nat, 5%nat => d =? 152 | 3%nat, 2%nat => d =? 28 | _, _ => false end
  | (_, _, CW.CP _ _) => false
  | _ => true
  end.
Lemma LK_ok : forallb (fun c => forallb lk_ok (CB_.b_LK c)) CB_.ALL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma GB_ok : forallb (fun c => forallb (fun p => Pos.eqb (fst p) mario_misc._gMarioStates && Nat.eqb (snd p) 4) (CB_.b_GB c)) CB_.ALL = true.
Proof. vm_compute. reflexivity. Qed.

Section NODE.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Hypothesis HG : Graph lp G_WG G_PG G_CB m0 SR ND.

  (* the siblings behind a node *)
  Inductive Sib (nb : block) (no : ptrofs) : block -> ptrofs -> Prop :=
    | sib_1 : forall b o, Mem.load Mint32 m0 nb (at_ no 8) = Some (Vptr b o) -> Sib nb no b o
    | sib_s : forall b o b' o', Sib nb no b o -> Mem.load Mint32 m0 b (at_ o 8) = Some (Vptr b' o') -> Sib nb no b' o'.
  Definition Bs (nb : block) (no : ptrofs) (j : nat) (b : block) (o : ptrofs) : Prop :=
    match j with
    | 0%nat => b = nb /\ o = no
    | 1%nat => Sib nb no b o
    | 2%nat => ND b o /\ tagv m0 b o 24
    | 3%nat => ND b o /\ tagv m0 b o 302
    | 4%nat => Genv.find_symbol ge mario_misc._gMarioStates = Some b /\ o = Ptrofs.zero
    | 5%nat => exists bM, Genv.find_symbol ge mario_misc._gMarioStates = Some bM /\ Mem.load Mint32 m0 bM 152 = Some (Vptr b o)
    | _ => False
    end.
  (* marioBodyState as at the start of the drawing *)
  Definition BodK (m : mem) : Prop := forall bM, Genv.find_symbol ge mario_misc._gMarioStates = Some bM -> Mem.load Mint32 m bM 152 = Mem.load Mint32 m0 bM 152.

  Lemma next_nd : forall b o b' o', ND b o -> Mem.load Mint32 m0 b (at_ o 8) = Some (Vptr b' o') -> ND b' o'.
  Proof.
    intros b o b' o' N L. destruct (g_next _ _ _ _ _ _ _ HG _ _ 8 _ N (or_introl eq_refl) L) as [ X | (b1 & o1 & X & N1) ]; [ discriminate X | injection X as <- <-; exact N1 ].
  Qed.
  Lemma sib_nd : forall nb no b o, ND nb no -> Sib nb no b o -> ND b o.
  Proof. intros nb no b o N S. induction S as [ b o L | b o b' o' _ IH L ]; [ exact (next_nd _ _ _ _ N L) | exact (next_nd _ _ _ _ IH L) ]. Qed.
  Lemma next_ld : forall m b o v, Mem.unchanged_on (Lk m0 ND) m0 m -> ND b o -> Mem.load Mint32 m b (at_ o 8) = Some v -> Mem.load Mint32 m0 b (at_ o 8) = Some v.
  Proof.
    intros m b o v U N L. assert (X : forall i, at_ o 8 <= i < at_ o 8 + 4 -> Lk m0 ND b i).
    { intros i Hi. exists o, 8, 4. split; [ exact N | split; [ left; right; left; reflexivity | exact Hi ] ]. }
    rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact X ].
    apply (g_lk _ _ _ _ _ _ _ HG b (at_ o 8)). left. apply X. lia.
  Qed.

  Theorem reach_bs : forall c m nb no, In c CB_.ALL -> ND nb no -> Mem.unchanged_on (Lk m0 ND) m0 m -> HD m0 ND m -> TgV lp m0 ND m -> BodK m ->
    forall j b o, CB_.reach lp c m nb no j b o -> Bs nb no j b o.
  Proof.
    intros c m nb no Ic N U (H1 & _) T Kb j b o X.
    pose proof LK_ok as A. rewrite forallb_forall in A. specialize (A _ Ic). cbv beta in A. rewrite forallb_forall in A.
    pose proof GB_ok as G. rewrite forallb_forall in G. specialize (G _ Ic). cbv beta in G. rewrite forallb_forall in G.
    induction X as [ | g j b I S | g j b b' o' I S L | i d j b o b' o' I _ IH L ].
    - split; reflexivity.
    - specialize (G _ I). cbn [fst snd] in G. apply andb_prop in G as (G1 & G2). apply Pos.eqb_eq in G1. apply Nat.eqb_eq in G2. subst g j. split; [ exact S | reflexivity ].
    - specialize (A _ I). cbn [lk_ok] in A. apply existsb_exists in A as ((g' & z) & Ig & A). cbn [fst snd] in A. apply andb_prop in A as (A1 & A2).
      apply Pos.eqb_eq in A1. apply Z.eqb_eq in A2. subst g' z. rewrite Ptrofs.unsigned_zero in L.
      destruct (T _ _ _ _ Ig S L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | ]. injection Y as <- <-.
      destruct j as [ | [ | [ | [ | j ] ] ] ]; cbn [G_TG In] in Ig; try (destruct Ig as [ Y | [ Y | [] ] ]; discriminate Y); exact Y1.
    - specialize (A _ I). cbn [lk_ok] in A. change (Ptrofs.unsigned (CW.plus o d)) with (at_ o d) in L.
      destruct i as [ | [ | [ | [ | [ | i ] ] ] ] ]; destruct j as [ | [ | [ | [ | [ | [ | j ] ] ] ] ] ]; try discriminate A; apply Z.eqb_eq in A; subst d; cbn [Bs] in IH |- *.
      + destruct IH as (-> & ->). apply sib_1. exact (next_ld _ _ _ _ U N L).
      + eapply sib_s; [ exact IH | ]. exact (next_ld _ _ _ _ U (sib_nd _ _ _ _ N IH) L).
      + destruct IH as (Nb & Tb). destruct (H1 _ _ _ Nb Tb L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | injection Y as <- <-; exact Y1 ].
      + destruct IH as (S & ->). exists b. split; [ exact S | ]. rewrite <- (Kb _ S). exact L.
  Qed.
End NODE.
