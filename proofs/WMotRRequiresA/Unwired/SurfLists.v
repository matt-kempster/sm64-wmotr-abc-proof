(* ===================================================================== *)
(* SurfLists (GOAL 2): the partition lists under an insertion            *)
(* (2026-12-25).  nl m hd ns ss : from the head hd the list visits the    *)
(* node offsets ns and holds the surfaces ss, ending in NULL: ObjWorld's  *)
(* swalk with its nodes named.  A list has no repeated node, so at most   *)
(* NP_CAP nodes, so swalk's fuel is never what decides                    *)
(* (nl_sfuel).  nl_insert: linking a FRESH node behind any node keeps     *)
(* every list, wherever it runs through that node.                        *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs Require Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module CM := SM64.Proofs.Interp.CMem.

Section NL.
Variable P : block.
Variables no : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Hypothesis Hno : N0 + 56000 <= 4294967295.

Lemma in_np_iff : forall z, OW.in_np no z = true <-> exists k, 0 <= k < 7000 /\ z = N0 + 8 * k.
Proof.
  intros z. unfold OW.in_np, OW.in_slot. change OW.NP_SPAN with 56000. change OW.SNODE_SZ with 8.
  change Ptrofs.max_unsigned with 4294967295. split.
  - intros H. apply andb_prop in H as (H & D). apply andb_prop in H as (H & C). apply andb_prop in H as (A & B).
    apply Z.leb_le in A, D. apply Z.ltb_lt in B. apply Z.eqb_eq in C.
    pose proof (Z_div_mod_eq_full (z - N0) 8) as E. rewrite C in E. exists ((z - N0) / 8). lia.
  - intros (k & K & ->). replace (N0 + 8 * k - N0) with (k * 8) by lia. rewrite Z_mod_mult.
    apply andb_true_intro. split; [ apply andb_true_intro; split; [ apply andb_true_intro; split | reflexivity ] | ];
      [ apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le ]; lia.
Qed.

Inductive nl (m : mem) : val -> list Z -> list val -> Prop :=
| nl_nil : nl m (Vint Int.zero) [] []
| nl_cons : forall o ns s ss nx, OW.in_np no (Ptrofs.unsigned o) = true ->
    Mem.load Mint32 m P (Ptrofs.unsigned o + 4) = Some s -> Mem.load Mint32 m P (Ptrofs.unsigned o) = Some nx ->
    nl m nx ns ss -> nl m (Vptr P o) (Ptrofs.unsigned o :: ns) (s :: ss).

Lemma nl_np : forall m v ns ss, nl m v ns ss -> forall z, In z ns -> OW.in_np no z = true.
Proof. intros m v ns ss H. induction H; intros z I; [ destruct I | destruct I as [<- | I]; auto ]. Qed.
Lemma nl_len_eq : forall m v ns ss, nl m v ns ss -> length ns = length ss.
Proof. intros m v ns ss H. induction H; cbn [length]; congruence. Qed.

Lemma nl_det : forall m v ns ss, nl m v ns ss -> forall ns' ss', nl m v ns' ss' -> ns' = ns /\ ss' = ss.
Proof.
  intros m v ns ss H. induction H as [| o ns s ss nx N A B C IH]; intros ns' ss' K; inversion K; subst; [ split; reflexivity | ].
  match goal with X : Mem.load Mint32 m P (Ptrofs.unsigned o) = Some ?y |- _ => assert (y = nx) by congruence; subst y end.
  destruct (IH _ _ ltac:(eassumption)) as (-> & ->).
  match goal with X : Mem.load Mint32 m P (Ptrofs.unsigned o + 4) = Some ?y |- _ => assert (y = s) by congruence; subst y end.
  split; reflexivity.
Qed.

Lemma nl_sub : forall m v ns ss, nl m v ns ss -> forall z, In z ns ->
  exists o ns2 ss2, Ptrofs.unsigned o = z /\ nl m (Vptr P o) ns2 ss2 /\ (length ns2 <= length ns)%nat /\ incl ns2 ns.
Proof.
  intros m v ns ss H. induction H as [| o ns s ss nx N A B C IH]; intros z I; [ destruct I | ].
  destruct I as [<- | I].
  - exists o, (Ptrofs.unsigned o :: ns), (s :: ss). split; [ reflexivity | split; [ | split; [ lia | apply incl_refl ] ] ]. econstructor; eassumption.
  - destruct (IH z I) as (o2 & n2 & s2 & E & K & Le & Ic). exists o2, n2, s2. cbn [length].
    split; [ exact E | split; [ exact K | split; [ lia | intros y Iy; right; exact (Ic y Iy) ] ] ].
Qed.

Lemma ptr_eq : forall o1 o2, Ptrofs.unsigned o1 = Ptrofs.unsigned o2 -> o1 = o2.
Proof. intros o1 o2 H. rewrite <- (Ptrofs.repr_unsigned o1), <- (Ptrofs.repr_unsigned o2), H. reflexivity. Qed.

Lemma nl_nodup : forall m v ns ss, nl m v ns ss -> NoDup ns.
Proof.
  intros m v ns ss H. induction H as [| o ns s ss nx N A B C IH]; constructor; [ | exact IH ].
  intros I. destruct (nl_sub _ _ _ _ C _ I) as (o2 & n2 & s2 & E & K & Le & _). apply ptr_eq in E. subst o2.
  destruct (nl_det _ _ _ _ (nl_cons m o ns s ss nx N A B C) _ _ K) as (-> & _). cbn [length] in Le. lia.
Qed.

Lemma nl_len : forall m v ns ss, nl m v ns ss -> Z.of_nat (length ns) <= 7000.
Proof.
  intros m v ns ss H. pose proof (nl_nodup _ _ _ _ H) as D. pose proof (nl_np _ _ _ _ H) as I.
  assert (D2 : NoDup (map (fun z => (z - N0) / 8) ns)).
  { clear H. induction D as [| z ns Nz D IH]; cbn [map]; constructor; [ | apply IH; intros; apply I; right; assumption ].
    intros J. apply in_map_iff in J as (y & E & Iy). apply Nz.
    destruct (proj1 (in_np_iff _) (I z (or_introl eq_refl))) as (k1 & _ & E1).
    destruct (proj1 (in_np_iff _) (I y (or_intror Iy))) as (k2 & _ & E2).
    replace (y - N0) with (k2 * 8) in E by lia. replace (z - N0) with (k1 * 8) in E by lia.
    rewrite !Z_div_mult in E by lia. replace z with y by lia. exact Iy. }
  rewrite <- (map_length (fun z => (z - N0) / 8) ns).
  remember (Z.to_nat 7000) as M eqn:EM.
  assert (EM' : Z.of_nat M = 7000) by (rewrite EM; apply Z2Nat.id; discriminate). clear EM.
  assert (L7 : length (map Z.of_nat (seq 0 M)) = M) by (rewrite map_length, seq_length; reflexivity).
  rewrite <- EM', <- L7. apply inj_le. apply NoDup_incl_length; [ exact D2 | ].
  intros x J. apply in_map_iff in J as (z & <- & Iz). destruct (proj1 (in_np_iff _) (I z Iz)) as (k & K & ->).
  replace (N0 + 8 * k - N0) with (k * 8) by lia. rewrite Z_div_mult by lia.
  apply in_map_iff. exists (Z.to_nat k). split; [ apply Z2Nat.id; lia | apply in_seq; split; [ apply Nat.le_0_l | cbn [Nat.add]; lia ] ].
Qed.

Lemma uadd : forall o, OW.in_np no (Ptrofs.unsigned o) = true ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)) = Ptrofs.unsigned o + 4
  /\ Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)) = Ptrofs.unsigned o.
Proof.
  intros o N. destruct (proj1 (in_np_iff _) N) as (k & K & E). unfold FloorList.SN_SURF, FloorList.SN_NEXT.
  rewrite !OW.uadd_small by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.

Lemma swalk_nl : forall m f v l, OW.swalk P no m f v = Some l -> exists ns, nl m v ns l.
Proof.
  intros m f. induction f as [| f IH]; intros v l H; [ discriminate H | ]. cbn [OW.swalk] in H.
  destruct v as [ | i | | | | b o ]; try discriminate H.
  - destruct (Int.eq i Int.zero) eqn:E; [ | discriminate H ]. injection H as <-.
    apply Int.same_if_eq in E. subst i. exists []. constructor.
  - destruct (Pos.eqb b P) eqn:Eb; [ | discriminate H ]. apply Pos.eqb_eq in Eb. subst b. cbn [andb] in H.
    destruct (OW.in_np no (Ptrofs.unsigned o)) eqn:N; [ | discriminate H ].
    destruct (uadd o N) as (U1 & U2). rewrite U1, U2, !CM.load_eq in H.
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned o + 4)) as [s|] eqn:L1; [ | discriminate H ].
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned o)) as [nx|] eqn:L2; [ | discriminate H ].
    destruct (OW.swalk P no m f nx) as [l'|] eqn:W; [ | discriminate H ]. cbn in H. injection H as <-.
    destruct (IH _ _ W) as (ns & K). exists (Ptrofs.unsigned o :: ns). econstructor; eassumption.
Qed.
Lemma nl_swalk : forall m v ns l, nl m v ns l -> forall f, (length ns < f)%nat -> OW.swalk P no m f v = Some l.
Proof.
  intros m v ns l H. induction H as [| o ns s ss nx N A B C IH]; intros f Hf; (destruct f as [| f]; [ exfalso; inversion Hf | ]); cbn [OW.swalk].
  - reflexivity.
  - rewrite Pos.eqb_refl, N. cbn [andb]. destruct (uadd o N) as (U1 & U2). rewrite U1, U2, !CM.load_eq, A, B.
    rewrite (IH f) by (cbn [length] in Hf; lia). reflexivity.
Qed.
Lemma nl_sfuel : forall m v ns l, nl m v ns l -> OW.swalk P no m OW.SFUEL v = Some l.
Proof.
  intros m v ns l H. apply (nl_swalk _ _ _ _ H). pose proof (nl_len _ _ _ _ H) as K.
  assert (Z.of_nat OW.SFUEL = 8000) by (vm_compute; reflexivity). apply Nat2Z.inj_lt. lia.
Qed.

Lemma nl_ext : forall m m' v ns ss, nl m v ns ss ->
  (forall z, In z ns -> Mem.load Mint32 m' P z = Mem.load Mint32 m P z /\ Mem.load Mint32 m' P (z + 4) = Mem.load Mint32 m P (z + 4)) ->
  nl m' v ns ss.
Proof.
  intros m m' v ns ss H. induction H as [| o ns s ss nx N A B C IH]; intros K; [ constructor | ].
  destruct (K _ (or_introl eq_refl)) as (K1 & K2). econstructor; [ exact N | rewrite K2; exact A | rewrite K1; exact B | ].
  apply IH. intros z I. exact (K z (or_intror I)).
Qed.

(* link the fresh node n (surface s) behind the node p *)
Lemma nl_insert : forall m m' v ns ss, nl m v ns ss -> forall n s p q,
  OW.in_np no n = true -> ~ In n ns ->
  (forall z, In z ns -> Mem.load Mint32 m' P (z + 4) = Mem.load Mint32 m P (z + 4)) ->
  (forall z, In z ns -> z <> p -> Mem.load Mint32 m' P z = Mem.load Mint32 m P z) ->
  (In p ns -> Mem.load Mint32 m P p = Some q /\ Mem.load Mint32 m' P p = Some (Vptr P (Ptrofs.repr n))) ->
  Mem.load Mint32 m' P n = Some q -> Mem.load Mint32 m' P (n + 4) = Some s ->
  exists ns' ss', nl m' v ns' ss' /\ (forall z, In z ns' -> In z ns \/ z = n) /\ (forall x, In x ss' -> In x ss \/ x = s)
    /\ incl ns ns' /\ incl ss ss'.
Proof.
  intros m m' v ns ss H n s p q Nn. pose proof (nl_nodup _ _ _ _ H) as D.
  induction H as [| o ns s0 ss nx N A B C IH]; intros F K4 K0 Kp Ln Ls.
  { exists [], []. split; [ constructor | ]. split; [ auto | split; [ auto | split; intros x [] ] ]. }
  inversion D as [| ? ? D1 D2]; subst.
  assert (Un : Ptrofs.unsigned (Ptrofs.repr n) = n).
  { destruct (proj1 (in_np_iff _) Nn) as (k & K & E). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295.
    pose proof (Ptrofs.unsigned_range no). lia. }
  destruct (Z.eq_dec (Ptrofs.unsigned o) p) as [Ep | Np].
  - destruct (Kp (or_introl Ep)) as (Kq & Kn). rewrite Ep in *.
    assert (nx = q) by congruence. subst nx.
    assert (T : nl m' q ns ss).
    { apply (nl_ext m); [ exact C | ]. intros z I. split; [ apply K0 | apply K4 ]; try (right; exact I). intros ->. exact (D1 I). }
    exists (p :: n :: ns), (s0 :: s :: ss). split.
    + rewrite <- Ep. econstructor; [ rewrite Ep; exact N | rewrite Ep, K4 by (left; reflexivity); exact A | rewrite Ep; exact Kn | ].
      rewrite <- Un at 2. econstructor; rewrite ?Un; eassumption.
    + split; [ intros z [<- | [<- | I]]; [ left; left; reflexivity | right; reflexivity | left; right; exact I ] | ].
      split; [ intros z [<- | [<- | I]]; [ left; left; reflexivity | right; reflexivity | left; right; exact I ] | ].
      split; intros z [<- | I]; [ left; reflexivity | right; right; exact I | left; reflexivity | right; right; exact I ].
  - destruct (IH D2 (fun I => F (or_intror I)) (fun z I => K4 z (or_intror I)) (fun z I => K0 z (or_intror I)) (fun I => Kp (or_intror I)) Ln Ls)
      as (ns' & ss' & T & I1 & I2 & I3 & I4).
    exists (Ptrofs.unsigned o :: ns'), (s0 :: ss'). split.
    + econstructor; [ exact N | rewrite K4 by (left; reflexivity); exact A | rewrite K0 by (first [ left; reflexivity | exact Np ]); exact B | exact T ].
    + split; [ intros z [<- | I]; [ left; left; reflexivity | destruct (I1 z I); [ left; right; assumption | right; assumption ] ] | ].
      split; [ intros z [<- | I]; [ left; left; reflexivity | destruct (I2 z I); [ left; right; assumption | right; assumption ] ] | ].
      split; intros z [<- | I]; [ left; reflexivity | right; exact (I3 z I) | left; reflexivity | right; exact (I4 z I) ].
Qed.
End NL.
