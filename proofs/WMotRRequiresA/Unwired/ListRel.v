(* ======================================================================= *)
(* ListRel.v -- what a step does to "which script a ring holds"             *)
(* (ObjLists.lists_ok), as a relation a walk can carry.                      *)
(*   LQ E k0   lists_ok with the running slot k0 left open (E: the rings he  *)
(*             may be in), and the list each spawned script's first word     *)
(*             names (LinkWalk.bset) is its own                              *)
(*   LSR       m to m' keeps LQ, for every script list and every E:          *)
(*             transitive, so any number of spawns is allowed                *)
(*   lsr_keep  a step off the ring links, gMarioObject and the other slots'  *)
(*             script words                                                 *)
(*   lists_nar the box's dead contents are left out by obj_w                *)
(*   lsr_spawn one spawn, pool full (list 12's head goes) or not             *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjMake ObjLoop ObjCreate ObjOrigin ObjRing FullPool BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjLists.
Import ListNotations.
Local Open Scope Z_scope.
Module OL := ObjLists.
Module OLP := object_list_processor.

(* the spawned scripts are calm, name their own list, and it is not Mario's *)
Lemma bset_list : forallb (fun s => match BhvVM.words s with Init_int32 w :: _ => ObjMake.bhv_list w =? ObjCensus.list_of s | _ => false end
  && negb (ObjCensus.list_of s =? 0)) bset = true.
Proof. vm_compute. reflexivity. Qed.
(* eight of them are not live (the box's other contents): a walk says calm ++ bset, obj_w then calm *)
Definition wide : list ident := OL.calm ++ bset.
Lemma bset_wide : incl bset wide.
Proof. intros s I. apply in_or_app. right. exact I. Qed.
Definition nar (lv live wv : list ident) : bool := forallb (fun s => negb (OL.mem_i s live) || OL.mem_i s lv) wv.
Lemma nar_ok : nar OL.calm OW.live_bhvs wide = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nar_in : forall lv live wv s, nar lv live wv = true -> In s wv -> In s live -> In s lv.
Proof.
  intros lv live wv s H I J. pose proof (proj1 (forallb_forall _ _) H s I) as Q. cbv beta in Q. apply OL.mem_i_in in J. rewrite J in Q. cbn [negb orb] in Q.
  apply OL.mem_i_in. exact Q.
Qed.
Section REL.
Variable ge : genv.
Variable k0 : Z.
(* over a list variable: see ObjLists.runs_g *)
Definition LQ (lv : list ident) (E : nat -> Prop) (m : mem) : Prop :=
  exists pool la gmo rs, Genv.find_symbol ge OLP._gObjectPool = Some pool /\ Genv.find_symbol ge OLP._gObjectListArray = Some la
    /\ Genv.find_symbol ge OLP._gMarioObject = Some gmo /\ OW.rings m pool la = Some rs
    /\ (exists k, nth 0 rs [] = [k] /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k))
    /\ (forall L k, In L OL.nt_rings -> In k (nth L rs []) -> (k = k0 -> E L) /\ (k <> k0 -> OL.runs_g lv ge pool m L k))
    /\ (forall s b, In s bset -> Genv.find_symbol ge s = Some b -> exists w, Mem.load Mint32 m b 0 = Some (Vint w) /\ ObjMake.bhv_list w = ObjCensus.list_of s).
(* no step takes a slot off a ring but list 12's head (a spawn in a full pool) *)
Definition RMO (m m' : mem) : Prop := forall pool la rs, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> exists rs', OW.rings m' pool la = Some rs' /\ forall i j, i <> 12%nat -> In j (nth i rs []) -> In j (nth i rs' []).
Definition LSR (m m' : mem) : Prop := (forall lv E, incl bset lv -> LQ lv E m -> LQ lv E m') /\ RMO m m'.
Lemma lsr_refl : forall m, LSR m m.
Proof. intros m. split; [ intros lv E _ H; exact H | intros pool la rs _ _ R; exists rs; auto ]. Qed.
Lemma lsr_trans : forall a b c, LSR a b -> LSR b c -> LSR a c.
Proof.
  intros a b c (A & A') (B & B'). split; [ intros lv E I H; exact (B lv E I (A lv E I H)) | ].
  intros pool la rs S1 S2 R. destruct (A' pool la rs S1 S2 R) as (rs1 & R1 & K1). destruct (B' pool la rs1 S1 S2 R1) as (rs2 & R2 & K2). exists rs2. split; [ exact R2 | intros i j N I; exact (K2 i j N (K1 i j N I)) ].
Qed.

Variables pool la gmo : block.
Hypothesis Hp : Genv.find_symbol ge OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol ge OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol ge OLP._gMarioObject = Some gmo.
Lemma nt_lt : forall L, In L OL.nt_rings -> (L < OW.NLIST)%nat.
Proof. intros L H. unfold OL.nt_rings in H. cbn [In] in H. unfold OW.NLIST. lia. Qed.

Theorem lsr_keep : forall m m',
  (forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs) ->
  (forall g b v, g = OLP._gMarioObject \/ In g bset -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v) ->
  (forall k v, 0 <= k < OW.NSLOT -> k <> k0 -> Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some v -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Some v) ->
  LSR m m'.
Proof.
  intros m m' KR KG KC. split.
  2:{ intros p1 l1 rs S1 S2 R. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. exists rs. split; [ exact (KR rs R) | auto ]. }
  intros lv E _ (p1 & l1 & g1 & rs & S1 & S2 & S3 & R & (km & Ek & Lk) & W & B).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  exists pool, la, g1, rs. do 3 (split; [ assumption | ]). split; [ exact (KR rs R) | split; [ | split ] ].
  - exists km. split; [ exact Ek | exact (KG _ _ _ (or_introl eq_refl) S3 Lk) ].
  - intros L k HL Hk. destruct (W L k HL Hk) as (A1 & A2). split; [ exact A1 | ]. intros N. destruct (A2 N) as (id & b & o & I1 & I2 & I3 & I4).
    exists id, b, o. split; [ exact I1 | split; [ exact I2 | split; [ exact I3 | ] ] ]. apply KC; [ exact (ObjLoop.ring_k _ _ _ _ _ _ R (nt_lt L HL) Hk) | exact N | exact I4 ].
  - intros s b I S. destruct (B s b I S) as (w & Lw & Ew). exists w. split; [ exact (KG _ _ _ (or_intror I) S Lw) | exact Ew ].
Qed.

Lemma of_cmd : forall i bv pv, In (Mint32, OW.O_CMD, ObjCreate.SC bv) (ObjOrigin.origin_facts i bv pv).
Proof. intros i bv pv. unfold ObjOrigin.origin_facts, ObjMake.create_facts. destruct (i =? 12); vm_compute; tauto. Qed.

(* one spawn: rs1 is rs, or rs without list 12's head *)
Theorem lsr_spawn0 : forall m m' rs rs1 k s bs w,
  OW.rings m pool la = Some rs -> (forall i j, In j (nth i rs1 []) -> In j (nth i rs []) /\ j <> k) -> nth 0 rs1 [] = nth 0 rs [] ->
  (forall i, i <> 12%nat -> nth i rs1 [] = nth i rs []) ->
  In s bset -> Genv.find_symbol ge s = Some bs -> Mem.load Mint32 m bs 0 = Some (Vint w) -> 0 <= ObjMake.bhv_list w < 13 -> k <> k0 -> List.length rs1 = OW.NLIST ->
  OW.rings m' pool la = Some (ObjRing.upd rs1 (Z.to_nat (ObjMake.bhv_list w)) (nth (Z.to_nat (ObjMake.bhv_list w)) rs1 [] ++ [k])) ->
  Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bs Ptrofs.zero) ->
  (forall g b v, g = OLP._gMarioObject \/ In g bset -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v) ->
  (forall j v, 0 <= j < OW.NSLOT -> j <> k -> Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some v -> Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_CMD) = Some v) ->
  LSR m m'.
Proof.
  intros m m' rs rs1 k s bs w R Inc E0 Oth Is Sb Lw Wr Nk Len R' Fc KG KC. split.
  2:{ intros p1 l1 rs0 S1 S2 R0. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite R in R0. injection R0 as <-.
    eexists. split; [ exact R' | ]. intros i j N I. rewrite <- (Oth i N) in I. destruct (Nat.eq_dec i (Z.to_nat (ObjMake.bhv_list w))) as [-> | Ne]; [ | rewrite ObjRing.upd_nth_ne by exact Ne; exact I ].
    rewrite ObjRing.upd_nth_eq by (rewrite Len; unfold OW.NLIST; lia). apply in_or_app. left. exact I. }
  intros lv E Ib (p1 & l1 & g1 & rs0 & S1 & S2 & S3 & R0 & (km & Ek & Lk) & W & B).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite R in R0. injection R0 as <-.
  destruct (B s bs Is Sb) as (w1 & Lw1 & Ew). rewrite Lw in Lw1. injection Lw1 as <-.
  pose proof (proj1 (forallb_forall _ _) bset_list s Is) as Q. cbv beta in Q. apply andb_prop in Q as (_ & Q). apply negb_true_iff, Z.eqb_neq in Q. rewrite <- Ew in Q.
  set (n := Z.to_nat (ObjMake.bhv_list w)) in *. assert (En : Z.of_nat n = ObjMake.bhv_list w) by (unfold n; apply Z2Nat.id; lia).
  assert (Hn : (n < List.length rs1)%nat) by (rewrite Len; unfold OW.NLIST; lia).
  exists pool, la, g1. eexists. do 3 (split; [ assumption | ]). split; [ exact R' | split; [ | split ] ].
  - exists km. rewrite ObjRing.upd_nth_ne by lia. split; [ rewrite E0; exact Ek | exact (KG _ _ _ (or_introl eq_refl) S3 Lk) ].
  - assert (Old : forall L j, In L OL.nt_rings -> In j (nth L rs1 []) -> (j = k0 -> E L) /\ (j <> k0 -> OL.runs_g lv ge pool m' L j)).
    { intros L j HL Hj. destruct (Inc L j Hj) as (Hj0 & Njk). destruct (W L j HL Hj0) as (A1 & A2). split; [ exact A1 | ].
      intros N. destruct (A2 N) as (id & b & o & I1 & I2 & I3 & I4). exists id, b, o. split; [ exact I1 | split; [ exact I2 | split; [ exact I3 | ] ] ].
      apply KC; [ exact (ObjLoop.ring_k _ _ _ _ _ _ R (nt_lt L HL) Hj0) | exact Njk | exact I4 ]. }
    intros L j HL Hj. destruct (Nat.eq_dec L n) as [-> | NL]; [ | rewrite ObjRing.upd_nth_ne in Hj by exact NL; exact (Old L j HL Hj) ].
    rewrite ObjRing.upd_nth_eq in Hj by exact Hn. apply in_app_or in Hj as [Hj | [<- | []]]; [ exact (Old n j HL Hj) | ].
    split; [ intros X; destruct (Nk X) | intros _ ]. exists s, bs, Ptrofs.zero. split; [ exact (Ib s Is) | split; [ rewrite En; symmetry; exact Ew | split; [ exact Sb | ] ] ].
    exact Fc.
  - intros s1 b1 I1 Sb1. destruct (B s1 b1 I1 Sb1) as (w1 & Lw1 & Ew1). exists w1. split; [ exact (KG _ _ _ (or_intror I1) Sb1 Lw1) | exact Ew1 ].
Qed.
Theorem lsr_spawn : forall m m' rs rs1 k s bs w pv,
  OW.rings m pool la = Some rs -> (forall i j, In j (nth i rs1 []) -> In j (nth i rs []) /\ j <> k) -> nth 0 rs1 [] = nth 0 rs [] ->
  (forall i, i <> 12%nat -> nth i rs1 [] = nth i rs []) ->
  In s bset -> Genv.find_symbol ge s = Some bs -> Mem.load Mint32 m bs 0 = Some (Vint w) -> 0 <= ObjMake.bhv_list w < 13 -> k <> k0 -> List.length rs1 = OW.NLIST ->
  OW.rings m' pool la = Some (ObjRing.upd rs1 (Z.to_nat (ObjMake.bhv_list w)) (nth (Z.to_nat (ObjMake.bhv_list w)) rs1 [] ++ [k])) ->
  ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k) (ObjOrigin.origin_facts (ObjMake.bhv_list w) (Vptr bs Ptrofs.zero) pv) ->
  (forall g b v, g = OLP._gMarioObject \/ In g bset -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v) ->
  (forall j v, 0 <= j < OW.NSLOT -> j <> k -> Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some v -> Mem.load Mint32 m' pool (j * OW.OSZ + OW.O_CMD) = Some v) ->
  LSR m m'.
Proof.
  intros m m' rs rs1 k s bs w pv R Inc E0 Oth Is Sb Lw Wr Nk Len R' Fc. exact (lsr_spawn0 m m' rs rs1 k s bs w R Inc E0 Oth Is Sb Lw Wr Nk Len R' (Fc _ _ _ (of_cmd _ _ _))).
Qed.
(* the two ends: lists_ok before; after it, the running slot's own script *)
Theorem lq_of : forall lv m L0, OL.lists_g lv ge m -> OW.scr_ok ge m -> (forall L rs, OW.rings m pool la = Some rs -> In k0 (nth L rs []) -> L = L0) ->
  LQ lv (fun L => L = L0) m.
Proof.
  intros lv m L0 (p1 & l1 & g1 & rs & S1 & S2 & S3 & R & M & W) Sc U. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  exists pool, la, g1, rs. do 4 (split; [ assumption | ]). split; [ exact M | split ].
  - intros L k HL Hk. split; [ intros ->; exact (U L rs R Hk) | intros _; exact (W L k HL Hk) ].
  - intros s b I Sb. pose proof (proj1 (forallb_forall _ _) bset_list s I) as Q. cbv beta in Q. apply andb_prop in Q as (Q & _).
    pose proof (proj1 (forallb_forall _ _) bset_ok s I) as E1. cbv beta in E1. apply andb_prop in E1 as [_ E1].
    apply existsb_exists in E1 as (x & Hx & E1). apply Pos.eqb_eq in E1. subst x.
    destruct (BhvVM.words s) as [| d l] eqn:X; [ discriminate Q | ]. destruct d; try discriminate Q.
    destruct (Sc s b 0%nat (Init_int32 i) Sb Hx ltac:(rewrite X; reflexivity)) as (v & Lv & V). cbn [OW.init_val] in V. subst v.
    change (4 * Z.of_nat 0) with 0 in Lv. exists i. split; [ exact Lv | apply Z.eqb_eq; exact Q ].
Qed.
Theorem lq_back : forall lv m L0, LQ lv (fun L => L = L0) m -> OL.runs_g lv ge pool m L0 k0 -> OL.lists_g lv ge m.
Proof.
  intros lv m L0 (p1 & l1 & g1 & rs & S1 & S2 & S3 & R & M & W & _) Rn. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-.
  exists pool, la, g1, rs. do 4 (split; [ assumption | ]). split; [ exact M | ].
  intros L k HL Hk. destruct (W L k HL Hk) as (A1 & A2). destruct (Z.eq_dec k k0) as [-> | N]; [ rewrite (A1 eq_refl); exact Rn | exact (A2 N) ].
Qed.
End REL.
Lemma lists_wide : forall lv wv (ge : genv) m, incl lv wv -> OL.lists_g lv ge m -> OL.lists_g wv ge m.
Proof.
  intros lv wv ge m I (p1 & l1 & g1 & rs & S1 & S2 & S3 & R & M & W). exists p1, l1, g1, rs. do 5 (split; [ assumption | ]).
  intros L k HL Hk. destruct (W L k HL Hk) as (id & b & o & A & B). exists id, b, o. exact (conj (I id A) B).
Qed.
Lemma lists_nar : forall lv live wv (ge : genv) m, nar lv live wv = true ->
  (forall pool la rs k, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k (concat rs) ->
     exists id b o, In id live /\ Genv.find_symbol ge id = Some b /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) ->
  OL.lists_g wv ge m -> OL.lists_g lv ge m.
Proof.
  intros lv live wv ge m N H (p1 & l1 & g1 & rs & S1 & S2 & S3 & R & M & W). exists p1, l1, g1, rs. do 5 (split; [ assumption | ]).
  intros L k HL Hk. destruct (W L k HL Hk) as (id & b & o & A & B & S & Ld).
  destruct (H p1 l1 rs k S1 S2 R (ObjRing.nth_in_concat _ _ _ Hk)) as (id' & b' & o' & A' & S' & Ld'). rewrite Ld in Ld'. injection Ld' as <- _.
  pose proof (Genv.genv_vars_inj ge _ _ S S') as E. subst id'. exists id, b, o. exact (conj (nar_in _ _ _ _ N A A') (conj B (conj S Ld))).
Qed.
