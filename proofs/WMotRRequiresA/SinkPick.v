(* SinkPick.v -- the stand-in script SinkTurn's ghost runs, for each script whose height obj_w pins, with every fact SinkTurn asks of the pair *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjFamily SinkSwap.
From SM64.Generated Require behavior_data.
Import ListNotations.
Module OW := ObjWorld.
Module SF := SinkSwap.SF.
Notation mm := ObjFamily.memi.

Definition pick (S0 : ident) : ident := if Pos.eqb S0 OW.WSPL then behavior_data._bhvMistParticleSpawner else behavior_data._bhvOrangeNumber.
Definition at0 (s : ident) (st : vst) : bool := Pos.eqb (v_s st) s && Nat.eqb (v_i st) 0 && match v_k st with [] => true | _ => false end.
Definition pair_ok (sp nm sk fl l12 pb lv : list ident) (tab : list vst) (S0 s : ident) : bool :=
  forallb negb [mm S0 sp; mm S0 nm; mm s sp; mm s nm; mm s sk; mm s fl]
  && (mm S0 lv && mm s lv) && (Bool.eqb (mm S0 l12) (mm s l12) && Bool.eqb (mm S0 pb) (mm s pb)) && existsb (at0 s) tab.
Lemma nmem : forall s l, mm s l = false -> ~ In s l.
Proof. intros s l E H. apply (proj2 (ObjFamily.memi_in _ _)) in H. rewrite E in H. discriminate H. Qed.
Lemma mem_iff : forall a b l, Bool.eqb (mm a l) (mm b l) = true -> (In a l <-> In b l).
Proof. intros a b l E. apply eqb_prop in E. split; intros H; apply ObjFamily.memi_in in H; apply ObjFamily.memi_in; [ rewrite <- E | rewrite E ]; exact H. Qed.
(* over variable lists: docs/coq-traps.md, computed tables *)
Lemma pair_get : forall sp nm sk fl l12 pb lv tab S0 s, pair_ok sp nm sk fl l12 pb lv tab S0 s = true ->
  (~ In S0 sp /\ ~ In S0 nm) /\ (~ In s sp /\ ~ In s nm) /\ In S0 lv /\ In s lv /\ (In S0 l12 <-> In s l12) /\ (In S0 pb <-> In s pb)
  /\ ~ In s sk /\ ~ In s fl /\ exists st, st = {| v_s := s; v_i := 0%nat; v_k := [] |} /\ In st tab.
Proof.
  intros sp nm sk fl l12 pb lv tab S0 s H. unfold pair_ok in H. cbn [forallb] in H. rewrite !andb_true_iff, !negb_true_iff in H.
  destruct H as [[[A [B1 B2]] [C1 C2]] T]. destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & _).
  repeat (split; [ first [ split; [ apply nmem; assumption | apply nmem; assumption ] | apply nmem; assumption | apply ObjFamily.memi_in; assumption | apply mem_iff; assumption ] | ]).
  apply existsb_exists in T as (st & I & E). exists st. split; [ | exact I ]. unfold at0 in E. rewrite !andb_true_iff in E. destruct E as ((E1 & E2) & E3).
  apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. destruct st as [x i k]. cbn in E1, E2, E3 |- *. subst x i. destruct k; [ reflexivity | discriminate E3 ].
Qed.
Lemma picks_ok : forallb (fun S0 => pair_ok OW.sp_scripts SF.named OW.sink_ids OW.flg_ids ObjCensus.live12 OW.pbc_ids OW.live_bhvs vm_tab S0 (pick S0)) OW.sink_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fb_at : forall (P : ident -> bool) l x, forallb P l = true -> In x l -> P x = true.
Proof. intros P l x H I. exact (proj1 (forallb_forall _ _) H x I). Qed.
Theorem pick_facts : forall S0, In S0 OW.sink_ids -> SF.plain S0 /\ SF.plain (pick S0) /\ In S0 OW.live_bhvs /\ In (pick S0) OW.live_bhvs
  /\ (In S0 ObjCensus.live12 <-> In (pick S0) ObjCensus.live12) /\ (In S0 OW.pbc_ids <-> In (pick S0) OW.pbc_ids)
  /\ ~ In (pick S0) OW.sink_ids /\ ~ In (pick S0) OW.flg_ids /\ exists s, s = {| v_s := pick S0; v_i := 0%nat; v_k := [] |} /\ In s vm_tab.
Proof. intros S0 I. exact (pair_get _ _ _ _ _ _ _ _ _ _ (fb_at _ _ _ picks_ok I)). Qed.
