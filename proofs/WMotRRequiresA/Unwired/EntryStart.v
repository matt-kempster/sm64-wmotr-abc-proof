(* ======================================================================= *)
(* EntryStart.v -- BuddyGeo.etop (the first floor under Mario's entry point  *)
(* (-67, -16) is at 1669) at the four real memories of BuddyStart, and so    *)
(* all of BuddyEnv.buddy_env there.                                         *)
(* Checked by running the code (vm).                                        *)
(* ======================================================================= *)
From Coq Require Import ZArith Bool.
From compcert Require Import Coqlib Globalenvs Memory Ctypes Clight.
From SM64.Proofs Require Import Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import TerrainRun AudioBoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidStart BuddyGeo BuddyPlace BuddyEnv ObjLists BuddyStart.
Module LS := LidStart.
Module BG := BuddyGeo.
Module BS := BuddyStart.

Definition etop4 (ge : genv) (m : mem) : bool :=
  BG.etop_b ge m
  && match LS.frame ge m with Some m4 => BG.etop_b ge m4 | None => false end
  && match LS.unlock ge m with
     | Some mu => BG.etop_b ge mu && match LS.frame ge mu with Some m4 => BG.etop_b ge m4 | None => false end
     | None => false end.
Definition all_at (ge : genv) (m : mem) : Prop := BuddyPlace.bplace ge m /\ BuddyEnv.buddy_env ge m /\ ObjLists.lists_ok ge m.
Lemma all_of : forall ge m, BS.bhere ge m -> BG.etop_b ge m = true -> all_at ge m.
Proof. intros ge m (A & B & C) E. exact (conj A (conj (B (BG.etop_b_ok _ _ E)) C)). Qed.

Local Opaque FUEL.
Lemma entry_start_of : LS.withm ge12 ast12 false etop4 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ BS.bfacts (lp_ge lp) m m4 mu mu4
    /\ all_at (lp_ge lp) m /\ all_at (lp_ge lp) m4 /\ all_at (lp_ge lp) mu /\ all_at (lp_ge lp) mu4.
Proof.
  intros W lp H12 m0 Hinit. destruct (BS.buddy_start lp H12 m0 Hinit) as (m & m4 & mu & mu4 & Ea & Fa).
  exists m, m4, mu, mu4. split; [ exact Ea | split; [ exact Fa | ] ]. destruct Fa as (H1 & Ef & _ & H2 & Eu & H3 & Ef4 & _ & H4).
  change (lp_ge lp) with (globalenv lp) in *. unfold LS.withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W. rewrite Ea in W. unfold etop4 in W. rewrite Ef, Eu, Ef4 in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2]. apply andb_prop in W3 as [W3 W4].
  exact (conj (all_of _ _ H1 W1) (conj (all_of _ _ H2 W2) (conj (all_of _ _ H3 W3) (all_of _ _ H4 W4)))).
Qed.
Local Transparent FUEL.
Lemma etop4_true : LS.withm ge12 ast12 false etop4 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem entry_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ BS.bfacts (lp_ge lp) m m4 mu mu4
    /\ all_at (lp_ge lp) m /\ all_at (lp_ge lp) m4 /\ all_at (lp_ge lp) mu /\ all_at (lp_ge lp) mu4.
Proof. exact (entry_start_of etop4_true). Qed.
