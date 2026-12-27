(* ======================================================================= *)
(* BuddyStart.v -- BuddyPlace.bplace and BuddyEnv.buddy_env (what his update *)
(* asks beside clause H and the spine) at the real start: before the first   *)
(* frame (the buddy fresh), after it (settled), and the same two with the    *)
(* cannon already unlocked in the save file.  Same memories and same method  *)
(* as LidStart.  Also ObjLists.lists_ok (which scripts each ring holds).     *)
(* The floor under Mario's entry point (etop) has its own file, EntryStart.  *)
(* Checked by running the code (vm).                                         *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Memory Globalenvs AST Ctypes Clight.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Proofs.WMotRRequiresA.Unwired Require TabsStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidStart BuddyPlace BuddyGeo BuddyEnv ObjLists.
Local Open Scope Z_scope.

Definition bchk (n : nat) (ge : genv) (m : mem) : bool := bplace_b n ge m && env_b ge m && lists_b ge m.
Definition bhere (ge : genv) (m : mem) : Prop := bplace ge m /\ (etop ge m -> buddy_env ge m) /\ lists_ok ge m.
Lemma bchk_ok : forall n ge m, bchk n ge m = true -> bhere ge m.
Proof.
  intros n ge m H. apply andb_prop in H as (H & C). apply andb_prop in H as (A & B).
  exact (conj (bplace_b_ok _ _ _ A) (conj (env_ok _ _ B) (lists_b_ok _ _ C))).
Qed.
Definition bstart_b (ge : genv) (m : mem) : bool :=
  bchk 2 ge m
  && match frame ge m with Some m4 => bchk 2 ge m4 | None => false end
  && match unlock ge m with
     | Some mu => bchk 2 ge mu && match frame ge mu with Some m4 => bchk 0 ge m4 | None => false end
     | None => false end.

Definition bfacts (ge : genv) (m m4 mu mu4 : mem) : Prop :=
  bhere ge m /\ frame ge m = Some m4 /\ (BootRun.world_ok ge -> TabsStart.frame_to ge m m4) /\ bhere ge m4
  /\ unlock ge m = Some mu /\ bhere ge mu /\ frame ge mu = Some mu4 /\ (BootRun.world_ok ge -> TabsStart.frame_to ge mu mu4) /\ bhere ge mu4.

Local Opaque FUEL.
Lemma bstart_of : withm ge12 ast12 false bstart_b = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ bfacts (lp_ge lp) m m4 mu mu4.
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp) in *. unfold withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ]. unfold bstart_b, frame in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2].
  destruct (TS.frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W2 ].
  destruct (TS.frame_end_real (globalenv lp) m m4 Ef) as (_ & E2).
  destruct (unlock (globalenv lp) m) as [mu|] eqn:Eu; [ | discriminate W3 ]. apply andb_prop in W3 as [W3 W4].
  destruct (TS.frame_end _ _ mu) as [mu4|] eqn:Ef4; [ | discriminate W4 ].
  destruct (TS.frame_end_real (globalenv lp) mu mu4 Ef4) as (_ & E4).
  exists m, m4, mu, mu4. split; [ reflexivity | ]. unfold bfacts.
  (* each check by name: a search would compare checks of different memories *)
  split; [ exact (bchk_ok _ _ _ W1) | split; [ exact Ef | split; [ exact E2 | split; [ exact (bchk_ok _ _ _ W2) | ] ] ] ].
  split; [ exact Eu | split; [ exact (bchk_ok _ _ _ W3) | split; [ exact Ef4 | split; [ exact E4 | exact (bchk_ok _ _ _ W4) ] ] ] ].
Qed.
Local Transparent FUEL.
Lemma bstart_b_true : withm ge12 ast12 false bstart_b = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem buddy_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ bfacts (lp_ge lp) m m4 mu mu4.
Proof. exact (bstart_of bstart_b_true). Qed.
