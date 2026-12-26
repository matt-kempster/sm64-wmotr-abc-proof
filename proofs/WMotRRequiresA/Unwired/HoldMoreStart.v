(* ======================================================================= *)
(* HoldMoreStart.v -- HoldMore.more at the real start (LidStart's four       *)
(* states): the start and after one real frame, with the cannon locked and   *)
(* with it unlocked in the save file.  Checked by running the code (vm).    *)
(* more_b asks the entry's walls to miss in all four, more than `more`.      *)
(* ======================================================================= *)
From Coq Require Import ZArith Bool.
From compcert Require Import Coqlib Globalenvs Memory Ctypes Clight.
From SM64.Proofs Require Import Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import TerrainRun AudioBoot.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidStart HoldMore.
Module LS := LidStart.
Module HM := HoldMore.

Definition more4 (ge : genv) (m : mem) : bool :=
  HM.more_b ge m
  && match LS.frame ge m with Some m4 => HM.more_b ge m4 | None => false end
  && match LS.unlock ge m with
     | Some mu => HM.more_b ge mu && match LS.frame ge mu with Some m4 => HM.more_b ge m4 | None => false end
     | None => false end.

Local Opaque FUEL.
Lemma more_start_of : LS.withm ge12 ast12 false more4 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ LS.frame (lp_ge lp) m = Some m4
    /\ LS.unlock (lp_ge lp) m = Some mu /\ LS.frame (lp_ge lp) mu = Some mu4
    /\ HM.more (lp_ge lp) m /\ HM.more (lp_ge lp) m4 /\ HM.more (lp_ge lp) mu /\ HM.more (lp_ge lp) mu4.
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp). unfold LS.withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (aud_wit (globalenv lp) m0) as [m|]; [ | discriminate W ]. unfold more4 in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2].
  destruct (LS.frame (globalenv lp) m) as [m4|] eqn:Ef; [ | discriminate W2 ].
  destruct (LS.unlock (globalenv lp) m) as [mu|] eqn:Eu; [ | discriminate W3 ].
  apply andb_prop in W3 as [W3 W4]. destruct (LS.frame (globalenv lp) mu) as [mu4|] eqn:Ef4; [ | discriminate W4 ].
  exists m, m4, mu, mu4. repeat (split; [ first [ reflexivity | assumption | apply HM.more_ok; assumption ] | ]).
  apply HM.more_ok; assumption.
Qed.
Local Transparent FUEL.
Lemma more4_true : LS.withm ge12 ast12 false more4 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem more_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ LS.frame (lp_ge lp) m = Some m4
    /\ LS.unlock (lp_ge lp) m = Some mu /\ LS.frame (lp_ge lp) mu = Some mu4
    /\ HM.more (lp_ge lp) m /\ HM.more (lp_ge lp) m4 /\ HM.more (lp_ge lp) mu /\ HM.more (lp_ge lp) mu4.
Proof. exact (more_start_of more4_true). Qed.
