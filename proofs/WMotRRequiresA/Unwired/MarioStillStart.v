(* ======================================================================= *)
(* MarioStillStart.v -- MarioStill.mflg (Mario's oFlags) at the real start:  *)
(* before the first frame, after it, and the same two with the cannon        *)
(* already unlocked in the save file.  Same memories and same method as      *)
(* BuddyStart.  Checked by running the code (vm).                            *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory Globalenvs AST Ctypes Clight.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Proofs.WMotRRequiresA.Unwired Require TabsStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidStart MarioStill.
Local Open Scope Z_scope.

Definition bchk (ge : genv) (m : mem) : bool := match Genv.find_symbol ge OLP._gMarioObject with
  | Some g => match CM.load Mint32 m g 0 with Some (Vptr _ o) => mflg_b ge (Ptrofs.unsigned o / OW.OSZ) m | _ => false end | None => false end.
Lemma bchk_ok : forall ge m, bchk ge m = true -> mflg ge m.
Proof.
  intros ge m H. unfold bchk in H. destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|]; [ | discriminate H ].
  destruct (CM.load Mint32 m g 0) as [[ | | | | | b o]|]; try discriminate H. exact (mflg_b_ok _ _ _ H).
Qed.
Definition mstart_b (ge : genv) (m : mem) : bool :=
  bchk ge m
  && match frame ge m with Some m4 => bchk ge m4 | None => false end
  && match unlock ge m with
     | Some mu => bchk ge mu && match frame ge mu with Some m4 => bchk ge m4 | None => false end
     | None => false end.

Definition mfacts (ge : genv) (m m4 mu mu4 : mem) : Prop :=
  mflg ge m /\ (BootRun.world_ok ge -> TabsStart.frame_to ge m m4) /\ mflg ge m4
  /\ unlock ge m = Some mu /\ mflg ge mu /\ (BootRun.world_ok ge -> TabsStart.frame_to ge mu mu4) /\ mflg ge mu4.

Local Opaque FUEL.
Lemma mstart_of : withm ge12 ast12 false mstart_b = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ mfacts (lp_ge lp) m m4 mu mu4.
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp) in *. unfold withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ]. unfold mstart_b, frame in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2].
  destruct (TS.frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W2 ].
  destruct (TS.frame_end_real (globalenv lp) m m4 Ef) as (_ & E2).
  destruct (unlock (globalenv lp) m) as [mu|] eqn:Eu; [ | discriminate W3 ]. apply andb_prop in W3 as [W3 W4].
  destruct (TS.frame_end _ _ mu) as [mu4|] eqn:Ef4; [ | discriminate W4 ].
  destruct (TS.frame_end_real (globalenv lp) mu mu4 Ef4) as (_ & E4).
  exists m, m4, mu, mu4. split; [ reflexivity | ]. unfold mfacts.
  repeat match goal with |- mflg _ _ /\ _ => split; [ eapply bchk_ok; eassumption | ] | |- mflg _ _ => eapply bchk_ok; eassumption | |- _ /\ _ => split; [ assumption | ] end.
Qed.
Local Transparent FUEL.
Lemma mstart_b_true : withm ge12 ast12 false mstart_b = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem mario_still_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ mfacts (lp_ge lp) m m4 mu mu4.
Proof. exact (mstart_of mstart_b_true). Qed.
