(* LidLoop.v -- LidRow.nat_row at bhv_cannon_closed_init and bhv_cannon_closed_loop: the lid stays (a store of its own cells and   *)
(* the sound's) or goes (LidStep.removed).  own_pc, val_row, gone_row are the three open pieces.                                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script obj_behaviors.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjLoop BhvStep ClearKeep StepFree CouPerm HoldTer.
From SM64.Proofs.WMotRRequiresA Require LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidTurn GhostSwap LidNat LidPi LidEnt LidRow.
Local Open Scope Z_scope.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module GS := GhostSwap.

(* ---- a footprint of the native is a footprint between the ghosts ---- *)
Section SW.
Variables (pool bcc : block) (oo : Z).
Hypothesis Ncp : bcc <> pool.
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Notation swap := (GS.swap pool bcc oo).
Theorem sw_fr : forall F P g m m1, Mem.unchanged_on Pfr g m -> BhvStep.nvB P g m -> Mem.unchanged_on (GS.cur pool bcc oo) m m1 -> BhvStep.pback m m1 ->
  Mem.valid_block g pool -> Mem.valid_block g bcc -> fr F m m1 -> fr F g (swap g m1) /\ BhvStep.pback g (swap g m1).
Proof using Ncp.
  intros F P g m m1 U N Uc B V1 V2 (L1 & UF). destruct (GS.swap_ok pool bcc oo Ncp P g m m1 U N Uc B V1 V2) as (_ & _ & U2 & Nx).
  pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L.
  assert (Pb : BhvStep.pback g (swap g m1)).
  { intros b z k p V. rewrite GS.sw_perm, (B b z k p (Plt_Ple_trans _ _ _ V L)). exact (proj1 N b z k p V). }
  split; [ | exact Pb ]. split; [ rewrite Nx; exact (Ple_trans _ _ _ L L1) | ]. constructor.
  - rewrite Nx. exact (Ple_trans _ _ _ L L1).
  - intros b z k p _ V. symmetry. exact (Pb b z k p V).
  - intros b z (V & NF) R. destruct (GS.cur_dec pool bcc oo Ncp b z) as [K | K]; [ exact (Mem.unchanged_on_contents _ _ _ U2 b z K R) | ].
    rewrite (GS.sw_get pool bcc oo Ncp). destruct (GS.cur_dec pool bcc oo Ncp b z) as [K' | _]; [ destruct (K K') | ].
    pose proof (proj2 (GS.pfr_cur pool bcc oo Ncp b z) K) as Q.
    rewrite (Mem.unchanged_on_contents _ _ _ UF b z (conj (Plt_Ple_trans _ _ _ V L) NF) (proj1 (Mem.unchanged_on_perm _ _ _ U b z Cur Readable Q V) R)).
    exact (Mem.unchanged_on_contents _ _ _ U b z Q R).
Qed.
Theorem sw_nv : forall Q P g m m1, Mem.unchanged_on Pfr g m -> BhvStep.nvB P g m -> BhvStep.pback m m1 -> BhvStep.nvC Q m m1 -> BhvStep.nvC Q g (swap g m1).
Proof using Ncp.
  intros Q P g m m1 U (B0 & _) B N b z V R D. change (Mem.perm m1 b z Cur Readable) in R. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L.
  rewrite (GS.sw_get pool bcc oo Ncp) in D |- *. destruct (GS.cur_dec pool bcc oo Ncp b z) as [K | K]; [ destruct (D eq_refl) | ].
  pose proof (proj2 (GS.pfr_cur pool bcc oo Ncp b z) K) as Q1. pose proof (proj1 (B b z Cur Readable (Plt_Ple_trans _ _ _ V L)) R) as Rm. pose proof (proj1 (B0 b z Cur Readable V) Rm) as Rg.
  pose proof (Mem.unchanged_on_contents _ _ _ U b z Q1 Rg) as E. rewrite <- E in D.
  exact (N b z (Plt_Ple_trans _ _ _ V L) R D).
Qed.
End SW.
