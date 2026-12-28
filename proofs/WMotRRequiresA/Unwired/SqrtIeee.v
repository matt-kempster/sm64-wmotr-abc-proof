(* ======================================================================= *)
(* SqrtIeee.v -- the value clause of sqrtf with +infinity and NaN (TRUST    *)
(* 3.5; user-approved 2026-12-27).                                          *)
(*   sqrtf_ieee   on FpuValue.sqrt_in the rounded root; on +infinity,       *)
(*                +infinity; on a NaN, some NaN (which one is not said).    *)
(*                It implies FpuValue.sqrtf_value, which it is to replace   *)
(*                in the capstone's Hsqrtf_val.                             *)
(*   sqrt_call    what a real call of sqrtf returned                        *)
(* On the console a NaN argument traps (osInitialize sets FPCSR_EV) and the *)
(* call does not return: the clause then speaks of a run the console does   *)
(* not have.  Negative and denormal arguments: still no claim.              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From Flocq Require Import Binary.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs Events Clight ClightBigstep.
From SM64.Generated Require math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require SurfSqrt CollWalk.
Import ListNotations.
Local Transparent Float32.sqrt.

Definition nan32 (x : float32) : bool := is_nan 24 128 x.
Definition sqrt_dom (x : float32) : bool :=
  match x with B754_infinity _ _ s => negb s | B754_nan _ _ _ _ _ => true | _ => sqrt_in x end.
Definition sqrt_res (x d : float32) : Prop := if nan32 x then nan32 d = true else d = Float32.sqrt x.
Definition sqrtf_ieee : Prop := forall (ge : Senv.t) x m, sqrt_dom x = true ->
  exists d, sqrt_res x d /\ external_functions_sem "sqrtf" sqrtf_sig ge [Vsingle x] m E0 (Vsingle d) m.
Lemma sqrtf_ieee_value : sqrtf_ieee -> sqrtf_value.
Proof.
  intros H ge x m I. destruct (H ge x m) as (d & R & E); [ destruct x; try discriminate I; exact I | ].
  unfold sqrt_res in R. destruct x; try discriminate I; cbn [nan32 is_nan] in R; subst d; exact E.
Qed.
Lemma ieee_must : sqrtf_ieee -> forall (ge : Senv.t) x m t v m', sqrt_dom x = true ->
  external_functions_sem "sqrtf" sqrtf_sig ge [Vsingle x] m t v m' -> exists d, sqrt_res x d /\ v = Vsingle d.
Proof.
  intros SV ge x m t v m' I H. destruct (SV ge x m I) as (d & R & K). exists d. split; [ exact R | ].
  destruct (ec_determ (external_functions_properties "sqrtf" sqrtf_sig) _ _ _ _ _ _ _ _ _ H K) as (M & D).
  inversion M. subst t. exact (proj1 (D eq_refl)).
Qed.
(* what the call of sqrtf returned, on the arguments the clause speaks of *)
Definition root_of (x d : float32) : Prop := sqrt_dom x = true -> sqrt_res x d.
Theorem sqrt_call : forall lp, linked12 lp -> sqrtf_ieee -> forall x d, CollWalk.sq_call (globalenv lp) x d -> root_of x d.
Proof.
  intros lp H12 SV x d (b & fd & t & m1 & m2 & Hs & Hf & Hev) I.
  destruct (SurfSqrt.sqrtf_fd lp b fd H12 Hs Hf) as (targs & tres & cc & ->).
  inversion Hev; subst. match goal with He : external_call _ _ _ _ _ _ _ |- _ => destruct (ieee_must SV _ _ _ _ _ _ I He) as (d' & R & E) end.
  injection E as ->. exact R.
Qed.
