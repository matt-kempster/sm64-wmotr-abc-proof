(* LidNat.v -- a native's call beside LidTurn's ghost: what is left to show is the invariant and X at GhostSwap.swap g m1.        *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows PostKeep BhvStep ClearKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidTurn GhostSwap.
Local Open Scope Z_scope.
Set Default Timeout 60.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Section S.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables bco pool bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (m0 : mem) (st0 : vst) (X : mem -> Prop).
Hypothesis Hst : (List.length (v_k st0) <= 8)%nat.
Notation oo := (k0 * OW.OSZ).
Notation JT := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 X).
Notation GP := (ObjRows.GP lp bm bc oc0 SafeB pool oo st0 X).
Notation swap := (GhostSwap.swap pool bcc oo).
Lemma ncp : bcc <> pool.
Proof using Hp Hcc. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp Hcc) as Q. vm_compute in Q. discriminate Q. Qed.
Theorem jt_nat : forall m m1, JT m -> Mem.unchanged_on (GhostSwap.cur pool bcc oo) m m1 -> BhvStep.pback m m1 -> BhvStep.cur bco pool oo m1 ->
  (forall g, GP g -> Mem.unchanged_on (BhvStep.Pfr pool oo bcc) g m -> BhvStep.nvB (BhvStep.scr_b lp) g m ->
    Mem.unchanged_on (GhostSwap.cur pool bcc oo) g (swap g m1) -> Mem.unchanged_on (BhvStep.Pfr pool oo bcc) (swap g m1) m1 -> Pobjc (swap g m1) /\ X (swap g m1)) ->
  JT m1.
Proof using Hp Hcc Hst.
  intros m m1 (L & _ & g & HG & U & N) Uc B C K. pose proof HG as (Pg & Vg & Xg).
  assert (V : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  destruct (GhostSwap.swap_ok pool bcc oo ncp _ g m m1 U N Uc B (V _ _ Hp) (V _ _ Hcc)) as (U1 & N1 & U2 & _).
  destruct (K g HG U N U2 U1) as (P1 & X1).
  split; [ exact (Ple_trans _ _ _ L (Mem.unchanged_on_nextblock _ _ _ Uc)) | split; [ exact C | exists (swap g m1) ] ].
  split; [ split; [ exact P1 | split; [ | exact X1 ] ] | exact (conj U1 N1) ].
  refine (PostKeep.vo_un lp pool oo g _ st0 Hst _ Vg). apply (Mem.unchanged_on_implies _ _ _ _ U2).
  intros b z (E & D) _. right. split; [ exact E | lia ].
Qed.
End S.
