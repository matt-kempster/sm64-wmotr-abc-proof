(* ===================================================================== *)
(* SurfSqrt (GOAL 2): in every linked program a call to sqrtf returns the  *)
(* rounded root, from FpuValue.sqrtf_value: the resolved function is the   *)
(* external "sqrtf" at the signature float(float).                         *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia String.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require math_util.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked AGates CensusV2 RestSurface MWFReal SpawnInit MathGeomBodies
  MathGeomGated SurfaceBodies OutParamSurface LocalVarsSurface FloorsSurface
  MathBodies BullyBodies LinkedTwelve.
From SM64.Proofs Require MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require Unwired.SurfNy.
Import ListNotations.

Definition sq_decl : bool :=
  match (prog_defmap math_util.prog) ! math_util._sqrtf with
  | Some (Gfun (External (EF_external n sg) _ _ _)) => String.eqb n "sqrtf" && (if signature_eq sg sqrtf_sig then true else false)
  | _ => false end.
Lemma sq_decl_ok : sq_decl = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sqrtf_fd : forall lp b fd, linked12 lp -> Genv.find_symbol (globalenv lp) math_util._sqrtf = Some b ->
  Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fd ->
  exists targs tres cc, fd = External (EF_external "sqrtf" sqrtf_sig) targs tres cc.
Proof.
  intros lp b fd Hlink Hs Hf. pose proof (linked12_LO_math lp Hlink) as LOq.
  assert (D : exists targs tres cc, (prog_defmap math_util.prog) ! math_util._sqrtf = Some (Gfun (External (EF_external "sqrtf" sqrtf_sig) targs tres cc))).
  { pose proof sq_decl_ok as D. unfold sq_decl in D.
    destruct ((prog_defmap math_util.prog) ! math_util._sqrtf) as [[[f | ef ta tr cc] | v]|]; try discriminate D.
    destruct ef; try discriminate D. apply andb_prop in D as (D1 & D2). apply String.eqb_eq in D1. subst name.
    destruct (signature_eq sg sqrtf_sig) as [-> | ]; [ | discriminate D2 ]. do 3 eexists. reflexivity. }
  destruct D as (targs & tres & cc & Hdm).
  assert (Hdm' : (prog_defmap lp) ! math_util._sqrtf = Some (Gfun fd)).
  { apply resolves_defmap. exists b. split; assumption. }
  Local Transparent Linker_program.
  unfold linkorder, Linker_program, linkorder_program in LOq. destruct LOq as [LOast _].
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hdm) as (gd' & Hgd' & Hlo).
  change (prog_defmap (program_of_program lp)) with (prog_defmap lp) in Hgd'.
  rewrite Hdm' in Hgd'. injection Hgd' as <-. inv Hlo.
  match goal with H : linkorder _ _ |- _ => inv H end.
  - do 3 eexists. reflexivity.
  - exfalso. pose proof MtxfBody.sqrtf_ni as Hall. unfold MtxfBody.no_internal_all12 in Hall. rewrite forallb_forall in Hall.
    assert (Hid : mem_id math_util._sqrtf [math_util._sqrtf] = true) by (vm_compute; reflexivity).
    destruct (link_chain_internal_origin _ _ _ _ _ Hlink Hdm') as [Hbase | (q' & Hq & Hqdm)].
    + exact (no_internal_ids_correct _ _ _ _ (Hall _ (or_introl eq_refl)) Hid Hbase).
    + exact (no_internal_ids_correct _ _ _ _ (Hall _ (or_intror Hq)) Hid Hqdm).
Qed.

Theorem sqrtf_val : forall lp, linked12 lp -> sqrtf_value -> forall b fd x m t v m', sqrt_in x = true ->
  Genv.find_symbol (globalenv lp) math_util._sqrtf = Some b -> Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 (globalenv lp) m fd [Vsingle x] t m' v -> v = Vsingle (Float32.sqrt x).
Proof.
  intros lp H12 SV b fd x m t v m' I Hs Hf Hev. destruct (sqrtf_fd lp b fd H12 Hs Hf) as (targs & tres & cc & ->).
  inv Hev. match goal with He : external_call _ _ _ _ _ _ _ |- _ => exact (SurfNy.sqrtf_must SV _ _ _ _ _ _ I He) end.
Qed.
