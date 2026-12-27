(* ======================================================================= *)
(* MpiStay.v -- mario_process_interactions while Mario is intangible (bit    *)
(* 0x1000 of his action): no handler runs, and STAY holds.                   *)
(*   mpi_stay    from MpiGate.mpi_foot.  Premises: MpiGate.mpi_row's          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
From SM64.Generated Require mario level_update object_list_processor interaction camera audio_external.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame Taint.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal MpiBreak MpiWall MpiSplit.
From SM64.Proofs.WMotRRequiresA Require InteractFoot CollWalk ObjLoop RegRange AnimKeep FloorList GeoCalls SurfXf SurfVerts SndXc LsContract MarioFoot.
From SM64.Proofs Require MarioModel.AudioBodies.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls.
From SM64.Proofs.WMotRRequiresA Require Import FrFoot MpiGate.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module IFF := InteractFoot.
Module GCC := GeoCalls.
Module SX := SurfXf.

Section MS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables bm pb : block.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hglob : forall gid bg ch d v m m', In gid mpi_globs -> Genv.find_symbol ge gid = Some bg ->
  MWF m -> Mem.store ch m bg d v = Some m' -> MWF m'.
Notation V0 := (Vptr bm Ptrofs.zero).
Notation xs := (exec_stmt function_entry2 ge empty_env).
Notation K2 := (kr lp bm c2 mgl).

Notation RR := (MpiGate.RR lp bm).

(* ---- STAY from the region ---- *)
Lemma rr_stay : forall m m' oo, (forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b) ->
  Mem.load Mint32 m bm 136 = Some (Vptr pb oo) -> RR m m' -> STAY ge bm m m' /\ Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR.
Proof.
  intros m m' oo Vb Lo (F & La).
  assert (NG : forall id b, existsb (Pos.eqb id) mgl = false -> Genv.find_symbol ge id = Some b -> ~ LsContract.gblk ge mgl b).
  { intros id b E S (x & I & X). pose proof (Genv.genv_vars_inj _ _ _ S X) as Eq. subst x.
    assert (T : existsb (Pos.eqb id) mgl = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  assert (GL : forall id b, existsb (Pos.eqb id) (level_update._gMarioStates :: mgl) = false -> Genv.find_symbol ge id = Some b ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b E S ch z. cbn [existsb] in E. apply orb_false_iff in E as (E1 & E2). apply (SX.fr_load _ _ _ _ _ _ F (Vb _ _ S)).
    intros i _ [(-> & _) | K]; [ | exact (NG _ _ E2 S K) ]. rewrite (Genv.genv_vars_inj _ _ _ S Hbm), Pos.eqb_refl in E1. discriminate E1. }
  assert (EO : existsb (Pos.eqb object_list_processor._gObjectPool) (level_update._gMarioStates :: mgl) = false) by (vm_compute; reflexivity).
  pose proof (GL _ _ EO Hpb) as SO. clear EO.
  assert (EB : existsb (Pos.eqb level_update._gMarioStates) mgl = false) by (vm_compute; reflexivity).
  assert (BM : forall ch z, forallb (fun p => (z + size_chunk ch <=? fst p) || (fst p + snd p <=? z)) c2 = true -> Mem.load ch m' bm z = Mem.load ch m bm z).
  { intros ch z O. apply (SX.fr_load _ _ _ _ _ _ F (Vb _ _ Hbm)). intros i Hi [(_ & d & s0 & I & R) | K]; [ | exact (NG _ _ EB Hbm K) ].
    rewrite forallb_forall in O. specialize (O _ I). cbn [fst snd] in O. apply orb_true_iff in O as [O | O]; apply Z.leb_le in O; lia. }
  split; [ | apply BM; reflexivity ]. split.
  - intros z ch I. unfold bm_cells in I. cbn [In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | []]]]]]]]; injection I as <- <-; first [ exact La | apply BM; reflexivity ].
  - intros id b ch z I S. apply (GL id b); [ | exact S ]. unfold stay_ids in I. destruct I as [<- | [<- | []]]; vm_compute; reflexivity.
  - intros pool mo d L _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
  - intros pool mo k L _ _. rewrite Lo in L. injection L as <- <-. exact (SO _ _).
Qed.
End MS.

Theorem mpi_stay : forall lp (H12 : linked12 lp) bm (MWF : mem -> Prop),
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  (forall m v, mem_ok_lp bm MWF m -> gms_val lp v m -> marg_ok bm [v]) ->
  (forall mm mm' ch (delta : Z) vv, MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm') ->
  int_leaves lp bm MWF ->
  forall v m t m' vr c, mem_ok_lp bm MWF m -> fworld lp bm m -> gms_val lp v m -> mpi_in bm m -> FR bm m -> read_cells bm m c ->
  Int.eq (Int.and (c_action c) (Int.repr 4096)) Int.zero = false ->
  eval_funcall function_entry2 (lp_ge lp) m (Internal INT.f_mario_process_interactions) [v] t m' vr ->
  STAY (lp_ge lp) bm m m' /\ Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR.
Proof.
  intros lp H12 bm MWF Hbm Hgms Hwin (Lg & _) v m t m' vr c Hok FW Hgv HIn HF Hc Ha H.
  pose proof (Hgms m v Hok Hgv) as Hmarg.
  destruct (mpi_arg lp H12 m v t m' vr H) as (b1 & o1 & ->). destruct Hmarg as [-> ->].
  assert (exists d, ffw_facts (lp_ge lp) bm m d) as (d & F) by (destruct FW as (_ & _ & _ & _ & (_ & X & _) & _); exact X).
  pose proof (ff_Spool _ _ _ _ F) as Hpb. pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo.
  assert (HW : W lp bm MWF c m m)
    by (split; [exact Hok | split; [exact FW | split; [exact HIn | split; [exact HF | exists c; split; [exact Hc | exact (conj (rt_refl _ _ _) (MarioFoot.MFt_refl _ _ _))]]]]]).
  pose proof (mpi_foot lp H12 bm (fw_bo d) MWF Hbm Hpb Hwin Lg c m m t m' vr (c_action c) HW (proj1 Hc) Ha H) as R.
  apply (rr_stay lp bm (fw_bo d) Hbm Hpb m m' (fw_oo d)); [ | exact Lo | exact R ].
  intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (w_gn lp bm m FW)).
Qed.
