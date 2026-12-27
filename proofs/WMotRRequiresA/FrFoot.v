(* ======================================================================= *)
(* FrFoot.v -- a walk of a body that writes listed cells of Mario's state    *)
(* and listed globals: what it may change, as a region (SurfXf.fr).          *)
(*   lc0        the cell m->f or m->arr[k], offsets from mario.prog alone    *)
(*              (FpWalk.lv_cell needs the linked environment: minutes)      *)
(*   kr         the region: the cells, the globals, new blocks               *)
(*   fr_walk    the walk, with a check on calls                              *)
(*   ps_kr, msfv_kr    play_sound, mario_set_forward_vel                     *)
(* Used by MpiGate.                                                         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs Errors.
From SM64.Generated Require mario level_update audio_external.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv MarioModel.RealFrameLinked.
From SM64.Proofs Require MarioModel.AudioBodies MarioModel.CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import FpWalk SurfXf.
From SM64.Proofs.WMotRRequiresA Require FrameSplit LsContract SndXc UmiFoot InteractFoot RenderAnim ObjLoop CollWalk.
From SM64.Proofs.WMotRRequiresA Require ObjPhase.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 20.
Module RA := RenderAnim.
Module IF := InteractFoot.

(* ---- 1. the cell of an lvalue ---- *)
Definition mf0 (g : ident) (a : expr) : option (Z * type) :=
  match a with
  | Efield (Ederef (Etempvar x (Tpointer (Tstruct sid _) _)) (Tstruct sid' _)) f ty =>
      if Pos.eqb x g && Pos.eqb sid sid' then
        match FrameSplit.mario_fo sid f with Some (d, Full) => Some (d, ty) | _ => None end
      else None
  | _ => None end.
Definition lc0 (g : ident) (a : expr) : option (Z * Z) :=
  match a with
  | Efield _ _ ty => match mf0 g a, bv_size ty with Some (d, _), Some s => Some (d, s) | _, _ => None end
  | Ederef (Ebinop Oadd af (Econst_int k (Tint I32 Signed _)) _) ety =>
      match mf0 g af with
      | Some (d, Tarray ety' _ _) => if type_eq ety ety' then if type_eq ety tfloat then Some (d + 4 * Int.signed k, 4) else None else None
      | _ => None end
  | _ => None end.
Definition sto0 (g : ident) (cells : list (Z * Z)) (gl : list ident) (lv _ : expr) : bool :=
  match lc0 g lv with Some c => cell_ok cells c | None => false end || UmiFoot.gvar gl lv.

Lemma fo_co : forall env sid f r, FrameSplit.fo_of env sid f = Some r -> exists co, env ! sid = Some co.
Proof. intros env sid f r E. unfold FrameSplit.fo_of in E. destruct (env ! sid) as [co|]; [ eauto | discriminate E ]. Qed.
Lemma mario_co : forall sid f r, FrameSplit.mario_fo sid f = Some r -> exists co, (prog_comp_env mario.prog) ! sid = Some co.
Proof. intros sid f r E. exact (fo_co (prog_comp_env mario.prog) sid f r E). Qed.
Section FR.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (lp_ge lp).
Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.
Local Opaque FrameSplit.fo_of prog_comp_env.
Lemma mf0_ok : forall g a r, mf0 g a = Some r -> mfield G g a = Some r.
Proof using H12.
  intros g a r H. destruct a; try discriminate H. destruct a; try discriminate H. destruct a; try discriminate H.
  destruct t1; try discriminate H. destruct t1; try discriminate H. destruct t0; try discriminate H.
  cbn [mf0 mfield] in *. destruct (Pos.eqb i0 g && Pos.eqb i1 i2)%bool; [ | discriminate H ].
  destruct (FrameSplit.mario_fo i1 i) as [[d bf]|] eqn:E; [ | discriminate H ]. destruct bf; [ | discriminate H ].
  destruct (mario_co _ _ _ E) as (co & Hc).
  pose proof (FrameSplit.lp_cenv_ext lp LOm _ _ Hc) as Hg. rewrite Hg.
  pose proof (FrameSplit.lp_fo lp LOm _ _ _ _ Hg E) as F. change (field_offset G i (co_members co)) with (field_offset (genv_cenv G) i (co_members co)).
  rewrite F. exact H.
Qed.
Lemma lc0_ok : forall g a r, lc0 g a = Some r -> lv_cell G g a = Some r.
Proof using H12.
  intros g a r H. destruct a; try discriminate H.
  - destruct a; try discriminate H. destruct b; try discriminate H. destruct a2; try discriminate H.
    destruct t1; try discriminate H. destruct i0; try discriminate H. destruct s; try discriminate H.
    cbn [lc0 lv_cell] in *. destruct (mf0 g a1) as [[d ty]|] eqn:E; [ | discriminate H ]. rewrite (mf0_ok _ _ _ E).
    destruct ty; try discriminate H. destruct (type_eq t ty); [ | discriminate H ]. destruct (type_eq t tfloat) as [->|]; [ | discriminate H ]. exact H.
  - cbn [lc0 lv_cell] in *. destruct (mf0 g (Efield a i t)) as [[d ty]|] eqn:E; [ | discriminate H ]. rewrite (mf0_ok _ _ _ E). exact H.
Qed.

Local Transparent FrameSplit.fo_of prog_comp_env.

(* ---- 2. the region and the walk ---- *)
Variable bm : block.
Variables (cells : list (Z * Z)) (gl : list ident).
Definition incl0 (b : block) (z : Z) : Prop := b = bm /\ exists d s, In (d, s) cells /\ d <= z < d + s.
Definition kr : reg := fun b z => incl0 b z \/ LsContract.gblk G gl b.
Hypothesis Hcells : forallb (fun c => (0 <=? fst c) && (fst c <=? 4096)) cells = true.
Local Notation V0 := (Vptr bm Ptrofs.zero).
Local Notation xs := (exec_stmt function_entry2 G empty_env).

Lemma sto0_kr : forall g lv rhs le m t le' m' out, sto0 g cells gl lv rhs = true -> le ! g = Some V0 ->
  xs le m (Sassign lv rhs) t le' m' out -> fr kr m m'.
Proof using H12 Hcells.
  intros g lv rhs le m t le' m' out Hs Hg X. unfold sto0 in Hs. apply orb_prop in Hs as [Hs | Hs].
  - destruct (lc0 g lv) as [c|] eqn:E; [ | discriminate Hs ].
    assert (Ok : store_ok G g cells lv = true) by (unfold store_ok; rewrite (lc0_ok _ _ _ E); exact Hs).
    destruct (store_fp G g bm Ptrofs.zero cells _ _ _ _ _ _ _ _ _ Ok Hg X) as (U & N & _). split; [ rewrite N; apply Ple_refl | ].
    eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (_ & K) _ (E1 & d & s & I & R). apply K. left. split; [ exact E1 | ]. exists d, s.
    split; [ exact I | ]. rewrite forallb_forall in Hcells. specialize (Hcells _ I). cbn [fst] in Hcells. apply andb_prop in Hcells as (A & B). apply Z.leb_le in A, B.
    unfold cbase in R. rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in R by (change Ptrofs.max_unsigned with 4294967295; lia). exact R.
  - destruct (UmiFoot.gstore_fpx G bm cells gl _ _ _ _ _ _ _ _ Hs X) as (U & N & _). split; [ rewrite N; apply Ple_refl | ].
    eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (_ & K) _. split.
    + intros (E1 & d & s & I & R). apply K. left. split; [ exact E1 | ]. exists d, s. split; [ exact I | ].
      rewrite forallb_forall in Hcells. specialize (Hcells _ I). cbn [fst] in Hcells. apply andb_prop in Hcells as (A & B). apply Z.leb_le in A, B.
      unfold cbase in R. rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in R by (change Ptrofs.max_unsigned with 4294967295; lia). exact R.
    + intros (x & I & S). apply K. right. exists x. auto.
Qed.

Variable g : ident.
Variable cal : option ident -> expr -> list expr -> bool.
Hypothesis Hcal : forall o a al le m t le' m' out, cal o a al = true -> le ! g = Some V0 -> xs le m (Scall o a al) t le' m' out ->
  fr kr m m' /\ le' ! g = Some V0.
Definition set0 (id : ident) (_ : expr) : bool := negb (Pos.eqb id g).
Theorem fr_walk : forall le m s t le' m' out, xs le m s t le' m' out ->
  AudioBodies.lw_chk set0 (sto0 g cells gl) cal s = true -> le ! g = Some V0 -> fr kr m m' /\ le' ! g = Some V0.
Proof using H12 Hcells Hcal.
  intros le m s t le' m' out X C Hg.
  refine (AudioBodies.lw_walk G empty_env (fun mm => fr kr m mm) (fun l => l ! g = Some V0) set0 (sto0 g cells gl) cal
    _ _ _ _ _ _ _ _ _ _ _ X eq_refl C Hg (fr_refl _ _)).
  - intros id a l mm v Hs P _ _. unfold set0 in Hs. apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso by congruence. exact P.
  - intros lv rhs l mm t0 l' mm' out0 Hs P X1 F. exact (fr_trans _ _ _ _ F (sto0_kr _ _ _ _ _ _ _ _ _ Hs P X1)).
  - intros o a al l mm t0 l' mm' out0 Hs P X1 F. destruct (Hcal _ _ _ _ _ _ _ _ _ Hs P X1) as (F1 & P1). split; [ exact (fr_trans _ _ _ _ F F1) | exact P1 ].
Qed.
End FR.

(* ---- 3. two callees ---- *)
Section CALLS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (lp_ge lp).
Variable bm : block.
Definition Qs : reg := fun b _ => LsContract.gblk G SndXc.ps_globals b.
Lemma ps_real : forall m va t m' vr, eval_funcall function_entry2 G m (Internal audio_external.f_play_sound) va t m' vr -> fr Qs m m'.
Proof.
  intros m va t m' vr H.
  set (blks := flat_map (fun g => match Genv.find_symbol G g with Some b => [b] | None => [] end) SndXc.ps_globals).
  assert (HB : forall g b, CensusV2.mem_id g SndXc.ps_globals = true -> Genv.find_symbol G g = Some b -> In b blks).
  { intros g b Hm Hs. apply existsb_exists in Hm as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
    apply in_flat_map. exists g. split; [ exact Ix | rewrite Hs; left; reflexivity ]. }
  destruct (AudioBodies.fp_body lp SndXc.ps_globals blks HB m audio_external.f_play_sound eq_refl SndXc.ps_walk _ _ _ _ H) as (U & N & _).
  split; [ rewrite N; apply Ple_refl | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & K) _ (I & _). apply K. apply in_flat_map in I as (g & Ig & I).
  destruct (Genv.find_symbol G g) as [b'|] eqn:S; [ | destruct I ]. destruct I as [<- | []]. exists g. split; assumption.
Qed.
Lemma ps_kr : forall cells gl b fd m va t m' vr, (forall x, In x SndXc.ps_globals -> In x gl) ->
  Genv.find_symbol G audio_external._play_sound = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd va t m' vr -> fr (kr lp bm cells gl) m m'.
Proof.
  intros cells gl b fd m va t m' vr I S F H.
  rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_audio_external lp H12) IF.dm_ps _ _ S F) in H.
  eapply fr_impl; [ | exact (ps_real m va t m' vr H) ]. intros b0 z _ (x & Ix & Sx). right. exists x. auto.
Qed.
Definition msfv_cells : list (Z * Z) := [(72, 4); (80, 4); (84, 4); (88, 4); (92, 4)].
Lemma msfv_chk : AudioBodies.lw_chk (set0 mario._m) (sto0 mario._m msfv_cells []) (fun _ _ _ => false) (fn_body mario.f_mario_set_forward_vel) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kr_mono : forall c1 c2 g1 g2 m m', incl c1 c2 -> incl g1 g2 -> fr (kr lp bm c1 g1) m m' -> fr (kr lp bm c2 g2) m m'.
Proof.
  intros c1 c2 g1 g2 m m' I J F. eapply fr_impl; [ | exact F ]. intros b z _ [(E & d & s & Id & R) | (x & Ix & S)].
  - left. split; [ exact E | ]. exists d, s. auto.
  - right. exists x. auto.
Qed.
Lemma msfv_kr : forall b fd m v2 t m' vr,
  Genv.find_symbol G mario._mario_set_forward_vel = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [Vptr bm Ptrofs.zero; v2] t m' vr -> fr (kr lp bm msfv_cells []) m m'.
Proof.
  intros b fd m v2 t m' vr S F H. rewrite (IF.fun_mario lp H12 _ _ IF.dm_msfv _ _ S F) in H.
  destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & X & _).
  cbn [fn_params mario.f_mario_set_forward_vel bind_parameter_temps] in Hb. injection Hb as <-.
  refine (proj1 (fr_walk lp H12 bm msfv_cells [] eq_refl mario._m (fun _ _ _ => false) _ _ _ _ _ _ _ _ X msfv_chk _)).
  - intros o a al l mm t0 l' mm' out0 C. discriminate C.
  - rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity). apply PTree.gss.
Qed.
End CALLS.
