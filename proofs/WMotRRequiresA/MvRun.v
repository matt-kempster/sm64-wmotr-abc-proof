(* ====================================================================== *)
(* MvRun (GOAL 2): the moving-group handlers, walked on the link.         *)
(*                                                                        *)
(* The same walker and start state as the airborne cases, and their        *)
(* contract table (KbRun.xcK) with MvXc's five helpers (xcM); perform_ground_step has no contract: *)
(* its real body is walked, all four quarter steps, the outcomes of each   *)
(* quarter step joined (mergeM, m->wall kept apart).  Each outcome passes MvClass.mv_ok (a     *)
(* MoveChain from the grounded entry), FfKeepCheck.fk_ok (the world is     *)
(* kept), RetOk.ret_ok and the box check.  mv_kfinal is KbRun.kfinal for   *)
(* the case, which KbRow.kb_row takes.                                     *)
(* The walks are one file each (MvSk: act_slide_kick_slide).               *)
(* ====================================================================== *)

From Coq Require Import List ZArith Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Generated Require mario_step mario mario_actions_airborne mario_actions_moving level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor MarioModel.MathGeomGated HeightInvariant HeightMoveCatalog WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import FloorHeight FloorExec AirXc AirRun AirWr WallExec AirMatch AirMove SmaXc AirSum FpuFloor FpWalk ExtInert FfClass AirStart FfKeepCheck RetOk FfRun WithGe KbRun.
From SM64.Proofs.WMotRRequiresA Require Import BoxCheck MvClass MvXc.
Import ListNotations.

Module MOV := mario_actions_moving.

Definition mvk_ok (acn : Z) (g : genv) (c : cpath) : bool :=
  mv_ok NBF (R0F g) (kvK acn g) RM RO kH (fst c)
  && fk_ok NBF (R0F g) (kvK acn g) RM RO RLD kS clokF (fst c)
  && ret_ok NBF (R0F g) (kvK acn g) RM c
  && box_ok NBF (R0F g) (kvK acn g) kX (mario_box_cells RM) (fst c).

(* the airborne table, and the ground helpers' footprints *)
Definition xcM (acn : Z) (g : genv) (id : ident) : option xcontract :=
  match mvfind g id with
  | Some ws => Some (c_wri NBF (R0F g) ws)
  | None => xcK acn g id
  end.

Definition mergeM (id : ident) : bool :=
  mergeK id || Pos.eqb id mario_step._perform_ground_quarter_step
  || Pos.eqb id MOV._update_sliding || Pos.eqb id MOV._update_sliding_angle
  || Pos.eqb id mario._resolve_and_return_wall_collisions.

Definition mv_walk (acn : Z) (fK : function) : bool :=
  with_ge ge12 false (fun g =>
    match sx_call g NBF (R0F g) gtabF (kvK acn g) (xcM acn g) (jkI g) mergeM true 3000 (g0F g)
            (Internal fK) argsF with
    | Some cs => forallb (mvk_ok acn g) cs
    | None => false end).

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.

Variable acn : Z.
Variable fK : function.
Hypothesis Hwalk : mv_walk acn fK = true.
(* a grounded action at any state, other than ACT_LEDGE_GRAB *)
Hypothesis Hgnd : forall st, mode_of_action (Int.repr acn) st = M_Ground.
Hypothesis Hnl : Int.repr acn <> ACT_LEDGE_GRAB.

Theorem xcM_sound : forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 ->
  forall id k args g cps fd E m vargs t m' vres,
  xcM acn G id = Some k -> k args g = Some cps -> sfun_lookup G id = Some fd ->
  MMg G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m fd vargs t m' vres ->
  exists c, In c cps /\ CM G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros m0 gp GPO MC FD id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV.
  unfold xcM in Hx. destruct (mvfind G id) as [ws |] eqn:Hf.
  - injection Hx as <-. destruct (mvfind_spec lp H12 id ws fd Hf Hl) as (f & -> & SP & ND).
    exact (c_wri_sound G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp GPO ws f args g cps E m vargs t m' vres
             ND SP Hk MM HA EV).
  - exact (xcK_sound lp H12 Hdma Hsq Hsqf acn m0 gp GPO MC FD id k args g cps fd E m vargs t m' vres
             Hx Hk Hl MM HA EV).
Qed.

Lemma mvcheck_lp : exists cs,
  sx_call G NBF (R0F G) gtabF (kvK acn G) (xcM acn G) (jkI G) mergeM true 3000 (g0F G)
    (Internal fK) argsF = Some cs
  /\ forall c, In c cs -> mvk_ok acn G c = true.
Proof.
  pose proof Hwalk as W. unfold mv_walk, with_ge in W. rewrite (ge12_ok lp H12) in W.
  exact (consume _ (mvk_ok acn G) W).
Qed.

(* THE THEOREM: every execution of the case's real handler from a memory
   the start state describes is a MoveChain of Phi's cells *)
Theorem mv_kfinal : kfinal lp acn fK.
Proof.
  intros m0 gp GPO MC FD E t m' vres c0 EO PC EV RC Hb FRO.
  destruct mvcheck_lp as (cs & RUN & W).
  assert (MM0 : MMg G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp E m0 (g0F G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0F G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0F g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  destruct (sx_call_sound G NBF (R0F G) gtabF (kvK acn G) (xcM acn G) (jkI G) mergeM true m0 (ufF G m0 gp) gp
              GPO MC (xcM_sound m0 gp GPO MC FD)
              3000 (g0F G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV) as (c & Hin & CMc).
  destruct c as [gs r]. destruct CMc as (E' & X & MM & DR & _).
  pose proof (W _ Hin) as OK. unfold mvk_ok in OK. cbn [fst] in OK.
  apply andb_true_iff in OK as [OK BX].
  apply andb_true_iff in OK as [OK RT]. apply andb_true_iff in OK as [OK FK].
  exists E', gs. split; [exact X | split; [exact MM | split; [exact FK |]]].
  split; [exact (box_sound _ _ _ _ _ _ _ _ GPO E' m' gs kX _ MM (ufF_kX_out G m0 gp) _ BX) |].
  destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  destruct (X RO ltac:(vm_compute; reflexivity)) as (BO & BaO & _).
  assert (HO0 : Mem.load Mint32 m0 (e_blk E' RM) oMO = Some (Vptr (e_blk E' RO) (e_base E' RO))).
  { destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [cbn [kvK]; left; reflexivity |].
    rewrite BM, BaO, BO. rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    cbn [SymExec2.den] in L. rewrite Ptrofs.add_zero in L. exact L. }
  split; [rewrite <- BM; exact (ret_sound G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp GPO RM E' m' gs MM
                                 ltac:(rewrite BaM; exact HbM) r vres DR RT) |].
  assert (Hact0 : c_action c0 = Int.repr acn).
  { destruct (KV RM 12%Z Mint32 (Sconst (Vint (Int.repr acn)))) as (_ & _ & L);
      [cbn [kvK]; right; left; reflexivity |].
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    destruct RC as (HA & _). change OFS_ACTION with 12%Z in HA. rewrite HA in L. cbn [den] in L.
    injection L as ->. reflexivity. }
  assert (GR : grounded c0).
  { split; [unfold mode_of; rewrite Hact0; exact (Hgnd _) |]. split; [rewrite Hact0; exact Hnl | exact Hb]. }
  rewrite <- BM in RC |- *.
  exact (mv_sound G NBF (R0F G) gtabF (kvK acn G) m0 (ufF G m0 gp) gp GPO RM RO kH
           (uf_kH_out_k lp m0 gp) FD E' m' gs MM ltac:(rewrite BaM; exact HbM) c0 RC GR FRO HO0 OK).
Qed.
End LP.

Lemma mv_kfinal_all : forall lp, linked12 lp -> os_dma_floor -> sqrtf_spec -> sqrtf_float ->
  forall acn fK, mv_walk acn fK = true ->
  (forall st, mode_of_action (Int.repr acn) st = M_Ground) -> Int.repr acn <> ACT_LEDGE_GRAB ->
  kfinal lp acn fK.
Proof.
  (* explicit: eassumption would unfold the walk onto the link *)
  intros lp H12 Hdma Hsq Hsqf acn fK Hw Hg Hn.
  exact (mv_kfinal lp H12 Hdma Hsq Hsqf acn fK Hw Hg Hn).
Qed.
