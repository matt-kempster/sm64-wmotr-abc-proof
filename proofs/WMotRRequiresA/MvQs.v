(* ====================================================================== *)
(* MvQs (GOAL 2): the MvRun walk of a landing handler whose body calls     *)
(* common_landing_action.                                                  *)
(*                                                                        *)
(* That helper adds to m->quicksandDepth when the floor's type is in       *)
(* 33..39 (the quicksand types).  No WMotR surface has such a type, but    *)
(* the walker's facts only say of single types that they are not the       *)
(* floor's, so it keeps the arm.  Here the helper is walked as a call and  *)
(* the outcomes with both tests true of one surface (dead) are dropped     *)
(* before any join: dead_no shows that no run ends in one.                 *)
(* mq_kfinal is MvRun.mv_kfinal for this walk.                             *)
(* ====================================================================== *)

From Coq Require Import List ZArith Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Generated Require mario_step mario mario_actions_airborne mario_actions_moving level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor MarioModel.MathGeomGated HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorHeight FloorExec AirXc AirRun AirWr WallExec AirMatch AirMove SmaXc AirSum FpuFloor FpWalk ExtInert FfClass AirStart FfKeepCheck RetOk FfRun WithGe KbRun.
From SM64.Proofs.WMotRRequiresA Require Import BoxCheck MvClass MvXc MvAlign MvKeep PoleXc MvRun MvJoin LandTab.
From SM64.Proofs Require MtxfBody.
Import ListNotations.


(* both range tests true of one world surface *)
Definition ge33 (p : sval) : sval :=
  Sbinop Cop.Oge (Swld p 0 Mint16signed) tshort (Sconst (Vint (Int.repr 33))) tint32.
Definition le39 (p : sval) : sval :=
  Sbinop Cop.Ole (Swld p 0 Mint16signed) tshort (Sconst (Vint (Int.repr 39))) tint32.
Definition tyb : type := Tint IBool Unsigned noattr.
Definition dead (wa : list sval) (pc : list fact) : bool :=
  existsb (fun f => match f with
    | Fuser k (p :: a) => Pos.eqb k kS && (if list_eq_dec sval_eq a wa then true else false)
        && has pc (Fbool (ge33 p) tint32 true) && has pc (Fbool (Scast (le39 p) tint32 tyb) tint32 true)
    | _ => false end) pc.

Definition c_cla (acn : Z) (g : genv) : xcontract := fun args gs =>
  option_map (filter (fun c : cpath => negb (dead (wargs (R0F g)) (g_pc (fst c)))))
    (sx_call g NBF (R0F g) gtabM (kvM acn g) (xcW acn g) (jkI g) mergeS true 3000 gs
       (Internal MOV.f_common_landing_action) args).
Definition xcL (acn : Z) (g : genv) (id : ident) : option xcontract :=
  if Pos.eqb id MOV._common_landing_action then Some (c_cla acn g) else xcW acn g id.

Definition mq_run (acn : Z) (g : genv) (fK : function) : option (list cpath) :=
  jx_call g NBF (R0F g) gtabM (kvM acn g) (xcL acn g) (jkI g) mergeS true 3000 (jkJ acn g) None (g0M tmpcx g)
    (Internal fK) argsF.
Definition mq_walk (acn : Z) (fK : function) : bool :=
  with_ge ge12 false (fun g =>
    match mq_run acn g fK with Some cs => forallb (mvk_okS false acn g) cs | None => false end).

(* conversion must not run the walker *)
Strategy -100 [c_cla xcL mq_run].
Strategy 1000 [option_map sx_call jx_call filter dead].
Lemma dm_cla : (prog_defmap MOV.prog) ! MOV._common_landing_action
  = Some (Gfun (Internal MOV.f_common_landing_action)).
Proof. vm_compute. reflexivity. Qed.

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable acn : Z.

Lemma has_in : forall pc f, has pc f = true -> In f pc.
Proof.
  intros pc f H. unfold has in H. apply existsb_exists in H as (x & I & E). unfold fbeq in E.
  destruct (fact_eq f x) as [-> |]; [exact I | discriminate E].
Qed.

Lemma dead_no : forall m0 gp E m g,
  MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m g -> dead (wargs (R0F G)) (g_pc g) = false.
Proof.
  intros m0 gp E m g (_ & _ & _ & _ & _ & _ & PC & _).
  destruct (dead _ _) eqn:D; [| reflexivity]. exfalso.
  unfold dead in D. apply existsb_exists in D as (f & I & D).
  destruct f as [ | | | k [| p a]]; try discriminate D.
  apply andb_true_iff in D as [D D2]. apply andb_true_iff in D as [D D1]. apply andb_true_iff in D as [Dk _].
  apply Pos.eqb_eq in Dk. subst k.
  destruct (PC _ I) as (_ & U). destruct (PC _ (has_in _ _ D1)) as (_ & V1). destruct (PC _ (has_in _ _ D2)) as (_ & V2).
  cbn [fact_holds map] in U.
  change (surf_on G m0 (den G m0 E p :: map (den G m0 E) a)) in U. unfold surf_on in U.
  destruct (den G m0 E p) as [v |] eqn:Dp; [| contradiction].
  destruct U as (b & o & -> & (t & L & IN) & _).
  cbn [fact_holds ge33 le39 den] in V1, V2. rewrite Dp, Ptrofs.add_zero, L in V1, V2.
  rewrite <- (Int.repr_signed t) in V1, V2.
  rewrite wmotr_surface_types_value in IN.
  destruct IN as [X|[X|[X|[X|[X|[]]]]]]; rewrite <- X in V1, V2;
    destruct V1 as (v1 & E1 & B1); destruct V2 as (v2 & E2 & B2); vm_compute in E1, E2;
    injection E1 as <-; injection E2 as <-; vm_compute in B1, B2; congruence.
Qed.

Theorem xcL_sound : forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall id k args g cps fd E m vargs t m' vres,
  xcL acn G id = Some k -> k args g = Some cps -> sfun_lookup G id = Some fd ->
  MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m fd vargs t m' vres ->
  exists c, In c cps /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV.
  unfold xcL in Hx. destruct (Pos.eqb_spec id MOV._common_landing_action) as [-> | _].
  2: exact (xcW_sound lp H12 Hdma Hsq Hsqf acn m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV).
  assert (Ek : k = c_cla acn G) by congruence. clear Hx. subst k.
  pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mov lp H12) dm_cla) Hl) as ->.
  unfold c_cla in Hk. destruct (sx_call _ _ _ _ _ _ _ _ _ _ _ _ _) as [cs |] eqn:RUN; [| discriminate Hk].
  cbn [option_map] in Hk. injection Hk as <-.
  destruct (sx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcW acn G) (jkI G) mergeS true m0 (ufF G m0 gp) gp
              GPO MC (xcW_sound lp H12 Hdma Hsq Hsqf acn m0 gp GPO MC FD HGN) 3000 g _ args cs E m _ t m' vres RUN MM HA EV)
    as (c & I & C).
  exists c. split; [| exact C]. apply filter_In. split; [exact I |].
  destruct c as [gs r]. destruct C as (E1 & _ & M1 & _). change (negb (dead (wargs (R0F G)) (g_pc gs)) = true). rewrite (dead_no _ _ _ _ _ M1). reflexivity.
Qed.

Variable fK : function.
Hypothesis Hwalk : mq_walk acn fK = true.
Hypothesis Hgnd : forall st, mode_of_action (Int.repr acn) st = M_Ground.
Hypothesis Hnl : Int.repr acn <> ACT_LEDGE_GRAB.

Lemma Hnx : forall f, In f tmpcx -> fact_nlt NBF f.
Proof. intros f [<- | []]. cbn [fact_nlt nlt]. unfold Plt, NBF, RM. reflexivity. Qed.

Lemma mqcheck_lp : exists cs, mq_run acn G fK = Some cs /\ forall c, In c cs -> mvk_okS false acn G c = true.
Proof.
  pose proof Hwalk as W. unfold mq_walk, with_ge in W. rewrite (ge12_ok lp H12) in W.
  exact (consume _ (mvk_okS false acn G) W).
Qed.

(* as MvRun.mv_kfinal *)
Theorem mq_kfinal : kfinalV lp (kvM acn G) tmpcx false False fK.
Proof.
  intros m0 gp GPO MC FD HGN E t m' vres c0 EO PC PX EV RC Hb FRO.
  destruct mqcheck_lp as (cs & RUN & W).
  assert (MM0 : MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m0 (g0M tmpcx G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. apply in_app_or in Hf as [Hf | Hf];
      [split; [exact (Hnx f Hf) | exact (PX f Hf)] | split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0M tmpcx G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  assert (OUT : exists c, In c cs /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E
            (g_nx (g0M tmpcx G)) (g_loc (g0M tmpcx G)) m' vres c).
  { exact (jx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcL acn G) (jkI G) mergeS true 3000 (jkJ acn G) None
             m0 (ufF G m0 gp) gp GPO MC (xcL_sound m0 gp GPO MC FD HGN)
             (g0M tmpcx G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV). }
  destruct OUT as (c & Hin & CMc).
  destruct c as [gs r]. destruct CMc as (E' & X & MM & DR & _).
  pose proof (W _ Hin) as OK. unfold mvk_okS in OK. cbn [fst] in OK.
  apply andb_true_iff in OK as [OK RT]. apply andb_true_iff in OK as [OK FK].
  exists E', gs. split; [exact X | split; [exact (MM_F _ _ _ _ _ _ _ _ _ _ MM) | split; [exact FK |]]].
  split; [intros [] |].
  destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  destruct (X RO ltac:(vm_compute; reflexivity)) as (BO & BaO & _).
  assert (HO0 : Mem.load Mint32 m0 (e_blk E' RM) oMO = Some (Vptr (e_blk E' RO) (e_base E' RO))).
  { destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [unfold kvM, kvK; cbn [app]; left; reflexivity |].
    rewrite BM, BaO, BO. rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    cbn [SymExec2.den] in L. rewrite Ptrofs.add_zero in L. exact L. }
  split; [rewrite <- BM; exact (ret_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO RM E' m' gs MM
                     ltac:(rewrite BaM; exact HbM) r vres DR RT) |].
  assert (Hact0 : c_action c0 = Int.repr acn).
  { destruct (KV RM 12%Z Mint32 (Sconst (Vint (Int.repr acn)))) as (_ & _ & L);
      [unfold kvM, kvK; cbn [app]; right; left; reflexivity |].
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    destruct RC as (HA & _). change OFS_ACTION with 12%Z in HA. rewrite HA in L. cbn [den] in L.
    injection L as ->. reflexivity. }
  assert (GR : grounded c0).
  { split; [unfold mode_of; rewrite Hact0; exact (Hgnd _) |]. split; [rewrite Hact0; exact Hnl | exact Hb]. }
  rewrite <- BM in RC |- *.
  exact (mv_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO RM RO kH
           (uf_kH_out_k lp m0 gp) FD E' m' gs MM ltac:(rewrite BaM; exact HbM) c0 RC GR FRO HO0 OK).
Qed.
End LP.
