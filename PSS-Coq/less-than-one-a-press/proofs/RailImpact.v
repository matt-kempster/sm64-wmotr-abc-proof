(** Can a high-speed airborne slide from the 1509 groups keep going
    after the wall test? The collision and choice of the returned wall
    are external hypotheses. A quarter that lands has priority, and a
    later landing can overwrite an earlier hit in the same air update. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Cop Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source EarlyGround Landing1494
  BounceClock EastTurn SecondTurn WallOrders RailAll RailTurn
  T11Facing RorySteering Drift.
Import PSSMesh ListNotations.
Module RailImpact.
Local Open Scope Z_scope.

(** Match the signed comparisons, short-circuit temporary and return.
    The existing BounceClock check locates the action setter for case 2
    of the airborne butt-slide switch. *)
Definition test delta s :=
 match s with
 | Ssequence
   (Sifthenelse (Ebinop Olt (Etempvar d _)
      (Eunop Oneg (Econst_int l _) _) _)
     (Sset t (Econst_int o _))
     (Sset u (Ecast (Ebinop Ogt (Etempvar e _) (Econst_int h _) _) _)))
   (Sifthenelse (Etempvar v _)
      (Ssequence _ (Sreturn (Some (Econst_int r _)))) Sskip) =>
    Pos.eqb d delta && Pos.eqb e delta && Pos.eqb t u && Pos.eqb u v &&
    Int.eq l (Int.repr 24576) && Int.eq h (Int.repr 24576) &&
    Int.eq o Int.one && Int.eq r (Int.repr 2)
 | _ => false end.
Definition remember q result s :=
 match s with
 | Sifthenelse (Ebinop One (Etempvar a _) (Econst_int z _) _)
      (Sset r (Etempvar b _)) Sskip =>
   Pos.eqb a q && Pos.eqb b q && Pos.eqb result r && Int.eq z Int.zero
 | _ => false end.
Module JP.
Import jp_mario_step.
Definition code := occurs (test _wallDYaw) (fn_body f_perform_air_quarter_step) &&
 occurs (remember _quarterStepResult _stepResult) (fn_body f_perform_air_step).
End JP.
Module US.
Import us_mario_step.
Definition code := occurs (test _wallDYaw) (fn_body f_perform_air_quarter_step) &&
 occurs (remember _quarterStepResult _stepResult) (fn_body f_perform_air_step).
End US.

Definition angle d table id :=
 match face d id with
 | Some t => EastTurn.surface_yaw table t
 | None => None end.
Definition walls d table :=
 angle d table 1042=Some 23664 /\ angle d table 1041=Some 18756 /\
 angle d table 1045=Some 18756 /\ angle d table 1360=Some 21859.

(** Input heading before the single ground turn. At most two ordinary
    airborne updates have run before a scheduled rebound on 2 or 3.
    Keep the strict comparison, including across the signed wrap. *)
Definition hard d table trig := forall start a v n b w id,
 -10415<=start<= -10108 -> Z.abs (a-start)<=512 ->
 RailTurn.leg trig a v n b w -> n<=2 ->
 In id [1042;1041;1045;1360] ->
 exists h, angle d table id=Some h /\
    24576 < Z.abs (SecondTurn.short (h-b)).
Lemma wrap h b : 18756<=h<=23664 -> -11953<=b<= -8570 ->
 24576 < Z.abs (SecondTurn.short (h-b)).
Proof.
 intros H B. unfold SecondTurn.short.
 destruct (Z_lt_ge_dec (h-b) 32768).
 - rewrite Z.mod_small by lia. lia.
 - replace (h-b+32768) with (h-b+32768-65536+1*65536) by lia.
   rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma rule d table trig : walls d table -> RorySteering.tables trig ->
 Drift.almost trig -> hard d table trig.
Proof.
 intros [A [B [C D]]] L R start a v n b w id S G P N I.
 destruct (RailAll.charge _ L R _ _ _ _ _ P _ _ _ RailAll.empty)
   as [[_ U] _].
 assert (Y: -11953<=b<= -8570) by lia.
 destruct I as [<-|[<-|[<-|[<-|[]]]]];
   [exists 23664|exists 18756|exists 18756|exists 21859];
   split; try assumption; apply wrap;lia.
Qed.
Definition boundary := JP.code=true /\ US.code=true /\ BounceClock.source /\
 hard EarlyGround.jp WallOrders.jp_atan T11Facing.jp /\
 hard EarlyGround.us WallOrders.us_atan T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct RorySteering.checked as [J U].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[exact BounceClock.source_ok|]. split.
 - apply rule;[unfold walls;repeat split;vm_compute;reflexivity
    |exact (proj1 J)|exact (Drift.almost_ok _ Drift.jp_circle)].
 - apply rule;[unfold walls;repeat split;vm_compute;reflexivity
    |exact (proj1 U)|exact (Drift.almost_ok _ Drift.us_circle)].
Qed.
End RailImpact.
Theorem rail_impact_checked : RailImpact.boundary.
Proof. exact RailImpact.checked. Qed.
