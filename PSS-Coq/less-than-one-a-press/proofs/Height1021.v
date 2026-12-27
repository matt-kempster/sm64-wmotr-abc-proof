(** The 1021 departure. A timer check in the generated airborne action
    limits which floors can keep the action alive. The height and motion
    results are conditional bounds, not a simulation of a game frame. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
  Brake868 Height868 Aim1001 RoryCosine RorySteering Landing1494
  SkipPinData SkipPin SkipGround SkipDistance.
Import ListNotations PSSMesh.

Module Height1021.
Import SkipPinData SkipPin.
Module D := SkipDistance.
Local Open Scope Z_scope.

(** Read the leading short-circuit test, timer update, early return
    and the call which would otherwise provide airborne steering. *)
Definition guard m timer pos floor setter steer fn :=
 match fn_body fn with
 | Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence (Sset a read)
            (Sset b (Ecast (Ebinop Oadd (Etempvar a' _) (Econst_int one _) _) _)))
          (Sassign dst (Etempvar b' _)))
        (Sifthenelse (Ebinop Ogt (Etempvar b'' _) (Econst_int limit _) _)
          (Ssequence (Sset c p)
            (Ssequence (Sset d f)
              (Sset h (Ecast (Ebinop Ogt
                (Ebinop Osub (Etempvar c' _) (Etempvar d' _) _)
                (Econst_single gap _) _) _))))
          (Sset h' (Econst_int zero _))))
      (Sifthenelse (Etempvar h'' _)
        (Ssequence
          (Scall (Some r) (Evar setid _)
             [Etempvar m' _; Econst_int free _; Econst_int arg _])
          (Sreturn (Some (Etempvar r' _)))) Sskip))
    (Ssequence (Scall None (Evar turn _) [Etempvar m'' _]) _) =>
    Aim1001.member m timer read && Aim1001.member m timer dst &&
    Pos.eqb a a' && Pos.eqb b b' && Pos.eqb b b'' &&
    Landing1494.int_eq one 1 && Landing1494.int_eq limit 30 &&
    Landing1494.yslot m pos p && Aim1001.member m floor f &&
    Pos.eqb c c' && Pos.eqb d d' && Int.eq (Float32.to_bits gap) (Int.repr 1140457472) &&
    Pos.eqb h h' && Pos.eqb h h'' && Landing1494.int_eq zero 0 &&
    Pos.eqb setid setter && Pos.eqb m m' && Pos.eqb m m'' &&
    Landing1494.int_eq free 16779404 && Landing1494.int_eq arg 1 &&
    Pos.eqb r r' && Pos.eqb turn steer
 | _ => false end.

Module JP.
Import jp_mario_actions_airborne.
Definition timer := guard _m _actionTimer _pos _floorHeight _set_mario_action
  _update_air_with_turn f_act_butt_slide_air.
End JP.
Module US.
Import us_mario_actions_airborne.
Definition timer := guard _m _actionTimer _pos _floorHeight _set_mario_action
  _update_air_with_turn f_act_butt_slide_air.
End US.
Definition tiers d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | Some t => (B.y (normal t) <=? 0) || (-2400 <? B.low B.z t) ||
             (B.high B.y t <=? -1387) || (3584 <=? B.low B.y t)
 | None => false end) (seq 0 1126).
Definition road d := forallb (fun o => match o with
 | Some t => Height868.slippery t | None => false end) (SkipGround.origins d).
Definition inventory := JP.timer=true /\ US.timer=true /\
 tiers E.jp=true /\ tiers E.us=true /\ road E.jp=true /\ road E.us=true.
Lemma inputs : inventory.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Open Scope R_scope.
Lemma layers d i t x y z : tiers d=true ->
 (0<=i<1126)%Z -> B.decode d i=Some t -> (0<B.y (normal t))%Z ->
 E.projected t x y z -> z<= -2400 -> y<= -1387 \/ 3584<=y.
Proof.
 intros H I T U P W. unfold tiers in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T,!orb_true_iff,!Z.leb_le,Z.ltb_lt in H by lia.
 destruct (SkipGround.project _ _ _ _ P) as [_ [V [Z0 _]]].
 unfold SkipGround.spans in V,Z0.
 destruct H as [[[H|H]|H]|H]; [lia|apply IZR_lt in H;lra| |];apply IZR_le in H;lra.
Qed.
End Height1021.
