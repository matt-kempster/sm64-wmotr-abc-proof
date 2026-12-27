(** Which contacts restart the airborne butt-slide clock?
    Field and call inventories on the generated code are syntactic.
    The trace lemma below is conditional on ordinary local dispatch,
    with no unmodelled intervention (including writes via aliases). *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
  jp_mario_actions_moving us_mario_actions_moving jp_mario us_mario jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source EarlyGround Brake868 Aim1001
 Landing1494 SkipPinData Height1021 SkipDistance Lift1021.
Import PSSMesh ListNotations Landing1494.
Module BounceClock.
Import SkipPinData.
Local Open Scope Z_scope.

Fixpoint events (test:statement->list Z) (s:statement) : list Z :=
 test s ++
 match s with
 | Ssequence a b | Sifthenelse _ a b | Sloop a b => events test a ++ events test b
 | Slabel _ a => events test a
 | Sswitch _ l => arms test l
 | _ => []
 end
with arms (test:statement->list Z) (l:labeled_statements) : list Z :=
 match l with LSnil => [] | LScons _ s r => events test s ++ arms test r end.

Definition writes field (s:statement) :=
 match s with
 | Sassign (Efield _ f _) e =>
   if Pos.eqb f field then
    [match e with Econst_int k _=> Int.signed k | _=> -1 end]
   else []
 | _ => [] end.
Definition destinations setter (s:statement) :=
 match s with
 | Scall _ (Evar g _) args =>
    if Pos.eqb g setter then
     [match args with [_; Econst_int n _; _]=>Int.signed n | _=> -1 end]
    else []
 | _ => [] end.
Definition matches (l r:list Z) :=
 (length l =? length r)%nat && forallb (fun p=>Z.eqb (fst p) (snd p)) (combine l r).
Definition hit m setter lava fn :=
 match fn_body fn with
 | Ssequence _ (Ssequence _
   (Ssequence (Ssequence _ (Sswitch _
       (LScons (Some 1) _ (LScons (Some 2) wall
       (LScons (Some 6) (Ssequence (Scall None (Evar f _) [Etempvar u _]) Sbreak) LSnil))))) _)) =>
   Pos.eqb f lava && Pos.eqb m u &&
   matches (events (destinations setter) wall) [16910512]
 | _ => false end.
Definition air m st timer action setter lava fn :=
 matches (events (writes timer) (fn_body fn)) [-1] &&
 matches (events (writes st) (fn_body fn)) [1] &&
 matches (events (writes action) (fn_body fn)) [] &&
 matches (events (destinations setter) (fn_body fn)) [16779404;8651858;16910512] &&
 hit m setter lava fn.
Definition clears m st timer s :=
 match s with
 | Ssequence (Sassign a (Econst_int zero _))
   (Ssequence (Sassign b (Econst_int z _)) (Sreturn (Some (Econst_int k _)))) =>
    Aim1001.member m st a && Aim1001.member m timer b &&
    int_eq zero 0 && int_eq z 0 && int_eq k 1
 | _=>false end.
Definition reset m st timer fn :=
 occurs (clears m st timer) (fn_body fn) &&
 matches (events (writes timer) (fn_body fn)) [0] &&
 matches (events (writes st) (fn_body fn)) [0].
Definition guards typ wall s :=
 match s with
 | Ssequence (Sset a (Efield _ u _))
    (Ssequence (Sset b (Efield (Ederef (Etempvar a' _) _) v _))
       (Sifthenelse (Ebinop Oeq (Etempvar b' _) (Econst_int k _) _)
         (Sreturn (Some (Econst_int result _))) Sskip)) =>
   Pos.eqb u wall && Pos.eqb v typ && Pos.eqb a a' && Pos.eqb b b' &&
   int_eq k 1 && int_eq result 6
 | _=>false end.
Definition flag arg k s :=
 match s with
 | Sifthenelse (Ebinop Oand (Etempvar a _) (Econst_int mask _) _) _ _ =>
   Pos.eqb a arg && int_eq mask k
 | _=>false end.
Definition steps typ wall arg timer quarter whole gravity :=
 occurs (guards typ wall) (fn_body quarter) &&
 occurs (flag arg 1) (fn_body quarter) && occurs (flag arg 2) (fn_body quarter) &&
 forallb (fun f=>matches (events (writes timer) (fn_body f)) []) [quarter;whole;gravity].
Definition invokes common m s :=
 match s with
 | Scall _ (Evar g _) [Etempvar u _;_;_; Econst_int a _;_] =>
   Pos.eqb g common && Pos.eqb u m && int_eq a 50333838
 | _=>false end.
Definition passes common arg s :=
 match s with
 | Scall _ (Evar g _) [_;_;Etempvar a _;_] => Pos.eqb g common && Pos.eqb a arg
 | _=>false end.
Definition launches setter arg s :=
 match s with
 | Sswitch _ (LScons (Some 0)
   (Ssequence (Scall None (Evar g _) [_;Etempvar a _;Econst_int k _]) _) _) =>
   Pos.eqb g setter && Pos.eqb a arg && int_eq k 0
 | _=>false end.
Definition ground jump m common arg setter slide with_jump base :=
 occurs (invokes jump m) (fn_body slide) &&
 occurs (passes common arg) (fn_body with_jump) &&
 occurs (launches setter arg) (fn_body base).

Module JP.
Import jp_mario_actions_airborne.
Definition act := air _m _actionState _actionTimer _action _set_mario_action
 _lava_boost_on_wall f_act_butt_slide_air &&
 matches (events (writes _actionTimer) (fn_body f_update_air_with_turn)) [].
Import jp_mario_step.
Definition step := steps _type _wall _stepArg _actionTimer
 f_perform_air_quarter_step f_perform_air_step f_apply_gravity.
Import jp_mario.
Definition setter := reset _m _actionState _actionTimer f_set_mario_action.
Import jp_mario_actions_moving.
Definition relaunch := ground _common_slide_action_with_jump _m _common_slide_action
 _airAction _set_mario_action f_act_butt_slide f_common_slide_action_with_jump f_common_slide_action.
End JP.

Module US.
Import us_mario_actions_airborne.
Definition act := air _m _actionState _actionTimer _action _set_mario_action
 _lava_boost_on_wall f_act_butt_slide_air &&
 matches (events (writes _actionTimer) (fn_body f_update_air_with_turn)) [].
Import us_mario_step.
Definition step := steps _type _wall _stepArg _actionTimer
 f_perform_air_quarter_step f_perform_air_step f_apply_gravity.
Import us_mario.
Definition setter := reset _m _actionState _actionTimer f_set_mario_action.
Import us_mario_actions_moving.
Definition relaunch := ground _common_slide_action_with_jump _m _common_slide_action
 _airAction _set_mario_action f_act_butt_slide f_common_slide_action_with_jump f_common_slide_action.
End US.

Definition rows d := headers d && pair_at d (B.first 1126) 65 67.
Definition source := JP.act=true /\ US.act=true /\ JP.step=true /\ US.step=true /\
 JP.setter=true /\ US.setter=true /\ JP.relaunch=true /\ US.relaunch=true /\
 rows E.jp=true /\ rows E.us=true.
Lemma source_ok : source.
Proof. unfold source. repeat apply conj;vm_compute;reflexivity. Qed.

(** Each move that stays in this action benefits from the steering
    routine. A first ordinary rebound is a move, too. The height gap
    is represented in real units. Contact cases that call the setter
    end this segment. *)
Inductive segment : Z -> Z -> Z -> Prop :=
| enter : segment 0 0 0
| continue : forall n t b (gap:R),
    segment n t b -> ((t+1) mod 65536<=30 \/ (gap<=500)%R) ->
    segment (n+1) ((t+1) mod 65536) b
| rebound : forall n t (gap:R),
    segment n t 0 -> ((t+1) mod 65536<=30 \/ (gap<=500)%R) ->
    segment (n+1) ((t+1) mod 65536) 1.

Lemma count n t b : segment n t b -> 0<=n /\ t=n mod 65536 /\ 0<=b<=1.
Proof.
 intro P. induction P as [|n t b g S [N [T B0]] L|n t g S [N [T B0]] L].
 - change (0<=0 /\ 0=0 /\ 0<=0<=1). lia.
 - rewrite T,Z.add_mod_idemp_l by lia. lia.
 - rewrite T,Z.add_mod_idemp_l by lia. lia.
Qed.
Definition ordinary := forall n t b (y Y gap:R),
 segment n t b -> SkipDistance.heights y Y n -> (y<=7100)%R -> (-4587<=Y)%R ->
 n<=192 /\ t=n /\ (30<=n -> (500<gap)%R ->
   ~ ((t+1) mod 65536<=30 \/ (gap<=500)%R)).
Lemma limited : ordinary.
Proof.
 intros n t b y Y gap P D U V. destruct (count _ _ _ P) as [N [T W]].
 pose proof (Lift1021.time_bound _ _ _ D V) as C.
 assert (B0:(IZR n<193)%R) by lra. apply lt_IZR in B0.
 rewrite Z.mod_small in T by lia. split; [lia|]. split; [lia|].
 intros H R0 [J|J]; [rewrite Z.mod_small in J by lia;lia|lra].
Qed.

Definition boundary := source /\ Landing1494.boundary /\
 Height1021.JP.timer=true /\ Height1021.US.timer=true /\
 (forall n t b, segment n t b -> 0<=n /\ t=n mod 65536 /\ 0<=b<=1) /\ ordinary.
Theorem checked : boundary.
Proof.
 destruct Height1021.inputs as [J [U _]].
 exact (conj source_ok (conj landing_1494_checked (conj J (conj U (conj count limited))))).
Qed.
End BounceClock.
Theorem bounce_clock_checked : BounceClock.boundary.
Proof. exact BounceClock.checked. Qed.
