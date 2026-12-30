(** Local action and geometry checks for a proposed extra vertical impulse.
    Direct assignments/calls in generated syntax are not an alias analysis.
    The heading calculation takes a supplied list and a per-step bound. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_step us_mario_step
 jp_mario_actions_moving us_mario_actions_moving jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source RailGate Mesh GroundSource EarlyGround Brake868
 Height868 AirSteering FreshSlide Landing1494 BounceClock SkipGround StaticGap Rebound19Cells.
Import ListNotations.
Module LiftEntry.
Module C := BounceClock.
Module E := EarlyGround.
Module B := Brake868.
Module S := StaticGap.
Module G := SkipGround.
Local Open Scope Z_scope.

Definition kick m vel h arm :=
 match arm with
 | LScons _ (Ssequence (Sassign a (Econst_single v _)) _) _ =>
   Landing1494.yslot m vel a && Int.eq (Float32.to_bits v) (Float32.to_bits (single_int h))
 | _ => false end.
Definition init m vel action f :=
 match fn_body f with
 | Ssequence _ (Ssequence (Sswitch (Etempvar u _) cases) _) =>
   Pos.eqb u action &&
   (match select_switch 50333838 cases with LSnil=>true | _=>false end) &&
   kick m vel 12 (select_switch 25168042 cases) &&
   kick m vel 20 (select_switch 25168044 cases)
 | _=>false end.
Definition writes_axis m field st :=
 match st with
 | Sassign e k => if Landing1494.yslot m field e then
   [match k with Econst_single v _=> Int.unsigned (Float32.to_bits v) | _=> -1 end]
   else []
 | _=>[] end.
Definition none m slot fs :=
 forallb (fun f=> C.matches (C.events (writes_axis m slot) (fn_body f)) []) fs.
Definition called fn f := occurs (AirSteering.call fn) (fn_body f).
Definition ground m vel sliding angle common turn upd step :=
 called sliding common && called angle upd &&
 C.matches (C.events (writes_axis m vel) (fn_body turn)) [0] &&
 none m vel [upd;common;step].

Module JP.
Import jp_mario.
Definition start_ok := init _m _vel _action f_set_mario_action_airborne.
Import jp_mario_actions_moving.
Definition slide_ok := ground _m _vel _update_sliding _update_sliding_angle
 f_common_slide_action_with_jump f_update_sliding_angle f_update_sliding f_common_slide_action.
Import jp_mario_actions_airborne.
Definition air_ok :=
 called _update_air_without_turn f_act_slide_kick &&
 called _update_air_without_turn f_act_jump_kick &&
 called _update_air_without_turn f_common_air_action_step &&
 called _update_air_with_turn f_act_butt_slide_air &&
 none _m _faceAngle [f_update_air_without_turn; f_act_slide_kick;f_act_jump_kick] &&
 none _m _vel [f_update_air_with_turn;f_update_air_without_turn] &&
 C.matches (C.events (C.destinations _set_mario_action) (fn_body f_act_slide_kick)) [16779404;8389722;16910512] &&
 C.matches (C.events (C.destinations _set_mario_action) (fn_body f_act_jump_kick)) [67110001].
Import jp_mario_step.
Definition step_ok := none _m _vel [f_mario_update_moving_sand;f_mario_update_windy_ground;
 f_perform_ground_quarter_step;f_perform_ground_step].
End JP.
Module US.
Import us_mario.
Definition start_ok := init _m _vel _action f_set_mario_action_airborne.
Import us_mario_actions_moving.
Definition slide_ok := ground _m _vel _update_sliding _update_sliding_angle
 f_common_slide_action_with_jump f_update_sliding_angle f_update_sliding f_common_slide_action.
Import us_mario_actions_airborne.
Definition air_ok :=
 called _update_air_without_turn f_act_slide_kick &&
 called _update_air_without_turn f_act_jump_kick &&
 called _update_air_without_turn f_common_air_action_step &&
 called _update_air_with_turn f_act_butt_slide_air &&
 none _m _faceAngle [f_update_air_without_turn; f_act_slide_kick;f_act_jump_kick] &&
 none _m _vel [f_update_air_with_turn;f_update_air_without_turn] &&
 C.matches (C.events (C.destinations _set_mario_action) (fn_body f_act_slide_kick)) [16779404;8389722;16910512] &&
 C.matches (C.events (C.destinations _set_mario_action) (fn_body f_act_jump_kick)) [67110001].
Import us_mario_step.
Definition step_ok := none _m _vel [f_mario_update_moving_sand;f_mario_update_windy_ground;
 f_perform_ground_quarter_step;f_perform_ground_step].
End US.

Definition source := JP.start_ok=true /\ JP.slide_ok=true /\ JP.air_ok=true /\ JP.step_ok=true /\
 US.start_ok=true /\ US.slide_ok=true /\ US.air_ok=true /\ US.step_ok=true.
Lemma source_ok : source.
Proof. unfold source. repeat match goal with |- _ /\ _ => split end. all: vm_compute;reflexivity. Qed.

Definition roofs d := forallb (fun u=>match u with
 | Some t=>(B.high B.px t <? 0) || (B.high B.z t <=? 1715) | _=>false end)
 (S.group S.downward (S.whole d))=true.
Lemma roofs_ok : roofs E.jp /\ roofs E.us.
Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Definition clear d := forall i t x y z,
 S.is_face S.downward d i t -> E.projected t x y z -> 0<=x ->1716<=z -> False.
Lemma clear_ok d : roofs d -> clear d.
Proof.
 intros H i t x y z F Q X Z0. unfold roofs in H. rewrite forallb_forall in H.
 specialize (H _ (S.member _ _ _ _ F)).
 change (((B.high B.px t <? 0)%Z || (B.high B.z t <=? 1715)%Z) = true) in H.
 rewrite orb_true_iff,Z.ltb_lt,Z.leb_le in H.
 destruct (G.project _ _ _ _ Q) as [A [_ [B0 _]]]. unfold G.spans in A,B0.
 destruct H as [H|H];[apply IZR_lt in H|apply IZR_le in H];lra.
Qed.

(** (Age at rebound, facing) from rebound19forward.csv and rebound19extra.csv. *)
Local Open Scope Z_scope.
Definition poses : list (Z*Z) := [
 (3,29025);(3,29353);(3,29381);(3,29625);(3,29369);(2,29898);
 (2,29903);(3,29157);(3,29157);(3,28952);(3,29045);(3,29257);
 (3,29019);(3,29037);(3,29042);(3,29037);(3,29039);(2,30080);
 (2,32573);(1,30403);(1,32027);(1,30463);(1,32103);(1,31750);
 (1,-32321);(1,32583);(1,-32271);(1,-32707);(2,-32328);(1,-31328);
 (1,-31686);(2,30524);(2,30352);(1,-32364);(1,-32007);(1,-32386);
 (1,-32665);(1,32355);(2,31313);(2,32717);(2,31468)].
Definition matchages := map Rebound19Cells.age Rebound19Cells.rows =
 flat_map (fun p=>repeat (fst p) 4) poses.
Definition sector (p:Z*Z) :=
 let a:=snd p in ((28952<=?a) && (a<=?32767)) || ((-32768<=?a) && (a<=? -31328)).
Definition table := length poses=41%nat /\ matchages /\ forallb sector poses=true /\
 nth_error poses 29=Some (1,-31328).
Lemma listed : table.
Proof. unfold table,matchages. repeat match goal with |- _ /\ _ => split end. all: vm_compute;reflexivity. Qed.
Definition turn_cost := forall p delta k n, In p poses -> -16<=delta<=16 ->
 let change:= -23216-(snd p+delta)+65536*k in
 Z.abs change<=513*n -> 8096<=Z.abs change /\ 16<=n.
Lemma lower : turn_cost.
Proof.
 intros [age a] delta k n I D. destruct listed as [_ [_ [H _]]].
 rewrite forallb_forall in H. specialize (H _ I). unfold sector in H. cbn [snd] in H.
 rewrite orb_true_iff,!andb_true_iff,!Z.leb_le in H.
 cbn [snd]. cbv zeta. intro Y. destruct H;destruct (Z_le_gt_dec k 0);lia.
Qed.
Definition boundary := source /\ C.boundary /\ Height868.slide_stores=true /\
 FreshSlide.boundary /\ AirSteering.air_code=true /\ clear E.jp /\ clear E.us /\ table /\ turn_cost.
Theorem checked : boundary.
Proof.
 exact (conj source_ok (conj C.checked (conj Height868.stores_ok
  (conj FreshSlide.checked (conj AirSteering.air_code_ok
   (conj (clear_ok _ (proj1 roofs_ok)) (conj (clear_ok _ (proj2 roofs_ok))
   (conj listed lower)))))))).
Qed.
End LiftEntry.
Theorem lift_entry_checked : LiftEntry.boundary.
Proof. exact LiftEntry.checked. Qed.
