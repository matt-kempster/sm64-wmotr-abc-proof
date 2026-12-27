(** The western landing choice after 1040. Check the two generated
    landing branches and the gravity operands separately from the JP
    controller histories. No hypothesis that a particular landing occurs. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step
  us_mario_actions_airborne jp_mario_actions_airborne.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Source RailGate Mesh GroundSource GroundSpeed
  FrontData Aim1001 YawDynamics.
Import ListNotations.
Local Open Scope Z_scope.

Module Landing1494.
Local Notation bits := YawDynamics.bits.
Definition int_eq i n := Int.eq i (Int.repr n).
Definition yslot m vel e :=
  match e with
  | Ederef (Ebinop Oadd arr (Econst_int i _) _) _ =>
    Aim1001.member m vel arr && int_eq i 1
  | _ => false end.

Definition landed m st vel floor normal y setter s :=
 match s with
 | Ssequence
    (Ssequence
      (Ssequence
        (Sset i a)
        (Sifthenelse (Ebinop Oeq (Etempvar j _) (Econst_int o _) _)
         (Ssequence (Sset k b)
          (Sset l (Ecast (Ebinop Olt (Etempvar k' _) (Econst_single u _) _) _)))
         (Sset l' (Econst_int z _))))
      (Sifthenelse (Etempvar l'' _)
        (Ssequence (Sset p f)
          (Ssequence
            (Sset t (Efield (Efield (Ederef (Etempvar p' _) _) nf _) yf _))
            (Sset r (Ecast (Ebinop Oge (Etempvar t' _) (Econst_single limit _) _) _))))
        (Sset r' (Econst_int w _))))
    (Sifthenelse (Etempvar r'' _)
      (Ssequence
        (Ssequence (Sset d c) (Sassign e (Ebinop Odiv
          (Eunop Oneg (Etempvar d' _) _) (Econst_single two _) _)))
        (Sassign a' (Econst_int one _)))
      (Scall None (Evar setid _)
        [Etempvar m' _; Econst_int action _; Econst_int arg _])) =>
    Aim1001.member m st a && Pos.eqb i j && int_eq o 0 &&
    yslot m vel b && Pos.eqb k k' && bits u 0 && int_eq z 0 &&
    Pos.eqb l l' && Pos.eqb l l'' && Aim1001.member m floor f &&
    Pos.eqb p p' && Pos.eqb nf normal && Pos.eqb yf y && Pos.eqb t t' &&
    bits limit 1065098332 && Pos.eqb r r' && Pos.eqb r r'' && int_eq w 0 &&
    yslot m vel c && yslot m vel e && Pos.eqb d d' && bits two 1073741824 &&
    Aim1001.member m st a' && int_eq one 1 && Pos.eqb setid setter &&
    Pos.eqb m m' && int_eq action 8651858 && int_eq arg 0
 | _ => false end.

Definition check m st vel floor normal y setter air fn :=
 match fn_body fn with
 | Ssequence _ (Ssequence _
   (Ssequence
     (Ssequence
       (Scall (Some a) (Evar f _) [Etempvar p _; Econst_int i _])
       (Sswitch (Etempvar b _) (LScons (Some 1) (Ssequence s _) _))) _)) =>
    Pos.eqb a b && Pos.eqb f air && Pos.eqb m p && int_eq i 0 &&
    landed m st vel floor normal y setter s
 | _ => false end.

(** The A-down and rising-speed part of should_strengthen_gravity_for_jump_ascent.
    Its two earlier flag guards must also permit the test. *)
Definition ascent m input vel action s :=
 match s with
 | Ssequence
    (Ssequence (Sset a p)
      (Sifthenelse (Eunop Onotbool
                    (Ebinop Oand (Etempvar a' _) (Econst_int mask _) _) _)
        (Ssequence (Sset b q) (Sset c (Ecast
          (Ebinop Ogt (Etempvar b' _) (Econst_single limit _) _) _)))
        (Sset c' (Econst_int z _))))
    (Sifthenelse (Etempvar c'' _)
      (Ssequence (Sset d f)
       (Sreturn (Some (Ebinop One
         (Ebinop Oand (Etempvar d' _) (Ebinop Oshl (Econst_int one _)
           (Econst_int idx _) _) _) (Econst_int zero _) _)))) Sskip) =>
     Aim1001.member m input p && Pos.eqb a a' && int_eq mask 128 &&
     yslot m vel q && Pos.eqb b b' && bits limit 1101004800 &&
     Pos.eqb c c' && Pos.eqb c c'' && int_eq z 0 &&
     Aim1001.member m action f && Pos.eqb d d' && int_eq one 1 &&
     int_eq idx 25 && int_eq zero 0
 | _ => false end.
Definition quarter m vel test s :=
 match s with
 | Ssequence (Scall (Some r) (Evar f _) [Etempvar p _])
    (Sifthenelse (Etempvar b _)
      (Ssequence (Sset a v) (Sassign w (Ebinop Odiv
         (Etempvar a' _) (Econst_single k _) _))) _) =>
   Pos.eqb f test && Pos.eqb p m && Pos.eqb r b && Pos.eqb a a' &&
   yslot m vel v && yslot m vel w && bits k 1082130432
 | _ => false end.
Definition ordinary m vel s :=
 match s with
 | Ssequence (Sset a v) (Sassign w (Ebinop Osub (Etempvar a' _) (Econst_single k _) _)) =>
   Pos.eqb a a' && yslot m vel v && yslot m vel w && bits k 1082130432
 | _ => false end.

Module JP.
Definition source :=
  let air :=
    let f := jp_mario_actions_airborne.f_act_butt_slide_air in
    check jp_mario_actions_airborne._m jp_mario_actions_airborne._actionState
      jp_mario_actions_airborne._vel jp_mario_actions_airborne._floor
      jp_mario_actions_airborne._normal jp_mario_actions_airborne._y
      jp_mario_actions_airborne._set_mario_action jp_mario_actions_airborne._perform_air_step f in
  air.
Import jp_mario_step.
Definition gravity :=
  occurs (ascent _m _input _vel _action) (fn_body f_should_strengthen_gravity_for_jump_ascent) &&
  occurs (quarter _m _vel _should_strengthen_gravity_for_jump_ascent) (fn_body f_apply_gravity) &&
  occurs (ordinary _m _vel) (fn_body f_apply_gravity).
End JP.
Module US.
Definition source :=
  let air :=
    let f := us_mario_actions_airborne.f_act_butt_slide_air in
    check us_mario_actions_airborne._m us_mario_actions_airborne._actionState
      us_mario_actions_airborne._vel us_mario_actions_airborne._floor
      us_mario_actions_airborne._normal us_mario_actions_airborne._y
      us_mario_actions_airborne._set_mario_action us_mario_actions_airborne._perform_air_step f in
  air.
Import us_mario_step.
Definition gravity :=
  occurs (ascent _m _input _vel _action) (fn_body f_should_strengthen_gravity_for_jump_ascent) &&
  occurs (quarter _m _vel _should_strengthen_gravity_for_jump_ascent) (fn_body f_apply_gravity) &&
  occurs (ordinary _m _vel) (fn_body f_apply_gravity).
End US.

(** Check the entire list against the generated level initializers. Missing
    faces fail the check. normal_y assumes correctly rounded sqrtf. *)
Definition region := [1023;1028;1029;1032;1033;1173;1174] ++
  map Z.of_nat (seq 1476 31).
Definition good : list Z := [1173;1174;1476;1499;1502].
Definition grades d :=
 PSSMesh.headers d && forallb (fun i =>
   match PSSMesh.face d i with
   | None => false
   | Some t =>
     Bool.eqb (Float32.cmp Cge (normal_y (PSSMesh.normal t)) (word 1065098332))
       (existsb (Z.eqb i) good)
   end) region.

Definition rebound v := Float32.div (Float32.neg v) (word 1073741824).
Definition next (held : bool) v :=
 if negb held && Float32.cmp Cgt v (word 1101004800)
 then Float32.div v (word 1082130432) else Float32.sub v (word 1082130432).
Definition values :=
 let old := rebound (single_int (-40)) in
 let tip := rebound (single_int (-48)) in
 FrontData.same old (single_int 20) &&
 FrontData.same (next false old) (single_int 16) &&
 FrontData.same (next true old) (single_int 16) &&
 FrontData.same tip (single_int 24) &&
 FrontData.same (next false tip) (single_int 6) &&
 FrontData.same (next true tip) (single_int 20).

Definition boundary :=
 ground_source = true /\ JP.source = true /\ US.source = true /\
 JP.gravity = true /\ US.gravity = true /\
 grades (gvar_init jp_pss_collision.v_pss_seg7_collision) = true /\
 grades (gvar_init us_pss_collision.v_pss_seg7_collision) = true /\ values = true.
Theorem checked : boundary.
Proof.
  split; [exact ground_source_checked|].
  repeat split; vm_compute; reflexivity.
Qed.
End Landing1494.
Theorem landing_1494_checked : Landing1494.boundary.
Proof. exact Landing1494.checked. Qed.
