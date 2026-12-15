(** JP and US input handling on the fast return. This is a local Clight
    execution, starting after the floor-class query. It does not prove
    persistence of the camera request or execute the terrain queries. *)
From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Errors Events
  Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require us_mario jp_mario
  us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Source.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module FastReset.
Module M := jp_mario_actions_moving.

(** Read the relevant section of update_mario_inputs in each generated
    program. The camera request and action eligibility guard the OR into
    the input field. This check is syntactic. *)
Definition field_on_m (f : ident) (e : expr) :=
  match e with
  | Efield (Ederef (Etempvar p _) _) f' _ => Pos.eqb p M._m && Pos.eqb f f'
  | _ => false
  end.

Definition request (s : statement) :=
  match s with
  | Ssequence (Sset cam (Evar flags _))
      (Sifthenelse (Ebinop Oand (Etempvar cam' _) (Econst_int mask _) _)
        (Ssequence (Sset act a)
          (Sifthenelse (Ebinop Oand (Etempvar act' _)
             (Ebinop Oshl (Econst_int one _) (Econst_int shift _) _) _)
            (Ssequence (Sset old src)
              (Sassign dst (Ebinop Oor (Etempvar old' _) (Econst_int bit _) _)))
            _)) Sskip) =>
    Pos.eqb flags jp_mario._gCameraMovementFlags && Pos.eqb cam cam' &&
    Int.eq mask (Int.repr 8192) && Pos.eqb act act' && field_on_m M._action a &&
    Int.eq one Int.one && Int.eq shift (Int.repr 26) &&
    field_on_m M._input src && field_on_m M._input dst && Pos.eqb old old' &&
    Int.eq bit (Int.repr 16)
  | _ => false
  end.

Definition sources :=
  occurs request (fn_body us_mario.f_update_mario_inputs) &&
  occurs request (fn_body jp_mario.f_update_mario_inputs).

Definition ptr := tptr (Tstruct M._MarioState noattr).
Definition mario := Etempvar M._m ptr.
Definition input := Efield (Ederef mario (Tstruct M._MarioState noattr)) M._input tushort.
Definition bit := Int.repr 16.
Definition cond tmp :=
  Eunop Onotbool (Ebinop Oand (Etempvar tmp tushort) (Econst_int bit tint) tint) tint.
Definition guarded tmp choices :=
  Ssequence (Sset tmp input) (Sifthenelse (cond tmp) choices Sskip).
Definition speed ret :=
  Scall (Some ret)
    (Evar M._update_decelerating_speed (Tfunction [ptr] tint cc_default)) [mario].

Lemma masked raw : Int.and (Int.or raw bit) bit = bit.
Proof.
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and, Int.bits_or by assumption. destruct (Int.testbit bit i), (Int.testbit raw i); reflexivity.
Qed.

Definition layout (ge : genv) :=
  exists co, (ge : composite_env) ! M._MarioState = Some co /\
    field_offset ge M._input (co_members co) = OK (2,Full).

Lemma read_input (ge : genv) le mem block flags :
  layout ge -> le ! M._m = Some (Vptr block Ptrofs.zero) ->
  Mem.load Mint16unsigned mem block 2 = Some (Vint flags) ->
  eval_expr ge empty_env le mem input (Vint flags).
Proof.
  intros (co&Hco&Hoff) Hm Hload.
  eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 2)) (bf:=Full).
  - unfold input, mario, ptr. eapply eval_Efield_struct with (co:=co).
    + eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; exact Hm|].
      apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact Hco.
    + exact Hoff.
  - eapply deref_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact Hload].
Qed.

Lemma false_guard (ge : genv) le mem tmp raw :
  eval_expr ge empty_env (PTree.set tmp (Vint (Int.or raw bit)) le) mem
    (cond tmp) (Vint Int.zero).
Proof.
  unfold cond. eapply eval_Eunop with (v1:=Vint bit).
  - eapply eval_Ebinop with (v1:=Vint (Int.or raw bit)) (v2:=Vint bit).
    + apply eval_Etempvar. apply PTree.gss.
    + constructor.
    + change (Some (Vint (Int.and (Int.or raw bit) bit)) = Some (Vint bit)).
      now rewrite masked.
  - reflexivity.
Qed.

(** Anchor both ends in f_act_decelerating. Any caller continuation and
    memory satisfying the field load work. Only the scratch input temp
    changes. The next statement is the real speed call, before execution
    of the call itself. *)
Definition skip_to_speed f tmp choices ret test tail :=
  forall (ge : genv) le mem block raw k,
    layout ge -> le ! M._m = Some (Vptr block Ptrofs.zero) ->
    Mem.load Mint16unsigned mem block 2 = Some (Vint (Int.or raw bit)) ->
    @Smallstep.star _ _ Clight.step2 ge
      (State f (Ssequence (guarded tmp choices)
        (Ssequence (Ssequence (speed ret) test) tail)) k empty_env le mem) E0
      (State f (speed ret) (Kseq test (Kseq tail k)) empty_env
        (PTree.set tmp (Vint (Int.or raw bit)) le) mem).

Lemma execute f tmp choices ret test tail :
  skip_to_speed f tmp choices ret test tail.
Proof.
  intros ge le mem block raw k H P V. unfold guarded.
  eapply star_left; [apply step_seq| |reflexivity].
  eapply star_left; [apply step_seq| |reflexivity].
  eapply star_left; [apply step_set; eapply read_input; eassumption| |reflexivity].
  eapply star_left; [apply step_skip_seq| |reflexivity].
  eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false).
    + apply false_guard.
    + reflexivity.
  - eapply star_left; [apply step_skip_seq| |reflexivity].
    eapply star_left; [apply step_seq| |reflexivity].
    eapply star_left; [apply step_seq| |reflexivity]. apply star_refl.
  - reflexivity.
Qed.

(** Check which action choices are inside the branch being bypassed. *)
Definition calls (name : ident) (s : statement) :=
  match s with
  | Scall _ (Evar f _) [_] => Pos.eqb f name
  | _ => false
  end.
Definition changes_to (action : Z) (s : statement) :=
  match s with
  | Scall _ (Evar f _) [_; Econst_int a _; Econst_int arg _] =>
    Pos.eqb f M._set_mario_action && Int.eq a (Int.repr action) && Int.eq arg Int.zero
  | _ => false
  end.
Definition bypassed choices :=
  occurs (calls M._should_begin_sliding) choices &&
  occurs (calls M._set_jump_from_landing) choices &&
  occurs (calls M._check_ground_dive_or_punch) choices &&
  occurs (changes_to 67109952) choices &&  (* ACT_WALKING *)
  occurs (changes_to 75531353) choices.     (* ACT_CROUCH_SLIDE *)

Definition actual f :=
  exists pre tmp choices ret test tail,
    fn_body f = Ssequence pre (Ssequence (guarded tmp choices)
      (Ssequence (Ssequence (speed ret) test) tail)) /\
    bypassed choices = true /\ skip_to_speed f tmp choices ret test tail.

Definition boundary :=
  sources = true /\
  actual us_mario_actions_moving.f_act_decelerating /\
  actual jp_mario_actions_moving.f_act_decelerating.

Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|].
  split; unfold actual; do 6 eexists; split; [reflexivity| |reflexivity| ].
  - split; [vm_compute; reflexivity|apply execute].
  - split; [vm_compute; reflexivity|apply execute].
Qed.
End FastReset.
