(** The JP and US common landing update, up to but excluding the ground
    step. The caller must have got past the landing cancellation checks. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Errors Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source FastReset GroundChoice RailGate.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module NeutralLanding.
Module M := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Module F := FastReset.
Module G := GroundChoice.

Definition single k := Econst_single (word k) tfloat.
Definition vertical :=
  Ederef (Ebinop Oadd (G.field M._vel (tarray tfloat 3))
    (G.lit 1) (tptr tfloat)) tfloat.
Definition apply_speed name k :=
  Scall None (Evar name (Tfunction [F.ptr;tfloat] tint cc_default))
    [F.mario;single k].
Definition threshold := word 1098907648.
Definition selection :=
  Ssequence (Sset M._t'11 F.input)
    (Sifthenelse (G.bit M._t'11 1)
      (apply_speed M._apply_landing_accel 1065017672)
      (Ssequence (Sset M._t'12 G.velocity)
        (Sifthenelse (Ebinop Oge (Etempvar M._t'12 tfloat)
                             (Econst_single threshold tfloat) tint)
          (apply_speed M._apply_slope_decel 1073741824)
          (Sassign vertical (single 0))))).
Definition ground :=
  Scall (Some M._t'1) (Evar M._perform_ground_step (Tfunction [F.ptr] tint cc_default))
    [F.mario].
Definition handler f := exists test tail,
  fn_body f = Ssequence selection (Ssequence (Ssequence ground test) tail).
Definition caller f := exists guards,
  fn_body f = Ssequence guards
    (Ssequence (Scall None (Evar M._common_landing_action
       (Tfunction [F.ptr;tshort;tuint] tuint cc_default))
         [F.mario; G.lit 87; G.lit 16779404]) (G.ret 0)).

Definition layout (ge : genv) :=
  exists co, (ge : composite_env) ! M._MarioState = Some co /\
    field_offset ge M._input (co_members co) = OK (2,Full) /\
    field_offset ge M._vel (co_members co) = OK (72,Full) /\
    field_offset ge M._forwardVel (co_members co) = OK (84,Full).

Definition preserves (m n : mem) b :=
  Mem.load Mfloat32 n b 72 = Mem.load Mfloat32 m b 72 /\
  Mem.load Mfloat32 n b 80 = Mem.load Mfloat32 m b 80 /\
  Mem.load Mfloat32 n b 84 = Mem.load Mfloat32 m b 84 /\
  Mem.load Mint16signed n b 46 = Mem.load Mint16signed m b 46.

Definition effect :=
  forall ge le m b flags v,
    layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint flags) ->
    Int.and flags Int.one = Int.zero ->
    Mem.load Mfloat32 m b 84 = Some (Vsingle v) ->
    Float32.cmp Cge v threshold = false ->
    Mem.valid_access m Mfloat32 b 76 Writable ->
    exists le' m', exec_stmt function_entry2 ge empty_env le m selection E0 le' m' Out_normal /\
      Mem.store Mfloat32 m b 76 (Vsingle (word 0)) = Some m' /\ preserves m m' b.

Lemma run : effect.
Proof.
  intros ge le m b flags v (co&C&I&Vel&Speed) P L Q S V W.
  destruct (Mem.valid_access_store _ _ _ _ (Vsingle (word 0)) W) as [m' Store].
  eexists. exists m'. split.
  - unfold selection.
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + apply exec_Sset. eapply F.read_input; [exists co;auto|exact P|exact L].
    + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
      * eapply eval_Ebinop with (v1:=Vint flags) (v2:=Vint Int.one).
        -- apply eval_Etempvar. apply PTree.gss.
        -- constructor.
        -- change (Some (Vint (Int.and flags Int.one)) = Some (Vint Int.zero)). now rewrite Q.
      * reflexivity.
      * eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
        -- eapply exec_Sset with (v:=Vsingle v).
           eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 84)) (bf:=Full).
           ++ unfold G.velocity, G.field. eapply eval_Efield_struct with (co:=co).
              ** eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar|apply deref_loc_copy;reflexivity].
                 rewrite PTree.gso by discriminate. exact P.
              ** reflexivity.
              ** exact C.
              ** exact Speed.
           ++ eapply deref_loc_value with (chunk:=Mfloat32); [reflexivity|exact S].
        -- eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
           ++ eapply eval_Ebinop with (v1:=Vsingle v) (v2:=Vsingle threshold).
              ** apply eval_Etempvar. apply PTree.gss.
              ** constructor.
              ** change (Some (Val.of_bool (Float32.cmp Cge v threshold)) = Some (Vint Int.zero)).
                 now rewrite V.
           ++ reflexivity.
           ++ eapply exec_Sassign with (loc:=b) (ofs:=Ptrofs.repr 76) (bf:=Full)
                (v2:=Vsingle (word 0)) (v:=Vsingle (word 0)).
              ** apply eval_Ederef.
                 eapply eval_Ebinop with (v1:=Vptr b (Ptrofs.repr 72)) (v2:=Vint Int.one).
                 --- eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 72)) (bf:=Full).
                     +++ unfold G.field. eapply eval_Efield_struct with (co:=co).
                         *** eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar|apply deref_loc_copy; reflexivity].
                             repeat rewrite PTree.gso by discriminate. exact P.
                         *** reflexivity.
                         *** exact C.
                         *** exact Vel.
                     +++ apply deref_loc_reference. reflexivity.
                 --- constructor.
                 --- reflexivity.
              ** constructor.
              ** reflexivity.
              ** eapply assign_loc_value with (chunk:=Mfloat32); [reflexivity|exact Store].
  - split; [exact Store|]. unfold preserves. repeat split;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (simpl;lia); reflexivity.
Qed.

Definition boundary :=
  handler M.f_common_landing_action /\ handler U.f_common_landing_action /\
  caller M.f_act_freefall_land /\ caller U.f_act_freefall_land /\ effect.
Theorem checked : boundary.
Proof.
  unfold boundary. split; [do 2 eexists;reflexivity|]. split; [do 2 eexists;reflexivity|].
  split; [eexists;reflexivity|]. split; [eexists;reflexivity|exact run].
Qed.
End NeutralLanding.
Theorem neutral_landing_checked : NeutralLanding.boundary.
Proof. exact NeutralLanding.checked. Qed.
