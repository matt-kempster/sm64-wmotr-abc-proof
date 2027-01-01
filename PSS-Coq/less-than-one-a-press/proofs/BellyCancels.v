(** The guard before the moving-action dispatcher. Execute its entire
    generated body, not the quicksand call or any prior interaction. *)
From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
 Errors Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving
 jp_mario_step us_mario_step.
From PSS.Proofs Require Import Source FastReset FlagPoll.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module BellyCancels.
Import jp_mario_actions_moving.

Definition layout (ge : genv) :=
 exists co, (ge : composite_env) ! _MarioState = Some co /\
  field_offset ge _pos (co_members co) = OK (60,Full) /\
  field_offset ge _waterLevel (co_members co) = OK (118,Full) /\
  field_offset ge _action (co_members co) = OK (12,Full) /\
  field_offset ge _input (co_members co) = OK (2,Full) /\
  field_offset ge _health (co_members co) = OK (174,Full).

Definition stomach := Int.repr 9176147.
Definition passes f :=
 forall ge le m b y water flags health,
 layout ge -> le ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mfloat32 m b 64 = Some (Vsingle y) ->
 Mem.load Mint16signed m b 118 = Some (Vint water) ->
 Mem.load Mint32 m b 12 = Some (Vint stomach) ->
 Mem.load Mint16unsigned m b 2 = Some (Vint flags) ->
 Mem.load Mint16signed m b 174 = Some (Vint health) ->
 Float32.cmp Clt y (Float32.of_int (Int.sub water (Int.repr 100))) = false ->
 Int.and flags (Int.repr 1024) = Int.zero ->
 Int.and flags (Int.repr 64) = Int.zero ->
 Int.lt health (Int.repr 256) = false ->
 exists le', exec_stmt function_entry2 ge empty_env le m (fn_body f)
      E0 le' m (Out_return (Some (Vint Int.zero,tint))).

Local Ltac seq0 := eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
Local Ltac tmp0 :=
 apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; apply PTree.gss.
Local Ltac field0 co typ ptr ofs :=
 eapply eval_Efield_struct with (co:=co);
 [eapply eval_Elvalue;
  [apply eval_Ederef; apply eval_Etempvar;
   repeat rewrite PTree.gso by discriminate; exact ptr
  |apply deref_loc_copy; reflexivity]
 |reflexivity|exact typ|exact ofs].
Local Ltac load0 co typ ptr off field k value read :=
 eapply exec_Sset with (v:=value);
 eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr off)) (bf:=Full);
 [field0 co typ ptr field
 |eapply deref_loc_value with (chunk:=k);[reflexivity|exact read]].
Local Ltac mortal :=
 eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true);
 [eapply eval_Eunop with (v1:=Vint Int.zero);
   [eapply eval_Ebinop with (v1:=Vint stomach) (v2:=Vint (Int.repr 131072));
     [tmp0|eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint (Int.repr 17));
        [constructor|constructor|reflexivity]|reflexivity]
   |reflexivity]
 |reflexivity|].
Local Ltac clear_bit flags mask fact :=
 eapply eval_Ebinop with (v1:=Vint flags) (v2:=Vint (Int.repr mask));
 [tmp0|constructor
 |change (Some (Vint (Int.and flags (Int.repr mask))) = Some (Vint Int.zero));
  now rewrite fact].

Lemma run : passes f_check_common_moving_cancels.
Proof.
 intros ge le m b y water flags health (co&C&Y&W&A&I&H)
   P Ly Lw La Li Lh Dry Stable Tall Alive.
 eexists. cbn [fn_body f_check_common_moving_cancels].
 seq0.
 - seq0.
   + eapply exec_Sset with (v:=Vsingle y).
     eapply eval_Elvalue with (ofs:=Ptrofs.repr 64) (bf:=Full).
     * apply eval_Ederef.
       eapply eval_Ebinop with (v1:=Vptr b (Ptrofs.repr 60)) (v2:=Vint Int.one).
       -- eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 60)) (bf:=Full).
          ++ field0 co C P Y.
          ++ apply deref_loc_reference. reflexivity.
       -- constructor.
       -- reflexivity.
     * eapply deref_loc_value with (chunk:=Mfloat32);[reflexivity|exact Ly].
   + seq0.
     * load0 co C P 118 W Mint16signed (Vint water) Lw.
     * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
       -- eapply eval_Ebinop with (v1:=Vsingle y) (v2:=Vint (Int.sub water (Int.repr 100))).
          ++ tmp0.
          ++ eapply eval_Ebinop with (v1:=Vint water) (v2:=Vint (Int.repr 100));
               [tmp0|constructor|reflexivity].
          ++ change (Some (Val.of_bool (Float32.cmp Clt y
               (Float32.of_int (Int.sub water (Int.repr 100))))) = Some (Vint Int.zero)).
             now rewrite Dry.
       -- reflexivity.
       -- constructor.
 - seq0.
   + seq0.
     * seq0.
       -- load0 co C P 12 A Mint32 (Vint stomach) La.
       -- mortal. seq0.
          ++ load0 co C P 2 I Mint16unsigned (Vint flags) Li.
          ++ eapply exec_Sset with (v:=Vint Int.zero).
             eapply eval_Ecast with (v1:=Vint Int.zero);
               [clear_bit flags 1024 Stable|reflexivity].
     * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
         [tmp0|reflexivity|constructor].
   + seq0.
     * seq0.
       -- load0 co C P 2 I Mint16unsigned (Vint flags) Li.
       -- eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
            [clear_bit flags 64 Tall|reflexivity|constructor].
     * seq0.
       -- seq0.
          ++ load0 co C P 12 A Mint32 (Vint stomach) La.
          ++ mortal. seq0.
             ** load0 co C P 174 H Mint16signed (Vint health) Lh.
             ** eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
                --- eapply eval_Ebinop with (v1:=Vint health) (v2:=Vint (Int.repr 256)).
                    +++ tmp0.
                    +++ constructor.
                    +++ change (Some (Val.of_bool (Int.lt health (Int.repr 256))) = Some (Vint Int.zero)).
                        now rewrite Alive.
                --- reflexivity.
                --- constructor.
       -- apply exec_Sreturn_some. constructor.
Qed.

(** Check call order and the selected switch arm separately. *)
Definition gate fn s :=
 match s with
 | Ssequence (Scall (Some v) (Evar g _) (Etempvar m _ :: _))
      (Sifthenelse (Etempvar t _) (Sreturn (Some (Econst_int r _))) Sskip) =>
   Pos.eqb g fn && Pos.eqb m _m && Pos.eqb t v && Int.eq r Int.one
 | _ => false end.
Definition dispatcher f :=
 match fn_body f with
 | Ssequence first (Ssequence second (Ssequence branch _)) =>
   gate _check_common_moving_cancels first && gate _mario_update_quicksand second &&
   FlagPoll.dispatch _action 9176147 _act_stomach_slide branch
 | _ => false end.

(** On ordinary terrain the selected arm clears quicksand depth and
    breaks. Check the link from m->floor->type and the following return.
    This is a syntax check, distinct from [run] above. *)
Module J := jp_mario_step.
Definition clears s :=
 match s with
 | Sassign target (Econst_single v _) =>
   FastReset.field_on_m J._quicksandDepth target && Int.eq (Float32.to_bits v) Int.zero
 | _ => false end.
Definition depth_guard s :=
 match s with
 | Ssequence (Sset v src)
     (Sifthenelse (Ebinop Olt (Etempvar t _) (Econst_single bound _) _)
       (Sassign target (Econst_single out _)) Sskip) =>
   Pos.eqb v t && FastReset.field_on_m J._quicksandDepth src &&
   FastReset.field_on_m J._quicksandDepth target &&
   Int.eq (Float32.to_bits bound) (Int.repr 1066192077) &&
   Int.eq (Float32.to_bits out) (Int.repr 1066192077)
 | _ => false end.
Definition quicksand_default f :=
 match fn_body f with
 | Ssequence (Ssequence (Sset a src)
      (Sifthenelse (Ebinop Oand (Etempvar b _)
        (Ebinop Oshl (Econst_int one _) (Econst_int n _) _) _)
        clear (Ssequence clamp (Ssequence (Sset p floor)
          (Ssequence (Sset k (Efield (Ederef (Etempvar q _) _) field _))
            (Sswitch (Etempvar j _) cases))))))
      (Sreturn (Some (Econst_int r _))) =>
    FastReset.field_on_m J._action src && Pos.eqb a b &&
    Int.eq one Int.one && Int.eq n (Int.repr 16) &&
    Int.eq (Int.and stomach (Int.repr 65536)) Int.zero &&
    clears clear && depth_guard clamp &&
    FastReset.field_on_m J._floor floor && Pos.eqb p q &&
    Pos.eqb field J._type && Pos.eqb k j && Int.eq r Int.zero &&
    match select_switch 0 cases with
    | LScons None (Ssequence reset Sbreak) LSnil => clears reset
    | _ => false end
 | _ => false end.

Definition boundary :=
 quicksand_default J.f_mario_update_quicksand=true /\
 quicksand_default us_mario_step.f_mario_update_quicksand=true /\
 dispatcher f_mario_execute_moving_action=true /\
 dispatcher us_mario_actions_moving.f_mario_execute_moving_action=true /\
 passes f_check_common_moving_cancels /\
 passes us_mario_actions_moving.f_check_common_moving_cancels.
Lemma checked : boundary.
Proof. do 4 (split;[vm_compute;reflexivity|]).
 split;exact run.
Qed.
End BellyCancels.

Theorem belly_cancels_checked : BellyCancels.boundary.
Proof. exact BellyCancels.checked. Qed.
