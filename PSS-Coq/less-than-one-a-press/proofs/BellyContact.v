(** Pre-dispatch interactions on the return climb. The object loop and
    the kick detector are distinct gates. Check both in the generated
    sources, even for a window with zero collided-object types. *)
From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
 Events Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_interaction us_interaction.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module BellyContact.
Import jp_interaction.

Definition ptr := tptr (Tstruct _MarioState noattr).
Definition mario := Etempvar _m ptr.
Definition field i := Efield (Ederef mario (Tstruct _MarioState noattr)) i tuint.
Definition lit n := Econst_int (Int.repr n) tint.
Definition work dispatch :=
 Ssequence (Ssequence (Sset _t'18 (field _action))
   (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar _t'18 tuint)
       (Ebinop Oshl (lit 1) (lit 12) tint) tuint) tint)
     (Ssequence (Sset _t'19 (field _collidedObjInteractTypes))
       (Sset _t'4 (Ecast (Ebinop One (Etempvar _t'19 tuint) (lit 0) tint) tbool)))
     (Sset _t'4 (lit 0))))
   (Sifthenelse (Etempvar _t'4 tint) dispatch Sskip).
Definition stomach := Vint (Int.repr 9176147).
Definition no_objects s :=
 forall ge e l m,
 eval_expr ge e l m (field _action) stomach ->
 eval_expr ge e (PTree.set _t'18 stomach l) m (field _collidedObjInteractTypes) (Vint Int.zero) ->
 exists l', exec_stmt function_entry2 ge e l m s E0 l' m Out_normal.
Local Ltac seq0 := eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
Local Ltac tmp0 := apply eval_Etempvar;apply PTree.gss.
Lemma miss dispatch : no_objects (work dispatch).
Proof.
 intros ge e l m A C. unfold work. eexists. seq0.
 - seq0.
   + eapply exec_Sset. exact A.
   + eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true).
     * eapply eval_Eunop with (v1:=Vint Int.zero).
       -- eapply eval_Ebinop with (v1:=stomach) (v2:=Vint (Int.repr 4096)).
          ++ tmp0.
          ++ eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint (Int.repr 12));
             [constructor|constructor|reflexivity].
          ++ reflexivity.
       -- reflexivity.
     * reflexivity.
     * seq0.
       -- eapply exec_Sset. exact C.
       -- eapply exec_Sset with (v:=Vint Int.zero).
          eapply eval_Ecast with (v1:=Vint Int.zero);[|reflexivity].
          eapply eval_Ebinop with (v1:=Vint Int.zero) (v2:=Vint Int.zero);
            [tmp0|constructor|reflexivity].
 - eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
     [tmp0|reflexivity|apply exec_Sskip].
Qed.

Definition mask := Int.repr 7340032.
Definition blows := Ebinop Oor (Ebinop Oor (lit 1048576) (lit 2097152) tint)
 (lit 4194304) tint.
Definition detector push := Ssequence (Sset _t'3 (field _flags))
 (Sifthenelse (Ebinop Oand (Etempvar _t'3 tuint) blows tuint) push Sskip).
Definition inactive s := forall ge e l m flags,
 eval_expr ge e l m (field _flags) (Vint flags) ->
 Int.and flags mask=Int.zero ->
 exec_stmt function_entry2 ge e l m s E0 (PTree.set _t'3 (Vint flags) l) m Out_normal.
Lemma bypass push : inactive (detector push).
Proof.
 intros ge e l m flags A N. unfold detector. seq0.
 - eapply exec_Sset. exact A.
 - eapply exec_Sifthenelse with (v1:=Vint (Int.and flags mask)) (b:=false).
   + eapply eval_Ebinop with (v1:=Vint flags) (v2:=Vint mask).
     * tmp0.
     * eapply eval_Ebinop with (v1:=Vint (Int.repr 3145728)) (v2:=Vint (Int.repr 4194304)).
       -- eapply eval_Ebinop with (v1:=Vint (Int.repr 1048576)) (v2:=Vint (Int.repr 2097152));
            [constructor|constructor|reflexivity].
       -- constructor.
       -- reflexivity.
     * reflexivity.
   + rewrite N. reflexivity.
   + apply exec_Sskip.
Qed.

Definition clear n := Eunop Onotint (lit n) tint.
Definition clear_mask := Ebinop Oand (Ebinop Oand (clear 1048576) (clear 2097152) tint)
 (clear 4194304) tint.
Definition cleared flags := Int.and flags (Int.not mask).
Definition clear_value := Ebinop Oand (Etempvar _t'10 tuint) clear_mask tuint.
Definition scrub := Ssequence (Sset _t'10 (field _flags)) (Sassign (field _flags) clear_value).
Lemma clear_ok ge e l m flags :
 eval_expr ge e (PTree.set _t'10 (Vint flags) l) m clear_value (Vint (cleared flags)) /\
 Int.and (cleared flags) mask=Int.zero.
Proof.
 split.
 - eapply eval_Ebinop with (v1:=Vint flags) (v2:=Vint (Int.not mask)).
   + tmp0.
   + eapply eval_Ebinop with (v1:=Vint (Int.not (Int.repr 3145728)))
       (v2:=Vint (Int.not (Int.repr 4194304))).
     * eapply eval_Ebinop with (v1:=Vint (Int.not (Int.repr 1048576)))
         (v2:=Vint (Int.not (Int.repr 2097152))).
       -- eapply eval_Eunop with (v1:=Vint (Int.repr 1048576));[constructor|reflexivity].
       -- eapply eval_Eunop with (v1:=Vint (Int.repr 2097152));[constructor|reflexivity].
       -- reflexivity.
     * eapply eval_Eunop with (v1:=Vint (Int.repr 4194304));[constructor|reflexivity].
     * reflexivity.
   + reflexivity.
 - unfold cleared. apply Int.same_bits_eq. intros i Hi.
   rewrite !Int.bits_and,Int.bits_not,Int.bits_zero by assumption.
   destruct (Int.testbit flags i),(Int.testbit mask i);reflexivity.
Qed.

Definition call_wall := Scall None
 (Evar _check_kick_or_punch_wall (Tfunction [ptr] tvoid cc_default)) [mario].
Definition shape f := exists init inv loop dec tail,
 fn_body f = Ssequence init (Ssequence inv
   (Ssequence (work loop) (Ssequence dec (Ssequence call_wall (Ssequence scrub tail))))) /\
 no_objects (work loop).
Definition guard f := exists push, fn_body f=detector push /\ inactive (fn_body f).

(** A coin is present in the search area. Check all direct destinations
    and calls, without assuming that a coin has actually been touched. *)
Definition coin_write target :=
 match target with
 | Efield (Ederef (Etempvar p _) _) i _ =>
   Pos.eqb p _m && (Pos.eqb i _numCoins || Pos.eqb i _healCounter)
 | Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar p _) _) r _) a _)
     (Econst_int n _) _) _ =>
    Pos.eqb p _o && Pos.eqb r _rawData && Pos.eqb a _asS32 && Int.eq n (Int.repr 43)
 | _ => false end.
Fixpoint coin s :=
 match s with
 | Ssequence a b | Sifthenelse _ a b => coin a && coin b
 | Sset _ _ | Sskip => true
 | Sassign target _ => coin_write target
 | Scall None (Evar i _) _ => Pos.eqb i _bhv_spawn_star_no_level_exit
 | Sreturn (Some (Econst_int i _)) => Int.eq i Int.zero
 | _ => false end.
Definition boundary :=
 shape f_mario_process_interactions /\ shape us_interaction.f_mario_process_interactions /\
 guard f_check_kick_or_punch_wall /\ guard us_interaction.f_check_kick_or_punch_wall /\
 coin (fn_body f_interact_coin)=true /\ coin (fn_body us_interaction.f_interact_coin)=true /\
 forall ge e l m flags,
 eval_expr ge e (PTree.set _t'10 (Vint flags) l) m clear_value (Vint (cleared flags)) /\
 Int.and (cleared flags) mask=Int.zero.
Lemma checked : boundary.
Proof.
 unfold boundary. split;[unfold shape;do 5 eexists;split;[reflexivity|apply miss]|].
 split;[unfold shape;do 5 eexists;split;[reflexivity|apply miss]|].
 split;[eexists;split;[reflexivity|apply bypass]|].
 split;[eexists;split;[reflexivity|apply bypass]|].
 split;[reflexivity|]. split;[reflexivity|exact clear_ok].
Qed.
End BellyContact.

Theorem belly_contact_checked : BellyContact.boundary.
Proof. exact BellyContact.checked. Qed.
