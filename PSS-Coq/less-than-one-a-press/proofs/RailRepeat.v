(** The airborne butt-slide landing branch at nim's second reset.
    Execute the spent-state test, the final normal comparison and the
    actionState write separately. The floor selection, intervening
    updates, callee and controller reachability are outside this lemma. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Errors Events Floats Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Source Mesh RailGate GroundSource FreshSlide.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module RailRepeat.
Import jp_mario_actions_airborne.
Definition ptr := tptr (Tstruct _MarioState noattr).
Definition mario := Etempvar _m ptr.
Definition field n ty := Efield (Ederef mario (Tstruct _MarioState noattr)) n ty.
Definition lit n := Econst_int (Int.repr n) tint.
Definition flag := field _actionState tushort.
Definition mark := Sassign flag (lit 1).
Definition ground := Scall None (Evar _set_mario_action
  (Tfunction [ptr;tuint;tuint] tuint cc_default)) [mario;lit 8651858;lit 0].
Definition cmd s := Sifthenelse (Etempvar _t'6 tint) (Ssequence s mark) ground.
Definition gate down slope :=
 Ssequence (Ssequence (Sset _t'12 flag)
   (Sifthenelse (Ebinop Oeq (Etempvar _t'12 tushort) (lit 0) tint)
     down (Sset _t'5 (lit 0))))
   (Sifthenelse (Etempvar _t'5 tint) slope (Sset _t'6 (lit 0))).
Definition checkNy := Sset _t'6
 (Ecast (Ebinop Oge (Etempvar _t'11 tfloat)
    (Econst_single (word 1065098332) tfloat) tint) tbool).
Definition surface := Tstruct _Surface noattr.
Definition slope tag :=
 Ssequence (Sset _t'10 (field _floor (tptr surface)))
  (Ssequence (Sset _t'11
    (Efield (Efield (Ederef (Etempvar _t'10 (tptr surface)) surface)
      _normal (Tstruct tag noattr)) _y tfloat)) checkNy).
Definition landing f := match fn_body f with
 | Ssequence _ (Ssequence _ (Ssequence
    (Ssequence (Scall (Some _) (Evar _ _) _) (Sswitch _
      (LScons (Some 1) (Ssequence s _) _))) _)) => s
 | _ => Sskip end.
Definition source f := exists down tag bounce,
 landing f = Ssequence (gate down (slope tag)) (cmd bounce).
Lemma both : source f_act_butt_slide_air /\
 source us_mario_actions_airborne.f_act_butt_slide_air.
Proof. split;unfold source;do 3 eexists;reflexivity. Qed.

Definition spent := forall ge l m down test,
 eval_expr ge empty_env l m flag (Vint Int.one) ->
 exists l', exec_stmt function_entry2 ge empty_env l m (gate down test)
   E0 l' m Out_normal /\ l' ! _t'6 = Some (Vint Int.zero).
Lemma skip : spent.
Proof.
 intros ge l m down test H. eexists. split.
 - unfold gate. FreshSlide.seq.
   + FreshSlide.seq.
     * eapply exec_Sset. exact H.
     * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
       -- eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint Int.zero);
           [apply eval_Etempvar;apply PTree.gss|constructor|reflexivity].
       -- reflexivity.
       -- eapply exec_Sset with (v:=Vint Int.zero). constructor.
   + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
       [apply eval_Etempvar;apply PTree.gss|reflexivity|].
     eapply exec_Sset with (v:=Vint Int.zero). constructor.
 - apply PTree.gss.
Qed.
Definition choose := forall ge f k l m bounce,
 l ! _t'6 = Some (Vint Int.zero) ->
 Clight.step2 ge (State f (cmd bounce) k empty_env l m)
  E0 (State f ground k empty_env l m).
Lemma select_ground : choose.
Proof.
 intros ge f k l m bounce H.
 eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false);
  [apply eval_Etempvar;exact H|reflexivity].
Qed.

Definition rail : PSSMesh.triangle :=
 ((656,-2357,-5798),(919,-2267,-5544),(993,-2267,-5614)).
Definition ny := normal_y (PSSMesh.normal rail).
Definition grade :=
 PSSMesh.face (gvar_init jp_pss_collision.v_pss_seg7_collision) 1033 = Some rail /\
 PSSMesh.face (gvar_init us_pss_collision.v_pss_seg7_collision) 1033 = Some rail /\
 Float32.cmp Cge ny (word 1065098332) = false.
Lemma measured : grade.
Proof. repeat split;vm_compute;reflexivity. Qed.
Definition steep := forall ge l m, l ! _t'11 = Some (Vsingle ny) ->
 exec_stmt function_entry2 ge empty_env l m checkNy
    E0 (PTree.set _t'6 (Vint Int.zero) l) m Out_normal.
Lemma reject : steep.
Proof.
 intros ge l m H. eapply exec_Sset.
 eapply eval_Ecast with (v1:=Vint Int.zero); [|reflexivity].
 eapply eval_Ebinop with (v1:=Vsingle ny) (v2:=Vsingle (word 1065098332));
  [apply eval_Etempvar;exact H|constructor|].
 change (Some (Val.of_bool (Float32.cmp Cge ny (word 1065098332))) = Some (Vint Int.zero)).
 now rewrite (proj2 (proj2 measured)).
Qed.

Definition written := forall ge l m b,
 FreshSlide.layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.valid_access m Mint16unsigned b 24 Writable ->
 exists n, exec_stmt function_entry2 ge empty_env l m mark E0 l n Out_normal /\
 eval_expr ge empty_env l n flag (Vint Int.one) /\
 Mem.load Mint16unsigned n b 26 = Mem.load Mint16unsigned m b 26 /\
 FreshSlide.same m n b.
Lemma consume : written.
Proof.
 intros ge l m b (co&C&F&A&St&T) P S0.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) S0) as [n W].
 exists n. split.
 - eapply exec_Sassign with (loc:=b) (bf:=Full)
      (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24))
      (v2:=Vint Int.one) (v:=Vint Int.one).
   + unfold flag,field,mario. FreshSlide.field_read co St P C.
   + constructor.
   + reflexivity.
   + eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact W].
 - split.
   + eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24)) (bf:=Full).
     * unfold flag,field,mario. FreshSlide.field_read co St P C.
     * eapply deref_loc_value with (chunk:=Mint16unsigned); [reflexivity|].
       exact (Mem.load_store_same _ _ _ _ _ _ W).
   + unfold FreshSlide.same. repeat split;
      rewrite (Mem.load_store_other _ _ _ _ _ _ W) by (simpl;lia);reflexivity.
Qed.
Definition boundary := (source f_act_butt_slide_air /\
 source us_mario_actions_airborne.f_act_butt_slide_air) /\
 grade /\ written /\ spent /\ steep /\ choose.
End RailRepeat.

Theorem rail_repeat_checked : RailRepeat.boundary.
Proof.
 exact (conj RailRepeat.both (conj RailRepeat.measured
  (conj RailRepeat.consume (conj RailRepeat.skip
   (conj RailRepeat.reject RailRepeat.select_ground))))).
Qed.
