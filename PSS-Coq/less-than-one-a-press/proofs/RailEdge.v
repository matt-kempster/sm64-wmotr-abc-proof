(** Can a ground quarter immediately after the first flight supply another
    takeoff? Execute the JP and US guards from the lookup results down
    to the copy on the departure branch, the blocked return, or the next
    grounded statement. The lookup, writes and controller path are separate. *)
From Coq Require Import List ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Events Floats
  Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module RailEdge.
Import jp_mario_step.

Definition surface := tptr (Tstruct _Surface noattr).
Definition lit n := Econst_int (Int.repr n) tint.
Definition ret n := Sreturn (Some (lit n)).
Definition field n ty :=
 Efield (Ederef (Etempvar _m (tptr (Tstruct _MarioState noattr)))
    (Tstruct _MarioState noattr)) n ty.
Definition slot := Evar _floor surface.
Definition pos := Etempvar _nextPos (tptr tfloat).
Definition yslot := Ederef (Ebinop Oadd pos (lit 1) (tptr tfloat)) tfloat.
Definition hundred := Float32.of_bits (Int.repr 1120403456).
Definition body := Float32.of_bits (Int.repr 1126170624).
Definition missing := Ebinop Oeq (Etempvar _t'21 surface)
  (Ecast (lit 0) (tptr tvoid)) tint.
Definition shell := Ebinop Oand (Etempvar _t'20 tuint)
  (Ebinop Oshl (lit 1) (lit 16) tint) tuint.
Definition beyond := Ebinop Ogt (Etempvar _t'16 tfloat)
  (Ebinop Oadd (Etempvar _floorHeight tfloat) (Econst_single hundred tfloat) tfloat) tint.
Definition blocked := Ebinop Oge
  (Ebinop Oadd (Etempvar _t'18 tfloat) (Econst_single body tfloat) tfloat)
  (Etempvar _ceilHeight tfloat) tint.
Definition copy := Scall None
  (Evar _vec3f_copy (Tfunction [tptr tfloat;tptr tfloat] (tptr tvoid) cc_default))
  [field _pos (tarray tfloat 3);pos].
Definition guards wet swap write rest :=
 Ssequence
  (Ssequence (Sset _t'21 slot) (Sifthenelse missing (ret 2) Sskip))
  (Ssequence
    (Ssequence
      (Ssequence (Sset _t'20 (field _action tuint))
        (Sifthenelse shell wet (Sset _t'6 (lit 0))))
      (Sifthenelse (Etempvar _t'6 tint) swap Sskip))
    (Ssequence
      (Ssequence (Sset _t'16 yslot)
       (Sifthenelse beyond
        (Ssequence
         (Ssequence (Sset _t'18 yslot) (Sifthenelse blocked (ret 2) Sskip))
         (Ssequence copy (Ssequence write
           (Ssequence (Sassign (field _floorHeight tfloat)
             (Etempvar _floorHeight tfloat)) (ret 0))))) Sskip))
      rest)).
Fixpoint skip (n:nat) (s:statement) := match n,s with
 | S k,Ssequence _ t => skip k t | _,_ => s end.
Definition tail f := skip 6 (fn_body f).

(* Use the exact binary32 constants for +100 and +160. Equality with
   floor + 100 stays on the grounded path. Equality with y + 160 blocks
   a proposed drop. Neither condition permits a missing surface. *)
Definition drop y h := Float32.cmp Cgt y (Float32.add h hundred).
Definition hit y c := Float32.cmp Cge (Float32.add y body) c.
Definition dest y h c rest :=
 if drop y h then if hit y c then ret 2 else copy else rest.
Definition path_to ge s f e m dest :=
 exists l' k', @Smallstep.star _ _ Clight.step2 ge s E0 (State f dest k' e l' m).
Lemma advance ge s f e m out s' :
 Clight.step2 ge s E0 s' -> path_to ge s' f e m out -> path_to ge s f e m out.
Proof.
 intros A (ll&kk&B). exists ll,kk. eapply star_left;[exact A|exact B|reflexivity].
Qed.
Definition reach f ge e l m k s := path_to ge (State f (tail f) k e l m) f e m s.
Definition empty_floor f := forall ge e l m k p,
  e ! _floor = Some (p,surface) ->
  Mem.load Mint32 m p 0 = Some (Vint Int.zero) ->
  reach f ge e l m k (ret 2).
(* The action load here is ACT_BUTT_SLIDE, so the shell check cannot
   replace the selected floor. Both guards use nextPos[1] in the same memory. *)
Definition selected f rest := forall ge e l m k p b off a y h c,
  e ! _floor = Some (p,surface) ->
  Mem.load Mint32 m p 0 = Some (Vptr b off) ->
  Mem.valid_pointer m b (Ptrofs.unsigned off) = true ->
  eval_expr ge e (PTree.set _t'21 (Vptr b off) l) m
    (field _action tuint) (Vint (Int.repr 8651858)) ->
  l ! _nextPos = Some (Vptr a Ptrofs.zero) ->
  Mem.load Mfloat32 m a 4 = Some (Vsingle y) ->
  l ! _floorHeight = Some (Vsingle h) ->
  l ! _ceilHeight = Some (Vsingle c) ->
  reach f ge e l m k (dest y h c rest).

Lemma read_slot ge e l m p v :
 e ! _floor = Some (p,surface) -> Mem.load Mint32 m p 0 = Some v ->
 eval_expr ge e l m slot v.
Proof.
 intros P R. eapply eval_Elvalue; [apply eval_Evar_local;exact P|].
 eapply deref_loc_value with (chunk:=Mint32); [reflexivity|exact R].
Qed.
Lemma read_y ge e l m a y :
 l ! _nextPos = Some (Vptr a Ptrofs.zero) ->
 Mem.load Mfloat32 m a 4 = Some (Vsingle y) ->
 eval_expr ge e l m yslot (Vsingle y).
Proof.
 intros P R. eapply eval_Elvalue with (ofs:=Ptrofs.repr 4) (bf:=Full).
 - apply eval_Ederef.
   eapply eval_Ebinop with (v1:=Vptr a Ptrofs.zero) (v2:=Vint Int.one);
      [apply eval_Etempvar;exact P|constructor|reflexivity].
 - eapply deref_loc_value with (chunk:=Mfloat32); [reflexivity|exact R].
Qed.

Ltac seq := eapply advance; [apply step_seq| ].
Ltac next := eapply advance; [apply step_skip_seq| ].
Ltac get := apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; apply PTree.gss.
Ltac load_floor P R := seq;seq;
  eapply advance; [eapply step_set; eapply read_slot;[exact P|exact R]| ];
  next.
Lemma null_case f wet swap write rest :
 tail f = guards wet swap write rest -> empty_floor f.
Proof.
 intros F ge e l m k p P R. unfold reach.
 rewrite F. unfold guards. load_floor P R.
 eapply advance; [|do 2 eexists;apply star_refl].
 eapply step_ifthenelse with (v1:=Vint Int.one) (b:=true);[|reflexivity].
 eapply eval_Ebinop with (v1:=Vint Int.zero) (v2:=Vint Int.zero).
 - get.
 - eapply eval_Ecast with (v1:=Vint Int.zero);[constructor|reflexivity].
 - reflexivity.
Qed.

Ltac temp H := apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; exact H.
Ltac load_y P R :=
  eapply advance; [eapply step_set; eapply read_y;
   [repeat rewrite PTree.gso by discriminate;exact P|exact R]| ];
  next.

Lemma live_case f wet swap write rest :
 tail f = guards wet swap write rest -> selected f rest.
Proof.
 intros F ge e l m k p b off a y h c P R V Act Y L H C.
 unfold reach. rewrite F. unfold guards. load_floor P R.
 eapply advance.
 - eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false);[|reflexivity].
   eapply eval_Ebinop with (v1:=Vptr b off) (v2:=Vint Int.zero).
   + get.
   + eapply eval_Ecast with (v1:=Vint Int.zero);[constructor|reflexivity].
   + change (option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) Ceq
       (Vptr b off) (Vint Int.zero)) = Some (Vint Int.zero)).
     cbn [Val.cmpu_bool]. rewrite V. reflexivity.
 - next. seq. seq. seq.
   eapply advance;[eapply step_set;exact Act| ]. next.
   eapply advance.
   + eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false);[|reflexivity].
     eapply eval_Ebinop with (v1:=Vint (Int.repr 8651858)) (v2:=Vint (Int.repr 65536)).
     * get.
     * eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint (Int.repr 16));
         [constructor|constructor|reflexivity].
     * reflexivity.
   + eapply advance;[eapply step_set with (v:=Vint Int.zero);constructor| ].
     next. eapply advance;[eapply step_ifthenelse with (v1:=Vint Int.zero)
           (b:=false);[get|reflexivity]| ].
     next. seq. seq. load_y Y L.
     eapply advance.
     * eapply step_ifthenelse with (v1:=Val.of_bool (drop y h)) (b:=drop y h).
       -- eapply eval_Ebinop with (v1:=Vsingle y) (v2:=Vsingle (Float32.add h hundred)).
          ++ get.
          ++ eapply eval_Ebinop with (v1:=Vsingle h) (v2:=Vsingle hundred);
               [temp H|constructor|reflexivity].
          ++ reflexivity.
       -- destruct (drop y h);reflexivity.
     * unfold dest. destruct (drop y h).
       -- seq. seq. load_y Y L.
          eapply advance.
          ++ eapply step_ifthenelse with (v1:=Val.of_bool (hit y c)) (b:=hit y c).
             ** eapply eval_Ebinop with (v1:=Vsingle (Float32.add y body)) (v2:=Vsingle c).
                --- eapply eval_Ebinop with (v1:=Vsingle y) (v2:=Vsingle body);
                      [get|constructor|reflexivity].
                --- temp C.
                --- reflexivity.
             ** destruct (hit y c);reflexivity.
          ++ destruct (hit y c).
             ** do 2 eexists. apply star_refl.
             ** next. seq. do 2 eexists. apply star_refl.
       -- next. do 2 eexists. apply star_refl.
Qed.

Definition checked f := exists wet swap write rest,
 tail f = guards wet swap write rest /\ empty_floor f /\ selected f rest.
Lemma generated f : (exists wet swap write rest, tail f = guards wet swap write rest) ->
 checked f.
Proof.
 intros (w&s&u&r&E). exists w,s,u,r. exact (conj E
    (conj (null_case _ _ _ _ _ E) (live_case _ _ _ _ _ E))).
Qed.
Definition boundary :=
 checked jp_mario_step.f_perform_ground_quarter_step /\
 checked us_mario_step.f_perform_ground_quarter_step.
End RailEdge.

Theorem rail_edge_checked : RailEdge.boundary.
Proof. split;apply RailEdge.generated;do 4 eexists;reflexivity. Qed.
