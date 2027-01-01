(** Can a controller interrupt an ordinary stomach slide beside the rails?
    Each fragment is taken from the generated JP and US handlers. Calls
    between fragments, the floor lookup and outside interactions are not
    identified with complete executions of a frame. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Floats Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario us_mario
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source Mesh RailGate GroundSource EarlyGround
  FastReset GroundChoice FreshSlide Height868 PinLanding LandingDispatch
  RailApproach BellyStep.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module BellyInterrupt.
(* Refer to earlier proof modules directly. Re-exporting large aliases
   here would duplicate their environments in the joint audit. *)
Module M := jp_mario_actions_moving.

(** Timer 5 is the only opportunity to poll B. Quantify over the
    entire rest of the input word, not just a list of trial buttons. *)
Definition above raw := Int.or raw (Int.repr 8).
Definition buttons push roll :=
 Ssequence
  (Ssequence (Sset M._t'9 FastReset.input)
    (Sifthenelse (Eunop Onotbool (GroundChoice.bit M._t'9 8) tint)
      push (Sset M._t'3 (GroundChoice.lit 0))))
  (Sifthenelse (GroundChoice.var M._t'3) roll Sskip).
Definition state5 l raw :=
 PTree.set M._t'3 (Vint Int.zero)
   (PTree.set M._t'9 (Vint (above raw)) l).
Lemma ignore_buttons ge l m b raw push roll :
 FastReset.layout ge -> l ! M._m=Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 2=Some (Vint (above raw)) ->
 exec_stmt function_entry2 ge empty_env l m (buttons push roll)
    E0 (state5 l raw) m Out_normal.
Proof.
 intros H P R. unfold buttons,state5. FreshSlide.seq.
 - FreshSlide.seq.
   + apply exec_Sset. eapply FastReset.read_input;eassumption.
   + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
     * eapply eval_Eunop with (v1:=Vint (Int.repr 8)).
       -- eapply eval_Ebinop with (v1:=Vint (above raw)) (v2:=Vint (Int.repr 8)).
          ++ FreshSlide.tmp.
          ++ constructor.
          ++ change (Some (Vint (Int.and (above raw) (Int.repr 8)))=Some (Vint (Int.repr 8))).
             unfold above. now rewrite PinLanding.bit.
       -- reflexivity.
     * reflexivity.
     * apply exec_Sset. constructor.
 - eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
     [FreshSlide.tmp|reflexivity|apply exec_Sskip].
Qed.

Definition gate push roll := LandingDispatch.prefix M._t'6 M._t'7 (buttons push roll).
Definition changed (m m':mem) b t :=
 (Int.eq t (Int.repr 5)=true /\ m'=m) \/
 (Int.eq t (Int.repr 5)=false /\
 Mem.store Mint16unsigned m b 26
  (Vint (Int.zero_ext 16 (Int.add t Int.one)))=Some m').
Lemma pass ge l m b t raw push roll :
 FastReset.layout ge -> FreshSlide.layout ge ->
 l ! M._m=Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 2=Some (Vint (above raw)) ->
 Mem.load Mint16unsigned m b 26=Some (Vint t) ->
 Mem.valid_access m Mint16unsigned b 26 Writable ->
 exists l' m', exec_stmt function_entry2 ge empty_env l m (gate push roll)
   E0 l' m' Out_normal /\ changed m m' b t /\ FreshSlide.same m m' b /\
   Mem.load Mint16unsigned m' b 2=Some (Vint (above raw)) /\
   l' ! M._m = Some (Vptr b Ptrofs.zero).
Proof.
 intros L (co&H&_&_&_&T) P R V W.
 assert (load : forall e, e ! M._m=Some (Vptr b Ptrofs.zero) ->
     eval_expr ge empty_env e m LandingDispatch.timer (Vint t)).
 { intros e A.
   eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26)) (bf:=Full).
   - unfold LandingDispatch.timer,GroundChoice.field. FreshSlide.field_read co T A H.
   - eapply deref_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact V]. }
 set (l0:=PTree.set M._t'6 (Vint t) l).
 assert (P0:l0 ! M._m=Some (Vptr b Ptrofs.zero)).
 { unfold l0. rewrite PTree.gso by discriminate. exact P. }
 assert (cmp:eval_expr ge empty_env l0 m
   (Ebinop Oeq (Etempvar M._t'6 tushort) (GroundChoice.lit 5) tint)
   (Val.of_bool (Int.eq t (Int.repr 5)))).
 { eapply eval_Ebinop with (v1:=Vint t) (v2:=Vint (Int.repr 5));
    [unfold l0;FreshSlide.tmp|constructor|reflexivity]. }
 destruct (Int.eq t (Int.repr 5)) eqn:E.
 - exists (state5 l0 raw),m. split.
   + unfold gate,LandingDispatch.prefix. FreshSlide.seq.
     * apply exec_Sset. apply load. exact P.
     * eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true);
       [exact cmp|reflexivity|eapply ignore_buttons;eassumption].
   + split;[left;auto|]. split;[unfold FreshSlide.same;repeat split;reflexivity|].
     split;[exact R|]. unfold state5. rewrite !PTree.gso by discriminate. exact P0.
 - destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.zero_ext 16 (Int.add t Int.one))) W)
      as [m' S].
   exists (PTree.set M._t'7 (Vint t) l0),m'. split.
   + unfold gate,LandingDispatch.prefix. FreshSlide.seq.
     * apply exec_Sset. apply load. exact P.
     * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
        [exact cmp|reflexivity|]. FreshSlide.seq.
       -- apply exec_Sset. apply load. exact P0.
       -- eapply exec_Sassign with (loc:=b) (bf:=Full)
           (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26))
           (v2:=Vint (Int.add t Int.one)) (v:=Vint (Int.zero_ext 16 (Int.add t Int.one))).
          ++ unfold LandingDispatch.timer,GroundChoice.field. FreshSlide.field_read co T P0 H.
          ++ eapply eval_Ebinop with (v1:=Vint t) (v2:=Vint Int.one);
               [FreshSlide.tmp|constructor|reflexivity].
          ++ reflexivity.
          ++ eapply assign_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact S].
   + split;[right;auto|]. split.
     * unfold FreshSlide.same. repeat split;
       rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (simpl;lia);reflexivity.
     * split;[rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (simpl;lia);exact R|].
       rewrite PTree.gso by discriminate. exact P0.
Qed.

Definition common := Scall None
 (Evar M._common_slide_action (Tfunction [FastReset.ptr;tuint;tuint;tint] tvoid cc_default))
 [FastReset.mario;Etempvar M._stopAction tuint;Etempvar M._airAction tuint;GroundChoice.var M._animation].
Definition handler f := exists push roll stop,
 fn_body f = Ssequence (gate push roll)
   (Ssequence (Ssequence (LandingDispatch.slide M._t'5)
     (Sifthenelse (GroundChoice.var M._t'5) stop Sskip))
    (Ssequence common (GroundChoice.ret 0))) /\
 forall ge l m b t raw,
 FastReset.layout ge -> FreshSlide.layout ge -> l ! M._m=Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 2=Some (Vint (above raw)) ->
 Mem.load Mint16unsigned m b 26=Some (Vint t) ->
 Mem.valid_access m Mint16unsigned b 26 Writable ->
 exists l' m', exec_stmt function_entry2 ge empty_env l m (gate push roll)
   E0 l' m' Out_normal /\ changed m m' b t /\ FreshSlide.same m m' b /\
   Mem.load Mint16unsigned m' b 2=Some (Vint (above raw)) /\
   l' ! M._m=Some (Vptr b Ptrofs.zero).
Lemma handlers : handler M.f_stomach_slide_action /\
 handler us_mario_actions_moving.f_stomach_slide_action.
Proof. split;unfold handler;do 3 eexists;split;[reflexivity|intros;eapply pass;eassumption|reflexivity|intros;eapply pass;eassumption]. Qed.

(** Every member of the return-road atlas belongs to the ordinary
    surface group. Its binary32 normal passes the strict slide test. *)
Definition dry_roads d :=
 PSSMesh.headers d && forallb (fun i =>
   (683 <=? i) && (i <? 683+968) &&
   match PSSMesh.face d i with Some t => Height868.slippery t | _ => false end)
   BellyStep.roads.
Lemma atlas : dry_roads EarlyGround.jp=true /\ dry_roads EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma road d t : dry_roads d=true -> BellyStep.local d t ->
 Height868.slippery t=true.
Proof.
 intros H (i&A&B). apply andb_true_iff in H as [_ H].
 rewrite forallb_forall in H. specialize (H i A).
 apply andb_true_iff in H as [_ H]. now rewrite B in H.
Qed.

(** Both floor predicates have the same early return. Parameterize
    the anonymous normal struct tag since the two builds name it
    differently. The four field reads are explicit hypotheses. *)
Module J := jp_mario.
Module U := us_mario.
Definition terrain := Efield
 (Ederef (Etempvar J._t'5 (tptr (Tstruct J._Area noattr)))
   (Tstruct J._Area noattr)) J._terrainType tushort.
Definition floor := GroundChoice.field J._floor (tptr (Tstruct J._Surface noattr)).
Definition ny tag :=
 Efield (Efield (Ederef (Etempvar J._t'7 (tptr (Tstruct J._Surface noattr)))
  (Tstruct J._Surface noattr)) J._normal (Tstruct tag noattr)) J._y tfloat.
Definition grades tag :=
 Ssequence
 (Ssequence (Sset J._t'5 GroundChoice.area)
   (Ssequence (Sset J._t'6 terrain)
    (Sifthenelse (Ebinop Oeq (GroundChoice.bit J._t'6 7) (GroundChoice.lit 6) tint)
      (Ssequence (Sset J._t'7 floor)
       (Ssequence (Sset J._t'8 (ny tag))
         (Sset J._t'1 (Ecast (Ebinop Olt (Etempvar J._t'8 tfloat)
           (Econst_single (word 1065350661) tfloat) tint) tbool))))
      (Sset J._t'1 (GroundChoice.lit 0)))))
 (Sifthenelse (GroundChoice.var J._t'1) (GroundChoice.ret 1) Sskip).
Definition floor_result s tag d :=
 forall ge l m t area surf,
 BellyStep.local d t ->
 let a:=PTree.set J._t'5 area l in
 let b:=PTree.set J._t'6 (Vint (Int.repr 6)) a in
 let c:=PTree.set J._t'7 surf b in
 eval_expr ge empty_env l m GroundChoice.area area ->
 eval_expr ge empty_env a m terrain (Vint (Int.repr 6)) ->
 eval_expr ge empty_env b m floor surf ->
 eval_expr ge empty_env c m (ny tag) (Vsingle (BellyStep.grade t)) ->
 exists l',exec_stmt function_entry2 ge empty_env l m s
   E0 l' m (Out_return (Some (Vint Int.one,tint))).
Lemma steep tag d rest : dry_roads d=true ->
 floor_result (Ssequence (grades tag) rest) tag d.
Proof.
 intros H ge l m t ar sf T a b c A B C Dn.
 pose proof (road _ _ H T) as E.
 unfold Height868.slippery in E.
 eexists. eapply exec_Sseq_2;[|discriminate]. unfold grades. FreshSlide.seq.
 - FreshSlide.seq.
   + eapply exec_Sset. exact A.
   + FreshSlide.seq.
     * eapply exec_Sset. exact B.
     * eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true).
       -- eapply eval_Ebinop with (v1:=Vint (Int.repr 6)) (v2:=Vint (Int.repr 6)).
          ++ eapply eval_Ebinop with (v1:=Vint (Int.repr 6)) (v2:=Vint (Int.repr 7));
               [FreshSlide.tmp|constructor|reflexivity].
          ++ constructor.
          ++ reflexivity.
       -- reflexivity.
       -- FreshSlide.seq.
          ++ eapply exec_Sset. exact C.
          ++ FreshSlide.seq.
             ** eapply exec_Sset. exact Dn.
             ** eapply exec_Sset with (v:=Vint Int.one).
                eapply eval_Ecast with (v1:=Vint Int.one);[|reflexivity].
                eapply eval_Ebinop with (v1:=Vsingle (BellyStep.grade t))
                  (v2:=Vsingle (word 1065350661));[FreshSlide.tmp|constructor|].
                change (Some (Val.of_bool (Float32.cmp Clt
                  (normal_y (PSSMesh.normal t)) (word 1065350661)))=Some (Vint Int.one)).
                now rewrite E.
 - eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true);
    [FreshSlide.tmp|reflexivity|apply exec_Sreturn_some;constructor].
Qed.
Definition floor_checks :=
 floor_result (fn_body J.f_mario_floor_is_slope) J.__732 EarlyGround.jp /\
 floor_result (fn_body J.f_mario_floor_is_slippery) J.__732 EarlyGround.jp /\
 floor_result (fn_body U.f_mario_floor_is_slope) U.__769 EarlyGround.us /\
 floor_result (fn_body U.f_mario_floor_is_slippery) U.__769 EarlyGround.us.
Lemma floor_ok : floor_checks.
Proof.
 destruct atlas as [P Q]. unfold floor_checks. repeat split;
   eapply steep;assumption.
Qed.

(** update_sliding initializes stopped to zero. Check every temporary
    destination in its intervening calculation, including switch arms. *)
Fixpoint keeps (s:statement) : bool :=
 match s with
 | Sset i _ | Scall (Some i) _ _ => negb (Pos.eqb i M._stopped)
 | Ssequence a b | Sifthenelse _ a b => keeps a && keeps b
 | Sswitch _ ls => keeps_cases ls
 | Sassign _ _ | Scall None _ _ | Sbreak | Sskip => true
 | _ => false end
with keeps_cases (ls:labeled_statements) : bool :=
 match ls with LSnil=>true | LScons _ s rest => keeps s && keeps_cases rest end.
Fixpoint until_check (n:nat) s :=
 match n,s with
 | O,_ => true
 | S k,Ssequence a b => keeps a && until_check k b
 | _,_ => false end.
Definition before_stop f :=
 match fn_body f with
 | Ssequence (Sset i (Econst_int n _)) rest =>
   Pos.eqb i M._stopped && Int.eq n Int.zero && until_check 11 rest
 | _ => false end.
Definition slope_call := Scall (Some M._t'6)
 (Evar M._mario_floor_is_slope (Tfunction [FastReset.ptr] tint cc_default)) [FastReset.mario].
Definition test_low low := Sifthenelse (Eunop Onotbool (GroundChoice.var M._t'6) tint)
 low (Sset M._t'7 (GroundChoice.lit 0)).
Definition if_stop stop := Sifthenelse (GroundChoice.var M._t'7) stop Sskip.
Definition done := Sreturn (Some (GroundChoice.var M._stopped)).
Definition check f := before_stop f=true /\ exists low stop,
 FreshSlide.drop 12 (fn_body f)=Ssequence
  (Ssequence (Ssequence slope_call (test_low low)) (if_stop stop)) done.
Lemma checks : check M.f_update_sliding /\ check us_mario_actions_moving.f_update_sliding.
Proof. split;split;[reflexivity|do 2 eexists;reflexivity|reflexivity|do 2 eexists;reflexivity]. Qed.

(** The slope result short-circuits the speed test in either version,
    however slow the slide is. There are no velocity or action writes. *)
Definition bypass := forall ge l m low stop,
 l ! M._t'6=Some (Vint Int.one) ->
 l ! M._stopped=Some (Vint Int.zero) ->
 exec_stmt function_entry2 ge empty_env l m
   (Ssequence (Ssequence (test_low low) (if_stop stop)) done)
   E0 (PTree.set M._t'7 (Vint Int.zero) l) m
   (Out_return (Some (Vint Int.zero,tint))).
Lemma no_stop : bypass.
Proof.
 intros ge l m low stop L N. FreshSlide.seq.
 - FreshSlide.seq.
   + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
     * eapply eval_Eunop with (v1:=Vint Int.one).
       -- apply eval_Etempvar. exact L.
       -- reflexivity.
     * reflexivity.
     * eapply exec_Sset with (v:=Vint Int.zero). constructor.
   + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
       [FreshSlide.tmp|reflexivity|apply exec_Sskip].
 - apply exec_Sreturn_some. apply eval_Etempvar.
   rewrite PTree.gso by discriminate. exact N.
Qed.
Definition continue_slide := forall ge l m stop,
 l ! M._t'5=Some (Vint Int.zero) ->
 exec_stmt function_entry2 ge empty_env l m
   (Sifthenelse (GroundChoice.var M._t'5) stop Sskip) E0 l m Out_normal.
Lemma no_change : continue_slide.
Proof.
 intros ge l m stop R. eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
   [apply eval_Etempvar;exact R|reflexivity|apply exec_Sskip].
Qed.

(** Check what the two grounded arms can write directly, and which
    helpers they call. This does not assert effects of helper bodies. *)
Definition dest e :=
 match e with
 | Efield _ i _ => existsb (Pos.eqb i)
     [M._slideVelX; M._slideVelZ; M._slideYaw; M._particleFlags]
 | Ederef (Ebinop Oadd (Efield _ i _) (Econst_int k _) _) _ =>
    Pos.eqb i M._vel && (Int.eq k Int.zero || Int.eq k (Int.repr 2))
 | _ => false end.
Fixpoint ordinary (s:statement) : bool :=
 match s with
 | Ssequence a b | Sifthenelse _ a b => ordinary a && ordinary b
 | Sassign e _ => dest e
 | Scall _ (Evar i _) _ => existsb (Pos.eqb i)
    [M._set_mario_animation; M._align_with_floor; M._atan2s; M._sqrtf]
 | Sset _ _ | Sskip | Sbreak => true
 | _ => false end.
Definition bonks s :=
 match s with Scall _ (Evar i _) _ => Pos.eqb i M._slide_bonk | _ => false end.
Definition ground_call := Scall (Some M._t'1)
 (Evar M._perform_ground_step (Tfunction [FastReset.ptr] tint cc_default)) [FastReset.mario].
Definition slip_call := Scall (Some M._t'8)
 (Evar M._mario_floor_is_slippery (Tfunction [FastReset.ptr] tuint cc_default)) [FastReset.mario].
Definition leave := Scall None
 (Evar M._set_mario_action (Tfunction [FastReset.ptr;tuint;tuint] tuint cc_default))
 [FastReset.mario;Etempvar M._airAction tuint;GroundChoice.lit 0].
Definition choice bonk reflect := Sifthenelse
 (Eunop Onotbool (Etempvar M._t'8 tuint) tint) bonk reflect.
Definition branches f := exists sound ground bonk reflect tail,
 FreshSlide.drop 3 (fn_body f)=Ssequence ground_call
  (Sswitch (GroundChoice.var M._t'1)
   (LScons (Some 0) (Ssequence leave sound)
    (LScons (Some 1) ground
     (LScons (Some 2) (Ssequence (Ssequence slip_call (choice bonk reflect)) tail)
       LSnil)))) /\
 (ordinary ground && occurs bonks bonk && ordinary reflect && ordinary tail)=true.
Lemma both : branches M.f_common_slide_action /\
 branches us_mario_actions_moving.f_common_slide_action.
Proof. split;unfold branches;do 5 eexists;split;reflexivity. Qed.
Definition wall := forall ge f k l m bonk reflect,
 l ! M._t'8=Some (Vint Int.one) ->
 Clight.step2 ge (State f (choice bonk reflect) k empty_env l m)
  E0 (State f reflect k empty_env l m).
Lemma not_bonk : wall.
Proof.
 intros ge f k l m bonk reflect S.
 eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false).
 - eapply eval_Eunop with (v1:=Vint Int.one);[apply eval_Etempvar;exact S|reflexivity].
 - reflexivity.
Qed.

Definition boundary :=
 RailApproach.handlers=true /\ PinLanding.jp_poll=true /\ PinLanding.us_poll=true /\
 dry_roads EarlyGround.jp=true /\ dry_roads EarlyGround.us=true /\
 floor_checks /\ handler M.f_stomach_slide_action /\
 handler us_mario_actions_moving.f_stomach_slide_action /\
 check M.f_update_sliding /\ check us_mario_actions_moving.f_update_sliding /\
 bypass /\ continue_slide /\
 branches M.f_common_slide_action /\
 branches us_mario_actions_moving.f_common_slide_action /\ wall.
Lemma checked : boundary.
Proof.
 destruct PinLanding.polls as [A B]. destruct atlas as [C Dn].
 destruct handlers as [E H]. destruct checks as [K L]. destruct both as [N P].
 exact (conj RailApproach.handlers_ok (conj A (conj B (conj C (conj Dn
   (conj floor_ok (conj E (conj H (conj K (conj L (conj no_stop
     (conj no_change (conj N (conj P not_bonk)))))))))))))).
Qed.
End BellyInterrupt.

Theorem belly_interrupt_checked : BellyInterrupt.boundary.
Proof. exact BellyInterrupt.checked. Qed.
