(** Can a high enough action actually use Z here? Separate the action
    dispatch, the position test, and the conditional movement bounds. *)
From Coq Require Import Bool List ZArith Lia Reals Lra.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Errors Events
  Integers Maps Memory Smallstep Values Floats.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
  jp_mario_actions_moving us_mario_actions_moving jp_mario us_mario.
From PSS.Proofs Require Import Source FastReset Aim1001 Landing1494 BounceClock
  Height1021 BoxStar NearFinish EarlyGround.
Import ListNotations Clightdefs.ClightNotations.
Module DeckPound.
Module F := FastReset.
Module J := jp_mario_actions_airborne.
Module U := us_mario_actions_airborne.
Module N := NearFinish.
Module C := BounceClock.
Local Open Scope Z_scope.

(** Execute the start of act_freefall up to the call site, inclusive
    of reading m->input twice on the ground-pound branch. The input
    is already processed. No assumption on A_DOWN is needed. *)
Definition test tmp (mask:Z) :=
 Ebinop Oand (Etempvar tmp tushort) (Econst_int (Int.repr mask) tint) tint.
Definition call ret dest :=
 Scall (Some ret) (Evar J._set_mario_action (Tfunction [F.ptr;tuint;tuint] tuint cc_default))
  [F.mario;Econst_int (Int.repr dest) tint; Econst_int Int.zero tint].
Definition guard tmp mask ret dest :=
 Ssequence (Sset tmp F.input) (Sifthenelse (test tmp mask)
  (Ssequence (call ret dest) (Sreturn (Some (Etempvar ret tuint)))) Sskip).
Definition polled flags mask := negb (Int.eq (Int.and flags (Int.repr mask)) Int.zero).
Definition head rest := Ssequence (guard J._t'5 8192 J._t'1 25692298)
  (Ssequence (guard J._t'4 32768 J._t'2 8390825) rest).
Definition reaches f (ge:genv) le m k dest :=
 exists le' k' ret, @Smallstep.star _ _ Clight.step2 ge
 (State f (fn_body f) k empty_env le m) E0
 (State f (call ret dest) k' empty_env le' m).
Definition gets f := forall (ge:genv) le m block flags k,
 F.layout ge -> le ! J._m = Some(Vptr block Ptrofs.zero) ->
 Mem.load Mint16unsigned m block 2 = Some(Vint flags) -> polled flags 32768=true ->
 reaches f ge le m k (if polled flags 8192 then 25692298 else 8390825).
Lemma guard_cond (ge:genv) le m tmp raw mask :
 eval_expr ge empty_env (PTree.set tmp (Vint raw) le) m (test tmp mask)
   (Vint(Int.and raw (Int.repr mask))).
Proof.
 unfold test. eapply eval_Ebinop with (v1:=Vint raw) (v2:=Vint(Int.repr mask)).
 - apply eval_Etempvar. apply PTree.gss.
 - constructor.
 - reflexivity.
Qed.
Lemma run f rest : fn_body f=head rest -> gets f.
Proof.
 intros H ge le m block flags k L P V Z0. unfold reaches. rewrite H. unfold head,guard.
 destruct (polled flags 8192) eqn:B; do 3 eexists;
 eapply star_left; [apply step_seq| |reflexivity|apply step_seq| |reflexivity].
 - eapply star_left; [apply step_seq| |reflexivity].
   eapply star_left; [apply step_set; eapply F.read_input; eassumption| |reflexivity].
   eapply star_left; [apply step_skip_seq| |reflexivity].
   eapply star_left.
   + eapply step_ifthenelse with (v1:=Vint (Int.and flags (Int.repr 8192))) (b:=true).
     * apply guard_cond.
     * change (Some (polled flags 8192) = Some true). now rewrite B.
   + eapply star_left; [apply step_seq|apply star_refl|reflexivity].
   + reflexivity.
 - eapply star_left; [apply step_seq| |reflexivity].
   eapply star_left; [apply step_set; eapply F.read_input; eassumption| |reflexivity].
   eapply star_left; [apply step_skip_seq| |reflexivity].
   eapply star_left.
   + eapply step_ifthenelse with (v1:=Vint (Int.and flags (Int.repr 8192))) (b:=false).
     * apply guard_cond.
     * change (Some (polled flags 8192) = Some false). now rewrite B.
   + eapply star_left; [apply step_skip_seq| |reflexivity].
     eapply star_left; [apply step_seq| |reflexivity].
     eapply star_left; [apply step_seq| |reflexivity].
     eapply star_left.
     * apply step_set. eapply F.read_input; [exact L| |exact V].
       rewrite PTree.gso by discriminate. exact P.
     * eapply star_left; [apply step_skip_seq| |reflexivity].
       eapply star_left.
       -- eapply step_ifthenelse with (v1:=Vint (Int.and flags (Int.repr 32768))) (b:=true).
          ++ apply guard_cond.
          ++ change (Some (polled flags 32768) = Some true). now rewrite Z0.
       -- eapply star_left; [apply step_seq|apply star_refl|reflexivity].
       -- reflexivity.
     * reflexivity.
   + reflexivity.
Qed.
Definition tail f := match fn_body f with
 | Ssequence _ (Ssequence _ s) => s | _ => Sskip end.
Lemma code : gets J.f_act_freefall /\ gets U.f_act_freefall.
Proof.
 split; [apply (run _ (tail J.f_act_freefall))|apply (run _ (tail U.f_act_freefall))];reflexivity.
Qed.

(** Direct-call inventory. Flag nonliteral destinations too. No inference
    here about an indirect call, a held object or an external cancel. *)
Definition direct fn :=
 N.calls J._set_mario_action fn ++ N.calls J._drop_and_set_mario_action fn.
Definition air_flags s :=
 match s with
 | Scall _ (Evar g _) args =>
   if Pos.eqb g J._perform_air_step then
    [match args with [_; Econst_int n _] => Int.signed n | _=> -1 end]
   else []
 | _=>[] end.
Definition absent dest ns :=
 forallb (fun n => (0<=?n) && negb (n=?dest)) ns.
Definition no_pound fn :=
 absent 8390825 (direct fn) &&
 C.matches (C.events (C.writes J._action) (fn_body fn)) [].
Definition plain fn := no_pound fn &&
 C.matches (C.events air_flags (fn_body fn)) [0].
Definition checks kick dive front back butt slide common :=
 forallb plain [kick;dive;front;back;butt;slide] &&
 forallb (fun fn => absent 16779404 (direct fn)) [kick;dive;front;back;common] &&
 no_pound common.
Definition jp := checks J.f_act_jump_kick J.f_act_dive J.f_act_forward_rollout
 J.f_act_backward_rollout J.f_act_butt_slide_air J.f_act_slide_kick
 J.f_check_common_airborne_cancels.
Definition us := checks U.f_act_jump_kick U.f_act_dive U.f_act_forward_rollout
 U.f_act_backward_rollout U.f_act_butt_slide_air U.f_act_slide_kick
 U.f_check_common_airborne_cancels.

Fixpoint launch_arm id l :=
 match l with
 | LSnil => []
 | LScons label body rest =>
   (match label with
   | Some n => if n=?id then C.events (N.vertical jp_mario._vel) body else []
   | None => [] end) ++ launch_arm id rest
 end.
Definition launch id s :=
 match s with Sswitch _ l=> launch_arm id l | _=>[] end.
Definition starts init dive :=
 C.matches (C.events (launch 25168044) (fn_body init)) [1101004800] &&
 C.matches (C.events (launch 25168042) (fn_body init)) [1094713344] &&
 C.matches (C.events (N.vertical jp_mario._vel) (fn_body dive)) [1101004800].
Module M := jp_mario_actions_moving.
Module V := us_mario_actions_moving.
Definition slide_call s :=
 match s with
 | Scall _ (Evar g _) [_;_;Econst_int jump _;Econst_int air _;_] =>
   Pos.eqb g M._common_slide_action_with_jump &&
   Int.eq jump (Int.repr 50333824) && Int.eq air (Int.repr 50333838)
 | _=>false end.
Definition entry slide helper :=
 occurs slide_call (fn_body slide) &&
 match fn_body helper with
 | Ssequence (Ssequence (Sset t tm)
    (Sifthenelse (Ebinop Oeq (Etempvar t' _) (Econst_int five _) _)
     (Ssequence (Sset b inp)
      (Sifthenelse (Ebinop Oand (Etempvar b' _) (Econst_int mask _) _)
       (Ssequence (Scall _ (Evar g _) [_;Etempvar j _;_]) _) Sskip)) _)) _ =>
   Aim1001.member M._m M._actionTimer tm && Pos.eqb t t' &&
   Int.eq five (Int.repr 5) && Aim1001.member M._m M._input inp &&
   Pos.eqb b b' && Int.eq mask (Int.repr 2) &&
   Pos.eqb g M._set_jumping_action && Pos.eqb j M._jumpAction
 | _ => false end.
Definition inventory :=
 jp=true /\ us=true /\
 starts jp_mario.f_set_mario_action_airborne M.f_check_ground_dive_or_punch=true /\
 starts us_mario.f_set_mario_action_airborne V.f_check_ground_dive_or_punch=true /\
 entry M.f_act_butt_slide M.f_common_slide_action_with_jump=true /\
 entry V.f_act_butt_slide V.f_common_slide_action_with_jump=true.
Lemma observed : inventory.
Proof. unfold inventory. repeat split;vm_compute;reflexivity. Qed.

(** Allow a slide kick to rebound on movement i. Its downward speed
    after gravity is min(75,2i-12). Round the halved speed up, discard
    all negative increments after the rebound and grant up to 79 units
    above the pre-impact height, capped at deck height. *)
Definition speed i := Z.min 38 (i-6).
Definition climb i j :=
 let t:=Z.min j ((speed i+1)/2) in t*(speed i+1-t).
Lemma advance i j : 7<=i -> 0<=j ->
 climb i (j+1)=climb i j+Z.max 0 (speed i-2*j).
Proof.
 intros H K. unfold climb.
 pose proof (Z.div_mod (speed i+1) 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound (speed i+1) 2 ltac:(lia)).
 destruct (Z_lt_ge_dec j ((speed i+1)/2)).
 - rewrite !Z.min_l by lia. rewrite Z.max_r by lia. ring.
 - rewrite !Z.min_r by lia. rewrite Z.max_l by lia. ring.
Qed.
Definition gain i j := Z.min 0 (N.kick_rise (i-1)+79)+climb i j.
Lemma height i j : 7<=i -> 0<=j -> gain i j<=42.
Proof.
 intros I D. unfold gain.
 assert (A:4*climb i j<=(speed i+1)*(speed i+1)).
 { unfold climb. set (t:=Z.min j ((speed i+1)/2)).
   assert (0<=(2*t-(speed i+1))*(2*t-(speed i+1)))
     by (destruct (Z_le_gt_dec (2*t) (speed i+1));nia). nia. }
 pose proof (Z.le_min_l 0 (N.kick_rise (i-1)+79)).
 pose proof (Z.le_min_r 0 (N.kick_rise (i-1)+79)).
 unfold speed in A. unfold N.kick_rise in *.
 destruct (Z_le_gt_dec i 18).
 - rewrite Z.min_r in A by lia. nia.
 - assert (S:0<=(i-19)*(i-19)) by nia.
   destruct (Z.leb_spec (i-1) 44).
   + destruct (Z_le_gt_dec i 44).
     * rewrite Z.min_r in A by lia. nia.
     * assert (i=45) by lia. subst i. rewrite Z.min_l in A by lia. nia.
   + rewrite Z.min_l in A by lia. nia.
Qed.
Lemma no_bounce n : 0<=n -> N.kick_rise n<=42.
Proof.
 intro H. unfold N.kick_rise. destruct (Z.leb_spec n 44);
 destruct (Z_le_gt_dec n 6);nia.
Qed.

(** Start in the timer=5 arm of common_slide_action_with_jump, the
    only one that tests for a jump. With no A edge, continue to the
    sliding update without entering the jump arm, even on fresh Z. *)
Definition no_jump f :=
 exists yes other rest t tmp,
 fn_body f = Ssequence (Ssequence (Sset t (Efield
    (Ederef F.mario (Tstruct M._MarioState noattr)) M._actionTimer tushort))
    (Sifthenelse (Ebinop Oeq (Etempvar t tushort) (Econst_int (Int.repr 5) tint) tint)
     (Ssequence (Sset tmp F.input) (Sifthenelse (test tmp 2) yes Sskip)) other)) rest /\
 forall (ge:genv) le m block flags k,
 F.layout ge -> le ! M._m=Some (Vptr block Ptrofs.zero) ->
 Mem.load Mint16unsigned m block 2=Some (Vint flags) -> polled flags 2=false ->
 @Smallstep.star _ _ Clight.step2 ge
  (State f (Ssequence (Sset tmp F.input) (Sifthenelse (test tmp 2) yes Sskip))
    (Kseq rest k) empty_env le m) E0
  (State f rest k empty_env (PTree.set tmp (Vint flags) le) m).
Lemma gate : no_jump M.f_common_slide_action_with_jump /\
 no_jump V.f_common_slide_action_with_jump.
Proof.
 split; unfold no_jump; do 5 eexists; split; try reflexivity.
 all: intros ge le m block flags k L P B A;
   eapply star_left; [apply step_seq| |reflexivity].
 all: eapply star_left; [apply step_set; eapply F.read_input; eassumption| |reflexivity].
 all: eapply star_left; [apply step_skip_seq| |reflexivity].
 all: eapply star_left;
  [eapply step_ifthenelse with (v1:=Vint (Int.and flags (Int.repr 2))) (b:=false);
    [apply guard_cond|change (Some (polled flags 2) = Some false); now rewrite A]
  |eapply star_left; [apply step_skip_seq|apply star_refl|reflexivity]
  |reflexivity].
Qed.

Local Open Scope R_scope.
Definition kick_miss := forall x y z,
 ((exists n, (0<=n)%Z /\ y<= -4484+IZR (N.kick_rise n)) \/
  (exists i j, (7<=i)%Z /\ (0<=j)%Z /\ y<= -4484+IZR (gain i j))) ->
 y<= -4442 /\ ~BoxStar.ready x y z.
Lemma short : kick_miss.
Proof.
 intros x y z T. assert (H:y<= -4442).
 { destruct T as [(n&H&B)|(i&j&I&D&B)].
   - pose proof (IZR_le _ _ (no_bounce n H)). lra.
   - pose proof (IZR_le _ _ (height i j I D)). lra. }
 split; [exact H|]. intro A. apply BoxStar.exact_target in A.
 destruct A as [_ [L _]]. lra.
Qed.

(** 3977 uses the reported XZ to three decimal places. 65 is the last
    pre-Z update of the supplied 1601 continuation, exact dyadics.
    Locations and dispatch are joined as local tests. Neither trace
    is derived here from the castle warp. *)
Definition near_x := -6380138/1000.
Definition near_z := 5763525/1000.
Definition aim_x := -3277304/512.
Definition aim_y := -2261793/512.
Definition aim_z := 2954619/512.
Definition can_press f x y z :=
 60<=y+4484 /\ BoxStar.ready x y z /\
 forall (ge:genv) le m block flags k,
 F.layout ge -> le ! J._m=Some(Vptr block Ptrofs.zero) ->
 Mem.load Mint16unsigned m block 2=Some(Vint flags) ->
 polled flags 32768=true -> polled flags 8192=false ->
 reaches f ge le m k 8390825.
Lemma works f x y z : gets f -> BoxStar.cuboid x y z -> can_press f x y z.
Proof.
 intros H T. split; [unfold BoxStar.cuboid in T;lra|].
 split;[now apply BoxStar.cuboid_ok|].
 intros ge le m block flags k L P V0 Z0 B.
 specialize (H ge le m block flags k L P V0 Z0). now rewrite B in H.
Qed.
Definition examples f :=
 ~BoxStar.ready near_x (-4484) near_z /\
 can_press f near_x (-4424) near_z /\
 can_press f aim_x aim_y aim_z.
Lemma examples_ok f : gets f -> examples f.
Proof.
 intro G. split.
 - intro A. apply BoxStar.exact_target in A. destruct A as [_ [L _]]. lra.
 - split; apply works; [exact G| |exact G|];
   unfold BoxStar.cuboid, near_x, near_z, aim_x, aim_y, aim_z; lra.
Qed.

(** Number the first full airborne movement 1. These are the exact
    pre-Z height windows on the ordinary no-contact vertical arcs. *)
Local Open Scope Z_scope.
Definition windows := forall n, 0<=n ->
 (60<=N.rise 20 n<114 <-> 5<=n<=6) /\
 (60<=N.rise 30 n<114 <-> 3<=n<=5 \/ 11<=n<=13) /\
 (60<=N.rise 26 n<114 <-> 3<=n<=11).
Lemma times : windows.
Proof.
 intros n H. unfold N.rise.
 change ((20+78)/4) with 24. change ((30+78)/4) with 27.
 change ((26+78)/4) with 26.
 split.
 - destruct (Z.min_spec n 24) as [[L E]|[L E]];rewrite E;
   destruct (Z_le_gt_dec n 5);split;nia.
 - split.
   + destruct (Z.min_spec n 27) as [[L E]|[L E]];rewrite E;
     destruct (Z_le_gt_dec n 7);destruct (Z_le_gt_dec n 2);
     destruct (Z_le_gt_dec n 5);split;nia.
   + assert (S:0<=(n-7)*(n-7)) by (destruct (Z_le_gt_dec n 7);nia).
     destruct (Z.min_spec n 26) as [[L E]|[L E]];rewrite E;
     destruct (Z_le_gt_dec n 2);destruct (Z_le_gt_dec n 11);split;nia.
Qed.
Definition edge raw :=
 polled (Int.repr raw) 32768=true /\ polled (Int.repr raw) 8192=false /\
 polled (Int.repr raw) 2=false.
Definition boundary :=
 inventory /\ no_jump M.f_common_slide_action_with_jump /\
 no_jump V.f_common_slide_action_with_jump /\ edge 32768 /\ edge 32896 /\
 gets J.f_act_freefall /\ gets U.f_act_freefall /\
 examples J.f_act_freefall /\ examples U.f_act_freefall /\
 windows /\ N.rise 26 3=66 /\ N.kick_rise 6=42 /\
 (forall i j, 7<=i -> 0<=j ->
 climb i (j+1)=climb i j+Z.max 0 (speed i-2*j)) /\
 kick_miss /\ N.punch EarlyGround.jp /\ N.punch EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct code as [A B]. destruct gate as [L H].
 destruct N.terrain as [_ [_ [P Q]]].
 split;[exact observed|]. split;[exact L|]. split;[exact H|].
 split;[repeat split;reflexivity|]. split;[repeat split;reflexivity|].
 split;[exact A|]. split;[exact B|].
 split;[exact (examples_ok _ A)|]. split;[exact (examples_ok _ B)|].
 split;[exact times|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact advance|]. split;[exact short|].
 exact (conj (N.punch_block _ P) (N.punch_block _ Q)).
Qed.
End DeckPound.
Theorem deck_pound_checked : DeckPound.boundary.
Proof. exact DeckPound.checked. Qed.
