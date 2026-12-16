(** Why the same two set bits produce different action choices. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Floats Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source FastReset FlagPoll GroundFlags.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module GroundChoice.
Module M := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Module F := FastReset.
Module P := FlagPoll.
Module G := GroundFlags.

(** Action eligibility controls the next poll, independently of whether
    the current handler obeys first person. *)
Definition accepts := [67109952;67109957;67109962;75531353;201327165;205521409].
Definition refuses := [8651858;9176147;8389719;132194].
Definition classified :=
  forallb (fun n => negb (P.denied (Int.repr n))) accepts &&
  forallb (fun n => P.denied (Int.repr n)) refuses.
Definition clears f :=
  forall n, In n refuses ->
  forall ge le m b g c pre post,
    Forall (fun k => In k G.before) pre -> Forall (fun k => In k G.after) post ->
    P.poll ge le m b g c (Int.repr n) (G.rebuild_word pre Int.zero) ->
    Mem.valid_access m Mint16unsigned b 2 Writable ->
    Mem.valid_access m Mint16signed g 0 Writable ->
    exists le' m' cam w, P.operation f ge le m le' m' /\
      Mem.load Mint16signed m' g 0 = Some (Vint cam) /\
      Mem.load Mint16unsigned m' b 2 = Some (Vint w) /\
      Int.testbit cam 13 = false /\
      Int.testbit (G.rebuild_word post w) 4 = false.
Lemma rejects f : G.result f -> clears f.
Proof.
  intros H n I ge le m b g c pre post A B L W V.
  assert (D : G.decision c (Int.repr n) = false).
  { unfold G.decision. assert (R : P.denied (Int.repr n) = true).
    { simpl in I. repeat destruct I as [<-|I]; try contradiction; reflexivity. }
    now rewrite R, andb_false_r. }
  specialize (H _ _ _ _ _ _ _ _ _ A B L W V). now rewrite D in H.
Qed.

Definition var t := Etempvar t tint.
Definition lit n := Econst_int (Int.repr n) tint.
Definition bit t n := Ebinop Oand (Etempvar t tushort) (lit n) tint.
Definition field name ty :=
  Efield (Ederef F.mario (Tstruct M._MarioState noattr)) name ty.
Definition area := field M._area (tptr (Tstruct M._Area noattr)).
Definition terrain := Efield
  (Ederef (Etempvar M._t'6 (tptr (Tstruct M._Area noattr)))
          (Tstruct M._Area noattr)) M._terrainType tushort.
Definition active := Ebinop Oeq (bit M._t'7 7) (lit 6) tint.
Definition velocity := field M._forwardVel tfloat.
Definition backward :=
  Ebinop Ole (Etempvar M._t'5 tfloat)
   (Eunop Oneg (Econst_single (Float32.of_bits (Int.repr 1065353216)) tfloat) tfloat) tint.
Definition ret n := Sreturn (Some (lit n)).
Definition check other downhill :=
  Ssequence
    (Ssequence (Sset M._t'4 F.input)
      (Sifthenelse (bit M._t'4 8)
        (Ssequence
          (Ssequence (Sset M._t'6 area)
             (Ssequence (Sset M._t'7 terrain) (Sset M._slideLevel active)))
          (Ssequence
            (Ssequence (Sset M._t'5 velocity) (Sset M._movingBackward backward))
            (Ssequence
              (Ssequence
                (Sifthenelse (var M._slideLevel) (Sset M._t'1 (lit 1)) other)
                (Sifthenelse (var M._t'1) (Sset M._t'2 (lit 1)) downhill))
              (Sifthenelse (var M._t'2) (ret 1) Sskip)))) Sskip))
    (ret 0).

Definition ins le raw := PTree.set M._t'4 (Vint raw) le.
Definition ar le raw ptr := PTree.set M._t'6 ptr (ins le raw).
Definition terr le raw ptr kind :=
  PTree.set M._slideLevel (Vint Int.one)
    (PTree.set M._t'7 (Vint kind) (ar le raw ptr)).
Definition slides (f : function) :=
  forall ge le m b raw ptr kind v k,
    F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint raw) ->
    Int.and raw (Int.repr 8) = Int.repr 8 ->
    eval_expr ge empty_env (ins le raw) m area ptr ->
    eval_expr ge empty_env (ar le raw ptr) m terrain (Vint kind) ->
    Int.and kind (Int.repr 7) = Int.repr 6 ->
    eval_expr ge empty_env (terr le raw ptr kind) m velocity (Vsingle v) ->
    exists le', @Smallstep.star _ _ Clight.step2 ge
      (State f (fn_body f) k empty_env le m) E0
      (State f (ret 1) (Kseq (ret 0) k) empty_env le' m).

Ltac seqs := eapply star_left; [apply step_seq| |reflexivity].
Ltac next_seq := eapply star_left; [apply step_skip_seq| |reflexivity].
Ltac take_one :=
  eapply star_left; [eapply step_ifthenelse with (v1:=Vint Int.one) (b:=true);
    [apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; apply PTree.gss
    |reflexivity]| |reflexivity].
Ltac set_one := eapply star_left; [eapply step_set; constructor| |reflexivity].

Lemma slide_path f other downhill : fn_body f = check other downhill -> slides f.
Proof.
  intros H ge le m b raw ptr kind v k L R I Above A T Terr V.
  eexists. rewrite H. unfold check. seqs. seqs.
  eapply star_left; [eapply step_set; eapply F.read_input; eassumption| |reflexivity].
  next_seq. eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint (Int.repr 8)) (b:=true).
    + eapply eval_Ebinop with (v1:=Vint raw) (v2:=Vint (Int.repr 8)).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * change (Some (Vint (Int.and raw (Int.repr 8))) = Some (Vint (Int.repr 8))). now rewrite Above.
    + reflexivity.
  - seqs. seqs.
    eapply star_left; [eapply step_set; exact A| |reflexivity].
    next_seq. seqs.
    eapply star_left; [eapply step_set; exact T| |reflexivity].
    next_seq. eapply star_left.
    + eapply step_set with (v:=Vint Int.one).
      eapply eval_Ebinop with (v1:=Vint (Int.repr 6)) (v2:=Vint (Int.repr 6)).
      * eapply eval_Ebinop with (v1:=Vint kind) (v2:=Vint (Int.repr 7)).
        -- apply eval_Etempvar. apply PTree.gss.
        -- constructor.
        -- change (Some (Vint (Int.and kind (Int.repr 7))) = Some (Vint (Int.repr 6))). now rewrite Terr.
      * constructor.
      * reflexivity.
    + next_seq. seqs. seqs.
      eapply star_left; [eapply step_set; exact V| |reflexivity].
      next_seq. eapply star_left.
      * eapply step_set. eapply eval_Ebinop with (v1:=Vsingle v).
        -- apply eval_Etempvar. apply PTree.gss.
        -- eapply eval_Eunop; [constructor|reflexivity].
        -- reflexivity.
      * next_seq. seqs. seqs. take_one. set_one. next_seq.
        take_one. set_one. next_seq. take_one. apply star_refl.
      * reflexivity.
    + reflexivity.
  - reflexivity.
Qed.

(** After should_begin_sliding returns true, the first setter in walking
    and moving punch is BEGIN_SLIDING. The first-person and held-A
    alternatives occur later in the respective generated handlers. *)
Definition setter tmp n :=
  Scall (Some tmp)
    (Evar M._set_mario_action (Tfunction [F.ptr;tuint;tuint] tuint cc_default))
    [F.mario;lit n;lit 0].
Definition branch tmp n :=
  Ssequence (setter tmp n) (Sreturn (Some (Etempvar tmp tuint))).
Definition choose :=
  Sifthenelse (var M._t'2) (branch M._t'1 80) Sskip.
Definition slide_call :=
  Scall (Some M._t'2) (Evar M._should_begin_sliding
                         (Tfunction [F.ptr] tint cc_default)) [F.mario].
Definition goes_to_slide f :=
  forall ge le m k, le ! M._t'2 = Some (Vint Int.one) ->
    @Smallstep.star _ _ Clight.step2 ge
      (State f choose k empty_env le m) E0
      (State f (setter M._t'1 80) (Kseq (Sreturn (Some (Etempvar M._t'1 tuint))) k)
        empty_env le m).
Lemma select_slide f : goes_to_slide f.
Proof.
  intros ge le m k L. eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint Int.one) (b:=true);
      [apply eval_Etempvar; exact L|reflexivity].
  - unfold branch. seqs. apply star_refl.
  - reflexivity.
Qed.
Definition walking f :=
  exists before drop t start rest,
    fn_body f = Ssequence before (Ssequence drop
      (Ssequence (Ssequence slide_call choose)
        (Ssequence (Ssequence (Sset t F.input) (Sifthenelse (bit t 16) start Sskip))
          rest))) /\
    occurs (F.calls M._begin_braking_action) start = true /\ goes_to_slide f.
Definition punching f :=
  exists rest, fn_body f = Ssequence (Ssequence slide_call choose) rest /\ goes_to_slide f.

(** Braking has its own B check even after first person suppresses
    the common exits. The speed routine between these two fragments
    must report that braking continues. *)
Definition gate analog common :=
  Ssequence
    (Ssequence (Sset M._t'11 F.input)
       (Sifthenelse (F.cond M._t'11) analog (Sset M._t'2 (lit 0))))
    (Sifthenelse (var M._t'2) common Sskip).
Definition bypass analog common :=
  forall ge le m b raw,
    F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint (Int.or raw F.bit)) ->
    exists le', exec_stmt function_entry2 ge empty_env le m (gate analog common)
      E0 le' m Out_normal.
Lemma brake_guard a c : bypass a c.
Proof.
  intros ge le m b raw L Ptr V. unfold gate. eexists.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + apply exec_Sset. eapply F.read_input; eassumption.
    + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
      * apply F.false_guard.
      * reflexivity.
      * apply exec_Sset. constructor.
  - eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
    + apply eval_Etempvar. apply PTree.gss.
    + reflexivity.
    + constructor.
Qed.
Definition attack :=
  Ssequence (Sset M._t'10 F.input)
    (Sifthenelse (bit M._t'10 8192) (branch M._t'5 8389719) Sskip).
Definition after_speed stop := Sifthenelse (var M._t'4) stop Sskip.
Definition reaches_b f stop tail :=
  forall ge le m b raw k,
    F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    le ! M._t'4 = Some (Vint Int.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint raw) ->
    Int.and raw (Int.repr 8192) = Int.repr 8192 ->
    @Smallstep.star _ _ Clight.step2 ge
      (State f (after_speed stop) (Kseq (Ssequence attack tail) k) empty_env le m) E0
      (State f (setter M._t'5 8389719)
        (Kseq (Sreturn (Some (Etempvar M._t'5 tuint))) (Kseq tail k))
        empty_env (PTree.set M._t'10 (Vint raw) le) m).
Lemma brake_attack f stop tail : reaches_b f stop tail.
Proof.
  intros ge le m b raw k L Ptr S V B. unfold after_speed, attack.
  eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint Int.zero) (b:=false).
    + apply eval_Etempvar; exact S.
    + reflexivity.
  - next_seq. seqs. seqs.
    eapply star_left; [eapply step_set; eapply F.read_input; eassumption| |reflexivity].
    next_seq. eapply star_left.
    + eapply step_ifthenelse with (v1:=Vint (Int.repr 8192)) (b:=true).
      * eapply eval_Ebinop with (v1:=Vint raw) (v2:=Vint (Int.repr 8192)).
        -- apply eval_Etempvar. apply PTree.gss.
        -- constructor.
        -- change (Some (Vint (Int.and raw (Int.repr 8192))) = Some (Vint (Int.repr 8192))).
           now rewrite B.
      * reflexivity.
    + unfold branch. seqs. apply star_refl.
    + reflexivity.
  - reflexivity.
Qed.
Definition braking f :=
  exists a c sig args stop tail,
    fn_body f = Ssequence (gate a c)
      (Ssequence (Ssequence
        (Scall (Some M._t'4) (Evar M._apply_slope_decel sig) args)
        (after_speed stop)) (Ssequence attack tail)) /\
    occurs (F.calls M._check_common_action_exits) c = true /\
    occurs (F.changes_to 201327165) stop = true /\
    bypass a c /\ reaches_b f stop tail.
Lemma brake_paths : braking M.f_act_braking /\ braking U.f_act_braking.
Proof.
  split; unfold braking; do 6 eexists; split; [reflexivity| |reflexivity|].
  all: split; [reflexivity|]; split; [reflexivity|]; split; [apply brake_guard|apply brake_attack].
Qed.

(** Two tempting ways to start braking on the T11 road. With ABOVE_SLIDE
    already set the generated handlers reach the earlier slide setter.
    The call itself and generation of the input bit are outside this step. *)
Definition early_slide (f:function) (n:Z) :=
  exists tail,
    occurs (F.changes_to 67109957) tail = true /\
    forall ge le m b raw k,
      F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
      Mem.load Mint16unsigned m b 2 = Some (Vint raw) ->
      Int.and raw (Int.repr 8) = Int.repr 8 ->
      exists le', @Smallstep.star _ _ Clight.step2 ge
        (State f (fn_body f) k empty_env le m) E0
        (State f (setter M._t'1 n)
          (Kseq (Sreturn (Some (Etempvar M._t'1 tuint))) (Kseq tail k))
          empty_env le' m).
Lemma before_brake f t n tail :
  fn_body f = Ssequence
    (Ssequence (Sset t F.input)
      (Sifthenelse (bit t 8) (branch M._t'1 n) Sskip)) tail ->
  occurs (F.changes_to 67109957) tail = true -> early_slide f n.
Proof.
  intros H B. exists tail. split; [exact B|].
  intros ge le m b raw k L R I Above.
  eexists. rewrite H. seqs. seqs.
  eapply star_left; [eapply step_set; eapply F.read_input; eassumption| |reflexivity].
  next_seq. eapply star_left.
  - eapply step_ifthenelse with (v1:=Vint (Int.repr 8)) (b:=true).
    + eapply eval_Ebinop with (v1:=Vint raw) (v2:=Vint (Int.repr 8)).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * change (Some (Vint (Int.and raw (Int.repr 8))) = Some (Vint (Int.repr 8))).
        now rewrite Above.
    + reflexivity.
  - unfold branch. seqs. apply star_refl.
  - reflexivity.
Qed.

Definition entries :=
  early_slide M.f_act_turning_around 80 /\ early_slide U.f_act_turning_around 80 /\
  early_slide M.f_act_crouch_slide 8651858 /\ early_slide U.f_act_crouch_slide 8651858.
Lemma slide_first : entries.
Proof.
  unfold entries. split; [eapply before_brake;reflexivity|].
  split; [eapply before_brake;reflexivity|].
  split; eapply before_brake;reflexivity.
Qed.

Definition boundary :=
  entries /\
  (braking M.f_act_braking /\ braking U.f_act_braking) /\
  classified = true /\
  clears jp_mario.f_update_mario_inputs /\ clears us_mario.f_update_mario_inputs /\
  slides M.f_should_begin_sliding /\ slides U.f_should_begin_sliding /\
  walking M.f_act_walking /\ walking U.f_act_walking /\
  punching M.f_act_move_punching /\ punching U.f_act_move_punching.
Theorem checked : boundary.
Proof.
  split; [exact slide_first|]. split; [exact brake_paths|].
  destruct G.checked as (_&_&_&_&_&A&B).
  split; [reflexivity|]. split; [exact (rejects _ A)|]. split; [exact (rejects _ B)|].
  split; [eapply slide_path;reflexivity|].
  split; [eapply slide_path;reflexivity|].
  split; [unfold walking; do 5 eexists;split;[reflexivity|split;[reflexivity|apply select_slide]]|].
  split; [unfold walking; do 5 eexists;split;[reflexivity|split;[reflexivity|apply select_slide]]|].
  split; unfold punching; eexists; split; [reflexivity|apply select_slide|reflexivity|apply select_slide].
Qed.
End GroundChoice.
