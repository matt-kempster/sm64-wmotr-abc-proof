(** The actual request clause of update_mario_inputs. Mario rebuilds
    input every frame. Subsequent speed handling is in FastReset. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes Errors
  Events Coqlib Globalenvs Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving us_mario_actions_moving
  jp_mario_actions_cutscene us_mario_actions_cutscene.
From PSS.Proofs Require Import Source CameraRequest FastReset.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module FlagPoll.
Module C := CameraRequest.
Module M := jp_mario.
Module F := FastReset.

Fixpoint nth_stmt (n : nat) s :=
  match n,s with
  | O,Ssequence a _ => a
  | S j,Ssequence _ b => nth_stmt j b
  | _,_ => Sskip
  end.

Definition fragment (f : function) := nth_stmt 8 (fn_body f).
Definition camera := Evar M._gCameraMovementFlags tshort.
Definition action :=
  Efield (Ederef F.mario (Tstruct M._MarioState noattr)) M._action tuint.
Definition mask := Int.repr 8192.
Definition allow := Int.repr 67108864.
Definition decel := Int.repr 67109962.
Definition air := Int.repr 16779404.
Definition record_input :=
  Ssequence (Sset M._t'13 F.input)
    (Sassign F.input (Ebinop Oor (Etempvar M._t'13 tushort)
      (Econst_int F.bit tint) tint)).
Definition clear_with tmp :=
  Ssequence (Sset tmp camera)
    (Sassign camera (Ebinop Oand (Etempvar tmp tshort)
      (Eunop Onotint (Econst_int mask tint) tint) tint)).
Definition clear_request := clear_with M._t'12.
Definition clause :=
  Ssequence (Sset M._t'10 camera)
   (Sifthenelse (Ebinop Oand (Etempvar M._t'10 tshort) (Econst_int mask tint) tint)
    (Ssequence (Sset M._t'11 action)
     (Sifthenelse (Ebinop Oand (Etempvar M._t'11 tuint)
       (Ebinop Oshl (Econst_int Int.one tint) (Econst_int (Int.repr 26) tint) tint) tuint)
       record_input clear_request)) Sskip).

Lemma jp : fragment M.f_update_mario_inputs = clause.
Proof. reflexivity. Qed.
Lemma us : fragment us_mario.f_update_mario_inputs = clause.
Proof. reflexivity. Qed.

Definition offsets (ge : genv) :=
  exists co, (ge : composite_env) ! M._MarioState = Some co /\
    field_offset ge M._input (co_members co) = OK (2,Full) /\
    field_offset ge M._action (co_members co) = OK (12,Full).

Lemma field_read (ge : genv) le m b a :
  offsets ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mint32 m b 12 = Some (Vint a) ->
  eval_expr ge empty_env le m action (Vint a).
Proof.
  intros (co&Hco&_&Hoff) P V.
  eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 12)) (bf:=Full).
  - unfold action, F.mario, F.ptr. eapply eval_Efield_struct with (co:=co).
    + eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; exact P|].
      apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact Hco.
    + exact Hoff.
  - eapply deref_loc_value with (chunk:=Mint32); [reflexivity|exact V].
Qed.

Lemma camera_read (ge : genv) le m b c :
  Genv.find_symbol ge M._gCameraMovementFlags = Some b ->
  Mem.load Mint16signed m b 0 = Some (Vint c) ->
  eval_expr ge empty_env le m camera (Vint c).
Proof.
  intros P V.
  eapply eval_Elvalue with (ofs:=Ptrofs.zero) (bf:=Full).
  - apply eval_Evar_global; [reflexivity|exact P].
  - eapply deref_loc_value with (chunk:=Mint16signed); [reflexivity|exact V].
Qed.

Lemma requested c : C.on c -> Int.and c mask = mask.
Proof.
  unfold C.on. intro H.
  apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and by assumption.
  change (Int.testbit c i && Int.testbit (Int.shl Int.one (Int.repr 13)) i =
          Int.testbit (Int.shl Int.one (Int.repr 13)) i).
  rewrite Int.bits_shl by assumption.
  change (Int.unsigned (Int.repr 13)) with 13.
  destruct (zlt i 13); [apply andb_false_r|].
  rewrite Int.bits_one.
  destruct (zeq (i-13) 0); [assert (i=13) by lia; subst i; rewrite andb_true_r; exact H|apply andb_false_r].
Qed.

Definition denied (act : int) := Int.eq (Int.and act allow) Int.zero.
Definition chosen (act : int) :=
  if denied act then clear_request else record_input.

Definition temps le c a :=
  PTree.set M._t'11 (Vint a) (PTree.set M._t'10 (Vint c) le).

Lemma branches ge le m b g c a le' m' :
  offsets ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
  Genv.find_symbol ge M._gCameraMovementFlags = Some g ->
  Mem.load Mint16signed m g 0 = Some (Vint c) ->
  Mem.load Mint32 m b 12 = Some (Vint a) -> C.on c ->
  exec_stmt function_entry2 ge empty_env (temps le c a) m (chosen a)
     E0 le' m' Out_normal ->
  exec_stmt function_entry2 ge empty_env le m clause E0 le' m' Out_normal.
Proof.
  intros L P G V A H Y. unfold clause.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - apply exec_Sset. eapply camera_read; eassumption.
  - eapply exec_Sifthenelse with (v1:=Vint mask) (b:=true).
    + eapply eval_Ebinop with (v1:=Vint c) (v2:=Vint mask).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * change (Some (Vint (Int.and c mask)) = Some (Vint mask)).
        now rewrite requested.
    + reflexivity.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * apply exec_Sset. eapply field_read; [exact L| |exact A].
        rewrite PTree.gso by discriminate. exact P.
      * eapply exec_Sifthenelse with (v1:=Vint (Int.and a allow))
          (b:=negb (Int.eq (Int.and a allow) Int.zero)).
        -- eapply eval_Ebinop with (v1:=Vint a) (v2:=Vint allow).
           ++ apply eval_Etempvar. apply PTree.gss.
           ++ eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint (Int.repr 26));
                [constructor|constructor|reflexivity].
           ++ reflexivity.
        -- reflexivity.
        -- unfold chosen, denied, temps in Y. destruct (Int.eq (Int.and a allow) Int.zero); exact Y.
Qed.

Lemma short_input raw :
  Int.zero_ext 16 (Int.or raw F.bit) = Int.or (Int.zero_ext 16 raw) F.bit.
Proof.
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_or by assumption.
  rewrite !Int.bits_zero_ext by lia.
  destruct (zlt i 16).
  - now rewrite Int.bits_or by assumption.
  - change F.bit with (Int.shl Int.one (Int.repr 4)).
    rewrite Int.bits_shl by assumption.
    change (Int.unsigned (Int.repr 4)) with 4.
    destruct (zlt i 4); [lia|]. rewrite Int.bits_one.
    destruct (zeq (i-4) 0); [lia|reflexivity].
Qed.

Lemma record ge le m b raw m' :
  offsets ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mint16unsigned m b 2 = Some (Vint raw) ->
  Mem.store Mint16unsigned m b 2
    (Vint (Int.zero_ext 16 (Int.or raw F.bit))) = Some m' ->
  exists le', exec_stmt function_entry2 ge empty_env le m record_input E0 le' m' Out_normal.
Proof.
  intros (co&D&T&_) P L W. unfold record_input. eexists.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - apply exec_Sset. eapply F.read_input; [exists co; auto|exact P|exact L].
  - eapply exec_Sassign with (loc:=b) (bf:=Full)
      (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 2))
      (v2:=Vint (Int.or raw F.bit)) (v:=Vint (Int.zero_ext 16 (Int.or raw F.bit))).
    + unfold F.input, F.mario, F.ptr. eapply eval_Efield_struct with (co:=co).
      * eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar|apply deref_loc_copy; reflexivity].
        rewrite PTree.gso by discriminate. exact P.
      * reflexivity.
      * exact D.
      * exact T.
    + eapply eval_Ebinop with (v1:=Vint raw) (v2:=Vint F.bit).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * reflexivity.
    + reflexivity.
    + eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact W].
Qed.

Definition cleared c := Int.sign_ext 16 (Int.and c (Int.not mask)).

Lemma clear_at tmp (ge : genv) le m g c m' :
  Genv.find_symbol ge M._gCameraMovementFlags = Some g ->
  Mem.load Mint16signed m g 0 = Some (Vint c) ->
  Mem.store Mint16signed m g 0 (Vint (cleared c)) = Some m' ->
  exists le', exec_stmt function_entry2 ge empty_env le m (clear_with tmp) E0 le' m' Out_normal.
Proof.
  intros G L W. unfold clear_with. eexists.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - apply exec_Sset. eapply camera_read; eassumption.
  - eapply exec_Sassign with (loc:=g) (bf:=Full) (ofs:=Ptrofs.zero)
      (v2:=Vint (Int.and c (Int.not mask))) (v:=Vint (cleared c)).
    + apply eval_Evar_global; [reflexivity|exact G].
    + eapply eval_Ebinop with (v1:=Vint c) (v2:=Vint (Int.not mask)).
      * apply eval_Etempvar. apply PTree.gss.
      * eapply eval_Eunop with (v1:=Vint mask); [constructor|reflexivity].
      * reflexivity.
    + reflexivity.
    + eapply assign_loc_value with (chunk:=Mint16signed); [reflexivity|exact W].
Qed.

(** A poll begins with the camera request from the preceding history.
    The controller, geometry and button code may have built any raw
    input. The camera word and Mario must occupy distinct blocks. *)
Record poll (ge : genv) (le : temp_env) (m : mem) (b g : block)
            (c a raw : int) : Prop := {
  fields : offsets ge;
  pointer : le ! M._m = Some (Vptr b Ptrofs.zero);
  symbol : Genv.find_symbol ge M._gCameraMovementFlags = Some g;
  distinct : g <> b;
  flag_load : Mem.load Mint16signed m g 0 = Some (Vint c);
  action_load : Mem.load Mint32 m b 12 = Some (Vint a);
  input_load : Mem.load Mint16unsigned m b 2 = Some (Vint raw)
}.

Definition operation f ge le m le' m' :=
  exec_stmt function_entry2 ge empty_env le m (fragment f) E0 le' m' Out_normal.

(** At the later movement guard, allow any further OR of other input
    bits. This includes both conditional ORs after the poll. We require
    the field to be carried to the guard, without assuming its bit value. *)
Definition delivers (ge : genv) b (after : mem) f :=
  exists pre tmp choices ret test tail,
    fn_body f = Ssequence pre (Ssequence (F.guarded tmp choices)
      (Ssequence (Ssequence (F.speed ret) test) tail)) /\
    F.bypassed choices = true /\
    forall le m k word more,
      le ! M._m = Some (Vptr b Ptrofs.zero) ->
      Mem.load Mint16unsigned after b 2 = Some (Vint word) ->
      Mem.load Mint16unsigned m b 2 = Some (Vint (Int.or word more)) ->
      @Smallstep.star _ _ Clight.step2 ge
        (State f (Ssequence (F.guarded tmp choices)
          (Ssequence (Ssequence (F.speed ret) test) tail)) k empty_env le m) E0
        (State f (F.speed ret) (Kseq test (Kseq tail k)) empty_env
          (PTree.set tmp (Vint (Int.or word more)) le) m).

Lemma deliver ge b after f raw :
  F.actual f -> offsets ge ->
  Mem.load Mint16unsigned after b 2 = Some (Vint (Int.or raw F.bit)) ->
  delivers ge b after f.
Proof.
  intros (pre&tmp&choices&ret&test&tail&B&R&Steps) (co&T&I&A) V.
  exists pre,tmp,choices,ret,test,tail. split; [exact B|]. split; [exact R|].
  intros le m k word more P H L. rewrite V in H. injection H as E. subst word.
  assert (Q : Int.or (Int.or raw F.bit) more = Int.or (Int.or raw more) F.bit).
  { rewrite !Int.or_assoc. now rewrite (Int.or_commut F.bit more). }
  rewrite Q in L |- *. apply Steps with (block:=b); [exists co; auto|exact P|exact L].
Qed.

(** Any eligible action records the bit. The last conjunct applies only
    if execution subsequently reaches the deceleration guard. *)
Definition active table f movement :=
  forall history start ge le m b g a raw,
    C.valid table history -> C.on start -> denied a = false ->
    poll ge le m b g (C.run history start) a raw ->
    Mem.valid_access m Mint16unsigned b 2 Writable ->
    exists le' m',
      operation f ge le m le' m' /\
      Mem.load Mint16signed m' g 0 = Some (Vint (C.run history start)) /\
      C.on (C.run history start) /\
      Mem.load Mint16unsigned m' b 2 =
        Some (Vint (Int.or (Int.zero_ext 16 raw) F.bit)) /\
      delivers ge b m' movement.

Lemma moving table f movement : C.screen table = true -> fragment f = clause ->
  F.actual movement -> active table f movement.
Proof.
  intros Screen Body Guard history start ge le m b g a raw V H Yes [L P G D Flag A I] W.
  pose proof (C.arbitrary _ _ _ Screen V H) as On.
  set (c := C.run history start) in *.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.zero_ext 16 (Int.or raw F.bit))) W)
    as [m' Store].
  assert (T : (temps le c a) ! M._m = Some (Vptr b Ptrofs.zero)).
  { unfold temps. rewrite !PTree.gso by discriminate. exact P. }
  destruct (record _ _ _ _ _ _ L T I Store) as [le' X].
  exists le',m'. split.
  - unfold operation. rewrite Body. eapply branches; [exact L|exact P|exact G|exact Flag|exact A|exact On|].
    unfold chosen. rewrite Yes. exact X.
  - split.
    + rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (left; exact D). exact Flag.
    + split; [assumption|].
      assert (Output : Mem.load Mint16unsigned m' b 2 =
        Some (Vint (Int.or (Int.zero_ext 16 raw) F.bit))).
      { rewrite (Mem.load_store_same _ _ _ _ _ _ Store).
        change (Some (Vint (Int.zero_ext 16 (Int.zero_ext 16 (Int.or raw F.bit)))) =
          Some (Vint (Int.or (Int.zero_ext 16 raw) F.bit))).
        rewrite Int.zero_ext_idem by lia. now rewrite short_input. }
      split; [exact Output|]. eapply deliver; eassumption.
Qed.

Definition ineligible f :=
  forall ge le m b g c a raw,
    C.on c -> denied a = true -> poll ge le m b g c a raw ->
    Mem.valid_access m Mint16signed g 0 Writable ->
    exists le' m' c',
      operation f ge le m le' m' /\
      Mem.load Mint16signed m' g 0 = Some (Vint c') /\
      Int.testbit c' 13 = false /\
      Mem.load Mint16unsigned m' b 2 = Some (Vint raw).

Lemma reject f : fragment f = clause -> ineligible f.
Proof.
  intros Body ge le m b g c a raw On No [L P G D Flag A I] W.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (cleared c)) W) as [m' Store].
  destruct (clear_at M._t'12 ge (temps le c a) m g c m' G Flag Store) as [le' X].
  exists le', m', (Int.sign_ext 16 (cleared c)). split.
  - unfold operation. rewrite Body. eapply branches; [exact L|exact P|exact G|exact Flag|exact A|exact On|].
    unfold chosen. rewrite No. exact X.
  - split.
    + exact (Mem.load_store_same _ _ _ _ _ _ Store).
    + split.
      * unfold cleared. rewrite !Int.bits_sign_ext by (unfold Int.zwordsize; simpl; lia).
        change (Int.testbit (Int.and c (Int.not mask)) 13 = false).
        rewrite Int.bits_and by (unfold Int.zwordsize; simpl; lia).
        change (Int.testbit c 13 && false = false). apply andb_false_r.
      * rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (left; congruence). exact I.
Qed.

Definition no_request f :=
  forall (ge : genv) le m g c, Genv.find_symbol ge M._gCameraMovementFlags = Some g ->
    Mem.load Mint16signed m g 0 = Some (Vint c) ->
    Int.and c mask = Int.zero ->
    operation f ge le m (PTree.set M._t'10 (Vint c) le) m.

Lemma idle_poll f : fragment f = clause -> no_request f.
Proof.
  intros Body ge le m g c G L B. unfold operation. rewrite Body. unfold clause.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - apply exec_Sset. eapply camera_read; eassumption.
  - eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
    + eapply eval_Ebinop with (v1:=Vint c) (v2:=Vint mask).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * change (Some (Vint (Int.and c mask)) = Some (Vint Int.zero)). now rewrite B.
    + reflexivity.
    + constructor.
Qed.

(** Check both action words on the generated transitions. *)
Definition left_ground (s : statement) :=
  match s with
  | Sswitch _ (LScons (Some 0) (Ssequence call _) _) =>
      F.changes_to 16779404 call
  | _ => false
  end.

Definition tags :=
  negb (denied decel) && denied air &&
  Source.occurs (F.changes_to 67109962) (fn_body jp_mario_actions_moving.f_begin_braking_action) &&
  Source.occurs (F.changes_to 67109962) (fn_body us_mario_actions_moving.f_begin_braking_action) &&
  Source.occurs left_ground (fn_body jp_mario_actions_moving.f_act_decelerating) &&
  Source.occurs left_ground (fn_body us_mario_actions_moving.f_act_decelerating).

(** Direct intro clear, distinct from the one in update_mario_inputs.
    Check the two switch cases and the guard in the generated bodies.
    The execution below stops before the call requesting idle. *)
Module JI := jp_mario_actions_cutscene.
Module UI := us_mario_actions_cutscene.

Fixpoint case_calls (label : Z) callee ls :=
  match ls with
  | LSnil => false
  | LScons (Some k) body rest =>
      if Z.eqb k label then Source.occurs (F.calls callee) body
      else case_calls label callee rest
  | LScons None _ rest => case_calls label callee rest
  end.
Definition group_dispatch s :=
  match s with
  | Ssequence (Sset t (Evar g _))
      (Ssequence (Sset u (Efield (Ederef (Etempvar p _) _) field _))
        (Sswitch (Ebinop Oand (Etempvar r _) (Econst_int bits _) _) ls)) =>
      Pos.eqb g M._gMarioState && Pos.eqb p t && Pos.eqb field M._action &&
      Pos.eqb r u && Int.eq bits (Int.repr 448) &&
      case_calls 64 M._mario_execute_moving_action ls &&
      case_calls 256 M._mario_execute_cutscene_action ls
  | _ => false
  end.
Definition group_checks :=
  Source.occurs group_dispatch (fn_body M.f_execute_mario_action) &&
  Source.occurs group_dispatch (fn_body us_mario.f_execute_mario_action) &&
  Int.eq (Int.and decel (Int.repr 448)) (Int.repr 64) &&
  Int.eq (Int.and (Int.repr 67113729) (Int.repr 448)) (Int.repr 256).

Definition dispatch field label callee s :=
  match s with
  | Ssequence (Sset t src) (Sswitch (Etempvar u _) ls) =>
      F.field_on_m field src && Pos.eqb t u && case_calls label callee ls
  | _ => false
  end.
Definition intro_path handler intro :=
  Source.occurs (dispatch M._action 67113729 JI._act_intro_cutscene) (fn_body handler) &&
  Source.occurs (dispatch M._actionArg 6 JI._intro_cutscene_set_mario_to_idle) (fn_body intro).
Definition intro_guard :=
  Ebinop Oeq (Etempvar JI._t'2 tuchar) (Econst_int Int.zero tint) tint.
Definition intro_body idle stop :=
  let pt := tptr (Tstruct JI._Camera noattr) in
  Ssequence
    (Ssequence (Sset JI._t'1 (Evar JI._gCamera pt))
      (Ssequence (Sset JI._t'2
          (Efield (Ederef (Etempvar JI._t'1 pt) (Tstruct JI._Camera noattr))
            JI._cutscene tuchar))
        (Sifthenelse intro_guard (Ssequence (clear_with JI._t'3) idle) Sskip)))
    stop.
Definition intro_site f :=
  exists idle stop, fn_body f = intro_body idle stop /\
    F.changes_to 205521409 idle = true /\ F.calls JI._stop_and_set_height_to_floor stop = true /\
    C.writes (fn_body f) = [C.keep (Int.not mask)].

(** With the camera byte already loaded, the guard is true exactly
    at zero. In the other branch the generated statement is Sskip. *)
Definition intro_condition :=
  forall (ge : genv) le m k, le ! JI._t'2 = Some (Vint k) ->
    eval_expr ge empty_env le m intro_guard (Val.of_bool (Int.eq k Int.zero)) /\
    (k <> Int.zero -> forall yes,
      exec_stmt function_entry2 ge empty_env le m
        (Sifthenelse intro_guard yes Sskip) E0 le m Out_normal).
Lemma test_intro : intro_condition.
Proof.
  intros ge le m k L.
  assert (E : eval_expr ge empty_env le m intro_guard (Val.of_bool (Int.eq k Int.zero))).
  { unfold intro_guard. eapply eval_Ebinop with (v1:=Vint k) (v2:=Vint Int.zero).
    - apply eval_Etempvar. exact L.
    - constructor.
    - reflexivity. }
  split; [exact E|]. intros NE yes.
  pose proof (Int.eq_spec k Int.zero) as H.
  destruct (Int.eq k Int.zero); [contradiction|].
  eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false);
    [exact E|reflexivity|constructor].
Qed.

Definition intro_effect :=
  forall (ge : genv) le m g c,
    Genv.find_symbol ge M._gCameraMovementFlags = Some g ->
    Mem.load Mint16signed m g 0 = Some (Vint c) ->
    Mem.valid_access m Mint16signed g 0 Writable ->
    exists le' m' c',
      exec_stmt function_entry2 ge empty_env le m (clear_with JI._t'3) E0 le' m' Out_normal /\
      Mem.load Mint16signed m' g 0 = Some (Vint c') /\
      c' = C.apply_edit (C.keep (Int.not mask)) c /\ Int.testbit c' 13 = false.
Lemma intro_exec : intro_effect.
Proof.
  intros ge le m g c G L W.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (cleared c)) W) as [m' Store].
  destruct (clear_at JI._t'3 ge le m g c m' G L Store) as [le' X].
  exists le', m', (cleared c). split; [exact X|]. split.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Store) as E.
    change (Mem.load Mint16signed m' g 0 = Some (Vint (Int.sign_ext 16 (cleared c)))) in E.
    unfold cleared in *. rewrite Int.sign_ext_idem in E by (unfold Int.zwordsize; simpl; lia).
    exact E.
  - split; [reflexivity|]. apply (C.loss (C.keep (Int.not mask)) c); reflexivity.
Qed.

Definition intro_coverage :=
  group_checks = true /\ intro_condition /\
  intro_path JI.f_mario_execute_cutscene_action JI.f_act_intro_cutscene = true /\
  intro_path UI.f_mario_execute_cutscene_action UI.f_act_intro_cutscene = true /\
  intro_site JI.f_intro_cutscene_set_mario_to_idle /\
  intro_site UI.f_intro_cutscene_set_mario_to_idle /\ intro_effect.
Lemma intro_checked : intro_coverage.
Proof.
  split; [vm_compute; reflexivity|]. split; [exact test_intro|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eexists; eexists; repeat split; reflexivity|].
  split; [eexists; eexists; repeat split; reflexivity|]. exact intro_exec.
Qed.

Definition boundary :=
  C.boundary /\ intro_coverage /\ tags = true /\
  active C.us us_mario.f_update_mario_inputs us_mario_actions_moving.f_act_decelerating /\
  active C.jp M.f_update_mario_inputs jp_mario_actions_moving.f_act_decelerating /\
  ineligible us_mario.f_update_mario_inputs /\ ineligible M.f_update_mario_inputs /\
  no_request us_mario.f_update_mario_inputs /\ no_request M.f_update_mario_inputs.

Theorem checked : boundary.
Proof.
  split; [exact C.checked|]. split; [exact intro_checked|]. split; [vm_compute; reflexivity|].
  destruct F.checked as [_ [US JP]].
  exact (conj (moving _ _ _ C.us_checked us US)
    (conj (moving _ _ _ C.jp_checked jp JP) (conj (reject _ us)
      (conj (reject _ jp) (conj (idle_poll _ us) (idle_poll _ jp)))))).
Qed.
End FlagPoll.
