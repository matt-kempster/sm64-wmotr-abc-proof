(** The two independent input tests in act_walking.
    Execute the neutral test after the first-person clause and show
    which bits can still matter to this second request for braking. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Coqlib Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source FastReset FlagPoll GroundFlags.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module InputNeutral.
Module M := jp_mario.
Module J := jp_mario_actions_moving.
Module F := FastReset.
Module G := GroundFlags.

Definition lit n := Econst_int (Int.repr n) tint.
Definition mark := Int.repr 32.
Definition store :=
  Ssequence (Sset M._t'9 F.input)
    (Sassign F.input (Ebinop Oor (Etempvar M._t'9 tushort) (lit 32) tint)).
Definition predicate := Eunop Onotbool
  (Ebinop Oand (Etempvar M._t'8 tushort) (Ebinop Oor (lit 1) (lit 2) tint) tint) tint.
Definition check := Ssequence (Sset M._t'8 F.input) (Sifthenelse predicate store Sskip).
Definition fragment f := FlagPoll.nth_stmt 9 (fn_body f).
Definition quiet w := Int.eq (Int.and w (Int.repr 3)) Int.zero.

Lemma quiet_bits w : quiet w = negb (Int.testbit w 0 || Int.testbit w 1).
Proof.
  unfold quiet.
  pose proof (Int.eq_spec (Int.and w (Int.repr 3)) Int.zero) as Spec.
  destruct (Int.eq (Int.and w (Int.repr 3)) Int.zero); [rename Spec into Eq|rename Spec into Ne].
  - pose proof (f_equal (fun x => Int.testbit x 0) Eq) as A.
    pose proof (f_equal (fun x => Int.testbit x 1) Eq) as B.
    cbv beta in A,B.
    rewrite Int.bits_and, Int.bits_zero in A,B by (unfold Int.zwordsize; simpl; lia).
    change (Int.testbit w 0 && true = false) in A.
    change (Int.testbit w 1 && true = false) in B.
    rewrite andb_true_r in A,B. now rewrite A,B.
  - destruct (Int.testbit w 0) eqn:A; [reflexivity|].
    destruct (Int.testbit w 1) eqn:B; [reflexivity|].
    exfalso. apply Ne. apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and,Int.bits_zero by assumption.
    destruct (zeq i 0); [subst;now rewrite A|].
    destruct (zeq i 1); [subst;now rewrite B|].
    change (Int.testbit w i && Int.testbit (Int.zero_ext 2 (Int.repr 3)) i = false).
    rewrite Int.bits_zero_ext by lia. destruct (zlt i 2); [lia|apply andb_false_r].
Qed.

Lemma arm ge le m b w m' :
  F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mint16unsigned m b 2 = Some (Vint w) ->
  Mem.store Mint16unsigned m b 2 (Vint (Int.zero_ext 16 (Int.or w mark))) = Some m' ->
  exists le', exec_stmt function_entry2 ge empty_env le m store E0 le' m' Out_normal.
Proof.
  intros (co&D&T) P L W. unfold store. eexists.
  eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
  - apply exec_Sset. eapply F.read_input; [exists co; auto|exact P|exact L].
  - eapply exec_Sassign with (loc:=b) (bf:=Full)
      (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 2))
      (v2:=Vint (Int.or w mark)) (v:=Vint (Int.zero_ext 16 (Int.or w mark))).
    + unfold F.input, F.mario, F.ptr. eapply eval_Efield_struct with (co:=co).
      * eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar|apply deref_loc_copy; reflexivity].
        rewrite PTree.gso by discriminate. exact P.
      * reflexivity.
      * exact D.
      * exact T.
    + eapply eval_Ebinop with (v1:=Vint w) (v2:=Vint mark).
      * apply eval_Etempvar. apply PTree.gss.
      * constructor.
      * reflexivity.
    + reflexivity.
    + eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact W].
Qed.

Definition test f :=
  forall ge le m b w,
    F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    Mem.load Mint16unsigned m b 2 = Some (Vint w) ->
    Mem.valid_access m Mint16unsigned b 2 Writable ->
    exists le' m' out,
      exec_stmt function_entry2 ge empty_env le m (fragment f) E0 le' m' Out_normal /\
      Mem.load Mint16unsigned m' b 2 = Some (Vint out) /\
      Int.testbit out 5 = (Int.testbit w 5 || negb (Int.testbit w 0 || Int.testbit w 1)) /\
      Int.testbit out 4 = Int.testbit w 4.
Lemma evaluate f : fragment f = check -> test f.
Proof.
  intros E ge le m b w L Ptr Load W.
  set (l := PTree.set M._t'8 (Vint w) le).
  assert (T : eval_expr ge empty_env l m predicate (Vint (if quiet w then Int.one else Int.zero))).
  { unfold predicate. eapply eval_Eunop with (v1:=Vint (Int.and w (Int.repr 3))).
    - eapply eval_Ebinop with (v1:=Vint w) (v2:=Vint (Int.repr 3)).
      + apply eval_Etempvar. unfold l. apply PTree.gss.
      + eapply eval_Ebinop with (v1:=Vint Int.one) (v2:=Vint (Int.repr 2)); [constructor|constructor|reflexivity].
      + reflexivity.
    - change (Some (Val.of_bool (negb (negb (quiet w)))) =
              Some (Vint (if quiet w then Int.one else Int.zero))).
      destruct (quiet w); reflexivity. }
  rewrite E, <- quiet_bits. unfold check.
  destruct (quiet w).
  - destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.zero_ext 16 (Int.or w mark))) W)
      as [m' Store].
    assert (P : l ! M._m = Some (Vptr b Ptrofs.zero)).
    { unfold l. rewrite PTree.gso by discriminate. exact Ptr. }
    destruct (arm _ _ _ _ _ _ L P Load Store) as [l' D].
    exists l',m',(Int.zero_ext 16 (Int.or w mark)). split.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * apply exec_Sset. eapply F.read_input; eassumption.
      * eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true); [exact T|reflexivity|exact D].
    + split.
      * rewrite (Mem.load_store_same _ _ _ _ _ _ Store).
        change (Some (Vint (Int.zero_ext 16 (Int.zero_ext 16 (Int.or w mark)))) =
                Some (Vint (Int.zero_ext 16 (Int.or w mark)))).
        now rewrite Int.zero_ext_idem by lia.
      * split; rewrite Int.bits_zero_ext by lia.
        -- change (Int.testbit (Int.or w mark) 5 = (Int.testbit w 5 || true)).
           rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia). reflexivity.
        -- change (Int.testbit (Int.or w mark) 4 = Int.testbit w 4).
           rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia).
           change (Int.testbit w 4 || false = Int.testbit w 4). apply orb_false_r.
  - exists l,m,w. split.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * apply exec_Sset. eapply F.read_input; eassumption.
      * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false); [exact T|reflexivity|constructor].
    + rewrite orb_false_r. auto.
Qed.

(** Starting at the reset, earlier writes cannot bring yesterday's
    neutral flag forward. Neither held A nor first person affects quiet. *)
Lemma prior xs : Forall (fun k => In k (16::G.before)) xs ->
  forall w, Int.testbit (G.rebuild_word xs w) 5 = Int.testbit w 5.
Proof.
  induction 1 as [|k l H _ IH]; intro w; [reflexivity|].
  cbn [G.rebuild_word]. rewrite IH, Int.bits_zero_ext by lia.
  change (Int.testbit (Int.or w (Int.repr k)) 5 = Int.testbit w 5).
  rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia).
  assert (K : Int.testbit (Int.repr k) 5 = false).
  { simpl in H. repeat destruct H as [<-|H]; try contradiction; reflexivity. }
  now rewrite K, orb_false_r.
Qed.

Definition brake_on n s :=
  match s with
  | Ssequence (Sset t src)
      (Sifthenelse (Ebinop Oand (Etempvar u _) (Econst_int k _) _)
        (Ssequence call (Sreturn _)) Sskip) =>
      F.field_on_m M._input src && Pos.eqb t u && Int.eq k (Int.repr n) &&
        F.calls J._begin_braking_action call
  | _ => false end.
Definition walker f :=
  occurs (brake_on 16) (fn_body f) && occurs (brake_on 32) (fn_body f).
Definition boundary :=
  test M.f_update_mario_inputs /\ test us_mario.f_update_mario_inputs /\
  (forall xs, Forall (fun k => In k (16::G.before)) xs ->
    Int.testbit (G.rebuild_word xs Int.zero) 5 = false) /\
  walker J.f_act_walking = true /\ walker us_mario_actions_moving.f_act_walking = true.
Theorem checked : boundary.
Proof.
  split; [apply evaluate; reflexivity|]. split; [apply evaluate; reflexivity|].
  split; [intros xs H; rewrite prior by assumption; reflexivity|].
  vm_compute. auto.
Qed.
End InputNeutral.
