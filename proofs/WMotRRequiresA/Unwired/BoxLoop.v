(* ======================================================================= *)
(* BoxLoop.v -- the exclamation box's loop native, split at its action.      *)
(*   caf_run    cur_obj_call_action_function on sExclamationBoxActions runs  *)
(*              the function of oAction (the table: Tabs.read_box)           *)
(*   loop_split bhv_exclamation_box_loop = cur_obj_scale(2), then one run of *)
(*              action oAction's function                                    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Tabs TabDef.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
Import ListNotations.
Local Open Scope Z_scope.

Section W.
Variable ge : genv.
Variable e : env.
(* a call through a function pointer held in a temporary *)
Lemma wp_callt : forall x tr cc (Q : post) L m v, fnd L x = Some v ->
  (forall fd t m' vr, Genv.find_funct ge v = Some fd -> eval_funcall function_entry2 ge m fd [] t m' vr -> Q Out_normal L m') ->
  wp ge e (Scall None (Etempvar x (tptr (Tfunction nil tr cc))) nil) Q L m.
Proof.
  intros x tr cc Q L m v Fx H le t le' m' out A X. inv X.
  match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  exists L. split; [ exact A | ].
  match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => inv E end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; [ | match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E1 end ] end.
  match goal with T : le ! x = Some ?w |- _ => rewrite (A _ _ Fx) in T; injection T as <- end.
  eapply H; eassumption.
Qed.
End W.

Definition acts : list function := [BA.f_exclamation_box_act_0; BA.f_exclamation_box_act_1; BA.f_exclamation_box_act_2;
  BA.f_exclamation_box_act_3; BA.f_exclamation_box_act_4; BA.f_exclamation_box_act_5].

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco bt : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Sbt : Genv.find_symbol ge BA._sExclamationBoxActions = Some bt.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Nbt : bt <> Ob.
Hypothesis Fact : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error acts n = Some fn -> is_fn ge f fn.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).

Theorem caf_run : forall m a t m' vr, cur m -> Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 5 ->
  (forall z v, Mem.load Mint32 m bt z = Some v -> exists n f bf, z = 4 * Z.of_nat n /\ nth_error Tabs.box_acts n = Some f
      /\ Genv.find_symbol ge f = Some bf /\ v = Vptr bf Ptrofs.zero) ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_call_action_function) [Vptr bt Ptrofs.zero] t m' vr ->
  exists fn t1 vr1, nth_error acts (Z.to_nat a) = Some fn /\ eval_funcall function_entry2 ge m (Internal fn) [] t1 m' vr1.
Proof.
  intros m a t m' vr Lc La Ha Tb H. fstart OH.f_cur_obj_call_action_function.
  g3.
  intros p Ep. assert (Ep' : p = Vptr bt (Ptrofs.repr (4 * a))).
  { change (Some (Vptr bt (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr a))))) = Some p) in Ep. injection Ep as <-. f_equal.
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by (cbn; lia). rewrite Ptrofs.add_zero_l. unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity. }
  subst p. clear Ep. evs. intros v E. cbn [Mem.loadv] in E. rewrite Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). destruct (Tb _ _ E) as (n & f & bf & Ez & En & Sf & ->).
  assert (Ea : a = Z.of_nat n) by lia.
  evs. eapply wp_callt; [ reflexivity | ]. intros fd t1 m1 vr1 Fd Ev. unfold Post; evs.
  assert (Hf : exists fn, nth_error acts n = Some fn).
  { destruct (nth_error acts n) as [fn|] eqn:Q; [ exists fn; reflexivity | ]. apply nth_error_None in Q. cbn [acts length] in Q. lia. }
  destruct Hf as (fn & Hf). exists fn, t1, vr1. subst a. rewrite Nat2Z.id. split; [ exact Hf | ].
  rewrite (Fact n f fn En Hf bf fd Sf Fd) in Ev. exact Ev.
Qed.

Hypothesis Fscl : is_fn ge OH._cur_obj_scale OH.f_cur_obj_scale.
Hypothesis Fcaf : is_fn ge OH._cur_obj_call_action_function OH.f_cur_obj_call_action_function.
Theorem loop_split : forall m a t m' vr, cur m -> Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 5 -> TabDef.TABS ge m -> Mem.valid_block m bt ->
  eval_funcall function_entry2 ge m (Internal BA.f_bhv_exclamation_box_loop) [] t m' vr ->
  exists mm fn t1 vr1, fr (RG Psc) m mm /\ scales Ob oo mm 2 /\ nth_error acts (Z.to_nat a) = Some fn
    /\ eval_funcall function_entry2 ge mm (Internal fn) [] t1 m' vr1.
Proof.
  intros m a t m' vr Lc La Ha TB Vb H. fstart BA.f_bhv_exclamation_box_loop.
  g3. callee Fscl m1 EV1. eapply scl_run in EV1; [ | exact Hcenv | exact Sco | exact Hoo | exact Nco | exact Lc ]. destruct EV1 as (F1 & S1). evs.
  g3. intros p Ep. change (Some (Vptr bt Ptrofs.zero) = Some p) in Ep. injection Ep as <-. callee Fcaf m2 EV2. unfold Post; evs.
  assert (La1 : Mem.load Mint32 m1 Ob (oo + 332) = Some (Vint (Int.repr a))).
  { apply (ld_fr Ob oo Psc _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Psc; intros; lia | exact La ]. }
  edestruct (caf_run m1 a) as (fn & t3 & vr3 & Hn & Ev); [ exact (cur_fr _ _ _ Nco _ _ _ F1 Lc) | exact La1 | exact Ha | | exact EV2 | exists m1, fn, t3, vr3; auto ].
  intros z v L. apply (Tabs.read_box ge m TB bt z v Sbt).
  rewrite <- L. symmetry. apply (fr_load _ _ _ _ _ _ F1 Vb). intros i _ (E & _). exact (Nbt E).
Qed.
End B.
