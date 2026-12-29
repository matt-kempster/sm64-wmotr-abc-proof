(* ======================================================================= *)
(* CanCall.v -- bhv_cannon_base_loop keeps the trajectory (GOAL 2 objects).  *)
(*   caf_run   the table call runs the action of oAction                     *)
(*   loop_ok   the whole native: AS, the change of place and action          *)
(*   traj_step AS from a trajectory state, then the tail's timer step        *)
(*             (ObjInv.post_apt), is a trajectory state                      *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Errors.
From SM64.Generated Require behavior_actions object_helpers behavior_data audio_external.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep.
From SM64.Proofs.WMotRRequiresA Require Tabs TabDef ObjInv.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CanRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Definition can_acts : list ident := [BA._opened_cannon_act_0; BA._opened_cannon_act_1; BA._opened_cannon_act_2;
  BA._opened_cannon_act_3; BA._opened_cannon_act_4; BA._opened_cannon_act_5; BA._opened_cannon_act_6].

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

Definition acts : list function := [BA.f_opened_cannon_act_0; BA.f_opened_cannon_act_1; BA.f_opened_cannon_act_2;
  BA.f_opened_cannon_act_3; BA.f_opened_cannon_act_4; BA.f_opened_cannon_act_5; BA.f_opened_cannon_act_6].
Definition V3 := (float32 * float32 * float32)%type.
Definition jm3 (t : int) (k : float32) (P : V3) : V3 := let '(x, y, z) := P in (jm t k x, y, jm t k z).
Definition up5 (P : V3) : V3 := let '(x, y, z) := P in (x, Float32.add y F5, z).
(* the native from action a, timer t, place P, home H: the new action and place *)
Definition AS (a : Z) (t : int) (P H : V3) (a' : int) (P' : V3) : Prop :=
  (a = 0 /\ (a' = Int.repr 0 \/ a' = Int.repr 4) /\ P' = if Int.eq t (Int.repr 0) then H else P)
  \/ (a = 1 /\ a' = Int.repr 1 /\ P' = P) \/ (a = 2 /\ a' = Int.repr 3 /\ P' = P)
  \/ (a = 3 /\ a' = (if Int.lt (Int.repr 3) t then Int.repr 0 else Int.repr 3) /\ P' = P)
  \/ (a = 4 /\ a' = (if Int.lt (Int.repr 67) t then Int.repr 6 else Int.repr 4)
      /\ P' = up5 (if Int.lt (Int.repr 67) t then jm3 t F4i (jm3 t F2i P) else jm3 t F2i P))
  \/ (a = 5 /\ a' = (if Int.lt t (Int.repr 25) then Int.repr 5 else Int.repr 1) /\ P' = P)
  \/ (a = 6 /\ a' = (if Int.lt t (Int.repr 26) then Int.repr 6 else Int.repr 5)
      /\ P' = if Int.lt t (Int.repr 4) then jm3 t F4 P else P).

Definition f1 (z : Z) : float32 := Float32.of_int (Int.repr z).
Definition feq (a b : float32) : bool := if Float32.eq_dec a b then true else false.
Lemma feq_ok : forall a b, feq a b = true -> a = b.
Proof. intros a b H. unfold feq in H. destruct (Float32.eq_dec a b); [ assumption | discriminate H ]. Qed.
Definition place (xyz : Z * Z * Z) (d k : Z) : V3 :=
  (f1 (fst (fst xyz) + d), f1 (snd (fst xyz) - CANNON_DROP + CANNON_RISE * k), f1 (snd xyz + d)).
Definition v3b (P Q : V3) : bool := let '(x, y, z) := P in let '(x', y', z') := Q in feq x x' && feq y y' && feq z z'.
Lemma v3b_ok : forall P Q, v3b P Q = true -> P = Q.
Proof.
  intros [[x y] z] [[x' y'] z'] H. unfold v3b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply feq_ok in H1, H2, H3. subst. reflexivity.
Qed.
Definition chk4 : bool := forallb (fun l => forallb (fun n => let t := Z.of_nat n in
  v3b (up5 (if Int.lt (Int.repr 67) (Int.repr t) then jm3 (Int.repr t) F4i (jm3 (Int.repr t) F2i (place l (jd4 t) t)) else jm3 (Int.repr t) F2i (place l (jd4 t) t)))
      (place l (if 67 <? t then -3 else jd4 (t + 1)) (t + 1))) (seq 0 69)) cannon_lid_xyz.
Definition chk6 : bool := forallb (fun l => forallb (fun n => let t := Z.of_nat n in
  v3b (jm3 (Int.repr t) F4 (place l (jd6 t) 69)) (place l (jd6 (t + 1)) 69)) (seq 0 4)) cannon_lid_xyz.
Lemma chk4_ok : chk4 = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk6_ok : chk6 = true. Proof. vm_compute. reflexivity. Qed.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco bt : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Sbt : Genv.find_symbol ge BA._sOpenedCannonActions = Some bt.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Fact : forall n f fn, nth_error can_acts n = Some f -> nth_error acts n = Some fn -> is_fn ge f fn.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Variable Q : reg.
Ltac stc := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    try (let K := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K);
    match goal with F : fr ?RR ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr RR m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S |
      cbn [size_chunk]; unfold CanRun.CR, CanRun.CQ, CHr; intros; first [ left; split; [ reflexivity | num ] | split; [ reflexivity | num ] | right; solve [ auto ] ] ] ]); clear F end end; clear S.
Ltac fk := match goal with
  | |- forall v : val, sem_binary_operation _ Odiv _ _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; apply div2 in E; subst v
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- end.
Ltac spl := lazymatch goal with |- _ = _ /\ _ => split; [ reflexivity | ] end.
Ltac gc := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fk | spl | stc ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* what the walk does not need: any value *)
Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => intros ? _
  | |- forall (_ : ptrofs) (_ : bitfield), _ => let bf := fresh "bf" in intros ? bf; destruct bf; unfold drf; evs
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro
  | |- cst _ _ _ _ _ => apply cst_any; intro
  | |- cond _ _ _ _ _ => apply cond_any
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- dK ?v _ => is_var v; destruct v; try exact I
  | |- fK _ _ ?v _ => is_var v; destruct v; try exact I end; evs.
Ltac gu := repeat (first [ progress gc | un1 ]).
Theorem caf_run : forall m a t m' vr, cur m -> Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 6 ->
  (forall z v, Mem.load Mint32 m bt z = Some v -> exists n f bf, z = 4 * Z.of_nat n /\ nth_error can_acts n = Some f
      /\ Genv.find_symbol ge f = Some bf /\ v = Vptr bf Ptrofs.zero) ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_call_action_function) [Vptr bt Ptrofs.zero] t m' vr ->
  exists fn t1 vr1, nth_error acts (Z.to_nat a) = Some fn /\ eval_funcall function_entry2 ge m (Internal fn) [] t1 m' vr1.
Proof.
  intros m a t m' vr Lc La Ha Tb H. fstart OH.f_cur_obj_call_action_function.
  gc.
  intros v E.
  replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr a))))) with (4 * a) in E.
  2: { unfold Ptrofs.of_ints. rewrite Int.signed_repr by (cbn; lia). rewrite Ptrofs.add_zero_l. unfold Ptrofs.mul.
    rewrite !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr a), Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity. }
  destruct (Tb _ _ E) as (n & f & bf & Ez & En & Sf & ->).
  assert (Ea : a = Z.of_nat n) by lia.
  evs. eapply wp_callt; [ reflexivity | ]. intros fd t1 m1 vr1 Fd Ev. unfold Post; evs.
  assert (Hf : exists fn, nth_error acts n = Some fn).
  { destruct (nth_error acts n) as [fn|] eqn:Qn; [ exists fn; reflexivity | ]. apply nth_error_None in Qn. cbn [acts length] in Qn. lia. }
  destruct Hf as (fn & Hf). exists fn, t1, vr1. subst a. rewrite Nat2Z.id. split; [ exact Hf | ].
  rewrite (Fact n f fn En Hf bf fd Sf Fd) in Ev. exact Ev.
Qed.


(* the table's cells: action n at 4 * n *)
Lemma read_can : forall m z v, TabDef.TABS ge m -> Mem.load Mint32 m bt z = Some v ->
  exists n f bf, z = 4 * Z.of_nat n /\ nth_error can_acts n = Some f /\ Genv.find_symbol ge f = Some bf /\ v = Vptr bf Ptrofs.zero.
Proof.
  intros m z v T L.
  destruct (Tabs.tini_in BA._sOpenedCannonActions (gvar_init BA.v_sOpenedCannonActions) (or_intror (or_intror (or_introl eq_refl)))) as (Ht & E).
  destruct (Tabs.tabs_load4 ge m _ bt Mint32 z v T Ht Sbt ltac:(rewrite E; reflexivity) eq_refl L) as (n & d & Ez & En & Hc).
  rewrite E in En. exists n.
  do 7 (destruct n as [| n];
    [ cbn in En; injection En as <-; destruct Hc as (w & Lw & bf & Hf & ->); rewrite L in Lw; injection Lw as ->;
      eexists; exists bf; split; [ exact Ez | split; [ reflexivity | split; [ exact Hf | reflexivity ] ] ] | ]).
  cbn in En. destruct n; discriminate En.
Qed.
Hypothesis HQ : forall b z, Q b z -> b <> Ob /\ b <> bco.
Hypothesis Hsnd : forall va m v m', cur m -> calls ge BA._cur_obj_play_sound_2 va m v m' -> fr Q m m'.
Hypothesis Ftan : is_fn ge BA._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fitn : is_fn ge BA._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Fenr : is_fn ge BA._cur_obj_enable_rendering OH.f_cur_obj_enable_rendering.
Hypothesis Fdir : is_fn ge BA._cur_obj_disable_rendering OH.f_cur_obj_disable_rendering.
Hypothesis Fcaf : is_fn ge BA._cur_obj_call_action_function OH.f_cur_obj_call_action_function.
Variable bsh : block.
Hypothesis Ssh : Genv.find_symbol ge BA._gMarioShotFromCannon = Some bsh.
Hypothesis Qsh : forall z, Q bsh z.
Notation CR := (CanRun.CR Ob oo Q).
Notation Pos m P := (PosIs Ob oo m (fst (fst P)) (snd (fst P)) (snd P)).

Lemma acts_ok : forall m m' a fn t1 vr (t : int) (P H : V3), cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) ->
  Pos m P -> HomeIs Ob oo m (fst (fst H)) (snd (fst H)) (snd H) -> ActIs Ob oo m (Int.repr a) -> 0 <= a <= 6 ->
  nth_error acts (Z.to_nat a) = Some fn -> eval_funcall function_entry2 ge m (Internal fn) [] t1 m' vr ->
  fr CR m m' /\ exists a' P', AS a t P H a' P' /\ ActIs Ob oo m' a' /\ Pos m' P'.
Proof.
  intros m m' a fn t1 vr t [[x y] z] [[hx hy] hz] Lc Lt HP HH La Ra Hn Ev. cbn [fst snd] in *.
  assert (R : exists t0 vr, eval_funcall function_entry2 ge m (Internal fn) [] t0 m' vr) by (exists t1, vr; exact Ev). clear Ev.
  assert (C : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6) by lia. unfold AS.
  destruct C as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; cbn in Hn; injection Hn as <-.
  - destruct (act0 ge Hcenv Ob bco oo Sco Hoo Nco Q Ftan Fitn Fenr Fdir m m' t x y z hx hy hz Lc Lt HP HH La R) as (F & A & K).
    split; [ exact F | ]. destruct (Int.eq t (Int.repr 0)); (destruct A as [A | A]; [ exists (Int.repr 0) | exists (Int.repr 4) ]);
      eexists (_, _, _); (split; [ left; split; [ reflexivity | split; [ first [ left; reflexivity | right; reflexivity ] | reflexivity ] ] | exact (conj A K) ]).
  - destruct (act1 ge Hcenv Ob bco oo Sco Hoo Nco Q Fitn Fdir bsh Ssh Qsh m m' x y z Lc HP La R) as (F & A & K). split; [ exact F | ].
    eexists; exists (x, y, z); split; [ right; left | exact (conj A K) ]. repeat split.
  - destruct (act2 ge Hcenv Ob bco oo Sco Hoo Nco Q m m' x y z Lc HP R) as (F & A & K). split; [ exact F | ].
    eexists; exists (x, y, z); split; [ do 2 right; left | exact (conj A K) ]. repeat split.
  - destruct (act3 ge Hcenv Ob bco oo Sco Hoo Nco Q m m' t x y z Lc Lt HP La R) as (F & A & K). split; [ exact F | ].
    eexists; exists (x, y, z); split; [ do 3 right; left | exact (conj A K) ]. repeat split.
  - destruct (act4 ge Hcenv Ob bco oo Sco Hoo Nco Q HQ Hsnd m m' t x y z Lc Lt HP La R) as (F & K). split; [ exact F | ].
    destruct (Int.lt (Int.repr 67) t); destruct K as (A & K); eexists; eexists (_, _, _);
      (split; [ do 4 right; left; split; [ reflexivity | split; reflexivity ] | exact (conj A K) ]).
  - destruct (act5 ge Hcenv Ob bco oo Sco Hoo Nco Q HQ Hsnd m m' t x y z Lc Lt HP La R) as (F & A & K). split; [ exact F | ].
    eexists; exists (x, y, z); split; [ do 5 right; left | exact (conj A K) ]. repeat split.
  - destruct (act6 ge Hcenv Ob bco oo Sco Hoo Nco Q HQ Hsnd m m' t x y z Lc Lt HP La R) as (F & A & K). split; [ exact F | ].
    destruct (Int.lt t (Int.repr 4)); eexists; eexists (_, _, _);
      (split; [ do 6 right; split; [ reflexivity | split; reflexivity ] | exact (conj A K) ]).
Qed.

Theorem loop_ok : forall m m' a t1 vr (t : int) (P H : V3), cur m -> Mem.load Mint32 m Ob (oo + 340) = Some (Vint t) ->
  Pos m P -> HomeIs Ob oo m (fst (fst H)) (snd (fst H)) (snd H) -> ActIs Ob oo m (Int.repr a) -> 0 <= a <= 6 -> TabDef.TABS ge m ->
  eval_funcall function_entry2 ge m (Internal BA.f_bhv_cannon_base_loop) [] t1 m' vr ->
  fr CR m m' /\ exists a' P', AS a t P H a' P' /\ ActIs Ob oo m' a' /\ Pos m' P'.
Proof.
  intros m m' a t1 vr t P H Lc Lt HP HH La Ra TB Ev.
  pose proof Sco as Sco'. change (Genv.find_symbol ge BA._gCurrentObject = Some bco) in Sco'.
  fstart BA.f_bhv_cannon_base_loop. gc. callee Fcaf m1 EV.
  destruct (caf_run m a _ m1 _ Lc La Ra (fun z v L => read_can m z v TB L) EV) as (fn & t2 & vr2 & Hn & E2).
  destruct (acts_ok m m1 a fn t2 vr2 t P H Lc Lt HP HH La Ra Hn E2) as (F & a' & P' & HA & La1 & HP1).
  assert (Lc1 : cur m1) by (apply (cr_keep Ob bco oo Nco Q HQ m m1 _ _ _ _ F (or_introl eq_refl) Lc)).
  clear Lc Lt HP HH La EV E2. destruct P' as [[x y] z]. cbn [fst snd] in HP1. destruct HP1 as (Lx & Ly & Lz). unfold ActIs in La1.
  gu. all: unfold Post; evs; split; [ assumption | exists a', (x, y, z); split; [ exact HA | ] ]; unfold ActIs, PosIs; cbn [fst snd];
    repeat (lazymatch goal with |- _ /\ _ => split end); assumption.
Qed.
End B.

(* ---- the trajectory ---- *)
Lemma sg : forall k, 0 <= k <= 1073741823 -> Int.signed (Int.repr k) = k.
Proof. intros k H. apply Int.signed_repr. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia. Qed.
Ltac bz := unfold traj_b, TCAP in *; rewrite ?andb_true_iff, ?orb_true_iff, ?andb_true_iff, ?orb_true_iff, ?andb_true_iff, ?Z.eqb_eq, ?Z.leb_le in *.
Lemma tr0 : forall t, 0 <= t <= TCAP -> traj_b 0 0 t 0 0 = true. Proof. intros t H. bz. lia. Qed.
Lemma tr1 : forall t, 0 <= t <= TCAP -> traj_b 1 1 t (-3) 69 = true. Proof. intros t H. bz. lia. Qed.
Lemma tr3 : forall t, 0 <= t <= 4 -> traj_b 3 3 t (-3) 69 = true. Proof. intros t H. bz. lia. Qed.
Lemma tr4 : forall t, 0 <= t <= 68 -> traj_b 4 4 t (jd4 t) t = true. Proof. intros t H. bz. lia. Qed.
Lemma tr5 : forall t, 0 <= t <= 25 -> traj_b 5 5 t (-3) 69 = true. Proof. intros t H. bz. lia. Qed.
Lemma tr6 : forall t, 0 <= t <= 26 -> traj_b 6 6 t (jd6 t) 69 = true. Proof. intros t H. bz. lia. Qed.
Lemma tr00 : traj_b 0 0 0 (-3) 69 = true. Proof. reflexivity. Qed.
Lemma pa_ne : forall a' p t, Int.eq a' p = false -> ObjInv.post_apt a' p t = (a', Int.zero).
Proof. intros a' p t H. unfold ObjInv.post_apt. rewrite H. reflexivity. Qed.
Lemma pa_eq : forall p t, 0 <= Int.signed t <= TCAP -> exists t1, ObjInv.post_apt p p t = (p, t1)
  /\ Int.signed t1 = if Int.signed t <? TCAP then Int.signed t + 1 else Int.signed t.
Proof.
  intros p t H. unfold ObjInv.post_apt. rewrite Int.eq_true. eexists. split; [ reflexivity | ].
  unfold Int.lt. rewrite (sg TCAP) by (unfold TCAP; lia). unfold TCAP in *. destruct (zlt (Int.signed t) 1073741823) as [C | C].
  - replace (Int.signed t <? 1073741823) with true by (symmetry; apply Z.ltb_lt; exact C).
    unfold Int.add. rewrite <- (Int.repr_signed t) at 1. change (Int.unsigned Int.one) with 1.
    replace (Int.unsigned (Int.repr (Int.signed t))) with (Int.signed t) by (symmetry; apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; lia).
    apply sg. lia.
  - replace (Int.signed t <? 1073741823) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma lt_l : forall k t, 0 <= k <= 100 -> Int.lt (Int.repr k) t = (k <? Int.signed t).
Proof. intros k t H. unfold Int.lt. rewrite sg by lia. destruct (zlt k (Int.signed t)); symmetry; [ apply Z.ltb_lt | apply Z.ltb_ge ]; lia. Qed.
Lemma lt_r : forall k t, 0 <= k <= 100 -> Int.lt t (Int.repr k) = (Int.signed t <? k).
Proof. intros k t H. unfold Int.lt. rewrite sg by lia. destruct (zlt (Int.signed t) k); symmetry; [ apply Z.ltb_lt | apply Z.ltb_ge ]; lia. Qed.
Theorem traj_step : forall l a p t d kk a' P', In l cannon_lid_xyz ->
  traj_b (Int.signed a) (Int.signed p) (Int.signed t) d kk = true ->
  AS (Int.signed a) t (place l d kk) (place l 0 0) a' P' ->
  exists d' kk', P' = place l d' kk'
    /\ traj_b (Int.signed a') (Int.signed (fst (ObjInv.post_apt a' p t))) (Int.signed (snd (ObjInv.post_apt a' p t))) d' kk' = true.
Proof.
  intros l a p t d kk a' P' Hl T HA.
  assert (E : forall i, i = Int.repr (Int.signed i)) by (intros i; symmetry; apply Int.repr_signed).
  assert (Rt : 0 <= Int.signed t <= TCAP) by (unfold traj_b in T; apply andb_prop in T as [T _]; lia).
  pose proof (E t) as Et. pose proof (E p) as Ep. destruct (pa_eq p t Rt) as (t1 & Epa & E1).
  assert (Zt : Int.eq t (Int.repr 0) = (Int.signed t =? 0)).
  { destruct (Int.signed t =? 0) eqn:Z0; [ apply Z.eqb_eq in Z0; rewrite Et, Z0; reflexivity | ].
    apply Z.eqb_neq in Z0. apply Int.eq_false. intros ->. apply Z0. reflexivity. }
  assert (Same : a' = p -> forall d' kk', P' = place l d' kk' ->
     (forall T1, T1 = (if Int.signed t <? TCAP then Int.signed t + 1 else Int.signed t) -> traj_b (Int.signed p) (Int.signed p) T1 d' kk' = true) ->
     exists d' kk', P' = place l d' kk'
       /\ traj_b (Int.signed a') (Int.signed (fst (ObjInv.post_apt a' p t))) (Int.signed (snd (ObjInv.post_apt a' p t))) d' kk' = true).
  { intros -> d' kk' EP H. exists d', kk'. split; [ exact EP | ]. rewrite Epa. cbn [fst snd]. exact (H _ E1). }
  assert (New : Int.eq a' p = false -> forall d' kk', P' = place l d' kk' -> traj_b (Int.signed a') (Int.signed a') 0 d' kk' = true ->
     exists d' kk', P' = place l d' kk'
       /\ traj_b (Int.signed a') (Int.signed (fst (ObjInv.post_apt a' p t))) (Int.signed (snd (ObjInv.post_apt a' p t))) d' kk' = true).
  { intros N d' kk' EP H. exists d', kk'. split; [ exact EP | ]. rewrite (pa_ne _ _ _ N). exact H. }
  clear Epa E1. set (T0 := Int.signed t) in *.
  assert (Cap : T0 <= 1000 -> (if T0 <? TCAP then T0 + 1 else T0) = T0 + 1)
    by (intros C; replace (T0 <? TCAP) with true by (symmetry; apply Z.ltb_lt; unfold TCAP; lia); reflexivity).
  unfold AS in HA. rewrite !lt_l, !lt_r in HA by lia. fold T0 in HA.
  destruct HA as [(Ea & Ha & HP) | [(Ea & Ha & HP) | [(Ea & Ha & HP) | [(Ea & Ha & HP) | [(Ea & Ha & HP) | [(Ea & Ha & HP) | (Ea & Ha & HP)]]]]]]; rewrite Ea in T.
  - rewrite Zt in HP. assert (Ep0 : p = Int.repr 0) by (rewrite Ep; f_equal; bz; lia).
    assert (EP : P' = place l 0 0).
    { rewrite HP. destruct (T0 =? 0) eqn:Z0; [ reflexivity | ]. apply Z.eqb_neq in Z0. assert (d = 0 /\ kk = 0) as (-> & ->) by (bz; lia). reflexivity. }
    destruct Ha as [-> | ->].
    + apply (Same (eq_sym Ep0) 0 0 EP). intros T1 ->. rewrite Ep0. apply tr0. unfold TCAP in *. destruct (T0 <? 1073741823) eqn:C; [ apply Z.ltb_lt in C | ]; lia.
    + apply (New ltac:(rewrite Ep0; reflexivity) 0 0 EP). exact (tr4 0 ltac:(lia)).
  - assert (Ep0 : p = Int.repr 1) by (rewrite Ep; f_equal; bz; lia). assert (d = -3 /\ kk = 69) as (-> & ->) by (bz; lia). subst a'.
    apply (Same (eq_sym Ep0) _ _ HP). intros T1 ->. rewrite Ep0. apply tr1. unfold TCAP in *. destruct (T0 <? 1073741823) eqn:C; [ apply Z.ltb_lt in C | ]; lia.
  - assert (Ep0 : p = Int.repr 1 \/ p = Int.repr 2) by (rewrite Ep; assert (C : Int.signed p = 1 \/ Int.signed p = 2) by (bz; lia); destruct C as [-> | ->]; [ left | right ]; reflexivity).
    assert (d = -3 /\ kk = 69) as (-> & ->) by (bz; lia). subst a'.
    apply (New ltac:(destruct Ep0 as [-> | ->]; reflexivity) _ _ HP). exact (tr3 0 ltac:(lia)).
  - assert (Ep0 : p = Int.repr 3) by (rewrite Ep; f_equal; bz; lia). assert (d = -3 /\ kk = 69 /\ T0 <= 4) as (-> & -> & T4) by (bz; lia).
    destruct (3 <? T0) eqn:C; subst a'.
    + apply (New ltac:(rewrite Ep0; reflexivity) _ _ HP). exact tr00.
    + apply Z.ltb_ge in C. apply (Same (eq_sym Ep0) _ _ HP). intros T1 ->. rewrite Cap, Ep0 by lia. apply tr3. lia.
  - assert (Ep0 : p = Int.repr 4) by (rewrite Ep; f_equal; bz; lia). assert (T0 <= 68 /\ d = jd4 T0 /\ kk = T0) as (T4 & -> & ->) by (bz; lia).
    pose proof (proj1 (forallb_forall _ _) chk4_ok l Hl) as K. cbv beta in K.
    pose proof (proj1 (forallb_forall _ _) K (Z.to_nat T0) ltac:(apply in_seq; lia)) as K'. cbv beta zeta in K'. clear K.
    rewrite Z2Nat.id in K' by lia. rewrite <- Et, lt_l in K' by lia. fold T0 in K'. apply v3b_ok in K'. rewrite <- HP in K'.
    destruct (67 <? T0) eqn:C; subst a'.
    + apply Z.ltb_lt in C. replace (T0 + 1) with 69 in K' by lia. apply (New ltac:(rewrite Ep0; reflexivity) _ _ K'). exact (tr6 0 ltac:(lia)).
    + apply Z.ltb_ge in C. apply (Same (eq_sym Ep0) _ _ K'). intros T1 ->. rewrite Cap, Ep0 by lia. apply tr4. lia.
  - assert (Ep0 : p = Int.repr 5) by (rewrite Ep; f_equal; bz; lia). assert (T0 <= 25 /\ d = -3 /\ kk = 69) as (T4 & -> & ->) by (bz; lia).
    destruct (T0 <? 25) eqn:C; subst a'.
    + apply Z.ltb_lt in C. apply (Same (eq_sym Ep0) _ _ HP). intros T1 ->. rewrite Cap, Ep0 by lia. apply tr5. lia.
    + apply (New ltac:(rewrite Ep0; reflexivity) _ _ HP). apply tr1. unfold TCAP. lia.
  - assert (Ep0 : p = Int.repr 6) by (rewrite Ep; f_equal; bz; lia). assert (T0 <= 26 /\ d = jd6 T0 /\ kk = 69) as (T4 & -> & ->) by (bz; lia).
    assert (EP : P' = place l (jd6 (T0 + 1)) 69).
    { rewrite HP. destruct (T0 <? 4) eqn:C.
      - apply Z.ltb_lt in C. pose proof (proj1 (forallb_forall _ _) chk6_ok l Hl) as K. cbv beta in K.
        pose proof (proj1 (forallb_forall _ _) K (Z.to_nat T0) ltac:(apply in_seq; lia)) as K'. cbv beta zeta in K'.
        rewrite Z2Nat.id in K' by lia. rewrite <- Et in K'. exact (v3b_ok _ _ K').
      - apply Z.ltb_ge in C. f_equal. unfold jd6. repeat match goal with |- context [?x =? ?y] => replace (x =? y) with false by (symmetry; apply Z.eqb_neq; lia) end. reflexivity. }
    destruct (T0 <? 26) eqn:C; subst a'.
    + apply Z.ltb_lt in C. apply (Same (eq_sym Ep0) _ _ EP). intros T1 ->. rewrite Cap, Ep0 by lia. apply tr6. lia.
    + apply Z.ltb_ge in C. replace (jd6 (T0 + 1)) with (-3) in EP by (replace T0 with 26 by lia; reflexivity).
      apply (New ltac:(rewrite Ep0; reflexivity) _ _ EP). exact (tr5 0 ltac:(lia)).
Qed.
