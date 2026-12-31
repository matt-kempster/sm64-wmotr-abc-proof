(* ====================================================================== *)
(* CollWalk (GOAL 2): the real detect_object_collisions keeps the object  *)
(* phase's invariant (ClearKeep.Pc), 2026-11-06.                          *)
(*                                                                        *)
(* The walk of generated/object_collision.v:                              *)
(*   clear_object_collision(head)    each node of the list: numColl = 0,  *)
(*                                   types = 0, the timer (raw[5]) - 1;  *)
(*   detect_object_hitbox_overlap(a, b)  a.coll[a.n] = b, b.coll[b.n] = a,*)
(*                                   the types ORs, a.n++, b.n++ (after   *)
(*                                   the >= 4 tests);                     *)
(*   detect_object_hurtbox_overlap(a, b) b.raw[66] |= 2 or &= ~2;         *)
(*   check_collision_in_list(a, b, head) b over the nodes after a's      *)
(*                                   cursor to the head;                 *)
(*   check_player / pushable / destructive_object_collision, the lists'  *)
(*                                   outer loops;                         *)
(*   detect_object_collisions        the seven clears and the three.     *)
(* Each store is one of CollKeep.coll_store_pc's (a collision cell of a   *)
(* slot of a walked list, with the value the code stores); the rings are  *)
(* unchanged by them, so the walk's ring facts hold throughout.  The two *)
(* objects of a hitbox test are distinct (NoDup of the rings: b ranges    *)
(* over the nodes after a, or another list), so Mario's new partner is    *)
(* another listed object (ow_mario's kind_ok).                            *)
(* 2026-11-29 (contact, detect_contact): after the walk every partner on  *)
(* Mario's list passed detect_object_hitbox_overlap's two height tests    *)
(* (WMotRWorld.mario_contact / obj_contact, the generated binary32 form). *)
(* Ghost: Rp Pk carries "Pk km \/ mct km" for gMarioObject's slot km; a   *)
(* clear of list i drops km in i from Pk (its list is then empty); Mario  *)
(* is in list 0, cleared, so after the walk the mct disjunct holds.  The  *)
(* XZ radius test is carried as the code computed it (obj_touch: what the *)
(* call of sqrtf returned; its value is FpuValue.sqrtf_value's business). *)
(* PHANTOM CHECK: the only premise is Pc (and sqrtf's memory, TRUST 4.1). *)
(* ====================================================================== *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_collision object_list_processor level_update mario math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim FpuFloor.
From SM64.Proofs.WMotRRequiresA Require CollSlots ObjWorld ObjLoop ObjPhase PollKeep PlatformKeep ClearKeep
  CollKeep PlatformWalk RedLow.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module OLP := object_list_processor.
Module OC := object_collision.

Definition tobj : type := tptr (Tstruct OC._Object noattr).
Definition tnd : type := tptr (Tstruct OC._ObjectNode noattr).

(* ---------------------------------------------------------------------- *)
(* 1. Generic facts.                                                       *)
(* ---------------------------------------------------------------------- *)
Lemma seq_assoc : forall (G : genv) e le m a b c t le' m' out,
  exec_stmt function_entry2 G e le m (Ssequence (Ssequence a b) c) t le' m' out ->
  exists t', exec_stmt function_entry2 G e le m (Ssequence a (Ssequence b c)) t' le' m' out.
Proof.
  intros G e le m a b c t le' m' out H. inv H.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence a b) _ _ _ Out_normal |- _ => inv H1 end.
    + eexists. eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_1; eassumption ].
    + congruence.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence a b) _ _ _ _ |- _ => inv H1 end.
    + eexists. eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_2; eassumption ].
    + eexists. eapply exec_Sseq_2; eassumption.
Qed.

Lemma seq_assoc_r : forall (G : genv) e le m a b c t le' m' out,
  exec_stmt function_entry2 G e le m (Ssequence a (Ssequence b c)) t le' m' out ->
  exists t', exec_stmt function_entry2 G e le m (Ssequence (Ssequence a b) c) t' le' m' out.
Proof.
  intros G e le m a b c t le' m' out H. inv H.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence b c) _ _ _ _ |- _ => inv H1 end.
    + eexists. eapply exec_Sseq_1; [ eapply exec_Sseq_1; eassumption | eassumption ].
    + eexists. eapply exec_Sseq_2; [ eapply exec_Sseq_1; eassumption | assumption ].
  - eexists. eapply exec_Sseq_2; [ eapply exec_Sseq_2; eassumption | assumption ].
Qed.

Lemma fentry : forall (G : genv) f m vargs t m' vr,
  eval_funcall function_entry2 G m (Internal f) vargs t m' vr -> fn_vars f = [] ->
  exists le le' out, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le
    /\ exec_stmt function_entry2 G empty_env le m (fn_body f) t le' m' out.
Proof.
  intros G f m vargs t m' vr H Hv.
  remember (Internal f) as fd eqn:Efd.
  destruct H as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
    [ injection Efd as Eff; subst ff | discriminate Efd ].
  destruct Hfe as [_ _ _ Hav Hb].
  rewrite Hv in Hav. inversion Hav; subst ee mm1.
  cbn in Hfr. injection Hfr as <-. eauto.
Qed.

Lemma cmp_self_o : forall (G : genv) m v r,
  sem_binary_operation G One v tobj v tobj m = Some r -> r = Vint Int.zero.
Proof.
  intros G m v r H. cbn in H. unfold cmp_ptr in H.
  destruct v; cbn [Archi.ptr64 Val.cmpu_bool] in H; try discriminate H.
  - unfold Int.cmpu in H. rewrite Int.eq_true in H. cbn in H. injection H as <-. reflexivity.
  - destruct (eq_block b b) as [_ | N]; [ | exfalso; exact (N eq_refl) ].
    match type of H with context [if ?c then _ else _] => destruct c end; [ | discriminate H ].
    cbn [option_map] in H. unfold Ptrofs.cmpu in H. rewrite Ptrofs.eq_true in H.
    cbn in H. injection H as <-. reflexivity.
Qed.

(* pointers into two blocks are unequal (the evaluation went through) *)
Lemma cmp_diff_o : forall (G : genv) m b1 o1 b2 o2 r, b1 <> b2 ->
  sem_binary_operation G One (Vptr b1 o1) tobj (Vptr b2 o2) tobj m = Some r -> r = Vint Int.one.
Proof.
  intros G m b1 o1 b2 o2 r Ne H. cbn in H. unfold cmp_ptr in H. cbn [Archi.ptr64 Val.cmpu_bool] in H.
  destruct (eq_block b1 b2) as [E | _]; [ exfalso; exact (Ne E) | ].
  match type of H with context [if ?c then _ else _] => destruct c end; [ | discriminate H ].
  cbn in H. injection H as <-. reflexivity.
Qed.

(* binary32 operators at float type (detect_object_hitbox_overlap's tests) *)
Lemma sub_ff : forall (G : genv) v1 v2 v m, sem_binary_operation G Osub v1 tfloat v2 tfloat m = Some v ->
  exists a b, v1 = Vsingle a /\ v2 = Vsingle b /\ v = Vsingle (Float32.sub a b).
Proof.
  intros G v1 v2 v m H. destruct v1, v2; cbv [sem_binary_operation sem_sub] in H; unfold sem_binarith in H;
    simpl in H; try discriminate H.
  injection H as <-. eauto.
Qed.
Lemma add_ff : forall (G : genv) v1 v2 v m, sem_binary_operation G Oadd v1 tfloat v2 tfloat m = Some v ->
  exists a b, v1 = Vsingle a /\ v2 = Vsingle b /\ v = Vsingle (Float32.add a b).
Proof.
  intros G v1 v2 v m H. destruct v1, v2; cbv [sem_binary_operation sem_add] in H; unfold sem_binarith in H;
    simpl in H; try discriminate H.
  injection H as <-. eauto.
Qed.
Lemma gt_ff : forall (G : genv) a b m v,
  sem_binary_operation G Ogt (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Val.of_bool (Float32.cmp Cgt a b).
Proof. intros. cbv [sem_binary_operation sem_cmp] in H. unfold sem_binarith in H. simpl in H. congruence. Qed.
Lemma gt_ff_l : forall (G : genv) a v m w b, sem_binary_operation G Ogt (Vsingle a) tfloat v tfloat m = Some w -> bool_val w tint m = Some b ->
  exists r, v = Vsingle r /\ Float32.cmp Cgt a r = b.
Proof.
  intros G a v m w b H B. destruct v as [| | | | r |]; cbv [sem_binary_operation sem_cmp] in H; unfold sem_binarith in H; simpl in H; try discriminate H.
  injection H as <-. rewrite bool_of_bool in B. injection B as B. exists r. split; [ reflexivity | exact B ].
Qed.
Lemma mul_ff : forall (G : genv) a b v m, sem_binary_operation G Omul (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Vsingle (Float32.mul a b).
Proof. intros. cbv [sem_binary_operation sem_mul] in H. unfold sem_binarith in H. simpl in H. congruence. Qed.
Lemma lt_ff : forall (G : genv) a b m v,
  sem_binary_operation G Olt (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Val.of_bool (Float32.cmp Clt a b).
Proof. intros. cbv [sem_binary_operation sem_cmp] in H. unfold sem_binarith in H. simpl in H. congruence. Qed.

Lemma cast_po : forall v v' m, sem_cast v tnd tobj m = Some v' -> v' = v.
Proof. intros v v' m H. destruct v; cbn in H; try discriminate; injection H; intros <-; reflexivity. Qed.
Lemma cast_oo : forall v v' m, sem_cast v tobj tobj m = Some v' -> v' = v.
Proof. intros v v' m H. destruct v; cbn in H; try discriminate; injection H; intros <-; reflexivity. Qed.

(* an integer operator's result on 32-bit int operands is an int *)
Lemma binop_vint : forall (G : genv) m op v1 t1 v2 t2 v, sem_binary_operation G op v1 t1 v2 t2 m = Some v -> In op [Oadd; Osub; Oor; Oand] ->
  In t1 [tint; tuint; tshort] -> In t2 [tint; tuint] -> exists x, v = Vint x.
Proof.
  intros G m op v1 t1 v2 t2 v H Hop H1 H2.
  destruct Hop as [<- | [<- | [<- | [<- | []]]]];
  destruct H1 as [<- | [<- | [<- | []]]]; destruct H2 as [<- | [<- | []]];
  destruct v1, v2; cbn in H; try discriminate H.
  all: repeat match type of H with context [if ?c then _ else _] => destruct c end.
  all: try discriminate H; injection H; intros <-; eauto.
Qed.

Lemma cast_vint : forall x t1 t2 v m, sem_cast (Vint x) t1 t2 m = Some v -> In t1 [tint; tuint] -> In t2 [tint; tuint; tshort] -> exists y, v = Vint y.
Proof.
  intros x t1 t2 v m H H1 H2.
  destruct H1 as [<- | [<- | []]]; destruct H2 as [<- | [<- | [<- | []]]];
    cbn in H; injection H; intros <-; eauto.
Qed.

Lemma u_add : forall o d, 0 <= d -> Ptrofs.unsigned o + d <= Ptrofs.max_unsigned ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
Proof.
  intros o d H0 H1. pose proof (Ptrofs.unsigned_range o) as R.
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia.
Qed.

Lemma maxu : Ptrofs.max_unsigned = 4294967295.
Proof. reflexivity. Qed.

Lemma u2 : forall a b, 0 <= a -> 0 <= b -> a + b <= Ptrofs.max_unsigned ->
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b)) = a + b.
Proof.
  intros a b Ha Hb Hs. rewrite Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr a), (Ptrofs.unsigned_repr b) by lia. apply Ptrofs.unsigned_repr. lia.
Qed.

Lemma u3 : forall a b c, 0 <= a -> 0 <= b -> 0 <= c -> a + b + c <= Ptrofs.max_unsigned ->
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b)) (Ptrofs.repr c)) = a + (b + c).
Proof.
  intros a b c Ha Hb Hc Hs. rewrite (Ptrofs.add_unsigned _ (Ptrofs.repr c)), u2 by lia.
  rewrite (Ptrofs.unsigned_repr c) by lia. rewrite Ptrofs.unsigned_repr by lia. lia.
Qed.

Lemma u_slot : forall k, 0 <= k < OW.NSLOT -> Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ)) = k * OW.OSZ.
Proof. intros k Hk. apply Ptrofs.unsigned_repr. rewrite maxu. unfold OW.OSZ, OW.NSLOT in *. lia. Qed.

Lemma slot_inj : forall pool k k', 0 <= k < OW.NSLOT -> 0 <= k' < OW.NSLOT ->
  OW.slot_v pool k = OW.slot_v pool k' -> k = k'.
Proof.
  intros pool k k' Hk Hk' E0. unfold OW.slot_v in E0.
  assert (E : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k' * OW.OSZ)) by congruence.
  apply (f_equal Ptrofs.unsigned) in E. rewrite !u_slot in E by assumption.
  unfold OW.OSZ in E. lia.
Qed.

(* a slot's cell at d *)
Lemma slot_cell : forall k d, 0 <= k < OW.NSLOT -> 0 <= d < 608 ->
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr d)) = k * OW.OSZ + d.
Proof.
  intros k d Hk Hd. rewrite u_add, u_slot by (try rewrite u_slot by exact Hk; rewrite ?maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
  reflexivity.
Qed.

(* lists *)
Lemma all_some_len : forall {A} (l : list (option A)) r, OW.all_some l = Some r -> length r = length l.
Proof.
  intros A l. induction l as [| x l IH]; intros r H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct x as [x|]; [ | discriminate H ].
    destruct (OW.all_some l) as [r'|] eqn:E; [ | discriminate H ]. injection H as <-.
    cbn. f_equal. exact (IH r' eq_refl).
Qed.

Lemma in_nth_concat : forall (rs : list (list Z)) i k, In k (nth i rs []) -> In k (concat rs).
Proof.
  induction rs as [| l rs IH]; intros i k H; [ destruct i; contradiction | ].
  cbn. apply in_or_app. destruct i as [| i]; [ left; exact H | right; exact (IH i k H) ].
Qed.

Lemma in_concat_nth : forall (rs : list (list Z)) k, In k (concat rs) ->
  exists i, (i < length rs)%nat /\ In k (nth i rs []).
Proof.
  induction rs as [| l rs IH]; intros k H; [ contradiction | ].
  cbn in H. apply in_app_or in H as [H | H].
  - exists 0%nat. split; [ cbn; lia | exact H ].
  - destruct (IH k H) as (i & Hi & Hk). exists (S i). split; [ cbn; lia | exact Hk ].
Qed.

Lemma nodup_app_disj : forall (l1 l2 : list Z) x, NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [| y l1 IH]; intros l2 x H H1 H2; [ contradiction | ].
  cbn in H. apply NoDup_cons_iff in H as (Hni & Hnd). destruct H1 as [<- | H1].
  - apply Hni. apply in_or_app. right. exact H2.
  - exact (IH l2 x Hnd H1 H2).
Qed.

Lemma nodup_nth : forall (rs : list (list Z)) i, NoDup (concat rs) -> NoDup (nth i rs []).
Proof.
  induction rs as [| l rs IH]; intros i H; [ destruct i; constructor | ].
  cbn in H. destruct i as [| i]; cbn.
  - exact (NoDup_app_remove_r _ _ H).
  - exact (IH i (NoDup_app_remove_l _ _ H)).
Qed.

Lemma nodup_disj : forall (rs : list (list Z)) i j k, NoDup (concat rs) -> i <> j ->
  In k (nth i rs []) -> In k (nth j rs []) -> False.
Proof.
  induction rs as [| l rs IH]; intros i j k H Ne Hi Hj; [ destruct i; contradiction | ].
  cbn in H. destruct i as [| i], j as [| j]; cbn in Hi, Hj.
  - exact (Ne eq_refl).
  - exact (nodup_app_disj _ _ _ H Hi (in_nth_concat _ _ _ Hj)).
  - exact (nodup_app_disj _ _ _ H Hj (in_nth_concat _ _ _ Hi)).
  - exact (IH i j k (NoDup_app_remove_l _ _ H) ltac:(congruence) Hi Hj).
Qed.

(* the nodes after a node of a duplicate-free list do not hold it *)
Lemma nodup_after : forall (l pre post : list Z) k, NoDup l -> l = pre ++ k :: post -> ~ In k post.
Proof.
  intros l pre post k H -> Hin. apply NoDup_remove_2 in H. apply H. apply in_or_app. right. exact Hin.
Qed.

(* a while loop whose every round either breaks with Q or goes on with Inv *)
Section WH.
  Variable G : genv.
  Variables (c : expr) (body : statement).
  Variable Inv : temp_env -> mem -> Prop.
  Variable Q : mem -> Prop.
  Hypothesis Hstep : forall le m t le1 m1 out1, Inv le m ->
    exec_stmt function_entry2 G empty_env le m (Ssequence (Sifthenelse c Sskip Sbreak) body) t le1 m1 out1 ->
    (out1 = Out_break /\ Q m1) \/ (out1 = Out_normal /\ Inv le1 m1).

  Lemma while_keep : forall le m t le' m' out, Inv le m ->
    exec_stmt function_entry2 G empty_env le m (Swhile c body) t le' m' out -> Q m' /\ out = Out_normal.
  Proof.
    intros le m t le' m' out HI H. unfold Swhile in H.
    remember empty_env as e0 eqn:Ee in H.
    remember (Sloop (Ssequence (Sifthenelse c Sskip Sbreak) body) Sskip) as S eqn:ES.
    revert HI. induction H; intros HI; try discriminate ES; injection ES as E1 E2; subst.
    - destruct (Hstep _ _ _ _ _ _ HI H) as [(-> & HQ) | (-> & _)].
      + inv H0. split; [ exact HQ | reflexivity ].
      + inv H0.
    - inv H1. inv H2.
    - destruct (Hstep _ _ _ _ _ _ HI H) as [(-> & _) | (-> & HI1)]; [ inv H0 | ].
      inv H1. exact (IHexec_stmt3 eq_refl eq_refl HI1).
  Qed.
End WH.

(* a statement with no store and no call leaves memory alone *)
Fixpoint pure (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => pure s1 && pure s2
  | Slabel _ s1 => pure s1
  | _ => false
  end.

Lemma pure_mem : forall (G : genv) e le m s t le' m' out,
  exec_stmt function_entry2 G e le m s t le' m' out -> pure s = true -> m' = m.
Proof.
  intros G e le m s t le' m' out H. induction H; intros Hp; cbn [pure] in Hp; try discriminate Hp.
  all: repeat match goal with Ha : (_ && _) = true |- _ => apply andb_prop in Ha; destruct Ha end.
  all: try reflexivity.
  all: try (match goal with IH : pure (if ?b then _ else _) = true -> _ |- _ => destruct b end).
  all: repeat match goal with IH : pure ?s = true -> ?a = ?b, Hs : pure ?s = true |- _ =>
                let E := fresh "E" in pose proof (IH Hs) as E; clear IH; subst a end.
  all: try reflexivity.
  all: match goal with IH : pure _ = true -> _ = _ |- _ =>
         apply IH; cbn [pure];
         repeat match goal with Hb : pure _ = true |- _ => rewrite Hb; clear Hb end; reflexivity end.
Qed.

Lemma exl3 : forall (G : genv) e le m a1 a2 a3 tys vs, eval_exprlist G e le m [a1; a2; a3] tys vs ->
  exists ty1 ty2 ty3 v1 v2 v3 w1 w2 w3, tys = [ty1; ty2; ty3] /\ vs = [w1; w2; w3]
    /\ eval_expr G e le m a1 v1 /\ sem_cast v1 (typeof a1) ty1 m = Some w1
    /\ eval_expr G e le m a2 v2 /\ sem_cast v2 (typeof a2) ty2 m = Some w2
    /\ eval_expr G e le m a3 v3 /\ sem_cast v3 (typeof a3) ty3 m = Some w3.
Proof.
  intros G e le m a1 a2 a3 tys vs H. inv H.
  match goal with Hx : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hx end.
  match goal with Hx : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hx end.
  match goal with Hx : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hx end. eauto 30.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The walk tactics.                                                    *)
(* ---------------------------------------------------------------------- *)
(* flatten the head of H *)
Ltac fl H := repeat (apply seq_assoc in H; destruct H as (? & H)).

(* H : exec (x = a; rest)  ->  H : exec rest, Ev : eval a v *)
Ltac sx H Ev :=
  fl H;
  let H1 := fresh "S" in let Hn := fresh "N" in
  apply seq_inv in H; destruct H as [(? & ? & ? & ? & H1 & H) | (H1 & Hn)];
  [ apply set_inv in H1; destruct H1 as (? & Ev & -> & -> & _)
  | apply set_inv in H1; destruct H1 as (_ & _ & _ & _ & H1); exfalso; exact (Hn H1) ].

Lemma break_inv : forall (G : genv) e le m t le' m' out,
  exec_stmt function_entry2 G e le m Sbreak t le' m' out -> m' = m /\ le' = le /\ out = Out_break.
Proof. intros. inv H. auto. Qed.

Ltac sx_ H := let E := fresh "E" in sx H E; clear E.

(* H : exec (lhs = rhs; rest)  ->  A : exec (lhs = rhs) ending in m1, H : exec rest *)
Ltac sa H A m1 :=
  fl H; let Hn := fresh "N" in
  apply seq_inv in H; destruct H as [(? & ? & m1 & ? & A & H) | (A & Hn)];
  [ | exfalso; apply assign_inv in A; destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A); exact (Hn A) ].

Lemma ifas_inv : forall (G : genv) le m c x a l r t le' m' out,
  exec_stmt function_entry2 G empty_env le m (Sifthenelse c (Ssequence (Sset x a) (Sassign l r)) Sskip) t le' m' out ->
  out = Out_normal /\ ((m' = m /\ le' = le) \/ exists v t2, eval_expr G empty_env le m a v /\
     exec_stmt function_entry2 G empty_env (PTree.set x v le) m (Sassign l r) t2 le' m' Out_normal).
Proof.
  intros G le m c x a l r t le' m' out H. apply if_inv in H as (cv & cb & _ & _ & H). destruct cb; cbv iota in H.
  - apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn)].
    + apply set_inv in H1 as (v & Ev & -> & -> & _).
      pose proof H2 as H3. apply assign_inv in H3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
      split; [ reflexivity | right; eauto ].
    + apply set_inv in H1 as (_ & _ & _ & _ & H1). exfalso. exact (Hn H1).
  - apply skip_inv in H as (-> & -> & ->). split; [ reflexivity | left; auto ].
Qed.

(* H : exec (if c then s1 else s2; rest) with s1, s2 each a skip, return or
   break: the run either stops there (memory unchanged) or goes on with rest *)
Ltac sif H Ec Eb :=
  fl H;
  let H1 := fresh "S" in let Hn := fresh "N" in
  let cb := fresh "cb" in
  apply seq_inv in H; destruct H as [(? & ? & ? & ? & H1 & H) | (H1 & Hn)];
  apply if_inv in H1; destruct H1 as (? & cb & Ec & Eb & H1); destruct cb; cbv iota in H1;
  first [ apply skip_inv in H1; destruct H1 as (-> & -> & H1); try (exfalso; exact (Hn H1))
        | apply ret_inv in H1; destruct H1 as (-> & ? & ? & H1); try discriminate H1
        | apply break_inv in H1; destruct H1 as (-> & -> & H1); try discriminate H1
        | idtac ].

Lemma sz_ok_oc : ObjLoop.sz_ok (prog_comp_env OC.prog) OC._ObjectNode OW.NODESZ = true.
Proof. vm_compute. reflexivity. Qed.

(* ev_fun / ev_gvar with the expression first, so the type is known *)
Lemma evf : forall (G : genv) m le id ty v, eval_expr G empty_env le m (Evar id ty) v ->
  access_mode ty = By_reference -> exists b, Genv.find_symbol G id = Some b /\ v = Vptr b Ptrofs.zero.
Proof. intros G m le id ty v H A. exact (ev_fun G empty_env m le id ty v (PTree.gempty _ _) A H). Qed.

Lemma evg : forall (G : genv) m le id ty v ch, eval_expr G empty_env le m (Evar id ty) v ->
  access_mode ty = By_value ch -> exists b, Genv.find_symbol G id = Some b /\ Mem.loadv ch m (Vptr b Ptrofs.zero) = Some v.
Proof. intros G m le id ty v ch H A. exact (ev_gvar G empty_env m le id ty v ch (PTree.gempty _ _) A H). Qed.

(* ---- 14. (C9, 2026-11-30) Mario's hitbox from the object world: obj_w's
   slot-table row 4 (ObjWorld.my_chk: oPosY in [-11000, 2796],
   hitboxDownOffset +0, hitboxHeight 100.0f or 160.0f) gives
   WMotRWorld.mario_hb at Mario's object, so the contact payoff
   (PoleContact.collided_pole_low) needs no hitbox premise ---- *)
Lemma obj_w_mario_hb : forall ge bm m mb mo, OW.obj_w ge bm m ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> mario_hb m mb (Ptrofs.unsigned mo).
Proof.
  intros ge bm m mb mo (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C) Lm.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & Hk & Lg & Lb & _).
  rewrite Lm in Lb. unfold OW.slot_v in Lb. injection Lb as -> ->.
  assert (Hr : 0 <= k < OW.NSLOT).
  { destruct (ObjLoop.ring_i_spec _ _ _ _ _
                (ObjLoop.rings_nth _ _ _ _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) 0%nat
                   ltac:(unfold OW.NLIST; lia))) as (_ & Hall).
    exact (proj1 (Hall k Hk)). }
  destruct (OW.ow_mact _ _ _ _ _ _ _ _ _ _ _ _ C k Hr Lg) as (_ & (b & Hs & (o & Lc) & _)).
  destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k (in_nth_concat rs 0 k Hk)) as (_ & _ & _ & _ & T).
  rewrite (u_slot k Hr).
  apply (OW.mario_hb_at ge pool m k b o T Hs). unfold OW.ld32. rewrite OW.CM.load_eq. exact Lc.
Qed.

(* detect_object_hitbox_overlap(a, b)'s two tests, passed by the objects at o1 and o2 of the pool (either one was a):
   the height test (obj_contact) and collisionRadius > sqrtf(dx * dx + dz * dz), r being what a call of sqrtf returned *)
Definition sq_call (ge : genv) (x r : float32) : Prop := exists b fd t m m', Genv.find_symbol ge math_util._sqrtf = Some b
  /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 ge m fd [Vsingle x] t m' (Vsingle r).
Definition xzr (m : mem) (b : block) (o : Z) (x z r : float32) : Prop :=
  Mem.load Mfloat32 m b (o + 160) = Some (Vsingle x) /\ Mem.load Mfloat32 m b (o + 168) = Some (Vsingle z)
  /\ Mem.load Mfloat32 m b (o + 504) = Some (Vsingle r).
Definition round1 (ge : genv) (m : mem) (b : block) (o1 o2 : Z) : Prop := exists x1 z1 r1 x2 z2 r2 d,
  xzr m b o1 x1 z1 r1 /\ xzr m b o2 x2 z2 r2
  /\ sq_call ge (Float32.add (Float32.mul (Float32.sub x1 x2) (Float32.sub x1 x2)) (Float32.mul (Float32.sub z1 z2) (Float32.sub z1 z2))) d
  /\ Float32.cmp Cgt (Float32.add r1 r2) d = true.
Definition obj_touch (ge : genv) (m : mem) (b : block) (o1 o2 : Z) : Prop :=
  obj_contact m b o1 b o2 /\ (round1 ge m b o1 o2 \/ round1 ge m b o2 o1).
Lemma obj_touch_sym : forall ge m b o1 o2, obj_touch ge m b o1 o2 -> obj_touch ge m b o2 o1.
Proof. intros ge m b o1 o2 (C & R). split; [ exact (obj_contact_sym _ _ _ _ _ C) | tauto ]. Qed.
Lemma obj_touch_eq : forall ge m m' b o1 o2,
  (forall o z, o = o1 \/ o = o2 -> (z = O_POSY \/ z = HITBOX_DOWN_OFF \/ z = HITBOX_H_OFF) \/ z = 160 \/ z = 168 \/ z = 504 ->
     Mem.load Mfloat32 m' b (o + z) = Mem.load Mfloat32 m b (o + z)) ->
  obj_touch ge m b o1 o2 -> obj_touch ge m' b o1 o2.
Proof.
  intros ge m m' b o1 o2 K (C & R).
  assert (X : forall o x z r, o = o1 \/ o = o2 -> xzr m b o x z r -> xzr m' b o x z r).
  { intros o x z r O (A1 & A2 & A3). split; [ | split ]; (rewrite K; [ assumption | exact O | tauto ]). }
  split; [ revert C; apply obj_contact_eq; intros b0 o B z Z; destruct B as [(-> & ->) | (-> & ->)]; apply K; tauto | ].
  destruct R as [R | R]; [ left | right ]; destruct R as (x1 & z1 & r1 & x2 & z2 & r2 & d & A & B & D);
    exists x1, z1, r1, x2, z2, r2, d; (split; [ apply X; [ tauto | exact A ] | split; [ apply X; [ tauto | exact B ] | exact D ] ]).
Qed.

(* the seven lists detect_object_collisions walks (its clears' order); a slot on one of them *)
Definition coll_ring (i : nat) : Prop := i = 10%nat \/ i = 0%nat \/ i = 5%nat \/ i = 4%nat \/ i = 6%nat \/ i = 9%nat \/ i = 2%nat.
Definition on_coll (rs : list (list Z)) (j : Z) : Prop := exists i, coll_ring i /\ In j (nth i rs []).
Lemma coll_ring_n : forall i, coll_ring i -> (i < OW.NLIST)%nat.
Proof. intros i H. unfold coll_ring, OW.NLIST in *. lia. Qed.
Lemma on_coll_c : forall rs j, on_coll rs j -> In j (concat rs).
Proof. intros rs j (i & _ & I). exact (in_nth_concat rs i j I). Qed.
(* every object on Mario's collided list is on one of those rings (not freed) and passed both tests *)
Definition coll_touch (ge : genv) (bm : block) (m : mem) : Prop :=
  forall pool la rs mo n i, Genv.find_symbol ge OLP._gObjectPool = Some pool ->
    Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m pool (Ptrofs.unsigned mo + NUMCOLL_OFF) = Some (Vint n) -> 0 <= i < Int.signed n ->
    exists j, 0 <= j < OW.NSLOT /\ on_coll rs j
      /\ Mem.load Mint32 m pool (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (OW.slot_v pool j)
      /\ obj_touch ge m pool (Ptrofs.unsigned mo) (j * OW.OSZ).
Definition coll_live (ge : genv) (bm : block) (m : mem) : Prop :=
  forall pool la rs mo n i, Genv.find_symbol ge OLP._gObjectPool = Some pool ->
    Genv.find_symbol ge OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    Mem.load Mint16signed m pool (Ptrofs.unsigned mo + NUMCOLL_OFF) = Some (Vint n) -> 0 <= i < Int.signed n ->
    exists j, 0 <= j < OW.NSLOT /\ In j (concat rs)
      /\ Mem.load Mint32 m pool (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (OW.slot_v pool j).

Lemma touch_live : forall ge bm m, coll_touch ge bm m -> coll_live ge bm m.
Proof.
  intros ge bm m T pool la rs mo n i S1 S2 R M N I. destruct (T pool la rs mo n i S1 S2 R M N I) as (j & A & B & C & _). exists j. exact (conj A (conj (on_coll_c rs j B) C)).
Qed.
(* ---------------------------------------------------------------------- *)
(* THE FOOTPRINT (2026-12-26): the walk writes only the collision cells of *)
(* the pool's slots -- the types (112), numCollidedObjs (118), the four    *)
(* collidedObjs (120), the intangible timer (156), raw word 66 (400, the *)
(* hurtbox flag).  coll_off: the bytes that are none of these.                  *)
(* ---------------------------------------------------------------------- *)
Definition coll_off (pool b : block) (z : Z) : Prop :=
  b = pool -> forall k off ch, 0 <= k < OW.NSLOT -> CollKeep.coll_cell off ch ->
    ~ (k * OW.OSZ + off <= z < k * OW.OSZ + off + size_chunk ch).
(* 2026-12-27: raw word 66 (oInteractionSubtype) is rewritten, but only its
   bit 1 (INT_SUBTYPE_DELAY_INVINCIBILITY) changes *)
Definition b66 (x y : int) : Prop := Int.and y (Int.not (Int.repr 2)) = Int.and x (Int.not (Int.repr 2)).
Definition w66 (m0 m : mem) (pool : block) (k : Z) : Prop := forall x, Mem.load Mint32 m0 pool (k * OW.OSZ + 400) = Some (Vint x) ->
  exists y, Mem.load Mint32 m pool (k * OW.OSZ + 400) = Some (Vint y) /\ b66 x y.
Definition coll_foot (pool : block) (m0 m : mem) : Prop :=
  Mem.nextblock m = Mem.nextblock m0 /\ Mem.unchanged_on (coll_off pool) m0 m /\ forall k, 0 <= k < OW.NSLOT -> w66 m0 m pool k.
Lemma cf_refl : forall pool m, coll_foot pool m m.
Proof. intros. split; [ reflexivity | split; [ apply Mem.unchanged_on_refl | intros k _ x L; exists x; split; [ exact L | reflexivity ] ] ]. Qed.
Lemma cf_store : forall pool m0 m m2 k off ch v, coll_foot pool m0 m -> 0 <= k < OW.NSLOT -> CollKeep.coll_cell off ch ->
  (off = 400 -> forall x, Mem.load Mint32 m pool (k * OW.OSZ + 400) = Some (Vint x) -> exists y, v = Vint y /\ b66 x y) ->
  Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 -> coll_foot pool m0 m2.
Proof.
  intros pool m0 m m2 k off ch v (N & U & W) Hk Hc Wv St.
  enough (X : Mem.nextblock m2 = Mem.nextblock m0 /\ Mem.unchanged_on (coll_off pool) m0 m2).
  { split; [ exact (proj1 X) | split; [ exact (proj2 X) | ] ]. intros j Hj x L. destruct (W j Hj x L) as (y & Ly & By).
    assert (D : (j = k /\ off = 400) \/ j * OW.OSZ + 400 + 4 <= k * OW.OSZ + off \/ k * OW.OSZ + off + size_chunk ch <= j * OW.OSZ + 400).
    { unfold OW.OSZ. destruct Hc as [(-> & ->) | [(-> & ->) | [(q & Hq & -> & ->) | [(-> & ->) | (-> & ->)]]]]; cbn [size_chunk]; lia. }
    destruct D as [(-> & Eo) | D].
    - destruct (Wv Eo y Ly) as (z & -> & Bz). exists z. split; [ | unfold b66 in *; congruence ].
      assert (ch = Mint32) as -> by (destruct Hc as [(E & _) | [(E & _) | [(q & Hq & E & _) | [(E & _) | (_ & E)]]]]; [ lia | lia | lia | lia | exact E ]).
      rewrite Eo in St. exact (Mem.load_store_same _ _ _ _ _ _ St).
    - exists y. split; [ | exact By ]. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact Ly | right; exact D ]. }
  split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ St); exact N | ].
  apply (Mem.unchanged_on_trans _ _ _ _ U). apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St).
  intros i Hi F. exact (F eq_refl k off ch Hk Hc Hi).
Qed.
(* a load that meets none of these cells reads the same, None included *)
Lemma cf_load : forall pool m0 m ch b z, coll_foot pool m0 m ->
  (forall i, z <= i < z + size_chunk ch -> coll_off pool b i) -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof.
  intros pool m0 m ch b z (N & U & _) Q. destruct (plt b (Mem.nextblock m0)) as [V | V]; [ exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V Q) | ].
  assert (B : forall mx, Mem.nextblock mx = Mem.nextblock m0 -> Mem.load ch mx b z = None).
  { intros mx E. destruct (Mem.load ch mx b z) eqn:L; [ exfalso; apply V | reflexivity ]. rewrite <- E.
    apply Mem.load_valid_access in L. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ exact L | constructor ]. }
  rewrite (B m N), (B m0 eq_refl). reflexivity.
Qed.

Section CW.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hsq : sqrtf_spec.
  Notation Pc := (ClearKeep.Pc lp bm bc oc0 SafeB).

  (* ---- 3. object_collision.c's layout in the linked program ---- *)
  Lemma cenv_oc : forall id co, (prog_comp_env OC.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
  Proof.
    intros id co H. pose proof (linked12_LO_object_collision lp H12) as LO.
    Local Transparent Linker_program.
    unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as [_ HCo].
    exact (HCo id co H).
  Qed.

  Ltac fot := apply (fo_ok_lift (prog_comp_env OC.prog)); [ vm_compute; reflexivity | exact cenv_oc ].
  Lemma fo_ncoll : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._numCollidedObjs (co_members co) = OK (118, Full).
  Proof. fot. Qed.
  Lemma fo_types : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._collidedObjInteractTypes (co_members co) = OK (112, Full).
  Proof. fot. Qed.
  Lemma fo_colls : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._collidedObjs (co_members co) = OK (120, Full).
  Proof. fot. Qed.
  Lemma fo_raw : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._rawData (co_members co) = OK (136, Full).
  Proof. fot. Qed.
  Lemma fo_hdr : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._header (co_members co) = OK (0, Full).
  Proof. fot. Qed.
  Lemma fo_nx : forall co, (genv_cenv G) ! OC._ObjectNode = Some co ->
    field_offset G OC._next (co_members co) = OK (96, Full).
  Proof. fot. Qed.
  Lemma ufo_s32 : forall co, (genv_cenv G) ! OC.__764 = Some co ->
    union_field_offset G OC._asS32 (co_members co) = OK (0, Full).
  Proof. apply (PlatformWalk.ufo_ok_lift (prog_comp_env OC.prog)); [ vm_compute; reflexivity | exact cenv_oc ]. Qed.
  Lemma ufo_u32 : forall co, (genv_cenv G) ! OC.__764 = Some co ->
    union_field_offset G OC._asU32 (co_members co) = OK (0, Full).
  Proof. apply (PlatformWalk.ufo_ok_lift (prog_comp_env OC.prog)); [ vm_compute; reflexivity | exact cenv_oc ]. Qed.
  Lemma ufo_f32 : forall co, (genv_cenv G) ! OC.__764 = Some co ->
    union_field_offset G OC._asF32 (co_members co) = OK (0, Full).
  Proof. apply (PlatformWalk.ufo_ok_lift (prog_comp_env OC.prog)); [ vm_compute; reflexivity | exact cenv_oc ]. Qed.
  Lemma fo_down : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._hitboxDownOffset (co_members co) = OK (HITBOX_DOWN_OFF, Full).
  Proof. fot. Qed.
  Lemma fo_height : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._hitboxHeight (co_members co) = OK (HITBOX_H_OFF, Full).
  Proof. fot. Qed.
  Lemma fo_rad : forall co, (genv_cenv G) ! OC._Object = Some co ->
    field_offset G OC._hitboxRadius (co_members co) = OK (504, Full).
  Proof. fot. Qed.
  Lemma sz_nd : sizeof G (Tstruct OC._ObjectNode noattr) = OW.NODESZ.
  Proof. exact (ObjLoop.sz_ok_lift _ _ _ _ sz_ok_oc cenv_oc). Qed.

  Local Ltac kill_r :=
    try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end);
    try (match goal with Ht : typeof _ = _ |- _ => cbn in Ht; discriminate Ht end);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).

  (* o->collidedObjs[n], written *)
  Lemma lv_coll : forall m le x n b o bf,
    eval_lvalue G empty_env le m
      (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr)) OC._collidedObjs (tarray tobj 4))
         (Etempvar n tshort) (tptr tobj)) tobj) b o bf ->
    exists o0 i, le ! x = Some (Vptr b o0) /\ le ! n = Some (Vint i) /\ bf = Full /\
      o = Ptrofs.add (Ptrofs.add o0 (Ptrofs.repr 120)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i)).
  Proof.
    intros m le x n b o bf H. inv H.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E2. inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      destruct (lv_fld G empty_env m le x OC._Object OC._collidedObjs _ _ _ _ 120 fo_colls Hl) as (o0 & Hx & -> & _) end.
    destruct v2; cbn in E3; try discriminate E3.
    injection E3 as <- <-. exists o0, i. repeat split; auto.
  Qed.

  (* o->rawData.as{S,U}32[idx], written *)
  Lemma lv_rawk : forall m le x fu ety idx b o bf,
    (forall co, (genv_cenv G) ! OC.__764 = Some co -> union_field_offset G fu (co_members co) = OK (0, Full)) ->
    eval_lvalue G empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr))
          OC._rawData (Tunion OC.__764 noattr)) fu (tarray ety 80))
         (Econst_int (Int.repr idx) tint) (tptr ety)) ety) b o bf ->
    exists b0 o0, le ! x = Some (Vptr b0 o0) /\ bf = Full /\
      sem_binary_operation G Oadd (Vptr b0 (Ptrofs.add (Ptrofs.add o0 (Ptrofs.repr 136)) (Ptrofs.repr 0)))
        (tarray ety 80) (Vint (Int.repr idx)) tint m = Some (Vptr b o).
  Proof.
    intros m le x fu ety idx b o bf Hu HL.
    inv HL.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_const in E2. subst v2.
    inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    all: match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end; kill_r.
    all: match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : union_field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (Hu _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Efield _ _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; kill_r.
    all: match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (fo_raw _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    all: match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_temp in Ht end.
    all: do 2 eexists; split; [ eassumption | split; [ reflexivity | exact E3 ] ].
  Qed.

  (* o->rawData.asF32[e], read (detect_object_hitbox_overlap's posY) *)
  Lemma lv_rawf : forall m le x e b o bf,
    eval_lvalue G empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr))
          OC._rawData (Tunion OC.__764 noattr)) OC._asF32 (tarray tfloat 80)) e (tptr tfloat)) tfloat) b o bf ->
    exists b0 o0 vi, le ! x = Some (Vptr b0 o0) /\ bf = Full /\ eval_expr G empty_env le m e vi /\
      sem_binary_operation G Oadd (Vptr b0 (Ptrofs.add (Ptrofs.add o0 (Ptrofs.repr 136)) (Ptrofs.repr 0)))
        (tarray tfloat 80) vi (typeof e) m = Some (Vptr b o).
  Proof.
    intros m le x e b o bf HL.
    inv HL.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    all: match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end; kill_r.
    all: match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : union_field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (ufo_f32 _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Efield _ _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; kill_r.
    all: match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (fo_raw _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    all: match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_temp in Ht end.
    all: do 3 eexists; split; [ eassumption | split; [ reflexivity | split; [ exact E2 | exact E3 ] ] ].
  Qed.

  Lemma ofs4 : forall k, 0 <= k < 80 ->
    Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)) = Ptrofs.repr (4 * k).
  Proof.
    intros k Hk. unfold Ptrofs.of_ints. rewrite Int.signed_repr by (cbn; lia).
    unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (rewrite maxu; lia). reflexivity.
  Qed.

  Lemma raw_k : forall b0 b k0 k o m ety, 0 <= k0 < OW.NSLOT -> 0 <= k < 80 -> In ety [tint; tuint] ->
    sem_binary_operation G Oadd (Vptr b0 (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * OW.OSZ)) (Ptrofs.repr 136)) (Ptrofs.repr 0)))
      (tarray ety 80) (Vint (Int.repr k)) tint m = Some (Vptr b o) ->
    b = b0 /\ Ptrofs.unsigned o = k0 * OW.OSZ + (136 + 4 * k).
  Proof.
    intros b0 b k0 k o m ety Hk0 Hk Hty H.
    assert (E : Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * OW.OSZ)) (Ptrofs.repr 136)) (Ptrofs.repr 0)
                = Ptrofs.add (Ptrofs.repr (k0 * OW.OSZ)) (Ptrofs.repr 136)) by apply Ptrofs.add_zero.
    rewrite E in H.
    destruct Hty as [<- | [<- | []]].
    all: match type of H with sem_binary_operation _ _ ?v1 (tarray ?ty _) ?v2 _ _ = _ =>
           assert (E2 : sem_binary_operation G Oadd v1 (tarray ty 80) v2 tint m
                        = Some (Vptr b0 (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * OW.OSZ)) (Ptrofs.repr 136))
                                          (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))))) by reflexivity end.
    all: rewrite E2 in H; injection H as <- <-; split; [ reflexivity | ].
    all: rewrite ofs4 by exact Hk.
    all: unfold OW.OSZ, OW.NSLOT in *.
    all: rewrite u3; rewrite ?maxu; lia.
  Qed.

  Lemma coll_ofs : forall k i, 0 <= k < OW.NSLOT -> 0 <= Int.signed i < 4 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr 120))
                       (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i))) = k * OW.OSZ + (120 + 4 * Int.signed i).
  Proof.
    intros k i Hk Hi.
    assert (E : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i) = Ptrofs.repr (4 * Int.signed i)).
    { unfold Ptrofs.of_ints, Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (rewrite maxu; lia). reflexivity. }
    rewrite E. unfold OW.OSZ, OW.NSLOT in *.
    rewrite u3; rewrite ?maxu; lia.
  Qed.

  (* p->header.next, read *)
  Lemma ev_hn : forall m le x v,
    eval_expr G empty_env le m (Efield (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr))
        OC._header (Tstruct OC._ObjectNode noattr)) OC._next tnd) v ->
    exists b o, le ! x = Some (Vptr b o) /\
      Mem.loadv Mint32 m (Vptr b (Ptrofs.add (Ptrofs.add o (Ptrofs.repr 0)) (Ptrofs.repr 96))) = Some v.
  Proof.
    intros m le x v H. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; kill_r.
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    match goal with Hf : field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
      rewrite (fo_nx _ Hc) in Hf; injection Hf; intros; subst end.
    match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
    cbn [typeof] in *. match goal with Hd2 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd2 end; kill_r.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      destruct (lv_fld G empty_env m le x OC._Object OC._header _ _ _ _ 0 fo_hdr Hl) as (o0 & Hx & -> & _) end.
    match goal with Hd : deref_loc tnd _ _ _ _ _ |- _ => inv Hd end; kill_r.
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    eexists _, o0. split; [ exact Hx | eassumption ].
  Qed.

  (* (gObjectLists + i)->next, read *)
  Lemma ev_headnx : forall m le t i v,
    eval_expr G empty_env le m (Efield (Ederef (Ebinop Oadd (Etempvar t tnd) (Econst_int (Int.repr i) tint) tnd)
        (Tstruct OC._ObjectNode noattr)) OC._next tnd) v ->
    exists b o, le ! t = Some (Vptr b o) /\
      Mem.loadv Mint32 m (Vptr b (Ptrofs.add (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr OW.NODESZ) (Ptrofs.of_ints (Int.repr i))))
                                   (Ptrofs.repr 96))) = Some v.
  Proof.
    intros m le t i v H. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; kill_r.
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    match goal with Hf : field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
      rewrite (fo_nx _ Hc) in Hf; injection Hf; intros; subst end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    cbn [typeof] in *. match goal with Hd2 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd2 end; kill_r.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E1. apply ev_const in E2. subst v2. cbn [typeof] in E3.
    destruct v1 as [| | | | | b0 o0]; try (cbn in E3; discriminate E3).
    assert (E : sem_binary_operation G Oadd (Vptr b0 o0) tnd (Vint (Int.repr i)) tint m
                = Some (Vptr b0 (Ptrofs.add o0 (Ptrofs.mul (Ptrofs.repr (sizeof G (Tstruct OC._ObjectNode noattr)))
                                                        (Ptrofs.of_ints (Int.repr i)))))) by reflexivity.
    rewrite E, sz_nd in E3. injection E3 as <- <-.
    match goal with Hd : deref_loc tnd _ _ _ _ _ |- _ => inv Hd end; kill_r.
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    exists b0, o0. split; [ exact E1 | assumption ].
  Qed.

  (* (struct Object * ) (gObjectLists + i), an argument *)
  Lemma ev_hdarg : forall m le t i v b o, eval_expr G empty_env le m (Ecast (Ebinop Oadd (Etempvar t tnd) (Econst_int (Int.repr i) tint) tnd) tobj) v -> le ! t = Some (Vptr b o) ->
    v = Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr OW.NODESZ) (Ptrofs.of_ints (Int.repr i)))).
  Proof.
    intros m le t i v b o H Ht. apply ev_cast in H as (v1 & H & C). cbn [typeof] in C.
    apply ev_binop in H as (w1 & w2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_const in E2.
    subst w2. rewrite Ht in E1. injection E1 as <-. cbn [typeof] in E3.
    assert (E : sem_binary_operation G Oadd (Vptr b o) tnd (Vint (Int.repr i)) tint m
                = Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof G (Tstruct OC._ObjectNode noattr)))
                                                       (Ptrofs.of_ints (Int.repr i)))))) by reflexivity.
    rewrite E, sz_nd in E3. injection E3 as <-. exact (cast_po _ _ _ C).
  Qed.

  Lemma hd_ofs : forall i, (i < OW.NLIST)%nat ->
    Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr OW.NODESZ) (Ptrofs.of_ints (Int.repr (Z.of_nat i))))
    = Ptrofs.repr (Z.of_nat i * OW.NODESZ).
  Proof. intros i Hi. exact (ObjLoop.ofs_idx _ Hi). Qed.

  Lemma sne : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    id1 <> id2 -> b1 <> b2.
  Proof. intros id1 id2 b1 b2 H1 H2 Ne ->. apply Ne. eapply Genv.genv_vars_inj; eassumption. Qed.

  (* ---- 4. The walk's invariant: Pc, with the rings fixed ---- *)
  Section RW.
  Variables pool la gol gmo : block.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hla : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hgol : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Hypothesis Hgmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
  Variable rs : list (list Z).
  (* 2026-12-26 (footprint): the memory the walk started from *)
  Variable mbase : mem.

  (* 2026-11-29 (contact): slot km's collided list is in vertical contact --
     each listed partner j passed detect_object_hitbox_overlap's tests
     (obj_touch), and is on a ring (rs) *)
  Definition mct (m : mem) (km : Z) : Prop :=
    forall n, Mem.load Mint16signed m pool (km * OW.OSZ + 118) = Some (Vint n) ->
    forall i, 0 <= i < Int.signed n -> i < 4 ->
    exists j, (0 <= j < OW.NSLOT /\ on_coll rs j)
      /\ Mem.load Mint32 m pool (km * OW.OSZ + (120 + 4 * i)) = Some (OW.slot_v pool j)
      /\ obj_touch G m pool (km * OW.OSZ) (j * OW.OSZ).

  (* the walk's invariant: Pc, the rings fixed, Mario's slot either
     satisfies the ghost Pk (not yet cleared) or has its list in contact,
     and off the slots' collision cells memory is mbase's *)
  Definition Rp (Pk : Z -> Prop) (m : mem) : Prop :=
    Pc m /\ OW.rings m pool la = Some rs
    /\ (forall km, 0 <= km < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> Pk km \/ mct m km)
    /\ coll_foot pool mbase m.

  Section RP.
  Variable Pk : Z -> Prop.
  Local Notation R := (Rp Pk).

  (* a store keeps Mario's disjunct *)
  Definition MK (m m2 : mem) : Prop :=
    forall km, 0 <= km < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) ->
      Pk km \/ mct m km -> Pk km \/ mct m2 km.

  Lemma pool_la : la <> pool.
  Proof. apply (sne _ _ _ _ Hla Hpool). vm_compute. discriminate. Qed.
  Lemma pool_gol : gol <> pool.
  Proof. apply (sne _ _ _ _ Hgol Hpool). vm_compute. discriminate. Qed.
  Lemma pool_gmo : gmo <> pool.
  Proof. apply (sne _ _ _ _ Hgmo Hpool). vm_compute. discriminate. Qed.

  Lemma R_core : forall m, R m -> exists fl sdp gdi fs, OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs.
  Proof.
    intros m ((_ & _ & _ & _ & (pool' & la' & fl & gol' & gmo' & sdp & gdi & rs' & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc)) & Hr & _).
    rewrite Hpool in S1. injection S1 as <-. rewrite Hla in S2. injection S2 as <-.
    rewrite Hgol in S4. injection S4 as <-. rewrite Hgmo in S5. injection S5 as <-.
    rewrite (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ Hc) in Hr. injection Hr as <-.
    exists fl, sdp, gdi, fs. exact Hc.
  Qed.

  Lemma R_len : forall m, R m -> length rs = OW.NLIST.
  Proof.
    intros m (_ & Hr & _). unfold OW.rings in Hr. rewrite (all_some_len _ _ Hr), map_length, seq_length. reflexivity.
  Qed.

  Lemma R_ring : forall m i, R m -> (i < OW.NLIST)%nat -> OW.ring_i m pool la i = Some (nth i rs []).
  Proof. intros m i (_ & Hr & _) Hi. exact (ObjLoop.rings_nth _ _ _ _ Hr i Hi). Qed.

  Lemma R_range : forall m k, R m -> In k (concat rs) -> 0 <= k < OW.NSLOT.
  Proof.
    intros m k HR Hk. destruct (in_concat_nth _ _ Hk) as (i & Hi & Hin). rewrite (R_len m HR) in Hi.
    destruct (ObjLoop.ring_i_spec _ _ _ _ _ (R_ring m i HR Hi)) as (_ & Hall). exact (proj1 (Hall k Hin)).
  Qed.

  Lemma R_nodup : forall m, R m -> NoDup (concat rs).
  Proof.
    intros m HR. destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc).
    exact (NoDup_app_remove_r _ _ (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ Hc))).
  Qed.

  Lemma R_gol : forall m, R m -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero).
  Proof.
    intros m HR. destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc). exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ Hc).
  Qed.

  Lemma R_ncoll : forall m k, R m -> In k (concat rs) ->
    exists n, Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint n) /\ 0 <= Int.signed n <= 4.
  Proof.
    intros m k HR Hk. destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc).
    exact (OW.ow_ncoll _ _ _ _ _ _ _ _ _ _ _ _ Hc k Hk).
  Qed.

  (* the node after a node of ring i, and the head's *)
  Lemma R_next : forall m i pre k post, R m -> (i < OW.NLIST)%nat -> nth i rs [] = pre ++ k :: post ->
    Mem.load Mint32 m pool (k * OW.OSZ + OW.O_NEXT) = Some (ObjLoop.first_v pool la (Z.of_nat i * OW.NODESZ) post).
  Proof.
    intros m i pre k post HR Hi E. destruct (ObjLoop.ring_i_order _ _ _ _ _ (R_ring m i HR Hi)) as (_ & H).
    exact (H pre k post E).
  Qed.
  Lemma R_head : forall m i, R m -> (i < OW.NLIST)%nat ->
    Mem.load Mint32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT) = Some (ObjLoop.first_v pool la (Z.of_nat i * OW.NODESZ) (nth i rs [])).
  Proof. intros m i HR Hi. exact (proj1 (ObjLoop.ring_i_order _ _ _ _ _ (R_ring m i HR Hi))). Qed.

  (* Mario's partner: a listed object but him has its kind pinned *)
  Lemma partner : forall m k j, R m -> In k (concat rs) -> In j (concat rs) -> j <> k ->
    CollKeep.mario_at pool gmo m k -> j <> k /\ OW.kind_ok pool m j.
  Proof.
    intros m k j HR Hk Hj Ne Hma. split; [ exact Ne | ].
    destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc).
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (km & Hin & Hg & _ & Hko).
    unfold CollKeep.mario_at in Hma. rewrite Hg in Hma.
    assert (Hs : OW.slot_v pool km = OW.slot_v pool k) by congruence.
    apply slot_inj in Hs; [ subst km | exact (R_range m _ HR (in_nth_concat _ _ _ Hin)) | exact (R_range m k HR Hk) ].
    exact (Hko j Hj Ne).
  Qed.

  (* C13: Mario's slot has Mario's hitbox (obj_w's slot-table row 4) *)
  Lemma mario_hb_k : forall m k, R m -> In k (concat rs) -> CollKeep.mario_at pool gmo m k ->
    mario_hb m pool (k * OW.OSZ).
  Proof.
    intros m k HR Hk Hma. pose proof (R_range m k HR Hk) as Rk.
    destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc).
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (km & Hin & Hg & Hb & _).
    unfold CollKeep.mario_at in Hma. rewrite Hg in Hma.
    assert (Hs : OW.slot_v pool km = OW.slot_v pool k) by congruence.
    apply slot_inj in Hs; [ subst km | exact (R_range m _ HR (in_nth_concat _ _ _ Hin)) | exact Rk ].
    destruct HR as ((_ & _ & _ & _ & How) & _ & _).
    pose proof (obj_w_mario_hb G bm m pool (Ptrofs.repr (k * OW.OSZ)) How Hb) as H.
    rewrite (u_slot k Rk) in H. exact H.
  Qed.

  (* C13: a partner in vertical contact with Mario is, if a pole, a LOW pole
     (PoleContact.contact_pole_low: a high pole's base >= 3154 is above
     Mario's top <= rnd(2796 + 160)) *)
  Lemma partner_low : forall m k j, R m -> In k (concat rs) ->
    obj_contact m pool (k * OW.OSZ) pool (j * OW.OSZ) -> CollKeep.mario_at pool gmo m k ->
    pole_obj_ok m pool (j * OW.OSZ) -> low_pole_obj m pool (j * OW.OSZ).
  Proof.
    intros m k j HR Hk Ct Hma Hp.
    exact (PoleContact.contact_pole_low m pool (k * OW.OSZ) pool (j * OW.OSZ) Ct (mario_hb_k m k HR Hk Hma) Hp).
  Qed.

  (* 2026-12-24 (ObjWorld.mc2_ok): a partner of Mario's is not red coin #2:
     its base 3140 (down offset +0, slot-table row 5) is above Mario's top,
     at most 2796 + 160 *)
  Lemma partner_nc2 : forall m k j, R m -> In k (concat rs) -> In j (concat rs) ->
    obj_contact m pool (k * OW.OSZ) pool (j * OW.OSZ) -> CollKeep.mario_at pool gmo m k -> OW.nc2 G pool m j.
  Proof.
    intros m k j HR Hk Hj Ct Hma. destruct (R_core m HR) as (fl & sdp & gdi & fs & Hc).
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ Hc j Hj) as (_ & Pl & _ & _ & T).
    split; [ intros Rr | split; [ exact (OW.pty_active G pool m rs j (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ Hc)
                                  (OW.ow_pca _ _ _ _ _ _ _ _ _ _ _ _ Hc) Hj) | intros Rp b Hb ] ].
    - exact (RedLow.contact_not_high m pool (k * OW.OSZ) pool (j * OW.OSZ) OW.C2Y ltac:(unfold OW.C2Y; lia)
             Ct (mario_hb_k m k HR Hk Hma) (OW.red_down_at G pool m j T Rr)).
    - (* 2026-12-28 (P16): a pole has down offset 0 from its spawn on *)
      destruct (Pl Rp) as (x & z & base & top & p & _ & _ & _ & _ & Ld & _).
      exact (RedLow.contact_not_high m pool (k * OW.OSZ) pool (j * OW.OSZ) b Hb Ct (mario_hb_k m k HR Hk Hma) Ld).
  Qed.

  Lemma partner_kl : forall m k j, R m -> In k (concat rs) -> In j (concat rs) -> j <> k ->
    obj_contact m pool (k * OW.OSZ) pool (j * OW.OSZ) ->
    CollKeep.mario_at pool gmo m k -> j <> k /\ CollKeep.kind_low pool m j /\ OW.nc2 G pool m j.
  Proof.
    intros m k j HR Hk Hj Ne Ct Hma. destruct (partner m k j HR Hk Hj Ne Hma) as (Nj & Kj).
    split; [ exact Nj | split; [ split; [ exact Kj | exact (partner_low m k j HR Hk Ct Hma) ] | ] ].
    exact (partner_nc2 m k j HR Hk Hj Ct Hma).
  Qed.

  Lemma gmo_st : forall ch m m2 z v, Mem.store ch m pool z v = Some m2 ->
    Mem.load Mint32 m2 gmo 0 = Mem.load Mint32 m gmo 0.
  Proof. intros ch m m2 z v St. eapply Mem.load_store_other; [ exact St | left; exact pool_gmo ]. Qed.

  (* one store of the code *)
  Lemma cstore : forall m m2 k off ch v, R m -> 0 <= k < OW.NSLOT -> CollKeep.coll_cell off ch ->
    (off = 400 -> forall x, Mem.load Mint32 m pool (k * OW.OSZ + 400) = Some (Vint x) -> exists y, v = Vint y /\ b66 x y) ->
    CollKeep.coll_val lp pool gmo m k off v -> Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 -> MK m m2 -> R m2.
  Proof.
    intros m m2 k off ch v (HP & Hr & Hm & Hf) Hk Hc Wv Hv St HK.
    split; [ | split; [ | split; [ intros km Hkm Lg; rewrite (gmo_st _ _ _ _ _ St) in Lg; exact (HK km Hkm Lg (Hm km Hkm Lg))
                                 | exact (cf_store pool mbase m m2 k off ch v Hf Hk Hc Wv St) ] ] ].
    - eapply CollKeep.coll_store_pc; eassumption.
    - rewrite <- Hr. apply (PollKeep.rings_eq m m2 pool la).
      + intros ch' k' off' H1 H2 H3 H4 _. eapply Mem.load_store_other; [ exact St | right ].
        unfold OW.OSZ in *.
        destruct (CollKeep.dj_ccl off ch k k' off' (size_chunk ch') Hc ltac:(lia) ltac:(lia)
                    ltac:(destruct ch'; cbn; lia) (or_intror H4)) as [D | D]; [ left; exact D | right; exact D ].
      + intros z. unfold OW.ld32. rewrite !OW.CM.load_eq. eapply Mem.load_store_other; [ exact St | left; exact pool_la ].
  Qed.

  Lemma cload : forall m m2 k off ch v k' off' ch', Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 ->
    CollKeep.coll_cell off ch -> CollKeep.coll_cell off' ch' -> (k' <> k \/ off' <> off) ->
    Mem.load ch' m2 pool (k' * OW.OSZ + off') = Mem.load ch' m pool (k' * OW.OSZ + off').
  Proof.
    intros m m2 k off ch v k' off' ch' St Hc Hc' Ne. eapply Mem.load_store_other; [ exact St | right ].
    destruct (CollKeep.cc_same off ch off' ch' k k' Hc Hc') as [(-> & -> & ->) | D];
      [ exfalso; destruct Ne; congruence | unfold OW.OSZ; lia ].
  Qed.

  Lemma cv_int : forall m k off x, off = 112 \/ off = 156 \/ off = 400 -> CollKeep.coll_val lp pool gmo m k off (Vint x).
  Proof.
    intros m k off x H. split; [ intros E; exfalso; lia | split; [ intros E; exfalso; lia | intros _; eauto ] ].
  Qed.

  Lemma cv_ptr : forall m k off j, 120 <= off < 136 -> 0 <= j < OW.NSLOT ->
    (CollKeep.mario_at pool gmo m k -> j <> k /\ CollKeep.kind_low pool m j /\ OW.nc2 G pool m j) ->
    CollKeep.coll_val lp pool gmo m k off (OW.slot_v pool j).
  Proof.
    intros m k off j H Hj Hm. split; [ intros E; exfalso; lia | split; [ intros _; eauto | intros E; exfalso; lia ] ].
  Qed.

  Lemma cv_n : forall m k x, Int.sign_ext 16 x = x -> 0 <= Int.signed x <= 4 ->
    (CollKeep.mario_at pool gmo m k -> forall i, 0 <= i < Int.signed x ->
       (exists n, Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint n) /\ i < Int.signed n)
       \/ (exists j, 0 <= j < OW.NSLOT /\ j <> k /\ CollKeep.kind_low pool m j /\ OW.nc2 G pool m j
            /\ Mem.load Mint32 m pool (k * OW.OSZ + 120 + 4 * i) = Some (OW.slot_v pool j))) ->
    CollKeep.coll_val lp pool gmo m k 118 (Vint x).
  Proof.
    intros m k x H1 H2 H3. split; [ intros _; exists x; auto | split; [ intros E; exfalso; lia | intros E; exfalso; lia ] ].
  Qed.

  Lemma cc_n : CollKeep.coll_cell 118 Mint16signed.
  Proof. right; left; auto. Qed.
  Lemma cc_t : CollKeep.coll_cell 112 Mint32.
  Proof. left; auto. Qed.
  Lemma cc_c : forall i, 0 <= i < 4 -> CollKeep.coll_cell (120 + 4 * i) Mint32.
  Proof. intros i Hi. right; right; left; eauto. Qed.
  Lemma cc_5 : CollKeep.coll_cell 156 Mint32.
  Proof. right; right; right; left; auto. Qed.
  Lemma cc_66 : CollKeep.coll_cell 400 Mint32.
  Proof. right; right; right; right; auto. Qed.

  (* ---- 4b. The contact ghost under the code's stores ---- *)
  (* oPosY (164), hitboxHeight (508), hitboxDownOffset (520) miss every collision cell *)
  Lemma fld_dj : forall off ch k k' z, CollKeep.coll_cell off ch -> 0 <= k -> 0 <= k' ->
    (z = O_POSY \/ z = HITBOX_DOWN_OFF \/ z = HITBOX_H_OFF) \/ z = 160 \/ z = 168 \/ z = 504 ->
    k' * OW.OSZ + z + size_chunk Mfloat32 <= k * OW.OSZ + off \/ k * OW.OSZ + off + size_chunk ch <= k' * OW.OSZ + z.
  Proof.
    intros off ch k k' z Hc Hk Hk' Hz. pose proof (CollKeep.cc_range off ch Hc) as (R1 & R2).
    unfold OW.OSZ, O_POSY, RAW_OFF, HITBOX_DOWN_OFF, HITBOX_H_OFF in *. cbn [size_chunk] in *.
    destruct (Z.lt_trichotomy k' k) as [Hlt | [-> | Hgt]]; [ left; nia | | right; nia ].
    destruct Hc as [(-> & ->) | [(-> & ->) | [(i & Hi & -> & ->) | [(-> & ->) | (-> & ->)]]]]; cbn [size_chunk]; lia.
  Qed.

  Lemma oc_store : forall m m2 k off ch v k1 k2, Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 ->
    CollKeep.coll_cell off ch -> 0 <= k -> 0 <= k1 -> 0 <= k2 ->
    obj_touch G m pool (k1 * OW.OSZ) (k2 * OW.OSZ) -> obj_touch G m2 pool (k1 * OW.OSZ) (k2 * OW.OSZ).
  Proof.
    intros m m2 k off ch v k1 k2 St Hc Hk H1 H2. apply obj_touch_eq.
    intros o z Hbo Hz.
    destruct Hbo as [-> | ->];
      (eapply Mem.load_store_other; [ exact St | right; apply fld_dj; assumption ]).
  Qed.

  Lemma mct_keep : forall m m2 k off ch v km, Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 ->
    CollKeep.coll_cell off ch -> 0 <= k < OW.NSLOT -> 0 <= km < OW.NSLOT ->
    (k <> km \/ off = 112 \/ off = 156 \/ off = 400
     \/ exists n i, off = 120 + 4 * i /\ Mem.load Mint16signed m pool (km * OW.OSZ + 118) = Some (Vint n)
                    /\ Int.signed n <= i) ->
    mct m km -> mct m2 km.
  Proof.
    intros m m2 k off ch v km St Hc Hk Hkm Hw Hm n Ln i Hi Hi4.
    assert (N118 : km <> k \/ 118 <> off)
      by (destruct Hw as [N | [E | [E | [E | (n' & i' & E & _)]]]]; [ left; congruence | right; lia .. ]).
    rewrite (cload _ _ _ _ _ _ _ _ _ St Hc cc_n N118) in Ln.
    destruct (Hm n Ln i Hi Hi4) as (j & Hj & Lc & Ct).
    exists j. split; [ exact Hj | split ].
    - rewrite (cload _ _ _ _ _ _ _ _ _ St Hc (cc_c i ltac:(lia))); [ exact Lc | ].
      destruct Hw as [N | [E | [E | [E | (n' & i' & E & Ln' & Hle)]]]]; [ left; congruence | right; lia .. | ].
      rewrite Ln' in Ln. injection Ln as ->. right. lia.
    - exact (oc_store _ _ _ _ _ _ km j St Hc ltac:(lia) ltac:(lia) ltac:(lia) Ct).
  Qed.

  Lemma mct_zero : forall m m2 km x, Mem.store Mint16signed m pool (km * OW.OSZ + 118) (Vint x) = Some m2 ->
    Int.signed (Int.sign_ext 16 x) = 0 -> mct m2 km.
  Proof.
    intros m m2 km x St Hx n Ln i Hi _.
    rewrite (Mem.load_store_same _ _ _ _ _ _ St) in Ln. cbn in Ln. injection Ln as <-. lia.
  Qed.

  (* n++ after collidedObjs[n] = j, j in contact *)
  Lemma mct_inc : forall m m2 km x na j, Mem.store Mint16signed m pool (km * OW.OSZ + 118) (Vint x) = Some m2 ->
    0 <= km < OW.NSLOT -> 0 <= j < OW.NSLOT /\ on_coll rs j ->
    Mem.load Mint16signed m pool (km * OW.OSZ + 118) = Some (Vint na) ->
    Int.signed (Int.sign_ext 16 x) = Int.signed na + 1 -> 0 <= Int.signed na < 4 ->
    Mem.load Mint32 m pool (km * OW.OSZ + (120 + 4 * Int.signed na)) = Some (OW.slot_v pool j) ->
    obj_touch G m pool (km * OW.OSZ) (j * OW.OSZ) ->
    mct m km -> mct m2 km.
  Proof.
    intros m m2 km x na j St Hkm Hj Ln0 Hx Hna Lc Ct Hm n Ln i Hi Hi4.
    rewrite (Mem.load_store_same _ _ _ _ _ _ St) in Ln. cbn in Ln. injection Ln as <-. rewrite Hx in Hi.
    assert (Ec : forall i', 0 <= i' < 4 -> Mem.load Mint32 m2 pool (km * OW.OSZ + (120 + 4 * i'))
                                       = Mem.load Mint32 m pool (km * OW.OSZ + (120 + 4 * i'))).
    { intros i' Hi'. apply (cload m m2 km 118 Mint16signed (Vint x) km (120 + 4 * i') Mint32 St cc_n (cc_c i' Hi')).
      right. lia. }
    destruct (Z.eq_dec i (Int.signed na)) as [-> | Ne].
    - exists j. split; [ exact Hj | split; [ rewrite Ec by lia; exact Lc | ] ].
      exact (oc_store _ _ _ _ _ _ km j St cc_n ltac:(lia) ltac:(lia) ltac:(lia) Ct).
    - destruct (Hm na Ln0 i ltac:(lia) Hi4) as (j' & Hj' & Lc' & Ct').
      exists j'. split; [ exact Hj' | split; [ rewrite Ec by lia; exact Lc' | ] ].
      exact (oc_store _ _ _ _ _ _ km j' St cc_n ltac:(lia) ltac:(lia) ltac:(lia) Ct').
  Qed.

  Lemma mk_o : forall m m2 k off ch v, Mem.store ch m pool (k * OW.OSZ + off) v = Some m2 ->
    CollKeep.coll_cell off ch -> 0 <= k < OW.NSLOT ->
    (off = 112 \/ off = 156 \/ off = 400
     \/ exists n i, off = 120 + 4 * i /\ Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint n)
                    /\ Int.signed n <= i) ->
    MK m m2.
  Proof.
    intros m m2 k off ch v St Hc Hk Hw km Hkm _ [Hp | Hm]; [ left; exact Hp | right ].
    apply (mct_keep m m2 k off ch v km St Hc Hk Hkm); [ | exact Hm ].
    destruct (Z.eq_dec k km) as [<- | N]; [ right; exact Hw | left; exact N ].
  Qed.

  Lemma mk_e : forall m m2 k n v, Mem.store Mint32 m pool (k * OW.OSZ + (120 + 4 * Int.signed n)) v = Some m2 ->
    0 <= k < OW.NSLOT -> 0 <= Int.signed n < 4 ->
    Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint n) -> MK m m2.
  Proof.
    intros m m2 k n v St Hk Hn Ln. apply (mk_o m m2 k _ Mint32 v St (cc_c _ Hn) Hk).
    right; right; right. exists n, (Int.signed n). split; [ reflexivity | split; [ exact Ln | lia ] ].
  Qed.

  Lemma mk_z : forall m m2 k x, Mem.store Mint16signed m pool (k * OW.OSZ + 118) (Vint x) = Some m2 ->
    0 <= k < OW.NSLOT -> Int.signed (Int.sign_ext 16 x) = 0 -> MK m m2.
  Proof.
    intros m m2 k x St Hk Hx km Hkm _ [Hp | Hm]; [ left; exact Hp | right ].
    destruct (Z.eq_dec k km) as [<- | N].
    - exact (mct_zero m m2 k x St Hx).
    - exact (mct_keep m m2 k 118 Mint16signed (Vint x) km St cc_n Hk Hkm (or_introl N) Hm).
  Qed.

  Lemma mk_inc : forall m m2 k x na j, Mem.store Mint16signed m pool (k * OW.OSZ + 118) (Vint x) = Some m2 ->
    0 <= k < OW.NSLOT -> 0 <= j < OW.NSLOT /\ on_coll rs j -> Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint na) ->
    Int.signed (Int.sign_ext 16 x) = Int.signed na + 1 -> 0 <= Int.signed na < 4 ->
    Mem.load Mint32 m pool (k * OW.OSZ + (120 + 4 * Int.signed na)) = Some (OW.slot_v pool j) ->
    obj_touch G m pool (k * OW.OSZ) (j * OW.OSZ) -> MK m m2.
  Proof.
    intros m m2 k x na j St Hk Hj Ln Hx Hna Lc Ct km Hkm _ [Hp | Hm]; [ left; exact Hp | right ].
    destruct (Z.eq_dec k km) as [<- | N].
    - exact (mct_inc m m2 k x na j St Hk Hj Ln Hx Hna Lc Ct Hm).
    - exact (mct_keep m m2 k 118 Mint16signed (Vint x) km St cc_n Hk Hkm (or_introl N) Hm).
  Qed.

  (* ---- 5. The code's stores, as stores into a slot's cells ---- *)
  Lemma slot_eq : forall le x k b o, le ! x = Some (OW.slot_v pool k) -> le ! x = Some (Vptr b o) ->
    b = pool /\ o = Ptrofs.repr (k * OW.OSZ).
  Proof. intros le x k b o H1 H2. rewrite H1 in H2. injection H2 as <- <-. auto. Qed.

  (* p->f = a2 *)
  Lemma asg_fld : forall le m t le' m' out x f ty a2 d ch k, exec_stmt function_entry2 G empty_env le m
      (Sassign (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr)) f ty) a2) t le' m' out ->
    (forall co, (genv_cenv G) ! OC._Object = Some co -> field_offset G f (co_members co) = OK (d, Full)) ->
    access_mode ty = By_value ch -> 0 <= d < 608 ->
    le ! x = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT ->
    exists v2 v, eval_expr G empty_env le m a2 v2 /\ sem_cast v2 (typeof a2) ty m = Some v /\
      Mem.store ch m pool (k * OW.OSZ + d) v = Some m' /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m t le' m' out x f ty a2 d ch k H Hfo Ham Hd Hx Hk.
    apply assign_inv in H as (b & o & bf & v2 & v & Hlv & Ev & Hc & Has & -> & ->).
    destruct (lv_fld G empty_env m le x OC._Object f ty b o bf d Hfo Hlv) as (o0 & Hx' & -> & ->).
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->). cbn [typeof] in Hc, Has.
    pose proof (store_by_value G ty m pool _ Full v m' ch Ham eq_refl Has) as St.
    rewrite slot_cell in St by assumption.
    exists v2, v. auto.
  Qed.

  (* p->rawData.as{S,U}32[idx] = a2 *)
  Lemma asg_raw : forall le m t le' m' out x fu ety idx a2 k, exec_stmt function_entry2 G empty_env le m
      (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr))
          OC._rawData (Tunion OC.__764 noattr)) fu (tarray ety 80)) (Econst_int (Int.repr idx) tint) (tptr ety)) ety)
        a2) t le' m' out ->
    (forall co, (genv_cenv G) ! OC.__764 = Some co -> union_field_offset G fu (co_members co) = OK (0, Full)) ->
    In ety [tint; tuint] -> 0 <= idx < 80 ->
    le ! x = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT ->
    exists v2 v, eval_expr G empty_env le m a2 v2 /\ sem_cast v2 (typeof a2) ety m = Some v /\
      Mem.store Mint32 m pool (k * OW.OSZ + (136 + 4 * idx)) v = Some m' /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m t le' m' out x fu ety idx a2 k H Hu Hty Hidx Hx Hk.
    apply assign_inv in H as (b & o & bf & v2 & v & Hlv & Ev & Hc & Has & -> & ->).
    destruct (lv_rawk m le x fu ety idx b o bf Hu Hlv) as (b0 & o0 & Hx' & -> & E3).
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->).
    destruct (raw_k _ _ _ _ _ _ _ Hk Hidx Hty E3) as (-> & Eo).
    cbn [typeof] in Hc, Has.
    assert (Ham : access_mode ety = By_value Mint32) by (destruct Hty as [<- | [<- | []]]; reflexivity).
    pose proof (store_by_value G ety m pool _ Full v m' Mint32 Ham eq_refl Has) as St.
    rewrite Eo in St. exists v2, v. auto.
  Qed.

  (* p->collidedObjs[n] = y *)
  Lemma asg_coll : forall le m t le' m' out x n y k i vy, exec_stmt function_entry2 G empty_env le m
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr)) OC._collidedObjs
          (tarray tobj 4)) (Etempvar n tshort) (tptr tobj)) tobj) (Etempvar y tobj)) t le' m' out ->
    le ! x = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT ->
    le ! n = Some (Vint i) -> le ! y = Some vy -> 0 <= Int.signed i < 4 ->
    Mem.store Mint32 m pool (k * OW.OSZ + (120 + 4 * Int.signed i)) vy = Some m' /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m t le' m' out x n y k i vy H Hx Hk Hn Hy Hi.
    apply assign_inv in H as (b & o & bf & v2 & v & Hlv & Ev & Hc & Has & -> & ->).
    destruct (lv_coll m le x n b o bf Hlv) as (o0 & i' & Hx' & Hn' & -> & ->).
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->). rewrite Hn in Hn'. injection Hn' as <-.
    apply ev_temp in Ev. rewrite Hy in Ev. injection Ev as <-.
    cbn [typeof] in Hc, Has. apply cast_oo in Hc. subst v.
    pose proof (store_by_value G tobj m pool _ Full vy m' Mint32 eq_refl eq_refl Has) as St.
    rewrite coll_ofs in St by assumption. auto.
  Qed.

  Lemma hd_cell : forall i, (i < OW.NLIST)%nat ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.repr (Z.of_nat i * OW.NODESZ)) (Ptrofs.repr 0)) (Ptrofs.repr 96))
    = Z.of_nat i * OW.NODESZ + OW.O_NEXT.
  Proof.
    intros i Hi. unfold OW.NLIST, OW.NODESZ, OW.O_NEXT in *.
    rewrite u3; rewrite ?maxu; lia.
  Qed.

  Lemma slot_nx : forall k, 0 <= k < OW.NSLOT ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr 0)) (Ptrofs.repr 96))
    = k * OW.OSZ + OW.O_NEXT.
  Proof.
    intros k Hk. unfold OW.NSLOT, OW.OSZ, OW.O_NEXT in *.
    rewrite u3; rewrite ?maxu; lia.
  Qed.

  Ltac lk := repeat first [ rewrite PTree.gss | rewrite PTree.gso by neq ]; first [ reflexivity | eassumption ].

  Lemma fun_oc : forall id f, (prog_defmap OC.prog) ! id = Some (Gfun (Internal f)) ->
    forall b fd, Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros id f Hdm. exact (ObjPhase.fun_of lp _ _ _ (linked12_LO_object_collision lp H12) Hdm). Qed.

  (* p->f, read, at a slot *)
  Lemma ev_slot : forall le m x f ty v d ch k, eval_expr G empty_env le m (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr)) f ty) v ->
    (forall co, (genv_cenv G) ! OC._Object = Some co -> field_offset G f (co_members co) = OK (d, Full)) ->
    access_mode ty = By_value ch -> 0 <= d < 608 ->
    le ! x = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT ->
    Mem.load ch m pool (k * OW.OSZ + d) = Some v.
  Proof.
    intros le m x f ty v d ch k H Hfo Ham Hd Hx Hk.
    destruct (ev_fld G empty_env m le x OC._Object f ty v ch d Hfo Ham H) as (b & o & Hx' & Hl).
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->). cbn [Mem.loadv] in Hl.
    rewrite slot_cell in Hl by assumption. exact Hl.
  Qed.

  (* p->rawData.asF32[6 + i] (oPosX, oPosY, oPosZ), read, at a slot *)
  Lemma ev_pos : forall i le m x k v, 0 <= i < 3 ->
    eval_expr G empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tobj) (Tstruct OC._Object noattr))
          OC._rawData (Tunion OC.__764 noattr)) OC._asF32 (tarray tfloat 80))
         (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr i) tint) tint) (tptr tfloat)) tfloat) v ->
    le ! x = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT ->
    Mem.load Mfloat32 m pool (k * OW.OSZ + (160 + 4 * i)) = Some v.
  Proof.
    intros i le m x k v Hi H Hx Hk. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (lv_rawf _ _ _ _ _ _ _ Hl) as (b0 & o0 & vi & Hx' & -> & Ei & E3) end.
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->).
    apply ev_binop in Ei as (w1 & w2 & W1 & W2 & W3). apply ev_const in W1. apply ev_const in W2. subst w1 w2.
    assert (Eq : exists q, q = 6 + i) by eauto. destruct Eq as (q & Eq).
    assert (W4 : sem_binary_operation G Oadd (Vint (Int.repr 6)) tint (Vint (Int.repr i)) tint m
                 = Some (Vint (Int.repr q)))
      by (rewrite Eq; assert (i = 0 \/ i = 1 \/ i = 2) as [-> | [-> | ->]] by lia; reflexivity).
    cbn [typeof] in W3. rewrite W4 in W3. injection W3 as <-. cbn [typeof] in E3.
    rewrite Ptrofs.add_zero in E3.
    assert (E2 : sem_binary_operation G Oadd (Vptr pool (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr 136)))
                   (tarray tfloat 80) (Vint (Int.repr q)) tint m
                 = Some (Vptr pool (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr 136))
                                     (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr q)))))) by reflexivity.
    rewrite E2 in E3. injection E3 as <- <-. rewrite ofs4 in * by lia.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; kill_r.
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    cbn [Mem.loadv] in *. unfold OW.OSZ, OW.NSLOT in *.
    replace (k * 608 + (160 + 4 * i)) with (k * 608 + (136 + 4 * (6 + i))) by lia.
    match goal with Hl : Mem.load _ _ _ (Ptrofs.unsigned _) = _ |- _ => rename Hl into HL0 end.
    rewrite u3 in HL0 by (rewrite ?maxu; lia). exact HL0.
  Qed.

  Lemma op_ge_si : forall a b m, sem_binary_operation G Oge (Vint a) tshort (Vint b) tint m
                                 = Some (Val.of_bool (negb (Int.lt a b))).
  Proof. reflexivity. Qed.

  (* if (n >= 4) return 0; went on: n < 4 *)
  Lemma guard4 : forall le m x cv n,
    eval_expr G empty_env le m (Ebinop Oge (Etempvar x tshort) (Econst_int (Int.repr 4) tint) tint) cv ->
    bool_val cv tint m = Some false -> le ! x = Some (Vint n) -> Int.signed n < 4.
  Proof.
    intros le m x cv n Ec Eb Hx. apply ev_binop in Ec as (v1 & v2 & E1 & E2 & E3).
    apply ev_temp in E1. apply ev_const in E2. subst v2. rewrite Hx in E1. injection E1 as <-.
    cbn [typeof] in E3. rewrite op_ge_si in E3. injection E3 as <-. rewrite bool_of_bool in Eb.
    injection Eb as Eb. destruct (Int.lt n (Int.repr 4)) eqn:El; [ | discriminate Eb ].
    apply lt_true in El. change (Int.signed (Int.repr 4)) with 4 in El. exact El.
  Qed.

  (* t = sqrtf(...): memory unchanged (TRUST 4.1) *)
  Lemma call_sqrtf : forall le m tmp e t le' m' out,
    exec_stmt function_entry2 G empty_env le m
      (Scall (Some tmp) (Evar OC._sqrtf (Tfunction (tfloat :: nil) tfloat cc_default)) (e :: nil)) t le' m' out ->
    m' = m /\ out = Out_normal /\ exists v, le' = PTree.set tmp v le
      /\ exists x, eval_expr G empty_env le m e x /\ (typeof e = tfloat -> forall q r, x = Vsingle q -> v = Vsingle r -> sq_call G q r).
  Proof.
    intros le m tmp e t le' m' out H.
    apply call_inv in H as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    destruct (evf G m le OC._sqrtf _ vf Evf eq_refl) as (bf & Hs & ->).
    change OC._sqrtf with math_util._sqrtf in Hs.
    pose proof (MtxfBody.sqrtf_memid lp H12 Hsq bf fd m vargs t m' vres Hs Hff Hcall) as Em. subst m'.
    split; [ reflexivity | split; [ reflexivity | exists vres; split; [ reflexivity | ] ] ].
    cbn in Hcf. injection Hcf as <- <- <-. inv Eal.
    match goal with Hx : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hx end.
    eexists. split; [ eassumption | ]. intros Te q r -> ->.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => rewrite Te in Hc; cbn in Hc; injection Hc as <- end.
    exists bf, fd, t, m, m. auto.
  Qed.

  (* ---- 6. clear_object_collision(head of list i) ---- *)
  Definition Icl (i : nat) (le : temp_env) (m : mem) : Prop :=
    R m /\ le ! OC._a = Some (ObjLoop.head_v la i)
    /\ exists pre post, nth i rs [] = pre ++ post
       /\ le ! OC._sp4 = Some (ObjLoop.first_v pool la (Z.of_nat i * OW.NODESZ) post)
       /\ (forall km, In km pre -> mct m km).

  (* the cleared list's slots have empty (so contact) lists: Mario's disjunct
     no longer needs the ghost on them *)
  Lemma clear_ok : forall i m vargs t m' vr, (i < OW.NLIST)%nat -> R m -> vargs = [ObjLoop.head_v la i] ->
    eval_funcall function_entry2 G m (Internal OC.f_clear_object_collision) vargs t m' vr ->
    Rp (fun km => Pk km /\ ~ In km (nth i rs [])) m'.
  Proof.
    intros i m vargs t m' vr Hi HR -> Hev.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hb & Hx).
    cbn in Hb. injection Hb as <-.
    unfold OC.f_clear_object_collision in Hx; cbn [fn_body] in Hx.
    sx Hx E1. sx Hx E2.
    destruct (ev_hn _ _ _ _ E1) as (b & o & Ha & Hl). getnorm Ha.
    injection Ha as <- <-. cbn [Mem.loadv] in Hl. rewrite hd_cell, (R_head m i HR Hi) in Hl by exact Hi.
    injection Hl as <-.
    apply ev_cast in E2 as (w & Ew & Cw). apply ev_temp in Ew. getnorm Ew. injection Ew as <-.
    cbn [typeof] in Cw. apply cast_po in Cw. subst.
    refine (proj1 (while_keep G _ _ (Icl i) (Rp (fun km => Pk km /\ ~ In km (nth i rs []))) _ _ _ _ _ _ _ _ Hx)).
    2: { split; [ exact HR | split; [ lk | exists [], (nth i rs []); split; [ reflexivity | split; [ lk | intros km [] ] ] ] ]. }
    clear Hx. clear dependent m. clear dependent t.
    intros le m t le1 m1 out1 (HR & Ha & pre & post & Epp & Hs & Hpre) H.
    assert (Fin : post = [] -> Rp (fun km => Pk km /\ ~ In km (nth i rs [])) m).
    { intros ->. rewrite app_nil_r in Epp. destruct HR as (HP & Hr & Hm & Hf).
      split; [ exact HP | split; [ exact Hr | split; [ | exact Hf ] ] ].
      intros km Hkm Lg. destruct (in_dec Z.eq_dec km (nth i rs [])) as [Hin | Nin].
      - right. apply Hpre. rewrite <- Epp. exact Hin.
      - destruct (Hm km Hkm Lg) as [Hp | Hc]; [ left; split; assumption | right; exact Hc ]. }
    apply seq_inv in H. destruct H as [(t1 & le2 & m2 & t2 & H1 & H) | (H1 & Hn)].
    2: { apply if_inv in H1 as (cv & cb & Ec & Eb & H1). destruct cb; cbv iota in H1.
         - apply skip_inv in H1 as (_ & _ & E). exfalso. exact (Hn E).
         - apply break_inv in H1 as (-> & -> & ->). left. split; [ reflexivity | apply Fin ].
           destruct post as [| k post]; [ reflexivity | exfalso ].
           apply ev_binop in Ec as (v1 & v2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_temp in E2.
           rewrite Hs in E1. rewrite Ha in E2. injection E1 as <-. injection E2 as <-.
           cbn [typeof ObjLoop.first_v] in E3. unfold ObjLoop.head_v, OW.slot_v in E3.
           apply cmp_diff_o in E3; [ | exact (not_eq_sym pool_la) ].
           subst cv. cbn in Eb. discriminate Eb. }
    apply if_inv in H1 as (cv & cb & Ec & Eb & H1).
    destruct post as [| k post].
    { exfalso. apply ev_binop in Ec as (v1 & v2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_temp in E2.
      rewrite Hs in E1. rewrite Ha in E2. injection E1 as <-. injection E2 as <-. cbn [typeof ObjLoop.first_v] in E3.
      unfold ObjLoop.head_v in E3. apply cmp_self_o in E3. subst cv. cbn in Eb. injection Eb as <-.
      cbv iota in H1. apply break_inv in H1 as (_ & _ & E). discriminate E. }
    destruct cb; cbv iota in H1; [ | apply break_inv in H1 as (_ & _ & E); discriminate E ].
    apply skip_inv in H1 as (-> & -> & _).
    assert (Hin : In k (nth i rs [])) by (rewrite Epp; apply in_or_app; right; left; reflexivity).
    pose proof (R_range m k HR (in_nth_concat _ _ _ Hin)) as Hk.
    cbn [ObjLoop.first_v] in Hs.
    assert (ND : NoDup (pre ++ k :: post)) by (rewrite <- Epp; exact (nodup_nth rs i (R_nodup m HR))).
    assert (Nk : forall km, In km pre -> km <> k)
      by (intros km H1 ->; exact (NoDup_remove_2 _ _ _ ND (in_or_app _ _ _ (or_introl H1)))).
    assert (Hrng : forall km, In km (pre ++ [k]) -> 0 <= km < OW.NSLOT).
    { intros km H1. apply (R_range m km HR). apply (in_nth_concat _ i). rewrite Epp.
      apply in_app_or in H1 as [H1 | [<- | []]]; apply in_or_app; [ left; exact H1 | right; left; reflexivity ]. }
    (* numCollidedObjs = 0 *)
    fl H. apply seq_inv in H. destruct H as [(t3 & le3 & m3 & t4 & A & H) | (A & Hn)];
      [ | exfalso; apply assign_inv in A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A); exact (Hn A) ].
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 118 Mint16signed k A fo_ncoll (eq_refl : access_mode tshort = By_value Mint16signed) ltac:(lia) Hs Hk)
      as (v2 & v & Ev & Hc & St & -> & _).
    apply ev_const in Ev. subst v2. cbn [typeof] in Hc. rewrite cast_i_s in Hc. injection Hc as <-.
    assert (R3 : R m3).
    { refine (cstore m m3 k 118 Mint16signed _ HR Hk cc_n (ltac:(intro; exfalso; lia)) _ St (mk_z m m3 k _ St Hk ltac:(vm_compute; reflexivity))).
      apply cv_n; [ apply sext16_idem | change (Int.signed (Int.sign_ext 16 (Int.repr 0))) with 0; lia | ].
      intros _ i0 Hi0. change (Int.signed (Int.sign_ext 16 (Int.repr 0))) with 0 in Hi0. lia. }
    assert (M3 : forall km, In km (pre ++ [k]) -> mct m3 km).
    { intros km H1. pose proof (Hrng km H1) as Hr1. apply in_app_or in H1 as [H1 | [<- | []]].
      - exact (mct_keep m m3 k 118 Mint16signed _ km St cc_n Hk Hr1 (or_introl (not_eq_sym (Nk km H1))) (Hpre km H1)).
      - exact (mct_zero m m3 k _ St ltac:(vm_compute; reflexivity)). }
    clear St HR A Hpre.
    (* collidedObjInteractTypes = 0 *)
    fl H. apply seq_inv in H. destruct H as [(t5 & le5 & m5 & t6 & A & H) | (A & Hn)];
      [ | exfalso; apply assign_inv in A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A); exact (Hn A) ].
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 112 Mint32 k A fo_types (eq_refl : access_mode tuint = By_value Mint32) ltac:(lia) Hs Hk)
      as (v2 & v & Ev & Hc & St & -> & _).
    apply ev_const in Ev. subst v2. cbn [typeof] in Hc.
    destruct (cast_vint _ _ _ _ _ Hc ltac:(cbn; auto) ltac:(cbn; auto)) as (xt & ->).
    assert (R5 : R m5) by exact (cstore m3 m5 k 112 Mint32 _ R3 Hk cc_t (ltac:(intro; exfalso; lia)) (cv_int m3 k 112 xt ltac:(auto)) St
                                   (mk_o m3 m5 k 112 Mint32 _ St cc_t Hk (or_introl eq_refl))).
    assert (M5 : forall km, In km (pre ++ [k]) -> mct m5 km)
      by (intros km H1; exact (mct_keep m3 m5 k 112 Mint32 _ km St cc_t Hk (Hrng km H1) (or_intror (or_introl eq_refl)) (M3 km H1))).
    clear St R3 M3 A Hc.
    (* the timer: if (t'2 > 0) t'3 = timer, timer = t'3 - 1 *)
    sx H E5. fl H. apply seq_inv in H. destruct H as [(t7 & le7 & m7 & t8 & B & H) | (B & Hn)].
    2: { exfalso. apply if_inv in B as (? & cb & _ & _ & B). destruct cb; cbv iota in B.
         - apply seq_inv in B as [(? & ? & ? & ? & B1 & B2) | (B1 & Hn1)].
           + apply assign_inv in B2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B2). exact (Hn B2).
           + apply set_inv in B1 as (_ & _ & _ & _ & B1). exact (Hn1 B1).
         - apply skip_inv in B as (_ & _ & E). exact (Hn E). }
    assert (K7 : le7 ! OC._sp4 = Some (OW.slot_v pool k) /\ le7 ! OC._a = Some (ObjLoop.head_v la i)).
    { rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ B OC._sp4 ltac:(vm_compute; reflexivity)).
      rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ B OC._a ltac:(vm_compute; reflexivity)).
      split; lk. }
    assert (R7 : R m7 /\ forall km, In km (pre ++ [k]) -> mct m7 km).
    { apply if_inv in B as (? & cb & _ & _ & B). destruct cb; cbv iota in B.
      - apply seq_inv in B as [(? & ? & ? & ? & B1 & B2) | (B1 & Hn1)];
          [ | apply set_inv in B1 as (_ & _ & _ & _ & B1); exfalso; exact (Hn1 B1) ].
        apply set_inv in B1 as (? & _ & -> & -> & _).
        destruct (asg_raw _ _ _ _ _ _ _ _ _ 5 _ k B2 ufo_s32 ltac:(cbn; auto) ltac:(lia) ltac:(lk) Hk)
          as (v2 & v & Ev & Hc & St & _ & _).
        apply ev_binop in Ev as (? & ? & _ & _ & E3). cbn [typeof] in E3, Hc.
        destruct (binop_vint _ _ _ _ _ _ _ _ E3 ltac:(cbn; auto) ltac:(cbn; auto) ltac:(cbn; auto)) as (y5 & ->).
        apply cast_tint_id in Hc. subst v.
        split; [ exact (cstore m5 m7 k 156 Mint32 _ R5 Hk cc_5 (ltac:(intro; exfalso; lia)) (cv_int m5 k 156 y5 ltac:(auto)) St
                          (mk_o m5 m7 k 156 Mint32 _ St cc_5 Hk (or_intror (or_introl eq_refl)))) | ].
        intros km H1.
        exact (mct_keep m5 m7 k 156 Mint32 _ km St cc_5 Hk (Hrng km H1) (or_intror (or_intror (or_introl eq_refl))) (M5 km H1)).
      - apply skip_inv in B as (-> & _ & _). exact (conj R5 M5). }
    clear B R5 M5. destruct R7 as (R7 & M7). destruct K7 as (Hs7 & Ha7).
    (* the cursor: sp4 = sp4->header.next *)
    sx H E6. apply set_inv in H as (? & E7 & -> & -> & ->).
    destruct (ev_hn _ _ _ _ E6) as (b & o & Hb & Hl). rewrite Hs7 in Hb. injection Hb as <- <-.
    cbn [Mem.loadv] in Hl. rewrite slot_nx in Hl by exact Hk.
    rewrite (R_next m7 i pre k post R7 Hi Epp) in Hl. injection Hl as <-.
    apply ev_cast in E7 as (w & Ew & Cw). apply ev_temp in Ew. getnorm Ew. injection Ew as <-.
    cbn [typeof] in Cw. apply cast_po in Cw. subst.
    right. split; [ reflexivity | ].
    split; [ exact R7 | split; [ lk | ] ].
    exists (pre ++ [k]), post. split; [ rewrite Epp, <- app_assoc; reflexivity | split; [ lk | exact M7 ] ].
  Qed.

  (* ---- 7. detect_object_hitbox_overlap(a, b), two distinct listed objects ---- *)
  Lemma cv_partner : forall m k j off, R m -> In k (concat rs) -> In j (concat rs) -> j <> k -> 120 <= off < 136 ->
    obj_contact m pool (k * OW.OSZ) pool (j * OW.OSZ) ->
    CollKeep.coll_val lp pool gmo m k off (OW.slot_v pool j).
  Proof.
    intros m k j off HR Hk Hj Ne Ho Ct.
    apply cv_ptr; [ exact Ho | exact (R_range m j HR Hj) | intros Hma; exact (partner_kl m k j HR Hk Hj Ne Ct Hma) ].
  Qed.

  (* n++ after collidedObjs[n] = j *)
  Lemma cv_inc : forall m k j n, R m -> In k (concat rs) -> In j (concat rs) -> j <> k ->
    0 <= Int.signed n < 4 -> obj_contact m pool (k * OW.OSZ) pool (j * OW.OSZ) ->
    Mem.load Mint16signed m pool (k * OW.OSZ + 118) = Some (Vint n) ->
    Mem.load Mint32 m pool (k * OW.OSZ + (120 + 4 * Int.signed n)) = Some (OW.slot_v pool j) ->
    CollKeep.coll_val lp pool gmo m k 118 (Vint (Int.sign_ext 16 (Int.add n (Int.repr 1)))).
  Proof.
    intros m k j n HR Hk Hj Ne Hn Ct Ln Lc.
    assert (Es : Int.signed (Int.sign_ext 16 (Int.add n (Int.repr 1))) = Int.signed n + 1) by (apply sx_add1; lia).
    apply cv_n; [ apply sext16_idem | lia | ].
    intros Hma i Hi. rewrite Es in Hi.
    destruct (Z.eq_dec i (Int.signed n)) as [-> | Ne'].
    - right. exists j. split; [ exact (R_range m j HR Hj) | ].
      destruct (partner_kl m k j HR Hk Hj Ne Ct Hma) as (Nj & Kj & Nc). split; [ exact Nj | split; [ exact Kj | split; [ exact Nc | ] ] ].
      replace (k * OW.OSZ + 120 + 4 * Int.signed n) with (k * OW.OSZ + (120 + 4 * Int.signed n)) by lia. exact Lc.
    - left. exists n. split; [ exact Ln | lia ].
  Qed.

  Lemma ld_same_ptr : forall m m2 z j, Mem.store Mint32 m pool z (OW.slot_v pool j) = Some m2 ->
    Mem.load Mint32 m2 pool z = Some (OW.slot_v pool j).
  Proof. intros m m2 z j St. rewrite (Mem.load_store_same _ _ _ _ _ _ St). reflexivity. Qed.

  Ltac ccs := first [ exact cc_n | exact cc_t | exact cc_5 | exact cc_66 | (apply cc_c; lia)
                    | (left; congruence) | (right; lia) ].

  Lemma hit_ok : forall m ka kb t m' vr, R m -> on_coll rs ka -> on_coll rs kb -> ka <> kb ->
    eval_funcall function_entry2 G m (Internal OC.f_detect_object_hitbox_overlap)
      [OW.slot_v pool ka; OW.slot_v pool kb] t m' vr -> R m'.
  Proof.
    intros m ka kb t m' vr HR Ca Cb Nab Hev. pose proof (on_coll_c rs ka Ca) as Ha. pose proof (on_coll_c rs kb Cb) as Hb.
    pose proof (R_range m ka HR Ha) as Hka. pose proof (R_range m kb HR Hb) as Hkb.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_detect_object_hitbox_overlap in H; cbn [fn_body] in H.
    (* the two bottoms: sp3C = a.posY - a.hitboxDownOffset, sp38 = b's *)
    sx H Y1. sx H D1. sx H S1. sx H Y2. sx H D2. sx H S2.
    pose proof (ev_pos 1 _ _ _ _ _ ltac:(lia) Y1 ltac:(lk) Hka) as LY1.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ D1 fo_down eq_refl ltac:(unfold HITBOX_DOWN_OFF; lia) ltac:(lk) Hka) as LD1.
    pose proof (ev_pos 1 _ _ _ _ _ ltac:(lia) Y2 ltac:(lk) Hkb) as LY2.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ D2 fo_down eq_refl ltac:(unfold HITBOX_DOWN_OFF; lia) ltac:(lk) Hkb) as LD2.
    clear Y1 D1 Y2 D2.
    apply ev_binop in S1 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (sub_ff _ _ _ _ _ W3) as (y1 & d1 & -> & -> & ->). clear W3.
    apply ev_binop in S2 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (sub_ff _ _ _ _ _ W3) as (y2 & d2 & -> & -> & ->). clear W3.
    (* dx, dz, the radii's sum *)
    sx H EX1. sx H EX2. sx H S1. sx_ H. sx H EZ1. sx H EZ2. sx H S2. sx H D1. sx H D2. sx H S3.
    pose proof (ev_pos 0 _ _ _ _ _ ltac:(lia) EX1 ltac:(lk) Hka) as LX1. pose proof (ev_pos 0 _ _ _ _ _ ltac:(lia) EX2 ltac:(lk) Hkb) as LX2.
    pose proof (ev_pos 2 _ _ _ _ _ ltac:(lia) EZ1 ltac:(lk) Hka) as LZ1. pose proof (ev_pos 2 _ _ _ _ _ ltac:(lia) EZ2 ltac:(lk) Hkb) as LZ2.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ D1 fo_rad eq_refl ltac:(lia) ltac:(lk) Hka) as LR1.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ D2 fo_rad eq_refl ltac:(lia) ltac:(lk) Hkb) as LR2.
    clear EX1 EX2 EZ1 EZ2 D1 D2.
    apply ev_binop in S1 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (sub_ff _ _ _ _ _ W3) as (px1 & px2 & -> & -> & ->). clear W3.
    apply ev_binop in S2 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (sub_ff _ _ _ _ _ W3) as (pz1 & pz2 & -> & -> & ->). clear W3.
    apply ev_binop in S3 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (add_ff _ _ _ _ _ W3) as (hr1 & hr2 & -> & -> & ->). clear W3.
    fl H. apply seq_inv in H. destruct H as [(? & ? & ? & ? & Q & H) | (Q & Hn)];
      apply call_sqrtf in Q as (-> & Eo & dv & -> & xv & Ea & Sq); [ | exfalso; exact (Hn Eo) ].
    specialize (Sq eq_refl).
    apply ev_binop in Ea as (w1 & w2 & W1 & W2 & W3). cbn [typeof] in W3.
    apply ev_binop in W1 as (u1 & u2 & U1 & U2 & U3). apply ev_temp in U1. apply ev_temp in U2.
    getnorm U1. getnorm U2. injection U1 as <-. injection U2 as <-. cbn [typeof] in U3. apply mul_ff in U3. subst w1.
    apply ev_binop in W2 as (u1 & u2 & U1 & U2 & U3). apply ev_temp in U1. apply ev_temp in U2.
    getnorm U1. getnorm U2. injection U1 as <-. injection U2 as <-. cbn [typeof] in U3. apply mul_ff in U3. subst w2.
    destruct (add_ff _ _ _ _ _ W3) as (qq1 & qq2 & Q1 & Q2 & ->). injection Q1 as <-. injection Q2 as <-. clear W3.
    sx H Ed. apply ev_temp in Ed. getnorm Ed. injection Ed as <-.
    match type of H with exec_stmt _ _ _ ?le0 _ (Ssequence ?S _) _ _ _ _ =>
      assert (Hbig : forall t1 le1 m1 out1, exec_stmt function_entry2 G empty_env le0 m S t1 le1 m1 out1 -> R m1) end.
    2: { fl H. apply seq_inv in H. destruct H as [(? & ? & m1 & ? & B & H) | (B & Hn)].
         - pose proof (Hbig _ _ _ _ B) as R1. apply ret_inv in H as (-> & _). exact R1.
         - exact (Hbig _ _ _ _ B). }
    intros t1 le1 mF out1 B. clear H.
    apply if_inv in B as (? & cb & Er & Eb & B). destruct cb; cbv iota in B;
      [ | apply skip_inv in B as (-> & _ & _); exact HR ].
    assert (Rd : round1 G m pool (ka * OW.OSZ) (kb * OW.OSZ)).
    { apply ev_binop in Er as (u1 & u2 & U1 & U2 & U3). apply ev_temp in U1. apply ev_temp in U2.
      getnorm U1. getnorm U2. injection U1 as <-. injection U2 as <-. cbn [typeof] in U3, Eb.
      destruct (gt_ff_l _ _ _ _ _ _ U3 Eb) as (d & -> & Cd).
      exists px1, pz1, hr1, px2, pz2, hr2, d.
      split; [ exact (conj LX1 (conj LZ1 LR1)) | split; [ exact (conj LX2 (conj LZ2 LR2)) | split; [ exact (Sq _ _ eq_refl eq_refl) | exact Cd ] ] ]. }
    clear Er Eb Sq LX1 LX2 LZ1 LZ2 LR1 LR2.
    (* the two tops: sp20 = a.hitboxHeight + sp3C, sp1C = b's *)
    sx B H1e. sx B T1. sx B H2e. sx B T2.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ H1e fo_height eq_refl ltac:(unfold HITBOX_H_OFF; lia) ltac:(lk) Hka) as LH1.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ H2e fo_height eq_refl ltac:(unfold HITBOX_H_OFF; lia) ltac:(lk) Hkb) as LH2.
    clear H1e H2e.
    apply ev_binop in T1 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (add_ff _ _ _ _ _ W3) as (h1 & s1 & -> & Es & ->). injection Es as <-. clear W3.
    apply ev_binop in T2 as (w1 & w2 & W1 & W2 & W3). apply ev_temp in W1. apply ev_temp in W2.
    getnorm W1. getnorm W2. injection W1 as <-. injection W2 as <-. cbn [typeof] in W3.
    destruct (add_ff _ _ _ _ _ W3) as (h2 & s2 & -> & Es & ->). injection Es as <-. clear W3.
    sif B Ec1 Eb1; try assumption.
    sif B Ec2 Eb2; try assumption.
    (* went on: the two height tests failed -- the objects are in contact *)
    assert (Ct : obj_touch G m pool (ka * OW.OSZ) (kb * OW.OSZ)).
    { split; [ | left; exact Rd ]. apply ev_binop in Ec1 as (u1 & u2 & U1 & U2 & U3). apply ev_temp in U1. apply ev_temp in U2.
      getnorm U1. getnorm U2. injection U1 as <-. injection U2 as <-. cbn [typeof] in U3, Eb1.
      apply gt_ff in U3. rewrite U3, bool_of_bool in Eb1. injection Eb1 as G1.
      apply ev_binop in Ec2 as (u1 & u2 & U1 & U2 & U4). apply ev_temp in U1. apply ev_temp in U2.
      getnorm U1. getnorm U2. injection U1 as <-. injection U2 as <-. cbn [typeof] in U4, Eb2.
      apply lt_ff in U4. rewrite U4, bool_of_bool in Eb2. injection Eb2 as G2.
      exists y1, d1, h1, y2, d2, h2.
      split; [ exact (conj LY1 (conj LD1 LH1)) | split; [ exact (conj LY2 (conj LD2 LH2)) | split; [ exact G1 | ] ] ].
      rewrite <- G2. exact (Float32.cmp_swap Clt _ _). }
    clear LY1 LD1 LH1 LY2 LD2 LH2.
    sx B E11. sif B Ec3 Eb3; try assumption.
    sx B E10. sif B Ec4 Eb4; try assumption.
    (* the two counts, below 4 *)
    destruct (R_ncoll m ka HR Ha) as (na & Lna & Rna).
    destruct (R_ncoll m kb HR Hb) as (nb & Lnb & Rnb).
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ E11 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hka) as L.
    rewrite Lna in L. injection L as <-.
    pose proof (ev_slot _ _ _ _ _ _ _ _ _ E10 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hkb) as L.
    rewrite Lnb in L. injection L as <-.
    pose proof (guard4 _ _ _ _ _ Ec3 Eb3 ltac:(lk)) as Hna.
    pose proof (guard4 _ _ _ _ _ Ec4 Eb4 ltac:(lk)) as Hnb.
    clear Ec1 Eb1 Ec2 Eb2 Ec3 Eb3 Ec4 Eb4 E11 E10.
    (* a->collidedObjs[a->numCollidedObjs] = b *)
    sx B E9. pose proof (ev_slot _ _ _ _ _ _ _ _ _ E9 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hka) as L.
    rewrite Lna in L. injection L as <-. clear E9.
    sa B A1 m1.
    destruct (asg_coll _ _ _ _ _ _ _ _ _ ka na (OW.slot_v pool kb) A1 ltac:(lk) Hka ltac:(lk) ltac:(lk) ltac:(lia))
      as (St1 & -> & _).
    pose proof (cstore m m1 ka (120 + 4 * Int.signed na) Mint32 _ HR Hka (cc_c (Int.signed na) ltac:(lia)) (ltac:(intro; exfalso; lia))
                  (cv_partner m ka kb (120 + 4 * Int.signed na) HR Ha Hb (not_eq_sym Nab) ltac:(lia) (proj1 Ct)) St1
                  (mk_e m m1 ka na _ St1 Hka ltac:(lia) Lna)) as R1.
    pose proof (oc_store _ _ _ _ _ _ ka kb St1 (cc_c (Int.signed na) ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) Ct) as Ct1.
    (* b->collidedObjs[b->numCollidedObjs] = a *)
    assert (Lnb1 : Mem.load Mint16signed m1 pool (kb * OW.OSZ + 118) = Some (Vint nb))
      by (rewrite (cload _ _ _ _ _ _ _ _ _ St1) by ccs; exact Lnb).
    sx B E8. pose proof (ev_slot _ _ _ _ _ _ _ _ _ E8 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hkb) as L.
    rewrite Lnb1 in L. injection L as <-. clear E8.
    sa B A2 m2.
    destruct (asg_coll _ _ _ _ _ _ _ _ _ kb nb (OW.slot_v pool ka) A2 ltac:(lk) Hkb ltac:(lk) ltac:(lk) ltac:(lia))
      as (St2 & -> & _).
    pose proof (cstore m1 m2 kb (120 + 4 * Int.signed nb) Mint32 _ R1 Hkb (cc_c (Int.signed nb) ltac:(lia)) (ltac:(intro; exfalso; lia))
                  (cv_partner m1 kb ka (120 + 4 * Int.signed nb) R1 Hb Ha Nab ltac:(lia) (proj1 (obj_touch_sym _ _ _ _ _ Ct1))) St2
                  (mk_e m1 m2 kb nb _ St2 Hkb ltac:(lia) Lnb1)) as R2.
    pose proof (oc_store _ _ _ _ _ _ ka kb St2 (cc_c (Int.signed nb) ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) Ct1) as Ct2.
    (* the two type ORs *)
    sx_ B. sx_ B. sa B A3 m3.
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 112 Mint32 ka A3 fo_types (eq_refl : access_mode tuint = By_value Mint32) ltac:(lia) ltac:(lk) Hka)
      as (v2 & v & Ev & Hc & St3 & -> & _).
    apply ev_binop in Ev as (? & ? & _ & _ & E3). cbn [typeof] in E3, Hc.
    destruct (binop_vint _ _ _ _ _ _ _ _ E3 ltac:(cbn; auto) ltac:(cbn; auto) ltac:(cbn; auto)) as (z3 & ->).
    destruct (cast_vint _ _ _ _ _ Hc ltac:(cbn; auto) ltac:(cbn; auto)) as (y3 & ->).
    pose proof (cstore m2 m3 ka 112 Mint32 _ R2 Hka cc_t (ltac:(intro; exfalso; lia)) (cv_int m2 ka 112 y3 ltac:(auto)) St3
                  (mk_o m2 m3 ka 112 Mint32 _ St3 cc_t Hka (or_introl eq_refl))) as R3.
    pose proof (oc_store _ _ _ _ _ _ ka kb St3 cc_t ltac:(lia) ltac:(lia) ltac:(lia) Ct2) as Ct3.
    clear E3 Hc.
    sx_ B. sx_ B. sa B A4 m4.
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 112 Mint32 kb A4 fo_types (eq_refl : access_mode tuint = By_value Mint32) ltac:(lia) ltac:(lk) Hkb)
      as (v2' & v' & Ev & Hc & St4 & -> & _).
    apply ev_binop in Ev as (? & ? & _ & _ & E3). cbn [typeof] in E3, Hc.
    destruct (binop_vint _ _ _ _ _ _ _ _ E3 ltac:(cbn; auto) ltac:(cbn; auto) ltac:(cbn; auto)) as (z4 & ->).
    destruct (cast_vint _ _ _ _ _ Hc ltac:(cbn; auto) ltac:(cbn; auto)) as (y4 & ->).
    pose proof (cstore m3 m4 kb 112 Mint32 _ R3 Hkb cc_t (ltac:(intro; exfalso; lia)) (cv_int m3 kb 112 y4 ltac:(auto)) St4
                  (mk_o m3 m4 kb 112 Mint32 _ St4 cc_t Hkb (or_introl eq_refl))) as R4.
    pose proof (oc_store _ _ _ _ _ _ ka kb St4 cc_t ltac:(lia) ltac:(lia) ltac:(lia) Ct3) as Ct4.
    clear E3 Hc.
    (* a->numCollidedObjs++ *)
    assert (L4 : Mem.load Mint16signed m4 pool (ka * OW.OSZ + 118) = Some (Vint na)).
    { rewrite (cload _ _ _ _ _ _ _ _ _ St4), (cload _ _ _ _ _ _ _ _ _ St3), (cload _ _ _ _ _ _ _ _ _ St2),
        (cload _ _ _ _ _ _ _ _ _ St1) by ccs. exact Lna. }
    assert (C4 : Mem.load Mint32 m4 pool (ka * OW.OSZ + (120 + 4 * Int.signed na)) = Some (OW.slot_v pool kb)).
    { rewrite (cload _ _ _ _ _ _ _ _ _ St4), (cload _ _ _ _ _ _ _ _ _ St3), (cload _ _ _ _ _ _ _ _ _ St2) by ccs.
      exact (ld_same_ptr _ _ _ _ St1). }
    sx B E3. pose proof (ev_slot _ _ _ _ _ _ _ _ _ E3 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hka) as L.
    rewrite L4 in L. injection L as <-. clear E3.
    sa B A5 m5.
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 118 Mint16signed ka A5 fo_ncoll (eq_refl : access_mode tshort = By_value Mint16signed) ltac:(lia) ltac:(lk) Hka)
      as (v5 & v5' & Ev & Hc & St5 & -> & _).
    apply ev_binop in Ev as (w1 & w2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_const in E2. subst w2.
    getnorm E1. injection E1 as <-. cbn [typeof] in E3, Hc. rewrite op_add_s in E3. injection E3 as <-.
    rewrite cast_i_s in Hc. injection Hc as <-.
    pose proof (cstore m4 m5 ka 118 Mint16signed _ R4 Hka cc_n (ltac:(intro; exfalso; lia))
                  (cv_inc m4 ka kb na R4 Ha Hb (not_eq_sym Nab) ltac:(lia) (proj1 Ct4) L4 C4) St5
                  (mk_inc m4 m5 ka _ na kb St5 Hka (conj Hkb Cb) L4 ltac:(rewrite sext16_idem; apply sx_add1; lia) ltac:(lia) C4 Ct4))
      as R5.
    pose proof (oc_store _ _ _ _ _ _ ka kb St5 cc_n ltac:(lia) ltac:(lia) ltac:(lia) Ct4) as Ct5.
    (* b->numCollidedObjs++ *)
    assert (L5 : Mem.load Mint16signed m5 pool (kb * OW.OSZ + 118) = Some (Vint nb)).
    { rewrite (cload _ _ _ _ _ _ _ _ _ St5), (cload _ _ _ _ _ _ _ _ _ St4), (cload _ _ _ _ _ _ _ _ _ St3),
        (cload _ _ _ _ _ _ _ _ _ St2), (cload _ _ _ _ _ _ _ _ _ St1) by ccs. exact Lnb. }
    assert (C5 : Mem.load Mint32 m5 pool (kb * OW.OSZ + (120 + 4 * Int.signed nb)) = Some (OW.slot_v pool ka)).
    { rewrite (cload _ _ _ _ _ _ _ _ _ St5), (cload _ _ _ _ _ _ _ _ _ St4), (cload _ _ _ _ _ _ _ _ _ St3) by ccs.
      exact (ld_same_ptr _ _ _ _ St2). }
    sx B E2. pose proof (ev_slot _ _ _ _ _ _ _ _ _ E2 fo_ncoll eq_refl ltac:(lia) ltac:(lk) Hkb) as L.
    rewrite L5 in L. injection L as <-. clear E2.
    sa B A6 m6.
    destruct (asg_fld _ _ _ _ _ _ _ _ _ _ 118 Mint16signed kb A6 fo_ncoll (eq_refl : access_mode tshort = By_value Mint16signed) ltac:(lia) ltac:(lk) Hkb)
      as (v6 & v6' & Ev & Hc & St6 & -> & _).
    apply ev_binop in Ev as (w1 & w2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_const in E2. subst w2.
    getnorm E1. injection E1 as <-. cbn [typeof] in E3, Hc. rewrite op_add_s in E3. injection E3 as <-.
    rewrite cast_i_s in Hc. injection Hc as <-.
    pose proof (cstore m5 m6 kb 118 Mint16signed _ R5 Hkb cc_n (ltac:(intro; exfalso; lia))
                  (cv_inc m5 kb ka nb R5 Hb Ha Nab ltac:(lia) (proj1 (obj_touch_sym _ _ _ _ _ Ct5)) L5 C5) St6
                  (mk_inc m5 m6 kb _ nb ka St6 Hkb (conj Hka Ca) L5 ltac:(rewrite sext16_idem; apply sx_add1; lia) ltac:(lia) C5
                     (obj_touch_sym _ _ _ _ _ Ct5)))
      as R6.
    apply ret_inv in B as (-> & _). exact R6.
  Qed.

  (* ---- 8. detect_object_hurtbox_overlap(a, b): b->rawData[66] |= 2 / &= ~2 ---- *)
  Lemma ev_r66 : forall le m k v, eval_expr G empty_env le m (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar OC._b tobj) (Tstruct OC._Object noattr))
            OC._rawData (Tunion OC.__764 noattr)) OC._asU32 (tarray tuint 80)) (Econst_int (Int.repr 66) tint)
            (tptr tuint)) tuint) v ->
    le ! OC._b = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m pool (k * OW.OSZ + 400) = Some v.
  Proof.
    intros le m k v H Hx Hk. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (lv_rawk _ _ _ _ _ _ _ _ _ ufo_u32 Hl) as (b0 & o0 & Hx' & -> & E3) end.
    destruct (slot_eq _ _ _ _ _ Hx Hx') as (-> & ->).
    destruct (raw_k _ _ _ 66 _ _ _ Hk ltac:(lia) ltac:(cbn; auto) E3) as (-> & Eo).
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; kill_r.
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    cbn [Mem.loadv] in *. match goal with Hl : Mem.load _ _ _ (Ptrofs.unsigned _) = _ |- _ => rewrite Eo in Hl; exact Hl end.
  Qed.
  Lemma bit66 : forall m x z op e2 v2, eval_expr G empty_env z m e2 v2 -> 
    (op, e2) = (Oor, Econst_int (Int.repr 2) tint) \/ (op, e2) = (Oand, Eunop Onotint (Econst_int (Int.repr 2) tint) tint) ->
    forall w, sem_binary_operation G op (Vint x) tuint v2 tint m = Some w -> exists y, w = Vint y /\ b66 x y.
  Proof.
    intros m x z op e2 v2 E [Q | Q] w S; injection Q as -> ->.
    - apply ev_const in E. subst v2. cbn in S. injection S as <-. eexists. split; [ reflexivity | ]. unfold b66.
      apply Int.same_bits_eq. intros i Hi. rewrite !Int.bits_and, Int.bits_or, Int.bits_not by exact Hi.
      destruct (Int.testbit x i), (Int.testbit (Int.repr 2) i); reflexivity.
    - inv E; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
      match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_const in K; subst end.
      match goal with K : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
      cbn in S. injection S as <-. eexists. split; [ reflexivity | ]. unfold b66. rewrite Int.and_assoc, Int.and_idem. reflexivity.
  Qed.
  Lemma r66 : forall le m c x op e2 t le' m' out k, exec_stmt function_entry2 G empty_env le m
      (Sifthenelse c (Ssequence (Sset x (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar OC._b tobj) (Tstruct OC._Object noattr))
            OC._rawData (Tunion OC.__764 noattr)) OC._asU32 (tarray tuint 80)) (Econst_int (Int.repr 66) tint)
            (tptr tuint)) tuint))
        (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar OC._b tobj) (Tstruct OC._Object noattr))
            OC._rawData (Tunion OC.__764 noattr)) OC._asU32 (tarray tuint 80)) (Econst_int (Int.repr 66) tint)
            (tptr tuint)) tuint)
          (Ebinop op (Etempvar x tuint) e2 tuint))) Sskip) t le' m' out ->
    R m -> le ! OC._b = Some (OW.slot_v pool k) -> 0 <= k < OW.NSLOT -> x <> OC._b ->
    (op, e2) = (Oor, Econst_int (Int.repr 2) tint) \/ (op, e2) = (Oand, Eunop Onotint (Econst_int (Int.repr 2) tint) tint) ->
    R m' /\ out = Out_normal /\ (le' = le \/ exists v, le' = PTree.set x v le).
  Proof.
    intros le m c x op e2 t le' m' out k H HR Hb Hk Nx Hoe.
    assert (Hop : In op [Oor; Oand]) by (destruct Hoe as [Q | Q]; injection Q as -> _; cbn; auto).
    assert (Ht : typeof e2 = tint) by (destruct Hoe as [Q | Q]; injection Q as _ ->; reflexivity).
    apply ifas_inv in H as (-> & [(-> & ->) | (v & t2 & Ea & A)]).
    - auto.
    - pose proof (ev_r66 le m k v Ea Hb Hk) as L66. destruct (asg_raw _ _ _ _ _ _ _ _ _ 66 _ k A ufo_u32 ltac:(cbn; auto) ltac:(lia) ltac:(rewrite PTree.gso by exact (not_eq_sym Nx); exact Hb) Hk)
        as (v2 & v' & Ev & Hc & St & -> & _).
      apply ev_binop in Ev as (u1 & u2 & E1 & E2 & E3). cbn [typeof] in E3, Hc. rewrite Ht in E3. apply ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
      destruct (binop_vint _ _ _ _ _ _ _ _ E3 ltac:(destruct Hop as [<- | [<- | []]]; cbn; auto) ltac:(cbn; auto) ltac:(cbn; auto)) as (z66 & ->).
      assert (Ec : v' = Vint z66) by (cbn in Hc; injection Hc as <-; reflexivity). subst v'.
      assert (W : forall y, Mem.load Mint32 m pool (k * OW.OSZ + 400) = Some (Vint y) -> exists y', Vint z66 = Vint y' /\ b66 y y')
        by (intros y Ly; rewrite L66 in Ly; injection Ly as ->; exact (bit66 m y _ op e2 u2 E2 Hoe _ E3)).
      split; [ exact (cstore m m' k 400 Mint32 _ HR Hk cc_66 (fun _ => W) (cv_int m k 400 z66 ltac:(auto)) St
                        (mk_o m m' k 400 Mint32 _ St cc_66 Hk (or_intror (or_intror (or_introl eq_refl))))) | ].
      split; [ reflexivity | right; exists v; reflexivity ].
  Qed.

  Lemma hurt_ok : forall m ka kb t m' vr, R m -> In ka (concat rs) -> In kb (concat rs) ->
    eval_funcall function_entry2 G m (Internal OC.f_detect_object_hurtbox_overlap)
      [OW.slot_v pool ka; OW.slot_v pool kb] t m' vr -> R m'.
  Proof.
    intros m ka kb t m' vr HR Ha Hb Hev.
    pose proof (R_range m kb HR Hb) as Hkb.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_detect_object_hurtbox_overlap in H; cbn [fn_body] in H.
    do 16 sx_ H.
    fl H. apply seq_inv in H. destruct H as [(? & ? & ? & ? & Q & H) | (Q & Hn)];
      apply call_sqrtf in Q as (-> & Eo & ? & -> & _); [ | exfalso; exact (Hn Eo) ].
    sx_ H. sx_ H.
    fl H. apply seq_inv in H. destruct H as [(? & le1 & m1 & ? & B & H) | (B & Hn)].
    2: { exfalso. apply ifas_inv in B as (E & _). exact (Hn E). }
    destruct (r66 _ _ _ _ _ _ _ _ _ _ kb B HR ltac:(lk) Hkb ltac:(neq) ltac:(auto))
      as (R1 & _ & Hle1).
    assert (Hb1 : le1 ! OC._b = Some (OW.slot_v pool kb))
      by (destruct Hle1 as [-> | (v & ->)]; lk).
    clear B Hle1.
    match type of H with exec_stmt _ _ _ ?le0 _ (Ssequence ?S _) _ _ _ _ =>
      assert (Hbig : forall t1 le2 m2 out1, exec_stmt function_entry2 G empty_env le0 m1 S t1 le2 m2 out1 -> R m2) end.
    2: { fl H. apply seq_inv in H. destruct H as [(? & ? & m2 & ? & B & H) | (B & Hn)].
         - pose proof (Hbig _ _ _ _ B) as R2. apply ret_inv in H as (-> & _). exact R2.
         - exact (Hbig _ _ _ _ B). }
    intros t1 le2 m2 out1 B. clear H.
    apply if_inv in B as (? & cb & _ & _ & B). destruct cb; cbv iota in B;
      [ | apply skip_inv in B as (-> & _ & _); exact R1 ].
    do 4 sx_ B.
    sif B Ec1 Eb1; try assumption.
    sif B Ec2 Eb2; try assumption.
    sx_ B.
    fl B. apply seq_inv in B. destruct B as [(? & le3 & m3 & ? & B & H) | (B & Hn)].
    2: { exfalso. apply ifas_inv in B as (E & _). exact (Hn E). }
    destruct (r66 _ _ _ _ _ _ _ _ _ _ kb B R1 ltac:(lk) Hkb ltac:(neq) ltac:(auto))
      as (R3 & _ & _).
    apply ret_inv in H as (-> & _). exact R3.
  Qed.

  (* ---- 9. check_collision_in_list(a, b, head j) ---- *)
  Lemma dm_hit : (prog_defmap OC.prog) ! OC._detect_object_hitbox_overlap
                 = Some (Gfun (Internal OC.f_detect_object_hitbox_overlap)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_hurt : (prog_defmap OC.prog) ! OC._detect_object_hurtbox_overlap
                  = Some (Gfun (Internal OC.f_detect_object_hurtbox_overlap)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_ccl : (prog_defmap OC.prog) ! OC._check_collision_in_list
                 = Some (Gfun (Internal OC.f_check_collision_in_list)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_clear : (prog_defmap OC.prog) ! OC._clear_object_collision
                   = Some (Gfun (Internal OC.f_clear_object_collision)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_player : (prog_defmap OC.prog) ! OC._check_player_object_collision
                    = Some (Gfun (Internal OC.f_check_player_object_collision)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_push : (prog_defmap OC.prog) ! OC._check_pushable_object_collision
                  = Some (Gfun (Internal OC.f_check_pushable_object_collision)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_destr : (prog_defmap OC.prog) ! OC._check_destructive_object_collision
                   = Some (Gfun (Internal OC.f_check_destructive_object_collision)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_detect : (prog_defmap OC.prog) ! OC._detect_object_collisions
                    = Some (Gfun (Internal OC.f_detect_object_collisions)).
  Proof. vm_compute. reflexivity. Qed.

  (* f(a, b), a and b temps *)
  Lemma call_ab : forall le m tmp fid f tyr t le' m' out ka kb, exec_stmt function_entry2 G empty_env le m
      (Scall tmp (Evar fid (Tfunction (tobj :: tobj :: nil) tyr cc_default))
         [Etempvar OC._a tobj; Etempvar OC._b tobj]) t le' m' out ->
    (prog_defmap OC.prog) ! fid = Some (Gfun (Internal f)) ->
    le ! OC._a = Some (OW.slot_v pool ka) -> le ! OC._b = Some (OW.slot_v pool kb) ->
    exists t' vr, eval_funcall function_entry2 G m (Internal f) [OW.slot_v pool ka; OW.slot_v pool kb] t' m' vr
      /\ out = Out_normal /\ le' = set_opttemp tmp vr le.
  Proof.
    intros le m tmp fid f tyr t le' m' out ka kb H Hdm Ha Hb.
    apply call_inv in H as (tya & tyr' & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (evf G m le fid _ vf Evf eq_refl) as (bf & Hs & ->).
    rewrite (fun_oc _ _ Hdm bf fd Hs Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & v1 & v2 & w1 & w2 & E & -> & E1 & C1 & E2 & C2).
    injection E as <- <-. apply ev_temp in E1. apply ev_temp in E2. rewrite Ha in E1. rewrite Hb in E2.
    injection E1 as <-. injection E2 as <-. cbn [typeof] in C1, C2. apply cast_oo in C1. apply cast_oo in C2.
    subst. eauto.
  Qed.

  Definition Iccl (ka : Z) (j : nat) (le : temp_env) (m : mem) : Prop :=
    R m /\ le ! OC._a = Some (OW.slot_v pool ka) /\ le ! OC._c = Some (ObjLoop.head_v la j)
    /\ exists pre post, nth j rs [] = pre ++ post /\ ~ In ka post
       /\ le ! OC._b = Some (ObjLoop.first_v pool la (Z.of_nat j * OW.NODESZ) post).

  Lemma ccl_ok : forall m ka j pre post t m' vr, R m -> on_coll rs ka -> coll_ring j ->
    nth j rs [] = pre ++ post -> ~ In ka post ->
    eval_funcall function_entry2 G m (Internal OC.f_check_collision_in_list)
      [OW.slot_v pool ka; ObjLoop.first_v pool la (Z.of_nat j * OW.NODESZ) post; ObjLoop.head_v la j] t m' vr ->
    R m'.
  Proof.
    intros m ka j pre post t m' vr HR Ca Cj Epp Nin Hev. pose proof (on_coll_c rs ka Ca) as Ha. pose proof (coll_ring_n j Cj) as Hj.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_check_collision_in_list in H; cbn [fn_body] in H.
    sx_ H.
    apply if_inv in H as (? & cb & _ & _ & H). destruct cb; cbv iota in H;
      [ | apply skip_inv in H as (-> & _ & _); exact HR ].
    refine (proj1 (while_keep G _ _ (Iccl ka j) R _ _ _ _ _ _ _ _ H)).
    2: { split; [ exact HR | split; [ lk | split; [ lk | ] ] ].
         exists pre, post. split; [ exact Epp | split; [ exact Nin | lk ] ]. }
    clear H. clear dependent m. clear dependent t.
    intros le m t le1 m1 out1 (HR & Hsa & Hlc & pre1 & post1 & Epp1 & Nin1 & Hlb) H.
    apply seq_inv in H. destruct H as [(t1 & le2 & m2 & t2 & H1 & H) | (H1 & Hn)].
    2: { apply if_inv in H1 as (cv & cb & Ec & Eb & H1). destruct cb; cbv iota in H1.
         - apply skip_inv in H1 as (_ & _ & E). exfalso. exact (Hn E).
         - apply break_inv in H1 as (-> & -> & ->). left. split; [ reflexivity | exact HR ]. }
    apply if_inv in H1 as (cv & cb & Ec & Eb & H1).
    destruct post1 as [| kb post1].
    { exfalso. apply ev_binop in Ec as (v1 & v2 & E1 & E2 & E3). apply ev_temp in E1. apply ev_temp in E2.
      rewrite Hlb in E1. rewrite Hlc in E2. injection E1 as <-. injection E2 as <-.
      cbn [typeof ObjLoop.first_v] in E3. unfold ObjLoop.head_v in E3. apply cmp_self_o in E3. subst cv.
      cbn in Eb. injection Eb as <-. cbv iota in H1. apply break_inv in H1 as (_ & _ & E). discriminate E. }
    destruct cb; cbv iota in H1; [ | apply break_inv in H1 as (_ & _ & E); discriminate E ].
    apply skip_inv in H1 as (-> & -> & _).
    assert (Hin : In kb (nth j rs [])) by (rewrite Epp1; apply in_or_app; right; left; reflexivity).
    pose proof (in_nth_concat _ _ _ Hin) as Hb. pose proof (R_range m kb HR Hb) as Hkb. assert (Cb : on_coll rs kb) by (exists j; exact (conj Cj Hin)).
    assert (Nab : ka <> kb) by (intros ->; apply Nin1; left; reflexivity).
    cbn [ObjLoop.first_v] in Hlb.
    (* t'5 = b's timer; if (t'5 == 0) { if (hitbox(a, b) && b->hurtboxRadius != 0) hurtbox(a, b) } *)
    sx_ H. fl H. apply seq_inv in H. destruct H as [(? & le3 & m3 & ? & X & H) | (X & Hn)].
    2: { exfalso. exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ X ltac:(vm_compute; reflexivity))). }
    assert (KX : R m3 /\ le3 ! OC._a = Some (OW.slot_v pool ka) /\ le3 ! OC._b = Some (OW.slot_v pool kb)
                 /\ le3 ! OC._c = Some (ObjLoop.head_v la j)).
    { rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ X OC._a ltac:(vm_compute; reflexivity)).
      rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ X OC._b ltac:(vm_compute; reflexivity)).
      rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ X OC._c ltac:(vm_compute; reflexivity)).
      split; [ | split; [ lk | split; lk ] ].
      apply if_inv in X as (? & cb & _ & _ & X). destruct cb; cbv iota in X;
        [ | apply skip_inv in X as (-> & _ & _); exact HR ].
      fl X. apply seq_inv in X. destruct X as [(? & le4 & m4 & ? & C & X) | (C & Hn)].
      2: { exfalso. exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ C eq_refl)). }
      destruct (call_ab _ _ _ _ _ _ _ _ _ _ ka kb C dm_hit ltac:(lk) ltac:(lk)) as (t' & vr' & Hc & _ & ->).
      pose proof (hit_ok m ka kb t' m4 vr' HR Ca Cb Nab Hc) as R4. clear C Hc.
      apply seq_inv in X. destruct X as [(? & le5 & m5 & ? & D & X) | (D & Hn)].
      2: { exfalso. exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ D ltac:(vm_compute; reflexivity))). }
      pose proof (pure_mem _ _ _ _ _ _ _ _ _ D ltac:(vm_compute; reflexivity)) as ->.
      assert (L5 : le5 ! OC._a = Some (OW.slot_v pool ka) /\ le5 ! OC._b = Some (OW.slot_v pool kb)).
      { rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ D OC._a ltac:(vm_compute; reflexivity)).
        rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ D OC._b ltac:(vm_compute; reflexivity)).
        split; cbn [set_opttemp]; lk. }
      destruct L5 as (L5a & L5b). clear D.
      apply if_inv in X as (? & cb & _ & _ & X). destruct cb; cbv iota in X;
        [ | apply skip_inv in X as (-> & _ & _); exact R4 ].
      destruct (call_ab _ _ _ _ _ _ _ _ _ _ ka kb X dm_hurt L5a L5b) as (t'' & vr'' & Hc & _ & _).
      exact (hurt_ok m4 ka kb t'' _ vr'' R4 Ha Hb Hc). }
    destruct KX as (R3 & L3a & L3b & L3c). clear X.
    (* b = b->header.next *)
    sx H E4. apply set_inv in H as (? & E5 & -> & -> & ->).
    destruct (ev_hn _ _ _ _ E4) as (b & o & Hb4 & Hl). rewrite L3b in Hb4. injection Hb4 as <- <-.
    cbn [Mem.loadv] in Hl. rewrite slot_nx in Hl by exact Hkb.
    rewrite (R_next m3 j pre1 kb post1 R3 Hj Epp1) in Hl. injection Hl as <-.
    apply ev_cast in E5 as (w & Ew & Cw). apply ev_temp in Ew. getnorm Ew. injection Ew as <-.
    cbn [typeof] in Cw. apply cast_po in Cw. subst.
    right. split; [ reflexivity | ].
    split; [ exact R3 | split; [ lk | split; [ lk | ] ] ].
    exists (pre1 ++ [kb]), post1. split; [ rewrite Epp1, <- app_assoc; reflexivity | ].
    split; [ intros Hk; apply Nin1; right; exact Hk | lk ].
  Qed.

  (* ---- 10. The three list walks ---- *)
  Lemma call_ccl : forall le m a2 a3 t le' m' out ka j pre post, exec_stmt function_entry2 G empty_env le m
      (Scall None (Evar OC._check_collision_in_list (Tfunction (tobj :: tobj :: tobj :: nil) tvoid cc_default))
         [Etempvar OC._sp18 tobj; a2; a3]) t le' m' out ->
    R m -> on_coll rs ka -> coll_ring j -> nth j rs [] = pre ++ post -> ~ In ka post ->
    le ! OC._sp18 = Some (OW.slot_v pool ka) -> typeof a2 = tobj -> typeof a3 = tobj ->
    (forall v, eval_expr G empty_env le m a2 v -> v = ObjLoop.first_v pool la (Z.of_nat j * OW.NODESZ) post) ->
    (forall v, eval_expr G empty_env le m a3 v -> v = ObjLoop.head_v la j) ->
    R m' /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m a2 a3 t le' m' out ka j pre post H HR Ha Hj Epp Nin Hs T2 T3 V2 V3.
    apply call_inv in H as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (evf G m le _ _ vf Evf eq_refl) as (bf & Hsy & ->).
    rewrite (fun_oc _ _ dm_ccl bf fd Hsy Hff) in Hcall.
    destruct (exl3 _ _ _ _ _ _ _ _ _ Eal)
      as (ty1 & ty2 & ty3 & v1 & v2 & v3 & w1 & w2 & w3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. rewrite Hs in E1. injection E1 as <-.
    rewrite (V2 _ E2), T2 in C2. rewrite (V3 _ E3), T3 in C3. cbn [typeof] in C1.
    apply cast_oo in C1. apply cast_oo in C2. apply cast_oo in C3. subst.
    split; [ exact (ccl_ok m ka j pre post _ _ _ HR Ha Hj Epp Nin Hcall) | auto ].
  Qed.

  Lemma ev_gol : forall le m v, R m -> eval_expr G empty_env le m (Evar OC._gObjectLists tnd) v ->
    v = Vptr la Ptrofs.zero.
  Proof.
    intros le m v HR Ev. destruct (evg G m le _ _ v Mint32 Ev eq_refl) as (bg & Hs & Hl).
    change OC._gObjectLists with OLP._gObjectLists in Hs. rewrite Hgol in Hs. injection Hs as <-.
    cbn [Mem.loadv] in Hl. rewrite Ptrofs.unsigned_zero, (R_gol m HR) in Hl. injection Hl as <-. reflexivity.
  Qed.

  Lemma hd_nx : forall j, (j < OW.NLIST)%nat ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (Z.of_nat j * OW.NODESZ)) (Ptrofs.repr 96)) = Z.of_nat j * OW.NODESZ + OW.O_NEXT.
  Proof.
    intros j Hj. unfold OW.NLIST, OW.NODESZ, OW.O_NEXT in *.
    rewrite u2; rewrite ?maxu; lia.
  Qed.

  (* check_collision_in_list(sp18, gObjectLists[j].next, &gObjectLists[j]), j another list *)
  Lemma callj : forall le m t le' m' out tx ty tz (j : nat) ka i, exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset tx (Evar OC._gObjectLists tnd))
        (Ssequence (Sset ty (Efield (Ederef (Ebinop Oadd (Etempvar tx tnd) (Econst_int (Int.repr (Z.of_nat j)) tint) tnd)
                               (Tstruct OC._ObjectNode noattr)) OC._next tnd))
          (Ssequence (Sset tz (Evar OC._gObjectLists tnd))
            (Scall None (Evar OC._check_collision_in_list (Tfunction (tobj :: tobj :: tobj :: nil) tvoid cc_default))
               [Etempvar OC._sp18 tobj; Ecast (Etempvar ty tnd) tobj;
                Ecast (Ebinop Oadd (Etempvar tz tnd) (Econst_int (Int.repr (Z.of_nat j)) tint) tnd) tobj])))) t le' m' out ->
    R m -> le ! OC._sp18 = Some (OW.slot_v pool ka) -> In ka (nth i rs []) -> coll_ring j /\ coll_ring i -> i <> j ->
    tx <> OC._sp18 -> ty <> OC._sp18 -> tz <> OC._sp18 -> ty <> tz ->
    R m' /\ out = Out_normal /\ exists v1 v2 v3, le' = PTree.set tz v3 (PTree.set ty v2 (PTree.set tx v1 le)).
  Proof.
    intros le m t le' m' out tx ty tz j ka i H HR Hs Hin (Cj & Ci) Nij N1 N2 N3 N4. pose proof (coll_ring_n j Cj) as Hj.
    sx H E1. sx H E2. sx H E3.
    pose proof (ev_gol _ _ _ HR E1) as ->. pose proof (ev_gol _ _ _ HR E3) as ->.
    destruct (ev_headnx _ _ _ _ _ E2) as (b & o & Hb & Hl). rewrite PTree.gss in Hb. injection Hb as <- <-.
    cbn [Mem.loadv] in Hl. rewrite hd_ofs, hd_nx, (R_head m j HR Hj) in Hl by exact Hj. injection Hl as <-.
    assert (Ha : on_coll rs ka) by (exists i; exact (conj Ci Hin)).
    destruct (call_ccl _ _ _ _ _ _ _ _ ka j [] (nth j rs []) H HR Ha Cj eq_refl
                (fun Hin' => nodup_disj rs i j ka (R_nodup m HR) Nij Hin Hin')
                ltac:(rewrite PTree.gso by exact (not_eq_sym N3); rewrite PTree.gso by exact (not_eq_sym N2);
                      rewrite PTree.gso by exact (not_eq_sym N1); exact Hs)
                eq_refl eq_refl) as (Hm & -> & ->).
    - intros v Ev. apply ev_cast in Ev as (w & Ew & Cw). apply ev_temp in Ew.
      rewrite PTree.gso in Ew by exact N4. rewrite PTree.gss in Ew. injection Ew as <-.
      cbn [typeof] in Cw. exact (cast_po _ _ _ Cw).
    - intros v Ev. rewrite (ev_hdarg _ _ _ _ _ la Ptrofs.zero Ev ltac:(apply PTree.gss)).
      rewrite hd_ofs by exact Hj. reflexivity.
    - split; [ exact Hm | split; [ reflexivity | eauto ] ].
  Qed.

  (* check_collision_in_list(sp18, sp18->header.next, sp1C), the list's own *)
  Lemma selfc : forall le m t le' m' out tn ka i pre post, exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset tn (Efield (Efield (Ederef (Etempvar OC._sp18 tobj) (Tstruct OC._Object noattr))
                                    OC._header (Tstruct OC._ObjectNode noattr)) OC._next tnd))
        (Scall None (Evar OC._check_collision_in_list (Tfunction (tobj :: tobj :: tobj :: nil) tvoid cc_default))
           [Etempvar OC._sp18 tobj; Ecast (Etempvar tn tnd) tobj; Etempvar OC._sp1C tobj])) t le' m' out ->
    R m -> coll_ring i -> nth i rs [] = pre ++ ka :: post ->
    le ! OC._sp18 = Some (OW.slot_v pool ka) -> le ! OC._sp1C = Some (ObjLoop.head_v la i) ->
    tn <> OC._sp18 -> tn <> OC._sp1C ->
    R m' /\ out = Out_normal /\ exists v, le' = PTree.set tn v le.
  Proof.
    intros le m t le' m' out tn ka i pre post H HR Ci Epp Hs Hc N1 N2. pose proof (coll_ring_n i Ci) as Hi.
    sx H E1.
    assert (Hin : In ka (nth i rs [])) by (rewrite Epp; apply in_or_app; right; left; reflexivity).
    pose proof (in_nth_concat _ _ _ Hin) as Ha. pose proof (R_range m ka HR Ha) as Hk.
    destruct (ev_hn _ _ _ _ E1) as (b & o & Hb & Hl). rewrite Hs in Hb. injection Hb as <- <-.
    cbn [Mem.loadv] in Hl. rewrite slot_nx, (R_next m i pre ka post HR Hi Epp) in Hl by exact Hk.
    injection Hl as <-.
    destruct (call_ccl _ _ _ _ _ _ _ _ ka i (pre ++ [ka]) post H HR (ex_intro _ i (conj Ci Hin)) Ci ltac:(rewrite Epp, <- app_assoc; reflexivity)
                (nodup_after _ _ _ _ (nodup_nth rs i (R_nodup m HR)) Epp)
                ltac:(rewrite PTree.gso by exact (not_eq_sym N1); exact Hs)
                eq_refl eq_refl) as (Hm & -> & ->).
    - intros v Ev. apply ev_cast in Ev as (w & Ew & Cw). apply ev_temp in Ew. rewrite PTree.gss in Ew.
      injection Ew as <-. cbn [typeof] in Cw. exact (cast_po _ _ _ Cw).
    - intros v Ev. apply ev_temp in Ev. rewrite PTree.gso in Ev by exact (not_eq_sym N2). rewrite Hc in Ev.
      injection Ev as <-. reflexivity.
    - split; [ exact Hm | split; [ reflexivity | eauto ] ].
  Qed.

  (* sp18 = sp18->header.next *)
  Lemma adv : forall le m t le' m' out tn i pre ka post, exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset tn (Efield (Efield (Ederef (Etempvar OC._sp18 tobj) (Tstruct OC._Object noattr))
                                    OC._header (Tstruct OC._ObjectNode noattr)) OC._next tnd))
        (Sset OC._sp18 (Ecast (Etempvar tn tnd) tobj))) t le' m' out ->
    R m -> (i < OW.NLIST)%nat -> nth i rs [] = pre ++ ka :: post ->
    le ! OC._sp18 = Some (OW.slot_v pool ka) -> tn <> OC._sp18 ->
    m' = m /\ out = Out_normal
    /\ le' ! OC._sp18 = Some (ObjLoop.first_v pool la (Z.of_nat i * OW.NODESZ) post)
    /\ (forall x, x <> OC._sp18 -> x <> tn -> le' ! x = le ! x).
  Proof.
    intros le m t le' m' out tn i pre ka post H HR Hi Epp Hs N1.
    sx H E1. apply set_inv in H as (v & E2 & -> & -> & ->).
    assert (Hin : In ka (nth i rs [])) by (rewrite Epp; apply in_or_app; right; left; reflexivity).
    pose proof (R_range m ka HR (in_nth_concat _ _ _ Hin)) as Hk.
    destruct (ev_hn _ _ _ _ E1) as (b & o & Hb & Hl). rewrite Hs in Hb. injection Hb as <- <-.
    cbn [Mem.loadv] in Hl. rewrite slot_nx, (R_next m i pre ka post HR Hi Epp) in Hl by exact Hk.
    injection Hl as <-.
    apply ev_cast in E2 as (w & Ew & Cw). apply ev_temp in Ew. rewrite PTree.gss in Ew. injection Ew as <-.
    cbn [typeof] in Cw. apply cast_po in Cw. subst v.
    split; [ reflexivity | split; [ reflexivity | split; [ apply PTree.gss | ] ] ].
    intros xv Nx Nt. rewrite PTree.gso by exact Nx. rewrite PTree.gso by exact Nt. reflexivity.
  Qed.

  Definition Iout (i : nat) (le : temp_env) (m : mem) : Prop :=
    R m /\ le ! OC._sp1C = Some (ObjLoop.head_v la i)
    /\ exists pre post, nth i rs [] = pre ++ post
       /\ le ! OC._sp18 = Some (ObjLoop.first_v pool la (Z.of_nat i * OW.NODESZ) post).

  (* the loop's head: the cursor at the head ends it *)
  Ltac ohead H :=
    let pre := fresh "pre" in let post := fresh "post" in
    let HR := fresh "HR" in let Hc := fresh "Hc" in let Epp := fresh "Epp" in let Hs := fresh "Hs" in
    let ka := fresh "ka" in
    intros ? ? ? ? ? ? (HR & Hc & pre & post & Epp & Hs) H;
    apply seq_inv in H;
    let t1 := fresh "t" in let le2 := fresh "le" in let m2 := fresh "m" in let t2 := fresh "t" in
    let H1 := fresh "H" in let Hn := fresh "Hn" in
    destruct H as [(t1 & le2 & m2 & t2 & H1 & H) | (H1 & Hn)];
    [ | apply if_inv in H1; destruct H1 as (? & [|] & ? & ? & H1); cbv iota in H1;
        [ apply skip_inv in H1; destruct H1 as (_ & _ & H1); exfalso; exact (Hn H1)
        | apply break_inv in H1; destruct H1 as (-> & -> & ->); left; split; [ reflexivity | exact HR ] ] ];
    let cv := fresh "cv" in let Ec := fresh "Ec" in let Eb := fresh "Eb" in
    apply if_inv in H1; destruct H1 as (cv & ? & Ec & Eb & H1);
    destruct post as [| ka post];
    [ exfalso; apply ev_binop in Ec; destruct Ec as (? & ? & E1 & E2 & E3);
      apply ev_temp in E1; apply ev_temp in E2;
      rewrite Hs in E1; rewrite Hc in E2; injection E1; intros <-; injection E2; intros <-;
      cbn [typeof ObjLoop.first_v] in E3; unfold ObjLoop.head_v in E3; apply cmp_self_o in E3; subst cv;
      cbn in Eb; injection Eb; intros <-; cbv iota in H1;
      apply break_inv in H1; destruct H1 as (_ & _ & E); discriminate E
    | ];
    match goal with Hb : bool_val _ _ _ = Some ?b |- _ =>
      destruct b; cbv iota in H1; [ | apply break_inv in H1; destruct H1 as (_ & _ & E); discriminate E ] end;
    apply skip_inv in H1; destruct H1 as (-> & -> & _);
    cbn [ObjLoop.first_v] in Hs.

  (* the loop's start: sp1C = gObjectLists + i; sp18 = sp1C->header.next *)
  Lemma ostart : forall le m t le' m' out t1 t2 (i : nat), exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset t1 (Evar OC._gObjectLists tnd))
        (Ssequence (Sset OC._sp1C (Ecast (Ebinop Oadd (Etempvar t1 tnd) (Econst_int (Int.repr (Z.of_nat i)) tint) tnd) tobj))
          (Ssequence (Sset t2 (Efield (Efield (Ederef (Etempvar OC._sp1C tobj) (Tstruct OC._Object noattr))
                                        OC._header (Tstruct OC._ObjectNode noattr)) OC._next tnd))
            (Sset OC._sp18 (Ecast (Etempvar t2 tnd) tobj))))) t le' m' out ->
    R m -> (i < OW.NLIST)%nat -> t1 <> OC._sp1C -> t2 <> OC._sp1C -> t1 <> t2 ->
    m' = m /\ out = Out_normal /\ Iout i le' m.
  Proof.
    intros le m t le' m' out t1 t2 i H HR Hi N1 N2 N3.
    sx H E1. sx H E2. sx H E3. apply set_inv in H as (v & E4 & -> & -> & ->).
    pose proof (ev_gol _ _ _ HR E1) as ->.
    rewrite (ev_hdarg _ _ _ _ _ la Ptrofs.zero E2 ltac:(apply PTree.gss)), hd_ofs in * by exact Hi.
    destruct (ev_hn _ _ _ _ E3) as (b & o & Hb & Hl). rewrite PTree.gss in Hb. injection Hb as <- <-.
    cbn [Mem.loadv] in Hl. rewrite hd_cell, (R_head m i HR Hi) in Hl by exact Hi. injection Hl as <-.
    apply ev_cast in E4 as (w & Ew & Cw). apply ev_temp in Ew. rewrite PTree.gss in Ew. injection Ew as <-.
    cbn [typeof] in Cw. apply cast_po in Cw. subst v.
    split; [ reflexivity | split; [ reflexivity | ] ].
    split; [ exact HR | split ].
    - rewrite PTree.gso by neq. rewrite PTree.gso by exact (not_eq_sym N2). apply PTree.gss.
    - exists [], (nth i rs []). split; [ reflexivity | apply PTree.gss ].
  Qed.

  Ltac blk H B m1 :=
    let Hn := fresh "Hn" in
    apply seq_inv in H; destruct H as [(? & ? & m1 & ? & B & H) | (B & Hn)];
    [ | exfalso; exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ B ltac:(vm_compute; reflexivity))) ].

  Lemma player_ok : forall m t m' vr, R m ->
    eval_funcall function_entry2 G m (Internal OC.f_check_player_object_collision) [] t m' vr -> R m'.
  Proof.
    intros m t m' vr HR Hev.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_check_player_object_collision in H; cbn [fn_body] in H.
    apply seq_assoc_r in H as (? & H). blk H Sb mw1. fl Sb. destruct (ostart _ _ _ _ _ _ _ _ 0 Sb HR ltac:(cbv; lia) ltac:(neq) ltac:(neq) ltac:(neq))
      as (-> & _ & HI). clear Sb.
    refine (proj1 (while_keep G _ _ (Iout 0) R _ _ _ _ _ _ _ _ H)); [ | exact HI ].
    clear H HI. clear dependent m. clear dependent t.
    ohead H.
    assert (Hin : In ka (nth 0 rs [])) by (rewrite Epp; apply in_or_app; right; left; reflexivity).
    blk H Sb mw1. destruct (selfc _ _ _ _ _ _ _ _ 0 _ _ Sb HR ltac:(cbv; lia) Epp Hs Hc ltac:(neq) ltac:(neq))
      as (R1 & _ & v & ->). clear Sb.
    blk H Sb mw2. destruct (callj _ _ _ _ _ _ _ _ _ 10 ka 0 Sb R1 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R2 & _ & ? & ? & ? & ->). clear Sb.
    blk H Sb mw3. destruct (callj _ _ _ _ _ _ _ _ _ 6 ka 0 Sb R2 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R3 & _ & ? & ? & ? & ->). clear Sb.
    blk H Sb mw4. destruct (callj _ _ _ _ _ _ _ _ _ 4 ka 0 Sb R3 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R4 & _ & ? & ? & ? & ->). clear Sb.
    blk H Sb mw5. destruct (callj _ _ _ _ _ _ _ _ _ 5 ka 0 Sb R4 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R5 & _ & ? & ? & ? & ->). clear Sb.
    blk H Sb mw6. destruct (callj _ _ _ _ _ _ _ _ _ 9 ka 0 Sb R5 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R6 & _ & ? & ? & ? & ->). clear Sb.
    blk H Sb mw7. destruct (callj _ _ _ _ _ _ _ _ _ 2 ka 0 Sb R6 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R7 & _ & ? & ? & ? & ->). clear Sb.
    destruct (adv _ _ _ _ _ _ _ 0 pre ka post H R7 ltac:(cbv; lia) Epp ltac:(lk) ltac:(neq)) as (-> & -> & Hs' & Hk').
    right. split; [ reflexivity | ]. split; [ exact R7 | split ].
    - rewrite Hk' by neq. lk.
    - exists (pre ++ [ka]), post. split; [ rewrite Epp, <- app_assoc; reflexivity | exact Hs' ].
  Qed.

  Lemma push_ok : forall m t m' vr, R m ->
    eval_funcall function_entry2 G m (Internal OC.f_check_pushable_object_collision) [] t m' vr -> R m'.
  Proof.
    intros m t m' vr HR Hev.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_check_pushable_object_collision in H; cbn [fn_body] in H.
    apply seq_assoc_r in H as (? & H). blk H Sb mw1. fl Sb. destruct (ostart _ _ _ _ _ _ _ _ 5 Sb HR ltac:(cbv; lia) ltac:(neq) ltac:(neq) ltac:(neq))
      as (-> & _ & HI). clear Sb.
    refine (proj1 (while_keep G _ _ (Iout 5) R _ _ _ _ _ _ _ _ H)); [ | exact HI ].
    clear H HI. clear dependent m. clear dependent t.
    ohead H.
    blk H Sb mw1. destruct (selfc _ _ _ _ _ _ _ _ 5 _ _ Sb HR ltac:(cbv; lia) Epp Hs Hc ltac:(neq) ltac:(neq))
      as (R1 & _ & v & ->). clear Sb.
    destruct (adv _ _ _ _ _ _ _ 5 pre ka post H R1 ltac:(cbv; lia) Epp ltac:(lk) ltac:(neq)) as (-> & -> & Hs' & Hk').
    right. split; [ reflexivity | ]. split; [ exact R1 | split ].
    - rewrite Hk' by neq. lk.
    - exists (pre ++ [ka]), post. split; [ rewrite Epp, <- app_assoc; reflexivity | exact Hs' ].
  Qed.

  Lemma destr_ok : forall m t m' vr, R m ->
    eval_funcall function_entry2 G m (Internal OC.f_check_destructive_object_collision) [] t m' vr -> R m'.
  Proof.
    intros m t m' vr HR Hev.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_check_destructive_object_collision in H; cbn [fn_body] in H.
    apply seq_assoc_r in H as (? & H). blk H Sb mw1. fl Sb. destruct (ostart _ _ _ _ _ _ _ _ 2 Sb HR ltac:(cbv; lia) ltac:(neq) ltac:(neq) ltac:(neq))
      as (-> & _ & HI). clear Sb.
    refine (proj1 (while_keep G _ _ (Iout 2) R _ _ _ _ _ _ _ _ H)); [ | exact HI ].
    clear H HI. clear dependent m. clear dependent t.
    ohead H.
    assert (Hin : In ka (nth 2 rs [])) by (rewrite Epp; apply in_or_app; right; left; reflexivity).
    (* the test (a pure block), then the calls *)
    blk H X mw1. apply seq_inv in X. destruct X as [(? & lep & mp & ? & P & X) | (P & Hn)].
    2: { exfalso. exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ P ltac:(vm_compute; reflexivity))). }
    pose proof (pure_mem _ _ _ _ _ _ _ _ _ P ltac:(vm_compute; reflexivity)) as ->.
    assert (K1 : lep ! OC._sp18 = Some (OW.slot_v pool ka) /\ lep ! OC._sp1C = Some (ObjLoop.head_v la 2)).
    { rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ P OC._sp18 ltac:(vm_compute; reflexivity)).
      rewrite (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ P OC._sp1C ltac:(vm_compute; reflexivity)). auto. }
    destruct K1 as (Hs1 & Hc1). clear P.
    pose proof (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ X OC._sp18 ltac:(vm_compute; reflexivity)) as K18.
    pose proof (ObjLoop.nosets_keep _ _ _ _ _ _ _ _ _ X OC._sp1C ltac:(vm_compute; reflexivity)) as K1C.
    assert (R1 : R mw1).
    { apply if_inv in X as (? & cb & _ & _ & X). destruct cb; cbv iota in X;
        [ | apply skip_inv in X as (-> & _ & _); exact HR ].
      blk X Sb mw2. destruct (selfc _ _ _ _ _ _ _ _ 2 _ _ Sb HR ltac:(cbv; lia) Epp Hs1 Hc1 ltac:(neq) ltac:(neq))
        as (R2 & _ & v & ->). clear Sb.
      blk X Sb mw3. destruct (callj _ _ _ _ _ _ _ _ _ 4 ka 2 Sb R2 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R3 & _ & ? & ? & ? & ->). clear Sb.
      blk X Sb mw4. destruct (callj _ _ _ _ _ _ _ _ _ 5 ka 2 Sb R3 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R4 & _ & ? & ? & ? & ->). clear Sb.
      destruct (callj _ _ _ _ _ _ _ _ _ 9 ka 2 X R4 ltac:(lk) Hin ltac:(cbv; lia) ltac:(lia) ltac:(neq) ltac:(neq) ltac:(neq) ltac:(neq)) as (R5 & _ & _). exact R5. }
    clear X.
    destruct (adv _ _ _ _ _ _ _ 2 pre ka post H R1 ltac:(cbv; lia) Epp ltac:(rewrite K18; exact Hs1) ltac:(neq))
      as (-> & -> & Hs' & Hk').
    right. split; [ reflexivity | ]. split; [ exact R1 | split ].
    - rewrite Hk' by neq. rewrite K1C. exact Hc1.
    - exists (pre ++ [ka]), post. split; [ rewrite Epp, <- app_assoc; reflexivity | exact Hs' ].
  Qed.

  (* ---- 11. detect_object_collisions ---- *)
  Lemma clr : forall le m t le' m' out tx (i : nat), exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset tx (Evar OC._gObjectLists tnd))
        (Scall None (Evar OC._clear_object_collision (Tfunction (tobj :: nil) tvoid cc_default))
          [Ecast (Ebinop Oadd (Etempvar tx tnd) (Econst_int (Int.repr (Z.of_nat i)) tint) tnd) tobj])) t le' m' out -> R m -> (i < OW.NLIST)%nat ->
    Rp (fun km => Pk km /\ ~ In km (nth i rs [])) m' /\ out = Out_normal.
  Proof.
    intros le m t le' m' out tx i H HR Hi.
    sx H E1. pose proof (ev_gol _ _ _ HR E1) as ->.
    apply call_inv in H as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (evf G m _ _ _ vf Evf eq_refl) as (bf & Hsy & ->).
    rewrite (fun_oc _ _ dm_clear bf fd Hsy Hff) in Hcall.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & v1 & w1 & E & -> & Ev & C). injection E as <-.
    rewrite (ev_hdarg _ _ _ _ _ la Ptrofs.zero Ev ltac:(apply PTree.gss)), hd_ofs in C by exact Hi.
    cbn [typeof] in C. apply cast_oo in C. subst w1.
    split; [ exact (clear_ok i m _ _ _ _ Hi HR eq_refl Hcall) | reflexivity ].
  Qed.

  Lemma call0 : forall le m fid f t le' m' out,
    (prog_defmap OC.prog) ! fid = Some (Gfun (Internal f)) ->
    exec_stmt function_entry2 G empty_env le m (Scall None (Evar fid (Tfunction nil tvoid cc_default)) nil) t le' m' out ->
    exists t' vr, eval_funcall function_entry2 G m (Internal f) [] t' m' vr /\ out = Out_normal.
  Proof.
    intros le m fid f t le' m' out Hdm H.
    apply call_inv in H as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (evf G m le _ _ vf Evf eq_refl) as (bf & Hsy & ->).
    rewrite (fun_oc _ _ Hdm bf fd Hsy Hff) in Hcall. inv Eal. eauto.
  Qed.

  End RP.

  (* Section RP's tactics end with it *)
  Ltac blk H B m1 :=
    let Hn := fresh "Hn" in
    apply seq_inv in H; destruct H as [(? & ? & m1 & ? & B & H) | (B & Hn)];
    [ | exfalso; exact (Hn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ B ltac:(vm_compute; reflexivity))) ].

  Lemma Rp_mono : forall (P Q : Z -> Prop), (forall km, P km -> Q km) -> forall m, Rp P m -> Rp Q m.
  Proof.
    intros P Q H m (HP & Hr & Hm & Hf). split; [ exact HP | split; [ exact Hr | split; [ | exact Hf ] ] ].
    intros km Hk Lg. destruct (Hm km Hk Lg) as [Hp | Hc]; [ left; exact (H km Hp) | right; exact Hc ].
  Qed.

  (* the seven clears (list 0, Mario's, among them), then the three walks:
     every list cleared, so Mario's disjunct is the contact one *)
  Lemma detect_ok : forall m t m' vr, Rp (fun _ => True) m ->
    eval_funcall function_entry2 G m (Internal OC.f_detect_object_collisions) [] t m' vr ->
    Rp (fun km => ~ In km (nth 0 rs [])) m'.
  Proof.
    intros m t m' vr HR Hev.
    destruct (fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbd & H).
    cbn in Hbd. injection Hbd as <-.
    unfold OC.f_detect_object_collisions in H; cbn [fn_body] in H.
    blk H Sb mw1. destruct (clr _ _ _ _ _ _ _ _ 10 Sb HR ltac:(cbv; lia)) as (R1 & _). clear Sb.
    blk H Sb mw2. destruct (clr _ _ _ _ _ _ _ _ 0 Sb R1 ltac:(cbv; lia)) as (R2 & _). clear Sb.
    blk H Sb mw3. destruct (clr _ _ _ _ _ _ _ _ 5 Sb R2 ltac:(cbv; lia)) as (R3 & _). clear Sb.
    blk H Sb mw4. destruct (clr _ _ _ _ _ _ _ _ 4 Sb R3 ltac:(cbv; lia)) as (R4 & _). clear Sb.
    blk H Sb mw5. destruct (clr _ _ _ _ _ _ _ _ 6 Sb R4 ltac:(cbv; lia)) as (R5 & _). clear Sb.
    blk H Sb mw6. destruct (clr _ _ _ _ _ _ _ _ 9 Sb R5 ltac:(cbv; lia)) as (R6 & _). clear Sb.
    blk H Sb mw7. destruct (clr _ _ _ _ _ _ _ _ 2 Sb R6 ltac:(cbv; lia)) as (R7 & _). clear Sb.
    blk H Sb mw8. destruct (call0 _ _ _ _ _ _ _ _ dm_player Sb) as (t1 & v1 & C & _).
    pose proof (player_ok _ _ _ _ _ R7 C) as R8. clear Sb C.
    blk H Sb mw9. destruct (call0 _ _ _ _ _ _ _ _ dm_destr Sb) as (t2 & v2 & C & _).
    pose proof (destr_ok _ _ _ _ _ R8 C) as R9. clear Sb C.
    destruct (call0 _ _ _ _ _ _ _ _ dm_push H) as (t3 & v3 & C & _).
    pose proof (push_ok _ _ _ _ _ R9 C) as R10.
    revert R10. apply Rp_mono. intros km Hp. cbv beta in Hp. tauto.
  Qed.

  (* after the real detection, every partner on Mario's list is in contact *)
  Lemma detect_mc : forall m t m' vr, Rp (fun _ => True) m ->
    eval_funcall function_entry2 G m (Internal OC.f_detect_object_collisions) [] t m' vr ->
    mario_contact bm m'.
  Proof.
    intros m t m' vr HR Hev. pose proof (detect_ok m t m' vr HR Hev) as R'.
    destruct (R_core _ m' R') as (fl & sdp & gdi & fs & Hc).
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (km & Hin & Hg & Hbm & _).
    pose proof (R_range _ m' km R' (in_nth_concat _ _ _ Hin)) as Hkm.
    destruct (R_ncoll _ m' km R' (in_nth_concat _ _ _ Hin)) as (n0 & Ln0 & Rn0).
    destruct R' as (_ & _ & Hmk & _).
    destruct (Hmk km Hkm Hg) as [Hp | Hm]; [ exfalso; exact (Hp Hin) | ].
    intros mb mo n Lm Ln i cb co Hi Lc.
    rewrite Hbm in Lm. unfold OW.slot_v in Lm. injection Lm as <- <-.
    rewrite u_slot in * by exact Hkm. unfold NUMCOLL_OFF, COLL_OFF in *.
    rewrite Ln0 in Ln. injection Ln as <-.
    destruct (Hm n0 Ln0 i Hi ltac:(lia)) as (j & (Hj & _) & Lc' & Ct).
    replace (km * OW.OSZ + 120 + 4 * i) with (km * OW.OSZ + (120 + 4 * i)) in Lc by lia.
    rewrite Lc' in Lc. unfold OW.slot_v in Lc. injection Lc as <- <-.
    rewrite u_slot by exact Hj. exact (proj1 Ct).
  Qed.
  Lemma detect_lv : forall m t m' vr, Rp (fun _ => True) m ->
    eval_funcall function_entry2 G m (Internal OC.f_detect_object_collisions) [] t m' vr -> coll_touch G bm m'.
  Proof.
    intros m t m' vr HR Hev. pose proof (detect_ok m t m' vr HR Hev) as R'.
    destruct (R_core _ m' R') as (fl & sdp & gdi & fs & Hc).
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ Hc) as (km & Hin & Hg & Hbm & _).
    pose proof (R_range _ m' km R' (in_nth_concat _ _ _ Hin)) as Hkm.
    destruct (R_ncoll _ m' km R' (in_nth_concat _ _ _ Hin)) as (n0 & Ln0 & Rn0).
    destruct R' as (_ & Hrs & Hmk & _).
    destruct (Hmk km Hkm Hg) as [Hp | Hm]; [ exfalso; exact (Hp Hin) | ].
    intros pool' la' rs' mo n i Sp Sl Hr' Lm Ln Hi. rewrite Hpool in Sp. injection Sp as <-. rewrite Hla in Sl. injection Sl as <-.
    rewrite Hrs in Hr'. injection Hr' as <-.
    rewrite Hbm in Lm. unfold OW.slot_v in Lm. injection Lm as <-.
    rewrite u_slot in * by exact Hkm. unfold NUMCOLL_OFF, COLL_OFF in *.
    rewrite Ln0 in Ln. injection Ln as <-.
    destruct (Hm n0 Ln0 i Hi ltac:(lia)) as (j & (Hj & Ij) & Lc' & Ct).
    exists j. split; [ exact Hj | split; [ exact Ij | split; [ | exact Ct ] ] ].
    replace (km * OW.OSZ + 120 + 4 * i) with (km * OW.OSZ + (120 + 4 * i)) by lia. exact Lc'.
  Qed.
  End RW.

  (* ---- 12. The row: the real detect_object_collisions keeps Pc ---- *)
  Theorem detect_keeps : ObjPhase.call_keeps G Pc OLP._detect_object_collisions.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    rewrite (fun_oc _ _ dm_detect bf fd Hs Hf) in Hev.
    assert (Ev : vargs = []).
    { inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => destruct He as [_ _ _ _ Hb] end.
      cbn in Hb. destruct vargs; [ reflexivity | discriminate Hb ]. }
    subst vargs.
    pose proof HP as (_ & _ & _ & _ & (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc)).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hr.
    enough (X : Rp pool la gmo rs m (fun km => ~ In km (nth 0 rs [])) m') by exact (proj1 X).
    eapply detect_ok; first [ exact Hev | exact (conj HP (conj Hr (conj (fun _ _ _ => or_introl I) (cf_refl pool m)))) | eassumption ].
  Qed.

  (* ---- 12b. The footprint of the real call ---- *)
  Theorem detect_foot : forall bf fd pool m vargs t m' vr,
    Genv.find_symbol G OLP._detect_object_collisions = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> Genv.find_symbol G OLP._gObjectPool = Some pool ->
    Pc m -> eval_funcall function_entry2 G m fd vargs t m' vr -> coll_foot pool m m'.
  Proof.
    intros bf fd pool m vargs t m' vr Hs Hf Sp HP Hev.
    rewrite (fun_oc _ _ dm_detect bf fd Hs Hf) in Hev.
    pose proof (ObjPhase.funcall_nil_args G m OC.f_detect_object_collisions vargs t m' vr eq_refl Hev) as Ev. subst vargs.
    pose proof HP as (_ & _ & _ & _ & (p1 & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc)).
    rewrite Sp in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hr.
    enough (X : Rp pool la gmo rs m (fun km => ~ In km (nth 0 rs [])) m') by exact (proj2 (proj2 (proj2 X))).
    eapply detect_ok; first [ exact Hev | exact (conj HP (conj Hr (conj (fun _ _ _ => or_introl I) (cf_refl pool m)))) | eassumption ].
  Qed.

  (* ---- 13. The contact clause: after the real detection, Mario's collided
     objects passed detect_object_hitbox_overlap's height tests ---- *)
  Theorem detect_contact : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._detect_object_collisions = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
    Pc m -> eval_funcall function_entry2 G m fd vargs t m' vr -> Pc m' /\ mario_contact bm m'.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    split; [ exact (detect_keeps bf fd m vargs t m' vr Hs Hf HP Hev) | ].
    rewrite (fun_oc _ _ dm_detect bf fd Hs Hf) in Hev.
    assert (Ev : vargs = []).
    { inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => destruct He as [_ _ _ _ Hb] end.
      cbn in Hb. destruct vargs; [ reflexivity | discriminate Hb ]. }
    subst vargs.
    pose proof HP as (_ & _ & _ & _ & (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc)).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hr.
    eapply detect_mc; first [ exact Hev | exact (conj HP (conj Hr (conj (fun _ _ _ => or_introl I) (cf_refl pool m)))) | eassumption ].
  Qed.
  Theorem detect_touch : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._detect_object_collisions = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
    Pc m -> eval_funcall function_entry2 G m fd vargs t m' vr -> coll_touch G bm m'.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    rewrite (fun_oc _ _ dm_detect bf fd Hs Hf) in Hev.
    assert (Ev : vargs = []).
    { inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => destruct He as [_ _ _ _ Hb] end.
      cbn in Hb. destruct vargs; [ reflexivity | discriminate Hb ]. }
    subst vargs.
    pose proof HP as (_ & _ & _ & _ & (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & Hc)).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hr.
    eapply detect_lv; first [ exact Hev | exact (conj HP (conj Hr (conj (fun _ _ _ => or_introl I) (cf_refl pool m)))) | eassumption ].
  Qed.
  Theorem detect_live : forall bf fd m vargs t m' vr,
    Genv.find_symbol G OLP._detect_object_collisions = Some bf ->
    Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
    Pc m -> eval_funcall function_entry2 G m fd vargs t m' vr -> coll_live G bm m'.
  Proof. intros bf fd m vargs t m' vr Hs Hf HP Hev. exact (touch_live _ _ _ (detect_touch bf fd m vargs t m' vr Hs Hf HP Hev)). Qed.
End CW.

From Coq Require Import Reals.

Lemma collided_pole_low_w : forall ge bm m mb mo n i cb co t,
  OW.obj_w ge bm m -> mario_contact bm m -> wmotr_objects bm m ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
  Mem.load Mint16signed m mb (Ptrofs.unsigned mo + NUMCOLL_OFF)%Z = Some (Vint n) -> (0 <= i < Int.signed n)%Z ->
  Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i)%Z = Some (Vptr cb co) ->
  Mem.load Mint32 m cb (Ptrofs.unsigned co + O_INTERACT_TYPE)%Z = Some (Vint t) -> Int.unsigned t = INTERACT_POLE ->
  low_pole_obj m cb (Ptrofs.unsigned co)
  /\ exists base top y, In (base, top) WMotRLevel.wmotr_pole_list /\ (top + 160 <= 2424)%Z
       /\ Mem.load Mfloat32 m mb (Ptrofs.unsigned mo + O_POSY)%Z = Some (Vsingle y)
       /\ (IZR base - 161 <= R2 y <= IZR top)%R.
Proof.
  intros ge bm m mb mo n i cb co t Hw Hct Hob Lm Ln Hi Le Lt Ht.
  exact (PoleContact.collided_pole_low bm m mb mo n i cb co t Hct Hob Lm
           (obj_w_mario_hb ge bm m mb mo Hw Lm) Ln Hi Le Lt Ht).
Qed.

(* ---------------------------------------------------------------------- *)
(* The object world has CollSlots' fact (2026-12-24): Mario's object is a  *)
(* pool slot (ow_mario) and his four collided-object cells hold NULL or    *)
(* slots (ow_mcoll).  So whoever runs Mario's frame from an object-world   *)
(* memory can discharge HeightFrame.mario_hole's coll_slots premise.       *)
(* ---------------------------------------------------------------------- *)
Local Open Scope Z_scope.
Lemma coll_slots_obj_w : forall ge bm m, ObjWorld.obj_w ge bm m -> CollSlots.coll_slots bm m.
Proof.
  intros ge bm m (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & W).
  destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (k & Hk & Lg & Lm & _).
  assert (Rk : 0 <= k < ObjWorld.NSLOT).
  { destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W)
                0%nat ltac:(vm_compute; lia))) as (_ & Hall).
    exact (proj1 (Hall k Hk)). }
  unfold ObjWorld.slot_v in Lm. split.
  2: { intros a La Ha. destruct (proj2 (ObjWorld.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ W) a La Ha) as (k' & Hk' & Lu & _).
       exists pool, (Ptrofs.repr (k * ObjWorld.OSZ)), k'. split; [ exact Hk' | split; [ exact Lm | exact Lu ] ]. }
  intros mb mo L. rewrite Lm in L. injection L as <- <-.
  split; [ exists k; split; [ exact Rk | reflexivity ] | ].
  intros i v Hi Lv.
  destruct (ObjWorld.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ W k Rk Lg i Hi) as (v' & Lv' & Sv).
  rewrite Ptrofs.unsigned_repr in Lv.
  - change WMotRWorld.COLL_OFF with ObjWorld.O_COLLS in Lv.
    change WMotRWorld.OBJ_SPAN with ObjWorld.OSZ in Lv.
    rewrite Lv' in Lv. injection Lv as <-. exact Sv.
  - change ObjWorld.OSZ with 608. change Ptrofs.max_unsigned with 4294967295.
    unfold ObjWorld.NSLOT in Rk. lia.
Qed.
