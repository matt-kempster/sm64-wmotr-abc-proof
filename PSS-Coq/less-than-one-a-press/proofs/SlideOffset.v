(** Both generated slide-angle corrections. The interpreter below accepts
    only temporary assignments, conditionals and sequences. It uses
    CompCert's primitive operations and is checked against exec_stmt. *)
From Coq Require Import Bool List ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import SecondTurn YawControl.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module SlideOffset.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.

Fixpoint nth_stmt (n:nat) s :=
 match n,s with
 | O,Ssequence a _ => a
 | S j,Ssequence _ b => nth_stmt j b
 | _,_ => Sskip end.
Definition crop f :=
 Ssequence (nth_stmt 10 (fn_body f)) (nth_stmt 11 (fn_body f)).
Definition first := Sset J._newFacingDYaw (Etempvar J._facingDYaw tshort).
Lemma found : nth_stmt 10 (fn_body J.f_update_sliding_angle) = first.
Proof. reflexivity. Qed.
Lemma same : crop J.f_update_sliding_angle = crop U.f_update_sliding_angle.
Proof. reflexivity. Qed.

Section fragment.
Variable ge:genv.
Variable e:env.
Variable m:mem.
Fixpoint value (l:temp_env) (a:expr) : option val :=
 match a with
 | Econst_int n _ => Some (Vint n)
 | Etempvar i _ => l ! i
 | Ebinop op x y _ => match value l x,value l y with
   | Some u,Some v => sem_binary_operation ge op u (typeof x) v (typeof y) m
   | _,_ => None end
 | Eunop op x _ => match value l x with
   | Some u => sem_unary_operation op u (typeof x) m | _=>None end
 | Ecast x t => match value l x with
   | Some u => sem_cast u (typeof x) t m | _=>None end
 | _=>None end.
Fixpoint run l s : option temp_env :=
 match s with
 | Sskip => Some l
 | Sset i a => match value l a with
   | Some v => Some (PTree.set i v l) | _=> None end
 | Ssequence a b => match run l a with
   | Some v => run v b | _=> None end
 | Sifthenelse a b c => match value l a with
   | Some v => match bool_val v (typeof a) m with
     | Some true => run l b | Some false=>run l c | _=>None end
   | _=> None end
 | _ => None end.
Lemma eval l a v : value l a=Some v -> eval_expr ge e l m a v.
Proof.
 revert v. induction a;cbn [value];intros v H;try discriminate.
 - inversion H;subst;constructor.
 - apply eval_Etempvar;assumption.
 - destruct (value l a) eqn:V;[|discriminate]. eapply eval_Eunop;[apply IHa;reflexivity|exact H].
 - destruct (value l a1) eqn:V,(value l a2) eqn:W;try discriminate.
   eapply eval_Ebinop;[apply IHa1;reflexivity|apply IHa2;reflexivity|exact H].
 - destruct (value l a) eqn:V;[|discriminate]. eapply eval_Ecast;[apply IHa;reflexivity|exact H].
Qed.
Lemma exec l s l' : run l s=Some l' ->
 exec_stmt function_entry2 ge e l m s E0 l' m Out_normal.
Proof.
 revert l l'. induction s;cbn [run];intros ctx output H;try discriminate.
 - inversion H;subst;constructor.
 - destruct (value ctx e0) eqn:V;[|discriminate]. inversion H;subst.
   apply exec_Sset. now apply eval.
 - destruct (run ctx s1) eqn:V;[|discriminate].
   eapply exec_Sseq_1 with (t1:=E0) (t2:=E0);[apply IHs1;exact V|apply IHs2;exact H].
 - destruct (value ctx e0) eqn:V;[|discriminate].
   destruct (bool_val v (typeof e0) m) as [[]|] eqn:W;try discriminate;
   eapply exec_Sifthenelse;[apply eval;exact V|exact W|apply IHs1;exact H|
      apply eval;exact V|exact W|apply IHs2;exact H].
Qed.
Lemma unique_value l a v v' :
 value l a=Some v -> eval_expr ge e l m a v' -> v'=v.
Proof.
 revert v v'. induction a;cbn [value];intros v v' H E;try discriminate;
 inversion E;subst;try match goal with HH:eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion HH end;
 try congruence.
 - destruct (value l a) eqn:V;[|discriminate].
   match goal with HH:eval_expr _ _ _ _ a ?vv |- _ =>
     specialize (IHa _ _ eq_refl HH) end. congruence.
 - destruct (value l a1) eqn:V,(value l a2) eqn:W;try discriminate.
   match goal with H1:eval_expr _ _ _ _ a1 _, H2:eval_expr _ _ _ _ a2 _ |- _ =>
     specialize (IHa1 _ _ eq_refl H1);specialize (IHa2 _ _ eq_refl H2) end. congruence.
 - destruct (value l a) eqn:V;[|discriminate].
   match goal with HH:eval_expr _ _ _ _ a ?vv |- _ =>
     specialize (IHa _ _ eq_refl HH) end. congruence.
Qed.
Lemma unique l s out :
 run l s=Some out -> forall t l' m' y,
 exec_stmt function_entry2 ge e l m s t l' m' y ->
 (l'=out /\ m'=m /\ t=E0 /\ y=Out_normal).
Proof.
 revert l out. induction s;cbn [run];intros ctx dst H t0 next m' y E;try discriminate;
 inversion E;subst.
 - inversion H;auto.
 - destruct (value ctx e0) eqn:V;[|discriminate]. inversion H;subst.
   match goal with H1:eval_expr _ _ _ _ _ _ |- _ =>
   pose proof (unique_value _ _ _ _ V H1);subst end. auto.
 - destruct (run ctx s1) eqn:V;[|discriminate].
   match goal with H1:exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
     destruct (IHs1 _ _ V _ _ _ _ H1) as [AL [AM [AT _]]] end;subst.
   cbn. eapply IHs2;eassumption.
 - destruct (run ctx s1) eqn:V;[|discriminate].
   match goal with H1:exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
     destruct (IHs1 _ _ V _ _ _ _ H1) as [_ [_ [_ O]]] end. contradiction.
 - destruct (value ctx e0) eqn:V;[|discriminate].
   match goal with H1:eval_expr _ _ _ _ _ _ |- _ =>
   pose proof (unique_value _ _ _ _ V H1);subst end.
   match goal with B:bool_val _ _ _ = Some ?b |- _ =>
     rewrite B in H;destruct b;[eapply IHs1|eapply IHs2];eassumption end.
Qed.
End fragment.
Definition num k := Econst_int (Int.repr k) tint.
Definition literal k := if k <? 0 then Eunop Oneg (num (-k)) tint else num k.
Definition cur := J._newFacingDYaw.
Definition at_id t := Etempvar t tint.
Definition test t op k := Ebinop op (at_id t) (literal k) tint.
Definition guard tmp low op high yes no :=
 Ssequence (Sifthenelse (test cur Ogt low)
   (Sset tmp (Ecast (test cur op high) tbool)) (Sset tmp (num 0)))
  (Sifthenelse (at_id tmp) yes no).
Definition adjust tmp (incr:bool) k :=
 Ssequence (Ssequence
  (Sset tmp (Ecast (Ebinop (if incr then Oadd else Osub) (at_id cur) (num 512) tint) tint))
  (Sset cur (at_id tmp)))
 (Sifthenelse (test tmp (if incr then Ogt else Olt) k)
   (Sset cur (literal k)) Sskip).
Definition tree :=
 guard J._t'11 0 Ole 16384 (adjust J._t'4 false 0)
  (guard J._t'10 (-16384) Olt 0 (adjust J._t'5 true 0)
   (guard J._t'9 16384 Olt 32768 (adjust J._t'6 true 32768)
    (guard J._t'8 (-32768) Olt (-16384) (adjust J._t'7 false (-32768)) Sskip))).
Lemma tree_ok : crop J.f_update_sliding_angle=Ssequence first tree.
Proof. reflexivity. Qed.

Definition vi z := Vint (Int.repr z).
Definition vs (b:bool) := if b then Vint Int.one else Vint Int.zero.
Definition normal z := -65536<=z<=65536.
Lemma signed z : normal z -> Int.signed (Int.repr z) = z.
Proof. intros H. apply Int.signed_repr. change (-2147483648 <= z <= 2147483647).
 unfold normal in H;lia. Qed.
Lemma lt a b : normal a -> normal b ->
 Int.lt (Int.repr a) (Int.repr b)=(a <? b).
Proof.
 intros A B. unfold Int.lt. rewrite !signed by assumption.
 destruct (Coqlib.zlt a b);symmetry;[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Section calc.
Variable ge:genv.
Variable m:mem.
Definition result l s :=
 match run ge m l s with Some l' => l' ! cur | None=>None end.
Lemma constant l k : value ge m l (literal k)=Some (vi k).
Proof.
 unfold literal,vi,num. destruct (k <? 0);[|reflexivity].
 change (Some (Vint (Int.neg (Int.repr (-k))))=Some (Vint (Int.repr k))).
 rewrite Int.neg_repr,Z.opp_involutive;reflexivity.
Qed.
Lemma typ k : typeof (literal k)=tint.
Proof. unfold literal. destruct (k <? 0);reflexivity. Qed.
Definition rel op a b :=
 match op with Olt=>a <? b | Ogt=>b <? a | _=>a <=? b end.
Lemma tested l t a op b : l ! t=Some (vi a) -> normal a -> normal b ->
 (op=Olt \/ op=Ogt \/ op=Ole) ->
 value ge m l (test t op b)=Some (vs (rel op a b)).
Proof.
 intros T A B R. unfold test,at_id. cbn [value].
 rewrite T,constant,typ. cbn [typeof].
 destruct R as [-> | [-> | ->]].
 - change (Some (Val.of_bool (Int.lt (Int.repr a) (Int.repr b)))=Some (vs (a <? b))).
   rewrite lt by assumption. destruct (a <? b);reflexivity.
 - change (Some (Val.of_bool (Int.lt (Int.repr b) (Int.repr a)))=Some (vs (b <? a))).
   rewrite lt by assumption. destruct (b <? a);reflexivity.
 - change (Some (Val.of_bool (negb (Int.lt (Int.repr b) (Int.repr a))))=Some (vs (a <=? b))).
   rewrite lt, Z.leb_antisym by assumption. destruct (b <? a);reflexivity.
Qed.
Lemma guard_ok l q a b op d yes no :
 l ! cur=Some (vi d) -> normal d -> normal a -> normal b ->
 (op=Olt \/ op=Ole) ->
 let bit:=(a <? d) && rel op d b in
 result l (guard q a op b yes no) =
 result (PTree.set q (vs bit) l) (if bit then yes else no).
Proof.
 intros D N A B K. unfold result,guard. cbn [run].
 assert (C:value ge m l (Ecast (test cur op b) tbool)=Some (vs (rel op d b))).
 { change ((match value ge m l (test cur op b) with
    | Some v=>sem_cast v tint tbool m | None=>None end)=Some (vs (rel op d b))).
   rewrite (tested l _ _ op _ D N B ltac:(intuition)).
   destruct (rel op d b);reflexivity. }
 rewrite (tested l _ _ Ogt _ D N A ltac:(auto)),C.
 cbn [typeof test rel]. cbv zeta.
 assert (G:forall n, value ge m (PTree.set q n l) (at_id q)=Some n)
   by (intro n;apply PTree.gss).
 destruct (a <? d), (rel op d b);cbn [andb];
 try change (bool_val (vs true) tint m) with (Some true);
 try change (bool_val (vs false) tint m) with (Some false);
 try change (value ge m l (num 0)) with (Some (vs false));
 cbn beta iota;rewrite G;reflexivity.
Qed.
Definition add (b:bool) d := if b then d+512 else d-512.
Definition cap (b:bool) k d := if b then Z.min k (d+512) else Z.max k (d-512).
Lemma turn l (b:bool) d : l ! cur=Some (vi d) -> normal d ->
 value ge m l (Ecast (Ebinop (if b then Oadd else Osub) (at_id cur) (num 512) tint) tint)=
 Some (vi (add b d)).
Proof.
 intros V N. unfold at_id, num. cbn [value]. rewrite V.
 destruct b.
 - change (Some (Vint (Int.add (Int.repr d) (Int.repr 512)))=Some (vi (d+512))).
   rewrite Int.add_signed,!signed by (try assumption;unfold normal;lia).
   reflexivity.
 - change (Some (Vint (Int.sub (Int.repr d) (Int.repr 512)))=Some (vi (d-512))).
   rewrite Int.sub_signed,!signed by (try assumption;unfold normal;lia).
   reflexivity.
Qed.
Lemma adjust_ok l q d b k :
 l ! cur=Some (vi d) -> q<>cur -> -32768<=d<=32767 -> normal k ->
 result l (adjust q b k)=Some (vi (cap b k d)).
Proof.
 intros V Q D K. unfold adjust,result. cbn [run].
 rewrite (turn _ _ d V ltac:(unfold normal;lia)).
 assert (R:forall n,value ge m (PTree.set q n l) (at_id q)=Some n)
   by (intro n;apply PTree.gss).
 rewrite R.
 set (z:=PTree.set cur (vi (add b d)) (PTree.set q (vi (add b d)) l)).
 assert (P:z ! q=Some (vi (add b d))).
 { unfold z. rewrite PTree.gso by assumption. apply PTree.gss. }
 assert (C:z ! cur=Some (vi (add b d))) by (unfold z;apply PTree.gss).
 assert (A:normal (add b d)) by (unfold add,normal;destruct b;lia).
 rewrite (tested _ _ _ (if b then Ogt else Olt) _ P A K ltac:(destruct b;auto)),constant.
 cbn [typeof test]. destruct b; cbn [cap rel add] in *.
 - destruct (k <? d+512) eqn:L.
   + apply Z.ltb_lt in L. rewrite Z.min_l by lia. apply PTree.gss.
   + apply Z.ltb_ge in L. rewrite Z.min_r by lia. exact C.
 - destruct (d-512 <? k) eqn:L.
   + apply Z.ltb_lt in L. rewrite Z.max_l by lia. apply PTree.gss.
   + apply Z.ltb_ge in L. rewrite Z.max_r by lia. exact C.
Qed.
Import SecondTurn YawControl.
Lemma tree_result l d :
 l ! cur=Some (vi d) -> -32768<=d<=32767 ->
 result l tree=Some (vi (adjusted d)).
Proof.
 intros H D. unfold adjusted,tree.
 assert (N:normal d) by (unfold normal;lia).
 Local Ltac choose b H N D d :=
  match goal with |- result ?a (guard ?q ?v ?op ?w ?yes ?no) = _ =>
    rewrite (guard_ok a q v w op d yes no H N ltac:(unfold normal;lia)
     ltac:(unfold normal;lia) ltac:(auto)) end;
  cbn [rel];destruct b;
  [match goal with |- result ?a (adjust ?q ?p ?k) = _ => apply (adjust_ok a q d p k) end;[rewrite PTree.gso by discriminate;exact H|discriminate|exact D|unfold normal;lia]
  |match goal with |- result ?ctx _ = _ =>
     let I:=fresh "I" in assert (I:ctx ! cur=Some (vi d)) by
      (rewrite PTree.gso by discriminate;exact H);clear H;rename I into H end].
 choose ((0 <? d) && (d <=? 16384)) H N D d.
 choose ((-16384 <? d) && (d <? 0)) H N D d.
 choose ((16384 <? d) && (d <? 32768)) H N D d.
 choose ((-32768 <? d) && (d <? -16384)) H N D d.
 exact H.
Qed.
End calc.

Definition executes f := forall ge e l m d,
 -32768<=d<=32767 ->
 l ! J._facingDYaw=Some (vi d) ->
 (exists l',exec_stmt function_entry2 ge e l m (crop f) E0 l' m Out_normal) /\
 (forall t l' m' y, exec_stmt function_entry2 ge e l m (crop f) t l' m' y ->
   l' ! cur=Some (vi (YawControl.adjusted d)) /\ m'=m /\ t=E0 /\ y=Out_normal).
Lemma runs f : crop f=Ssequence first tree -> executes f.
Proof.
 intros P ge e l m d D H.
 assert (R:result ge m l (crop f)=Some (vi (YawControl.adjusted d))).
 { rewrite P. unfold result, first. cbn [run value]. rewrite H.
   exact (tree_result ge m (PTree.set cur (vi d) l) d ltac:(apply PTree.gss) D). }
 unfold result in R. destruct (run ge m l (crop f)) as [ctx|] eqn:C;[|discriminate].
 split;[eexists;eapply exec;exact C|].
 intros t l' m' y E. destruct (unique ge e m _ _ _ C _ _ _ _ E) as [-> A]. auto.
Qed.

Import SecondTurn YawControl.
Lemma gap d : -32768<=d<=32767 ->
 -32768<=adjusted d<=32768 /\
 ((adjusted d= -16384 /\ d= -16384) \/
  adjusted d<= -16897 \/ -15871<=adjusted d).
Proof.
 intros D. unfold adjusted.
 repeat match goal with
 | |- context[if ?b then _ else _] =>
   let H:=fresh in destruct b eqn:H;
    [rewrite andb_true_iff in H;repeat rewrite Z.ltb_lt in H;
     try rewrite Z.leb_le in H;lia|rewrite andb_false_iff in H;repeat rewrite Z.ltb_ge in H;try rewrite Z.leb_gt in H]
 end. lia.
Qed.
Definition new_lock := forall h s q,
 short (h-s) <> -16384 ->
 short (slide (slide h s) q-q)= -16384 ->
 513<=Z.abs (short (q-s)).
Lemma needed : new_lock.
Proof.
 intros h s q Diff Got.
 unfold slide in *. set (u:=short (h-s)) in *.
 destruct (short_spec (h-s)) as [Range _]. fold u in Range.
 destruct (short_spec (s+adjusted u)) as [_ [k L]].
 set (v:=short (short (s+adjusted u)-q)) in *.
 destruct (short_spec (short (s+adjusted u)-q)) as [VD [j V]]. fold v in VD,V.
 destruct (short_spec (q+adjusted v)) as [_ [r T]].
 destruct (short_spec (short (q+adjusted v)-q)) as [_ [m R]].
 destruct (short_spec (q-s)) as [A [i I]].
 pose proof (gap u Range) as U. pose proof (gap v VD) as W. lia.
Qed.

Definition boundary := executes J.f_update_sliding_angle /\
 executes U.f_update_sliding_angle /\ new_lock.
Theorem checked : boundary.
Proof.
 split;[apply runs;exact tree_ok|]. split;[apply runs;rewrite <-same;exact tree_ok|exact needed].
Qed.
End SlideOffset.
Theorem slide_offset_checked : SlideOffset.boundary.
Proof. exact SlideOffset.checked. Qed.
