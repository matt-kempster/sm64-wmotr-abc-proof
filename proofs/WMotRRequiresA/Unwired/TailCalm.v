(* ======================================================================= *)
(* TailCalm.v -- cur_obj_update's last piece (room and far-away flags) sets  *)
(* or clears only bits 1 and 3 of activeFlags, so LidPlace.calm (bits 4 and  *)
(* 5 clear: a time stop freezes the slot) goes through it.  The walk is      *)
(* PostWalk's (LL_LF), with this relation in place of PostWalk.RL.           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjSelf PreKeep PostWalk FpuFloor RenderAnim.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module PW := PostWalk.
Module BS := PW.BS.
Module OH := PW.OH.
Module RA := RenderAnim.
Module PR := PreKeep.

Definition m48 : int := Int.repr 48.
Lemma se48 : forall w, Int.and (Int.sign_ext 16 w) m48 = Int.and w m48.
Proof.
  intros w. apply Int.same_bits_eq. intros i Hi. rewrite !Int.bits_and by exact Hi. rewrite Int.bits_sign_ext by lia.
  destruct (zlt i 16) as [L | L]; [ reflexivity | ].
  assert (E : Int.testbit m48 i = false).
  { unfold m48. rewrite Int.testbit_repr by exact Hi. apply Z.bits_above_log2; [ lia | ]. change (Z.log2 48) with 5. lia. }
  rewrite E, !andb_false_r. reflexivity.
Qed.
Lemma or48 : forall f c, Int.and f m48 = Int.zero -> Int.and c m48 = Int.zero -> Int.and (Int.or f c) m48 = Int.zero.
Proof. intros f c A B. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut m48 f), (Int.and_commut m48 c), A, B. reflexivity. Qed.
Lemma an48 : forall f c, Int.and f m48 = Int.zero -> Int.and (Int.and f c) m48 = Int.zero.
Proof. intros f c A. rewrite (Int.and_commut f c), Int.and_assoc, A. apply Int.and_zero. Qed.

Section WALK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Notation CURv := (Vptr pool (Ptrofs.repr oc)).
  Notation R0 := (PW.R0 go pool k0).
  Notation calm m := (LidPlace.calm m pool oc).
  Notation LDC := (BhvStep.ld_cur lp go pool oc Hgo).
  Definition R (m m1 : mem) : Prop := R0 m1 /\ (calm m -> calm m1).

  Lemma upd48 : forall r k rhs le m vr v0 v, le ! r = Some vr -> (k = 1 \/ k = 3) -> (rhs = PW.orR r k \/ rhs = PW.anR r k) ->
    eval_expr G empty_env le m rhs v0 -> sem_cast v0 (typeof rhs) tshort m = Some v ->
    exists f w, vr = Vint f /\ v = Vint w /\ (Int.and f m48 = Int.zero -> Int.and w m48 = Int.zero).
  Proof.
    intros r k rhs le m vr v0 v Hr Hk Hrhs He Hc. destruct Hrhs as [-> | ->]; unfold PW.orR, PW.anR in *; cbn [typeof] in Hc.
    - apply RA.ev_binop in He as (v1 & v2 & E1 & E2 & E3). apply RA.ev_temp in E1. rewrite Hr in E1. injection E1 as <-.
      apply RA.ev_binop in E2 as (v3 & v4 & F1 & F2 & F3). apply RA.ev_const in F1, F2. subst v3 v4. cbn [typeof] in *.
      destruct Hk as [-> | ->]; cbn in F3; injection F3 as <-;
        (destruct vr as [ | f | | | | ]; cbn in E3; try discriminate E3; injection E3 as <-; cbn in Hc; injection Hc as <-;
         exists f; eexists; split; [ reflexivity | split; [ reflexivity | ] ]; intros A; rewrite se48; apply or48; [ exact A | vm_compute; reflexivity ]).
    - apply RA.ev_binop in He as (v1 & v2 & E1 & E2 & E3). apply RA.ev_temp in E1. rewrite Hr in E1. injection E1 as <-.
      inv E2; [ | match goal with HL : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv HL end ].
      match goal with F : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in F as (v3 & v4 & F1 & F2 & F3) end.
      apply RA.ev_const in F1, F2. subst v3 v4. cbn [typeof] in *.
      destruct Hk as [-> | ->]; cbn in F3; injection F3 as <-;
        match goal with U : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in U; injection U as <- end;
        (destruct vr as [ | f | | | | ]; cbn in E3; try discriminate E3; injection E3 as <-; cbn in Hc; injection Hc as <-;
         exists f; eexists; split; [ reflexivity | split; [ reflexivity | ] ]; intros A; rewrite se48; apply an48; exact A).
  Qed.
  Lemma r0_st : forall m d v m1, R0 m -> Mem.store Mint16signed m pool (oc + d) v = Some m1 -> R0 m1.
  Proof.
    intros m d v m1 (C & V) S. split; [ | exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V) ].
    unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (fun E => Hpg (eq_sym E)) ].
  Qed.
  Lemma c_rmw : forall ce p q r l rv rhs le m t le' m' out, ObjSelf.cext G ce -> PW.rmw_ok ce p q r l rv rhs ->
    R0 m -> xs le m (PW.RMW p q r l rv rhs) t le' m' out -> R m m'.
  Proof.
    intros ce p q r l rv rhs le m t le' m' out Hce (Tl & Npr & Hc) HR H. unfold PW.RMW in H.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply RA.set_inv in X1 as (vr & Er & -> & -> & _).
    set (le2 := PTree.set q CURv (PTree.set p CURv le)) in *.
    assert (Hp : (PTree.set r vr le2) ! p = Some CURv).
    { rewrite PTree.gso by exact Npr. unfold le2. destruct (peq p q) as [-> | N]; [ apply PTree.gss | rewrite PTree.gso by exact N; apply PTree.gss ]. }
    assert (Ta : access_mode (typeof l) = By_value Mint16signed) by (rewrite Tl; reflexivity).
    destruct Hc as [Hl | (Hl & Hv & Tv & k & Hk & Hrhs)].
    - destruct (PW.own_st lp go pool k0 Hgo Hk0 Hpool _ _ _ _ _ _ _ _ _ _ _ _ Hce Hp Hl ltac:(unfold OW.OSZ; lia) Ta H) as (v0 & v & _ & _ & S).
      split; [ exact (r0_st _ _ _ _ HR S) | ]. intros (g & L & A). exists g. split; [ | exact A ].
      rewrite (PW.ld_same _ _ _ _ _ _ _ _ S); [ exact L | cbn [size_chunk]; clear; lia ].
    - destruct (PW.own_st lp go pool k0 Hgo Hk0 Hpool _ _ _ _ _ _ _ _ _ _ _ _ Hce Hp Hl ltac:(unfold OW.OSZ; lia) Ta H) as (v0 & v & He & Hcst & S).
      split; [ exact (r0_st _ _ _ _ HR S) | ]. intros (g & L & A). rewrite Tl in Hcst.
      assert (Lr : Mem.load Mint16signed m pool (oc + 116) = Some vr)
        by (refine (PW.own_ld lp go pool k0 Hgo Hk0 Hpool ce q rv 116 _ le2 m vr Hce _ Hv _ _ Er); [ apply PTree.gss | unfold OW.OSZ; lia | rewrite Tv; reflexivity ]).
      destruct (upd48 r k rhs _ m vr v0 v (PTree.gss _ _ _) Hk Hrhs He Hcst) as (f & w & -> & -> & B).
      rewrite Lr in L. injection L as ->. eexists. split; [ rewrite (Mem.load_store_same _ _ _ _ _ _ S); reflexivity | ].
      rewrite se48. exact (B A).
  Qed.
  Lemma r_t : forall a b c, R a b -> R b c -> R a c.
  Proof. intros a b c (_ & A) (B & C). split; [ exact B | auto ]. Qed.
  Notation ceO_cext := (PW.ceO_cext lp H12).
  Lemma c_lok : forall ce s, PW.LOK PW.ceO PW.resO ce s -> ObjSelf.cext G ce -> forall le m t le' m' out, R0 m -> xs le m s t le' m' out -> R m m'.
  Proof.
    intros ce s HL. induction HL; intros Hce le m tr le' m' out HR HX.
    - exact (c_rmw _ _ _ _ _ _ _ _ _ _ _ _ _ Hce H HR HX).
    - apply RA.skip_inv in HX as (-> & _). split; auto.
    - apply RA.set_inv in HX as (v & _ & _ & -> & _). split; auto.
    - apply RA.seq_inv in HX as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)]; [ | exact (IHHL1 Hce _ _ _ _ _ _ HR X1) ].
      pose proof (IHHL1 Hce _ _ _ _ _ _ HR X1) as R1. exact (r_t _ _ _ R1 (IHHL2 Hce _ _ _ _ _ _ (proj1 R1) X2)).
    - apply RA.if_inv in HX as (v & [|] & _ & _ & X); [ exact (IHHL1 Hce _ _ _ _ _ _ HR X) | exact (IHHL2 Hce _ _ _ _ _ _ HR X) ].
    - destruct (PW.call_body lp H12 _ _ _ _ _ _ _ _ _ _ H H0 H1 HX) as (? & ? & ? & X). exact (IHHL ceO_cext _ _ _ _ _ _ HR X).
  Qed.
  Lemma c_lf : forall ce s, PW.LF PW.ceO PW.resO ce s -> ObjSelf.cext G ce -> forall le m t le' m' out, R0 m -> xs le m s t le' m' out ->
    calm m -> calm m'.
  Proof.
    intros ce s HL. induction HL; intros Hce le m tr le' m' out HR HX C.
    - exact (proj2 (c_lok _ _ H Hce _ _ _ _ _ _ HR HX) C).
    - apply RA.seq_inv in HX as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)]; [ | exact (proj2 (c_lok _ _ H Hce _ _ _ _ _ _ HR X1) C) ].
      destruct (c_lok _ _ H Hce _ _ _ _ _ _ HR X1) as (R1 & K). exact (IHHL Hce _ _ _ _ _ _ R1 X2 (K C)).
    - apply RA.if_inv in HX as (v & [|] & _ & _ & X); [ exact (IHHL1 Hce _ _ _ _ _ _ HR X C) | exact (IHHL2 Hce _ _ _ _ _ _ HR X C) ].
    - apply PR.sq in HX as (? & ? & ? & ? & X1 & X2); [ | reflexivity ].
      apply RA.set_inv in X1 as (v & _ & -> & -> & _).
      apply RA.assign_inv in X2 as (b & o & bf & v0 & v1 & HL & _ & Hcv & Hs & _ & _).
      inv HL; [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ].
      pose proof (RA.store_by_value _ tshort _ _ _ _ _ _ Mint16signed eq_refl eq_refl Hs) as S. destruct C as (g & L & A). exists g. split; [ | exact A ].
      rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; intros E; subst ].
      match goal with K : Genv.find_symbol _ id = Some _ |- _ => pose proof (Genv.genv_vars_inj G _ _ K Hpool) as E end. subst id.
      cbn [PW.CTRS In] in H. destruct H as [H | [H | []]]; vm_compute in H; discriminate H.
    - destruct (PW.call_body lp H12 _ _ _ _ _ _ _ _ _ _ H H0 H1 HX) as (? & ? & ? & X). exact (IHHL ceO_cext _ _ _ _ _ _ HR X C).
  Qed.
  Theorem last_calm : forall le m t le' m' out, R0 m -> xs le m PW.LL t le' m' out -> calm m -> calm m'.
  Proof using All. exact (c_lf _ _ PW.LL_LF (PW.ceB_cext lp H12)). Qed.
End WALK.
