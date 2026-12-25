(* ====================================================================== *)
(* PostWalk.v -- UNWIRED: what the code of cur_obj_update after the       *)
(* script loop (BhvStep.COU_POST) does to memory, from any temps.         *)
(*   P0   the action timer counts, and resets when the action changed      *)
(*        (fields 51, 50, 65; no pointer stored);                          *)
(*   MID  the flag-gated copies, moves and matrix calls;                   *)
(*   L    the render flags and activeFlags (bit 0 kept), then at most one  *)
(*        room counter.                                                    *)
(* ====================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script math_util object_helpers.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjSelf ObjFrame ObjLoop SlotHole PreKeep ObjPhase ObjRows
  EnvSwap FpuFloor RenderAnim NvTab SpawnNv.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs.WMotRRequiresA.Unwired Require TailFoot TailPe.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module RA := RenderAnim.
Module PR := PreKeep.
Notation NoP := (fun _ : block => False).
Notation pOBJ := (tptr (Tstruct BS._Object noattr)).
Notation CURe := (Evar BS._gCurrentObject pOBJ).
Notation rwS := (PR.RW BS._asS32 tint).
Notation stS := (PR.STO BS._asS32 tint).

(* ---------------------------------------------------------------------- *)
(* 1. The shape.                                                           *)
(* ---------------------------------------------------------------------- *)
Definition TIM : statement :=
  Ssequence (Sset BS._t'43 CURe) (Ssequence (Sset BS._t'44 (rwS BS._t'43 51))
    (Sifthenelse (Ebinop Olt (Etempvar BS._t'44 tint) (Econst_int (Int.repr 1073741823) tint) tint)
      (Ssequence (Sset BS._t'45 CURe) (Ssequence (Sset BS._t'46 CURe) (Ssequence (Sset BS._t'47 (rwS BS._t'46 51))
        (Sassign (rwS BS._t'45 51) (Ebinop Oadd (Etempvar BS._t'47 tint) (Econst_int (Int.repr 1) tint) tint))))) Sskip)).
Definition RST2 : statement :=
  Ssequence (Ssequence (stS BS._t'42 51 (Econst_int (Int.repr 0) tint)) (stS BS._t'41 50 (Econst_int (Int.repr 0) tint)))
    (Ssequence (Sset BS._t'38 CURe) (Ssequence (Sset BS._t'39 CURe)
      (Ssequence (Sset BS._t'40 (rwS BS._t'39 49)) (Sassign (rwS BS._t'38 65) (Etempvar BS._t'40 tint))))).
Definition ACT2 : statement :=
  Ssequence (Sset BS._t'34 CURe) (Ssequence (Sset BS._t'35 (rwS BS._t'34 49))
    (Ssequence (Sset BS._t'36 CURe) (Ssequence (Sset BS._t'37 (rwS BS._t'36 65))
      (Sifthenelse (Ebinop One (Etempvar BS._t'35 tint) (Etempvar BS._t'37 tint) tint) RST2 Sskip)))).
Definition SETF : statement :=
  Ssequence (Sset BS._t'32 CURe) (Ssequence (Sset BS._t'33 (PR.RW BS._asU32 tuint BS._t'32 1))
    (Sset BS._objFlags (Ecast (Ecast (Etempvar BS._t'33 tuint) tshort) tshort))).

Fixpoint items (s : statement) : list statement := match s with Ssequence a b => a :: items b | _ => [s] end.
Definition sqs (l : list statement) (z : statement) : statement := fold_right Ssequence z l.
Definition ITS : list statement := Eval vm_compute in items BhvStep.COU_POST.
Definition MIDs : list statement := firstn 7 (skipn 3 ITS).
Definition LL : statement := Eval vm_compute in Ssequence (nth 10 ITS Sskip) (Ssequence (nth 11 ITS Sskip) (nth 12 ITS Sskip)).
Lemma post_shape : BhvStep.COU_POST = Ssequence TIM (Ssequence ACT2 (Ssequence SETF (sqs MIDs LL))).
Proof. vm_compute. reflexivity. Qed.
Lemma post_nofv : EnvSwap.s_nofv BS._filler BhvStep.COU_POST = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mids_plain : forallb ObjLoop.plain MIDs = true.
Proof. vm_compute. reflexivity. Qed.

Ltac tne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.

Lemma ld_same : forall ch ch1 m b z v m1 z1, Mem.store ch m b z v = Some m1 -> z1 + size_chunk ch1 <= z \/ z + size_chunk ch <= z1 ->
  Mem.load ch1 m1 b z1 = Mem.load ch1 m b z1.
Proof. intros. eapply Mem.load_store_other; [ eassumption | right; assumption ]. Qed.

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
  Notation cur := (BhvStep.cur go pool oc).
  Notation CURv := (Vptr pool (Ptrofs.repr oc)).

  Lemma sqs_split : forall l z le m t le' m' out, forallb ObjLoop.plain l = true -> xs le m (sqs l z) t le' m' out ->
    exists t1 le1 m1 t2, xs le m (sqs l Sskip) t1 le1 m1 Out_normal /\ xs le1 m1 z t2 le' m' out.
  Proof using Type.
    induction l as [| a l IH]; intros z le m t le' m' out Hp H; cbn [sqs fold_right] in *.
    - exists E0, le, m, t. split; [ constructor | exact H ].
    - cbn [forallb] in Hp. apply andb_prop in Hp as [P1 P2].
      apply PR.sq in H as (t1 & le1 & m1 & t2 & X1 & X2); [ | exact P1 ].
      destruct (IH _ _ _ _ _ _ _ P2 X2) as (t3 & le2 & m2 & t4 & X3 & X4).
      exists (t1 ** t3), le2, m2, t4. split; [ eapply exec_Sseq_1; eassumption | exact X4 ].
  Qed.

  (* ---- 2. the timer ---- *)
  Definition TH (i : Z) : Prop := 336 <= i < 344 \/ 396 <= i < 400.
  Definition RUN (m m1 : mem) : Prop := PR.CH pool k0 TH NoP m m1 /\ cur m1 /\ Mem.valid_block m1 pool.
  Definition R0 (m : mem) : Prop := cur m /\ Mem.valid_block m pool.

  Lemma run0 : forall m, R0 m -> RUN m m.
  Proof using Type. intros m (A & B). exact (conj (PR.ch_refl _ _ _ _ m) (conj A B)). Qed.
  Lemma run_t : forall a b c, RUN a b -> RUN b c -> RUN a c.
  Proof using Type. intros a b c (A & _) (B & C). exact (conj (PR.ch_trans _ _ _ _ _ _ _ A B) C). Qed.
  Lemma run_st : forall m off v m1, R0 m -> Mem.store Mint32 m pool (oc + off) v = Some m1 ->
    (forall i, off <= i < off + 4 -> TH i) -> (exists i, v = Vint i) -> RUN m m1.
  Proof using Hpg.
    intros m off v m1 (C & V) S Hh (i & ->). split; [ | split ].
    - apply (PR.ch_store pool k0 TH NoP Mint32 m off (Vint i) m1 S); [ exact Hh | exact I ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (fun E => Hpg (eq_sym E)) ].
    - exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V).
  Qed.

  Notation LDC := (BhvStep.ld_cur lp go pool oc Hgo).
  Notation LDRW := (PR.ld_rw lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp).
  Notation STRW := (PR.st_rw lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp).

  Notation t1of t := (if Int.lt t (Int.repr OW.TCAP) then Int.add t Int.one else t).

  Lemma tim_step : forall le m t le' m' out, R0 m -> xs le m TIM t le' m' out ->
    RUN m m' /\ forall a p t0, OW.can_apt m pool oc a p t0 -> OW.can_apt m' pool oc a p (t1of t0).
  Proof using All.
    intros le m t le' m' out HR H. unfold TIM in H. pose proof (proj1 HR) as Hc.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vt & Lt & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 51)) with (oc + OW.O_TIMER) in Lt.
    apply RA.if_inv in H as (v & b & Hv & Bv & H).
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    apply RA.ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
    apply RA.ev_const in E2. subst v2. cbn [typeof] in E3, Bv.
    assert (Bt : forall t0, vt = Vint t0 -> b = Int.lt t0 (Int.repr OW.TCAP)).
    { intros t0 ->. cbn in E3. injection E3 as <-. change (Int.repr OW.TCAP) with (Int.repr 1073741823).
      destruct (Int.lt t0 (Int.repr 1073741823)); cbn in Bv; injection Bv as <-; reflexivity. }
    destruct b.
    2: { apply RA.skip_inv in H as (-> & _). split; [ exact (run0 _ HR) | ].
         intros a p t0 (A1 & A2 & A3). rewrite A3 in Lt. injection Lt as <-. rewrite <- (Bt t0 eq_refl). exact (conj A1 (conj A2 A3)). }
    match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ => generalize dependent L end. intros le0 H.
    clear E3 Bv.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vt' & Lt' & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 51)) with (oc + OW.O_TIMER) in Lt'. rewrite Lt in Lt'. injection Lt' as <-.
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | lia | rewrite !PTree.gso, PTree.gss by tne; reflexivity ].
    apply RA.ev_binop in He as (v1 & v2 & F1 & F2 & F3).
    apply RA.ev_temp in F1. rewrite PTree.gss in F1. injection F1 as <-.
    apply RA.ev_const in F2. subst v2. cbn [typeof] in F3, Hcw.
    assert (Vt : exists t0, vt = Vint t0) by (destruct vt; cbn in F3; try discriminate F3; eexists; reflexivity).
    destruct Vt as (t0 & ->). cbn in F3. injection F3 as <-. cbn in Hcw. injection Hcw as <-.
    split; [ apply (run_st m _ _ m' HR S); [ unfold TH; intros; lia | eexists; reflexivity ] | ].
    intros a p t2 (A1 & A2 & A3). rewrite A3 in Lt. injection Lt as ->. rewrite <- (Bt t0 eq_refl).
    split; [ | split ].
    - rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact A1 | unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia ].
    - rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact A2 | unfold OW.O_PREVACT, RAW_OFF; cbn [size_chunk]; lia ].
    - exact (Mem.load_store_same _ _ _ _ _ _ S).
  Qed.

  Lemma sto_i : forall p k i le m t le' m' out, 0 <= k < 80 -> (forall j, 136 + 4 * k <= j < 136 + 4 * k + 4 -> TH j) ->
    R0 m -> xs le m (stS p k (Econst_int i tint)) t le' m' out ->
    Mem.store Mint32 m pool (oc + (136 + 4 * k)) (Vint i) = Some m' /\ RUN m m' /\ le' = PTree.set p CURv le.
  Proof using All.
    intros p k i le m t le' m' out Hk Hh HR H. unfold PR.STO in H.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | exact Hk | apply PTree.gss ].
    apply RA.ev_const in He. subst w0. cbn in Hcw. injection Hcw as <-.
    split; [ exact S | split; [ | reflexivity ] ]. apply (run_st m _ _ m' HR S); [ intros j Hj; apply Hh; lia | eexists; reflexivity ].
  Qed.

  Lemma act_step : forall le m t le' m' out, R0 m -> xs le m ACT2 t le' m' out ->
    RUN m m' /\ forall a p t0, OW.can_apt m pool oc a p t0 ->
      OW.can_apt m' pool oc a (if Int.eq a p then p else a) (if Int.eq a p then t0 else Int.zero).
  Proof using All.
    intros le m t le' m' out HR H. unfold ACT2 in H. pose proof (proj1 HR) as Hc.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (va & La & -> & ->); [ | lia | apply PTree.gss ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vp & Lp & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 49)) with (oc + OW.O_ACTION) in La. change (oc + (136 + 4 * 65)) with (oc + OW.O_PREVACT) in Lp.
    apply RA.if_inv in H as (v & b & Hv & Bv & H).
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    apply RA.ev_temp in E1. rewrite !PTree.gso, PTree.gss in E1 by tne. injection E1 as <-.
    apply RA.ev_temp in E2. rewrite PTree.gss in E2. injection E2 as <-. cbn [typeof] in E3, Bv.
    assert (Bt : forall a p, va = Vint a -> vp = Vint p -> b = negb (Int.eq a p)).
    { intros a p -> ->. cbn in E3. injection E3 as <-.
      destruct (Int.eq a p); cbn in Bv; injection Bv as <-; reflexivity. }
    destruct b.
    2: { apply RA.skip_inv in H as (-> & _). split; [ exact (run0 _ HR) | ].
         intros a p t0 (A1 & A2 & A3). rewrite A1 in La. rewrite A2 in Lp. injection La as <-. injection Lp as <-.
         pose proof (Bt a p eq_refl eq_refl) as B. symmetry in B. apply negb_false_iff in B. rewrite B. exact (conj A1 (conj A2 A3)). }
    destruct (PR.one_int lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp _ _ _ _ E3 Bv) as (a & p & -> & -> & Nap). clear E3 Bv.
    match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ => generalize dependent L end. intros le0 H.
    unfold RST2 in H.
    apply PR.sq in H as (? & ? & m1 & ? & Y1 & H); [ | reflexivity ].
    apply PR.sq in Y1 as (? & ? & m2 & ? & Y1 & Y2); [ | reflexivity ].
    apply sto_i in Y1 as (S1 & R1 & ->); [ | lia | unfold TH; intros; lia | exact HR ].
    apply sto_i in Y2 as (S2 & R2 & ->); [ | lia | unfold TH; intros; lia | exact (proj2 R1) ].
    pose proof (proj1 (proj2 R2)) as Hc'.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc' ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc' ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (va' & La' & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 49)) with (oc + OW.O_ACTION) in La'.
    assert (LA2 : Mem.load Mint32 m1 pool (oc + OW.O_ACTION) = Some (Vint a)).
    { rewrite (ld_same _ _ _ _ _ _ _ _ S2), (ld_same _ _ _ _ _ _ _ _ S1) by (unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia). exact La. }
    rewrite LA2 in La'. injection La' as <-.
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | lia | rewrite !PTree.gso, PTree.gss by tne; reflexivity ].
    apply RA.ev_temp in He. rewrite PTree.gss in He. injection He as <-. cbn in Hcw. injection Hcw as <-.
    split.
    - apply (run_t _ m1); [ exact (run_t _ _ _ R1 R2) | ].
      apply (run_st m1 _ _ m' (proj2 R2) S); [ unfold TH; intros; lia | eexists; reflexivity ].
    - intros a1 p1 t0 (A1 & A2 & A3). rewrite A1 in La. rewrite A2 in Lp. injection La as ->. injection Lp as ->.
      rewrite (Int.eq_false _ _ Nap). split; [ | split ].
      + rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact LA2 | unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia ].
      + exact (Mem.load_store_same _ _ _ _ _ _ S).
      + rewrite (ld_same _ _ _ _ _ _ _ _ S), (ld_same _ _ _ _ _ _ _ _ S2) by (unfold OW.O_TIMER, RAW_OFF; cbn [size_chunk]; lia).
        exact (Mem.load_store_same _ _ _ _ _ _ S1).
  Qed.
End WALK.
