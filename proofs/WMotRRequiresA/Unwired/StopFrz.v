(* ======================================================================= *)
(* StopFrz.v -- a time stop leaves a frozen object alone.                   *)
(*   frz_tests  update_objects_during_time_stop's tests, for a slot with    *)
(*              LidPlace.frz that is not Mario's, leave _unfrozen at 0      *)
(*   frz_body   so the whole loop body is the store to gCurrentObject and   *)
(*              the store to the slot's graph flags                         *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Globalenvs Events
  Cop Ctypes Clight ClightBigstep Clightdefs.
From compcert Require Linking.
From SM64.Generated Require object_list_processor behavior_script platform_displacement.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop ObjStep BhvStep RenderAnim PlatformWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module RA := RenderAnim.
Module OLP := object_list_processor.
Module BS := behavior_script.

Section FRZ.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation xs := (exec_stmt function_entry2 G empty_env).

Lemma cenv_pd : forall id co, (prog_comp_env platform_displacement.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. exact (proj2 (linked12_LO_platform_displacement lp H12)). Qed.
Lemma fo_af : forall co, (genv_cenv G) ! OLP._Object = Some co -> field_offset G OLP._activeFlags (co_members co) = OK (116, Full).
Proof. apply (RA.fo_ok_lift (prog_comp_env OLP.prog)); [ vm_compute; reflexivity | exact (ObjLoop.cenv_olp lp H12) ]. Qed.
Lemma uo_u : forall co, (genv_cenv G) ! OLP.__764 = Some co -> union_field_offset G OLP._asU32 (co_members co) = OK (0, Full).
Proof. apply (PlatformWalk.ufo_ok_lift (prog_comp_env OLP.prog)); [ vm_compute; reflexivity | exact (ObjLoop.cenv_olp lp H12) ]. Qed.

(* two pure statements in a row, one memory *)
Lemma pseq : forall a b le m t le' m' out, ObjStep.pure (Ssequence a b) = true -> xs le m (Ssequence a b) t le' m' out ->
  exists t1 t2 le1, xs le m a t1 le1 m Out_normal /\ xs le1 m b t2 le' m Out_normal.
Proof.
  intros a b le m t le' m' out P H. destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P H) as (-> & ->).
  cbn [ObjStep.pure] in P. apply andb_prop in P as (Pa & Pb).
  apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (_ & Xn)]; [ | contradiction (Xn eq_refl) ].
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ Pa X1) as (-> & _). eauto.
Qed.
Lemma bool_and0 : forall i k ty m b, Int.and i k = Int.zero -> ty = tuint \/ ty = tint -> bool_val (Vint (Int.and i k)) ty m = Some b -> b = false.
Proof.
  intros i k ty m b E T H. rewrite E in H. destruct T as [-> | ->]; cbn in H; injection H as <-; reflexivity.
Qed.

Variables go pool gmo : block.
Hypothesis Sgo : Genv.find_symbol G BS._gCurrentObject = Some go.
Hypothesis Sgm : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Variables (k km : Z) (m : mem).
Hypothesis Hk : 0 <= k < OW.NSLOT.
Hypothesis Hkm : 0 <= km < OW.NSLOT.
Hypothesis Nk : k <> km.
Hypothesis Hc : BhvStep.cur go pool (k * OW.OSZ) m.
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km).
Hypothesis Fz : LidPlace.frz m pool (k * OW.OSZ).

Lemma ofs_at : forall d, 0 <= d <= 608 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr d)) = k * OW.OSZ + d.
Proof.
  intros d Hd. unfold OW.OSZ, OW.NSLOT in *. rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity;
    change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia.
Qed.

Theorem frz_tests : forall le t1 le1 m1 o1 t2 le2 m2 o2,
  xs le m (nth 1 ObjStep.TSL Sskip) t1 le1 m1 o1 -> xs le1 m1 (nth 2 ObjStep.TSL Sskip) t2 le2 m2 o2 ->
  le2 ! OLP._unfrozen = Some (Vint Int.zero).
Proof.
  intros le t1 le1 m1 o1 t2 le2 m2 o2 X1 X2. destruct ObjStep.ts_pure as (P1 & P2).
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X1) as (-> & _).
  let s := eval cbv -[Int.repr] in (nth 1 ObjStep.TSL Sskip) in change (nth 1 ObjStep.TSL Sskip) with s in X1.
  apply RA.set_inv in X1 as (v & Ev & -> & _ & _). apply RA.ev_const in Ev. subst v.
  match type of X2 with exec_stmt _ _ _ ?l _ _ _ _ _ _ => change l with (PTree.set OLP._unfrozen (Vint Int.zero) le) in X2 end.
  revert P2 X2. let s := eval cbv -[Int.repr] in (nth 2 ObjStep.TSL Sskip) in change (nth 2 ObjStep.TSL Sskip) with s. intros P2 X2.
  assert (U : (PTree.set OLP._unfrozen (Vint Int.zero) le) ! OLP._unfrozen = Some (Vint Int.zero)) by apply PTree.gss.
  revert U X2. generalize (PTree.set OLP._unfrozen (Vint Int.zero) le). clear le. intros le U X2.
  destruct (pseq _ _ _ _ _ _ _ _ P2 X2) as (ta & tb & lea & XA & XB). clear X2 P2.
  apply RA.set_inv in XA as (w9 & _ & -> & _ & _).
  apply RA.if_inv in XB as (c9 & b9 & _ & _ & XB).
  destruct b9; [ | inv XB; rewrite PTree.gso by discriminate; exact U ].
  match type of XB with exec_stmt _ _ _ ?l _ _ _ _ _ _ => change l with (PTree.set OLP._t'9 w9 le) in XB end.
  assert (U1 : (PTree.set OLP._t'9 w9 le) ! OLP._unfrozen = Some (Vint Int.zero)) by (rewrite PTree.gso by discriminate; exact U).
  revert U1 XB. generalize (PTree.set OLP._t'9 w9 le). clear le U. intros le U XB.
  apply pseq in XB as (tc & td & lec & XC & XD); [ | vm_compute; reflexivity ].
  (* 1: it is not Mario's *)
  assert (UC : lec ! OLP._unfrozen = Some (Vint Int.zero)).
  { apply pseq in XC as (te & tf & lee & XE & XF); [ | vm_compute; reflexivity ].
    assert (E1 : lee ! OLP._unfrozen = Some (Vint Int.zero) /\ lee ! OLP._t'1 = Some (Vint Int.zero)).
    { apply pseq in XE as (tg & th & leg & XG & XH); [ | vm_compute; reflexivity ].
      apply (BhvStep.ld_cur lp go pool (k * OW.OSZ) Sgo) in XG as (-> & _ & _); [ | exact Hc ].
      apply pseq in XH as (ti & tj & lei & XI & XJ); [ | vm_compute; reflexivity ].
      apply RA.set_inv in XI as (w & Ew & -> & _ & _).
      destruct (RA.ev_gvar G empty_env m _ OLP._gMarioObject (tptr (Tstruct OLP._Object noattr)) w Mint32 (PTree.gempty _ _) eq_refl Ew) as (b & Sb & Lb).
      rewrite Sgm in Sb. injection Sb as <-. cbn [Mem.loadv] in Lb. rewrite Ptrofs.unsigned_zero, Lm in Lb. injection Lb as <-.
      apply RA.if_inv in XJ as (cv & bb & Ecv & Bb & XJ).
      assert (bb = false).
      { apply RA.ev_binop in Ecv as (a1 & a2 & A1 & A2 & Eb). apply RA.ev_temp in A1, A2.
        rewrite PTree.gso, PTree.gss in A1 by discriminate. rewrite PTree.gss in A2. injection A1 as <-. injection A2 as <-.
        cbn [typeof] in Eb, Bb. unfold sem_binary_operation, sem_cmp in Eb. cbn in Eb. unfold cmp_ptr, Val.cmpu_bool, OW.slot_v in Eb.
        change Archi.ptr64 with false in Eb. cbn in Eb.
        destruct (eq_block pool pool) as [_ | Q]; [ | contradiction Q; reflexivity ].
        rewrite Ptrofs.eq_false in Eb.
        - match type of Eb with context [if ?c then _ else _] => destruct c end; cbn in Eb; [ | discriminate Eb ].
          injection Eb as <-. cbn in Bb. injection Bb as <-. reflexivity.
        - intros Q. apply (f_equal Ptrofs.unsigned) in Q. unfold OW.OSZ, OW.NSLOT in *.
          rewrite !Ptrofs.unsigned_repr in Q by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
      subst bb. apply RA.set_inv in XJ as (z & Ez & -> & _ & _). apply RA.ev_const in Ez. subst z.
      split; [ rewrite !PTree.gso by discriminate; exact U | apply PTree.gss ]. }
    destruct E1 as (U1 & T1). apply RA.if_inv in XF as (cv & bb & Ecv & Bb & XF). apply RA.ev_temp in Ecv. apply (eq_trans (eq_sym T1)) in Ecv. injection Ecv as <-.
    cbn in Bb. injection Bb as <-. inv XF. exact U1. }
  clear XC U. apply pseq in XD as (te & tf & lee & XE & XF); [ | vm_compute; reflexivity ].
  destruct Fz as ((i & Li & Ni) & (g & Lg & Ng)).
  (* 2: no door bit *)
  assert (UE : lee ! OLP._unfrozen = Some (Vint Int.zero)).
  { apply pseq in XE as (ti & tj & lei & XI & XJ); [ | vm_compute; reflexivity ].
    assert (E1 : lei ! OLP._unfrozen = Some (Vint Int.zero) /\ lei ! OLP._t'2 = Some (Vint Int.zero)).
    { apply pseq in XI as (tg & th & leg & XG & XH); [ | vm_compute; reflexivity ].
      apply (BhvStep.ld_cur lp go pool (k * OW.OSZ) Sgo) in XG as (-> & _ & _); [ | exact Hc ].
      apply pseq in XH as (tk & tl & lek & XK & XL); [ | vm_compute; reflexivity ].
      apply RA.set_inv in XK as (w & Ew & -> & _ & _).
      destruct (PlatformWalk.ev_raw G cenv_pd empty_env m _ _ _ tuint 42 w Mint32 uo_u eq_refl Ew) as (b & o & Lb & Lw).
      rewrite PTree.gss in Lb. injection Lb as <- <-.
      assert (Eo : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k * OW.OSZ)) (Ptrofs.repr 136)) (Ptrofs.repr 0))
                     (Ptrofs.mul (Ptrofs.repr (sizeof G tuint)) (Ptrofs.of_ints (Int.repr 42)))) = k * OW.OSZ + 304).
      { change (Ptrofs.mul (Ptrofs.repr (sizeof G tuint)) (Ptrofs.of_ints (Int.repr 42))) with (Ptrofs.repr 168).
        rewrite !Ptrofs.add_assoc. change (Ptrofs.add (Ptrofs.repr 136) (Ptrofs.add (Ptrofs.repr 0) (Ptrofs.repr 168))) with (Ptrofs.repr 304).
        apply ofs_at. lia. }
      cbn [Mem.loadv] in Lw. rewrite Eo, Li in Lw. injection Lw as <-.
      apply RA.if_inv in XL as (cv & bb & Ecv & Bb & XL).
      assert (bb = false).
      { apply RA.ev_binop in Ecv as (a1 & a2 & A1 & A2 & Eb). apply RA.ev_temp in A1. rewrite PTree.gss in A1. injection A1 as <-.
        apply RA.ev_binop in A2 as (b1 & b2 & B1 & B2 & Eb2).
        apply RA.ev_binop in B1 as (c1 & c2 & C1 & C2 & Ec1). apply RA.ev_const in C1, C2. subst c1 c2.
        apply RA.ev_binop in B2 as (d1 & d2 & D1 & D2 & Ed1). apply RA.ev_const in D1, D2. subst d1 d2.
        vm_compute in Ec1. injection Ec1 as <-. vm_compute in Ed1. injection Ed1 as <-. vm_compute in Eb2. injection Eb2 as <-.
        match type of Eb with sem_binary_operation _ _ _ _ (Vint ?x) _ _ = _ => change (Vint x) with (Vint (Int.repr 2052)) in Eb end.
        assert (Q : sem_binary_operation G Oand (Vint i) tuint (Vint (Int.repr 2052)) tint m = Some (Vint (Int.and i (Int.repr 2052)))) by reflexivity.
    apply (eq_trans (eq_sym Q)) in Eb. injection Eb as <-. clear Q.
        exact (bool_and0 i (Int.repr 2052) tuint m bb Ni (or_introl eq_refl) Bb). }
      subst bb. apply RA.set_inv in XL as (z & Ez & -> & _ & _). apply RA.ev_const in Ez. subst z.
      split; [ rewrite !PTree.gso by discriminate; exact UC | apply PTree.gss ]. }
    destruct E1 as (U1 & T1). apply RA.if_inv in XJ as (cv & bb & Ecv & Bb & XJ). apply RA.ev_temp in Ecv. apply (eq_trans (eq_sym T1)) in Ecv. injection Ecv as <-.
    cbn in Bb. injection Bb as <-. inv XJ. exact U1. }
  clear XE UC. apply pseq in XF as (tg & th & leg & XG & XH); [ | vm_compute; reflexivity ].
  apply (BhvStep.ld_cur lp go pool (k * OW.OSZ) Sgo) in XG as (-> & _ & _); [ | exact Hc ].
  (* 3: neither UNIMPORTANT nor INITIATED_TIME_STOP *)
  apply pseq in XH as (tk & tl & lek & XK & XL); [ | vm_compute; reflexivity ].
  apply RA.set_inv in XK as (w & Ew & -> & _ & _).
  destruct (RA.ev_fld G empty_env m _ _ OLP._Object OLP._activeFlags tshort w Mint16signed 116 fo_af eq_refl Ew) as (b & o & Lb & Lw).
  rewrite PTree.gss in Lb. injection Lb as <- <-. cbn [Mem.loadv] in Lw. rewrite ofs_at, Lg in Lw by lia. injection Lw as <-.
  apply RA.if_inv in XL as (cv & bb & Ecv & Bb & XL).
  assert (bb = false).
  { apply RA.ev_binop in Ecv as (a1 & a2 & A1 & A2 & Eb). apply RA.ev_temp in A1. rewrite PTree.gss in A1. injection A1 as <-.
    apply RA.ev_binop in A2 as (b1 & b2 & B1 & B2 & Eb2).
    apply RA.ev_binop in B1 as (c1 & c2 & C1 & C2 & Ec1). apply RA.ev_const in C1, C2. subst c1 c2.
    apply RA.ev_binop in B2 as (d1 & d2 & D1 & D2 & Ed1). apply RA.ev_const in D1, D2. subst d1 d2.
    vm_compute in Ec1. injection Ec1 as <-. vm_compute in Ed1. injection Ed1 as <-. vm_compute in Eb2. injection Eb2 as <-.
    match type of Eb with sem_binary_operation _ _ _ _ (Vint ?x) _ _ = _ => change (Vint x) with (Vint (Int.repr 48)) in Eb end.
    assert (Q : sem_binary_operation G Oand (Vint g) tshort (Vint (Int.repr 48)) tint m = Some (Vint (Int.and g (Int.repr 48)))) by reflexivity.
    apply (eq_trans (eq_sym Q)) in Eb. injection Eb as <-. clear Q.
    exact (bool_and0 g (Int.repr 48) tint m bb Ng (or_intror eq_refl) Bb). }
  subst bb. inv XL. rewrite !PTree.gso by discriminate. exact UE.
Qed.
End FRZ.

(* the whole body *)
Theorem frz_body : forall lp, linked12 lp -> forall go pool gmo k km m0 le t le' m' out,
  Genv.find_symbol (lp_ge lp) BS._gCurrentObject = Some go -> Genv.find_symbol (lp_ge lp) OLP._gMarioObject = Some gmo -> pool <> go -> gmo <> go ->
  0 <= k < OW.NSLOT -> 0 <= km < OW.NSLOT -> k <> km -> Mem.load Mint32 m0 gmo 0 = Some (OW.slot_v pool km) -> LidPlace.frz m0 pool (k * OW.OSZ) ->
  le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 (lp_ge lp) empty_env le m0 (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) Sskip) t le' m' out ->
  exists m1 i, Mem.store Mint32 m0 go 0 (OW.slot_v pool k) = Some m1 /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m'.
Proof.
  intros lp H12 go pool gmo k km m0 le t le' m' out Sgo Sgm Npg Nmg Hk Hkm Nk Lm Fz Hv Hx.
  change (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) with ObjStep.TSL in Hx.
  rewrite ObjStep.ts_shape in Hx. destruct ObjStep.ts_pure as (P1 & P2).
  assert (Hpt : exists b o, OW.slot_v pool k = Vptr b o) by (eexists; eexists; reflexivity).
  apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Xn)];
    [ | exfalso; destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (_ & _ & _ & _ & E); exact (Xn E) ].
  destruct (ObjStep.x_gco lp _ _ _ _ _ _ _ Hv Hpt X1) as (go' & Sgo' & S1 & -> & _). rewrite Sgo in Sgo'. injection Sgo' as <-.
  assert (Hc : BhvStep.cur go pool (k * OW.OSZ) m1) by (unfold BhvStep.cur; rewrite (Mem.load_store_same _ _ _ _ _ _ S1); reflexivity).
  assert (Lo : forall b ch z, b <> go -> Mem.load ch m1 b z = Mem.load ch m0 b z) by (intros b ch z N; apply (Mem.load_store_other _ _ _ _ _ _ S1); left; exact N).
  assert (Lm1 : Mem.load Mint32 m1 gmo 0 = Some (OW.slot_v pool km)) by (rewrite Lo by exact Nmg; exact Lm).
  assert (Fz1 : LidPlace.frz m1 pool (k * OW.OSZ)).
  { destruct Fz as ((i & Li & Ni) & (g & Lg & Ng)). split; [ exists i | exists g ]; (split; [ rewrite Lo by exact Npg | ]); assumption. }
  apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Xn)];
    [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3))) ].
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P1 X3) as (-> & _).
  apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Xn)];
    [ | exfalso; exact (Xn (proj2 (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5))) ].
  pose proof (frz_tests lp H12 go pool gmo Sgo Sgm k km m1 Hk Hkm Nk Hc Lm1 Fz1 _ _ _ _ _ _ _ _ _ X3 X5) as U.
  destruct (ObjStep.pure_exec _ _ _ _ _ _ _ _ _ P2 X5) as (-> & _).
  assert (X7 : exists le7 t7 o7, exec_stmt function_entry2 (lp_ge lp) empty_env le5 m1 (Sifthenelse (Etempvar OLP._unfrozen tint)
                 (Ssequence (ObjStep.FLG OLP._t'6 OLP._t'7 OLP._t'8 (ObjStep.OR5 OLP._t'8)) ObjStep.CALL)
                 (ObjStep.FLG OLP._t'3 OLP._t'4 OLP._t'5 (ObjStep.AND5 OLP._t'5))) t7 le7 m' o7).
  { apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & _)]; [ inv X8 | ]; eexists _, _, _; exact X7. }
  destruct X7 as (le7 & t7 & o7 & X7). apply RA.if_inv in X7 as (cv & bb & Ecv & Bb & XX).
  apply RA.ev_temp in Ecv. apply (eq_trans (eq_sym U)) in Ecv. injection Ecv as <-. cbn in Bb. injection Bb as <-.
  assert (Ne5 : OLP._t'5 <> OLP._t'3) by (vm_compute; discriminate).
  assert (Hoc : 0 <= k * OW.OSZ <= 145312) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  destruct (ObjStep.x_flg lp H12 go pool _ _ _ _ (ObjStep.AND5 OLP._t'5) _ _ _ _ _ _ Sgo Hoc Npg Ne5 eq_refl Hc XX) as (i & S & _).
  exists m1, i. exact (conj S1 S).
Qed.
