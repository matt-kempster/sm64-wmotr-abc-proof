(* ======================================================================= *)
(* MarioTalk.v -- case (a) of MarioHold's plan: the handlers of the two       *)
(* talking actions, run for real, keep Mario's action, x and z, and move     *)
(* actionState as MarioHold.keep_talk asks.                                 *)
(*   act_waiting_for_dialog    actionState kept                              *)
(*   act_reading_npc_dialog    s < 8 goes to s + 1; 8 stays 8                *)
(* The same walks as StRow's (StWk), from two more start facts about         *)
(* actionState, with a finer check of the end state (tk_ok).                 *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require mario level_update mario_actions_cutscene.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor FloorExec FfWorld AirRun AirXc WallExec AirMatch AirMove SmaXc AirSum FfClass FfKeepCheck WithGe BoxCheck RetOk FfRun KbRun KbRow
  MvKeep MvRun MvJoin MvRow StWk StRow.
Import ListNotations.
Local Open Scope Z_scope.

Definition s24 : sval := Sinit RM 24 Mint16unsigned.
Definition cmp24 (op : binary_operation) (n : Z) (b : bool) : fact :=
  Fbool (Sbinop op s24 tushort (Sconst (Vint (Int.repr n))) tint) tint b.
(* actionState is below 8 (inc) or is 8 *)
Definition stpcx (inc : bool) : list fact :=
  tmpcx ++ [cmp24 Olt 8 inc; cmp24 Oge 9 false; cmp24 Oeq 23 false; cmp24 One 8 inc].
Definition e24 (inc : bool) : sval :=
  if inc then Scast (Sbinop Oadd s24 tushort (Sconst (Vint (Int.repr 1))) tint) tint tushort else s24.

(* the end state: action acn, x and z the entry's, actionState e24 *)
Definition tk_ok (inc : bool) (acn : Z) (g : genv) (gs : gst) : bool :=
  let is o ch e := match sload NBF (R0F g) (kvM acn g) gs RM o ch with Some a => sveqb a e | None => false end in
  is 12 Mint32 (Sconst (Vint (Int.repr acn))) && is 60 Mfloat32 (Sinit RM 60 Mfloat32)
  && is 68 Mfloat32 (Sinit RM 68 Mfloat32) && is 24 Mint16unsigned (e24 inc).
Definition tk1 (g : genv) (w : list fact * bool * Z * function) : bool :=
  let '(pcx, inc, acn, fK) := w in
  match mv_run (Some stH) pcx mergeS acn g fK with
  | Some cs => forallb (fun c => mvk_okS false acn g c && tk_ok inc acn g (fst c)) cs
  | None => false end.
Definition tk_list : list (list fact * bool * Z * function) :=
  [(tmpcx, false, 4874, CUT.f_act_waiting_for_dialog);
   (stpcx true, true, 536875782, CUT.f_act_reading_npc_dialog);
   (stpcx false, false, 536875782, CUT.f_act_reading_npc_dialog)].
Lemma tk_check12 : with_ge ge12 false (fun g => forallb (tk1 g) tk_list) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Section TK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.

Lemma tk_in : forall w, In w tk_list -> tk1 G w = true.
Proof.
  intros w I. pose proof tk_check12 as W. unfold with_ge in W. rewrite (ge12_ok lp H12) in W.
  exact (proj1 (forallb_forall _ _) W w I).
Qed.
Lemma tk_walk : forall pcx inc acn fK, In (pcx, inc, acn, fK) tk_list -> mv_walkX (Some stH) pcx false mergeS acn fK = true.
Proof.
  intros pcx inc acn fK I. pose proof (tk_in _ I) as W. unfold tk1 in W.
  unfold mv_walkX, with_ge. rewrite (ge12_ok lp H12).
  destruct (mv_run (Some stH) pcx mergeS acn G fK) as [cs |]; [ | discriminate W ].
  apply forallb_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) W c Hc) as K. cbv beta in K.
  apply andb_prop in K as (K & _). exact K.
Qed.
Lemma pcx_nlt : forall pcx inc acn fK, In (pcx, inc, acn, fK) tk_list -> forall f, In f pcx -> fact_nlt NBF f.
Proof.
  intros pcx inc acn fK I f Hf.
  assert (S : forall i g, In g (stpcx i) -> fact_nlt NBF g).
  { intros i g Hg. unfold stpcx in Hg. apply in_app_or in Hg as [Hg | Hg]; [ exact (tm_nlt g Hg) | ].
    cbn [In] in Hg. destruct Hg as [<- | [<- | [<- | [<- | []]]]]; cbn [cmp24 s24 fact_nlt nlt];
      repeat split; unfold Plt, NBF, RM; reflexivity. }
  cbn [tk_list In] in I.
  destruct I as [E | [E | [E | []]]]; injection E as <- <- <- <-; [ exact (tm_nlt f Hf) | exact (S _ f Hf) | exact (S _ f Hf) ].
Qed.

(* what one run leaves in Mario's state block b *)
Definition TKp (inc : bool) (acn : Z) (b : block) (m0 m' : mem) : Prop :=
  Mem.load Mint32 m' b 12 = Some (Vint (Int.repr acn))
  /\ Mem.load Mfloat32 m' b 60 = Mem.load Mfloat32 m0 b 60 /\ Mem.load Mfloat32 m' b 68 = Mem.load Mfloat32 m0 b 68
  /\ forall s, Mem.load Mint16unsigned m0 b 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 8 ->
       Mem.load Mint16unsigned m' b 24 = Some (Vint (Int.repr (if inc then s + 1 else s))).

Theorem tk_final : forall pcx inc acn fK, In (pcx, inc, acn, fK) tk_list ->
  forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall E t m' vres,
  env_ok G NBF (R0F G) gtabM (kvM acn G) m0 gp E ->
  (forall f, In f (pc0F G) -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  (forall f, In f pcx -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  eval_funcall function_entry2 G m0 (Internal fK) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t m' vres ->
  TKp inc acn (e_blk E RM) m0 m'.
Proof.
  intros pcx inc acn fK I m0 gp GPO MC FD HGN E t m' vres EO PC PX EV.
  pose proof (tk_in _ I) as W. unfold tk1 in W.
  destruct (mv_run (Some stH) pcx mergeS acn G fK) as [cs |] eqn:RUN; [ | discriminate W ].
  assert (MM0 : MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m0 (g0M pcx G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. apply in_app_or in Hf as [Hf | Hf];
      [split; [exact (pcx_nlt _ _ _ _ I f Hf) | exact (PX f Hf)] | split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0M pcx G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  destruct (jx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcJ stH mergeS acn G) (jkI G) mergeS true 3000 (jkJ acn G) None
               m0 (ufF G m0 gp) gp GPO MC (xcJ_sound lp H12 Hdma Hsq Hsqf mergeS acn stH stH_ok m0 gp GPO MC FD HGN)
               (g0M pcx G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV) as ([gs r] & Hin & CMc).
  destruct CMc as (E' & X & MM & _).
  pose proof (proj1 (forallb_forall _ _) W _ Hin) as K. cbv beta in K. cbn [fst] in K. apply andb_prop in K as (_ & K).
  destruct EO as (_ & _ & _ & GT & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  assert (AD : forall o, addr E' RM o = o) by (intros o; unfold addr; rewrite BaM, HbM, Ptrofs.unsigned_zero; lia).
  assert (LD : forall o ch e, (match sload NBF (R0F G) (kvM acn G) gs RM o ch with Some a => sveqb a e | None => false end) = true ->
    Mem.load ch m' (e_blk E RM) o = den G m0 E' e).
  { intros o ch e Q. destruct (sload NBF (R0F G) (kvM acn G) gs RM o ch) as [a |] eqn:L; [ | discriminate Q ].
    unfold sveqb in Q. destruct (sval_eq a e) as [<- |]; [ | discriminate Q ].
    pose proof (proj1 (sload_sound G NBF (R0F G) gtabM (kvM acn G) (fun _ => None) (fun _ => false) m0 (ufF G m0 gp) gp GPO
                  E' m' gs RM o ch a MM L)) as H. rewrite BM, AD in H. exact H. }
  assert (DI : forall o ch, den G m0 E' (Sinit RM o ch) = Mem.load ch m0 (e_blk E RM) o)
    by (intros o ch; cbn [den]; rewrite BM, BaM, HbM, Ptrofs.unsigned_zero, Z.add_0_l; reflexivity).
  unfold tk_ok in K. apply andb_prop in K as (K & K4). apply andb_prop in K as (K & K3). apply andb_prop in K as (K1 & K2).
  apply LD in K1. apply LD in K2. apply LD in K3. apply LD in K4. rewrite DI in K2, K3.
  split; [exact K1 |]. split; [exact K2 |]. split; [exact K3 |].
  intros s Ls Rs. rewrite K4. unfold e24. destruct inc; [ | unfold s24; rewrite DI; exact Ls ].
  unfold s24. cbn [den]. change (Mem.load Mint16unsigned m0 (e_blk E' RM) (Ptrofs.unsigned (e_base E' RM) + 24))
    with (den G m0 E' (Sinit RM 24 Mint16unsigned)). rewrite DI, Ls.
  assert (C : s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8) by lia.
  repeat destruct C as [-> | C]; try subst s; reflexivity.
Qed.

Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.

Lemma st_start : forall inc m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  (exists s, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) /\ (if inc then 0 <= s < 8 else s = 8)) ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f (stpcx inc) -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros inc m gp E c0 RC Hb Hfr (s & Ls & Rs) EB EZ Hi f I. unfold stpcx in I. apply in_app_or in I as [I | I].
  - exact (tm_start lp bm m gp E c0 RC Hb Hfr EB EZ Hi f I).
  - assert (D : den G m E s24 = Some (Vint (Int.repr s)))
      by (unfold s24; cbn [den]; rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l; exact Ls).
    assert (C : if inc then s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 else s = 8)
      by (destruct inc; lia).
    cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]]; unfold cmp24; cbn [fact_holds];
      change (den G m E (Sbinop ?o s24 ?t ?c ?u)) with
        (match den G m E s24 with Some v1 => match den G m E c with Some v2 => sem_binary_operation G o v1 t v2 u m | None => None end | None => None end);
      rewrite D; cbn [den]; destruct inc;
      repeat destruct C as [-> | C]; try subst s; eexists; split; reflexivity.
Qed.

(* one real run of the handler, from the frame world *)
Section RUN.
Variables (pcx : list fact) (inc : bool) (acn : Z) (fK : function) (PX : mem -> Prop).
Hypothesis I : In (pcx, inc, acn, fK) tk_list.
Hypothesis Hpcx : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> PX m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f pcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Hypothesis Hg : forall st, mode_of_action (Int.repr acn) st = M_Ground.
Hypothesis Hnl : Int.repr acn <> ACT_LEDGE_GRAB.

Theorem tk_run : forall m t m' vres c0, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr acn)) -> fresh bm m -> PX m ->
  eval_funcall function_entry2 G m (Internal fK) [Vptr bm Ptrofs.zero] t m' vres ->
  fworld lp bm m' /\ TKp inc acn bm m m'.
Proof.
  intros m t m' vres c0 Vm FW RC Hb Ha Hf HP EV.
  set (Run := fun (v : val) (m0 m1 : mem) (r : val) => exists t0, eval_funcall function_entry2 G m0 (Internal fK) [v] t0 m1 r).
  set (Post := fun (b : block) (m0 m1 : mem) (_ : val) => TKp inc acn b m0 m1).
  assert (Hj : forall js0, Some stH = Some js0 -> jhelp_ok js0) by (intros js0 E; injection E as <-; exact stH_ok).
  assert (HR : kfinalR lp acn (kvM acn G) pcx False Run Post).
  { intros m0 gp GPO MC FD Hgn E m1 r c1 EO EOT PC PX1 EZ (t0 & EV0) RC1 Hb1 FRO.
    assert (EV1 : eval_funcall function_entry2 G m0 (Internal fK) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t0 m1 r)
      by (rewrite EZ, Ptrofs.add_zero; exact EV0).
    destruct (mv_kfinal lp H12 Hdma Hsq Hsqf (Some stH) mergeS acn fK pcx false (pcx_nlt _ _ _ _ I) Hj (tk_walk _ _ _ _ I) Hg Hnl
                m0 gp GPO MC FD Hgn E t0 m1 r c1 EOT PC PX1 EV1 RC1 Hb1 FRO)
      as (E' & gs & X & MM & FK & BX1 & _ & c2 & RC2 & MV & _).
    exists E', gs. split; [exact X |]. split; [exact MM |]. split; [exact FK |]. split; [exact BX1 |].
    split; [exact (tk_final _ _ _ _ I m0 gp GPO MC FD Hgn E t0 m1 r EOT PC PX1 EV1) | exists c2; exact (conj RC2 MV)]. }
  assert (HCL : forall m0 m1 r gp, Run (Vptr bm Ptrofs.zero) m0 m1 r ->
    closed_by gp m0 -> syms_mapped G gp -> gp bm <> None ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1 /\ syms_mapped G gp').
  { intros m0 m1 r gp (t0 & EV0) HC HS HM.
    assert (Hvok : Forall (vok gp) [Vptr bm Ptrofs.zero])
      by (constructor; [apply vok_mk_ptr; exact (closed_mapped_flat _ _ _ HC HM) | constructor]).
    destruct (funcall_closed G m0 _ _ t0 m1 r gp EV0 HC HS Hvok) as (gp' & J & HC' & HS' & _).
    exists gp'. split; [| exact (conj HC' HS')]. intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence].
    rewrite (J _ _ _ E0). discriminate. }
  destruct (kb_rowR lp H12 bm Hbm acn (kvM acn G) (incl_refl _) pcx PX Hpcx False Run Post HR HCL m m' vres c0 Vm FW RC Hb Ha Hf HP
              (ex_intro _ t EV)) as ((FW' & _) & (_ & _ & _ & _ & P) & _).
  exact (conj FW' P).
Qed.
End RUN.

Theorem wait_run : forall m t m' vres c0, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 4874)) -> fresh bm m ->
  eval_funcall function_entry2 G m (Internal CUT.f_act_waiting_for_dialog) [Vptr bm Ptrofs.zero] t m' vres ->
  fworld lp bm m' /\ TKp false 4874 bm m m'.
Proof.
  intros m t m' vres c0 Vm FW RC Hb Ha Hf EV.
  refine (tk_run tmpcx false 4874 _ (fun _ => True) (or_introl eq_refl) _ _ _ m t m' vres c0 Vm FW RC Hb Ha Hf Logic.I EV).
  - intros m0 gp E c A B C _. exact (tm_start lp bm m0 gp E c A B C).
  - intros st. unfold mode_of_action, roll_prep. vm_compute. reflexivity.
  - vm_compute. discriminate.
Qed.

(* the dialog: the state keep_talk asks for *)
Theorem read_run : forall m t m' vres c0 s, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 536875782)) -> fresh bm m ->
  Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 8 ->
  eval_funcall function_entry2 G m (Internal CUT.f_act_reading_npc_dialog) [Vptr bm Ptrofs.zero] t m' vres ->
  fworld lp bm m' /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 536875782))
  /\ Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60 /\ Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68
  /\ Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr (if s =? 8 then 8 else s + 1))).
Proof.
  intros m t m' vres c0 s Vm FW RC Hb Ha Hf Ls Rs EV.
  set (inc := negb (s =? 8)).
  assert (J : In (stpcx inc, inc, 536875782, CUT.f_act_reading_npc_dialog) tk_list)
    by (destruct inc; [right; left; reflexivity | right; right; left; reflexivity]).
  assert (Q : exists s0, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s0)) /\ (if inc then 0 <= s0 < 8 else s0 = 8))
    by (exists s; split; [exact Ls | unfold inc; destruct (Z.eqb_spec s 8); cbn [negb]; lia]).
  destruct (tk_run (stpcx inc) inc 536875782 _
              (fun m0 => exists s0, Mem.load Mint16unsigned m0 bm 24 = Some (Vint (Int.repr s0)) /\ (if inc then 0 <= s0 < 8 else s0 = 8))
              J (st_start inc)
              ltac:(intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity) ltac:(vm_compute; discriminate)
              m t m' vres c0 Vm FW RC Hb Ha Hf Q EV) as (FW' & P1 & P2 & P3 & P4).
  split; [exact FW' |]. split; [exact P1 |]. split; [exact P2 |]. split; [exact P3 |].
  rewrite (P4 s Ls Rs). unfold inc. destruct (Z.eqb_spec s 8) as [-> |]; reflexivity.
Qed.
End TK.
