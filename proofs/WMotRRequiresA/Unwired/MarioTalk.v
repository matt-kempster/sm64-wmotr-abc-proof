(* ======================================================================= *)
(* MarioTalk.v -- case (a) of MarioHold's plan: the handlers of the two       *)
(* talking actions, run for real, keep Mario's action, x and z, and move     *)
(* actionState as MarioHold.keep_talk asks.                                 *)
(*   act_waiting_for_dialog    actionState kept                              *)
(*   act_reading_npc_dialog    s <= 22 goes to s + 1, but 8 stays 8          *)
(*                             (at 23 he stops reading: MarioTalk9)          *)
(* The same walks as StRow's (StWk), from two more start facts about         *)
(* actionState, with a finer check of the end state (tk_ok).                 *)
(* TKf (wk_TKf): his y, vel y, his object's x y z, the globals and the pool  *)
(* slots off the walk's regions are kept, by the same walks.                *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require mario level_update mario_actions_cutscene object_list_processor.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FloorExec FfWorld AirRun AirXc WallExec AirMatch AirMove SmaXc AirSum FfClass FfKeepCheck WithGe BoxCheck RetOk FfRun KbRun KbRow
  MvKeep MvRun MvJoin MvRow StWk StRow.
Import ListNotations.
Local Open Scope Z_scope.

From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioTalkWk MarioTalkWk9.

(* the walks: tk_list's three, and READ at actionState 9 .. 22 *)
Definition tkl : list (list fact * bool * Z * function) := tk_list ++ [e9].

Section TK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.

Lemma tk_in : forall w, In w tkl -> tk1 G w = true.
Proof.
  intros w I. unfold tkl in I. apply in_app_or in I as [I | [<- | []]]; cycle 1.
  { pose proof e9_check12 as W. unfold with_ge in W. rewrite (ge12_ok lp H12) in W. apply andb_prop in W as (W & _). exact W. }
  pose proof tk_check12 as W. unfold with_ge in W. rewrite (ge12_ok lp H12) in W.
  exact (proj1 (forallb_forall _ _) W w I).
Qed.
Lemma tk_walk : forall pcx inc acn fK, In (pcx, inc, acn, fK) tkl -> mv_walkX (Some stH) pcx false mergeS acn fK = true.
Proof.
  intros pcx inc acn fK I. pose proof (tk_in _ I) as W. unfold tk1 in W.
  unfold mv_walkX, with_ge. rewrite (ge12_ok lp H12).
  destruct (mv_run (Some stH) pcx mergeS acn G fK) as [cs |]; [ | discriminate W ].
  apply forallb_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) W c Hc) as K. cbv beta in K.
  apply andb_prop in K as (K & _). exact K.
Qed.
Lemma pcx_nlt : forall pcx inc acn fK, In (pcx, inc, acn, fK) tkl -> forall f, In f pcx -> fact_nlt NBF f.
Proof.
  intros pcx inc acn fK I f Hf.
  assert (S : forall i g, In g (stpcx i) -> fact_nlt NBF g).
  { intros i g Hg. unfold stpcx in Hg. apply in_app_or in Hg as [Hg | Hg]; [ exact (tm_nlt g Hg) | ].
    cbn [In] in Hg. destruct Hg as [<- | [<- | [<- | [<- | []]]]]; cbn [cmp24 s24 fact_nlt nlt];
      repeat split; unfold Plt, NBF, RM; reflexivity. }
  assert (S9 : forall g, In g pcx9 -> fact_nlt NBF g).
  { intros g Hg. unfold pcx9 in Hg. apply in_app_or in Hg as [Hg | Hg]; [ exact (tm_nlt g Hg) | ].
    cbn [In] in Hg. destruct Hg as [<- | [<- | [<- | [<- | []]]]]; cbn [cmp24 s24 fact_nlt nlt];
      repeat split; unfold Plt, NBF, RM; reflexivity. }
  unfold tkl, e9 in I. cbn [tk_list app In] in I.
  destruct I as [E | [E | [E | [E | []]]]]; injection E as <- <- <- <-; [ exact (tm_nlt f Hf) | exact (S _ f Hf) | exact (S _ f Hf) | exact (S9 f Hf) ].
Qed.

(* what one run leaves in Mario's state block b *)
Definition TKp (inc : bool) (acn : Z) (b : block) (m0 m' : mem) : Prop :=
  Mem.load Mint32 m' b 12 = Some (Vint (Int.repr acn))
  /\ Mem.load Mfloat32 m' b 60 = Mem.load Mfloat32 m0 b 60 /\ Mem.load Mfloat32 m' b 68 = Mem.load Mfloat32 m0 b 68
  /\ forall s, Mem.load Mint16unsigned m0 b 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 22 ->
       Mem.load Mint16unsigned m' b 24 = Some (Vint (Int.repr (if inc then s + 1 else s))).

Theorem tk_final : forall pcx inc acn fK, In (pcx, inc, acn, fK) tkl ->
  forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall E t m' vres,
  env_ok G NBF (R0F G) gtabM (kvM acn G) m0 gp E ->
  (forall f, In f (pc0F G) -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  (forall f, In f pcx -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  eval_funcall function_entry2 G m0 (Internal fK) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t m' vres ->
  TKp inc acn (e_blk E RM) m0 m'
  /\ forall r o, In (r, o) [(RM, 64); (RM, 76); (RO, 160); (RO, 164); (RO, 168)] ->
       Mem.load Mfloat32 m' (e_blk E r) (addr E r o) = Mem.load Mfloat32 m0 (e_blk E r) (addr E r o).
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
  apply andb_prop in K as (K & KO). split; cycle 1.
  { intros rg o Ir. pose proof (proj1 (forallb_forall _ _) KO _ Ir) as Q. cbv beta iota in Q.
    assert (Pr : Plt rg NBF) by (cbn [In] in Ir; repeat (destruct Ir as [Ir | Ir]; [ injection Ir as <- <-; vm_compute; reflexivity | ]); destruct Ir).
    destruct (X rg Pr) as (Br & Bar & _).
    destruct (sload NBF (R0F G) (kvM acn G) gs rg o Mfloat32) as [a |] eqn:L; [ | discriminate Q ].
    unfold sveqb in Q. destruct (sval_eq a (Sinit rg o Mfloat32)) as [-> |]; [ | discriminate Q ].
    pose proof (proj1 (sload_sound G NBF (R0F G) gtabM (kvM acn G) (fun _ => None) (fun _ => false) m0 (ufF G m0 gp) gp GPO
                  E' m' gs rg o Mfloat32 _ MM L)) as H.
    cbn [den] in H. unfold addr in H |- *. rewrite Br, Bar in H. exact H. }
  unfold tk_ok in K. apply andb_prop in K as (K & K4). apply andb_prop in K as (K & K3). apply andb_prop in K as (K1 & K2).
  apply LD in K1. apply LD in K2. apply LD in K3. apply LD in K4. rewrite DI in K2, K3.
  split; [exact K1 |]. split; [exact K2 |]. split; [exact K3 |].
  intros s Ls Rs. rewrite K4. unfold e24. destruct inc; [ | unfold s24; rewrite DI; exact Ls ].
  unfold s24. cbn [den]. change (Mem.load Mint16unsigned m0 (e_blk E' RM) (Ptrofs.unsigned (e_base E' RM) + 24))
    with (den G m0 E' (Sinit RM 24 Mint16unsigned)). rewrite DI, Ls.
  assert (C : s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8
    \/ s = 9 \/ s = 10 \/ s = 11 \/ s = 12 \/ s = 13 \/ s = 14 \/ s = 15 \/ s = 16 \/ s = 17 \/ s = 18 \/ s = 19 \/ s = 20 \/ s = 21 \/ s = 22) by lia.
  repeat destruct C as [-> | C]; try subst s; reflexivity.
Qed.

(* ---- the frame: what the walk's regions leave ---- *)
Definition gfree (id : ident) : bool := negb (existsb (Pos.eqb id) (mario._gBodyStates :: map fst gtabM)).
Lemma wk_frame : forall acn m0 gp E E' m1 gs, (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  env_ok G NBF (R0F G) gtabM (kvM acn G) m0 gp E -> (forall f, In f (pc0F G) -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  Ext E E' NBF -> MMg G NBF (R0F G) gtabF (kvM acn G) m0 (ufF G m0 gp) gp E' m1 gs ->
  fkT_ok NBF (R0F G) (kvM acn G) RM RO RLD RFA kS clokT gs = true -> fworld lp (e_blk E RM) m0 ->
  forall id bb ch z, gfree id = true -> Genv.find_symbol G id = Some bb ->
  (e_blk E RO = bb -> z + size_chunk ch <= Ptrofs.unsigned (e_base E RO) \/ Ptrofs.unsigned (e_base E RO) + 608 <= z) ->
  Mem.load ch m1 bb z = Mem.load ch m0 bb z.
Proof.
  intros acn m0 gp E E' m1 gs GPO EO PC X MM FK FW id bb ch z Gf Sb Off.
  destruct FW as (_ & _ & _ & _ & (Hgn & (d & F) & _) & _).
  pose proof (Genv.genv_symb_range G id Sb) as Rb.
  destruct EO as (_ & EOR & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & BM & _).
  destruct (GT mario._gMarioAnimsBuf RLD eq_refl) as (_ & BL & SL).
  assert (AM : forall o, addr E RM o = o) by (intros o; unfold addr; rewrite BM, Ptrofs.unsigned_zero; lia).
  assert (SN : forall id', id' <> id -> Genv.find_symbol G id' = Some bb -> False)
    by (intros id' N S; exact (Genv.global_addresses_distinct G N S Sb eq_refl)).
  assert (GN : forall id', In id' (mario._gBodyStates :: map fst gtabM) -> id' <> id).
  { intros id' I ->. unfold gfree in Gf. apply negb_true_iff in Gf.
    assert (T : existsb (Pos.eqb id) (mario._gBodyStates :: map fst gtabM) = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]).
    congruence. }
  assert (SR : forall id' r, In (id', r) gtabM -> e_blk E r <> bb).
  { intros id' r I Q. assert (S : Genv.find_symbol G id' = Some (e_blk E r)).
    { unfold gtabM, gtabF in I. cbn [In] in I.
      repeat (destruct I as [I | I]; [ injection I as <- <-; match goal with |- Genv.find_symbol _ ?i = Some (e_blk _ ?q) => exact (proj2 (proj2 (GT i q eq_refl))) end | ]). destruct I. }
    rewrite Q in S. refine (SN id' _ S). apply GN. right. apply (in_map fst) in I. exact I. }
  assert (NBS : e_blk E RBS <> bb).
  { intros Q. destruct (KV RM FFW_BODY Mint32 (Sptr RBS Ptrofs.zero)) as (_ & _ & L); [ unfold kvM; apply in_or_app; right; left; reflexivity | ].
    rewrite AM, (ff_LBS _ _ _ _ F) in L. cbn [den] in L. injection L as Q1 _. pose proof (ff_SBS _ _ _ _ F) as S. rewrite Q1, Q in S.
    refine (SN _ _ S). apply GN. left. reflexivity. }
  assert (NBU : e_blk E RBUF <> bb).
  { intros Q. assert (P : fact_holds G (R0F G) m0 (ufF G m0 gp) E (Fuser kB [Sinit RLD 8 Mint32; Sptr RBUF Ptrofs.zero; Sinit RLD 0 Mint32]))
      by (apply PC; unfold pc0F; apply in_or_app; left; cbn [In]; auto 12).
    cbn [fact_holds map] in P. change (sma_uf G m0 (map (den G m0 E) [Sinit RLD 8 Mint32; Sptr RBUF Ptrofs.zero; Sinit RLD 0 Mint32])) in P.
    cbn [map den] in P. destruct P as (b & o & btab & otab & bga & P & _). injection P as P1 P2 _ _.
    unfold addr in P1. rewrite BL, Ptrofs.unsigned_zero, Z.add_0_l in P1.
    pose proof (ff_S5 _ _ _ _ F) as S5. pose proof (eq_trans (eq_sym SL) S5) as S6. injection S6 as S6. rewrite S6, (ff_Lb _ _ _ _ F) in P1. injection P1 as P1 _.
    pose proof (ff_Dbt _ _ _ _ F) as D. rewrite P1, <- P2, Q in D. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Rb D)). }
  refine (fkT_frame G NBF (R0F G) gtabF (kvM acn G) m0 (ufF G m0 gp) gp GPO E' m1 gs RM RO RLD RFA kS clokT MM (fun vs H => H) FK bb z ch _ _).
  { exact (Plt_Ple_trans _ _ _ Rb Hgn). }
  intros r sz Hs. assert (Pr : Plt r NBF) by exact (proj1 (EOR r sz Hs)).
  destruct (X r Pr) as (B1 & B2 & _). rewrite B1, B2.
  destruct (KbRow.ff_layout lp H12) as (_ & _ & _ & _ & _ & _ & ZO & _).
  destruct (KbRow.r0f_size lp r sz Hs) as
    [(-> & _) | [(-> & ->) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | [(-> & _) | (-> & _)]]]]]]]]]]]]]]]];
    try solve [ left; first [ exact NBS | exact NBU | eapply SR; unfold gtabM, gtabF; repeat (first [ left; reflexivity | right ]) ] ].
  rewrite ZO. unfold SZ_OBJECT. destruct (peq (e_blk E RO) bb) as [Q | Q]; [ right; destruct (Off Q); [ right | left ]; assumption | left; exact Q ].
Qed.
(* his y and vel y; the globals off the walk's regions; his object's x y z; the pool off his slot *)
Definition TKf (b : block) (m0 m' : mem) : Prop := fworld lp b m0 ->
  (forall o, o = 64 \/ o = 76 -> Mem.load Mfloat32 m' b o = Mem.load Mfloat32 m0 b o)
  /\ (forall id bb ch z, gfree id = true -> id <> object_list_processor._gObjectPool -> Genv.find_symbol G id = Some bb -> Mem.load ch m' bb z = Mem.load ch m0 bb z)
  /\ forall pool mo, Mem.load Mint32 m0 b 136 = Some (Vptr pool mo) ->
       (forall d, d = 160 \/ d = 164 \/ d = 168 -> Mem.load Mfloat32 m' pool (Ptrofs.unsigned mo + d) = Mem.load Mfloat32 m0 pool (Ptrofs.unsigned mo + d))
       /\ forall ch z, z + size_chunk ch <= Ptrofs.unsigned mo \/ Ptrofs.unsigned mo + 608 <= z -> Mem.load ch m' pool z = Mem.load ch m0 pool z.
Lemma wk_TKf : forall acn m0 gp E E' m1 gs, (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  env_ok G NBF (R0F G) gtabM (kvM acn G) m0 gp E -> (forall f, In f (pc0F G) -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  Ext E E' NBF -> MMg G NBF (R0F G) gtabF (kvM acn G) m0 (ufF G m0 gp) gp E' m1 gs ->
  fkT_ok NBF (R0F G) (kvM acn G) RM RO RLD RFA kS clokT gs = true ->
  (forall r o, In (r, o) [(RM, 64); (RM, 76); (RO, 160); (RO, 164); (RO, 168)] ->
       Mem.load Mfloat32 m1 (e_blk E r) (addr E r o) = Mem.load Mfloat32 m0 (e_blk E r) (addr E r o)) ->
  TKf (e_blk E RM) m0 m1.
Proof.
  intros acn m0 gp E E' m1 gs GPO EO PC X MM FK V FW.
  pose proof (wk_frame acn m0 gp E E' m1 gs GPO EO PC X MM FK FW) as W.
  destruct FW as (_ & _ & _ & _ & (Hgn & (d & F) & _) & _). destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & BM & _).
  assert (AM : forall o, addr E RM o = o) by (intros o; unfold addr; rewrite BM, Ptrofs.unsigned_zero; lia).
  destruct (KbRow.ff_layout lp H12) as (FO & _).
  destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero)) as (_ & _ & L); [ left; reflexivity | ].
  rewrite FO, AM in L. cbn [den] in L. rewrite Ptrofs.add_zero in L. pose proof (ff_Spool _ _ _ _ F) as Sp.
  pose proof (ff_Lo _ _ _ _ F) as Lo. rewrite L in Lo. injection Lo as Q1 _. rewrite <- Q1 in Sp.
  split; [ | split ].
  - intros o Ho. rewrite <- (AM o). apply V. cbn [In]. destruct Ho as [-> | ->]; auto.
  - intros id bb ch z Gf N S. apply (W id bb ch z Gf S). intros Q. exfalso. rewrite Q in Sp. exact (Genv.global_addresses_distinct G N S Sp eq_refl).
  - intros pool mo Lp. change 136 with FFW_OBJ in Lp. rewrite L in Lp. injection Lp as <- <-. split.
    + intros o Ho. apply (V RO o). cbn [In]. destruct Ho as [-> | [-> | ->]]; auto 6.
    + intros ch z Z0. exact (W object_list_processor._gObjectPool _ ch z eq_refl Sp (fun _ => Z0)).
Qed.

Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.

Lemma st_start : forall (inc : bool) m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  (exists s, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) /\ (if inc then 0 <= s < 8 else s = 8)) ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f (stpcx inc) -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros inc m gp E c0 RC Hb Hfr (s & Ls & Rs) EB EZ Hi f I. unfold stpcx in I. apply in_app_or in I as [I | I].
  - exact (tm_start lp bm m gp E c0 RC Hb Hfr EB EZ Hi f I).
  - assert (D : Mem.load Mint16unsigned m (e_blk E RM) (Ptrofs.unsigned (e_base E RM) + 24) = Some (Vint (Int.repr s)))
      by (rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l; exact Ls).
    assert (C : if inc then s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 else s = 8)
      by (destruct inc; lia).
    cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]]; unfold cmp24, s24; cbn [fact_holds den];
      rewrite D; destruct inc;
      repeat destruct C as [-> | C]; try subst s; eexists; split; reflexivity.
Qed.

(* the facts on actionState, from its value *)
Lemma st_gen : forall (xs : list fact) s m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) ->
  (den G m E s24 = Some (Vint (Int.repr s)) -> forall f, In f xs -> fact_holds G (R0F G) m (ufF G m gp) E f) ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero -> (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f (tmpcx ++ xs) -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros xs s m gp E c0 RC Hb Hfr Ls X EB EZ Hi f I. apply in_app_or in I as [I | I].
  - exact (tm_start lp bm m gp E c0 RC Hb Hfr EB EZ Hi f I).
  - apply X; [ | exact I ]. unfold s24. cbn [den]. rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l. exact Ls.
Qed.
Lemma st_start9 : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  (exists s, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) /\ 9 <= s <= 22) ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero -> (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f pcx9 -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros m gp E c0 RC Hb Hfr (s & Ls & Rs) EB EZ Hi. refine (st_gen _ s m gp E c0 RC Hb Hfr Ls _ EB EZ Hi).
  intros D f I. assert (C : s = 9 \/ s = 10 \/ s = 11 \/ s = 12 \/ s = 13 \/ s = 14 \/ s = 15 \/ s = 16 \/ s = 17 \/ s = 18 \/ s = 19 \/ s = 20 \/ s = 21 \/ s = 22) by lia.
  cbn [In] in I. unfold cmp24 in I. destruct I as [<- | [<- | [<- | [<- | []]]]]; cbn [fact_holds den]; unfold s24 in D; cbn [den] in D;
    rewrite D; repeat destruct C as [-> | C]; try subst s; eexists; split; reflexivity.
Qed.

(* one real run of the handler, from the frame world *)
Section RUN.
Variables (pcx : list fact) (inc : bool) (acn : Z) (fK : function) (PX : mem -> Prop).
Hypothesis I : In (pcx, inc, acn, fK) tkl.
Hypothesis Hpcx : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> PX m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f pcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Hypothesis Hg : forall st, mode_of_action (Int.repr acn) st = M_Ground.
Hypothesis Hnl : Int.repr acn <> ACT_LEDGE_GRAB.

Theorem tk_run : forall m t m' vres c0, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr acn)) -> fresh bm m -> PX m ->
  eval_funcall function_entry2 G m (Internal fK) [Vptr bm Ptrofs.zero] t m' vres ->
  MarioFoot.MF G bm m m' /\ fworld lp bm m' /\ TKp inc acn bm m m' /\ TKf bm m m'.
Proof.
  intros m t m' vres c0 Vm FW RC Hb Ha Hf HP EV.
  assert (NS : MarioFoot.nostop acn = true) by (unfold tkl, e9 in I; cbn [tk_list app In] in I; destruct I as [Q | [Q | [Q | [Q | []]]]]; injection Q as _ _ <- _; reflexivity).
  set (Run := fun (v : val) (m0 m1 : mem) (r : val) => exists t0, eval_funcall function_entry2 G m0 (Internal fK) [v] t0 m1 r).
  set (Post := fun (b : block) (m0 m1 : mem) (_ : val) => TKp inc acn b m0 m1 /\ TKf b m0 m1).
  assert (Hj : forall js0, Some stH = Some js0 -> jhelp_ok js0) by (intros js0 E; injection E as <-; exact stH_ok).
  assert (HR : kfinalR lp acn (kvM acn G) pcx False Run Post).
  { intros m0 gp GPO MC FD Hgn E m1 r c1 EO EOT PC PX1 EZ (t0 & EV0) RC1 Hb1 FRO.
    assert (EV1 : eval_funcall function_entry2 G m0 (Internal fK) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t0 m1 r)
      by (rewrite EZ, Ptrofs.add_zero; exact EV0).
    destruct (mv_kfinal lp H12 Hdma Hsq Hsqf (Some stH) mergeS acn fK pcx false (pcx_nlt _ _ _ _ I) Hj (tk_walk _ _ _ _ I) Hg Hnl
                m0 gp GPO MC FD Hgn E t0 m1 r c1 EOT PC PX1 EV1 RC1 Hb1 FRO)
      as (E' & gs & X & MM & FK & BX1 & _ & c2 & RC2 & MV & _).
    exists E', gs. split; [exact X |]. split; [exact MM |]. split; [exact FK |]. split; [exact BX1 |].
    split; [ | exists c2; exact (conj RC2 MV)].
    destruct (tk_final _ _ _ _ I m0 gp GPO MC FD Hgn E t0 m1 r EOT PC PX1 EV1) as (P1 & P2). split; [exact P1 |].
    exact (wk_TKf acn m0 gp E E' m1 gs GPO EOT PC X MM FK P2). }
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
              (ex_intro _ t EV)) as ((FM & FW' & _) & (_ & _ & _ & _ & P) & _).
  exact (conj (MarioFoot.mf_of_no _ _ _ _ FM (MarioFoot.stopa_ns bm m acn Ha NS)) (conj FW' P)).
Qed.
End RUN.

Theorem wait_run : forall m t m' vres c0, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 4874)) -> fresh bm m ->
  eval_funcall function_entry2 G m (Internal CUT.f_act_waiting_for_dialog) [Vptr bm Ptrofs.zero] t m' vres ->
  MarioFoot.MF G bm m m' /\ fworld lp bm m' /\ TKp false 4874 bm m m' /\ TKf bm m m'.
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
  Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 22 ->
  eval_funcall function_entry2 G m (Internal CUT.f_act_reading_npc_dialog) [Vptr bm Ptrofs.zero] t m' vres ->
  MarioFoot.MF G bm m m' /\ fworld lp bm m' /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 536875782))
  /\ Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60 /\ Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68
  /\ Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr (if s =? 8 then 8 else s + 1)))
  /\ TKf bm m m'.
Proof.
  intros m t m' vres c0 s Vm FW RC Hb Ha Hf Ls Rs EV. destruct (Z_le_gt_dec s 8) as [S8 | S9].
  2: { destruct (tk_run pcx9 true 536875782 _ (fun m0 => exists s0, Mem.load Mint16unsigned m0 bm 24 = Some (Vint (Int.repr s0)) /\ 9 <= s0 <= 22)
              (or_intror (or_intror (or_intror (or_introl eq_refl)))) st_start9
              ltac:(intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity) ltac:(vm_compute; discriminate)
              m t m' vres c0 Vm FW RC Hb Ha Hf (ex_intro _ s (conj Ls (conj (ltac:(lia) : 9 <= s) (proj2 Rs)))) EV) as (FM & FW' & (P1 & P2 & P3 & P4) & PF).
    split; [exact FM |]. split; [exact FW' |]. split; [exact P1 |]. split; [exact P2 |]. split; [exact P3 |]. split; [| exact PF].
    rewrite (P4 s Ls Rs). destruct (Z.eqb_spec s 8); [ lia | reflexivity ]. }
  set (inc := negb (s =? 8)).
  assert (J : In (stpcx inc, inc, 536875782, CUT.f_act_reading_npc_dialog) tkl)
    by (destruct inc; [right; left; reflexivity | right; right; left; reflexivity]).
  assert (Q : exists s0, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s0)) /\ (if inc then 0 <= s0 < 8 else s0 = 8))
    by (exists s; split; [exact Ls | unfold inc; destruct (Z.eqb_spec s 8); cbn [negb]; lia]).
  destruct (tk_run (stpcx inc) inc 536875782 _
              (fun m0 => exists s0, Mem.load Mint16unsigned m0 bm 24 = Some (Vint (Int.repr s0)) /\ (if inc then 0 <= s0 < 8 else s0 = 8))
              J (st_start inc)
              ltac:(intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity) ltac:(vm_compute; discriminate)
              m t m' vres c0 Vm FW RC Hb Ha Hf Q EV) as (FM & FW' & (P1 & P2 & P3 & P4) & PF).
  split; [exact FM |]. split; [exact FW' |]. split; [exact P1 |]. split; [exact P2 |]. split; [exact P3 |]. split; [| exact PF].
  rewrite (P4 s Ls Rs). unfold inc. destruct (Z.eqb_spec s 8) as [-> |]; reflexivity.
Qed.
End TK.
