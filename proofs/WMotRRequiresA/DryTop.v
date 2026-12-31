(* DryTop.v -- execute_mario_action keeps a fact D of memory, and its result is a number with none of the bits WAT, if each of its calls keeps D. *)
(* FrameSplit.frame_stage gives the frame world at every call; its proof does not say it at the calls inside, so the stages are run again here with D beside them. *)
(*   kcall f     the call of f keeps D (update_mario_inputs: gives it); it may assume the frame world on both sides and the dispatch facts *)
(*   ema_dry     the result, from the rows *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario math_util level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 300.

(* the statement a run that returns ends in *)
Fixpoint noret (s : statement) : bool := match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ | Sbreak | Scontinue => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => noret a && noret b | Sswitch _ l => noretl l | _ => false end
with noretl (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => noret s && noretl r end.
Lemma nr_seq : forall l, noretl l = true -> noret (seq_of_labeled_statement l) = true.
Proof. induction l as [ | c s l IH ]; cbn; intros H; [ reflexivity | apply andb_prop in H as (A & B); rewrite A; exact (IH B) ]. Qed.
Lemma nr_sel : forall n l, noretl l = true -> noretl (select_switch n l) = true.
Proof.
  intros n l H. unfold select_switch.
  assert (E : noretl (select_switch_default l) = true).
  { clear n. induction l as [ | [c | ] s l IH ]; cbn in *; [ exact H | apply andb_prop in H as (_ & B); exact (IH B) | exact H ]. }
  assert (C : forall l', select_switch_case n l = Some l' -> noretl l' = true).
  { clear E. induction l as [ | [c | ] s l IH ]; intros l' E; cbn in *; [ discriminate E | | apply andb_prop in H as (_ & B); exact (IH B l' E) ].
    destruct (zeq c n); [ injection E as <-; exact H | apply andb_prop in H as (_ & B); exact (IH B l' E) ]. }
  destruct (select_switch_case n l) as [ l' | ]; [ exact (C l' eq_refl) | exact E ].
Qed.
Lemma noret_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> noret s = true -> forall v, out <> Out_return v.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros N w; cbn [noret] in N; try discriminate N; try discriminate;
    try (pose proof N as N0; apply andb_prop in N0 as (Na & Nb)); auto.
  - destruct b; auto.
  - match goal with O : out_break_or_return _ _ |- _ => destruct O; [ discriminate | exact (IHexec_stmt Na w) ] end.
  - match goal with O : out_break_or_return _ _ |- _ => destruct O; [ discriminate | exact (IHexec_stmt2 Nb w) ] end.
  - specialize (IHexec_stmt (nr_seq _ (nr_sel n _ N))). destruct out; cbn; try discriminate. exact (IHexec_stmt w).
Qed.
Fixpoint tl_ret (s : statement) : statement := if fs_pure s then s else match s with Ssequence a b => if noret a then tl_ret b else s | _ => s end.
Lemma tl_ok : forall ge e s le m t le' m' v, exec_stmt function_entry2 ge e le m s t le' m' (Out_return v) ->
  exists le0 m0 t0, exec_stmt function_entry2 ge e le0 m0 (tl_ret s) t0 le' m' (Out_return v).
Proof.
  intros ge e s. induction s; intros le m t le' m' v H; cbn [tl_ret]; try (match goal with |- context [if ?b then _ else _] => destruct b end); try (do 3 eexists; exact H).
  destruct (noret s1) eqn:N; [ | do 3 eexists; exact H ].
  inv H; [ eapply IHs2; eassumption | ].
  match goal with X : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => destruct (noret_ok _ _ _ _ _ _ _ _ _ X N v eq_refl) end.
Qed.
Definition RV (Q : val -> Prop) (out : outcome) : Prop := forall v ty, out = Out_return (Some (v, ty)) -> Q v.

Section CH.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation mem_ok := (mem_ok_lp bm MWF).
Notation evf := (eval_funcall function_entry2 ge).
Notation xs := (exec_stmt function_entry2 ge empty_env).
(* what HeightFrame.frame_FS gives frame_stage *)
Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF (call_gate bm SafeB) (reached_v2 lp).
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
Hypothesis HnsBM : ~ SafeB bm.
Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.
Hypothesis Hrc : seg_call_rows_fr lp bm MWF.
Hypothesis Hrr : slot_rows lp bm MWF.
Hypothesis Hra : seg_any_rows lp bm MWF.
Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.
Variables K D : mem -> Prop.   (* K: up to the dispatch loop; D: from there *)
Definition kcall (P Q : mem -> Prop) (f : ident) : Prop := forall fd v m t m' vr c, resolves lp f fd ->
  mem_ok m -> fworld lp bm m -> row_pre lp bm f v m -> mem_ok m' -> fworld lp bm m' -> post_of bm f m' vr -> read_cells bm m c -> budget_ok c ->
  evf m fd [v] t m' vr -> P m -> Q m'.
Section FRAME.
Variable c0 : MarioFoot.start.
Hypothesis Hb : budget_ok (MarioFoot.st_c c0).
Hypothesis Htk : MarioFoot.st_tk c0.
Notation FSc := (FS lp bm MWF c0).
Lemma FS_rd : forall m, FSc m -> mem_ok m /\ fworld lp bm m /\ exists c, read_cells bm m c /\ budget_ok c.
Proof using Hb.
  intros m (A & B & c & R & C & _). split; [ exact A | split; [ exact B | exists c; split; [ exact R | ] ] ].
  exact (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved wmotr_cannon wmotr_cannons_proved _ c Hb C).
Qed.
Lemma one : forall (P Q : mem -> Prop) s f le m t le' m' out, gms_call mario._gMarioState tyMSp s = Some f -> In (OCall f) ema_obls -> kcall P Q f ->
  FSc m -> xpre bm f m -> spre bm f m -> P m -> xs le m s t le' m' out -> FSc m' /\ Q m' /\ exists vr, post_of bm f m' vr.
Proof using All.
  intros P Q s f le m t le' m' out Eg I KC HF Hx Hs HP X.
  destruct (ocall_ev lp s f le m t le' m' out Eg X) as (fd & v & t1 & vr & R & Gv & Ev).
  destruct (FS_rd m HF) as (Ok & FW & c & Rc & Bc).
  assert (Tk : is_mpi f = true -> MarioFoot.st_tk c0) by (intros _; exact Htk).
  destruct (ocall_stepR lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 s f le m t le' m' out Hb Eg I Tk (fun fd v R => Hrc f fd v I R) HF Hx Hs X) as (HF' & _).
  destruct (FS_rd m' HF') as (Ok' & FW' & _).
  destruct (Hrc f fd v I R m t1 m' vr c Ok FW (conj (conj Gv Hx) Hs) Ok' Rc Bc Ev) as (_ & _ & _ & Po).
  split; [ exact HF' | split; [ | exists vr; exact Po ] ].
  exact (KC fd v m t1 m' vr c R Ok FW (conj (conj Gv Hx) Hs) Ok' FW' Po Rc Bc Ev HP).
Qed.
End FRAME.
  Local Notation J := (FrameSplit.J lp bm MWF).
  Lemma iter_c : forall (c0 : MarioFoot.start) le m t le' m' out, J c0 le m ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP)) t le' m' out ->
    m' = m \/ (fresh bm m /\ exists f fd v t1 vr, In f disps /\ grp_ok bm f m /\ resolves lp f fd /\ gms_val lp v m /\ eval_funcall function_entry2 ge m fd [v] t1 m' vr).
  Proof.
    intros c0 le m t le' m' out HJ H.
    inv H.
    2: { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
         match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
           destruct b; inv Hx; left; reflexivity end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _,
                    Hbv : bool_val _ _ _ = Some ?b |- _ =>
      destruct b; inv Hx; rename Hbv into Hbool end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in He; rename He into Hil end.
    match goal with HJ0 : J c0 _ ?M |- _ => assert (Hfr : fresh bm M) end.
    { destruct HJ as (_ & [Hz | Hf]); [| exact Hf]. rewrite Hz in Hil. injection Hil as <-.
      cbn in Hbool. discriminate Hbool. }
    pose proof (proj1 HJ) as HF.
    destruct lb_temps as (Ex1 & Ex2 & E12).
    match goal with Hl : exec_stmt _ _ _ _ _ ?S _ _ _ _ |- _ =>
      assert (ES : S = p_lb EP) by reflexivity; rewrite ES, lb_full in Hl; clear ES end.
    pose proof lb_ls_disps as Ed.
    set (ls := lb_ls (p_lb EP)) in *.
    assert (Etab : disp_tab_ls ls = disp_tab) by reflexivity.
    clearbody ls.
    destruct (disp_ls_in ls disps Ed) as (Ddef & Dcase).
    match goal with Hl : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename Hl into Hb1 end.
    inv Hb1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
                 match goal with Hs : Out_normal <> Out_normal |- _ => congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'33 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) ?v |- _ =>
      rename He into E1; rename v into vg1 end.
    match goal with Hl : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename Hl into Hb2 end.
    inv Hb2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
                 match goal with Hs : Out_normal <> Out_normal |- _ => congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'34 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._action _) ?v |- _ =>
      rename He into E2; rename v into vg2 end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) ?v |- _ =>
      rename He into E3; rename v into vg3 end.
    match goal with Hw : sem_switch_arg _ _ = Some _ |- _ => rename Hw into Hsw end.
    (* the switch value is the action cell's group *)
    pose proof (act_of_tmp lp LOm bm MWF Hgms _ _ _ _ _ (proj2 (proj2 (proj1 HF))) E1 E2) as Lact.
    apply eval_expr_Ebinop_inv in E3 as (va & vb & Ea & Eb & Sb).
    apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
    apply eval_expr_Econst_int_val in Eb. subst vb.
    cbn [typeof] in Sb, Hsw.
    destruct (sw_and_448 _ _ _ _ Sb) as (a & -> & ->).
    rewrite sw_arg_ui in Hsw. injection Hsw as <-.
    match type of Lact with Mem.load _ ?M _ _ = _ =>
      assert (Hgrp : forall f, In (Int.unsigned (Int.and a (Int.repr 448)), f) disp_tab -> grp_ok bm f M) end.
    { intros f Hin. exists a. split; [exact Lact |]. symmetry. exact (disp_grp_tab _ _ Hin). }
    match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
    unfold select_switch in Kx.
    destruct (select_switch_case _ ls) as [l'|] eqn:Esc.
    - right. split; [ exact Hfr | ]. destruct (select_case_shape _ _ _ Esc) as (s & rest & ->).
      destruct (Dcase _ s rest Esc) as (f & Ef & If & It). rewrite Etab in It.
      cbn [seq_of_labeled_statement] in Kx.
      destruct (disp_case_spec s f Ef) as (tv & o & rt & cc & y & ty & -> & -> & Eg).
      match type of Hfr with fresh _ ?M => assert (X : exists lx1 t1 lx2 out1, exec_stmt function_entry2 ge empty_env lx1 M (Ssequence (Sset tv (Evar mario._gMarioState tyMSp)) (Scall (Some y) (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])) t1 lx2 m' out1) end.
      { inv Kx; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) Sbreak) _ _ _ _ |- _ => inv Hs end;
          try (match goal with Hbk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbk end); try congruence;
          match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hs end;
          try (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end); do 4 eexists; eassumption. }
      destruct X as (lx1 & tx1 & lx2 & ox1 & X). destruct (ocall_ev lp _ f _ _ _ _ _ _ Eg X) as (fd & v & tx2 & vr & R & Gv & Ev).
      exists f, fd, v, tx2, vr. exact (conj If (conj (Hgrp f It) (conj R (conj Gv Ev)))).
    - left. rewrite Ddef in Kx. cbn in Kx. inv Kx. reflexivity.
  Qed.

(* ---- the loop and the rest ---- *)
Variable BITS : int.
Hypothesis Ku : kcall (fun _ => True) K mario._update_mario_inputs.
Hypothesis Kh : kcall K K mario._mario_handle_special_floors.
Hypothesis Km : kcall K K mario._mario_process_interactions.
Hypothesis KD : forall m, K m -> fresh bm m -> D m.
(* XF: more facts of every stage from the dispatch on (FSX below); a dispatcher's row may assume them on both sides *)
Variable XF : mem -> Prop.
Hypothesis Dd : forall f, In f disps -> kcall (fun m => XF m /\ D m) (fun m' => XF m' -> D m') f.
Hypothesis Ds : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> kcall D D f.
Hypothesis Da : forall f fty al fd vs m t m' vr, In (OAny f fty al) ema_live -> resolves lp f fd -> fworld lp bm m -> evf m fd vs t m' vr -> D m -> D m'.
Hypothesis Db : forall st le m t le' m' out, In st ema_blks -> MWF m -> fworld lp bm m -> xs le m st t le' m' out -> D m -> D m'.
Hypothesis Dv : forall m, D m -> exists p, Mem.load Mint32 m bm 8 = Some (Vint p) /\ Int.and p BITS = Int.zero.
Lemma pf_fo : FrameSplit.fo_of (prog_comp_env mario.prog) mario._MarioState mario._particleFlags = Some (8, Full).
Proof. vm_compute. reflexivity. Qed.
  Lemma pf_of_tmp : forall x le m v1 v2,
    MWF m ->
    eval_expr ge empty_env le m (Evar mario._gMarioState tyMSp) v1 ->
    eval_expr ge empty_env (PTree.set x v1 le) m
      (Efield (Ederef (Etempvar x tyMSp) (Tstruct mario._MarioState noattr)) mario._particleFlags tuint) v2 ->
    Mem.load Mint32 m bm 8 = Some v2.
  Proof.
    intros x le m v1 v2 HM E1 E2.
    pose proof (eval_gms lp _ _ _ E1) as (gb & Hg & Hl).
    apply eval_expr_Efield_load in E2 as (loc & ofs & bf & L & Dx).
    destruct (lv_field lp LOm _ _ _ _ _ _ _ _ _ _ L eq_refl pf_fo) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst bf.
    destruct (ex_agg lp _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite PTree.gss in L0. injection L0 as ->.
    destruct (Hgms m HM gb loc o0 Hg Hl) as [-> ->].
    clear -Dx. cbn [fst snd] in Dx. rewrite Ptrofs.add_zero_l in Dx.
    assert (E8 : Ptrofs.unsigned (Ptrofs.repr 8) = 8) by (vm_compute; reflexivity).
    inversion Dx as [ c v0 A0 A1 | A0 | A0 | ]; subst; [ | discriminate A0 | discriminate A0 ].
    injection A0 as <-. unfold Mem.loadv in A1. rewrite E8 in A1. exact A1.
  Qed.
Section RUN.
Variable c0 : MarioFoot.start.
Hypothesis Hb : budget_ok (MarioFoot.st_c c0).
Hypothesis Htk : MarioFoot.st_tk c0.
Notation FSc := (FS lp bm MWF c0).
Notation Jc := (FrameSplit.J lp bm MWF c0).
Hypothesis FSX : forall m, FSc m -> XF m.
Lemma iter_D : forall le m t le' m' out, Jc le m -> D m ->
  xs le m (Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP)) t le' m' out -> Jc le' m' /\ D m'.
Proof using All.
  intros le m t le' m' out HJ HD Y.
  assert (HJ' : Jc le' m') by exact (iter_J lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 le m t le' m' out Hb Hrc HJ Y).
  split; [ exact HJ' | ]. destruct (iter_c c0 le m t le' m' out HJ Y) as [ -> | (Fr & f & fd & v & t1 & vr & If & Gr & R & Gv & Ev) ]; [ exact HD | ].
  destruct (FS_rd c0 Hb m (proj1 HJ)) as (Ok & FW & c & Rc & Bc). destruct (FS_rd c0 Hb m' (proj1 HJ')) as (Ok' & FW' & _).
  assert (Rp : row_pre lp bm f v m) by exact (conj (conj Gv (disp_xpre bm f m If Fr Gr)) (disp_spre bm f m If)).
  destruct (Hrc f fd v (in_disp_obls f If) R m t1 m' vr c Ok FW Rp Ok' Rc Bc Ev) as (_ & _ & _ & Po).
  exact (Dd f If fd v m t1 m' vr c R Ok FW Rp Ok' FW' Po Rc Bc Ev (conj (FSX m (proj1 HJ)) HD) (FSX m' (proj1 HJ'))).
Qed.
Lemma loop_D : forall s1 s2 le m t le' m' out, s1 = Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP) -> s2 = Sskip ->
  Jc le m -> D m -> xs le m (Sloop s1 s2) t le' m' out -> FSc m' /\ D m'.
Proof using All.
  assert (Y : forall e0 le m S t le' m' out, exec_stmt function_entry2 ge e0 le m S t le' m' out -> e0 = empty_env ->
    S = Sloop (Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP)) Sskip -> Jc le m -> D m -> FSc m' /\ D m');
    [ | intros s1 s2 le m t le' m' out -> -> HJ HD H; exact (Y _ _ _ _ _ _ _ _ H eq_refl eq_refl HJ HD) ].
  intros e0 le m S t le' m' out H. induction H; intros Ee ES HJ HD; try discriminate ES; injection ES as -> ->; subst e.
  - destruct (iter_D _ _ _ _ _ _ HJ HD H) as (A & B). exact (conj (proj1 A) B).
  - destruct (iter_D _ _ _ _ _ _ HJ HD H) as (A & B). inv H1. exact (conj (proj1 A) B).
  - destruct (iter_D _ _ _ _ _ _ HJ HD H) as (A & B). inv H1. exact (IHexec_stmt3 eq_refl eq_refl A B).
Qed.
Definition PD (m : mem) : Prop := FSc m /\ D m.
Lemma obl_D : forall o, In o (obls_ofw (p_suf EP)) -> obl_ok ge mario._gMarioState tyMSp PD o.
Proof using All.
  intros o I. assert (Lv : In o ema_live) by (unfold ema_live; do 2 (apply in_or_app; right); exact I).
  assert (Ns : nonspecial o = true) by (pose proof suf_w_nonspecial as N; rewrite forallb_forall in N; exact (N o I)).
  pose proof (obl_FS lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 o Hrc Hra Hb Lv Ns) as O.
  destruct o as [f | f fty al | st]; cbn [obl_ok] in *.
  - intros le bf fd m v v' rt cc t m' vr E C S F T (HF & HK) Ev. pose proof (O le bf fd m v v' rt cc t m' vr E C S F T HF Ev) as HF'. split; [ exact HF' | ].
    assert (C' : v' = v) by (unfold tyMSp in C; cbn in C; destruct v; try discriminate C; injection C as <-; reflexivity). subst v'.
    destruct (FS_rd c0 Hb m HF) as (Ok & FW & c & Rc & Bc). destruct (FS_rd c0 Hb m' HF') as (Ok' & FW' & _).
    cbn [nonspecial] in Ns. apply negb_true_iff, orb_false_iff in Ns as [Ns Nd]. apply orb_false_iff in Ns as [Nu Nf].
    assert (Rp : row_pre lp bm f v m).
    { split; [ split; [ exact (eval_gms lp _ _ _ E) | unfold xpre; rewrite Nf, Nd; exact Logic.I ] | ]. unfold spre, is_mpi. unfold is_fk in Nf. apply orb_false_iff in Nf as [_ Nf]. rewrite Nf. exact Logic.I. }
    assert (Po : post_of bm f m' vr) by (unfold post_of; rewrite Nu, Nf, Nd; exact Logic.I).
    exact (Ds f I fd v m t m' vr c (ex_intro _ bf (conj S F)) Ok FW Rp Ok' FW' Po Rc Bc Ev HK).
  - intros le bf fd m tyargs tyres cc vargs t m' vr C S F T E (HF & HK) Ev.
    split; [ exact (O le bf fd m tyargs tyres cc vargs t m' vr C S F T E HF Ev) | ].
    exact (Da f fty al fd vargs m t m' vr Lv (ex_intro _ bf (conj S F)) (proj1 (proj2 (FS_rd c0 Hb m HF))) Ev HK).
  - intros le m t le' m' out (HF & HK) X. split; [ exact (O le m t le' m' out HF X) | ].
    destruct (FS_rd c0 Hb m HF) as ((_ & _ & HM) & FW & _).
    refine (Db st le m t le' m' out _ HM FW X HK). unfold ema_blks. apply in_flat_map. exists (OBlk st). split; [ exact (ema_live_incl _ Lv) | left; reflexivity ].
Qed.
Lemma clw_D : forall s l, clw s = Some l -> Forall (obl_ok ge mario._gMarioState tyMSp PD) l -> hs lp PD PD s.
Proof using All.
  induction s; intros ol E F; cbn [clw] in E; try exact (cl_sound ge mario._gMarioState tyMSp PD _ ol E F).
  destruct (dead_guard s1) eqn:Hd.
  - apply (hs_seq lp _ PD); [ | exact (IHs2 ol E F) | intros; assumption ].
    intros le m t le' m' out (HF & HK) X. destruct (dead_guard_spec s1 Hd) as (x1 & x2 & x3 & n & s0 & -> & Hn).
    destruct (FS_rd c0 Hb m HF) as ((_ & _ & HM) & FW & _).
    rewrite (guard_mem lp LOm bm MWF Hgms x1 x2 x3 n s0 le m t le' m' out HM (proj1 (proj2 FW)) Hn X). exact (conj HF HK).
  - destruct (cl_head (Ssequence s1 s2)); [ exact (cl_sound ge mario._gMarioState tyMSp PD _ ol E F) | ].
    destruct (ocat_some _ _ _ E) as (x & y & Hx & Hy & ->). apply Forall_app in F. destruct F as (Fx & Fy).
    apply (hs_seq lp _ PD); [ | exact (IHs2 y Hy Fy) | intros; assumption ].
    exact (cl_sound ge mario._gMarioState tyMSp PD _ x Hx Fx).
Qed.
Lemma suf_D : hs lp PD PD (p_suf EP).
Proof using All. apply (clw_D _ _ suf_clw). apply Forall_forall. exact obl_D. Qed.
Lemma tail_eq : exists a b, tl_ret (p_suf EP) = Ssequence (Sset a (Evar mario._gMarioState tyMSp)) (Ssequence (Sset b (Efield (Ederef (Etempvar a tyMSp) (Tstruct mario._MarioState noattr)) mario._particleFlags tuint)) (Sreturn (Some (Etempvar b tuint)))).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.
Lemma tail_val : forall le m t le' m' v ty, FSc m' -> D m' -> xs le m (p_suf EP) t le' m' (Out_return (Some (v, ty))) -> exists p, v = Vint p /\ ty = tuint /\ Int.and p BITS = Int.zero.
Proof using All.
  intros le m t le' m' v ty HF HD X. destruct (tl_ok _ _ _ _ _ _ _ _ _ X) as (le0 & m0 & t0 & Y). clear X.
  destruct tail_eq as (a & b & E). assert (Pu : fs_pure (tl_ret (p_suf EP)) = true) by (rewrite E; reflexivity).
  pose proof (fs_pure_mem _ _ _ _ _ _ _ _ _ Y Pu) as M. subst m0. rewrite E in Y. clear E Pu.
  destruct (Dv m' HD) as (p & L & Z). exists p.
  inv Y; [ | match goal with W : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv W end ].
  match goal with W : exec_stmt _ _ _ _ _ (Sset a _) _ _ _ _ |- _ => inv W end.
  match goal with W : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv W end; [ | match goal with W : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv W end ].
  match goal with W : exec_stmt _ _ _ _ _ (Sset b _) _ _ _ _ |- _ => inv W end.
  match goal with W : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv W end.
  match goal with W : eval_expr _ _ _ _ (Etempvar b _) _ |- _ => apply eval_expr_Etempvar_val in W; rewrite PTree.gss in W; injection W as <- end.
  destruct (FS_rd c0 Hb m2 HF) as ((_ & _ & HM) & _).
  match goal with E1 : eval_expr _ _ _ _ (Evar _ _) _, E2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => pose proof (pf_of_tmp _ _ _ _ _ HM E1 E2) as L' end.
  rewrite L in L'. injection L' as <-. auto.
Qed.
Definition OK0 (vr : val) (ty : type) : Prop := exists p, vr = Vint p /\ (exists sg a, ty = Tint I32 sg a) /\ Int.and p BITS = Int.zero.
Definition ro (out : outcome) : Prop := match out with Out_return (Some (v, ty)) => OK0 v ty | Out_return None => False | _ => True end.
Lemma nr_ro : forall le m s t le' m' out, xs le m s t le' m' out -> noret s = true -> ro out.
Proof. intros le m s t le' m' out X N. pose proof (noret_ok _ _ _ _ _ _ _ _ _ X N) as W. destruct out; try exact Logic.I. destruct (W o eq_refl). Qed.
Definition hr (P Q : mem -> Prop) (s : statement) : Prop := forall le m t le' m' out, P m -> xs le m s t le' m' out -> (out = Out_normal -> Q m') /\ ro out.
Lemma hr_seq : forall P Q R s1 s2, hr P Q s1 -> hr Q R s2 -> hr P R (Ssequence s1 s2).
Proof.
  intros P Q R s1 s2 A B le m t le' m' out HP X. inv X.
  - match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _, X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ => exact (B _ _ _ _ _ _ (proj1 (A _ _ _ _ _ _ HP X1) eq_refl) X2) end.
  - match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => split; [ congruence | exact (proj2 (A _ _ _ _ _ _ HP X1)) ] end.
Qed.
Lemma hr_nr : forall P Q s, noret s = true -> (forall le m t le' m' out, P m -> xs le m s t le' m' out -> Q m') -> hr P Q s.
Proof. intros P Q s N H le m t le' m' out HP X. split; [ intros _; exact (H _ _ _ _ _ _ HP X) | exact (nr_ro _ _ _ _ _ _ _ X N) ]. Qed.
(* `return 0' *)
Definition r0 (s : statement) : bool := match s with Sreturn (Some (Econst_int n (Tint I32 _ _))) => Int.eq n Int.zero | _ => false end.
Fixpoint ret0 (s : statement) : bool := noret s || r0 s || match s with Ssequence a b | Sifthenelse _ a b => ret0 a && ret0 b | _ => false end.
Lemma ret0_ok : forall s le m t le' m' out, ret0 s = true -> xs le m s t le' m' out -> ro out.
Proof.
  induction s; intros le m t le' m' out R X; cbn [ret0] in R; apply orb_prop in R as [ R | R ]; try discriminate R;
    try (apply orb_prop in R as [ R | R ]; [ exact (nr_ro _ _ _ _ _ _ _ X R) | ]); try discriminate R.
  - apply andb_prop in R as (A & B). inv X; eauto.
  - apply andb_prop in R as (A & B). inv X. destruct b; eauto.
  - destruct o as [ e | ]; [ | discriminate R ]. destruct e; try discriminate R. destruct t0; try discriminate R. destruct i0; try discriminate R.
    cbn [r0] in R. pose proof (Int.eq_spec i Int.zero) as E. rewrite R in E. subst i. inv X.
    match goal with W : eval_expr _ _ _ _ _ _ |- _ => apply eval_expr_Econst_int_val in W; subst end.
    exists Int.zero. split; [ reflexivity | split; [ | apply Int.and_zero_l ] ]. do 2 eexists; reflexivity.
Qed.
Lemma suf_ro : hr PD (fun _ => True) (p_suf EP).
Proof using All.
  intros le m t le' m' out HP X. split; [ intros _; exact Logic.I | ]. destruct (suf_D _ _ _ _ _ _ HP X) as (HF & HD).
  destruct out as [ | | | [ (v, ty) | ] ]; try exact Logic.I.
  - destruct (tail_val _ _ _ _ _ _ _ HF HD X) as (p & E & T & Z). exists p. split; [ exact E | split; [ rewrite T; do 2 eexists; reflexivity | exact Z ] ].
  - destruct (tl_ok _ _ _ _ _ _ _ _ _ X) as (le0 & m0 & t0 & Y). destruct tail_eq as (a & b & E). rewrite E in Y. inv Y.
    2: { match goal with W : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv W end. }
    match goal with W : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv W end; match goal with W : exec_stmt _ _ _ _ _ (Sset b _) _ _ _ _ |- _ => inv W end.
    match goal with W : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv W end.
Qed.
Theorem ema_dry : forall m vargs t m' vr, FSc m -> coll_slots bm m -> evf m (Internal mario.f_execute_mario_action) vargs t m' vr ->
  exists p, vr = Vint p /\ Int.and p BITS = Int.zero.
Proof using All.
  intros m vargs t m' vr HF Hsl0 Hev. pose proof Hrr as (Rrs & Ru & Rh).
    pose proof pieces_pure as PP. repeat rewrite andb_true_iff in PP.
    destruct PP as ((((Pa0 & Ps8) & Ps9) & Pfc) & Pr0).
    destruct pieces_calls as (Cu & Ch & Cmp).
    destruct pieces_cl as (Lfl & Lrs & Lsuf).
    pose proof pieces_nonspecial as NS. rewrite !forallb_app in NS.
    apply andb_true_iff in NS as [NSfl NS]. apply andb_true_iff in NS as [NSrs NSsuf].
    assert (Ifl : forall o, In o (obls_of (p_fl EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; apply in_or_app; left; exact Ho).
    assert (Irs : forall o, In o (obls_of (p_rs EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; apply in_or_app; right; apply in_or_app; left; exact Ho).
    assert (Isuf : forall o, In o (obls_ofw (p_suf EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; do 2 (apply in_or_app; right); exact Ho).
    assert (Iu : In (OCall mario._update_mario_inputs) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    assert (Ih : In (OCall mario._mario_handle_special_floors) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; left; reflexivity).
    assert (Imp : In (OCall mario._mario_process_interactions) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; right; left; reflexivity).
    pose proof specials_distinct as (D1 & D2 & _ & D4 & D5 & D6 & D7).
    (* the stages *)
    assert (Sfl : hs lp (FS lp bm MWF c0) (FS lp bm MWF c0) (p_fl EP)) by exact (hs_cl lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 _ Hrc Hra Hb Lfl Ifl NSfl).
    assert (Srs : hs lp (FS lp bm MWF c0) (FS lp bm MWF c0) (p_rs EP)) by exact (hs_cl lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 _ Hrc Hra Hb Lrs Irs NSrs).
    assert (Su : hs lp (FS lp bm MWF c0) (FSf lp bm MWF c0) (p_u EP)).
    { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb Cu Iu (fun _ => Htk) Hrc).
      - intros m0 H0. split; [exact H0 |]. split; [unfold xpre; rewrite D5, D4; exact I | exact I].
      - intros m0 vr0 H0 Hp. unfold post_of in Hp. unfold is_umi in Hp. rewrite Pos.eqb_refl in Hp.
        exact (conj H0 Hp). }
    assert (Sh : hs lp (FSf lp bm MWF c0) (FSf lp bm MWF c0) (p_h EP)).
    { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb Ch Ih (fun _ => Htk) Hrc).
      - intros m0 (H0 & H1). split; [exact H0 |]. split; [unfold xpre, is_fk; rewrite Pos.eqb_refl; exact H1 | exact I].
      - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, orb_true_r in Hp.
        exact (conj H0 Hp). }
    assert (Smp : hs lp (fun m0 => FSf lp bm MWF c0 m0 /\ mpi_in bm m0) (FSf lp bm MWF c0) (p_mp EP)).
    { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb Cmp Imp (fun _ => Htk) Hrc).
      - intros m0 ((H0 & H1) & H2). split; [exact H0 |].
        split; [unfold xpre, is_fk; rewrite Pos.eqb_refl, orb_true_r; exact H1 |].
        unfold spre, is_mpi. rewrite Pos.eqb_refl. exact H2.
      - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, !orb_true_r in Hp.
        exact (conj H0 Hp). }
    (* ... and the slots fact beside them, up to the interactions *)
    set (SL := fun (P : mem -> Prop) m0 => P m0 /\ coll_slots bm m0).
    set (SM := fun (P : mem -> Prop) m0 => P m0 /\ mpi_in bm m0).
    destruct pieces_early as (Efl & Crs).
    assert (Xfl : hs lp (SL (FS lp bm MWF c0)) (SL (FS lp bm MWF c0)) (p_fl EP)).
    { intros le m0 t0 le' m1 out (H0 & H1) Hx. split; [exact (Sfl _ _ _ _ _ _ H0 Hx) |].
      rewrite Efl in Hx. destruct H0 as ((_ & _ & HM0) & Hw0 & _).
      exact (flags_slots lp LOm bm MWF Hgms m0 HM0 Hw0 _ _ _ _ _ Hx H1). }
    assert (Xrs : hs lp (SL (FS lp bm MWF c0)) (SL (FS lp bm MWF c0)) (p_rs EP)).
    { refine (hs_slots lp bm MWF c0 _ _ (FS lp bm MWF c0) (FS lp bm MWF c0) _ _ Hb Crs Rrs _ (fun _ H0 => H0) Srs).
      intros m0 H0. split; [exact H0 |]. unfold xpre. exact I. }
    assert (Xu : hs lp (SL (FS lp bm MWF c0)) (SM (FSf lp bm MWF c0)) (p_u EP)).
    { refine (hs_slots lp bm MWF c0 _ _ (FS lp bm MWF c0) (FSf lp bm MWF c0) _ _ Hb Cu Ru _ (fun _ H0 => proj1 H0) Su).
      intros m0 H0. split; [exact H0 |]. unfold xpre. rewrite D5, D4. exact I. }
    assert (Xh : hs lp (SM (FSf lp bm MWF c0)) (SM (FSf lp bm MWF c0)) (p_h EP)).
    { refine (hs_slots lp bm MWF c0 _ _ (FSf lp bm MWF c0) (FSf lp bm MWF c0) _ _ Hb Ch Rh _ (fun _ H0 => proj1 H0) Sh).
      intros m0 (H0 & H1). split; [exact H0 |]. unfold xpre, is_fk. rewrite Pos.eqb_refl. exact H1. }

    set (SMf := fun m0 => FSf lp bm MWF c0 m0 /\ mpi_in bm m0).
    assert (Nr : noret (p_fl EP) = true /\ noret (p_rs EP) = true /\ noret (p_u EP) = true /\ noret (p_h EP) = true /\ noret (p_mp EP) = true /\ noret (p_lb EP) = true
      /\ noret (p_a0 EP) = true /\ noret (p_s8 EP) = true /\ noret (p_s9 EP) = true /\ ret0 (p_fc EP) = true /\ ret0 (p_r0 EP) = true) by (vm_compute; repeat split; reflexivity).
    destruct Nr as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11).
    assert (Wu : hr (SL (FS lp bm MWF c0)) (fun m0 => SMf m0 /\ K m0) (p_u EP)).
    { apply (hr_nr _ _ _ N3). intros le m0 t0 le' m1 out H0 X. split; [ exact (Xu _ _ _ _ _ _ H0 X) | ].
      refine (proj1 (proj2 (one c0 Hb Htk (fun _ => True) K _ _ le m0 t0 le' m1 out Cu Iu Ku (proj1 H0) _ _ Logic.I X))).
      - unfold xpre. rewrite D5, D4. exact Logic.I.
      - exact Logic.I. }
    assert (Wh : hr (fun m0 => SMf m0 /\ K m0) (fun m0 => SMf m0 /\ K m0) (p_h EP)).
    { apply (hr_nr _ _ _ N4). intros le m0 t0 le' m1 out (H0 & Hk) X. split; [ exact (Xh _ _ _ _ _ _ H0 X) | ].
      refine (proj1 (proj2 (one c0 Hb Htk K K _ _ le m0 t0 le' m1 out Ch Ih Kh (proj1 (proj1 H0)) _ _ Hk X))).
      - unfold xpre, is_fk. rewrite Pos.eqb_refl. exact (proj2 (proj1 H0)).
      - exact Logic.I. }
    assert (Wm : hr (fun m0 => SMf m0 /\ K m0) (fun m0 => FSf lp bm MWF c0 m0 /\ K m0) (p_mp EP)).
    { apply (hr_nr _ _ _ N5). intros le m0 t0 le' m1 out (H0 & Hk) X. split; [ exact (Smp _ _ _ _ _ _ H0 X) | ].
      refine (proj1 (proj2 (one c0 Hb Htk K K _ _ le m0 t0 le' m1 out Cmp Imp Km (proj1 (proj1 H0)) _ _ Hk X))).
      - unfold xpre, is_fk. rewrite Pos.eqb_refl, orb_true_r. exact (proj2 (proj1 H0)).
      - unfold spre, is_mpi. rewrite Pos.eqb_refl. exact (proj2 H0). }
    assert (Wf : hr (fun m0 => FSf lp bm MWF c0 m0 /\ K m0) (fun m0 => FSr lp bm MWF c0 m0 /\ D m0) (p_fc EP)).
    { intros le m0 t0 le' m1 out ((H0 & Hf) & Hk) X. split; [ | exact (ret0_ok _ _ _ _ _ _ _ N10 X) ]. intros ->.
      pose proof (fs_pure_mem _ _ _ _ _ _ _ _ _ X Pfc) as E. subst m1. destruct Hf as [ Hn | Hf ].
      - destruct (fc_null_returns lp LOm bm MWF Hgms le m0 t0 le' m0 (proj2 (proj2 (proj1 H0))) Hn X).
      - exact (conj (conj H0 Hf) (KD m0 Hk Hf)). }
    assert (Wl : hr (fun m0 => FSr lp bm MWF c0 m0 /\ D m0) PD (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip)).
    { apply hr_nr; [ cbn [noret]; rewrite N6; reflexivity | ]. intros le m0 t0 le' m1 out ((H0 & Hf) & Hd) X. rewrite pieces_test in X.
      exact (loop_D _ _ le m0 t0 le' m1 out eq_refl eq_refl (conj H0 (or_intror Hf)) Hd X). }
    assert (Pn : forall s, noret s = true -> fs_pure s = true -> hr (SL (FS lp bm MWF c0)) (SL (FS lp bm MWF c0)) s).
    { intros s N P. apply (hr_nr _ _ _ N). intros le m0 t0 le' m1 out H0 X. rewrite (fs_pure_mem _ _ _ _ _ _ _ _ _ X P). exact H0. }
    assert (Body : hr (SL (FS lp bm MWF c0)) (fun _ => True) (fn_body mario.f_execute_mario_action)).
    { rewrite body_shape.
      apply (hr_seq _ _ _ _ _ (Pn _ N7 Pa0)). refine (hr_seq _ (fun _ => True) _ _ _ _ _).
      2: { intros le m0 t0 le' m1 out _ X. split; [ intros _; exact Logic.I | exact (ret0_ok _ _ _ _ _ _ _ N11 X) ]. }
      apply (hr_seq _ _ _ _ _ (Pn _ N8 Ps8)). apply (hr_seq _ _ _ _ _ (Pn _ N9 Ps9)).
      assert (Th : hr (SL (FS lp bm MWF c0)) (fun _ => True) (Ssequence (p_fl EP) (Ssequence (p_rs EP) (Ssequence (p_u EP) (Ssequence (p_h EP)
        (Ssequence (p_mp EP) (Ssequence (p_fc EP) (Ssequence (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip) (p_suf EP))))))))).
      { apply (hr_seq _ _ _ _ _ (hr_nr _ _ _ N1 Xfl)). apply (hr_seq _ _ _ _ _ (hr_nr _ _ _ N2 Xrs)).
        apply (hr_seq _ _ _ _ _ Wu). apply (hr_seq _ _ _ _ _ Wh). apply (hr_seq _ _ _ _ _ Wm). apply (hr_seq _ _ _ _ _ Wf). exact (hr_seq _ _ _ _ _ Wl suf_ro). }
      intros le m0 t0 le' m1 out H0 X. inv X.
      match goal with W : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; [ exact (Th _ _ _ _ _ _ H0 W) | ] end.
      match goal with W : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv W end. split; [ intros _; exact Logic.I | exact Logic.I ]. }
    inv Hev.
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => change (fn_vars mario.f_execute_mario_action) with (@nil (ident * type)) in Hav; inv Hav end.
    match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ ?o, Ho : outcome_result_value ?o _ _ _ |- _ =>
      rename Ho into Hq; pose proof (proj2 (Body _ _ _ _ _ _ (conj HF Hsl0) Hx)) as R; change (fn_return mario.f_execute_mario_action) with tint in Hq; destruct o as [ | | | [ (v, ty) | ] ]; cbn in Hq, R end.
  all: clear -Hq R; try contradiction.
  destruct Hq as (_ & Hq). destruct R as (p & -> & (sg & a & ->) & Z). exists p. split; [ | exact Z ]. cbn in Hq. injection Hq as <-. reflexivity.
Qed.
End RUN.
End CH.
