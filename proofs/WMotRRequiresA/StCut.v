(* ====================================================================== *)
(* StCut (GOAL 2): a grounded handler walked PIECE BY PIECE.              *)
(*                                                                        *)
(* MvRun walks a whole handler; it stops at a call it has no region for   *)
(* (audio volume, time stop, the death warp).  Here the handler is cut    *)
(* there: gs runs over the real body, walks each statement that holds no  *)
(* such call as one piece (`atom`), from an entry that knows only the     *)
(* action, m and a helper's constant arguments, and crosses the calls by  *)
(* StHole.  It returns the possible (exit, action) pairs.                 *)
(*   What holds between pieces (St): the frame world, a fresh floor, the  *)
(* action, Mario's object, and a MoveChain from the handler's entry       *)
(* cells.  A temp set to m->marioObj stays known to the later pieces.     *)
(*   The request of a time stop (tst) is followed too: kept as at the entry, *)
(* cleared, or not known.  act_putting_on_cap sets ACT_IDLE before it       *)
(* clears the request, so MarioFoot.mf_time holds of the whole handler      *)
(* only: cut_ok checks it at each exit (tok).                               *)
(*   gs_sound: every execution of the statement ends in one of the pairs  *)
(* with St; cut_row: StatSplit's case row for a handler gs accepts.       *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Bool Relations Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs
  Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario audio_external sound_init level_update object_helpers.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRLevel RealFrameLinked AirborneSurface.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirXc AirRun AirSum
  FloorHeight AirMatch FfClass AirStart WMotRWorld FfRun KbRun WithGe BoxCheck MvClass MvKeep KbRow MovSplit StatSplit MvRun.
From SM64.Proofs.WMotRRequiresA Require StHole SfRow ProRows.
Import ListNotations.
Local Open Scope Z_scope.

Module CC := Generic.ClightClosed.
Module H := StHole.

Inductive exk := KN | KB | KR.      (* fell through, break, return *)
Definition outs := list (exk * Z).
(* gTimeStopState since the entry: kept; request cleared; not known *)
Inductive tst := TS | TC | TA.
Definition outt := list (exk * (Z * tst)).
Definition tag (q : tst) (o : outs) : outt := map (fun x => (fst x, (snd x, q))) o.
Definition thole (f : ident) (q : tst) : tst :=
  if Pos.eqb f H.OH._enable_time_stop then TA else if Pos.eqb f H.OH._disable_time_stop then TC else q.
(* an exit of the case acn: a request after has an owner *)
Definition tok (acn : Z) (x : exk * (Z * tst)) : bool :=
  match snd (snd x) with
  | TC => true
  | TS => MarioFoot.nostop acn || negb (MarioFoot.nostop (fst (snd x)))
  | TA => negb (MarioFoot.nostop (fst (snd x)))
  end.
(* a temp known between pieces: an integer, or Mario's object *)
Inductive kvl := KI (i : int) | KO.
Definition kl := list (ident * kvl).
Definition ksv (k : kvl) : sval := match k with KI i => Sconst (Vint i) | KO => Sptr RO Ptrofs.zero end.
Definition kvv (vo : val) (k : kvl) : val := match k with KI i => Vint i | KO => vo end.

(* ---- the temps a statement sets ---- *)
Fixpoint wrs (s : statement) : list ident :=
  match s with
  | Sset id _ => [id]
  | Scall (Some id) _ _ => [id]
  | Sbuiltin (Some id) _ _ _ => [id]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => wrs a ++ wrs b
  | Sswitch _ sl => wrl sl
  | Slabel _ a => wrs a
  | _ => []
  end
with wrl (sl : labeled_statements) : list ident :=
  match sl with LSnil => [] | LScons _ s r => wrs s ++ wrl r end.
Definition ink (kn : kl) (id : ident) : bool :=
  Pos.eqb id mario._m || existsb (fun x => Pos.eqb id (fst x)) kn.
Definition okw (kn : kl) (s : statement) : bool := forallb (fun id => negb (ink kn id)) (wrs s).

(* ---- the calls crossed by StHole, and those inlined ---- *)
Definition hole1 : list ident :=
  [H.SI._raise_background_noise; H.SI._lower_background_noise; H.AX._stop_sound;
   H.OH._enable_time_stop; H.OH._disable_time_stop; H.LU._load_level_init_text;
   H.CAL._trigger_cutscene_dialog; H.IG._create_dialog_inverted_box].
Definition ltw_call (f : ident) (al : list expr) (tyl : list type) : bool :=
  Pos.eqb f H.LU._level_trigger_warp
  && match al, tyl with
     | [Etempvar x (Tpointer _ _); Econst_int i (Tint I32 Signed _)], [Tpointer _ _; Tint I32 Signed _] =>
         Pos.eqb x mario._m && Int.eq i (Int.repr 18)
     | _, _ => false
     end.
Fixpoint callsx (P : ident -> bool) (s : statement) : bool :=
  match s with
  | Scall _ (Evar f _) _ => P f
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => callsx P a || callsx P b
  | Sswitch _ sl => callsl P sl
  | Slabel _ a => callsx P a
  | _ => false
  end
with callsl (P : ident -> bool) (sl : labeled_statements) : bool :=
  match sl with LSnil => false | LScons _ s r => callsx P s || callsl P r end.

(* helper(m, i1, i2) *)
Definition help3 (fd : function) (al : list expr) (tyl : list type) : option kl :=
  match fn_params fd, al, tyl with
  | [(p0, _); (p1, _); (p2, _)],
    [Etempvar x (Tpointer _ _); Econst_int i1 (Tint I32 Signed _); Econst_int i2 (Tint I32 Signed _)],
    [Tpointer _ _; Tint I32 Signed _; Tint I32 Signed _] =>
      if Pos.eqb x mario._m && Pos.eqb p0 mario._m
         && negb (Pos.eqb p1 mario._m) && negb (Pos.eqb p2 mario._m) && negb (Pos.eqb p1 p2)
         && match fn_vars fd with [] => true | _ => false end
      then Some [(p1, KI i1); (p2, KI i2)] else None
  | _, _, _ => None
  end.

(* x = m->marioObj *)
Definition mobj_e : expr :=
  Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._marioObj
    (Tpointer (Tstruct mario._Object noattr) noattr).
Definition mobj_set (s : statement) : option ident :=
  match s with
  | Sset x (Efield (Ederef (Etempvar y (Tpointer (Tstruct s1 (mk_attr false None)) (mk_attr false None)))
              (Tstruct s2 (mk_attr false None))) f (Tpointer (Tstruct s3 (mk_attr false None)) (mk_attr false None))) =>
      if Pos.eqb y mario._m && Pos.eqb s1 mario._MarioState && Pos.eqb s2 mario._MarioState
         && Pos.eqb f mario._marioObj && Pos.eqb s3 mario._Object then Some x else None
  | _ => None
  end.
Lemma mobj_set_eq : forall s x, mobj_set s = Some x -> s = Sset x mobj_e.
Proof.
  intros s x H. unfold mobj_set in H.
  repeat match type of H with context [match ?q with _ => _ end] =>
    lazymatch q with andb _ _ => fail | _ => destruct q; try discriminate H end end.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [| discriminate H] end.
  injection H as ->. repeat rewrite andb_true_iff in C. destruct C as ((((A & B) & D) & F) & J).
  apply Pos.eqb_eq in A, B, D, F, J. subst. reflexivity.
Qed.
Definition setk (kn : kl) (s : statement) : kl :=
  match mobj_set s with Some x => (x, KO) :: kn | None => kn end.

Definition le0 (kn : kl) : PTree.t sval :=
  PTree.set mario._m (Sptr RM Ptrofs.zero)
    (fold_right (fun x le => PTree.set (fst x) (ksv (snd x)) le) (PTree.empty _) kn).

Section GS.
Variables (js : jhelp) (mg : ident -> bool) (pcx : list fact) (acts : list Z) (hl : jhelp).

(* m->marioObj is still Mario's object *)
Definition mo_ok (g : genv) (a : Z) (gs : gst) : bool :=
  match sload NBF (R0F g) (kvM a g) gs RM oMO Mint32 with
  | Some (Sptr r z) => Pos.eqb r RO && Ptrofs.eq z Ptrofs.zero
  | _ => false
  end.
Definition pout (g : genv) (a : Z) (p : spath) : option (exk * Z) :=
  let '(_, gs, so) := p in
  if mo_ok g a gs && (mv_ok NBF (R0F g) (kvM a g) RM RO kH gs && fkT_ok NBF (R0F g) (kvM a g) RM RO RLD RFA kS clokT gs) then
    match sload NBF (R0F g) (kvM a g) gs RM 12 Mint32 with
    | Some (Sconst (Vint i)) =>
        match so with
        | SOnormal => Some (KN, Int.unsigned i)
        | SObreak => Some (KB, Int.unsigned i)
        | SOreturn _ => Some (KR, Int.unsigned i)
        | SOcontinue => None
        end
    | _ => None end
  else None.
Definition atom (g : genv) (kn : kl) (a : Z) (s : statement) : option outs :=
  match jx g NBF (R0F g) gtabM (kvM a g) (xcJ js mg a g) (jkI g) mg true 3000 (jkJ a g) None
          s nil (PTree.empty _) (le0 kn) (g0M pcx g) with
  | Some ps => omap (pout g a) ps
  | None => None
  end.

Definition app2 (a b : option outt) : option outt :=
  match a, b with Some x, Some y => Some (x ++ y) | _, _ => None end.
Fixpoint seqo (F : Z * tst -> option outt) (o : outt) : option outt :=
  match o with
  | [] => Some []
  | (KN, a) :: r => app2 (F a) (seqo F r)
  | x :: r => app2 (Some [x]) (seqo F r)
  end.
Fixpoint swo (F : statement -> option outt) (sl : labeled_statements) : option outt :=
  match sl with
  | LSnil => F Sskip
  | LScons _ _ r => app2 (F (seq_of_labeled_statement sl)) (swo F r)
  end.
Definition brk (x : exk * (Z * tst)) : exk * (Z * tst) := match x with (KB, a) => (KN, a) | _ => x end.
Definition endc (x : exk * (Z * tst)) : option (exk * (Z * tst)) := match x with (KB, _) => None | (_, a) => Some (KN, a) end.
Definition stops (f : ident) : bool :=
  existsb (Pos.eqb f) hole1 || Pos.eqb f H.LU._level_trigger_warp || existsb (fun x => Pos.eqb f (fst x)) hl.

Fixpoint gs (n : nat) (g : genv) (kn : kl) (a : Z) (q : tst) (s : statement) {struct n} : option outt :=
  match n with
  | O => None
  | S n' =>
    if negb (existsb (Z.eqb a) acts && okw kn s) then None else
    match (if callsx stops s then None else atom g kn a s) with
    | Some o => Some (tag q o)
    | None =>
      match s with
      | Sskip => Some [(KN, (a, q))]
      | Sset _ _ => Some [(KN, (a, q))]
      | Ssequence s1 s2 =>
          match gs n' g kn a q s1 with Some o1 => seqo (fun x1 => gs n' g (setk kn s1) (fst x1) (snd x1) s2) o1 | None => None end
      | Sifthenelse _ s1 s2 => app2 (gs n' g kn a q s1) (gs n' g kn a q s2)
      | Sreturn _ => Some [(KR, (a, q))]
      | Sbreak => Some [(KB, (a, q))]
      | Sswitch _ sl => match swo (gs n' g kn a q) sl with Some o => Some (map brk o) | None => None end
      | Scall _ (Evar f (Tfunction tyl _ _)) al =>
          if existsb (Pos.eqb f) hole1 || ltw_call f al tyl then Some [(KN, (a, thole f q))] else
          match jfind hl f with
          | Some fd =>
              match help3 fd al tyl with
              | Some kn' => match gs n' g kn' a q (fn_body fd) with Some o => omap endc o | None => None end
              | None => None end
          | None => None end
      | _ => None
      end
    end
  end.
End GS.

(* ---- a statement keeps the temps it does not set ---- *)
Section WR.
Variable ge : genv.
Lemma wrl_seq : forall sl x, In x (wrs (seq_of_labeled_statement sl)) -> In x (wrl sl).
Proof.
  induction sl as [| o s r IH]; intros x I; [exact I |]. cbn [seq_of_labeled_statement wrs wrl] in *.
  apply in_app_iff in I. apply in_app_iff. destruct I; auto.
Qed.
Lemma wrl_default : forall sl x, In x (wrl (select_switch_default sl)) -> In x (wrl sl).
Proof.
  induction sl as [| [z|] s r IH]; intros x I; cbn [select_switch_default wrl] in *; auto.
  apply in_app_iff. auto.
Qed.
Lemma wrl_case : forall n sl r x, select_switch_case n sl = Some r -> In x (wrl r) -> In x (wrl sl).
Proof.
  induction sl as [| [z|] s l IH]; intros r x E I; cbn [select_switch_case] in E; try discriminate E.
  - destruct (zeq z n); [injection E as <-; exact I |]. cbn [wrl]. apply in_app_iff. right. eauto.
  - cbn [wrl]. apply in_app_iff. right. eauto.
Qed.
Lemma wrl_select : forall n sl x, In x (wrs (seq_of_labeled_statement (select_switch n sl))) -> In x (wrl sl).
Proof.
  intros n sl x I. apply wrl_seq in I. unfold select_switch in I.
  destruct (select_switch_case n sl) eqn:E; [exact (wrl_case _ _ _ _ E I) | exact (wrl_default _ _ I)].
Qed.
Lemma wrs_keep : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
  forall x, ~ In x (wrs s) -> le' ! x = le ! x.
Proof.
  induction 1; intros x N; cbn [wrs] in N; rewrite ?in_app_iff in N; try reflexivity.
  - rewrite PTree.gso; [reflexivity | intros ->; apply N; left; reflexivity].
  - destruct optid as [id |]; cbn [set_opttemp]; [| reflexivity].
    rewrite PTree.gso; [reflexivity | intros ->; apply N; left; reflexivity].
  - destruct optid as [id |]; cbn [set_opttemp]; [| reflexivity].
    rewrite PTree.gso; [reflexivity | intros ->; apply N; left; reflexivity].
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - apply IHexec_stmt. tauto.
  - apply IHexec_stmt. destruct b; tauto.
  - apply IHexec_stmt. tauto.
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - rewrite IHexec_stmt3, IHexec_stmt2, IHexec_stmt1 by (cbn [wrs]; rewrite ?in_app_iff; tauto). reflexivity.
  - apply IHexec_stmt. intros I. exact (N (wrl_select _ _ _ I)).
Qed.
End WR.

(* ---- the cases of a switch ---- *)
Fixpoint suffs (sl : labeled_statements) : list labeled_statements :=
  sl :: match sl with LSnil => [] | LScons _ _ r => suffs r end.
Lemma suff_self : forall sl, In sl (suffs sl).
Proof. intros [| o s r]; left; reflexivity. Qed.
Lemma suff_default : forall sl, In (select_switch_default sl) (suffs sl).
Proof.
  induction sl as [| [z|] s r IH]; cbn [select_switch_default suffs]; [left; reflexivity | right; exact IH | left; reflexivity].
Qed.
Lemma suff_case : forall n sl r, select_switch_case n sl = Some r -> In r (suffs sl).
Proof.
  induction sl as [| [z|] s l IH]; intros r E; cbn [select_switch_case] in E; try discriminate E.
  - destruct (zeq z n); [injection E as <-; left; reflexivity | right; exact (IH _ E)].
  - right. exact (IH _ E).
Qed.
Lemma suff_select : forall n sl, In (select_switch n sl) (suffs sl).
Proof.
  intros n sl. unfold select_switch. destruct (select_switch_case n sl) eqn:E;
    [exact (suff_case _ _ _ E) | exact (suff_default sl)].
Qed.

Lemma app2_inv : forall a b o, app2 a b = Some o -> exists x y, a = Some x /\ b = Some y /\ o = x ++ y.
Proof. intros [x|] [y|] o E; try discriminate E. injection E as <-. eauto. Qed.
Lemma swo_in : forall F sl o, swo F sl = Some o -> forall r, In r (suffs sl) ->
  exists o', F (seq_of_labeled_statement r) = Some o' /\ incl o' o.
Proof.
  intros F sl. induction sl as [| l s r IH]; intros o E q I.
  - cbn [swo suffs] in *. destruct I as [<- | []]. exists o. split; [exact E | apply incl_refl].
  - cbn [swo] in E. destruct (app2_inv _ _ _ E) as (x & y & E1 & E2 & ->).
    destruct I as [<- | I]; [exists x; split; [exact E1 | apply incl_appl, incl_refl] |].
    destruct (IH _ E2 _ I) as (o' & A & B). exists o'. split; [exact A | apply incl_appr; exact B].
Qed.
Lemma seqo_n : forall F o1 o, seqo F o1 = Some o -> forall a, In (KN, a) o1 -> exists o', F a = Some o' /\ incl o' o.
Proof.
  intros F o1. induction o1 as [| [k b] r IH]; intros o E a I; [destruct I |].
  destruct I as [Q | I].
  - injection Q as -> ->. cbn [seqo] in E. destruct (app2_inv _ _ _ E) as (x & y & E1 & E2 & ->).
    exists x. split; [exact E1 | apply incl_appl, incl_refl].
  - assert (K : exists x y, seqo F r = Some y /\ o = x ++ y)
      by (cbn [seqo] in E; destruct k; destruct (app2_inv _ _ _ E) as (x & y & E1 & E2 & ->); eauto).
    destruct K as (x & y & E2 & ->). destruct (IH _ E2 _ I) as (o' & A & B).
    exists o'. split; [exact A | apply incl_appr; exact B].
Qed.
Lemma seqo_k : forall F o1 o, seqo F o1 = Some o -> forall k a, k <> KN -> In (k, a) o1 -> In (k, a) o.
Proof.
  intros F o1. induction o1 as [| [k b] r IH]; intros o E k' a N I; [destruct I |].
  destruct I as [Q | I].
  - injection Q as -> ->. cbn [seqo] in E. destruct k'; [destruct (N eq_refl) | |];
      destruct (app2_inv _ _ _ E) as (x & y & E1 & E2 & ->); injection E1 as <-; left; reflexivity.
  - assert (K : exists x y, seqo F r = Some y /\ o = x ++ y)
      by (cbn [seqo] in E; destruct k; destruct (app2_inv _ _ _ E) as (x & y & E1 & E2 & ->); eauto).
    destruct K as (x & y & E2 & ->). apply in_app_iff. right. exact (IH _ E2 _ _ N I).
Qed.

(* ================================================================ *)
Section SOUND.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (js : jhelp) (mg : ident -> bool) (pcx : list fact) (acts : list Z) (hl : jhelp).
Hypothesis Hjs : jhelp_ok js.
Hypothesis Hhl : jhelp_ok hl.
Variable PX : mem -> Prop.
Hypothesis Hpcx : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> PX m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f pcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Hypothesis Hnx : forall f, In f pcx -> fact_nlt NBF f.
Hypothesis PXk : forall m m', Mem.load Mfloat32 m' bm QSD_OFF = Mem.load Mfloat32 m bm QSD_OFF -> PX m -> PX m'.
Hypothesis Hacts : forall a, In a acts -> (forall st, mode_of_action (Int.repr a) st = M_Ground)
  /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr SB_ACT) = false.

Local Notation xs := (exec_stmt function_entry2 G empty_env).
Local Notation MC := (MoveChain wmotr_floor wmotr_pole wmotr_cannon).

(* the entry cells *)
Variable c0 : cells.
Hypothesis Hb0 : budget_ok c0.

(* Mario's object *)
Variable vo : val.
(* the memory at the case's entry *)
Variable m00 : mem.

Definition Tm (v : val) (kn : kl) (le : temp_env) : Prop :=
  le ! mario._m = Some v /\ forall x k, In (x, k) kn -> le ! x = Some (kvv vo k).
Definition Cl (le : temp_env) (m : mem) : Prop :=
  exists g, closed_by g m /\ CC.syms_mapped G g /\ CC.temps_ok g le.
Definition TK (q : tst) (m : mem) : Prop :=
  match q with TS => MarioFoot.time_same G m00 m | TC => ~ MarioFoot.treq G m | TA => True end.
Definition StT (q : tst) (a : Z) (m : mem) : Prop :=
  fworld lp bm m /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) /\ fresh bm m /\ PX m
  /\ Mem.load Mint32 m bm oMO = Some vo
  /\ exists c, read_cells bm m c /\ MC c0 c /\ (MarioFoot.MFz G bm m00 m /\ TK q m).
(* the time-stop word kept *)
Definition St : Z -> mem -> Prop := StT TS.
Lemma tk_t : forall q m m', MarioFoot.MFt G bm m m' -> MarioFoot.MFz G bm m00 m /\ TK q m -> MarioFoot.MFz G bm m00 m' /\ TK q m'.
Proof.
  intros q m m' (K & E) (K0 & T). split; [exact (MarioFoot.MFz_trans _ _ _ _ _ K0 K) |]. destruct q; cbn [TK] in *.
  - exact (MarioFoot.time_same_trans _ _ _ _ T E).
  - intros R. exact (T (MarioFoot.treq_bk _ _ _ E R)).
  - exact I.
Qed.
Definition kmatch (k : exk) (o : outcome) : Prop :=
  match k, o with KN, Out_normal | KB, Out_break | KR, Out_return _ => True | _, _ => False end.

Lemma cl_exec : forall le m s t le' m' out, xs le m s t le' m' out -> Cl le m -> Cl le' m'.
Proof.
  intros le m s t le' m' out X (g & A & B & D).
  destruct (proj1 (CC.exec_closed G) _ _ _ _ _ _ _ _ X g A B) as (g' & I & A' & D' & _);
    [intros id b ty E; rewrite PTree.gempty in E; discriminate E | exact D |].
  exists g'. split; [exact A' |]. split; [exact (CC.syms_incr _ _ _ I B) | exact D'].
Qed.
Lemma cl_valid : forall le m, Cl le m -> Plt bm (Mem.nextblock m).
Proof.
  intros le m (g & (_ & A) & B & _). destruct (plt bm (Mem.nextblock m)) as [P | N]; [exact P |].
  exfalso. exact (B _ _ Hbm (Mem.mi_freeblocks _ _ _ A bm N)).
Qed.
Lemma tm_exec : forall v kn le m s t le' m' out, xs le m s t le' m' out -> okw kn s = true -> Tm v kn le -> Tm v kn le'.
Proof.
  intros v kn le m s t le' m' out X W (A & B).
  assert (K : forall x, ink kn x = true -> le' ! x = le ! x).
  { intros x Ix. apply (wrs_keep _ _ _ _ _ _ _ _ _ X). intros I.
    pose proof (proj1 (forallb_forall _ _) W _ I) as Q. cbv beta in Q. rewrite Ix in Q. discriminate Q. }
  split.
  - rewrite K; [exact A |]. unfold ink. rewrite Pos.eqb_refl. reflexivity.
  - intros x i I. rewrite K; [exact (B _ _ I) |]. unfold ink. apply orb_true_iff. right.
    apply existsb_exists. exists (x, i). split; [exact I | apply Pos.eqb_refl].
Qed.

(* ---- one piece ---- *)
Definition Runs (kn : kl) (s : statement) (v : val) (m m' : mem) (r : outcome * temp_env) : Prop :=
  exists le t, Tm v kn le /\ Cl le m /\ xs le m s t (snd r) m' (fst r)
    /\ forall b, v = Vptr b Ptrofs.zero -> Mem.load Mint32 m b oMO = Some vo.
Definition slk (b : block) (m : mem) : Prop := forall y fh,
  Mem.load Mfloat32 m b OFS_POSY = Some (Vsingle y) -> Mem.load Mfloat32 m b OFS_FLOORH = Some (Vsingle fh) ->
  slack (R2 y) (R2 fh).
Definition Posts (o : outs) (b : block) (m m' : mem) (r : outcome * temp_env) : Prop :=
  (exists k a', In (k, a') o /\ kmatch k (fst r) /\ Mem.load Mint32 m' b 12 = Some (Vint (Int.repr a')))
  /\ (slk b m -> exists y fh, Mem.load Mfloat32 m' b OFS_POSY = Some (Vsingle y)
        /\ Mem.load Mfloat32 m' b OFS_FLOORH = Some (Vsingle fh)
        /\ FloorRefreshOK wmotr_floor (R2 y) (R2 fh) /\ slack (R2 y) (R2 fh))
  /\ Mem.load Mint32 m' b oMO = Mem.load Mint32 m b oMO.

Lemma omap_in' : forall (A B : Type) (f : A -> option B) l o, omap f l = Some o -> forall x, In x l ->
  exists y, f x = Some y /\ In y o.
Proof.
  intros A B f l. induction l as [| z l IH]; intros o E x I; [destruct I |].
  cbn [omap] in E. destruct (f z) as [y |] eqn:Fz; [| discriminate E].
  destruct (omap f l) as [o' |] eqn:O; [| discriminate E]. injection E as <-.
  destruct I as [<- | I]; [exists y; split; [exact Fz | left; reflexivity] |].
  destruct (IH _ eq_refl _ I) as (y' & P & Q). exists y'. split; [exact P | right; exact Q].
Qed.

Lemma le0_get : forall kn id a, (le0 kn) ! id = Some a ->
  (id = mario._m /\ a = Sptr RM Ptrofs.zero) \/ exists k, In (id, k) kn /\ a = ksv k.
Proof.
  intros kn id a E. unfold le0 in E. rewrite PTree.gsspec in E.
  destruct (peq id mario._m) as [-> | _]; [injection E as <-; auto |]. right.
  induction kn as [| [x i] kn IH]; cbn [fold_right fst snd] in E; [rewrite PTree.gempty in E; discriminate E |].
  rewrite PTree.gsspec in E. destruct (peq id x) as [-> | _].
  - injection E as <-. exists i. split; [left; reflexivity | reflexivity].
  - destruct (IH E) as (j & I & ->). exists j. split; [right; exact I | reflexivity].
Qed.

Lemma atom_kfinal : forall kn a s o, In a acts -> atom js mg pcx G kn a s = Some o ->
  kfinalR lp a (kvM a G) pcx False (Runs kn s) (Posts o).
Proof.
  intros kn a s o Ha At m0 gp GPO MCl FD HGN E m' r c1 EO0 EO PC PXf EB EV RC Hb FRO.
  destruct (Hacts a Ha) as (Hgnd & Hnl & _).
  unfold atom in At.
  destruct (jx G NBF (R0F G) gtabM (kvM a G) (xcJ js mg a G) (jkI G) mg true 3000 (jkJ a G) None
              s nil (PTree.empty _) (le0 kn) (g0M pcx G)) as [ps |] eqn:RUN; [| discriminate At].
  assert (MM0 : MMg G NBF (R0F G) gtabM (kvM a G) m0 (ufF G m0 gp) gp E m0 (g0M pcx G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. apply in_app_or in Hf as [Hf | Hf];
      [split; [exact (Hnx f Hf) | exact (PXf f Hf)] | split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]]. }
  destruct EV as (le & t & (T1 & T2) & _ & X & HOe). specialize (HOe _ eq_refl). destruct r as [out le']. cbn [fst snd] in X.
  assert (EM : env_match E (g_loc (g0M pcx G)) (PTree.empty _) empty_env)
    by (intros id; rewrite !PTree.gempty; exact I).
  assert (HOE : Mem.load Mint32 m0 (e_blk E RM) oMO = Some (Vptr (e_blk E RO) (Ptrofs.add (e_base E RO) Ptrofs.zero))).
  { destruct EO as (_ & _ & _ & _ & KV & _).
    destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [unfold kvM, kvK; cbn [app]; left; reflexivity |].
    rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite EB, Ptrofs.unsigned_zero, Z.add_0_l in L. exact L. }
  assert (TK : SymExec2.temps_ok G NBF m0 E (g_nx (g0M pcx G)) le (le0 kn)).
  { intros id v Q. destruct (le0_get _ _ _ Q) as [(-> & ->) | ([i |] & I & ->)].
    - eexists. split; [exact T1 |]. split; [cbn [den]; rewrite EB, Ptrofs.add_zero; reflexivity |].
      cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I].
    - eexists. split; [exact (T2 _ _ I) |]. split; [reflexivity |]. split; [exact Logic.I | reflexivity].
    - eexists. split; [exact (T2 _ _ I) |]. cbn [kvv ksv]. split; [cbn [den]; rewrite <- HOE; exact HOe |].
      cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  destruct (jx_sound G NBF (R0F G) gtabM (kvM a G) (xcJ js mg a G) (jkI G) mg true 3000 (jkJ a G) None
              m0 (ufF G m0 gp) gp GPO MCl (xcJ_sound lp H12 Hdma Hsq Hsqf mg a js Hjs m0 gp GPO MCl FD HGN)
              s nil (PTree.empty _) (le0 kn) (g0M pcx G) ps E empty_env le m0 t le' m' out RUN MM0 EM TK X)
    as ([[les gs1] so] & Hin & (E' & XE & MM & _ & OM & _)).
  destruct (omap_in' _ _ _ _ _ At _ Hin) as ([k a'] & PO & Io).
  unfold pout in PO. destruct (mo_ok _ _ _ && (mv_ok _ _ _ _ _ _ _ && fkT_ok _ _ _ _ _ _ _ _ _ _)) eqn:OK; [| discriminate PO].
  apply andb_true_iff in OK as [MO OK]. apply andb_true_iff in OK as [OK FK].
  destruct (sload NBF (R0F G) (kvM a G) gs1 RM 12 Mint32) as [[v | | | | | | | | |] |] eqn:LA; try discriminate PO.
  destruct v as [| i | | | |]; try discriminate PO.
  destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (XE RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  destruct (XE RO ltac:(vm_compute; reflexivity)) as (BO & BaO & _).
  assert (HO0 : Mem.load Mint32 m0 (e_blk E' RM) oMO = Some (Vptr (e_blk E' RO) (e_base E' RO))).
  { destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [unfold kvM, kvK; cbn [app]; left; reflexivity |].
    rewrite BM, BaO, BO. rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite EB, Ptrofs.unsigned_zero, Z.add_0_l in L.
    cbn [SymExec2.den] in L. rewrite Ptrofs.add_zero in L. exact L. }
  assert (Hact0 : c_action c1 = Int.repr a).
  { destruct (KV RM 12%Z Mint32 (Sconst (Vint (Int.repr a)))) as (_ & _ & L);
      [unfold kvM, kvK; cbn [app]; right; left; reflexivity |].
    unfold addr in L. rewrite EB, Ptrofs.unsigned_zero, Z.add_0_l in L.
    destruct RC as (HA & _). change OFS_ACTION with 12%Z in HA. rewrite HA in L. cbn [den] in L.
    injection L as ->. reflexivity. }
  assert (GR : grounded c1).
  { split; [unfold mode_of; rewrite Hact0; exact (Hgnd _) |]. split; [rewrite Hact0; exact Hnl | exact Hb]. }
  pose proof (LedgeClass.lld G NBF (R0F G) gtabM (kvM a G) m0 (ufF G m0 gp) gp GPO E' m' gs1 MM _ _ _ _ LA) as LAC.
  unfold addr in LAC. rewrite BaM, EB, Ptrofs.unsigned_zero, Z.add_0_l, BM in LAC. cbn [den] in LAC.
  assert (MOK : Mem.load Mint32 m' (e_blk E RM) oMO = Mem.load Mint32 m0 (e_blk E RM) oMO).
  { unfold mo_ok in MO.
    destruct (sload NBF (R0F G) (kvM a G) gs1 RM oMO Mint32) as [[| rr zz | | | | | | | |] |] eqn:LO; try discriminate MO.
    apply andb_true_iff in MO as [Er Ez]. apply Pos.eqb_eq in Er. apply Ptrofs.same_if_eq in Ez. subst rr zz.
    pose proof (LedgeClass.lld G NBF (R0F G) gtabM (kvM a G) m0 (ufF G m0 gp) gp GPO E' m' gs1 MM _ _ _ _ LO) as L1.
    unfold addr in L1. rewrite BaM, EB, Ptrofs.unsigned_zero, Z.add_0_l, BM in L1. cbn [den] in L1.
    rewrite L1, HOE, BO, BaO. reflexivity. }
  assert (RC' : read_cells (e_blk E' RM) m0 c1) by (rewrite BM; exact RC).
  destruct (mv_soundF G NBF (R0F G) gtabM (kvM a G) m0 (ufF G m0 gp) gp GPO RM RO kH
           (uf_kH_out_k lp m0 gp) FD E' m' gs1 MM ltac:(rewrite BaM; exact EB) c1 RC' GR FRO HO0 OK)
    as (c2 & R2c & M2 & F2 & S2). rewrite BM in R2c.
  exists E', gs1. split; [exact XE |]. split; [exact (MM_F _ _ _ _ _ _ _ _ _ _ MM) |]. split; [exact FK |].
  split; [intros [] |]. split; [| exists c2; exact (conj R2c M2)]. split; [| split; [| exact MOK]].
  - exists k, a'. split; [exact Io |].
    assert (Q : a' = Int.unsigned i /\ kmatch k out).
    { destruct out as [| | | rr]; destruct so as [| | | rs]; try discriminate PO; injection PO as <- <-;
        cbn [out_match] in OM; try contradiction; split; try reflexivity; try exact Logic.I;
        destruct rr as [[? ?] |]; destruct OM. }
    destruct Q as (-> & K). split; [exact K |]. rewrite Int.repr_unsigned. exact LAC.
  - intros SL. destruct R2c as (_ & _ & _ & Y2 & _ & H2 & _). exists (c_posy c2), (c_floorh c2).
    split; [exact Y2 |]. split; [exact H2 |]. split; [exact F2 |]. apply S2.
    destruct RC as (_ & _ & _ & Y1 & _ & H1 & _). exact (SL _ _ Y1 H1).
Qed.

Lemma runs_closed : forall kn s m m' r gp, Runs kn s (Vptr bm Ptrofs.zero) m m' r ->
  closed_by gp m -> CC.syms_mapped G gp -> gp bm <> None ->
  exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ CC.syms_mapped G gp'.
Proof.
  intros kn s m m' [out le'] gp (le & t & _ & (g & Cg & _ & Tg) & X & _) Cp Sp _. cbn [fst snd] in X.
  pose proof (H.junion_l gp g) as Jl. pose proof (H.junion_r gp g (proj1 Cp) (proj1 Cg)) as Jr.
  destruct (proj1 (CC.exec_closed G) _ _ _ _ _ _ _ _ X (H.junion gp g) (H.closed_union _ _ _ Cp Cg)
              (CC.syms_incr _ _ _ Jl Sp)) as (g' & I & A' & _);
    [intros id b ty E; rewrite PTree.gempty in E; discriminate E | exact (CC.temps_incr _ _ _ Jr Tg) |].
  pose proof (inject_incr_trans _ _ _ Jl I) as J.
  exists g'. split; [| split; [exact A' | exact (CC.syms_incr _ _ _ J Sp)]].
  intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence]. rewrite (J _ _ _ E0). discriminate.
Qed.

Lemma atom_sound : forall kn a s o, In a acts -> atom js mg pcx G kn a s = Some o ->
  forall q le m t le' m' out, StT q a m -> Tm (Vptr bm Ptrofs.zero) kn le -> Cl le m -> xs le m s t le' m' out ->
  exists k a', In (k, a') o /\ kmatch k out /\ StT q a' m'.
Proof.
  intros kn a s o Ha At q le m t le' m' out (HW & HA & HF & HP & HO & c & RC & MV & K0) HT HC X.
  destruct (Hacts a Ha) as (_ & _ & Hsb).
  pose proof (mc_budget _ _ Hb0 MV) as Hb.
  assert (HOv : forall b, Vptr bm Ptrofs.zero = Vptr b Ptrofs.zero -> Mem.load Mint32 m b oMO = Some vo)
    by (intros b E; injection E as <-; exact HO).
  destruct (kb_rowR lp H12 bm Hbm a (kvM a G) (incl_refl _) pcx PX Hpcx False (Runs kn s) (Posts o)
              (atom_kfinal kn a s o Ha At) (runs_closed kn s) m m' (out, le') c (cl_valid _ _ HC) HW RC Hb HA HF HP
              (ex_intro _ le (ex_intro _ t (conj HT (conj HC (conj X HOv))))))
    as ((KF & FW & c2 & RC2 & MV2) & (NN & K1 & K2 & K3 & ((k & a' & I & K & LA) & SL & MOK)) & _).
  exists k, a'. split; [exact I |]. split; [exact K |].
  split; [exact FW |]. split; [exact LA |]. split; [| split; [exact (PXk _ _ K3 HP) | split; [rewrite MOK; exact HO |]]].
  - destruct HF as (Ffl & Fin & _). apply fresh_mk; [| exact (inputs_ok_keep bm m m' K1 K2 Fin) | exact NN].
    destruct SL as (y & fh & Ly & Lh & FR & Sk).
    { intros y fh L1 L2. destruct (Ffl y fh L1 L2) as (_ & [Q | Q]); [| exact Q].
      exfalso. rewrite HA in Q. assert (Eq : Int.repr a = Int.repr SB_ACT) by congruence. rewrite Eq, Int.eq_true in Hsb. discriminate Hsb. }
    intros y' fh' L1 L2. rewrite Ly in L1. rewrite Lh in L2. injection L1 as <-. injection L2 as <-.
    split; [exact FR | right; exact Sk].
  - exists c2. split; [exact RC2 | split; [exact (rt_trans _ _ _ _ _ MV MV2) | exact (tk_t q m m' KF K0)]].
Qed.

(* ---- a hole ---- *)
Lemma holeG_st : forall (K : mem -> mem -> Prop) q q' a m m', H.holeG lp bm K m m' ->
  (K m m' -> MarioFoot.MFz G bm m00 m /\ TK q m -> MarioFoot.MFz G bm m00 m' /\ TK q' m') -> StT q a m -> StT q' a m'.
Proof.
  intros K0 q q' a m m' (A & K & RCk & Fk & KF) KK (HW & HA & HF & HP & HO & c & RC & MV & T0).
  split; [exact A |]. split; [rewrite K by (cbn [size_chunk]; lia); exact HA |].
  split; [exact (Fk HF) |]. split; [apply (PXk m m'); [apply K; unfold QSD_OFF; cbn [size_chunk]; lia | exact HP] |].
  split; [rewrite K by (unfold oMO; cbn [size_chunk]; lia); exact HO |].
  exists c. split; [exact (RCk _ RC) | exact (conj MV (KK KF T0))].
Qed.
Lemma hole_st : forall q a m m', H.hole lp bm m m' -> StT q a m -> StT q a m'.
Proof. intros q a m m' HH. exact (holeG_st _ q q a m m' HH (tk_t q m m')). Qed.
Lemma hole0_st : forall q q' a m m', H.hole0 lp bm m m' -> TK q' m' -> StT q a m -> StT q' a m'.
Proof. intros q q' a m m' HH T. exact (holeG_st _ q q' a m m' HH (fun K K0 => conj (MarioFoot.MFz_trans _ _ _ _ _ (proj1 K0) K) T)). Qed.

Lemma hole1_sound : forall f tyl rt cc al optid le m t le' m' out a q,
  existsb (Pos.eqb f) hole1 || ltw_call f al tyl = true ->
  StT q a m -> Tm (Vptr bm Ptrofs.zero) [] le -> Cl le m ->
  xs le m (Scall optid (Evar f (Tfunction tyl rt cc)) al) t le' m' out -> out = Out_normal /\ StT (thole f q) a m'.
Proof.
  intros f tyl rt cc al optid le m t le' m' out a q Hf HS (T1 & _) (g & Cg & Sg & Tg) X.
  destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X) as (b & fd & vargs & vres & Hs & Hfd & Hal & Hev & _ & ->).
  split; [reflexivity |]. pose proof HS as (HW & _).
  assert (HE : CC.env_mapped g empty_env) by (intros id b' ty E; rewrite PTree.gempty in E; discriminate E).
  pose proof (CC.eval_exprlist_ok G g empty_env le m Cg Sg HE Tg _ _ _ Hal) as V.
  assert (R : resolves lp f fd) by (exists b; split; assumption).
  apply orb_true_iff in Hf as [Hf | Hf].
  - apply existsb_exists in Hf as (f' & I & Ef). apply Pos.eqb_eq in Ef. subst f'.
    unfold hole1 in I. cbn [In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | [I | []]]]]]]]]; subst f; match type of R with resolves _ ?f _ =>
      first [ refine (hole_st q a m m' (H.snd_hole lp H12 bm Hbm f ltac:(cbn [In]; tauto) m m' fd vargs t vres R HW Hev
                       (ex_intro _ g (conj Cg (conj Sg V)))) HS)
            | refine (hole_st q a m m' (H.dlg_hole lp H12 bm Hbm f ltac:(cbn [In]; tauto) m m' fd vargs t vres R HW Hev
                       (ex_intro _ g (conj Cg (conj Sg V)))) HS)
            | refine (hole_st q a m m' (H.gui_hole lp H12 bm Hbm f ltac:(cbn [In]; tauto) m m' fd vargs t vres R HW Hev
                       (ex_intro _ g (conj Cg (conj Sg V)))) HS)
            | refine (hole0_st q _ a m m' (H.tim_hole lp H12 bm Hbm f ltac:(cbn [In]; tauto) m m' fd vargs t vres R HW Hev
                       (ex_intro _ g (conj Cg (conj Sg V)))) _ HS);
              first [ exact Logic.I | exact (H.dts_clear lp H12 m fd vargs t m' vres R Hev) ] ] end.
  - unfold ltw_call in Hf. apply andb_true_iff in Hf as [Ef Hf]. apply Pos.eqb_eq in Ef. subst f.
    destruct al as [| [ | | | | | x tx | | | | | | | | ] al]; try discriminate Hf.
    destruct tx; try discriminate Hf. destruct al as [| [i ti | | | | | | | | | | | | | ] al]; try discriminate Hf.
    destruct ti as [| [] [] ti | | | | | | |]; try discriminate Hf. destruct al; try discriminate Hf.
    destruct tyl as [| [] tyl]; try discriminate Hf. destruct tyl as [| [| [] [] ai | | | | | | |] tyl]; try discriminate Hf.
    destruct tyl; try discriminate Hf.
    apply andb_true_iff in Hf as [Ex Ei]. apply Pos.eqb_eq in Ex. apply Int.same_if_eq in Ei. subst x i.
    destruct (SfRow.el2_inv _ _ _ _ _ _ _ _ Hal) as (v1 & v1' & v2 & v2' & E1 & C1 & E2 & C2 & ->).
    inv E1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    inv E2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    match goal with Hq : le ! _ = Some v1 |- _ => rewrite T1 in Hq; injection Hq as <- end.
    cbn in C1, C2. injection C1 as <-. injection C2 as <-.
    exact (hole_st q a m m' (H.ltw_hole lp H12 bm Hbm m m' fd t vres R HW Hev (ex_intro _ g (conj Cg (conj Sg V)))) HS).
Qed.

Lemma jfind_ok : forall f fd0, jfind hl f = Some fd0 -> forall fd, sfun_lookup G f = Some fd -> fd = Internal fd0.
Proof. intros f fd0 E fd Hl. exact (Hhl _ _ (jfind_in _ _ _ E) lp H12 _ Hl). Qed.

(* ---- entering helper(m, i1, i2) ---- *)
Lemma help_enter : forall fd al tyl kn' le m vargs, help3 fd al tyl = Some kn' ->
  Tm (Vptr bm Ptrofs.zero) [] le -> eval_exprlist G empty_env le m al tyl vargs ->
  forall e1 le1 m1, function_entry2 G fd vargs m e1 le1 m1 ->
  e1 = empty_env /\ m1 = m /\ Tm (Vptr bm Ptrofs.zero) kn' le1
  /\ (forall g, Forall (CC.vok g) vargs -> CC.temps_ok g le1).
Proof.
  intros fd al tyl kn' le m vargs HH (T1 & _) Hal e1 le1 m1 HE. unfold help3 in HH.
  destruct (fn_params fd) as [| [p0 y0] [| [p1 y1] [| [p2 y2] [| ? ?]]]] eqn:EP; try discriminate HH.
  destruct al as [| [ | | | | | x tx | | | | | | | | ] al]; try discriminate HH.
  destruct tx; try discriminate HH.
  destruct al as [| [i1 ti | | | | | | | | | | | | | ] al]; try discriminate HH.
  destruct ti as [| [] [] ti | | | | | | |]; try discriminate HH.
  destruct al as [| [i2 ti2 | | | | | | | | | | | | | ] al]; try discriminate HH.
  destruct ti2 as [| [] [] ti2 | | | | | | |]; try discriminate HH. destruct al; try discriminate HH.
  destruct tyl as [| [] tyl]; try discriminate HH.
  destruct tyl as [| [| [] [] ai | | | | | | |] tyl]; try discriminate HH.
  destruct tyl as [| [| [] [] ai2 | | | | | | |] tyl]; try discriminate HH.
  destruct tyl; try discriminate HH.
  match type of HH with (if ?c then _ else _) = _ => destruct c eqn:CK; [| discriminate HH] end.
  injection HH as <-. repeat rewrite andb_true_iff in CK. rewrite !negb_true_iff in CK.
  destruct CK as (((((Ex & E0) & N1) & N2) & N12) & EVs).
  apply Pos.eqb_eq in Ex, E0. apply Pos.eqb_neq in N1, N2, N12. subst x p0.
  destruct (fn_vars fd) eqn:EV; [| discriminate EVs].
  assert (VS : vargs = [Vptr bm Ptrofs.zero; Vint i1; Vint i2]).
  { inv Hal. match goal with Hr : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
      destruct (SfRow.el2_inv _ _ _ _ _ _ _ _ Hr) as (w1 & w1' & w2 & w2' & E1 & C1 & E2 & C2 & ->) end.
    inv E1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    inv E2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    match goal with Hq : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Hq; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hq : le ! _ = Some _ |- _ => rewrite T1 in Hq; injection Hq as <- end.
    match goal with Hq : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hq; injection Hq as <- end.
    cbn in C1, C2. injection C1 as <-. injection C2 as <-. reflexivity. }
  subst vargs. inversion HE as [_ _ _ HA HB]; subst. rewrite EV in HA. inv HA.
  rewrite EP in HB. cbn [bind_parameter_temps] in HB. injection HB as HB.
  split; [reflexivity |]. split; [reflexivity |]. split.
  - rewrite <- HB. split; [rewrite !PTree.gso by congruence; apply PTree.gss |].
    intros x i [Q | [Q | []]]; injection Q as <- <-; [rewrite PTree.gso by congruence |]; apply PTree.gss.
  - intros g V. rewrite <- HB. inv V. match goal with V2 : Forall _ [Vint i1; _] |- _ => inv V2 end.
    repeat apply CC.temps_set; try constructor; [apply CC.create_undef_ok | assumption].
Qed.

Lemma setk_tm : forall q kn s1 a le m t le' m', StT q a m -> okw kn s1 = true -> Tm (Vptr bm Ptrofs.zero) kn le ->
  xs le m s1 t le' m' Out_normal -> Tm (Vptr bm Ptrofs.zero) (setk kn s1) le'.
Proof.
  intros q kn s1 a le m t le' m' (_ & _ & _ & _ & HO & _) W HT X.
  pose proof (tm_exec _ _ _ _ _ _ _ _ _ X W HT) as (T1 & T2). unfold setk.
  destruct (mobj_set s1) as [x |] eqn:E; [| exact (conj T1 T2)].
  apply mobj_set_eq in E. subst s1. split; [exact T1 |].
  intros y k [Q | I]; [| exact (T2 _ _ I)]. injection Q as <- <-. inv X.
  match goal with He : eval_expr _ _ _ _ mobj_e _ |- _ => rename He into Hev0 end.
  destruct (ProRows.ev_fld lp H12 bm _ _ _ _ mario._marioObj
              (Tpointer (Tstruct mario._Object noattr) noattr) Mint32 oMO _ (proj1 HT) (conj eq_refl eq_refl)
              ltac:(vm_compute; reflexivity) ltac:(unfold oMO; lia) eq_refl Hev0) as (_ & L).
  rewrite HO in L. injection L as <-. rewrite PTree.gss. reflexivity.
Qed.

(* THE THEOREM: every run of a statement gs accepts ends in one of its pairs *)
Theorem gs_sound : forall n kn a q s o, gs js mg pcx acts hl n G kn a q s = Some o ->
  forall le m t le' m' out, StT q a m -> Tm (Vptr bm Ptrofs.zero) kn le -> Cl le m -> xs le m s t le' m' out ->
  exists k a' q', In (k, (a', q')) o /\ kmatch k out /\ StT q' a' m'.
Proof.
  induction n as [| n IH]; intros kn a q s o Hg le m t le' m' out HS HT HC X; [discriminate Hg |].
  cbn [gs] in Hg. destruct (existsb (Z.eqb a) acts && okw kn s) eqn:G0; [| discriminate Hg].
  cbn [negb] in Hg. apply andb_true_iff in G0 as [Ia Wk].
  apply existsb_exists in Ia as (a1 & Ia & Ea). apply Z.eqb_eq in Ea. subst a1.
  destruct (if callsx (stops hl) s then None else atom js mg pcx G kn a s) as [o1 |] eqn:At.
  { injection Hg as <-. destruct (callsx (stops hl) s); [discriminate At |].
    destruct (atom_sound kn a s o1 Ia At q le m t le' m' out HS HT HC X) as (k & a' & I1 & K1 & S1).
    exists k, a', q. split; [exact (in_map (fun x => (fst x, (snd x, q))) _ _ I1) | exact (conj K1 S1)]. }
  clear At. assert (HT0 : Tm (Vptr bm Ptrofs.zero) [] le) by (split; [exact (proj1 HT) | intros ? ? []]).
  destruct s as [ | | id e | optid f al | | s1 s2 | c s1 s2 | | | | r | e sl | | ]; try discriminate Hg.
  - (* skip *) injection Hg as <-. inv X. exists KN, a, q. split; [left; reflexivity | split; [exact I | exact HS]].
  - (* set *) injection Hg as <-. inv X. exists KN, a, q. split; [left; reflexivity | split; [exact I | exact HS]].
  - (* call *)
    destruct f as [| | | | f tf | | | | | | | | |]; try discriminate Hg.
    destruct tf as [| | | | | | tyl rt cc | |]; try discriminate Hg.
    destruct (existsb (Pos.eqb f) hole1 || ltw_call f al tyl) eqn:Hh.
    { injection Hg as <-. destruct (hole1_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hh HS HT0 HC X) as (-> & HS').
      exists KN, a, (thole f q). split; [left; reflexivity | split; [exact I | exact HS']]. }
    destruct (jfind hl f) as [fd0 |] eqn:Hj; [| discriminate Hg].
    destruct (help3 fd0 al tyl) as [kn' |] eqn:H3; [| discriminate Hg].
    destruct (gs js mg pcx acts hl n G kn' a q (fn_body fd0)) as [o1 |] eqn:G1; [| discriminate Hg].
    destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X) as (b & fd & vargs & vres & Hs & Hfd & Hal & Hev & _ & ->).
    assert (Lk : sfun_lookup G f = Some fd)
      by (unfold sfun_lookup; rewrite Hs, <- Genv.find_funct_find_funct_ptr; exact Hfd).
    rewrite (jfind_ok _ _ Hj _ Lk) in Hev. inversion Hev; subst.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ =>
      destruct (help_enter _ _ _ _ _ _ _ H3 HT0 Hal _ _ _ He) as (-> & -> & T1 & T2) end.
    destruct HC as (g & Cg & Sg & Tg).
    assert (HE : CC.env_mapped g empty_env) by (intros id b' ty E; rewrite PTree.gempty in E; discriminate E).
    pose proof (CC.eval_exprlist_ok G g empty_env le m Cg Sg HE Tg _ _ _ Hal) as V.
    match goal with Hb1 : exec_stmt _ _ _ _ _ (fn_body fd0) _ _ _ _ |- _ =>
      destruct (IH _ _ _ _ _ G1 _ _ _ _ _ _ HS T1 (ex_intro _ g (conj Cg (conj Sg (T2 g V)))) Hb1) as (k & a' & q' & I1 & K1 & S1) end.
    match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn in Hf; injection Hf as <- end.
    destruct (omap_in' _ _ _ _ _ Hg _ I1) as ([k2 a2] & E2 & I2).
    exists KN, a', q'. split; [| split; [exact I | exact S1]].
    destruct k; cbn [endc] in E2; try discriminate E2; injection E2 as <- <-; exact I2.
  - (* sequence *)
    cbn [okw wrs] in Wk. unfold okw in Wk. cbn [wrs] in Wk. rewrite forallb_app in Wk. apply andb_true_iff in Wk as [W1 W2].
    destruct (gs js mg pcx acts hl n G kn a q s1) as [o1 |] eqn:G1; [| discriminate Hg].
    inv X.
    + match goal with X1 : xs le m s1 _ _ _ Out_normal, X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
        destruct (IH _ _ _ _ _ G1 _ _ _ _ _ _ HS HT HC X1) as (k & a1 & q1 & I1 & K1 & S1);
        destruct k; try destruct K1; destruct (seqo_n _ _ _ Hg _ I1) as (o2 & G2 & Inc);
        cbn [fst snd] in G2; destruct (IH _ _ _ _ _ G2 _ _ _ _ _ _ S1 (setk_tm _ _ _ _ _ _ _ _ _ HS W1 HT X1) (cl_exec _ _ _ _ _ _ _ X1 HC) X2)
          as (k2 & a2 & q2 & I2 & K2 & S2) end.
      exists k2, a2, q2. split; [exact (Inc _ I2) | exact (conj K2 S2)].
    + match goal with X1 : xs le m s1 _ _ _ out |- _ =>
        destruct (IH _ _ _ _ _ G1 _ _ _ _ _ _ HS HT HC X1) as (k & a1 & q1 & I1 & K1 & S1) end.
      exists k, a1, q1. split; [| exact (conj K1 S1)]. apply (seqo_k _ _ _ Hg); [| exact I1].
      intros ->. destruct out; try destruct K1. congruence.
  - (* if *)
    destruct (app2_inv _ _ _ Hg) as (x & y & G1 & G2 & ->). inv X.
    match goal with X1 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b;
      [ destruct (IH _ _ _ _ _ G1 _ _ _ _ _ _ HS HT HC X1) as (k & a1 & q1 & I1 & K1 & S1)
      | destruct (IH _ _ _ _ _ G2 _ _ _ _ _ _ HS HT HC X1) as (k & a1 & q1 & I1 & K1 & S1) ] end;
      exists k, a1, q1; (split; [apply in_app_iff; auto | exact (conj K1 S1)]).
  - (* break *) injection Hg as <-. inv X. exists KB, a, q. split; [left; reflexivity | split; [exact I | exact HS]].
  - (* return *) injection Hg as <-. inv X; exists KR, a, q; (split; [left; reflexivity | split; [exact I | exact HS]]).
  - (* switch *)
    destruct (swo _ sl) as [o1 |] eqn:G1; [| discriminate Hg]. injection Hg as <-. inv X.
    match goal with X1 : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?z sl)) _ _ _ _ |- _ =>
      destruct (swo_in _ _ _ G1 _ (suff_select z sl)) as (o2 & G2 & Inc);
      destruct (IH _ _ _ _ _ G2 _ _ _ _ _ _ HS HT HC X1) as (k & a1 & q1 & I1 & K1 & S1) end.
    pose proof (in_map brk _ _ (Inc _ I1)) as I2.
    destruct k; cbn [brk] in I2; eexists _, a1, q1; (split; [exact I2 | split; [| exact S1]]);
      match goal with K : kmatch _ ?q |- _ => destruct q; try destruct K; exact I end.
Qed.
End SOUND.

(* ---- the handler ---- *)
Definition cut_ok (js : jhelp) (mg : ident -> bool) (pcx : list fact) (acts : list Z) (hl : jhelp)
    (acn : Z) (g : genv) (fK : function) : bool :=
  match fn_params fK, fn_vars fK with
  | [(p, _)], [] =>
      Pos.eqb p mario._m
      && match gs js mg pcx acts hl 400 g [] acn TS (fn_body fK) with Some o => forallb (tok acn) o | None => false end
  | _, _ => false
  end.

(* what tok says *)
Lemma nostop_a : forall bm m a, Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) -> negb (MarioFoot.nostop a) = true -> MarioFoot.stopa bm m.
Proof.
  intros bm m a L N. unfold MarioFoot.nostop in N. rewrite negb_involutive in N.
  apply existsb_exists in N as (x & I & E). apply Z.eqb_eq in E. subst x. exists (Int.repr a). exact (conj L I).
Qed.
Lemma tok_ok : forall lp bm m m' acn k a' q, Mem.load Mint32 m bm 12 = Some (Vint (Int.repr acn)) ->
  Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr a')) -> TK lp m q m' -> tok acn (k, (a', q)) = true ->
  MarioFoot.time_ok (globalenv lp) bm m m'.
Proof.
  intros lp bm m m' acn k a' q L L' T O R. unfold tok in O. cbn [fst snd] in O. destruct q; cbn [TK] in T.
  - apply orb_true_iff in O as [O | O]; [right; exact (conj T (MarioFoot.stopa_ns bm m acn L O)) | left; exact (nostop_a _ _ _ L' O)].
  - destruct (T R).
  - left. exact (nostop_a _ _ _ L' O).
Qed.

Lemma cl_start : forall lp bm m, fworld lp bm m ->
  exists g, closed_by g m /\ CC.syms_mapped (globalenv lp) g /\ CC.vok g (Vptr bm Ptrofs.zero).
Proof.
  intros lp bm m (_ & _ & _ & _ & (_ & (d & F) & _) & _).
  exists (fw_gp d). split; [exact (ff_HC _ _ _ _ F) |]. split; [exact (ff_HS _ _ _ _ F) |].
  apply CC.vok_mk_ptr. exact (CC.closed_mapped_flat _ _ _ (ff_HC _ _ _ _ F) (ff_HM _ _ _ _ F)).
Qed.

Lemma obj_start : forall lp bm m, fworld lp bm m -> exists vo, Mem.load Mint32 m bm oMO = Some vo.
Proof. intros lp bm m (_ & _ & _ & _ & (_ & (d & F) & _) & _). eexists. exact (ff_Lo _ _ _ _ F). Qed.

Theorem cut_case_row : forall lp (H12 : linked12 lp) (Hdma : os_dma_floor) (Hsq : sqrtf_spec) (Hsqf : sqrtf_float)
  bm (Hbm : Genv.find_symbol (globalenv lp) level_update._gMarioStates = Some bm) MWF
  js mg pcx acts hl (Hjs : jhelp_ok js) (Hhl : jhelp_ok hl) (PX : mem -> Prop)
  (Hpcx : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> PX m ->
    e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
    (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
    forall f, In f pcx -> fact_holds (globalenv lp) (R0F (globalenv lp)) m (ufF (globalenv lp) m gp) E f)
  (Hnx : forall f, In f pcx -> fact_nlt NBF f)
  (PXk : forall m m', Mem.load Mfloat32 m' bm QSD_OFF = Mem.load Mfloat32 m bm QSD_OFF -> PX m -> PX m')
  (Hacts : forall a, In a acts -> (forall st, mode_of_action (Int.repr a) st = M_Ground)
    /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr SB_ACT) = false)
  qs (HPq : forall m, qs_done bm qs m -> PX m)
  q (HLO : linkorder q lp) f fK (Hd : (prog_defmap q) ! f = Some (Gfun (Internal fK)))
  acn (Hw : cut_ok js mg pcx acts hl acn (globalenv lp) fK = true),
  grp_case_row lp bm MWF qs acn f.
Proof.
  intros lp H12 Hdma Hsq Hsqf bm Hbm MWF js mg pcx acts hl Hjs Hhl PX Hpcx Hnx PXk Hacts qs HPq q HLO f fK Hd acn Hw fd v Hr.
  pose proof (resolve_pin_fd lp _ _ _ _ HLO Hd Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr & _ & Hq) Hok' Hc Hb Hev.
  unfold cut_ok in Hw. destruct (fn_params fK) as [| [p ty] [| ? ?]] eqn:EP; try discriminate Hw.
  destruct (fn_vars fK) eqn:EV; [| discriminate Hw]. apply andb_true_iff in Hw as [Ep Hw].
  apply Pos.eqb_eq in Ep. subst p.
  destruct (gs js mg pcx acts hl 400 (globalenv lp) [] acn TS (fn_body fK)) as [o |] eqn:G1; [| discriminate Hw].
  destruct (cl_start lp bm m Hfw) as (g & Cg & Sg & Vg). destruct (obj_start lp bm m Hfw) as (vo & HO).
  inversion Hev; subst.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inversion He as [_ _ _ HA HB]; subst end.
  rewrite EV in HA. inv HA. rewrite EP in HB. cbn [bind_parameter_temps] in HB. injection HB as HB.
  assert (HT : Tm vo (Vptr bm Ptrofs.zero) [] le1) by (split; [rewrite <- HB; apply PTree.gss | intros ? ? []]).
  match type of Cg with closed_by _ ?mm => assert (HC : Cl lp le1 mm) end.
  { exists g. split; [exact Cg |]. split; [exact Sg |]. rewrite <- HB.
    apply CC.temps_set; [apply CC.create_undef_ok | exact Vg]. }
  match goal with Hb1 : exec_stmt _ _ _ _ _ (fn_body fK) _ _ _ _ |- _ =>
    destruct (gs_sound lp H12 Hdma Hsq Hsqf bm Hbm js mg pcx acts hl Hjs Hhl PX Hpcx Hnx PXk Hacts c Hb vo _ 400 _ _ _ _ _ G1
                _ _ _ _ _ _ (conj Hfw (conj Hact (conj Hfr (conj (HPq _ Hq) (conj HO (ex_intro _ c (conj Hc (conj (rt_refl _ _ _) (MarioFoot.MFt_refl _ _ _)))))))))
                HT HC Hb1) as (k & a' & q' & Io & _ & (W' & La' & F' & _ & _ & c' & R' & M' & K' & T')) end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn in Hf; injection Hf as <- end.
  pose proof (proj1 (forallb_forall _ _) Hw _ Io) as O.
  split; [exact (MarioFoot.Build_MFg _ _ _ _ K' (tok_ok lp bm _ _ acn k a' q' Hact La' T' O)) |].
  split; [exact W' |]. split; [exists c'; exact (conj R' M') | right; exact F'].
Qed.
