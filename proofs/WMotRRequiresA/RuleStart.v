(* ======================================================================= *)
(* RuleStart.v -- THE REAL START HAS THE LID RULE (HoldReal.lid_rule, the    *)
(* capstone's start premise): at the state the real boot, level load and     *)
(* Mario's entry reach (StartTerrain's aud_wit), and at the same state with  *)
(* the cannon already unlocked in the save file; the first is in the play    *)
(* mode NORMAL, so PauseCall.pause_w holds there.                            *)
(*   rule_b      what LidStart, HoldMoreStart, BuddyStart and EntryStart do  *)
(*               not check: no lid is gone, Mario stands on no platform, no  *)
(*               time stop, every red coin active.  Run in Coq (vm).         *)
(* ======================================================================= *)
From Coq Require Import ZArith Bool List.
From compcert Require Import Coqlib Globalenvs Memory AST Values Integers Ctypes Clight.
From SM64.Proofs Require Import Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import TerrainRun AudioBoot.
From Coq Require Import Lia.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ListRel.
From SM64.Proofs.WMotRRequiresA Require LidHold HoldFrame HoldSame NonTerWalk HoldReal LidStart HoldMoreStart BuddyStart EntryStart MarioStill MarioStillStart StartTerrain.
Local Open Scope Z_scope.
Module LS := LidStart.
Module LH := LidHold.
Module HF := HoldFrame.

Module OW := ObjWorld.
(* ListRel.red_live, as a check *)
Definition red_chk (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge ListRel.OLP._gObjectPool, Genv.find_symbol ge ListRel.OLP._gObjectListArray with
  | Some p, Some l => match OW.rings m p l with
    | Some rs => forallb (fun k => match LH.CM.load Mint32 m p (k * OW.OSZ + OW.O_CMD) with
        | Some (Vptr b _) => match Genv.find_symbol ge OW.REDS with Some r => negb (Pos.eqb r b) | None => true end
            || match LH.CM.load Mint16signed m p (k * OW.OSZ + OW.O_FLAGS) with Some (Vint g) => Z.testbit (Int.signed g) 0 | _ => false end
        | _ => false end) (nth 6 rs nil)
    | None => false end
  | _, _ => false end.
Lemma red_of : forall ge m, red_chk ge m = true -> ListRel.red_live ge m.
Proof.
  intros ge m H. unfold red_chk in H. destruct (Genv.find_symbol ge ListRel.OLP._gObjectPool) as [p|] eqn:Sp; [ | discriminate H ].
  destruct (Genv.find_symbol ge ListRel.OLP._gObjectListArray) as [l|] eqn:Sl; [ | discriminate H ]. destruct (OW.rings m p l) as [rs|] eqn:R; [ | discriminate H ].
  exists p, l, rs. split; [ exact Sp | split; [ exact Sl | split; [ exact R | ] ] ]. intros k I _. pose proof (proj1 (forallb_forall _ _) H k I) as Q. cbv beta in Q.
  rewrite !LH.CM.load_eq in Q. destruct (Mem.load Mint32 m p (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b o]|]; try discriminate Q. exists b, o. split; [ reflexivity | ].
  intros Sr p1 S1. pose proof (eq_trans (eq_sym Sp) S1) as E. injection E as <-. rewrite Sr, Pos.eqb_refl in Q. cbn [negb orb] in Q.
  destruct (Mem.load Mint16signed m p (k * OW.OSZ + OW.O_FLAGS)) as [[| g | | | |]|]; try discriminate Q. exists g. exact (conj eq_refl Q).
Qed.
Definition rule_b (ge : genv) (m : mem) : bool :=
  match LH.rd_view ge m, LH.gplat ge m with
  | Some v, Some (Vint p) => HF.alive v && HF.platv v (LH.gplat ge m) && HF.weq v && HF.tsoff v && Int.eq p Int.zero && negb (Z.testbit (LH.v_time v) LH.T_ACT) && red_chk ge m
  | _, _ => false end.
Definition rule2 (ge : genv) (m : mem) : bool :=
  rule_b ge m && match LS.unlock ge m with Some mu => rule_b ge mu | None => false end.

(* the four checks together are the rule *)
Lemma rule_of : forall lp bm bc oc0 SafeB m, rule_b (lp_ge lp) m = true ->
  LidPlace.holdp_b (lp_ge lp) m /\ (SurfMore.st0 (lp_ge lp) m /\ SurfMore.sns (lp_ge lp) m) /\ SavePin.pins SavePin.Y_ENT (lp_ge lp) m ->
  HoldMore.more (lp_ge lp) m -> EntryStart.all_at (lp_ge lp) m -> MarioStill.mflg (lp_ge lp) m -> HoldReal.lid_rule lp bm bc oc0 SafeB m.
Proof.
  intros lp bm bc oc0 SafeB m B (((Hd & _) & Pl) & Sp) M A Mf pool la Hp Hl. left. pose proof (conj (conj Hd Pl) Sp) as C. unfold rule_b in B.
  destruct (LH.rd_view (lp_ge lp) m) as [v|] eqn:V; [ | discriminate B ].
  destruct (LH.gplat (lp_ge lp) m) as [[| p | | | | ]|] eqn:P; try discriminate B.
  apply andb_prop in B as [B Rd]. apply red_of in Rd. apply andb_prop in B as [B T]. apply andb_prop in B as [B Z0]. apply andb_prop in B as [B O]. apply andb_prop in B as [B W]. apply andb_prop in B as [L Q].
  apply negb_true_iff in T. pose proof (Int.eq_spec p Int.zero) as Ez. rewrite Z0 in Ez. subst p.
  destruct (HoldSame.view_t lp pool la Hp Hl m v V) as (T0 & _).
  split; [ split; [ exact C | split; [ split | split ] ] | exact (conj M (match A with conj a (conj b c) => conj a (conj b (conj c (conj Mf Rd))) end)) ].
  - exists v. split; [ exact V | ]. rewrite P, L, Q, W. reflexivity.
  - left. exact P.
  - exists v. exact (conj V O).
  - right. rewrite (HoldSame.tsa_bit lp m (LH.v_time v) T0). exact T.
Qed.

Local Opaque FUEL.
(* the start's play mode is NORMAL: update_level's switch (StartTerrain.pm_b) *)
Definition mode_n (ge : genv) (m : mem) : Prop :=
  forall b, Genv.find_symbol ge level_update._sCurrPlayMode = Some b -> Mem.load Mint16signed m b 0 = Some (Vint Int.zero).
Lemma mode_of : forall ge m, StartTerrain.pm_b ge m = true -> mode_n ge m.
Proof.
  intros ge m H b Hb. unfold StartTerrain.pm_b in H. rewrite Hb, StartTerrain.CM.load_eq in H.
  destruct (Mem.load Mint16signed m b 0) as [[| i | | | |]|]; try discriminate H. apply Int.same_if_eq in H. subst i. reflexivity.
Qed.
Definition rule3 (ge : genv) (m : mem) : bool := rule2 ge m && StartTerrain.pm_b ge m.

Lemma rule_start_of : LS.withm ge12 ast12 false rule3 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m mu, aud_wit (lp_ge lp) m0 = Some m /\ LS.unlock (lp_ge lp) m = Some mu
    /\ mode_n (lp_ge lp) m
    /\ forall bm bc oc0 SafeB, HoldReal.lid_rule lp bm bc oc0 SafeB m /\ HoldReal.lid_rule lp bm bc oc0 SafeB mu.
Proof.
  intros W lp H12 m0 Hinit.
  destruct (LS.hold_start lp H12 m0 Hinit) as (m & m4 & mu & mu4 & Ea & (F1 & _) & _ & _ & Eu & (F2 & _) & _).
  destruct (HoldMoreStart.more_start lp H12 m0 Hinit) as (n & n4 & nu & nu4 & Ea1 & _ & Eu1 & _ & M1 & _ & M2 & _).
  rewrite Ea in Ea1. injection Ea1 as <-. rewrite Eu in Eu1. injection Eu1 as <-.
  destruct (EntryStart.entry_start lp H12 m0 Hinit) as (n & n5 & nu & nu5 & Ea1 & (_ & _ & _ & _ & Eu1 & _) & A1 & _ & A2 & _).
  rewrite Ea in Ea1. injection Ea1 as <-. rewrite Eu in Eu1. injection Eu1 as <-.
  destruct (MarioStillStart.mario_still_start lp H12 m0 Hinit) as (n & n6 & nu & nu6 & Ea1 & (N1 & _ & _ & Eu1 & N2 & _)).
  rewrite Ea in Ea1. injection Ea1 as <-. rewrite Eu in Eu1. injection Eu1 as <-.
  exists m, mu. split; [ exact Ea | split; [ exact Eu | ] ].
  change (lp_ge lp) with (globalenv lp) in Ea, Eu. unfold LS.withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W. rewrite Ea in W. unfold rule3 in W.
  apply andb_prop in W as [W Wm]. split; [ exact (mode_of _ _ Wm) | ]. unfold rule2 in W. rewrite Eu in W.
  apply andb_prop in W as [W1 W2]. intros bm bc oc0 SafeB. split.
  - exact (rule_of lp bm bc oc0 SafeB m W1 F1 M1 A1 N1).
  - exact (rule_of lp bm bc oc0 SafeB mu W2 F2 M2 A2 N2).
Qed.
Local Transparent FUEL.

Lemma rule3_true : LS.withm ge12 ast12 false rule3 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem rule_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m mu, aud_wit (lp_ge lp) m0 = Some m /\ LS.unlock (lp_ge lp) m = Some mu
    /\ mode_n (lp_ge lp) m
    /\ forall bm bc oc0 SafeB, HoldReal.lid_rule lp bm bc oc0 SafeB m /\ HoldReal.lid_rule lp bm bc oc0 SafeB mu.
Proof. exact (rule_start_of rule3_true). Qed.
