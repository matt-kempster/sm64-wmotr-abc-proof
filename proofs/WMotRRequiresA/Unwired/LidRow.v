(* LidRow.v -- TurnRow.turn_ter at bhvCannonClosed from what its three natives do (nat_row, one per native).                      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script level_update mario save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing CollWalk StepFree ObjRows ObjStep ObjFamily ObjLoop ObjPhase ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf CannonKeep BlindKeep.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidUpd LidPlace SurfObj TabDef TabsSine HoldTer HoldRow HoldWalk NonTerWalk TurnRow.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk LidPi LidTurn LidEnt.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module LE := LidEnt.

(* where the script calls its natives *)
Definition nats : list (nat * ident) := [(5%nat, behavior_data._bhv_cannon_closed_init); (8%nat, behavior_data._bhv_cannon_closed_loop); (10%nat, surface_load._load_object_collision_model)].
Definition nat_b (st : vst) : bool := negb (Pos.eqb (v_s st) OW.LIDS) ||
  match word_at OW.LIDS (v_i st) with
  | Some w => negb (Z.shiftr w 24 =? 12) || match nth_error (words OW.LIDS) (v_i st + 1) with
      | Some (Init_addrof f _) => existsb (fun x => Nat.eqb (fst x) (v_i st) && Pos.eqb (snd x) f) nats | _ => false end
  | None => true end.
Lemma nat_tab : forallb nat_b vm_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma nat_at : forall st w f, In st vm_tab -> v_s st = OW.LIDS -> word_at OW.LIDS (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words OW.LIDS) (v_i st + 1) = Some (Init_addrof f Ptrofs.zero) -> In (v_i st, f) nats.
Proof.
  intros st w f I E W O N. pose proof (proj1 (forallb_forall _ _) nat_tab st I) as Q. unfold nat_b in Q. rewrite E, Pos.eqb_refl, W, O, N in Q. cbn [negb orb Z.eqb Pos.eqb] in Q.
  apply existsb_exists in Q as ((i & g) & J & Q). apply andb_prop in Q as (Q1 & Q2). apply Nat.eqb_eq in Q1. apply Pos.eqb_eq in Q2. cbn [fst snd] in Q1, Q2. subst i g. exact J.
Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT bco bcc k0 m0 st0 := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

(* OPEN, per native f at word i: the call keeps the ghost and the lid's home.  The home is a premise for an update begun at    *)
(* word <= 4: the ghost's word is still there, where slot_tab pins the place only.                                             *)
Definition nat_row (i : nat) (f : ident) : Prop :=
  forall fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0,
  LE.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 2 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.LIDS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall bfn fd m t m1 vr, Genv.find_symbol G f = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL i m -> JT bco bcc k0 m0 st0 m ->
  ((v_i st0 <= 4)%nat -> OW.lid_home m pool (k0 * OW.OSZ)) ->
  (exists st, In st vm_tab /\ BhvStep.vmc G bcc pool (k0 * OW.OSZ) m st) ->
  eval_funcall function_entry2 G m fd [] t m1 vr ->
  JT bco bcc k0 m0 st0 m1 /\ (OW.lid_home m pool (k0 * OW.OSZ) -> OW.lid_home m1 pool (k0 * OW.OSZ)).

Lemma lid_ctx : forall k rs m bco, Genv.find_symbol G behavior_script._gCurrentObject = Some bco -> A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.LIDS = true -> OW.ctrv G m + 2 <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
  Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k) ->
  exists fl bpg gol gmo PB no so bcc bnp bsp bna bsa bdp fs v l BL, LE.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k m rs fs v l BL.
Proof using All.
  intros k rs m bco Sgo HA HP Ts Rg Ik Rk Bd2 (lst & Il & HC) Lc.
  destruct (HoldTer.a_ow lp bm bc oc0 SafeB m HA) as (O & Ph).
  destruct (HoldRow.ow_c lp bm pool la Hp Hl m O) as (fl & gol & gmo & sdp & gdi & rs1 & fs & E3 & E4 & E5 & C & R1). rewrite Rg in R1. injection R1 as <-.
  destruct (HoldRow.ph_facts lp bm m Ph) as (Cam & Au & Ta & Nb & Cr & VP).
  pose proof HP as (((Hh & Pl) & St & Sp) & (v & V & W) & _ & _ & Ls & _). specialize (Ls Ts).
  destruct (HoldRow.lid_in lp pool la Hp Hl m v rs k V Rg Ik Rk) as (l & Rl & Ek & Iv).
  pose proof Hh as (_ & v1 & p1 & V1 & _ & Hv & _). rewrite V in V1. injection V1 as <-.
  destruct HC as (v1 & V1 & Lv & _). rewrite V in V1. injection V1 as <-.
  pose proof (Lv l Iv ltac:(rewrite Ek; exact Il)) as Al.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  pose proof (proj1 Ls) as (_ & _ & _ & _ & _ & bna & bsa & bdp & _ & _ & _ & _ & _ & _ & _ & S3 & S4 & S5 & _).
  destruct (HoldRow.room lp m 2 Ls ltac:(lia) Bd2 PB no so bnp bsp bna bsa bdp Snp Ssp S3 S4 S5 L2 L1) as (LY & lo & n & a & B1 & B2 & B3 & L & N1 & N2).
  assert (LD : LidUpd.LD0 lp PB no so bnp bsp bna bsa bdp m).
  { split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]). intros _. split; [ exact (TabsSine.read_sine G m Ta) | lia ]. }
  assert (Sv : LidView.sav_ok lp m).
  { split; [ exact (proj1 Sp) | ]. destruct (linkorder_resolves_symbol lp level_update.prog save_file._gCurrCourseNum _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (bc1 & Sc).
    change (Genv.find_symbol G save_file._gCurrCourseNum = Some bc1) in Sc.
    exists (Int.repr FfWorld.WMOTR_COURSE). split; [ unfold LidHold.gl; rewrite Sc, Interp.CMem.load_eq; exact (Cr bc1 Sc) | vm_compute; split; discriminate ]. }
  destruct (LE.ctx_of lp H12 pool la fl gol gmo sdp gdi bm bco m rs fs k v l PB no so bnp bsp bna bsa bdp Hp Hl E3 E4 E5 Sgo Snp Ssp S3 S4 S5 L2 L1 C Au Nb Ik Rk Lc Cam
    Sv LD V Hv Rl Al (conj Hh Pl)) as (bcc & bpg & BL & CT).
  exists fl, bpg, gol, gmo, PB, no, so, bcc, bnp, bsp, bna, bsa, bdp, fs, v, l, BL. exact CT.
Qed.

Lemma x_ring : forall k0 m0 g la' rs, 0 <= k0 < OW.NSLOT -> XK k0 m0 g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la' -> OW.rings g pool la' = Some rs ->
  In k0 (concat rs) /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
Proof using Hp Hl.
  intros k0 m0 g la' rs1 Hk0 ((HX & _) & _) S' R'. rewrite Hl in S'. injection S' as <-.
  destruct (TurnRow.of_inr lp bm pool la Hp Hl _ g _ _ TurnRow.ter_lt HX) as (L & rs2 & j & R2 & HL & IL & _ & Ij & Ev'). rewrite R' in R2. injection R2 as <-.
  pose proof (TurnRow.slot_rng pool la g rs1 L j R' HL Ij) as Hj. pose proof (CollWalk.slot_inj pool k0 j Hk0 Hj Ev') as <-.
  split; [ exact (ObjRing.nth_in_concat _ _ _ Ij) | intros _; exists L; split; [ | exact Ij ] ]. destruct IL as [<- | [<- | []]]; auto.
Qed.
Lemma x_free : forall m0 m m' b, (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) -> ObjStep.ter_abd G m0 m -> A m -> A m' -> ~ Mem.valid_block m0 b ->
  SurfXf.fr (fun b' _ => b' = b) m m' -> ObjStep.ter_abd G m0 m'.
Proof using Hp Hl.
  intros m0 m m' b V0 Y P P' N (_ & U).
  assert (K : forall ch id b1 z, Genv.find_symbol G id = Some b1 -> Mem.load ch m' b1 z = Mem.load ch m b1 z).
  { intros ch id b1 z S. pose proof (ObjInv.sym_valid lp bm bc oc0 SafeB m id b1 P S) as V. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V).
    intros i _. split; [ exact V | intros ->; exact (N (V0 _ _ S)) ]. }
  apply (ObjStep.ter_abd_tr G m0 m m' Y).
  - apply ObjStep.ter_abd_same.
    + apply ObjStep.tsa_ld. intros b1 S. exact (K _ _ _ _ S).
    + intros p l S1 S2. apply CannonKeep.rings_eq'; intros; unfold OW.ld32; rewrite !Interp.CMem.load_eq; [ exact (K _ _ _ _ S1) | exact (K _ _ _ _ S2) ].
    + intros p k S1. apply ObjStep.sdyn_runs. intros x. apply ObjStep.runs_ld. unfold OW.ld32. rewrite !Interp.CMem.load_eq. exact (K _ _ _ _ S1).
  - intros p l S1 S2. rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. exact (TurnRow.ow_ring lp bm pool la Hp Hl m (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB m P))).
Qed.
Lemma x_out : forall k0 m0 st0 bcc st' g m', 0 <= k0 < OW.NSLOT -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> v_s st0 = OW.LIDS -> v_s st' = OW.LIDS ->
  ObjRows.GP lp bm bc oc0 SafeB pool (k0 * OW.OSZ) st0 (XK k0 m0) g -> Mem.unchanged_on (BhvStep.Pfr pool (k0 * OW.OSZ) bcc) g m' -> A m' ->
  BhvStep.Vo lp pool (k0 * OW.OSZ) m' st' -> ObjStep.ter_abd G m0 m'.
Proof using Hp.
  intros k0 m0 st0 bcc st' g m' Hk0 Hcc E E' (Pg & Vg & Xg) U P' V'.
  exact (proj2 (ObjStep.xn_cou lp bm bc oc0 SafeB _ _ (ObjStep.xt_cou lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool bcc (ObjLoop.head_v la 9) k0 st0 st' g m' Hp Hcc Hk0 (LidTurn.fam st0 E st' E') Pg Vg U P' V' Xg)).
Qed.
(* MarioTail.pobj_free at pf_on *)
Lemma p_free : forall m m' b, A m -> ObjPhase.noref G b m -> ~ SafeB b -> SurfXf.fr (fun b' _ => b' = b) m m' -> A m'.
Proof using Hbm Hbc.
  intros m m' b (Ok & Ph & Ad & Ps & _ & W) (g & Hc & Hs & Hgb) Ns (L & U).
  assert (U1 : Mem.unchanged_on (fun b' _ => b' <> b) m m').
  { constructor; [ exact L | | ].
    - intros b1 z k p N V. exact (Mem.unchanged_on_perm _ _ _ U _ _ _ _ (conj V N) V).
    - intros b1 z N P. exact (Mem.unchanged_on_contents _ _ _ U _ _ (conj (Mem.perm_valid_block _ _ _ _ _ P) N) P). }
  destruct (BlindKeep.blind_pcS lp bm Hbm bc oc0 SafeB Hbc g m m' b Hc Hs Hgb U1 Ns _ _ (ClearKeep.ps_map lp m m') (conj Ok (conj Ph (conj Ad (conj Ps W))))) as (Ok' & Ph' & Ad' & Ps' & W').
  exact (conj Ok' (conj Ph' (conj Ad' (conj Ps' (conj (surf_apart_ffw lp bm _ m' (proj1 (proj2 (proj2 (proj2 Ph'))))) W'))))).
Qed.
Theorem lid_turn : (forall i f, In (i, f) nats -> nat_row i f) ->
  forall k rs m m', A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.LIDS = true ->
  OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
  LidHold.gl G m Mint32 behavior_script._gCurrentObject 0 = Some (OW.slot_v pool k) -> NonTerWalk.cou lp m m' ->
  A m' /\ ObjStep.ter_abd G m m'.
Proof using All.
  intros Hnat k rs m0 m' HA HP Ts Rg Ik Rk Bd To Cu (t & vr & Ev).
  unfold LidHold.gl in Cu. destruct (Genv.find_symbol G behavior_script._gCurrentObject) as [bco|] eqn:Hco; [ | discriminate Cu ]. rewrite Interp.CMem.load_eq in Cu.
  assert (Bd2 : OW.ctrv G m0 + 2 <= OW.NS + OW.DS).
  { unfold OW.sdyn in Bd. rewrite Rk in Bd. change OW.D_BOX with 12 in Bd. change OW.D_LID with 2 in Bd. destruct (OW.runs G pool m0 k OW.BOXS); lia. }
  destruct (lid_ctx k rs m0 bco Hco HA HP Ts Rg Ik Rk Bd2 To Cu) as (fl & bpg & gol & gmo & PB & no & so & bcc & bnp & bsp & bna & bsa & bdp & fs & v & l & BL & CT).
  pose proof CT as [Q1 Q2 Q3 Q4 Q5 Q6 QG Hcc Q8 Q9 Q10 Q11 Q12 Hk0 V0 Es0 Sv Lc Rv Hh Rl Lv SBL Mh H9 Kk Vk Ms].
  destruct (BhvStep.vm_ok_Vo lp pool (k * OW.OSZ) m0 k eq_refl Vk) as (st0 & I0 & V).
  assert (E : v_s st0 = OW.LIDS) by (eapply LidTurn.rv1; eassumption).
  assert (X1 : ObjLoop.in_ring_l G bm ObjLoop.ter_ls m0 (ObjLoop.head_v la 9) (OW.slot_v pool k)).
  { refine (TurnRow.inr_of lp bm pool la Hp Hl ObjLoop.ter_ls m0 9 k rs (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB m0 HA)) Rg _ _ Ik); [ unfold OW.NLIST; lia | right; left; reflexivity ]. }
  pose proof (ObjStep.nxq_on lp m0 (HoldWalk.pw_qt lp pool la Hp Hl m0 HP)) as X2.
  assert (X0 : XK k m0 m0) by exact (conj (conj X1 (ObjStep.ter_abd_refl G m0)) X2).
  assert (V0b : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB m0 id b HA S)).
  pose proof (LidTurn.lid_run lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc la Hco Hp Hl Hcc k Hk0 m0 st0 E (ex_intro _ st0 (conj eq_refl I0)) (XK k m0)
    (fun g la' rs' => x_ring k m0 g la' rs' Hk0) (fun g g1 => TurnWalk.xs lp bm bc oc0 SafeB m0 pool (ObjLoop.head_v la 9) k g g1 Hp) (TurnWalk.scr_s lp SafeB Hsyms)
    (TurnWalk.jt_pfr lp bm bc oc0 SafeB bco pool bcc Hco Hp Hcc k m0 (ObjLoop.head_v la 9) st0 OW.LIDS (or_introl eq_refl) E)
    (TurnWalk.jt_eff lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc Hco Hp Hcc k Hk0 m0 (ObjLoop.head_v la 9) st0 OW.LIDS (or_introl eq_refl) E I0)) as R.
  specialize (R (LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k m0 rs v l BL) (LidPi.PX lp pool la bco PB no so bnp bsp bna bsa bdp k m0 rs v l)).
  specialize (R (fun i a b h => LidPi.pi_pf lp pool la bco gmo Q1 Q2 Q6 PB QG no so bcc bnp bsp bna bsa bdp Hcc Q8 Q9 Q10 Q11 Q12 k Hk0 m0 rs v l V0 BL i a b (LidTurn.pfk_pf lp bco pool bcc Hco Hp Hcc k a b h))).
  specialize (R (LidPi.px_pf lp pool la bco gmo Q1 Q2 Q6 PB QG no so bcc bnp bsp bna bsa bdp Hcc Q8 Q9 Q10 Q11 Q12 k m0 rs v l V0)).
  specialize (R (LidPi.pi_step lp H12 Hsq Hsv pool la fl bpg gol bco gmo Q1 Q2 Q3 Q4 Q5 Q6 PB QG no so bcc bnp bsp bna bsa bdp Hcc Q8 Q9 Q10 Q11 Q12 k Hk0 m0 rs fs v l V0 Es0 Sv Lc Rv Hh Rl Lv BL SBL Mh H9)).
  specialize (R (fun st w m fid bfn fd t m1 vr a1 a2 a3 a4 a5 a6 a7 a8 a9 => proj2
    (LidPi.pi_nat lp H12 Hsq Hsv pool la fl bpg gol bco gmo Q1 Q2 Q3 Q4 Q5 Q6 PB QG no so bcc bnp bsp bna bsa bdp Hcc Q8 Q9 Q10 Q11 Q12 k Hk0 m0 rs fs v l V0 Es0 Sv Lc Rv Hh Rl Lv BL SBL Mh H9
      st w m fid bfn fd t m1 vr a1 a2 a3 a4 a5 a6 a7 a8 a9))).
  specialize (R (fun st w fid bfn fd m t m1 vr a1 a2 a3 a4 a5 a6 a7 a8 a9 aH aV a10 =>
    Hnat (v_i st) fid (nat_at st w fid a1 a2 a3 a4 a5) fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k m0 rs fs v l BL st0 CT HA HP Ts Bd2 I0 E V X0 bfn fd m t m1 vr a6 a7 a8 a9 aH (ex_intro _ st (conj a1 aV)) a10)).
  specialize (R (ObjStep.ter_abd G m0)).
  specialize (R (fun st' g m1 b1 b2 b3 b4 b5 => x_out k m0 st0 bcc st' g m1 Hk0 Hcc E b1 b2 b3 b4 b5)).
  specialize (R (fun a b c b1 b2 b3 b4 b5 => x_free m0 a b c V0b b1 b2 b3 b4 b5) p_free).
  exact (R t m' vr Ev HA V Lc X0 (ex_intro _ rs (conj Rg Ik)) (fun m F Ak => LE.pi_start lp H12 pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k m0 rs fs v l BL CT st0 m I0 E V F Ak)).
Qed.
(* the row, with the box's half still asked *)
Theorem turn_ter_box : (forall i f, In (i, f) nats -> nat_row i f) ->
  (forall k rs m m', A m -> HoldTer.PW lp pool la m -> OW.tsa G m = false -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.BOXS = true ->
    OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS -> HoldTer.to_run lp pool k m ->
    LidHold.gl G m Mint32 behavior_script._gCurrentObject 0 = Some (OW.slot_v pool k) -> NonTerWalk.cou lp m m' -> A m' /\ ObjStep.ter_abd G m m') ->
  TurnRow.turn_ter lp bm bc oc0 SafeB pool la.
Proof using All.
  intros HN HB k rs m m' h1 h2 h3 h4 h5 [R | R] h7 h8 h9 h10; [ exact (HB k rs m m' h1 h2 h3 h4 h5 R h7 h8 h9 h10) | exact (lid_turn HN k rs m m' h1 h2 h3 h4 h5 R h7 h8 h9 h10) ].
Qed.
End S.
