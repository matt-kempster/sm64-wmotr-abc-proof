(* SpawnerTurn.v -- TurnRow.turn_nt at bhvHidden1UpInPoleSpawner: the whole update of the hidden 1-Up's spawner.               *)
(* SinkTurn runs the update.  The native gives a child whose height the invariant pins (KidPin.pin_step) and two plain ones;     *)
(* the child of a spawner at -7000 or above is at -8192 or above (ChildLow.brt_y).                                               *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario behavior_data obj_behaviors object_helpers math_util area spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjFamily ObjPhase ObjLoop ObjLists BhvStep ClearKeep FpuFloor SurfXf SurfVerts HoldFrame NonTerWalk TurnRow BuddyFit PollKeep ObjCensus SlotUpd FieldWinCensus ObjFlags.
From SM64.Proofs.WMotRRequiresA Require SpawnOw SpawnNv SpawnRow PostKeep ObjCreate ObjCopy ObjOrigin ObjMake ObjAlloc NativeSpawn.
From SM64.Proofs.WMotRRequiresA Require SinkSwap SinkPick SplashRun SinkTurn FreshFlt KidPin SpawnerRun ChildLow WpKit SurfFloat LidReal ObjChild CoinRun BuddyCalls UnloadRows MarioCouV LidHold.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation HS := ObjWorld.H1SP.
Notation SLP := obj_behaviors._bhv_1up_hidden_in_pole_spawner_loop.
Notation KID := behavior_data._bhvHidden1UpInPole.
Notation TRG := behavior_data._bhvHidden1UpInPoleTrigger.

(* ---- 1. the script, word by word ---- *)
Definition chk (msk : int) (st : vst) : bool :=
  match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) HS) l | None => true end
  && match word_at HS (v_i st) with
     | Some w => let op := Z.shiftr w 24 in
         existsb (Z.eqb op) [0; 8; 9; 12; 17]
         && (negb (op =? 12) || match nth_error (words HS) (v_i st + 1) with Some (Init_addrof f _) => Pos.eqb f SLP | _ => false end)
         && (negb (op =? 17) || ((byte2 w =? 1) && Int.eq (Int.and (BhvStep.u16_of w) msk) Int.zero))
     | None => true end.
Definition all_chk (tab : list vst) : bool := forallb (fun st => negb (Pos.eqb (v_s st) HS) || chk (ObjWorld.msk HS) st) tab.
Lemma tab_ok : all_chk vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma chk_at : forall tab st, all_chk tab = true -> In st tab -> v_s st = HS -> chk (ObjWorld.msk HS) st = true.
Proof. intros tab st A I E. pose proof (proj1 (forallb_forall _ _) A st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma suc : forall tab st l x, all_chk tab = true -> In st tab -> v_s st = HS -> succs st = Some l -> In x l -> v_s x = HS.
Proof.
  intros tab st l x A I E S Ix. pose proof (chk_at tab st A I E) as Q. unfold chk in Q. rewrite S in Q. apply andb_prop in Q as (Q & _).
  apply (proj1 (forallb_forall _ _)) with (x := x) in Q; [ | exact Ix ]. exact (proj1 (Pos.eqb_eq _ _) Q).
Qed.
Lemma wrd : forall tab st w, all_chk tab = true -> In st tab -> v_s st = HS -> word_at (v_s st) (v_i st) = Some w -> let op := Z.shiftr w 24 in
  In op [0; 8; 9; 12; 17]
  /\ (op = 12 -> forall f o, nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof f o) -> f = SLP)
  /\ (op = 17 -> byte2 w = 1 /\ Int.and (BhvStep.u16_of w) (ObjWorld.msk HS) = Int.zero).
Proof.
  intros tab st w A I E W op. pose proof (chk_at tab st A I E) as Q. rewrite E in *. unfold chk in Q. rewrite W in Q. fold op in Q. cbv zeta in Q.
  apply andb_prop in Q as (_ & Q). apply andb_prop in Q as (Q & Q6). apply andb_prop in Q as (Q1 & Q4).
  assert (T : forall b c : bool, negb b || c = true -> b = true -> c = true) by (intros [|] c H1 H2; [ exact H1 | discriminate H2 ]).
  split; [ apply existsb_exists in Q1 as (x & Ix & Ex); apply Z.eqb_eq in Ex; subst x; exact Ix | ].
  split; [ intros H f o N; apply Z.eqb_eq in H; pose proof (T _ _ Q4 H) as R; rewrite N in R; exact (proj1 (Pos.eqb_eq _ _) R) | ].
  intros H. apply Z.eqb_eq in H. pose proof (T _ _ Q6 H) as R. apply andb_prop in R as (R1 & R2). split; [ apply Z.eqb_eq; exact R1 | exact (Int.same_if_eq _ _ R2) ].
Qed.
Lemma pick_b : exists w, word_at (SinkPick.pick HS) 0 = Some w /\ Z.shiftr w 24 = 0.
Proof. eexists. split; [ vm_compute; reflexivity | reflexivity ]. Qed.
Lemma novel : ~ In HS ObjWorld.vel_ids.
Proof. unfold ObjWorld.vel_ids. cbn [In]. intros [E | [E | [E | []]]]; discriminate E. Qed.
Lemma hs_flg : In HS ObjWorld.flg_ids. Proof. apply ObjFamily.memi_in. vm_compute. reflexivity. Qed.
Lemma hs_sink : In HS ObjWorld.sink_ids. Proof. apply ObjFamily.memi_in. vm_compute. reflexivity. Qed.
Lemma dm_slp : (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! SLP = Some (Gfun (Ctypes.Internal obj_behaviors.f_bhv_1up_hidden_in_pole_spawner_loop)).
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. the two children ---- *)
(* a child and the stand-in took_ghost_w lists: over variable tables (docs/coq-traps.md) *)
Notation mm := ObjFamily.memi.
Definition kid_b (sp nm lv l12 pb bh pn p9 : list ident) (tab : list vst) (c s : ident) : bool :=
  forallb negb [mm s sp; mm s nm; mm c sp; mm c nm; mm c p9; mm s pn] && (mm c lv && mm s lv && mm c bh && mm s bh)
  && (Bool.eqb (mm c l12) (mm s l12) && Bool.eqb (mm c pb) (mm s pb)) && (existsb (SinkPick.at0 c) tab && existsb (SinkPick.at0 s) tab).
Lemma at0_get : forall s tab, existsb (SinkPick.at0 s) tab = true -> exists st, st = {| v_s := s; v_i := 0%nat; v_k := [] |} /\ In st tab.
Proof.
  intros s tab T. apply existsb_exists in T as (st & I & E). exists st. split; [ | exact I ]. unfold SinkPick.at0 in E. rewrite !andb_true_iff in E. destruct E as ((E1 & E2) & E3).
  apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. destruct st as [x i k]. cbn in E1, E2, E3 |- *. subst x i. destruct k; [ reflexivity | discriminate E3 ].
Qed.
Lemma kid_get : forall sp nm lv l12 pb bh pn p9 tab c s, kid_b sp nm lv l12 pb bh pn p9 tab c s = true ->
  ((~ In c sp /\ ~ In c nm) /\ (~ In s sp /\ ~ In s nm)) /\ (In c lv /\ In s lv) /\ ((In c l12 <-> In s l12) /\ (In c pb <-> In s pb)) /\ (In c bh /\ ~ In c p9 /\ In s bh /\ ~ In s pn)
  /\ (exists st, st = {| v_s := c; v_i := 0%nat; v_k := [] |} /\ In st tab) /\ (exists st, st = {| v_s := s; v_i := 0%nat; v_k := [] |} /\ In st tab).
Proof.
  intros sp nm lv l12 pb bh pn p9 tab c s H. unfold kid_b in H. cbn [forallb] in H. rewrite !andb_true_iff, !negb_true_iff in H.
  destruct H as (((A & ((B1 & B2) & B3) & B4) & (C1 & C2)) & (T1 & T2)). destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & _).
  repeat match goal with H : mm _ _ = false |- _ => apply SinkPick.nmem in H | H : mm _ _ = true |- _ => apply (proj1 (ObjFamily.memi_in _ _)) in H
    | H : Bool.eqb _ _ = true |- _ => apply SinkPick.mem_iff in H end.
  repeat (split; [ solve [ auto ] | ]). split; apply at0_get; assumption.
Qed.
Notation kb c s := (kid_b ObjWorld.sp_scripts SinkSwap.SF.named ObjWorld.live_bhvs ObjCensus.live12 ObjWorld.pbc_ids ObjWorld.bhv_ids SpawnOw.pinned_scripts SpawnOw.pins9 vm_tab c s).
Definition stand (c : ident) : ident := if Pos.eqb c KID then behavior_data._bhvOrangeNumber else c.
Lemma kids_ok : forallb (fun c => kb c (stand c)) [KID; TRG] = true.
Proof. vm_compute. reflexivity. Qed.
Definition W0 : int := Int.repr 393216.
Lemma kid_w : forall c, In c [KID; TRG] -> nth_error (words c) 0 = Some (Init_int32 W0).
Proof. intros c [<- | [<- | []]]; vm_compute; reflexivity. Qed.
Lemma kid_cls : forall c, In c [KID; TRG] -> (exists s, s = {| v_s := c; v_i := 0%nat; v_k := [] |} /\ In s vm_tab) /\ SpawnOw.child_cls (stand c) (Z.to_nat (ObjMake.bhv_list W0))
  /\ (In c ObjWorld.bhv_ids /\ ~ In c SpawnOw.pins9) /\ SinkSwap.SF.Qfam (stand c) {| v_s := c; v_i := 0%nat; v_k := [] |}.
Proof.
  intros c I. destruct (kid_get _ _ _ _ _ _ _ _ _ _ _ (SinkPick.fb_at _ _ _ kids_ok I)) as ((Pc & Ps) & (Lc & Ls) & (I12 & Ipb) & (Bc & N9 & Bs & Np) & Tc & (st & Est & Ist)).
  split; [ exact Tc | split; [ | split; [ exact (conj Bc N9) | exact (conj Ps (conj Pc (conj Lc (conj I12 Ipb)))) ] ] ].
  assert (El : Z.to_nat (ObjMake.bhv_list W0) = 6%nat) by (vm_compute; reflexivity). rewrite El.
  split; [ exact Ls | split; [ exact Bs | split; [ | split; [ exact Np | split; [ intros Q; discriminate Q | split; intros Q; discriminate Q ] ] ] ] ].
  exists st. split; [ exact Ist | ]. clear Ist. subst st. exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.
Lemma trg_out : ~ In TRG ObjWorld.sink_ids /\ ~ In TRG ObjWorld.flg_ids.
Proof. split; apply SinkPick.nmem; vm_compute; reflexivity. Qed.
Lemma kid_ne : KID <> HS /\ KID <> ObjWorld.WSPL /\ TRG <> ObjWorld.WSPL /\ KID <> TRG.
Proof. repeat split; intros E; vm_compute in E; discriminate E. Qed.
Lemma sd_12 : ~ In (SinkPick.pick HS) ObjCensus.live12.
Proof. apply SinkPick.nmem. vm_compute. reflexivity. Qed.
(* the cells flg_at reads start at 0 *)
Lemma zeros : forall l bv pv, In (Mint32, 140, ObjCreate.SC (Vint Int.zero)) (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv))
  /\ In (Mint32, 176, ObjCreate.SC (Vint Int.zero)) (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv)) /\ In (Mint32, 228, ObjCreate.SC (Vint Int.zero)) (ObjCopy.cpa_facts (ObjOrigin.origin_facts l bv pv)).
Proof. intros l bv pv. refine (conj _ (conj _ _)); apply SpawnRow.alloc_y; vm_compute; reflexivity. Qed.

Section W.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).

(* ---- 3. one spawner ---- *)
Section SLOT.
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (ls : list nat) (hd : val).
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation Sd := (SinkPick.pick HS).
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation cl m a := (Mem.load Mint32 m pool (oo + a)).
Definition YH (m : mem) : Prop := exists f, Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle f) /\ ObjWorld.low_ok HS f = true.
Definition FL (m : mem) : Prop := exists f, cl m 140 = Some (Vint f) /\ Int.and f (ObjWorld.msk HS) = Int.zero.
Definition IST (i : nat) (m : mem) : Prop := DW m /\ FL m /\ YH m.
Definition same (m m' : mem) : Prop := forall ch a, a = 140 \/ a = 164 -> size_chunk ch = 4 -> Mem.load ch m' pool (oo + a) = Mem.load ch m pool (oo + a).
Lemma ist_s : forall i m m', DW m' -> same m m' -> IST i m -> IST i m'.
Proof.
  intros i m m' D S (_ & (f & L & B) & (y & Ly & By)). split; [ exact D | split; [ exists f; split; [ rewrite (S Mint32 140 (or_introl eq_refl) eq_refl); exact L | exact B ]
    | exists y; split; [ rewrite (S Mfloat32 164 (or_intror eq_refl) eq_refl); exact Ly | exact By ] ] ].
Qed.
Lemma same_pf : forall m m', DW m -> BhvStep.PfrN lp pool oo bcc m m' -> same m m'.
Proof.
  intros m m' D (U & _) ch a Ia Sz. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
  - destruct D as (nb & L & _ & g & HG & HR). exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ (proj1 HG) Hp) (Mem.unchanged_on_nextblock _ _ _ (proj1 (proj2 HR)))).
  - intros i Hi. rewrite Sz in Hi. split; [ intros E; exact (SinkTurn.Nbp lp pool bcc Hp Hcc (eq_sym E)) | ]. intros (_ & R). unfold ObjWorld.O_CMD, ObjWorld.O_STK in R. lia.
Qed.
Lemma pf_of : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof.
  intros m m' H. eapply BhvStep.pfk_n; [ exact (SinkTurn.Npg lp bco pool Hco Hp) | exact (SinkTurn.Nbp lp pool bcc Hp Hcc) | exact (SinkTurn.Nbg lp bco bcc Hco Hcc) | exact H ].
Qed.
Notation pfr := (SinkTurn.dw_pfr lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd).
Lemma istx_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> IST i m -> IST i m'.
Proof. intros i m m' R I. exact (ist_s i m m' (pfr m m' R (proj1 I)) (same_pf m m' (proj1 I) R) I). Qed.
Lemma ist_pf : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Proof. intros i m m' H. exact (istx_pf i m m' (pf_of m m' H)). Qed.
Notation facts := (SinkPick.pick_facts HS hs_sink).
Lemma f_pw : SinkSwap.SF.plain HS. Proof. exact (proj1 facts). Qed.
Lemma f_pd : SinkSwap.SF.plain Sd. Proof. exact (proj1 (proj2 facts)). Qed.
Lemma f_lw : In HS ObjWorld.live_bhvs. Proof. exact (proj1 (proj2 (proj2 facts))). Qed.
Lemma f_ld : In Sd ObjWorld.live_bhvs. Proof. exact (proj1 (proj2 (proj2 (proj2 facts)))). Qed.
Lemma f_12 : In HS ObjCensus.live12 <-> In Sd ObjCensus.live12. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 facts))))). Qed.
Lemma f_pb : In HS ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))). Qed.
Lemma f_nk : ~ In Sd ObjWorld.sink_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts))))))). Qed.
Lemma f_nf : ~ In Sd ObjWorld.flg_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))))). Qed.
Lemma f_st : exists s, s = sd /\ In s vm_tab. Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))))). Qed.
Lemma w1 : In 1 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma sym_b : forall s, (match (prog_defmap (Ctypes.program_of_program behavior_data.prog)) ! s with Some _ => true | None => false end) = true -> exists b, Genv.find_symbol G s = Some b.
Proof using H12. intros s E. exact (BuddyFit.sym_ex lp behavior_data.prog s (linked12_LO_behavior_data lp H12) E). Qed.
Lemma sd_ex : exists b, Genv.find_symbol G Sd = Some b.
Proof using H12. exact (BuddyFit.sym_ex lp behavior_data.prog Sd (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)). Qed.
(* SinkTurn's section closed at the spawner and its stand-in *)
Notation AT X := (X lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 HS Sd f_st sd_ex f_pw f_pd f_lw f_ld f_12 f_pb f_nk f_nf ls hd pick_b).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Notation JS nb := (NativeSpawn.JS lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS).
Lemma dw_js : forall m st, DW m -> BhvStep.vmc G bcc pool oo m st -> exists nb, JS nb st m.
Proof using All. intros m st (nb & L & C & g & HG & R1 & R2 & R3) V. exists nb. exact (conj L (conj C (conj V (ex_intro _ g (conj HG (conj R1 (conj R2 R3))))))). Qed.
Lemma js_dw : forall nb m st, JS nb st m -> DW m /\ BhvStep.vmc G bcc pool oo m st.
Proof using All. intros nb m st (L & C & V & g & HG & R1 & R2 & R3). split; [ exists nb; exact (conj L (conj C (ex_intro _ g (conj HG (conj R1 (conj R2 R3)))))) | exact V ]. Qed.
Lemma sine : forall m, DW m -> SurfXf.sine_ok G m.
Proof using All.
  intros m D. destruct (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D) as (nb & g & _ & _ & ((_ & Ph & _) & _) & HR & Va).
  pose proof (BuddyFit.sine_tab G g (FfWorld.lvl_w_tabs _ _ (BuddyFit.phi_lvl lp bm g Ph))) as Sg.
  intros b Sb. destruct (Sg b Sb) as (V & L & Z0 & Z1 & SC).
  assert (E : forall ch z, Mem.load ch m b z = Mem.load ch g b z) by exact (SinkTurn.ld_gm lp pool bcc k0 Hp Hcc g m nb _ b HR Va Sb eq_refl eq_refl).
  split; [ exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ (proj1 (proj2 HR)))) | split; [ intros z v; rewrite E; apply L | rewrite !E; split; [ exact Z0 | split; [ exact Z1 | ] ] ] ].
  intros i f1 f2 Hi L1 L2. rewrite E in L1, L2. exact (SC i f1 f2 Hi L1 L2).
Qed.

(* one spawn_object_relative of the spawner's native *)
Lemma kid_step : forall c bsc st m p px py pz mdl t m' vr, In c [KID; TRG] -> Genv.find_symbol G c = Some bsc -> In st vm_tab ->
  (c = KID -> px = Int.repr 0 /\ py = Int.repr 50 /\ pz = Int.repr 0) ->
  (IST 0 m /\ BhvStep.vmc G bcc pool oo m st) ->
  eval_funcall function_entry2 G m (Ctypes.Internal object_helpers.f_spawn_object_relative)
    [Vint p; Vint px; Vint py; Vint pz; Vptr pool (Ptrofs.repr oo); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
  IST 0 m' /\ BhvStep.vmc G bcc pool oo m' st.
Proof using All.
  intros c bsc st m p px py pz mdl t m' vr Ic Sc Ist HK ((D & F & Y) & V) H. destruct (dw_js m st D V) as (nb & J).
  destruct (kid_cls c Ic) as (Tc & Cl & Bc & Qc).
  assert (Es : exists b, Genv.find_symbol G (stand c) = Some b).
  { destruct Ic as [<- | [<- | []]]; [ exact (BuddyFit.sym_ex lp behavior_data.prog behavior_data._bhvOrangeNumber (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)) | exists bsc; exact Sc ]. }
  assert (Hoc : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  assert (Scr : BhvStep.scr_b lp bsc) by (destruct Tc as (s & Es' & It); exists c; split; [ apply (in_map v_s) in It; rewrite Es' in It; exact It | exact Sc ]).
  assert (PS : forall ts ms vs, eval_funcall function_entry2 G m (Ctypes.Internal object_helpers.f_spawn_object) [Vptr pool (Ptrofs.repr oo); Vint mdl; Vptr bsc Ptrofs.zero] ts ms vs ->
    exists k, vs = ObjWorld.slot_v pool k /\ 0 <= k < ObjWorld.NSLOT /\ k <> k0
      /\ (forall bpg, Genv.find_symbol G area._gObjParentGraphNode = Some bpg -> ObjCreate.facts ms pool (k * ObjWorld.OSZ) (ObjWorld.slot_v pool k)
           (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list W0) (Vptr bsc Ptrofs.zero) (ObjWorld.slot_v pool k0))))
      /\ (forall ch d, 104 <= d -> d + size_chunk ch <= ObjWorld.OSZ -> Mem.load ch ms pool (oo + d) = Mem.load ch m pool (oo + d))
      /\ (forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
      /\ Ple (Mem.nextblock m) (Mem.nextblock ms)
      /\ forall m', SurfXf.fr (SpawnerRun.chr pool (k * ObjWorld.OSZ)) ms m' -> SpawnerRun.NIA lp m m' -> ObjWorld.sink_at G pool m' k -> ObjWorld.flg_at G pool m' k -> JS nb st m').
  { clear H HK. intros ts ms vs Ev. pose proof (SinkTurn.xs_r lp bm pool k0 Hp Hk0 ls hd) as Xr.
    assert (Bw : 0 <= ObjMake.bhv_list W0 < 13 /\ ObjMake.bhv_list W0 <> 4 /\ ObjMake.bhv_list W0 <> 5 /\ ObjMake.bhv_list W0 <> 10)
      by (assert (E6 : ObjMake.bhv_list W0 = 6) by (vm_compute; reflexivity); rewrite E6; lia).
    assert (Gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b)
      by (intros x b Hx Hs; exact (NvTab.gsv_safe lp SafeB Hsyms x b (NvTab.gsv_ptr x (SpawnBodies.sb_gs_sub x Hx)) Hs)).
    pose proof (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)) as Ss.
    pose proof (ObjStep.xn_spawn lp bm bc oc0 SafeB _ (ObjStep.xr_spawn lp bm bc oc0 SafeB ls) pool hd k0 Hp Hk0) as Xp.
    assert (Xc : forall g la0 rs, XS g -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la0 -> ObjWorld.rings g pool la0 = Some rs -> In k0 (concat rs))
      by (intros g la0 rs X Sl R; exact (proj1 (Xr g la0 rs X Sl R))).
    pose proof (SinkTurn.xs_st lp bm bc oc0 SafeB pool k0 Hp ls hd) as Xt.
    pose proof (kid_w c Ic) as Kw.
    assert (Tt : exists s, s = st /\ In s vm_tab) by (exists st; exact (conj eq_refl Ist)).
    assert (Hv : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oo + ObjWorld.O_CMD <= o < oo + ObjWorld.O_CMD + 40) g g1 -> BhvStep.Vo lp pool oo g sd -> BhvStep.Vo lp pool oo g1 sd)
      by (intros g g1 U HV; exact (PostKeep.vo_un lp pool oo g g1 sd (Nat.le_0_l _) U HV)).
    assert (Hn : forall g, XS g -> StepFree.nr9 G g) by (intros g X; exact (proj1 (proj2 X))).
    pose proof (KidPin.pin_step lp H12 bm Hbm bc oc0 SafeB Hbc Ss Gs bco pool bcc k0 Hco Hp Hcc Hk0 sd nb XS st Tt Xp Xc Hv Hn Xt sd_12
      c (stand c) W0 bsc Tc Sc Kw Bw Es Cl Bc Qc m mdl ts ms vs J Ev) as Z1. exact Z1. }
  destruct (SpawnerRun.rel_run lp H12 bco pool oo Hco Hoc m p px py pz mdl bsc t m' vr (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D) Scr) as (k & ms & ts & Ev & Hk & (Fk & Nk) & YK).
  { intros ts ms vs Ev. destruct (PS _ _ _ Ev) as (k & E & Hk & _ & _ & _ & Va & Nx & _). exists k. exact (conj E (conj Hk (conj (Va _ _ Hp) Nx))). }
  { intros b Sb. exact (SinkTurn.ne lp _ _ _ _ Sb Hp eq_refl). }
  { exact H. }
  destruct (PS _ _ _ Ev) as (k1 & E1 & Hk1 & Nk0 & Fc & Ow & Va & Nx & Js).
  assert (Ek : k = k1).
  { apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E1. unfold ObjWorld.slot_v, ObjWorld.OSZ, ObjWorld.NSLOT in *.
    rewrite !Ptrofs.unsigned_repr in E1 by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
  subst k1. clear E1 Hk1.
  assert (Kc : k * ObjWorld.OSZ + 608 <= oo \/ oo + 608 <= k * ObjWorld.OSZ) by (unfold ObjWorld.OSZ; lia).
  assert (Fk' : SurfXf.fr (SpawnerRun.chr pool (k * ObjWorld.OSZ)) ms m').
  { apply SurfVerts.fr_new. eapply SurfXf.fr_impl; [ | exact Fk ]. intros b z _ [N | N]; [ right; exact N | left; exact N ]. }
  assert (Own : forall ch d v, 104 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m pool (oo + d) = Some v -> Mem.load ch m' pool (oo + d) = Some v).
  { intros ch d v D1 D2 L. rewrite <- (Ow ch d D1 D2) in L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fk' L). intros i Hi (_ & R). lia. }
  destruct UnloadRows.dm_bpg as (gd & Hdm). destruct (linkorder_resolves_symbol lp spawn_object.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb). pose proof (Fc bpg Hb) as Fa. clear Fc.
  destruct (zeros (ObjMake.bhv_list W0) (Vptr bsc Ptrofs.zero) (ObjWorld.slot_v pool k0)) as (Z1 & Z2 & Z3). apply Fa in Z1, Z2, Z3. cbn [ObjCreate.ival] in Z1, Z2, Z3.
  pose proof (Fa _ _ _ (proj1 (SpawnRow.sc_cells _ _ _))) as Lc. cbn [ObjCreate.ival] in Lc.
  pose proof (FreshFlt.f_spawn lp H12 pool Hp _ _ _ _ _ Ev k Hk eq_refl) as Gb.
  assert (Gz : forall d, 136 <= d <= 452 -> Mem.load Mint32 ms pool (k * ObjWorld.OSZ + d) = Some (Vint Int.zero) -> Mem.load Mfloat32 ms pool (k * ObjWorld.OSZ + d) = Some (Vsingle Float32.zero)).
  { intros d Hd L. apply FreshFlt.gb_zero; [ | exact L ]. destruct Gb as (Vb & B). split; [ exact Vb | intros o Ho; apply B; lia ]. }
  apply Gz in Z2; [ | lia ]. apply Gz in Z3; [ | lia ].
  (* the child's pins hold after spawn_object and after the caller's stores *)
  assert (Pins : forall mx, SurfXf.fr (SpawnerRun.chr pool (k * ObjWorld.OSZ)) ms mx -> (c = KID -> exists y, Mem.load Mfloat32 mx pool (k * ObjWorld.OSZ + 164) = Some (Vsingle y) /\ ObjWorld.low_ok KID y = true) ->
    ObjWorld.sink_at G pool mx k /\ ObjWorld.flg_at G pool mx k).
  { intros mx Fx Yx.
    assert (Kx : forall ch d v, d + size_chunk ch <= 160 \/ (172 <= d /\ d + size_chunk ch <= 312) \/ (396 <= d /\ d + size_chunk ch <= 540) -> Mem.load ch ms pool (k * ObjWorld.OSZ + d) = Some v -> Mem.load ch mx pool (k * ObjWorld.OSZ + d) = Some v).
    { intros ch d v Hd L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fx L). intros i Hi (_ & R). lia. }
    assert (Rx : forall s, ObjWorld.runs G pool mx k s = true -> s = c).
    { intros s R. destruct (Pos.eq_dec s c) as [E | N]; [ exact E | exfalso ].
      rewrite (SpawnOw.runs_child G pool mx k c bsc s Sc (Kx Mint32 ObjWorld.O_CMD _ ltac:(right; right; unfold ObjWorld.O_CMD; cbn [size_chunk]; lia) Lc) N) in R. discriminate R. }
    destruct kid_ne as (N1 & N2 & N3 & N4). destruct trg_out as (T1 & T2).
    split; [ split | ].
    - intros s Hs _ R. pose proof (Rx s R) as Esc. clear R Rx Kx. subst s. destruct Ic as [E | [E | []]]; [ | rewrite <- E in Hs; destruct (T1 Hs) ].
      rewrite <- E. exact (Yx (eq_sym E)).
    - intros R. exfalso. apply Rx in R. destruct Ic as [E | [E | []]]; [ exact (N2 (eq_trans E (eq_sym R))) | exact (N3 (eq_trans E (eq_sym R))) ].
    - intros s Hs R. clear R Hs. split.
      + exists Int.zero. split; [ exact (Kx Mint32 140 _ ltac:(cbn [size_chunk]; lia) Z1) | apply Int.and_zero_l ].
      + intros _. split; exists Float32.zero; (split; [ apply Kx; [ cbn [size_chunk]; lia | assumption ] | reflexivity ]). }
  destruct Y as (y & Ly & By).
  assert (Lys : Mem.load Mfloat32 ms pool (k * ObjWorld.OSZ + 164) = Some (Vsingle y)).
  { pose proof (linked12_LO_object_helpers lp H12) as LO.
    refine (SpawnerRun.so_y G (LidReal.Hcs lp H12) pool oo (k * ObjWorld.OSZ) Hoc ltac:(unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia) Kc
      (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_cp) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_ca) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_soo) (LidReal.is_fn_of lp _ _ _ LO ObjChild.dm_cpa) _ _ _ _ _ _ Ev _).
    rewrite (Ow Mfloat32 164 ltac:(lia) ltac:(cbn [size_chunk]; unfold ObjWorld.OSZ; lia)). exact Ly. }
  assert (Js1 : JS nb st ms).
  { destruct (Pins ms (SurfXf.fr_refl _ _)) as (P1 & P2); [ intros _; exists y; split; [ exact Lys | exact (ChildLow.low_sub y KID By) ] | ].
    exact (Js ms (SurfXf.fr_refl _ _) (SpawnerRun.nia_so lp H12 bco pool oo Hco _ _ _ _ _ _ (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D) Scr Ev) P1 P2). }
  destruct (Pins m' Fk') as (P1 & P2).
  { intros Ek. destruct (HK Ek) as (-> & -> & ->). refine (YK y KID (sine ms (proj1 (js_dw _ _ _ Js1))) By (proj1 kid_ne) _ _ _ Lys); rewrite WpKit.sext_small by lia.
    - exact (SurfFloat.int_fb 0 ltac:(lia)).
    - destruct (SurfFloat.int_fb 50 ltac:(lia)) as (F1 & B1). split; [ exact F1 | ]. apply (Rle_trans _ _ _ B1). apply IZR_le. change (Z.abs 50) with 50. lia.
    - exact (SurfFloat.int_fb 0 ltac:(lia)). }
  destruct (js_dw _ _ _ (Js m' Fk' Nk P1 P2)) as (D' & V'). split; [ | exact V' ]. split; [ exact D' | split ].
  - destruct F as (f & L & B). exists f. split; [ apply Own; [ lia | cbn [size_chunk]; lia | exact L ] | exact B ].
  - exists y. split; [ apply Own; [ lia | cbn [size_chunk]; lia | exact Ly ] | exact By ].
Qed.
Notation V := (BhvStep.vmc G bcc pool oo).
Notation QN := (fun st : vst => v_s st = HS).
Notation INV := (fun (st : vst) (m : mem) => IST (v_i st) m).
Notation tk := (wrd vm_tab).
Lemma vm_f : forall m m1 st, In st vm_tab -> Mem.store Mint16signed m pool (oo + 116) (Vint Int.zero) = Some m1 -> V m st -> V m1 st.
Proof using All.
  intros m m1 st It S ((b & Sb & Lc) & Li & Lk).
  split; [ exists b; split; [ exact Sb | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (SinkTurn.Nbp lp pool bcc Hp Hcc)); exact Lc ] | split ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; unfold ObjWorld.O_SIDX; cbn [size_chunk]; lia). exact Li.
  - intros n f E. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite E; discriminate)) as Ln.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; unfold ObjWorld.O_STK, BhvStep.OW.O_STK; cbn [size_chunk]; lia). exact (Lk n f E).
Qed.
Lemma k_nat : BhvStep.native_keep lp pool oo bcc INV QN.
Proof using All.
  intros m st w fid bfn fd t m1 vr I Vm It Q Hw Ho Ha Hfs Hff Hev.
  pose proof (proj1 (proj2 (tk st w tab_ok It Q Hw)) Ho fid Ptrofs.zero Ha) as Ef. subst fid.
  pose proof (ObjPhase.fun_of lp obj_behaviors.prog SLP _ (linked12_LO_obj_behaviors lp H12) dm_slp bfn fd Hfs Hff) as Ed. subst fd.
  destruct (sym_b KID ltac:(vm_compute; reflexivity)) as (b1 & S1). destruct (sym_b TRG ltac:(vm_compute; reflexivity)) as (bt & St).
  assert (Hoc : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  assert (R : IST 0 m1 /\ V m1 st).
  { refine (SpawnerRun.loop_run G (LidReal.Hcs lp H12) bco pool oo Hco Hoc (BuddyCalls.rad_real lp H12) (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CoinRun.dm_rel)
      (fun mx => IST 0 mx /\ V mx st) b1 bt S1 St _ _ _ _ m t m1 vr (conj I Vm) Hev).
    - intros mx ((D & _) & _). exact (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd mx D).
    - intros mx p mdl tx my vx Ix Ex. exact (kid_step KID b1 st mx p _ _ _ mdl tx my vx (or_introl eq_refl) S1 It (fun _ => conj eq_refl (conj eq_refl eq_refl)) Ix Ex).
    - intros mx p px py pz mdl tx my vx Ix Ex. refine (kid_step TRG bt st mx p _ _ _ mdl tx my vx (or_intror (or_introl eq_refl)) St It _ Ix Ex).
      intros E. destruct (proj2 (proj2 (proj2 kid_ne)) (eq_sym E)).
    - intros mx my (Ix & Vx) Sx. split; [ | exact (vm_f mx my st It Sx Vx) ]. refine (ist_s 0 mx my (AT SinkTurn.dw_deact mx my (proj1 Ix) Sx) _ Ix).
      intros ch a Da Sz. apply (Mem.load_store_other _ _ _ _ _ _ Sx). right. right. cbn [size_chunk]. lia. }
  destruct R as (I1 & V1). split; [ | exact V1 ]. intros l st' _ _. exact I1.
Qed.
Lemma k_ori : BhvStep.ori_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. pose proof I as (D & (f & Lf & Bf) & (y & Ly & By)).
  destruct (proj2 (proj2 (tk st w tab_ok It Q Hw)) Ho) as (E2 & Eu).
  assert (D1 : DW m1) by (rewrite E2 in S; refine (AT SinkTurn.dw_win m Mint32 1 _ m1 D w1 _ _ S); [ cbn [size_chunk]; lia | exact Logic.I ]).
  rewrite E2 in L, S. replace (oo + 136 + 4 * 1) with (oo + 140) in L, S by lia. rewrite Lf in L. injection L as <-.
  split; [ exact D1 | split ].
  - exists (Int.or f (BhvStep.u16_of w)). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (ObjFlags.flg_or _ _ _ Bf Eu) ].
  - exists y. split; [ | exact By ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; cbn [size_chunk]; lia). exact Ly.
Qed.
Lemma k_begin : BhvStep.begin_ok lp pool oo INV QN.
Proof using All. intros m st w I It Q Hw Ho. exact (AT SinkTurn.dw_begin m st w (proj1 I) It Q Hw Ho). Qed.
Notation Hoc := (SplashRun.Hoc k0 Hk0).
Notation Npg := (SinkTurn.Npg lp bco pool Hco Hp).
Notation Nbp := (SinkTurn.Nbp lp pool bcc Hp Hcc).
Notation Nbg := (SinkTurn.Nbg lp bco bcc Hco Hcc).
Lemma h_scr : forall (s : vst) m, INV s m -> ObjWorld.scr_ok G m /\ ObjWorld.cmdtab_ok G m.
Proof using All. intros s m I. destruct (AT SinkTurn.dw_bw m (proj1 I)) as [A B _ _ _]. exact (conj A B). Qed.
Lemma h_cur : forall (s : vst) m, INV s m -> BhvStep.cur bco pool oo m.
Proof using All. intros s m I. exact (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m (proj1 I)). Qed.
Lemma h_fr : forall (s : vst) m m', INV s m -> BhvStep.PfkN lp pool oo bcc m m' -> INV s m'.
Proof using All. intros s m m' I H. exact (ist_pf _ m m' H I). Qed.
Lemma h_succ : forall st l st' m, In st vm_tab -> QN st -> succs st = Some l -> In st' l -> BhvStep.ncn st -> INV st m -> INV st' m.
Proof using All. intros st l st' m _ _ _ _ _ I. exact I. Qed.
Lemma h_out : forall st w l st' m, In st vm_tab -> QN st -> word_at (v_s st) (v_i st) = Some w -> In (Z.shiftr w 24) BhvStep.brk_ops ->
  succs st = Some l -> In st' l -> BhvStep.ncn0 st -> INV st m -> INV st' m.
Proof using All. intros st w l st' m _ _ _ _ _ _ _ I. exact I. Qed.
Notation row op := (BhvStep.cmd_row_op lp pool oo bcc INV INV QN op).
(* applied to their arguments: comparing the two statements whole unfolds vm_tab and never ends *)
Notation e_succ := (fun s l s' m A B C D E I0 => h_succ s l s' m A B C D E I0).
Notation e_out := (fun s w l s' m A B C D E F I0 => h_out s w l s' m A B C D E F I0).
Lemma ctl89 : In 8 BhvStep.ctl_ops /\ In 9 BhvStep.ctl_ops.
Proof using. split; unfold BhvStep.ctl_ops; cbn [In]; auto 12. Qed.
Lemma rows : forall op, row op.
Proof using All.
  intros op m st w id hb fd t m' vr Hst HQ HV HI Hw Ho. pose proof (proj1 (tk st w tab_ok Hst HQ Hw)) as I. cbv zeta in I. rewrite Ho in I.
  assert (R : row op); [ | exact (R m st w id hb fd t m' vr Hst HQ HV HI Hw Ho) ].
  cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | []]]]]].
  - pose proof (BhvStep.row_begin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_cur h_fr e_succ k_begin) as Z1. exact Z1.
  - pose proof (BhvStep.ctl_rows lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg (SlotUpd.scr_pool lp pool Hp) bco Npg INV INV QN h_scr h_cur h_fr e_succ e_out) as Z1. exact (Z1 8 (proj1 ctl89)).
  - pose proof (BhvStep.ctl_rows lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg (SlotUpd.scr_pool lp pool Hp) bco Npg INV INV QN h_scr h_cur h_fr e_succ e_out) as Z1. exact (Z1 9 (proj2 ctl89)).
  - pose proof (BhvStep.row_call_native lp H12 bco pool oo Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_fr k_nat) as Z1. exact Z1.
  - pose proof (BhvStep.row_or_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_cur h_fr e_succ k_ori) as Z1. exact Z1.
Qed.
Lemma tab_s : forall st l st', In st vm_tab -> v_s st = HS -> succs st = Some l -> In st' l -> v_s st' = HS.
Proof. intros st l st' I E S Ix. exact (suc vm_tab st l st' tab_ok I E S Ix). Qed.

Theorem spawner_run : forall m0 m' st, NonTerWalk.cou lp m0 m' -> An m0 -> In st vm_tab -> v_s st = HS -> BhvStep.Vo lp pool oo m0 st -> BhvStep.cur bco pool oo m0 ->
  XS m0 -> FL m0 -> YH m0 -> An m' /\ ObjStep.XR lp bm ls hd pool k0 m'.
Proof using All.
  intros m0 m' st C HP It E V0 Lc X (f & Lf & Bf) (y & Ly & By).
  refine (AT SinkTurn.sink_run IST IST ist_pf istx_pf (fun i m I => proj1 I) _ tab_s rows m0 m' st C HP It E V0 Lc X _).
  - intros i m (D & Fl & Y). split; [ exact D | split; [ intros _; exact Y | split; [ intros N; discriminate N | split; [ intros Q; exfalso; revert Q; apply novel | exact Fl ] ] ] ].
  - intros m R _ D. split; [ exact D | split ]; [ exists f; split; [ | exact Bf ]; apply (SurfXf.fr_keep _ _ _ _ _ _ _ R Lf) | exists y; split; [ | exact By ]; apply (SurfXf.fr_keep _ _ _ _ _ _ _ R Ly) ];
      cbn [size_chunk]; intros i Hi (_ & Z); lia.
Qed.
End SLOT.

(* ---- 4. the row ---- *)
Theorem spawner_turn_nt : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k HS -> NonTerWalk.cou lp m m' -> An m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros pool la Hp Hl L k m m' HL (HP & H5) ((rs & R & Ik) & Run & _ & Gc) C.
  assert (HLn : (L < ObjWorld.NLIST)%nat). { unfold ObjLists.nt_rings in HL. cbn [In] in HL. unfold ObjWorld.NLIST. lia. }
  pose proof (ObjLoop.ring_k m pool la rs L k R HLn Ik) as Hk.
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurrentObject (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bco & Hco).
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) as Ow. pose proof Ow as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  assert (Ic : In k (concat rs)) by (apply in_concat; exists (nth L rs []); split; [ destruct (nth_in_or_default L rs []) as [Hn | E]; [ exact Hn | rewrite E in Ik; destruct Ik ] | exact Ik ]).
  destruct (BhvStep.vm_ok_Vo lp pool (k * ObjWorld.OSZ) m k eq_refl (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic)) as (st & It & V).
  assert (E : v_s st = HS) by exact (proj1 (ObjStep.runs_Vo lp pool k m st HS V) Run).
  destruct (proj1 (ObjWorld.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ W) k Ic) as (_ & _ & _ & _ & (Y & _)). specialize (Y HS hs_sink ltac:(discriminate) Run).
  destruct (ObjWorld.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ W k Ic HS hs_flg Run) as ((f & Lf & Bf) & _).
  assert (In1 : ObjLoop.in_ring_l G bm [L] m (ObjLoop.head_v la L) (ObjWorld.slot_v pool k)) by exact (TurnRow.inr_of lp bm pool la Hp Hl [L] m L k rs Ow R HLn (or_introl eq_refl) Ik).
  assert (S1m : HoldFrame.S1 lp pool la m).
  { destruct H5 as (Hh & _). unfold NonTerWalk.si in Hh. destruct (Nat.eqb L 10 || Nat.eqb L 0); exact (proj2 (proj2 Hh)). }
  destruct (spawner_run pool la bco bcc Hp Hl Hco Hcc k [L] (ObjLoop.head_v la L) Hk m m' st C HP It E V) as (HP' & X').
  - unfold LidHold.gl in Gc. change NonTerWalk.BS._gCurrentObject with behavior_script._gCurrentObject in Gc. rewrite Hco, LidHold.CM.load_eq in Gc. exact Gc.
  - split; [ exact In1 | split; [ exact (HoldFrame.s1_nr9 lp pool la Hp Hl m S1m) | intros Q; discriminate Q ] ].
  - exists f. split; [ exact Lf | exact Bf ].
  - exact Y.
  - split; [ exact HP' | ]. destruct (TurnRow.of_inr lp bm pool la Hp Hl [L] m' _ _ ltac:(intros j [<- | []]; exact HLn) X') as (L1 & rs' & k1 & R' & _ & [<- | []] & _ & Ik' & Ev).
    exists rs'. split; [ exact R' | ]. assert (Ek : k = k1); [ | rewrite Ek; exact Ik' ].
    pose proof (ObjLoop.ring_k m' pool la rs' L k1 R' HLn Ik') as Hk1.
    apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ev. unfold ObjWorld.slot_v, ObjWorld.OSZ, ObjWorld.NSLOT in *.
    rewrite !Ptrofs.unsigned_repr in Ev by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.
End W.
