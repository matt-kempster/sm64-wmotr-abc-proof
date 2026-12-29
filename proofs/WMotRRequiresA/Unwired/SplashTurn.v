(* SplashTurn.v -- TurnRow.turn_nt at bhvWaterSplash: the whole update of a water splash.                                       *)
(* SinkTurn runs the update; here is what its native and commands do to the pinned cells.  Up to its first native (word 6) a    *)
(* splash may not be at -11000 yet, and then its timer is 0; every word that can end the frame comes later.                     *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjFamily ObjPhase ObjLoop ObjLists BhvStep ClearKeep FpuFloor SurfXf HoldFrame NonTerWalk TurnRow BuddyFit PollKeep ObjCensus SlotUpd FieldWinCensus.
From SM64.Proofs.WMotRRequiresA Require SinkSwap SinkPick SplashRun SinkTurn.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation WS := ObjWorld.WSPL.
Notation SDP := behavior_actions._bhv_water_splash_spawn_droplets.

(* ---- 1. the script, word by word ---- *)
Definition wops : list Z := [0; 1; 5; 6; 12; 15; 16; 17; 29; 33; 51].
Definition chk (msk : int) (st : vst) : bool :=
  match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) WS && (negb (Nat.leb (v_i st) 5) || Nat.leb (v_i x) 6)) l | None => true end
  && match word_at WS (v_i st) with
     | Some w => let op := Z.shiftr w 24 in
         existsb (Z.eqb op) wops && (negb (existsb (Z.eqb op) BhvStep.brk_ops) || Nat.ltb 6 (v_i st)) && (negb (Nat.eqb (v_i st) 6) || (op =? 12))
         && (negb (op =? 12) || match nth_error (words WS) (v_i st + 1) with Some (Init_addrof f _) => Pos.eqb f SDP | _ => false end)
         && (negb ((op =? 15) || (op =? 16)) || (byte2 w =? 26))
         && (negb (op =? 17) || ((byte2 w =? 1) && Int.eq (Int.and (BhvStep.u16_of w) msk) Int.zero)) && (negb (op =? 51) || (byte2 w =? 22))
     | None => true end.
Definition all_chk (tab : list vst) : bool := forallb (fun st => negb (Pos.eqb (v_s st) WS) || chk (ObjWorld.msk WS) st) tab.
Lemma tab_ok : all_chk vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma chk_at : forall tab st, all_chk tab = true -> In st tab -> v_s st = WS -> chk (ObjWorld.msk WS) st = true.
Proof. intros tab st A I E. pose proof (proj1 (forallb_forall _ _) A st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma suc : forall tab st l x, all_chk tab = true -> In st tab -> v_s st = WS -> succs st = Some l -> In x l -> v_s x = WS /\ ((v_i st <= 5)%nat -> (v_i x <= 6)%nat).
Proof.
  intros tab st l x A I E S Ix. pose proof (chk_at tab st A I E) as Q. unfold chk in Q. rewrite S in Q. apply andb_prop in Q as (Q & _).
  apply (proj1 (forallb_forall _ _)) with (x := x) in Q; [ | exact Ix ]. apply andb_prop in Q as (Q1 & Q2). split; [ exact (proj1 (Pos.eqb_eq _ _) Q1) | ].
  intros L. apply Nat.leb_le in L. rewrite L in Q2. apply Nat.leb_le. exact Q2.
Qed.
Lemma wrd : forall tab st w, all_chk tab = true -> In st tab -> v_s st = WS -> word_at (v_s st) (v_i st) = Some w -> let op := Z.shiftr w 24 in
  In op wops /\ (In op BhvStep.brk_ops -> (6 < v_i st)%nat) /\ (v_i st = 6%nat -> op = 12)
  /\ (op = 12 -> forall f o, nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof f o) -> f = SDP)
  /\ (op = 15 \/ op = 16 -> byte2 w = 26) /\ (op = 17 -> byte2 w = 1 /\ Int.and (BhvStep.u16_of w) (ObjWorld.msk WS) = Int.zero) /\ (op = 51 -> byte2 w = 22).
Proof.
  intros tab st w A I E W op. pose proof (chk_at tab st A I E) as Q. rewrite E in *. unfold chk in Q. rewrite W in Q. fold op in Q. cbv zeta in Q.
  apply andb_prop in Q as (_ & Q). apply andb_prop in Q as (Q & Q7). apply andb_prop in Q as (Q & Q6). apply andb_prop in Q as (Q & Q5). apply andb_prop in Q as (Q & Q4).
  apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & Q2).
  assert (T : forall b c : bool, negb b || c = true -> b = true -> c = true) by (intros [|] c H1 H2; [ exact H1 | discriminate H2 ]).
  split; [ apply existsb_exists in Q1 as (x & Ix & Ex); apply Z.eqb_eq in Ex; subst x; exact Ix | ].
  split; [ intros H; apply Nat.ltb_lt; apply (T _ _ Q2); apply existsb_exists; exists op; split; [ exact H | apply Z.eqb_refl ] | ].
  split; [ intros H; apply Z.eqb_eq; apply (T _ _ Q3); apply Nat.eqb_eq; exact H | ].
  split; [ intros H f o N; apply Z.eqb_eq in H; pose proof (T _ _ Q4 H) as R; rewrite N in R; exact (proj1 (Pos.eqb_eq _ _) R) | ].
  split; [ intros H; apply Z.eqb_eq; apply (T _ _ Q5); apply orb_true_iff; destruct H as [H | H]; [ left | right ]; apply Z.eqb_eq; exact H | ].
  split; [ intros H; apply Z.eqb_eq in H; pose proof (T _ _ Q6 H) as R; apply andb_prop in R as (R1 & R2); split; [ apply Z.eqb_eq; exact R1 | exact (Int.same_if_eq _ _ R2) ] | ].
  intros H. apply Z.eqb_eq. apply (T _ _ Q7). apply Z.eqb_eq. exact H.
Qed.
Lemma bnd_ok : forallb (fun st => negb (Pos.eqb (v_s st) WS) || Nat.ltb (v_i st) 19) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bnd : forall tab st, forallb (fun st => negb (Pos.eqb (v_s st) WS) || Nat.ltb (v_i st) 19) tab = true -> In st tab -> v_s st = WS -> (v_i st < 19)%nat.
Proof. intros tab st A I E. pose proof (proj1 (forallb_forall _ _) A st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. apply Nat.ltb_lt. exact Q. Qed.
Lemma pick_b : exists w, word_at (SinkPick.pick WS) 0 = Some w /\ Z.shiftr w 24 = 0.
Proof. eexists. split; [ vm_compute; reflexivity | reflexivity ]. Qed.
Lemma dm_sdp : (prog_defmap (program_of_program behavior_actions.prog)) ! SDP = Some (Gfun (Internal SplashRun.SPR)).
Proof. vm_compute. reflexivity. Qed.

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

(* ---- 2. one splash ---- *)
Section SLOT.
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (ls : list nat) (hd : val).
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation Sd := (SinkPick.pick WS).
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation cl m a := (Mem.load Mint32 m pool (oo + a)).
Definition YL (m : mem) : Prop := Mem.load Mfloat32 m pool (oo + 164) = Some SplashRun.Y11.
Definition FL (m : mem) : Prop := exists f, cl m 140 = Some (Vint f) /\ Int.and f (ObjWorld.msk WS) = Int.zero.
Definition IST (i : nat) (m : mem) : Prop := DW m /\ FL m /\ (YL m \/ (cl m 340 = Some (Vint Int.zero) /\ (i <= 6)%nat)).
Definition ISTx (i : nat) (m : mem) : Prop := DW m /\ FL m /\ YL m.
Definition same (m m' : mem) : Prop := forall ch a, In a [140; 164; 340] -> size_chunk ch = 4 -> Mem.load ch m' pool (oo + a) = Mem.load ch m pool (oo + a).
Lemma i0 : In 140 [140; 164; 340]. Proof. left. reflexivity. Qed.
Lemma i1 : In 164 [140; 164; 340]. Proof. right. left. reflexivity. Qed.
Lemma i2 : In 340 [140; 164; 340]. Proof. right. right. left. reflexivity. Qed.
Lemma fl_s : forall m m', same m m' -> FL m -> FL m'.
Proof. intros m m' S (f & L & B). exists f. split; [ rewrite (S Mint32 140 i0 eq_refl); exact L | exact B ]. Qed.
Lemma yl_s : forall m m', same m m' -> YL m -> YL m'.
Proof. intros m m' S H. unfold YL. rewrite (S Mfloat32 164 i1 eq_refl). exact H. Qed.
Lemma ist_s : forall i m m', DW m' -> same m m' -> IST i m -> IST i m'.
Proof.
  intros i m m' D S (_ & F & H). split; [ exact D | split; [ exact (fl_s m m' S F) | ] ].
  destruct H as [H | (H & L)]; [ left; exact (yl_s m m' S H) | right; split; [ rewrite (S Mint32 340 i2 eq_refl); exact H | exact L ] ].
Qed.
Lemma same_st : forall m m' ch z v, Mem.store ch m pool z v = Some m' ->
  (forall a, In a [140; 164; 340] -> oo + a + 4 <= z \/ z + size_chunk ch <= oo + a) -> same m m'.
Proof. intros m m' ch z v S H ch1 a Ia Sz. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Sz. exact (H a Ia). Qed.
Lemma same_pf : forall m m', DW m -> BhvStep.PfrN lp pool oo bcc m m' -> same m m'.
Proof.
  intros m m' D (U & _) ch a Ia Sz. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
  - destruct D as (nb & L & _ & g & HG & HR). exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ (proj1 HG) Hp) (Mem.unchanged_on_nextblock _ _ _ (proj1 (proj2 HR)))).
  - intros i Hi. rewrite Sz in Hi. split; [ intros E; exact (SinkTurn.Nbp lp pool bcc Hp Hcc (eq_sym E)) | ]. intros (_ & R). unfold ObjWorld.O_CMD, ObjWorld.O_STK in R.
    cbn [In] in Ia. lia.
Qed.
Lemma pf_of : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof.
  intros m m' H. eapply BhvStep.pfk_n; [ exact (SinkTurn.Npg lp bco pool Hco Hp) | exact (SinkTurn.Nbp lp pool bcc Hp Hcc) | exact (SinkTurn.Nbg lp bco bcc Hco Hcc) | exact H ].
Qed.
Notation pfr := (SinkTurn.dw_pfr lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd).
Lemma ist_pf : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Proof. intros i m m' H I. pose proof (pf_of m m' H) as R. exact (ist_s i m m' (pfr m m' R (proj1 I)) (same_pf m m' (proj1 I) R) I). Qed.
Lemma istx_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> ISTx i m -> ISTx i m'.
Proof. intros i m m' R (D & F & Y). pose proof (same_pf m m' D R) as S. exact (conj (pfr m m' R D) (conj (fl_s m m' S F) (yl_s m m' S Y))). Qed.
Lemma sfact : (SinkSwap.SF.plain WS /\ SinkSwap.SF.plain Sd) /\ (In WS ObjWorld.live_bhvs /\ In Sd ObjWorld.live_bhvs) /\ (In WS ObjCensus.live12 <-> In Sd ObjCensus.live12)
  /\ (In WS ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids) /\ (~ In Sd ObjWorld.sink_ids /\ ~ In Sd ObjWorld.flg_ids) /\ exists s, s = {| v_s := Sd; v_i := 0%nat; v_k := [] |} /\ In s vm_tab.
Proof. destruct (SinkPick.pick_facts WS ObjWorld.wspl_sink) as (A & B & C & D & E & F & I & J & K). exact (conj (conj A B) (conj (conj C D) (conj E (conj F (conj (conj I J) K))))). Qed.
Lemma w26 : In 26 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma w22 : In 22 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma w1 : In 1 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma ws_pbc : In WS ObjWorld.pbc_ids. Proof. apply ObjFamily.memi_in. vm_compute. reflexivity. Qed.
Lemma sd_ex : exists b, Genv.find_symbol G Sd = Some b.
Proof using H12. exact (BuddyFit.sym_ex lp behavior_data.prog Sd (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)). Qed.
Ltac fin := first [ exact H12 | exact Hsq | exact Hsyms | exact Hbm | exact Hbc | exact Hoc0 | exact Hco | exact Hp | exact Hcc | exact Hk0 | exact sd_ex | exact pick_b
  | exact (proj1 (proj1 sfact)) | exact (proj2 (proj1 sfact)) | exact (proj1 (proj1 (proj2 sfact))) | exact (proj2 (proj1 (proj2 sfact))) | exact (proj1 (proj2 (proj2 sfact)))
  | exact (proj1 (proj2 (proj2 (proj2 sfact)))) | exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 sfact)))))) | exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 sfact)))))) | exact (proj2 (proj2 (proj2 (proj2 (proj2 sfact))))) ].

Notation QN := (fun st : vst => v_s st = WS /\ v_i st <> 6%nat).
Notation INV := (fun (st : vst) (m : mem) => IST (v_i st) m).
Notation INVx := (fun (st : vst) (m : mem) => ISTx (v_i st) m).
Notation tk := (wrd vm_tab).
Lemma k_bb : BhvStep.bb_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. refine (ist_s _ m m1 _ _ I).
  - eapply SinkTurn.dw_bb with (S0 := WS); [ fin .. | exact (proj1 I) | exact S ].
  - apply (same_st _ _ _ _ _ S). cbn [In size_chunk]. intros a Ia. lia.
Qed.
Lemma k_deact : BhvStep.deact_keep pool oo INV QN.
Proof using All.
  intros m st w m1 I It Q Hw Ho S. refine (ist_s _ m m1 _ _ I).
  - eapply SinkTurn.dw_deact with (S0 := WS); [ fin .. | exact (proj1 I) | exact S ].
  - apply (same_st _ _ _ _ _ S). unfold ObjWorld.O_FLAGS. cbn [In size_chunk]. intros a Ia. lia.
Qed.
Lemma k_addi : BhvStep.addi_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (tk st w tab_ok It (proj1 Q) Hw))))) (or_introl Ho)) in S. refine (ist_s _ m m1 _ _ I).
  - eapply SinkTurn.dw_win with (S0 := WS) (f := 26) (ch := Mint32); [ fin .. | exact (proj1 I) | exact w26 | cbn [size_chunk]; lia | | exact S ]. exact Logic.I.
  - apply (same_st _ _ _ _ _ S). cbn [In size_chunk]. intros a Ia. lia.
Qed.
Lemma k_set : BhvStep.set_keep pool oo INV QN.
Proof using All.
  intros m st w m1 I It Q Hw Ho S. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (tk st w tab_ok It (proj1 Q) Hw))))) (or_intror Ho)) in S. refine (ist_s _ m m1 _ _ I).
  - eapply SinkTurn.dw_win with (S0 := WS) (f := 26) (ch := Mint32); [ fin .. | exact (proj1 I) | exact w26 | cbn [size_chunk]; lia | | exact S ]. exact Logic.I.
  - apply (same_st _ _ _ _ _ S). cbn [In size_chunk]. intros a Ia. lia.
Qed.
Lemma k_ori : BhvStep.ori_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. pose proof I as (D & (f & Lf & Bf) & Y).
  destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (tk st w tab_ok It (proj1 Q) Hw)))))) Ho) as (E2 & Eu).
  assert (D1 : DW m1) by (eapply SinkTurn.dw_win with (S0 := WS) (f := 1) (ch := Mint32); [ fin .. | exact D | exact w1 | cbn [size_chunk]; lia | exact Logic.I | rewrite <- E2; exact S ]).
  rewrite E2 in L, S. replace (oo + 136 + 4 * 1) with (oo + 140) in L, S by lia. rewrite Lf in L. injection L as <-.
  assert (O : forall ch a, a = 164 \/ a = 340 -> size_chunk ch = 4 -> Mem.load ch m1 pool (oo + a) = Mem.load ch m pool (oo + a))
    by (intros ch a Ha Sz; apply (Mem.load_store_other _ _ _ _ _ _ S); right; rewrite Sz; cbn [size_chunk]; lia).
  split; [ exact D1 | split ].
  - exists (Int.or f (BhvStep.u16_of w)). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | ].
    rewrite Int.and_commut, Int.and_or_distrib, !(Int.and_commut (ObjWorld.msk WS)), Bf, Eu. reflexivity.
  - destruct Y as [Y | (Y & Li)]; [ left; unfold YL; rewrite O by auto; exact Y | right; split; [ rewrite O by auto; exact Y | exact Li ] ].
Qed.
Lemma k_pbc : BhvStep.pbc_keep pool oo INV QN.
Proof using All.
  intros m st w po a old m1 I It Q Hw Ho Lp Hpo Hd Ha L S. rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (tk st w tab_ok It (proj1 Q) Hw)))))) Ho) in S. refine (ist_s _ m m1 _ _ I).
  - eapply SinkTurn.dw_pbc with (S0 := WS) (f := 22); [ fin .. | exact (proj1 I) | exact Lp | exact Hpo | exact w22 | discriminate | exact S ].
  - apply (same_st _ _ _ _ _ S). cbn [In size_chunk]. intros x Ix. lia.
Qed.
Lemma k_par : BhvStep.par51_ok pool oo INV QN.
Proof using All.
  intros m st w I It Q Hw Ho. eapply SinkTurn.dw_par51 with (S0 := WS); [ fin .. | exact ws_pbc | exact (proj1 I) ].
Qed.
Lemma k_begin : BhvStep.begin_ok lp pool oo INV QN.
Proof using All.
  intros m st w I It Q Hw Ho. eapply SinkTurn.dw_begin with (S0 := WS); [ fin .. | exact (proj1 I) | exact It | exact (proj1 Q) | exact Hw | exact Ho ].
Qed.
Lemma bw : forall i m, IST i m -> SlotUpd.BW lp pool bco k0 m.
Proof using All. intros i m I. eapply SinkTurn.dw_bw with (S0 := WS) (Sd := Sd); [ fin .. | exact (proj1 I) ]. Qed.
Lemma tab_s : forall st l st', In st vm_tab -> v_s st = WS -> succs st = Some l -> In st' l -> v_s st' = WS.
Proof. intros st l st' I E S Ix. exact (proj1 (suc vm_tab st l st' tab_ok I E S Ix)). Qed.
Lemma vm_y : forall m v m1 st, In st vm_tab -> Mem.store Mfloat32 m pool (oo + 164) v = Some m1 -> BhvStep.vmc G bcc pool oo m st -> BhvStep.vmc G bcc pool oo m1 st.
Proof using All.
  intros m v m1 st It S ((b & Sb & Lc) & Li & Lk). pose proof (PollKeep.vm_depth st It) as Dp.
  split; [ exists b; split; [ exact Sb | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (SinkTurn.Nbp lp pool bcc Hp Hcc)); exact Lc ] | split ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; unfold ObjWorld.O_SIDX; cbn [size_chunk]; lia). exact Li.
  - intros n f E. assert (Hn : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite E; discriminate).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; unfold ObjWorld.O_STK; cbn [size_chunk]; lia). exact (Lk n f E).
Qed.
Lemma k_nat : BhvStep.native_keep lp pool oo bcc INV (fun st => v_s st = WS).
Proof using All.
  intros m st w fid bfn fd t m1 vr I V It Q Hw Ho Ha Hfs Hff Hev. pose proof I as (D & F & Y).
  rewrite (proj1 (proj2 (proj2 (proj2 (tk st w tab_ok It Q Hw)))) Ho _ _ Ha) in Hfs.
  rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_beh lp H12) dm_sdp _ _ Hfs Hff) in Hev.
  destruct (SplashRun.sd_run lp H12 bco pool k0 Hco Hp Hk0 m t m1 vr Hev (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D)
    (SinkTurn.dw_env lp bm bc oc0 SafeB bco pool bcc k0 Hp Hcc Sd ls hd m D) (match Y with or_introl y => or_introl y | or_intror z => or_intror (proj1 z) end)) as (M & Y1).
  assert (R : DW m1 /\ FL m1 /\ BhvStep.vmc G bcc pool oo m1 st).
  { destruct M as [-> | S]; [ exact (conj D (conj F V)) | ]. split; [ | split; [ | exact (vm_y m _ m1 st It S V) ] ].
    - unfold SplashRun.Y11, f32z in S. eapply SinkTurn.dw_y with (S0 := WS); [ fin .. | exact D | exact S ].
    - destruct F as (f & L & B). exists f. split; [ | exact B ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; left; cbn [size_chunk]; lia). exact L. }
  destruct R as (D1 & F1 & V1). split; [ | exact V1 ]. intros l st' _ _. exact (conj D1 (conj F1 (or_introl Y1))).
Qed.
Notation Hoc := (SplashRun.Hoc k0 Hk0).
Notation Npg := (SinkTurn.Npg lp bco pool Hco Hp).
Notation Nbp := (SinkTurn.Nbp lp pool bcc Hp Hcc).
Notation Nbg := (SinkTurn.Nbg lp bco bcc Hco Hcc).
Lemma h_scr : forall s m, INV s m -> ObjWorld.scr_ok G m /\ ObjWorld.cmdtab_ok G m.
Proof using All. intros s m I. destruct (bw _ m I) as [A B _ _ _]. exact (conj A B). Qed.
Lemma h_cur : forall s m, INV s m -> BhvStep.cur bco pool oo m.
Proof using All. intros s m I. destruct (bw _ m I) as [_ _ A _ _]. exact A. Qed.
Lemma h_fr : forall s m m', INV s m -> BhvStep.PfkN lp pool oo bcc m m' -> INV s m'.
Proof using All. intros s m m' I H. exact (ist_pf _ m m' H I). Qed.
Lemma h_succ : forall st l st' m, In st vm_tab -> QN st -> succs st = Some l -> In st' l -> BhvStep.ncn st -> INV st m -> INV st' m.
Proof using All.
  intros st l st' m It (Q & N6) S Ix _ (D & F & Y). split; [ exact D | split; [ exact F | ] ]. destruct Y as [Y | (Y & Li)]; [ left; exact Y | right; split; [ exact Y | ] ].
  apply (proj2 (suc vm_tab st l st' tab_ok It Q S Ix)). lia.
Qed.
Lemma h_out : forall st w l st' m, In st vm_tab -> QN st -> word_at (v_s st) (v_i st) = Some w -> In (Z.shiftr w 24) BhvStep.brk_ops ->
  succs st = Some l -> In st' l -> BhvStep.ncn0 st -> INV st m -> INVx st' m.
Proof using All.
  intros st w l st' m It (Q & _) Hw Hb S Ix _ (D & F & Y). pose proof (proj1 (proj2 (tk st w tab_ok It Q Hw)) Hb) as L6.
  destruct Y as [Y | (_ & Li)]; [ exact (conj D (conj F Y)) | exfalso; lia ].
Qed.
Ltac rw := solve [ eauto | exact Hoc | exact Npg | exact Nbp | exact Nbg | exact h_scr | exact h_cur | exact h_fr | exact h_succ | exact h_out | exact k_bb | exact k_deact | exact k_addi | exact k_set
  | exact k_ori | exact k_pbc | exact k_par | exact k_begin | exact (SlotUpd.scr_pool lp pool Hp) ].
Notation row Q op := (BhvStep.cmd_row_op lp pool oo bcc INV INVx Q op).
Lemma rows_n : forall op, In op [0; 1; 5; 6; 15; 16; 17; 29; 33; 51] -> row QN op.
Proof using All.
  intros op H. cbn [In] in H. destruct H as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]].
  - eapply (BhvStep.row_begin lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.ctl_rows lp H12) with (go := bco) (sb := bco); [ rw .. | cbn [In BhvStep.ctl_ops]; auto 12 ].
  - eapply (BhvStep.ctl_rows lp H12) with (go := bco) (sb := bco); [ rw .. | cbn [In BhvStep.ctl_ops]; auto 12 ].
  - eapply (BhvStep.ctl_rows lp H12) with (go := bco) (sb := bco); [ rw .. | cbn [In BhvStep.ctl_ops]; auto 12 ].
  - eapply (BhvStep.row_add_int lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.row_set_int lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.row_or_int lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.row_deactivate lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.row_billboard lp H12) with (go := bco) (sb := bco); rw.
  - eapply (BhvStep.row_parent_bit_clear lp H12) with (go := bco) (sb := bco); rw.
Qed.
Lemma rows : forall op, row (fun st => v_s st = WS) op.
Proof using All.
  intros op. destruct (Z.eq_dec op 12) as [-> | N12].
  - exact (BhvStep.row_call_native lp H12 bco pool oo Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INVx (fun st => v_s st = WS) h_scr h_fr k_nat).
  - intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho. pose proof (tk st w tab_ok Hst HQ Hw) as (I & _ & N6 & _). cbv zeta in I, N6. rewrite Ho in I, N6.
    apply (rows_n op); [ unfold wops in I; cbn [In] in I |- *; intuition congruence | exact Hst | split; [ exact HQ | intros E; exact (N12 (N6 E)) ] | exact HV | exact HI | exact Hw | exact Ho ].
Qed.

Theorem splash_run : forall m0 m' st, NonTerWalk.cou lp m0 m' -> An m0 -> In st vm_tab -> v_s st = WS -> BhvStep.Vo lp pool oo m0 st -> BhvStep.cur bco pool oo m0 ->
  ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0 m0 -> FL m0 -> (YL m0 \/ (cl m0 340 = Some (Vint Int.zero) /\ v_i st = 0%nat)) ->
  An m' /\ ObjStep.XR lp bm ls hd pool k0 m'.
Proof using All.
  intros m0 m' st C HP It E V Lc X (f & Lf & Bf) Y0.
  eapply SinkTurn.sink_run with (S0 := WS) (Sd := Sd) (IST := IST) (ISTx := ISTx) (bco := bco) (bcc := bcc) (st := st) (m0 := m0);
    [ fin .. | exact ist_pf | exact istx_pf | intros i m I; exact (proj1 I) | | exact tab_s | exact rows | exact C | exact HP | exact It | exact E | exact V | exact Lc | exact X | ].
  - intros i m (D & Fl & Y). split; [ exact D | split; [ intros N; destruct (N eq_refl) | split; [ intros _; exact Y | exact Fl ] ] ].
  - intros m R T0 D. split; [ exact D | split ].
    + exists f. split; [ | exact Bf ]. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R Lf). cbn [size_chunk]. intros i Hi (_ & Z). lia.
    + destruct Y0 as [Y | (Z0 & E0)]; [ left | right; split; [ exact (T0 Z0) | rewrite E0; lia ] ].
      apply (SurfXf.fr_keep _ _ _ _ _ _ _ R Y). cbn [size_chunk]. intros i Hi (_ & Z). lia.
Qed.
End SLOT.

(* ---- 3. the row ---- *)
Theorem splash_turn_nt : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WS -> NonTerWalk.cou lp m m' -> An m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros pool la Hp Hl L k m m' HL (HP & H5) ((rs & R & Ik) & Run & _ & Gc) C.
  assert (HLn : (L < ObjWorld.NLIST)%nat). { unfold ObjLists.nt_rings in HL. cbn [In] in HL. unfold ObjWorld.NLIST. lia. }
  pose proof (ObjLoop.ring_k G m pool la rs L k R HLn Ik) as Hk.
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurrentObject (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bco & Hco).
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) as Ow. pose proof Ow as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  assert (Ic : In k (concat rs)) by (apply in_concat; exists (nth L rs []); split; [ destruct (nth_in_or_default L rs []) as [Hn | E]; [ exact Hn | rewrite E in Ik; destruct Ik ] | exact Ik ]).
  destruct (BhvStep.vm_ok_Vo lp pool (k * ObjWorld.OSZ) m k eq_refl (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic)) as (st & It & V).
  assert (E : v_s st = WS) by exact (proj1 (ObjStep.runs_Vo lp pool k m st WS V) Run).
  destruct (proj1 (ObjWorld.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ W) k Ic) as (_ & _ & _ & _ & (_ & Y)). specialize (Y Run).
  destruct (ObjWorld.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ W k Ic WS ltac:(unfold ObjWorld.flg_ids; do 6 right; exact (in_or_app _ _ _ (or_introl ObjWorld.wspl_sink))) Run) as (f & Lf & Bf).
  assert (In1 : ObjLoop.in_ring_l G bm [L] m (ObjLoop.head_v la L) (ObjWorld.slot_v pool k)) by exact (TurnRow.inr_of lp bm pool la Hp Hl [L] m L k rs Ow R HLn (or_introl eq_refl) Ik).
  destruct (splash_run pool bco bcc Hp Hco Hcc k [L] (ObjLoop.head_v la L) Hk m m' st C HP It E V) as (HP' & X').
  - unfold NonTerWalk.gl in Gc. change (Genv.find_symbol G behavior_script._gCurrentObject) with (Genv.find_symbol G behavior_script._gCurrentObject) in Gc. rewrite Hco in Gc. rewrite Interp.CMem.load_eq in Gc. exact Gc.
  - split; [ exact In1 | split; [ exact (HoldFrame.s1_nr9 lp pool la Hp Hl m (proj2 (proj2 (proj1 H5)))) | intros Q; discriminate Q ] ].
  - exists f. split; [ rewrite <- Lf; f_equal; unfold ObjWorld.O_OFLAGS; lia | exact Bf ].
  - destruct Y as [Y | (T & b & Lb)]; [ left; exact Y | right; split; [ exact T | ] ].
    destruct V as ((b1 & _ & Lc) & _). rewrite Lb in Lc. injection Lc as _ Eo. pose proof (bnd vm_tab st bnd_ok It E) as Fa.
    apply (f_equal Ptrofs.unsigned) in Eo. rewrite Ptrofs.unsigned_repr in Eo by (change Ptrofs.max_unsigned with 4294967295; lia). change (Ptrofs.unsigned Ptrofs.zero) with 0 in Eo. lia.
  - split; [ exact HP' | ]. destruct (TurnRow.of_inr lp bm pool la Hp Hl [L] m' _ _ ltac:(intros j [<- | []]; exact HLn) X') as (L1 & rs' & k1 & R' & _ & [<- | []] & _ & Ik' & Ev).
    exists rs'. split; [ exact R' | ]. assert (Ek : k = k1); [ | rewrite Ek; exact Ik' ].
    pose proof (ObjLoop.ring_k G m' pool la rs' L k1 R' HLn Ik') as Hk1. unfold ObjWorld.slot_v in Ev. injection Ev as Ev. apply (f_equal Ptrofs.unsigned) in Ev.
    rewrite !Ptrofs.unsigned_repr in Ev by (change Ptrofs.max_unsigned with 4294967295; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia). unfold ObjWorld.OSZ in Ev. lia.
Qed.
End W.
