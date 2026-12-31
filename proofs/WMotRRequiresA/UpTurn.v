(* UpTurn.v -- TurnRow.turn_nt at any script of SCRS (the 1-Up in the pole, the wing cap), from y_fin and one statement per native (nat_all). *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario behavior_data obj_behaviors object_helpers math_util area spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjFamily ObjPhase ObjLoop ObjLists BhvStep ClearKeep FpuFloor SurfXf SurfVerts HoldFrame NonTerWalk TurnRow BuddyFit PollKeep ObjCensus SlotUpd FieldWinCensus ObjFlags.
From SM64.Proofs.WMotRRequiresA Require SpawnOw SpawnNv SpawnRow PostKeep ObjCreate ObjCopy ObjOrigin ObjMake ObjAlloc NativeSpawn.
From SM64.Proofs.WMotRRequiresA Require SinkSwap SinkPick SplashRun SinkTurn FreshFlt KidPin SpawnerRun ChildLow WpKit SurfFloat LidReal ObjChild CoinRun BuddyCalls UnloadRows MarioCouV LidHold.
From SM64.Proofs.WMotRRequiresA Require StepDW StepNv CalcDW MoveCalc MoveStep BuddyEnv BuddyGeo UpNat CoinStep FormNat ObjFld HbKeep.
From SM64.Proofs.WMotRRequiresA Require DwCell NativeRun NativeBulk FreeHole.
From SM64.Generated Require memory buffers.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation F32 := (Binary.is_finite 24 128).

Module OB := SM64.Generated.obj_behaviors.
Module BD := SM64.Generated.behavior_data.
(* a script and the natives it calls *)
Definition SCRS : list (ident * list (ident * Clight.function)) :=
  [ (BD._bhvHidden1UpInPole, [(OB._bhv_1up_common_init, OB.f_bhv_1up_common_init); (OB._bhv_1up_hidden_in_pole_loop, OB.f_bhv_1up_hidden_in_pole_loop)]);
    (BD._bhvWingCap, [(OB._bhv_wing_cap_init, OB.f_bhv_wing_cap_init); (OB._bhv_wing_vanish_cap_loop, OB.f_bhv_wing_vanish_cap_loop)]) ].
Ltac scr2 H := destruct H as [H | [H | []]]; injection H as <- <-.

(* ---- 1. the script, word by word ---- *)
Definition chk (W : ident) (ns : list ident) (msk : int) (st : vst) : bool :=
  match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) W) l | None => true end
  && match word_at W (v_i st) with
     | Some w => let op := Z.shiftr w 24 in
         existsb (Z.eqb op) [0; 8; 9; 12; 14; 17; 33; 43; 16]
         && (negb (op =? 12) || match nth_error (words W) (v_i st + 1) with Some (Init_addrof f _) => existsb (Pos.eqb f) ns | _ => false end)
         && (negb (op =? 17) || ((byte2 w =? 1) && Int.eq (Int.and (BhvStep.u16_of w) msk) Int.zero)) && (negb (op =? 14) || (byte2 w =? 21)) && (negb (op =? 16) || (byte2 w =? 5))
     | None => true end.
Definition all_chk (W : ident) (ns : list ident) (tab : list vst) : bool := forallb (fun st => negb (Pos.eqb (v_s st) W) || chk W ns (ObjWorld.msk W) st) tab.
Lemma tab_all : forallb (fun p => all_chk (fst p) (map fst (snd p)) vm_tab) SCRS = true.
Proof. vm_compute. reflexivity. Qed.
Section S.
Variables (WK : ident) (NT : list (ident * Clight.function)).
Hypothesis wk_in : In (WK, NT) SCRS.
Notation NS := (map fst NT).
Lemma tab_ok : all_chk WK NS vm_tab = true.
Proof. exact (proj1 (forallb_forall _ _) tab_all (WK, NT) wk_in). Qed.
Lemma chk_at : forall tab st, all_chk WK NS tab = true -> In st tab -> v_s st = WK -> chk WK NS (ObjWorld.msk WK) st = true.
Proof. intros tab st A I E. pose proof (proj1 (forallb_forall _ _) A st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q. Qed.
Lemma suc : forall tab st l x, all_chk WK NS tab = true -> In st tab -> v_s st = WK -> succs st = Some l -> In x l -> v_s x = WK.
Proof.
  intros tab st l x A I E S Ix. pose proof (chk_at tab st A I E) as Q. unfold chk in Q. rewrite S in Q. apply andb_prop in Q as (Q & _).
  apply (proj1 (forallb_forall _ _)) with (x := x) in Q; [ | exact Ix ]. exact (proj1 (Pos.eqb_eq _ _) Q).
Qed.
Lemma wrd : forall tab st w, all_chk WK NS tab = true -> In st tab -> v_s st = WK -> word_at (v_s st) (v_i st) = Some w -> let op := Z.shiftr w 24 in
  In op [0; 8; 9; 12; 14; 17; 33; 43; 16]
  /\ (op = 12 -> forall f o, nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof f o) -> In f NS)
  /\ (op = 17 -> byte2 w = 1 /\ Int.and (BhvStep.u16_of w) (ObjWorld.msk WK) = Int.zero) /\ (op = 14 -> byte2 w = 21) /\ (op = 16 -> byte2 w = 5).
Proof.
  intros tab st w A I E W op. pose proof (chk_at tab st A I E) as Q. rewrite E in W |- *. unfold chk in Q. rewrite W in Q. fold op in Q. cbv zeta in Q.
  apply andb_prop in Q as (_ & Q). apply andb_prop in Q as (Q & Q8). apply andb_prop in Q as (Q & Q7). apply andb_prop in Q as (Q & Q6). apply andb_prop in Q as (Q1 & Q4).
  assert (T : forall b c : bool, negb b || c = true -> b = true -> c = true) by (intros [|] c H1 H2; [ exact H1 | discriminate H2 ]).
  split; [ apply existsb_exists in Q1 as (x & Ix & Ex); apply Z.eqb_eq in Ex; subst x; exact Ix | ].
  split; [ intros H f o N; apply Z.eqb_eq in H; pose proof (T _ _ Q4 H) as R; rewrite N in R; apply existsb_exists in R as (x & Ix & Ex); apply Pos.eqb_eq in Ex; subst x; exact Ix | ].
  split; [ | split; [ intros H; apply Z.eqb_eq; apply (T _ _ Q7); apply Z.eqb_eq; exact H | intros H; apply Z.eqb_eq; apply (T _ _ Q8); apply Z.eqb_eq; exact H ] ].
  intros H. apply Z.eqb_eq in H. pose proof (T _ _ Q6 H) as R. apply andb_prop in R as (R1 & R2). split; [ apply Z.eqb_eq; exact R1 | exact (Int.same_if_eq _ _ R2) ].
Qed.
Lemma pick_b : exists w, word_at (SinkPick.pick WK) 0 = Some w /\ Z.shiftr w 24 = 0.
Proof. pose proof wk_in as H. scr2 H; (eexists; split; [ vm_compute; reflexivity | reflexivity ]). Qed.
Lemma wk_vel : In WK ObjWorld.vel_ids. Proof. pose proof wk_in as H. scr2 H; (apply ObjFamily.memi_in; vm_compute; reflexivity). Qed.
Lemma wk_flg : In WK ObjWorld.flg_ids. Proof. pose proof wk_in as H. scr2 H; (apply ObjFamily.memi_in; vm_compute; reflexivity). Qed.
Lemma wk_sink : In WK ObjWorld.sink_ids. Proof. pose proof wk_in as H. scr2 H; (apply ObjFamily.memi_in; vm_compute; reflexivity). Qed.
Lemma wk_ne : WK <> ObjWorld.WSPL. Proof. pose proof wk_in as H. scr2 H; (intros E; vm_compute in E; discriminate E). Qed.
Lemma sd_12 : ~ In (SinkPick.pick WK) ObjCensus.live12. Proof. pose proof wk_in as H. scr2 H; (apply SinkPick.nmem; vm_compute; reflexivity). Qed.
Lemma nk : ~ In (SinkPick.pick WK) ObjWorld.sink_ids. Proof. pose proof wk_in as H. scr2 H; (apply SinkPick.nmem; vm_compute; reflexivity). Qed.
Lemma gn : existsb (Pos.eqb (SinkPick.pick WK)) BhvStep.sp_scripts = false. Proof. pose proof wk_in as H. scr2 H; vm_compute; reflexivity. Qed.
Lemma ncf : SinkPick.pick WK <> ObjWorld.COINF. Proof. pose proof wk_in as H. scr2 H; (intros E; vm_compute in E; discriminate E). Qed.
Lemma sd_free : FreeHole.free_s (SinkPick.pick WK) = true. Proof. pose proof wk_in as H. scr2 H; vm_compute; reflexivity. Qed.
Lemma wk_h1 : Pos.eqb WK ObjWorld.H1SP = false. Proof. pose proof wk_in as H. scr2 H; reflexivity. Qed.
Lemma sd_def : (match (prog_defmap (Ctypes.program_of_program behavior_data.prog)) ! (SinkPick.pick WK) with Some _ => true | None => false end) = true.
Proof. pose proof wk_in as H. scr2 H; vm_compute; reflexivity. Qed.
Lemma low_of : forall y, MoveCalc.low y -> ObjWorld.low_ok WK y = true.
Proof.
  intros y (F & B). unfold ObjWorld.low_ok, ObjWorld.sink_lo. rewrite wk_h1.
  apply andb_true_intro; split; [ exact F | ]. apply ChildLow.ge_low; [ exact F | lia | lra ].
Qed.
Lemma dm_nat : forall id f, In (id, f) NT -> (prog_defmap (Ctypes.program_of_program obj_behaviors.prog)) ! id = Some (Gfun (Ctypes.Internal f)).
Proof. intros id f I. pose proof wk_in as H. scr2 H; destruct I as [I | [I | []]]; injection I as <- <-; vm_compute; reflexivity. Qed.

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

(* ---- 3. one 1-Up ---- *)
Section SLOT.
Variables pool la bco bcc : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Variables (k0 : Z) (ls : list nat) (hd : val).
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation Sd := (SinkPick.pick WK).
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Notation DW := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation cl m a := (Mem.load Mint32 m pool (oo + a)).
Definition FL (m : mem) : Prop := exists f, cl m 140 = Some (Vint f) /\ Int.and f (ObjWorld.msk WK) = Int.zero.
Definition YH (m : mem) : Prop := exists y, Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) /\ MoveCalc.low y.
Variables bmp bpe bg : block.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hpe : Genv.find_symbol G memory._gGfxPoolEnd = Some bpe.
Hypothesis Hgp : Genv.find_symbol G buffers._gGfxPools = Some bg.
(* the 1-Up's own cells: harmless flags, a finite height, a finite speed, a finite gravity *)
Definition OWN (m : mem) : Prop := FL m /\ YH m /\ ObjWorld.fin_at pool m (oo + 176) /\ ObjWorld.fin_at pool m (oo + 228).
Definition GLB (m : mem) : Prop := StepNv.EN bm bmp m /\ CalcDW.GP bpe bg m.
Definition IST (i : nat) (m : mem) : Prop := DW m /\ GLB m /\ OWN m.
Definition ocell (a : Z) : Prop := a = 140 \/ a = 164 \/ a = 176 \/ a = 228.
Definition same (m m' : mem) : Prop := forall ch a, ocell a -> size_chunk ch = 4 -> Mem.load ch m' pool (oo + a) = Mem.load ch m pool (oo + a).
Definition gsame (m m' : mem) : Prop := forall b, b = bmp \/ b = bm \/ b = bpe -> forall v, Mem.load Mint32 m b (if Pos.eqb b bm then 12 else 0) = Some v -> Mem.load Mint32 m' b (if Pos.eqb b bm then 12 else 0) = Some v.
Lemma own_s : forall m m', same m m' -> OWN m -> OWN m'.
Proof.
  intros m m' S ((f & L & B) & (y & Ly & By) & (v & Lv & Fv) & (g & Lg & Fg)). unfold same, ocell in S. split; [ | split; [ | split ] ].
  - exists f. split; [ rewrite (S Mint32 140 (or_introl eq_refl) eq_refl); exact L | exact B ].
  - exists y. split; [ rewrite (S Mfloat32 164 (or_intror (or_introl eq_refl)) eq_refl); exact Ly | exact By ].
  - exists v. split; [ rewrite (S Mfloat32 176 (or_intror (or_intror (or_introl eq_refl))) eq_refl); exact Lv | exact Fv ].
  - exists g. split; [ rewrite (S Mfloat32 228 (or_intror (or_intror (or_intror eq_refl))) eq_refl); exact Lg | exact Fg ].
Qed.
Notation gne := (SinkTurn.ne lp).
Lemma glb_s : forall m m', gsame m m' -> GLB m -> GLB m'.
Proof using Hbm Hmp Hpe.
  intros m m' S ((E1 & n & E2) & (o & Lp)). unfold gsame in S.
  assert (N1 : Pos.eqb bmp bm = false) by (apply Pos.eqb_neq; exact (gne _ _ _ _ Hmp Hbm eq_refl)).
  assert (N2 : Pos.eqb bpe bm = false) by (apply Pos.eqb_neq; exact (gne _ _ _ _ Hpe Hbm eq_refl)).
  split; [ split | ].
  - pose proof (S bmp (or_introl eq_refl)) as Q. rewrite N1 in Q. exact (Q _ E1).
  - exists n. pose proof (S bm (or_intror (or_introl eq_refl))) as Q. rewrite Pos.eqb_refl in Q. exact (Q _ E2).
  - exists o. pose proof (S bpe (or_intror (or_intror eq_refl))) as Q. rewrite N2 in Q. exact (Q _ Lp).
Qed.
Lemma ist_s : forall i m m', DW m' -> gsame m m' -> same m m' -> IST i m -> IST i m'.
Proof using All. intros i m m' D S1 S2 (_ & A & B). exact (conj D (conj (glb_s m m' S1 A) (own_s m m' S2 B))). Qed.
Lemma g_off : forall b, b = bmp \/ b = bm \/ b = bpe -> b <> pool /\ b <> bcc /\ b <> bco.
Proof using All.
  intros b [-> | [-> | ->]]; (split; [ | split ]); first [ exact (gne _ _ _ _ Hmp Hp eq_refl) | exact (gne _ _ _ _ Hmp Hcc eq_refl) | exact (gne _ _ _ _ Hmp Hco eq_refl)
    | exact (gne _ _ _ _ Hbm Hp eq_refl) | exact (gne _ _ _ _ Hbm Hcc eq_refl) | exact (gne _ _ _ _ Hbm Hco eq_refl)
    | exact (gne _ _ _ _ Hpe Hp eq_refl) | exact (gne _ _ _ _ Hpe Hcc eq_refl) | exact (gne _ _ _ _ Hpe Hco eq_refl) ].
Qed.
Lemma g_st : forall m ch z v m', Mem.store ch m pool z v = Some m' -> gsame m m'.
Proof using All. intros m ch z v m' S b Hb w L. rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (proj1 (g_off b Hb))). exact L. Qed.
Lemma same_st : forall m ch a v m', Mem.store ch m pool (oo + a) v = Some m' -> (forall x, ocell x -> x + 4 <= a \/ a + size_chunk ch <= x) -> same m m'.
Proof. intros m ch a v m' S H ch1 x Ix Sz. apply (Mem.load_store_other _ _ _ _ _ _ S). right. rewrite Sz. destruct (H x Ix); lia. Qed.
Lemma same_pf : forall m m', DW m -> BhvStep.PfrN lp pool oo bcc m m' -> same m m'.
Proof using All.
  intros m m' D (U & _) ch a Ia Sz. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
  - destruct D as (nb & L & _ & g & HG & HR). exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ (proj1 HG) Hp) (Mem.unchanged_on_nextblock _ _ _ (proj1 (proj2 HR)))).
  - intros i Hi. rewrite Sz in Hi. split; [ intros E; exact (SinkTurn.Nbp lp pool bcc Hp Hcc (eq_sym E)) | ]. intros (_ & R). unfold ObjWorld.O_CMD, ObjWorld.O_STK in R. unfold ocell in Ia. lia.
Qed.
Lemma g_pf : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> gsame m m'.
Proof using All.
  intros m m' (U & _) b Hb v L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. destruct (g_off b Hb) as (N1 & N2 & _).
  split; [ exact N2 | intros (E & _); exact (N1 E) ].
Qed.
Lemma pf_of : forall m m', BhvStep.PfkN lp pool oo bcc m m' -> BhvStep.PfrN lp pool oo bcc m m'.
Proof.
  intros m m' H. eapply BhvStep.pfk_n; [ exact (SinkTurn.Npg lp bco pool Hco Hp) | exact (SinkTurn.Nbp lp pool bcc Hp Hcc) | exact (SinkTurn.Nbg lp bco bcc Hco Hcc) | exact H ].
Qed.
Notation pfr := (SinkTurn.dw_pfr lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd).
Lemma istx_pf : forall i m m', BhvStep.PfrN lp pool oo bcc m m' -> IST i m -> IST i m'.
Proof using All. intros i m m' R I. exact (ist_s i m m' (pfr m m' R (proj1 I)) (g_pf m m' R) (same_pf m m' (proj1 I) R) I). Qed.
Lemma ist_pf : forall i m m', BhvStep.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Proof using All. intros i m m' H. exact (istx_pf i m m' (pf_of m m' H)). Qed.
Notation facts := (SinkPick.pick_facts WK wk_sink).
Lemma f_pw : SinkSwap.SF.plain WK. Proof. exact (proj1 facts). Qed.
Lemma f_pd : SinkSwap.SF.plain Sd. Proof. exact (proj1 (proj2 facts)). Qed.
Lemma f_lw : In WK ObjWorld.live_bhvs. Proof. exact (proj1 (proj2 (proj2 facts))). Qed.
Lemma f_ld : In Sd ObjWorld.live_bhvs. Proof. exact (proj1 (proj2 (proj2 (proj2 facts)))). Qed.
Lemma f_12 : In WK ObjCensus.live12 <-> In Sd ObjCensus.live12. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 facts))))). Qed.
Lemma f_pb : In WK ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))). Qed.
Lemma f_nk : ~ In Sd ObjWorld.sink_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts))))))). Qed.
Lemma f_nf : ~ In Sd ObjWorld.flg_ids. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))))). Qed.
Lemma f_st : exists s, s = sd /\ In s vm_tab. Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 facts)))))))). Qed.
Lemma w1 : In 1 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma sym_b : forall s, (match (prog_defmap (Ctypes.program_of_program behavior_data.prog)) ! s with Some _ => true | None => false end) = true -> exists b, Genv.find_symbol G s = Some b.
Proof using H12. intros s E. exact (BuddyFit.sym_ex lp behavior_data.prog s (linked12_LO_behavior_data lp H12) E). Qed.
Lemma sd_ex : exists b, Genv.find_symbol G Sd = Some b.
Proof using H12 wk_in. exact (BuddyFit.sym_ex lp behavior_data.prog Sd (linked12_LO_behavior_data lp H12) sd_def). Qed.
(* SinkTurn's section closed at the spawner and its stand-in *)
Notation AT X := (X lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 WK Sd f_st sd_ex f_pw f_pd f_lw f_ld f_12 f_pb f_nk f_nf ls hd pick_b).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Notation JS nb := (NativeSpawn.JS lp bm bc oc0 SafeB bco pool bcc k0 sd nb XS).
Lemma dw_js : forall m st, DW m -> BhvStep.vmc G bcc pool oo m st -> exists nb, JS nb st m.
Proof using All. intros m st (nb & L & C & g & HG & R1 & R2 & R3) V. exists nb. exact (conj L (conj C (conj V (ex_intro _ g (conj HG (conj R1 (conj R2 R3))))))). Qed.
Lemma js_dw : forall nb m st, JS nb st m -> DW m /\ BhvStep.vmc G bcc pool oo m st.
Proof using All. intros nb m st (L & C & V & g & HG & R1 & R2 & R3). split; [ exists nb; exact (conj L (conj C (ex_intro _ g (conj HG (conj R1 (conj R2 R3)))))) | exact V ]. Qed.
Lemma w21 : In 21 FieldWinCensus.win_fields_ow. Proof. rewrite FieldWinCensus.win_fields_ow_value. cbn [In]. auto 30. Qed.
Lemma dw_hb : forall m a f m', DW m -> a = 504 \/ a = 508 \/ a = 520 -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> DW m'.
Proof using All.
  intros m a f m' D Ha S. apply (SinkTurn.dw_st lp bm bc oc0 SafeB bco pool bcc k0 Hco Hp Hcc Sd ls hd m _ _ _ m' D S). intros g g1 HG K Sg.
  pose proof (SinkTurn.sd_nt Sd f_pd) as Nt.
  refine (ObjStep.hb_gp lp bm Hbm bc oc0 SafeB Hbc (ObjStep.XN lp (ObjStep.XR lp bm ls)) (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xr_st lp bm bc oc0 SafeB ls)) (ObjStep.xn_ring lp _ (ObjStep.xr_ring lp bm ls))
    pool hd k0 sd g g1 Mfloat32 (Vsingle f) _ Hp Hk0 (SinkTurn.tsd Sd f_st) _ _ _ (or_intror (proj1 f_pd)) eq_refl Logic.I _ HG Sg).
  - exact (Nt _ ltac:(right; right; left; reflexivity)).
  - exact (SinkTurn.sd_np Sd f_pd).
  - exact (Nt _ ltac:(right; right; right; left; reflexivity)).
  - lia.
Qed.
Notation V := (BhvStep.vmc G bcc pool oo).
Definition WI (st : vst) (m : mem) : Prop := IST 0 m /\ V m st.
Notation evf := (eval_funcall function_entry2 G).
(* a native keeps WI *)
Definition nat_ok (f : Clight.function) : Prop := forall st m t m' vr, In st vm_tab -> WI st m -> evf m (Ctypes.Internal f) [] t m' vr -> WI st m'.
Hypothesis N_all : forall id f, In (id, f) NT -> nat_ok f.
Notation QN := (fun st : vst => v_s st = WK).
Notation INV := (fun (st : vst) (m : mem) => IST (v_i st) m).
Notation tk := (wrd vm_tab).
Lemma k_nat : BhvStep.native_keep lp pool oo bcc INV QN.
Proof using All.
  intros m st w fid bfn fd t m1 vr I Vm It Q Hw Ho Ha Hfs Hff Hev.
  assert (R : WI st m1).
  { pose proof (proj1 (proj2 (tk st w tab_ok It Q Hw)) Ho fid Ptrofs.zero Ha) as Ef. apply in_map_iff in Ef as ((fi & f) & Ef & If). cbn [fst] in Ef. subst fi.
    pose proof (ObjPhase.fun_of lp obj_behaviors.prog fid _ (linked12_LO_obj_behaviors lp H12) (dm_nat fid f If) bfn fd Hfs Hff) as Ed. subst fd. exact (N_all fid f If st m t m1 vr It (conj I Vm) Hev). }
  destruct R as (I1 & V1). split; [ | exact V1 ]. intros l st' _ _. exact I1.
Qed.
Lemma k_ori : BhvStep.ori_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. pose proof I as (D & Gl & (f & Lf & Bf) & Y & Vl & Gr).
  destruct (proj1 (proj2 (proj2 (tk st w tab_ok It Q Hw))) Ho) as (E2 & Eu).
  assert (D1 : DW m1) by (rewrite E2 in S; refine (AT SinkTurn.dw_win m Mint32 1 _ m1 D w1 _ _ S); [ cbn [size_chunk]; lia | exact Logic.I ]).
  rewrite E2 in L, S. replace (oo + 136 + 4 * 1) with (oo + 140) in L, S by lia. rewrite Lf in L. injection L as <-.
  assert (O : forall a y, 144 <= a -> Mem.load Mfloat32 m pool (oo + a) = Some y -> Mem.load Mfloat32 m1 pool (oo + a) = Some y)
    by (intros a y Ha Ly; rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; cbn [size_chunk]; lia); exact Ly).
  split; [ exact D1 | split; [ exact (glb_s m m1 (g_st _ _ _ _ _ S) Gl) | split; [ | split; [ | split ] ] ] ].
  - exists (Int.or f (BhvStep.u16_of w)). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | exact (ObjFlags.flg_or _ _ _ Bf Eu) ].
  - destruct Y as (y & Ly & By). exists y. split; [ apply O; [ lia | exact Ly ] | exact By ].
  - destruct Vl as (y & Ly & By). exists y. split; [ apply O; [ lia | exact Ly ] | exact By ].
  - destruct Gr as (y & Ly & By). exists y. split; [ apply O; [ lia | exact Ly ] | exact By ].
Qed.
Lemma k_bb : BhvStep.bb_keep pool oo INV QN.
Proof using All.
  intros m st w old m1 I It Q Hw Ho L S. refine (ist_s _ m m1 (AT SinkTurn.dw_bb m _ m1 (proj1 I) S) (g_st _ _ _ _ _ S) (same_st m _ 2 _ m1 S _) I).
  unfold ocell. cbn [size_chunk]. intros a Ia. lia.
Qed.
Lemma k_setf : BhvStep.setf_keep pool oo INV QN.
Proof using All.
  intros m st w m1 I It Q Hw Ho S. rewrite (proj1 (proj2 (proj2 (proj2 (tk st w tab_ok It Q Hw)))) Ho) in S.
  assert (D1 : DW m1) by (refine (AT SinkTurn.dw_win m Mfloat32 21 _ m1 (proj1 I) w21 _ _ S); [ cbn [size_chunk]; lia | exact Logic.I ]).
  replace (oo + 136 + 4 * 21) with (oo + 220) in S by lia. refine (ist_s _ m m1 D1 (g_st _ _ _ _ _ S) (same_st m _ 220 _ m1 S _) I).
  unfold ocell. cbn [size_chunk]. intros a Ia. lia.
Qed.
Lemma dw_c : forall m ch d v m1, DW m -> NativeRun.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v -> Mem.store ch m pool (oo + d) v = Some m1 -> DW m1.
Proof using All.
  exact (DwCell.dw_cell lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc k0 Hco Hp Hcc Hk0 _ nk gn f_ld ncf ls hd).
Qed.
Lemma k_set : BhvStep.set_keep pool oo INV QN.
Proof using All.
  intros m st w m1 I It Q Hw Ho S. rewrite (proj2 (proj2 (proj2 (proj2 (tk st w tab_ok It Q Hw)))) Ho) in S.
  replace (oo + 136 + 4 * 5) with (oo + 156) in S by lia.
  refine (ist_s _ m m1 (dw_c m Mint32 156 (Vint (BhvStep.s16_of w)) m1 (proj1 I) eq_refl (fun P => Logic.I) S) (g_st _ _ _ _ _ S) (same_st m _ 156 _ m1 S _) I).
  unfold ocell. cbn [size_chunk]. intros a Ia. lia.
Qed.
Lemma k_h1 : forall i m a f m1, a = 504 \/ a = 508 \/ a = 520 -> IST i m -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m1 -> IST i m1.
Proof using All.
  intros i m a f m1 Ha I S. refine (ist_s _ m m1 (dw_hb m a f m1 (proj1 I) Ha S) (g_st _ _ _ _ _ S) (same_st m _ a _ m1 S _) I).
  unfold ocell. cbn [size_chunk]. intros x Ix. lia.
Qed.
Lemma k_hbo : BhvStep.hbo_keep pool oo INV QN.
Proof using All.
  intros m st w z z2 m1 m2 m3 I It Q Hw Ho Hz Hz2 S1 S2 S3.
  exact (k_h1 _ _ 520 _ _ (or_intror (or_intror eq_refl)) (k_h1 _ _ 508 _ _ (or_intror (or_introl eq_refl)) (k_h1 _ _ 504 _ _ (or_introl eq_refl) I S1) S2) S3).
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
  cbn [In] in I. destruct I as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]].
  - pose proof (BhvStep.row_begin lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_cur h_fr e_succ k_begin) as Z1. exact Z1.
  - pose proof (BhvStep.ctl_rows lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg (SlotUpd.scr_pool lp pool Hp) bco Npg INV INV QN h_scr h_cur h_fr e_succ e_out) as Z1. exact (Z1 8 (proj1 ctl89)).
  - pose proof (BhvStep.ctl_rows lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg (SlotUpd.scr_pool lp pool Hp) bco Npg INV INV QN h_scr h_cur h_fr e_succ e_out) as Z1. exact (Z1 9 (proj2 ctl89)).
  - pose proof (BhvStep.row_call_native lp H12 bco pool oo Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_fr k_nat) as Z1. exact Z1.
  - pose proof (BhvStep.row_set_float lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_cur h_fr e_succ k_setf) as Z1. exact Z1.
  - pose proof (BhvStep.row_or_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_cur h_fr e_succ k_ori) as Z1. exact Z1.
  - pose proof (BhvStep.row_billboard lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_cur h_fr e_succ k_bb) as Z1. exact Z1.
  - pose proof (BhvStep.row_set_hitbox_with_offset lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_cur h_fr e_succ k_hbo) as Z1. exact Z1.
  - pose proof (BhvStep.row_set_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg INV INV QN h_scr h_cur h_fr e_succ k_set) as Z1. exact Z1.
Qed.
Lemma tab_s : forall st l st', In st vm_tab -> v_s st = WK -> succs st = Some l -> In st' l -> v_s st' = WK.
Proof. intros st l st' I E S Ix. exact (suc vm_tab st l st' tab_ok I E S Ix). Qed.
Theorem up_run : forall m0 m' st, NonTerWalk.cou lp m0 m' -> An m0 -> In st vm_tab -> v_s st = WK -> BhvStep.Vo lp pool oo m0 st -> BhvStep.cur bco pool oo m0 ->
  XS m0 -> GLB m0 -> OWN m0 -> An m' /\ ObjStep.XR lp bm ls hd pool k0 m'.
Proof using All.
  intros m0 m' st C HP It E V0 Lc X Gl Ow.
  refine (AT SinkTurn.sink_run IST IST ist_pf istx_pf (fun i m I => proj1 I) _ tab_s rows m0 m' st C HP It E V0 Lc X _).
  - intros i m (D & _ & Fl & (y & Ly & By) & Vl & Gr). split; [ exact D | split; [ intros _; exists y; exact (conj Ly (low_of y By)) | split; [ intros N; destruct (wk_ne N) | split; [ intros _; exact (conj Vl Gr) | exact Fl ] ] ] ].
  - intros m R _ D. split; [ exact D | split ].
    + apply (glb_s m0 m); [ | exact Gl ]. intros b Hb v L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i _ (Q & _). exact (proj1 (g_off b Hb) Q).
    + destruct Ow as ((f & Lf & Bf) & (y & Ly & By) & (v & Lv & Fv) & (g & Lg & Fg)).
      assert (K : forall ch a w, ocell a -> size_chunk ch = 4 -> Mem.load ch m0 pool (oo + a) = Some w -> Mem.load ch m pool (oo + a) = Some w).
      { intros ch a w Ha Sz L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). rewrite Sz. unfold ocell in Ha. intros i Hi (_ & Z). lia. }
      unfold ocell in K. split; [ exists f; exact (conj (K Mint32 140 _ (or_introl eq_refl) eq_refl Lf) Bf) | split; [ exists y; exact (conj (K Mfloat32 164 _ (or_intror (or_introl eq_refl)) eq_refl Ly) By) | split ] ].
      * exists v. exact (conj (K Mfloat32 176 _ (or_intror (or_intror (or_introl eq_refl))) eq_refl Lv) Fv).
      * exists g. exact (conj (K Mfloat32 228 _ (or_intror (or_intror (or_intror eq_refl))) eq_refl Lg) Fg).
Qed.
End SLOT.

(* ---- the row ---- *)
Lemma act_int : forall m v, LidHold.rd_view G m = Some v -> exists n, Mem.load Mint32 m bm 12 = Some (Vint n).
Proof using Hbm.
  intros m v H. unfold LidHold.rd_view, LidHold.gl in H.
  change LidHold.M_ACT with 12 in H. rewrite Hbm in H.
  destruct (Genv.find_symbol G object_list_processor._gObjectPool); [ | discriminate H ]. destruct (Genv.find_symbol G object_list_processor._gObjectListArray); [ | discriminate H ].
  destruct (LidHold.rd_unl G m); [ | discriminate H ]. rewrite (LidHold.CM.load_eq Mint32 m bm 12) in H.
  destruct (Mem.load Mint32 m bm 12) as [[]|] eqn:L; try discriminate H. eexists. reflexivity.
Qed.
(* a native's statement, at every slot *)
Definition nat_all (f : Clight.function) : Prop := forall pool bco bcc k0 ls hd bmp bpe bg,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G behavior_script._gCurrentObject = Some bco ->
  Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> 0 <= k0 < ObjWorld.NSLOT -> Genv.find_symbol G mario._gMarioState = Some bmp ->
  Genv.find_symbol G memory._gGfxPoolEnd = Some bpe -> Genv.find_symbol G buffers._gGfxPools = Some bg -> nat_ok pool bco bcc k0 ls hd bmp bpe bg f.
(* the invariant has only -9000 <= y, infinity included; object_step needs a finite y at -8192 or above *)
Definition y_fin : Prop := TurnRow.at_syms lp (fun pool la => forall L k m, In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> exists y, Mem.load Mfloat32 m pool (k * ObjWorld.OSZ + 164) = Some (Vsingle y) /\ MoveCalc.low y).
Theorem up_turn_nt : (forall id f, In (id, f) NT -> nat_all f) -> y_fin -> TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k WK -> NonTerWalk.cou lp m m' -> An m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros NA Yfin pool la Hp Hl L k m m' HL Fs At C. pose proof (Yfin pool la Hp Hl L k m HL Fs At) as Yf. destruct Fs as (HP & H5). destruct At as ((rs & R & Ik) & Run & _ & Gc).
  assert (HLn : (L < ObjWorld.NLIST)%nat). { unfold ObjLists.nt_rings in HL. cbn [In] in HL. unfold ObjWorld.NLIST. lia. }
  pose proof (ObjLoop.ring_k m pool la rs L k R HLn Ik) as Hk.
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurrentObject (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bco & Hco).
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HP))))) as Ow. pose proof Ow as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & S1 & S2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  assert (Ic : In k (concat rs)) by (apply in_concat; exists (nth L rs []); split; [ destruct (nth_in_or_default L rs []) as [Hn | E]; [ exact Hn | rewrite E in Ik; destruct Ik ] | exact Ik ]).
  destruct (BhvStep.vm_ok_Vo lp pool (k * ObjWorld.OSZ) m k eq_refl (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic)) as (st & It & V).
  assert (E : v_s st = WK) by exact (proj1 (ObjStep.runs_Vo lp pool k m st WK V) Run).
  destruct (ObjWorld.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ W k Ic WK wk_flg Run) as ((f & Lf & Bf) & Vel). specialize (Vel wk_vel).
  assert (In1 : ObjLoop.in_ring_l G bm [L] m (ObjLoop.head_v la L) (ObjWorld.slot_v pool k)) by exact (TurnRow.inr_of lp bm pool la Hp Hl [L] m L k rs Ow R HLn (or_introl eq_refl) Ik).
  assert (S1m : HoldFrame.S1 lp pool la m).
  { destruct H5 as (Hh & _). unfold NonTerWalk.si in Hh. destruct (Nat.eqb L 10 || Nat.eqb L 0); exact (proj2 (proj2 Hh)). }
  assert (Be : BuddyEnv.buddy_env G m) by exact (proj1 (proj2 (proj2 (proj2 H5)))).
  destruct (BuddyEnv.be_gfx _ _ Be) as (bpe & bg & o & Spe & Sg & Lo).
  destruct (BuddyFit.sym_ex lp mario.prog mario._gMarioState (linked12_LO_mario lp H12) ltac:(vm_compute; reflexivity)) as (bmp & Hmp).
  assert (An0 : exists n, Mem.load Mint32 m bm 12 = Some (Vint n)).
  { destruct H5 as (Hh & _). unfold NonTerWalk.si in Hh. assert (Vw : exists v, LidHold.rd_view G m = Some v) by (destruct (Nat.eqb L 10 || Nat.eqb L 0); destruct (proj1 (proj2 Hh)) as (v & Ev & _); exists v; exact Ev).
    destruct Vw as (v & Ev). exact (act_int m v Ev). }
  destruct (up_run pool la bco bcc Hp Hl Hco Hcc k [L] (ObjLoop.head_v la L) Hk bmp bpe bg Hmp Spe Sg
    (fun id f If => NA id f If _ _ _ _ _ _ _ _ _ Hp Hco Hcc Hk Hmp Spe Sg) m m' st C HP It E V) as (HP' & X').
  - unfold LidHold.gl in Gc. change NonTerWalk.BS._gCurrentObject with behavior_script._gCurrentObject in Gc. rewrite Hco, LidHold.CM.load_eq in Gc. exact Gc.
  - split; [ exact In1 | split; [ exact (HoldFrame.s1_nr9 lp pool la Hp Hl m S1m) | intros Q; discriminate Q ] ].
  - split; [ split; [ exact (BuddyEnv.be_ptr _ _ Be bmp bm Hmp Hbm) | exact An0 ] | exists o; exact Lo ].
  - split; [ exists f; split; [ exact Lf | exact Bf ] | split; [ exact Yf | exact Vel ] ].
  - split; [ exact HP' | ]. destruct (TurnRow.of_inr lp bm pool la Hp Hl [L] m' _ _ ltac:(intros j [<- | []]; exact HLn) X') as (L1 & rs' & k1 & R' & _ & [<- | []] & _ & Ik' & Ev).
    exists rs'. split; [ exact R' | ]. assert (Ek : k = k1); [ | rewrite Ek; exact Ik' ].
    pose proof (ObjLoop.ring_k m' pool la rs' L k1 R' HLn Ik') as Hk1.
    apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ev. unfold ObjWorld.slot_v, ObjWorld.OSZ, ObjWorld.NSLOT in *.
    rewrite !Ptrofs.unsigned_repr in Ev by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.
End W.
End S.
