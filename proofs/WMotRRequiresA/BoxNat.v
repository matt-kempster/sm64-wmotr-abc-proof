(* ======================================================================= *)
(* BoxNat.v -- the exclamation box's loop native gives what BoxHold asks     *)
(* (NP), from its actions' runs.                                             *)
(*   nosto      a body of reads leaves the memory as it was                  *)
(*   act0_run, act5_run   actions 0 and 5: two cells, and the next action    *)
(*   RR         what a stretch of the native keeps (transitive); wn_rr: any  *)
(*              frame inside the slot and the surface lists                  *)
(*   gss, gxx   the surface lists' frame rules (BoxHold's Gss, Gxx)          *)
(*   Na         actions 1 and 4, which spawn (BoxSpawn's runs, SpawnHold)     *)
(*   nat_ok     BoxHold's Nat                                                *)
(*   box_hold_ok   box_hold with those: left are the entry facts (GLs with   *)
(*              Wd, the spawns' world), all from ow_core and lvl_w           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions save_file behavior_data spawn_sound area.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep FpuFloor FpuValue Tabs TabDef SndXc WMotRLevel ObjTable ObjKit LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxUpd BoxAct2 BoxLoad BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA Require SpawnWalk SpawnHold BoxSpawn CoinHold.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd LidMove LidSurf SurfMore ListRel.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 1. bodies of reads ---- *)
Fixpoint rdo (s : statement) : bool := match s with
  | Sskip | Sset _ _ | Sreturn _ => true
  | Ssequence a b | Sifthenelse _ a b => rdo a && rdo b
  | _ => false end.
Lemma rdo_st : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> rdo s = true -> m' = m.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros R; cbn [rdo] in R; try discriminate R; try reflexivity.
  - apply andb_prop in R as (R1 & R2). rewrite (IHexec_stmt2 R2). exact (IHexec_stmt1 R1).
  - apply andb_prop in R as (R1 & _). exact (IHexec_stmt R1).
  - apply andb_prop in R as (R1 & R2). apply IHexec_stmt. destruct b; assumption.
Qed.
Lemma nosto : forall ge f m t m' vr, fn_params f = [] -> fn_vars f = [] -> rdo (fn_body f) = true ->
  eval_funcall function_entry2 ge m (Internal f) [] t m' vr -> m' = m.
Proof.
  intros ge f m t m' vr P V R H. destruct (ObjAlloc.fcall_inv0 ge f m _ t m' vr V H) as (le & le' & out & _ & X & _). exact (rdo_st _ _ _ _ _ _ _ _ _ X R).
Qed.

Lemma dm_acts : (prog_defmap BA.prog) ! BA._sExclamationBoxActions = Some (Gvar BA.v_sExclamationBoxActions).
Proof. vm_compute. reflexivity. Qed.
(* ---- 2. actions 0 and 5 ---- *)
Notation P05 := (fun d : Z => 240 <= d < 244 \/ 332 <= d < 336).
(* g2, and both sides of a known condition *)
Ltac ifs := match goal with |- if ?c then _ else _ => destruct c end.
Ltac g4 := repeat (g2; try ifs).
Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Fsf : is_fn ge BA._save_file_get_flags save_file.f_save_file_get_flags.
Notation RG := (Rg Ob oo).
Lemma sfg_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_save_file_get_flags) [] t m' vr -> m' = m.
Proof. intros m t m' vr H. exact (nosto ge save_file.f_save_file_get_flags _ _ _ _ eq_refl eq_refl eq_refl H). Qed.
Theorem act5_run : forall m t0 t m' vr, at_lid Ob bco oo m 5 t -> eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_5) [] t0 m' vr ->
  fr (RG P05) m m' /\ exists a', (a' = 5 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr (Lc & La & Lt) H. pose proof (fr_refl (RG P05) m) as F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  fstart BA.f_exclamation_box_act_5. g4.
  all: match goal with |- wp _ _ _ _ _ _ => fail 1 | |- ?g => idtac end.
  all: unfold Post; evs; (split; [ assumption | ]); first [ exists 2; split; [ right; reflexivity | kept ] | exists 5; split; [ left; reflexivity | kept ] ].
Qed.
Theorem act0_run : forall m t0 t m' vr, at_lid Ob bco oo m 0 t -> eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_0) [] t0 m' vr ->
  fr (RG P05) m m' /\ exists a', (a' = 1 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr (Lc & La & Lt) H. pose proof (fr_refl (RG P05) m) as F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  fstart BA.f_exclamation_box_act_0. g4.
  all: try (callee Fsf mx EVx; apply sfg_run in EVx; subst mx; evs; g4).
  all: match goal with |- wp _ _ _ _ _ _ => fail 1 | |- ?g => idtac end.
  all: unfold Post; evs; (split; [ assumption | ]); first [ exists 2; split; [ right; reflexivity | kept ] | exists 1; split; [ left; reflexivity | kept ] ].
Qed.
End B.

(* ---- 3. the clause over the tail's step ---- *)
Section TL.
Variable pool : block.
Variables k0 x y z : Z.
Notation oo := (k0 * OSZ).
(* the actions that leave the place cells alone *)
Lemma cb_tail : forall a a' t m, a = 0 /\ (a' = 1 \/ a' = 2) \/ a = 1 /\ (a' = 1 \/ a' = 2) \/ a = 4 /\ (a' = 4 \/ a' = 5) \/ a = 5 /\ (a' = 5 \/ a' = 2) ->
  Cb pool k0 x y z True a t m -> let '(a2, _, t2) := tailc a' a t in Cb pool k0 x y z True a2 t2 m.
Proof.
  intros a a' t m T [C1 C2 C3 C4 (f & L5 & F5) C6 C7 C8].
  assert (Go : forall a2 t2, (a2 = 1 \/ a2 = 2 /\ t2 = 0 \/ a2 = 4 \/ a2 = 5) -> LP.by_n a t <= LP.by_n a2 t2 -> Cb pool k0 x y z True a2 t2 m).
  { intros a2 t2 Q B. constructor; [ exact C1 | intros; lia | exact C3 | exact C4 | | exact C6 | intros; lia | exact C8 ].
    exists f. split; [ exact L5 | apply (fin_le _ _ _ _ _) with (3 := F5); lia ]. }
  assert (B : LP.by_n 0 t = 0 /\ LP.by_n 1 t = 0 /\ LP.by_n 4 t = 8 /\ LP.by_n 5 t = 8) by (split; [ | split; [ | split ] ]; reflexivity).
  assert (B2 : forall s, LP.by_n 1 s = 0 /\ LP.by_n 4 s = 8 /\ LP.by_n 5 s = 8) by (intros s; split; [ | split ]; reflexivity).
  destruct B as (B00 & B11 & B44 & B55). assert (B20 : LP.by_n 2 0 = 8) by reflexivity.
  unfold tailc. destruct T as [(-> & [-> | ->]) | [(-> & [-> | ->]) | [(-> & [-> | ->]) | (-> & [-> | ->])]]]; cbn [Z.eqb Pos.eqb]; (apply Go; [ lia | ]);
    match goal with |- _ <= LP.by_n _ ?s => pose proof (B2 s) end; lia.
Qed.
End TL.

(* ---- 4. the native ---- *)
Section NAT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables pool la bco bcc PB BB : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Variables fl bpg gol : block.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis SBB : Genv.find_symbol G BOXM = Some BB.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (no so : ptrofs) (bnp bsp bna bsa bdp : block).
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Hypothesis LY : pool_lay no so.
Variables (k0 : Z) (rs : list (list Z)) (m0 : mem).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis Ir : In k0 (nth 9 rs []).
Hypothesis gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Notation HK := (Hk lp pool la PB no so rs k0).
Notation SD0 := (SDk lp pool k0).
Notation SD := (SDL lp pool k0).
Notation SQL0 := (SQL lp pool k0).
Notation SQ := (SQk lp pool k0).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation OWR := (Ow pool bcc k0).
Notation BD := (BLD lp PB no so bnp bsp bna bsa bdp).
Notation BZ := (BLS lp PB no so bnp bsp bna bsa bdp).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
(* the world the spawning actions ask of the entry *)
Definition Wd (m : mem) : Prop := SpawnHold.SpW lp pool bco la fl gol k0 rs m.
Lemma Wow : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr OWR m m' -> Wd m -> Wd m'.
Proof.
  intros m m' _ F. apply (SpawnHold.spw_own lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc m m' Hcc). refine (fr_impl _ _ _ _ _ F).
  intros b zz _ [E | (E & D)]; [ left; exact E | right; split; [ exact E | exists (zz - oo); change ObjWorld.OSZ with OSZ; lia ] ].
Qed.
Definition GLs (m : mem) : Prop := BD m /\ mesh_ok G BOXM BOXL m /\ TabDef.TABS G m /\ sine_ok G m /\ Wd m.

(* the lists' frame rules *)
Lemma gl_ap : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ldr = false -> b <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some b.
Proof.
  intros id b S N. split; [ exact (Gl _ _ S) | ]. intros g I Sg. pose proof (Genv.genv_vars_inj G _ _ Sg S) as E. subst g.
  assert (Q : existsb (Pos.eqb id) ldr = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.
Lemma lst_q : forall F m m' lo n a, apart G PB F -> 2908 <= lo <= n -> n <= NP_CAP -> 0 <= a <= SP_CAP -> fr F m m' ->
  lst G PB no so bnp bsp bna bsa bdp lo m n a -> lst G PB no so bnp bsp bna bsa bdp lo m' n a /\ SQ m m'.
Proof.
  intros F m m' lo n a A B1 B2 B3 R L. unfold NP_CAP, SP_CAP in *.
  destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp _ m m' n a ltac:(lia) B3 A L R) as (L' & Q1 & Q2).
  pose proof (SurfMore.quiet_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) _ m m' n a ltac:(lia) B3 A L R) as Sm.
  split; [ exact L' | split; [ | exact Sm ] ]. split; [ exact Q1 | split; [ intros k _ _; exact (Q2 pool k) | exact (Sm _) ] ].
Qed.
Lemma ow_ap : apart G PB OWR.
Proof.
  intros b q [-> | (-> & _)]; [ apply (gl_ap _ _ Hcc) | apply (gl_ap _ _ Hp) ]; vm_compute; reflexivity.
Qed.
Lemma ow_no : forall id b, Genv.find_symbol G id = Some b -> id <> BS._gCurBhvCommand -> id <> OLP._gObjectPool -> forall q, ~ OWR b q.
Proof.
  intros id b S N1 N2 q [E | (E & _)]; subst b; [ exact (N1 (Genv.genv_vars_inj G _ _ S Hcc)) | exact (N2 (Genv.genv_vars_inj G _ _ S Hp)) ].
Qed.
Lemma gv_m : forall m, Ple (Mem.nextblock m0) (Mem.nextblock m) -> forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b.
Proof. intros m P g b S. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (gv g b S) | exact P ]. Qed.
Lemma tab_no : forall t, In t TabDef.tab_ids -> t <> BS._gCurBhvCommand /\ t <> OLP._gObjectPool.
Proof.
  intros t I. apply TabDef.tab_l_eq in I. assert (Q : forallb (fun x => negb (Pos.eqb x BS._gCurBhvCommand) && negb (Pos.eqb x OLP._gObjectPool)) TabDef.tab_l = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Q t I) as Q1. cbv beta in Q1. apply andb_prop in Q1 as (Q1 & Q2). apply negb_true_iff in Q1, Q2. split; apply Pos.eqb_neq; assumption.
Qed.
Lemma gss : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr OWR m m' -> GLs m -> GLs m' /\ SQ m m'.
Proof.
  intros m m' P R ((_ & lo & n & a & B1 & B2 & B3 & L & S) & Mm & TB & Sn & W). destruct (lst_q _ m m' lo n a ow_ap B1 B2 B3 R L) as (L' & D). pose proof (gv_m m P) as V.
  assert (Sn' : sine_ok G m') by (apply (sine_keep _ _ _ _ R); [ intros b q Sb; apply (ow_no _ _ Sb); RA.neq | exact Sn ]).
  split; [ | exact D ]. split; [ | split; [ | split; [ | split; [ exact Sn' | exact (Wow m m' P R W) ] ] ] ].
  - split; [ exact LY | exists lo, n, a ]. refine (conj B1 (conj B2 (conj B3 (conj L' _)))).
    assert (T : tsa G m' = tsa G m).
    { unfold tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:St; [ | reflexivity ].
      rewrite (fr_load _ _ _ _ _ _ R (V _ _ St)); [ reflexivity | ]. intros i _. apply (ow_no _ _ St); RA.neq. }
    rewrite T. intros T0. destruct (S T0) as (_ & S1 & S2). exact (conj Sn' (conj S1 S2)).
  - destruct Mm as (b0 & S0 & L0). exists b0. split; [ exact S0 | ]. intros j v Hj. apply (fr_keep _ _ _ _ _ _ _ R (L0 j v Hj)). intros i _. apply (ow_no _ _ S0); RA.neq.
  - apply (TabDef.tabs_keep G m m'); [ | exact TB ]. intros b ch q (t & It & St). apply (fr_load _ _ _ _ _ _ R (V _ _ St)). intros i _. destruct (tab_no t It). apply (ow_no _ _ St); assumption.
Qed.
Lemma gxx : forall F m m', quiet lp PB F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> BZ m -> BZ m' /\ SQ m m'.
Proof.
  intros F m m' Q _ R (lo & n & a & B1 & B2 & B3 & L).
  destruct (lst_q F m m' lo n a) as (L' & D); try assumption.
  - intros b q I. destruct (Q b q I) as (N & J). split; [ exact N | ]. intros g Ig Sg. pose proof (J g Sg) as K.
    assert (C : forallb (fun g => negb (existsb (Pos.eqb g) rooms1)) ldr = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) C g Ig) as C1. cbv beta in C1. apply negb_true_iff in C1.
    assert (Q1 : existsb (Pos.eqb g) rooms1 = true) by (apply existsb_exists; exists g; split; [ exact K | apply Pos.eqb_refl ]). congruence.
  - split; [ exists lo, n, a; auto | exact D ].
Qed.
Definition BZG (m : mem) : Prop := BZ m /\ SpawnWalk.GFP lp m.
Lemma wd_gx : forall m, Wd m -> SpawnWalk.GFP lp m.
Proof. intros m W. exact (proj2 (proj2 (SpawnWalk.j_m _ _ _ _ _ _ _ _ _ _ _ _ (proj2 W)))). Qed.
Lemma gxg : forall F m m', quiet lp PB F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> BZG m -> BZG m' /\ SQ m m'.
Proof.
  intros F m m' Q N R (B & Gx). destruct (gxx F m m' Q N R B) as (B' & S). split; [ split; [ exact B' | ] | exact S ].
  apply (CoinHold.gfp_fr lp F m m' R); [ | exact Gx ]. intros b Sb z I. pose proof (proj2 (Q b z I) _ Sb) as K.
  assert (Q1 : existsb (Pos.eqb SM64.Generated.memory._gGfxPoolEnd) rooms1 = true) by (apply existsb_exists; eexists; split; [ exact K | apply Pos.eqb_refl ]). vm_compute in Q1. discriminate Q1.
Qed.

(* what a stretch of the native keeps *)
Record RR (m m' : mem) : Prop := {
  r_nb : Ple (Mem.nextblock m) (Mem.nextblock m'); r_hk : HK m m'; r_sd : SD m m'; r_cur : cur m -> cur m';
  r_cc : forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v;
  r_kd : KD (fun d => 460 <= d < 500 \/ 524 <= d < 528) m m' }.
Lemma rr_t : forall a b c, RR a b -> RR b c -> RR a c.
Proof.
  intros a b c [A1 A2 A3 A4 A5 A6] [B1 B2 B3 B4 B5 B6]. constructor; [ exact (Ple_trans _ _ _ A1 B1) | exact (hk_t _ _ _ _ _ _ _ _ _ _ _ A2 B2) | exact (sd_tr _ _ _ _ _ _ A3 B3)
    | intros C; exact (B4 (A4 C)) | intros ch q v L; exact (B5 ch q v (A5 ch q v L)) | intros ch d v W L; exact (B6 ch d v W (A6 ch d v W L)) ].
Qed.
(* any frame inside the slot and the surface lists *)
Definition Dw (d : Z) : Prop := 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 460 <= d < 500 /\ ~ 524 <= d < 528.
Definition Wn : reg := fun b q => Rg pool oo Dw b q \/ PBW PB no so b q \/ b = bna \/ b = bsa \/ b = bdp.
Lemma wn_not : forall id b q, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool -> id <> SL._gSurfaceNodesAllocated -> id <> SL._gSurfacesAllocated ->
  id <> SL._gDynamicSurfacePartition -> ~ Wn b q.
Proof.
  intros id b q S N1 N2 N3 N4 [(E & _) | [(E & _) | [E | [E | E]]]]; [ | exact (Gl _ _ S E) | | | ]; subst b;
    [ exact (N1 (Genv.genv_vars_inj G _ _ S Hp)) | exact (N2 (Genv.genv_vars_inj G _ _ S Sna)) | exact (N3 (Genv.genv_vars_inj G _ _ S Ssa)) | exact (N4 (Genv.genv_vars_inj G _ _ S Sdp)) ].
Qed.
Lemma wn_pool : forall q, Wn pool q -> Dw (q - oo).
Proof. intros q [(_ & D) | [E | [E | [E | E]]]]; [ exact D | destruct (Gl _ _ Hp (proj1 E)) | .. ]; exfalso; revert E; [ ne Hp Sna | ne Hp Ssa | ne Hp Sdp ]. Qed.
Lemma wn_rr : forall m m', fr Wn m m' -> HK m0 m -> SD0 m m' -> RR m m'.
Proof.
  intros m m' R K S.
  assert (Xl : ListRel.LSR G k0 m m').
  { apply (lsr_F lp pool la PB no so Hp Hl k0 rs m0 Ir Wn m m' K R).
    - intros q W. apply wn_pool in W. unfold Dw in W. lia.
    - intros g b q I Sg [(-> & _) | [(-> & _) | [-> | [-> | ->]]]]; [ | exact (Gl _ _ Sg eq_refl) | .. ].
      + exact (rds_ne G g _ _ I (or_introl eq_refl) Sg Hp).
      + exact (rds_ne G g _ _ I (or_intror (or_intror (or_introl eq_refl))) Sg Sna).
      + exact (rds_ne G g _ _ I (or_intror (or_intror (or_intror (or_introl eq_refl)))) Sg Ssa).
      + exact (rds_ne G g _ _ I (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))) Sg Sdp). }
  constructor; [ exact (proj1 R) | | exact (conj S Xl) | | | ].
  - apply (hk_fr lp pool la PB no so rs k0 m0 Vr Wn m m' R).
    + intros b q W [(E & j & d & Hj & Hd & Eq & _ & [N | []]) | (N & N2)].
      * subst b. apply wn_pool in W. unfold Dw, OSZ in *. lia.
      * destruct W as [(-> & _) | [E | [E | [E | E]]]]; [ | exact (N2 E) | .. ]; apply N; [ exists OLP._gObjectPool | exists SL._gSurfaceNodesAllocated | exists SL._gSurfacesAllocated | exists SL._gDynamicSurfacePartition ];
          subst; (split; [ apply in_nbl; vm_compute; reflexivity | assumption ]).
    + destruct (hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs' & R1 & R9 & R4). exists rs'. split; [ | auto ]. apply (rings_fr lp pool la Hp Hl Wn m m' rs' k0 ltac:(rewrite R9; exact Ir) R); [ | | exact R1 ].
      * intros j i Hj Hi W. apply wn_pool in W. unfold Dw, OSZ in *. lia.
      * intros i. apply (wn_not _ _ _ Hl); RA.neq.
  - intros L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. apply (wn_not _ _ _ Hco); RA.neq.
  - intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. apply (wn_not _ _ _ Hcc); RA.neq.
  - apply (kd_ow pool k0 Wn _ m m' R). intros b q W -> D. apply wn_pool in W. unfold Dw in W. lia.
Qed.
Lemma wn_gx : forall m m', fr Wn m m' -> Wd m -> SpawnWalk.GFP lp m'.
Proof. intros m m' R W. apply (CoinHold.gfp_fr lp Wn m m' R); [ | exact (wd_gx m W) ]. intros b Sb z. apply (wn_not _ _ _ Sb); RA.neq. Qed.
Lemma wn_rg : forall (P : Z -> Prop) m m', fr (Rg pool oo P) m m' -> (forall d, P d -> Dw d) -> fr Wn m m'.
Proof. intros P m m' R I. refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). left. exact (conj E (I _ D)). Qed.
Lemma kd_rg : forall (P D : Z -> Prop) m m', fr (Rg pool oo P) m m' -> (forall d, D d -> ~ P d) -> KD D m m'.
Proof. intros P D m m' R N. apply (kd_ow pool k0 _ D m m' R). intros b q (_ & Q) _ D1. exact (N _ D1 Q). Qed.
Lemma bz_of : forall m, BD m -> BZ m.
Proof. intros m (_ & lo & n & a & B1 & B2 & B3 & L & _). exists lo, n, a. auto. Qed.
Lemma bz_rg : forall P m m', fr (Rg pool oo P) m m' -> BZ m -> BZ m' /\ SQ m m'.
Proof.
  intros P m m' R (lo & n & a & B1 & B2 & B3 & L). assert (A : apart G PB (Rg pool oo P)) by (intros b q (-> & _); apply (gl_ap _ _ Hp); vm_compute; reflexivity).
  destruct (lst_q _ m m' lo n a A B1 B2 B3 R L) as (L' & D). split; [ exists lo, n, a; auto | exact D ].
Qed.

Section HOME.
Variables x y z : Z.
Hypothesis Bxyz : In (x, y, z) box_xyz.
Notation NPx := (NP lp pool la bco bcc PB no so k0 rs x y z BZG).
Notation PREx := (PRE lp pool la bco PB no so k0 rs x y z m0 GLs).
Notation CB := (Cb pool k0 x y z True).
Lemma np_mk : forall a t m m', RR m m' -> cur m -> BZ m' -> SpawnWalk.GFP lp m' -> (exists a', 0 <= a' <= 5 /\ (a' = 4 -> SQL0 m m') /\ Ac pool k0 a' a t m' /\ let '(a2, _, t2) := tailc a' a t in CB a2 t2 m') -> NPx a t m m'.
Proof. intros a t m m' [R1 R2 R3 R4 R5 R6] C B Gx E. exact (conj R1 (conj R2 (conj R3 (conj (conj B Gx) (conj (R4 C) (conj R5 (conj R6 E))))))). Qed.
Lemma np_pre : forall a t m mm m', RR m mm -> SQ m mm -> cur m -> NPx a t mm m' -> NPx a t m m'.
Proof.
  intros a t m mm m' R Q C (N1 & N2 & N3 & N4 & N5 & N6 & N7 & a' & Ba & Sq & N8).
  apply np_mk; [ exact (rr_t _ _ _ R (Build_RR _ _ N1 N2 N3 (fun _ => N5) N6 N7)) | exact C | exact (proj1 N4) | exact (proj2 N4) | ].
  exists a'. exact (conj Ba (conj (fun E => sq_tr _ _ _ _ _ _ (conj (r_sd _ _ R) (proj2 Q)) (Sq E)) N8)).
Qed.
(* a box in any action but 4 is live *)
Lemma blv_lbit : forall m a, LP.blv m pool oo a -> a <> 4 -> lbit pool k0 m.
Proof. intros m a [H | (E & _)] N; [ exact H | destruct (N E) ]. Qed.
Lemma lbit_kd : forall D m m', KD D m m' -> (forall d, 116 <= d < 118 -> D d) -> lbit pool k0 m -> lbit pool k0 m'.
Proof. intros D m m' K H (g & L & B). exists g. split; [ exact (K Mint16signed 116 _ H L) | exact B ]. Qed.
(* the actions that only write their own slot, off the place cells *)
Lemma np_own : forall (P : Z -> Prop) a a' t m m', PREx True a t m -> fr (Rg pool oo P) m m' -> (forall d, P d -> Dw d /\ (d < 44 \/ 236 <= d < 304 \/ 308 <= d < 340 \/ 400 <= d < 460)) ->
  Mem.load Mint32 m' pool (oo + 332) = Some (Vint (Int.repr a')) ->
  a = 0 /\ (a' = 1 \/ a' = 2) \/ a = 1 /\ (a' = 1 \/ a' = 2) \/ a = 5 /\ (a' = 5 \/ a' = 2) -> NPx a t m m'.
Proof.
  intros P a a' t m m' [P1 P2 P3 P4 (BL & _ & _ & _ & W) [A1 A2 A3 A4 A5] P7] R I L T.
  destruct (bz_rg P m m' R (bz_of m BL)) as (BZ' & S').
  assert (K : KD (fun d => 44 <= d < 236 \/ 304 <= d < 308 \/ 340 <= d < 400 \/ 536 <= d < 604) m m') by (apply (kd_rg P _ m m' R); intros d D Q; destruct (I d Q); unfold Dw in *; lia).
  pose proof (wn_rr m m' (wn_rg P m m' R (fun d Q => proj1 (I d Q))) P2 (proj1 S')) as RQ.
  apply np_mk; [ exact RQ | exact (bw_o _ _ _ _ _ P4) | exact BZ' | exact (wn_gx m m' (wn_rg P m m' R (fun d Q => proj1 (I d Q))) W) | ].
  exists a'. split; [ lia | split; [ intros _; exact (conj (r_sd _ _ RQ) (proj2 S')) | split ] ].
  - constructor; [ exact L | | | exact (LU.calm_kd _ m m' K ltac:(cbv beta; intros; lia) A4) | left; exact (lbit_kd _ m m' K ltac:(cbv beta; intros; lia) (blv_lbit m a A5 ltac:(lia))) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; intros; lia | eassumption ]).
  - apply (cb_tail pool k0 x y z a a' t m' ltac:(tauto)). apply (cb_all pool k0 x y z True a t _ m m' K); [ unfold Dn; intros; lia | exact P7 ].
Qed.
Lemma Hoo' : 0 <= oo /\ oo + 608 <= 4294967295. Proof. exact (LU.Hoo k0 Hk0). Qed.
Lemma Nbp' : bco <> pool. Proof. ne Hco Hp. Qed.
Lemma Oh : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> is_fn G id f.
Proof. intros id f D. exact (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D). Qed.
Lemma Bh : forall id f, (prog_defmap BA.prog) ! id = Some (Gfun (Internal f)) -> is_fn G id f.
Proof. intros id f D. exact (is_fn_of lp _ _ _ (linked12_LO_beh lp H12) D). Qed.
Lemma sf_fn : is_fn G BA._save_file_get_flags save_file.f_save_file_get_flags.
Proof. refine (is_fn_of lp save_file.prog _ _ (linked12_LO_save lp H12) _). vm_compute. reflexivity. Qed.
Lemma act_fn : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error acts n = Some fn -> is_fn G f fn.
Proof.
  intros n f fn E1 E2. do 6 (destruct n as [| n]; [ cbn [Tabs.box_acts acts nth_error] in E1, E2; injection E1 as <-; injection E2 as <-; apply Bh; vm_compute; reflexivity | ]).
  destruct n; discriminate E1.
Qed.
Lemma at_of : forall a t m, PREx True a t m -> at_lid pool bco oo m a t.
Proof. intros a t m [_ _ _ P4 _ [A1 A2 A3 _ _] _]. exact (conj (bw_o _ _ _ _ _ P4) (conj A1 A3)). Qed.
Lemma np3 : forall t m t0 m' vr, 0 <= t -> PREx True 3 t m -> eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_act_3) [] t0 m' vr -> NPx 3 t m m'.
Proof.
  intros t m t0 m' vr Bt P Ev. pose proof (at_of _ _ _ P) as AT.
  destruct P as [P1 P2 P3 P4 (BL & _ & _ & Sn & W) [A1 A2 A3 A4 A5] [C1 C2 C3 C4 C5 C6 C7 C8]].
  destruct (C7 eq_refl) as (T7 & V & Gv). change (LP.by_n 3 t) with t in C5. destruct (box_rng _ _ _ Bxyz) as (Rx & Ry & Rz).
  destruct C1 as [(c & Wc & PO & AN) TH]. pose proof Wc as (W0 & _ & W2 & _).
  assert (X0 : cel m pool (oo + 160) x (x + 1)) by (pose proof (LU.pos_f _ _ 0 PO ltac:(lia)) as Q; unfold LP.posf in Q; rewrite W0 in Q; replace (oo + 160 + 4 * 0) with (oo + 160) in Q by lia; exact Q).
  assert (Z0 : cel m pool (oo + 168) z (z + 1)) by (pose proof (LU.pos_f _ _ 2 PO ltac:(lia)) as Q; unfold LP.posf in Q; rewrite W2 in Q; replace (oo + 160 + 4 * 2) with (oo + 168) in Q by lia; exact Q).
  destruct (act3_run G (Hcs lp H12) pool bco oo Hco Hoo' Nbp' ltac:(intros b Sb; ne Sb Hp)
    ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m t0 m' vr x (y - 8 * t) (y + 30 * t) z t Rx ltac:(lia) ltac:(lia) Rz AT ltac:(lia) Sn X0 C5 Z0 C4 V Gv Ev) as (R & (_ & La & Lt) & X1 & Y1 & Z1 & F1 & V1 & G1).
  destruct (bz_rg BoxUpd.P3 m m' R (bz_of m BL)) as (BZ' & S').
  assert (K : KD (fun d => ~ BoxUpd.P3 d) m m') by (apply (kd_rg _ _ m m' R); auto).
  pose proof Y1 as (fy & Ly & By). destruct (LidMove.fin_floor _ _ fy By) as (c1 & Bc & Fc).
  assert (PL' : LP.placed m' pool oo (LP.boxW x y z) (LP.boxT x y z)).
  { assert (ANc : ang_ok pool oo m' (LP.cof x c1 z 1)) by (pose proof (LU.ang_kd _ m m' _ K ltac:(unfold BoxUpd.P3; intros; lia) AN) as [Q | (_ & Q)]; [ destruct Wc as (_ & _ & _ & W3); lia | right; split; [ reflexivity | exact Q ] ]).
    constructor.
    - exists (LP.cof x c1 z 1). split; [ unfold LP.boxW, LP.cof, LP.cofe; cbn; lia | split; [ | exact ANc ] ]. unfold pos_ok. apply cases3.
      + destruct X1 as (f & L & B). exists f. split; [ replace (oo + 160 + 4 * 0) with (oo + 160) by lia; exact L | split; [ exact B | intros J; discriminate J ] ].
      + exists fy. split; [ replace (oo + 160 + 4 * 1) with (oo + 164) by lia; exact Ly | split; [ exact Fc | intros _; exact Fc ] ].
      + destruct Z1 as (f & L & B). exists f. split; [ replace (oo + 160 + 4 * 2) with (oo + 168) by lia; exact L | split; [ exact B | intros J; discriminate J ] ].
    - exact (LU.thr_kd _ m m' _ K ltac:(unfold BoxUpd.P3; intros; lia) TH). }
  assert (Go : forall a2 t2, a2 = 3 /\ t2 = t + 1 /\ t2 <= 7 \/ a2 = 4 /\ t = 7 -> CB a2 t2 m').
  { intros a2 t2 Q. constructor.
    - exact PL'.
    - intros; lia.
    - exact (LU.bst_kd _ m m' K ltac:(unfold BoxUpd.P3; intros; lia) C3).
    - exact F1.
    - assert (E : LP.by_n a2 t2 = t + 1) by (destruct Q as [(-> & -> & _) | (-> & ->)]; reflexivity). rewrite E.
      exists fy. split; [ exact Ly | apply (fin_le _ _ _ _ _) with (3 := By); lia ].
    - intros h. apply (LU.cl_kd _ m m' 360 y y K); [ unfold BoxUpd.P3; intros; lia | exact (C6 h) ].
    - intros E. split; [ lia | exact (conj V1 G1) ].
    - exact (LU.nd_kd _ m m' K ltac:(unfold BoxUpd.P3; intros; lia) C8). }
  assert (RQ : RR m m') by (apply wn_rr; [ apply (wn_rg _ m m' R); unfold BoxUpd.P3, Dw; intros; lia | exact P2 | exact (proj1 S') ]).
  apply np_mk; [ | exact (bw_o _ _ _ _ _ P4) | exact BZ' | apply (wn_gx m m'); [ apply (wn_rg _ m m' R); unfold BoxUpd.P3, Dw; intros; lia | exact W ] | ].
  - exact RQ.
  - exists (if t =? 7 then 4 else 3). split; [ destruct (t =? 7); lia | split; [ intros _; exact (conj (r_sd _ _ RQ) (proj2 S')) | split ] ].
    + constructor; [ exact La | | exact Lt | exact (LU.calm_kd _ m m' K ltac:(unfold BoxUpd.P3; intros; lia) A4)
      | left; exact (lbit_kd _ m m' K ltac:(unfold BoxUpd.P3; intros; lia) (blv_lbit m 3 A5 ltac:(lia))) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; unfold BoxUpd.P3; intros; lia | eassumption ]).
    + unfold tailc. destruct (Z.eqb_spec t 7) as [E | E]; cbn [Z.eqb Pos.eqb]; apply Go; [ right; auto | left ].
      destruct (Z.ltb_spec t 1073741823); lia.
Qed.
Lemma hb_of : forall m, TabDef.TABS G m -> hbx G pool m.
Proof.
  intros m TB. destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog BA._sExclamationBoxHitbox (Gvar BA.v_sExclamationBoxHitbox) (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (bh & Sb).
  assert (I : exists l, In (BA._sExclamationBoxHitbox, Init_int32 (Int.repr 512) :: l) TabDef.tini_tab)
    by (eexists; unfold TabDef.tini_tab; cbn [In gvar_init BA.v_sExclamationBoxHitbox]; tauto).
  destruct I as (l & I). destruct (Tabs.tini_in _ _ I) as (It & E). destruct (TB _ bh It Sb) as (LI & _). rewrite E in LI.
  destruct LI as (L0 & _).
  exists bh, (Int.repr 512). split; [ exact Sb | split; [ ne Sb Hp | split; [ exact L0 | vm_compute; reflexivity ] ] ].
Qed.
Lemma np2 : forall t m t0 m' vr, 0 <= t <= Int.max_signed -> PREx True 2 t m -> MS pool BB k0 m -> scales pool oo m 2 ->
  eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_act_2) [] t0 m' vr -> NPx 2 t m m'.
Proof.
  intros t m t0 m' vr Bt P M SC Ev. pose proof (at_of _ _ _ P) as (Lc & _).
  destruct P as [P1 P2 P3 P4 (BL & Mm & TB & _ & W) [A1 A2 A3 A4 A5] [C1 C2 C3 C4 C5 C6 C7 C8]].
  destruct (act2_run lp H12 Hsq Hsv pool bco PB Hp Hco Gl no so bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp k0 Hk0 BB SBB x y z m t0 m' vr t Bxyz Bt Mm (gv_m m P1) M BL C1 SC)
    as (a' & [J1 J2 J3 J4 J5 J6 J7] & Ha & PL & SC' & R & BZ' & S'); [ | exact (hb_of m TB) | exact Ev | ].
  { eexists. eexists. split; [ exact (Build_bcs pool bco oo m 2 t y _ _ Lc A1 A3 C3 C5 (C6 I) C8) | ]. intros N. unfold LP.by_n. cbn [Z.eqb Z.leb Z.compare Pos.eqb Pos.compare Pos.compare_cont].
    destruct (Z.eqb_spec t 0) as [E | _]; [ destruct (N E) | ]. cbn [negb andb orb]. lia. }
  assert (R' : fr Wn m m').
  { refine (fr_impl _ _ _ _ _ R). intros b q _ [(E & D) | Q]; [ left; split; [ exact E | ] | right; exact Q ].
    unfold Pa2, BoxAct2.P2, Ph, Pvs, Pld in D. unfold Dw. lia. }
  assert (K : KD (fun d => 116 <= d < 118 \/ 184 <= d < 188 \/ 396 <= d < 400) m m').
  { apply (kd_ow pool k0 _ _ m m' R). intros b q [(_ & D) | [E | [E | [E | E]]]] E1 D1; [ | exact (Gl _ _ Hp (eq_trans (eq_sym E1) (proj1 E))) | .. ].
    - unfold Pa2, BoxAct2.P2, Ph, Pvs, Pld in D. lia.
    - revert E1. rewrite E. ne Sna Hp.
    - revert E1. rewrite E. ne Ssa Hp.
    - revert E1. rewrite E. ne Sdp Hp. }
  assert (Go : forall a2 t2, a2 = 2 /\ t2 <> 0 \/ a2 = 3 /\ t2 = 0 /\ LP.cl m' pool (oo + 176) 0 30 /\ LP.cl m' pool (oo + 228) (-8) 0 -> CB a2 t2 m').
  { intros a2 t2 Q. constructor.
    - exact PL.
    - intros; exact SC'.
    - exact J4.
    - apply (LU.cl_kd _ m m' 184 0 0 K); [ intros; lia | exact C4 ].
    - assert (E : LP.by_n a2 t2 = 0) by (destruct Q as [(-> & N) | (-> & -> & _)]; [ | reflexivity ]; unfold LP.by_n; destruct (Z.eqb_spec t2 0) as [E | _]; [ destruct (N E) | reflexivity ]).
      rewrite E. replace (y - 8 * 0) with y by lia. replace (y + 30 * 0) with y by lia. exact J5.
    - intros _. exact J6.
    - intros E. destruct Q as [(E1 & _) | (_ & -> & V)]; [ lia | split; [ lia | exact V ] ].
    - exact J7. }
  apply np_mk; [ exact (wn_rr m m' R' P2 S') | exact Lc | exact BZ' | exact (wn_gx m m' R' W) | ].
  exists a'. split; [ lia | split; [ intros; lia | split ] ].
  - constructor; [ exact J2 | | exact J3 | exact (LU.calm_kd _ m m' K ltac:(cbv beta; intros; lia) A4)
      | left; exact (lbit_kd _ m m' K ltac:(cbv beta; intros; lia) (blv_lbit m 2 A5 ltac:(lia))) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; intros; lia | eassumption ]).
  - unfold tailc. destruct Ha as [-> | (-> & V)]; cbn [Z.eqb Pos.eqb]; apply Go; [ left | right; auto ]. split; [ reflexivity | ]. destruct (Z.ltb_spec t 1073741823); lia.
Qed.
(* the actions that spawn: 1 and 4.  D2: what every walked callee keeps of
   the box; Dc: what the whole action keeps *)
Definition D2 (d : Z) : Prop := 24 <= d < 96 \/ 104 <= d < 140 \/ 144 <= d < 392 \/ 396 <= d < 608.
Definition Dc (d : Z) : Prop := D2 d /\ ~ 116 <= d < 118 /\ ~ 156 <= d < 160 /\ ~ 332 <= d < 336.
Notation flag m := (LP.calm m pool oo).
Definition Ix (a : mem) : Prop := Wd a /\ BZ a /\ HK m0 a.
Definition Rx (a b : mem) : Prop := RR a b /\ KD Dc a b /\ (LP.bstill a pool oo -> LP.bstill b pool oo) /\ (flag a -> flag b) /\ forall obj, SurfMore.SM G obj a b.
Definition Kx (a b : mem) : Prop := Rx a b /\ KD D2 a b.
Lemma rr_r : forall a, HK m0 a -> RR a a.
Proof. intros a K. apply wn_rr; [ apply fr_refl | exact K | split; [ auto | split; [ auto | apply SurfMore.sm_r ] ] ]. Qed.
Lemma rx_t : forall a b c, Rx a b -> Rx b c -> Rx a c.
Proof. intros a b c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). split; [ exact (rr_t _ _ _ A1 B1) | split; [ intros ch d v Q L; exact (B2 ch d v Q (A2 ch d v Q L)) | split; [ auto | split; [ auto | intros obj; exact (SurfMore.sm_t _ _ _ _ _ (A5 obj) (B5 obj)) ] ] ] ]. Qed.
(* a walked callee *)
Notation WI a b := (SpawnWalk.WInv lp pool bco la fl gol k0 (Mem.nextblock a) (SpawnHold.trk k0 rs) (nth 9 rs []) (nth 4 rs []) b).
Notation WR W a b := (SpawnWalk.WRel lp pool k0 (Mem.nextblock a) (SpawnHold.trk k0 rs) W a b).
Lemma kd_w : forall (W : list (Z * Z)) (D : Z -> Prop) a b, Wd a -> WR W a b -> (forall i, D i -> exists r, In r W /\ fst r <= i < snd r) -> KD D a b.
Proof.
  intros W D a b (N & _) R C ch d v H L.
  refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 (proj2 R)) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N) _) L).
  intros zz Hz. split; [ reflexivity | right ]. change ObjWorld.OSZ with OSZ in Hz. destruct (C (zz - oo) (H (zz - oo) ltac:(lia))) as (r & Ir1 & Hr). exists r. split; [ exact Ir1 | ]. change ObjWorld.OSZ with OSZ. lia.
Qed.
Lemma ixk : forall W a b, Ix a -> WI a b -> WR W a b -> (forall i, D2 i -> exists r, In r W /\ fst r <= i < snd r) -> (LP.bstill a pool oo -> LP.bstill b pool oo) -> Ix b /\ Kx a b.
Proof.
  intros W a b (Sa & (lo & n & ac & B1 & B2 & B3 & L) & Ka) I R C St. unfold NP_CAP, SP_CAP in *.
  pose proof (SpawnHold.keep_hk lp pool bco la fl gol PB no so Hp k0 rs m0 Vr W a b Sa I R) as H.
  destruct (SpawnHold.keep_sd lp pool PB no so Hp Gl k0 rs bnp bsp bna bsa bdp lo Snp Ssp Sna Ssa Sdp LY W a b n ac ltac:(lia) R ltac:(lia) B3 L) as (L' & Sd & Sm).
  pose proof (kd_w W D2 a b Sa R C) as K.
  split; [ split; [ exact (SpawnHold.spw_back _ _ _ _ _ _ _ _ _ _ I (proj1 Sa)) | split; [ exists lo, n, ac; auto | exact (hk_t _ _ _ _ _ _ _ _ _ _ _ Ka H) ] ] | ].
  split; [ | exact K ]. split; [ | split; [ | split; [ exact St | split; [ | exact Sm ] ] ] ].
  - constructor; [ exact (Mem.unchanged_on_nextblock _ _ _ (proj1 R)) | exact H | exact (conj Sd (proj2 (proj2 R))) | | | ].
    + intros L0. exact (SpawnHold.keep_gl lp pool Hp k0 rs W a b _ _ _ _ _ R Hco eq_refl L0).
    + intros ch q v L0. exact (SpawnHold.keep_gl lp pool Hp k0 rs W a b _ _ _ _ _ R Hcc eq_refl L0).
    + intros ch d v Q L0. apply (K ch d v); [ | exact L0 ]. intros i Hi. specialize (Q i Hi). unfold D2. lia.
  - intros ch d v Q L0. apply (K ch d v); [ | exact L0 ]. intros i Hi. exact (proj1 (Q i Hi)).
  - exact (LU.calm_kd D2 a b K ltac:(unfold D2; intros; lia)).
Qed.
Lemma still_w : forall W a b, Wd a -> WR W a b -> (forall i, 140 <= i < 144 -> exists r, In r W /\ fst r <= i < snd r) -> LP.bstill a pool oo -> LP.bstill b pool oo.
Proof. intros W a b Sa R C (f & L & E). exists f. split; [ exact (kd_w W (fun i => 140 <= i < 144) a b Sa R C Mint32 140 _ ltac:(cbn [size_chunk]; intros; lia) L) | exact E ]. Qed.
Lemma cov0s : forall i, D2 i \/ 140 <= i < 144 -> exists r, In r SpawnHold.W0s /\ fst r <= i < snd r.
Proof.
  intros i D. unfold D2 in D. destruct (Z_lt_le_dec i 96); [ exists (16, 96) | destruct (Z_lt_le_dec i 392); [ exists (104, 392) | exists (396, 608) ] ];
    (split; [ cbn; tauto | cbn [fst snd]; lia ]).
Qed.
Lemma cov0 : forall i, D2 i -> exists r, In r SpawnHold.W0 /\ fst r <= i < snd r.
Proof.
  intros i D. unfold D2 in D. destruct (Z_lt_le_dec i 96); [ exists (16, 96) | destruct (Z_lt_le_dec i 140); [ exists (104, 140) | destruct (Z_lt_le_dec i 392); [ exists (144, 392) | exists (396, 608) ] ] ];
    (split; [ cbn; tauto | cbn [fst snd]; lia ]).
Qed.
Lemma cov1 : forall i, D2 i \/ 140 <= i < 144 -> exists r, In r SpawnHold.W1 /\ fst r <= i < snd r.
Proof. intros i D. unfold D2 in D. destruct (Z_lt_le_dec i 96); [ exists (24, 96) | exists (104, 608) ]; (split; [ cbn; tauto | cbn [fst snd]; lia ]). Qed.
Notation AKW W a := (SpawnWalk.akw lp pool bco k0 (Mem.nextblock a) (SpawnHold.trk k0 rs) W).
Lemma cal_s : forall i p f fn ks, nth_error ObjTable.lprogs i = Some p -> (prog_defmap p) ! f = Some (Gfun (Internal fn)) -> LinkWalk.a_find f (SpawnHold.tof SpawnHold.stab) = Some ks ->
  forall a va t b vr, Ix a -> eval_funcall function_entry2 G a (Internal fn) va t b vr -> Forall2 (AKW SpawnHold.W0s a) ks va -> Ix b /\ Kx a b.
Proof.
  intros i p f fn ks Hn D Af a va t b vr IA Ev Hv. pose proof IA as ((N & WA) & _).
  destruct (SymbolicLinking.linkorder_resolves_funct lp p f fn (ObjKit.oLO lp H12 i p Hn) D) as (bf & Sf & Ff).
  destruct (SpawnHold.s_tab_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock a) N _ _ _ (SpawnHold.trk0 k0 rs) f ks Af bf _ Sf Ff a va t b vr Ev Hv WA) as (I' & R & _).
  apply (ixk SpawnHold.W0s a b IA I' R); [ intros zz Dz; apply cov0s; auto | apply (still_w SpawnHold.W0s a b (proj1 IA) R); intros zz Dz; apply cov0s; auto ].
Qed.
Lemma cal_m : forall a v t b vr, Ix a -> eval_funcall function_entry2 G a (Internal OH.f_cur_obj_set_model) [v] t b vr -> Ix b /\ Kx a b.
Proof.
  intros a v t b vr IA Ev. pose proof IA as ((N & WA) & _).
  destruct (SymbolicLinking.linkorder_resolves_funct lp OH.prog OH._cur_obj_set_model OH.f_cur_obj_set_model (linked12_LO_object_helpers lp H12) ltac:(vm_compute; reflexivity)) as (bf & Sf & Ff).
  destruct (SpawnHold.m_tab_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock a) N _ _ _ (SpawnHold.trk0 k0 rs) OH._cur_obj_set_model [LinkWalk.any] ltac:(vm_compute; reflexivity) bf _ Sf Ff a _ t b vr Ev
    ltac:(constructor; [ exact I | constructor ]) WA) as (I' & R & _).
  apply (ixk SpawnHold.W1 a b IA I' R); [ intros zz Dz; apply cov1; auto | apply (still_w SpawnHold.W1 a b (proj1 IA) R); intros zz Dz; apply cov1; auto ].
Qed.
Lemma cal_c : forall tb, Genv.find_symbol G BA._sExclamationBoxContents = Some tb -> forall a v t b vr, Ix a ->
  eval_funcall function_entry2 G a (Internal BA.f_exclamation_box_spawn_contents) [Vptr tb Ptrofs.zero; v] t b vr -> Ix b /\ Kx a b.
Proof.
  intros tb Stb a v t b vr IA Ev. pose proof IA as ((N & WA) & _).
  destruct (SymbolicLinking.linkorder_resolves_funct lp BA.prog BA._exclamation_box_spawn_contents BA.f_exclamation_box_spawn_contents (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (bf & Sf & Ff).
  destruct (SpawnHold.contents_w lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock a) N _ _ _ (SpawnHold.trk0 k0 rs) tb Stb bf _ Sf Ff a _ t b vr Ev
    ltac:(constructor; [ exists tb; auto | constructor; [ exact I | constructor ] ]) WA) as (I' & R & St).
  apply (ixk SpawnHold.W0 a b IA I' R cov0). intros (f & L & E). destruct (St f L) as (f' & L' & [-> | ->]); [ exists f; auto | ].
  eexists. split; [ exact L' | ]. rewrite Int.and_or_distrib_l, E. vm_compute. reflexivity.
Qed.
(* an own-slot step *)
Lemma own_ix : forall (P : Z -> Prop) a b, fr (Rg pool oo P) a b -> (forall d, P d -> 2 <= d < 4 \/ 116 <= d < 118 \/ 156 <= d < 160 \/ 332 <= d < 336) -> (flag a -> flag b) -> Ix a -> Ix b /\ Rx a b.
Proof.
  intros P a b F C Fl (Sa & Ba & Ka). destruct (bz_rg P a b F Ba) as (Bb & Sd).
  pose proof (wn_rr a b (wn_rg P a b F ltac:(intros d Q; specialize (C d Q); unfold Dw; lia)) Ka (proj1 Sd)) as R.
  split.
  - split; [ | split; [ exact Bb | exact (hk_t _ _ _ _ _ _ _ _ _ _ _ Ka (r_hk _ _ R)) ] ].
    apply (SpawnHold.spw_own lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc a b Hcc); [ | exact Sa ].
    refine (fr_impl _ _ _ _ _ F). intros q zz _ (E & Q). right. split; [ exact E | ]. exists (zz - oo). specialize (C _ Q). change ObjWorld.OSZ with OSZ. lia.
  - split; [ exact R | split; [ | split; [ | split; [ exact Fl | exact (proj2 Sd) ] ] ] ].
    + apply (kd_rg P _ a b F). intros d (D & D') Q. specialize (C d Q). unfold D2 in D. lia.
    + intros (f & L & E). exists f. split; [ | exact E ].
      apply (kd_rg P (fun d => 140 <= d < 144) a b F ltac:(intros d D Q; specialize (C d Q); cbv beta in *; lia) Mint32 140 _ ltac:(cbn [size_chunk]; intros; lia) L).
Qed.
Lemma own_row : forall a b, fr (Rg pool oo BoxSpawn.Pow) a b -> Ix a -> Ix b /\ Rx a b.
Proof.
  intros a b F IA. apply (own_ix _ a b F); [ unfold BoxSpawn.Pow; intros; lia | | exact IA ].
  exact (LU.calm_kd _ a b (kd_rg _ (fun d => 116 <= d < 118) a b F ltac:(unfold BoxSpawn.Pow; intros; cbv beta in *; lia)) (fun d D => D)).
Qed.
Lemma Na : forall a fn t m t0 m' vr, a = 1 /\ fn = BA.f_exclamation_box_act_1 \/ a = 4 /\ fn = BA.f_exclamation_box_act_4 -> 0 <= t <= Int.max_signed ->
  PREx True a t m -> eval_funcall function_entry2 G m (Internal fn) [] t0 m' vr -> NPx a t m m'.
Proof.
  intros a fn t m t0 m' vr C Bt P Ev. pose proof (at_of _ _ _ P) as AT. pose proof P as [P1 P2 P3 P4 (BL & _ & _ & _ & W) [A1 A2 A3 A4 A5] P7].
  assert (IM : Ix m) by exact (conj W (conj (bz_of m BL) P2)).
  assert (Go : (Ix m' /\ Rx m m' /\ exists a', (a = 1 /\ (a' = 1 \/ a' = 2) \/ a = 4 /\ (a' = 4 \/ a' = 5)) /\ Mem.load Mint32 m' pool (oo + 332) = Some (Vint (Int.repr a')) /\ (KD Dc m m' -> LP.blv m' pool oo a'))).
  { destruct A4 as (g6 & L6 & Z6).
    assert (Sbl : forall g v, (prog_defmap BA.prog) ! g = Some v -> exists b, Genv.find_symbol G g = Some b) by (intros g v D; exact (SymbolicLinking.linkorder_resolves_symbol lp BA.prog g v (linked12_LO_beh lp H12) D)).
    destruct C as [(-> & ->) | (-> & ->)].
    - destruct (SymbolicLinking.linkorder_resolves_symbol lp behavior_data.prog behavior_data._bhvRotatingExclamationMark (Gvar behavior_data.v_bhvRotatingExclamationMark) (linked12_LO_behavior_data lp H12) ltac:(vm_compute; reflexivity)) as (rb & Srb).
      destruct (BoxSpawn.act1_run G (Hcs lp H12) pool bco oo Hco Hoo' Nbp' ltac:(apply Oh; vm_compute; reflexivity) sf_fn (sfg_run G) OH.f_cur_obj_set_model OH.f_spawn_object
        ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) Ix Kx (fun a b => Rx a b \/ a = b)) with (rb := rb) (m := m) (g6 := Vint g6) (t0 := t0) (t := t) (m' := m') (vr := vr) as (Q1 & Q2 & a' & Q3 & Q4 & Q5); try assumption; auto.
      + intros a b c [X | ->] [Y | ->]; auto. left. exact (rx_t _ _ _ X Y).
      + intros a b (X & _). auto.
      + intros a b F IA. destruct (own_row a b F IA). auto.
      + intros a b (X & _). exact (r_cur _ _ (proj1 X)).
      + intros a b ch d v (_ & K) D1 L. apply (K ch d v); [ unfold D2; intros; lia | exact L ].
      + intros ma v1 v2 t1 mb vr1 IA E. apply (cal_s 21 OH.prog OH._spawn_object OH.f_spawn_object _ eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ma _ t1 mb vr1 IA E).
        constructor; [ exact I | constructor; [ exact I | constructor; [ | constructor ] ] ]. exists behavior_data._bhvRotatingExclamationMark, rb. split; [ cbn; tauto | auto ].
      + exact cal_m.
      + split; [ exact Q1 | split; [ destruct Q2 as [Q2 | <-]; [ exact Q2 | split; [ exact (rr_r m P2) | split; [ intros ch d v _ L; exact L | split; [ auto | split; [ auto | intros; apply SurfMore.sm_r ] ] ] ] ] | exists a' ] ].
        split; [ left; auto | split; [ exact Q4 | intros _; left ] ]. destruct (blv_lbit m 1 A5 ltac:(lia)) as (g7 & L7 & Z7). exists g7. split; [ congruence | exact Z7 ].
    - destruct (Sbl BA._sExclamationBoxContents _ ltac:(vm_compute; reflexivity)) as (tb & Stb).
      destruct (BoxSpawn.act4_run G (Hcs lp H12) pool bco oo Hco Hoo' Nbp' ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
        BA.f_exclamation_box_spawn_contents BA.f_spawn_mist_particles_variable BA.f_spawn_triangle_break_particles spawn_sound.f_create_sound_spawner
        ltac:(apply Bh; vm_compute; reflexivity) ltac:(apply Bh; vm_compute; reflexivity) ltac:(apply Bh; vm_compute; reflexivity)
        (is_fn_of lp spawn_sound.prog spawn_sound._create_sound_spawner spawn_sound.f_create_sound_spawner (ObjKit.oLO lp H12 46 spawn_sound.prog eq_refl) ltac:(vm_compute; reflexivity)) Ix Kx (fun a b => Rx a b \/ a = b)) with (tb := tb) (m := m) (g6 := Vint g6) (t0 := t0) (t := t) (m' := m') (vr := vr) as (Q1 & Q2 & a' & Q3 & Q4); try assumption; auto.
      + intros a b c [X | ->] [Y | ->]; auto. left. exact (rx_t _ _ _ X Y).
      + intros a b (X & _). auto.
      + intros a b F IA. destruct (own_row a b F IA). auto.
      + intros a b F G1 IA. destruct (own_ix _ a b F ltac:(intros d Q; hnf in Q; lia) (fun _ => G1) IA). auto.
      + intros a b (X & _). exact (r_cur _ _ (proj1 X)).
      + intros a b ch d v (_ & K) D1 L. apply (K ch d v); [ unfold D2; intros; lia | exact L ].
      + exact (cal_c tb Stb).
      + intros ma v1 v2 v3 t1 mb vr1 IA E. apply (cal_s 9 BA.prog BA._spawn_mist_particles_variable _ _ eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ma _ t1 mb vr1 IA E).
        repeat (constructor; [ exact I | ]). constructor.
      + intros ma v1 v2 v3 v4 t1 mb vr1 IA E. apply (cal_s 9 BA.prog BA._spawn_triangle_break_particles _ _ eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ma _ t1 mb vr1 IA E).
        repeat (constructor; [ exact I | ]). constructor.
      + intros ma v1 t1 mb vr1 IA E. apply (cal_s 46 spawn_sound.prog BA._create_sound_spawner _ _ eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ma _ t1 mb vr1 IA E).
        repeat (constructor; [ exact I | ]). constructor.
      + split; [ exact Q1 | split; [ destruct Q2 as [Q2 | <-]; [ exact Q2 | split; [ exact (rr_r m P2) | split; [ intros ch d v _ L; exact L | split; [ auto | split; [ auto | intros; apply SurfMore.sm_r ] ] ] ] ] | exists a' ] ].
        destruct Q3 as [(-> & Q3) | (-> & Q5 & p & Lp & Bp)]; (split; [ right; auto | split; [ exact Q4 | intros K ] ]); [ right; exact (conj eq_refl Q3) | left ].
        destruct A5 as [(g7 & L7 & Z7) | (_ & q & Lq & Bq)]; [ exists g7; split; [ congruence | exact Z7 ] | exfalso ].
        pose proof (K Mint32 324 _ ltac:(cbn [size_chunk]; unfold Dc, D2; intros; lia) Lq) as Lq'. rewrite Lp in Lq'. injection Lq' as ->. lia. }
  clear Ev C. destruct Go as ((Wx & Bz & _) & (R & K & St & Fl & Sm) & a' & Ha & La & Bv).
  apply np_mk; [ exact R | exact (bw_o _ _ _ _ _ P4) | exact Bz | exact (wd_gx _ Wx) | ]. exists a'. split; [ lia | split; [ intros _; exact (conj (r_sd _ _ R) Sm) | split ] ].
  - constructor; [ exact La | | | exact (Fl A4) | exact (Bv K) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; unfold Dc, D2; intros; lia | eassumption ]).
  - apply (cb_tail pool k0 x y z a a' t m'); [ tauto | ].
    apply (cb_kd pool k0 x y z True True a t m m'); [ | exact (St (c_fl _ _ _ _ _ _ _ _ _ P7)) | | exact P7 ].
    + intros ch d v Q L. apply (K ch d v); [ | exact L ]. intros i Hi. specialize (Q i Hi). unfold Dn in Q. unfold Dc, D2. lia.
    + intros h. apply (LU.cl_kd _ m m' 360 y y K); [ unfold Dc, D2; intros; lia | exact (c_h _ _ _ _ _ _ _ _ _ P7 h) ].
Qed.
Lemma nat_ok : forall m t0 m' vr a t, 0 <= a <= 5 -> 0 <= t <= Int.max_signed -> PREx True a t m -> MS pool BB k0 m ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_exclamation_box_loop) [] t0 m' vr -> NPx a t m m'.
Proof.
  intros m t0 m' vr a t Ba Bt P M Ev. pose proof P as [Q1 Q2 Q3 Q4 (_ & _ & TB & _) [A1 A2 A3 A4 A5] [C1 C2 C3 C4 C5 C6 C7 C8]].
  pose proof (bw_o _ _ _ _ _ Q4) as Lc.
  assert (Sbt : exists bt, Genv.find_symbol G BA._sExclamationBoxActions = Some bt).
  { exact (SymbolicLinking.linkorder_resolves_symbol lp BA.prog _ (Gvar BA.v_sExclamationBoxActions) (linked12_LO_beh lp H12) dm_acts). }
  destruct Sbt as (bt & Sbt).
  destruct (loop_split G (Hcs lp H12) pool bco bt oo Hco Sbt Hoo' Nbp' ltac:(ne Sbt Hp) act_fn ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m a t0 m' vr Lc A1 Ba TB (gv_m m Q1 _ _ Sbt) Ev) as (mm & fn & t1 & vr1 & R & SC & An & Er).
  assert (Ro : fr OWR m mm) by (refine (fr_impl _ _ _ _ _ R); intros b q _ (E & D); right; split; [ exact E | unfold Psc in D; lia ]).
  assert (K : KD (fun d => ~ Psc d) m mm) by (apply (kd_rg _ _ m mm R); auto).
  assert (Pm : PREx True a t mm).
  { apply (pre_ow lp pool la bco bcc PB no so Hp Hl Hco Hcc Gl k0 rs x y z m0 Vr Ir GLs gss True True a t m mm Ro P).
    - constructor; [ | | | exact (LU.calm_kd _ m mm K ltac:(unfold Psc; intros; lia) A4)
        | exact (LU.blv_kd pool k0 _ m mm _ K ltac:(unfold Psc; intros; lia) A5) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; unfold Psc; intros; lia | eassumption ]).
    - constructor.
      + destruct C1 as [(c & Wc & PO & AN) TH]. constructor.
        * exists c. split; [ exact Wc | split; [ | exact (LU.ang_kd _ m mm _ K ltac:(unfold Psc; intros; lia) AN) ] ]. exact (LU.pos_kd _ m mm _ K ltac:(unfold Psc; intros; lia) PO).
        * exact (LU.thr_kd _ m mm _ K ltac:(unfold Psc; intros; lia) TH).
      + intros _ _. exact SC.
      + exact (LU.bst_kd _ m mm K ltac:(unfold Psc; intros; lia) C3).
      + apply (LU.cl_kd _ m mm 184 0 0 K); [ unfold Psc; intros; lia | exact C4 ].
      + apply (LU.cl_kd _ m mm 164 _ _ K); [ unfold Psc; intros; lia | exact C5 ].
      + intros h. apply (LU.cl_kd _ m mm 360 y y K); [ unfold Psc; intros; lia | exact (C6 h) ].
      + intros E. destruct (C7 E) as (T & V & Gv). split; [ exact T | split ];
          [ apply (LU.cl_kd _ m mm 176 _ _ K) | apply (LU.cl_kd _ m mm 228 _ _ K) ]; first [ assumption | unfold Psc; intros; lia ].
      + exact (LU.nd_kd _ m mm K ltac:(unfold Psc; intros; lia) C8). }
  assert (Mm : MS pool BB k0 mm) by (apply (K Mint32 536 _); [ cbn [size_chunk]; unfold Psc; intros; lia | exact M ]).
  destruct (gss m mm Q1 Ro (p_gl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P)) as (_ & S0).
  apply (np_pre a t m mm m'); [ apply wn_rr; [ apply (wn_rg _ m mm R); unfold Psc, Dw; intros; lia | exact Q2 | exact (proj1 S0) ] | exact S0 | exact Lc | ].
  assert (AT : at_lid pool bco oo mm a t) by exact (at_of a t mm Pm).
  assert (Ca : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5) by lia.
  destruct Ca as [-> | [-> | [-> | [-> | [-> | ->]]]]]; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add acts nth_error] in An; injection An as <-.
  - destruct (act0_run G (Hcs lp H12) pool bco oo Hco Hoo' Nbp' sf_fn mm t1 t m' vr1 AT Er) as (R1 & a' & Ha & L).
    apply (np_own P05 0 a' t mm m' Pm R1); [ unfold Dw; intros; lia | exact L | left; auto ].
  - exact (Na 1 _ t mm t1 m' vr1 (or_introl (conj eq_refl eq_refl)) Bt Pm Er).
  - exact (np2 t mm t1 m' vr1 Bt Pm Mm SC Er).
  - exact (np3 t mm t1 m' vr1 (proj1 Bt) Pm Er).
  - exact (Na 4 _ t mm t1 m' vr1 (or_intror (conj eq_refl eq_refl)) Bt Pm Er).
  - destruct (act5_run G (Hcs lp H12) pool bco oo Hco Hoo' Nbp' mm t1 t m' vr1 AT Er) as (R1 & a' & Ha & L).
    apply (np_own P05 5 a' t mm m' Pm R1); [ unfold Dw; intros; lia | exact L | right; right; auto ].
Qed.
End HOME.

(* ---- 5. the whole update ---- *)
Variable gmo : block.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis PBv : Mem.valid_block m0 PB.
Theorem box_hold_ok : vm_ok G pool m0 k0 -> runs G pool m0 k0 BOXS = true -> BW lp pool bco k0 m0 -> GLs m0 ->
  (forall l, rd_lid m0 pool k0 = Some l -> l_off l = 32 -> MS pool BB k0 m0) ->
  (forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m0 pool (j * OSZ + O_CMD) = Some (Vptr b o)) ->
  (exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km)) ->
  cam_ok lp PB no so m0 ->
  forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> LP.holdp G m0 ->
  LP.holdp G m' /\ Hk lp pool la PB no so rs k0 m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v)
    /\ (lbit pool k0 m' \/ forall obj, SurfMore.SM G obj m0 m') /\ (same_scr pool k0 m0 m' /\ ListRel.LSR G k0 m0 m') /\ BZ m' /\ SpawnWalk.GFP lp m'.
Proof.
  intros V R B Gs M Vc Vm Vk. exact (box_hold lp H12 Hsq pool la gmo bco bcc PB BB no so Hp Hl Hmo Hco Hcc SBB Gl k0 rs m0 Vr Ir gv PBv GLs BZG gss gxg
    nat_ok V R B Gs M Vc Vm Vk).
Qed.
End NAT.
