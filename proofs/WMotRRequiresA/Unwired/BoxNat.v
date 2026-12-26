(* ======================================================================= *)
(* BoxNat.v -- the exclamation box's loop native gives what BoxHold asks     *)
(* (NP), from its actions' runs.                                             *)
(*   nosto      a body of reads leaves the memory as it was                  *)
(*   act0_run, act5_run   actions 0 and 5: two cells, and the next action    *)
(*   RR         what a stretch of the native keeps (transitive); wn_rr: any  *)
(*              frame inside the slot and the surface lists                  *)
(*   nat_ok     BoxHold's Nat; actions 1 and 4 (the spawns) are premises     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions save_file.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep FpuFloor FpuValue Tabs TabDef SndXc WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj Unwired.SurfLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxUpd BoxAct2 BoxLoad BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd LidMove LidSurf.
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
  intros a a' t m T [C1 C2 C3 C4 (f & L5 & F5) C6 C7].
  assert (Go : forall a2 t2, (a2 = 1 \/ a2 = 2 /\ t2 = 0 \/ a2 = 4 \/ a2 = 5) -> LP.by_n a t <= LP.by_n a2 t2 -> Cb pool k0 x y z True a2 t2 m).
  { intros a2 t2 Q B. constructor; [ exact C1 | intros; lia | exact C3 | exact C4 | | exact C6 | intros; lia ].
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
Notation HK := (Hk lp pool la PB rs k0).
Notation SD := (SDk lp pool k0).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation OWR := (Ow pool bcc k0).
Notation BD := (BLD lp PB no so bnp bsp bna bsa bdp).
Notation BZ := (BLS lp PB no so bnp bsp bna bsa bdp).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
(* the world the spawning actions ask of the entry *)
Variable Wd : mem -> Prop.
Hypothesis Wow : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr OWR m m' -> Wd m -> Wd m'.
Definition GLs (m : mem) : Prop := BD m /\ mesh_ok G BOXM BOXL m /\ TabDef.TABS G m /\ sine_ok G m /\ Wd m.

(* the lists' frame rules *)
Lemma gl_ap : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ldr = false -> b <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some b.
Proof.
  intros id b S N. split; [ exact (Gl _ _ S) | ]. intros g I Sg. pose proof (Genv.genv_vars_inj G _ _ Sg S) as E. subst g.
  assert (Q : existsb (Pos.eqb id) ldr = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.
Lemma lst_q : forall F m m' lo n a, apart G PB F -> 0 <= lo <= n -> n <= NP_CAP -> 0 <= a <= SP_CAP -> fr F m m' ->
  lst G PB no so bnp bsp bna bsa bdp lo m n a -> lst G PB no so bnp bsp bna bsa bdp lo m' n a /\ SD m m'.
Proof.
  intros F m m' lo n a A B1 B2 B3 R L. unfold NP_CAP, SP_CAP in *.
  destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp _ m m' n a ltac:(lia) B3 A L R) as (L' & Q1 & Q2).
  split; [ exact L' | split; [ exact Q1 | intros k _ _; exact (Q2 pool k) ] ].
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
Lemma gss : forall m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr OWR m m' -> GLs m -> GLs m' /\ SD m m'.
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
Lemma gxx : forall F m m', quiet lp PB F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> BZ m -> BZ m' /\ SD m m'.
Proof.
  intros F m m' Q _ R (lo & n & a & B1 & B2 & B3 & L).
  destruct (lst_q F m m' lo n a) as (L' & D); try assumption.
  - intros b q I. destruct (Q b q I) as (N & J). split; [ exact N | ]. intros g Ig Sg. pose proof (J g Sg) as K.
    assert (C : forallb (fun g => negb (existsb (Pos.eqb g) rooms1)) ldr = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) C g Ig) as C1. cbv beta in C1. apply negb_true_iff in C1.
    assert (Q1 : existsb (Pos.eqb g) rooms1 = true) by (apply existsb_exists; exists g; split; [ exact K | apply Pos.eqb_refl ]). congruence.
  - split; [ exists lo, n, a; auto | exact D ].
Qed.

(* what a stretch of the native keeps *)
Record RR (m m' : mem) : Prop := {
  r_nb : Ple (Mem.nextblock m) (Mem.nextblock m'); r_hk : HK m m'; r_sd : SD m m'; r_cur : cur m -> cur m';
  r_cc : forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v;
  r_kd : KD (fun d => 460 <= d < 500 \/ 524 <= d < 528) m m' }.
Lemma rr_t : forall a b c, RR a b -> RR b c -> RR a c.
Proof.
  intros a b c [A1 A2 A3 A4 A5 A6] [B1 B2 B3 B4 B5 B6]. constructor; [ exact (Ple_trans _ _ _ A1 B1) | exact (hk_t _ _ _ _ _ _ _ _ _ A2 B2) | exact (sd_tr _ _ _ _ _ _ A3 B3)
    | intros C; exact (B4 (A4 C)) | intros ch q v L; exact (B5 ch q v (A5 ch q v L)) | intros ch d v W L; exact (B6 ch d v W (A6 ch d v W L)) ].
Qed.
(* any frame inside the slot and the surface lists *)
Definition Dw (d : Z) : Prop := 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 460 <= d < 500 /\ ~ 524 <= d < 528.
Definition Wn : reg := fun b q => Rg pool oo Dw b q \/ b = PB \/ b = bna \/ b = bsa \/ b = bdp.
Lemma wn_not : forall id b q, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool -> id <> SL._gSurfaceNodesAllocated -> id <> SL._gSurfacesAllocated ->
  id <> SL._gDynamicSurfacePartition -> ~ Wn b q.
Proof.
  intros id b q S N1 N2 N3 N4 [(E & _) | [E | [E | [E | E]]]]; [ | exact (Gl _ _ S E) | | | ]; subst b;
    [ exact (N1 (Genv.genv_vars_inj G _ _ S Hp)) | exact (N2 (Genv.genv_vars_inj G _ _ S Sna)) | exact (N3 (Genv.genv_vars_inj G _ _ S Ssa)) | exact (N4 (Genv.genv_vars_inj G _ _ S Sdp)) ].
Qed.
Lemma wn_pool : forall q, Wn pool q -> Dw (q - oo).
Proof. intros q [(_ & D) | [E | [E | [E | E]]]]; [ exact D | destruct (Gl _ _ Hp E) | .. ]; exfalso; revert E; [ ne Hp Sna | ne Hp Ssa | ne Hp Sdp ]. Qed.
Lemma wn_rr : forall m m', fr Wn m m' -> HK m0 m -> SD m m' -> RR m m'.
Proof.
  intros m m' R K S. constructor; [ exact (proj1 R) | | exact S | | | ].
  - apply (hk_fr lp pool la PB rs k0 m0 Vr Wn m m' R).
    + intros b q W [(E & j & d & Hj & Hd & Eq & _ & [N | []]) | (N & N2)].
      * subst b. apply wn_pool in W. unfold Dw, OSZ in *. lia.
      * destruct W as [(-> & _) | [E | [E | [E | E]]]]; [ | exact (N2 E) | .. ]; apply N; [ exists OLP._gObjectPool | exists SL._gSurfaceNodesAllocated | exists SL._gSurfacesAllocated | exists SL._gDynamicSurfacePartition ];
          subst; (split; [ apply in_nbl; vm_compute; reflexivity | assumption ]).
    + destruct (hk_r _ _ _ _ _ _ _ _ K) as (rs' & R1 & R9 & R4). exists rs'. split; [ | auto ]. apply (rings_fr lp pool la Hp Hl Wn m m' rs' k0 ltac:(rewrite R9; exact Ir) R); [ | | exact R1 ].
      * intros j i Hj Hi W. apply wn_pool in W. unfold Dw, OSZ in *. lia.
      * intros i. apply (wn_not _ _ _ Hl); RA.neq.
  - intros L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. apply (wn_not _ _ _ Hco); RA.neq.
  - intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. apply (wn_not _ _ _ Hcc); RA.neq.
  - apply (kd_ow pool k0 Wn _ m m' R). intros b q W -> D. apply wn_pool in W. unfold Dw in W. lia.
Qed.
Lemma wn_rg : forall (P : Z -> Prop) m m', fr (Rg pool oo P) m m' -> (forall d, P d -> Dw d) -> fr Wn m m'.
Proof. intros P m m' R I. refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). left. exact (conj E (I _ D)). Qed.
Lemma kd_rg : forall (P D : Z -> Prop) m m', fr (Rg pool oo P) m m' -> (forall d, D d -> ~ P d) -> KD D m m'.
Proof. intros P D m m' R N. apply (kd_ow pool k0 _ D m m' R). intros b q (_ & Q) _ D1. exact (N _ D1 Q). Qed.
Lemma bz_of : forall m, BD m -> BZ m.
Proof. intros m (_ & lo & n & a & B1 & B2 & B3 & L & _). exists lo, n, a. auto. Qed.
Lemma bz_rg : forall P m m', fr (Rg pool oo P) m m' -> BZ m -> BZ m' /\ SD m m'.
Proof.
  intros P m m' R (lo & n & a & B1 & B2 & B3 & L). assert (A : apart G PB (Rg pool oo P)) by (intros b q (-> & _); apply (gl_ap _ _ Hp); vm_compute; reflexivity).
  destruct (lst_q _ m m' lo n a A B1 B2 B3 R L) as (L' & D). split; [ exists lo, n, a; auto | exact D ].
Qed.

Section HOME.
Variables x y z : Z.
Hypothesis Bxyz : In (x, y, z) box_xyz.
Notation NPx := (NP lp pool la bco bcc PB k0 rs x y z BZ).
Notation PREx := (PRE lp pool la bco PB k0 rs x y z m0 GLs).
Notation CB := (Cb pool k0 x y z True).
Lemma np_mk : forall a t m m', RR m m' -> cur m -> BZ m' -> (exists a', 0 <= a' <= 5 /\ Ac pool k0 a' a t m' /\ let '(a2, _, t2) := tailc a' a t in CB a2 t2 m') -> NPx a t m m'.
Proof. intros a t m m' [R1 R2 R3 R4 R5 R6] C B E. exact (conj R1 (conj R2 (conj R3 (conj B (conj (R4 C) (conj R5 (conj R6 E))))))). Qed.
Lemma np_pre : forall a t m mm m', RR m mm -> cur m -> NPx a t mm m' -> NPx a t m m'.
Proof.
  intros a t m mm m' R C (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  apply np_mk; [ exact (rr_t _ _ _ R (Build_RR _ _ N1 N2 N3 (fun _ => N5) N6 N7)) | exact C | exact N4 | exact N8 ].
Qed.
(* the actions that only write their own slot, off the place cells *)
Lemma np_own : forall (P : Z -> Prop) a a' t m m', PREx True a t m -> fr (Rg pool oo P) m m' -> (forall d, P d -> Dw d /\ (d < 44 \/ 236 <= d < 340 \/ 400 <= d < 460)) ->
  Mem.load Mint32 m' pool (oo + 332) = Some (Vint (Int.repr a')) ->
  a = 0 /\ (a' = 1 \/ a' = 2) \/ a = 1 /\ (a' = 1 \/ a' = 2) \/ a = 4 /\ (a' = 4 \/ a' = 5) \/ a = 5 /\ (a' = 5 \/ a' = 2) -> NPx a t m m'.
Proof.
  intros P a a' t m m' [P1 P2 P3 P4 (BL & _) [A1 A2 A3 (g & A4)] P7] R I L T.
  destruct (bz_rg P m m' R (bz_of m BL)) as (BZ' & S').
  assert (K : KD (fun d => 44 <= d < 236 \/ 340 <= d < 400 \/ 536 <= d < 604) m m') by (apply (kd_rg P _ m m' R); intros d D Q; destruct (I d Q); unfold Dw in *; lia).
  apply np_mk; [ exact (wn_rr m m' (wn_rg P m m' R (fun d Q => proj1 (I d Q))) P2 S') | exact (bw_o _ _ _ _ _ P4) | exact BZ' | ].
  exists a'. split; [ lia | split ].
  - constructor; [ exact L | | | exists g ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; intros; lia | eassumption ]).
  - apply (cb_tail pool k0 x y z a a' t m' T). apply (cb_all pool k0 x y z True a t _ m m' K); [ unfold Dn; intros; lia | exact P7 ].
Qed.
End HOME.
End NAT.
