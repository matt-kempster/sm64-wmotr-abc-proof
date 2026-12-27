(* ======================================================================= *)
(* HoldBody.v -- steps of HoldFrame's skeleton, proved: update_objects' own  *)
(* stores, its private frame block, the counter, the clear, the debug calls. *)
(* Not used by a capstone yet.  Each theorem h_* is the Section hypothesis   *)
(* of HoldFrame with the same name.                                         *)
(*   h_blind, h_fresh     a private frame block does not show               *)
(*   h_counter, h_stores  stores into globals H does not read; time bit 5   *)
(*   h_tsend              ACTIVE := ENABLED                                  *)
(*   h_clear              the clear: S1 holds after it on both paths         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderAnim RenderKeep ClearKeep ClearRun BlindKeep ObjStores FfWorld DebugKeep FrameCalls.
From SM64.Proofs.Generic Require ClosedMem ClightClosed ClosedFrame.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidUnl SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

(* `g = e` for a global scalar g is one store *)
Lemma asg_glob : forall (ge : genv) e le m g ty a t le' m' out ch, e ! g = None -> access_mode ty = By_value ch ->
  exec_stmt function_entry2 ge e le m (Sassign (Evar g ty) a) t le' m' out ->
  exists bg v0 v, Genv.find_symbol ge g = Some bg /\ eval_expr ge e le m a v0 /\ sem_cast v0 (typeof a) ty m = Some v /\ Mem.store ch m bg 0 v = Some m'.
Proof.
  intros ge e le m g ty a t le' m' out ch E A H. inv H.
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply (RenderAnim.lv_gvar ge e) in L; [ destruct L as (Sg & -> & ->) | exact E ] end.
  match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => pose proof (DebugKeep.sbv _ _ _ _ _ _ _ _ X eq_refl ch A) as St end.
  eexists _, _, _. split; [ exact Sg | split; [ eassumption | split; [ eassumption | exact St ] ] ].
Qed.

Section BODY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation Pj f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Notation fblk := (HF.fblk lp SafeB).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).

Lemma pj_ow : forall f m, Pj f m -> OW.obj_w G bm m.
Proof. intros f m H. exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma pj_ph : forall f m, Pj f m -> RenderKeep.phiw lp bm m.
Proof. intros f m H. exact (proj1 (proj2 H)). Qed.
Lemma pj_pc : forall f m, Pj f m -> @ClearKeep.Pc lp bm bc oc0 SafeB f m.
Proof. intros f m (a & b & c & d & _ & e). exact (conj a (conj b (conj c (conj d e)))). Qed.
Lemma pc_pj : forall f m, @ClearKeep.Pc lp bm bc oc0 SafeB f m -> Pj f m.
Proof.
  intros f m (a & b & c & d & e). split; [ exact a | split; [ exact b | split; [ exact c | split; [ exact d | split; [ | exact e ] ] ] ] ].
  exact (RenderKeep.surf_apart_ffw lp bm _ m (proj1 (proj2 (proj2 (proj2 b))))).
Qed.
Lemma pj_off : forall m, Pj ClearKeep.pf_on m -> Pj ClearKeep.pf_off m.
Proof. intros m (a & b & c & _ & d & e). exact (conj a (conj b (conj c (conj I (conj d e))))). Qed.
Lemma aa_off : forall i m, AA i m -> Pj ClearKeep.pf_off m.
Proof. intros i m H. destruct i; cbn [HF.AA] in H; try exact H; apply pj_off; first [ exact (proj1 H) | exact H ]. Qed.
Lemma pool_dyn : forall m, OW.obj_w G bm m -> forall bg b o, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bg ->
  Mem.load Mint32 m bg 0 = Some (Vptr b o) -> Ple (Genv.genv_next G) b.
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C) bg b o Sg L.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & (b2 & S2 & L2) & _).
  rewrite Sg in S2. injection S2 as <-. rewrite L in L2. injection L2 as -> _. exact Np.
Qed.
Lemma hh_view : forall i m, HH i m -> exists v, rd_view G m = Some v /\ holdv v = true.
Proof. intros i m ((((_ & v & p1 & V & _ & Hv & _) & _) & _) & _). exists v. exact (conj V Hv). Qed.

(* ---- 1. the frame block ---- *)
Theorem h_blind : forall f b m m' i, fblk b -> Pj f m -> HH i m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> HH i m'.
Proof.
  intros f b m m' i Fb HA H (g & Hc & Hs & Hgb) U. destruct (hh_view i m H) as (v & V & _).
  assert (K : forall ch b' z, ~ g b' = None -> Mem.load ch m' b' z = Mem.load ch m b' z).
  { intros ch b' z M. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    - destruct (plt b' (Mem.nextblock m)) as [P | P]; [ exact P | exfalso; apply M; exact (Mem.mi_freeblocks _ _ _ (proj2 Hc) b' P) ].
    - intros j _ ->. exact (M Hgb). }
  destruct (off_hs lp bm Hbm_sym pool Hp (fun b' => g b' = None) m m' (pj_ow f m HA) (Mem.unchanged_on_nextblock _ _ _ U) K
    (fun id b' _ Sb => Hs id b' Sb) (Hs _ bm Hbm_sym)) as (S & F & Gp & Fk & Gm).
  { intros id bg b' o _ Sg L. exact (ClosedFrame.cf_reach g m Hc _ _ _ _ _ (Hs _ _ Sg) L). }
  destruct (view_t lp pool la Hp Hl m v V) as (T0 & _).
  apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m m' (v_time v) (pj_ow f m HA) S F Gp); [ intros; apply Gm | | | auto | exact H ].
  - rewrite <- T0. unfold gl. destruct (Genv.find_symbol G TS) as [bt|] eqn:Sb; [ | reflexivity ]. rewrite !CM.load_eq, K; [ reflexivity | exact (Hs _ _ Sb) ].
  - intros v1 V1. rewrite V in V1. injection V1 as <-. split; reflexivity.
Qed.
Lemma pc_blind : forall f b m m', fblk b -> Pj f m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> Pj f m'.
Proof.
  intros f b m m' (_ & Hsf) HP (g & Hc & Hs & Hgb) U. apply pc_pj.
  exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g m m' b Hc Hs Hgb U Hsf _ _ (ClearKeep.ps_map lp m m') (pj_pc f m HP)).
Qed.
Theorem h_fresh : forall m m1 b, Pj ClearKeep.pf_on m -> Mem.alloc m 0 240 = (m1, b) ->
  fblk b /\ OP.noref G b m /\ OP.noref G b m1 /\ Pj ClearKeep.pf_on m1.
Proof.
  intros m m1 b HA Ha. pose proof HA as ((_ & _ & HM) & Hphi & _). pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
  assert (Fb : fblk b).
  { rewrite (Mem.alloc_result _ _ _ _ _ Ha). split; [ exact Hgn | ]. intros Hs. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB m HM _ Hs)). }
  destruct (OP.noref_fresh _ _ _ _ _ _ _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF) Ha) as (N0 & N1).
  split; [ exact Fb | split; [ exact N0 | split; [ exact N1 | ] ] ]. apply (pc_blind _ b m m1 Fb HA N0).
  apply (Mem.unchanged_on_implies (fun _ _ => True)); [ exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) | intros; exact I ].
Qed.

(* ---- 2. the globals ---- *)
Theorem h_counter : forall le m t le' m' out, Pj ClearKeep.pf_on m -> HH Sb m ->
  exec_stmt function_entry2 G empty_env le m OP.auo_counter t le' m' out -> Pj ClearKeep.pf_on m' /\ HH Sb m'.
Proof.
  intros le m t le' m' out HA H X. split.
  - apply pc_pj. exact (ClearKeep.counter_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 le m t le' m' out X (pj_pc _ m HA)).
  - destruct (ClearKeep.auo_counter_store lp le m t le' m' out X) as (bg & x & Sg & St).
    exact (store_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Sb area._gAreaUpdateCounter bg _ 0 _ m m' Sg ltac:(vm_compute; reflexivity) St (pj_ow _ m HA) (pj_ph _ m HA) H).
Qed.

(* a store into gTimeStopState: everything but the time word *)
Lemma time_cells : forall bg ch z x m0 m, Genv.find_symbol G TS = Some bg -> Mem.store ch m0 bg z x = Some m -> OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 ->
  SV lp pool m0 m /\ SF lp m0 m /\ gplat G m = gplat G m0 /\ FKL lp pool m0 m /\ (forall ch z, gl G m ch MS z = gl G m0 ch MS z).
Proof.
  intros bg ch z x m0 m Sg St O Ph.
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> b <> bg).
  { intros b N ->. pose proof (Genv.genv_symb_range G _ Sg) as Q. unfold Ple, Plt in *. lia. }
  assert (Ne : forall id b, existsb (Pos.eqb TS) [id] = false -> Genv.find_symbol G id = Some b -> b <> bg).
  { intros id b Hi Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as E. subst id. cbn [existsb] in Hi. rewrite Pos.eqb_refl in Hi. discriminate Hi. }
  apply (off_hs lp bm Hbm_sym pool Hp (fun b => b = bg) m0 m O).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch' b z' N. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
  - intros id b Hi Sb. apply (Ne id b); [ | exact Sb ]. pose proof (proj1 (forallb_forall (fun j => negb (Pos.eqb TS j)) hids) ltac:(vm_compute; reflexivity) id Hi) as Q.
    cbv beta in Q. apply negb_true_iff in Q. cbn [existsb]. rewrite Q. reflexivity.
  - exact (Ne MS bm ltac:(vm_compute; reflexivity) Hbm_sym).
  - intros id bg' b o [-> | ->] Sg' L; apply Dy; [ exact (cam_dyn lp bm m0 Ph bg' b o Sg' L) | exact (pool_dyn m0 O bg' b o Sg' L) ].
Qed.
(* gTimeStopState's word: read, one bit operation, written *)
Lemma time_at : forall m v, rd_view G m = Some v -> exists bt x, Genv.find_symbol G TS = Some bt /\ Mem.load Mint32 m bt 0 = Some (Vint x) /\ v_time v = Int.unsigned x.
Proof.
  intros m v V. destruct (view_t lp pool la Hp Hl m v V) as (T & _). unfold gl in T. destruct (Genv.find_symbol G TS) as [bt|]; [ | discriminate T ].
  rewrite CM.load_eq in T. destruct (Mem.load Mint32 m bt 0) as [[| x | | | |]|] eqn:L; try discriminate T. injection T as T. exists bt, x. auto.
Qed.
Lemma time_after : forall bt m m' y, Genv.find_symbol G TS = Some bt -> Mem.store Mint32 m bt 0 (Vint y) = Some m' -> zu (gl G m' Mint32 TS 0) = Some (Int.unsigned y).
Proof. intros bt m m' y Sg St. unfold gl. rewrite Sg, CM.load_eq, (Mem.load_store_same _ _ _ _ _ _ St). reflexivity. Qed.
Lemma time_HH : forall i bt m m' y v, Genv.find_symbol G TS = Some bt -> Mem.store Mint32 m bt 0 (Vint y) = Some m' -> OW.obj_w G bm m -> RenderKeep.phiw lp bm m ->
  rd_view G m = Some v -> same_t (v_time v) (Int.unsigned y) -> HH i m -> HH i m'.
Proof.
  intros i bt m m' y v Sg St O Ph V Q H. destruct (time_cells bt _ 0 _ m m' Sg St O Ph) as (S & F & Gp & Fk & Gm).
  apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m m' (Int.unsigned y) O S F Gp); [ intros; apply Gm | exact (time_after bt m m' y Sg St) | | auto | exact H ].
  intros v1 V1. rewrite V in V1. injection V1 as <-. exact Q.
Qed.

(* ---- 3. update_objects' own stores ---- *)
(* the frame block and the two clock stubs only *)
Fixpoint ccs (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ => true
  | Ssequence a b => ccs a && ccs b
  | Scall _ (Evar f fty) _ => (Pos.eqb f OLP._get_current_clock || Pos.eqb f OLP._get_clock_difference) && FrameCalls.is_fun_ty fty
  | Sassign a _ => ObjStores.cc_ok a
  | _ => false end.
Lemma ccs_safe : forall b R, (forall m m2, R m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m2 -> R m2) ->
  forall s, ccs s = true -> OP.srel G (OP.uo_env b) (fun m => R m /\ OP.noref G b m) (fun m => R m /\ OP.noref G b m) s.
Proof.
  intros b R RB. induction s; intros C; try discriminate C.
  - intros le m t le' m' out H X. inv X. exact H.
  - exact (ObjStores.cc_safe G b R RB _ _ C).
  - intros le m t le' m' out H X. inv X. exact H.
  - cbn [ccs] in C. destruct e; try discriminate C. apply andb_prop in C as (C & T). apply orb_true_iff in C.
    assert (K : OP.call_rel G (fun m => R m /\ OP.noref G b m) (fun m => R m /\ OP.noref G b m) i /\ (OP.uo_env b) ! i = None).
    { destruct C as [C | C]; apply Pos.eqb_eq in C; subst i; (split; [ | reflexivity ]).
      - exact (proj1 (OP.clock_keeps lp H12 _)).
      - exact (proj2 (OP.clock_keeps lp H12 _)). }
    exact (OP.srel_call _ _ _ _ _ _ _ _ T (proj2 K) (proj1 K)).
  - cbn [ccs] in C. apply andb_prop in C as (C1 & C2). exact (OP.srel_seq _ _ _ _ _ _ _ (IHs1 C1) (IHs2 C2) (fun _ H => H)).
Qed.
Definition gls (s : statement) : bool :=
  match s with
  | Sassign (Evar g ty) _ => negb (existsb (Pos.eqb g) (TS :: MS :: hids)) && negb (Pos.eqb g OLP._cycleCounts) && match access_mode ty with By_value _ => true | _ => false end
  | _ => false end.
Lemma gls_HH : forall b i s f, gls s = true -> OP.srel G (OP.uo_env b) (fun m => Pj f m /\ HH i m) (HH i) s.
Proof.
  intros b i s f C le m t le' m' out (HA & H) X. destruct s; try discriminate C. destruct e; try discriminate C. cbn [gls] in C.
  apply andb_prop in C as (C & A). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1, C2. destruct (access_mode t0) as [ch| | |] eqn:Am; try discriminate A.
  assert (E : (OP.uo_env b) ! i0 = None) by (unfold OP.uo_env; rewrite PTree.gso; [ apply PTree.gempty | intros ->; rewrite Pos.eqb_refl in C2; discriminate C2 ]).
  destruct (asg_glob _ _ _ _ _ _ _ _ _ _ _ ch E Am X) as (bg & v0 & v & Sg & _ & _ & St).
  exact (store_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl i i0 bg _ 0 _ m m' Sg C1 St (pj_ow _ m HA) (pj_ph _ m HA) H).
Qed.
Definition b5 : Int.int := Int.not (Int.repr 32).
Definition c1 : statement := Ssequence (Sset OLP._t'20 (Evar OLP._gTimeStopState tuint))
  (Sassign (Evar OLP._gTimeStopState tuint) (Ebinop Oand (Etempvar OLP._t'20 tuint)
    (Eunop Onotint (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 5) tint) tint) tint) tuint)).
Lemma c1_eq : nth 1 HF.cps Sskip = c1.
Proof. vm_compute. reflexivity. Qed.
Lemma small_ok : forallb (fun n => Nat.eqb n 1 || (ccs (nth n HF.cps Sskip) || gls (nth n HF.cps Sskip))) HF.small = true.
Proof. vm_compute. reflexivity. Qed.
Lemma small_st : forall n, In n HF.small -> HF.fro n = nth n HF.ends Se.
Proof. intros n I. unfold HF.small in I. repeat (destruct I as [<- | I]; [ reflexivity | ]). destruct I. Qed.
(* reading the time word into a temp *)
Lemma set_time : forall b le m x t le' m' out, exec_stmt function_entry2 G (OP.uo_env b) le m (Sset x (Evar OLP._gTimeStopState tuint)) t le' m' out ->
  out = Out_normal /\ m' = m /\ exists bt w, Genv.find_symbol G TS = Some bt /\ Mem.load Mint32 m bt 0 = Some w /\ le' = PTree.set x w le.
Proof.
  intros b le m x t le' m' out X. inv X. split; [ reflexivity | split; [ reflexivity | ] ].
  match goal with H : eval_expr _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => apply (RenderAnim.lv_gvar G) in H; [ destruct H as (Sg & -> & ->) | reflexivity ] end.
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; match goal with A : access_mode _ = _ |- _ => cbn in A; try discriminate A end end.
  match goal with A : By_value _ = By_value _ |- _ => injection A as <- end. eexists _, _. split; [ exact Sg | split; [ eassumption | reflexivity ] ].
Qed.
Lemma op_and : forall (ce : composite_env) x y m, sem_binary_operation ce Oand (Vint x) tuint (Vint y) tint m = Some (Vint (Int.and x y)).
Proof. reflexivity. Qed.
Lemma op_or : forall (ce : composite_env) x y m, sem_binary_operation ce Oor (Vint x) tuint (Vint y) tint m = Some (Vint (Int.or x y)).
Proof. reflexivity. Qed.
Lemma op_not : forall y m, sem_unary_operation Onotint (Vint y) tint m = Some (Vint (Int.not y)).
Proof. reflexivity. Qed.
Lemma op_cast : forall x m, sem_cast (Vint x) tuint tuint m = Some (Vint x).
Proof. reflexivity. Qed.
Lemma sh1 : Int.shl (Int.repr 1) (Int.repr 1) = Int.repr 2.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Lemma sh6 : Int.shl (Int.repr 1) (Int.repr 6) = Int.repr 64.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Ltac evs := repeat match goal with
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H
  | H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H
  | H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H
  | H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H
  | H : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv H
  | H : (PTree.set ?x _ _) ! ?x = Some _ |- _ => rewrite PTree.gss in H; injection H as <-
  | H : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite DebugKeep.op_shl_c in H by reflexivity; injection H as <-
  | H : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite op_and in H; injection H as <-
  | H : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite op_or in H; injection H as <-
  | H : sem_unary_operation Onotint _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite op_not in H; injection H as <-
  | H : sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite op_cast in H; injection H as <-
  end.
Lemma tb : forall x n, 0 <= n < 32 -> Z.testbit (Int.unsigned x) n = Int.testbit x n.
Proof. reflexivity. Qed.
Lemma c1_HH : forall b i f, OP.srel G (OP.uo_env b) (fun m => Pj f m /\ HH i m) (HH i) c1.
Proof.
  clear Hoc0. intros b i f le m t le' m' out (HA & H) X. unfold c1 in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj1 (set_time _ _ _ _ _ _ _ _ X1))) ].
  destruct (set_time _ _ _ _ _ _ _ _ X1) as (_ & -> & bt & w & Sg & L & ->).
  destruct (hh_view i m H) as (v & V & _). destruct (time_at m v V) as (bt' & x & Sg' & L' & Tv). rewrite Sg in Sg'. injection Sg' as <-. rewrite L in L'. injection L' as ->.
  destruct (asg_glob G (OP.uo_env b) _ _ OLP._gTimeStopState tuint _ _ _ _ _ Mint32 eq_refl eq_refl X2) as (bg & v0 & v1 & Sb & Ev & Cs & St).
  change (Genv.find_symbol G TS = Some bg) in Sb. rewrite Sg in Sb. injection Sb as <-. cbn [typeof] in Cs. evs.
  refine (time_HH i bt m m' _ v Sg St (pj_ow _ m HA) (pj_ph _ m HA) V _ H). rewrite Tv.
  split; unfold T_REQ, T_ACT; rewrite !tb by lia; rewrite Int.bits_and by (vm_compute; split; [ discriminate | reflexivity ]);
    match goal with |- _ && ?c = _ => replace c with true by (vm_compute; reflexivity) end; apply andb_true_r.
Qed.
Theorem h_stores : forall b n, fblk b -> In n HF.small ->
  OP.srel G (OP.uo_env b) (fun m => (AA (HF.fro n) m /\ OP.nrv G b m) /\ HH (HF.fro n) m) (HH (nth n HF.ends Se)) (nth n HF.cps Sskip).
Proof.
  intros b n Fb I le m t le' m' out ((HA & (_ & Hn)) & H) X. rewrite <- (small_st n I). apply aa_off in HA.
  pose proof (proj1 (forallb_forall _ _) small_ok n I) as K. cbv beta in K. apply orb_true_iff in K as [K | K].
  - apply Nat.eqb_eq in K. subst n. rewrite c1_eq in X. exact (c1_HH b _ _ _ _ _ _ _ _ (conj HA H) X).
  - apply orb_true_iff in K as [K | K]; [ | exact (gls_HH b _ _ _ K _ _ _ _ _ _ (conj HA H) X) ].
    refine (proj2 (proj1 (ccs_safe b (fun m0 => Pj ClearKeep.pf_off m0 /\ HH (HF.fro n) m0) _ _ K _ _ _ _ _ _ (conj (conj HA H) Hn) X))).
    intros m0 m2 (A0 & H0) N0 U. exact (conj (pc_blind _ b m0 m2 Fb A0 N0 U) (h_blind _ b m0 m2 _ Fb A0 H0 N0 U)).
Qed.

(* ---- 4. ACTIVE := ENABLED ---- *)
Definition tset (x : ident) (a : expr) : statement := Ssequence (Sset x (Evar OLP._gTimeStopState tuint)) (Sassign (Evar OLP._gTimeStopState tuint) a).
Definition sh (k : Z) : expr := Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr k) tint) tint.
Definition c24 : statement := Ssequence (Sset OLP._t'10 (Evar OLP._gTimeStopState tuint))
  (Sifthenelse (Ebinop Oand (Etempvar OLP._t'10 tuint) (sh 1) tuint)
    (tset OLP._t'12 (Ebinop Oor (Etempvar OLP._t'12 tuint) (sh 6) tuint))
    (tset OLP._t'11 (Ebinop Oand (Etempvar OLP._t'11 tuint) (Eunop Onotint (sh 6) tint) tuint))).
Lemma c24_eq : nth 24 HF.cps Sskip = c24.
Proof. vm_compute. reflexivity. Qed.
Lemma lor_u : forall x, Int.unsigned (Int.or x (Int.repr 64)) = Z.lor (Int.unsigned x) 64.
Proof.
  intros x. apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec. destruct (zlt n 32) as [L | L].
  - change (Int.testbit (Int.or x (Int.repr 64)) n = Int.testbit x n || Z.testbit 64 n). rewrite Int.bits_or by (change Int.zwordsize with 32; lia).
    rewrite (Int.testbit_repr 64 n) by (change Int.zwordsize with 32; lia). reflexivity.
  - change (Int.testbit (Int.or x (Int.repr 64)) n = Int.testbit x n || Z.testbit 64 n). rewrite !Int.bits_above by (change Int.zwordsize with 32; lia).
    symmetry. apply Z.bits_above_log2; [ lia | change (Z.log2 64) with 6; lia ].
Qed.
Lemma ldiff_u : forall x, Int.unsigned (Int.and x (Int.not (Int.repr 64))) = Z.ldiff (Int.unsigned x) 64.
Proof.
  intros x. apply Z.bits_inj'. intros n Hn. rewrite Z.ldiff_spec. destruct (zlt n 32) as [L | L].
  - change (Int.testbit (Int.and x (Int.not (Int.repr 64))) n = Int.testbit x n && negb (Z.testbit 64 n)). rewrite Int.bits_and, Int.bits_not by (change Int.zwordsize with 32; lia).
    rewrite (Int.testbit_repr 64 n) by (change Int.zwordsize with 32; lia). reflexivity.
  - change (Int.testbit (Int.and x (Int.not (Int.repr 64))) n = Int.testbit x n && negb (Z.testbit 64 n)). rewrite !Int.bits_above by (change Int.zwordsize with 32; lia). reflexivity.
Qed.
Lemma and2 : forall x, negb (Int.eq (Int.and x (Int.repr 2)) Int.zero) = Z.testbit (Int.unsigned x) T_REQ.
Proof.
  intros x. change (Z.testbit (Int.unsigned x) T_REQ) with (Int.testbit x 1). change (Int.repr 2) with (Int.repr (two_p 1)).
  destruct (Int.testbit x 1) eqn:E.
  - apply negb_true_iff. destruct (Int.eq (Int.and x (Int.repr (two_p 1))) Int.zero) eqn:Q; [ | reflexivity ]. apply Int.same_if_eq in Q.
    apply (f_equal (fun i => Int.testbit i 1)) in Q. rewrite Int.bits_and, E, Int.bits_zero in Q by (vm_compute; split; [ discriminate | reflexivity ]). vm_compute in Q. discriminate Q.
  - apply negb_false_iff. assert (Q : Int.and x (Int.repr (two_p 1)) = Int.zero); [ | rewrite Q; apply Int.eq_true ].
    apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and, Int.bits_zero by exact Hi. destruct (Z.eq_dec i 1) as [-> | N]; [ rewrite E; reflexivity | ].
    replace (Int.testbit (Int.repr (two_p 1)) i) with false; [ apply andb_false_r | ]. rewrite Int.testbit_repr by exact Hi. symmetry. rewrite two_p_equiv.
    apply Z.pow2_bits_false. lia.
Qed.
Lemma tset_run : forall b le m x bt w a t le' m' out, Genv.find_symbol G TS = Some bt -> Mem.load Mint32 m bt 0 = Some w ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (tset x a) t le' m' out ->
  exists v0 v, eval_expr G (OP.uo_env b) (PTree.set x w le) m a v0 /\ sem_cast v0 (typeof a) tuint m = Some v /\ Mem.store Mint32 m bt 0 v = Some m'.
Proof.
  intros b le m x bt w a t le' m' out Sg L X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj1 (set_time _ _ _ _ _ _ _ _ X1))) ].
  destruct (set_time _ _ _ _ _ _ _ _ X1) as (_ & -> & bt' & w' & Sg' & L' & ->). rewrite Sg in Sg'. injection Sg' as <-. rewrite L in L'. injection L' as <-.
  destruct (asg_glob G (OP.uo_env b) _ _ OLP._gTimeStopState tuint _ _ _ _ _ Mint32 eq_refl eq_refl X2) as (bg & v0 & v1 & Sb & Ev & Cs & St).
  change (Genv.find_symbol G TS = Some bg) in Sb. rewrite Sg in Sb. injection Sb as <-. exists v0, v1. auto.
Qed.
Lemma c24_run : forall b le m bt x t le' m' out, Genv.find_symbol G TS = Some bt -> Mem.load Mint32 m bt 0 = Some (Vint x) ->
  exec_stmt function_entry2 G (OP.uo_env b) le m c24 t le' m' out ->
  exists y, Mem.store Mint32 m bt 0 (Vint y) = Some m' /\ Int.unsigned y = HF.t_end (Int.unsigned x).
Proof.
  clear Hoc0. intros b le m bt x t le' m' out Sg L X. unfold c24 in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; [ | destruct (N (proj1 (set_time _ _ _ _ _ _ _ _ X1))) ].
  destruct (set_time _ _ _ _ _ _ _ _ X1) as (_ & -> & bt' & w' & Sg' & L' & ->). rewrite Sg in Sg'. injection Sg' as <-. rewrite L in L'. injection L' as <-.
  unfold HF.t_end. rewrite <- and2. inv X2.
  match goal with K : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => unfold sh in K; evs end. rewrite sh1 in *.
  match goal with K : bool_val _ _ _ = Some _ |- _ => change (Some (negb (Int.eq (Int.and x (Int.repr 2)) Int.zero)) = Some b0) in K; injection K as <- end.
  match goal with K : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    change c with (negb (Int.eq (Int.and x (Int.repr 2)) Int.zero)) in K; destruct (negb (Int.eq (Int.and x (Int.repr 2)) Int.zero));
    destruct (tset_run _ _ _ _ bt _ _ _ _ _ _ Sg L K) as (v0 & v1 & Ev & Cs & St) end; unfold sh in Ev; cbn [typeof] in Cs; evs; rewrite sh6 in St; eexists; (split; [ exact St | ]).
  - exact (lor_u x).
  - exact (ldiff_u x).
Qed.
Theorem h_tsend : forall b le m t le' m' out v, fblk b -> Pj ClearKeep.pf_on m -> HH Sp m -> rd_view G m = Some v ->
  exec_stmt function_entry2 G (OP.uo_env b) le m (nth 24 HF.cps Sskip) t le' m' out ->
  rd_view G m' = Some (HF.with_time v (HF.t_end (v_time v))) /\ OW.tsa G m' = Z.testbit (HF.t_end (v_time v)) T_ACT /\ gplat G m' = gplat G m
  /\ LP.places G m' /\ ds G m' /\ (forall k, off_box G pool m k -> off_box G pool m' k) /\ (HF.stat0 lp m' /\ SavePin.pins SavePin.Y_FL G m')
  /\ (forall k, HF.r9 pool la m k -> HF.r9 pool la m' k) /\ (forall k, HF.act0 pool m k -> HF.act0 pool m' k)
  /\ (forall s, on_part G m' s -> on_part G m s /\ sobj m' s = sobj m s).
Proof.
  intros b le m t le' m' out v _ HA ((((D & _) & Pl) & St0 & Sa) & _) V X. rewrite c24_eq in X.
  destruct (time_at m v V) as (bt & x & Sg & L & Tv). destruct (c24_run b le m bt x t le' m' out Sg L X) as (y & St & Ey). rewrite <- Tv in Ey.
  destruct (time_cells bt _ 0 _ m m' Sg St (pj_ow _ m HA) (pj_ph _ m HA)) as (S & F & Gp & _ & Gm).
  pose proof (time_after bt m m' y Sg St) as Ta. rewrite Ey in Ta. destruct (view_t lp pool la Hp Hl m v V) as (_ & X0 & Z0).
  assert (Vt : rd_view G m' = Some (HF.with_time v (HF.t_end (v_time v)))).
  { rewrite <- mk_time. apply (sv_view lp bm SafeB pool la Hp Hl m m' v _ _ _ (pj_ow _ m HA) S V Ta); rewrite Gm; assumption. }
  assert (Ky : forall x, SavePin.hgt G m = Some x -> SavePin.hgt G m' = Some x) by (intros x0 X1; unfold SavePin.hgt in *; change level_update._gMarioStates with MS in *; rewrite Gm; exact X1).
  pose proof (SavePin.low_vw G m m' v _ V Vt (fun X => X) (fun X => X)) as Ev.
  split; [ exact Vt | ].
  split; [ exact (tsa_bit lp m' _ Ta) | split; [ exact Gp | ] ].
  split; [ exact (sv_places lp pool la Hp Hl m m' S Pl) | split; [ exact (sf_dsall lp m m' F D) | split; [ intros k; exact (sf_off lp pool m m' k F) | ] ] ].
  split; [ exact (conj (sf_stat lp m m' F St0) (sv_sav lp pool Hp m m' S Ky Ev Sa)) | split; [ intros k; exact (sv_r9 lp pool la Hl m m' k S) | split; [ intros k; exact (sv_act lp pool m m' k S) | ] ] ].
  intros s O. exact (sf_sobj lp m m' s F O).
Qed.
End BODY.
