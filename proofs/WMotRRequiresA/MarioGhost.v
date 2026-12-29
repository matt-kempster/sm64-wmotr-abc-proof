(* MarioGhost.v -- the ghost after the copy holds all of ClearKeep.Pobjc, and is one of SpawnRow.took_ghost's ghosts of the real memory *)
(* (start of stage 4, docs/mario-turn-plan.md). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load mario.
From SM64.Proofs Require Import FrameSplit SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require OsDmaFloor MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require NativeRun AudioInv DmaContent ObjWorld ObjStep SurfXf BhvVM BhvStep ClearKeep MarioFoot RenderKeep FrameRun PollKeep SpawnNv ObjRows ObjExit.
From SM64.Proofs.WMotRRequiresA Require MarioRaw MarioTurn MarioEnd CopyHold SlotUpd SqrtIeee EmaTurn EmaCall CollSlots MvClass.
From SM64.Proofs.WMotRRequiresA Require MarioPhi MarioCopyOw.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.

(* ---- 1. a body whose stores are of temps read from halfwords and floats: no pointer stored, nothing allocated or freed ---- *)
Definition npl (a : expr) : bool := SpawnNv.np_ch (typeof a) && match a with Efield _ _ _ | Ederef _ _ => true | _ => false end.
Fixpoint flat (ts : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sreturn _ => true
  | Sset x a => negb (existsb (Pos.eqb x) ts) || npl a
  | Sassign l (Etempvar x _) => MtxfBody.is_byval (typeof l) && existsb (Pos.eqb x) ts
  | Ssequence a b | Sifthenelse _ a b => flat ts a && flat ts b
  | _ => false
  end.
Definition NT (ts : list ident) (le : temp_env) : Prop := forall x v, existsb (Pos.eqb x) ts = true -> le ! x = Some v -> forall b o, v <> Vptr b o.
Lemma ld_np : forall ch m b z v, match ch with Mint32 | Mint64 | Many32 | Many64 => false | _ => true end = true -> Mem.load ch m b z = Some v -> forall b1 o1, v <> Vptr b1 o1.
Proof.
  intros ch m b z v C L b1 o1 ->. pose proof (Mem.load_result _ _ _ _ _ L) as E. unfold decode_val in E.
  destruct ch; try discriminate C; destruct (proj_bytes _); try discriminate E; unfold Val.norm_bool in E; repeat (match type of E with context [ match ?x with _ => _ end ] => destruct x end); discriminate E.
Qed.
Lemma npl_ok : forall ge e le m a v, eval_expr ge e le m a v -> npl a = true -> forall b o, v <> Vptr b o.
Proof.
  intros ge e le m a v H N. unfold npl in N. apply andb_prop in N as [N1 N2]. unfold SpawnNv.np_ch in N1.
  inv H; try discriminate N2; match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try (match goal with K : access_mode _ = _ |- _ => rewrite K in N1 end); try discriminate N1.
  all: first [ match goal with K : Mem.loadv ?ch _ _ = Some _ |- _ => cbn [Mem.loadv] in K; refine (ld_np _ _ _ _ _ _ K); destruct ch; first [ discriminate N1 | reflexivity ] end
             | match goal with K : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv K; discriminate end ].
Qed.
Definition SM (P : block -> Prop) (m m' : mem) : Prop := BhvStep.nvB P m m' /\ Mem.nextblock m' = Mem.nextblock m.
Lemma sm_t : forall P a b c, SM P a b -> SM P b c -> SM P a c.
Proof. intros P a b c (A1 & A2) (B1 & B2). split; [ apply (BhvStep.nvB_trans _ _ _ _ A1 B1); rewrite A2; apply Ple_refl | congruence ]. Qed.
Lemma sm_r : forall P a, SM P a a.
Proof. intros P a. split; [ apply BhvStep.nvB_refl | reflexivity ]. Qed.
Lemma flat_run : forall P ts ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> flat ts s = true -> NT ts le -> SM P m m' /\ NT ts le'.
Proof.
  intros P ts ge e le m s t le' m' out H. induction H; intros F N; try discriminate F; cbn [flat] in F; try (split; [ apply sm_r | exact N ]).
  - destruct a2 as [ | | | | | x xt | | | | | | | | ]; try discriminate F. apply andb_prop in F as [F1 F2]. split; [ | exact N ].
    match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K end; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ].
    match goal with K : le ! x = Some ?w, C : sem_cast ?w _ _ _ = Some _ |- _ => pose proof (NativeRun.np_cast _ _ _ _ _ C (N _ _ F2 K)) as Nv end.
    match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => inv K end.
    + cbn [Mem.storev] in *. split; [ eapply BhvStep.nvB_store_c; [ eassumption | exact (SpawnNv.cvok_np _ _ _ Nv) ] | eapply Mem.nextblock_store; eassumption ].
    + unfold MtxfBody.is_byval in F1. match goal with K : access_mode _ = By_copy |- _ => rewrite K in F1; discriminate F1 end.
    + match goal with K : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv K end. cbn [Mem.storev] in *.
      split; [ eapply BhvStep.nvB_store_c; [ eassumption | apply SpawnNv.cvok_np; discriminate ] | eapply Mem.nextblock_store; eassumption ].
  - split; [ apply sm_r | ]. intros y w Y L. rewrite PTree.gsspec in L. destruct (peq y id) as [-> | ]; [ | exact (N y w Y L) ].
    injection L as <-. rewrite Y in F. exact (npl_ok _ _ _ _ _ _ H F).
  - apply andb_prop in F as [F1 F2]. destruct (IHexec_stmt1 F1 N) as (A & N1). destruct (IHexec_stmt2 F2 N1) as (B & N2). exact (conj (sm_t _ _ _ _ A B) N2).
  - apply andb_prop in F as [F1 F2]. exact (IHexec_stmt F1 N).
  - apply andb_prop in F as [F1 F2]. apply IHexec_stmt; [ destruct b; assumption | exact N ].
Qed.
Lemma undef_np : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof.
  induction l as [| (y, ty) l IH]; intros x v H; cbn [create_undef_temps] in H; [ rewrite PTree.gempty in H; discriminate H | ].
  rewrite PTree.gsspec in H. destruct (peq x y); [ injection H as <-; reflexivity | exact (IH x v H) ].
Qed.
Definition half (t : type) : bool := match t with Tint I16 _ _ | Tfloat Ctypes.F32 _ => true | _ => false end.
Lemma copy_nv : forall P G m t m' vr, eval_funcall function_entry2 G m (Internal object_list_processor.f_copy_mario_state_to_object) [] t m' vr -> SM P m m'.
Proof.
  intros P G m t m' vr H. inv H. match goal with K : function_entry2 _ _ _ _ _ _ _ |- _ => inv K end.
  match goal with K : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars object_list_processor.f_copy_mario_state_to_object] in K; inv K end.
  match goal with K : Mem.free_list _ _ = Some _ |- _ => cbn in K; injection K as <- end.
  match goal with K : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    refine (proj1 (flat_run P (map fst (filter (fun p => half (snd p)) (fn_temps object_list_processor.f_copy_mario_state_to_object))) _ _ _ _ _ _ _ _ _ K _ _)) end; [ vm_compute; reflexivity | ].
  intros x v _ L b o ->. match goal with K : bind_parameter_temps _ _ _ = Some _ |- _ => change (Some (create_undef_temps (fn_temps object_list_processor.f_copy_mario_state_to_object)) = Some le1) in K; injection K as <- end.
  discriminate (undef_np (fn_temps object_list_processor.f_copy_mario_state_to_object) _ _ L).
Qed.
Lemma raw_nv : forall P G le m t le' m' out p, exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> le ! object_list_processor._particleFlags = Some (Vint p) -> SM P m m'.
Proof.
  intros P G le m t le' m' out p H L. refine (proj1 (flat_run P [object_list_processor._particleFlags] _ _ _ _ _ _ _ _ _ H _ _)); [ vm_compute; reflexivity | ].
  intros x v X Lx b o ->. cbn [existsb] in X. rewrite orb_false_r in X. apply Pos.eqb_eq in X. subst x. rewrite L in Lx. discriminate Lx.
Qed.

(* a memory unchanged off a hole, with the same permissions, the other way round *)
Lemma unch_back : forall (F : SurfXf.reg) P (Q : block -> Z -> Prop) m x, SurfXf.fr F m x -> SM P x m -> (forall b z, Q b z -> ~ F b z) -> Mem.unchanged_on Q x m.
Proof.
  intros F P Q m x (_ & U) ((Pb & _) & N) H. constructor.
  - rewrite N. apply Ple_refl.
  - intros b z k p _ V. exact (iff_sym (Pb b z k p V)).
  - intros b z q Pr. pose proof (Mem.perm_valid_block _ _ _ _ _ Pr) as V. pose proof (proj2 (Pb b z Cur Readable V) Pr) as Pm.
    symmetry. apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Pm ]. split; [ exact (Mem.perm_valid_block _ _ _ _ _ Pm) | exact (H b z q) ].
Qed.

(* ---- 2. the ghost of stage 4 ---- *)
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
(* HeightFrame's floors, by its names *)
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.

Notation Xt := (MarioCopyOw.Xt lp).
Notation scr := (BhvStep.scr_b lp).
Notation Pobjc := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Lemma scrs : forall b, scr b -> SafeB b.
Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Section SYMS.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G object_list_processor._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Notation CALL := (MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt).

Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem) (vs : list val) (t : trace) (vr : val).
Hypothesis C : CALL PB no so k0 rs m0 m.
Hypothesis Ev : eval_funcall function_entry2 G m (Internal mario.f_execute_mario_action) vs t m' vr.
Notation oo := (k0 * ObjWorld.OSZ).

Hypothesis RV : MarioCopyOw.RVK lp bm bc oc0 SafeB pool bcc k0 m0 m.

Lemma act_phi : mem_ok_lp bm MWF m' /\ RenderKeep.phiw lp bm m' /\ a_down_real bm m' = false.
Proof using All.
  destruct C as (HA & H50 & Gl & Q & E & Pt). destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  assert (C0 : mem_ok_lp bm MWF m /\ RenderKeep.phiw lp bm m /\ a_down_real bm m = false /\ CollSlots.coll_slots bm m)
    by exact (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc scrs pool bcc k0 Hp Hcc st0 m0 Es0 m Gh).
  destruct C0 as (Ok & Ph & Ad & Cs). pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  assert (S1 : FS lp bm MWF (MarioFoot.Frame_start c m) m') by exact (FrameRun.frame_FS lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf (MarioFoot.Frame_start c m) m m' I Bc S0 Cs vs t vr Ev).
  destruct S1 as (O1 & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8) & c' & Rc' & Mc & _).
  split; [ exact O1 | split; [ | exact A4 ] ]. split; [ exact (conj A1 (ex_intro _ c' (conj Rc' (MvClass.mc_budget c c' Bc Mc)))) | ].
  exact (conj A2 (conj A3 (conj A5 (conj A6 (conj A7 A8))))).
Qed.

Theorem turn_ghost : forall le t1 le' m2 out t2 m3 vr3 p, MarioRaw.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m' ->
  le ! object_list_processor._particleFlags = Some (Vint p) ->
  exec_stmt function_entry2 G empty_env le m' MarioTurn.RAW t1 le' m2 out ->
  eval_funcall function_entry2 G m2 (Internal object_list_processor.f_copy_mario_state_to_object) [] t2 m3 vr3 ->
  exists x, Pobjc x /\ Mem.nextblock x = Mem.nextblock m3 /\ Mem.unchanged_on (BhvStep.Pfr pool oo bcc) x m3 /\ BhvStep.nvB scr x m3
    /\ exists st0, In st0 BhvVM.vm_tab /\ BhvVM.v_s st0 = ObjWorld.MARIOS /\ BhvStep.Vo lp pool oo x st0.
Proof using All.
  intros le t1 le' m2 out t2 m3 vr3 p Mi Lp X1 X2.
  assert (Rk0 : 0 <= k0 < ObjWorld.NSLOT) by (eapply MarioCopyOw.rk0; exact C).
  destruct (MarioCopyOw.turn_x lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf SV pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp PB no so k0 rs m0 m m' vs t vr C Ev RV
    le t1 le' m2 out t2 m3 vr3 Mi X1 X2) as (R3 & x & Rx & W & (Nx & N1 & N2 & Vx)).
  exists x. destruct act_phi as (Ok & Ph & Ad).
  assert (T3 : forall P, SM P m' m3) by (intros P; exact (sm_t P _ _ _ (raw_nv P G _ _ _ _ _ _ p X1 Lp) (copy_nv P G _ _ _ _ X2))).
  assert (Tx : forall P : block -> Prop, (forall b, scr b -> P b) -> SM P m' x).
  { intros P HP. refine (sm_t P _ m3 _ (T3 P) (conj _ Nx)). exact (BhvStep.nvB_mono _ _ _ _ HP N1). }
  assert (Rt : SurfXf.fr (MarioPhi.TRW pool k0) m' x).
  { apply (SurfXf.fr_trans _ _ m3); [ refine (SurfXf.fr_impl _ _ _ _ _ R3) | refine (SurfXf.fr_impl _ _ _ _ _ Rx) ]; intros b z _ (E1 & D); (split; [ exact E1 | cbv beta in D; lia ]). }
  split; [ | split; [ exact Nx | split ] ].
  - refine (MarioPhi.tr_pobjc lp bm bc oc0 SafeB Hbm Hbc pool k0 m' x Hp Rk0 Ok Ph Ad (proj2 (Tx (fun _ => True) (fun _ _ => I))) Rt (proj1 (Tx SafeB scrs)) _ _ W).
    + intros gp Cg Sg. refine (proj1 (Tx _ _)). intros b (s & _ & Sb). exact (Sg s b Sb).
    + pose proof Mi as ((rs1 & Q1) & _). pose proof Q1 as [_ _ _ Qm _ _ _ _ _ _ _ _ _].
      assert (Gn : Ple (Genv.genv_next G) (Mem.nextblock m')) by (destruct Ph as (_ & _ & _ & (Z0 & _) & _); exact Z0).
      assert (Ne : forall i b, Genv.find_symbol G i = Some b -> i <> object_list_processor._gObjectPool -> b <> pool) by (intros i b S N ->; exact (N (Genv.genv_vars_inj G _ _ S Hp))).
      assert (Kp : forall i b ch z, Genv.find_symbol G i = Some b -> i <> object_list_processor._gObjectPool -> Mem.load ch x b z = Mem.load ch m' b z).
      { intros i b ch z S N. apply (SurfXf.fr_load _ _ _ _ _ _ Rt (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Gn)). intros j _ (Eb & _). exact (Ne i b S N Eb). }
      destruct W as (p1 & l1 & f1 & gol1 & gmo1 & sdp & gdi & rs2 & fs & Z1 & _ & _ & _ & Z5 & _ & _ & W). rewrite Hp in Z1. injection Z1 as <-. rewrite Hmo in Z5. injection Z5 as <-.
      destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & _ & Lg & Lb & _).
      rewrite (Kp _ _ _ _ Hmo ltac:(vm_compute; discriminate)) in Lg. rewrite (Kp _ _ _ _ Hbm ltac:(vm_compute; discriminate)) in Lb.
      exact (eq_trans Lb (eq_trans (eq_sym Lg) Qm)).
  - apply (unch_back (MarioCopyOw.HOLE pool k0) scr _ m3 x Rx (conj N2 (eq_sym Nx))). intros b z (_ & H) (Eb & D). apply H. split; [ exact Eb | unfold ObjWorld.O_CMD, ObjWorld.O_STK; lia ].
  - exact (conj N2 Vx).
Qed.
End SYMS.
End ROW.
